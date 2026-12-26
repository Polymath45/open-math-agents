import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1

-- Attribution retained from the earlier proof on main.
-- Source: Hensel lifting tree framework (powTwoMod, hasTwo, pow2_mod_period, stepPow, treeOk,
-- treeOk_sound) adapted from @bigdegenenergy in
-- proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H1.lean

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H1: hypothesis H1 of reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1
-- Credit: @Polymath45

/-!
# A digit two for all exponents from 9 through 86,093,442

Source: Stérin and Woods, arXiv:2107.12475, Conjecture 1.
The ternary tree extends the smaller verification by @bigdegenenergy,
https://github.com/lefttosolve2/open-math-agents/blob/676e6a2857c614d67814473ae41e1a968e57f238/proofs/Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H1.lean
Here we verify all 162 initial residues and keep only a residue, a
multiplier and a flag excluding the first exponent in a progression.
Each early termination checks its period directly.
-/

namespace TernaryWindow

private def modulus : Nat := 3^64

private def scan : Nat → Nat → Bool
  | 0, _ => false
  | j+1, x => x%3 == 2 || scan j (x/3)

private def tree : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, p, x, _, skip => skip || scan 48 (x/p)
  | h+1, p, x, y, skip =>
    (x/p%3 == 2 && y%(p*3) == 1) ||
    (let y' := y*y*y % modulus
     let x' := x*y % modulus
     tree h (p*3) x y' skip &&
     tree h (p*3) x' y' false &&
     tree h (p*3) (x'*y % modulus) y' false)

private def start (r : Nat) : Bool :=
  scan 5 (2^r) || tree 12 81 (2^r % modulus) (2^162 % modulus) (decide (r ≤ 8))

private theorem digit {n j : ℕ} (h : n / 3^j % 3 = 2) :
    2 ∈ Nat.digits 3 n := by
  have hn : n ≠ 0 := by intro e; simp [e] at h
  induction j generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    rw [pow_zero,Nat.div_one] at h
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    exact List.mem_cons.mpr (Or.inr (ih h (by intro e; simp [e] at h)))

private theorem digit_congr {n x i : ℕ} (e : n ≡ x [MOD 3^i * 3])
    (h : x / 3^i % 3 = 2) : 2 ∈ Nat.digits 3 n := by
  apply digit (j:=i)
  rw [← Nat.mod_mul_right_div_self, show n % (3^i*3) = x % (3^i*3) from e,
    Nat.mod_mul_right_div_self,h]

private theorem scan_sound (x t i : ℕ) (c : scan t (x/3^i) = true) :
    ∃ j < i+t, x / 3^j % 3 = 2 := by
  induction t generalizing i with
  | zero => simp [scan] at c
  | succ t ih =>
    rw [scan,Bool.or_eq_true] at c
    rcases c with c | c
    · exact ⟨i,by omega,beq_iff_eq.mp c⟩
    rw [Nat.div_div_eq_div_mul,← pow_succ] at c
    obtain ⟨j,h,e⟩ := ih (i+1) c
    exact ⟨j,by omega,e⟩

private theorem digit_mod (i : ℕ) (hi : i < 64) : 3^i * 3 ∣ modulus := by
  rw [← pow_succ]
  exact Nat.pow_dvd_pow 3 hi

/- On each branch n is congruent to x*y^k modulo 3^64. Descending
one level takes the next ternary digit of k, absorbs that power of y
into x and cubes y. A node can certify all its descendants at once
by checking y ≡ 1 modulo the next power of three. -/
private theorem tree_sound (n : ℕ) (h i x y k : ℕ) (skip : Bool)
    (hi : i+h=16) (hk : k < 3^h) (hz : k=0 → skip=false)
    (e : n ≡ x*y^k [MOD modulus])
    (c : tree h (3^i) x y skip = true) : 2 ∈ Nat.digits 3 n := by
  induction h generalizing i x y k skip with
  | zero =>
    rw [pow_zero] at hk
    have z : k = 0 := by omega
    rw [tree,hz z,Bool.false_or] at c
    rw [z,pow_zero,mul_one] at e
    obtain ⟨j,b,d⟩ := scan_sound x 48 i c
    exact digit_congr (e.of_dvd (digit_mod j (by omega))) d
  | succ h ih =>
    rw [tree,Bool.or_eq_true] at c
    rcases c with stop|c
    · simp only [Bool.and_eq_true,beq_iff_eq] at stop
      have u : y ≡ 1 [MOD 3^i * 3] := by
        have pos : 0 < (3:ℕ)^i := Nat.pow_pos (by decide)
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (show 1 < 3^i * 3 by omega),stop.2]
      have v : x*y^k ≡ x [MOD 3^i * 3] := by
        simpa using (u.pow k).mul_left x
      exact digit_congr ((e.of_dvd (digit_mod i (by omega))).trans v) stop.1
    simp only [Bool.and_eq_true] at c
    obtain ⟨⟨c₀,c₁⟩,c₂⟩ := c
    have small : k/3 < 3^h := by rw [pow_succ] at hk;omega
    have cube : y^3 ≡ y*y*y%modulus [MOD modulus] := by
      rw [show y^3 = y*y*y by rw [pow_succ,pow_two]]
      exact (Nat.mod_modEq _ _).symm
    have nxt : n ≡ x*y^(k%3) * (y*y*y%modulus)^(k/3) [MOD modulus] := by
      apply e.trans
      have eq : x*y^k = x*y^(k%3)*(y^3)^(k/3) := by
        rw [← pow_mul,mul_assoc,← pow_add,Nat.mod_add_div]
      rw [eq]
      exact (cube.pow _).mul_left _
    rw [← pow_succ] at c₀ c₁ c₂
    rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with r|r|r
    · rw [r,pow_zero,mul_one] at nxt
      exact ih (i+1) _ _ _ _ (by omega) small (fun q => hz (by omega)) nxt c₀
    · rw [r,pow_one] at nxt
      exact ih (i+1) _ _ _ _ (by omega) small (fun _ => rfl)
        (nxt.trans ((Nat.mod_modEq _ _).symm.mul_right _)) c₁
    · rw [r,pow_two,← mul_assoc x y y] at nxt
      have cxy : x*y*y ≡ (x*y%modulus)*y%modulus [MOD modulus] :=
        ((Nat.mod_modEq _ _).symm.mul_right _).trans (Nat.mod_modEq _ _).symm
      exact ih (i+1) _ _ _ _ (by omega) small (fun _ => rfl)
        (nxt.trans (cxy.mul_right _)) c₂

private theorem row_sound (r k : ℕ) (hr : 8 < r+162*k) (hk : k < 3^12)
    (c : start r = true) : 2 ∈ Nat.digits 3 (2^(r+162*k)) := by
  have pow : 2^(r+162*k) = 2^r * ((2:ℕ)^162)^k := by rw [pow_add,pow_mul]
  rw [start,Bool.or_eq_true] at c
  rcases c with fast|c
  · obtain ⟨j,hj,d⟩ := scan_sound (2^r) 5 0 (by simpa using fast)
    have y : (2:ℕ)^162 ≡ 1 [MOD 3^5] := by decide +kernel
    have eq : 2^(r+162*k) ≡ 2^r [MOD 3^5] := by
      rw [pow]
      simpa using (y.pow k).mul_left (2^r)
    apply digit_congr (i:=j) _ d
    exact eq.of_dvd (by rw [← pow_succ]; exact Nat.pow_dvd_pow 3 (by omega))
  apply tree_sound _ 12 4 _ _ k _ (by decide) hk _ _ c
  · intro e
    simp [e] at hr
    simp [show ¬ r ≤ 8 by omega]
  · rw [pow]
    exact ((Nat.mod_modEq _ _).symm.mul ((Nat.mod_modEq _ _).symm.pow _))

private def run : Nat → Nat → Bool
  | 0, _ => true
  | n+1, r => start r && run n (r+1)

private theorem run_sound {n r i : ℕ} (c : run n r = true)
    (hr : r ≤ i) (hi : i < r+n) : start i = true := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at c
    by_cases e : r = i
    · exact e ▸ c.1
    exact ih c.2 (by omega) (by omega)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_1 : run 7 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_8 : run 12 8 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_20 : run 4 20 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_24 : run 2 24 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_26 : run 28 26 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_54 : run 2 54 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_56 : run 6 56 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_62 : run 10 62 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_72 : run 2 72 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_74 : run 4 74 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_78 : run 2 78 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_80 : run 16 80 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_96 : run 30 96 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_126 : run 24 126 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_150 : run 12 150 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem section_162 : run 1 162 = true := by decide +kernel

private theorem checked_rows (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ 162) : start r = true := by
  by_cases e8 : r < 8
  · exact run_sound section_1 (by omega) (by omega)
  by_cases e20 : r < 20
  · exact run_sound section_8 (by omega) (by omega)
  by_cases e24 : r < 24
  · exact run_sound section_20 (by omega) (by omega)
  by_cases e26 : r < 26
  · exact run_sound section_24 (by omega) (by omega)
  by_cases e54 : r < 54
  · exact run_sound section_26 (by omega) (by omega)
  by_cases e56 : r < 56
  · exact run_sound section_54 (by omega) (by omega)
  by_cases e62 : r < 62
  · exact run_sound section_56 (by omega) (by omega)
  by_cases e72 : r < 72
  · exact run_sound section_62 (by omega) (by omega)
  by_cases e74 : r < 74
  · exact run_sound section_72 (by omega) (by omega)
  by_cases e78 : r < 78
  · exact run_sound section_74 (by omega) (by omega)
  by_cases e80 : r < 80
  · exact run_sound section_78 (by omega) (by omega)
  by_cases e96 : r < 96
  · exact run_sound section_80 (by omega) (by omega)
  by_cases e126 : r < 126
  · exact run_sound section_96 (by omega) (by omega)
  by_cases e150 : r < 150
  · exact run_sound section_126 (by omega) (by omega)
  by_cases e162 : r < 162
  · exact run_sound section_150 (by omega) (by omega)
  exact run_sound section_162 (by omega) (by omega)

theorem all_exponents (n : ℕ) (lo : 8 < n) (hi : n ≤ 86093442) :
    2 ∈ Nat.digits 3 (2^n) := by
  let r := (n-1)%162+1
  let k := (n-1)/162
  have e : r+162*k=n := by unfold r k; omega
  have h := row_sound r k (by omega) (by unfold k; omega)
    (checked_rows r (by unfold r; omega) (by unfold r; omega))
  rwa [e] at h

end TernaryWindow

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1.H1 := by
  intro n lo hi _
  exact TernaryWindow.all_exponents n (by omega) hi
