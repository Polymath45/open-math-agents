import OMAReductions.R_oeis_a372030_R1_H1_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://oeis.org/A372030 (Rémy Sigrist)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/reductions/oeis-a372030.R1.H1.R1.lean (@sn31122)
/-!
Compute the greedy pairs directly. With s the bits of the used values
and z the parent term, the forbidden positions are zero, the used
positions, and their translates by -z. Incrementing this mask flips
the consecutive low ones and the first zero, so the highest flipped
bit is the proposed least admissible choice. We check both admissibility
and minimality independently.
-/

namespace Prefix372030
open OMA.S_oeis_a372030

private def blocked (s z : ℕ) := 1 ||| s ||| (s >>> z)

private def propose (s z : ℕ) : ℕ :=
  let f := blocked s z
  (f ^^^ (f+1)).log2

private def check : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, s, _ => decide (((s ||| 1) &&& (2^303-1)) = 2^302-1)
  | n+1, k, s, L =>
    let z := L.getD k 0
    let m := propose s z
    decide (0 < z ∧ 0 < m ∧ s.testBit m = false ∧ s.testBit (m+z) = false ∧
      (blocked s z &&& (2^m-1)) = 2^m-1) &&
      check n (k+1) (s ||| 2^m ||| 2^(m+z)) (L ++ [m,m+z])

private def Exact (s : ℕ) (L : List ℕ) := ∀ i, s.testBit i = true ↔ i ∈ L

private theorem step {s k m : ℕ} (hs : Exact s (terms k))
    (h : let z := (terms k).getD k 0
         0 < z ∧ 0 < m ∧ s.testBit m = false ∧ s.testBit (m+z) = false ∧
         (blocked s z &&& (2^m-1)) = 2^m-1) :
    terms (k+1) = terms k ++ [m, m + (terms k).getD k 0] := by
  let z := (terms k).getD k 0
  unfold Exact at hs
  obtain ⟨hz,hm,hx,hy,low⟩ := h
  have adm : 0 < m ∧ m ∉ terms k ∧ 0 < m+z ∧ m+z ∉ terms k ∧ m+z ≠ m := by
    refine ⟨hm, ?_, by dsimp [z]; omega, ?_, by dsimp [z]; omega⟩
    · exact fun hmem => Bool.noConfusion (((hs m).mpr hmem).symm.trans hx)
    · exact fun hmem => Bool.noConfusion (((hs (m+z)).mpr hmem).symm.trans hy)
  have he : OMA.S_oeis_a372030.choose (terms k) (k+1) = m := by
    unfold OMA.S_oeis_a372030.choose op
    simp only [Nat.add_sub_cancel]
    refine le_antisymm (Nat.sInf_le adm) (le_csInf ⟨m,adm⟩ ?_)
    rintro i ⟨hi,hu,_,hv,_⟩
    by_contra! hlt
    have b := congrArg (fun x : ℕ => x.testBit i) low
    simp only [blocked, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true hlt, Bool.and_true, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftRight, Nat.testBit_one_eq_true_iff_self_eq_zero, hs] at b
    rcases b with (e|e)|e
    · omega
    · exact hu e
    · exact hv (Nat.add_comm _ i ▸ e)
  rw [terms, he]
  rfl

private theorem sound {n k s : ℕ} (hs : Exact s (terms k))
    (h : check n k s (terms k) = true) :
    ∀ i : ℕ, 0 < i → i ≤ 302 → (i ∈ terms (k+n) ↔ i < 302) := by
  induction n generalizing k s with
  | zero =>
    intro i hi hu
    simp only [check, decide_eq_true_eq] at h
    have b := congrArg (fun x : ℕ => x.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show i < 303 by omega), Bool.and_true] at b
    rw [Nat.add_zero, ← hs]
    have hb := congrArg (fun x : Bool => x = true) b
    simpa [Nat.testBit_or, Nat.testBit_one_eq_true_iff_self_eq_zero, hi.ne'] using hb
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    let z := (terms k).getD k 0
    let m := propose s z
    have he := step (m := m) hs h.1
    have ht : Exact (s ||| 2^m ||| 2^(m+z)) (terms (k+1)) := by
      rw [he]
      unfold Exact at hs
      intro i
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
        hs, List.mem_append, List.mem_cons, List.not_mem_nil, or_assoc, or_false, z, eq_comm (a:=i)]
    rw [show k+n.succ = k+1+n by omega]
    apply ih ht
    rw [he]
    exact h.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem checked : check 187 0 2 [1] = true := by decide +kernel

theorem coverage {v : ℕ} (hv : 0 < v) (hu : v ≤ 302) :
    (∃ i, 1 ≤ i ∧ i ≤ 375 ∧ a i = v) ↔ v < 302 := by
  have base : Exact 2 (terms 0) := by
    intro i
    change ((2:ℕ)^1).testBit i = true ↔ i ∈ [1]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton, eq_comm (a:=i)]
  exact OMA.R_oeis_a372030_R1_H1_R1.mem_terms_iff.symm.trans
    (sound base checked v hv hu)

end Prefix372030

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R1_H1_R1.H1 := by
  intro v hv hu _ absent
  obtain ⟨i,hi,_,he⟩ := (Prefix372030.coverage hv (by omega)).mpr (by omega)
  exact (absent i hi he).elim
