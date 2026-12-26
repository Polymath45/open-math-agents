import OMAReductions.R_oeis_a372030_R1_H1_R2

-- Credit: @sn31122
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/oeis-a372030.R1.H1.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/reductions/oeis-a372030.R1.H1.R2.lean (@sn31122)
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

private lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

private lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

private lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

private lemma getD_mem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * k + 1 ∧ a j = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : i < 2 * k + 1 := by rw [← terms_length k]; exact hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [a_eq_terms_getD (n := i + 1) (k := k) (by omega) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro ⟨j, hj1, hj2, rfl⟩
    rw [a_eq_terms_getD hj1 hj2]
    exact getD_mem_of_lt (by rw [terms_length]; omega)

private def blocked (s z : ℕ) := 1 ||| s ||| (s >>> z)

private def propose (s z : ℕ) : ℕ :=
  let f := blocked s z
  (f ^^^ (f+1)).log2

private def check : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, s, _ => decide (((s ||| 1) &&& (2^406-1)) = 2^405-1)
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
    ∀ i : ℕ, 0 < i → i ≤ 405 → (i ∈ terms (k+n) ↔ i < 405) := by
  induction n generalizing k s with
  | zero =>
    intro i hi hu
    simp only [check, decide_eq_true_eq] at h
    have b := congrArg (fun x : ℕ => x.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show i < 406 by omega), Bool.and_true] at b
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
private theorem checked : check 250 0 2 [1] = true := by decide +kernel

theorem coverage {v : ℕ} (hv : 0 < v) (hu : v ≤ 405) :
    (∃ i, 1 ≤ i ∧ i ≤ 501 ∧ a i = v) ↔ v < 405 := by
  have base : Exact 2 (terms 0) := by
    intro i
    change ((2:ℕ)^1).testBit i = true ↔ i ∈ [1]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton, eq_comm (a:=i)]
  exact mem_terms_iff.symm.trans
    (sound base checked v hv hu)

end Prefix372030

theorem OMA.solution : OMA.R_oeis_a372030_R1_H1_R2.H1 := by
  intro x hp h
  obtain ⟨i,hi,_,he⟩ := (Prefix372030.coverage hp (by omega)).mpr (by omega)
  exact ⟨i,hi,he⟩
