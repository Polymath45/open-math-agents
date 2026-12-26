import OMAReductions.R_oeis_a272615_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

-- Step oeis-a272615.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a272615.R1.H2.R1.H2.R1
-- Credit: @Polymath45
-- H1 by @walterreade, using the digit definition by @keiichisince1986-bot.
-- https://github.com/lefttosolve2/open-math-agents/blob/bb34c3a8825a76a35ebe2cb4d297419e1e25825a/reductions/oeis-a272615.R1.H2.R1.H2.R1.lean

namespace TernaryPrefix

-- The digit at the units place should be no larger than its left neighbor.
-- Requiring x ≥ 3 prevents the use of an imaginary leading zero.
private def violation : ℕ → ℕ → Bool
  | 0, _ => false
  | r+1, x => decide (3 ≤ x) &&
      (decide ((x/3)%3 < x%3) || violation r (x/3))

private theorem no_violation (r x : ℕ)
    (h : (Nat.digits 3 x).Pairwise (· ≤ ·)) : violation r x = false := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    by_cases hx : 3 ≤ x
    · rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 3) (show 0 < x by omega),
          List.pairwise_cons] at h
      have mem : (x/3)%3 ∈ Nat.digits 3 (x/3) := by
        rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 3) (show 0 < x/3 by omega)]
        exact List.mem_cons_self
      have ord := h.1 _ mem
      simp [violation, not_lt_of_ge ord, ih _ h.2]
    · simp [violation, hx]

private def cell (a b : ℕ) : Bool :=
  let x := 2^a - 2^b
  decide (x < 241) || violation 16 x

private def checkUpTo (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => test (i+1) && checkUpTo test i

private theorem use_check {test : ℕ → Bool} {i k : ℕ}
    (good : checkUpTo test k = true) (lo : 1 ≤ i) (hi : i ≤ k) : test i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [checkUpTo, Bool.and_eq_true] at good
    rcases Nat.eq_or_lt_of_le hi with e | e
    · subst i
      exact good.1
    · exact ih good.2 (by omega)

private def row (a : ℕ) : Bool :=
  if a % 2 = 0 then checkUpTo (cell a) a else cell a (a-1)

private theorem get_cell {a b : ℕ} (good : row a = true) (hb : 1 ≤ b) (hba : b ≤ a)
    (shape : Even a ∨ b = a - 1) : cell a b = true := by
  unfold row at good
  split at good
  · exact use_check good hb hba
  · rename_i h
    rcases shape with he | e
    · obtain ⟨j, hj⟩ := he
      omega
    · rw [e]
      exact good

private theorem reject {a b : ℕ} (good : cell a b = true) (hx : 241 ≤ 2^a - 2^b)
    (hd : OMA.S_oeis_a272615.DigitsDescending 3 (2^a - 2^b)) : False := by
  unfold OMA.S_oeis_a272615.DigitsDescending at hd
  rw [List.pairwise_reverse] at hd
  have fail := no_violation 16 (2^a - 2^b) hd
  simp [cell, fail, not_lt_of_ge hx] at good

-- Each block checks sixty possible upper exponents.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block0 : checkUpTo (fun j => row (0+j)) 60 = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block60 : checkUpTo (fun j => row (60+j)) 60 = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block120 : checkUpTo (fun j => row (120+j)) 60 = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block180 : checkUpTo (fun j => row (180+j)) 60 = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block240 : checkUpTo (fun j => row (240+j)) 60 = true := by
  decide +kernel

private theorem all_rows {a : ℕ} (lo : 1 ≤ a) (hi : a ≤ 300) : row a = true := by
  by_cases h0 : a ≤ 60
  · have h := use_check (i := a - 0) block0 (by omega) (by omega)
    change row (0 + (a - 0)) = true at h
    rwa [show 0 + (a - 0) = a by omega] at h
  by_cases h60 : a ≤ 120
  · have h := use_check (i := a - 60) block60 (by omega) (by omega)
    change row (60 + (a - 60)) = true at h
    rwa [show 60 + (a - 60) = a by omega] at h
  by_cases h120 : a ≤ 180
  · have h := use_check (i := a - 120) block120 (by omega) (by omega)
    change row (120 + (a - 120)) = true at h
    rwa [show 120 + (a - 120) = a by omega] at h
  by_cases h180 : a ≤ 240
  · have h := use_check (i := a - 180) block180 (by omega) (by omega)
    change row (180 + (a - 180)) = true at h
    rwa [show 180 + (a - 180) = a by omega] at h
  by_cases h240 : a ≤ 300
  · have h := use_check (i := a - 240) block240 (by omega) (by omega)
    change row (240 + (a - 240)) = true at h
    rwa [show 240 + (a - 240) = a by omega] at h
  omega

end TernaryPrefix

open TernaryPrefix

theorem OMA.solution : OMA.R_oeis_a272615_R1_H2_R1_H2_R1.H1 := by
  intro a b ha hb hba hx hshape hd
  exact reject (get_cell (all_rows (le_trans hb hba) ha) hb hba hshape) hx hd
