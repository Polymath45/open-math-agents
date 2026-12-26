import OMAStatements.S_mo_251442
-- Source: https://mathoverflow.net/questions/251442
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-251442.lean

open Nat OMA.S_mo_251442

theorem OMA.solution : type_of% @OMA.S_mo_251442.main := by
  intro k m n
  rcases lt_or_ge m k with hm | hm
  · simp [choose_eq_zero_of_lt hm, hm]
  rcases lt_or_ge n k with hn | hn
  · simp [choose_eq_zero_of_lt hn, hn, not_lt.mpr hm, (choose_pos hm).ne']
  simp only [not_lt.mpr hm, false_or, hn, true_and,
    ← factorization_prime_le_iff_dvd (choose_pos hn).ne' (choose_pos hm).ne']
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [factorization_choose hp hn (lt_succ_self _), factorization_choose hp hm (lt_succ_self _)]
  rfl
