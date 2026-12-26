import OMAStatements.S_oeis_a373487

-- Credit: @lee-pedri
-- Source: https://oeis.org/A380527 and https://oeis.org/A373487
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/oeis-a373487.lean
-- Adapted from the finite cutoff argument on main (#326366, following #187584).
-- The original OEIS witness has exponential 67 * 113² and derivative 113 * 247.
open OMA.S_oeis_a373487 Finset

private def k := primorial 66 + 2 * primorial 112

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := fun h => by
  refine (h k ?_ 113 ?_).not_gt ?_
  rw [a327860, primorialExp, ← prod_subset (filter_subset_filter _ (range_mono (show 114 ≤ k + 2 from ?_)))]
  all_goals first | intro p hp hn | decide +kernel
  have b : k < primorial 113 := by decide +kernel
  simp [digit, Nat.div_eq_of_lt (b.trans_le (primorial_mono (n := p - 1) (by grind)))]
