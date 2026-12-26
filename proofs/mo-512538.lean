import OMAStatements.S_mo_512538

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-512538.lean
-- If v vanishes then t/2 is a rational square root of p.
theorem OMA.solution : type_of% @OMA.S_mo_512538.main := fun p hp =>
  (fun h => ⟨h, (Set.finite_Icc _ _).subset h⟩) fun D ⟨hd, t, v, he⟩ => by
    obtain rfl | hv := eq_or_ne v 0
    · qify at he
      cases (Nat.prime_iff.mp hp).not_isSquare (Rat.isSquare_natCast_iff.mp ⟨t / 2, by linarith⟩)
    constructor <;> nlinarith [sq_pos_of_ne_zero hv]
