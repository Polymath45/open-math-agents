import OMAStatements.S_mo_512538

-- Source: https://mathoverflow.net/questions/512538 (edit, fixed prime)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-512538.lean
-- Based on the existing LTS proof at 6b2d3a4. The rational square argument
-- follows the suggestion in the LTS Wiki failure note for mo-512538.
-- If v vanishes, then t/2 is a rational square root of p. Otherwise
-- v² is at least one, and multiplication by D reverses that inequality.
theorem OMA.solution : type_of% @OMA.S_mo_512538.main := λ p h ↦
  (λ s ↦ ⟨s, (Set.finite_Icc _ _).subset s⟩) λ D ⟨d, t, v, e⟩ ↦ by
    obtain rfl | w := eq_or_ne v 0
    · qify at e
      cases h.prime.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨t / 2, by linarith⟩)
    constructor <;> nlinarith [sq_pos_of_ne_zero w]
