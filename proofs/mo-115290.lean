import OMAStatements.S_mo_115290

-- Source: https://mathoverflow.net/questions/115290 (Felipe Voloch's class group comment)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-115290.lean

theorem OMA.solution : type_of% @OMA.S_mo_115290.main :=
  ⟨fun _ _ _ _ => ⟨ClassGroup.mk0, ClassGroup.mk0_surjective,
    fun _ _ => by simp only [ClassGroup.mk0_eq_mk0_iff, exists_prop]⟩,
   fun _ => Subsingleton.elim _ _⟩
