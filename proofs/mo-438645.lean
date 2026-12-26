import OMAStatements.S_mo_438645
-- Credit: @Polymath45
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-438645.lean
open OMA.S_mo_438645
theorem OMA.solution : type_of% @OMA.S_mo_438645.main := by
  intro g hg dg p X
  dsimp only
  have tangent (V : J → ℝ) : (∃ v : I → ℝ, ∀ c, V c = ∑ i, v i * T p i c) ↔
      V 0 - ∑ k : I, p k * V k.succ = 0 := by
    simp [Fin.forall_fin_succ, Fin.exists_fin_succ_pi, Fin.sum_univ_succ, T, mul_comm, sub_eq_zero]
  rw [tangent]
  generalize weights g p = w
  generalize christ g dg = C
  have h (i j : I) (c : J) :
      (∑ a, ∑ b, T p i a * T p j b * C c a b) = expanded C p i j c := by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_succ, T, expanded] <;> ring
  simp [curvatureRep, h]
