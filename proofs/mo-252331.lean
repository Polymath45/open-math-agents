import OMAStatements.S_mo_252331
-- Credit: @Polymath45
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-252331.lean
open OMA.S_mo_252331

theorem OMA.solution : type_of% @OMA.S_mo_252331.main := by
  intro K _ _ n
  let Y := young K n
  have hcomp : Y.rangeRestrict.comp Y.range.subtype = (3 : K) • LinearMap.id :=
    LinearMap.ext fun ⟨_, f, hf⟩ => Subtype.ext <| by
      subst hf; change Y (Y f) = (3 : K) • Y f
      funext ⟨i, j, k⟩; simp [Y, young]; ring
  have t := LinearMap.trace_comp_comm' Y.rangeRestrict Y.range.subtype
  rw [hcomp, map_smul, LinearMap.trace_id, smul_eq_mul] at t
  change LinearMap.trace K _ Y = _ at t
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K _) Y] at t
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, Y, young, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_apply, Prod.mk.injEq, Finset.sum_add_distrib, Finset.sum_sub_distrib] at t
  simp [ite_and, eq_comm] at t
  change (n : K) * (n * n) - n = 3 * Module.finrank K Y.range at t
  have ha : 3 * Module.finrank K (young K n).range + n = n ^ 3 := by
    exact_mod_cast (by linear_combination -t : (3 * Module.finrank K Y.range + n : K) = n ^ 3)
  cases n with
  | zero => omega
  | succ m =>
    exact (Nat.div_eq_of_eq_mul_left (by decide) (by rw [Nat.add_sub_cancel]; nlinarith only [ha])).symm
