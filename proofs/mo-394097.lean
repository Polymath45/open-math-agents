import OMAStatements.S_mo_394097
import Mathlib

-- Credit: @Polymath45
-- Source: https://mathoverflow.net/questions/394097
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-394097.lean
-- Reduce the set equality to nondegeneracy of the coordinate pairing.
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_394097.main := by
  have hz (x : Fin 8 → ZMod 2) :
      x ⬝ᵥ ((CartanMatrix.E₈.map (fun a : ℤ => (a : ZMod 2))) *ᵥ x) = 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_eight, CartanMatrix.E₈]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hz, dotProduct_eq_zero_iff]
