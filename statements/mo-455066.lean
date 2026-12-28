import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Are bounded groups of thin operators on Hilbert space similar to groups of unitaries?

Source: https://mathoverflow.net/questions/455066
Question by Yemon Choi en a marre. Credit for this formalization: @Polymath45.

Here ℓ² is complex and indexed by the natural numbers. The elements of the subgroup
are bounded invertible complex-linear operators with bounded inverse. A conjugate
by a continuous linear equivalence is already surjective and complex-linear, so
preservation of the norm on all vectors is exactly unitarity. Compactness is
assumed separately for each difference from the identity.
-/

noncomputable section
namespace OMA.S_mo_455066

abbrev SeqSpace := lp (fun _ : ℕ => ℂ) 2

theorem main :
    ∀ G : Subgroup (SeqSpace ≃L[ℂ] SeqSpace),
      (∃ M : ℝ, ∀ g ∈ G, ‖g.toContinuousLinearMap‖ ≤ M) →
      (∀ g ∈ G, IsCompactOperator (g.toContinuousLinearMap - (1 : SeqSpace →L[ℂ] SeqSpace))) →
      ∃ S : SeqSpace ≃L[ℂ] SeqSpace, ∀ g ∈ G, ∀ x : SeqSpace,
        ‖S (g (S.symm x))‖ = ‖x‖ := by
  sorry

end OMA.S_mo_455066
end
