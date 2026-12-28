import Mathlib

/-!
# WLD Banach spaces

Source: https://mathoverflow.net/questions/66398
Credit: @Polymath45

Robb Fry asks for a weakly Lindelöf determined real Banach space which
has no closed linear copy of c₀ and is not weak Asplund.
We use the Corson compact characterization of WLD and the dense Gδ
definition of weak Asplund. The inverse of an isomorphic embedding
onto a closed subspace is continuous by the bounded inverse theorem.

An earlier statement in https://github.com/lefttosolve2/open-math-agents/pull/221411
by @xstreck1 uses the equivalent linearly dense set convention for WLD.
-/

namespace OMA.S_mo_66398
open Set
open scoped ZeroAtInfty

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm unit ball with the weak-star topology. -/
def dualBall : Set (WeakDual ℝ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1

/-- The dual ball is Corson compact if it embeds into a product of real
lines with every image point supported on at most countably many coordinates. -/
def LindelofDetermined : Prop :=
  IsCompact (dualBall E) ∧
  ∃ (Γ : Type) (f : dualBall E → Γ → ℝ), Topology.IsEmbedding f ∧
    ∀ p, (Function.support (f p)).Countable

/-- Every continuous convex function has a Gâteaux derivative
at every point of some dense Gδ set. -/
def WeakAsplund : Prop :=
  ∀ f : E → ℝ, Continuous f → ConvexOn ℝ univ f →
    ∃ D : Set E, Dense D ∧ IsGδ D ∧
      ∀ x ∈ D, ∃ L : E →L[ℝ] ℝ, ∀ v, HasLineDerivAt ℝ f (L v) x v


theorem main :
    ∃ (E : Type) (normed : NormedAddCommGroup E),
    letI := normed
    ∃ scalars : NormedSpace ℝ E,
    letI := scalars
    CompleteSpace E ∧ LindelofDetermined E ∧ ¬ WeakAsplund E ∧
    ∀ F : Submodule ℝ E, IsClosed (F : Set E) → IsEmpty (C₀(ℕ, ℝ) ≃L[ℝ] F) := by
  sorry

end OMA.S_mo_66398
