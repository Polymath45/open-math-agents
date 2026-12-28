import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Affine varieties with punctured general fibers and an affine line at zero

Source: https://mathoverflow.net/questions/462837 by Yunsong Wei.
The definitions and the proposed parametrization come from @SirMacke in PR #380460.
Jason Starr pointed out the two types of generic boundary in the source discussion.
Credit for this version: @Polymath45.

We classify pairs over the given base by giving an exhaustive parametrization
which allows repetitions. We use integral affine varieties over the complex
numbers and take scheme fibers, so the hypotheses exclude multiple fibers.
The displayed equations are the split and twisted cases respectively.
-/

namespace OMA.S_mo_462837

open Polynomial

/-- `(Spec R, u)` is an affine variety over the affine line with fibre `ℂ` over `0` and `ℂ^*` over every `c ≠ 0`. -/
def IsFamily (R : Type*) [CommRing R] [Algebra ℂ R] (u : R) : Prop :=
  IsDomain R ∧ Algebra.FiniteType ℂ R ∧
  Nonempty ((R ⧸ Ideal.span {u}) ≃ₐ[ℂ] ℂ[X]) ∧
  ∀ c : ℂ, c ≠ 0 → Nonempty ((R ⧸ Ideal.span {u - algebraMap ℂ R c}) ≃ₐ[ℂ] LaurentPolynomial ℂ)

/-- Isomorphism of pairs `(Y, π)`, on coordinate rings. -/
def PairIso (R S : Type*) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (u : R) (v : S) : Prop :=
  ∃ φ : R ≃ₐ[ℂ] S, φ u = v

/-- The coordinate ring of the hypersurface `F = 0` in `ℂ³`. -/
abbrev Hyp (F : MvPolynomial (Fin 3) ℂ) : Type := MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {F}

/-- The first coordinate on the hypersurface `F = 0`. -/
noncomputable def coord (F : MvPolynomial (Fin 3) ℂ) : Hyp F :=
  Ideal.Quotient.mk (Ideal.span {F}) (MvPolynomial.X 0)

/-- A polynomial in the first coordinate. -/
noncomputable def inU (p : ℂ[X]) : MvPolynomial (Fin 3) ℂ := aeval (MvPolynomial.X 0) p

/-- The equation `w (p(u) + u ^ n z) - 1` of the split pair with parameters `n, p`. -/
noncomputable def splitEq (n : ℕ) (p : ℂ[X]) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 * (inU p + MvPolynomial.X 0 ^ n * MvPolynomial.X 1) - 1

/-- The equation of the twisted pair with parameters `m, a, b, e`. -/
noncomputable def twistedEq (m : ℕ) (a b e : ℂ[X]) : MvPolynomial (Fin 3) ℂ :=
  inU e + 2 * inU a * MvPolynomial.X 1 + MvPolynomial.X 0 ^ (m + 1) * MvPolynomial.X 1 ^ 2
    - 2 * inU b * MvPolynomial.X 2 - MvPolynomial.X 0 ^ m * MvPolynomial.X 2 ^ 2

/-- Admissible parameters of split pairs. -/
def SplitParam (n : ℕ) (p : ℂ[X]) : Prop := 1 ≤ n ∧ p.coeff 0 = 1

/-- Admissible parameters of twisted pairs. -/
def TwistedParam (m : ℕ) (a b e : ℂ[X]) : Prop :=
  a.coeff 0 = 1 ∧ a ^ 2 - X * b ^ 2 = 1 + X ^ (m + 1) * e

theorem main :
    -- every member of the list is a pair as in the question
    (∀ n p, SplitParam n p → IsFamily (Hyp (splitEq n p)) (coord (splitEq n p))) ∧
    (∀ m a b e, TwistedParam m a b e → IsFamily (Hyp (twistedEq m a b e)) (coord (twistedEq m a b e))) ∧
    -- the list is complete
    (∀ (R : Type*) [CommRing R] [Algebra ℂ R] (u : R), IsFamily R u →
      (∃ n p, SplitParam n p ∧ PairIso R (Hyp (splitEq n p)) u (coord (splitEq n p))) ∨
      (∃ m a b e, TwistedParam m a b e ∧
        PairIso R (Hyp (twistedEq m a b e)) u (coord (twistedEq m a b e)))) := by
  sorry

end OMA.S_mo_462837
