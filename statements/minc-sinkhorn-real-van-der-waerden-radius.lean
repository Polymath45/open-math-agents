import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Sinkhorn's sharp real van der Waerden radius in each order from five onwards

Source: https://yair-lavi.com/mincs-list/problem-13/index.html
Credit: @Polymath45

The answer is an exact series. The first k steps give a rational lower
endpoint with absolute error at most 10 n / 2^k. Each step uses the
coefficients of a polynomial, a finite determinant and finite power sums.
It requires no optimization over real matrices or unspecified limiting
test. The sizes are very large. This is a formula, with no efficiency claim.

The matrix is real with each line sum one. There is no entrywise
positivity assumption. The squared Frobenius inequality includes equality.
Both rows and columns are indexed by Fin n.
-/

namespace OMA.S_minc_sinkhorn_real_van_der_waerden_radius

def Good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j, A i j = 1) ∧ ∀ j, ∑ i, A i j = 1

noncomputable def distSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - 1 / (n : ℝ)) ^ 2

noncomputable def center (n : ℕ) : ℝ := (n.factorial : ℝ) / (n : ℝ) ^ n

noncomputable def dcY {n : ℕ} {R : Type} [CommRing R] (u : R) (x : Fin n × Fin n → R)
    (i j : Fin n) : R :=
  x (i,j) - u * (∑ k, x (i,k)) - u * (∑ k, x (k,j)) + u^2 * (∑ k, ∑ l, x (k,l))

noncomputable def dcNorm {n : ℕ} {R : Type} [CommRing R] (Y : Fin n → Fin n → R) : R :=
  ∑ i, ∑ j, Y i j ^ 2

noncomputable def testPoly (n : ℕ) (t : ℚ) : MvPolynomial (Fin n × Fin n) ℚ :=
  let u : MvPolynomial (Fin n × Fin n) ℚ := MvPolynomial.C (1 / (n : ℚ))
  let Y := dcY u MvPolynomial.X
  let d := 1 + dcNorm Y
  (∏ i : Fin n × Fin n, (1 - MvPolynomial.X i ^ 2)) *
    ((Matrix.of fun i j => d * u + 2 * MvPolynomial.C t * Y i j).permanent -
      d ^ n * MvPolynomial.C ((n.factorial : ℚ) / (n : ℚ) ^ n))

section Elimination
open MvPolynomial Finset
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def orderD (P : MvPolynomial σ ℚ) : ℕ :=
  (univ.sup fun i => (pderiv i P).totalDegree) + 1

noncomputable def cutoff (P : MvPolynomial σ ℚ) : ℕ :=
  Fintype.card σ * orderD P + P.totalDegree

noncomputable def basisBox (P : MvPolynomial σ ℚ) : Finset (σ →₀ ℕ) :=
  (Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => cutoff P)).filter
    fun a => (∑ i : σ, a i) ≤ cutoff P

noncomputable def highVars (P : MvPolynomial σ ℚ) (a : σ →₀ ℕ) : Finset σ :=
  univ.filter fun i => orderD P ≤ a i

/-- For high rows average the gradient equations over all admissible pivots. -/
noncomputable def rowPoly (P : MvPolynomial σ ℚ) (a : σ →₀ ℕ) : MvPolynomial σ ℚ :=
  if highVars P a = ∅ then monomial a 1 * P
  else C ((highVars P a).card : ℚ)⁻¹ *
    ∑ i ∈ highVars P a, monomial (a - Finsupp.single i (orderD P)) 1 * pderiv i P

/-- The outer indeterminate is the penalty multiplier, the inner one the reciprocal variable. -/
noncomputable def dial (P : MvPolynomial σ ℚ) (a : σ →₀ ℕ) : Polynomial (Polynomial ℚ) :=
  if highVars P a = ∅ then Polynomial.C Polynomial.X else Polynomial.X

noncomputable def pencil (P : MvPolynomial σ ℚ) :
    Matrix ↥(basisBox P) ↥(basisBox P) (Polynomial (Polynomial ℚ)) :=
  1 + Matrix.of fun a b => dial P a.val * Polynomial.C (Polynomial.C (coeff b.val (rowPoly P a.val)))

noncomputable def eliminant (P : MvPolynomial σ ℚ) : Polynomial ℚ :=
  (pencil P).det.leadingCoeff

end Elimination

def rootCap (H : Polynomial ℚ) : ℕ :=
  ⌈(∑ i ∈ Finset.range H.natDegree, |H.coeff i|) / |H.leadingCoeff| + 1⌉₊ + 1

section Grid
variable {σ : Type}

noncomputable def mass (P : MvPolynomial σ ℚ) : ℚ :=
  1 + ∑ d ∈ P.support, |MvPolynomial.coeff d P|

noncomputable def gridSize (P : MvPolynomial σ ℚ) (B : ℕ) : ℕ :=
  ⌈4 * (B : ℚ) * (P.totalDegree : ℚ) * mass P⌉₊ + 1

noncomputable def gridValue (N : ℕ) (i : Fin (N + 1)) : ℚ :=
  2 * (i.val : ℚ) / (N : ℚ) - 1

end Grid

section Moments
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def gridMoment (N : ℕ) (Q : MvPolynomial σ ℚ) : ℚ :=
  ∑ d ∈ Q.support, MvPolynomial.coeff d Q *
    ∏ i : σ, ∑ j : Fin (N + 1), gridValue N j ^ d i

noncomputable def momentPower (P : MvPolynomial σ ℚ) (B : ℕ) : ℕ :=
  ⌈2 * (B : ℚ) * mass P * ((gridSize P B : ℚ) + 1) ^ Fintype.card σ⌉₊ + 1

noncomputable def detects (P : MvPolynomial σ ℚ) (B : ℕ) : Prop :=
  ((gridSize P B : ℚ) + 1) ^ Fintype.card σ * mass P ^ momentPower P B <
    gridMoment (gridSize P B) ((MvPolynomial.C (mass P) - P) ^ momentPower P B)

noncomputable instance detectsDecidable (P : MvPolynomial σ ℚ) (B : ℕ) :
    Decidable (detects P B) := by
  unfold detects
  infer_instance

end Moments

noncomputable def stepSum (U : ℚ) (flag : ℚ → Bool) (k : ℕ) : ℚ :=
  Nat.rec (motive := fun _ => ℚ) 0 (fun j a =>
    if flag (a + U / 2 ^ (j + 1)) = true then a else a + U / 2 ^ (j + 1)) k

noncomputable def expansion (U : ℚ) (flag : ℚ → Bool) : ℝ :=
  ∑' k : ℕ, ((stepSum U flag (k + 1) - stepSum U flag k : ℚ) : ℝ)


/-- A finite coefficient test at a rational radius. -/
noncomputable def beyond (n : ℕ) (t : ℚ) : Bool :=
  decide (detects (testPoly n t) (rootCap (eliminant (testPoly n t))))

/-- An explicit series with a geometric tail bound. -/
noncomputable def radiusSeries (n : ℕ) : ℝ :=
  expansion (10 * (n : ℚ)) (beyond n)

def safe (n : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, Good A → distSq A ≤ r ^ 2 →
    center n ≤ A.permanent}

theorem main : ∀ n : ℕ, 5 ≤ n → IsGreatest (safe n) (radiusSeries n) := by
  sorry

end OMA.S_minc_sinkhorn_real_van_der_waerden_radius
