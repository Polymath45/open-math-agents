import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact value of the signed third autocorrelation constant

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/1d.md
Credit: @Polymath45

We take the absolute essential supremum as in the problem on Left to Solve.
Testing all finite a.e. upper bounds includes unbounded convolutions.
Support is imposed on a representative. Thus the integral over the whole
line is the integral over the prescribed interval. The functions are signed.

Each term counts empty levels in a finite integer array. For a word z,
let A have coefficients digit z i. A word passes level j precisely when
A(1) is nonzero and every coefficient of A² has absolute value at most
j A(1)² / (2 p N), where N = 8 p⁴. The number of unpassed levels between
0 and 2p − 1, divided by p, is the rational approximation. At p = 64·2^m
the approximation is from above with absolute error at most 2^(-m).
This gives a convergent series with an explicit rate. Enumeration is
extremely large. The formula makes no claim to improve numerical records.
-/

open MeasureTheory
namespace OMA.S_signed_third_autocorrelation_constant

def Supp (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x, x ∉ Set.Icc a b → f x = 0

noncomputable def conv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y * g (x-y)

def Bound (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ᵐ x : ℝ, |conv f f x| ≤ M

def admitted : Set ℝ :=
  {c | ∀ f : ℝ → ℝ, Integrable f → Supp f (-1/4) (1/4) →
    ∀ M : ℝ, Bound f M → c * (∫ x, f x) ^ 2 ≤ M}

def cells (p : ℕ) : ℕ := 8 * p ^ 4

abbrev Word (p : ℕ) := Fin (cells p) → Fin (8 * p ^ 3 + 1)

def digit {p : ℕ} (z : Word p) (i : Fin (cells p)) : ℤ :=
  ((z i).val : ℤ) - 4 * p ^ 3

def squareCoeff {p : ℕ} (z : Word p) (k : ℕ) : ℤ :=
  ∑ i : Fin (cells p), ∑ j : Fin (cells p),
    if i.val + j.val = k then digit z i * digit z j else 0

def passes {p : ℕ} (z : Word p) (j : ℕ) : Prop :=
  (∑ i, digit z i) ≠ 0 ∧ ∀ k : Fin (2 * cells p),
    2 * (p : ℤ) * cells p * |squareCoeff z k.val| ≤ (j : ℤ) * (∑ i, digit z i) ^ 2

instance {p : ℕ} (z : Word p) (j : ℕ) : Decidable (passes z j) := by
  unfold passes
  infer_instance

def emptyLevels (p : ℕ) : Finset ℕ :=
  (Finset.range (2 * p)).filter (fun j => ¬ ∃ z : Word p, passes z j)

def approxQ (p : ℕ) : ℚ := ((emptyLevels p).card : ℚ) / p

def term (m : ℕ) : ℚ := approxQ (64 * 2 ^ m)

noncomputable def signedValue : ℝ :=
  (term 0 : ℝ) + ∑' m : ℕ, ((term (m+1) - term m : ℚ) : ℝ)

theorem main : IsGreatest admitted signedValue := by
  sorry

end OMA.S_signed_third_autocorrelation_constant
