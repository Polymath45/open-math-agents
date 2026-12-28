import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramsey multiplicity of the five-clique

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/89b.md
Credit: @Polymath45

The limit on the left counts five-element subsets, with every pair of
different vertices required to have the same colour. A paint assigns one
bit to every unordered pair. Bits on the diagonal are arbitrary and have
no effect on the minimum.

The right side is an absolutely convergent series of rational numbers.
To compute term m take n = 12 · 2^m. Range over subfamilies F of the
labelled five-tuples without repetitions. For each tuple in F join its
ten edges together. Count the resulting components of all unordered
pairs, including the n unused diagonal singletons. The alternating sum
in partition uses only this count and the size of F. Apply the integer
base-two logarithm and the indicated rational operations. The resulting
term is a lower approximation with error at most 2^(-m).

The expression involves neither a search for optimal colourings nor
density parameters defined by a variational problem. It has very large
finite sums. It gives no improvement to practical numerical bounds.
-/

open Finset Filter Topology
noncomputable section
namespace OMA.S_ramsey_multiplicity_constant_of_k5

abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Paint (n : ℕ) := Edge n → Bool
abbrev Lab (n : ℕ) := Fin 5 ↪ Fin n

def PlainMono {n : ℕ} (c : Paint n) (S : Finset (Fin n)) : Prop :=
  ∃ b : Bool, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) = b

instance {n : ℕ} (c : Paint n) (S : Finset (Fin n)) : Decidable (PlainMono c S) := by
  unfold PlainMono
  infer_instance

def plainHits {n : ℕ} (c : Paint n) : ℕ :=
  ((univ.powersetCard 5).filter (PlainMono c)).card

def plainMin (n : ℕ) : ℕ :=
  univ.inf' (by exact ⟨fun _ => false, mem_univ _⟩ : (univ : Finset (Paint n)).Nonempty) plainHits

def plainDensity (n : ℕ) : ℝ := (plainMin n : ℝ) / (n.choose 5 : ℝ)

def total (n : ℕ) : ℕ := Fintype.card (Lab n)

def edgeLink {n : ℕ} (F : Finset (Lab n)) (e e' : Edge n) : Prop :=
  ∃ f ∈ F, ∃ i j : Fin 5, i ≠ j ∧ e = s(f i, f j) ∧ e' = s(f 0, f 1)

def components {n : ℕ} (F : Finset (Lab n)) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid (edgeLink F)))

def partition (n : ℕ) (r : Finset (Lab n) → ℕ) : ℤ :=
  ∑ F ∈ (univ : Finset (Lab n)).powerset,
    (-1 : ℤ)^F.card * 2^(total n - F.card + r F)


def approx (n : ℕ) : ℚ :=
  1 - (Nat.log 2 (partition n components).toNat : ℚ) / total n - 1 / (n:ℚ)

def term (m : ℕ) : ℚ := approx (12 * 2 ^ m)

def value : ℝ :=
  (term 0 : ℝ) + ∑' m : ℕ, ((term (m+1) - term m : ℚ) : ℝ)

theorem main : Tendsto plainDensity atTop (𝓝 value) := by
  sorry

end OMA.S_ramsey_multiplicity_constant_of_k5

end
