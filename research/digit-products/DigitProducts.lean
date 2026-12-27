import DigitProducts.Nine
import DigitProducts.Upper
import DigitProducts.Circuit

/-!
# Decimal digit products on arithmetic progressions

A run has positive digit product equal to the common difference.
In the second question we allow these two numbers to differ.
-/

namespace DigitProducts

def Run (L : ℕ) : Prop :=
  ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ ∀ i : ℕ, i < L → (Nat.digits 10 (n + i*p)).prod = p

def EqualProductAP (L : ℕ) : Prop :=
  ∃ n p q : ℕ, 0 < n ∧ 0 < p ∧ 0 < q ∧
    ∀ i : ℕ, i < L → (Nat.digits 10 (n + i*p)).prod = q

theorem run_bounds : Run 9 ∧ ∀ L : ℕ, Run L → L ≤ 28 := by
  refine ⟨NineRun.nine_terms, ?_⟩
  rintro L ⟨n, p, hn, hp, h⟩
  exact Estimate.at_most_28 hn hp h

theorem exact_maximum : IsGreatest {L : ℕ | EqualProductAP L} 28 := by
  refine ⟨Tour.twenty_eight, ?_⟩
  intro L hL
  obtain ⟨n, p, q, hn, hp, hq, h⟩ := hL
  exact Estimate.free_bound hn hp hq h

end DigitProducts

#print axioms DigitProducts.run_bounds
#print axioms NineRun.nine_terms_unbounded
#print axioms DigitProducts.exact_maximum
