import OMAReductions.R_oeis_a234530_R1_H2_R1

-- Attribution retained from the earlier proof on main.
-- Credit: @mattdax
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/208838 (via LTS Wiki)
-- Credit: @thread3d
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357993
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190615 (via LTS Wiki)
-- Credit: @irreg, proof of A239214.R1.H1, for the strict-partition coefficient formula.

-- Credit: @gblacher2
-- Sources: https://oeis.org/A234530 and https://oeis.org/A000009
-- The first entry above 300 in the published list is 331.
/-!
A finite product with nonnegative coefficients is evaluated at a base
larger than the sum of all its coefficients. This makes the coefficient
of degree n the digit in position n, and the calculation can be truncated
modulo the base to the power n+1.
-/

namespace StrictPartition331
open OMA.S_oeis_a234530 Finset Filter

section Polynomial

open Polynomial

private theorem peel (P : Polynomial ℕ) (b : ℕ) :
    P.eval b = P.coeff 0 + P.divX.eval b * b := by
  rw [add_comm]
  simpa only [eval_add,eval_C,eval_mul,eval_X] using
    (congrArg (eval b) (divX_mul_X_add P)).symm

/-- Kronecker substitution for polynomials with natural coefficients. -/
theorem extract (P : Polynomial ℕ) {b : ℕ} (hb : P.eval 1 < b) (n : ℕ) :
    P.eval b / b^n % b = P.coeff n := by
  induction n generalizing P with
  | zero =>
    have h := peel P 1
    rw [pow_zero,Nat.div_one,peel P b,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  | succ n ih =>
    have h := peel P 1
    rw [pow_succ',← Nat.div_div_eq_div_mul,peel P b,Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (by omega : P.coeff 0 < b), zero_add,ih P.divX (by omega),coeff_divX]

private noncomputable def partialP (n : ℕ) : Polynomial ℕ :=
  ∏ i ∈ range n, (1 + X^(i+1))

private theorem mass (n : ℕ) : (partialP n).eval 1 = 2^n := by
  simp [partialP, eval_prod]

private def encode (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n+1 => encode b m n * (1 + b^(n+1)) % m

private theorem encode_eq (b m n : ℕ) :
    encode b m n = (partialP n).eval b % m := by
  induction n with
  | zero => simp [partialP,encode]
  | succ n ih =>
    rw [encode,ih,Nat.mod_mul_mod]
    simp [partialP,prod_range_succ]

end Polynomial

open PowerSeries PowerSeries.WithPiTopology

private theorem finite_coefficient (n : ℕ) : q n = (partialP n).coeff n := by
  let : TopologicalSpace ℕ := ⊥
  let : DiscreteTopology ℕ := ⟨rfl⟩
  have h : HasProd (fun i : ℕ => (1 + X^(i+1) : PowerSeries ℕ)) (mk q) := by
    unfold q
    simpa [Finset.sum_range_succ,Nat.Partition.countRestricted_two] using
      Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℕ (by decide : 0 < 2)
  have lim := (tendsto_iff_coeff_tendsto ℕ _ _ _).mp h.tendsto_prod_nat n
  rw [coeff_mk] at lim
  let A (m : ℕ) : PowerSeries ℕ := ∏ i ∈ range m, (1 + X^(i+1))
  have stable (m : ℕ) (hm : n ≤ m) : coeff n (A m) = coeff n (A n) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have ea : A (m+1) = A m * (1 + X^(m+1)) := prod_range_succ _ _
      rw [ea,mul_add,mul_one,map_add,coeff_mul_X_pow',if_neg (by omega),add_zero,ih]
  have lim' : Tendsto (fun m => coeff n (A m)) atTop (nhds (coeff n (A n))) :=
    tendsto_nhds_of_eventually_eq ((eventually_ge_atTop n).mono stable)
  have he : A n = (partialP n : PowerSeries ℕ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,partialP,map_prod]
    simp [A]
  have := tendsto_nhds_unique lim lim'
  rw [he,Polynomial.coeff_coe] at this
  exact this

/-- A computable coefficient formula for all degrees. -/
theorem count (n : ℕ) :
    q n = encode (2^(n+1)) ((2^(n+1))^(n+1)) n / (2^(n+1))^n := by
  rw [finite_coefficient,encode_eq,pow_succ (2^(n+1)),Nat.mod_mul_right_div_self,
    extract _ (by rw [mass]; exact Nat.pow_lt_pow_right (by decide) (by omega))]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem count331 : q 331 = 519999315040 := by
  rw [count]
  decide +kernel

end StrictPartition331

namespace StrictPartition331

/-!
The three Lucas certificates form a chain. Each uses 3 as a generator.
The auxiliary recursion performs modular exponentiation by squaring.
-/
private def fast (p : ℕ) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | k+1, n =>
    let u := fast p k (n / 2)
    u * u * (if n % 2 = 0 then 1 else 3)

private theorem fast_eq (p n k : ℕ) (hn : n < 2^k) : (3 : ZMod p)^n = fast p k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    simp [this,fast]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [fast,← ih (n/2) (by omega)]
    conv_lhs => rw [show n = n / 2 * 2 + n % 2 by omega,pow_add,pow_mul,pow_two]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> simp [h]

private theorem factor2 (r : ℕ) (hr : r.Prime) : r ∣ 2^5 ↔ r = 2 := by
  exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h),
    by rintro rfl; decide⟩

private theorem first_prime : Nat.Prime 541665953 := by
  apply lucas_primality _ 3
  · rw [fast_eq _ _ 30 (by decide)]
    decide +kernel
  intro r hr hd
  change r ∣ 2^5 * (113 * (163 * 919)) at hd
  simp only [hr.dvd_mul,factor2 r hr,
    Nat.prime_dvd_prime_iff_eq hr (by decide +kernel : Nat.Prime 113),
    Nat.prime_dvd_prime_iff_eq hr (by decide +kernel : Nat.Prime 163),
    Nat.prime_dvd_prime_iff_eq hr (by decide +kernel : Nat.Prime 919)] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> rw [fast_eq _ _ 30 (by decide)] <;> decide +kernel

private theorem second_prime : Nat.Prime 3249995719 := by
  apply lucas_primality _ 3
  · rw [fast_eq _ _ 32 (by decide)]
    decide +kernel
  intro r hr hd
  change r ∣ 2 * (3 * 541665953) at hd
  simp only [hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hr Nat.prime_three,Nat.prime_dvd_prime_iff_eq hr first_prime] at hd
  rcases hd with rfl|rfl|rfl <;> rw [fast_eq _ _ 32 (by decide)] <;> decide +kernel

theorem successor_prime : Nat.Prime 519999315041 := by
  apply lucas_primality _ 3
  · rw [fast_eq _ _ 39 (by decide)]
    decide +kernel
  intro r hr hd
  change r ∣ 2^5 * (5 * 3249995719) at hd
  simp only [hr.dvd_mul,factor2 r hr,
    Nat.prime_dvd_prime_iff_eq hr (by decide +kernel : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hr second_prime] at hd
  rcases hd with rfl|rfl|rfl <;> rw [fast_eq _ _ 39 (by decide)] <;> decide +kernel
end StrictPartition331

/-- The first listed prime above 300 satisfies the full partition-prime criterion. -/
theorem StrictPartition331.member331 : 331 ∈ OMA.S_oeis_a234530.S := by
  refine ⟨by decide +kernel,?_⟩
  rw [StrictPartition331.count331]
  exact StrictPartition331.successor_prime

theorem OMA.solution : OMA.R_oeis_a234530_R1_H2_R1.H1 := by
  intro N h
  obtain ⟨hp,hq⟩ := StrictPartition331.member331
  refine ⟨331,by omega,hp,?_⟩
  intro r hr _ hsq hd
  have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
  rw [StrictPartition331.count331] at he
  rw [he,StrictPartition331.count331] at hsq
  omega
