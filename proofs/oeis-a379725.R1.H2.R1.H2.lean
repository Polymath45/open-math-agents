import OMAReductions.R_oeis_a379725_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://oeis.org/A379725 (Mats Granvik and Antti Karttunen)
-- Source: https://math.dartmouth.edu/~carlp/erdossurvey-2.pdf#page=7
-- Hornfeck's 1955 injection as presented by Pollack and Pomerance.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/reductions/oeis-a379725.R1.lean
-- @Value-DD, Euclid–Euler from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.
-- Related parent proof by @Ixionnyu: https://github.com/lefttosolve2/open-math-agents/pull/275918

namespace OMA.OddCount379725

open Finset

private def ds (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private theorem ds_mul {a b : ℕ} (hc : a.Coprime b) :
    ds (a*b) = ds a * ds b := hc.sum_divisors_mul

private def series (p a : ℕ) : ℕ := ∑ i ∈ range (a+1), p^i

private theorem series_step (p a : ℕ) : series p (a+1) = series p a + p^(a+1) :=
  sum_range_succ _ _

private theorem series_parity {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (series p (2*a)) ∧ (p+1) ∣ series p (2*a+1) := by
  induction a with
  | zero => simp [series, sum_range_succ, add_comm]
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+1+1 by omega]
    constructor
    · rw [series_step, series_step]
      exact (ih.1.add_odd hp.pow).add_odd hp.pow
    · rw [series_step, series_step, add_assoc, pow_succ p (2*a+1+1),
        show p^(2*a+1+1) + p^(2*a+1+1)*p = p^(2*a+1+1)*(p+1) by ring]
      exact dvd_add ih.2 (dvd_mul_left _ _)

private theorem series_lt {p : ℕ} (hp : 5 ≤ p) (a : ℕ) :
    4 * series p a < 5 * p^a := by
  induction a with
  | zero => simp [series]
  | succ a ih =>
    have h : 5 * p^a ≤ p^(a+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp
    rw [series_step]
    omega

private theorem series_coprime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).Coprime (series p a) := by
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd, series, sum_range_succ', pow_zero]
  simp_rw [pow_succ', ← Finset.mul_sum]
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right _ _)).mp h)

/-- Carry the distinguished prime power separately from the square part. -/
private def Shape (n u : ℕ) : Prop :=
  ∃ a : ℕ, 5 ≤ a ∧ a.Coprime (ds a) ∧ a.Coprime u ∧ 4*ds a < 5*a ∧ n = a*(u*u)

private theorem extend_shape {a b u : ℕ} (hc : a.Coprime b)
    (ha : Shape a u) (hb : IsSquare b) : ∃ v, Shape (a*b) v := by
  obtain ⟨x,hx,hd,hxu,hs,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  have hxy : x.Coprime y :=
    (hc.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_right _ _)
  exact ⟨u*y,x,hx,hd,hxu.mul_right hxy,hs,by ring⟩

/-- The prime powers with odd exponent contribute even divisor sums. A
second such contribution, or one at 3, would make the sum divisible by 4. -/
private theorem decomposition (n : ℕ) (ho : Odd n) (h4 : ¬4 ∣ ds n) :
    (Odd (ds n) ∧ IsSquare n) ∨ (Even (ds n) ∧ ∃ u, Shape n u) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => exact .inl ⟨by simp [ds],1,by decide⟩
  | prime_pow p a hp ha =>
    have hne : p ≠ 2 := by
      rintro rfl
      exact ho.not_two_dvd_nat (dvd_pow_self 2 ha.ne')
    have hpodd := hp.odd_of_ne_two hne
    have he : ds (p^a) = series p a := by
      rw [ds, Nat.divisors_prime_pow hp, sum_map]
      rfl
    rcases Nat.even_or_odd a with ⟨e,rfl⟩|⟨e,rfl⟩
    · apply Or.inl
      refine ⟨?_,p^e,pow_add _ _ _⟩
      rw [he, ← two_mul]
      exact (series_parity hpodd e).1
    · have hd := (series_parity hpodd e).2
      rw [he] at h4
      have hp5 : 5 ≤ p := by
        have h3 : p ≠ 3 := by
          rintro rfl
          exact h4 hd
        have := hp.two_le
        have := Nat.odd_iff.mp hpodd
        omega
      refine .inr ⟨?_,1,p^(2*e+1),hp5.trans (Nat.le_self_pow ha.ne' _),
        ?_,Nat.coprime_one_right _,?_,by simp⟩
      · rw [he, even_iff_two_dvd]
        exact dvd_trans (even_iff_two_dvd.mp (hpodd.add_odd (by decide : Odd (1:ℕ)))) hd
      · rw [he]
        exact series_coprime hp _
      · rw [he]
        exact series_lt hp5 _
  | coprime a b _ _ hc ha hb =>
    rw [ds_mul hc] at h4 ⊢
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp ho
    rcases ha hoa (fun h => h4 (dvd_mul_of_dvd_left h _)) with ⟨soa,sa⟩|⟨sea,u,ua⟩ <;>
      rcases hb hob (fun h => h4 (dvd_mul_of_dvd_right h _)) with ⟨sob,sb⟩|⟨seb,v,vb⟩
    · exact .inl ⟨soa.mul sob,sa.mul sb⟩
    · apply Or.inr
      rw [mul_comm a b]
      exact ⟨seb.mul_left _,extend_shape hc.symm vb sa⟩
    · exact .inr ⟨sea.mul_right _,extend_shape hc ua sb⟩
    · obtain ⟨x,hx⟩ := sea
      obtain ⟨y,hy⟩ := seb
      exact (h4 ⟨x*y,by rw [hx,hy]; ring⟩).elim

private theorem shape_eq {n u : ℕ} (hp : ds n = 2*n) (hs : Shape n u) :
    ∃ a : ℕ, a.Coprime (ds a) ∧ n = a*(u*u) ∧ ds a * ds (u*u) = 2*a*(u*u) := by
  obtain ⟨a,_,ha,hc,_,rfl⟩ := hs
  rw [ds_mul (hc.mul_right hc), ← mul_assoc] at hp
  exact ⟨a,ha,rfl,hp⟩

/-- Hornfeck: the reduced fraction σ(a)/a is determined by u. -/
private theorem same_square {n m u : ℕ} (hn : ds n = 2*n) (hm : ds m = 2*m) (hn0 : 0 < n)
    (sn : Shape n u) (sm : Shape m u) : n = m := by
  obtain ⟨a,ha,hna,hsa⟩ := shape_eq hn sn
  obtain ⟨b,hb,hmb,hsb⟩ := shape_eq hm sm
  have hs : 0 < ds (u*u) := Nat.pos_of_mul_pos_left (a := ds a) (by
    rw [hsa,mul_assoc,← hna]
    exact Nat.mul_pos (by decide) hn0)
  have h : ds a*b = ds b*a := Nat.mul_right_cancel hs (by
    rw [mul_right_comm (ds a), mul_right_comm (ds b), hsa, hsb]
    ring)
  have hab : a ∣ b := ha.dvd_mul_left.mp (h.symm ▸ dvd_mul_left a (ds b))
  have hba : b ∣ a := hb.dvd_mul_left.mp (h ▸ dvd_mul_left b (ds a))
  rw [hna,hmb,Nat.dvd_antisymm hab hba]

private theorem small_square (u : ℕ) (ho : Odd u) (hu : u < 15) :
    5 * ds (u*u) ≤ 8*(u*u) := by
  have := Nat.odd_iff.mp ho
  have : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem parameter {n X : ℕ} (ho : Odd n) (hp : ds n = 2*n) (hn : n ≤ X) :
    ∃ u, Shape n u ∧ Odd u ∧ 15 ≤ u ∧ u ≤ Nat.sqrt (X/5) := by
  have hodd := Nat.odd_iff.mp ho
  obtain ⟨u,hu⟩ := (decomposition n ho (by omega)).resolve_left
    (fun h => Nat.not_even_iff_odd.mpr h.1 (even_iff_two_dvd.mpr (by omega))) |>.2
  refine ⟨u,hu,?_⟩
  obtain ⟨a,ha,_,hc,hs,rfl⟩ := hu
  have hou := (Nat.odd_mul.mp (Nat.odd_mul.mp ho).2).1
  rw [ds_mul (hc.mul_right hc)] at hp
  have hd : 0 < ds (u*u) := Nat.pos_of_mul_pos_left (a := ds a) (by omega)
  have hlt : 8*(u*u) < 5*ds (u*u) := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    calc
      _ = 4 * (2*(a*(u*u))) := by ring
      _ = (4 * ds a) * ds (u*u) := by rw [← hp, mul_assoc]
      _ < (5*a) * ds (u*u) := Nat.mul_lt_mul_of_pos_right hs hd
      _ = _ := by ring
  refine ⟨hou,le_of_not_gt (fun h => hlt.not_ge (small_square u hou h)),?_⟩
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide : 0 < 5),mul_comm _ 5]
  exact (Nat.mul_le_mul_right _ ha).trans hn

/-- A uniform count of odd perfect numbers, using truncated subtraction. -/
theorem odd_bound (X : ℕ) :
    Set.ncard {n : ℕ | Odd n ∧ (∑ d ∈ n.divisors, d) = 2*n ∧ n ≤ X} ≤
      (Nat.sqrt (X/5) - 13) / 2 := by
  let S := {n : ℕ | Odd n ∧ ds n = 2*n ∧ n ≤ X}
  let B := (Nat.sqrt (X/5) - 13) / 2
  have hex (n : ℕ) : ∃ u, n ∈ S → Shape n u ∧ Odd u ∧ 15 ≤ u ∧ u ≤ Nat.sqrt (X/5) := by
    by_cases h : n ∈ S
    · obtain ⟨u,hu⟩ := parameter h.1 h.2.1 h.2.2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hn => (h hn).elim⟩
  choose f hf using hex
  let g (n : ℕ) := (f n - 15) / 2
  have hmap : ∀ n ∈ S, g n ∈ (↑(range B) : Set ℕ) := by
    intro n hn
    obtain ⟨_,_,hl,hr⟩ := hf n hn
    change g n ∈ range B
    rw [mem_range]
    unfold g B
    omega
  have hinj : Set.InjOn g S := by
    intro n hn m hm he
    obtain ⟨sn,on',ln,_⟩ := hf n hn
    obtain ⟨sm,om,lm,_⟩ := hf m hm
    have heq : f m = f n := by
      have := Nat.odd_iff.mp on'
      have := Nat.odd_iff.mp om
      unfold g at he
      omega
    rw [heq] at sm
    exact same_square hn.2.1 hm.2.1 (by have := Nat.odd_iff.mp hn.1; omega) sn sm
  exact (Set.ncard_le_ncard_of_injOn g hmap hinj (finite_toSet _)).trans_eq
    ((Set.ncard_coe_finset _).trans (card_range B))

open OMA.R_oeis_a379725_R1

/-- R1's Euclid–Euler parametrization bounds the even contribution by k.
The odd contribution is counted independently. -/
theorem index_bound (k : ℕ) (hm : (mersenne (k+1)).Prime) :
    let P := 2^k * mersenne (k+1)
    let S := {m : ℕ | (1 ≤ m ∧ (∑ d ∈ m.divisors, d) = 2*m) ∧ m ≤ P}
    0 < S.ncard ∧ S.ncard ≤ k + (Nat.sqrt (P/5) - 13) / 2 := by
  intro P S
  have hk := ne_zero_of_prime_mersenne k hm
  have hp : 2 ≤ 2^k := by have := k.lt_two_pow_self; omega
  have hm3 : 3 ≤ mersenne (k+1) := by rw [mersenne,pow_succ]; omega
  constructor
  · have hfin : S.Finite := (Set.finite_Iic P).subset (fun _ h => h.2)
    exact (Set.ncard_pos hfin).mpr
      ⟨6,⟨by decide,by decide +kernel⟩,Nat.mul_le_mul hp hm3⟩
  let E := (Icc 1 k).image (fun j => 2^j * mersenne (j+1))
  let T := {m : ℕ | Odd m ∧ (∑ d ∈ m.divisors, d) = 2*m ∧ m ≤ P}
  have hsub : S ⊆ (↑E : Set ℕ) ∪ T := by
    rintro m ⟨⟨hm1,hs⟩,hle⟩
    rcases Nat.even_or_odd m with hev|hod
    · have hperf := (Nat.perfect_iff_sum_divisors_eq_two_mul hm1).mpr hs
      obtain ⟨j,hj,rfl⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect hev hperf
      left
      show _ ∈ E
      refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · have := ne_zero_of_prime_mersenne j hj
        omega
      · by_contra! hjk
        have ht : P < 2^j * mersenne (j+1) :=
          (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hjk) hm.pos).trans_le
            (Nat.mul_le_mul_left _ (mersenne_le_mersenne.mpr (by omega)))
        exact ht.not_ge hle
    · exact Or.inr ⟨hod,hs,hle⟩
  have ht : T.Finite := (Set.finite_Iic P).subset (fun _ h => h.2.2)
  have he : (↑E : Set ℕ).ncard ≤ k := by
    rw [Set.ncard_coe_finset]
    exact card_image_le.trans_eq (by rw [Nat.card_Icc]; omega)
  exact (Set.ncard_le_ncard hsub ((finite_toSet E).union ht)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add he (odd_bound P)))

/-- The index is positive and strictly below the Mersenne prime, whether
or not any smaller perfect number is odd. -/
theorem not_dvd_index (k : ℕ) (hm : (mersenne (k+1)).Prime) :
    ¬ mersenne (k+1) ∣ Set.ncard
      {m : ℕ | (1 ≤ m ∧ (∑ d ∈ m.divisors, d) = 2*m) ∧ m ≤ 2^k * mersenne (k+1)} := by
  obtain ⟨hpos,hbound⟩ := index_bound k hm
  have hk := k.lt_two_pow_self
  have hs : Nat.sqrt ((2^k * mersenne (k+1))/5) < 2^k := by
    rw [Nat.sqrt_lt, Nat.div_lt_iff_lt_mul (by decide : 0 < 5),mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    rw [mersenne,pow_succ]
    omega
  intro h
  have hle := (Nat.le_of_dvd hpos h).trans hbound
  rw [mersenne,pow_succ] at hle hs
  omega

theorem small_exponent : OMA.R_oeis_a379725_R1_H2_R1.H1 := by
  intro k _ hm _
  exact not_dvd_index k hm

end OMA.OddCount379725

theorem OMA.solution : OMA.R_oeis_a379725_R1_H2_R1.H2 := by
  intro k _ hm _
  exact OMA.OddCount379725.not_dvd_index k hm
