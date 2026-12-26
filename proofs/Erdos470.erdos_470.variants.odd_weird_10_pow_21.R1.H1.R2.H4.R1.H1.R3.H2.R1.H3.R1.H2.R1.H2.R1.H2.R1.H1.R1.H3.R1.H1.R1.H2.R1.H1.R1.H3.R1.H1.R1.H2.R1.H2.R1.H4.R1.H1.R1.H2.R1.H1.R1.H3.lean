import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
For n = 225 times a product with extra powers of five, lift interval
coverage via the residue digits 1,3,9. The small exceptional sums are
handled by singleton-prime congruences. If 41 and 53 both repeat,
apply AM-GM to the triple products and each complementary pair of
the four largest primes. The resulting lower bound makes the excess
at least 68 or contradicts deficiency of a proper divisor.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 53 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 53 ≤ d ∧ d < x ∧ x ≤ 73*d

theorem dense_base : Dense (41*43*53) := by
  intro x hx hm
  by_cases h : x ≤ 53 * 41
  · exact ⟨53, by decide, by decide, hx, by omega⟩
  exact ⟨53 * 41, by decide, by decide, by omega, by omega⟩

theorem dense_mul (M p : ℕ) (hM : 53 ≤ M) (hp : 0 < p) (hle : p ≤ M)
    (h : Dense M) : Dense (M * p) := by
  intro x hx hxm
  by_cases h₁ : x ≤ M
  · obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h x hx h₁
    exact ⟨d,hd.trans (dvd_mul_right M p),hd₀,hd₁,hd₂⟩
  by_cases h₂ : x ≤ 73 * M
  · exact ⟨M,dvd_mul_right M p,hM,by omega,h₂⟩
  have hlo : 73 ≤ (x-1)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hhi : (x-1)/p < M := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h ((x-1)/p+1) (by omega) hhi
  refine ⟨d*p, Nat.mul_dvd_mul_right hd p, ?_, ?_, ?_⟩
  · exact hd₀.trans (Nat.le_mul_of_pos_right _ hp)
  · have := (Nat.le_div_iff_mul_le hp).1 (show d ≤ (x-1)/p by omega)
    omega
  · have hx' : (x-1)/p < 73*d := hd₂
    have := (Nat.div_lt_iff_lt_mul hp).1 hx'
    rw [← Nat.mul_assoc]
    omega

theorem dense_of (B m : ℕ) (hlo : 53 ≤ B) (hB : Dense B) (hb : B ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B) : Dense m := by
  obtain ⟨k,rfl⟩ := hb
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hzero : k = 0
    · subst k
      intro x hx hm
      rw [Nat.mul_zero] at hm
      omega
    by_cases hone : k = 1
    · subst k
      rw [Nat.mul_one]
      exact hB
    obtain ⟨p,hp',r,hkr⟩ := Nat.exists_prime_and_dvd hone
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hzero (by rw [hkr,h,Nat.mul_zero]))
    have hrk : r < k := by
      have h₁ := Nat.mul_le_mul_right r hp'.two_le
      omega
    have he : B*k = B*r*p := by
      rw [hkr,Nat.mul_comm p r, Nat.mul_assoc (B) r p]
    rw [he] at hp ⊢
    have hpr := hp p hp' (dvd_mul_left p _)
    have hbase : B ≤ B*r := Nat.le_mul_of_pos_right _ hr
    exact dense_mul _ p (by omega) hp'.pos (hpr.trans hbase)
      (ih r hrk (fun q hq hd => hp q hq (hd.trans (dvd_mul_right _ p))))

end OddBlock

namespace OddBlock

theorem sigma_dvd (p m : ℕ) (hp : p.Prime) (hc : p.Coprime m) :
    (p + 1) ∣ ∑ d ∈ (p*m).divisors, d := by
  rw [hc.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm 1]
  exact dvd_mul_right _ _

def GoodSigma (n : ℕ) : Prop :=
  ((3 ∣ ∑ d ∈ n.divisors, d) ∧ (4 ∣ ∑ d ∈ n.divisors, d)) ∨
  2*n+68 ≤ ∑ d ∈ n.divisors, d

/-- The excess of a primitive weird multiple of 225 obeys a size bound
and cannot be the sum of a subset of proper divisors. -/
theorem sigma_control (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 9 (25*m))
    (hdef : ∀ d ∈ (225*m).properDivisors, d.Deficient)
    (hsig : GoodSigma (225*m)) (hw : (225*m).Weird) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 150*m ∧ (E < 68 → E%4 = 2 ∧ 3 ∣ E) ∧
      ¬ ∃ S ⊆ (225*m).properDivisors, ∑ d ∈ S, d = E := by
  have ho : ¬ 2 ∣ m := by
    intro h
    exact (show ¬ Nat.Deficient 6 by decide)
      (hdef 6 (Nat.mem_properDivisors.mpr ⟨by omega, by omega⟩))
  have h3c : Nat.Coprime 3 (25*m) := hc.of_dvd_left (by decide)
  have hs : 4 * (∑ d ∈ (25*m).divisors, d) < 150*m := by
    have hd := hdef (3*(25*m)) (Nat.mem_properDivisors.mpr
      ⟨⟨3, by omega⟩, by omega⟩)
    unfold Nat.Deficient at hd
    rw [← show (∑ d ∈ (3 : ℕ).divisors, d) = 4 by decide,
      ← h3c.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbound : (∑ d ∈ (225*m).divisors, d) < 600*m := by
    rw [show 225*m = 9*(25*m) by omega, hc.sum_divisors_mul,
      show (∑ d ∈ (9 : ℕ).divisors, d) = 13 by decide]
    omega
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  let E := (∑ d ∈ (225*m).divisors, d) - 2 * (225*m)
  unfold GoodSigma at hsig
  refine ⟨E, by omega, by omega, by omega, ?_⟩
  rintro ⟨S, hS, hE⟩
  apply hw.2
  refine ⟨by omega, (225*m).properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have hpair := Finset.sum_sdiff (f := fun d => d) hS
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 225*m)
  omega

end OddBlock

namespace OddBlock
open Finset

def digits : Finset ℕ := {1, 3, 5, 9, 15, 25, 45, 75}

def Reaches (A : Set ℕ) (t : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ ∑ a ∈ S, a = t

def Fills (A : Set ℕ) (u : ℕ) : Prop :=
  ∀ t : ℕ, 68 ≤ t → t ≤ u → Reaches A t

lemma Reaches.enlarge {A B : Set ℕ} {t : ℕ} (h : Reaches A t) (sub : A ⊆ B) :
    Reaches B t := by
  obtain ⟨S, hs, e⟩ := h
  exact ⟨S, fun a ha => sub (hs a ha), e⟩

lemma Fills.enlarge {A B : Set ℕ} {u v : ℕ} (h : Fills A u) (sub : A ⊆ B)
    (hv : v ≤ u) : Fills B v :=
  fun t ht he => (h t ht (he.trans hv)).enlarge sub

lemma Fills.addOne {A : Set ℕ} {u d : ℕ} (h : Fills A u)
    (ha : d ∉ A) (hg : 68 + d ≤ u + 1) : Fills (insert d A) (u+d) := by
  intro t ht hu
  by_cases hv : t ≤ u
  · exact (h t ht hv).enlarge (Set.subset_insert _ _)
  obtain ⟨S, hs, he⟩ := h (t-d) (by omega) (by omega)
  have hd : d ∉ S := fun hd => ha (hs _ hd)
  refine ⟨insert d S, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs _ h')
  · rw [Finset.sum_insert hd, he]
    omega

def pool (m x : ℕ) : Set ℕ :=
  {v | ∃ e : ℕ, e ∣ m ∧ e ≤ x ∧ ∃ r ∈ digits, v = r * e}

lemma pool_mono {m x y : ℕ} (le : x ≤ y) : pool m x ⊆ pool m y := by
  rintro v ⟨e,he,he',hr⟩
  exact ⟨e,he,he'.trans le,hr⟩

lemma digitFacts : ∀ k ∈ digits, 0 < k ∧ k < 225 ∧ k ∣ 225 := by
  decide +kernel

lemma fresh {m x d : ℕ} (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hd : d ∣ m) (hx : x < d) (k : ℕ) : k * d ∉ pool m x := by
  rintro ⟨e,he,hxe,r,hr,eq⟩
  have hrd : r.Coprime d := hc.of_dvd_left (digitFacts _ hr).2.2 |>.of_dvd_right hd
  have de : d ∣ r*e := eq ▸ dvd_mul_left _ _
  exact (not_le.mpr (hxe.trans_lt hx)) (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos he hm)
    (hrd.symm.dvd_of_dvd_mul_left de))

lemma seed : Fills (↑digits : Set ℕ) 110 := by
  intro t ht hu
  interval_cases t
  · exact ⟨{3, 5, 15, 45}, by decide, by decide⟩
  · exact ⟨{9, 15, 45}, by decide, by decide⟩
  · exact ⟨{25, 45}, by decide, by decide⟩
  · exact ⟨{1, 25, 45}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 45}, by decide, by decide⟩
  · exact ⟨{3, 25, 45}, by decide, by decide⟩
  · exact ⟨{1, 3, 25, 45}, by decide, by decide⟩
  · exact ⟨{75}, by decide, by decide⟩
  · exact ⟨{1, 75}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 45}, by decide, by decide⟩
  · exact ⟨{3, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 75}, by decide, by decide⟩
  · exact ⟨{5, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 75}, by decide, by decide⟩
  · exact ⟨{3, 9, 25, 45}, by decide, by decide⟩
  · exact ⟨{3, 5, 75}, by decide, by decide⟩
  · exact ⟨{9, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 75}, by decide, by decide⟩
  · exact ⟨{1, 15, 25, 45}, by decide, by decide⟩
  · exact ⟨{3, 9, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 75}, by decide, by decide⟩
  · exact ⟨{15, 75}, by decide, by decide⟩
  · exact ⟨{1, 15, 75}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 75}, by decide, by decide⟩
  · exact ⟨{3, 15, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 75}, by decide, by decide⟩
  · exact ⟨{5, 15, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 75}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 25, 45}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 75}, by decide, by decide⟩
  · exact ⟨{9, 15, 75}, by decide, by decide⟩
  · exact ⟨{25, 75}, by decide, by decide⟩
  · exact ⟨{1, 25, 75}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 75}, by decide, by decide⟩
  · exact ⟨{3, 25, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 25, 75}, by decide, by decide⟩
  · exact ⟨{5, 25, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 25, 75}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 75}, by decide, by decide⟩
  · exact ⟨{3, 5, 25, 75}, by decide, by decide⟩
  · exact ⟨{9, 25, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 25, 75}, by decide, by decide⟩

lemma low {t : ℕ} (h : t < 68) (h3 : 3 ∣ t) (h4 : t % 4 = 2) :
    Reaches (↑digits : Set ℕ) t := by
  have hs : t = 6 ∨ t = 18 ∨ t = 30 ∨ t = 42 ∨ t = 54 ∨ t = 66 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{3, 15}, by decide, by decide⟩
  · exact ⟨{5, 25}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 25}, by decide, by decide⟩
  · exact ⟨{9, 45}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 45}, by decide, by decide⟩

lemma seedToPool {m x : ℕ} (hx : 1 ≤ x) : (↑digits : Set ℕ) ⊆ pool m x := by
  intro v hv
  exact ⟨1, one_dvd _, hx, v, hv, (Nat.mul_one v).symm⟩

lemma seedBase {m : ℕ} (h41 : 41 ∣ m) (h43 : 43 ∣ m) : Fills (pool m 43) 194 := by
  have h := seed.addOne (d := 41) (by decide) (by decide)
  have h' := h.addOne (d := 43) (by decide) (by decide)
  refine h'.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|hd
  · exact ⟨43,h43,le_rfl,1,by decide,by decide⟩
  · exact ⟨41,h41,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 43) hd

set_option maxHeartbeats 1000000 in
lemma grow {m x d u : ℕ} (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hd : d ∣ m) (hx : x < d) (hu : 2*d+67 ≤ u) (hu0 : 110 ≤ u) (h : Fills (pool m x) u) :
    Fills (pool m d) (110 + 178*d) := by
  have hp : 0 < d := by omega
  have free := fresh hm hc hd hx
  have h1 := h.addOne (d := 1*d) (by
    exact free 1) (by omega)
  have h2 := h1.addOne (d := 3*d) (by
    simp only [Set.mem_insert_iff, free 3, or_false]
    omega) (by omega)
  have h3 := h2.addOne (d := 5*d) (by
    simp only [Set.mem_insert_iff, free 5, or_false]
    omega) (by omega)
  have h4 := h3.addOne (d := 9*d) (by
    simp only [Set.mem_insert_iff, free 9, or_false]
    omega) (by omega)
  have h5 := h4.addOne (d := 15*d) (by
    simp only [Set.mem_insert_iff, free 15, or_false]
    omega) (by omega)
  have h6 := h5.addOne (d := 25*d) (by
    simp only [Set.mem_insert_iff, free 25, or_false]
    omega) (by omega)
  have h7 := h6.addOne (d := 45*d) (by
    simp only [Set.mem_insert_iff, free 45, or_false]
    omega) (by omega)
  have h8 := h7.addOne (d := 75*d) (by
    simp only [Set.mem_insert_iff, free 75, or_false]
    omega) (by omega)
  refine h8.enlarge ?_ (by omega)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hv
  · exact ⟨d,hd,le_rfl,75,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,45,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,25,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,15,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,9,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,5,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,3,by decide,rfl⟩
  · exact ⟨d,hd,le_rfl,1,by decide,rfl⟩
  · exact pool_mono hx.le hv

end OddBlock

namespace OddBlock

def allowed (u : ℕ) : Set ℕ := {a | a ∣ 225*u ∧ a < 225*u}

/-- The small unscaled digits contain a subset sum in every residue class. -/
lemma residue (t : ℕ) :
    ∃ T : Finset ℕ, T ⊆ ({1,3,9} : Finset ℕ) ∧
       (∑ a ∈ T, a) ≤ 12 ∧ (∑ a ∈ T, a) % 5 = t % 5 := by
  have h : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
  rcases h with h|h|h|h|h <;> rw [h]
  · exact ⟨∅, by decide⟩
  · exact ⟨{1}, by decide⟩
  · exact ⟨{3,9}, by decide⟩
  · exact ⟨{3}, by decide⟩
  · exact ⟨{1,3}, by decide⟩

lemma allowed_mul {u : ℕ} (v : ℕ) (hv : 1 ≤ v) : allowed u ⊆ allowed (v*u) := by
  rintro a ⟨h1, h2⟩
  have hd : 225*u ∣ 225*(v*u) := Nat.mul_dvd_mul_left _ (dvd_mul_left u v)
  exact ⟨h1.trans hd, h2.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hv))⟩

/-- Large sums lift by scaling a subset by five and correcting its residue
with an unscaled subset of {1,3,9}. The two parts are disjoint. -/
theorem liftFive (u : ℕ) (hu : 3 ≤ u) (h : Fills (allowed u) (150*u)) :
    Fills (allowed (5*u)) (150*(5*u)) := by
  intro t ht htop
  by_cases hlo : t ≤ 150*u
  · exact (h t ht hlo).enlarge (allowed_mul 5 (by decide))
  obtain ⟨T, hT, hTle, hTmod⟩ := residue t
  let s := (t - ∑ d ∈ T, d) / 5
  have hs : 68 ≤ s := by unfold s; omega
  have hst : s ≤ 150*u := by unfold s; omega
  obtain ⟨S, hS, es⟩ := h s hs hst
  have hsmall {a : ℕ} (ha : a ∈ T) : a = 1 ∨ a = 3 ∨ a = 9 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hT ha
  have hd : Disjoint (S.image (5 * ·)) T := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    have := hsmall ha'
    omega
  refine ⟨S.image (5 * ·) ∪ T, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hdv,hlt⟩ := hS a ha
      have e : 225 * (5 * u) = 5 * (225 * u) := by omega
      exact ⟨e.symm ▸ Nat.mul_dvd_mul_left 5 hdv, by omega⟩
    · have hvd : v ∣ 225 := by rcases hsmall hv with rfl|rfl|rfl <;> decide
      have := hsmall hv
      exact ⟨hvd.trans (dvd_mul_right 225 _), by omega⟩
  · rw [Finset.sum_union hd, Finset.sum_image (by
      intro a _ b _ he
      change 5 * a = 5 * b at he
      omega)]
    change (∑ d ∈ S, 5 * d) + (∑ d ∈ T, d) = t
    rw [← Finset.mul_sum, es]
    unfold s
    omega

theorem liftPow (u : ℕ) (hu : 3 ≤ u) (h : Fills (allowed u) (150*u)) (j : ℕ) :
    Fills (allowed (5^j*u)) (150*(5^j*u)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact liftFive _ (hu.trans (Nat.le_mul_of_pos_left _ (by positivity))) ih

end OddBlock

namespace OddBlock

/-- The only small sums we use are 6,18,30,42,54 and 66.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h41 : 41 ∣ m) (h43 : 43 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 53 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 53
    · subst d
      exact grow hm hc hd (by decide : 43 < 53) (by decide) (by decide)
        (seedBase h41 h43)
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 41*43*53 ∣ m) (hDense : Dense m)
    (hsig : GoodSigma (225*(5^j*m)))
    (hw : (225*(5^j*m)).Weird)
    (hdef : ∀ d ∈ (225*(5^j*m)).properDivisors, d.Deficient) : False := by
  have hc' : Nat.Coprime 9 (25*(5^j*m)) := Nat.coprime_mul_iff_right.mpr
    ⟨by decide, Nat.coprime_mul_iff_right.mpr
      ⟨(by decide : Nat.Coprime 9 5).pow_right _, hc.of_dvd_left (by decide)⟩⟩
  obtain ⟨E, _, he, hlow, hexc⟩ := sigma_control _ (by positivity) hc' hdef hsig hw
  have ml := Nat.le_of_dvd hm hb
  have h : Reaches (allowed (5^j*m)) E := by
    by_cases small : E < 68
    · obtain ⟨h₄, h₃⟩ := hlow small
      exact ((low small h₃ h₄).enlarge
        ((seedToPool hm).trans (usable hm))).enlarge (allowed_mul (5^j) (show 0 < 5^j by positivity))
    have cover := coverage m hm hc (dvd_trans (by decide) hb) (dvd_trans (by decide) hb)
      hDense m (dvd_refl _) (by omega)
    exact liftPow m (by omega) (cover.enlarge (usable hm) (by omega)) j E (by omega) he
  obtain ⟨S, hs, es⟩ := h
  exact hexc ⟨S, fun {d} hd => Nat.mem_properDivisors.mpr (hs d hd), es⟩

end OddBlock

namespace OddBlock

private lemma fourMean (a b c d : ℕ) : 4^4 * (a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2 * ((4*a*b) * (4*c*d)) := by ring
    _ ≤ 4^2 * ((a+b)^2 * (c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (four_mul_le_sq_add _ _) (four_mul_le_sq_add _ _))
    _ = (4 * (a+b) * (c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (four_mul_le_sq_add _ _) 2
    _ = _ := by ring

private lemma pairMean {a b Q M : ℕ} (e : Q = a*b) (h : Q ≤ M^4) :
    2 * Q ≤ M^2 * (a+b) := by
  have s : 4*Q ≤ (a+b)^2 := by rw [e, ← mul_assoc]; exact four_mul_le_sq_add _ _
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = Q * (4*Q) := by ring
    _ ≤ M^4 * (a+b)^2 := Nat.mul_le_mul h s
    _ = _ := by ring

/-- Exploiting all six pair products gives a stronger estimate than just
the four triple products. Each complementary pair has product xyzw. -/
lemma stronger (x y z w M : ℕ) (h : x*y*z*w ≤ M^4) :
    (M^2+4*M+6)*(x*y*z*w) ≤ M^2*((x+1)*(y+1)*(z+1)*(w+1)) := by
  let Q := x*y*z*w
  let U := x*y*z + x*y*w + x*z*w + y*z*w
  have hu : 4*Q ≤ M*U := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    have h₁ : 4^4 * Q^3 ≤ U^4 := by
      rw [show Q^3 = x*y*z * (x*y*w) * (x*z*w) * (y*z*w) by unfold Q; ring]
      exact fourMean _ _ _ _
    calc
      _ = Q * (4^4 * Q^3) := by ring
      _ ≤ M^4 * U^4 := Nat.mul_le_mul h h₁
      _ = _ := by rw [mul_pow]
  have b₁ := pairMean (a:=x*y) (b:=z*w) (by ac_rfl) h
  have b₂ := pairMean (a:=x*z) (b:=y*w) (by ac_rfl) h
  have b₃ := pairMean (a:=x*w) (b:=y*z) (by ac_rfl) h
  have b₄ := Nat.mul_le_mul_left M hu
  calc
    _ = M^2*Q + M*(4*Q) + (2*Q + 2*Q + 2*Q) := by unfold Q; ring
    _ ≤ M^2*Q + M*(M*U) + (M^2*(x*y+z*w) + M^2*(x*z+y*w) + M^2*(x*w+y*z)) :=
      Nat.add_le_add (Nat.add_le_add_left b₄ _) (Nat.add_le_add (Nat.add_le_add b₁ b₂) b₃)
    _ ≤ _ := by
      apply le_of_le_of_eq (Nat.le_add_right _ (M^2*(x+y+z+w+1)))
      unfold Q U
      ring

end OddBlock

namespace OddBlock

private def ds (k : ℕ) := ∑ i ∈ k.divisors, i

private lemma ds_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ds (a*b) = ds a * ds b := h.sum_divisors_mul

private lemma ds_append {a p : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ds (a*p) = ds a * (p+1) := by
  have h : ds p = p+1 := by
    unfold ds
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]
  exact hc.sum_divisors_mul.trans (congrArg (ds a * ·) h)

private lemma ds_initial :
    ds (225*41^2*43*53^2) = 403*1723*44*2863 := by
  have h : ds 225 = 403 := by
    unfold ds
    rw [show 225 = 3^2*5^2 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^2) (5^2)),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
    decide
  have h₁ : ds (41^2) = 1723 := by
    unfold ds
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 41)]
    decide
  have h₂ : ds (53^2) = 2863 := by
    unfold ds
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 53)]
    decide
  rw [ds_mul (by decide : Nat.Coprime (225*41^2*43) (53^2)),
    ds_append (by decide : Nat.Prime 43) (by decide),
    ds_mul (by decide : Nat.Coprime 225 (41^2)), h, h₁, h₂]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 53 < p) :
    Nat.Coprime (225*41^2*43*53^2) p := by
  have small (q : ℕ) (hq : 0 < q) (hle : q ≤ 53) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq.ne' (by omega) hp).symm
  rw [show 225 = 9*25 by decide]
  repeat rw [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨small _ (by decide) (by decide), small _ (by decide) (by decide)⟩,
    (small 41 (by decide) (by decide)).pow_left _⟩, small _ (by decide) (by decide)⟩,
    (small 53 (by decide) (by decide)).pow_left _⟩

set_option maxHeartbeats 1400000 in
theorem large_case (n B x y z w : ℕ) (hB : B = 61 ∨ B = 73)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h₀ : B < x) (h₂ : x < y) (h₃ : y < z) (h₄ : z < w)
    (hdiv : 225*41^2*43*53^2*B*x*y*z*w ∣ n)
    (hn : 0 < n) (hb : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : 2*n+68 ≤ ∑ d ∈ n.divisors, d := by
  have hbp : B.Prime := by rcases hB with rfl|rfl <;> decide
  let T := 225*41^2*43*53^2*B*x*y*z*w
  have hbig : T ≤ n := Nat.le_of_dvd hn hdiv
  have aux {a p : ℕ} (ha : 0 < a) (hap : a < p) (hp : p.Prime) : a.Coprime p :=
    (Nat.coprime_of_lt_prime ha.ne' hap hp).symm
  have hc {p : ℕ} (h : p.Prime) (hlt : B < p) :
      Nat.Coprime (225*41^2*43*53^2*B) p :=
    Nat.coprime_mul_iff_left.mpr ⟨base_coprime h (by omega), aux hbp.pos hlt h⟩
  have hs : ds T = 403*1723*44*2863*(B+1)*((x+1)*(y+1)*(z+1)*(w+1)) := by
    unfold T
    rw [ds_append hw (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨Nat.coprime_mul_iff_left.mpr ⟨hc hw (by omega), aux hx.pos (by omega) hw⟩,
            aux hy.pos (by omega) hw⟩, aux hz.pos h₄ hw⟩),
        ds_append hz (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨hc hz (by omega), aux hx.pos (by omega) hz⟩, aux hy.pos h₃ hz⟩),
        ds_append hy (Nat.coprime_mul_iff_left.mpr ⟨hc hy (by omega), aux hx.pos h₂ hy⟩),
        ds_append hx (hc hx h₀), ds_append hbp (base_coprime hbp (by omega)), ds_initial]
    ac_rfl
  have hT : T = (225*41^2*43*53^2*B)*(x*y*z*w) := by unfold T; ac_rfl
  have hg : 2*T+68 ≤ ds T := by
    rw [hs, hT]
    rw [hT] at hbig
    have hp : 0 < x*y*z*w :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx.pos hy.pos) hz.pos) hw.pos
    rcases hB with rfl | rfl
    · have := stronger x y z w 138 (by omega)
      omega
    · have := stronger x y z w 132 (by omega)
      omega
  rcases hbig.eq_or_lt with e|lt
  · rw [← e]
    exact hg
  · have h := hd T (Nat.mem_properDivisors.mpr ⟨hdiv,lt⟩)
    unfold Nat.Deficient at h
    unfold ds at hg
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hg
    omega

end OddBlock

namespace OddBlock

/-- Two primes have exact exponent one. The prime from {41,53} gives
a divisor 6 of the divisor sum, while the larger prime gives another 2. -/
theorem congruences (n x y z w L B : ℕ) (hB : B = 61 ∨ B = 73) (hbx : B < x) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h1 : 67 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w)
    (heq : n = 225*41*43*53*B*x*y*z*w*L) (hp : 0 < n) (hs : n < 10^21)
    (hbad : ¬ 41*53 ∣ L) :
    (3 ∣ ∑ d ∈ n.divisors, d) ∧ (4 ∣ ∑ d ∈ n.divisors, d) := by
  have hb : B.Prime := by rcases hB with rfl|rfl <;> decide
  have notAll : ¬ (x ∣ L ∧ y ∣ L ∧ z ∣ L) := by
    rintro ⟨hxL, hyL, hzL⟩
    have hL : 0 < L := Nat.pos_of_ne_zero fun e => by simp [heq, e] at hp
    have hxy := (Nat.coprime_primes hx hy).mpr h2.ne
    have hxyz : Nat.Coprime (x*y) z := Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes hx hz).mpr (by omega), (Nat.coprime_primes hy hz).mpr (by omega)⟩
    have hl := Nat.le_of_dvd hL (hxyz.mul_dvd_of_dvd_of_dvd
      (hxy.mul_dvd_of_dvd_of_dvd hxL hyL) hzL)
    have hy' : 67 ≤ y := h1.trans h2.le
    have hz' : 67 ≤ z := hy'.trans h3.le
    have hw' : 67 ≤ w := hz'.trans h4.le
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*41*43*53*B*67*67*67*67*(67*67*67) := by omega
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hy') hz') hw')
        ((Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz').trans hl)
  obtain ⟨q,t,r,hq,ht,hr,hbq,hqlo,htlo,hrlo,hqw,hqt,hqr,hqL,hxyz⟩ :
      ∃ q t r : ℕ, q.Prime ∧ t.Prime ∧ r.Prime ∧ B < q ∧ 67 ≤ q ∧ 67 ≤ t ∧ 67 ≤ r ∧
        q < w ∧ q ≠ t ∧ q ≠ r ∧ ¬ q ∣ L ∧ x*y*z = q*t*r := by
    by_cases h : x ∣ L
    · by_cases h' : y ∣ L
      · exact ⟨z,x,y,hz,hx,hy,by omega,by omega,h1,by omega,h4,by omega,by omega,
          fun he => notAll ⟨h,h',he⟩, by ac_rfl⟩
      · exact ⟨y,x,z,hy,hx,hz,by omega,by omega,h1,by omega,by omega,by omega,by omega,h',by ac_rfl⟩
    · exact ⟨x,y,z,hx,hy,hz,hbx,h1,by omega,by omega,by omega,by omega,by omega,h,rfl⟩
  let M := 225*41*43*53*B*t*r*w*L
  have hqM : q.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 61) : q.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) hq
    unfold M
    rw [show 225 = 15 * 15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 41 (by decide) (by decide)⟩, small 43 (by decide) (by decide)⟩,
      small 53 (by decide) (by decide)⟩, (Nat.coprime_primes hq hb).mpr (by omega)⟩,
      (Nat.coprime_primes hq ht).mpr hqt⟩, (Nat.coprime_primes hq hr).mpr hqr⟩,
      (Nat.coprime_primes hq hw).mpr hqw.ne⟩, hq.coprime_iff_not_dvd.mpr hqL⟩
  have h6 : 6 ∣ ∑ d ∈ M.divisors, d := by
    obtain ⟨p, R, hpr, hps, h6p, hcp, hpL, hR⟩ :
        ∃ p R : ℕ, p.Prime ∧ p ≤ 61 ∧ 6 ∣ p+1 ∧ p.Coprime R ∧ ¬ p ∣ L ∧
          225*41*43*53*B = p*R := by
      by_cases h : 41 ∣ L
      · have h' : ¬ 53 ∣ L := fun h' => hbad
          ((show Nat.Coprime 41 53 by decide).mul_dvd_of_dvd_of_dvd h h')
        exact ⟨53, 225*41*43*B, by decide, by decide, by decide, by rcases hB with rfl|rfl <;> decide, h', by ac_rfl⟩
      · exact ⟨41, 225*43*53*B, by decide, by decide, by decide, by rcases hB with rfl|rfl <;> decide, h, by ac_rfl⟩
    have hm : M = p*(R*t*r*w*L) := by unfold M; rw [hR]; ac_rfl
    rw [hm]
    apply h6p.trans
    apply sigma_dvd p _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨hcp, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hr).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hw).mpr (by omega)⟩, hpr.coprime_iff_not_dvd.mpr hpL⟩
  have hn : n = q*M := by
    have e : 225*41*43*53*B*x*y*z = 225*41*43*53*B*(x*y*z) := by ac_rfl
    rw [heq, e, hxyz]
    unfold M
    ac_rfl
  have h12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    have hq2 : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
    rw [hn, hqM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hq, add_comm 1]
    exact Nat.mul_dvd_mul hq2 h6
  exact ⟨(show 3 ∣ 12 by decide).trans h12, (show 4 ∣ 12 by decide).trans h12⟩

end OddBlock

namespace OddBlock

def BlockStatement : Prop :=
  ∀ m x y z w L v B : ℕ, (B = 61 ∨ B = 73) → B < x → x.Prime → y.Prime → z.Prime → w.Prime →
  67 ≤ x → x < y → y < z → z < w →
  m = 41*43*53*B*x*y*z*w*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ w) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

def four (B lo : ℕ) : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (53, 1, false), (B, 1, false)] lo 4 (10 ^ 21)

def three (q : ℕ) : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false), (53, 1, false), (61, 1, false), (q, 1, false)] (q+2) 3 (10 ^ 21)

set_option maxHeartbeats 1600000 in
theorem runFour (h : BlockStatement) (B lo : ℕ)
    (hB : B = 61 ∨ B = 73) (hlo : 67 ≤ lo) (hs : B < lo) : four B lo := by
  unfold four
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨a,a'⟩,xs₁,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨b,b'⟩,xs₂,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨c,c'⟩,xs₃,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain ⟨⟨d,d'⟩,xs₄,hd,h₄,rfl⟩ := List.forall₂_cons_left_iff.mp h₃
  obtain ⟨⟨e,e'⟩,xs₅,he,h₅,rfl⟩ := List.forall₂_cons_left_iff.mp h₄
  obtain ⟨⟨f,f'⟩,xs₆,hf,h₆,rfl⟩ := List.forall₂_cons_left_iff.mp h₅
  obtain rfl := List.forall₂_nil_left_iff.mp h₆
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 2 = a' := ha.2.2.2 rfl
  obtain rfl : 5 = b := hb.2.1
  have hb' : 2 ≤ b' := hb.2.2.1
  obtain rfl : 41 = c := hc.2.1
  obtain rfl : 43 = d := hd.2.1
  obtain rfl : 53 = e := he.2.1
  obtain rfl : B = f := hf.2.1
  have hbP : B.Prime := hf.1
  have hbpos := hbP.pos
  obtain ⟨⟨x,i⟩,⟨y,j⟩,⟨z,k⟩,⟨w,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,_⟩ := hys
  let m := 41^c' * (43^d' * (53^e' * (B^f' * (x^i * (y^j * (z^k * w^l))))))
  let L := 41^(c'-1) * 43^(d'-1) * 53^(e'-1) * B^(f'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1)
  have hfac : m = 41*43*53*B*x*y*z*w*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 41 c' hc.2.2.1, splitpow 43 d' hd.2.2.1,
      splitpow 53 e' he.2.2.1, splitpow B f' hf.2.2.1,
      splitpow x i hi, splitpow y j hj, splitpow z k hk, splitpow w l hl]
    ac_rfl
  have hpos : 0 < m := by
    have := hxp.pos
    have := hyp.pos
    have := hzp.pos
    have := hwp.pos
    unfold m
    positivity
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : 41 ≤ p ∧ p ≤ w := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hbP).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hxp).mp (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hyp).mp (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hzp).mp (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hwp).mp (hp.dvd_of_dvd_pow hpm)
      omega
  have hcop : Nat.Coprime 225 m := by
    have small (p : ℕ) (hp : p.Prime) (hlt : p < 41) : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.mpr fun hdv => (Nat.not_le_of_gt hlt) (hsupport p hp hdv).1
    rw [show 225 = 3^2*5^2 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(small 3 (by decide) (by decide)).pow_left 2, (small 5 (by decide) (by decide)).pow_left 2⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have bpow : 5 ^ b' = 5^2 * 5^(b'-2) := by rw [← pow_add, show 2+(b'-2)=b' by omega]
  rw [bpow, Nat.mul_assoc (5^2) (5^(b'-2)),
      ← Nat.mul_assoc (3^2) (5^2), show 3^2*5^2 = 225 by decide]
  exact h m x y z w L (b'-2) B hB (by omega) hxp hyp hzp hwp (hlo.trans hx) (by omega) (by omega) (by omega)
    hfac hpos hcop (fun p hp hdv => (hsupport p hp hdv).2)


theorem runThree (h : BlockStatement) (q : ℕ) (hq : 67 ≤ q) : three q := by
  unfold three
  dsimp only
  intro xs ys hs had
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨a,xs₁,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨b,xs₂,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨c,xs₃,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain ⟨d,xs₄,hd,h₄,rfl⟩ := List.forall₂_cons_left_iff.mp h₃
  obtain ⟨e,xs₅,he,h₅,rfl⟩ := List.forall₂_cons_left_iff.mp h₄
  obtain ⟨f,xs₆,hf,h₆,rfl⟩ := List.forall₂_cons_left_iff.mp h₅
  obtain ⟨⟨x,i⟩,xs₇,hx,h₇,rfl⟩ := List.forall₂_cons_left_iff.mp h₆
  obtain rfl := List.forall₂_nil_left_iff.mp h₇
  obtain rfl : q = x := hx.2.1
  have hp : q.Prime := hx.1
  have ho : Odd q := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  exact runFour h 61 67 (Or.inl rfl) le_rfl (by decide) [a,b,c,d,e,f] ((q,i)::ys)
    ⟨.cons ha (.cons hb (.cons hc (.cons hd (.cons he (.cons hf .nil))))),
      ⟨hq,by dsimp; omega,hp,ho,hx.2.2.1,hys⟩,by simp [hlen]⟩ had

theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 :=
  ⟨runFour h 73 85 (Or.inr rfl) (by decide) (by decide),
    runThree h 67 le_rfl, runThree h 71 (by decide)⟩

end OddBlock

namespace OddBlock

theorem discharge : BlockStatement := by
  intro m x y z w L v B hB hbx hx hy hz hw h1 h2 h3 h4 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*41*43*53*B*x*y*z*w*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! q
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hsize : 225*41*43*53*61*67*67*67*w*(5^v*L) ≤ 225*(5^v*m) := by
    rw [heq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 61 ≤ B)) h1)
        (by omega : 67 ≤ y)) (by omega : 67 ≤ z)))
  have hw' : w ≤ 41*43*53*B := by
    have := Nat.le_mul_of_pos_right (225*41*43*53*61*67*67*67*w) hL
    omega
  have hsig : GoodSigma (225*(5^v*m)) := by
    by_cases hbad : 41*53 ∣ 5^v*L
    · right
      apply large_case _ B x y z w hB hx hy hz hw hbx h2 h3 h4 _ hn hs hd
      rw [heq]
      obtain ⟨k,he'⟩ := hbad
      refine ⟨k, ?_⟩
      rw [he',sq,sq]
      ac_rfl
    · exact Or.inl (congruences _ x y z w (5^v*L) B hB hbx hx hy hz hw h1 h2 h3 h4 heq hn hs hbad)
  have hb : 41*43*53*B ∣ m := by
    refine ⟨x*y*z*w*L, ?_⟩
    rw [he]; ac_rfl
  have hbase : Dense (41*43*53*B) := dense_mul _ B (by decide) (by omega) (by omega) dense_base
  have dense := dense_of _ m (by omega) hbase hb (fun p prime dvd => (hp p prime dvd).trans hw')
  exact no_weird m v hm hc ((dvd_mul_right _ B).trans hb) dense hsig hweird hd

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := OddBlock.wrap OddBlock.discharge
