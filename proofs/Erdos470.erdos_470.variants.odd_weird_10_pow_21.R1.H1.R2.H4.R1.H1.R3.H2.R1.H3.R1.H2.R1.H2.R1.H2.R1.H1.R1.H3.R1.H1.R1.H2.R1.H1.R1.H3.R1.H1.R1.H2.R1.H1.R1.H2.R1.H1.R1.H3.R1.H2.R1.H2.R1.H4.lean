import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
For n = 225m, the eight proper divisors of 225 represent [68,110]
and every smaller positive integer congruent to 6 modulo 12.
The extra divisors 37 and 41 extend the interval to 188. Then we
adjoin eight fresh divisors at each scale d | m, starting at 43.
Each chain step grows by a factor of at most 53. This covers the
abundance excess, which cannot be a subset sum for a weird number.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 43 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 43 ≤ d ∧ d < x ∧ x ≤ 53*d

theorem dense_base : Dense (37*41*43*53) := by
  intro x hx hm
  by_cases h : x ≤ 43 * 37
  · exact ⟨43, by decide, by decide, hx, by omega⟩
  by_cases h' : x ≤ 43 * 37 * 41
  · exact ⟨43 * 37, by decide, by decide, by omega, by omega⟩
  exact ⟨43 * 37 * 41, by decide, by decide, by omega, by omega⟩

theorem dense_mul (M p : ℕ) (hM : 43 ≤ M) (hp : 0 < p) (hle : p ≤ M)
    (h : Dense M) : Dense (M * p) := by
  intro x hx hxm
  by_cases h₁ : x ≤ M
  · obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h x hx h₁
    exact ⟨d,hd.trans (dvd_mul_right M p),hd₀,hd₁,hd₂⟩
  by_cases h₂ : x ≤ 53 * M
  · exact ⟨M,dvd_mul_right M p,hM,by omega,h₂⟩
  have hlo : 53 ≤ (x-1)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hhi : (x-1)/p < M := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h ((x-1)/p+1) (by omega) hhi
  refine ⟨d*p, Nat.mul_dvd_mul_right hd p, ?_, ?_, ?_⟩
  · exact hd₀.trans (Nat.le_mul_of_pos_right _ hp)
  · have := (Nat.le_div_iff_mul_le hp).1 (show d ≤ (x-1)/p by omega)
    omega
  · have hx' : (x-1)/p < 53*d := hd₂
    have := (Nat.div_lt_iff_lt_mul hp).1 hx'
    rw [← Nat.mul_assoc]
    omega

theorem dense_of (m : ℕ) (hb : 37*41*43*53 ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 37*41*43*53) : Dense m := by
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
      exact dense_base
    obtain ⟨p,hp',r,hkr⟩ := Nat.exists_prime_and_dvd hone
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hzero (by rw [hkr,h,Nat.mul_zero]))
    have hrk : r < k := by
      have h₁ := Nat.mul_le_mul_right r hp'.two_le
      omega
    have he : 37*41*43*53*k = 37*41*43*53*r*p := by
      rw [hkr,Nat.mul_comm p r, Nat.mul_assoc (37*41*43*53) r p]
    rw [he] at hp ⊢
    have hpr := hp p hp' (dvd_mul_left p _)
    have hbase : 37*41*43*53 ≤ 37*41*43*53*r := Nat.le_mul_of_pos_right _ hr
    exact dense_mul _ p (by omega) hp'.pos (hpr.trans hbase)
      (ih r hrk (fun q hq hd => hp q hq (hd.trans (dvd_mul_right _ p))))

end OddBlock

namespace OddBlock

theorem sigma_dvd (p m : ℕ) (hp : p.Prime) (hc : p.Coprime m) :
    (p + 1) ∣ ∑ d ∈ (p*m).divisors, d := by
  rw [hc.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm 1]
  exact dvd_mul_right _ _

/-- The excess of a primitive weird multiple of 225 obeys a size bound
and cannot be the sum of a subset of proper divisors. -/
theorem sigma_control (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hdef : ∀ d ∈ (225*m).properDivisors, d.Deficient)
    (h3 : 3 ∣ ∑ d ∈ (225*m).divisors, d)
    (h4 : 4 ∣ ∑ d ∈ (225*m).divisors, d) (hw : (225*m).Weird) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 150*m ∧ E%4 = 2 ∧ 3 ∣ E ∧
      ¬ ∃ S ⊆ (225*m).properDivisors, ∑ d ∈ S, d = E := by
  have ho : ¬ 2 ∣ m := by
    intro h
    exact (show ¬ Nat.Deficient 6 by decide)
      (hdef 6 (Nat.mem_properDivisors.mpr ⟨by omega, by omega⟩))
  have h75 : Nat.Coprime 75 m := hc.of_dvd_left (by decide)
  have hs : 124 * (∑ d ∈ m.divisors, d) < 150*m := by
    have hd := hdef (75*m) (Nat.mem_properDivisors.mpr
      ⟨⟨3, by omega⟩, by omega⟩)
    unfold Nat.Deficient at hd
    rw [← show (∑ d ∈ (75 : ℕ).divisors, d) = 124 by decide +kernel,
      ← h75.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbound : (∑ d ∈ (225*m).divisors, d) < 600*m := by
    rw [hc.sum_divisors_mul, show (∑ d ∈ (225 : ℕ).divisors, d) = 403 by decide +kernel]
    omega
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  let E := (∑ d ∈ (225*m).divisors, d) - 2 * (225*m)
  refine ⟨E, by omega, by omega, by omega, by omega, ?_⟩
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

lemma seedBase {m : ℕ} (h37 : 37 ∣ m) (h41 : 41 ∣ m) : Fills (pool m 41) 188 := by
  have h := seed.addOne (d := 37) (by decide) (by decide)
  have h' := h.addOne (d := 41) (by decide) (by decide)
  refine h'.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|hd
  · exact ⟨41,h41,le_rfl,1,by decide,by decide⟩
  · exact ⟨37,h37,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 41) hd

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

/-- The only small sums we use are 6,18,30,42,54 and 66.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h37 : 37 ∣ m) (h41 : 41 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 43 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 43
    · subst d
      exact grow hm hc hd (by decide : 41 < 43) (by decide) (by decide)
        (seedBase h37 h41)
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

theorem no_weird (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 37*41*43*53 ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 37*41*43*53)
    (h3 : 3 ∣ ∑ d ∈ (225*m).divisors, d)
    (h4 : 4 ∣ ∑ d ∈ (225*m).divisors, d)
    (hw : (225*m).Weird) (hdef : ∀ d ∈ (225*m).properDivisors, d.Deficient) : False := by
  obtain ⟨E, _, he, h₄, h₃, hexc⟩ := sigma_control m hm hc hdef h3 h4 hw
  have ml := Nat.le_of_dvd hm hb
  have h : Reaches (pool m m) E := by
    by_cases small : E < 68
    · exact (low small h₃ h₄).enlarge (seedToPool hm)
    exact coverage m hm hc (dvd_trans (by decide) hb) (dvd_trans (by decide) hb)
      (dense_of m hb hp) m (dvd_refl _) (by omega) E (by omega) (by omega)
  obtain ⟨S, hs, es⟩ := h
  apply hexc
  refine ⟨S, ?_, es⟩
  intro v hv
  obtain ⟨d,hd,hmd,r,hr,rfl⟩ := hs _ hv
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

end OddBlock

namespace OddBlock

private def ds (k : ℕ) := ∑ i ∈ k.divisors, i

private lemma ds_append {a p : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ds (a*p) = ds a * (p+1) := by
  have h : ds p = p+1 := by
    unfold ds
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]
  exact hc.sum_divisors_mul.trans (congrArg (ds a * ·) h)

private lemma ds_initial : ds (225*37*41*43*53) = 403*38*42*44*54 := by
  have h : ds 225 = 403 := by
    unfold ds
    rw [show 225 = 3^2*5^2 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^2) (5^2)),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
    decide
  rw [ds_append (by decide : Nat.Prime 53) (by decide),
    ds_append (by decide : Nat.Prime 43) (by decide),
    ds_append (by decide : Nat.Prime 41) (by decide),
    ds_append (by decide : Nat.Prime 37) (by decide), h]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 133 ≤ p) :
    Nat.Coprime (225*37*41*43*53) p := by
  rw [show 225 = 9*25 by decide]
  repeat rw [Nat.coprime_mul_iff_left]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm

theorem small_case (n x y z w : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h1 : 133 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w)
    (hdiv : 41*53*(225*37*41*43*53*x*y*z*w) ∣ n) (hn : 0 < n) (hb : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hx' : 137 ≤ x := by
    by_contra! h
    exact (show ∀ p ∈ Finset.Icc 133 136, ¬ Nat.Prime p by decide)
      x (Finset.mem_Icc.mpr ⟨h1,by omega⟩) hx
  have hy' : 139 ≤ y := by
    by_contra! h
    apply (by decide : ¬ Nat.Prime 138)
    rwa [show 138 = y by omega]
  have hz' : 140 ≤ z := by omega
  let T := 225*37*41*43*53*x*y*z*w
  have hbig : 41*53*T ≤ n := Nat.le_of_dvd hn hdiv
  have hw' : w ≤ 222 := by
    by_contra! h
    have hlow : 41*53*(225*37*41*43*53*137*139*140*223) ≤ 41*53*T := by
      unfold T
      gcongr <;> omega
    omega
  have ht : 0 < T := by unfold T; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) hx.pos) hy.pos) hz.pos) hw.pos
  have hproper : T ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_left T _) hdiv, by omega⟩
  have hlt : ds T < 2*T := by
    have h := hd T hproper
    unfold Nat.Deficient at h
    unfold ds
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    omega
  have aux {a p : ℕ} (ha : 0 < a) (hap : a < p) (hp : p.Prime) : a.Coprime p :=
    (Nat.coprime_of_lt_prime ha.ne' hap hp).symm
  have hs : ds T = 403*38*42*44*54*(x+1)*(y+1)*(z+1)*(w+1) := by
    unfold T
    rw [ds_append hw (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨Nat.coprime_mul_iff_left.mpr ⟨base_coprime hw (by omega), aux hx.pos (by omega) hw⟩,
            aux hy.pos (by omega) hw⟩, aux hz.pos h4 hw⟩),
        ds_append hz (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨base_coprime hz (by omega), aux hx.pos (by omega) hz⟩, aux hy.pos h3 hz⟩),
        ds_append hy (Nat.coprime_mul_iff_left.mpr ⟨base_coprime hy (by omega), aux hx.pos h2 hy⟩),
        ds_append hx (base_coprime hx h1), ds_initial]
  have hbound : 222^4 * (2*T) ≤ 222^4 * ds T := by
    rw [hs]
    unfold T
    calc
      _ = (222^4 * (2*(225*37*41*43*53))) * x*y*z*w := by ring
      _ ≤ (403*38*42*44*54 * 223^4) * x*y*z*w := by
        exact Nat.mul_le_mul_right w (Nat.mul_le_mul_right z
          (Nat.mul_le_mul_right y (Nat.mul_le_mul_right x (by decide))))
      _ = 403*38*42*44*54 * (223*x)*(223*y)*(223*z)*(223*w) := by ring
      _ ≤ 403*38*42*44*54 * (222*(x+1))*(222*(y+1))*(222*(z+1))*(222*(w+1)) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (by omega)) (by omega)) (by omega)) (by omega)
      _ = _ := by ring
  exact (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_left hlt (by decide))

end OddBlock

namespace OddBlock

/-- Two primes have exact exponent one. The prime from {41,53} gives
a divisor 6 of the divisor sum, while the larger prime gives another 2. -/
theorem congruences (n x y z w L : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h1 : 133 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w)
    (heq : n = 225*37*41*43*53*x*y*z*w*L) (hp : 0 < n) (hs : n < 10^21)
    (hbad : ¬ 41*53 ∣ L) :
    (3 ∣ ∑ d ∈ n.divisors, d) ∧ (4 ∣ ∑ d ∈ n.divisors, d) := by
  have notBoth : ¬ (x ∣ L ∧ y ∣ L) := by
    rintro ⟨hxL, hyL⟩
    have hL : 0 < L := Nat.pos_of_ne_zero fun e => by simp [heq, e] at hp
    have hxy := (Nat.coprime_primes hx hy).mpr h2.ne
    have hxyL := Nat.le_of_dvd hL (hxy.mul_dvd_of_dvd_of_dvd hxL hyL)
    have hy' : 133 ≤ y := h1.trans h2.le
    have hz' : 133 ≤ z := hy'.trans h3.le
    have hw' : 133 ≤ w := hz'.trans h4.le
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*37*41*43*53*133*133*133*133*(133*133) := by decide
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hy') hz') hw')
        ((Nat.mul_le_mul h1 hy').trans hxyL)
  obtain ⟨q, t, hq, ht, hqlo, htlo, hqz, hqt, hqL, hxy⟩ :
      ∃ q t : ℕ, q.Prime ∧ t.Prime ∧ 133 ≤ q ∧ 133 ≤ t ∧ q < z ∧ q ≠ t ∧
        ¬ q ∣ L ∧ x*y = q*t := by
    by_cases h : x ∣ L
    · exact ⟨y, x, hy, hx, by omega, h1, h3, h2.ne', fun h' => notBoth ⟨h,h'⟩, mul_comm _ _⟩
    · exact ⟨x, y, hx, hy, h1, by omega, h2.trans h3, h2.ne, h, rfl⟩
  let M := 225*37*41*43*53*t*z*w*L
  have hqM : q.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 53) : q.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) hq
    unfold M
    rw [show 225 = 15 * 15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 37 (by decide) (by decide)⟩, small 41 (by decide) (by decide)⟩,
      small 43 (by decide) (by decide)⟩, small 53 (by decide) (by decide)⟩,
      (Nat.coprime_primes hq ht).mpr hqt⟩, (Nat.coprime_primes hq hz).mpr hqz.ne⟩,
      (Nat.coprime_primes hq hw).mpr (hqz.trans h4).ne⟩, hq.coprime_iff_not_dvd.mpr hqL⟩
  have h6 : 6 ∣ ∑ d ∈ M.divisors, d := by
    obtain ⟨p, R, hpr, hps, h6p, hcp, hpL, hR⟩ :
        ∃ p R : ℕ, p.Prime ∧ p ≤ 53 ∧ 6 ∣ p+1 ∧ p.Coprime R ∧ ¬ p ∣ L ∧
          225*37*41*43*53 = p*R := by
      by_cases h : 41 ∣ L
      · have h' : ¬ 53 ∣ L := fun h' => hbad
          ((show Nat.Coprime 41 53 by decide).mul_dvd_of_dvd_of_dvd h h')
        exact ⟨53, 225*37*41*43, by decide, by decide, by decide, by decide, h', by decide⟩
      · exact ⟨41, 225*37*43*53, by decide, by decide, by decide, by decide, h, by decide⟩
    have hm : M = p*(R*t*z*w*L) := by unfold M; rw [hR]; ac_rfl
    rw [hm]
    apply h6p.trans
    apply sigma_dvd p _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨hcp, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hz).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hw).mpr (by omega)⟩, hpr.coprime_iff_not_dvd.mpr hpL⟩
  have hn : n = q*M := by
    rw [heq, mul_assoc (225*37*41*43*53) x y, hxy]
    unfold M
    ac_rfl
  have h12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    have hq2 : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
    rw [hn, hqM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hq, add_comm 1]
    exact Nat.mul_dvd_mul hq2 h6
  exact ⟨(show 3 ∣ 12 by decide).trans h12, (show 4 ∣ 12 by decide).trans h12⟩

end OddBlock

-- Original target for isolated testing.

namespace OddBlock

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w L : ℕ, x.Prime → y.Prime → z.Prime → w.Prime →
  133 ≤ x → x < y → y < z → z < w →
  m = 37*41*43*53*x*y*z*w*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ w) →
  225*m < 10^21 → (225*m).Weird → (∀ d ∈ (225*m).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4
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
  obtain rfl : 2 = b' := hb.2.2.2 rfl
  obtain rfl : 37 = c := hc.2.1
  obtain rfl : 41 = d := hd.2.1
  obtain rfl : 43 = e := he.2.1
  obtain rfl : 53 = f := hf.2.1
  obtain ⟨⟨x,i⟩,⟨y,j⟩,⟨z,k⟩,⟨w,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,_⟩ := hys
  let m := 37^c' * (41^d' * (43^e' * (53^f' * (x^i * (y^j * (z^k * w^l))))))
  let L := 37^(c'-1) * 41^(d'-1) * 43^(e'-1) * 53^(f'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1)
  have hfac : m = 37*41*43*53*x*y*z*w*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 37 c' hc.2.2.1, splitpow 41 d' hd.2.2.1,
      splitpow 43 e' he.2.2.1, splitpow 53 f' hf.2.2.1,
      splitpow x i hi, splitpow y j hj, splitpow z k hk, splitpow w l hl]
    ac_rfl
  have hpos : 0 < m := by
    have := hxp.pos
    have := hyp.pos
    have := hzp.pos
    have := hwp.pos
    unfold m
    positivity
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : 37 ≤ p ∧ p ≤ w := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53)).mp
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
    have small (p : ℕ) (hp : p.Prime) (hlt : p < 37) : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.mpr fun hdv => (Nat.not_le_of_gt hlt) (hsupport p hp hdv).1
    rw [show 225 = 3^2*5^2 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(small 3 (by decide) (by decide)).pow_left 2, (small 5 (by decide) (by decide)).pow_left 2⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  rw [← Nat.mul_assoc (3^2) (5^2), show 3^2*5^2 = 225 by decide]
  exact h m x y z w L hxp hyp hzp hwp hx (by omega) (by omega) (by omega)
    hfac hpos hcop (fun p hp hdv => (hsupport p hp hdv).2)
-- END WRAP

end OddBlock

namespace OddBlock
theorem discharge : BlockStatement := by
  intro m x y z w L hx hy hz hw h1 h2 h3 h4 he hm hc hp hs hweird hd
  have hn : 0 < 225*m := by omega
  have heq : 225*m = 225*37*41*43*53*x*y*z*w*L := by rw [he]; ac_rfl
  have hbad : ¬ 41*53 ∣ L := by
    intro h
    apply small_case (225*m) x y z w hx hy hz hw h1 h2 h3 h4 _ hn hs hd
    rw [heq, mul_comm (41*53)]
    exact Nat.mul_dvd_mul_left _ h
  obtain ⟨hσ3,hσ4⟩ := congruences (225*m) x y z w L hx hy hz hw h1 h2 h3 h4 heq hn hs hbad
  have hb : 37*41*43*53 ∣ m := by
    refine ⟨x*y*z*w*L, ?_⟩
    rw [he]; ac_rfl
  have hL : 1 ≤ L := by
    by_contra! q
    have hl : L = 0 := by omega
    rw [hl, mul_zero] at he
    omega
  have hsize : 225*37*41*43*53*133*133*133*w*1 ≤ 225*m := by
    rw [heq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ h1) (by omega : 133 ≤ y)) (by omega : 133 ≤ z))) hL
  have hw' : w ≤ 37*41*43*53 := by omega
  exact no_weird m hm hc hb (fun p prime dvd => (hp p prime dvd).trans hw') hσ3 hσ4 hweird hd

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := OddBlock.wrap OddBlock.discharge
