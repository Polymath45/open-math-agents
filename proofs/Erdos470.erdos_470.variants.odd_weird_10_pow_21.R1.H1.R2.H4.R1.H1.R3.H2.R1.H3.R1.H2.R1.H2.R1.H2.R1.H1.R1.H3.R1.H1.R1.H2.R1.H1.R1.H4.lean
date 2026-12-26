import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
A stronger statement for all seven-prime tails starting at 43 after 31.
The first four primes set the two coefficients in a linear equation
for five primes. Congruences and divisor tests eliminate the two
exceptional excesses, while interval sums handle every other excess.
-/

namespace OddBlock

def Dense (b m : ℕ) : Prop :=
  ∀ x : ℕ, b < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ b ≤ d ∧ d < x ∧ x ≤ 80*d

theorem dense_mul {b : ℕ} (limit : b ≤ 80) (M p : ℕ) (hM : b ≤ M) (hp : 0 < p) (hle : p ≤ M)
    (h : Dense b M) : Dense b (M * p) := by
  intro x hx hxm
  by_cases h₁ : x ≤ M
  · obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h x hx h₁
    exact ⟨d,hd.trans (dvd_mul_right M p),hd₀,hd₁,hd₂⟩
  by_cases h₂ : x ≤ 80 * M
  · exact ⟨M,dvd_mul_right M p,hM,by omega,h₂⟩
  have hlo : 80 ≤ (x-1)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hhi : (x-1)/p < M := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h ((x-1)/p+1) (by omega) hhi
  refine ⟨d*p, Nat.mul_dvd_mul_right hd p, ?_, ?_, ?_⟩
  · exact hd₀.trans (Nat.le_mul_of_pos_right _ hp)
  · have := (Nat.le_div_iff_mul_le hp).1 (show d ≤ (x-1)/p by omega)
    omega
  · have hx' : (x-1)/p < 80*d := hd₂
    have := (Nat.div_lt_iff_lt_mul hp).1 hx'
    rw [← Nat.mul_assoc]
    omega

theorem dense_of {b : ℕ} (limit : b ≤ 80) (m A : ℕ) (ha : b ≤ A) (had : Dense b A) (hb : A ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ A) : Dense b m := by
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
      exact had
    obtain ⟨p,hp',r,hkr⟩ := Nat.exists_prime_and_dvd hone
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hzero (by rw [hkr,h,Nat.mul_zero]))
    have hrk : r < k := by
      have h₁ := Nat.mul_le_mul_right r hp'.two_le
      omega
    have he : A*k = A*r*p := by
      rw [hkr,Nat.mul_comm p r, Nat.mul_assoc (A) r p]
    rw [he] at hp ⊢
    have hpr := hp p hp' (dvd_mul_left p _)
    have hbase : A ≤ A*r := Nat.le_mul_of_pos_right _ hr
    exact dense_mul limit _ p (by omega) hp'.pos (hpr.trans hbase)
      (ih r hrk (fun q hq hd => hp q hq (hd.trans (dvd_mul_right _ p))))

end OddBlock

namespace OddBlock

theorem sigma_dvd (p m : ℕ) (hp : p.Prime) (hc : p.Coprime m) :
    (p + 1) ∣ ∑ d ∈ (p*m).divisors, d := by
  rw [hc.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm 1]
  exact dvd_mul_right _ _

def GoodSigma (n : ℕ) : Prop :=
  let s := ∑ d ∈ n.divisors, d
  4 ∣ s ∧ s ≠ 2*n+2 ∧ s ≠ 2*n+22

lemma good12 (n : ℕ) (hn : 3 ∣ n) (hs : 12 ∣ ∑ d ∈ n.divisors, d) :
    GoodSigma n := by
  unfold GoodSigma
  dsimp only
  omega

/-- The excess of a primitive weird multiple of 225 obeys a size bound
and cannot be the sum of a subset of proper divisors. -/
theorem sigma_control (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 9 (25*m))
    (hdef : ∀ d ∈ (225*m).properDivisors, d.Deficient)
    (hsig : GoodSigma (225*m)) (hw : (225*m).Weird) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 150*m ∧ E%4 = 2 ∧ (E ≠ 2 ∧ E ≠ 22) ∧
      ¬ ∃ S ⊆ (225*m).properDivisors, ∑ d ∈ S, d = E := by
  unfold GoodSigma at hsig
  dsimp only at hsig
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

lemma low {t : ℕ} (h : t < 68) (hex : t ≠ 2 ∧ t ≠ 22) (h4 : t % 4 = 2) :
    Reaches (↑digits : Set ℕ) t := by
  have hs : t = 6 ∨ t = 10 ∨ t = 14 ∨ t = 18 ∨ t = 26 ∨ t = 30 ∨ t = 34 ∨ t = 38 ∨ t = 42 ∨ t = 46 ∨ t = 50 ∨ t = 54 ∨ t = 58 ∨ t = 62 ∨ t = 66 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{1, 9}, by decide, by decide⟩
  · exact ⟨{5, 9}, by decide, by decide⟩
  · exact ⟨{3, 15}, by decide, by decide⟩
  · exact ⟨{1, 25}, by decide, by decide⟩
  · exact ⟨{5, 25}, by decide, by decide⟩
  · exact ⟨{9, 25}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 25}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 25}, by decide, by decide⟩
  · exact ⟨{1, 45}, by decide, by decide⟩
  · exact ⟨{5, 45}, by decide, by decide⟩
  · exact ⟨{9, 45}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 45}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 45}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 45}, by decide, by decide⟩

lemma seedToPool {m x : ℕ} (hx : 1 ≤ x) : (↑digits : Set ℕ) ⊆ pool m x := by
  intro v hv
  exact ⟨1, one_dvd _, hx, v, hv, (Nat.mul_one v).symm⟩


set_option maxHeartbeats 2200000 in
lemma seedNext : Fills (insert (3*31) (insert (1*31) (↑digits : Set ℕ))) 234 := by
  have h := seed.addOne (d := 1*31) (by decide) (by decide)
  intro t ht hu
  by_cases h0 : t ≤ 141
  · exact (h t ht h0).enlarge (Set.subset_insert _ _)
  by_cases h1 : 161 ≤ t
  · obtain ⟨S,hs,he⟩ := h (t-3*31) (by omega) (by omega)
    have hn : 3*31 ∉ S := fun e => (by decide : 3*31 ∉ (insert (1*31) (↑digits : Set ℕ))) (hs _ e)
    refine ⟨insert (3*31) S,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|e
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hs _ e)
    rw [Finset.sum_insert hn, he]
    omega
  have hl : 142 ≤ t := by omega
  have hu' : t ≤ 160 := by omega
  interval_cases t
  · exact ⟨{1, 3, 45, 93}, by decide, by decide⟩
  · exact ⟨{5, 45, 93}, by decide, by decide⟩
  · exact ⟨{1, 5, 45, 93}, by decide, by decide⟩
  · exact ⟨{25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{9, 45, 93}, by decide, by decide⟩
  · exact ⟨{1, 9, 45, 93}, by decide, by decide⟩
  · exact ⟨{25, 31, 93}, by decide, by decide⟩
  · exact ⟨{1, 25, 31, 93}, by decide, by decide⟩
  · exact ⟨{45, 75, 31}, by decide, by decide⟩
  · exact ⟨{1, 45, 75, 31}, by decide, by decide⟩
  · exact ⟨{15, 45, 93}, by decide, by decide⟩
  · exact ⟨{1, 15, 45, 93}, by decide, by decide⟩
  · exact ⟨{1, 3, 45, 75, 31}, by decide, by decide⟩
  · exact ⟨{3, 15, 45, 93}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 45, 93}, by decide, by decide⟩
  · exact ⟨{5, 15, 45, 93}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 45, 93}, by decide, by decide⟩
  · exact ⟨{9, 45, 75, 31}, by decide, by decide⟩

lemma seedBase {m : ℕ} (da : 31 ∣ m) :
    Fills (pool m 31) (110+178*31) := by
  have h2 := seedNext
  have h3 := h2.addOne (d := 5*31) (by decide) (by decide)
  have h4 := h3.addOne (d := 9*31) (by decide) (by decide)
  have h5 := h4.addOne (d := 15*31) (by decide) (by decide)
  have h6 := h5.addOne (d := 25*31) (by decide) (by decide)
  have h7 := h6.addOne (d := 45*31) (by decide) (by decide)
  have h8 := h7.addOne (d := 75*31) (by decide) (by decide)
  refine h8.enlarge ?_ (by decide)
  intro d hd
  simp only [Set.mem_insert_iff] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨31,da,le_rfl,75,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,45,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,25,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,15,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,9,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,5,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,3,by decide,rfl⟩
  · exact ⟨31,da,le_rfl,1,by decide,rfl⟩
  · exact seedToPool (by decide : 1 ≤ 31) hd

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

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage {b : ℕ} (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hstart : Fills (pool m b) (110+178*b)) (dense : Dense b m)
    (d : ℕ) (hd : d ∣ m) (hl : b ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = b
    · subst d
      exact hstart
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (b m j : ℕ) (hl : 31 ≤ b) (hstart : Fills (pool m b) (110+178*b)) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : b ∣ m)
    (dense : Dense b m)
    (hsig : GoodSigma (225*(5^j*m)))
    (hw : (225*(5^j*m)).Weird)
    (hdef : ∀ d ∈ (225*(5^j*m)).properDivisors, d.Deficient) : False := by
  have hc' : Nat.Coprime 9 (25*(5^j*m)) := Nat.coprime_mul_iff_right.mpr
    ⟨by decide, Nat.coprime_mul_iff_right.mpr
      ⟨(by decide : Nat.Coprime 9 5).pow_right _, hc.of_dvd_left (by decide)⟩⟩
  obtain ⟨E, _, he, h₄, h₃, hexc⟩ := sigma_control _ (by positivity) hc' hdef hsig hw
  have ml := Nat.le_of_dvd hm hb
  have h : Reaches (allowed (5^j*m)) E := by
    by_cases small : E < 68
    · exact ((low small h₃ h₄).enlarge
        ((seedToPool hm).trans (usable hm))).enlarge (allowed_mul (5^j) (show 0 < 5^j by positivity))
    have cover := coverage m hm hc hstart
      dense m (dvd_refl _) (by omega)
    exact liftPow m (by omega) (cover.enlarge (usable hm) (by omega)) j E (by omega) he
  obtain ⟨S, hs, es⟩ := h
  exact hexc ⟨S, fun {d} hd => Nat.mem_properDivisors.mpr (hs d hd), es⟩

end OddBlock

namespace OddBlock

def ds (k : ℕ) := ∑ i ∈ k.divisors, i
def pp (p i : ℕ) := p^(i+1)
def base (v : ℕ) := 9*5^(v+2)
def Ratio (s n c d : ℕ) := s*d ≤ n*c

lemma Ratio.mul {s n c d t m a b : ℕ} (h : Ratio s n c d) (g : Ratio t m a b) :
    Ratio (s*t) (n*m) (c*a) (d*b) := by
  unfold Ratio at *
  calc
    _ = (s*d)*(t*b) := by ac_rfl
    _ ≤ (n*c)*(m*a) := Nat.mul_le_mul h g
    _ = _ := by ac_rfl

theorem Ratio.finish {s n c d : ℕ} (h : Ratio s n c d) (hs : 2*n < s)
    (hi : c ≤ 2*d) (hd : 0 < d) : False := by
  apply (Nat.mul_lt_mul_of_pos_right hs hd).not_ge
  calc
    _ ≤ n*c := h
    _ ≤ n*(2*d) := Nat.mul_le_mul_left _ hi
    _ = _ := by ac_rfl

theorem pow_ratio (p k r : ℕ) (hp : p.Prime) (h : r ≤ p) :
    Ratio (ds (p^k)) (p^k) r (r-1) := by
  unfold Ratio ds
  rw [Nat.sum_divisors_prime_pow hp]
  have h1 := geom_sum_mul_of_one_le (show 1 ≤ p from hp.pos) (k+1)
  have h2 : p*(r-1) ≤ r*(p-1) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm p r,mul_one,mul_one]
    omega
  apply Nat.le_of_mul_le_mul_right _ (by have := hp.two_le;omega : 0 < p-1)
  calc
    _ = ((∑ i ∈ Finset.range (k+1), p^i)*(p-1))*(r-1) := by ac_rfl
    _ ≤ (p^k*p)*(r-1) := Nat.mul_le_mul_right _ (by rw [h1,pow_succ];omega)
    _ = p^k*(p*(r-1)) := by ac_rfl
    _ ≤ p^k*(r*(p-1)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ac_rfl

lemma pp_ratio {p : ℕ} (hp : p.Prime) (i r : ℕ) (h : r ≤ p) :
    Ratio (ds (pp p i)) (pp p i) r (r-1) := pow_ratio p _ _ hp h

lemma base_ratio (v : ℕ) : Ratio (ds (base v)) (base v) (13*5) (9*4) := by
  have cp : Nat.Coprime 9 (5^(v+2)) := (by decide : Nat.Coprime 9 5).pow_right _
  have he : ds (base v) = ds 9*ds (5^(v+2)) := cp.sum_divisors_mul
  rw [he]
  exact Ratio.mul (show Ratio (ds 9) 9 13 9 by unfold Ratio ds; decide) (pow_ratio _ _ _ (by decide : Nat.Prime 5) (le_refl _))

lemma base_zero : Ratio (ds (base 0)) (base 0) (13*31) (9*25) := by
  change Ratio (ds 225) 225 (13*31) (9*25)
  unfold Ratio ds
  decide

end OddBlock

namespace OddBlock

structure Row where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  u : ℕ
  q : ℕ
  c : ℕ
  d : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  g : ℕ
  v : ℕ
  ap : Nat.Prime a
  bp : Nat.Prime b
  xp : Nat.Prime x
  yp : Nat.Prime y
  zp : Nat.Prime z
  wp : Nat.Prime w
  up : Nat.Prime u
  qp : Nat.Prime q
  h0 : 31 ≤ a
  h1 : a < b
  h2 : b < x
  h3 : x < y
  h4 : y < z
  h5 : z < w
  h6 : w < u
  h7 : u < q

namespace Row
variable (r : Row)

def m := pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l*pp r.u r.t*pp r.q r.g
def wgt := r.a^r.c*r.b^r.d*r.x^r.i*r.y^r.j*r.z^r.k*r.w^r.l*r.u^r.t*r.q^r.g
def count := r.c+r.d+r.i+r.j+r.k+r.l+r.t+r.g
def n := base r.v*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l*pp r.u r.t*pp r.q r.g
def sig := ds (base r.v)*ds (pp r.a r.c)*ds (pp r.b r.d)*ds (pp r.x r.i)*ds (pp r.y r.j)*ds (pp r.z r.k)*ds (pp r.w r.l)*ds (pp r.u r.t)*ds (pp r.q r.g)
def P := r.a*r.b*r.x*r.y*r.z*r.w*r.u*r.q

lemma expand : r.n = 225*(5^r.v*r.m) := by
  unfold n base m
  rw [pow_add]
  ring

lemma unfold_m : r.m = r.P*r.wgt := by
  unfold m P wgt pp
  simp only [pow_succ]
  ac_rfl

lemma form : r.n = 225*r.P*(5^r.v*r.wgt) := by
  rw [expand, unfold_m]
  ac_rfl

lemma mpos : 0 < r.m := by
  have := r.ap.pos
  have := r.bp.pos
  have := r.xp.pos
  have := r.yp.pos
  have := r.zp.pos
  have := r.wp.pos
  have := r.up.pos
  have := r.qp.pos
  unfold m pp; positivity

lemma support (p : ℕ) (hp : p.Prime) (hd : p ∣ r.m) :
    p = r.a ∨ p = r.b ∨ p = r.x ∨ p = r.y ∨ p = r.z ∨ p = r.w ∨ p = r.u ∨ p = r.q := by
  simp only [m, pp, hp.dvd_mul] at hd
  rcases hd with ((((((e|e)|e)|e)|e)|e)|e)|e
  · have := (Nat.prime_dvd_prime_iff_eq hp r.ap).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.bp).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.xp).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.yp).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.zp).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.wp).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.up).mp (hp.dvd_of_dvd_pow e)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp r.qp).mp (hp.dvd_of_dvd_pow e)
    omega

lemma cop225 : Nat.Coprime 225 r.m := by
  have helper (p : ℕ) (hp : p.Prime) (hl : 31 ≤ p) (e : ℕ) : Nat.Coprime 225 (pp p e) := by
    have cp : Nat.Coprime p 15 := Nat.coprime_of_lt_prime (by decide) (by omega) hp
    exact (Nat.coprime_mul_iff_left.mpr ⟨cp.symm,cp.symm⟩ : Nat.Coprime (15*15) p).pow_right _
  simp only [m, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (helper _ r.ap r.h0 _) (helper _ r.bp (le_trans r.h0 (le_of_lt r.h1)) _)) (helper _ r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (helper _ r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (helper _ r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (helper _ r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (helper _ r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (helper _ r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))

lemma cop_base (p : ℕ) (hp : p.Prime) (hl : 31 ≤ p) : Nat.Coprime (base r.v) p := by
  have c (d : ℕ) (hd : d ≠ 0) (hlt : d < p) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd hlt hp).symm
  exact Nat.coprime_mul_iff_left.mpr ⟨c 9 (by decide) (by omega), (c 5 (by decide) (by omega)).pow_left _⟩

lemma factor {A p e : ℕ} (h : Nat.Coprime A p) :
    ds (A*pp p e) = ds A * ds (pp p e) := (h.pow_right _).sum_divisors_mul

set_option maxHeartbeats 2400000 in
theorem ds_eq : ds r.n = r.sig := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have ca := r.cop_base _ r.ap r.h0
  have cb : Nat.Coprime (base r.v*pp r.a r.c) r.b := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (r.cop_base _ r.bp (by omega)) (((Nat.coprime_primes r.ap r.bp).mpr (by omega)).pow_left _))
  have cx : Nat.Coprime (base r.v*pp r.a r.c*pp r.b r.d) r.x := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (r.cop_base _ r.xp (by omega)) (((Nat.coprime_primes r.ap r.xp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.xp).mpr (by omega)).pow_left _))
  have cy : Nat.Coprime (base r.v*pp r.a r.c*pp r.b r.d*pp r.x r.i) r.y := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (r.cop_base _ r.yp (by omega)) (((Nat.coprime_primes r.ap r.yp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.yp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.yp).mpr (by omega)).pow_left _))
  have cz : Nat.Coprime (base r.v*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j) r.z := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (r.cop_base _ r.zp (by omega)) (((Nat.coprime_primes r.ap r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.zp).mpr (by omega)).pow_left _))
  have cw : Nat.Coprime (base r.v*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k) r.w := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (r.cop_base _ r.wp (by omega)) (((Nat.coprime_primes r.ap r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.wp).mpr (by omega)).pow_left _))
  have cu : Nat.Coprime (base r.v*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l) r.u := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (r.cop_base _ r.up (by omega)) (((Nat.coprime_primes r.ap r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.wp r.up).mpr (by omega)).pow_left _))
  have cq : Nat.Coprime (base r.v*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l*pp r.u r.t) r.q := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (r.cop_base _ r.qp (by omega)) (((Nat.coprime_primes r.ap r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.wp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.up r.qp).mpr (by omega)).pow_left _))
  unfold n sig
  rw [factor cq, factor cu, factor cw, factor cz, factor cy, factor cx, factor cb, factor ca]

lemma wgt_lb : 31^r.count ≤ r.wgt := by
  unfold count wgt
  simp only [pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left r.h0 _) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt r.h1)) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))


lemma lower : 37 ≤ r.b ∧ 41 ≤ r.x ∧ 43 ≤ r.y ∧ 47 ≤ r.z ∧
    53 ≤ r.w ∧ 59 ≤ r.u ∧ 61 ≤ r.q := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have lb : 37 ≤ r.b := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 32 36, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.bp
  have lx : 41 ≤ r.x := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 38 40, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.xp
  have ly : 43 ≤ r.y := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 42 42, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.yp
  have lz : 47 ≤ r.z := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 44 46, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.zp
  have lw : 53 ≤ r.w := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 48 52, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.wp
  have lu : 59 ≤ r.u := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 54 58, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.up
  have lq : 61 ≤ r.q := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 60 60, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.qp
  exact ⟨lb,lx,ly,lz,lw,lu,lq⟩

lemma small (hb : r.n < 10^21) : 5^r.v*r.wgt < 246000 := by
  obtain ⟨lb,lx,ly,lz,lw,lu,lq⟩ := r.lower
  have h0 := r.h0
  by_contra! h
  apply hb.not_ge
  rw [form]
  have lo : 31*37*41*43*47*53*59*61 ≤ r.P :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 lb) lx) ly) lz) lw) lu) lq)
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 225 lo) h)

lemma size (hb : r.n < 10^21) : r.count ≤ 3 := by
  by_contra! h
  apply (r.small hb).not_ge
  have ww := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 31) h) r.wgt_lb
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.one_le_pow r.v 5 (by decide)) ww)

end Row
end OddBlock

namespace OddBlock

namespace Row
variable (r : Row)

lemma start_dense (ha : r.a=31) (hb : r.b ≤ 83) : Dense 31 (r.a*r.b) := by
  intro i hi hj
  have := r.h1
  by_cases h : i ≤ 80*31
  · refine ⟨31,?_,le_rfl,hi,h⟩
    rw [ha]
    exact dvd_mul_right _ _
  exact ⟨r.b, dvd_mul_left _ _, by omega, by omega, hj.trans (Nat.mul_le_mul_right _ (by omega))⟩

set_option maxHeartbeats 1800000 in
lemma tail_dense (hb : r.n < 10^21) (la : r.a = 31) (lb : r.b ≤ 83) :
    Dense 31 r.m := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have hp : 1 ≤ 5^r.v*r.wgt := Nat.mul_pos (by positivity) (lt_of_lt_of_le (by positivity) r.wgt_lb)
  have upx : r.x ≤ 961 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 31 ≤ r.a) (by omega : 31 ≤ r.b)) (by omega : 961 ≤ r.x)) (by omega : 961 ≤ r.y)) (by omega : 961 ≤ r.z)) (by omega : 961 ≤ r.w)) (by omega : 961 ≤ r.u)) (by omega : 961 ≤ r.q))) hp)
  have upy : r.y ≤ 29791 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 31 ≤ r.a) (by omega : 31 ≤ r.b)) (by omega : 31 ≤ r.x)) (by omega : 29791 ≤ r.y)) (by omega : 29791 ≤ r.z)) (by omega : 29791 ≤ r.w)) (by omega : 29791 ≤ r.u)) (by omega : 29791 ≤ r.q))) hp)
  have upz : r.z ≤ 923521 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 31 ≤ r.a) (by omega : 31 ≤ r.b)) (by omega : 31 ≤ r.x)) (by omega : 31 ≤ r.y)) (by omega : 923521 ≤ r.z)) (by omega : 923521 ≤ r.w)) (by omega : 923521 ≤ r.u)) (by omega : 923521 ≤ r.q))) hp)
  have upw : r.w ≤ 28629151 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 31 ≤ r.a) (by omega : 31 ≤ r.b)) (by omega : 31 ≤ r.x)) (by omega : 31 ≤ r.y)) (by omega : 31 ≤ r.z)) (by omega : 28629151 ≤ r.w)) (by omega : 28629151 ≤ r.u)) (by omega : 28629151 ≤ r.q))) hp)
  have upq : r.q ≤ 887503681 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 31 ≤ r.a) (by omega : 31 ≤ r.b)) (by omega : 31 ≤ r.x)) (by omega : 31 ≤ r.y)) (by omega : 31 ≤ r.z)) (by omega : 31 ≤ r.w)) (by omega : 31 ≤ r.u)) (by omega : 887503681 ≤ r.q))) hp)
  have lim : 31 ≤ 80 := by decide
  have hb0 : 31 ≤ r.a*r.b := h0.trans (Nat.le_mul_of_pos_right _ r.bp.pos)
  have pre2 := Nat.mul_le_mul h0 (by omega : 31 ≤ r.b)
  have pre3 := Nat.mul_le_mul pre2 (by omega : 31 ≤ r.x)
  have pre4 := Nat.mul_le_mul pre3 (by omega : 31 ≤ r.y)
  have pre5 := Nat.mul_le_mul pre4 (by omega : 31 ≤ r.z)
  have pre6 := Nat.mul_le_mul pre5 (by omega : 31 ≤ r.w)
  have hb1 := hb0.trans (Nat.le_mul_of_pos_right _ r.xp.pos)
  have hb2 := hb1.trans (Nat.le_mul_of_pos_right _ r.yp.pos)
  have hb3 := hb2.trans (Nat.le_mul_of_pos_right _ r.zp.pos)
  have dx := dense_mul lim _ _ hb0 r.xp.pos (upx.trans pre2) (r.start_dense la lb)
  have dy := dense_mul lim _ _ hb1 r.yp.pos (upy.trans pre3) dx
  have dz := dense_mul lim _ _ hb2 r.zp.pos (upz.trans pre4) dy
  have hb4 := hb3.trans (Nat.le_mul_of_pos_right _ r.wp.pos)
  have dw := dense_mul lim _ _ hb3 r.wp.pos (upw.trans pre5) dz
  refine dense_of lim r.m _ hb4 dw ?_ ?_
  · rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.u*r.q, by unfold P; ac_rfl⟩ _
  · intro p pr hd
    have hs := r.support p pr hd
    exact le_trans (by omega : p ≤ r.q) (upq.trans pre6)


end Row
end OddBlock

namespace OddBlock

lemma singleton (p : ℕ) (hp : p.Prime) : ds (pp p 0) = p+1 := by
  unfold pp ds
  rw [show p^(0+1) = p by simp, Nat.sum_divisors_eq_sum_properDivisors_add_self,
     Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm]

lemma square (p : ℕ) (hp : p.Prime) : ds (pp p 1) = p*p+p+1 := by
  unfold pp ds
  rw [Nat.sum_divisors_prime_pow hp,show 1+1+1=3 by decide]
  simp [Finset.sum_range_succ]; ring

lemma weight_pow (p i : ℕ) (hp : p.Prime) (hl : 31 ≤ p) : 2^(1-i) ∣ ds (pp p i) := by
  cases i with
  | zero =>
    rw [singleton p hp]
    have := hp.eq_two_or_odd
    simp only [Nat.sub_zero,pow_one]
    omega
  | succ i => simp

namespace Row
variable (r : Row)

theorem four (h : r.count ≤ 3) : 4 ∣ r.sig := by
  have e := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (weight_pow _ r.c r.ap r.h0) (weight_pow _ r.d r.bp (le_trans r.h0 (le_of_lt r.h1)))) (weight_pow _ r.i r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))))) (weight_pow _ r.j r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))))) (weight_pow _ r.k r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))))) (weight_pow _ r.l r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))))) (weight_pow _ r.t r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))))) (weight_pow _ r.g r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7)))))
  have c : 2 ≤ (1-r.c)+(1-r.d)+(1-r.i)+(1-r.j)+(1-r.k)+(1-r.l)+(1-r.t)+(1-r.g) := by
    unfold count at h;omega
  have f : 4 ∣ 2^(1-r.c)*2^(1-r.d)*2^(1-r.i)*2^(1-r.j)*2^(1-r.k)*2^(1-r.l)*2^(1-r.t)*2^(1-r.g) := by
    simp only [← pow_add]
    exact pow_dvd_pow 2 c
  have v := dvd_mul_of_dvd_right (f.trans e) (ds (base r.v))
  simp only [← Nat.mul_assoc] at v
  exact v


end Row
end OddBlock

namespace OddBlock

namespace Row
variable (r : Row)

lemma next_lb {p : ℕ} (hp : p.Prime) (x y : ℕ)
    (hl : x ≤ p) (gap : ∀ a ∈ Finset.Icc x (y-1), ¬ Nat.Prime a) : y ≤ p := by
  by_contra! h
  exact gap p (Finset.mem_Icc.mpr (by omega)) hp

theorem bound_sum (ab : r.n.Abundant) {c d : ℕ}
    (hb : Ratio (ds (base r.v)) (base r.v) c d)
    (ba bb bx by0 bz bw bu bq : ℕ)
    (la : ba ≤ r.a)
    (lb : bb ≤ r.b)
    (lx : bx ≤ r.x)
    (ly : by0 ≤ r.y)
    (lz : bz ≤ r.z)
    (lw : bw ≤ r.w)
    (lu : bu ≤ r.u)
    (lq : bq ≤ r.q)
    (h : c*ba*bb*bx*by0*bz*bw*bu*bq ≤ 2*(d*(ba-1)*(bb-1)*(bx-1)*(by0-1)*(bz-1)*(bw-1)*(bu-1)*(bq-1)))
    (hd : 0 < d*(ba-1)*(bb-1)*(bx-1)*(by0-1)*(bz-1)*(bw-1)*(bu-1)*(bq-1)) : False := by
  have hs : 2*r.n < r.sig := by rw [← ds_eq]; exact Nat.abundant_iff_sum_divisors.mp ab
  exact Ratio.finish (Ratio.mul (Ratio.mul (Ratio.mul (Ratio.mul (Ratio.mul (Ratio.mul (Ratio.mul (Ratio.mul hb (pp_ratio r.ap r.c ba la)) (pp_ratio r.bp r.d bb lb)) (pp_ratio r.xp r.i bx lx)) (pp_ratio r.yp r.j by0 ly)) (pp_ratio r.zp r.k bz lz)) (pp_ratio r.wp r.l bw lw)) (pp_ratio r.up r.t bu lu)) (pp_ratio r.qp r.g bq lq)) hs h hd

theorem bounds (ab : r.n.Abundant) : r.b ≤ 83 := by
  by_contra! h
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have lb := next_lb r.bp 84 89 h (by decide)
  have lx := next_lb r.xp 90 97 (by omega) (by decide)
  have ly := next_lb r.yp 98 101 (by omega) (by decide)
  have lz := next_lb r.zp 102 103 (by omega) (by decide)
  have lw := next_lb r.wp 104 107 (by omega) (by decide)
  have lu := next_lb r.up 108 109 (by omega) (by decide)
  have lq := next_lb r.qp 110 113 (by omega) (by decide)
  exact r.bound_sum ab (base_ratio r.v) 31 89 97 101 103 107 109 113
    r.h0 lb lx ly lz lw lu lq (by decide) (by decide)

end Row
end OddBlock

namespace OddBlock

abbrev Bad (A : ℕ) := A%3=1 ∧ 11 ∣ A

def Zones (A B : ℕ) : Prop := (A=14295424 ∧ B=7498125) ∨
  (A=13752197888 ∧ B=7205698125) ∨
  (A=357495424 ∧ B=187453125) ∨
  (A=733290272 ∧ B=385194375) ∨
  (A=18337890272 ∧ B=9629859375) ∨
  (A=930177248 ∧ B=489819375) ∨
  (A=23261577248 ∧ B=12245484375) ∨
  (A=1150456736 ∧ B=606999375) ∨
  (A=28770256736 ∧ B=15174984375) ∨
  (A=22092928 ∧ B=11683125) ∨
  (A=552492928 ∧ B=292078125) ∨
  (A=24042304 ∧ B=12729375) ∨
  (A=601242304 ∧ B=318234375) ∨
  (A=2265499808 ∧ B=1201269375)

namespace Linear

abbrev Test (B C K : ℕ) : Prop :=
  ∀ e ∈ [1,11], Nat.gcd C B ∣ e →
    C ∣ 1+K*B ∧ 10^21 ≤ B*C ∧
      let T := (K*e)%C
      B*T < 10^21 →
        ∀ y ∈ Finset.Icc 41 280, y ∣ T → y%3 ≠ 0 → ¬y+1 ∣ 2*((B*T+e)/C)

private def t11H : List ℕ := [39762722352835754694049564544325050370269424550000687048320706379817029782062315957802718638718125237046434322047574111663565872154906554634963830576404514379553975454311911679430287723180161471553039401456273340261739576194239532495999672018663681227109873079858682270081528234579753223920199034797304995735197891128380077039689503559272652637822306585627086420150660064285789837021921500257307961418333749030053760757861803043010116706510781627061354788130994718097647063435766765064442802166772433674097723841310925270862811710326135792502558139487884648536910854937110085704993250328681148029622133958915251417662036599759856067186340483383386047108781734146687980283555838819599480735029983953089324704872236103743638611534516462779467396436877375354887286430741550655405626631460396788950945981004467652107491344455435146709366904908796030013475868762423900461239122930760243681207271493754909395497664633784876983223548799859487993260115076079409877856732054441268053168319687440867499034697500442716964481227610242675256142858736268542561015336430561114498953903100577077563103805879508809641740838204171875371141037822634113479248342862698716299422968274165588555401149584247612812635851113417932800,
    1247093473510798358664175570605975524013508448097807128896327409216756266157470917272494071511011320490236738445029600219836697803680862411885164100060151052462706345374276368201286683396317229487957846931841452800103881933910210120942119363276595516285066284818644117446020036398797430829565400596120786540959355604187321597162254212866535568917619759165804747678629738743254311802246777214607355499239315878684621881854963870406160953447154116187540208806726625455579688308218270260333261695518199062003243263196777765476419889206137241939146357057897108556461879814086445258375833694889539]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t11 : ∀ j ∈ List.range 96, let p := 41+1*j
    7205698125*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (7205698125*p^1) (16*(13752197888*(p+1))) (((t11H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t13H : List ℕ := [3166421304307103288059545891698720092025189370872490506833341248539265714724157761240354912123680556307855893482870033932224583999404509324815077609179735312301310584351027515836667331668479530162438000887343825926049279793840252581635307234479989729749593717822350560974404863197681203917929370598969536768148949123876850993935355747692217985670045738211126733752067382021010367161104453757263946021161389755436196324190814689003887241064867226831272496877919452484279245614795426481218389050613272605433028960169965042819731809301757721364976323425963549040275207165314134726453452560870032750375385634614797012615248421133945266031692391239149656964525725558722125893028567255284483314625498324101503658910323279391754562679406852956316150900832034091522533731486939146479543300371080054198010228362788886911164514465467001883145010172009130598803555812683858274979243875159310865546220794126440231495184897890338681415545919362856495440034305636815638630641567746674154929706191027572058376904801971376642401456201694418369788378483212165600344587457011433123604772132727657062240769105939749018304529308420696110034956897727653726505706972144338541834698340611493835307457194148105653632777955080929280,
    67227672515642748679550233480616400604372041415533174439801939127203052769533007775375675379354402583266082931312235620378366859081487453848342517241998117349936880752643270639854979596811905144254186303113394715972037341458666288655314510823045096845000051208655252024090861581706698331172875167144186877065819268020949337145136996954348819771376440452938756474330571619484369179105537205673928346561459016285321527776783723181368909957898635288058876696215874089307020760328137452697366863784219861272283907661456431413717410728934952424017308256702235544234720709026157243036778611547233]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t13 : ∀ j ∈ List.range 96, let p := 41+1*j
    385194375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (385194375*p^1) (16*(733290272*(p+1))) (((t13H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t14H : List ℕ := [11235838105353689806507164884170285303126867831265068378075520200127115554748180951227082575019625356681787330601996525463856888064284744534053587542363837775487278511222692564228648197520110275844273895923585475168924515581607550820699407673330134395050385048805802690583352605336794429124859997267260854001878565757018088587651573560692290837712646498738478021975957649860990326334508401179926342305429414293881319486720762725235306098176008565259676330139625995292616977456377140076932363155667873500768008490036187112729442007262019610299604342120375363940601858149619498501689002003579727489392590456785597891163906116124128310547700319478483621701753172379100068813212776529029199022296708928465139304074433443363541942095682631153915916618071418523597948356185087469890013897105861453653256125131232590406247359061307373702874334849897703663637779625518614396828821651579384458146088236310790352918479655970124100650309881395855657063918312274849171724863327132525712184160131087171194946633593222814683027069206953118730430109270729217988770977578238028370113418410733296609179719367037933841412138651637375827171968400458836331850234364429731147164737786859069011139882748641949822249327446020063232,
    144721216163912815727454665611005550731104148886591543943495812119190327860625169151231537551329031076091846823935023208825436657497170552462803147739973958618895018400312593906961108017177585749137078916200525800097852196643115733697076649980821595622184988911785633550010661158238069563165839048027939516822760176185889905083282138328877174586124065152677171460992016815403056504792493767052077152592848861997751678704546589326029799689020384728584932621232783153786997091224461464641691069128605104563798940463816504206575006270758451642976975405223267002684430711002456759967395242203017]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t14 : ∀ j ∈ List.range 96, let p := 41+1*j
    9629859375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (9629859375*p^1) (16*(18337890272*(p+1))) (((t14H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t15H : List ℕ := [4332411664515738693931744244764218116839000177295644819824390711299453742682709637511449669525143344935553414424735474084336796724538604965751295503065077837623338992804978237988740859651721881927005837539324787467454626891061644205754631853420987669937234901463599140500270904413497550426539399067946787658697520196738716410408124831864306241102311526044833921221904690162355094059931802107868576784167345788615685642141578665877367637338738674749936944740613252808449559944918618950352946936162402792345944113636756175350423342972983739122829868733011410117923826788290434993785198499472822556853004427341450917684396911052652636599156643840042128176143652245272833203502863087825152895290956732237836126955492484214776780006709667989702104875608792908758056581610983846464166858629294672471378050934984547368004001147333111977089455322485792829803128451921027096732305119417889637360596998037205458773875003576415598966492517508710217919007098310115075966802487715424107798311491137321042730878364609981780721330362300916908091638836533867779470180807398718574897692754316292831009175737611620347645724682752152088509076494237595201534392684206022976194545594507693640537085490580894768799030305385086976,
    73469433516057577049099457102558943568990355304699941603226632512386493157769269777095839991972169676637698865147736222833756851150268098529166430761682313829616265780868726440472485637189244952154315525602864370477859301655829670727808281766960434512076105088208416803744152651708889850761905839634510464733779517200845220216796963578601267380961597909409622776329550949785031233675917769119232788174619357351043575637802979697447175853928710702139691818048875020513759820780160597173223086664382848391055000149515016526930896024584405877845433233392684094132041024680569870008213573730304]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t15 : ∀ j ∈ List.range 96, let p := 41+1*j
    489819375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (489819375*p^1) (16*(930177248*(p+1))) (((t15H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t16H : List ℕ := [95625199880696749944314866186613489655638314902140539395311277847242773887886284777026856647329433426047737163359745237901185274284861195175529545279099062444556732023786605289245419514453193400190478682659160751382194791652430649275183263937161271723288563969502347146294044520113403354214359166121366439935670281729362274006371346372526301235885138854848488451410590901514672847015643751144594000654846764153204003154717610499387489675910305821321330734592333040945056927677654063751171065379647878491065582563016284534795622667459165232890564188842133959686840510925754156068741976948660871489257782141259008755599463362469988635102032806386270935757518206553043873534180626755470477342472701849774434541800136242378271569240606427905878266722766084302627256304215708911323469492225075694659498432630356000387828202524678408853211576827475174748924343884293367547824181664811904736554719082793660048505664263523118703207602073050279658338726053344388014477095144244569169355965539214689733041066347637729594439887854742052195666766466754456724488144684479218590993791796312555310040906397122893739977605382607672946680056241086487232154035724440093766231867624935638031389881908475825862220126828070174720,
    2735163349600067679283381092435666638185625963627561576513205433253577420554877908632407572592782517060821668303743000535023568893524931987409279233291194535590152477537877534858058826471342740287333427569209065129060880369467938897639374950355072857081093173440371715756322057625579885140073470992869980673236301659243005231661442909893990421588399413178030663702614195697909006724029709227521735467897112360437256052985518497702415184821232818600005212437749674498691974989486552900430317222613490767275336940965390277231808797189207088846044151450406412444241270025041151858481395807551488]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t16 : ∀ j ∈ List.range 96, let p := 41+1*j
    12245484375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (12245484375*p^1) (16*(23261577248*(p+1))) (((t16H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t17H : List ℕ := [5798408250719312861119552219846678733042189010719797521897857978783533842983989894962154915301170934208056022149889522024762654426014387210041023625897818765046810664297431988195903196523261142681482099932102216994587954238942250216949707968814632513148782677185118927990303204969609387788876047785474924431003296786923343517545898487667556267554576322099393219168513517200025388763578229344809765422971735539880739278134784611247088498070663133663703051492754283896067277069306548039249609564753762537239533921993926410009087601891460889634225903261058020588267343480064074925787977516602454305132600638824893031232494263811193085761946380404876280332841455076500278204461967838418374140369572698055028354849840702610566960072538400829636387139956575967583324429606304739204030409207175753549774395949467557324478901565138153976403694970437844886916605588868997651420009509771630046749614800257625770507601611899329319560403401139648602870939068196898956109452229897868147001125378116054472284653896826981118338950205431570537553813608321130536720016417665596063478724567021874135822091942378529611409978601182674794206619314345714790684915708413946109487018914871107583116620866391493615871673673376071680,
    216039429359079408563206030753636687947355729176882585517879207699838519541702621898000617555889355631896372471438569509470653938346423207650078740989865753117878756168110742412307819746270659470113158925591509842159710854332453336131181306127999198559615835966575357557423559086439723431301174840720616881354150841128549629164037826506636360483655235241678552122451886927953454250018775581326778369135509396452889772377711359674878329882618044567573896064706519544948021087274030458222666817898938034061478776131367775625731071360755587457007575977649022047384847744000692821405219705417641]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t17 : ∀ j ∈ List.range 96, let p := 41+1*j
    606999375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (606999375*p^1) (16*(1150456736*(p+1))) (((t17H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t18H : List ℕ := [114357280418028196804642632136091817456571334612416962015066787401017657964279953364649296172360014387740572192739388586265502685499107684285369480656751097668425313741795650128770962760231055576666237581732374661501091744951428974794182486581504679887536694191644734958187454678790517978087546828855879291034688184226174161282471564272612402331259237524691935664684216780691984909629949580248053953307672119134925002686300575564558545142007171916708870654711544684816479411496638060226125820590279646340634404012439019152745023627128396759798562126281531546915286078911337229523388464614790256550785242119475363999672460833133085638271907847147814146021449137484623480797594067281986760705300164476707488075165543439416322872855989074222957296954631645494804720961543655985320244373136577667046290343583875005068753445595524319280486695350831021525632877664569006837081722320790090792987294578056134120958980966884947214205263753854072233592265136237993295196193634279634196418739801962340014710116997759497036515235556290469452860702978574381427667436829343323900947882616468144354955906644795066692343536084781667057618259357198132502228461613667164400570339636968139648035282915959587676072992851823165440,
    5588422200186634409113093336452710743888699375660457165165523026006941878394182847376841415019883929438714902850699607473789148458207555845013055670135616597862967663046348568184860701121660202943149268688622560192143523532009869743303939368810208353019289348854987129384662987884071703373295529700501515615463586487844040860819961868867131157335398267057133727771196194522171064142732063176692048416980777504120024724103940562334954384169631222430781495979031394541150998887873354015515433832782791896426009235108863308814392103800324022167236736900416953190761154100508568964518520808476177]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t18 : ∀ j ∈ List.range 96, let p := 41+1*j
    15174984375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (15174984375*p^1) (16*(28770256736*(p+1))) (((t18H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t110H : List ℕ := [456493140866610421175912212083411309721638947768235478551872702057573717704092422491352907704704084090134865477892504429119921185095924695708962933102591373000845077792038308221478720925720576059046316372545130687858445037114438032147889214343996342157570557983288280348666626485726479917047010426564251341639987916163270629227947814830743705000252249620087886525400512669878223381350447425368019993884071525730622495770579760160110628174374598812567832799760158963585058500217350652628533783200201588617175127570647155904676485796349371630786955262491338584910695192886038121382559533903631996888708700872943231195166945344274585467491192492166461096303427790120963742209006794151220238028553191949588564324357588218993211617461857025466222704068138707297347976087384679382280210018010622326763810547087698242617725102293941153229494537420930232323638775634946329097516529101044063122630782533661592469985761475006074208058505417043395929197306002822587026463156320814848618902440125110982823143462739112839111610328911964375318131788573985143128766259369048117657027492599182055064277767932538769762049836893478984641271004890737630673529984661519021138255661992451824462508533552184510263135996043329536,
    41970574899497356850494204292720421327636107880118357545141422210382976806026323932523633267791570860171122643394989122507229519001029823045646431099394222671845664762821395771774636982492490671775985245512318898169980558781171676335837638811852259099320098439874537112451686687598541129629550665316006796396102783115692230113685166950421948033654570662159229828186576222317182251653592872858547233292031872129045390431854113772432504609104658277575422876857579752931150245362091881560723670282903398057752042343192038152800837491204637785695134730443565526755280667125230850460321058411555]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t110 : ∀ j ∈ List.range 96, let p := 41+1*j
    292078125*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (292078125*p^1) (16*(552492928*(p+1))) (((t110H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t112H : List ℕ := [1453501646424130369910269842102648227012688115302066658194948054383648712106113685282105283287649688723613011151745730312914608198223093015439934867287414351790905304011140165261188384362798887801751669755331858569411503616629343614165440517371141846276126700293893429503910197397365873288048485168106934943721399414849944302924458458611658449901900330521772863511749874991851226659847693057252731995419122624444918962797956575469751361233662075146748224454387307575289243844470328492411122972324429729700027458073146827098995285162457908106849140352984794884551521797780584725677850860100091869810094339391632602291904156354803378673373624752262703681835714276807041144100634768239607130174981632180098786126064559491457731079972722000966742658443899247332216520481127112389420690281597778151178523571986935187857465012228707366192413708062729171761388601718699283250856115668953990097294108009927772073177689808075265919467644460631444965991278942949471529621074931996271391705225053053557779283297313025804441406444990388945351780887203942907013291057771667161780444444815302399303952013056677904260049869029249080270007115119960738828296012625000383070037822433899696936185515779757586525222615535058944,
    108811800129510349571359767389323471685393719932034630831733101056640623332533096012653172750676407047754760237030822580222245959375325596577210950393330573550152867827983993846467477435163084598097007010303528905937977790484347939445975764912390096580779204284416113508581500598821930039225347197455750084205263837245615234738581706115800998495326933656806117832697139375077077803245587483816480992622768541131943547682590367989151360921337243302096472475429988616011644046155014486104660042850833330159438351756434983717346042708593250426728359858059566701819211466494296243227763548108257]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t112 : ∀ j ∈ List.range 96, let p := 41+1*j
    318234375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (318234375*p^1) (16*(601242304*(p+1))) (((t112H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t113H : List ℕ := [954133746917087740260849804727991762790706697525996104837676887310344722238503434690643681165546302542794286945651361192951852827111158336344537134378050439594131282282755583891211449958257434137745043616205586301535492908886848773824292846751696905106020727809772189044504540995717815474748391338810980620689101524800637604278556386881590487140283960529263677374177639194343059181550948826336086749549550124506246420126651194439666209057656374382213241657698544421268463213065052019967544148602987857103221306297301744622677475788161807642776239075403972181691298941483400326009786303417032865328705297720516482189984621712492738963397218188537824066206365519564871435154659103725035520297111207856015141051649925751651382677412609476311197127981948812073966171966630421284052959040016748902293630921628731038040002057069512445250876566112751350872198775446273631343191236913575744630928384841377153628828099319450008090430435210235149545169121085383904945859578084415255498851484789495834951959312651887053534897999497590285949118350825070169819017186307227870581690623081500984260556432553453695612103329124076084879117498092512121941153889266067234578365216868461494981944179116536755287347597315932160,
    50473982886101216714670925760063694559106836100490251378846668613621752713435676163297643575611450541905555342852290203514346122770284831873116002529335016060418233420568705476231541915318918401462295118563962152153987810312312943623323731255866891671906218741015124138197369818681961866136618071461413648966623870029258327723233520317846319086264197883480949169213457140018628003538865039934606210547518998626331226178367856454881164119149642521890064388278955976485828281198222311012915921477398555233735175691788987696936501946622293667628329905884021110843247891348235678677872470699609]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t113 : ∀ j ∈ List.range 96, let p := 41+1*j
    1201269375*p^1*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (1201269375*p^1) (16*(2265499808*(p+1))) (((t113H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t20H : List ℕ := [1932312783920177818830446190177666170923752503474670595100859681969862628777586694197785106470142955435587084502295144417798770533291690737769777616918671344733001501714590056111799743101724542959027082330594723263961761987805720132888911567397673301779632354107038281807342637103393423767078067506393214076899099017389171722653931951159251773760877147742314111903525996943975798122643010134651669763568907633383322542727655215825306616577489562465221699006925468163201317717014164252958408885494187493285603828066891975972914266375611465753747414612588343356043091284329108967300485471715640917643492666405381973458814012786779752097221963224828292872151112376207026329418519274625944839719062296437289100600244605961879887045483317707627253207604572054671048859971281764122793690706649271414220313032783102010799340560558747234052179067201650671895809147631358025426352966451779767863619849231848948723035199424930082700144627046263298896673315951889198922056093555507514360529543267089572243202705717812378010030548629875765856910939933352174393760752318448505085232788076511433309025293756193242813238217927037551654984381893298907841885127431538805750092768564509720621135645873705896666477819067979360786127107744479241867,
    413102413380431045049882393429665582519262966415821941053301130427340050490253267836331401807742014478266162142666568705521322789192501500729878642782081681871854486770950231276809504760615474264657141370146546716179274794808415310184046436114474553621924824828357263195723011029104328255866038127039703650741885813968798198447470945109093192169539255905784522841588164231234331040814062284891657155356202403909020075195688265667528209726167939955197975148178354590538827657329624556664020646076673493379948202141052946182749975759865666851657821379838590091903699410818255261554350019260823087650029671597757546183928978932494437197114707610880403116809274829751105562134011331825447521228219241960314287600133055070346449445917351850748007362150699184439810632277131284680596936426407172383773961709378154483663662138479367762136743150960113116457993824318799650824743943700367767858998945867226911477993360208430219693373221491849720810410881564986042902945741808191846033784018140394744350887952371730078790985123522747953070754826489165223930246876903360090472682939726628618546732363569571480256402552067010371340535861367472268107191494286129524676975688126590750196940041844490609502458396282457902475,
    37587996134859371890005442587678348472557490632444810407445067677191573079038449167673342869674018408022694064882326558522484624627494474618410925036826839844249734120223475525864545801900348213560247832262443621305435919364895216830166410129684854992834269655138314804443613799831370180319697038885951630977962722214931847768221572343125107839380485169050819663637910350079702924961437221692213890160587310696994341739676775151393337968806183350236185816054455973070384977339186955409150475417821082926368097060196327613853031983844381251489479340339917292437492605372356749901577270976299464734145087790647415089277368877474420202355173492144114241522083077271727974459812562098674906694363682876410282702148364199231658242226178003656237721030206981576325269902664297441009472165655517862022463891038350965497945556649099]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t20 : ∀ j ∈ List.range 172, let p := 41+6*j
    7498125*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (7498125*p^2) (16*(14295424*(p*p+p+1))) (((t20H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t21H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t21 : ∀ j ∈ List.range 1, let p := 41+6*j
    7205698125*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (7205698125*p^2) (16*(13752197888*(p*p+p+1))) (((t21H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t22H : List ℕ := [1665965121193892580507253763346334278032162939802075757424923203749057960949408751475101629411016535548427378462235035661647982373006993623310695237443275417188411232865899807282178467078693344129242718495244791563661217770294173706491596912418011423294866346893946271038301687428923484135780581810659234324926245782774374614055498397759043721152455383357266761059627012965165103262496548654192884679907911768510945039886557223505407381831163020214168845028546340147940813423157676845203125126654587107403345379661891025500108823521347]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t22 : ∀ j ∈ List.range 29, let p := 41+6*j
    187453125*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (187453125*p^2) (16*(357495424*(p*p+p+1))) (((t22H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t23H : List ℕ := [38184992940946825311703754027395014196009286479372675519142961574145073469806852465625915008399843381446002733335909084477155393774445238710072127949623318552635301727097765764330012868915409732916404435068531148414263005657544144953499388956176107407510392864604987975131659805996503671617435162568006989859498665064902585]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t23 : ∀ j ∈ List.range 19, let p := 41+6*j
    385194375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (385194375*p^2) (16*(733290272*(p*p+p+1))) (((t23H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t24H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t24 : ∀ j ∈ List.range 1, let p := 41+6*j
    9629859375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (9629859375*p^2) (16*(18337890272*(p*p+p+1))) (((t24H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t25H : List ℕ := [199887266599951332026495902512908025473157352288791948167270008836681100959363660125452602125198294956023592358357949766493196048699235657465349771250951795637447548610069950713485316940961520740617599374146870971211983410148441961001937173437058867228597701567617044659158527271545630648076204741288289]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t25 : ∀ j ∈ List.range 16, let p := 41+6*j
    489819375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (489819375*p^2) (16*(930177248*(p*p+p+1))) (((t25H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t26H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t26 : ∀ j ∈ List.range 1, let p := 41+6*j
    12245484375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (12245484375*p^2) (16*(23261577248*(p*p+p+1))) (((t26H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t27H : List ℕ := [2299311034411729700309501580404638265998359581828852251904823706223616405335246936796905617601955994237550558077416411812043459839626524518727540518182753339250528183086837477848516992263653393353854592992742335162409936025487820922296140277665818750602225705717697]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t27 : ∀ j ∈ List.range 14, let p := 41+6*j
    606999375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (606999375*p^2) (16*(1150456736*(p*p+p+1))) (((t27H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t28H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t28 : ∀ j ∈ List.range 1, let p := 41+6*j
    15174984375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (15174984375*p^2) (16*(28770256736*(p*p+p+1))) (((t28H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t29H : List ℕ := [241382843804586583146468149152993302243513354454661305738867790482038830012501735423181889630873076267617395449271723415073056805161664902222120494520593142298853554281417885045241474755263166783275969339029249561762347089296478651144275596757394372579296596213482610428642542891314296881703591811559381508339000988090744725754650669585819417490837219044869644927987756894442044376612848270309486407465351843438850574423336906973753641069708034931238083941087498812778787708552551404116356649644995829780324405372839480947046363521916108914191981879721010168096953220541517712069368492140141755476188694268557591422000019396818266319770536275873120699580968288718252483490525902429888573157600144932980499279442738178351221965498204246640509557216798757330332710722172565994156182712898241030224657395248835400560360205401986916382422305175950620603160210390491941596956154079799327173734196740935874760064577859300830093653360402214813688742992394312129770651737727133646452609416790607867769125036011681850784938519503666639358780313463768430293002429806320194255887237521978709724094527293120520013462941356749572481977587209054115194521974324451972054022308417644161112832702757585666301537799531688519627350651881193786419,
    380834550185525441025799390752609848094467249053376949891614128992102601202438190505684455771360663913070272970255870639822272582123660957919935971270915025875332873616683047917398555638286521183538685680807696137438924519912771407182340456755319616711993730104464285065199429113354826255733839178462302196900380178729171622810149133550254386994575041874118201952696231087326145099983937902050059903555608525318106797391148978850412357475736317073962298545930964942785185684699287206912793481347840850405518520668769259554903622670578130864581216437034206637822929655312226994721775812988489328802741450891324012115193909079117799002544963308828391387478025135733728589859715273363306400910606462368610789816356456469659316419117830590803396843354289550801836997377453735264734002138026060019678878616270805220156173367796879968046708877356394446460057261768003798637999857676468119172585643105527267878314790578480554514797255596265349500681139827937609153018655211697534625154916788090074631710004928667130224360768872829591329236002995135493382114849290709473261811177271595619173368346271231745190815536406209680768471211368305673278134107216497148551115422791053079710016518530961144518575693906841698304,
    1711973144026201963091808055196880260490762125838508609616090999211094258231771567711190721924393555208012287560171433040874079264358584407004241700528152087747687979571]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t29 : ∀ j ∈ List.range 137, let p := 41+6*j
    11683125*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (11683125*p^2) (16*(22092928*(p*p+p+1))) (((t29H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t210H : List ℕ := [22692547077110603754553309861104012521237910148580065656278030414508208523559909451063018044361006776967603829046379434818635519134166574322529531661226330223595325790771358958015946337756578570335009492016044195679480922764199109176877278364070405725080752919704856835479346569979546085722650789554789779261745457782089132793209633429343837563720937970177902108971940083572217765229079641718017481483208907404646754347]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t210 : ∀ j ∈ List.range 22, let p := 41+6*j
    292078125*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (292078125*p^2) (16*(552492928*(p*p+p+1))) (((t210H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t211H : List ℕ := [2166980446851826830580652525367998619691133201369967945713271148383687639236423464090816564178151044589398388656100091264713034498287087151020369436448293997263587814239104862600971911505540061971770477580365646668030203044934037364762629301143090826064983184487675645529998368307241756545278477934092293258007278197151306918308179794648346358255074274497056970416960561214223768394933724259488531669228620235781113927510119050087741204924221316093175214649545185513455986079977813616393858242484331378177236018076022574679972157730404493491292614873585886651838298004221026860864939513739352966985307782860820269057740779888852917925328593911952991111558984804786421424026407380764257432511100899030675777183471286566437692514350340136283992583212673207129263888948935174161953379198503014103842370012949461933167120879508299945832381460492637670188395726695989973933434491734582922883956438839476342139127162967919665572849115611366689610990971419587912878207958265893364436659416290873446232911841809492031771880845301490126042392417618807803324432970646748897404279472718228115171990868101892623513338941896455566276511781113565177103486278812552120904191982962068289276563922252223310031039151488727938889536235116574378129,
    60961520801403753912696740866191341538662389036329256758207249819262376252919080895619035257938920955550849478902753288277240770866913712330430846510794952172742243937409643795564055938230520713389053478876202584673044541871314020096458695405056787667554939522507640027400039999136196031381218369377396887109712970856274115794783210309444340876980421871130208211788701800888402941334133691473618538960519292264598272120842644853893993477529073114580314697029531601079322868465508239479828147059392539182919873376855615199902003028578833808485459244769863660153446448911608051605232996473251960834742550217507231749170485580720537647825114608973523803653482091762351744270066450795932059713542260660899201618487906253389014853358775518705826134707213478518704058452455284537829297673297118120575140718973727150293187694940243327548329867306061491857478094092423962361404243737425085561933616187148200315319911740550628836011506340592265030263935036893017705931502109694403562985037181747268648669413709628700309638163576158800907932297303387457797845806831908236449898323041083026608119250552156881409622621545685939265038875619405062222047062529222625660035325628023415423849681032409119799948235362000843153,
    52346451495193121812653900795519654204653685994128017]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t211 : ∀ j ∈ List.range 131, let p := 41+6*j
    12729375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (12729375*p^2) (16*(24042304*(p*p+p+1))) (((t211H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t212H : List ℕ := [3151387984368575056386192091560990635477287524524522624459079789688667831199312702162754005437968704663913378855289927716064486309241156785345541469534386790316776021555828114374137897583408807806343976199490750064437196469617724865709459600121003817944638837536959617768597520226101216965299687880094525042199719644294453513044945211424884465878640308120976632745156343826618167587203312540793598777]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t212 : ∀ j ∈ List.range 21, let p := 41+6*j
    318234375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (318234375*p^2) (16*(601242304*(p*p+p+1))) (((t212H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t213H : List ℕ := [89571858531971342421484674757682279558797867967764401260136119873943837091433386037636475335097046225929262073264977004853713223176488458173262055665]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t213 : ∀ j ∈ List.range 8, let p := 41+6*j
    1201269375*p^2*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (1201269375*p^2) (16*(2265499808*(p*p+p+1))) (((t213H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t30H : List ℕ := [43560031485681017872853320980170248366760779034058548150744147936100914481600469067679292698913047813799882715981332473405648732894670871520389156380133531539206916281486328397439649459522525283605005058368175544880052739370049405670632656684883847936684277779154003386496072176625459327229087154461572486961067461614269454055272682420161697781905323850490526903094601791043690924558981652925088374964046352117128442069250776202298602261696061700612172290941972415705091690813886014486126616221363240983550817703892888926943683483457197612829762744107009423160757229028939847330555663331310079682976440592373343689174317332740037434086337274741994046618156083327601106260426696136320967109872740857529152557812369744480308169806679711063152376799495705669673037836156230973039960915968]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t30 : ∀ j ∈ List.range 64, let p := 41+1*j
    7498125*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (7498125*p^3) (16*(14295424*(p^3+p^2+p+1))) (((t30H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t31H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t31 : ∀ j ∈ List.range 1, let p := 41+1*j
    7205698125*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (7205698125*p^3) (16*(13752197888*(p^3+p^2+p+1))) (((t31H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t32H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t32 : ∀ j ∈ List.range 1, let p := 41+1*j
    187453125*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (187453125*p^3) (16*(357495424*(p^3+p^2+p+1))) (((t32H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t33H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t33 : ∀ j ∈ List.range 1, let p := 41+1*j
    385194375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (385194375*p^3) (16*(733290272*(p^3+p^2+p+1))) (((t33H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t34H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t34 : ∀ j ∈ List.range 1, let p := 41+1*j
    9629859375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (9629859375*p^3) (16*(18337890272*(p^3+p^2+p+1))) (((t34H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t35H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t35 : ∀ j ∈ List.range 1, let p := 41+1*j
    489819375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (489819375*p^3) (16*(930177248*(p^3+p^2+p+1))) (((t35H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t36H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t36 : ∀ j ∈ List.range 1, let p := 41+1*j
    12245484375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (12245484375*p^3) (16*(23261577248*(p^3+p^2+p+1))) (((t36H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t37H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t37 : ∀ j ∈ List.range 1, let p := 41+1*j
    606999375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (606999375*p^3) (16*(1150456736*(p^3+p^2+p+1))) (((t37H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t38H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t38 : ∀ j ∈ List.range 1, let p := 41+1*j
    15174984375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (15174984375*p^3) (16*(28770256736*(p^3+p^2+p+1))) (((t38H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t39H : List ℕ := [38810187093957980525726903891273639822600387349378528120503977309301336691789501727935487413366909383570152258985961016425425144312911972526579047451495866633311518515589891403386260433870936819997729705425772026849726660069399896774690586715495925789947202931885807078490955028409849072622828168825011095545551686005449499732466712167077672847387533288911961996197631048425705626332141502099190533842564624912767513634498633869413614097825007321413452616349729806481598157286673667970343231352333722579712093230487724012663076525194410261862482111014176384494109379693732160945057293992270230660857173464020503695087010327938064249619976348313348798755286463232937039593244911576343281723909474847219133957177757876630954023907084509672261833814541354656895317145302606635637653110784]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t39 : ∀ j ∈ List.range 50, let p := 41+1*j
    11683125*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (11683125*p^3) (16*(22092928*(p^3+p^2+p+1))) (((t39H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t310H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t310 : ∀ j ∈ List.range 1, let p := 41+1*j
    292078125*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (292078125*p^3) (16*(552492928*(p^3+p^2+p+1))) (((t310H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t311H : List ℕ := [9273899327964254776364655296234377300966074340928946537054516614638294469476553871350761059106841503061154021477631834697565597397918895090772686670199926836929128454850563262211400955092827272298531420363490746069757699249636996726758271969440769525036885524209117213815328938019626538420760457940503701974103957236992947829396993159394475420324869887941065863709537516069316234704533347385035759525491844599067671573553649934206585817034947743683891656891608917200577881369172449992244698123541215282452688419924430459529643034004214950187710889898581826487445643095493015841307022949623918430052665497967974012311918794106432489041644615033187460056261950002533282312957190405278515110742510537600899701506342790379659545629856098769903684995854382651492323415762479994715114211461519516438518386507518225012310611642262568801988700463078863519801729796276224]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t311 : ∀ j ∈ List.range 47, let p := 41+1*j
    12729375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (12729375*p^3) (16*(24042304*(p^3+p^2+p+1))) (((t311H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t312H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t312 : ∀ j ∈ List.range 1, let p := 41+1*j
    318234375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (318234375*p^3) (16*(601242304*(p^3+p^2+p+1))) (((t312H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t313H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t313 : ∀ j ∈ List.range 1, let p := 41+1*j
    1201269375*p^3*41^5 < 10^21 → p%11 ≠ 0 → p%3 ≠ 0 →
      Test (1201269375*p^3) (16*(2265499808*(p^3+p^2+p+1))) (((t313H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

set_option maxHeartbeats 1700000 in
theorem row1 (A B p : ℕ) (hz : Zones A B) (hp : p.Prime) (hl : 41 ≤ p)
    (hA : ¬ Bad A)
    (hb : B*p^1*41^5 < 10^21) (hu : p ≤ 136) :
    ∃ K : ℕ, Test (B*p^1) (16*(A*(p+1))) K := by
  have hthree : p%3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have h11 : p%11 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (hA (by decide))
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t11 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · exact False.elim (hA (by decide))
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t13 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t14 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t15 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t16 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t17 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t18 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · exact False.elim (hA (by decide))
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t110 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · exact False.elim (hA (by decide))
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t112 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t113 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩

set_option maxHeartbeats 1700000 in
theorem row2 (A B p : ℕ) (hz : Zones A B) (hp : p.Prime) (hl : 41 ≤ p)
    (ha : ¬3 ∣ p*p+p+1)
    (hb : B*p^2*41^5 < 10^21) :
    ∃ K : ℕ, Test (B*p^2) (16*(A*(p*p+p+1))) K := by
  have hu : p ≤ 1156 := by
    by_contra! h
    apply hb.not_ge
    have b : 6451875 ≤ B := by rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul b (Nat.pow_le_pow_left h 2)))
  have hthree : p%3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have h11 : p%11 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have h6 : 41+6*((p-41)/6) = p := by
    have h3 : p%3 ≠ 1 := by
      intro hh
      apply ha
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod,hh]
    have h0 : p%3 ≠ 0 := by
      intro hh
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero hh)
      omega
    have := hp.eq_two_or_odd
    omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hlp : p ≤ 1072 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 7498125 (Nat.pow_le_pow_left h 2))))
    have h := t20 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 7205698125 (Nat.pow_le_pow_left h 2))))
    have h := t21 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 214 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 187453125 (Nat.pow_le_pow_left h 2))))
    have h := t22 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 149 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 385194375 (Nat.pow_le_pow_left h 2))))
    have h := t23 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 9629859375 (Nat.pow_le_pow_left h 2))))
    have h := t24 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 132 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 489819375 (Nat.pow_le_pow_left h 2))))
    have h := t25 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 12245484375 (Nat.pow_le_pow_left h 2))))
    have h := t26 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 119 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 606999375 (Nat.pow_le_pow_left h 2))))
    have h := t27 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 15174984375 (Nat.pow_le_pow_left h 2))))
    have h := t28 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 859 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 11683125 (Nat.pow_le_pow_left h 2))))
    have h := t29 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 171 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 292078125 (Nat.pow_le_pow_left h 2))))
    have h := t210 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 823 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 12729375 (Nat.pow_le_pow_left h 2))))
    have h := t211 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 164 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 318234375 (Nat.pow_le_pow_left h 2))))
    have h := t212 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 84 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 1201269375 (Nat.pow_le_pow_left h 2))))
    have h := t213 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11 hthree⟩

set_option maxHeartbeats 1700000 in
theorem row3 (A B p : ℕ) (hz : Zones A B) (hp : p.Prime) (hl : 41 ≤ p)
    (hb : B*p^3*41^5 < 10^21) :
    ∃ K : ℕ, Test (B*p^3) (16*(A*(p^3+p^2+p+1))) K := by
  have hu : p ≤ 110 := by
    by_contra! h
    apply hb.not_ge
    have b : 6451875 ≤ B := by rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul b (Nat.pow_le_pow_left h 3)))
  have hthree : p%3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have h11 : p%11 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hlp : p ≤ 104 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 7498125 (Nat.pow_le_pow_left h 3))))
    have h := t30 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 7205698125 (Nat.pow_le_pow_left h 3))))
    have h := t31 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 187453125 (Nat.pow_le_pow_left h 3))))
    have h := t32 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 385194375 (Nat.pow_le_pow_left h 3))))
    have h := t33 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 9629859375 (Nat.pow_le_pow_left h 3))))
    have h := t34 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 489819375 (Nat.pow_le_pow_left h 3))))
    have h := t35 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 12245484375 (Nat.pow_le_pow_left h 3))))
    have h := t36 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 606999375 (Nat.pow_le_pow_left h 3))))
    have h := t37 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 15174984375 (Nat.pow_le_pow_left h 3))))
    have h := t38 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 90 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 11683125 (Nat.pow_le_pow_left h 3))))
    have h := t39 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 292078125 (Nat.pow_le_pow_left h 3))))
    have h := t310 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 87 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 12729375 (Nat.pow_le_pow_left h 3))))
    have h := t311 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 318234375 (Nat.pow_le_pow_left h 3))))
    have h := t312 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 1201269375 (Nat.pow_le_pow_left h 3))))
    have h := t313 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11 hthree⟩

private lemma residue (b C K D T U e : ℕ) (hK : 1+K*b = C*D) (he : C*U = b*T+e) :
    T%C = (K*e)%C := by
  have hs : T+C*(K*U) = K*e+C*(D*T) := by
    rw [Nat.mul_left_comm C K, he, Nat.mul_add,
      ← Nat.mul_assoc K b, ← Nat.add_assoc, Nat.add_comm _ (K*e),
      ← Nat.mul_assoc C D, ← hK, Nat.add_mul, Nat.one_mul]
  calc
    _ = (T+C*(K*U))%C := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (K*e+C*(D*T))%C := by rw [hs]
    _ = _ := Nat.add_mul_mod_self_left _ _ _


theorem eliminate (b c T U e y : ℕ) (cert : ∃ K, Test b c K)
    (hs : c*U=b*T+e) (he : e ∈ [1,11]) (hb : b*T < 10^21)
    (hc : 0 < c) (hy : 41 ≤ y) (hy' : y ≤ 280)
    (yp : y.Prime) (dy : y ∣ T) (dy' : y+1 ∣ 2*U) : False := by
  have hg : Nat.gcd c b ∣ e := by
    have u : Nat.gcd c b ∣ c*U := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have t : Nat.gcd c b ∣ b*T := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rw [hs] at u
    exact (Nat.dvd_add_iff_right t).mpr u
  obtain ⟨K,hK⟩ := cert
  obtain ⟨⟨D,hD⟩, high, test⟩ := hK e he hg
  have ht : T < c := by
    by_contra! h
    exact hb.not_ge (high.trans (Nat.mul_le_mul_left _ h))
  have hT := residue b c K D T U e hD hs
  rw [Nat.mod_eq_of_lt ht] at hT
  dsimp only at test
  rw [← hT] at test
  have hthree : y%3 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) yp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have no := test hb y (Finset.mem_Icc.mpr ⟨hy,hy'⟩) dy hthree
  rw [← hs, Nat.mul_div_cancel_left _ hc] at no
  exact no dy'

end Linear
end OddBlock

namespace OddBlock
lemma cube (p : ℕ) (hp : p.Prime) : ds (pp p 2) = p^3+p^2+p+1 := by
  unfold pp ds
  rw [Nat.sum_divisors_prime_pow hp,show 2+1+1=4 by decide]
  simp [Finset.sum_range_succ]; ring

set_option maxHeartbeats 1800000 in
theorem forbid (A B p k y z w u q E : ℕ) (hzone : Zones A B)
    (hp : p.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (hp0 : 41 ≤ p) (h0 : 41 ≤ y) (h1 : y < z) (h2 : z < w) (h3 : w < u) (h4 : u < q)
    (hk : k ≤ 2) (hx : k = 0 → ¬ Bad A ∧ p < y)
    (hE : E = 2 ∨ E = 22) (hb : B*pp p k*(y*z*w*u*q) < 10^21)
    (he : A*ds (pp p k)*((y+1)*(z+1)*(w+1)*(u+1)*(q+1)) =
      2*(B*pp p k*(y*z*w*u*q))+E) : False := by
  let W := (y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let T := y*z*w*u*q
  let C := A*ds (pp p k)
  let D := B*pp p k
  have b : 6451875 ≤ B := by rcases hzone with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have sm (h : k=0) : 161296875 ≤ B := by
    have hne := (hx h).1
    rcases hzone with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | decide | exact False.elim (hne (by decide))
  have d : 161296875*41 ≤ D := by
    unfold D pp
    by_cases h : k = 0
    · rw [h,show 0+1=1 by decide,pow_one]
      exact Nat.mul_le_mul (sm h) hp0
    have ho : 41^2 ≤ p^(k+1) := le_trans (Nat.pow_le_pow_left hp0 _)
      (Nat.pow_le_pow_right hp.pos (by omega))
    exact le_trans (by decide) (Nat.mul_le_mul b ho)
  have low : y^5 ≤ T := by
    simp only [T, pow_succ, pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl y) h1.le) (by omega)) (by omega)) (by omega)
  have yu : y ≤ 280 := by
    by_contra! h
    apply hb.not_ge
    exact le_trans (by decide) (Nat.mul_le_mul d ((Nat.pow_le_pow_left h _).trans low))
  have hi : D*41^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left D ((Nat.pow_le_pow_left h0 _).trans low)) hb
  unfold D at hi
  have ct : ∃ K, Linear.Test D (16*C) K := by
    unfold D C
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with h|h|h
    · have b0 := sm h
      obtain ⟨hx1,hx2⟩ := hx h
      have hu' : p ≤ 136 := by
        by_contra! hhi
        apply hb.not_ge
        unfold pp
        rw [h,show 0+1=1 by decide,pow_one]
        exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul b0 hhi)
          ((Nat.pow_le_pow_left (le_trans hhi hx2.le) _).trans low))
      rw [h,singleton p hp]
      rw [h] at hi
      exact Linear.row1 A B p hzone hp hp0 hx1 hi hu'
    · rw [h,square p hp]
      rw [h] at hi
      have h3 : ¬3 ∣ p*p+p+1 := by
        intro e
        rw [h,square p hp] at he
        have hh := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e A) ((y+1)*(z+1)*(w+1)*(u+1)*(q+1))
        have db : 3 ∣ B := by rcases hzone with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
        have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (pp p 1)) (y*z*w*u*q)
        omega
      exact Linear.row2 A B p hzone hp hp0 h3 hi
    · rw [h,cube p hp]
      rw [h] at hi
      exact Linear.row3 A B p hzone hp hp0 hi
  have c : 0 < 16*C := by
    have : 0 < A := by rcases hzone with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    unfold C
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · rw [singleton p hp];positivity
    · rw [square p hp];positivity
    · rw [cube p hp];positivity
  have odd (a : ℕ) (pr : a.Prime) (hl : 41 ≤ a) : 2 ∣ a+1 := by
    have := pr.eq_two_or_odd;omega
  have ht : 16 ∣ (z+1)*(w+1)*(u+1)*(q+1) := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (odd z hz (by omega)) (odd w hw (by omega)))
    (odd u hu (by omega))) (odd q hq (by omega))
  have hW : 32 ∣ W := by
    have h := Nat.mul_dvd_mul (odd y hy h0) ht
    convert h using 1
    unfold W
    ac_rfl
  have hyw : 16*(y+1) ∣ W := by
    have h := Nat.mul_dvd_mul ht (dvd_refl (y+1))
    convert h using 1
    unfold W
    ac_rfl
  obtain ⟨U,hU⟩ := hW
  have hyU : y+1 ∣ 2*U := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16)
    rw [← Nat.mul_assoc, show 16*2=32 by decide, ← hU]
    exact hyw
  obtain ⟨e,he',rfl⟩ : ∃ e ∈ [1,11], E = 2*e := by
    rcases hE with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
  have hel : 16*C*U = D*T+e := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    change C*W = 2*(D*T)+2*e at he
    rw [hU] at he
    rw [Nat.mul_add 2 (D*T) e, ← he, show 32 = 2*16 by decide]
    ac_rfl
  exact Linear.eliminate D _ T U e y ct hel he' hb c h0 yu hy ⟨z*w*u*q, by unfold T; ac_rfl⟩ hyU

end OddBlock

namespace OddBlock

def geom (p e : ℕ) := ∑ i ∈ Finset.range (e+1), p^i
def coeff (b v c d : ℕ) := 13*geom 5 (v+2)*geom 31 (c+1)*geom b (d+1)
def w0 (b v c d : ℕ) := 5^v*31^c*b^d
def fixed (b v c d : ℕ) := 225*31*b*w0 b v c d

set_option maxHeartbeats 18600000 in
lemma enumerate :
    ∀ b ∈ [43, 47, 53, 59, 61, 67, 71, 73, 79, 83], ∀ v ∈ Finset.range 8, ∀ c ∈ Finset.range 4, ∀ d ∈ Finset.range 4,
    w0 b v c d < 246000 →
    225*31*b*(b+1)*(b+2)*(b+3)*(b+4)*(b+5)*(b+6)*w0 b v c d < 10^21 →
    let A := coeff b v c d
    3 ∣ A ∨ 5 ∣ A ∨ 31 ∣ A ∨ b ∣ A ∨
      (25 ≤ w0 b v c d ∧ (¬ Bad A → 625 ≤ w0 b v c d) ∧ Zones A (fixed b v c d)) := by
  unfold Zones
  decide +kernel

namespace Row

variable (r : Row)

def front := base r.v*pp r.a r.c*pp r.b r.d
def sumfront := ds (base r.v)*ds (pp r.a r.c)*ds (pp r.b r.d)
def tailwt := r.x^r.i*r.y^r.j*r.z^r.k*r.w^r.l*r.u^r.t*r.q^r.g
def cnt := r.i+r.j+r.k+r.l+r.t+r.g

lemma simple (ha : r.a=31) : r.front = fixed r.b r.v r.c r.d := by
  unfold front base pp fixed w0
  rw [ha,pow_add,pow_succ,pow_succ]
  ring

lemma sumsimple (ha : r.a=31) : r.sumfront = coeff r.b r.v r.c r.d := by
  have h : ds (base r.v) = ds 9*ds (5^(r.v+2)) :=
    ((by decide : Nat.Coprime 9 5).pow_right _).sum_divisors_mul
  unfold sumfront
  rw [ha,h, show ds 9=13 by decide]
  unfold coeff geom ds pp
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 31),Nat.sum_divisors_prime_pow r.bp]

lemma not11 : ¬11 ∣ r.n := by
  have pr : Nat.Prime 11 := by decide
  rw [expand]
  intro hd
  rcases pr.dvd_mul.mp hd with h|h
  · exact (by decide : ¬11 ∣ 225) h
  rcases pr.dvd_mul.mp h with h|h
  · exact (by decide : ¬11 ∣ 5) (pr.dvd_of_dvd_pow h)
  have := r.support 11 pr h
  have h0 := r.h0;have h1 := r.h1;have h2 := r.h2;have h3 := r.h3
  have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  omega

lemma sig_dvd : r.sumfront ∣ r.sig := by
  unfold sig sumfront
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _

set_option maxHeartbeats 1600000 in
lemma zone (ha : r.a=31) (hb : 43 ≤ r.b ∧ r.b ≤ 83) (hs : r.n < 10^21)
    (E : ℕ) (hE : E=2 ∨ E=22) (he : r.sig = 2*r.n+E) :
    Zones r.sumfront r.front ∧ r.cnt ≤ 2 ∧
      (r.cnt=2 → Bad r.sumfront) := by
  have h3 : 3 ∣ r.n := by rw [expand];exact dvd_mul_of_dvd_left (by decide) _
  have h5 : 5 ∣ r.n := by rw [expand];exact dvd_mul_of_dvd_left (by decide) _
  have hp : 31*r.b ∣ r.n := by
    rw [form]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact ⟨r.x*r.y*r.z*r.w*r.u*r.q,by unfold P;rw [ha];ac_rfl⟩
  have d1 : 31 ∣ r.n := dvd_trans (dvd_mul_right _ _) hp
  have d2 : r.b ∣ r.n := dvd_trans (dvd_mul_left _ _) hp
  have lim : w0 r.b r.v r.c r.d*r.tailwt < 246000 := by
    have h := r.small hs
    rw [show w0 r.b r.v r.c r.d*r.tailwt = 5^r.v*r.wgt by unfold w0 wgt tailwt;rw [ha];ac_rfl]
    exact h
  have ht : 41^r.cnt ≤ r.tailwt := by
    unfold cnt tailwt
    simp only [pow_add]
    obtain ⟨_,hx,hy,hz,hw,hu,hq⟩ := r.lower
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left (by omega : 41 ≤ r.y) _))
      (Nat.pow_le_pow_left (by omega : 41 ≤ r.z) _)) (Nat.pow_le_pow_left (by omega : 41 ≤ r.w) _))
      (Nat.pow_le_pow_left (by omega : 41 ≤ r.u) _)) (Nat.pow_le_pow_left (by omega : 41 ≤ r.q) _)
  have lw := lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (lt_of_lt_of_le (by positivity : 0 < 41^r.cnt) ht)) lim
  have cnt := r.size hs
  unfold count at cnt
  have hv : r.v < 8 := by
    by_contra! h
    apply lw.not_ge
    unfold w0
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 5) h) (Nat.one_le_pow r.c 31 (by decide)))
      (Nat.one_le_pow r.d r.b r.bp.pos))
  have hx0 := r.h2
  have hy0 := r.h3
  have hz0 := r.h4
  have hw0 := r.h5
  have hu0 := r.h6
  have hq0 := r.h7
  have ms : 225*31*r.b*(r.b+1)*(r.b+2)*(r.b+3)*(r.b+4)*(r.b+5)*(r.b+6)*w0 r.b r.v r.c r.d < 10^21 := by
    apply lt_of_le_of_lt _ hs
    rw [r.form, show 5^r.v*r.wgt = w0 r.b r.v r.c r.d*r.tailwt by
      unfold wgt tailwt w0
      rw [ha]
      ac_rfl]
    refine Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by positivity : 0 < 41^r.cnt) ht))
    unfold P
    rw [ha]
    simp only [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have plist : ∀ p ∈ Finset.Icc 43 83, Nat.Prime p → p ∈ [43, 47, 53, 59, 61, 67, 71, 73, 79, 83] := by decide
  have cases := enumerate r.b (plist _ (Finset.mem_Icc.mpr hb) r.bp) r.v (Finset.mem_range.mpr hv)
    r.c (Finset.mem_range.mpr (by omega)) r.d (Finset.mem_range.mpr (by omega)) lw ms
  dsimp only at cases
  rw [← r.sumsimple ha,← r.simple ha] at cases
  have hd := r.sig_dvd
  rw [he] at hd
  rcases cases with h|h|h|h|⟨low,high,hz⟩
  · have := h.trans hd;omega
  · have := h.trans hd;omega
  · have := h.trans hd;omega
  · have ht := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d2 2)).mpr (h.trans hd)
    have := Nat.le_of_dvd (by omega : 0 < E) ht
    omega
  refine ⟨hz,?_,?_⟩
  · by_contra! h
    exact lim.not_ge (le_trans (by decide) (Nat.mul_le_mul low
      ((Nat.pow_le_pow_right (by decide : 0 < 41) h).trans ht)))
  · intro e
    by_contra h
    rw [e] at ht
    exact lim.not_ge (le_trans (by decide) (Nat.mul_le_mul (high h) ht))

end Row
end OddBlock

namespace OddBlock

def Res (s i : ℕ) : Prop := s%3 = 0 ∨ s%3 = i

lemma Res.mul {s t i j : ℕ} (h : Res s i) (k : Res t j) : Res (s*t) ((i*j)%3) := by
  unfold Res
  rw [Nat.mul_mod]
  rcases h with a|a <;> rcases k with b|b <;> simp [a,b]

lemma resPrime {p : ℕ} (hp : p.Prime) (hl : 41 ≤ p) : Res (p+1) 2 := by
  have h₁ : ¬3 ∣ p := fun hd =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd).not_lt (by omega)
  unfold Res
  omega

lemma resSquare (p : ℕ) : Res (p*p+p+1) 1 := by
  unfold Res
  rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod]
  have : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases this with h|h|h <;> rw [h] <;> decide


def Color (s k : ℕ) := Res s (k%2+1)

theorem Color.mul {s t k l : ℕ} (h : Color s k) (g : Color t l) :
    Color (s*t) (k+l) := by
  unfold Color at *
  have eq : (k+l)%2+1 = ((k%2+1)*(l%2+1))%3 := by
    have a : k%2=0 ∨ k%2=1 := by omega
    have b : l%2=0 ∨ l%2=1 := by omega
    rw [Nat.add_mod]
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> decide
  rw [eq]
  exact h.mul g

lemma colorPow (p k : ℕ) (hp : p.Prime) (hl : 41 ≤ p) (hk : k ≤ 1) :
    Color (ds (pp p k)) (k+1) := by
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [singleton p hp]
    exact resPrime hp hl
  · rw [square p hp]
    exact resSquare p

namespace Row
variable (r : Row)

lemma uneven (E : ℕ) (hE : E=2 ∨ E=22) (he : r.sig = 2*r.n+E)
    (hpar : r.cnt=0 ∨ r.cnt=2)
    (hi : r.i ≤ 1) (hj : r.j ≤ 1) (hk : r.k ≤ 1) (hl : r.l ≤ 1) (ht : r.t ≤ 1) (hg : r.g ≤ 1) :
    ¬ Bad r.sumfront := by
  intro ha
  have h3 : 3 ∣ r.n := by rw [r.expand];exact dvd_mul_of_dvd_left (by decide) _
  have h11 := r.not11
  have hsig : 11 ∣ r.sig := dvd_trans ha.2 r.sig_dvd
  obtain ⟨_,lx,ly,lz,lw,lu,lq⟩ := r.lower
  have h0 : Color r.sumfront 0 := by unfold Color Res;exact Or.inr ha.1
  have hc := (Color.mul (Color.mul (Color.mul (Color.mul (Color.mul (Color.mul h0 (colorPow _ r.i r.xp (by omega) hi)) (colorPow _ r.j r.yp (by omega) hj)) (colorPow _ r.k r.zp (by omega) hk)) (colorPow _ r.l r.wp (by omega) hl)) (colorPow _ r.t r.up (by omega) ht)) (colorPow _ r.g r.qp (by omega) hg))
  unfold Color at hc
  have hmod : (0+(r.i+1)+(r.j+1)+(r.k+1)+(r.l+1)+(r.t+1)+(r.g+1))%2+1=1 := by unfold cnt at hpar;omega
  rw [hmod] at hc
  change Res r.sig 1 at hc
  unfold Res at hc
  clear * - h3 h11 hsig he hE hc
  omega

set_option maxHeartbeats 4200000 in
lemma no_gap (ha : r.a=31) (hb : 43 ≤ r.b ∧ r.b ≤ 83) (hs : r.n < 10^21) (E : ℕ)
    (hE : E=2 ∨ E=22) : r.sig ≠ 2*r.n+E := by
  intro he
  obtain ⟨hzones,hcnt,htwo⟩ := r.zone ha hb hs E hE he
  have constraint : r.cnt = 2 → r.i=2 ∨ r.j=2 ∨ r.k=2 ∨ r.l=2 ∨ r.t=2 ∨ r.g=2 := by
    intro h
    by_contra h1
    exact r.uneven E hE he (Or.inr h) (by unfold cnt at h;omega) (by unfold cnt at h;omega)
      (by unfold cnt at h;omega) (by unfold cnt at h;omega) (by unfold cnt at h;omega)
      (by unfold cnt at h;omega) (htwo h)
  have hzero : r.cnt = 0 → ¬ Bad r.sumfront := by
    intro h
    exact r.uneven E hE he (Or.inl h) (by unfold cnt at h;omega) (by unfold cnt at h;omega)
      (by unfold cnt at h;omega) (by unfold cnt at h;omega)
      (by unfold cnt at h;omega) (by unfold cnt at h;omega)
  unfold cnt at hcnt constraint hzero
  have split : (r.j=0 ∧ r.k=0 ∧ r.l=0 ∧ r.t=0 ∧ r.g=0) ∨
      (r.i=0 ∧ r.k=0 ∧ r.l=0 ∧ r.t=0 ∧ r.g=0 ∧ 0<r.j) ∨
      (r.i=0 ∧ r.j=0 ∧ r.l=0 ∧ r.t=0 ∧ r.g=0 ∧ 0<r.k) ∨
      (r.i=0 ∧ r.j=0 ∧ r.k=0 ∧ r.t=0 ∧ r.g=0 ∧ 0<r.l) ∨
      (r.i=0 ∧ r.j=0 ∧ r.k=0 ∧ r.l=0 ∧ r.g=0 ∧ 0<r.t) ∨
      (r.i=0 ∧ r.j=0 ∧ r.k=0 ∧ r.l=0 ∧ r.t=0 ∧ 0<r.g) := by
    clear * - hcnt constraint
    by_cases hi : r.i+r.j+r.k+r.l+r.t+r.g=2
    · rcases constraint hi with h|h|h|h|h|h
      · left;omega
      · right;left;omega
      · right;right;left;omega
      · right;right;right;left;omega
      · right;right;right;right;left;omega
      · right;right;right;right;right;omega
    clear constraint
    by_cases hj : r.j=0
    · by_cases hk : r.k=0
      · by_cases hl : r.l=0
        · by_cases ht : r.t=0
          · by_cases hg : r.g=0
            · left;omega
            · right;right;right;right;right;omega
          · right;right;right;right;left;omega
        · right;right;right;left;omega
      · right;right;left;omega
    · right;left;omega
  clear constraint htwo
  obtain ⟨_,lx,ly,lz,lw,lu,lq⟩ := r.lower
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  rcases split with ⟨ej,ek,el,et,eg⟩|
    ⟨ei,ek,el,et,eg,plus⟩|
    ⟨ei,ej,el,et,eg,plus⟩|
    ⟨ei,ej,ek,et,eg,plus⟩|
    ⟨ei,ej,ek,el,eg,plus⟩|
    ⟨ei,ej,ek,el,et,plus⟩
  · have eqn : r.n = r.front*pp r.x r.i*(r.y*r.z*r.w*r.u*r.q) := by
      unfold n front
      simp only [ej, ek, el, et, eg, pp, show 0+1=1 by decide, pow_one]
      ac_rfl
    have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*((r.y+1)*(r.z+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
      unfold sig sumfront
      rw [ej, ek, el, et, eg, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
      ac_rfl
    rw [eqn] at hs he
    rw [eqs] at he
    exact forbid r.sumfront r.front r.x r.i r.y r.z r.w r.u r.q E hzones
      r.xp r.yp r.zp r.wp r.up r.qp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun hi0 => ⟨hzero (by omega),by omega⟩) hE hs he
  · have eqn : r.n = r.front*pp r.y r.j*(r.x*r.z*r.w*r.u*r.q) := by
      unfold n front
      simp only [ei, ek, el, et, eg, pp, show 0+1=1 by decide, pow_one]
      ac_rfl
    have eqs : r.sig = r.sumfront*ds (pp r.y r.j)*((r.x+1)*(r.z+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
      unfold sig sumfront
      rw [ei, ek, el, et, eg, singleton _ r.xp, singleton _ r.zp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
      ac_rfl
    rw [eqn] at hs he
    rw [eqs] at he
    exact forbid r.sumfront r.front r.y r.j r.x r.z r.w r.u r.q E hzones
      r.yp r.xp r.zp r.wp r.up r.qp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro;omega) hE hs he
  · have eqn : r.n = r.front*pp r.z r.k*(r.x*r.y*r.w*r.u*r.q) := by
      unfold n front
      simp only [ei, ej, el, et, eg, pp, show 0+1=1 by decide, pow_one]
      ac_rfl
    have eqs : r.sig = r.sumfront*ds (pp r.z r.k)*((r.x+1)*(r.y+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
      unfold sig sumfront
      rw [ei, ej, el, et, eg, singleton _ r.xp, singleton _ r.yp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
      ac_rfl
    rw [eqn] at hs he
    rw [eqs] at he
    exact forbid r.sumfront r.front r.z r.k r.x r.y r.w r.u r.q E hzones
      r.zp r.xp r.yp r.wp r.up r.qp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro;omega) hE hs he
  · have eqn : r.n = r.front*pp r.w r.l*(r.x*r.y*r.z*r.u*r.q) := by
      unfold n front
      simp only [ei, ej, ek, et, eg, pp, show 0+1=1 by decide, pow_one]
      ac_rfl
    have eqs : r.sig = r.sumfront*ds (pp r.w r.l)*((r.x+1)*(r.y+1)*(r.z+1)*(r.u+1)*(r.q+1)) := by
      unfold sig sumfront
      rw [ei, ej, ek, et, eg, singleton _ r.xp, singleton _ r.yp, singleton _ r.zp, singleton _ r.up, singleton _ r.qp]
      ac_rfl
    rw [eqn] at hs he
    rw [eqs] at he
    exact forbid r.sumfront r.front r.w r.l r.x r.y r.z r.u r.q E hzones
      r.wp r.xp r.yp r.zp r.up r.qp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro;omega) hE hs he
  · have eqn : r.n = r.front*pp r.u r.t*(r.x*r.y*r.z*r.w*r.q) := by
      unfold n front
      simp only [ei, ej, ek, el, eg, pp, show 0+1=1 by decide, pow_one]
      ac_rfl
    have eqs : r.sig = r.sumfront*ds (pp r.u r.t)*((r.x+1)*(r.y+1)*(r.z+1)*(r.w+1)*(r.q+1)) := by
      unfold sig sumfront
      rw [ei, ej, ek, el, eg, singleton _ r.xp, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.qp]
      ac_rfl
    rw [eqn] at hs he
    rw [eqs] at he
    exact forbid r.sumfront r.front r.u r.t r.x r.y r.z r.w r.q E hzones
      r.up r.xp r.yp r.zp r.wp r.qp
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro;omega) hE hs he
  · have eqn : r.n = r.front*pp r.q r.g*(r.x*r.y*r.z*r.w*r.u) := by
      unfold n front
      simp only [ei, ej, ek, el, et, pp, show 0+1=1 by decide, pow_one]
      ac_rfl
    have eqs : r.sig = r.sumfront*ds (pp r.q r.g)*((r.x+1)*(r.y+1)*(r.z+1)*(r.w+1)*(r.u+1)) := by
      unfold sig sumfront
      rw [ei, ej, ek, el, et, singleton _ r.xp, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.up]
      ac_rfl
    rw [eqn] at hs he
    rw [eqs] at he
    exact forbid r.sumfront r.front r.q r.g r.x r.y r.z r.w r.u E hzones
      r.qp r.xp r.yp r.zp r.wp r.up
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro;omega) hE hs he

theorem close (ha : r.a=31) (hl : 43 ≤ r.b) (hs : r.n < 10^21)
    (hw : r.n.Weird) (hd : ∀ d ∈ r.n.properDivisors, d.Deficient) : False := by
  have hb := And.intro hl (r.bounds hw.1)
  have hsig : GoodSigma r.n := by
    change 4 ∣ ds r.n ∧ ds r.n ≠ 2*r.n+2 ∧ ds r.n ≠ 2*r.n+22
    rw [ds_eq]
    exact ⟨r.four (r.size hs),r.no_gap ha hb hs 2 (Or.inl rfl),r.no_gap ha hb hs 22 (Or.inr rfl)⟩
  have da : 31 ∣ r.m := by
    rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.b*r.x*r.y*r.z*r.w*r.u*r.q, by unfold P;rw [ha];ac_rfl⟩ _
  have seed := seedBase da
  rw [expand] at hw hsig hd
  exact no_weird 31 r.m r.v le_rfl seed r.mpos r.cop225 da
    (r.tail_dense hs ha hb.2) hsig hw hd

end Row
end OddBlock


namespace OddBlock

def Seven : Prop :=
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
  closes [(3, 2, true), (5, 2, false), (31, 1, false)] 43 7 (10 ^ 21)

set_option maxHeartbeats 2100000 in
theorem seven : Seven := by
  unfold Seven
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨s,s'⟩,xs,hsa,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨f,f'⟩,xs,hf,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨a,c⟩,xs,ha,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  obtain rfl : 3 = s := hsa.2.1
  obtain rfl : 2 = s' := hsa.2.2.2 rfl
  obtain rfl : 5 = f := hf.2.1
  have fx : 2 ≤ f' := hf.2.2.1
  obtain rfl : 31 = a := ha.2.1
  have hc : 1 ≤ c := ha.2.2.1
  obtain ⟨⟨b,d⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,g⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨h1,_,hbp,_,hd,h2,_,hxp,_,hi,h3,_,hyp,_,hj,h4,_,hzp,_,hk,h5,_,hwp,_,hl,h6,_,hup,_,ht,h7,_,hqp,_,hg,_⟩ := hys
  let r : Row := ⟨31,b,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,f'-2,
    ha.1,hbp,hxp,hyp,hzp,hwp,hup,hqp,le_rfl,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^f' * (31^c * (b^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,base,pp,r, Nat.sub_add_cancel fx, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide]
    ac_rfl
  rw [fm]
  exact r.close rfl h1

def Tail (ys : List (ℕ × ℕ)) (lo : ℕ) : Prop :=
  ys.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) lo

theorem Tail.lower {ys : List (ℕ × ℕ)} {s t : ℕ} (h : Tail ys t) (hle : s ≤ t) :
    Tail ys s := by
  cases ys with
  | nil => trivial
  | cons x xs => exact ⟨hle.trans h.1, h.2⟩

set_option maxHeartbeats 1800000 in
theorem all_three : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  have all := seven
  unfold Seven at all
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4
  dsimp only at all ⊢
  refine ⟨?_,?_,?_⟩
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨a,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨b,xs,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
    obtain ⟨c,xs,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
    obtain rfl := List.forall₂_nil_left_iff.mp h₃
    refine all [a,b,c] (ys) ⟨?_, ?_, by simpa using hlen⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc .nil))
    · have rest : Tail ys 45 := hys
      exact rest.lower (by decide : 43 ≤ 45)
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨a,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨b,xs,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
    obtain ⟨c,xs,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
    obtain ⟨⟨p43,e43⟩,xs,h43,r43,rfl⟩ := List.forall₂_cons_left_iff.mp h₃
    obtain rfl : 43 = p43 := h43.2.1
    obtain rfl := List.forall₂_nil_left_iff.mp r43
    refine all [a,b,c] ((43,e43) :: ys) ⟨?_, ?_, by simpa using hlen⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc .nil))
    · have rest : Tail ys 61 := hys
      refine ⟨by dsimp;decide,by dsimp;decide,h43.1,by dsimp;decide,h43.2.2.1,?_⟩
      exact rest.lower (by decide : 45 ≤ 61)
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨a,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨b,xs,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
    obtain ⟨c,xs,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
    obtain ⟨⟨p43,e43⟩,xs,h43,r43,rfl⟩ := List.forall₂_cons_left_iff.mp h₃
    obtain rfl : 43 = p43 := h43.2.1
    obtain ⟨⟨p47,e47⟩,xs,h47,r47,rfl⟩ := List.forall₂_cons_left_iff.mp r43
    obtain rfl : 47 = p47 := h47.2.1
    obtain rfl := List.forall₂_nil_left_iff.mp r47
    refine all [a,b,c] ((43,e43) :: (47,e47) :: ys) ⟨?_, ?_, by simpa using hlen⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc .nil))
    · have rest : Tail ys 69 := hys
      refine ⟨by dsimp;decide,by dsimp;decide,h43.1,by dsimp;decide,h43.2.2.1,?_⟩
      refine ⟨by dsimp;decide,by dsimp;decide,h47.1,by dsimp;decide,h47.2.2.1,?_⟩
      exact rest.lower (by decide : 49 ≤ 69)

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := OddBlock.all_three
