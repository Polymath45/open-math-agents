import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The 41 branch with seven arbitrary larger primes. The initial
subset-sum interval is established with 41 as the sole fixed large
prime. When 41 repeats, deficiency of proper divisors and a
five-variable AM-GM estimate bound the cofactor below 150.
After the elementary residue obstructions, explicit arithmetic
progressions are checked using the primes and their successors.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 41 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 41 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_start (d : ℕ) (hd : 0 < d) (hu : d ≤ 67*41) : Dense (41*d) := by
  intro x hx hxm
  by_cases h : x ≤ 67*41
  · exact ⟨41,dvd_mul_right _ _,by decide,hx,h⟩
  · have : 41 < d := by omega
    exact ⟨d,dvd_mul_left _ _,by omega,by omega,by omega⟩

theorem dense_mul (M p : ℕ) (hM : 41 ≤ M) (hp : 0 < p) (hle : p ≤ M)
    (h : Dense M) : Dense (M * p) := by
  intro x hx hxm
  by_cases h₁ : x ≤ M
  · obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h x hx h₁
    exact ⟨d,hd.trans (dvd_mul_right M p),hd₀,hd₁,hd₂⟩
  by_cases h₂ : x ≤ 67 * M
  · exact ⟨M,dvd_mul_right M p,hM,by omega,h₂⟩
  have hlo : 67 ≤ (x-1)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hhi : (x-1)/p < M := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h ((x-1)/p+1) (by omega) hhi
  refine ⟨d*p, Nat.mul_dvd_mul_right hd p, ?_, ?_, ?_⟩
  · exact hd₀.trans (Nat.le_mul_of_pos_right _ hp)
  · have := (Nat.le_div_iff_mul_le hp).1 (show d ≤ (x-1)/p by omega)
    omega
  · have hx' : (x-1)/p < 67*d := hd₂
    have := (Nat.div_lt_iff_lt_mul hp).1 hx'
    rw [← Nat.mul_assoc]
    omega

theorem dense_of (m A : ℕ) (ha : 41 ≤ A) (had : Dense A) (hb : A ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ A) : Dense m := by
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
set_option maxHeartbeats 2400000 in
private lemma bridge : Fills (insert 123 (insert 41 (↑digits : Set ℕ))) 274 := by
  intro t hl hu
  by_cases h : t ≤ 151
  · exact ((seed.addOne (d := 41) (by decide) (by decide)) t hl h).enlarge (Set.subset_insert _ _)
  by_cases h' : 191 ≤ t
  · obtain ⟨S,hs,he⟩ := (seed.addOne (d := 41) (by decide) (by decide)) (t-123)
      (by omega) (by omega)
    refine ⟨insert 123 S, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact Set.mem_insert _ _
      exact Set.mem_insert_of_mem _ (hs _ hv)
    · have hn : 123 ∉ S := fun hS => (by decide : 123 ∉ insert 41 (↑digits : Set ℕ)) (hs _ hS)
      rw [Finset.sum_insert hn, he]
      omega
  interval_cases t
  · exact ⟨{3, 5, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 25, 75, 41}, by decide, by decide⟩
  · exact ⟨{3, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15, 25, 75, 41}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{5, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 45, 123}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 9, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 25, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 15, 45, 75, 41}, by decide, by decide⟩
  · exact ⟨{5, 9, 15, 45, 75, 41}, by decide, by decide⟩

lemma seedBase {m : ℕ} (h41 : 41 ∣ m) :
    Fills (pool m 41) (110+178*41) := by
  have h2 := bridge
  have h3 := h2.addOne (d := 205) (by decide) (by decide)
  have h4 := h3.addOne (d := 369) (by decide) (by decide)
  have h5 := h4.addOne (d := 615) (by decide) (by decide)
  have h6 := h5.addOne (d := 1025) (by decide) (by decide)
  have h7 := h6.addOne (d := 1845) (by decide) (by decide)
  have h8 := h7.addOne (d := 3075) (by decide) (by decide)
  refine h8.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨41,h41,by decide,75,by decide,by decide⟩
  · exact ⟨41,h41,by decide,45,by decide,by decide⟩
  · exact ⟨41,h41,by decide,25,by decide,by decide⟩
  · exact ⟨41,h41,by decide,15,by decide,by decide⟩
  · exact ⟨41,h41,by decide,9,by decide,by decide⟩
  · exact ⟨41,h41,by decide,5,by decide,by decide⟩
  · exact ⟨41,h41,by decide,3,by decide,by decide⟩
  · exact ⟨41,h41,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 41) hd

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
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h41 : 41 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 41 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 41
    · subst d
      exact seedBase h41
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 41 ∣ m)
    (dense : Dense m)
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
    have cover := coverage m hm hc hb
      dense m (dvd_refl _) (by omega)
    exact liftPow m (by omega) (cover.enlarge (usable hm) (by omega)) j E (by omega) he
  obtain ⟨S, hs, es⟩ := h
  exact hexc ⟨S, fun {d} hd => Nat.mem_properDivisors.mpr (hs d hd), es⟩

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1600000 in
theorem sevenBounds (n m L d x y z w u q : ℕ)
    (hd : d.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h0 : 43 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*41*d*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 41*d*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) :
    Dense m ∧ L < 60000 := by
  have lox : 47 ≤ x := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 44 46, ¬ Nat.Prime p := by decide
    exact test x (Finset.mem_Icc.mpr (by omega)) hx
  have loy : 53 ≤ y := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 48 52, ¬ Nat.Prime p := by decide
    exact test y (Finset.mem_Icc.mpr (by omega)) hy
  have loz : 59 ≤ z := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 54 58, ¬ Nat.Prime p := by decide
    exact test z (Finset.mem_Icc.mpr (by omega)) hz
  have low : 61 ≤ w := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 60 60, ¬ Nat.Prime p := by decide
    exact test w (Finset.mem_Icc.mpr (by omega)) hw
  have lou : 67 ≤ u := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 62 66, ¬ Nat.Prime p := by decide
    exact test u (Finset.mem_Icc.mpr (by omega)) hu
  have loq : 71 ≤ q := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 68 70, ¬ Nat.Prime p := by decide
    exact test q (Finset.mem_Icc.mpr (by omega)) hq
  have small : L < 60000 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*47*53*59*61*67*71*60000 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ d)) (by omega : 47 ≤ x)) (by omega : 53 ≤ y)) (by omega : 59 ≤ z)) (by omega : 61 ≤ w)) (by omega : 67 ≤ u)) (by omega : 71 ≤ q)) h
  have upd : d ≤ 2747 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*2747*2747*2747*2747*2747*2747*2747*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 2747 ≤ d)) (by omega : 2747 ≤ x)) (by omega : 2747 ≤ y)) (by omega : 2747 ≤ z)) (by omega : 2747 ≤ w)) (by omega : 2747 ≤ u)) (by omega : 2747 ≤ q)) hL
  have upx : x ≤ 1763 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*1763*1763*1763*1763*1763*1763*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ d)) (by omega : 1763 ≤ x)) (by omega : 1763 ≤ y)) (by omega : 1763 ≤ z)) (by omega : 1763 ≤ w)) (by omega : 1763 ≤ u)) (by omega : 1763 ≤ q)) hL
  have upy : y ≤ 75809 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*43*75809*75809*75809*75809*75809*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ d)) (by omega : 43 ≤ x)) (by omega : 75809 ≤ y)) (by omega : 75809 ≤ z)) (by omega : 75809 ≤ w)) (by omega : 75809 ≤ u)) (by omega : 75809 ≤ q)) hL
  have upz : z ≤ 3259787 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*43*43*3259787*3259787*3259787*3259787*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ d)) (by omega : 43 ≤ x)) (by omega : 43 ≤ y)) (by omega : 3259787 ≤ z)) (by omega : 3259787 ≤ w)) (by omega : 3259787 ≤ u)) (by omega : 3259787 ≤ q)) hL
  have upq : q ≤ 140170841 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*43*43*43*43*43*140170841*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ d)) (by omega : 43 ≤ x)) (by omega : 43 ≤ y)) (by omega : 43 ≤ z)) (by omega : 43 ≤ w)) (by omega : 43 ≤ u)) (by omega : 140170841 ≤ q)) hL
  have base := dense_start d hd.pos upd
  have bd := Nat.mul_le_mul_left 41 h0
  have bx' := Nat.mul_le_mul bd (by omega : 43 ≤ x)
  have by' := Nat.mul_le_mul bx' (by omega : 43 ≤ y)
  have bz' := Nat.mul_le_mul by' (by omega : 43 ≤ z)
  have dx := dense_mul _ x (by omega) hx.pos (upx.trans bd) base
  have dy := dense_mul _ y (by omega) hy.pos (upy.trans bx') dx
  have dz := dense_mul _ z (by omega) hz.pos (upz.trans by') dy
  exact ⟨dense_of m _ (by omega : 41 ≤ 41*d*x*y*z) dz hm
    (fun p pr h => (hp p pr h).trans (upq.trans bz')),small⟩

end OddBlock

-- Original target for isolated testing.

namespace OddBlock

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m d x y z w u q R v F : ℕ, d.Prime → x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  43 ≤ d → d < x → x < y → y < z → z < w → w < u → u < q →
  m = 41*d*x*y*z*w*u*q*(41^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨a,a'⟩,xs₁,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨b,b'⟩,xs₂,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨c,c'⟩,xs₃,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 2 = a' := ha.2.2.2 rfl
  obtain rfl : 5 = b := hb.2.1
  have hb' : 2 ≤ b' := hb.2.2.1
  obtain rfl : 41 = c := hc.2.1
  obtain ⟨⟨d,d'⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hd,_,hdp,_,hdp0,hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 41^c' * (d^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let R :=
    d^(d'-1) * x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 41*d*x*y*z*w*u*q*(41^(c'-1)*R) := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m R
    rw [splitpow 41 c' hc.2.2.1, splitpow d d' hdp0,
      splitpow x i hi, splitpow y j hj, splitpow z k hk, splitpow w l hl, splitpow u t ht, splitpow q r hr]
    ac_rfl
  have hpos : 0 < m := by
    have := hdp.pos
    have := hxp.pos
    have := hyp.pos
    have := hzp.pos
    have := hwp.pos
    have := hup.pos
    have := hqp.pos
    unfold m
    positivity
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 41 ∨ p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hdp).mp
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
    · have := (Nat.prime_dvd_prime_iff_eq hp hup).mp (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpm)
      omega
  have htail (p : ℕ) (hp : p.Prime) (hpr : p ∣ R) :
      p=d ∨ p=x ∨ p=y ∨ p=z ∨ p=w ∨ p=u ∨ p=q := by
    simp only [R, hp.dvd_mul] at hpr
    rcases hpr with ((((((ht|ht)|ht)|ht)|ht)|ht)|ht)
    · have := (Nat.prime_dvd_prime_iff_eq hp hdp).mp (hp.dvd_of_dvd_pow ht)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hxp).mp (hp.dvd_of_dvd_pow ht)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hyp).mp (hp.dvd_of_dvd_pow ht)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hzp).mp (hp.dvd_of_dvd_pow ht)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hwp).mp (hp.dvd_of_dvd_pow ht)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hup).mp (hp.dvd_of_dvd_pow ht)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow ht)
      omega
  have hcop : Nat.Coprime 225 m := by
    have small (p : ℕ) (hp : p.Prime) (hlt : p < 37) : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.mpr fun hdv => by have := hsupport p hp hdv; omega
    rw [show 225 = 3^2*5^2 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(small 3 (by decide) (by decide)).pow_left 2, (small 5 (by decide) (by decide)).pow_left 2⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have bpow : 5 ^ b' = 5^2 * 5^(b'-2) := by rw [← pow_add, show 2+(b'-2)=b' by omega]
  rw [bpow, Nat.mul_assoc (5^2) (5^(b'-2)),
      ← Nat.mul_assoc (3^2) (5^2), show 3^2*5^2 = 225 by decide]
  have hd53 : 43 ≤ d := hd
  exact h m d x y z w u q R (b'-2) (c'-1) hdp hxp hyp hzp hwp hup hqp hd53
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hfac hpos hcop (fun p hp hdv => by have := hsupport p hp hdv; omega) htail

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1200000 in
/-- At least one of the first four tail primes is a singleton. -/
theorem congruences (n d x y z w u q L : ℕ) (hd : d.Prime) (hd0 : 43 ≤ d) (hdx : d < x) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (heq : n = 225*d*41*x*y*z*w*u*q*L) (hp : 0 < n) (hs : L < 60000)
    (hbad : ¬ 41 ∣ L) : 12 ∣ ∑ d ∈ n.divisors, d := by
  have notAll : ¬ (x ∣ L ∧ y ∣ L ∧ z ∣ L ∧ w ∣ L) := by
    rintro ⟨hxL, hyL, hzL, hwL⟩
    have hL : 0 < L := Nat.pos_of_ne_zero fun e => by simp [heq, e] at hp
    have hxy := (Nat.coprime_primes hx hy).mpr h2.ne
    have hxyz : Nat.Coprime (x*y) z := Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes hx hz).mpr (by omega), (Nat.coprime_primes hy hz).mpr (by omega)⟩
    have hxyzw : Nat.Coprime (x*y*z) w := by
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨(Nat.coprime_primes hx hw).mpr (by omega), (Nat.coprime_primes hy hw).mpr
        (by omega)⟩, (Nat.coprime_primes hz hw).mpr h4.ne⟩
    have hl := Nat.le_of_dvd hL (hxyzw.mul_dvd_of_dvd_of_dvd (hxyz.mul_dvd_of_dvd_of_dvd
      (hxy.mul_dvd_of_dvd_of_dvd hxL hyL) hzL) hwL)
    have hy' : 43 ≤ y := by omega
    have hz' : 43 ≤ z := by omega
    have hw' : 43 ≤ w := by omega
    have hu' : 43 ≤ u := by omega
    have hq' : 43 ≤ q := by omega
    have e := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz') hw'
    exact hs.not_ge (le_trans (by decide) (le_trans e hl))
  obtain ⟨a,t,r,s,ha,ht,hr,sp,alo,tlo,rlo,slo,au,at',ar,as',aL,prod⟩ :
      ∃ a t r s : ℕ, a.Prime ∧ t.Prime ∧ r.Prime ∧ s.Prime ∧
        d < a ∧ 43 ≤ t ∧ 43 ≤ r ∧ 43 ≤ s ∧ a < u ∧ a ≠ t ∧ a ≠ r ∧ a ≠ s ∧
        ¬ a ∣ L ∧ x*y*z*w = a*t*r*s := by
    by_cases hx' : x ∣ L
    · by_cases hy' : y ∣ L
      · by_cases hz' : z ∣ L
        · exact ⟨w,x,y,z,hw,hx,hy,hz,by omega,h1,by omega,by omega,h5,
            by omega,by omega,by omega,fun h => notAll ⟨hx',hy',hz',h⟩,by ac_rfl⟩
        · exact ⟨z,x,y,w,hz,hx,hy,hw,by omega,h1,by omega,by omega,by omega,
            by omega,by omega,by omega,hz',by ac_rfl⟩
      · exact ⟨y,x,z,w,hy,hx,hz,hw,by omega,h1,by omega,by omega,by omega,
          by omega,by omega,by omega,hy',by ac_rfl⟩
    · exact ⟨x,y,z,w,hx,hy,hz,hw,hdx,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,hx',rfl⟩
  let M := 225*d*41*t*r*s*u*q*L
  have haM : a.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 41) : a.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) ha
    unfold M
    rw [show 225 = 15*15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      (Nat.coprime_primes ha hd).mpr (by omega)⟩, small 41 (by decide) (by decide)⟩,
      (Nat.coprime_primes ha ht).mpr at'⟩, (Nat.coprime_primes ha hr).mpr ar⟩,
      (Nat.coprime_primes ha sp).mpr as'⟩, (Nat.coprime_primes ha hu).mpr au.ne⟩,
      (Nat.coprime_primes ha hq).mpr (by omega)⟩, ha.coprime_iff_not_dvd.mpr aL⟩
  have h6m : 6 ∣ ∑ d ∈ M.divisors, d := by
    have hm : M = 41*(225*d*t*r*s*u*q*L) := by unfold M; ac_rfl
    rw [hm]
    apply (show 6 ∣ 41+1 by decide).trans
    have hpr : Nat.Prime 41 := by decide
    apply sigma_dvd 41 _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,(Nat.coprime_primes hpr hd).mpr (by omega)⟩, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hr).mpr (by omega)⟩, (Nat.coprime_primes hpr sp).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hu).mpr (by omega)⟩, (Nat.coprime_primes hpr hq).mpr (by omega)⟩,
      hpr.coprime_iff_not_dvd.mpr hbad⟩
  have hn : n = a*M := by
    rw [heq, show 225*d*41*x*y*z*w = 225*d*41*(x*y*z*w) by ac_rfl, prod]
    unfold M
    ac_rfl
  have ha2 : 2 ∣ a+1 := by have := ha.eq_two_or_odd; omega
  rw [hn, haM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr ha, add_comm 1]
  exact Nat.mul_dvd_mul ha2 h6m

end OddBlock

namespace OddBlock

def ds (k : ℕ) := ∑ i ∈ k.divisors, i

lemma ds_append {a p : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ds (a*p) = ds a * (p+1) := by
  have h : ds p = p+1 := by
    unfold ds
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, add_comm]
  exact hc.sum_divisors_mul.trans (congrArg (ds a * ·) h)

lemma ds_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ds (a*b) = ds a * ds b := h.sum_divisors_mul

lemma ds_five (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 43 ≤ p → Nat.Coprime A p)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
    ds (A*x*y*z*w*u) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)) := by
  have aux {a p : ℕ} (h : 0 < a) (hap : a < p) (hp : p.Prime) : a.Coprime p :=
    (Nat.coprime_of_lt_prime h.ne' hap hp).symm
  have cU : Nat.Coprime (A*x*y*z*w) u := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨ha u hu (by omega), aux hx.pos (by omega) hu⟩, aux hy.pos (by omega) hu⟩,
      aux hz.pos (by omega) hu⟩, aux hw.pos h5 hu⟩
  rw [ds_append hu cU, ds_append hw (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
        ⟨Nat.coprime_mul_iff_left.mpr ⟨ha w hw (by omega), aux hx.pos (by omega) hw⟩,
          aux hy.pos (by omega) hw⟩, aux hz.pos h4 hw⟩),
      ds_append hz (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
        ⟨ha z hz (by omega), aux hx.pos (by omega) hz⟩, aux hy.pos h3 hz⟩),
      ds_append hy (Nat.coprime_mul_iff_left.mpr ⟨ha y hy (by omega), aux hx.pos h2 hy⟩),
      ds_append hx (ha x hx h1)]
  ac_rfl

lemma ds_six (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 43 ≤ p → Nat.Coprime A p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    ds (A*x*y*z*w*u*q) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) := by
  have c : Nat.Coprime (A*x*y*z*w*u) q := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨ha q hq (by omega), (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩, (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩, (Nat.coprime_primes hu hq).mpr (by omega)⟩
  rw [ds_append hq c, ds_five A ha x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, Nat.mul_assoc]

lemma ds_seed (b f : ℕ) :
    ds (9*5^b*41^f) = 13*ds (5^b)*ds (41^f) := by
  have h : Nat.Coprime (9*5^b) (41^f) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 41).pow_left _⟩
  rw [ds_mul h, ds_mul ((by decide : Nat.Coprime 9 5).pow_right b), show ds 9 = 13 by decide]

lemma seedCop (b f p : ℕ) (hp : p.Prime) (hl : 43 ≤ p) : Nat.Coprime (9*5^b*41^f) p := by
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 41) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left b⟩,
    (sm 41 (by decide) (by decide)).pow_left f⟩

lemma sum5_2 : ds (5^2) = 31 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
  decide

lemma sum5_3 : ds (5^3) = 156 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
  decide

lemma sum5_4 : ds (5^4) = 781 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
  decide

lemma sum5_5 : ds (5^5) = 3906 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
  decide

lemma sum41_1 : ds (41^1) = 42 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 41)]
  decide

lemma sum41_2 : ds (41^2) = 1723 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 41)]
  decide

lemma sum41_3 : ds (41^3) = 70644 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 41)]
  decide

lemma deficientBound (n T : ℕ) (ht : T ∈ n.properDivisors)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : ds T < 2*T := by
  have h := hd T ht
  unfold Nat.Deficient at h
  unfold ds
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
  omega


lemma sum41_fixed : ds 378225 = 694369 := by
  rw [show 378225 = 9*5^2*41^2 by decide, ds_seed, sum5_2, sum41_2]

lemma cop41_fixed (p : ℕ) (hp : p.Prime) (h1 : 43 ≤ p) : Nat.Coprime 378225 p :=
  seedCop 2 2 p hp h1

lemma sqSum {p : ℕ} (hp : p.Prime) : ds (p^2) = p*p+p+1 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two]
  ring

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

private lemma eightMean (a b c d e f g h : ℕ) :
    8^8 * ((a*b*c*d)*(e*f*g*h)) ≤ ((a+b+c+d)+(e+f+g+h))^8 := by
  let X := a+b+c+d
  let Y := e+f+g+h
  calc
    _ = 4^4 * ((4^4*(a*b*c*d))*(4^4*(e*f*g*h))) := by ring
    _ ≤ 4^4 * (X^4 * Y^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (fourMean a b c d) (fourMean e f g h))
    _ = (4*X*Y)^4 := by rw [mul_pow,mul_pow,mul_assoc]
    _ ≤ ((X+Y)^2)^4 := Nat.pow_le_pow_left (four_mul_le_sq_add _ _) 4
    _ = _ := (pow_mul (X+Y) 2 4).symm

/-- Pad to eight entries with three copies of the arithmetic mean.
Multiplication by five makes every entry integral. -/
private lemma fiveMean (a b c d e : ℕ) : 5^5 * (a*b*c*d*e) ≤ (a+b+c+d+e)^5 := by
  let S := a+b+c+d+e
  by_cases hs : S = 0
  · have ha : a = 0 := by unfold S at hs; omega
    simp [ha]
  have pad := eightMean (5*a) (5*b) (5*c) (5*d) (5*e) S S S
  have hadd : (5*a+5*b+5*c+5*d)+(5*e+S+S+S) = 8*S := by unfold S; omega
  rw [hadd, mul_pow] at pad
  have hp : 0 < 8^8*S^3 := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pos_of_ne_zero hs))
  apply Nat.le_of_mul_le_mul_left _ hp
  change _ ≤ 8^8*S^3*S^5
  calc
    _ = 8^8*((5*a*(5*b)*(5*c)*(5*d))*(5*e*S*S*S)) := by ring
    _ ≤ 8^8*S^8 := pad
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
lemma productBound (x y z w u M : ℕ) (h : x*y*z*w*u ≤ M^5) :
    (M+5)*(x*y*z*w*u) ≤ M*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)) := by
  let Q := x*y*z*w*u
  let U := x*y*z*w + x*y*z*u + x*y*w*u + x*z*w*u + y*z*w*u
  have h₁ : 5^5 * Q^4 ≤ U^5 := by
    have he : Q^4 = x*y*z*w * (x*y*z*u) * (x*y*w*u) * (x*z*w*u) * (y*z*w*u) := by unfold Q; ring
    rw [he]
    exact fiveMean _ _ _ _ _
  have h₂ : 5*Q ≤ M*U := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      _ = Q * (5^5 * Q^4) := by ring
      _ ≤ M^5 * U^5 := Nat.mul_le_mul h h₁
      _ = _ := by rw [mul_pow]
  have h₃ : Q + U ≤ (x+1)*(y+1)*(z+1)*(w+1)*(u+1) := by
    let R := (x*y*z+x*y*w+x*z*w+y*z*w)+(x*y+x*z+x*w+y*z+y*w+z*w+x+y+z+w+1)
    let S := x*y+x*z+x*w+y*z+y*w+z*w+x+y+z+w+1
    have he : (x+1)*(y+1)*(z+1)*(w+1)*(u+1) = Q+U+(R+S*u) := by
      unfold Q U R S
      ring
    rw [he]
    exact Nat.le_add_right _ _
  rw [add_mul]
  exact (Nat.add_le_add_left h₂ (M*Q)).trans
    (by rw [← mul_add]; exact Nat.mul_le_mul_left M h₃)

end OddBlock

namespace OddBlock

def CanChoose (D S : ℕ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ 10^21 ≤ D*150*M^5 ∧ M*(2*D) ≤ S*(M+5)

set_option maxHeartbeats 2800000 in
lemma chooseM (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : 43 ≤ p) (hs : p < q) (hu : q ≤ 86) :
    CanChoose (378225*p*q) (694369*(p+1)*(q+1)) := by
  have test : ∀ a ∈ Finset.Icc 43 86, a.Prime → ∀ b ∈ Finset.Icc 43 86, a < b → b.Prime →
      let D := 378225*a*b
      let S := 694369*(a+1)*(b+1)
      let M := 5*S/(2*D-S)
      0 < M ∧ 10^21 ≤ D*150*M^5 ∧ M*(2*D) ≤ S*(M+5) := by
    decide +kernel
  have h := test p (Finset.mem_Icc.mpr (by omega)) hp q (Finset.mem_Icc.mpr (by omega)) hs hq
  exact ⟨_,h⟩

set_option maxHeartbeats 1600000 in
theorem large_case (n t d x y z w u q : ℕ) (hd : d.Prime)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h0 : 43 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 378225*d*x*y*z*w*u*q*t) (hb : n < 10^21) (ht : 150 ≤ t)
    (hdef : ∀ a ∈ n.properDivisors, a.Deficient) : False := by
  have hx86 : x ≤ 86 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 378225*43*87*87*87*87*87*87*150 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h0) h)
        (by omega : 87 ≤ y)) (by omega : 87 ≤ z)) (by omega : 87 ≤ w))
        (by omega : 87 ≤ u)) (by omega : 87 ≤ q)) ht
  let T := 378225*d*x*y*z*w*u*q
  let Q := y*z*w*u*q
  let V := (y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let D := 378225*d*x
  let S := 694369*(d+1)*(x+1)
  have hT : T = D*Q := by unfold T D Q; ac_rfl
  have hpos : 0 < T := by
    have := hd.pos; have := hx.pos; have := hy.pos; have := hz.pos
    have := hw.pos; have := hu.pos; have := hq.pos; unfold T; positivity
  have ha : T ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨⟨t,he⟩,?_⟩
    calc
      T = T*1 := by rw [Nat.mul_one]
      _ < T*t := Nat.mul_lt_mul_of_pos_left (by omega) hpos
      _ = n := he.symm
  have hlt := deficientBound n T ha hdef
  have cc : Nat.Coprime (378225*d) x := Nat.coprime_mul_iff_left.mpr
    ⟨cop41_fixed x hx (by omega), (Nat.coprime_primes hd hx).mpr h1.ne⟩
  have hcop (a : ℕ) (hap : a.Prime) (hla : y ≤ a) : Nat.Coprime D a :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨cop41_fixed a hap (by omega), (Nat.coprime_primes hd hap).mpr (by omega)⟩,
      (Nat.coprime_primes hx hap).mpr (by omega)⟩
  have hσ : ds T = S*V := by
    have a : (D*y).Coprime z := Nat.coprime_mul_iff_left.mpr
      ⟨hcop z hz h3.le,(Nat.coprime_primes hy hz).mpr h3.ne⟩
    have b : (D*y*z).Coprime w := by
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨hcop w hw (by omega),(Nat.coprime_primes hy hw).mpr (by omega)⟩,
        (Nat.coprime_primes hz hw).mpr h4.ne⟩
    have c : (D*y*z*w).Coprime u := by
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨hcop u hu (by omega),(Nat.coprime_primes hy hu).mpr (by omega)⟩,
        (Nat.coprime_primes hz hu).mpr (by omega)⟩,(Nat.coprime_primes hw hu).mpr h5.ne⟩
    have e : (D*y*z*w*u).Coprime q := by
      simp only [Nat.coprime_mul_iff_left]
      exact ⟨⟨⟨⟨hcop q hq (by omega),(Nat.coprime_primes hy hq).mpr (by omega)⟩,
        (Nat.coprime_primes hz hq).mpr (by omega)⟩,(Nat.coprime_primes hw hq).mpr (by omega)⟩,
        (Nat.coprime_primes hu hq).mpr h6.ne⟩
    change ds (D*y*z*w*u*q) = _
    rw [ds_append hq e,ds_append hu c,ds_append hw b,ds_append hz a,
      ds_append hy (hcop y hy (le_refl y))]
    unfold D S V
    rw [ds_append hx cc,ds_append hd (cop41_fixed d hd h0),sum41_fixed]
    ac_rfl
  obtain ⟨M,hm,hm1,hm2⟩ := chooseM d x hd hx h0 h1 hx86
  have hbound : Q ≤ M^5 := by
    by_contra! h
    apply hb.not_ge
    calc
      10^21 ≤ D*150*M^5 := hm1
      _ ≤ D*t*Q := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) h.le
      _ = T*t := by rw [hT]; ac_rfl
      _ = n := he.symm
  have hg := productBound y z w u q M hbound
  apply (Nat.mul_lt_mul_of_pos_left hlt hm).not_ge
  rw [hσ,hT]
  calc
    _ = M*(2*D)*Q := by ac_rfl
    _ ≤ S*(M+5)*Q := Nat.mul_le_mul_right _ hm2
    _ = S*((M+5)*Q) := by rw [Nat.mul_assoc]
    _ ≤ S*(M*V) := Nat.mul_le_mul_left _ hg
    _ = _ := by ac_rfl

end OddBlock

namespace OddBlock.Six41

/-- An inverse for each p congruent to 5 modulo 6, checked below whenever p is prime. -/
def hints : List ℕ := [13681815663, 12692799591, 53323936903, 0, 35222079103, 0, 127445286263, 148489393599, 0, 20618255943, 10666667751, 6120260975, 0, 0, 17965981271, 221295356831, 0, 390197906439]

abbrev Test (b C K : ℕ) : Prop :=
  C ∣ 1+K*b ∧ ∀ e ∈ [1,11], ∀ j ∈ List.range (10^21/b/C+1),
    let T := (K*e)%C+C*j
    b*T < 10^21 →
      ∀ i ∈ List.range 64, i+43 ∣ T → ¬i+43+1 ∣ 2*((b*T+e)/C)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
theorem tested : ∀ i ∈ List.range 18, let p := 47+6*i
    p.Prime → Test (378225*p^2) (32*(694369*(p*p+p+1))) (hints.getD i 0) := by
  decide +kernel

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

private lemma impossible (b C K T U e x : ℕ) (test : Test b C K)
    (hx : 43 ≤ x) (hx' : x ≤ 106) (he : e ∈ [1,11])
    (hp : 0 < b) (hc : 0 < C) (hs : C*U = b*T+e) (hb : b*T < 10^21)
    (hxT : x ∣ T) (hxU : x+1 ∣ 2*U) : False := by
  obtain ⟨⟨D,hD⟩,ht⟩ := test
  have hmod := residue b C K D T U e hD hs
  have hres := (Nat.mod_add_div T C).symm
  rw [hmod] at hres
  have hle : T ≤ 10^21/b := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hb.le)
  have ht' := ht e he (T/C) (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
  dsimp only at ht'
  rw [← hres] at ht'
  have ht'' := ht' hb (x-43) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hx, ← hs, Nat.mul_div_cancel_left _ hc] at ht''
  exact ht'' hxT hxU

private lemma plusEven (x : ℕ) (hp : x.Prime) (hl : 43 ≤ x) : 2 ∣ x+1 := by
  have := hp.eq_two_or_odd
  omega

private lemma atLeast (a b c d e f m : ℕ) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c)
    (hd : m ≤ d) (he : m ≤ e) (hf : m ≤ f) : m^6 ≤ a*b*c*d*e*f := by
  simp only [pow_succ, pow_zero, Nat.one_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul ha hb) hc) hd) he) hf

private lemma squareIndex {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p)
    (hs : ¬3 ∣ p*p+p+1) : p = 47+6*((p-47)/6) := by
  have h₀ : ¬3 ∣ p := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₁ : p%3 ≠ 1 := by
    intro h
    apply hs
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod, h]
  have := hp.eq_two_or_odd
  omega

end OddBlock.Six41

namespace OddBlock

open Six41 in
set_option maxHeartbeats 1200000 in
theorem six_sieve41 (p E : ℕ) (hp : p.Prime) (hl : 43 ≤ p) (hupp : p < 150)
    (hE : E = 2 ∨ E = 22)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : 378225*p^2*(x*y*z*w*u*q) < 10^21) :
    694369*(p*p+p+1)*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) ≠
      2*(378225*p^2*(x*y*z*w*u*q))+E := by
  intro he
  let A := 694369*(p*p+p+1)
  let B := 378225*p^2
  let T := x*y*z*w*u*q
  let W := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  change A*W = 2*(B*T)+E at he
  have hB : 378225*43^2 ≤ B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
  have bthree : 3 ∣ B := by unfold B; omega
  have na : ¬3 ∣ p*p+p+1 := by
    intro h
    have h₁ : 3 ∣ A*W := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd h _) _
    have h₂ := Nat.dvd_mul_right_of_dvd bthree T
    omega
  have test := tested ((p-47)/6) (List.mem_range.mpr (by omega))
  dsimp only at test
  rw [← squareIndex hp hl na] at test
  have hx' : x ≤ 106 := by
    by_contra! hx'
    have hmin : 107^6 ≤ T := atLeast _ _ _ _ _ _ _ hx' (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact (show ¬378225*43^2*107^6 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB hmin) hb)
  have ht : 32 ∣ (y+1)*(z+1)*(w+1)*(u+1)*(q+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (plusEven y hy (by omega)) (plusEven z hz (by omega)))
      (plusEven w hw (by omega))) (plusEven u hu (by omega))) (plusEven q hq (by omega))
  have hw' : 64 ∣ W := by
    have h := Nat.mul_dvd_mul (plusEven x hx h1) ht
    convert h using 1
    unfold W
    ac_rfl
  have hxw : 32*(x+1) ∣ W := by
    have h := Nat.mul_dvd_mul ht (dvd_refl (x+1))
    convert h using 1
    unfold W
    ac_rfl
  obtain ⟨U,hU⟩ := hw'
  have hxU : x+1 ∣ 2*U := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 32)
    rw [← Nat.mul_assoc, show 32*2=64 by decide, ← hU]
    exact hxw
  obtain ⟨e,he',rfl⟩ : ∃ e ∈ [1,11], E = 2*e := by
    rcases hE with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
  have hel : 32*A*U = B*T+e := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hU] at he
    rw [Nat.mul_add 2 (B*T) e, ← he]
    rw [show 64 = 2*32 by decide]
    ac_rfl
  have hc : 0 < 32*A := by unfold A; omega
  exact impossible B (32*A) _ T U e x (test hp) h1 hx' he' (by omega) hc hel hb
    ⟨y*z*w*u*q, by unfold T; ac_rfl⟩ hxU

end OddBlock

namespace OddBlock.Sieve41

/-- The three smallest primes lie in this list. -/
def choices : List ℕ := [43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241]

set_option maxHeartbeats 4000000 in
theorem few : ∀ j ∈ List.range 227, (j+43).Prime → (j+43)%3 = 1 → j+43 ∈ choices := by
  decide +kernel

/-- Absorb the two smallest primes x, y into b, C. For each admissible pair,
check a proposed residue of T modulo C, then rule out all corresponding T
by the two necessary divisibilities at z. -/
def hint (s : List ℕ) (x y : ℕ) : ℕ :=
  ((s.getD (choices.idxOf x) 0) >>> (52*choices.idxOf y)) % (2^52)

abbrev Good (A B : ℕ) (s : List ℕ) : Prop :=
  ∀ x ∈ choices, x ≤ 159 → ∀ y ∈ choices, x < y → y ≤ 198 →
    let b := B*x*y
    let C := 16*A*(x+1)*(y+1)
    let K := hint s x y
    Nat.gcd C b = 1 →
      K < C ∧ C ∣ 1+K*b ∧
      ∀ j ∈ List.range (10^21/b/C+1),
        let T := K+C*j
        T%3 = 1 → b*T < 10^21 →
          ∀ z ∈ choices, y < z → z ∣ T → ¬z+1 ∣ 2*((b*T+1)/C)

def oneHints : List ℕ :=
  [0x36b993b0d0000fd5b5dd3900000000000000000fe9f20ff1000045456383b00000000000000000b4c8df2b3000000000000000006d30c66ab00005621c06ed00000000000000000806b3cf6500002bb3c05af000000e461e510000000000000,
   0xdfa49be9b000148030dfcf00000000000000000f54f00057000183189df1d00000000000000000222a64c6500000000000000000db81b162d0000230cd5dbb00000000000000000697c9c58300008fa8570c900000000000000000000000000,
   0x4fb3b5025000005a7c86f10000000000000000008d07e869000032777e8630000000000000000024f503f1b000000000000000009db4a19530000ed9dce305000000000000000007a4758d3d000000000000000000000000000000000000000,
   0x1869454cf70001cde3d023b000000000000000001fbd1d4a30000ed49760a1000000000000000005492cc589000000000000000009392df4f100004783e2e1700000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x21a542e0b3000000000000000010fb3f4cdb00021d1d80b8900000000000000000b3a6411b10000000000000000175ab05a59000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xffc864f9000208dd672750000000000000000130e35fccd00006a1ec212f000000000000000020ea514cc700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x3c8606e7510001135769b6d0000000000000000272a68f50500020fea8ed970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x364e983f29000049f19ede50000000000000000158d15d4bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3d263ca4fb0001f735352af0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem oneGood : Good (403*1723) (225*41^2) oneHints := by
  decide +kernel

def twoHints : List ℕ :=
  [0x214e9b64f15001e866589da10000000000000000a42d3cb5990002b8bc777730000000000000000cb51e232ab00000000000000003279fde3630003f5a9cdb750000000000000000afa047fcad0009b51810b070007c27152b790000000000000,
   0x1af34838a930014bd678d7e70000000000000000dbb5ebb0af001a70681f5a50000000000000000a57a19c82d000000000000000030b1479a35000ff4f81ff3300000000000000008f178b6ebb00056acedcf3100000000000000000000000000,
   0x1ff1788d46d002968b9ade190000000000000002579b7ddcd1000b3eeca63db000000000000000113e8200f5300000000000000002c88c7564b0003feb200c4d0000000000000000812049bbc5000000000000000000000000000000000000000,
   0x109c2e2100f00021402b61f30000000000000002bf391e089b00228f50576c90000000000000001b8dbc73ef100000000000000004f20170c99001051c0c1aaf00000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x493342ef6b00000000000000017f60c0b853000335ea0faf10000000000000002c5fd85c1590000000000000001a60ada2d41000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x2d53e06e2e1001a9e8cca9bd00000000000000015d3fc242d500273231298870000000000000000411ed2cfdf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x1e96f91e7f9004c1536840750000000000000002ae091bc9cd001950ae0912f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x0,
   0x4625161b29100458720da7ad000000000000000126f6a5f54500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x9058b494f300554424904c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem twoGood : Good (13*781*1723) (225*41^2*25) twoHints := by
  decide +kernel

end OddBlock.Sieve41

namespace OddBlock.Sieve41

/-- If C U = b T + 1 and C divides 1 + K b, then T = K modulo C. -/
private lemma residue (b C K D T U : ℕ) (hK : 1+K*b = C*D) (he : C*U = b*T+1) :
    T%C = K%C := by
  have hs : T+C*(K*U) = K+C*(D*T) := by
    rw [Nat.mul_left_comm C K, he, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc K b, ← Nat.add_assoc, Nat.add_comm _ K,
      ← Nat.mul_assoc C D, ← hK, Nat.add_mul, Nat.one_mul]
  calc
    _ = (T+C*(K*U))%C := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (K+C*(D*T))%C := by rw [hs]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

private lemma impossible (A B x y z T U : ℕ) (s : List ℕ) (test : Good A B s)
    (hx : x ∈ choices) (hy : y ∈ choices) (hz : z ∈ choices)
    (hx' : x ≤ 159) (hy' : y ≤ 198) (hxy : x < y) (hyz : y < z)
    (hp : 0 < B*x*y) (he : 16*A*(x+1)*(y+1)*U = B*x*y*T+1)
    (hb : B*x*y*T < 10^21) (hm : T%3 = 1) (hzT : z ∣ T) (hzU : z+1 ∣ 2*U) : False := by
  let b := B*x*y
  let C := 16*A*(x+1)*(y+1)
  let K := hint s x y
  have hco : Nat.gcd C b = 1 := by
    have h₁ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left C b) U
    have h₂ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right C b) T
    change C*U = b*T+1 at he
    rw [he] at h₁
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₁)
  obtain ⟨hk,⟨D,hD⟩,ht⟩ := test x hx hx' y hy hxy hy' hco
  have hc : 0 < C := Nat.zero_lt_of_lt hk
  have hmod := residue b C K D T U hD he
  rw [Nat.mod_eq_of_lt hk] at hmod
  have hres := (Nat.mod_add_div T C).symm
  rw [hmod] at hres
  have hle : T ≤ 10^21/b := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hb.le)
  have ht' := ht (T/C) (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
  change let V := K+C*(T/C); V%3=1 → b*V < 10^21 →
    ∀ z ∈ choices, y < z → z ∣ V → ¬z+1 ∣ 2*((b*V+1)/C) at ht'
  dsimp only at ht'
  rw [← hres] at ht'
  have ht'' := ht' hm hb z hz hyz hzT
  change C*U = b*T+1 at he
  rw [← he, Nat.mul_div_cancel_left _ hc] at ht''
  exact ht'' hzU

private lemma choice (x : ℕ) (hp : x.Prime) (hl : 43 ≤ x) (hh : x ≤ 269)
    (hm : x%3=1) : x ∈ choices := by
  have h := few (x-43) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at h
  exact h hp hm

private lemma modPrime (x V : ℕ) (hp : x.Prime) (hl : 43 ≤ x)
    (hd : x+1 ∣ V) (hV : ¬ 3 ∣ V) : x%3=1 := by
  have hn : ¬3 ∣ x := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₁ : ¬3 ∣ x+1 := fun h => hV (h.trans hd)
  omega

private lemma plusEven (x : ℕ) (hp : x.Prime) (hl : 43 ≤ x) : 2 ∣ x+1 := by
  have := hp.eq_two_or_odd
  omega

end OddBlock.Sieve41

namespace OddBlock

open Sieve41 in
set_option maxHeartbeats 1800000 in
theorem seven_sieve41 (A B E : ℕ)
    (hr : (A = 403*1723 ∧ B = 225*41^2) ∨
      (A = 13*781*1723 ∧ B = 225*41^2*25))
    (hE : E = 2 ∨ E = 22)
    (x y z w u q r : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime) (hr' : r.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (h6 : u < q) (h7 : q < r)
    (hb : B*(x*y*z*w*u*q*r) < 10^21) :
    A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)*(r+1)) ≠ 2*(B*(x*y*z*w*u*q*r))+E := by
  intro he
  let Q := x*y*z*w*u*q*r
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)*(r+1)
  let T := z*w*u*q*r
  let W := (z+1)*(w+1)*(u+1)*(q+1)*(r+1)
  have hB : 225*41^2 ≤ B := by rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have bpos : 0 < B := by omega
  have bthree : 3 ∣ B := by rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have athree : A%3 = 1 := by rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have bd := Nat.dvd_mul_right_of_dvd bthree Q
  change A*V = 2*(B*Q)+E at he
  have nv : ¬3 ∣ V := by
    intro h
    have := Nat.dvd_mul_left_of_dvd h A
    omega
  have hx' : x ≤ 159 := by
    by_contra! hx'
    have hmin : 160*160*160*160*160*160*160 ≤ Q := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hx' (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    exact (show ¬225*41^2*(160*160*160*160*160*160*160) < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB hmin) hb)
  have hy' : y ≤ 198 := by
    by_contra! hy'
    have hmin : 43*199*199*199*199*199*199 ≤ Q := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 hy') (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    exact (show ¬225*41^2*(43*199*199*199*199*199*199) < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB hmin) hb)
  have hz' : z ≤ 269 := by
    by_contra! hz'
    have hmin : 43*43*270*270*270*270*270 ≤ Q := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 (by omega)) hz') (by omega)) (by omega)) (by omega)) (by omega)
    exact (show ¬225*41^2*(43*43*270*270*270*270*270) < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB hmin) hb)
  have mx := modPrime x V hx (by omega)
    ⟨(y+1)*(z+1)*(w+1)*(u+1)*(q+1)*(r+1), by unfold V; ac_rfl⟩ nv
  have my := modPrime y V hy (by omega)
    ⟨(x+1)*(z+1)*(w+1)*(u+1)*(q+1)*(r+1), by unfold V; ac_rfl⟩ nv
  have mz := modPrime z V hz (by omega)
    ⟨(x+1)*(y+1)*(w+1)*(u+1)*(q+1)*(r+1), by unfold V; ac_rfl⟩ nv
  have mw := modPrime w V hw (by omega)
    ⟨(x+1)*(y+1)*(z+1)*(u+1)*(q+1)*(r+1), by unfold V; ac_rfl⟩ nv
  have mu := modPrime u V hu (by omega)
    ⟨(x+1)*(y+1)*(z+1)*(w+1)*(q+1)*(r+1), by unfold V; ac_rfl⟩ nv
  have mq := modPrime q V hq (by omega)
    ⟨(x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(r+1), by unfold V; ac_rfl⟩ nv
  have mr := modPrime r V hr' (by omega)
    ⟨(x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ nv
  have hE' : E = 2 := by
    have hthree : A*V%3 = 2 := by
      unfold V
      rw [Nat.mul_mod,
        athree,
        Nat.mul_mod ((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)),
        Nat.mul_mod ((x+1)*(y+1)*(z+1)*(w+1)*(u+1)),
        Nat.mul_mod ((x+1)*(y+1)*(z+1)*(w+1)),
        Nat.mul_mod ((x+1)*(y+1)*(z+1)),
        Nat.mul_mod ((x+1)*(y+1)),
        Nat.mul_mod ((x+1)),
        Nat.add_mod x,
        Nat.add_mod y,
        Nat.add_mod z,
        Nat.add_mod w,
        Nat.add_mod u,
        Nat.add_mod q,
        Nat.add_mod r,
        mx,
        my,
        mz,
        mw,
        mu,
        mq,
        mr]
    omega
  subst E
  have hm : T%3 = 1 := by
    unfold T
    rw [Nat.mul_mod, Nat.mul_mod (z*w*u), Nat.mul_mod (z*w), Nat.mul_mod z, mz,mw,mu,mq,mr]
  have ht : 16 ∣ (w+1)*(u+1)*(q+1)*(r+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (plusEven w hw (by omega))
      (plusEven u hu (by omega))) (plusEven q hq (by omega))) (plusEven r hr' (by omega))
  have hw' : 32 ∣ W := by
    have h := Nat.mul_dvd_mul (plusEven z hz (by omega)) ht
    convert h using 1
    unfold W
    ac_rfl
  have hzw : 16*(z+1) ∣ W := by
    have h := Nat.mul_dvd_mul ht (dvd_refl (z+1))
    convert h using 1
    unfold W
    ac_rfl
  obtain ⟨U,hU⟩ := hw'
  have hzU : z+1 ∣ 2*U := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16)
    rw [← Nat.mul_assoc, show 16*2=32 by decide, ← hU]
    exact hzw
  have hq' : B*x*y*T = B*Q := by unfold T Q; ac_rfl
  have hV : V = (x+1)*(y+1)*W := by unfold V W; ac_rfl
  have hel : 16*A*(x+1)*(y+1)*U = B*x*y*T+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hV,hU] at he
    rw [hq', Nat.mul_add 2 (B*Q) 1,Nat.mul_one, ← he]
    rw [show 32 = 2*16 by decide]
    ac_rfl
  have test : ∃ s, Good A B s := by
    rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,oneGood⟩
    · exact ⟨_,twoGood⟩
  obtain ⟨s,test⟩ := test
  exact impossible A B x y z T U s test
    (choice x hx h1 (by omega) mx) (choice y hy (by omega) (by omega) my)
    (choice z hz (by omega) hz' mz) hx' hy' h2 h3
    (Nat.mul_pos (Nat.mul_pos bpos hx.pos) hy.pos) hel (by rw [hq']; exact hb) hm
    ⟨w*u*q*r, by unfold T; ac_rfl⟩ hzU

end OddBlock

namespace OddBlock

lemma four_six
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    4 ∣ (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1) := by
  have tx : 2 ∣ x+1 := by have := hx.eq_two_or_odd; omega
  have ty : 2 ∣ y+1 := by have := hy.eq_two_or_odd; omega
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.mul_dvd_mul tx ty) _) _) _) _

set_option maxHeartbeats 1500000 in
theorem with_repeat (n p : ℕ) (hp : p.Prime) (hp0 : 43 ≤ p) (hlt : p < 150)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p ∧ q ≠ p) (hb : n < 10^21)
    (he : n = 378225*x*y*z*w*u*q*p^2) : GoodSigma n := by
  have cp : Nat.Coprime (378225*x*y*z*w*u*q) p := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨cop41_fixed p hp (by omega),
      (Nat.coprime_primes hx hp).mpr (by omega)⟩,
      (Nat.coprime_primes hy hp).mpr (by omega)⟩,
      (Nat.coprime_primes hz hp).mpr (by omega)⟩,
      (Nat.coprime_primes hw hp).mpr (by omega)⟩,
      (Nat.coprime_primes hu hp).mpr (by omega)⟩,
      (Nat.coprime_primes hq hp).mpr (by omega)⟩
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let Q := x*y*z*w*u*q
  have hs : ds n = 694369*(p*p+p+1)*V := by
    rw [he, ds_mul (cp.pow_right 2), ds_six _ cop41_fixed x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, sum41_fixed, sqSum hp]
    unfold V
    ac_rfl
  have eq : n = 378225*p^2*Q := by rw [he]; unfold Q; ac_rfl
  rw [eq] at hb
  have nogap (E : ℕ) (hE : E = 2 ∨ E = 22) : ds n ≠ 2*n+E := by
    rw [hs,eq]
    exact six_sieve41 p E hp hp0 hlt hE x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hb
  change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
  refine ⟨?_,nogap 2 (Or.inl rfl),nogap 22 (Or.inr rfl)⟩
  rw [hs]
  exact dvd_mul_of_dvd_right (four_six x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6) _

set_option maxHeartbeats 1800000 in
theorem repeated (n t : ℕ) (ht : t.Prime) (ht0 : 43 ≤ t) (hlt : t < 150)
    (d x y z w u q : ℕ) (hd : d.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h0 : 43 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (supp : t = d ∨ t = x ∨ t = y ∨ t = z ∨ t = w ∨ t = u ∨ t = q) (hb : n < 10^21)
    (he : n = 378225*d*x*y*z*w*u*q*t) : GoodSigma n := by
  rcases supp with e|e|e|e|e|e|e <;> subst t
  · exact with_repeat n d hd ht0 hlt x y z w u q hx hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)
  · exact with_repeat n x hx ht0 hlt d y z w u q hd hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)
  · exact with_repeat n y hy ht0 hlt d x z w u q hd hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)
  · exact with_repeat n z hz ht0 hlt d x y w u q hd hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)
  · exact with_repeat n w hw ht0 hlt d x y z u q hd hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)
  · exact with_repeat n u hu ht0 hlt d x y z w q hd hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)
  · exact with_repeat n q hq ht0 hlt d x y z w u hd hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hb (by rw [he,pow_two]; ac_rfl)

set_option maxHeartbeats 1900000 in
theorem no_repeat (n t : ℕ)
    (d x y z w u q : ℕ) (hd : d.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h0 : 43 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) (hb : n < 10^21)
    (he : n = 378225*d*x*y*z*w*u*q*t) (h3n : 3 ∣ n)
    (ht : t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 125 ∨ t = 41) : GoodSigma n := by
  let V := (d+1)*(x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let Q := d*x*y*z*w*u*q
  have hv : 4 ∣ V := dvd_mul_of_dvd_left
    (four_six d x y z w u hd hx hy hz hw hu h0 h1 h2 h3 h4 h5) _
  have calcS (b f : ℕ) (hform : n = 9*5^b*41^f*d*x*y*z*w*u*q) :
      ds n = 13*ds (5^b)*ds (41^f)*V := by
    have cp : Nat.Coprime (9*5^b*41^f*d*x*y*z*w*u) q := by
      have hseed := seedCop b f q hq (by omega)
      simp only [Nat.coprime_mul_iff_left] at hseed ⊢
      exact ⟨⟨⟨⟨⟨⟨hseed,
        (Nat.coprime_primes hd hq).mpr (by omega)⟩,
        (Nat.coprime_primes hx hq).mpr (by omega)⟩,
        (Nat.coprime_primes hy hq).mpr (by omega)⟩,
        (Nat.coprime_primes hz hq).mpr (by omega)⟩,
        (Nat.coprime_primes hw hq).mpr (by omega)⟩,
        (Nat.coprime_primes hu hq).mpr (by omega)⟩
    rw [hform,ds_append hq cp,ds_six _ (seedCop b f) d x y z w u hd hx hy hz hw hu h0 h1 h2 h3 h4 h5,ds_seed]
    unfold V
    ac_rfl
  have finish (A B : ℕ) (hr : (A=403*1723 ∧ B=225*41^2) ∨ (A=13*781*1723 ∧ B=225*41^2*25))
      (hs : ds n = A*V) (eq : n = B*Q) : GoodSigma n := by
    rw [eq] at hb
    have nogap (E : ℕ) (hE : E=2 ∨ E=22) : ds n ≠ 2*n+E := by
      rw [hs,eq]
      exact seven_sieve41 A B E hr hE d x y z w u q hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6 hb
    change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
    exact ⟨by rw [hs]; exact dvd_mul_of_dvd_right hv _,nogap 2 (Or.inl rfl),nogap 22 (Or.inr rfl)⟩
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · have hs := calcS 2 2 (by rw [he]; ring)
    rw [sum5_2,sum41_2] at hs
    exact finish 694369 378225 (Or.inl ⟨rfl,rfl⟩) hs
      (by rw [he]; unfold Q; ring)
  · have hs := calcS 3 2 (by rw [he]; ring)
    rw [sum5_3,sum41_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*156*1723) hv
  · have hs := calcS 4 2 (by rw [he]; ring)
    rw [sum5_4,sum41_2] at hs
    exact finish 17493619 9455625 (Or.inr ⟨rfl,rfl⟩) hs
      (by rw [he]; unfold Q; ring)
  · have hs := calcS 5 2 (by rw [he]; ring)
    rw [sum5_5,sum41_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*3906*1723) hv
  · have hs := calcS 2 3 (by rw [he]; ring)
    rw [sum5_2,sum41_3] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*31*70644) hv

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1200000 in
private theorem smallfactor : ∀ t ∈ Finset.Icc 1 149,
    (∀ p ∈ Finset.Icc 2 149, p.Prime → p ∣ t → p=5 ∨ p=41 ∨ 43 ≤ p) →
    (t=1 ∨ t=5 ∨ t=25 ∨ t=125 ∨ t=41) ∨ (t.Prime ∧ 43 ≤ t) := by
  decide +kernel

set_option maxHeartbeats 2100000 in
theorem discharge : BlockStatement := by
  intro m d x y z w u q R v f hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6 he hm hc hp hR hs hweird hdef
  let n := 225*(5^v*m)
  let L := 5^v*(41^f*R)
  have hn : 0 < n := by unfold n; positivity
  have heq : n = 225*41*d*x*y*z*w*u*q*L := by
    unfold n L
    rw [he]
    ac_rfl
  have hL : 1 ≤ L := by
    by_contra! h
    rw [heq,show L = 0 by omega,mul_zero] at hn
    omega
  have hb : 41*d*x*y*z ∣ m := by
    refine ⟨w*u*q*(41^f*R), ?_⟩
    rw [he]; ac_rfl
  obtain ⟨hden,hl⟩ := sevenBounds n m L d x y z w u q hd hx hy hz hw hu hq
    h0 h1 h2 h3 h4 h5 h6 heq hs hL hb hp
  have hbase : 41 ∣ m := dvd_trans ⟨d*x*y*z,by ac_rfl⟩ hb
  refine no_weird m v hm hc hbase hden ?_ hweird hdef
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left (by decide : 3 ∣ 225) _
  by_cases h41 : 41 ∣ L
  · obtain ⟨t,ht⟩ := h41
    have form : n = 378225*d*x*y*z*w*u*q*t := by rw [heq,ht]; ring
    by_cases big : 150 ≤ t
    · exact (large_case n t d x y z w u q hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6
        form hs big hdef).elim
    have supp (p : ℕ) (pr : p.Prime) (hpt : p ∣ t) :
        p=5 ∨ p=41 ∨ p=d ∨ p=x ∨ p=y ∨ p=z ∨ p=w ∨ p=u ∨ p=q := by
      have dL : p ∣ L := by rw [ht]; exact dvd_mul_of_dvd_right hpt _
      unfold L at dL
      rcases pr.dvd_mul.mp dL with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp (pr.dvd_of_dvd_pow h))
      rcases pr.dvd_mul.mp h with e|e
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 41)).mp
          (pr.dvd_of_dvd_pow e)))
      exact Or.inr (Or.inr (hR p pr e))
    have small := smallfactor t (Finset.mem_Icc.mpr (by omega)) (by
      intro p _ pr hpt
      have := supp p pr hpt
      omega)
    rcases small with low|⟨htp,ht43⟩
    · exact no_repeat n t d x y z w u q hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6 hs form h3n low
    · have := supp t htp (dvd_refl _)
      exact repeated n t htp ht43 (by omega) d x y z w u q hd hx hy hz hw hu hq
        h0 h1 h2 h3 h4 h5 h6 (by omega) hs form
  exact good12 n h3n
    (congruences n d x y z w u q L hd h0 h1 hx hy hz hw hu hq (by omega) h2 h3 h4 h5 h6
      (by rw [heq]; ac_rfl) hn hl h41)

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := OddBlock.wrap OddBlock.discharge
