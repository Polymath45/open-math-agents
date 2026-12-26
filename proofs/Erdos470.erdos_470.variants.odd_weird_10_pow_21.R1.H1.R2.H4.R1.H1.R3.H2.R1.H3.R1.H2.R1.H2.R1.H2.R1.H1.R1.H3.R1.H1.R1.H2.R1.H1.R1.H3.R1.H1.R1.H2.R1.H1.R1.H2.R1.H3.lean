import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The 37 branch with all seven following primes above 47. A divisor
subset-sum construction deals with all but two candidate excesses.
The remaining powers outside the squarefree tail have product below
24000. Split according to the number of distinct tail primes that
repeat and certify the residual modular exclusions explicitly.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 37 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 37 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_start (d : ℕ) (hd : 0 < d) (hu : d ≤ 67*37) : Dense (37*d) := by
  intro x hx hxm
  by_cases h : x ≤ 67*37
  · exact ⟨37,dvd_mul_right _ _,by decide,hx,h⟩
  · have : 37 < d := by omega
    exact ⟨d,dvd_mul_left _ _,by omega,by omega,by omega⟩

theorem dense_mul (M p : ℕ) (hM : 37 ≤ M) (hp : 0 < p) (hle : p ≤ M)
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

theorem dense_of (m A : ℕ) (ha : 37 ≤ A) (had : Dense A) (hb : A ∣ m)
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
private lemma bridge : Fills (insert 111 (insert 37 (↑digits : Set ℕ))) 258 := by
  intro t hl hu
  by_cases h : t ≤ 147
  · exact ((seed.addOne (d := 37) (by decide) (by decide)) t hl h).enlarge (Set.subset_insert _ _)
  by_cases h' : 179 ≤ t
  · obtain ⟨S,hs,he⟩ := (seed.addOne (d := 37) (by decide) (by decide)) (t-111)
      (by omega) (by omega)
    refine ⟨insert 111 S, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact Set.mem_insert _ _
      exact Set.mem_insert_of_mem _ (hs _ hv)
    · have hn : 111 ∉ S := fun hS => (by decide : 111 ∉ insert 37 (↑digits : Set ℕ)) (hs _ hS)
      rw [Finset.sum_insert hn, he]
      omega
  interval_cases t
  · exact ⟨{1, 3, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 25, 75, 37}, by decide, by decide⟩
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
  · exact ⟨{1, 5, 9, 15, 25, 75, 37}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 45, 75, 37}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 45, 75, 37}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩

lemma seedBase {m : ℕ} (h37 : 37 ∣ m) :
    Fills (pool m 37) (110+178*37) := by
  have h2 := bridge
  have h3 := h2.addOne (d := 185) (by decide) (by decide)
  have h4 := h3.addOne (d := 333) (by decide) (by decide)
  have h5 := h4.addOne (d := 555) (by decide) (by decide)
  have h6 := h5.addOne (d := 925) (by decide) (by decide)
  have h7 := h6.addOne (d := 1665) (by decide) (by decide)
  have h8 := h7.addOne (d := 2775) (by decide) (by decide)
  refine h8.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨37,h37,by decide,75,by decide,by decide⟩
  · exact ⟨37,h37,by decide,45,by decide,by decide⟩
  · exact ⟨37,h37,by decide,25,by decide,by decide⟩
  · exact ⟨37,h37,by decide,15,by decide,by decide⟩
  · exact ⟨37,h37,by decide,9,by decide,by decide⟩
  · exact ⟨37,h37,by decide,5,by decide,by decide⟩
  · exact ⟨37,h37,by decide,3,by decide,by decide⟩
  · exact ⟨37,h37,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 37) hd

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
    (h37 : 37 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 37 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 37
    · subst d
      exact seedBase h37
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 37 ∣ m)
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
    (h0 : 53 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*d*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 37*d*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) :
    Dense m ∧ L < 24000 := by
  have lox : 59 ≤ x := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 54 58, ¬ Nat.Prime p := by decide
    exact test x (Finset.mem_Icc.mpr (by omega)) hx
  have loy : 61 ≤ y := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 60 60, ¬ Nat.Prime p := by decide
    exact test y (Finset.mem_Icc.mpr (by omega)) hy
  have loz : 67 ≤ z := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 62 66, ¬ Nat.Prime p := by decide
    exact test z (Finset.mem_Icc.mpr (by omega)) hz
  have low : 71 ≤ w := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 68 70, ¬ Nat.Prime p := by decide
    exact test w (Finset.mem_Icc.mpr (by omega)) hw
  have lou : 73 ≤ u := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 72 72, ¬ Nat.Prime p := by decide
    exact test u (Finset.mem_Icc.mpr (by omega)) hu
  have loq : 79 ≤ q := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 74 78, ¬ Nat.Prime p := by decide
    exact test q (Finset.mem_Icc.mpr (by omega)) hq
  have small : L < 24000 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*53*59*61*67*71*73*79*24000 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 59 ≤ x)) (by omega : 61 ≤ y)) (by omega : 67 ≤ z)) (by omega : 71 ≤ w)) (by omega : 73 ≤ u)) (by omega : 79 ≤ q)) h
  have upd : d ≤ 2479 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*2479*2479*2479*2479*2479*2479*2479*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 2479 ≤ d)) (by omega : 2479 ≤ x)) (by omega : 2479 ≤ y)) (by omega : 2479 ≤ z)) (by omega : 2479 ≤ w)) (by omega : 2479 ≤ u)) (by omega : 2479 ≤ q)) hL
  have upx : x ≤ 1961 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*53*1961*1961*1961*1961*1961*1961*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 1961 ≤ x)) (by omega : 1961 ≤ y)) (by omega : 1961 ≤ z)) (by omega : 1961 ≤ w)) (by omega : 1961 ≤ u)) (by omega : 1961 ≤ q)) hL
  have upy : y ≤ 103933 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*53*53*103933*103933*103933*103933*103933*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 53 ≤ x)) (by omega : 103933 ≤ y)) (by omega : 103933 ≤ z)) (by omega : 103933 ≤ w)) (by omega : 103933 ≤ u)) (by omega : 103933 ≤ q)) hL
  have upz : z ≤ 5508449 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*53*53*53*5508449*5508449*5508449*5508449*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 53 ≤ x)) (by omega : 53 ≤ y)) (by omega : 5508449 ≤ z)) (by omega : 5508449 ≤ w)) (by omega : 5508449 ≤ u)) (by omega : 5508449 ≤ q)) hL
  have upq : q ≤ 291947797 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*53*53*53*53*53*53*291947797*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 53 ≤ x)) (by omega : 53 ≤ y)) (by omega : 53 ≤ z)) (by omega : 53 ≤ w)) (by omega : 53 ≤ u)) (by omega : 291947797 ≤ q)) hL
  have base := dense_start d hd.pos upd
  have bd := Nat.mul_le_mul_left 37 h0
  have bx' := Nat.mul_le_mul bd (by omega : 53 ≤ x)
  have by' := Nat.mul_le_mul bx' (by omega : 53 ≤ y)
  have bz' := Nat.mul_le_mul by' (by omega : 53 ≤ z)
  have dx := dense_mul _ x (by omega) hx.pos (upx.trans bd) base
  have dy := dense_mul _ y (by omega) hy.pos (upy.trans bx') dx
  have dz := dense_mul _ z (by omega) hz.pos (upz.trans by') dy
  exact ⟨dense_of m _ (by omega : 37 ≤ 37*d*x*y*z) dz hm
    (fun p pr h => (hp p pr h).trans (upq.trans bz')),small⟩

end OddBlock

-- Original target for isolated testing.

namespace OddBlock

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m d x y z w u q R v F : ℕ, d.Prime → x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  53 ≤ d → d < x → x < y → y < z → z < w → w < u → u < q →
  m = 37*d*x*y*z*w*u*q*(37^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3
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
  obtain rfl : 37 = c := hc.2.1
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
  let m := 37^c' * (d^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let R :=
    d^(d'-1) * x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 37*d*x*y*z*w*u*q*(37^(c'-1)*R) := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m R
    rw [splitpow 37 c' hc.2.2.1, splitpow d d' hdp0,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 37 ∨ p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp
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
  have hd53 : 53 ≤ d := by
    by_contra! hh
    have hnum : ∀ p ∈ Finset.Icc 49 52, ¬ Nat.Prime p := by decide
    exact hnum d (Finset.mem_Icc.mpr (by omega)) hdp
  exact h m d x y z w u q R (b'-2) (c'-1) hdp hxp hyp hzp hwp hup hqp hd53
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hfac hpos hcop (fun p hp hdv => by have := hsupport p hp hdv; omega) htail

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

lemma ds_five (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 53 ≤ p → Nat.Coprime A p)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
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

lemma ds_six (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 53 ≤ p → Nat.Coprime A p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    ds (A*x*y*z*w*u*q) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) := by
  have c : Nat.Coprime (A*x*y*z*w*u) q := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨ha q hq (by omega), (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩, (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩, (Nat.coprime_primes hu hq).mpr (by omega)⟩
  rw [ds_append hq c, ds_five A ha x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, Nat.mul_assoc]

def weight (v f : ℕ) := 5^v*37^f
def base (v f : ℕ) := 8325 * weight v f
def geom (p k : ℕ) := ∑ i ∈ Finset.range (k+1), p^i
def coeff (v f : ℕ) := 13*geom 5 (v+2)*geom 37 (f+1)

lemma base_eq (v f : ℕ) : base v f = 9*5^(v+2)*37^(f+1) := by
  unfold base weight
  rw [pow_add, pow_add 37]
  ring

lemma ds_base (v f : ℕ) : ds (base v f) = coeff v f := by
  have cop : Nat.Coprime (9*5^(v+2)) (37^(f+1)) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 37).pow_left _⟩
  rw [base_eq, ds_mul cop, ds_mul ((by decide : Nat.Coprime 9 5).pow_right _),
    show ds 9 = 13 by decide]
  unfold ds coeff geom
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 37)]

lemma base_cop (v f p : ℕ) (hp : p.Prime) (hl : 53 ≤ p) : Nat.Coprime (base v f) p := by
  rw [base_eq]
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 37) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left _⟩,
    (sm 37 (by decide) (by decide)).pow_left _⟩

abbrev patterns (v f : ℕ) : Prop :=
  let S := coeff v f
  let b := base v f
  let l := weight v f
  3 ∣ S ∨ 5 ∣ S ∨
    (S%3 = 2 ∧ (11 ∣ S ∨ ((S=15314 ∧ b=8325) ∨ (S=9648314 ∧ b=5203125) ∨ (S=241210814 ∧ b=130078125))) ∧
    (l ≤ 452 → (S=15314 ∧ b=8325) ∨ (S=385814 ∧ b=208125)) ∧
    (l ≤ 8 → S=15314 ∧ b=8325))

theorem fixed_patterns (v f : ℕ) (hl : weight v f < 24000) : patterns v f := by
  have check : ∀ i ∈ Finset.range 7, ∀ k ∈ Finset.range 3,
      weight i k < 24000 → patterns i k := by decide +kernel
  have small (p a k : ℕ) (hp : 1 ≤ p) (hk : 24000 ≤ p^k)
      (hd : p^a ∣ weight v f) : a < k := by
    apply Nat.lt_of_not_ge
    intro h
    have hw : 0 < weight v f := by unfold weight; positivity
    exact hl.not_ge ((hk.trans (Nat.pow_le_pow_right hp h)).trans (Nat.le_of_dvd hw hd))
  exact check v (Finset.mem_range.mpr (small 5 v 7 (by decide) (by decide) (dvd_mul_right _ _)))
    f (Finset.mem_range.mpr (small 37 f 3 (by decide) (by decide) (dvd_mul_left _ _))) hl

lemma sqSum {p : ℕ} (hp : p.Prime) : ds (p^2) = p*p+p+1 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two]
  ring

lemma cubeSum {p : ℕ} (hp : p.Prime) : ds (p^3) = p^3+p^2+p+1 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

end OddBlock

namespace OddBlock

def Res (s i : ℕ) : Prop := s%3 = 0 ∨ s%3 = i

lemma Res.mul {s t i j : ℕ} (h : Res s i) (k : Res t j) : Res (s*t) ((i*j)%3) := by
  unfold Res
  rw [Nat.mul_mod]
  rcases h with a|a <;> rcases k with b|b <;> simp [a,b]

lemma resPrime {p : ℕ} (hp : p.Prime) (hl : 53 ≤ p) : Res (p+1) 2 := by
  have h₁ : ¬3 ∣ p := fun hd =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd).not_lt (by omega)
  unfold Res
  omega

lemma resSquare (p : ℕ) : Res (p*p+p+1) 1 := by
  unfold Res
  rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod]
  have : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases this with h|h|h <;> rw [h] <;> decide

lemma evenSucc {p : ℕ} (hp : p.Prime) (hl : 53 ≤ p) : 2 ∣ p+1 := by
  have := hp.eq_two_or_odd
  omega

lemma resFive (x y z w u : ℕ)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
    Res ((x+1)*(y+1)*(z+1)*(w+1)*(u+1)) 2 ∧ 4 ∣ (x+1)*(y+1)*(z+1)*(w+1)*(u+1) := by
  constructor
  · exact ((((resPrime hx h1).mul (resPrime hy (by omega))).mul
      (resPrime hz (by omega))).mul (resPrime hw (by omega))).mul (resPrime hu (by omega))
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (evenSucc hx h1) (evenSucc hy (by omega))) _) _) _

def Residues (n : ℕ) : Prop := 3 ∣ n ∧ 5 ∣ n ∧ ¬11 ∣ n

lemma resCube (p : ℕ) : Res (p^3+p^2+p+1) 1 := by
  unfold Res
  rw [Nat.add_mod, Nat.add_mod (_ + _) p, Nat.add_mod (p^3), Nat.pow_mod p 3, Nat.pow_mod p 2]
  have : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
  rcases this with h|h|h <;> rw [h] <;> decide

abbrev Row (S b : ℕ) : Prop := ((S=15314 ∧ b=8325) ∨ (S=9648314 ∧ b=5203125) ∨ (S=241210814 ∧ b=130078125))

theorem good_general (n v f V : ℕ) (hn : Residues n) (he : ds n = coeff v f * V)
    (h4 : 4 ∣ V) (hw : weight v f < 24000)
    (hgap : coeff v f % 3 = 2 →
      (11 ∣ coeff v f ∨ Row (coeff v f) (base v f)) →
      (weight v f ≤ 452 → (coeff v f = 15314 ∧ base v f = 8325) ∨
        (coeff v f = 385814 ∧ base v f = 208125)) →
      (weight v f ≤ 8 → coeff v f = 15314 ∧ base v f = 8325) →
      coeff v f * V ≠ 2*n+2 ∧ coeff v f * V ≠ 2*n+22) : GoodSigma n := by
  obtain ⟨h3,h5,h11⟩ := hn
  change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
  rw [he]
  refine ⟨dvd_mul_of_dvd_right h4 _, ?_⟩
  rcases fixed_patterns v f hw with h|h|⟨h,ht,hlo,hsm⟩
  · have := dvd_mul_of_dvd_left h V
    omega
  · have := dvd_mul_of_dvd_left h V
    omega
  · exact hgap h ht hlo hsm

theorem good_of_pattern (n v f V : ℕ) (hn : Residues n) (he : ds n = coeff v f * V)
    (h4 : 4 ∣ V) (hw : weight v f < 24000) (hV : Res V 1)
    (hgap : coeff v f % 3 = 2 →
      (weight v f ≤ 452 → (coeff v f = 15314 ∧ base v f = 8325) ∨
        (coeff v f = 385814 ∧ base v f = 208125)) →
      (weight v f ≤ 8 → coeff v f = 15314 ∧ base v f = 8325) →
      coeff v f * V ≠ 2*n+2) : GoodSigma n := by
  refine good_general n v f V hn he h4 hw ?_
  intro h _ hlo hsm
  have hs : Res (coeff v f) 2 := Or.inr h
  have hs' : Res (coeff v f * V) 2 := hs.mul hV
  have := hn.1
  unfold Res at hs'
  exact ⟨hgap h hlo hsm,by omega⟩

lemma good_odd (n v f V : ℕ) (hn : Residues n) (he : ds n = coeff v f * V)
    (h4 : 4 ∣ V) (hw : weight v f < 24000) (hV : Res V 2)
    (hgap : Row (coeff v f) (base v f) →
      (weight v f ≤ 8 → coeff v f = 15314 ∧ base v f = 8325) →
      coeff v f * V ≠ 2*n+22) : GoodSigma n := by
  refine good_general n v f V hn he h4 hw ?_
  intro hc ht _ hsm
  have hs : Res (coeff v f) 2 := Or.inr hc
  have hs' : Res (coeff v f * V) 1 := hs.mul hV
  have := hn.1
  unfold Res at hs'
  refine ⟨by omega, ?_⟩
  rcases ht with h|h
  · have hh := dvd_mul_of_dvd_left h V
    have h11 := hn.2.2
    omega
  exact hgap h hsm

end OddBlock

namespace OddBlock.SieveAfter37

/-- The possible two smallest tail primes after reduction modulo three. -/
def choices : List ℕ := [61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229]

set_option maxHeartbeats 4000000 in
theorem few : ∀ j ∈ List.range 188, (j+53).Prime → (j+53)%3 = 1 → j+53 ∈ choices := by
  decide +kernel

/-- After absorbing the smallest prime x into the coefficients, the five
remaining primes have product T. A packed word provides one candidate inverse
per x. Lean verifies the modular identities and the exclusion of every
remaining residue using the two necessary divisibilities at y. -/
def hint (s x : ℕ) : ℕ := (s >>> (56*choices.idxOf x)) % (2^56)

abbrev Good (A B s : ℕ) : Prop :=
  ∀ x ∈ choices, x ≤ 187 → B*x^6 < 10^21 →
    let b := B*x
    let C := 16*A*(x+1)
    let K := hint s x
    Nat.gcd C b = 1 →
      K < C ∧ C ∣ 1+K*b ∧
      ∀ j ∈ List.range (10^21/b/C+1),
        let T := K+C*j
        T%3 = 1 → b*T < 10^21 →
          ∀ y ∈ choices, x < y → y ∣ T → ¬y+1 ∣ 2*((b*T+1)/C)

def sqHints0 : List ℕ :=
  [ 0x63fba247f000006831b3479000018f00813c7000017da0a8dad00000000000000000013142d537500000000000000000001de94a2bd00000c8e61cf2b0000000000000000000000000000000000929a88990000007c024da7,0x122502125900001a0dc352e700001baed9428d00000000000000000009e1cbf3550000000000000000000513b5019d00000fddce43cb000000000000000000000000000000000bd22d81790000081881ac87,0,
    0x7f3b88881000013138f71bf0000059fe38bd500000000000000000018667a2fdd0000000000000000000943e60965000011895e96830000000000000000000000000000000006e0935ea100000009620d5f,0x1e446e7fc900000584dc0df700002ddcebb9bd0000000000000000002221589305000000000000000000038aa0f3cd000000000000000000000000000000000000000000000014a01093690000095ca7e1d7,0x9c821c3700001604551ffd0000000000000000002c2b6a3e450000000000000000000aed5b160d000013bb3c63db000000000000000000000000000000000fdf4c51290000059de336d7,
    0x27f725393f00003b70d7c49500000000000000000011e76f959d00000000000000000018866f5f2500000d002670c3000000000000000000000000000000000a560f7a61000014a4a1e51f,0,0xc2f3b7a15000000000000000000226d0b165d0000054ff48bcb000000000000000000000000000000001bcc5777b90000054e656107,
    0x1f70629dfd000010e856adab000000000000000000000000000000002bafd693d900000b4ccd1e67,0x217099426d00000000000000000032b52a817500000cb7726373000000000000000000000000000000001413f576710000167c917b8f,0x39d7b648bd0000000000000000004e07319c450000000000000000000000000000000000000000000000000000000000001b182f9e7f,
    0x29b9fe08a50000000000000000001a1d4f2f6d000044a82b367b000000000000000000000000000000001d260b030900002405c05177,0x1232cbaaa5000000000000000000190b494a6d000049278014fb000000000000000000000000000000001d7d38430900000a96acb6f7,0,
    0,0x6080d03eb50000000000000000000000000000000070a02f0a2b0000000000000000000000000000000041feb5e1d900001566030827,0,
    0x891a6a5a8d0000000000000000000f1af9ac95000000000000000000000000000000000000000000000054409ba2110000232a69666f,0xc63cd6bf9d000000000000000000414879892500009a343587c3000000000000000000000000000000001a96a3bbe100001172c1e69f,0x976bccf80d000040b8d7755b00000000000000000000000000000000008e1afd290000065a5be1d7,
    0xa7d8d986cd0000212558695b000000000000000000000000000000000e4be895e90000578ad97297,0x32d9af84650000860ef8df0300000000000000000000000000000000140a8d1c2100007367c3eb9f,0x3318612c550000782b6d1d130000000000000000000000000000000078648291d100006ca33ec2af,
    0x2ea444e79d00001d0462d1cb000000000000000000000000000000008c417e5ff90000690588de87,0x6c2f2a45bd0000000000000000000000000000000000000000000000691904b699000070e104f3a7,0,
    0x101d44aba050000944c8418a300000000000000000000000000000000959cdae941000097a5719abf,0,0x716954742d0000fb6141dcbb0000000000000000000000000000000061aac976c9000091ff5f0bb7,
    0x46ca8edb85000100cc02d9630000000000000000000000000000000080b2c46e410000389beee7ff,0x1d5bcce33500004f8d51f8730000000000000000000000000000000022f96b26b1000048bf68abcf,0x8a2d077c3d00000000000000000000000000000000000000000000000db5e8be190000d4584200e7,
    0xd04b9f961d0000c0fb273dcb000000000000000000000000000000004c20cd28f900008714fec247,0x11d7a9210d50000024f90fbd3000000000000000000000000000000008a0e851bd100000000000000,0x1873b8818e50000dc51752dc30000000000000000000000000000000004cced6a21000031d196a11f,
    0,0x11ebe2408d00019a6f0ce69b00000000000000000000000000000000cf378c92a9000098ec3c4c57,0xee7b1f9ba50000d8c96ab9030000000000000000000000000000000124f04a19e100002ffceede5f,
    0xbe5909a4150000000000000000000000000000000000000000000001105ac6941100009466e619af,0x8c29be56dd00007e08c5e10b0000000000000000000000000000000036b19242390001038c80c4c7,0,
    0x1202c546df50001313ad6273300000000000000000000000000000000000000000000009470f99c4f,0x20d46454fc50000f5f182502300000000000000000000000000000000b836e5f30100000f64778fff,0x1ba5a4d6ded0002212117853b00000000000000000000000000000000e7f9d2718900005af0333737,
    0,0x18e4888898100009342a6d23f,0x1dc40e713b30000000000000000000000000000000140e34e97f100016f30442e0f ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest0 : ∀ i ∈ List.range 48,
    let p := 53+6*(0+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints0.getD i 0) := by
  decide +kernel

def sqHints1 : List ℕ :=
  [ 0,0x235fe0e128b00000000000000000000000000000000d07404343900017c8438aa07,0x2af574f3653000000000000000000000000000000000f57eaa411000114c517c86f,
    0,0x1c6a7ac2fdb0000000000000000000000000000000044531c86a90000558a39a357,0x134afe5136900002377b46517,
    0,0x6a2a8abfd1000126984a456f,0x1a43de16ef9000003db41cdc7,
    0xeb21a30199000173c7aa35e7,0x1d6c09414310001f2f6dd454f,0x6a29a4a9c100022d59dd067f,
    0x1e93c0bcdc900000000000000,0xba5ea626c9000027217a5ff7,0x7a256a7ff,
    0xf56f5fec4f,0,0xdc498531f900018403876fc7,
    0x13985cbfb5100005ac54fa4ef,0,0x2b52447a0690002ba6046f397,
    0x21be61f28a90001d9397cfa97,0xa4decebde10002c6be2b80df,0x364ed2225110001ec14e023af,
    0x2f640d45b900024defaa83c7,0,0x24ded13a2f10001064feb55cf,
    0x36a838e8b0100024807107eff,0x1c896ccb98900016e079255b7,0x2a2f0f645090000b721dae6b7,
    0x480d8a2401000112fcfb5a3f,0,0,
    0x58b7f7e5b9000109203fbdc7,0x272595ebb11000112f6a81cef,0,
    0x437db1c4ca900034fb9548957,0x1e70c4ca46900009745fd3c97,0x2fba51bd8a100045dd0e8aedf,
    0xa2b6450ad100006052b6136f,0,0x2c7bf6058190004565e1491a7,
    0x471546cbcb100041645306acf,0x2dc0c9754410000307315f93f,0x2dd8386f1c900006560a33c77,
    0,0x4c16c9771c10002d03c39d4ff,0x12b86c046b100000000000000 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest1 : ∀ i ∈ List.range 48,
    let p := 53+6*(48+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints1.getD i 0) := by
  decide +kernel

def sqHints2 : List ℕ :=
  [ 0x34c502c27,0xce1ecc8d790000cbbb73d187,0x2b3f9ddc8510000f764c434af,
    0x25e707b9c2100013223ad6c9f,0x324550c5e690000822c6fdad7,0x35a749705a9000078676f4e17,
    0,0x2542d60ee110001d97bb7a5af,0x14d69fb383900005ee7c59147,
    0x52027c1ac590003623d709da7,0,0x4ca1d7d7581000325a83ba97f,
    0x6290f889d090004c81663d377,0x4d06472f4f7,0,
    0x2f9f578c2f1000081138c77cf,0x7edfc30785900065635095367,0x6366d4127c7,
    0x2565c9dba91000710dd9d44ef,0x6536ab159610000a18fbc8e1f,0x6846e99b4290007aad4c3ff57,
    0x5b6b532a96900076c2d685fd7,0x187e7de63210002a16a4ebf5f,0,
    0x8dcbc04b3790001a34f475607,0,0x3c0587d5a3100065d8ba9efcf,
    0x264b028fc410002a477c929ff,0x34f9f323fc900072529b412f7,0,
    0x52e60d73410006eb7bb3e47f,0x58bdfea85b1000005dc62f98f,0x9b54f23329900078e835f8367,
    0x79ac35d407900083b82307007,0x8f94a4f022f,0x5ed0cb0ef210005054ca8b61f,
    0,0x4c7fc148c2900034685198317,0x672a46860e100000f665b805f,
    0x22421b27b910005099f64152f,0x659cd4006b90008175ed37747,0x16b0c94c9d9000785a94652e7,
    0x1be360c5c710006e34e14e30f,0x6c49c6865010009a4c5b1857f,0,
    0,0x1151394b681000acc4dea52ff,0x2b3803229f1000a2f45d5c0cf ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest2 : ∀ i ∈ List.range 48,
    let p := 53+6*(96+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints2.getD i 0) := by
  decide +kernel

def sqHints3 : List ℕ :=
  [ 0x8fc342fe159000356431640a7,0,0x794aeed3311000aa97fdc9eef,
    0,0xad5f45e9fa900018ba0a42597,0x6674f231a6900053fcdff5017,
    0xc92a8d0faa10008e83d43c85f,0xd298ad6ef51000217e47175af,0xd93d5b4bff900056262770d47,
    0xbd960948f19000c2a9a277ca7,0x71266464ab1000bd8383575cf,0xb46c37e36c100039b9f46733f,
    0xad6e0b0ad4900000000000000,0x163369a07c90006904e0234b7,0,
    0,0xf36a5d19c1900075db361f0a7,0x1c171ee0f90000fe6d6b7a47,
    0,0x71515b3d210004e6dfb9035f,0x4554729b957,
    0x8be7a2e7d2900007e988dd917,0x57a35f13961000ec188dc519f,0x51108eb5511000a9c98c60c6f,
    0x7be28ade1390003b464441807,0x17812a94dd90000db18eacde7,0x58a5fd961f1000af3c7e1c40f,
    0,0,0xfb4a19e6489000221574c49b7,
    0x27bee71f30100048a98cf9bff,0xb31a3df1e7100036ca7419bcf,0xd0218225a27,
    0x4b343532f39000bbeb8b25c47,0,0x126b99d7f061000ea3f8d5f19f,
    0x115e8e741a9000c068d7fba57,0xb51df13f757,0xd6479b5212100000000000000,
    0xd50311a3651000622d11d4d2f,0,0x3df06b80167,
    0x45720c8c24f,0x10c7f438317f,0x77d989b58f7,
    0x4e7d87e93b7,0xbd5d504437f,0x12b12deb684f ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest3 : ∀ i ∈ List.range 48,
    let p := 53+6*(144+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints3.getD i 0) := by
  decide +kernel

def sqHints4 : List ℕ :=
  [ 0x12045a665e67,0x14bb54fb3c7,0x5d6aafd18af,
    0x8f017b8fbdf,0xd31ddeb31d7,0,
    0xee73f8f1c9f,0,0xa98f9e08f47,
    0xdc854a08327,0x22edc2c7c0f,0,
    0xef53f6faff7,0xa016145ddf7,0x67a9111ca7f,
    0x166dc52d320f,0x104a13d7bf67,0xdd49f7c3907,
    0,0x2d7529425f,0xb0b391e2dd7,
    0x56871d311d7,0x25e22cd5c1f,0x85b7ddfbd2f,
    0,0,0x18455cc8f0f,
    0x1809e569443f,0x18375c422eb7,0,
    0x11cd07eb6e3f,0,0xa127300fa67,
    0x19f03fff1a07,0x1702a482c36f,0x3747b75115f,
    0xfdeb80b1457,0x1e9a3093597,0xd8fb64b8fdf,
    0x1193f920a0ef,0xbf27da1e987,0x17d4f381dc27,
    0,0,0,
    0x20c780620b7,0x5f71770db7f,0x166830eb1e4f ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest4 : ∀ i ∈ List.range 48,
    let p := 53+6*(192+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints4.getD i 0) := by
  decide +kernel

def sqHints5 : List ℕ :=
  [ 0x13c3f0cdb4e7,0x152354e6b207,0xfe2d45516ef,
    0,0x467744e6017,0x1ece32ce10d7,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest5 : ∀ i ∈ List.range 48,
    let p := 53+6*(240+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints5.getD i 0) := by
  decide +kernel

def sqHints6 : List ℕ :=
  [ 0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest6 : ∀ i ∈ List.range 48,
    let p := 53+6*(288+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints6.getD i 0) := by
  decide +kernel

def sqHints7 : List ℕ :=
  [ 0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest7 : ∀ i ∈ List.range 44,
    let p := 53+6*(336+i)
    Good (15314*(p*p+p+1)) (8325*p^2) (sqHints7.getD i 0) := by
  decide +kernel

theorem sqGood (j : ℕ) (hj : j < 380) :
    let p := 53+6*j
    ∃ s, Good (15314*(p*p+p+1)) (8325*p^2) s := by
  dsimp only
  by_cases h0 : j < 48
  · have hh := sqTest0 (j-0) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 0+(j-0)=j by omega] at hh
    exact ⟨_,hh⟩
  by_cases h1 : j < 96
  · have hh := sqTest1 (j-48) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 48+(j-48)=j by omega] at hh
    exact ⟨_,hh⟩
  by_cases h2 : j < 144
  · have hh := sqTest2 (j-96) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 96+(j-96)=j by omega] at hh
    exact ⟨_,hh⟩
  by_cases h3 : j < 192
  · have hh := sqTest3 (j-144) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 144+(j-144)=j by omega] at hh
    exact ⟨_,hh⟩
  by_cases h4 : j < 240
  · have hh := sqTest4 (j-192) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 192+(j-192)=j by omega] at hh
    exact ⟨_,hh⟩
  by_cases h5 : j < 288
  · have hh := sqTest5 (j-240) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 240+(j-240)=j by omega] at hh
    exact ⟨_,hh⟩
  by_cases h6 : j < 336
  · have hh := sqTest6 (j-288) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 288+(j-288)=j by omega] at hh
    exact ⟨_,hh⟩
  have hh := sqTest7 (j-336) (List.mem_range.mpr (by omega))
  dsimp only at hh
  rw [show 336+(j-336)=j by omega] at hh
  exact ⟨_,hh⟩

def sq25Hints0 : List ℕ :=
  [ 0x6f00823d4500005f62759663000000000000000000000000000000005138f63d8100008033b54f3f,0x1011c5f69250001a0fc6de5c300000000000000000000000000000000f577208d61000110c7a77f5f,0,
    0,0,0x15d1de53b910000fd013c532f,
    0x168b5e78c09000236118518f7,0,0x352692852a10001291024bfdf,
    0x3f26a2fa3c10003c3d859ddbf,0x2ed7fa2fd190003eaeb573b67,0x2684b325817,
    0x5f72cf419f10000893bfea5cf,0x2d3d518bf10005409405044f,0,
    0,0x4b034628fc100062740b53fbf,0x1a9bd4897a100000000000000,
    0x7b93106dbb90005a8f1bbebc7,0x54b10c3b28900045f78c8b5b7,0x127d05f1911000a32365abc2f,
    0x8e20cee56510006497b5a3b6f,0x2e627cce5490002b24b241ef7,0x2e608b59e790008575666f107,
    0x11534fb8e10001cfdc9afa1f,0x9fe4ee5480100092b6ec800bf,0,
    0xbdb77d7236900099f077cae97,0,0x1039d0b42b1000d601c302f0f,
    0xaaac8c7cd97,0x1287f400e7a7,0x1480e650e63f,
    0x15f1184d241f,0,0xba325dbc4b7,
    0,0,0x1244012aa637,
    0x3c05ace9187 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sq25Test0 : ∀ i ∈ List.range 40,
    let p := 53+6*(0+i)
    Good (385814*(p*p+p+1)) (208125*p^2) (sq25Hints0.getD i 0) := by
  decide +kernel

def sq25Hints1 : List ℕ :=
  [ 0xcc6629e9edf,0,0x204a13383ca7,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sq25Test1 : ∀ i ∈ List.range 29,
    let p := 53+6*(40+i)
    Good (385814*(p*p+p+1)) (208125*p^2) (sq25Hints1.getD i 0) := by
  decide +kernel

theorem sq25Good (j : ℕ) (hj : j < 69) :
    let p := 53+6*j
    ∃ s, Good (385814*(p*p+p+1)) (208125*p^2) s := by
  dsimp only
  by_cases h0 : j < 40
  · have hh := sq25Test0 (j-0) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 0+(j-0)=j by omega] at hh
    exact ⟨_,hh⟩
  have hh := sq25Test1 (j-40) (List.mem_range.mpr (by omega))
  dsimp only at hh
  rw [show 40+(j-40)=j by omega] at hh
  exact ⟨_,hh⟩

def cuHints0 : List ℕ :=
  [ 0,0x1d0e3328587000087a6338ff9,0,
    0,0x7a72413ebd0002162f3cc3c3,0,
    0,0,0,
    0,0,0x1b20330b22b0003230197a155,
    0,0,0x738ebf45e1000124fda39d9f,
    0,0x1305af3d38b,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0x6f346251e4d ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem cuTest0 : ∀ i ∈ List.range 32,
    let p := 53+2*(0+i)
    Good (15314*(p^3+p^2+p+1)) (8325*p^3) (cuHints0.getD i 0) := by
  decide +kernel

def cuHints1 : List ℕ :=
  [ 0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem cuTest1 : ∀ i ∈ List.range 30,
    let p := 53+2*(32+i)
    Good (15314*(p^3+p^2+p+1)) (8325*p^3) (cuHints1.getD i 0) := by
  decide +kernel

theorem cuGood (j : ℕ) (hj : j < 62) :
    let p := 53+2*j
    ∃ s, Good (15314*(p^3+p^2+p+1)) (8325*p^3) s := by
  dsimp only
  by_cases h0 : j < 32
  · have hh := cuTest0 (j-0) (List.mem_range.mpr (by omega))
    dsimp only at hh
    rw [show 0+(j-0)=j by omega] at hh
    exact ⟨_,hh⟩
  have hh := cuTest1 (j-32) (List.mem_range.mpr (by omega))
  dsimp only at hh
  rw [show 32+(j-32)=j by omega] at hh
  exact ⟨_,hh⟩

end OddBlock.SieveAfter37







namespace OddBlock.SieveAfter37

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

private lemma impossible (A B x y T U s : ℕ) (test : Good A B s) (hx : x ∈ choices)
    (hy : y ∈ choices) (hx' : x ≤ 187) (hxy : x < y)
    (hmax : B*x^6 < 10^21) (hp : 0 < B*x) (he : 16*A*(x+1)*U = B*x*T+1)
    (hb : B*x*T < 10^21) (hm : T%3 = 1) (hyT : y ∣ T) (hyU : y+1 ∣ 2*U) : False := by
  let b := B*x
  let C := 16*A*(x+1)
  let K := hint s x
  have hco : Nat.gcd C b = 1 := by
    have h₁ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left C b) U
    have h₂ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right C b) T
    change C*U = b*T+1 at he
    rw [he] at h₁
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₁)
  obtain ⟨hk,⟨D,hD⟩,ht⟩ := test x hx hx' hmax hco
  have hc : 0 < C := Nat.zero_lt_of_lt hk
  have hmod := residue b C K D T U hD he
  rw [Nat.mod_eq_of_lt hk] at hmod
  have hres := (Nat.mod_add_div T C).symm
  rw [hmod] at hres
  have hle : T ≤ 10^21/b := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hb.le)
  have ht' := ht (T/C) (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
  change let V := K+C*(T/C); V%3=1 → b*V < 10^21 →
    ∀ y ∈ choices, x < y → y ∣ V → ¬y+1 ∣ 2*((b*V+1)/C) at ht'
  dsimp only at ht'
  rw [← hres] at ht'
  have ht'' := ht' hm hb y hy hxy hyT
  change C*U = b*T+1 at he
  rw [← he, Nat.mul_div_cancel_left _ hc] at ht''
  exact ht'' hyU

private lemma choice (x : ℕ) (hp : x.Prime) (hl : 53 ≤ x) (hh : x ≤ 240)
    (hm : x%3=1) : x ∈ choices := by
  have h := few (x-53) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at h
  exact h hp hm

private lemma modPrime (x V : ℕ) (hp : x.Prime) (hl : 53 ≤ x)
    (hd : x+1 ∣ V) (hV : ¬ 3 ∣ V) : x%3=1 := by
  have hn : ¬3 ∣ x := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₁ : ¬3 ∣ x+1 := fun h => hV (h.trans hd)
  omega

private lemma plusEven (x : ℕ) (hp : x.Prime) (hl : 53 ≤ x) : 2 ∣ x+1 := by
  have := hp.eq_two_or_odd
  omega

private lemma atLeast (a b c d e f m : ℕ) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c)
    (hd : m ≤ d) (he : m ≤ e) (hf : m ≤ f) : m^6 ≤ a*b*c*d*e*f := by
  simp only [pow_succ, pow_zero, Nat.one_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul ha hb) hc) hd) he) hf

private lemma squareIndex {p : ℕ} (hp : p.Prime) (hl : 53 ≤ p)
    (hs : ¬3 ∣ p*p+p+1) : p = 53+6*((p-53)/6) := by
  have h₀ : ¬3 ∣ p := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₁ : p%3 ≠ 1 := by
    intro h
    apply hs
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod, h]
  have := hp.eq_two_or_odd
  omega

private lemma within (A B p : ℕ) (hp : p.Prime) (hl : 53 ≤ p)
    (hr : (A = 15314*(p*p+p+1) ∧ B = 8325*p^2) ∨
      (A = 385814*(p*p+p+1) ∧ B = 208125*p^2) ∨
      (A = 15314*(p^3+p^2+p+1) ∧ B = 8325*p^3))
    (hb : B*53^6 < 10^21) (hA : ¬3 ∣ A) : ∃ s, Good A B s := by
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : p < 2328 := by
      by_contra! h
      exact (show ¬8325*2328^2*53^6 < 10^21 by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) hb)
    have t := sqGood ((p-53)/6) (by omega)
    dsimp only at t
    rw [← squareIndex hp hl (fun h => hA (Nat.dvd_mul_left_of_dvd h _))] at t
    exact t
  · have h : p < 466 := by
      by_contra! h
      exact (show ¬208125*466^2*53^6 < 10^21 by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) hb)
    have t := sq25Good ((p-53)/6) (by omega)
    dsimp only at t
    rw [← squareIndex hp hl (fun h => hA (Nat.dvd_mul_left_of_dvd h _))] at t
    exact t
  · have h : p < 176 := by
      by_contra! h
      exact (show ¬8325*176^3*53^6 < 10^21 by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))) hb)
    have t := cuGood ((p-53)/2) (by omega)
    have odd := hp.eq_two_or_odd
    dsimp only at t
    rw [show 53+2*((p-53)/2)=p by omega] at t
    exact t

end OddBlock.SieveAfter37
namespace OddBlock

open SieveAfter37 in
set_option maxHeartbeats 1800000 in
theorem six_after37 (A B p : ℕ) (hp : p.Prime) (hl : 53 ≤ p)
    (hr : (A = 15314*(p*p+p+1) ∧ B = 8325*p^2) ∨
      (A = 385814*(p*p+p+1) ∧ B = 208125*p^2) ∨
      (A = 15314*(p^3+p^2+p+1) ∧ B = 8325*p^3))
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : B*(x*y*z*w*u*q) < 10^21) :
    A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) ≠ 2*(B*(x*y*z*w*u*q))+2 := by
  intro he
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let T := y*z*w*u*q
  let W := (y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have hB : 8325*53^2 ≤ B := by
    have hsq := Nat.pow_le_pow_left hl 2
    have hcu := Nat.pow_le_pow_left hl 3
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have bpos : 0 < B := by omega
  have bthree : 3 ∣ B := by
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  have nth : ¬3 ∣ A*V := by
    change A*V = 2*(B*Q)+2 at he
    rw [he]
    have := Nat.dvd_mul_right_of_dvd bthree Q
    omega
  have nv : ¬3 ∣ V := fun h => nth (Nat.dvd_mul_left_of_dvd h A)
  have na : ¬3 ∣ A := fun h => nth (Nat.dvd_mul_right_of_dvd h V)
  have hlow : x^6 ≤ Q := atLeast _ _ _ _ _ _ _ le_rfl h2.le (by omega)
    (by omega) (by omega) (by omega)
  have hmax : B*x^6 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hlow) hb
  have hsmall : B*53^6 < 10^21 := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)) hmax
  have hx' : x ≤ 187 := by
    by_contra! hx'
    exact (show ¬8325*53^2*188^6 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB (Nat.pow_le_pow_left hx' 6)) hmax)
  have hy' : y ≤ 240 := by
    by_contra! hy'
    have hmin : 53*241*241*241*241*241 ≤ Q := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 hy') (by omega)) (by omega)) (by omega)) (by omega)
    exact (show ¬8325*53^2*(53*241*241*241*241*241) < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB hmin) hb)
  have mx := modPrime x V hx h1 ⟨W, by unfold V W; ac_rfl⟩ nv
  have my := modPrime y V hy (by omega)
    ⟨(x+1)*(z+1)*(w+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ nv
  have mz := modPrime z V hz (by omega)
    ⟨(x+1)*(y+1)*(w+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ nv
  have mw := modPrime w V hw (by omega)
    ⟨(x+1)*(y+1)*(z+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ nv
  have mu := modPrime u V hu (by omega)
    ⟨(x+1)*(y+1)*(z+1)*(w+1)*(q+1), by unfold V; ac_rfl⟩ nv
  have mq := modPrime q V hq (by omega) (Nat.dvd_mul_left _ _) nv
  have hm : T%3 = 1 := by
    unfold T
    rw [Nat.mul_mod, Nat.mul_mod (y*z*w), Nat.mul_mod (y*z), Nat.mul_mod y, my,mz,mw,mu,mq]
  have ht : 16 ∣ (z+1)*(w+1)*(u+1)*(q+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (plusEven z hz (by omega))
      (plusEven w hw (by omega))) (plusEven u hu (by omega))) (plusEven q hq (by omega))
  have hw' : 32 ∣ W := by
    have h := Nat.mul_dvd_mul (plusEven y hy (by omega)) ht
    convert h using 1
    unfold W
    ac_rfl
  have hyw : 16*(y+1) ∣ W := by
    have h := Nat.mul_dvd_mul ht (dvd_refl (y+1))
    convert h using 1
    unfold W
    ac_rfl
  obtain ⟨U,hU⟩ := hw'
  have hyU : y+1 ∣ 2*U := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16)
    rw [← Nat.mul_assoc, show 16*2=32 by decide, ← hU]
    exact hyw
  have hq' : B*x*T = B*Q := by unfold T Q; ac_rfl
  have hV : V = (x+1)*W := by unfold V W; ac_rfl
  have hel : 16*A*(x+1)*U = B*x*T+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    change A*V = 2*(B*Q)+2 at he
    rw [hV,hU] at he
    rw [hq', Nat.mul_add 2 (B*Q) 1,Nat.mul_one, ← he]
    rw [show 32 = 2*16 by decide]
    ac_rfl
  obtain ⟨s,test⟩ := within A B p hp hl hr hsmall na
  exact impossible A B x y T U s test
    (choice x hx h1 (by omega) mx) (choice y hy (by omega) hy' my) hx' h2
    hmax (Nat.mul_pos bpos hx.pos) hel (by rw [hq']; exact hb) hm
    ⟨z*w*u*q, by unfold T; ac_rfl⟩ hyU

end OddBlock

namespace OddBlock.TwoSquares

private def rows : List ℕ := [
  0x30b6a745e26b198b749a1ca300000000000057f57fb3a84b093f8214fd5b49e9687198f30000000000001348c20c09fb38bba979f66b49590154c18301d754197583516ca707eacb0000000000000000000000002b2c505b7f3300000000000002776291644b3c889295ad830000000000002989fc93f9ab000000000000000000000000011f13e485b308f0f9c0f2bb3b3d022f92cb0000000000001704d13382630000000000001cda1c3a5c5b03e9053e12f300000000000005a0cebdca9b0272a095298b0e4178da90c3000000000000205e6787674b1aac2fbe68db1af28f7db2330000000000000e543a30f6fb0000000000000000000000000c0de2e00743037b21adeaab0fc602cffd3b0f05a522f65310065f7168d3118dcdd9f0fb00000000000000000000000003c92a1c3ce30000000000000000000000000a06fbd45bf3098063631a1300000000000001fb166562cb0411a2d06f4303258063f5a3000000000000050daa0de85b023acd310d3300000000000000bdedbbf99b00000000000001662d1bffe3000000000000,
  0x5e2d89ab3ecb23a60b160da35db12a3710a32b09b902120b00000000000062d476180793213afbff72f300000000000054bdc4ac81eb2b17a5f60583000000000000273cf7189d0b1c26475de83b00000000000003c2fdd4c11311ee208ff2db4353e4fa386b000000000000223c76d712631e9c2bddf58b26cd7143513b15e0c79fadf300000000000000caeb0d9efb1cf02f1eb5ab22f35254da43102aaef1b32302f86fa9a94b22fc7f98f13b16b86630399300000000000011f027a13b1b00000000000004e2100bf8631c9fbeb73183102d1b77b74b0d2f891a2dbb04764d1e5db30bb52853ffd30ec9865a7c1b11315ef24bcb0000000000000c817b3b7de300000000000000000000000002de9081c13301a8a35534b309db47dee57b03e4c8f3ea0b0334c30a94430332699e6983000000000000064a315689fb0577fc3d09d301cd0125c21302cec58d9b1b000000000000000000000000000000000000,
  0x0,
  0x74f883018ea30f46b373a5530000000000006717dd768ccb4e3b33621ff34e84cfac34430000000000000591a2ccbc9b11a4158eb623001da1e1dcb304b48a72c94b0000000000002b913376831310c2b18733a310543e3a813b3dcacc21781b0217c87edf032e760ee9b99333edef8071ab00000000000013c0eec9045300000000000013b589aa95db1edca431ecdb19bef69ff9a304e50789f3b31ea754e7bfeb1569d842aa4b0bf76447b8530e2f5c290a030000000000000285411adcfb0000000000000000000000000a7970eca40b0dcd0202182b043ea4bf6a13009cf3e66f0300fb577ee05b077a498d78fb000000000000022005a2019304f5fb4c60cb05bcec1923eb000000000000000000000000000000000000000000000000,
  0x4026c1b925ab000000000000000000000000591110f9f5336d2e7a9ce09b60074f8a5b8b0000000000000000000000000000000000001405d8c2e9bb3be3a3e0d013270aef339ff31409aa0de19b00000000000027e8ffb6252300000000000003aba8932e4b00000000000015a8c24dab5305759cdf041300000000000006994204514b0000000000001ade54af4f0308a47ca711cb06b55b10ecdb00000000000000000000000000000000000000000000000010b487ba1d2300103242814306d170d3bdcb065f2e823b9b00000000000000c5291563d30000000000000909ab51606b05db99349c83000000000000000000000000000000000000000000000000000000000000,
  0x35574f12ab3b5577361164eb4edb73d331830000000000003c540cb8e4cb3bae14c36e1b25500d55a41322a88794dd13056c9fb51a7b3004fd64d06b2c7a7c2685e30000000000001ab578177deb0000000000001d6271a66a1330d4cb574a53107d38a4d17b2cf7a209878b10cfc9c4b4a3005d5ceb8d031c1cfae56eeb057b1f675b9b0000000000001086974ee3d300000000000000000000000009a0596432030bee5b1c4163037cf9080dcb12201dc4dc7b08cd756d54b3090288cd471300000000000006cd06cf520b000000000000000000000000000000000000000000000000000000000000000000000000,
  0x332b3fef477350e67238d6c33e786714c2bb3b5ce54de97b61e60a151e43288a2c88ffb33b183e6638eb0000000000000dec24b728930000000000000a9bd0e625db3ed6b1ba841b39213dff10c31dc55a211a3319fc0a59bdab1ea79c2a5fcb16e2058ed0b3068773d376830000000000001d04607f2b7b000000000000000000000000044b64b0056b0eb4e8be27cb169476ff19f304a594ecd063019e4f16865b0ef66ce15a7b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x1271964823bb219aed49a7f30000000000000b542647a41b00000000000049b874ffa8a338daf071b6434d2eb8d651ab3972ea5b08db34174e7777f32e5ef8000c93350b9c3624fb0d698270530b00000000000012f399f987a30000000000000000000000002403346709b3137c0a0a0cd31189a453ac9b058c7f3b3f2b0b6f30b54cc3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xbf1886cfffb00000000000000000000000054f6eef5cf2355d0633441ab3c6772a8795b28d54707a1d314c910f085331b7fc1f6de1b00000000000000000000000016f606c723630000000000000000000000001b94bc8ba9330f586b08b9930000000000001c5285c8a7ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x9b3d10b52ab537ab26a138b185ab9dbe3530410ca93f9a318bce2798c7b26760e3397fb230471ecd5432edd0e1c31130000000000003b7b0ac7d9ab0000000000000000000000001bb2b37cd33b156a40de0b3b26047e54d8e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x62825ebc3d5b00000000000010edc4a3a23300000000000033111f73c54b16115a222ab33485d302eb2300000000000000000000000000000000000000000000000028aebc247b6b315f3b3df6ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x592db3d4cfdb5e5cf8e4a94b563c186ef8a31486370964632833acdbc16b4b61632a4f9b0000000000003df262fd20b300000000000000000000000025d33eabc483000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3ffe96981a431f89653027630ae84649466b5ce0ff1160fb0000000000002809190fe2d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x0,
  0x0 ]

private def hint (i j : ℕ) := ((rows.getD i 0) >>> (48*j)) % (2^48)

private abbrev Checked (p q K : ℕ) : Prop :=
  let B := 8325*p^2*q^2
  let C := 16*(15314*((p*p+p+1)*(q*q+q+1)))
  Nat.gcd C B ∣ 11 →
    C ∣ 1+K*B ∧ 10^21 ≤ B*((K*11)%C)

set_option maxHeartbeats 12000000 in
private theorem checked : ∀ i ∈ List.range 17, ∀ j ∈ List.range 67,
    let p := 53+6*i
    let q := 53+6*j
    p < q → p*q < 24000 → Checked p q (hint i j) := by
  decide +kernel


/-- A certificate for an inverse modulo C. Substitute CU=BQ+e
into Q+C(KU)=Ke+C(DQ) and take the remainder. -/
private theorem product_residue (B C K D Q U e : ℕ) (hK : 1+K*B = C*D)
    (h : C*U = B*Q+e) : Q%C = (K*e)%C := by
  have hs : Q+C*(K*U) = K*e+C*(D*Q) := by
    rw [Nat.mul_left_comm C K, h, Nat.mul_add,
        ← Nat.mul_assoc K B, ← Nat.add_assoc, Nat.add_comm _ (K*e),
        ← Nat.mul_assoc C D, ← hK, Nat.add_mul, Nat.one_mul]
  calc
    _ = (Q+C*(K*U))%C := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (K*e+C*(D*Q))%C := by rw [hs]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

private lemma idx {p : ℕ} (hp : p.Prime) (hl : 53 ≤ p) (h : ¬3 ∣ p*p+p+1) :
    53+6*((p-53)/6) = p := by
  have m : (p*p+p+1)%3 ≠ 0 := by omega
  rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod] at m
  have bad : ¬3 ∣ p := fun hd =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd).not_lt (by omega)
  have : p%3 ≠ 1 := by intro e; rw [e] at m; revert m; decide
  have := hp.eq_two_or_odd
  omega

private lemma ordered (p q Q U : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : 53 ≤ p)
    (hpq : p < q) (hmax : p*q < 24000) (hb : 8325*p^2*q^2*Q < 10^21)
    (h : 16*(15314*((p*p+p+1)*(q*q+q+1)))*U = 8325*p^2*q^2*Q+11) : False := by
  have h3 : 3 ∣ 8325*p^2*q^2*Q := by
    repeat apply dvd_mul_of_dvd_left
    decide
  have left : ¬3 ∣ p*p+p+1 := by
    intro t
    have hd : 3 ∣ 16*(15314*((p*p+p+1)*(q*q+q+1)))*U :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left t _) _) _) _
    omega
  have right : ¬3 ∣ q*q+q+1 := by
    intro t
    have hd : 3 ∣ 16*(15314*((p*p+p+1)*(q*q+q+1)))*U :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right t _) _) _) _
    omega
  have lp : p < 155 := by
    by_contra! hh
    have := Nat.mul_le_mul hh (by omega : 155 ≤ q)
    omega
  have lq : q ≤ 452 := by have := Nat.mul_le_mul_right q hl; omega
  have htest := checked ((p-53)/6) (List.mem_range.mpr (by omega))
    ((q-53)/6) (List.mem_range.mpr (by omega))
  dsimp only at htest
  rw [idx hp hl left,idx hq (by omega) right] at htest
  let B := 8325*p^2*q^2
  let C := 16*(15314*((p*p+p+1)*(q*q+q+1)))
  have hd : Nat.gcd C B ∣ 11 := by
    have h1 : Nat.gcd C B ∣ C*U := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have h2 : Nat.gcd C B ∣ B*Q := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    change C*U = B*Q+11 at h
    rw [h] at h1
    exact (Nat.dvd_add_iff_right h2).mpr h1
  obtain ⟨⟨D,hD⟩,bound⟩ := htest hpq hmax hd
  have hh := product_residue B C _ D Q U 11 hD h
  have hsmall := Nat.mod_le Q C
  rw [hh] at hsmall
  exact hb.not_ge (le_trans bound (Nat.mul_le_mul_left _ hsmall))

theorem impossible (p q Q U : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hl : 53 ≤ p) (hr : 53 ≤ q) (hne : p ≠ q) (hmax : p*q < 24000)
    (hb : 8325*p^2*q^2*Q < 10^21)
    (h : 16*(15314*((p*p+p+1)*(q*q+q+1)))*U = 8325*p^2*q^2*Q+11) : False := by
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact ordered p q Q U hp hq hl hh hmax hb h
  · rw [Nat.mul_comm] at hmax
    rw [mul_right_comm 8325 (p^2) (q^2)] at hb h
    rw [mul_comm (p*p+p+1) (q*q+q+1)] at h
    exact ordered q p Q U hq hp hr hh hmax hb h

end OddBlock.TwoSquares

namespace OddBlock.Sieve37

/-- The primes 1 modulo 3 up to the upper bound on the fourth smallest prime. -/
def choices : List ℕ := [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937]

def small : List ℕ := [5,7,11,13,17,19,23,29]

set_option maxHeartbeats 2400000 in
theorem few : ∀ j ∈ List.range 149,
    (∀ d ∈ small, ¬d ∣ 55+6*j) → 55+6*j ∈ choices := by
  decide +kernel

def primeProd : ℕ := 1805700327106893388153534292883235580494266907869760869424044007595150943902505342556808808117642424361243905214044264463689453965092358983900282525559755725456854359634936504152872681

theorem inProduct : ∀ w ∈ choices, w ∣ primeProd := by decide +kernel

/-- Absorb the three smallest primes into the coefficients. The packed
entries propose an inverse K. We check its value before using it for
either excess 2*e. Every remaining residue is tested at the fourth prime. -/
def hint (s : List ℕ) (y z : ℕ) : ℕ :=
  ((s.getD (choices.idxOf y) 0) >>> (48*choices.idxOf z)) % (2^48)

abbrev Square (A B x : ℕ) (s : List ℕ) : Prop :=
  ∀ y ∈ choices, x < y → y ≤ 362 → B*x*y^6 < 10^21 →
    ∀ z ∈ choices, y < z → z ≤ 532 → B*x*y*z^5 < 10^21 →
      let b := B*x*y*z
      let C := 8*A*(x+1)*(y+1)*(z+1)
      let K := hint s y z
      ∀ e ∈ [1,11], Nat.gcd C b ∣ e →
        C ∣ 1+K*b ∧
        ∀ j ∈ List.range (10^21/b/C+1),
          let T := (K*e)%C+C*j
          T%3 = 1 → b*T < 10^21 → z < Nat.gcd T primeProd →
            ∀ w ∈ choices, z < w → w ∣ T → ¬w+1 ∣ 2*((b*T+e)/C)

def hints0 : List ℕ :=
  [0,
   0x137c46c0cb0014168e8d7d00000000000000089c0c97b5002f8010f5810000000000000000ea7047f900000000000000136bd09bf100159409beab0000000000000021a75f6f95001f9b736f4f0000ba032d4d000e31b77e47001ebf39d0bf001f617f46d10017560fd48b001001ae48750000000000000018fa12ac7b00062b2d3b2700000000000000124392f9650010f33644b100121acdad97000e34f26a290000c7a22da3000000000000000e501b7e5b000000000000000360288c930000a5682e45000000000000000000000000000000000000000000000000,
   0,
   0,
   0x262431ca9700000000000000363f10f6bf0048bdc0e323000000000000000822bb848b000000000000000f300081f3000de5ee1661000000000000001cae434bdf00308cd47fcd002cc73f5507002bca118eb5002a0ae5b01d001d1354aa93001f410f88010016bb11517f000000000000001b82d635d1000e063dc855000000000000000000000000001a6342b13300165c50c0a5001695fecf1b0009d28d2449000000000000000e282de771000000000000000f6564af19000000000000000000000000000000000000000000000000000000000000,
   0x2f45627749000c1dfcfb45000000000000002299a8159d000000000000003e56279c750034ae513e970000000000000036cf0a8aa900332903a4cb002eecd2f941002ddf0265a3001a200727fb002741fb6ed50029a1dbfbf700141a1574090000000000000007082467a700169b279803000000000000001f1127edb9000f2694c13500155f98fe33001b1fe7808d001bae5c776f000000000000000bee1a9907000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x2bf246fa21004a17beffbd000000000000002222cde6550000000000000042ce3ea76d0004cdcd00bf000000000000000fdf24e8810047e4fae3d30035c37c6d59000431bee8eb0035c69293830010c1ada4cd0002670fff1f0032c8c9bee1000000000000001380aed34f002c38009c4b00000000000000257e502511001b5f57ca2d00012f0066fb0013b5e30dc5002226a165d7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x687c72d78d00000000000000643c675ee50036500c0e67000000000000000bec83bed90046d3840c5b0016aea0ebf100325611cdb3000d3789708b0019dde62745003b9e2b5dc7003e47e1fe39000000000000001c0d1f4277003027c55213000000000000001e6ce63ce900129231ffa500253aa301430020cd8d9d7d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x46368d36e7000000000000002937543e6f002907304375000000000000003ebf03114b0009aa9649510000000000000022fa92465900210d411fe10005acfe3d8f00471a480195001d26bdae6b00000000000000172c978ba5003a8982ec79000000000000002d7da04bfb0007e3b66baf00207576bf09000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xe743009d9000000000000006a47aa11d1004b2a3d454b0000000000000058075f12f5001c0c83cf6f0059bfb273ad0035b39ce367002bcf2cb2df0006181e3cb10030b9766f2b001bf3c654d500000000000000204e19611b00266fc0d647000000000000000b180e1ac50012ded91791000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x141814855f000000000000007776accba7001e5a43e95d000000000000005a2df6f0e30041cd4f431900190730286b0060861b6c61000c32827829000b52a019c7003e2dfcf47d0011b5c04c83000000000000002e6561e70d002bf08c61810000000000000027b5824893000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x840f885eb00000000000000663336df5300242c8c9a01000000000000005ae40d433f001ad7381fed0010927bbbe70031a6569dd500271f82ce3d0027007eaef3005cd7f647a1004f9079f7df000000000000001e502c4f7100255189bd75000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x1c72d37ac100206a69dd9b000000000000006bb01254a5003a7a45c37f0064992075dd002b0e0155f700101fa677ef002e637568a1002c2468597b0051936c578500000000000000133601246b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x52d868f44d0066c1dab45f0000000000000000cdecece100054dff3ef3003ecfe742b90059b2a1ed0b001b86c610a3002eb91d9dad0012010696bf000bd949f741000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x6166976bc30055f9f5a2d100000000000000372d7f196f0037e2bd767d0007c4e044970018c4560fe500215708edcd002125c080e300206a71ba71000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xb33b9ad9bd00a92111232f00000000000000071ed1361100430a63858300829a621c6900730a00f01b006114f1c833005361b1a51d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x58bfd281fd00000000000000a03c08d9c300980757de390021d8f86b4b006317c51a810005d8516c49000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x85106b61530000000000000044832cb0ed00209ed552d7005134794ee50066e89bf80f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x28dfad9f05001a73a8599f00a55b5ed63d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xe2bb426f700026dc1d415000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x6ad2f82c9d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq0 : Square 15314 8325 61 hints0 := by
  decide +kernel

def hints1 : List ℕ :=
  [0,
   0,
   0,
   0,
   0x4e122237c10043639ea1dd0000000000000040903a46750000000000000013a1d7a38d003f2af3f31f0000000000000017269cdd210020a65f6eb30032c04c56f90018238c48cb002cefd23c63002a9228b8ed0025717b3d7f000e5589fc81000000000000000f670a57af001e79fae22b00000000000000000000000000047e83d44d001669316cdb00162f5a1ce5000ee437173700000000000000118396960f0000000000000011411a9067000000000000000000000000000000000000000000000000000000000000,
   0x2494c79a3700072ed56a3b00000000000000087cb1bfe3000000000000001343685f0b0010a5773fe900000000000000174aab78d7003ccee897b5000f0017ee3f003bd1ac72dd002225a53c85001339356eab0014f8999289001c02700377000000000000001aeeb25ed900243d19a07d0000000000000010ff7d0dc700212a93a64b001aa237f24d000fc4db9af30010fa5fc31100000000000000137cd1dd79000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0xa84843fc3000000000000005e5dfcbd2b0000000000000006e5194013003eb0dae9c100000000000000146b0accff003254bf34ad0002eb64cc2700007ed2f3950020dd494cfd002140eb72b30016ca6ffb61001995a3a69f000000000000001b2e082f31001034af5035000000000000002ff159c86f002c38be3d5300018ad68d8500133ca57dbb0005483e08a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x6569dbebf30000000000000035a625469b00169623b819000000000000005587a070a700397ac9342500152379e98f003317236acd002b50308ff500219ff2543b004c3ef6b8b90001ac39914700000000000000333245fc090010c9fc5e6d0000000000000027536fa2970032311059db00228828f73d0024929af203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x2a3d67f41900000000000000588b8ef9110029cf47280b000000000000004fc5b788350002979dc72f000000000000001b49d23527004df74b8c9f003d7e0fc3f10020e63269eb0023a821ea15000000000000002e88858fdb000975412c07000000000000000a6274080500031e5299d100270a15e877000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1f38e540a7000000000000000dc6538eaf002d6969e7350000000000000028c8103a8b005a360ac91100235217b5d30024fa908d19001759352da10014f5d315cf001c37e8f555003e8de80cab00000000000000049368a365000dd3d30639000000000000000ccf3e1cbb001fbe4d6aef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x75b8173f2100000000000000116c3bbed900063111e6230000000000000014fa0f241d001739c03b670005ffbaf195004c8523231f0003d7d8c6570022f38c26b90049d9f08f030039ad43cdfd00000000000000476f53c8730009cffa40ff0000000000000039591e986d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x59a660f5ad00356b9def7f000000000000003bcdcd2ac1005fd7674d9300270d2c8b990008d377b8ab003a5351a54300024ec1800d0037810115df0008d6ade4210000000000000012b7d64e0f001cdd1a880b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x41bba7e0bf006f056a1ee50000000000000016056bb4db0016ad1ffb01002941a3d1a3002a2550e689003434d1f291006983c90ddf004a11664b05004c95f966fb00000000000000321f242815000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7a14173333002aab01662100000000000000716bc6389f00805f55998d000f625a96c70051b950ef7500602eff2fdd0052772ac1d30021dff993c1002df595ae3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x268230033d0045a1ea62af000000000000005907b6dc91005dd7e05d0300811a051ae9005e84eebd9b004b88379db300573be7d19d0058de12270f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x2bfac7ab6f005bf2906afd003a2ef701170076014e646500812b1fc04d0051949d4a63000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x637af474bd0090dbc021470030819dfc3500624fc17dff00092747e437000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x94b076769300257c9db9a90089695fd09b0095d9edce71000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x996c6e6d7b00b3c31638e100b77cf61943000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xf4054fa8900358474796b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4cb6f04be3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq1 : Square 15314 8325 67 hints1 := by
  decide +kernel

def hints2 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq2 : Square 15314 8325 73 hints2 := by
  decide +kernel

def hints3 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq3 : Square 15314 8325 79 hints3 := by
  decide +kernel

def hints4 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0x2bfc2c4909000000000000005d1ecbbd8100307afed7db0000000000000006f33a1665001d2adeccbf003145d0539d002a9e42af37003760152d2f003380e002610017162b83bb00104ff53c450000000000000032e581b2ab00361dc3a417000000000000000000000000000420ee6b41002574ae8787000bb42a303900085566965300000000000000204e35828b000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x3d7ec50b990019842a08630000000000000063acce93dd00607f974aa7004f8cde0e55006b82c49c5f003cb6ad8d97004017c717790018b5f65143002c1fda54bd000000000000000e9325d6b3002bed49663f0000000000000000000000000015c6adcb59000436adb82f00371ebeb191002b66917a1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x937d71e63100627888766b0000000000000006be3d73d5002e0dca780f007e0341898d00717568750700206e4d397f00069966fb11006632352c4b001468dd7db5000000000000005ee570003b001d208f6be70000000000000000000000000008196a77f10010e70fdc570013132f7369000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x2a6491fa53002043a99681000000000000005f3da9ef3f0024779fec6d0000000000000049ea5c55550046a9eab3bd006e92115af300579b5d30210058acadbfdf000000000000003bb8c713f1005b84f737f5000000000000000000000000004e39db2f9300333a1fa545000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4113d41ed0070398b9b3f00000000000000911c38dd010032452bb0530026a1a722d90089e5b0416b0074eef63003007d1d01424d004b22f8e19f0022b60f6061000000000000005657b8f5cf004317a540cb000000000000000000000000000c9f3295ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x811b4923c9000000000000008e87750f7700945018de15007bdd74495f0032d7ce1f3d00705dcdefe5002692edb0cb0039276b6a690067a3c553170000000000000058540f40b900064745c5dd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0,
   0x1403cd34f1004bda0c282300755e90d049001b44850fbb00851ebabad3004468efb37d006159fcb0af00414d064c510000000000000001f87f19df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x407e6d42bd00c7da489547003d4d047a35008af0d25bff003096d7623700a266f5c0d90004e8684663007ba8e9679d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x88ed4d3ad30068cbb3fa6900bb50af9adb004b53424e3100544425ce79000a47e44cf7004154d9cc0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7c073bfd2d009fe8108f97009e21c98b2500e591e080cf004e0b097187003d6b569c89000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fadeae15700d2d8f162b500e9e1e22ebf000acca5e4dd007dc0790485000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x42f7534019003b631f051b004c810c8931002a07413a73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5ea2faefc300eafb379c29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq4 : Square 15314 8325 97 hints4 := by
  decide +kernel

def hints5 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x37c3e5f39f0038d9ca4885000000000000004ee456593b000d4026e421001633910b03002ba51124a900519ebec9b100291a8208bf0004e9ca38a5002fe6efb15b000000000000004cb978c7b500302d36cbc9000000000000003d559e266b000c60ef15df002ab8812a590031638cbde7000e2b48690d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x2234875e47009ea1e49a3d000000000000002aa8f6518300628bbe137900230ea5b00b006d6a9e12c1003421d25289003e50c24e6700146093955d001a989404a30000000000000008f9aa91ed0048a3bc4ce1000000000000003d405fef33003215f85e87002499d08cf10033abb1d14f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x48429ae1150052e90d357700000000000000716a5273c9003a7534f62b000000000000008752aeda03000515b43b5b0058a81e777500114e689ed7004ab2f115290000000000000044e2f90087002a4171d4630000000000000014337afad9000396e11fd5004802863493000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x897188dec9000000000000000d04caf1f700818d031d150022196b525f007e3a31bb3d003fbd0117e500814a27e54b0024bce37d69000d14c0349700000000000000561d6b7fb900352b9d7cdd00000000000000220f8704e7005734e684eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x55781ddb51009d7a586943006b8899ffa9000f8f6f51db005f6db88bf300643179455d00362050da4f007805766db10000000000000075af91757f00657b822f3b00000000000000669f31e4e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xa923ecf4850055f5a9151f00aaf4bf32bd00782f242e970079fb50f38f0079a500ec0100512c1cb59b006e7d9f0665000000000000005bbfa22a8b00773bf0fb77000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0xced03c3f87009fc5505ec50089857c4d6f006cc9cbb26d00994709649500761f73f19b000646d27dd900150f9d2027000000000000008506a62b29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a482c2b5b001ae897048100a36bd1a82300943be49809007932928011000a641abc5f005f328f1a85005338222f7b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x6158d4e95008e4d36524f006f6b85564d00c9aeba71470023bba93fbf00052c55d4d10078f3e2c78b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x596baf5fb100e6a9fd67b300758043f4b90075bcc2564100ae70bc3b2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xda24e8f4a3003e4d7145c900297885f43b009c4bd78953000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xe9cd42ba0d0071af6ec04700fcb485bbf5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xb9fe2ce98f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq5 : Square 15314 8325 103 hints5 := by
  decide +kernel

def hints6 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq6 : Square 15314 8325 109 hints6 := by
  decide +kernel

def hints7 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x757eede9cb007c71c1e2d100a28f11951300a3f150c0d90025293c1b610062c0ad640f006f5152f21500612e8ed7eb000000000000000b8fc65c25006a641d4df9000000000000005a35acc7fb0031ea81f72f004f94de2f890043cc3164b7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x74427eb4a100b82c623233000000000000009422f3ba4b003e039957e3008f177f0a6d006b3d9886ff00464512370100000000000000570780212f00775fb299ab000000000000002f01844331001c05bbfbcd0018bd46ba5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x2757e2d11f0005f6adcb0d001a44740b47006648570cf50094db1e995d00204675b053005a3af7eb410044ccc376bf000000000000001a9b206511006fc76fd5950000000000000036d5f7de8f00428b1b66f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xdcbf877ae900d69342eb8b0018fc3d8781008c5609926300279856dabb005a2b211e150014c54bc5b7007dc04988490000000000000086b5a16d67005faf61a4c300000000000000718dda71f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x29fff48fd00973061840700a968035675009d2a9930bf0042dad36cf700c46f59321900523c50b02300341255d5dd000000000000006904c7ab93006f1cb5c69f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x436d3c02f009a9e512d3d007c9219efd700711a51e8a500a9a3eec68d00ccfb1278230014524b9631009092572bcf0000000000000056e58aa301000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xb53d463c99008b1c398f6b000ac24b84e100a129a7cda90003ba591947000d7defd2fd00230ed1c703000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x823ba7e18500b80f6dcfef009dc85099a70052e3f16269006cfa084093000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x110dc19d47b012f2dc6721100c824c5b859008eb2b54b97000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x13a58f200a10126694fb9c300a35c4ba51b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xdafe512ef00f6ea284eed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x4a624a62f7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq7 : Square 15314 8325 127 hints7 := by
  decide +kernel

def hints8 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq8 : Square 15314 8325 139 hints8 := by
  decide +kernel

def hints9 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x222f6177f900dbbf10c7bb0000000000000091eb4608130003f16fc5eb00496b1f01e500883e372aa70007e7a567590000000000000090f97975570067492dbc73000000000000000caaf62809005ab5ac1445004b330379a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xabd07d3fc700d1537d138500aa6c138faf002ddf8fd52d000d35e9dd55000bfcc318db0084b7e77d99009e448a0c67000000000000008aaf4836e9002c91fcaccd0000000000000065d8b88fb70044bb79c27b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xd9bc3db90100c75f6b83530025f10537d9001a3388b06b005b92e99f03002a0a69ad4d008a2431189f00b7a3eca96100000000000000533ba814cf000701c653cb000000000000002e936d4191000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x892f3c5e6f0069792cc6ad0013ac64f66700bcdde471df00ae9621bcb1008eb094582b000fc53343d5000000000000002f2686c21b007314e04947000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x2341c3f9bf00c837c1fd5d007149d4d305009e2684002b00ecde46cb09001720945ef7000000000000008c41fcbf59000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5941da18330117d1f5063900467628f3c100333970f5af009da8351df500422fb66c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x3b59bdbd3d00dff7aafe170058fa49230f00807b1d1e8100a42c6bdf1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x79ade3be9013756ca2af1012a0e41f37f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xfc045cd8cb0055415b4663000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x152028e0465000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq9 : Square 15314 8325 151 hints9 := by
  decide +kernel

def hints10 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x4830d1c39500062b5ebf4f00000000000000a9af022c470084b752eabf001aefb34bd10057eae5488b002f33d273750000000000000071c9e5b87b0012ccc22727000000000000007792c8b96500782ee0a8b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc31cda2439000000000000001593046a810061c403da4900911e5d95a700a4cf2b441d0009233616630000000000000087c82c9cad007e920563a1000000000000008ab92ff9f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x499d437a750012862823dd002f8c43c6d30017a0fd43c10096d7804ebf000000000000004c3412d991001f7ddce915000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0xb45ee592d7008420a2b7cf003df26899c100ced776a4db00306f974625000000000000004eadb035cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x215f22b26b00932c38390300690b52ff4d00dd8101529f00e2bbab7361000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0xc1251fd085012be065066d002f07b69ac3002059f0ac91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1736d66cf7b00a28464f29300f91ac2b8bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xd5e2d965a1000d3ae7ff69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq10 : Square 15314 8325 157 hints10 := by
  decide +kernel

def hints11 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0xda110ede87000b62f0bdf5007e0ea7a13f006b43b4dd7700403baecb990002146fc2a30068da60025d00000000000000a7c4996e130049d9973f1f00000000000000559b9324cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xe40f7dc87900ac7a775d4b00b2c7d29ce300af3fa4b36d00a30703ddff0003672aef0100000000000000065b03b02f00500213fcab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x883f01b143012be193196900a69065287100e103ced3ff002e783d66650003099eeb9b00000000000000719c54f175000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x13bf575d1e7005c5d89acd5006312a6803d00a30273bb73010961d0f7a100d817669a5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x10e2346a8c90079c1adb43b00713782335300126ec667fd00afad96492f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xe4209372ad009aa3449203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x123798ad557000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq11 : Square 15314 8325 163 hints11 := by
  decide +kernel

def hints12 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0xd29a556ebf005877dc535d0077c207c80500d46ba72a2b0015c280bb0900170e52e97700000000000000dd30315b590074629c72fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x3e2a4f2ca5014682d9e44f003ada9275070044e8d4e40900af94886d73007cdee7418d0000000000000015cd21f9e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x10e5d6c538300bef58dfcdb00473bafc9f500a50479765700e1efd7d7a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0xc0a60537ed00dff01b98150062df9f631b0119e6943a59000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1eea9ca6eb00cceb8d12e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x155eba374f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq12 : Square 15314 8325 181 hints12 := by
  decide +kernel

def hints13 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x30b7620d9b0137819723b300e3c5b38f9d012adbbc7f0f00d1342e90f10000000000000079dd042e3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x147f864f45f01293231a59701176c8c8779003e2b46f943001e3b4cf4bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0x5556b9c51900298f0c195700cd25674f2d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x492d79dee70195803ddd29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1a6e124fea5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq13 : Square 15314 8325 193 hints13 := by
  decide +kernel

def hints14 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq14 : Square 15314 8325 199 hints14 := by
  decide +kernel

def hints15 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x11405c1ff6d012515193143007d9379fc91012d5cc7156f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0,
   0xbe7d6712301418024f92d004947edf73f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x5bc4b2dadd007023ebb6d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xf9b7629ae7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq15 : Square 15314 8325 211 hints15 := by
  decide +kernel

def hints16 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x246862a4470025d809edc900abfdaf33b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1d3e5f8db900c555a47037000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1c5b0762b3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq16 : Square 15314 8325 223 hints16 := by
  decide +kernel

def hints17 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq17 : Square 15314 8325 229 hints17 := by
  decide +kernel

def hints18 : List ℕ :=
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x1859462be9701829012d279000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq18 : Square 15314 8325 241 hints18 := by
  decide +kernel

def hints19 : List ℕ :=
  []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem sq19 : Square 15314 8325 271 hints19 := by
  decide +kernel

def more1 : List (List ℕ) := [[0, 1642076856431045952416789826926632681103781268863001930782236879164337310623074859817089244398253192361642765058048, 0, 0, 84700090800599524890318666347102239242755458122925373649788991125804524326918692012032], [0, 0, 0, 0, 86491997384514203747675664826465725114479946518128742245164515874055302596192297287680]]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem full1 : ∀ x ∈ choices, 5203125*x^7 < 10^21 →
    Square 9648314 5203125 x (more1.getD (choices.idxOf x) []) := by
  decide +kernel

def more2 : List (List ℕ) := []

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem full2 : ∀ x ∈ choices, 130078125*x^7 < 10^21 →
    Square 241210814 130078125 x (more2.getD (choices.idxOf x) []) := by
  decide +kernel

theorem first : ∀ x ∈ choices, 8325*x^7 < 10^21 →
    x=61 ∨ x=67 ∨ x=73 ∨ x=79 ∨ x=97 ∨ x=103 ∨ x=109 ∨ x=127 ∨ x=139 ∨ x=151 ∨ x=157 ∨ x=163 ∨ x=181 ∨ x=193 ∨ x=199 ∨ x=211 ∨ x=223 ∨ x=229 ∨ x=241 ∨ x=271 := by
  decide +kernel

theorem ready (A B x : ℕ) (hr : (A=15314 ∧ B=8325) ∨ (A=9648314 ∧ B=5203125) ∨
    (A=241210814 ∧ B=130078125)) (hx : x ∈ choices) (hb : B*x^7 < 10^21) :
    ∃ s, Square A B x s := by
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases first x hx hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,sq0⟩
    · exact ⟨_,sq1⟩
    · exact ⟨_,sq2⟩
    · exact ⟨_,sq3⟩
    · exact ⟨_,sq4⟩
    · exact ⟨_,sq5⟩
    · exact ⟨_,sq6⟩
    · exact ⟨_,sq7⟩
    · exact ⟨_,sq8⟩
    · exact ⟨_,sq9⟩
    · exact ⟨_,sq10⟩
    · exact ⟨_,sq11⟩
    · exact ⟨_,sq12⟩
    · exact ⟨_,sq13⟩
    · exact ⟨_,sq14⟩
    · exact ⟨_,sq15⟩
    · exact ⟨_,sq16⟩
    · exact ⟨_,sq17⟩
    · exact ⟨_,sq18⟩
    · exact ⟨_,sq19⟩
  · exact ⟨_,full1 x hx hb⟩
  · exact ⟨_,full2 x hx hb⟩

end OddBlock.Sieve37

namespace OddBlock.Sieve37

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

private lemma impossible (A B x y z w T U e : ℕ) (s : List ℕ)
    (test : Square A B x s) (hy : y ∈ choices) (hz : z ∈ choices) (hw : w ∈ choices)
    (hy' : y ≤ 362) (hz' : z ≤ 532) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (yb : B*x*y^6 < 10^21) (zb : B*x*y*z^5 < 10^21) (ee : e ∈ [1,11])
    (hp : 0 < B*x*y*z) (he : 8*A*(x+1)*(y+1)*(z+1)*U = B*x*y*z*T+e)
    (hb : B*x*y*z*T < 10^21) (hm : T%3 = 1) (hwT : w ∣ T) (hwU : w+1 ∣ 2*U) : False := by
  let b := B*x*y*z
  let C := 8*A*(x+1)*(y+1)*(z+1)
  let K := hint s y z
  have hco : Nat.gcd C b ∣ e := by
    have h₁ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left C b) U
    have h₂ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right C b) T
    change C*U = b*T+e at he
    rw [he] at h₁
    exact (Nat.dvd_add_iff_right h₂).mpr h₁
  obtain ⟨⟨D,hD⟩,ht⟩ := test y hy hxy hy' yb z hz hyz hz' zb e ee hco
  change 1+K*b = C*D at hD
  have hc : 0 < C := by
    by_contra! h
    rw [show C = 0 by omega,Nat.zero_mul] at hD
    omega
  have hmod := residue b C K D T U e hD he
  have hres := (Nat.mod_add_div T C).symm
  rw [hmod] at hres
  have hle : T ≤ 10^21/b := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hb.le)
  have ht' := ht (T/C) (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
  change let V := (K*e)%C+C*(T/C); V%3=1 → b*V < 10^21 → z < Nat.gcd V primeProd →
    ∀ w ∈ choices, z < w → w ∣ V → ¬w+1 ∣ 2*((b*V+e)/C) at ht'
  dsimp only at ht'
  rw [← hres] at ht'
  have hg : 0 < Nat.gcd T primeProd := by
    by_contra! h
    have hdiv := Nat.gcd_dvd_right T primeProd
    rw [show Nat.gcd T primeProd = 0 by omega, Nat.zero_dvd] at hdiv
    exact (show primeProd ≠ 0 by decide) hdiv
  have hwg := Nat.le_of_dvd hg (Nat.dvd_gcd hwT (inProduct w hw))
  have ht'' := ht' hm hb (lt_of_lt_of_le hzw hwg) w hw hzw hwT
  change C*U = b*T+e at he
  rw [← he, Nat.mul_div_cancel_left _ hc] at ht''
  exact ht'' hwU

private lemma choice (x : ℕ) (hp : x.Prime) (hl : 53 ≤ x) (hh : x ≤ 947)
    (hm : x%3=1) : x ∈ choices := by
  have hodd := hp.eq_two_or_odd
  have h := few ((x-55)/6) (List.mem_range.mpr (by omega))
  rw [show 55+6*((x-55)/6)=x by omega] at h
  apply h
  intro d hd hx
  have hbound := (show ∀ a ∈ small, 1 < a ∧ a < 53 by decide) d hd
  have := hp.eq_one_or_self_of_dvd d hx
  omega

private lemma modPrime (x V : ℕ) (hp : x.Prime) (hl : 53 ≤ x)
    (hd : x+1 ∣ V) (hV : ¬ 3 ∣ V) : x%3=1 := by
  have hn : ¬3 ∣ x := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₁ : ¬3 ∣ x+1 := fun h => hV (h.trans hd)
  omega

private lemma plusEven (x : ℕ) (hp : x.Prime) (hl : 53 ≤ x) : 2 ∣ x+1 := by
  have := hp.eq_two_or_odd
  omega

end OddBlock.Sieve37

namespace OddBlock

open Sieve37 in
set_option maxHeartbeats 2400000 in
theorem seven_sieve37 (A B E : ℕ)
    (hr : (A = 15314 ∧ B = 8325) ∨ (A = 9648314 ∧ B = 5203125) ∨
      (A = 241210814 ∧ B = 130078125))
    (hE : E = 2 ∨ E = 22)
    (x y z w u q r : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime) (hr' : r.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (h6 : u < q) (h7 : q < r)
    (hb : B*(x*y*z*w*u*q*r) < 10^21) :
    A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)*(r+1)) ≠ 2*(B*(x*y*z*w*u*q*r))+E := by
  intro he
  let Q := x*y*z*w*u*q*r
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)*(r+1)
  let T := w*u*q*r
  let W := (w+1)*(u+1)*(q+1)*(r+1)
  have hB : 8325 ≤ B := by rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have bpos : 0 < B := by omega
  have bthree : 3 ∣ B := by rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have bd := Nat.dvd_mul_right_of_dvd bthree Q
  change A*V = 2*(B*Q)+E at he
  have nv : ¬3 ∣ V := by
    intro h
    have := Nat.dvd_mul_left_of_dvd h A
    omega
  have xb : B*x^7 < 10^21 := by
    have hmin : B*x^7 ≤ B*Q := by
      simp only [Q,pow_succ,pow_zero,Nat.one_mul,← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl B) le_rfl) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    exact lt_of_le_of_lt hmin hb
  have hx' : x ≤ 275 := by
    by_contra! hx'
    exact (show ¬8325*276^7 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB (Nat.pow_le_pow_left hx' 7)) xb)
  have yb : B*x*y^6 < 10^21 := by
    have hmin : B*x*y^6 ≤ B*Q := by
      simp only [Q,pow_succ,pow_zero,Nat.one_mul,← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B (le_refl x)) le_rfl) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    exact lt_of_le_of_lt hmin hb
  have hy' : y ≤ 362 := by
    by_contra! hy'
    exact (show ¬8325*53*363^6 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (Nat.pow_le_pow_left hy' 6)) yb)
  have zb : B*x*y*z^5 < 10^21 := by
    have hmin : B*x*y*z^5 ≤ B*Q := by
      simp only [Q,pow_succ,pow_zero,Nat.one_mul,← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B (le_refl x)) (le_refl y)) le_rfl) (by omega)) (by omega)) (by omega)) (by omega))
    exact lt_of_le_of_lt hmin hb
  have hz' : z ≤ 532 := by
    by_contra! hz'
    exact (show ¬8325*53*53*533^5 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (Nat.pow_le_pow_left hz' 5)) zb)
  have wb : B*x*y*z*w^4 < 10^21 := by
    have hmin : B*x*y*z*w^4 ≤ B*Q := by
      simp only [Q,pow_succ,pow_zero,Nat.one_mul,← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B (le_refl x)) (le_refl y)) (le_refl z)) le_rfl) (by omega)) (by omega)) (by omega))
    exact lt_of_le_of_lt hmin hb
  have hw' : w ≤ 947 := by
    by_contra! hw'
    exact (show ¬8325*53*53*53*948^4 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)) (Nat.pow_le_pow_left hw' 4)) wb)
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
  have hm : T%3 = 1 := by
    unfold T
    rw [Nat.mul_mod, Nat.mul_mod (w*u), Nat.mul_mod w, mw,mu,mq,mr]
  have ht : 8 ∣ (u+1)*(q+1)*(r+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (plusEven u hu (by omega))
      (plusEven q hq (by omega))) (plusEven r hr' (by omega))
  have hw'': 16 ∣ W := by
    have h := Nat.mul_dvd_mul (plusEven w hw (by omega)) ht
    convert h using 1
    unfold W
    ac_rfl
  have hww : 8*(w+1) ∣ W := by
    have h := Nat.mul_dvd_mul ht (dvd_refl (w+1))
    convert h using 1
    unfold W
    ac_rfl
  obtain ⟨U,hU⟩ := hw''
  have hwU : w+1 ∣ 2*U := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8)
    rw [← Nat.mul_assoc, show 8*2=16 by decide, ← hU]
    exact hww
  have hq' : B*x*y*z*T = B*Q := by unfold T Q; ac_rfl
  have hV : V = (x+1)*(y+1)*(z+1)*W := by unfold V W; ac_rfl
  obtain ⟨e,ee,rfl⟩ : ∃ e ∈ [1,11], E = 2*e := by
    rcases hE with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
  have hel : 8*A*(x+1)*(y+1)*(z+1)*U = B*x*y*z*T+e := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hV,hU] at he
    rw [hq', Nat.mul_add 2 (B*Q) e, ← he]
    rw [show 16 = 2*8 by decide]
    ac_rfl
  obtain ⟨s,test⟩ := ready A B x hr (choice x hx h1 (by omega) mx) xb
  exact impossible A B x y z w T U e s test
    (choice y hy (by omega) (by omega) my) (choice z hz (by omega) (by omega) mz)
    (choice w hw (by omega) hw' mw) hy' hz' h2 h3 h4 yb zb ee
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos bpos hx.pos) hy.pos) hz.pos) hel
    (by rw [hq']; exact hb) hm ⟨u*q*r, by unfold T; ac_rfl⟩ hwU

end OddBlock

namespace OddBlock


set_option maxHeartbeats 1200000 in
lemma plain (n v f d : ℕ) (hd : d.Prime) (hd0 : 53 ≤ d)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hdx : d < x) (hb : n < 10^21) (hn : Residues n) (hwf : weight v f < 24000)
    (he : n = base v f*d*x*y*z*w*u*q) : GoodSigma n := by
  have cpd : Nat.Coprime (base v f*x*y*z*w*u*q) d := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨base_cop v f d hd (by omega),
      (Nat.coprime_primes hx hd).mpr (by omega)⟩,
      (Nat.coprime_primes hy hd).mpr (by omega)⟩,
      (Nat.coprime_primes hz hd).mpr (by omega)⟩,
      (Nat.coprime_primes hw hd).mpr (by omega)⟩,
      (Nat.coprime_primes hu hd).mpr (by omega)⟩,
      (Nat.coprime_primes hq hd).mpr (by omega)⟩
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)*(d+1)
  have hs : ds n = coeff v f*V := by
    rw [show n = base v f*x*y*z*w*u*q*d by rw [he]; ac_rfl, ds_append hd cpd,
      ds_six _ (base_cop v f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_base]
    unfold V
    ac_rfl
  obtain ⟨hr,hm⟩ := resFive x y z w u hx hy hz hw hu h1 h2 h3 h4 h5
  refine good_odd n v f V hn hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) hwf
    ((hr.mul (resPrime hq (by omega))).mul (resPrime hd hd0)) ?_
  intro row _
  have eq : n = base v f*(d*x*y*z*w*u*q) := by rw [he]; ac_rfl
  rw [eq] at hb ⊢
  have test := seven_sieve37 _ _ 22 row (Or.inr rfl)
    d x y z w u q hd hx hy hz hw hu hq hd0 hdx h2 h3 h4 h5 h6 hb
  rw [show V = (d+1)*(x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1) by unfold V; ac_rfl]
  exact test

set_option maxHeartbeats 1500000 in
lemma two_repeat (n v f p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp0 : 53 ≤ p) (hq0 : 53 ≤ q) (hpq : p ≠ q)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p) (hne' : x ≠ q ∧ y ≠ q ∧ z ≠ q ∧ w ≠ q ∧ u ≠ q)
    (hn : Residues n) (hwf : weight v f < 24000)
    (hb : n < 10^21) (hw2 : weight v f*(p*q) < 24000)
    (he : n = base v f*x*y*z*w*u*p^2*q^2) : GoodSigma n := by
  have cpp : Nat.Coprime (base v f*x*y*z*w*u) (p^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨base_cop v f p hp (by omega),
      (Nat.coprime_primes hx hp).mpr (by omega)⟩,
      (Nat.coprime_primes hy hp).mpr (by omega)⟩,
      (Nat.coprime_primes hz hp).mpr (by omega)⟩,
      (Nat.coprime_primes hw hp).mpr (by omega)⟩,
      (Nat.coprime_primes hu hp).mpr (by omega)⟩
  have cpq : Nat.Coprime (base v f*x*y*z*w*u*p^2) (q^2) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨base_cop v f q hq (by omega),
      (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩,
      (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩,
      (Nat.coprime_primes hu hq).mpr (by omega)⟩,
      (Nat.coprime_primes hp hq).mpr (by omega) |>.pow_left 2⟩
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(p*p+p+1)*(q*q+q+1)
  have hs : ds n = coeff v f*V := by
    rw [he, ds_mul cpq, ds_mul cpp, ds_five _ (base_cop v f) x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, ds_base,
      sqSum hp, sqSum hq]
    unfold V
    ac_rfl
  obtain ⟨hr,hm⟩ := resFive x y z w u hx hy hz hw hu h1 h2 h3 h4 h5
  refine good_odd n v f V hn hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) hwf
    ((hr.mul (resSquare p)).mul (resSquare q)) ?_
  intro _ low
  have small : weight v f ≤ 8 := by
    have := Nat.mul_le_mul_left (weight v f) (Nat.mul_le_mul hp0 hq0)
    omega
  have max : p*q < 24000 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (show 0 < weight v f by unfold weight; positivity)) hw2
  obtain ⟨c,b⟩ := low small
  let Q := x*y*z*w*u
  have eq : n = 8325*p^2*q^2*Q := by rw [he,b]; unfold Q; ac_rfl
  rw [eq] at hb
  have even {a : ℕ} (ha : a.Prime) (hl : 53 ≤ a) : 2 ∣ a+1 := evenSucc ha hl
  have hv : 32 ∣ (x+1)*(y+1)*(z+1)*(w+1)*(u+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (even hx h1) (even hy (by omega))) (even hz (by omega))) (even hw (by omega))) (even hu (by omega))
  obtain ⟨U,hU⟩ := hv
  intro hg
  apply TwoSquares.impossible p q Q U hp hq hp0 hq0 hpq max hb
  unfold V at hg
  rw [c,hU,eq] at hg
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  calc
    _ = 15314*(32*U*(p*p+p+1)*(q*q+q+1)) := by ring
    _ = _ := by rw [hg]; ring

set_option maxHeartbeats 1800000 in
theorem one_repeat (n v f p : ℕ) (hp : p.Prime) (hp0 : 53 ≤ p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p ∧ q ≠ p) (hn : Residues n) (hb : n < 10^21)
    (hc : (n = base v f*x*y*z*w*u*q*p^2 ∧ weight v f*p < 24000) ∨
      (n = base v f*x*y*z*w*u*q*p^3 ∧ weight v f*(p*p) < 24000)) :
    GoodSigma n := by
  have cpp : Nat.Coprime (base v f*x*y*z*w*u*q) p := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨base_cop v f p hp (by omega),
      (Nat.coprime_primes hx hp).mpr (by omega)⟩,
      (Nat.coprime_primes hy hp).mpr (by omega)⟩,
      (Nat.coprime_primes hz hp).mpr (by omega)⟩,
      (Nat.coprime_primes hw hp).mpr (by omega)⟩,
      (Nat.coprime_primes hu hp).mpr (by omega)⟩,
      (Nat.coprime_primes hq hp).mpr (by omega)⟩
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let Q := x*y*z*w*u*q
  obtain ⟨hr,four⟩ := resFive x y z w u hx hy hz hw hu h1 h2 h3 h4 h5
  have hv : 4 ∣ V := dvd_mul_of_dvd_left four _
  have hv1 : Res V 1 := hr.mul (resPrime hq (by omega))
  rcases hc with ⟨he,ht⟩|⟨he,ht⟩
  · have hsmall : weight v f ≤ 452 := by
      have := Nat.mul_le_mul_left (weight v f) hp0
      omega
    have hs : ds n = coeff v f*((p*p+p+1)*V) := by
      rw [he, ds_mul (cpp.pow_right 2), ds_six _ (base_cop v f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_base, sqSum hp]
      unfold V
      ac_rfl
    refine good_of_pattern _ _ _ _ hn hs (dvd_mul_of_dvd_right hv _) (by omega) ((resSquare p).mul hv1) ?_
    intro _ low _
    have eq : n = base v f*p^2*Q := by rw [he]; unfold Q; ac_rfl
    rw [eq] at hb ⊢
    rw [← Nat.mul_assoc (coeff v f)]
    exact six_after37 _ _ p hp hp0
      (by rcases low hsmall with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp)
      x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hb
  · have hsmall : weight v f ≤ 8 := by
      have := Nat.mul_le_mul_left (weight v f) (Nat.mul_le_mul hp0 hp0)
      omega
    have hs : ds n = coeff v f*((p^3+p^2+p+1)*V) := by
      rw [he, ds_mul (cpp.pow_right 3), ds_six _ (base_cop v f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_base, cubeSum hp]
      unfold V
      ac_rfl
    refine good_of_pattern _ _ _ _ hn hs (dvd_mul_of_dvd_right hv _) (by omega) ((resCube p).mul hv1) ?_
    intro _ _ low
    have eq : n = base v f*p^3*Q := by rw [he]; unfold Q; ac_rfl
    rw [eq] at hb ⊢
    rw [← Nat.mul_assoc (coeff v f)]
    exact six_after37 _ _ p hp hp0 (by obtain ⟨a,b⟩ := low hsmall; rw [a,b]; simp)
      x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hb

end OddBlock

namespace OddBlock


set_option maxHeartbeats 2100000 in
lemma select_second (n v f p t : ℕ) (hp : p.Prime) (hp0 : 53 ≤ p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p ∧ q ≠ p)
    (hn : Residues n) (hb : n < 10^21)
    (he : n = base v f*x*y*z*w*u*q*p^2*t)
    (hwf : weight v f*(p*t) < 24000)
    (ht : t = 1 ∨ t.Prime ∧ (t = p ∨ t = x ∨ t = y ∨ t = z ∨ t = w ∨ t = u ∨ t = q)) : GoodSigma n := by
  have one := one_repeat n v f p hp hp0 x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hne hn hb
  rcases ht with rfl|⟨ht,hts⟩
  · rw [mul_one] at he hwf
    exact one (Or.inl ⟨he,hwf⟩)
  rcases hts with rfl|supp
  · exact one (Or.inr ⟨by rw [he,pow_succ t 2]; ac_rfl,hwf⟩)
  have t0 : 53 ≤ t := by omega
  have pt : p ≠ t := by omega
  have low : weight v f < 24000 := by
    have := Nat.le_mul_of_pos_right (weight v f) (Nat.mul_pos hp.pos ht.pos)
    omega
  rcases supp with e|e|e|e|e|e <;> subst t
  · exact two_repeat n v f p x hp hx hp0 (by omega) (by omega)
      y z w u q hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low hb hwf (by rw [he, pow_two x]; ac_rfl)
  · exact two_repeat n v f p y hp hy hp0 (by omega) (by omega)
      x z w u q hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low hb hwf (by rw [he, pow_two y]; ac_rfl)
  · exact two_repeat n v f p z hp hz hp0 (by omega) (by omega)
      x y w u q hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low hb hwf (by rw [he, pow_two z]; ac_rfl)
  · exact two_repeat n v f p w hp hw hp0 (by omega) (by omega)
      x y z u q hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low hb hwf (by rw [he, pow_two w]; ac_rfl)
  · exact two_repeat n v f p u hp hu hp0 (by omega) (by omega)
      x y z w q hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low hb hwf (by rw [he, pow_two u]; ac_rfl)
  · exact two_repeat n v f p q hp hq hp0 (by omega) (by omega)
      x y z w u hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low hb hwf (by rw [he, pow_two q]; ac_rfl)

set_option maxHeartbeats 2800000 in
lemma select_first (n v f p t : ℕ) (hp : p.Prime)
    (d x y z w u q : ℕ) (hd : d.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h0 : 53 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (supp : p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q)
    (ht : t = 1 ∨ t.Prime ∧ (t = d ∨ t = x ∨ t = y ∨ t = z ∨ t = w ∨ t = u ∨ t = q))
    (hn : Residues n) (hb : n < 10^21)
    (he : n = base v f*d*x*y*z*w*u*q*(p*t))
    (hwf : weight v f*(p*t) < 24000) : GoodSigma n := by
  rcases supp with e|e|e|e|e|e|e <;> subst p
  · exact select_second n v f d t hd (by omega)
      x y z w u q hx hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)
  · exact select_second n v f x t hx (by omega)
      d y z w u q hd hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)
  · exact select_second n v f y t hy (by omega)
      d x z w u q hd hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)
  · exact select_second n v f z t hz (by omega)
      d x y w u q hd hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)
  · exact select_second n v f w t hw (by omega)
      d x y z u q hd hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)
  · exact select_second n v f u t hu (by omega)
      d x y z w q hd hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)
  · exact select_second n v f q t hq (by omega)
      d x y z w u hd hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hn hb (by rw [he, pow_two]; ac_rfl) hwf (by
        rcases ht with h|⟨ht,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ht,by omega⟩)

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1800000 in
theorem discharge : BlockStatement := by
  intro m d x y z w u q R v f hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6 he hm hc hp hR hs hweird hdef
  let n := 225*(5^v*m)
  have hn : 0 < n := by unfold n; positivity
  have heq : n = 225*37*d*x*y*z*w*u*q*(weight v f*R) := by
    unfold n weight
    rw [he]
    ac_rfl
  have hpos : 0 < R := by
    by_contra! h
    rw [heq,show R = 0 by omega,mul_zero,mul_zero] at hn
    omega
  have hwpos : 0 < weight v f := by unfold weight; positivity
  have hL : 1 ≤ weight v f*R := Nat.mul_pos hwpos hpos
  have hb : 37*d*x*y*z ∣ m := by
    refine ⟨w*u*q*(37^f*R), ?_⟩
    rw [he]; ac_rfl
  obtain ⟨hden,hl⟩ := sevenBounds n m (weight v f*R) d x y z w u q hd hx hy hz hw hu hq
    h0 h1 h2 h3 h4 h5 h6 heq hs hL hb hp
  have hbase : 37 ∣ m := dvd_trans ⟨d*x*y*z,by ac_rfl⟩ hb
  refine no_weird m v hm hc hbase hden ?_ hweird hdef
  have h11 : ¬11 ∣ n := by
    have hpr : Nat.Prime 11 := by decide
    have cn (p : ℕ) (h : p.Prime) (h0 : 53 ≤ p) : Nat.Coprime 11 p :=
      (Nat.coprime_primes hpr h).mpr (by omega)
    have hr : Nat.Coprime 11 R := hpr.coprime_iff_not_dvd.mpr fun hdv => by
      have := hR 11 hpr hdv
      omega
    have cw : Nat.Coprime 11 (weight v f) := by
      unfold weight
      exact Nat.coprime_mul_iff_right.mpr ⟨(by decide : Nat.Coprime 11 5).pow_right v,
        (by decide : Nat.Coprime 11 37).pow_right f⟩
    apply hpr.coprime_iff_not_dvd.mp
    rw [heq]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩,cn d hd h0⟩,cn x hx (by omega)⟩,
      cn y hy (by omega)⟩,cn z hz (by omega)⟩,cn w hw (by omega)⟩,cn u hu (by omega)⟩,
        cn q hq (by omega)⟩,cw,hr⟩
  have hres : Residues n := ⟨dvd_mul_of_dvd_left (by decide : 3 ∣ 225) _,
    dvd_mul_of_dvd_left (by decide : 5 ∣ 225) _,h11⟩
  have form : n = base v f*d*x*y*z*w*u*q*R := by
    rw [heq,show 225*37 = 8325 by decide]
    unfold base
    ac_rfl
  by_cases hunit : R = 1
  · rw [hunit,mul_one] at form hl
    exact plain n v f d hd h0 x y z w u q hx hy hz hw hu hq (by omega) h2 h3 h4 h5 h6
      h1 hs hres hl form
  have prime := Nat.minFac_prime hunit
  have supp := hR R.minFac prime (Nat.minFac_dvd R)
  let p := R.minFac
  have hp0 : 53 ≤ p := by unfold p; omega
  obtain ⟨t,het⟩ : p ∣ R := Nat.minFac_dvd R
  have ht : t = 1 ∨ t.Prime ∧ (t=d ∨ t=x ∨ t=y ∨ t=z ∨ t=w ∨ t=u ∨ t=q) := by
    by_cases ht : t = 1
    · exact Or.inl ht
    have htR : t ∣ R := ⟨p,het.trans (Nat.mul_comm _ _)⟩
    have hlR : R < 24000 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hwpos) hl
    rw [het] at hlR hpos
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left hpos
    have hlt : t ≤ 452 := by have := Nat.mul_le_mul_right t hp0; omega
    have htp : t.Prime := by
      by_contra hnp
      have tt := hR t.minFac (Nat.minFac_prime ht) ((Nat.minFac_dvd _).trans htR)
      have hm : 53 ≤ t.minFac := by omega
      have th := Nat.minFac_sq_le_self ht0 hnp
      rw [pow_two] at th
      have := Nat.mul_le_mul hm hm
      omega
    exact Or.inr ⟨htp,hR t htp htR⟩
  rw [het] at form hl
  exact select_first n v f p t prime d x y z w u q hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6
    supp ht hres hs form hl

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := OddBlock.wrap OddBlock.discharge
