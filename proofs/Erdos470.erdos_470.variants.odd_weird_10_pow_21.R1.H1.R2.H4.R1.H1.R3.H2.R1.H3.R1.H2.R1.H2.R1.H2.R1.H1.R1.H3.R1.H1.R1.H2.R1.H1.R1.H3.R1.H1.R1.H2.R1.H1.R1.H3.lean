import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The common 37,47 case with six further primes at least 53.
The product bound rules out a fourth power of 47. For a single
or triple occurrence the divisor sum is a multiple of 12.
For a double occurrence, 1+47+47² is a multiple of 37.
The only positive excess below 68 divisible by 37 is 37 itself,
which is an available proper divisor. The divisor interval covers
all larger excesses. Each requested prefix is put into this form.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 47 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 47 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_base : Dense (37*47) := by
  intro x hx hm
  exact ⟨47, by decide, by decide, hx, by omega⟩

theorem dense_mul (M p : ℕ) (hM : 47 ≤ M) (hp : 0 < p) (hle : p ≤ M)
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

theorem dense_of (m A : ℕ) (ha : 47 ≤ A) (had : Dense A) (hb : A ∣ m)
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
  (4 ∣ s ∧ s ≠ 2*n+2 ∧ s ≠ 2*n+22) ∨ (37 ∣ s ∧ 37 ∣ n)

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
    ∃ E : ℕ, 0 < E ∧ E ≤ 150*m ∧ ((E%4 = 2 ∧ (E ≠ 2 ∧ E ≠ 22)) ∨ 37 ∣ E) ∧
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
lemma seedBase {m : ℕ} (h37 : 37 ∣ m) (h47 : 47 ∣ m) :
    Fills (pool m 47) (110+178*47) := by
  have h0 := seed
  have h1 := h0.addOne (d := 37) (by decide) (by decide)
  have h2 := h1.addOne (d := 47) (by decide) (by decide)
  have h3 := h2.addOne (d := 111) (by decide) (by decide)
  have h4 := h3.addOne (d := 185) (by decide) (by decide)
  have h5 := h4.addOne (d := 333) (by decide) (by decide)
  have h6 := h5.addOne (d := 555) (by decide) (by decide)
  have h7 := h6.addOne (d := 925) (by decide) (by decide)
  have h8 := h7.addOne (d := 1665) (by decide) (by decide)
  have h9 := h8.addOne (d := 2775) (by decide) (by decide)
  have h10 := h9.addOne (d := 141) (by decide) (by decide)
  have h11 := h10.addOne (d := 235) (by decide) (by decide)
  have h12 := h11.addOne (d := 423) (by decide) (by decide)
  have h13 := h12.addOne (d := 705) (by decide) (by decide)
  have h14 := h13.addOne (d := 1175) (by decide) (by decide)
  refine h14.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨47,h47,by decide,25,by decide,by decide⟩
  · exact ⟨47,h47,by decide,15,by decide,by decide⟩
  · exact ⟨47,h47,by decide,9,by decide,by decide⟩
  · exact ⟨47,h47,by decide,5,by decide,by decide⟩
  · exact ⟨47,h47,by decide,3,by decide,by decide⟩
  · exact ⟨37,h37,by decide,75,by decide,by decide⟩
  · exact ⟨37,h37,by decide,45,by decide,by decide⟩
  · exact ⟨37,h37,by decide,25,by decide,by decide⟩
  · exact ⟨37,h37,by decide,15,by decide,by decide⟩
  · exact ⟨37,h37,by decide,9,by decide,by decide⟩
  · exact ⟨37,h37,by decide,5,by decide,by decide⟩
  · exact ⟨37,h37,by decide,3,by decide,by decide⟩
  · exact ⟨47,h47,by decide,1,by decide,by decide⟩
  · exact ⟨37,h37,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 47) hd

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

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h37 : 37 ∣ m) (h47 : 47 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 47 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 47
    · subst d
      exact seedBase h37 h47
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 37*47 ∣ m)
    (dense : Dense m)
    (hsig : GoodSigma (225*(5^j*m)))
    (hw : (225*(5^j*m)).Weird)
    (hdef : ∀ d ∈ (225*(5^j*m)).properDivisors, d.Deficient) : False := by
  have hc' : Nat.Coprime 9 (25*(5^j*m)) := Nat.coprime_mul_iff_right.mpr
    ⟨by decide, Nat.coprime_mul_iff_right.mpr
      ⟨(by decide : Nat.Coprime 9 5).pow_right _, hc.of_dvd_left (by decide)⟩⟩
  obtain ⟨E, hE, he, hres, hexc⟩ := sigma_control _ (by positivity) hc' hdef hsig hw
  have ml := Nat.le_of_dvd hm hb
  have hsmall : E < 68 → E%4 = 2 ∧ (E ≠ 2 ∧ E ≠ 22) := by
    intro hs
    rcases hres with h|h
    · exact h
    have h37 : 37 ∣ 225*(5^j*m) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_trans (by decide) hb) _) _
    have hsize : 37 < 225*(5^j*m) := by
      have : 0 < 5^j*m := by positivity
      omega
    exfalso
    apply hexc
    refine ⟨{37}, Finset.singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨h37,hsize⟩), ?_⟩
    rw [Finset.sum_singleton]
    omega
  have h : Reaches (allowed (5^j*m)) E := by
    by_cases small : E < 68
    · exact ((low small (hsmall small).2 (hsmall small).1).enlarge
        ((seedToPool hm).trans (usable hm))).enlarge (allowed_mul (5^j) (show 0 < 5^j by positivity))
    have cover := coverage m hm hc (dvd_trans (by decide) hb) (dvd_trans (by decide) hb)
      dense m (dvd_refl _) (by omega)
    exact liftPow m (by omega) (cover.enlarge (usable hm) (by omega)) j E (by omega) he
  obtain ⟨S, hs, es⟩ := h
  exact hexc ⟨S, fun {d} hd => Nat.mem_properDivisors.mpr (hs d hd), es⟩

end OddBlock

namespace OddBlock

private theorem boundsSix (n L : ℕ) (x y z w u q : ℕ) (_hx : x.Prime) (_hy : y.Prime) (_hz : z.Prime) (_hw : w.Prime) (_hu : u.Prime) (_hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*47*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L) :
    x ≤ 37*47 ∧ y ≤ 37*47*x ∧ z ≤ 37*47*x*y ∧ q ≤ 37*47*x*y*z := by
  have h0b : x ≤ 1739 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*47*1739*1739*1739*1739*1739*1739*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1739 ≤ x)) (by omega : 1739 ≤ y)) (by omega : 1739 ≤ z)) (by omega : 1739 ≤ w)) (by omega : 1739 ≤ u)) (by omega : 1739 ≤ q)) hL
  have h1b : y ≤ 92167 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*47*53*92167*92167*92167*92167*92167*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ x)) (by omega : 92167 ≤ y)) (by omega : 92167 ≤ z)) (by omega : 92167 ≤ w)) (by omega : 92167 ≤ u)) (by omega : 92167 ≤ q)) hL
  have h2b : z ≤ 4884851 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*47*53*53*4884851*4884851*4884851*4884851*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ x)) (by omega : 53 ≤ y)) (by omega : 4884851 ≤ z)) (by omega : 4884851 ≤ w)) (by omega : 4884851 ≤ u)) (by omega : 4884851 ≤ q)) hL
  have h3b : q ≤ 258897103 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*47*53*53*53*53*53*258897103*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ x)) (by omega : 53 ≤ y)) (by omega : 53 ≤ z)) (by omega : 53 ≤ w)) (by omega : 53 ≤ u)) (by omega : 258897103 ≤ q)) hL
  have hby := Nat.mul_le_mul_left (37*47) h1
  have hbz := Nat.mul_le_mul hby (by omega : 53 ≤ y)
  have hbq := Nat.mul_le_mul hbz (by omega : 53 ≤ z)
  exact ⟨h0b, h1b.trans hby, h2b.trans hbz, h3b.trans hbq⟩

theorem blockDense (n m L : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*47*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 37*47*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) : Dense m := by
  obtain ⟨ax,ay,az,aq⟩ := boundsSix n L x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hb hL
  have hdx := dense_mul _ x (by decide) hx.pos ax dense_base
  have hdy := dense_mul _ y (by omega) hy.pos ay hdx
  have hdz := dense_mul _ z (by omega) hz.pos az hdy
  exact dense_of m _ (by omega : 47 ≤ 37*47*x*y*z) hdz hm (fun p pr d => (hp p pr d).trans aq)

end OddBlock

-- Original target for isolated testing.


namespace OddBlock

def Six : Prop :=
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
  closes [(3, 2, true), (5, 2, false), (37, 1, false), (47, 1, false)] 53 6 (10 ^ 21)



-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q L v : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  53 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 37*47*x*y*z*w*u*q*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p = 37 ∨ p = 47 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem proveSix (h : BlockStatement) : Six := by
  unfold Six
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨a,a'⟩,xs₁,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨b,b'⟩,xs₂,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨c,c'⟩,xs₃,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain ⟨⟨d,d'⟩,xs₄,hd,h₄,rfl⟩ := List.forall₂_cons_left_iff.mp h₃
  obtain rfl := List.forall₂_nil_left_iff.mp h₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 2 = a' := ha.2.2.2 rfl
  obtain rfl : 5 = b := hb.2.1
  have hb' : 2 ≤ b' := hb.2.2.1
  obtain rfl : 37 = c := hc.2.1
  obtain rfl : 47 = d := hd.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 37^c' * (47^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let L := 37^(c'-1) * 47^(d'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 37*47*x*y*z*w*u*q*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 37 c' hc.2.2.1, splitpow 47 d' hd.2.2.1,
      splitpow x i hi, splitpow y j hj, splitpow z k hk, splitpow w l hl, splitpow u t ht, splitpow q r hr]
    ac_rfl
  have hpos : 0 < m := by
    have := hxp.pos
    have := hyp.pos
    have := hzp.pos
    have := hwp.pos
    have := hup.pos
    have := hqp.pos
    unfold m
    positivity
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 37 ∨ p = 47 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47)).mp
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
  exact h m x y z w u q L (b'-2) hxp hyp hzp hwp hup hqp hx (by omega) (by omega) (by omega) (by omega) (by omega)
    hfac hpos hcop hsupport


def Tail (ys : List (ℕ × ℕ)) (lo : ℕ) : Prop :=
  ys.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) lo

theorem Tail.lower {ys : List (ℕ × ℕ)} {s t : ℕ} (h : Tail ys t) (hle : s ≤ t) :
    Tail ys s := by
  cases ys with
  | nil => trivial
  | cons x xs => exact ⟨hle.trans h.1, h.2⟩

set_option maxHeartbeats 2000000 in
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  have all := proveSix h
  unfold Six at all
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3
  dsimp only at all ⊢
  refine ⟨?_ , ?_ , ?_ ⟩
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨⟨a,a'⟩,xs,ha,rest0,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨⟨b,b'⟩,xs,hb,rest1,rfl⟩ := List.forall₂_cons_left_iff.mp rest0
    obtain ⟨⟨c,c'⟩,xs,hc,rest2,rfl⟩ := List.forall₂_cons_left_iff.mp rest1
    obtain ⟨⟨d,d'⟩,xs,hd,rest3,rfl⟩ := List.forall₂_cons_left_iff.mp rest2
    obtain ⟨⟨i,i'⟩,xs,hi,rest4,rfl⟩ := List.forall₂_cons_left_iff.mp rest3
    obtain rfl := List.forall₂_nil_left_iff.mp rest4
    obtain rfl : 53 = i := hi.2.1
    refine all [(a,a'), (b,b'), (c,c'), (d,d')] ((53,i') :: ys) ⟨?_, ?_, ?_⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hd .nil)))
    · have rest : Tail ys 55 := hys
      refine ⟨(by decide : 53 ≤ 53), (by decide : 2 < 53), hi.1, ⟨26,rfl⟩, hi.2.2.1, ?_⟩
      exact Tail.lower (s := 55) rest (by decide)
    · simpa using hlen
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨⟨a,a'⟩,xs,ha,rest0,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨⟨b,b'⟩,xs,hb,rest1,rfl⟩ := List.forall₂_cons_left_iff.mp rest0
    obtain ⟨⟨c,c'⟩,xs,hc,rest2,rfl⟩ := List.forall₂_cons_left_iff.mp rest1
    obtain ⟨⟨d,d'⟩,xs,hd,rest3,rfl⟩ := List.forall₂_cons_left_iff.mp rest2
    obtain rfl := List.forall₂_nil_left_iff.mp rest3
    refine all [(a,a'), (b,b'), (c,c'), (d,d')] (ys) ⟨?_, ?_, ?_⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hd .nil)))
    · have rest : Tail ys 63 := hys
      exact Tail.lower (s := 53) rest (by decide)
    · simpa using hlen
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨⟨a,a'⟩,xs,ha,rest0,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨⟨b,b'⟩,xs,hb,rest1,rfl⟩ := List.forall₂_cons_left_iff.mp rest0
    obtain ⟨⟨c,c'⟩,xs,hc,rest2,rfl⟩ := List.forall₂_cons_left_iff.mp rest1
    obtain ⟨⟨d,d'⟩,xs,hd,rest3,rfl⟩ := List.forall₂_cons_left_iff.mp rest2
    obtain ⟨⟨i,i'⟩,xs,hi,rest4,rfl⟩ := List.forall₂_cons_left_iff.mp rest3
    obtain ⟨⟨j,j'⟩,xs,hj,rest5,rfl⟩ := List.forall₂_cons_left_iff.mp rest4
    obtain rfl := List.forall₂_nil_left_iff.mp rest5
    obtain rfl : 61 = i := hi.2.1
    obtain rfl : 67 = j := hj.2.1
    refine all [(a,a'), (b,b'), (c,c'), (d,d')] ((61,i') :: (67,j') :: ys) ⟨?_, ?_, ?_⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hd .nil)))
    · have rest : Tail ys 69 := hys
      refine ⟨(by decide : 53 ≤ 61), (by decide : 2 < 61), hi.1, ⟨30,rfl⟩, hi.2.2.1, ?_⟩
      refine ⟨(by decide : 63 ≤ 67), (by decide : 2 < 67), hj.1, ⟨33,rfl⟩, hj.2.2.1, ?_⟩
      exact Tail.lower (s := 69) rest (by decide)
    · simpa using hlen

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1250000 in
theorem good47 (n r : ℕ) (x y z w u q : ℕ)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (heq : n = 225*37*47*x*y*z*w*u*q*r) (hb : n < 10^21) (hr : 1 ≤ r)
    (h3n : 3 ∣ n) (h37n : 37 ∣ n) : GoodSigma n := by
  have hl : r < 47^3 := by
    by_contra! h
    apply hb.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*37*47*53*54*55*56*57*58*47^3 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1)
          (by omega : 54 ≤ y)) (by omega : 55 ≤ z)) (by omega : 56 ≤ w))
          (by omega : 57 ≤ u)) (by omega : 58 ≤ q)) h
  have pr : Nat.Prime 47 := by decide
  have sigma (e t : ℕ) (hd : ¬47 ∣ t) (ht : r = 47^e*t) :
      (∑ i ∈ Finset.range (e+1+1), 47^i) ∣ ∑ d ∈ n.divisors, d := by
    have cn (p : ℕ) (hp : p.Prime) (hh : 53 ≤ p) : Nat.Coprime 47 p :=
      (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm
    have cp : Nat.Coprime (47^(e+1)) (225*37*x*y*z*w*u*q*t) := by
      apply Nat.Coprime.pow_left
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩,cn x hx h1⟩,cn y hy (by omega)⟩,cn z hz (by omega)⟩,
        cn w hw (by omega)⟩,cn u hu (by omega)⟩,cn q hq (by omega)⟩,pr.coprime_iff_not_dvd.mpr hd⟩
    have form : n = 47^(e+1)*(225*37*x*y*z*w*u*q*t) := by
      rw [heq,ht,pow_succ]; ac_rfl
    rw [form, cp.sum_divisors_mul, Nat.sum_divisors_prime_pow pr]
    exact dvd_mul_right _ _
  by_cases h : 47 ∣ r
  · obtain ⟨t,ht⟩ := h
    by_cases h' : 47 ∣ t
    · obtain ⟨a,ha⟩ := h'
      have hnd : ¬47 ∣ a := by omega
      apply good12 n h3n
      exact dvd_trans (by decide) (sigma 2 a hnd (by omega))
    · unfold GoodSigma
      exact Or.inr ⟨dvd_trans (by decide) (sigma 1 t h' ht),h37n⟩
  · apply good12 n h3n
    exact dvd_trans (by decide) (sigma 0 r h (by simp))

set_option maxHeartbeats 1500000 in
theorem discharge : BlockStatement := by
  intro m x y z w u q L v hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*37*47*x*y*z*w*u*q*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! h
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hb : 37*47*x*y*z ∣ m := by
    refine ⟨w*u*q*L, ?_⟩
    rw [he]; ac_rfl
  have hpq (p : ℕ) (pr : p.Prime) (d : p ∣ m) : p ≤ q := by
    have := hp p pr d
    omega
  have hden := blockDense _ m (5^v*L) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
    heq hs hL hb hpq
  have hbase : 37*47 ∣ m := dvd_trans ⟨x*y*z, by ac_rfl⟩ hb
  have h3n : 3 ∣ 225*(5^v*m) := dvd_mul_of_dvd_left (by decide) _
  refine no_weird m v hm hc hbase hden ?_ hweird hd
  have h37n : 37 ∣ 225*(5^v*m) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_trans (by decide) hbase) _) _
  exact good47 _ (5^v*L) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq hs hL h3n h37n

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := OddBlock.wrap OddBlock.discharge
