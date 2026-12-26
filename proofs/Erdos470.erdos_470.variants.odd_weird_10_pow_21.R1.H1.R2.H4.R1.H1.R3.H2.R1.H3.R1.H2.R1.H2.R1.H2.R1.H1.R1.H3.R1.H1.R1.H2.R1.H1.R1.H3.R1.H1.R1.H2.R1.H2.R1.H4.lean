import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The 41, 43 branch with six further primes at least 45. Divisor subset
sums reduce the problem to two possible excesses. If 41 occurs once
then 12 divides the divisor sum. Otherwise AM-GM bounds the residual
factor by 109. Repeated tail primes are handled modulo 3 and 11.
The squarefree tail reduces to two arithmetic progressions with
divisibility tests checked by the kernel.
The generalized cutoff 45 also admits 47 as the first tail prime.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 43 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 43 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_base : Dense (41*43) := by
  intro x hx hm
  exact ⟨43, by decide, by decide, hx, by omega⟩

theorem dense_mul (M p : ℕ) (hM : 43 ≤ M) (hp : 0 < p) (hle : p ≤ M)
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

theorem dense_of (m A : ℕ) (ha : 43 ≤ A) (had : Dense A) (hb : A ∣ m)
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
lemma seedBase {m : ℕ} (h41 : 41 ∣ m) (h43 : 43 ∣ m) :
    Fills (pool m 43) (110+178*43) := by
  have h0 := seed
  have h1 := h0.addOne (d := 41) (by decide) (by decide)
  have h2 := h1.addOne (d := 43) (by decide) (by decide)
  have h3 := h2.addOne (d := 123) (by decide) (by decide)
  have h4 := h3.addOne (d := 205) (by decide) (by decide)
  have h5 := h4.addOne (d := 369) (by decide) (by decide)
  have h6 := h5.addOne (d := 615) (by decide) (by decide)
  have h7 := h6.addOne (d := 1025) (by decide) (by decide)
  have h8 := h7.addOne (d := 1845) (by decide) (by decide)
  have h9 := h8.addOne (d := 3075) (by decide) (by decide)
  have h10 := h9.addOne (d := 129) (by decide) (by decide)
  have h11 := h10.addOne (d := 215) (by decide) (by decide)
  have h12 := h11.addOne (d := 387) (by decide) (by decide)
  refine h12.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨43,h43,by decide,9,by decide,by decide⟩
  · exact ⟨43,h43,by decide,5,by decide,by decide⟩
  · exact ⟨43,h43,by decide,3,by decide,by decide⟩
  · exact ⟨41,h41,by decide,75,by decide,by decide⟩
  · exact ⟨41,h41,by decide,45,by decide,by decide⟩
  · exact ⟨41,h41,by decide,25,by decide,by decide⟩
  · exact ⟨41,h41,by decide,15,by decide,by decide⟩
  · exact ⟨41,h41,by decide,9,by decide,by decide⟩
  · exact ⟨41,h41,by decide,5,by decide,by decide⟩
  · exact ⟨41,h41,by decide,3,by decide,by decide⟩
  · exact ⟨43,h43,by decide,1,by decide,by decide⟩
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

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h41 : 41 ∣ m) (h43 : 43 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 43 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 43
    · subst d
      exact seedBase h41 h43
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 41*43 ∣ m)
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
    have cover := coverage m hm hc (dvd_trans (by decide) hb) (dvd_trans (by decide) hb)
      dense m (dvd_refl _) (by omega)
    exact liftPow m (by omega) (cover.enlarge (usable hm) (by omega)) j E (by omega) he
  obtain ⟨S, hs, es⟩ := h
  exact hexc ⟨S, fun {d} hd => Nat.mem_properDivisors.mpr (hs d hd), es⟩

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
  closes [(3, 2, true), (5, 2, false), (41, 1, false), (43, 1, false)] 45 6 (10 ^ 21)



-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q L v : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  45 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 41*43*x*y*z*w*u*q*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p = 41 ∨ p = 43 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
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
  obtain rfl : 41 = c := hc.2.1
  obtain rfl : 43 = d := hd.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 41^c' * (43^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let L := 41^(c'-1) * 43^(d'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 41*43*x*y*z*w*u*q*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 41 c' hc.2.2.1, splitpow 43 d' hd.2.2.1,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 41 ∨ p = 43 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp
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
    have small (p : ℕ) (hp : p.Prime) (hlt : p < 41) : Nat.Coprime p m :=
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
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  have all := proveSix h
  unfold Six at all
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4
  dsimp only at all ⊢
  refine ⟨?_ , ?_ , ?_ ⟩
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨⟨a,a'⟩,xs,ha,rest0,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨⟨b,b'⟩,xs,hb,rest1,rfl⟩ := List.forall₂_cons_left_iff.mp rest0
    obtain ⟨⟨c,c'⟩,xs,hc,rest2,rfl⟩ := List.forall₂_cons_left_iff.mp rest1
    obtain ⟨⟨d,d'⟩,xs,hd,rest3,rfl⟩ := List.forall₂_cons_left_iff.mp rest2
    obtain rfl := List.forall₂_nil_left_iff.mp rest3
    refine all [(a,a'), (b,b'), (c,c'), (d,d')] (ys) ⟨?_, ?_, ?_⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hd .nil)))
    · have rest : Tail ys 49 := hys
      exact Tail.lower (s := 45) rest (by decide)
    · simpa using hlen
  · intro xs ys hs hv
    obtain ⟨hxs,hys,hlen⟩ := hs
    obtain ⟨⟨a,a'⟩,xs,ha,rest0,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
    obtain ⟨⟨b,b'⟩,xs,hb,rest1,rfl⟩ := List.forall₂_cons_left_iff.mp rest0
    obtain ⟨⟨c,c'⟩,xs,hc,rest2,rfl⟩ := List.forall₂_cons_left_iff.mp rest1
    obtain ⟨⟨d,d'⟩,xs,hd,rest3,rfl⟩ := List.forall₂_cons_left_iff.mp rest2
    obtain ⟨⟨i,i'⟩,xs,hi,rest4,rfl⟩ := List.forall₂_cons_left_iff.mp rest3
    obtain rfl := List.forall₂_nil_left_iff.mp rest4
    obtain rfl : 47 = i := hi.2.1
    refine all [(a,a'), (b,b'), (c,c'), (d,d')] ((47,i') :: ys) ⟨?_, ?_, ?_⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hd .nil)))
    · have rest : Tail ys 55 := hys
      refine ⟨(by decide : 45 ≤ 47), (by decide : 2 < 47), hi.1, ⟨23,rfl⟩, hi.2.2.1, ?_⟩
      exact Tail.lower (s := 49) rest (by decide)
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
    obtain rfl : 47 = i := hi.2.1
    obtain rfl : 53 = j := hj.2.1
    refine all [(a,a'), (b,b'), (c,c'), (d,d')] ((47,i') :: (53,j') :: ys) ⟨?_, ?_, ?_⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc (List.Forall₂.cons hd .nil)))
    · have rest : Tail ys 63 := hys
      refine ⟨(by decide : 45 ≤ 47), (by decide : 2 < 47), hi.1, ⟨23,rfl⟩, hi.2.2.1, ?_⟩
      refine ⟨(by decide : 49 ≤ 53), (by decide : 2 < 53), hj.1, ⟨26,rfl⟩, hj.2.2.1, ?_⟩
      exact Tail.lower (s := 55) rest (by decide)
    · simpa using hlen

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1200000 in
/-- At least one of the first four tail primes is a singleton. -/
theorem congruences (n x y z w u q L : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (heq : n = 225*43*41*x*y*z*w*u*q*L) (hp : 0 < n) (hs : n < 10^21)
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
    have hy' : 45 ≤ y := by omega
    have hz' : 45 ≤ z := by omega
    have hw' : 45 ≤ w := by omega
    have hu' : 45 ≤ u := by omega
    have hq' : 45 ≤ q := by omega
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*43*41*45*45*45*45*45*45*(45*45*45*45) := by decide
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ h1) hy') hz') hw') hu') hq')
        ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz') hw').trans hl)
  obtain ⟨a,t,r,s,ha,ht,hr,sp,alo,tlo,rlo,slo,au,at',ar,as',aL,prod⟩ :
      ∃ a t r s : ℕ, a.Prime ∧ t.Prime ∧ r.Prime ∧ s.Prime ∧
        45 ≤ a ∧ 45 ≤ t ∧ 45 ≤ r ∧ 45 ≤ s ∧ a < u ∧ a ≠ t ∧ a ≠ r ∧ a ≠ s ∧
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
    · exact ⟨x,y,z,w,hx,hy,hz,hw,h1,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,hx',rfl⟩
  let M := 225*43*41*t*r*s*u*q*L
  have haM : a.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 43) : a.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) ha
    unfold M
    rw [show 225 = 15*15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 43 (by decide) (by decide)⟩, small 41 (by decide) (by decide)⟩,
      (Nat.coprime_primes ha ht).mpr at'⟩, (Nat.coprime_primes ha hr).mpr ar⟩,
      (Nat.coprime_primes ha sp).mpr as'⟩, (Nat.coprime_primes ha hu).mpr au.ne⟩,
      (Nat.coprime_primes ha hq).mpr (by omega)⟩, ha.coprime_iff_not_dvd.mpr aL⟩
  have h6m : 6 ∣ ∑ d ∈ M.divisors, d := by
    have hm : M = 41*(225*43*t*r*s*u*q*L) := by unfold M; ac_rfl
    rw [hm]
    apply (show 6 ∣ 41+1 by decide).trans
    have hpr : Nat.Prime 41 := by decide
    apply sigma_dvd 41 _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hr).mpr (by omega)⟩, (Nat.coprime_primes hpr sp).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hu).mpr (by omega)⟩, (Nat.coprime_primes hpr hq).mpr (by omega)⟩,
      hpr.coprime_iff_not_dvd.mpr hbad⟩
  have hn : n = a*M := by
    rw [heq, show 225*43*41*x*y*z*w = 225*43*41*(x*y*z*w) by ac_rfl, prod]
    unfold M
    ac_rfl
  have ha2 : 2 ∣ a+1 := by have := ha.eq_two_or_odd; omega
  rw [hn, haM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr ha, add_comm 1]
  exact Nat.mul_dvd_mul ha2 h6m

end OddBlock

namespace OddBlock

private theorem boundsSix (n L : ℕ) (x y z w u q : ℕ) (_hx : x.Prime) (_hy : y.Prime) (_hz : z.Prime) (_hw : w.Prime) (_hu : u.Prime) (_hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*41*43*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L) :
    x ≤ 41*43 ∧ y ≤ 41*43*x ∧ z ≤ 41*43*x*y ∧ q ≤ 41*43*x*y*z := by
  have h0b : x ≤ 1763 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*1763*1763*1763*1763*1763*1763*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1763 ≤ x)) (by omega : 1763 ≤ y)) (by omega : 1763 ≤ z)) (by omega : 1763 ≤ w)) (by omega : 1763 ≤ u)) (by omega : 1763 ≤ q)) hL
  have h1b : y ≤ 79335 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*45*79335*79335*79335*79335*79335*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 45 ≤ x)) (by omega : 79335 ≤ y)) (by omega : 79335 ≤ z)) (by omega : 79335 ≤ w)) (by omega : 79335 ≤ u)) (by omega : 79335 ≤ q)) hL
  have h2b : z ≤ 3570075 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*45*45*3570075*3570075*3570075*3570075*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 45 ≤ x)) (by omega : 45 ≤ y)) (by omega : 3570075 ≤ z)) (by omega : 3570075 ≤ w)) (by omega : 3570075 ≤ u)) (by omega : 3570075 ≤ q)) hL
  have h3b : q ≤ 160653375 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*41*43*45*45*45*45*45*160653375*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 45 ≤ x)) (by omega : 45 ≤ y)) (by omega : 45 ≤ z)) (by omega : 45 ≤ w)) (by omega : 45 ≤ u)) (by omega : 160653375 ≤ q)) hL
  have hby := Nat.mul_le_mul_left (41*43) h1
  have hbz := Nat.mul_le_mul hby (by omega : 45 ≤ y)
  have hbq := Nat.mul_le_mul hbz (by omega : 45 ≤ z)
  exact ⟨h0b, h1b.trans hby, h2b.trans hbz, h3b.trans hbq⟩

theorem blockDense (n m L : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*41*43*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 41*43*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) : Dense m := by
  obtain ⟨ax,ay,az,aq⟩ := boundsSix n L x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hb hL
  have hdx := dense_mul _ x (by decide) hx.pos ax dense_base
  have hdy := dense_mul _ y (by omega) hy.pos ay hdx
  have hdz := dense_mul _ z (by omega) hz.pos az hdy
  exact dense_of m _ (by omega : 43 ≤ 41*43*x*y*z) hdz hm (fun p pr d => (hp p pr d).trans aq)

end OddBlock

namespace OddBlock

def candidates : List ℕ := [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277]

set_option maxHeartbeats 2500000 in
theorem primeList : ∀ k ∈ List.range 234, Nat.Prime (k+45) → (k+45)%3 = 1 →
    k+45 ∈ candidates := by decide +kernel

set_option maxHeartbeats 6000000 in
/-- Check necessary divisibilities after writing j modulo the smallest prime p.
First filter the remainder r, then inspect j = r+p*(64*i+l). -/
theorem excludeOne : ∀ p ∈ candidates, p ≤ 203 →
    ∀ r ∈ List.range p, p ∣ 920652877+977671552*r →
    ∀ i ∈ List.range ((62890/p)/64+1), ∀ l ∈ List.range 64,
    let j := r+p*(64*i+l)
    let Q := 920652877+977671552*j
    let U := 15315163+16263675*j
    p+1 ∣ 2*U → Q%3 = 1 → j ≤ 62890 →
    ∀ y ∈ candidates, p < y → y ∣ Q → ¬y+1 ∣ 2*U := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem exclude25 : ∀ p ∈ candidates, p ≤ 203 →
    ∀ j ∈ List.range 100, p ∣ 14189725653+24631015552*j →
      ¬p+1 ∣ 2*(234234238+406591875*j) := by
  decide +kernel

end OddBlock

namespace OddBlock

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

private theorem progression (B C K D Q U : ℕ) (hK : 1+K*B = C*D) (hc : K < C)
    (he : C*U = B*Q+1) :
    ∃ j : ℕ, Q = K+C*j ∧ U = D+B*j := by
  have hr := product_residue B C K D Q U 1 hK he
  rw [Nat.mul_one, Nat.mod_eq_of_lt hc] at hr
  have hq := (Nat.mod_add_div Q C).symm
  rw [hr] at hq
  refine ⟨Q/C,hq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hc)
  rw [he]
  conv => lhs; rw [hq]
  rw [Nat.mul_add, Nat.mul_add C, ← hK, Nat.mul_left_comm B C,
      Nat.mul_comm B K, Nat.add_comm _ 1, ← Nat.add_assoc]

private theorem useOne (x y j : ℕ) (hx : x ∈ candidates) (hy : y ∈ candidates)
    (hx' : x ≤ 203) (hp : 0 < x) (hxy : x < y) (hj : j ≤ 62890)
    (hxq : x ∣ 920652877+977671552*j) (hyq : y ∣ 920652877+977671552*j)
    (hxu : x+1 ∣ 2*(15315163+16263675*j)) (hyu : y+1 ∣ 2*(15315163+16263675*j))
    (h3 : (920652877+977671552*j)%3 = 1) : False := by
  have hr : x ∣ 920652877+977671552*(j%x) := by
    have e := (Nat.mod_add_div j x).symm
    rw [e, Nat.mul_add, Nat.mul_left_comm 977671552 x, ← Nat.add_assoc] at hxq
    exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr hxq
  have hm := Nat.div_le_div_right (c := 64) (Nat.div_le_div_right (c := x) hj)
  have tt := excludeOne x hx hx' (j%x) (List.mem_range.mpr (Nat.mod_lt _ hp)) hr
    (j/x/64) (List.mem_range.mpr (Nat.lt_succ_of_le hm)) (j/x%64)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ej : j%x+x*(64*(j/x/64)+(j/x%64)) = j := by
    rw [Nat.add_comm (64*_), Nat.mod_add_div, Nat.mod_add_div]
  rw [ej] at tt
  exact tt hxu h3 hj y hy hxy hyq hyu

theorem linearSix (A B Q V x y : ℕ)
    (pairs : A = 30552236 ∧ B = 16263675 ∨ A = 769719236 ∧ B = 406591875)
    (hq : B*Q < 10^21) (hx : x ∈ candidates) (hy : y ∈ candidates)
    (hx' : x ≤ 203) (hp : 0 < x) (hxy : x < y)
    (hxq : x ∣ Q) (hyq : y ∣ Q)
    (h3 : Q%3 = 1) (hv : 64 ∣ V) (hxv : 32*(x+1) ∣ V) (hyv : 32*(y+1) ∣ V)
    (he : A*V = 2*(B*Q)+2) : False := by
  obtain ⟨U,rfl⟩ := hv
  have hxu : x+1 ∣ 2*U := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 32)
    (by rw [← Nat.mul_assoc]; exact hxv)
  have hyu : y+1 ∣ 2*U := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 32)
    (by rw [← Nat.mul_assoc]; exact hyv)
  have hel : (32*A)*U = B*Q+1 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm 2 32 A,
        Nat.mul_comm 2 A, Nat.mul_assoc A 2, Nat.mul_assoc,
        show 2*32 = 64 by decide, he, Nat.mul_add, Nat.mul_one]
  rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨j, rfl, rfl⟩ := progression 16263675 977671552 920652877 15315163
      Q U (by decide) (by decide) hel
    have hj : j ≤ 62890 := by
      by_contra! h
      have := Nat.mul_le_mul_left 16263675
        (Nat.add_le_add_left (Nat.mul_le_mul_left 977671552 h) 920652877)
      exact (show ¬16263675*(920652877+977671552*62891) < 10^21 by decide)
        (lt_of_le_of_lt this hq)
    exact useOne x y j hx hy hx' hp hxy hj hxq hyq hxu hyu h3
  · obtain ⟨j, rfl, rfl⟩ := progression 406591875 24631015552 14189725653 234234238
      Q U (by decide) (by decide) hel
    have hj : j < 100 := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left 406591875
        (Nat.add_le_add_left (Nat.mul_le_mul_left 24631015552 h) 14189725653)
      exact (show ¬406591875*(14189725653+24631015552*100) < 10^21 by decide)
        (lt_of_le_of_lt this hq)
    exact exclude25 x hx hx' j (List.mem_range.mpr hj) hxq hxu

end OddBlock

namespace OddBlock

private lemma two_extra {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) : 2 ∣ p+1 := by
  have := hp.eq_two_or_odd
  omega

private lemma mod3prime (p V : ℕ) (hp : p.Prime) (hl : 45 ≤ p) (hd : p+1 ∣ V)
    (hv : ¬3 ∣ V) : p%3 = 1 := by
  have h₁ : ¬3 ∣ p := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₂ : ¬3 ∣ p+1 := fun h => hv (h.trans hd)
  omega

private lemma within (p : ℕ) (hp : p.Prime) (hl : 45 ≤ p) (hh : p ≤ 278)
    (h : p%3 = 1) : p ∈ candidates := by
  have ht := primeList (p-45) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at ht
  exact ht hp h

set_option maxHeartbeats 1400000 in
theorem noGap (A B x y z w u q : ℕ)
    (pairs : A = 30552236 ∧ B = 16263675 ∨ A = 769719236 ∧ B = 406591875)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : B*(x*y*z*w*u*q) < 10^21) (e : ℕ) (he : e = 2 ∨ e = 22)
    (hs : A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) = 2*(B*(x*y*z*w*u*q))+e) : False := by
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have bmin : 16263675 ≤ B := by omega
  have hmin := lt_of_le_of_lt (Nat.mul_le_mul_right _ bmin) hb
  have hsmall : Q ≤ 71457537251707 := by unfold Q; omega
  have hx' : x ≤ 203 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h (by omega : 204 ≤ y)) (by omega : 204 ≤ z)) (by omega : 204 ≤ w))
      (by omega : 204 ≤ u)) (by omega : 204 ≤ q)
    exact (show ¬204*204*204*204*204*204 ≤ 71457537251707 by decide) (this.trans hsmall)
  have hy' : y ≤ 278 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h1 h) (by omega : 279 ≤ z)) (by omega : 279 ≤ w))
      (by omega : 279 ≤ u)) (by omega : 279 ≤ q)
    exact (show ¬45*279*279*279*279*279 ≤ 71457537251707 by decide) (this.trans hsmall)
  have h3B : 3 ∣ B := by omega
  have h3V : ¬3 ∣ V := by
    intro h
    have ha := Nat.dvd_mul_left_of_dvd h A
    change 3 ∣ A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) at ha
    rw [hs] at ha
    have := Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h3B Q) 2
    unfold Q at this
    omega
  have mx := mod3prime x V hx h1 ⟨(y+1)*(z+1)*(w+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ h3V
  have my := mod3prime y V hy (by omega) ⟨(x+1)*(z+1)*(w+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ h3V
  have mz := mod3prime z V hz (by omega) ⟨(x+1)*(y+1)*(w+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ h3V
  have mw := mod3prime w V hw (by omega) ⟨(x+1)*(y+1)*(z+1)*(u+1)*(q+1), by unfold V; ac_rfl⟩ h3V
  have mu := mod3prime u V hu (by omega) ⟨(x+1)*(y+1)*(z+1)*(w+1)*(q+1), by unfold V; ac_rfl⟩ h3V
  have mq := mod3prime q V hq (by omega) (Nat.dvd_mul_left _ _) h3V
  have modprod (i j k l m n r : ℕ) (i' : i%3 = r) (j' : j%3 = r) (k' : k%3 = r)
      (l' : l%3 = r) (m' : m%3 = r) (n' : n%3 = r) (hr : r=1 ∨ r=2) :
      (i*j*k*l*m*n)%3 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod (i*j*k*l), Nat.mul_mod (i*j*k), Nat.mul_mod (i*j),
      Nat.mul_mod i, i',j',k',l',m',n']
    rcases hr with rfl|rfl <;> decide
  have mq' : Q%3 = 1 := modprod _ _ _ _ _ _ 1 mx my mz mw mu mq (Or.inl rfl)
  have mv' : V%3 = 1 := modprod _ _ _ _ _ _ 2
    (by omega : (x+1)%3=2) (by omega : (y+1)%3=2) (by omega : (z+1)%3=2)
    (by omega : (w+1)%3=2) (by omega : (u+1)%3=2) (by omega : (q+1)%3=2) (Or.inr rfl)
  have hA : A%3 = 2 := by omega
  have mAv : (A*V)%3 = 2 := by rw [Nat.mul_mod,hA,mv']
  have mB := Nat.dvd_mul_right_of_dvd h3B Q
  change A*V = 2*(B*Q)+e at hs
  have heq : e = 2 := by omega
  subst e
  have ht : 16 ∣ (z+1)*(w+1)*(u+1)*(q+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (two_extra hz (by omega))
      (two_extra hw (by omega))) (two_extra hu (by omega))) (two_extra hq (by omega))
  have tx := two_extra hx h1
  have ty := two_extra hy (by omega)
  have hv : 64 ∣ V := by
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul tx ty) ht
    convert h using 1
    unfold V; ac_rfl
  have hxv : 32*(x+1) ∣ V := by
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul ty ht) (dvd_refl (x+1))
    convert h using 1
    unfold V; ac_rfl
  have hyv : 32*(y+1) ∣ V := by
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul tx ht) (dvd_refl (y+1))
    convert h using 1
    unfold V; ac_rfl
  exact linearSix A B Q V x y pairs hb (within x hx h1 (by omega) mx)
    (within y hy (by omega) hy' my) hx' hx.pos h2
    ⟨y*z*w*u*q, by unfold Q; ac_rfl⟩ ⟨x*z*w*u*q, by unfold Q; ac_rfl⟩ mq' hv hxv hyv hs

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

lemma ds_five (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 45 ≤ p → Nat.Coprime A p)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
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

lemma ds_six (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 45 ≤ p → Nat.Coprime A p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    ds (A*x*y*z*w*u*q) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) := by
  have c : Nat.Coprime (A*x*y*z*w*u) q := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨ha q hq (by omega), (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩, (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩, (Nat.coprime_primes hu hq).mpr (by omega)⟩
  rw [ds_append hq c, ds_five A ha x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, Nat.mul_assoc]

lemma ds_seed (b d f : ℕ) :
    ds (9*5^b*43^d*41^f) = 13*ds (5^b)*ds (43^d)*ds (41^f) := by
  have h₁ : Nat.Coprime (9*5^b) (43^d) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 43).pow_left _⟩
  have h₂ : Nat.Coprime (9*5^b*43^d) (41^f) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide, (by decide : Nat.Coprime 5 41).pow_left _⟩,
      (by decide : Nat.Coprime 43 41).pow_left _⟩
  rw [ds_mul h₂, ds_mul h₁, ds_mul ((by decide : Nat.Coprime 9 5).pow_right b),
    show ds 9 = 13 by decide]

lemma seedCop (b d f p : ℕ) (hp : p.Prime) (hl : 45 ≤ p) : Nat.Coprime (9*5^b*43^d*41^f) p := by
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 43) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left b⟩,
    (sm 43 (by decide) (by decide)).pow_left d⟩, (sm 41 (by decide) (by decide)).pow_left f⟩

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

lemma sum43_1 : ds (43^1) = 44 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 43)]
  decide

lemma sum43_2 : ds (43^2) = 1893 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 43)]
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

/-- For each possible distinguished prime, pick a coefficient M for the
five-variable arithmetic–geometric mean inequality. -/
lemma chooseM (B S p c : ℕ) (_hp : p.Prime) (hl : 45 ≤ p)
    (h : B=396675 ∧ S=744744 ∧ p≤97 ∧ c=4510) :
    ∃ M : ℕ, 0 < M ∧ 10^21 ≤ B*p*c*M^5 ∧ M*(2*(B*p)) ≤ S*(p+1)*(M+5) := by
  let M := (5*S*(p+1))/(2*B*p-S*(p+1))
  refine ⟨M, ?_⟩
  unfold M
  rcases h with ⟨rfl,rfl,hu,rfl⟩
  · have test : ∀ r ∈ Finset.Icc 45 97,
        let m := (5*744744*(r+1))/(2*396675*r-744744*(r+1))
        0 < m ∧ 10^21 ≤ 396675*r*4510*m^5 ∧ m*(2*(396675*r)) ≤ 744744*(r+1)*(m+5) := by
      decide +kernel
    exact test p (Finset.mem_Icc.mpr ⟨hl,hu⟩)

set_option maxHeartbeats 1000000 in
theorem fiveCase (n B S p c r : ℕ) (hB : 0 < B)
    (hp : p.Prime) (hl : 45 ≤ p)
    (hcases : B=396675 ∧ S=744744 ∧ p≤97 ∧ c=4510)
    (hds : ds B = S) (hcop : ∀ a : ℕ, a.Prime → 45 ≤ a → Nat.Coprime B a)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hneq : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p)
    (hn : n = B*x*y*z*w*u*p*r) (hc : c ≤ r) (hb : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let T := B*x*y*z*w*u*p
  let Q := x*y*z*w*u
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)
  have hT : T = B*p*Q := by unfold Q T; ac_rfl
  have hpos : 0 < T := by
    unfold T
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos hB hx.pos) hy.pos) hz.pos) hw.pos) hu.pos) hp.pos
  have hr : 1 < r := by omega
  have ht : T ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨⟨r,hn⟩,?_⟩
    calc
      T = T*1 := by rw [Nat.mul_one]
      _ < T*r := Nat.mul_lt_mul_of_pos_left hr hpos
      _ = n := hn.symm
  have hlt := deficientBound n T ht hd
  obtain ⟨M,hm,hm1,hm2⟩ := chooseM B S p c hp hl hcases
  have hbound : Q ≤ M^5 := by
    by_contra! h
    apply hb.not_ge
    calc
      10^21 ≤ B*p*c*M^5 := hm1
      _ ≤ B*p*r*Q := Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) h.le
      _ = T*r := by rw [hT]; ac_rfl
      _ = n := hn.symm
  have cop : Nat.Coprime (B*x*y*z*w*u) p := by
    obtain ⟨hxp,hyp,hzp,hwp,hup⟩ := hneq
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨hcop p hp hl, (Nat.coprime_primes hx hp).mpr hxp⟩,
      (Nat.coprime_primes hy hp).mpr hyp⟩, (Nat.coprime_primes hz hp).mpr hzp⟩,
      (Nat.coprime_primes hw hp).mpr hwp⟩, (Nat.coprime_primes hu hp).mpr hup⟩
  have hs : ds T = S*(p+1)*V := by
    unfold T V
    rw [ds_append hp cop, ds_five B hcop x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, hds]
    ac_rfl
  have hmean := productBound x y z w u M hbound
  apply (Nat.mul_lt_mul_of_pos_left hlt hm).not_ge
  rw [hs,hT]
  calc
    _ = (M*(2*(B*p)))*Q := by ac_rfl
    _ ≤ S*(p+1)*(M+5)*Q := Nat.mul_le_mul_right _ hm2
    _ = S*(p+1)*((M+5)*Q) := by rw [Nat.mul_assoc]
    _ ≤ S*(p+1)*(M*V) := Nat.mul_le_mul_left _ hmean
    _ = _ := by ac_rfl

end OddBlock

namespace OddBlock

theorem large_case (n t : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*41*x*y*z*w*u*q*(41*t)) (hb : n < 10^21)
    (ht : 110 ≤ t) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hx' : x ≤ 97 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*41*98*98*98*98*98*98*(41*110) := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 98 ≤ x)) (by omega : 98 ≤ y)) (by omega : 98 ≤ z)) (by omega : 98 ≤ w)) (by omega : 98 ≤ u)) (by omega : 98 ≤ q)) (Nat.mul_le_mul_left _ ht)
  have hs : ds 396675 = 744744 := by
    rw [show 396675 = 9*5^2*43^1*41^1 by decide]
    rw [ds_seed, sum5_2, sum43_1, sum41_1]
  exact fiveCase n 396675 744744 x 4510 (41*t) (by decide) hx h1
    ⟨rfl,rfl,hx',rfl⟩ hs (seedCop 2 1 1)
    y z w u q hy hz hw hu hq (by omega) h3 h4 h5 h6
    (by omega) (by rw [he]; ring) (by omega) hb hd

end OddBlock

namespace OddBlock

private lemma squareSum {p : ℕ} (hp : p.Prime) : ds (p^2) = p*p+p+1 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two]
  ring

lemma no22 (n s : ℕ) (h11 : ¬11 ∣ n) (h : 11 ∣ s) : s ≠ 2*n+22 := by
  intro he
  rw [he] at h
  exact h11 ((by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h))

private lemma pair_mod (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hl : 45 ≤ x) (hm : 45 ≤ y) :
    ((x+1)*(y+1))%3 = 0 ∨ ((x+1)*(y+1))%3 = 1 := by
  have evenmod (a : ℕ) (ha : a.Prime) (h : 45 ≤ a) :
      (a+1)%3 = 0 ∨ (a+1)%3 = 2 := by
    have h₁ : ¬3 ∣ a := fun hd =>
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp hd).not_lt (by omega)
    omega
  rw [Nat.mul_mod]
  rcases evenmod x hx hl with e|e <;> rcases evenmod y hy hm with f|f <;> rw [e,f] <;> decide

set_option maxHeartbeats 1700000 in
theorem one_repeat (n p : ℕ) (hp : p.Prime) (hl : 45 ≤ p)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p)
    (he : n = 16263675*x*y*z*w*u*p*p) (h3n : 3 ∣ n) :
    GoodSigma n := by
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)
  have hcop (a : ℕ) (ha : a.Prime) (hh : 45 ≤ a) : Nat.Coprime 16263675 a := seedCop 2 1 2 a ha hh
  have hds : ds 16263675 = 30552236 := by
    rw [show 16263675 = 9*5^2*43^1*41^2 by decide, ds_seed, sum5_2, sum43_1, sum41_2]
  have h11 : ¬11 ∣ n := by
    apply (show Nat.Prime 11 by decide).coprime_iff_not_dvd.mp
    rw [he]
    have cn (a : ℕ) (ha : a.Prime) (h : 45 ≤ a) : Nat.Coprime 11 a :=
      (Nat.coprime_of_lt_prime (by decide) (by omega) ha).symm
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,cn x hx h1⟩,cn y hy (by omega)⟩,cn z hz (by omega)⟩,
      cn w hw (by omega)⟩,cn u hu (by omega)⟩,cn p hp hl⟩,cn p hp hl⟩
  have cp : Nat.Coprime (16263675*x*y*z*w*u) (p^2) := by
    apply Nat.Coprime.pow_right
    obtain ⟨hxp,hyp,hzp,hwp,hup⟩ := hne
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨hcop p hp hl, (Nat.coprime_primes hx hp).mpr hxp⟩,
      (Nat.coprime_primes hy hp).mpr hyp⟩, (Nat.coprime_primes hz hp).mpr hzp⟩,
      (Nat.coprime_primes hw hp).mpr hwp⟩, (Nat.coprime_primes hu hp).mpr hup⟩
  have hs : ds n = 30552236*(p*p+p+1)*V := by
    have ep : n = 16263675*x*y*z*w*u*p^2 := by rw [he, pow_two]; ac_rfl
    rw [ep, ds_mul cp, ds_five _ hcop x y z w u hx hy hz hw hu h1 h2 h3 h4 h5,
      hds, squareSum hp]
    unfold V
    ac_rfl
  change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
  rw [hs]
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _, ?_,
    no22 _ _ h11 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)⟩
  intro hh
  have hp3 : (p*p+p+1)%3 = 0 ∨ (p*p+p+1)%3 = 1 := by
    rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod]
    have : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
    rcases this with h|h|h <;> rw [h] <;> decide
  have hu3 : (u+1)%3 = 0 ∨ (u+1)%3 = 2 := by
    have hu' : ¬3 ∣ u := fun h =>
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hu).mp h).not_lt (by omega)
    omega
  have hxy := pair_mod x y hx hy h1 (by omega)
  have hzw := pair_mod z w hz hw (by omega) (by omega)
  have bad : (30552236*(p*p+p+1)*V)%3 = 2 := by omega
  unfold V at bad
  rw [Nat.mul_assoc ((x+1)*(y+1)) (z+1), Nat.mul_mod, Nat.mul_mod 30552236, Nat.mul_mod _ (u+1),
    Nat.mul_mod ((x+1)*(y+1)) ((z+1)*(w+1))] at bad
  rcases hp3 with a|a <;> rcases hu3 with b|b <;> rcases hxy with c|c <;>
    rcases hzw with d|d <;> rw [a,b,c,d] at bad <;> revert bad <;> decide

set_option maxHeartbeats 1700000 in
theorem tail_repeated (n t : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*41*x*y*z*w*u*q*(41*t))
    (ht : t.Prime) (hl : 45 ≤ t)
    (supp : t = x ∨ t = y ∨ t = z ∨ t = w ∨ t = u ∨ t = q)
    (h3n : 3 ∣ n) : GoodSigma n := by
  have applyFive := one_repeat n t ht hl
  rcases supp with e|e|e|e|e|e <;> subst t
  · exact applyFive y z w u q hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) h3n
  · exact applyFive x z w u q hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) h3n
  · exact applyFive x y w u q hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) h3n
  · exact applyFive x y z u q hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) h3n
  · exact applyFive x y z w q hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) h3n
  · exact applyFive x y z w u hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) h3n

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1800000 in
theorem exact_case (n t : ℕ)
(x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 45 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*41*x*y*z*w*u*q*(41*t)) (hb : n < 10^21)
    (ht : t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 43 ∨ t = 41) : GoodSigma n := by
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have h3n : 3 ∣ n := by
    rw [he]
    repeat apply dvd_mul_of_dvd_left
    decide
  have calcSum (b d f : ℕ) (heq : n = 9*5^b*43^d*41^f*x*y*z*w*u*q) :
      ds n = 13*ds (5^b)*ds (43^d)*ds (41^f)*V := by
    rw [heq, ds_six _ (seedCop b d f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_seed]
  have done (A B : ℕ) (pairs : A=30552236 ∧ B=16263675 ∨ A=769719236 ∧ B=406591875)
      (eq : n = B*Q) (hs : ds n = A*V) : GoodSigma n := by
    have hA : 2 ∣ A := by omega
    have hv : 2 ∣ V := by
      apply dvd_mul_of_dvd_right
      have := hq.eq_two_or_odd
      omega
    rw [eq] at hb
    have gap := noGap A B x y z w u q pairs hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hb
    change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
    rw [hs,eq]
    exact ⟨Nat.mul_dvd_mul hA hv, gap 2 (Or.inl rfl), gap 22 (Or.inr rfl)⟩
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · have hs := calcSum 2 1 2 (by rw [he]; ring)
    rw [sum5_2,sum43_1,sum41_2] at hs
    exact done 30552236 16263675 (Or.inl ⟨rfl,rfl⟩) (by unfold Q; rw [he]; ring) hs
  · have hs := calcSum 3 1 2 (by rw [he]; ring)
    rw [sum5_3,sum43_1,sum41_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact dvd_mul_of_dvd_left (by decide) _
  · have hs := calcSum 4 1 2 (by rw [he]; ring)
    rw [sum5_4,sum43_1,sum41_2] at hs
    exact done 769719236 406591875 (Or.inr ⟨rfl,rfl⟩) (by unfold Q; rw [he]; ring) hs
  · have hs := calcSum 2 2 2 (by rw [he]; ring)
    rw [sum5_2,sum43_2,sum41_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    have tu : 2 ∣ u+1 := by have := hu.eq_two_or_odd; omega
    have tq : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
    have hv : 4 ∣ V := by
      unfold V
      rw [Nat.mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul tu tq) _
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*31*1893*1723) hv
  · have hs := calcSum 2 1 3 (by rw [he]; ring)
    rw [sum5_2,sum43_1,sum41_3] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact dvd_mul_of_dvd_left (by decide) _

end OddBlock

namespace OddBlock

/-- Prime support restricts t below 110. -/
private lemma small_factor : ∀ t ∈ Finset.Icc 1 109,
    (∀ p ∈ Finset.Icc 2 109, Nat.Prime p → p ∣ t → p = 5 ∨ p = 41 ∨ p = 43 ∨ 45 ≤ p) →
    (t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 43 ∨ t = 41) ∨ (Nat.Prime t ∧ 45 ≤ t) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem discharge : BlockStatement := by
  intro m x y z w u q L v hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*41*43*x*y*z*w*u*q*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! h
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hb : 41*43*x*y*z ∣ m := by
    refine ⟨w*u*q*L, ?_⟩
    rw [he]; ac_rfl
  have hpq (p : ℕ) (pr : p.Prime) (d : p ∣ m) : p ≤ q := by
    have := hp p pr d
    omega
  have hden := blockDense _ m (5^v*L) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
    heq hs hL hb hpq
  have hbase : 41*43 ∣ m := dvd_trans ⟨x*y*z, by ac_rfl⟩ hb
  have h3n : 3 ∣ 225*(5^v*m) := dvd_mul_of_dvd_left (by decide) _
  refine no_weird m v hm hc hbase hden ?_ hweird hd
  rw [show 225*41*43 = 225*43*41 by decide] at heq
  by_cases h41 : 41 ∣ 5^v*L
  · obtain ⟨t, ht⟩ := h41
    rw [ht] at heq hL
    by_cases h110 : 110 ≤ t
    · exact (large_case _ t x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
        heq hs h110 hd).elim
    have hLm : L ∣ m := he.symm ▸ dvd_mul_left L (41*43*x*y*z*w*u*q)
    have htL : t ∣ 5^v*L := by rw [ht]; exact dvd_mul_left _ _
    have hsupp (p : ℕ) (hpr : p.Prime) (hpt : p ∣ t) :
        p = 5 ∨ p = 41 ∨ p = 43 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
      rcases hpr.dvd_mul.mp (hpt.trans htL) with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 5)).mp
          (hpr.dvd_of_dvd_pow h))
      exact Or.inr (hp p hpr (h.trans hLm))
    have hsmall := small_factor t (Finset.mem_Icc.mpr (by omega)) (by
      intro p _ hpr hpt
      have := hsupp p hpr hpt
      omega)
    rcases hsmall with h | ⟨htp,htl⟩
    · exact exact_case _ t x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq hs h
    · have support := hsupp t htp (dvd_refl _)
      exact tail_repeated _ t x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
        heq htp htl (by omega) h3n
  exact good12 _ h3n
    (congruences _ x y z w u q (5^v*L) hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq hn hs h41)

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := OddBlock.wrap OddBlock.discharge
