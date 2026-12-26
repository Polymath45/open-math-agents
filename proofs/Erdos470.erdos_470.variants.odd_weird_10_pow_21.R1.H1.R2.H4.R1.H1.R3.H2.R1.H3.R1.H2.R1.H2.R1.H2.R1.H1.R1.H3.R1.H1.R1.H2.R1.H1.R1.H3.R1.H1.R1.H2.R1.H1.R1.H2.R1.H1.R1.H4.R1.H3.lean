import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
Direct proof for 37,41,43,61 with four remaining prime slots.
If 41 repeats we bound the extra cofactor by comparing the divisor
sum to twice a proper divisor. For the one remaining exceptional
multiplicity pattern, parity of the product of shifted primes lets us
work modulo the full coefficient 71981068016. The residues corresponding
to excesses 2 and 22 both exceed the size bound.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 43 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 43 ≤ d ∧ d < x ∧ x ≤ 61*d

theorem dense_base : Dense (37*41*43*61) := by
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
  by_cases h₂ : x ≤ 61 * M
  · exact ⟨M,dvd_mul_right M p,hM,by omega,h₂⟩
  have hlo : 61 ≤ (x-1)/p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have hhi : (x-1)/p < M := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
  obtain ⟨d,hd,hd₀,hd₁,hd₂⟩ := h ((x-1)/p+1) (by omega) hhi
  refine ⟨d*p, Nat.mul_dvd_mul_right hd p, ?_, ?_, ?_⟩
  · exact hd₀.trans (Nat.le_mul_of_pos_right _ hp)
  · have := (Nat.le_div_iff_mul_le hp).1 (show d ≤ (x-1)/p by omega)
    omega
  · have hx' : (x-1)/p < 61*d := hd₂
    have := (Nat.div_lt_iff_lt_mul hp).1 hx'
    rw [← Nat.mul_assoc]
    omega

theorem dense_of (m : ℕ) (hb : 37*41*43*61 ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 37*41*43*61) : Dense m := by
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
    have he : 37*41*43*61*k = 37*41*43*61*r*p := by
      rw [hkr,Nat.mul_comm p r, Nat.mul_assoc (37*41*43*61) r p]
    rw [he] at hp ⊢
    have hpr := hp p hp' (dvd_mul_left p _)
    have hbase : 37*41*43*61 ≤ 37*41*43*61*r := Nat.le_mul_of_pos_right _ hr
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

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 37*41*43*61 ∣ m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 37*41*43*61)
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
      (dense_of m hb hp) m (dvd_refl _) (by omega)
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

/-- The four triple products yield an AM-GM bound for the sum of reciprocals,
written over the naturals to avoid division. -/
lemma productBound (x y z w M : ℕ) (h : x*y*z*w ≤ M^4) :
    (M+4)*(x*y*z*w) ≤ M*((x+1)*(y+1)*(z+1)*(w+1)) := by
  let Q := x*y*z*w
  let U := x*y*z + x*y*w + x*z*w + y*z*w
  have h₁ : 4^4 * Q^3 ≤ U^4 := by
    have he : Q^3 = x*y*z * (x*y*w) * (x*z*w) * (y*z*w) := by unfold Q; ring
    rw [he]
    exact fourMean _ _ _ _
  have h₂ : 4*Q ≤ M*U := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ = Q * (4^4 * Q^3) := by ring
      _ ≤ M^4 * U^4 := Nat.mul_le_mul h h₁
      _ = _ := by rw [mul_pow]
  have h₃ : Q + U ≤ (x+1)*(y+1)*(z+1)*(w+1) := by
    unfold Q U
    have e : (x+1)*(y+1)*(z+1)*(w+1) =
        (x*y*z*w + (x*y*z + x*y*w + x*z*w + y*z*w)) +
        (x*y + x*z + x*w + y*z + y*w + z*w + x+y+z+w+1) := by ring
    rw [e]
    exact Nat.le_add_right _ _
  rw [add_mul]
  exact (Nat.add_le_add_left h₂ (M*Q)).trans
    (by rw [← mul_add]; exact Nat.mul_le_mul_left M h₃)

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

theorem gap (Q V : ℕ) (hq : Q ≤ 27242675277) (hv : 2 ∣ V) :
    71981068016*V ≠ 2*(36707114475*Q)+2 ∧
    71981068016*V ≠ 2*(36707114475*Q)+22 := by
  obtain ⟨U,rfl⟩ := hv
  have aux (e : ℕ) (he : 71981068016*(2*U) = 2*(36707114475*Q)+2*e) :
      (30928638109*e)%71981068016 ≤ 27242675277 := by
    rw [Nat.mul_left_comm, ← Nat.mul_add] at he
    have := product_residue 36707114475 71981068016 30928638109 15772217486
      Q U e (by decide) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)
    rw [← this, Nat.mod_eq_of_lt (lt_of_le_of_lt hq (by decide))]
    exact hq
  exact ⟨fun he => (by decide : ¬ (30928638109*1)%71981068016 ≤ 27242675277) (aux 1 he),
    fun he => (by decide : ¬ (30928638109*11)%71981068016 ≤ 27242675277) (aux 11 he)⟩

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

private lemma ds_initial : ds (225*37*41*43*61) = 403*38*42*44*62 := by
  have h : ds 225 = 403 := by
    unfold ds
    rw [show 225 = 3^2*5^2 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^2) (5^2)),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
    decide
  rw [ds_append (by decide : Nat.Prime 61) (by decide),
    ds_append (by decide : Nat.Prime 43) (by decide),
    ds_append (by decide : Nat.Prime 41) (by decide),
    ds_append (by decide : Nat.Prime 37) (by decide), h]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 69 ≤ p) :
    Nat.Coprime (225*37*41*43*61) p := by
  rw [show 225 = 9*25 by decide]
  repeat rw [Nat.coprime_mul_iff_left]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm

theorem small_case (n x y z w : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h1 : 69 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w)
    (hdiv : 225*37*41*43*61*x*y*z*w ∣ n)
    (hbig : 1025*(225*37*41*43*61*x*y*z*w) ≤ n) (hb : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let T := 225*37*41*43*61*x*y*z*w
  change 1025*T ≤ n at hbig
  have cap : x*y*z*w ≤ 190^4 := by
    have hT : T = (225*37*41*43*61)*(x*y*z*w) := by unfold T; ac_rfl
    rw [hT] at hbig
    omega
  have ht : 0 < T := by unfold T; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) hx.pos) hy.pos) hz.pos) hw.pos
  have hproper : T ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨hdiv, by omega⟩
  have hlt : ds T < 2*T := by
    have h := hd T hproper
    unfold Nat.Deficient at h
    unfold ds
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    omega
  have aux {a p : ℕ} (ha : 0 < a) (hap : a < p) (hp : p.Prime) : a.Coprime p :=
    (Nat.coprime_of_lt_prime ha.ne' hap hp).symm
  have hs : ds T = 403*38*42*44*62*(x+1)*(y+1)*(z+1)*(w+1) := by
    unfold T
    rw [ds_append hw (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨Nat.coprime_mul_iff_left.mpr ⟨base_coprime hw (by omega), aux hx.pos (by omega) hw⟩,
            aux hy.pos (by omega) hw⟩, aux hz.pos h4 hw⟩),
        ds_append hz (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨base_coprime hz (by omega), aux hx.pos (by omega) hz⟩, aux hy.pos h3 hz⟩),
        ds_append hy (Nat.coprime_mul_iff_left.mpr ⟨base_coprime hy (by omega), aux hx.pos h2 hy⟩),
        ds_append hx (base_coprime hx h1), ds_initial]
  have hbound : 190 * (2*T) ≤ 190 * ds T := by
    have hp := productBound x y z w 190 cap
    rw [hs]
    unfold T
    calc
      _ = (190 * (2*(225*37*41*43*61))) * (x*y*z*w) := by ring
      _ ≤ (403*38*42*44*62 * (190+4)) * (x*y*z*w) := Nat.mul_le_mul_right _ (by decide)
      _ = 403*38*42*44*62 * ((190+4)*(x*y*z*w)) := by rw [mul_assoc]
      _ ≤ 403*38*42*44*62 * (190*((x+1)*(y+1)*(z+1)*(w+1))) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  exact (not_lt_of_ge hbound) (Nat.mul_lt_mul_of_pos_left hlt (by decide))

end OddBlock

namespace OddBlock

private lemma ds_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ds (a*b) = ds a * ds b := h.sum_divisors_mul

private lemma ds2_initial : ds (225*37*41^2*43*61) = 403*38*1723*44*62 := by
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
  rw [ds_append (by decide : Nat.Prime 61) (by decide),
    ds_append (by decide : Nat.Prime 43) (by decide),
    ds_mul (by decide : Nat.Coprime (225*37) (41^2)), h₁,
    ds_append (by decide : Nat.Prime 37) (by decide), h]

private lemma base2_coprime {p : ℕ} (hp : p.Prime) (h : 69 ≤ p) :
    Nat.Coprime (225*37*41^2*43*61) p := by
  rw [show 225 = 9*25 by decide]
  repeat rw [Nat.coprime_mul_iff_left]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, Nat.Coprime.pow_left 2 ?_⟩, ?_⟩, ?_⟩ <;>
    exact (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm

theorem repeated41 (n x y z w : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h1 : 69 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w)
    (he : n = 225*37*41^2*43*61*x*y*z*w) (hb : n < 10^21) : GoodSigma n := by
  let T := 225*37*41^2*43*61*x*y*z*w
  have aux {a p : ℕ} (ha : 0 < a) (hap : a < p) (hp : p.Prime) : a.Coprime p :=
    (Nat.coprime_of_lt_prime ha.ne' hap hp).symm
  have hs : ds T = 403*38*1723*44*62*(x+1)*(y+1)*(z+1)*(w+1) := by
    unfold T
    rw [ds_append hw (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨Nat.coprime_mul_iff_left.mpr ⟨base2_coprime hw (by omega), aux hx.pos (by omega) hw⟩,
            aux hy.pos (by omega) hw⟩, aux hz.pos h4 hw⟩),
        ds_append hz (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
          ⟨base2_coprime hz (by omega), aux hx.pos (by omega) hz⟩, aux hy.pos h3 hz⟩),
        ds_append hy (Nat.coprime_mul_iff_left.mpr ⟨base2_coprime hy (by omega), aux hx.pos h2 hy⟩),
        ds_append hx (base2_coprime hx h1), ds2_initial]
  have eq : n = 36707114475*(x*y*z*w) := by rw [he]; ring
  have es : (∑ d ∈ n.divisors, d) = 71981068016*((x+1)*(y+1)*(z+1)*(w+1)) := by
    change ds n = _
    rw [show n = T from he, hs]
    ring
  have hq : x*y*z*w ≤ 27242675277 := by omega
  have h2x : 2 ∣ x+1 := by have := hx.eq_two_or_odd; omega
  have hv : 2 ∣ (x+1)*(y+1)*(z+1)*(w+1) :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h2x _) _) _
  have g := gap (x*y*z*w) ((x+1)*(y+1)*(z+1)*(w+1)) hq hv
  unfold GoodSigma
  dsimp only
  rw [es]
  refine ⟨dvd_mul_of_dvd_left (by decide) _, ?_⟩
  rw [eq]
  exact g

theorem cubed5 (n Q : ℕ) (he : n = 225*37*41*43*61*Q*(41*5))
    (hc : Nat.Coprime 225 Q) : GoodSigma n := by
  have h3 : 3 ∣ n := by
    rw [he]
    repeat apply dvd_mul_of_dvd_left
    decide
  apply good12 n h3
  let R := 9*37*41*43*61*Q*41
  have eq : n = 5^3*R := by unfold R; rw [he]; ring
  have h5 : Nat.Coprime 5 R := by
    unfold R
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨by decide, hc.of_dvd_left (by decide)⟩, by decide⟩
  rw [eq, (h5.pow_left 3).sum_divisors_mul,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
  exact dvd_mul_of_dvd_left (by decide) _

end OddBlock

namespace OddBlock

/-- Two primes have exact exponent one. The prime 41 gives
a divisor 6 of the divisor sum, while the larger prime gives another 2. -/
theorem congruences (n x y z w L : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (h1 : 69 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w)
    (heq : n = 225*37*41*43*61*x*y*z*w*L) (hp : 0 < n) (hs : n < 10^21)
    (hbad : ¬ 41 ∣ L) :
    12 ∣ ∑ d ∈ n.divisors, d := by
  have notAll : ¬ (x ∣ L ∧ y ∣ L ∧ z ∣ L) := by
    rintro ⟨hxL, hyL, hzL⟩
    have hL : 0 < L := Nat.pos_of_ne_zero fun e => by simp [heq, e] at hp
    have hxy := (Nat.coprime_primes hx hy).mpr h2.ne
    have hxyz : Nat.Coprime (x*y) z := Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes hx hz).mpr (by omega), (Nat.coprime_primes hy hz).mpr (by omega)⟩
    have hl := Nat.le_of_dvd hL (hxyz.mul_dvd_of_dvd_of_dvd
      (hxy.mul_dvd_of_dvd_of_dvd hxL hyL) hzL)
    have hy' : 69 ≤ y := h1.trans h2.le
    have hz' : 69 ≤ z := hy'.trans h3.le
    have hw' : 69 ≤ w := hz'.trans h4.le
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*37*41*43*61*69*69*69*69*(69*69*69) := by decide
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hy') hz') hw')
        ((Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz').trans hl)
  obtain ⟨q,t,r,hq,ht,hr,hqlo,htlo,hrlo,hqw,hqt,hqr,hqL,hxyz⟩ :
      ∃ q t r : ℕ, q.Prime ∧ t.Prime ∧ r.Prime ∧ 69 ≤ q ∧ 69 ≤ t ∧ 69 ≤ r ∧
        q < w ∧ q ≠ t ∧ q ≠ r ∧ ¬ q ∣ L ∧ x*y*z = q*t*r := by
    by_cases h : x ∣ L
    · by_cases h' : y ∣ L
      · exact ⟨z,x,y,hz,hx,hy,by omega,h1,by omega,h4,by omega,by omega,
          fun he => notAll ⟨h,h',he⟩, by ac_rfl⟩
      · exact ⟨y,x,z,hy,hx,hz,by omega,h1,by omega,by omega,by omega,by omega,h',by ac_rfl⟩
    · exact ⟨x,y,z,hx,hy,hz,h1,by omega,by omega,by omega,by omega,by omega,h,rfl⟩
  let M := 225*37*41*43*61*t*r*w*L
  have hqM : q.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 61) : q.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) hq
    unfold M
    rw [show 225 = 15 * 15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 37 (by decide) (by decide)⟩, small 41 (by decide) (by decide)⟩,
      small 43 (by decide) (by decide)⟩, small 61 (by decide) (by decide)⟩,
      (Nat.coprime_primes hq ht).mpr hqt⟩, (Nat.coprime_primes hq hr).mpr hqr⟩,
      (Nat.coprime_primes hq hw).mpr hqw.ne⟩, hq.coprime_iff_not_dvd.mpr hqL⟩
  have h6 : 6 ∣ ∑ d ∈ M.divisors, d := by
    obtain ⟨p, R, hpr, hps, h6p, hcp, hpL, hR⟩ :
        ∃ p R : ℕ, p.Prime ∧ p ≤ 61 ∧ 6 ∣ p+1 ∧ p.Coprime R ∧ ¬ p ∣ L ∧
          225*37*41*43*61 = p*R := by
      exact ⟨41, 225*37*43*61, by decide, by decide, by decide, by decide, hbad, by decide⟩
    have hm : M = p*(R*t*r*w*L) := by unfold M; rw [hR]; ac_rfl
    rw [hm]
    apply h6p.trans
    apply sigma_dvd p _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨hcp, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hr).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hw).mpr (by omega)⟩, hpr.coprime_iff_not_dvd.mpr hpL⟩
  have hn : n = q*M := by
    have e : 225*37*41*43*61*x*y*z = 225*37*41*43*61*(x*y*z) := by ac_rfl
    rw [heq, e, hxyz]
    unfold M
    ac_rfl
  have h12 : 12 ∣ ∑ d ∈ n.divisors, d := by
    have hq2 : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
    rw [hn, hqM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hq, add_comm 1]
    exact Nat.mul_dvd_mul hq2 h6
  exact h12

end OddBlock

-- Original target for isolated testing.

namespace OddBlock

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w L v : ℕ, x.Prime → y.Prime → z.Prime → w.Prime →
  69 ≤ x → x < y → y < z → z < w →
  m = 37*41*43*61*x*y*z*w*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → 37 ≤ p ∧ p ≤ w) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3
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
  obtain rfl : 37 = c := hc.2.1
  obtain rfl : 41 = d := hd.2.1
  obtain rfl : 43 = e := he.2.1
  obtain rfl : 61 = f := hf.2.1
  obtain ⟨⟨x,i⟩,⟨y,j⟩,⟨z,k⟩,⟨w,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,_⟩ := hys
  let m := 37^c' * (41^d' * (43^e' * (61^f' * (x^i * (y^j * (z^k * w^l))))))
  let L := 37^(c'-1) * 41^(d'-1) * 43^(e'-1) * 61^(f'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1)
  have hfac : m = 37*41*43*61*x*y*z*w*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 37 c' hc.2.2.1, splitpow 41 d' hd.2.2.1,
      splitpow 43 e' he.2.2.1, splitpow 61 f' hf.2.2.1,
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
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 61)).mp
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
  have bpow : 5 ^ b' = 5^2 * 5^(b'-2) := by rw [← pow_add, show 2+(b'-2)=b' by omega]
  rw [bpow, Nat.mul_assoc (5^2) (5^(b'-2)),
      ← Nat.mul_assoc (3^2) (5^2), show 3^2*5^2 = 225 by decide]
  exact h m x y z w L (b'-2) hxp hyp hzp hwp hx (by omega) (by omega) (by omega)
    hfac hpos hcop hsupport

end OddBlock

namespace OddBlock

theorem discharge : BlockStatement := by
  intro m x y z w L v hx hy hz hw h1 h2 h3 h4 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*37*41*43*61*x*y*z*w*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! q
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hsize : 225*37*41*43*61*69*69*69*w*(5^v*L) ≤ 225*(5^v*m) := by
    rw [heq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ h1) (by omega : 69 ≤ y)) (by omega : 69 ≤ z)))
  have hw' : w ≤ 37*41*43*61 := by
    have := Nat.le_mul_of_pos_right (225*37*41*43*61*69*69*69*w) hL
    omega
  have hb : 37*41*43*61 ∣ m := by
    refine ⟨x*y*z*w*L, ?_⟩
    rw [he]; ac_rfl
  have h3n : 3 ∣ 225*(5^v*m) := dvd_mul_of_dvd_left (by decide) _
  refine no_weird m v hm hc hb (fun p prime dvd => (hp p prime dvd).2.trans hw') ?_ hweird hd
  by_cases h41 : 41 ∣ 5^v*L
  · obtain ⟨t, ht⟩ := h41
    rw [ht] at heq hL
    by_cases h25 : 25 ≤ t
    · have hbig := Nat.mul_le_mul_left (225*37*41*43*61*x*y*z*w)
        (show 1025 ≤ 41*t by omega)
      rw [← heq, mul_comm _ 1025] at hbig
      exact (small_case _ x y z w hx hy hz hw h1 h2 h3 h4
        ⟨41*t, heq⟩ hbig hs hd).elim
    have hLm : L ∣ m := he.symm ▸ dvd_mul_left L (37*41*43*61*x*y*z*w)
    have htL : t ∣ 5^v*L := by rw [ht]; exact dvd_mul_left _ _
    have hsupp : ∀ p ∈ Finset.Icc 2 24, Nat.Prime p → p ∣ t → p = 5 := by
      intro p hpp hpr hpt
      rcases hpr.dvd_mul.mp (hpt.trans htL) with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 5)).mp (hpr.dvd_of_dvd_pow h)
      have := (hp p hpr (h.trans hLm)).1
      have := (Finset.mem_Icc.mp hpp).2
      omega
    have small : ∀ t ∈ Finset.Icc 1 24, (∀ p ∈ Finset.Icc 2 24,
        Nat.Prime p → p ∣ t → p = 5) → t = 1 ∨ t = 5 := by decide +kernel
    have hQ : x*y*z*w ∣ m := by
      refine ⟨37*41*43*61*L, ?_⟩
      rw [he]; ac_rfl
    rcases small t (Finset.mem_Icc.mpr (by omega)) hsupp with rfl|rfl
    · exact repeated41 _ x y z w hx hy hz hw h1 h2 h3 h4
        (by rw [heq, mul_one, pow_two]; ac_rfl) hs
    · exact cubed5 _ (x*y*z*w) (by rw [heq]; ac_rfl) (hc.of_dvd_right hQ)
  exact good12 _ h3n (congruences _ x y z w (5^v*L) hx hy hz hw h1 h2 h3 h4 heq hn hs h41)

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := OddBlock.wrap OddBlock.discharge
