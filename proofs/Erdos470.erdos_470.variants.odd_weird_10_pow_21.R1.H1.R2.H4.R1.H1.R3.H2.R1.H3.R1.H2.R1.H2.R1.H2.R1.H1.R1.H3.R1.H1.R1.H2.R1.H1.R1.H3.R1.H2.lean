import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The six-prime tail after 31 and 37. A subset-sum proof handles all
but two potential excesses. The first four exponents force one
of four coprime coefficient pairs. The parity of the number of
tail powers rules out two simultaneous squares, leaving a
five-prime linear equation with checked congruence certificates.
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
lemma seedBase {m b : ℕ} (hb : b=37 ∨ b=41) (da : 31 ∣ m) (db : b ∣ m) :
    Fills (pool m b) (110+178*b) := by
  have h0 := seed
  have h1 := h0.addOne (d := 1*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h2 := h1.addOne (d := 1*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h3 := h2.addOne (d := 3*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h4 := h3.addOne (d := 3*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h5 := h4.addOne (d := 5*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h6 := h5.addOne (d := 5*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h7 := h6.addOne (d := 9*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h8 := h7.addOne (d := 9*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h9 := h8.addOne (d := 15*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h10 := h9.addOne (d := 15*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h11 := h10.addOne (d := 25*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h12 := h11.addOne (d := 25*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h13 := h12.addOne (d := 45*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h14 := h13.addOne (d := 45*b) (by rcases hb with rfl|rfl <;> decide) (by omega)
  have h15 := h14.addOne (d := 75*31) (by rcases hb with rfl|rfl <;> decide) (by omega)
  refine h15.enlarge ?_ (by omega)
  intro d hd
  simp only [Set.mem_insert_iff] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨31,da,by omega,75,by decide,rfl⟩
  · exact ⟨b,db,by omega,45,by decide,rfl⟩
  · exact ⟨31,da,by omega,45,by decide,rfl⟩
  · exact ⟨b,db,by omega,25,by decide,rfl⟩
  · exact ⟨31,da,by omega,25,by decide,rfl⟩
  · exact ⟨b,db,by omega,15,by decide,rfl⟩
  · exact ⟨31,da,by omega,15,by decide,rfl⟩
  · exact ⟨b,db,by omega,9,by decide,rfl⟩
  · exact ⟨31,da,by omega,9,by decide,rfl⟩
  · exact ⟨b,db,by omega,5,by decide,rfl⟩
  · exact ⟨31,da,by omega,5,by decide,rfl⟩
  · exact ⟨b,db,by omega,3,by decide,rfl⟩
  · exact ⟨31,da,by omega,3,by decide,rfl⟩
  · exact ⟨b,db,by omega,1,by decide,rfl⟩
  · exact ⟨31,da,by omega,1,by decide,rfl⟩
  · exact seedToPool (by omega : 1 ≤ b) hd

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

lemma start_dense (hu : r.a ≤ 61) : Dense r.b (r.a*r.b) := by
  intro i hi hj
  exact ⟨r.b, dvd_mul_left _ _, le_rfl, hi, hj.trans (Nat.mul_le_mul_right _ (by omega))⟩

set_option maxHeartbeats 1800000 in
lemma tail_dense (hb : r.n < 10^21) (la : r.a ≤ 61) (lb : r.b ≤ 71) :
    Dense r.b r.m := by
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
  have lim : r.b ≤ 80 := by omega
  have hb0 : r.b ≤ r.a*r.b := Nat.le_mul_of_pos_left _ r.ap.pos
  have pre2 := Nat.mul_le_mul h0 (by omega : 31 ≤ r.b)
  have pre3 := Nat.mul_le_mul pre2 (by omega : 31 ≤ r.x)
  have pre4 := Nat.mul_le_mul pre3 (by omega : 31 ≤ r.y)
  have pre5 := Nat.mul_le_mul pre4 (by omega : 31 ≤ r.z)
  have pre6 := Nat.mul_le_mul pre5 (by omega : 31 ≤ r.w)
  have hb1 := hb0.trans (Nat.le_mul_of_pos_right _ r.xp.pos)
  have hb2 := hb1.trans (Nat.le_mul_of_pos_right _ r.yp.pos)
  have hb3 := hb2.trans (Nat.le_mul_of_pos_right _ r.zp.pos)
  have dx := dense_mul lim _ _ hb0 r.xp.pos (upx.trans pre2) (r.start_dense la)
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

def Zones (A B : ℕ) : Prop := (A=12346048 ∧ B=6451875) ∨
  (A=308746048 ∧ B=161296875) ∨
  (A=559795808 ∧ B=293124375) ∨
  (A=13999195808 ∧ B=7328109375)

namespace Linear

abbrev Test (B C K : ℕ) : Prop :=
  ∀ e ∈ [1,11], Nat.gcd C B ∣ e →
    C ∣ 1+K*B ∧ 10^21 ≤ B*C ∧
      let T := (K*e)%C
      B*T < 10^21 →
        ∀ y ∈ Finset.Icc 41 280, y ∣ T → ¬y+1 ∣ 2*((B*T+e)/C)

private def t11H : List ℕ := [72986991456349909933127549808541349747984809784934458813832819579692114369892698004860262920244573299669109067282554801400722744076020042509978880482854890469601468956937750121077013660854140390072360739947030754135775477504667636186896800760139576919531628521095692573587436995717290387273908541547132703635575480136916433499722923658018325137176835456705092432118624941875511697713396887915481994185084402386426839778562754442864119775600682007548512752257573361782713497423131657074887467230558651172189447813470798935345350469978488997696595986068594178729897645001267937810299840721430252389823945573615619031295706434615518624289518443530379238457065113637327295158811538631496684588009603476126507946138857896872117676509359383288029829892753340038435968790030691992000848197427860635450119801810881674200945162717419781419958905920804856100015348851305703455207378481950840677315112945103183976210874884301821295932318023139135529398660648726269751286497242602515334258770705422845080774353576437841973222225061649083586631039406686543488356339217196401162163256385412478570958117681566314213695638266702905426652245763983210956021546177649963460377900170366238188994181058427777167882246900678656,
    34250963031776079037288896385306832106461639172642169499215639638008245596127414372504670255625730874697408484375665840609254064812114225328719494849264556234261803253493803755464011413835784309770795951222165560654074242759903173288176564514873728940863904119187847705682760183053709972730320828862414483769439115183272454824943870334485140488228799589025293417153955019906556579234599728833335440397773127430613215796188023208120689989931670374057897502740413777123965254431573790584673111779537905811874204192829980502175696138053512971047278687784917525138175324619572502247134945894325]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t11 : ∀ j ∈ List.range 96, let p := 41+1*j
    161296875*p^1*41^5 < 10^21 → p%11 ≠ 0 →
      Test (161296875*p^1) (16*(308746048*(p+1))) (((t11H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t12H : List ℕ := [565583477210766487881710311642807289880839655323458135651790638007994410900147014243363862686299455192387647170123008695522302501964203777696215813180116095244929184402371709604127586614248368139423044397687147352317492126997966362494353022539795601197744099878097383943502657346772315139539863701112678297031699001254777976558293657216243356652552619412742467863496282838136648791693296777129541495301400218475412737025767708838970324304059853789704408942115269282183092038041276625296859004767141260241840465408063304725951693674319416851763863987562697396034137799116141531041716017557650309365213632259139873833324721659716701292581750345270279652570721912464225113616876998919346776738410587178619610265113338657119185084976951432895049105870346185233598264596789220151309767366740824008131980241897242558165179036997652367634189598351877781752934386636670902545054408743919535427942475245463236035649826471589366592905928334433474964260532053128194306763833716037866680047870283372772001968291060693322450319700568251591059323613950294609179806709283169667897289886495195202864913176265920992050986002820387229517718655675881180604203733888562694136616523714158741077888492535631411968104943776169984,
    18292660553745885365663908526279973618618498595646079875829941434039511982640333199839312538577919576829784665002807831475651524083317763292649464868264540575495878356098632468956731053672109255190744960919957104255662724255594767843707030151579479959136482744641429645888053677256632122108395594875905410907563630671410734839602997412258229762912698241340663067967040377084787860776248181037324479771416355322215069161532569270201249461584139398284984230333345266221718091927269214794010890021373929772043714142970693503986258110235123318502178644294650091036252783611048330489042040918897]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t12 : ∀ j ∈ List.range 96, let p := 41+1*j
    293124375*p^1*41^5 < 10^21 → p%11 ≠ 0 →
      Test (293124375*p^1) (16*(559795808*(p+1))) (((t12H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t13H : List ℕ := [10453488654840104030463550599069715872188858201606868493808157058092773928718828171609007666003871053086197675479758357135120320834829026768301843122289281751571417950880610948306942268327505820180847795824875822414804423377633015592905439326351737593480644036350580506492347582134999560252679003645210663121794519060633342744406829576094016541164938633884253362671025862717807129075338409261662211674817311715369361935461683524215705091821548595314009895764410052510847174690555613631868566077038725033077164690476241730066010710586999797070443125884326466299177990259623700618343537829937569343549794147083177132308611447202393209489810702678258615049269808551192859533914992775116492363295657555209833495643327945043245637993778424413523851122929591333029994390503781922833640204150206191804399394098306405116375529176214131569560381729896286426744430344752624349645651676171334992519191219427434165399618355365929571669073313100139405877156979166554466121749559396705660247462856765500919686118966980091359504080704449158290019410943403280775454602994203047368048175181276604515800765631716412283835640405429049192248415713106906677753773931175890984633577198701093424341191207392009302584946670646067200,
    1808654030822673032164428529367053561860703408653869874609602943920644353056206330667480779038871802974022887241207429674414032122026854628457075247290030274049762982698942897190504642230508767661312119712584156370649912037679093946456609084305058278471936134109457483322489059057734977979331482760819458632635354137646664641288831950742296747043592794351382658496967132302192433882555296318825170724869111302788468541864148592552875558844153860197585975791799269424880904499796535865100514541101291344148836524372629271932484823821249176516134293798143859399800087256206026837919562789800217]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t13 : ∀ j ∈ List.range 96, let p := 41+1*j
    7328109375*p^1*41^5 < 10^21 → p%11 ≠ 0 →
      Test (7328109375*p^1) (16*(13999195808*(p+1))) (((t13H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t20H : List ℕ := [1937701305440216780430591011379928027371385934381117384558731154331786900386783092820488522003406170671700481819363628489948296331943782834130053765563801827039351593548648344407883876618816408020288812170839341500596685047375839915457708411294168691972186787156157336392273689278329209238192298959293380096434553635169145189735346512057637472583660721405388183698836453769347479270529886620646556794840639154624814250030126224297260596988283722489644547387870526188187623801202100113771562472291855867470826061281520524899773078558035603565860412105212095097665258093166384541000006663633969870375796742813792714317672542007392130819694224356545128121320845682229514936879402724304345581166424985757827274520886944160775346685185878193886260087915526034581465460148302632580704113524529151763773543531056976693547331652371987148990611470666542970587829335165590295611261923168792630098674613755308345283613311177042420168809772252161977063543296926624983055842954909916313555271953651629795271191314587449067087079318712736966920062129333178518010813334515527284072202307970491864812292265221137079600021052771512599233281891440730053646740978442356661554365970174029725963061494065822885715237240284493779444068706624406171685,
    153733985098296089425524275428345788828385006888104109196862246664444027813524588424004761970624727795753038285953528107634869317106622410035717498614122899387535509174320331963720137175865196902173586072369823992701423576732208246587920362263592273559604118012368196230406568802883912549745599597356159394967284038797863505567609073145583200594177859266653246036875190012776822103677230313446946474155221584165741240050758112369250838701453357556441501792623740334436193551297883127460738962999781859684113851591203301841790451850718022791036928139381728920864628326763513143622095042956701415306347053154869956406686059579804635691318208565228362603767538587689494358396507903576107714004604216776234983613152188962771737816153624301430697142616446526251838066521772628617608967219174138929036574230707513539499689488183703056460906600538676461659773699363757001201820912819373964486295807550229919994942829220894005011501529299706792271040877421471875320574972820249224500957560708086111592083912733901497885787991497519863543598876826669255371619004673975718414383304902909431700265082203483942939075468662385389180718763078794203035681172978799286790889009999377262124186557674809208967012400105249058085,
    32018425003704503668863444372563947505149227488029141355963371883048807474710184883316565029999897503461420502941753418098009855259549822206630748877163444405512827257530275845932469981630476567937202576206659073788724036979981837690175113484227783593399243789108775200752182160895874821828877031383810594037609958115722110706997238929212096759932436770906896441248004768644468752943533036820577488986348032838923003243529502024321235204713763197419916753940862239360094746617782729314987594557912051225885596571910073025963746208999872951296850957267623566235376075036325848067336775305394774727244318333482484101419917321976322670823150009572131410042097528256844626803393970414142917024752724767811724767244424673588662638674857421342313459962895561668987576421854977868615252439706807684468230609057562905609724037370656914731065985484949407278149496004229428552210063013141098241836807716069631110312475964027426332556641519671617854371699985570102153701406789577845496337103872187391004077405093512613088302308553514487138256044177824111972045234483309856880687770969662983777462076907582482531618531725861]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t20 : ∀ j ∈ List.range 186, let p := 41+6*j
    6451875*p^2*41^5 < 10^21 → p%11 ≠ 0 →
      Test (6451875*p^2) (16*(12346048*(p*p+p+1))) (((t20H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t21H : List ℕ := [316488500161118261690321411143392268334174306092413341473543177358219958774318002000466343786517909204707685788250449626965566843779301209472521774318695340621215438913549957816759697106775329197288453704425649602072206045685261462504482688972168775986802586089411297804667193203650918182816468024715921314142692768417421015719702269407142908666956852533528418740667792212479040453694466121584716345555499080959301382109218225490016880869894237694228182386555623222901338028967680439567852885547933352001372838258758488791323462071299649869177020885968682479106041416848380469181510695870027392786990465077757421]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t21 : ∀ j ∈ List.range 32, let p := 41+6*j
    161296875*p^2*41^5 < 10^21 → p%11 ≠ 0 →
      Test (161296875*p^2) (16*(308746048*(p*p+p+1))) (((t21H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t22H : List ℕ := [27811206207439314633767030658275086503644212437795144742700948441048822862400279801678126212459254652527506742403210940708648662630374605385021966646177626441074606419110130530582940797438553618301626582761218986324112484753366725729744702627059891731130220808930146300807267591690367460534129415901500815208955946423332521019502170739897867682911423904516700430218116992097604598525144493617440076820643661421701658697]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t22 : ∀ j ∈ List.range 22, let p := 41+6*j
    293124375*p^2*41^5 < 10^21 → p%11 ≠ 0 →
      Test (293124375*p^2) (16*(559795808*(p*p+p+1))) (((t22H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t23H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t23 : ∀ j ∈ List.range 1, let p := 41+6*j
    7328109375*p^2*41^5 < 10^21 → p%11 ≠ 0 →
      Test (7328109375*p^2) (16*(13999195808*(p*p+p+1))) (((t23H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t30H : List ℕ := [2422106071858986823203996536729144766358809635600652627486070786691191502088905463623980540963634498580357369987714707286999706775629806921527146659806590337103411287111957799212462395994150118735913918600254793372968767546486807837884808585157234126352852873276860364192930874668641178736312679339232275025574067976902380186191547902093565532492576001349254164764830095492688156668826183167074850650782194502612864390149171355375599024164941260414242762776261795048103161077895917503941974444624619507254456620389995221438406376328421396996286700990946646960005323285987947208176708988711336255636265511840885421751184745375488641718853412151495507324127424992864752112050866213518315394644958934934628745778476761449797623996539008818491902956141765712428665063199912481882808833371314101813488428928874592705097374843680891001594737156804990450169089974337536]
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t30 : ∀ j ∈ List.range 70, let p := 41+1*j
    6451875*p^3*41^5 < 10^21 → p%11 ≠ 0 →
      Test (6451875*p^3) (16*(12346048*(p^3+p^2+p+1))) (((t30H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t31H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t31 : ∀ j ∈ List.range 1, let p := 41+1*j
    161296875*p^3*41^5 < 10^21 → p%11 ≠ 0 →
      Test (161296875*p^3) (16*(308746048*(p^3+p^2+p+1))) (((t31H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t32H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t32 : ∀ j ∈ List.range 1, let p := 41+1*j
    293124375*p^3*41^5 < 10^21 → p%11 ≠ 0 →
      Test (293124375*p^3) (16*(559795808*(p^3+p^2+p+1))) (((t32H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

private def t33H : List ℕ := []
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3600 in
private theorem t33 : ∀ j ∈ List.range 1, let p := 41+1*j
    7328109375*p^3*41^5 < 10^21 → p%11 ≠ 0 →
      Test (7328109375*p^3) (16*(13999195808*(p^3+p^2+p+1))) (((t33H.getD (j/64) 0) >>> (64*(j%64)))%(2^64)) := by
  decide +kernel

set_option maxHeartbeats 1700000 in
theorem row1 (A B p : ℕ) (hz : Zones A B) (hp : p.Prime) (hl : 41 ≤ p)
    (hA : A ≠ 12346048)
    (hb : B*p^1*41^5 < 10^21) (hu : p ≤ 136) :
    ∃ K : ℕ, Test (B*p^1) (16*(A*(p+1))) K := by
  have h11 : p%11 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · omega
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t11 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t12 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 136 := by
      exact hu
    have h := t13 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩

set_option maxHeartbeats 1700000 in
theorem row2 (A B p : ℕ) (hz : Zones A B) (hp : p.Prime) (hl : 41 ≤ p)
    (ha : ¬3 ∣ p*p+p+1)
    (hb : B*p^2*41^5 < 10^21) :
    ∃ K : ℕ, Test (B*p^2) (16*(A*(p*p+p+1))) K := by
  have hu : p ≤ 1156 := by
    by_contra! h
    apply hb.not_ge
    have b : 6451875 ≤ B := by unfold Zones at hz;omega
    exact le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul b (Nat.pow_le_pow_left h 2)))
  have h11 : p%11 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  have h6 : 41+6*((p-41)/6) = p := by
    have h3 : p%3 ≠ 1 := by
      intro hh
      apply ha
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod,hh] <;> decide
    have h0 : p%3 ≠ 0 := by
      intro hh
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero hh)
      omega
    have := hp.eq_two_or_odd
    omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hlp : p ≤ 1156 := by
      exact hu
    have h := t20 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 231 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 161296875 (Nat.pow_le_pow_left h 2))))
    have h := t21 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 171 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 293124375 (Nat.pow_le_pow_left h 2))))
    have h := t22 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 7328109375 (Nat.pow_le_pow_left h 2))))
    have h := t23 ((p-41)/6) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [h6] at h
    exact ⟨_,h hb h11⟩

set_option maxHeartbeats 1700000 in
theorem row3 (A B p : ℕ) (hz : Zones A B) (hp : p.Prime) (hl : 41 ≤ p)
    (hb : B*p^3*41^5 < 10^21) :
    ∃ K : ℕ, Test (B*p^3) (16*(A*(p^3+p^2+p+1))) K := by
  have hu : p ≤ 110 := by
    by_contra! h
    apply hb.not_ge
    have b : 6451875 ≤ B := by unfold Zones at hz;omega
    exact le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul b (Nat.pow_le_pow_left h 3)))
  have h11 : p%11 ≠ 0 := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hh)
    omega
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hlp : p ≤ 110 := by
      exact hu
    have h := t30 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 161296875 (Nat.pow_le_pow_left h 3))))
    have h := t31 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 293124375 (Nat.pow_le_pow_left h 3))))
    have h := t32 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩
  · have hlp : p ≤ 41 := by
      by_contra! h
      exact hb.not_ge (le_trans (by decide) (Nat.mul_le_mul_right (41^5) (Nat.mul_le_mul_left 7328109375 (Nat.pow_le_pow_left h 3))))
    have h := t33 (p-41) (List.mem_range.mpr (by omega))
    dsimp only at h
    rw [one_mul, Nat.add_sub_of_le hl] at h
    exact ⟨_,h hb h11⟩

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
    (dy : y ∣ T) (dy' : y+1 ∣ 2*U) : False := by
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
  have no := test hb y (Finset.mem_Icc.mpr ⟨hy,hy'⟩) dy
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
    (hk : k ≤ 2) (hx : k = 0 → A ≠ 12346048 ∧ p < y)
    (hE : E = 2 ∨ E = 22) (hb : B*pp p k*(y*z*w*u*q) < 10^21)
    (he : A*ds (pp p k)*((y+1)*(z+1)*(w+1)*(u+1)*(q+1)) =
      2*(B*pp p k*(y*z*w*u*q))+E) : False := by
  let W := (y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  let T := y*z*w*u*q
  let C := A*ds (pp p k)
  let D := B*pp p k
  have b : 6451875 ≤ B := by unfold Zones at hzone;omega
  have sm (h : k=0) : 161296875 ≤ B := by
    have := (hx h).1
    unfold Zones at hzone
    omega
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
        have db : 3 ∣ B := by unfold Zones at hzone;omega
        have dn := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (pp p 1)) (y*z*w*u*q)
        omega
      exact Linear.row2 A B p hzone hp hp0 h3 hi
    · rw [h,cube p hp]
      rw [h] at hi
      exact Linear.row3 A B p hzone hp hp0 hi
  have c : 0 < 16*C := by
    have : 0 < A := by unfold Zones at hzone; omega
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
  exact Linear.eliminate D _ T U e y ct hel he' hb c h0 yu ⟨z*w*u*q, by unfold T; ac_rfl⟩ hyU

end OddBlock

namespace OddBlock

def geom (p e : ℕ) := ∑ i ∈ Finset.range (e+1), p^i
def coeff (b v c d : ℕ) := 13*geom 5 (v+2)*geom 31 (c+1)*geom b (d+1)
def w0 (b v c d : ℕ) := 5^v*31^c*b^d
def fixed (b v c d : ℕ) := 225*31*b*w0 b v c d

set_option maxHeartbeats 3400000 in
lemma enumerate :
    ∀ b ∈ [37,41], ∀ v ∈ Finset.range 8, ∀ c ∈ Finset.range 4, ∀ d ∈ Finset.range 4,
    w0 b v c d < 246000 →
    let A := coeff b v c d
    3 ∣ A ∨ 5 ∣ A ∨ 31 ∣ A ∨ b ∣ A ∨
      (25 ≤ w0 b v c d ∧ (A ≠ 12346048 → 625 ≤ w0 b v c d) ∧ Zones A (fixed b v c d)) := by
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
lemma zone (ha : r.a=31) (hb : r.b=37 ∨ r.b=41) (hs : r.n < 10^21)
    (E : ℕ) (hE : E=2 ∨ E=22) (he : r.sig = 2*r.n+E) :
    Zones r.sumfront r.front ∧ r.cnt ≤ 2 ∧
      (r.cnt=2 → r.sumfront=12346048) := by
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
  have cases := enumerate r.b (by simp;omega) r.v (Finset.mem_range.mpr hv)
    r.c (Finset.mem_range.mpr (by omega)) r.d (Finset.mem_range.mpr (by omega)) lw
  dsimp only at cases
  rw [← r.sumsimple ha,← r.simple ha] at cases
  have hd := r.sig_dvd
  rw [he] at hd
  rcases cases with h|h|h|h|⟨low,high,hz⟩
  · have := h.trans hd;omega
  · have := h.trans hd;omega
  · have := h.trans hd;omega
  · have := h.trans hd;rcases hb with h|h <;> rw [h] at this d2 <;> omega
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
    r.sumfront ≠ 12346048 := by
  intro ha
  have h3 : 3 ∣ r.n := by rw [r.expand];exact dvd_mul_of_dvd_left (by decide) _
  have h11 := r.not11
  have hsig : 11 ∣ r.sig := dvd_trans (by rw [ha];decide : 11 ∣ r.sumfront) r.sig_dvd
  obtain ⟨_,lx,ly,lz,lw,lu,lq⟩ := r.lower
  have h0 : Color r.sumfront 0 := by rw [ha];unfold Color Res;decide
  have hc := (Color.mul (Color.mul (Color.mul (Color.mul (Color.mul (Color.mul h0 (colorPow _ r.i r.xp (by omega) hi)) (colorPow _ r.j r.yp (by omega) hj)) (colorPow _ r.k r.zp (by omega) hk)) (colorPow _ r.l r.wp (by omega) hl)) (colorPow _ r.t r.up (by omega) ht)) (colorPow _ r.g r.qp (by omega) hg))
  unfold Color at hc
  have hmod : (0+(r.i+1)+(r.j+1)+(r.k+1)+(r.l+1)+(r.t+1)+(r.g+1))%2+1=1 := by unfold cnt at hpar;omega
  rw [hmod] at hc
  change Res r.sig 1 at hc
  unfold Res at hc
  clear * - h3 h11 hsig he hE hc
  omega

set_option maxHeartbeats 4200000 in
lemma no_gap (ha : r.a=31) (hb : r.b=37 ∨ r.b=41) (hs : r.n < 10^21) (E : ℕ)
    (hE : E=2 ∨ E=22) : r.sig ≠ 2*r.n+E := by
  intro he
  obtain ⟨hzones,hcnt,htwo⟩ := r.zone ha hb hs E hE he
  have constraint : r.cnt = 2 → r.i=2 ∨ r.j=2 ∨ r.k=2 ∨ r.l=2 ∨ r.t=2 ∨ r.g=2 := by
    intro h
    by_contra h1
    exact r.uneven E hE he (Or.inr h) (by unfold cnt at h;omega) (by unfold cnt at h;omega)
      (by unfold cnt at h;omega) (by unfold cnt at h;omega) (by unfold cnt at h;omega)
      (by unfold cnt at h;omega) (htwo h)
  have hzero : r.cnt = 0 → r.sumfront ≠ 12346048 := by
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

theorem close (ha : r.a=31) (hb : r.b=37 ∨ r.b=41) (hs : r.n < 10^21)
    (hw : r.n.Weird) (hd : ∀ d ∈ r.n.properDivisors, d.Deficient) : False := by
  have hsig : GoodSigma r.n := by
    change 4 ∣ ds r.n ∧ ds r.n ≠ 2*r.n+2 ∧ ds r.n ≠ 2*r.n+22
    rw [ds_eq]
    exact ⟨r.four (r.size hs),r.no_gap ha hb hs 2 (Or.inl rfl),r.no_gap ha hb hs 22 (Or.inr rfl)⟩
  have da : 31 ∣ r.m := by
    rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.b*r.x*r.y*r.z*r.w*r.u*r.q, by unfold P;rw [ha];ac_rfl⟩ _
  have db : r.b ∣ r.m := by
    rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.a*r.x*r.y*r.z*r.w*r.u*r.q, by unfold P; ac_rfl⟩ _
  have seed := seedBase hb da db
  rw [expand] at hw hsig hd
  exact no_weird r.b r.m r.v (by omega) seed r.mpos r.cop225 db
    (r.tail_dense hs (by omega) (by omega)) hsig hw hd

end Row
end OddBlock


namespace OddBlock
set_option maxHeartbeats 2100000 in
theorem wrap : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨s,s'⟩,xs,hsa,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨f,f'⟩,xs,hf,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨a,c⟩,xs,ha,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain ⟨⟨b,d⟩,xs,hb,h₄,rfl⟩ := List.forall₂_cons_left_iff.mp h₃
  obtain rfl := List.forall₂_nil_left_iff.mp h₄
  obtain rfl : 3 = s := hsa.2.1
  obtain rfl : 2 = s' := hsa.2.2.2 rfl
  obtain rfl : 5 = f := hf.2.1
  have fx : 2 ≤ f' := hf.2.2.1
  obtain rfl : 31 = a := ha.2.1
  obtain rfl : 37 = b := hb.2.1
  have hc : 1 ≤ c := ha.2.2.1
  have hd : 1 ≤ d := hb.2.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,g⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨h2,_,hxp,_,hi,h3,_,hyp,_,hj,h4,_,hzp,_,hk,h5,_,hwp,_,hl,h6,_,hup,_,ht,h7,_,hqp,_,hg,_⟩ := hys
  let r : Row := ⟨31,37,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,f'-2,
    ha.1,hb.1,hxp,hyp,hzp,hwp,hup,hqp,le_rfl,by decide,by omega,by omega,by omega,
    by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^f' * (31^c * (37^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,base,pp,r, Nat.sub_add_cancel fx, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide]
    ac_rfl
  rw [fm]
  exact r.close rfl (Or.inl rfl)

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := OddBlock.wrap
