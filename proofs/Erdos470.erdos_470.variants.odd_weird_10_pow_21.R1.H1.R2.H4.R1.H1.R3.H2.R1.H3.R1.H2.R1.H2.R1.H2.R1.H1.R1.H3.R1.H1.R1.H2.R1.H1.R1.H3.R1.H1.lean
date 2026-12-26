import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The complete ten-prime branch with 3 squared, 5 of exponent at least two, and all remaining primes at least 33.
Use interval subset sums and multiplicativity of divisor sums.
After eliminating small exceptional excesses by modular certificates
and abundancy bounds, the other excesses yield pseudoperfectness.
-/

-- Branch module MC
namespace CommonD
open Finset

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

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

end CommonD

open CommonD

namespace StandardD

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

end StandardD


-- Branch module N41
open CommonD
namespace P41
open StandardD

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 41 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 41 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_base : Dense (37*41) := by
  intro x hx hm
  exact ⟨41, by decide, by decide, hx, by omega⟩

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

end P41

namespace P41
open StandardD

set_option maxHeartbeats 2200000 in
lemma seedBase {m : ℕ} (h37 : 37 ∣ m) (h41 : 41 ∣ m) :
    Fills (pool m 41) (110+178*41) := by
  have h0 := seed
  have h1 := h0.addOne (d := 37) (by decide) (by decide)
  have h2 := h1.addOne (d := 41) (by decide) (by decide)
  have h3 := h2.addOne (d := 111) (by decide) (by decide)
  have h4 := h3.addOne (d := 185) (by decide) (by decide)
  have h5 := h4.addOne (d := 333) (by decide) (by decide)
  have h6 := h5.addOne (d := 555) (by decide) (by decide)
  have h7 := h6.addOne (d := 925) (by decide) (by decide)
  have h8 := h7.addOne (d := 1665) (by decide) (by decide)
  have h9 := h8.addOne (d := 2775) (by decide) (by decide)
  have h10 := h9.addOne (d := 123) (by decide) (by decide)
  have h11 := h10.addOne (d := 205) (by decide) (by decide)
  have h12 := h11.addOne (d := 369) (by decide) (by decide)
  refine h12.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨41,h41,by decide,9,by decide,by decide⟩
  · exact ⟨41,h41,by decide,5,by decide,by decide⟩
  · exact ⟨41,h41,by decide,3,by decide,by decide⟩
  · exact ⟨37,h37,by decide,75,by decide,by decide⟩
  · exact ⟨37,h37,by decide,45,by decide,by decide⟩
  · exact ⟨37,h37,by decide,25,by decide,by decide⟩
  · exact ⟨37,h37,by decide,15,by decide,by decide⟩
  · exact ⟨37,h37,by decide,9,by decide,by decide⟩
  · exact ⟨37,h37,by decide,5,by decide,by decide⟩
  · exact ⟨37,h37,by decide,3,by decide,by decide⟩
  · exact ⟨41,h41,by decide,1,by decide,by decide⟩
  · exact ⟨37,h37,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 41) hd

end P41

namespace P41
open StandardD

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h37 : 37 ∣ m) (h41 : 41 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 41 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 41
    · subst d
      exact seedBase h37 h41
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 37*41 ∣ m)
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

end P41


namespace P41
open StandardD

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
  closes [(3, 2, true), (5, 2, false), (37, 1, false), (41, 1, false)] 43 6 (10 ^ 21)

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q L v : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  43 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 37*41*x*y*z*w*u*q*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p = 37 ∨ p = 41 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : Six := by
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
  obtain rfl : 41 = d := hd.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 37^c' * (41^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let L := 37^(c'-1) * 41^(d'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 37*41*x*y*z*w*u*q*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 37 c' hc.2.2.1, splitpow 41 d' hd.2.2.1,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 37 ∨ p = 41 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp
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

end P41

namespace P41
open StandardD

set_option maxHeartbeats 1200000 in
/-- At least one of the first four tail primes is a singleton. -/
theorem congruences (n x y z w u q L : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (heq : n = 225*37*41*x*y*z*w*u*q*L) (hp : 0 < n) (hs : n < 10^21)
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
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*37*41*43*43*43*43*43*43*(43*43*43*43) := by decide
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ h1) hy') hz') hw') hu') hq')
        ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz') hw').trans hl)
  obtain ⟨a,t,r,s,ha,ht,hr,sp,alo,tlo,rlo,slo,au,at',ar,as',aL,prod⟩ :
      ∃ a t r s : ℕ, a.Prime ∧ t.Prime ∧ r.Prime ∧ s.Prime ∧
        43 ≤ a ∧ 43 ≤ t ∧ 43 ≤ r ∧ 43 ≤ s ∧ a < u ∧ a ≠ t ∧ a ≠ r ∧ a ≠ s ∧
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
  let M := 225*37*41*t*r*s*u*q*L
  have haM : a.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 41) : a.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) ha
    unfold M
    rw [show 225 = 15*15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 37 (by decide) (by decide)⟩, small 41 (by decide) (by decide)⟩,
      (Nat.coprime_primes ha ht).mpr at'⟩, (Nat.coprime_primes ha hr).mpr ar⟩,
      (Nat.coprime_primes ha sp).mpr as'⟩, (Nat.coprime_primes ha hu).mpr au.ne⟩,
      (Nat.coprime_primes ha hq).mpr (by omega)⟩, ha.coprime_iff_not_dvd.mpr aL⟩
  have h6m : 6 ∣ ∑ d ∈ M.divisors, d := by
    have hm : M = 41*(225*37*t*r*s*u*q*L) := by unfold M; ac_rfl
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
    rw [heq, show 225*37*41*x*y*z*w = 225*37*41*(x*y*z*w) by ac_rfl, prod]
    unfold M
    ac_rfl
  have ha2 : 2 ∣ a+1 := by have := ha.eq_two_or_odd; omega
  rw [hn, haM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr ha, add_comm 1]
  exact Nat.mul_dvd_mul ha2 h6m

end P41

namespace P41
open StandardD

private theorem boundsSix (n L : ℕ) (x y z w u q : ℕ) (_hx : x.Prime) (_hy : y.Prime) (_hz : z.Prime) (_hw : w.Prime) (_hu : u.Prime) (_hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*41*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L) :
    x ≤ 37*41 ∧ y ≤ 37*41*x ∧ z ≤ 37*41*x*y ∧ q ≤ 37*41*x*y*z := by
  have h0b : x ≤ 1517 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*41*1517*1517*1517*1517*1517*1517*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1517 ≤ x)) (by omega : 1517 ≤ y)) (by omega : 1517 ≤ z)) (by omega : 1517 ≤ w)) (by omega : 1517 ≤ u)) (by omega : 1517 ≤ q)) hL
  have h1b : y ≤ 65231 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*41*43*65231*65231*65231*65231*65231*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ x)) (by omega : 65231 ≤ y)) (by omega : 65231 ≤ z)) (by omega : 65231 ≤ w)) (by omega : 65231 ≤ u)) (by omega : 65231 ≤ q)) hL
  have h2b : z ≤ 2804933 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*41*43*43*2804933*2804933*2804933*2804933*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ x)) (by omega : 43 ≤ y)) (by omega : 2804933 ≤ z)) (by omega : 2804933 ≤ w)) (by omega : 2804933 ≤ u)) (by omega : 2804933 ≤ q)) hL
  have h3b : q ≤ 120612119 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*41*43*43*43*43*43*120612119*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ x)) (by omega : 43 ≤ y)) (by omega : 43 ≤ z)) (by omega : 43 ≤ w)) (by omega : 43 ≤ u)) (by omega : 120612119 ≤ q)) hL
  have hby := Nat.mul_le_mul_left (37*41) h1
  have hbz := Nat.mul_le_mul hby (by omega : 43 ≤ y)
  have hbq := Nat.mul_le_mul hbz (by omega : 43 ≤ z)
  exact ⟨h0b, h1b.trans hby, h2b.trans hbz, h3b.trans hbq⟩

theorem blockDense (n m L : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*41*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 37*41*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) : Dense m := by
  obtain ⟨ax,ay,az,aq⟩ := boundsSix n L x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hb hL
  have hdx := dense_mul _ x (by decide) hx.pos ax dense_base
  have hdy := dense_mul _ y (by omega) hy.pos ay hdx
  have hdz := dense_mul _ z (by omega) hz.pos az hdy
  exact dense_of m _ (by omega : 41 ≤ 37*41*x*y*z) hdz hm (fun p pr d => (hp p pr d).trans aq)

end P41

namespace P41
open StandardD

def candidates : List ℕ := [43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,
  211,223,229,241,271,277]

set_option maxHeartbeats 2500000 in
theorem primeList : ∀ k ∈ List.range 236, Nat.Prime (k+43) → (k+43)%3 = 1 →
    k+43 ∈ candidates := by decide +kernel

set_option maxHeartbeats 6000000 in
/-- Check necessary divisibilities after writing j modulo the smallest prime p.
First filter the remainder r, then inspect j = r+p*(64*i+l). -/
theorem excludeOne : ∀ p ∈ candidates, p ≤ 203 →
    ∀ r ∈ List.range p, p ∣ 832135939+844352704*r →
    ∀ i ∈ List.range ((84628/p)/64+1), ∀ l ∈ List.range 64,
    let j := r+p*(64*i+l)
    let Q := 832135939+844352704*j
    let U := 13791844+13994325*j
    p+1 ∣ 2*U → Q%3 = 1 → j ≤ 84628 →
    ∀ y ∈ candidates, p < y → y ∣ Q → ¬y+1 ∣ 2*U := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem exclude25 : ∀ p ∈ candidates, p ≤ 203 →
    ∀ j ∈ List.range 134, p ∣ 8290510139+21272240704*j →
      ¬p+1 ∣ 2*(136351519+349858125*j) := by
  decide +kernel

end P41

namespace P41
open StandardD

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
    (hx' : x ≤ 203) (hp : 0 < x) (hxy : x < y) (hj : j ≤ 84628)
    (hxq : x ∣ 832135939+844352704*j) (hyq : y ∣ 832135939+844352704*j)
    (hxu : x+1 ∣ 2*(13791844+13994325*j)) (hyu : y+1 ∣ 2*(13791844+13994325*j))
    (h3 : (832135939+844352704*j)%3 = 1) : False := by
  have hr : x ∣ 832135939+844352704*(j%x) := by
    have e := (Nat.mod_add_div j x).symm
    rw [e, Nat.mul_add, Nat.mul_left_comm 844352704 x, ← Nat.add_assoc] at hxq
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
    (pairs : A = 26386022 ∧ B = 13994325 ∨ A = 664757522 ∧ B = 349858125)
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
  · obtain ⟨j, rfl, rfl⟩ := progression 13994325 844352704 832135939 13791844
      Q U (by decide) (by decide) hel
    have hj : j ≤ 84628 := by
      by_contra! h
      have := Nat.mul_le_mul_left 13994325
        (Nat.add_le_add_left (Nat.mul_le_mul_left 844352704 h) 832135939)
      exact (show ¬13994325*(832135939+844352704*84629) < 10^21 by decide)
        (lt_of_le_of_lt this hq)
    exact useOne x y j hx hy hx' hp hxy hj hxq hyq hxu hyu h3
  · obtain ⟨j, rfl, rfl⟩ := progression 349858125 21272240704 8290510139 136351519
      Q U (by decide) (by decide) hel
    have hj : j < 134 := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left 349858125
        (Nat.add_le_add_left (Nat.mul_le_mul_left 21272240704 h) 8290510139)
      exact (show ¬349858125*(8290510139+21272240704*134) < 10^21 by decide)
        (lt_of_le_of_lt this hq)
    exact exclude25 x hx hx' j (List.mem_range.mpr hj) hxq hxu

end P41

namespace P41
open StandardD

private lemma two_extra {p : ℕ} (hp : p.Prime) (h : 43 ≤ p) : 2 ∣ p+1 := by
  have := hp.eq_two_or_odd
  omega

private lemma mod3prime (p V : ℕ) (hp : p.Prime) (hl : 43 ≤ p) (hd : p+1 ∣ V)
    (hv : ¬3 ∣ V) : p%3 = 1 := by
  have h₁ : ¬3 ∣ p := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₂ : ¬3 ∣ p+1 := fun h => hv (h.trans hd)
  omega

private lemma within (p : ℕ) (hp : p.Prime) (hl : 43 ≤ p) (hh : p ≤ 278)
    (h : p%3 = 1) : p ∈ candidates := by
  have ht := primeList (p-43) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at ht
  exact ht hp h

set_option maxHeartbeats 1400000 in
theorem noGap (A B x y z w u q : ℕ)
    (pairs : A = 26386022 ∧ B = 13994325 ∨ A = 664757522 ∧ B = 349858125)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : B*(x*y*z*w*u*q) < 10^21) (e : ℕ) (he : e = 2 ∨ e = 22)
    (hs : A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) = 2*(B*(x*y*z*w*u*q))+e) : False := by
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have bmin : 13994325 ≤ B := by omega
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
    exact (show ¬43*279*279*279*279*279 ≤ 71457537251707 by decide) (this.trans hsmall)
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

end P41

namespace P41
open StandardD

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

lemma ds_seed (b d f : ℕ) :
    ds (9*5^b*37^d*41^f) = 13*ds (5^b)*ds (37^d)*ds (41^f) := by
  have h₁ : Nat.Coprime (9*5^b) (37^d) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 37).pow_left _⟩
  have h₂ : Nat.Coprime (9*5^b*37^d) (41^f) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide, (by decide : Nat.Coprime 5 41).pow_left _⟩,
      (by decide : Nat.Coprime 37 41).pow_left _⟩
  rw [ds_mul h₂, ds_mul h₁, ds_mul ((by decide : Nat.Coprime 9 5).pow_right b),
    show ds 9 = 13 by decide]

lemma seedCop (b d f p : ℕ) (hp : p.Prime) (hl : 43 ≤ p) : Nat.Coprime (9*5^b*37^d*41^f) p := by
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 41) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left b⟩,
    (sm 37 (by decide) (by decide)).pow_left d⟩, (sm 41 (by decide) (by decide)).pow_left f⟩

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

lemma sum37_1 : ds (37^1) = 38 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 37)]
  decide

lemma sum37_2 : ds (37^2) = 1407 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 37)]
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

end P41

namespace P41
open StandardD

/-- For each possible distinguished prime, pick a coefficient M for the
five-variable arithmetic–geometric mean inequality. -/
lemma chooseM (B S p c : ℕ) (hp : p.Prime) (hl : 43 ≤ p)
    (h : (B=341325 ∧ S=643188 ∧ p≤97 ∧ c=3526) ∨
         (B=13994325 ∧ S=26386022 ∧ p≤85 ∧ c=p)) :
    ∃ M : ℕ, 0 < M ∧ 10^21 ≤ B*p*c*M^5 ∧ M*(2*(B*p)) ≤ S*(p+1)*(M+5) := by
  let M := (5*S*(p+1))/(2*B*p-S*(p+1))
  refine ⟨M, ?_⟩
  unfold M
  rcases h with ⟨rfl,rfl,hu,rfl⟩|⟨rfl,rfl,hu,hcp⟩
  · have test : ∀ r ∈ Finset.Icc 43 97,
        let m := (5*643188*(r+1))/(2*341325*r-643188*(r+1))
        0 < m ∧ 10^21 ≤ 341325*r*3526*m^5 ∧ m*(2*(341325*r)) ≤ 643188*(r+1)*(m+5) := by
      decide +kernel
    exact test p (Finset.mem_Icc.mpr ⟨hl,hu⟩)
  · subst c
    have test : ∀ r ∈ Finset.Icc 43 85, Nat.Prime r →
        let m := (5*26386022*(r+1))/(2*13994325*r-26386022*(r+1))
        0 < m ∧ 10^21 ≤ 13994325*r*r*m^5 ∧ m*(2*(13994325*r)) ≤ 26386022*(r+1)*(m+5) := by
      decide +kernel
    exact test p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp

set_option maxHeartbeats 1000000 in
theorem fiveCase (n B S p c r : ℕ) (hB : 0 < B)
    (hp : p.Prime) (hl : 43 ≤ p)
    (hcases : (B=341325 ∧ S=643188 ∧ p≤97 ∧ c=3526) ∨
         (B=13994325 ∧ S=26386022 ∧ p≤85 ∧ c=p))
    (hds : ds B = S) (hcop : ∀ a : ℕ, a.Prime → 43 ≤ a → Nat.Coprime B a)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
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

end P41

namespace P41
open StandardD

theorem large_case (n t : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*41*x*y*z*w*u*q*(41*t)) (hb : n < 10^21)
    (ht : 86 ≤ t) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hx' : x ≤ 97 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*41*98*98*98*98*98*98*(41*86) := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 98 ≤ x)) (by omega : 98 ≤ y)) (by omega : 98 ≤ z)) (by omega : 98 ≤ w)) (by omega : 98 ≤ u)) (by omega : 98 ≤ q)) (Nat.mul_le_mul_left _ ht)
  have hs : ds 341325 = 643188 := by
    rw [show 341325 = 9*5^2*37^1*41^1 by decide]
    rw [ds_seed, sum5_2, sum37_1, sum41_1]
  exact fiveCase n 341325 643188 x 3526 (41*t) (by decide) hx h1
    (Or.inl ⟨rfl,rfl,hx',rfl⟩) hs (seedCop 2 1 1)
    y z w u q hy hz hw hu hq (by omega) h3 h4 h5 h6
    (by omega) (by rw [he]; ring) (by omega) hb hd

set_option maxHeartbeats 1700000 in
theorem tail_repeated (n t : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*41*x*y*z*w*u*q*(41*t)) (hb : n < 10^21)
    (ht : t.Prime) (hl : 43 ≤ t) (hh : t ≤ 85)
    (supp : t = x ∨ t = y ∨ t = z ∨ t = w ∨ t = u ∨ t = q)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hs : ds 13994325 = 26386022 := by
    rw [show 13994325 = 9*5^2*37^1*41^2 by decide]
    rw [ds_seed, sum5_2, sum37_1, sum41_2]
  have applyFive := fiveCase n 13994325 26386022 t t t (by decide) ht hl
    (Or.inr ⟨rfl,rfl,hh,rfl⟩) hs (seedCop 2 1 2)
  rcases supp with e|e|e|e|e|e <;> subst t
  · exact applyFive y z w u q hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) (le_refl _) hb hd
  · exact applyFive x z w u q hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) (le_refl _) hb hd
  · exact applyFive x y w u q hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) (le_refl _) hb hd
  · exact applyFive x y z u q hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) (le_refl _) hb hd
  · exact applyFive x y z w q hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) (le_refl _) hb hd
  · exact applyFive x y z w u hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ring) (le_refl _) hb hd

end P41

namespace P41
open StandardD

set_option maxHeartbeats 1800000 in
theorem exact_case (n t : ℕ)
(x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*41*x*y*z*w*u*q*(41*t)) (hb : n < 10^21)
    (ht : t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 37 ∨ t = 41) : GoodSigma n := by
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have h3n : 3 ∣ n := by
    rw [he]
    repeat apply dvd_mul_of_dvd_left
    decide
  have calcSum (b d f : ℕ) (heq : n = 9*5^b*37^d*41^f*x*y*z*w*u*q) :
      ds n = 13*ds (5^b)*ds (37^d)*ds (41^f)*V := by
    rw [heq, ds_six _ (seedCop b d f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_seed]
  have done (A B : ℕ) (pairs : A=26386022 ∧ B=13994325 ∨ A=664757522 ∧ B=349858125)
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
    rw [sum5_2,sum37_1,sum41_2] at hs
    exact done 26386022 13994325 (Or.inl ⟨rfl,rfl⟩) (by unfold Q; rw [he]; ring) hs
  · have hs := calcSum 3 1 2 (by rw [he]; ring)
    rw [sum5_3,sum37_1,sum41_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact dvd_mul_of_dvd_left (by decide) _
  · have hs := calcSum 4 1 2 (by rw [he]; ring)
    rw [sum5_4,sum37_1,sum41_2] at hs
    exact done 664757522 349858125 (Or.inr ⟨rfl,rfl⟩) (by unfold Q; rw [he]; ring) hs
  · have hs := calcSum 2 2 2 (by rw [he]; ring)
    rw [sum5_2,sum37_2,sum41_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    have tu : 2 ∣ u+1 := by have := hu.eq_two_or_odd; omega
    have tq : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
    have hv : 4 ∣ V := by
      unfold V
      rw [Nat.mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul tu tq) _
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*31*1407*1723) hv
  · have hs := calcSum 2 1 3 (by rw [he]; ring)
    rw [sum5_2,sum37_1,sum41_3] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact dvd_mul_of_dvd_left (by decide) _

end P41

namespace P41
open StandardD

/-- Prime support restricts t below 86. -/
private lemma small_factor : ∀ t ∈ Finset.Icc 1 85,
    (∀ p ∈ Finset.Icc 2 85, Nat.Prime p → p ∣ t → p = 5 ∨ 37 ≤ p) →
    (t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 37 ∨ t = 41) ∨ (Nat.Prime t ∧ 43 ≤ t) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem discharge : BlockStatement := by
  intro m x y z w u q L v hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*37*41*x*y*z*w*u*q*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! h
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hb : 37*41*x*y*z ∣ m := by
    refine ⟨w*u*q*L, ?_⟩
    rw [he]; ac_rfl
  have hpq (p : ℕ) (pr : p.Prime) (d : p ∣ m) : p ≤ q := by
    have := hp p pr d
    omega
  have hden := blockDense _ m (5^v*L) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
    heq hs hL hb hpq
  have hbase : 37*41 ∣ m := dvd_trans ⟨x*y*z, by ac_rfl⟩ hb
  have h3n : 3 ∣ 225*(5^v*m) := dvd_mul_of_dvd_left (by decide) _
  refine no_weird m v hm hc hbase hden ?_ hweird hd
  by_cases h41 : 41 ∣ 5^v*L
  · obtain ⟨t, ht⟩ := h41
    rw [ht] at heq hL
    by_cases h86 : 86 ≤ t
    · exact (large_case _ t x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
        heq hs h86 hd).elim
    have hLm : L ∣ m := he.symm ▸ dvd_mul_left L (37*41*x*y*z*w*u*q)
    have htL : t ∣ 5^v*L := by rw [ht]; exact dvd_mul_left _ _
    have hsupp (p : ℕ) (hpr : p.Prime) (hpt : p ∣ t) :
        p = 5 ∨ p = 37 ∨ p = 41 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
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
      exact (tail_repeated _ t x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
        heq hs htp htl (by omega) (by omega) hd).elim
  exact good12 _ h3n
    (congruences _ x y z w u q (5^v*L) hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq hn hs h41)

end P41

-- Branch module N43
open CommonD
namespace P43
open StandardD

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 43 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 43 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_base : Dense (37*43) := by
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

end P43

namespace P43
open StandardD

set_option maxHeartbeats 2200000 in
lemma seedBase {m : ℕ} (h37 : 37 ∣ m) (h43 : 43 ∣ m) :
    Fills (pool m 43) (110+178*43) := by
  have h0 := seed
  have h1 := h0.addOne (d := 37) (by decide) (by decide)
  have h2 := h1.addOne (d := 43) (by decide) (by decide)
  have h3 := h2.addOne (d := 111) (by decide) (by decide)
  have h4 := h3.addOne (d := 185) (by decide) (by decide)
  have h5 := h4.addOne (d := 333) (by decide) (by decide)
  have h6 := h5.addOne (d := 555) (by decide) (by decide)
  have h7 := h6.addOne (d := 925) (by decide) (by decide)
  have h8 := h7.addOne (d := 1665) (by decide) (by decide)
  have h9 := h8.addOne (d := 2775) (by decide) (by decide)
  have h10 := h9.addOne (d := 129) (by decide) (by decide)
  have h11 := h10.addOne (d := 215) (by decide) (by decide)
  have h12 := h11.addOne (d := 387) (by decide) (by decide)
  have h13 := h12.addOne (d := 645) (by decide) (by decide)
  refine h13.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨43,h43,by decide,15,by decide,by decide⟩
  · exact ⟨43,h43,by decide,9,by decide,by decide⟩
  · exact ⟨43,h43,by decide,5,by decide,by decide⟩
  · exact ⟨43,h43,by decide,3,by decide,by decide⟩
  · exact ⟨37,h37,by decide,75,by decide,by decide⟩
  · exact ⟨37,h37,by decide,45,by decide,by decide⟩
  · exact ⟨37,h37,by decide,25,by decide,by decide⟩
  · exact ⟨37,h37,by decide,15,by decide,by decide⟩
  · exact ⟨37,h37,by decide,9,by decide,by decide⟩
  · exact ⟨37,h37,by decide,5,by decide,by decide⟩
  · exact ⟨37,h37,by decide,3,by decide,by decide⟩
  · exact ⟨43,h43,by decide,1,by decide,by decide⟩
  · exact ⟨37,h37,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 43) hd

end P43

namespace P43
open StandardD

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h37 : 37 ∣ m) (h43 : 43 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 43 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 43
    · subst d
      exact seedBase h37 h43
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 37*43 ∣ m)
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

end P43

namespace P43
open StandardD

private theorem boundsSix (n L : ℕ) (x y z w u q : ℕ) (_hx : x.Prime) (_hy : y.Prime) (_hz : z.Prime) (_hw : w.Prime) (_hu : u.Prime) (_hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*43*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L) :
    x ≤ 37*43 ∧ y ≤ 37*43*x ∧ z ≤ 37*43*x*y ∧ q ≤ 37*43*x*y*z := by
  have h0b : x ≤ 1591 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*43*1591*1591*1591*1591*1591*1591*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 1591 ≤ x)) (by omega : 1591 ≤ y)) (by omega : 1591 ≤ z)) (by omega : 1591 ≤ w)) (by omega : 1591 ≤ u)) (by omega : 1591 ≤ q)) hL
  have h1b : y ≤ 68413 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*43*43*68413*68413*68413*68413*68413*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ x)) (by omega : 68413 ≤ y)) (by omega : 68413 ≤ z)) (by omega : 68413 ≤ w)) (by omega : 68413 ≤ u)) (by omega : 68413 ≤ q)) hL
  have h2b : z ≤ 2941759 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*43*43*43*2941759*2941759*2941759*2941759*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ x)) (by omega : 43 ≤ y)) (by omega : 2941759 ≤ z)) (by omega : 2941759 ≤ w)) (by omega : 2941759 ≤ u)) (by omega : 2941759 ≤ q)) hL
  have h3b : q ≤ 126495637 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*43*43*43*43*43*43*126495637*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 43 ≤ x)) (by omega : 43 ≤ y)) (by omega : 43 ≤ z)) (by omega : 43 ≤ w)) (by omega : 43 ≤ u)) (by omega : 126495637 ≤ q)) hL
  have hby := Nat.mul_le_mul_left (37*43) h1
  have hbz := Nat.mul_le_mul hby (by omega : 43 ≤ y)
  have hbq := Nat.mul_le_mul hbz (by omega : 43 ≤ z)
  exact ⟨h0b, h1b.trans hby, h2b.trans hbz, h3b.trans hbq⟩

theorem blockDense (n m L : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*43*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 37*43*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) : Dense m := by
  obtain ⟨ax,ay,az,aq⟩ := boundsSix n L x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hb hL
  have hdx := dense_mul _ x (by decide) hx.pos ax dense_base
  have hdy := dense_mul _ y (by omega) hy.pos ay hdx
  have hdz := dense_mul _ z (by omega) hz.pos az hdy
  exact dense_of m _ (by omega : 43 ≤ 37*43*x*y*z) hdz hm (fun p pr d => (hp p pr d).trans aq)

end P43


namespace P43
open StandardD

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
  closes [(3, 2, true), (5, 2, false), (37, 1, false), (43, 1, false)] 45 6 (10 ^ 21)

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q R v D F : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  47 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 37*43*x*y*z*w*u*q*(37^D*43^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : Six := by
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
  obtain rfl : 43 = d := hd.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 37^c' * (43^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let R :=
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 37*43*x*y*z*w*u*q*(37^(c'-1)*43^(d'-1)*R) := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m R
    rw [splitpow 37 c' hc.2.2.1, splitpow 43 d' hd.2.2.1,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 37 ∨ p = 43 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp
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
  have htail (p : ℕ) (hp : p.Prime) (hpr : p ∣ R) :
      p=x ∨ p=y ∨ p=z ∨ p=w ∨ p=u ∨ p=q := by
    simp only [R, hp.dvd_mul] at hpr
    rcases hpr with (((((ht|ht)|ht)|ht)|ht)|ht)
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
  have hx47 : 47 ≤ x := by
    by_contra! hh
    obtain h|h : x = 45 ∨ x = 46 := by omega
    · exact (by decide : ¬ Nat.Prime 45) (h ▸ hxp)
    · exact (by decide : ¬ Nat.Prime 46) (h ▸ hxp)
  exact h m x y z w u q R (b'-2) (c'-1) (d'-1) hxp hyp hzp hwp hup hqp hx47 (by omega) (by omega) (by omega) (by omega) (by omega)
    hfac hpos hcop (fun p hp hdv => by have := hsupport p hp hdv; omega) htail

end P43

namespace P43
open StandardD

/-- A certificate for a residue class and the absence of any possible
smallest prime of the 5-element tail. The list values are hints.
All modular identities and exclusions are checked in the kernel. -/
abbrev Check (B C K : ℕ) : Prop :=
  Nat.gcd C B = 1 →
  K < C ∧ C ∣ 1 + K*B ∧
  ∀ i ∈ List.range ((10^21/B)/C+1),
    let Q := K+C*i
    B*Q < 10^21 → ∀ z ∈ List.range 217,
      z+47 ∣ Q → ¬ z+47+1 ∣ 2*((B*Q+1)/C)

def inv25 : List ℕ :=
  [ 0, 221323175881, 312871958953, 0, 0, 0, 214150992729, 1240882511889,
    0, 1520063102057, 132060720265, 2167584460449, 454231381169, 388433564985, 2388100937913, 0 ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem sieve25 : ∀ j ∈ List.range 16,
    let p := 47+6*j
    Check (8949375*p*p) (16*(16975816*(p*p+p+1))) (inv25.getD j 0) := by
  decide +kernel

def inv1 : List ℕ :=
  [ 0, 17992988193, 31489287809, 0, 29941082345, 0, 25957438769, 44155910441,
    0, 56165955905, 53966243169, 39518769337, 12095125321, 42487219985, 24704726161, 0,
    0, 47847923297, 0, 275493853273, 55789285545, 8517761585, 133129521649, 6273602537,
    242299880857, 318922824577, 409770392865, 0, 44324049801, 0, 339805421649, 480991353737,
    401403929721, 277210004129, 0, 583847985689, 421440745577, 0, 0, 515447565609,
    417179614681, 619303715009, 0, 792749632953, 337067352009, 279500684049, 0, 754944384969,
    1049358089657, 0, 382116386881, 1142300246873, 0, 466374194609, 1021403613937, 0,
    1337346890521, 1373821833473, 19068795553, 1210324211193, 0, 1504704680785, 1126882015825, 572665777289,
    1754278514553, 0, 1321767613697, 1619188404761, 0, 2036598562289, 654045670705, 0,
    0, 2342596152385, 0, 1702597651385, 1316416716233, 0, 2481656370065, 1982307094857,
    0, 0, 0, 1872007223513, 0, 2550993180209, 530862301809, 3461915756137,
    2968605688601, 0, 2096167135393, 762752450553, 688402870153, 0, 0, 2889077596553,
    542442604793, 2689103232545, 2125008967425, 2379657626393, 4459744411753, 1284697352049, 2404043250097, 0,
    0, 693328377025, 2711653324385, 0, 1358571835977, 2769710052497, 3675316927505, 0,
    355763736505, 4971077220961, 908885669569, 0, 1979753527849, 5109142362417, 5612535583601, 2675564180073,
    0, 5404944849153, 0, 4514150780921, 816000213385, 5483965685713, 0, 2974403175049,
    6606803611897, 2034464333089, 2274398038785, 46634422937, 401750011369, 0, 5299034919729, 4258639625641,
    1577778863065, 0, 3250710146913, 1693206168505, 2079811092041, 0, 0, 7330008343881,
    2923291943609, 6950939210337, 0, 2570064132953, 0, 4521839787441, 7512351629425, 6826811554025,
    537183623321, 2799624848001, 1670220485409, 3120833976825, 7766058747657, 4443381013329, 0, 0,
    0, 895150565281, 5660499256193, 0, 4905350265577, 8512890662257, 10636908473393, 10588870316201,
    3702901114841, 9951854711489, 0, 2662659442617, 0, 0, 10695237104017, 4667567461065,
    3190294932025, 7860153992673, 11569336468801, 0, 8724718635433, 0, 3198811832049, 5866305598697,
    1531621865753, 0, 2921775021729, 8609249617785, 5938922425737, 2249718103249, 1255512236753, 2567635506313,
    0, 4916049589537, 565805895297, 9714953441689, 9983115962857, 10985039764977, 0, 199664294185,
    0, 0, 2334225617249, 0, 0, 9604929165969, 0, 12644737987017,
    16277671111353, 6161107961825, 16838175917633, 0, 6805040751657, 1728050460849, 0, 18433059141737,
    16162346660377, 0, 5590329530273, 13541426342777, 11451519100937, 4877656111057, 0, 17308253421321,
    0, 0, 6739861880321, 12457165635865, 1324499460329, 20355152620785, 18566074145457, 11527506994985,
    14807133219289, 21611530664769, 4661788806625, 0, 0, 0, 18007835137297, 15557718928841,
    18029562333369, 17178808821089, 5372403902913, 21627310830041, 0, 15136237778865, 22682231958769, 0,
    16253325168793, 0, 0, 10942556534265, 13640864418569, 4871272474577, 13588215377873, 0,
    14628517229177, 7338635281569, 0, 0, 970303723625, 27763951636081, 3775844077361, 0,
    15937389209305, 9904695390913, 0, 8599215609913, 3164459487561, 0, 1298679222289, 18825106025929,
    8837812799289, 6049054835553, 0, 8774309482073, 0, 17102727821873, 16184024611441, 29405193964265,
    0, 26156241787905, 9200107759265, 3612422375673, 22718030675465, 13517971226961, 14830770310865, 0,
    10889257389561, 0, 19520137399937, 0, 0, 0, 2744848712497, 8782039083305,
    0, 0, 13977598747105, 35355147271225, 36025403385801, 27555625447953, 0, 4466160138185,
    33471034428089, 221783363297, 14266963466177, 27870282456921, 31847067330345, 18197307417777, 6205411436401, 0,
    0, 0, 40071520398369, 0, 37514753582857, 19574475353041, 20654006463313, 36173482964105,
    36261981193849, 21052749063457, 16751747951361, 31391248933273, 0, 39300978833521, 38022514207793, 6242774352937,
    0, 34197870317889, 0, 0, 27752330947529, 0, 2206688477585, 0,
    38697133260729, 35076164003809, 38254590632897, 42277013733849, 15129684361641, 0, 4233735248241, 32284713624681,
    45930367848601, 2903631185409, 0, 38927109214585, 0, 19420236762961, 0, 39583314951689,
    23947033592441, 19059347944993, 0, 46543565014809, 19245557609705, 0, 25151704083889, 0,
    44068914323545, 40961503096001, 10838749207905, 35564461451577, 28795746788681, 40220964904209, 28780724533137, 0,
    0, 0, 0, 51035202021849, 24960212427561, 0, 25390898487793, 22278879666025,
    31142822625817, 53240740105217, 0, 0, 0, 52987110650193, 36282967764561, 42935238582537,
    1011287683321, 0, 1511503386881, 1149416783769, 0, 24950360202865, 0, 60701624961833,
    27899782618713, 0, 11430609103841, 41277539589817, 14559508820937, 11202196460305, 57830647356945, 20528708053705,
    1500327612089, 0, 7784736031169, 55795176100185, 31091537649833, 53228417496753, 0, 0,
    17983068382745, 65986205190401, 3224082814881, 65653128246649, 0, 67907632815185, 52675440540497, 38579731934217,
    0, 35761887316257, 64364852539265, 0, 30419333003753, 0, 0, 0,
    37252992263001, 58333636285633, 0, 7317219048121, 27888290254025, 60544376873489, 65952812944913, 30621792234441,
    0, 23745865928673, 0, 21956773036889, 1222762917161, 64214652316849, 20731000938993, 75895858228457,
    77796391713945, 14277747423361, 46438096308385, 55472141354745, 0, 0, 39788515822801, 3037969354249,
    21057231483641, 40924325502625, 53481819103617, 49943695660697, 0, 34945442472689, 59735285922097, 10775800068009,
    0, 30720297205057, 0, 0, 7826286696265, 80228016455953, 74859728458001, 8938617750473,
    0, 64884038022369, 46933423493185, 0, 67583623121705, 28179985996849, 33074062776305, 0,
    30035778181401, 12315724832513, 6432104592929, 800774757113, 82216534597257, 48155863218769, 0, 10091223400201,
    47068545498617, 0, 10686949805569, 0, 0, 93884156835825, 90007479423665, 61184175320361,
    34863225710553, 0, 84635014167009, 95196047408313, 70439443320137, 44691631026321, 268843081873, 73031546745545,
    0, 0, 94294500424129, 36729243351513, 0, 84846943070129, 0, 58562437205097,
    33746452863897, 6774868326273, 47860739542817, 0, 96015760547081, 64133953621457, 0, 0,
    92184081944953, 32721417139361, 0, 77856382439961, 104587671183977, 54971392882673, 0, 65985465265193,
    81307868608345, 0, 0, 0, 81334966827977, 4002082044049, 32703664250129, 85307176295113,
    54575960903225, 106734087262433, 10688894977729, 55653041671001, 66051083181609, 0, 28888158896881, 100284983440361,
    0, 73730637188993, 52999687864225, 66534774034809, 0, 33563956991313, 59522457013585, 25231762889353,
    0, 0, 80665834112385, 34480249900185, 36012299584617, 0, 0, 86243442395433,
    120445197633113, 89975430501313, 75051653825377, 0, 5745491925193, 96215805788305, 72977824429841, 0,
    122306917221305, 113430086452961, 0, 62323301376601, 65883151328681, 66973471159857, 0, 114652969214441,
    5567525993881, 82996602733441, 0, 112802634038009, 55119325242633 ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem sieve1 : ∀ j ∈ List.range 573,
    let p := 47+6*j
    Check (357975*p*p) (16*(673816*(p*p+p+1))) (inv1.getD j 0) := by
  decide +kernel

end P43

namespace P43
open StandardD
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

private theorem check_use (B C K Q U y : ℕ) (test : Check B C K) (hb : 0 < B) (hc : 0 < C)
    (he : C*U = B*Q+1) (hq : B*Q < 10^21)
    (hlo : 47 ≤ y) (hhi : y ≤ 263) (hy : y ∣ Q) (huy : y+1 ∣ 2*U) : False := by
  have hco : Nat.gcd C B = 1 := by
    have h₁ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left C B) U
    have h₂ := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right C B) Q
    rw [he] at h₁
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₁)
  obtain ⟨hk,⟨D,hD⟩,ht⟩ := test hco
  have hmod := product_residue B C K D Q U 1 hD he
  rw [Nat.mul_one, Nat.mod_eq_of_lt hk] at hmod
  have hres := (Nat.mod_add_div Q C).symm
  rw [hmod] at hres
  have hle : Q ≤ 10^21/B := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; exact hq.le)
  have h₃ := ht (Q/C) (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
  rw [← hres] at h₃
  have h₄ := h₃ hq (y-47) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hlo, ← he, Nat.mul_div_cancel_left _ hc] at h₄
  exact h₄ hy huy

theorem tailSieve (A B p Q U y : ℕ)
    (pairs : (A=673816 ∧ B=357975 ∧ p<3480) ∨
      (A=16975816 ∧ B=8949375 ∧ 25*p<3480))
    (hp : p.Prime) (hlo : 47 ≤ p) (h3 : ¬3 ∣ p*p+p+1)
    (he : 16*(A*(p*p+p+1))*U = B*p*p*Q+1) (hq : B*p*p*Q < 10^21)
    (hyl : 47 ≤ y) (hyh : y ≤ 263) (hy : y ∣ Q) (huy : y+1 ∣ 2*U) : False := by
  have h0 : ¬ 3 ∣ p := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h1 : p%3 ≠ 1 := by
    intro h
    apply h3
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod, h]
  have hodd := hp.eq_two_or_odd
  have hp6 : ∃ j : ℕ, p = 47+6*j := ⟨(p-47)/6, by omega⟩
  have hb : 0 < B*p*p := Nat.mul_pos (Nat.mul_pos (by omega) hp.pos) hp.pos
  have hc : 0 < 16*(A*(p*p+p+1)) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  obtain ⟨j,rfl⟩ := hp6
  rcases pairs with ⟨rfl,rfl,hl⟩|⟨rfl,rfl,hl⟩
  · exact check_use _ _ _ _ _ y (sieve1 j (List.mem_range.mpr (by omega))) hb hc he hq hyl hyh hy huy
  · exact check_use _ _ _ _ _ y (sieve25 j (List.mem_range.mpr (by omega))) hb hc he hq hyl hyh hy huy

end P43

namespace P43
open StandardD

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

lemma ds_five (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 47 ≤ p → Nat.Coprime A p)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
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

lemma ds_six (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 47 ≤ p → Nat.Coprime A p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    ds (A*x*y*z*w*u*q) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) := by
  have c : Nat.Coprime (A*x*y*z*w*u) q := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨ha q hq (by omega), (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩, (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩, (Nat.coprime_primes hu hq).mpr (by omega)⟩
  rw [ds_append hq c, ds_five A ha x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, Nat.mul_assoc]

lemma ds_seed (b d f : ℕ) :
    ds (9*5^b*37^d*43^f) = 13*ds (5^b)*ds (37^d)*ds (43^f) := by
  have h₁ : Nat.Coprime (9*5^b) (37^d) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 37).pow_left _⟩
  have h₂ : Nat.Coprime (9*5^b*37^d) (43^f) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide, (by decide : Nat.Coprime 5 43).pow_left _⟩,
      (by decide : Nat.Coprime 37 43).pow_left _⟩
  rw [ds_mul h₂, ds_mul h₁, ds_mul ((by decide : Nat.Coprime 9 5).pow_right b),
    show ds 9 = 13 by decide]

lemma seedCop (b d f p : ℕ) (hp : p.Prime) (hl : 47 ≤ p) : Nat.Coprime (9*5^b*37^d*43^f) p := by
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 43) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left b⟩,
    (sm 37 (by decide) (by decide)).pow_left d⟩, (sm 43 (by decide) (by decide)).pow_left f⟩

lemma deficientBound (n T : ℕ) (ht : T ∈ n.properDivisors)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : ds T < 2*T := by
  have h := hd T ht
  unfold Nat.Deficient at h
  unfold ds
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
  omega

def weight (v d f : ℕ) := 5^v*37^d*43^f
def base (v d f : ℕ) := 357975 * weight v d f
def geom (p k : ℕ) := ∑ i ∈ Finset.range (k+1), p^i
def coeff (v d f : ℕ) := 13*geom 5 (v+2)*geom 37 (d+1)*geom 43 (f+1)

lemma base_eq (v d f : ℕ) : base v d f = 9*5^(v+2)*37^(d+1)*43^(f+1) := by
  unfold base weight
  rw [pow_add, pow_add 37, pow_add 43]
  ring

lemma ds_base (v d f : ℕ) : ds (base v d f) = coeff v d f := by
  rw [base_eq, ds_seed]
  unfold ds coeff geom
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 37),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 43)]

lemma base_cop (v d f p : ℕ) (hp : p.Prime) (hl : 47 ≤ p) : Nat.Coprime (base v d f) p := by
  rw [base_eq]
  exact seedCop _ _ _ p hp hl

abbrev patterns (v d f : ℕ) : Prop :=
  let S := coeff v d f
  let l := weight v d f
  (3 ∣ S ∨ 5 ∣ S ∨ (S%3 = 1 ∧ 11 ∣ S)) ∧
  (l ≤ 74 → 3 ∣ S ∨ (S = 673816 ∧ l = 1) ∨ (S = 16975816 ∧ l = 25))

set_option maxHeartbeats 1800000 in
theorem fixed_patterns (v d f : ℕ) (hl : weight v d f < 3480) : patterns v d f := by
  have check : ∀ i ∈ Finset.range 6, ∀ j ∈ Finset.range 3, ∀ k ∈ Finset.range 3,
      weight i j k < 3480 → patterns i j k := by decide +kernel
  have small (p a k : ℕ) (hp : 1 ≤ p) (hk : 3480 ≤ p^k)
      (hd : p^a ∣ weight v d f) : a < k := by
    apply Nat.lt_of_not_ge
    intro h
    have hw : 0 < weight v d f := by unfold weight; positivity
    exact hl.not_ge ((hk.trans (Nat.pow_le_pow_right hp h)).trans (Nat.le_of_dvd hw hd))
  exact check v (Finset.mem_range.mpr (small 5 v 6 (by decide) (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
    d (Finset.mem_range.mpr (small 37 d 3 (by decide) (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)))
    f (Finset.mem_range.mpr (small 43 f 3 (by decide) (by decide) (dvd_mul_left _ _))) hl

end P43

namespace P43
open StandardD

/-- Distinguishing a single tail prime makes the five-term estimate
stronger when that prime is itself repeated. -/
lemma chooseM (B S p c : ℕ) (hp : p.Prime) (hl : 47 ≤ p)
    (h : B = 357975 ∧ S = 673816 ∧
      ((p ≤ 96 ∧ c = 3480) ∨ (p ≤ 58 ∧ c = p*p))) :
    ∃ M : ℕ, 0 < M ∧ 10^21 ≤ B*p*c*M^5 ∧ M*(2*(B*p)) ≤ S*(p+1)*(M+5) := by
  obtain ⟨rfl, rfl, h⟩ := h
  let M := (5*673816*(p+1))/(2*357975*p-673816*(p+1))
  refine ⟨M, ?_⟩
  unfold M
  rcases h with ⟨hu,hc⟩|⟨hu,hc⟩
  · subst c
    have test : ∀ r ∈ Finset.Icc 47 96, Nat.Prime r →
        let m := (5*673816*(r+1))/(2*357975*r-673816*(r+1))
        0 < m ∧ 10^21 ≤ 357975*r*3480*m^5 ∧ m*(2*(357975*r)) ≤ 673816*(r+1)*(m+5) := by
      decide +kernel
    exact test p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp
  · subst c
    have test : ∀ r ∈ Finset.Icc 47 58, Nat.Prime r →
        let m := (5*673816*(r+1))/(2*357975*r-673816*(r+1))
        0 < m ∧ 10^21 ≤ 357975*r*(r*r)*m^5 ∧ m*(2*(357975*r)) ≤ 673816*(r+1)*(m+5) := by
      decide +kernel
    exact test p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp

set_option maxHeartbeats 1000000 in
theorem fiveCase (n B S p c r : ℕ) (hB : 0 < B)
    (hp : p.Prime) (hl : 47 ≤ p)
    (hcases : B = 357975 ∧ S = 673816 ∧
      ((p ≤ 96 ∧ c = 3480) ∨ (p ≤ 58 ∧ c = p*p)))
    (hds : ds B = S) (hcop : ∀ a : ℕ, a.Prime → 47 ≤ a → Nat.Coprime B a)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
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
  have hr : 1 < r := by
    have := Nat.mul_le_mul hl hl
    omega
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

lemma ds_min : ds 357975 = 673816 := by
  rw [show 357975 = 9*5^2*37^1*43^1 by decide,ds_seed]
  have h5 : ds (5^2) = 31 := by decide
  have h37 : ds (37^1) = 38 := by decide
  have h43 : ds (43^1) = 44 := by decide
  rw [h5,h37,h43]

theorem too_large (n r : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*37*43*x*y*z*w*u*q*r) (hb : n < 10^21)
    (ht : 3480 ≤ r) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hx' : x ≤ 96 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*37*43*97*97*97*97*97*97*3480 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (by omega : 97 ≤ y))
        (by omega : 97 ≤ z)) (by omega : 97 ≤ w)) (by omega : 97 ≤ u)) (by omega : 97 ≤ q)) ht
  exact fiveCase n 357975 673816 x 3480 r (by decide) hx h1
    ⟨rfl,rfl,Or.inl ⟨hx',rfl⟩⟩ ds_min (seedCop 2 1 1)
    y z w u q hy hz hw hu hq (by omega) h3 h4 h5 h6 (by omega)
    (by rw [he]; ring) ht hb hd

end P43

namespace P43
open StandardD

lemma twice {p : ℕ} (hp : p.Prime) (hl : 47 ≤ p) : 2 ∣ p+1 := by
  have := hp.eq_two_or_odd
  omega

lemma no22 (n s : ℕ) (h11 : ¬11 ∣ n) (h : 11 ∣ s) : s ≠ 2*n+22 := by
  intro he
  rw [he] at h
  exact h11 ((by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left (by decide : 11 ∣ 22)).mpr h))

private lemma pair_mod (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hl : 47 ≤ x) (hm : 47 ≤ y) :
    ((x+1)*(y+1))%3 = 0 ∨ ((x+1)*(y+1))%3 = 1 := by
  have evenmod (a : ℕ) (ha : a.Prime) (h : 47 ≤ a) :
      (a+1)%3 = 0 ∨ (a+1)%3 = 2 := by
    have h₁ : ¬3 ∣ a := fun hd =>
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp hd).not_lt (by omega)
    omega
  rw [Nat.mul_mod]
  rcases evenmod x hx hl with e|e <;> rcases evenmod y hy hm with f|f <;> rw [e,f] <;> decide

theorem plain (n v d f : ℕ)
(x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = base v d f*x*y*z*w*u*q) (hwt : weight v d f < 3480)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h11 : ¬11 ∣ n) : GoodSigma n := by
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have hs : ds n = coeff v d f * V := by
    rw [he, ds_six _ (base_cop v d f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_base]
  have hv : 4 ∣ V := by
    unfold V
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (twice hu (by omega)) (twice hq (by omega))) _
  have hv4 : 4 ∣ ds n := by rw [hs]; exact dvd_mul_of_dvd_right hv _
  change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
  refine ⟨hv4, ?_⟩
  rcases (fixed_patterns v d f hwt).1 with h|h|⟨h,h'⟩
  · have h3s : 3 ∣ ds n := by rw [hs]; exact dvd_mul_of_dvd_left h _
    omega
  · have h5s : 5 ∣ ds n := by rw [hs]; exact dvd_mul_of_dvd_left h _
    omega
  · have h11s : 11 ∣ ds n := by rw [hs]; exact dvd_mul_of_dvd_left h' _
    refine ⟨?_,no22 n _ h11 h11s⟩
    have hV : V%3 = 0 ∨ V%3 = 1 := by
      have ep : V = ((x+1)*(y+1))*((z+1)*(w+1))*((u+1)*(q+1)) := by unfold V; ac_rfl
      rw [ep, Nat.mul_mod, Nat.mul_mod ((x+1)*(y+1))]
      rcases pair_mod x y hx hy h1 (by omega) with a|a <;>
        rcases pair_mod z w hz hw (by omega) (by omega) with b|b <;>
        rcases pair_mod u q hu hq (by omega) (by omega) with c|c <;>
        rw [a,b,c] <;> decide
    have heq : ds n % 3 = V%3 := by
      rw [hs, Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]
    omega

end P43

namespace P43
open StandardD

private lemma squareSum {p : ℕ} (hp : p.Prime) : ds (p^2) = p*p+p+1 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, pow_two]
  ring

set_option maxHeartbeats 1700000 in
theorem one_repeat (n v d f p : ℕ) (hp : p.Prime) (hl : 47 ≤ p)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p)
    (he : n = base v d f*x*y*z*w*u*p*p) (hb : n < 10^21)
    (hwt : weight v d f*p < 3480) (h3n : 3 ∣ n) (h11 : ¬11 ∣ n) :
    GoodSigma n := by
  let Q := x*y*z*w*u
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)
  have hw1 : 1 ≤ weight v d f := by unfold weight; exact Nat.succ_le_of_lt (by positivity)
  have hw2 : weight v d f ≤ 74 := by
    have := Nat.mul_le_mul_left (weight v d f) hl
    omega
  have eq : n = base v d f*p*p*Q := by rw [he]; unfold Q; ac_rfl
  have hx' : x ≤ 263 := by
    by_contra! h
    apply hb.not_ge
    rw [eq]
    have hB : 357975 ≤ base v d f := Nat.le_mul_of_pos_right _ hw1
    calc
      10^21 ≤ 357975*47*47*(264*264*264*264*264) := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hl) hl)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          h (by omega : 264 ≤ y)) (by omega : 264 ≤ z)) (by omega : 264 ≤ w)) (by omega : 264 ≤ u))
  have cp : Nat.Coprime (base v d f*x*y*z*w*u) (p^2) := by
    apply Nat.Coprime.pow_right
    obtain ⟨hxp,hyp,hzp,hwp,hup⟩ := hne
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨base_cop v d f p hp hl, (Nat.coprime_primes hx hp).mpr hxp⟩,
      (Nat.coprime_primes hy hp).mpr hyp⟩, (Nat.coprime_primes hz hp).mpr hzp⟩,
      (Nat.coprime_primes hw hp).mpr hwp⟩, (Nat.coprime_primes hu hp).mpr hup⟩
  let A := coeff v d f
  have hs : ds n = A*(p*p+p+1)*V := by
    have ep : n = base v d f*x*y*z*w*u*p^2 := by rw [he, pow_two]; ac_rfl
    rw [ep, ds_mul cp, ds_five _ (base_cop v d f) x y z w u hx hy hz hw hu h1 h2 h3 h4 h5,
      ds_base, squareSum hp]
    unfold A V
    ac_rfl
  have tx := twice hx h1
  have t16 : 16 ∣ (y+1)*(z+1)*(w+1)*(u+1) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (twice hy (by omega))
      (twice hz (by omega))) (twice hw (by omega))) (twice hu (by omega))
  have hv : 32 ∣ V := by
    have h := Nat.mul_dvd_mul tx t16
    convert h using 1
    unfold V; ac_rfl
  have h4v : 4 ∣ V := (by decide : 4 ∣ 32).trans hv
  by_cases ha3 : 3 ∣ A*(p*p+p+1)
  · apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact Nat.mul_dvd_mul ha3 h4v
  have h3 : ¬3 ∣ p*p+p+1 := fun h => ha3 (dvd_mul_of_dvd_right h _)
  have hA : ¬3 ∣ coeff v d f := fun h => ha3 (dvd_mul_of_dvd_left h _)
  have pat := ((fixed_patterns v d f (by omega)).2 hw2).resolve_left hA
  have pairs : (A=673816 ∧ base v d f=357975 ∧ p<3480) ∨
      (A=16975816 ∧ base v d f=8949375 ∧ 25*p<3480) := by
    rcases pat with ⟨ha, hwt'⟩ | ⟨ha, hwt'⟩
    · rw [hwt',one_mul] at hwt
      exact Or.inl ⟨ha,by unfold base; rw [hwt',mul_one],hwt⟩
    · rw [hwt'] at hwt
      exact Or.inr ⟨ha,by unfold base; rw [hwt'],hwt⟩
  have hA11 : 11 ∣ A := by omega
  have h11s : 11 ∣ ds n := by
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA11 _) _
  have h4s : 4 ∣ ds n := by rw [hs]; exact dvd_mul_of_dvd_right h4v _
  change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
  refine ⟨h4s, ?_, no22 _ _ h11 h11s⟩
  intro hbad
  obtain ⟨U,hU⟩ := hv
  have hlin : 16*(A*(p*p+p+1))*U = base v d f*p*p*Q+1 := by
    rw [hs,hU,eq] at hbad
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = A*(p*p+p+1)*(32*U) := by ring
      _ = _ := by rw [hbad, mul_add, mul_one]
  have hvx : x+1 ∣ 2*U := by
    have hxv : 16*(x+1) ∣ V := by
      have hh := Nat.mul_dvd_mul t16 (dvd_refl (x+1))
      convert hh using 1
      unfold V; ac_rfl
    rw [hU] at hxv
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) (by rw [← mul_assoc]; exact hxv)
  rw [eq] at hb
  exact tailSieve A (base v d f) p Q U x pairs hp hl h3 hlin hb h1 hx'
    ⟨y*z*w*u,by unfold Q; ac_rfl⟩ hvx

end P43

namespace P43
open StandardD

/-- Choose a repeated prime p. The AM-GM bound forces the entire
additional tail factor to be p itself. -/
private lemma select_prime (n v d f p R : ℕ)
    (hp : p.Prime) (hl : 47 ≤ p) (hm : R = p ∨ p*p ≤ R)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p)
    (he : n = 357975*x*y*z*w*u*p*(weight v d f*R)) (hb : n < 10^21)
    (hwt : weight v d f*R < 3480) (h3n : 3 ∣ n) (h11 : ¬11 ∣ n)
    (hd : ∀ a ∈ n.properDivisors, a.Deficient) : GoodSigma n := by
  rcases hm with h|h
  · rw [h] at he hwt
    exact one_repeat n v d f p hp hl x y z w u hx hy hz hw hu h1 h2 h3 h4 h5
      hne (by unfold base; rw [he]; ac_rfl) hb hwt h3n h11
  · have hpos : 0 < weight v d f := by unfold weight; positivity
    have hbound := h.trans (Nat.le_mul_of_pos_left R hpos)
    have hmax : p ≤ 58 := by
      by_contra! hh
      have hh' := Nat.mul_le_mul hh hh
      omega
    exact (fiveCase n 357975 673816 p (p*p) (weight v d f*R) (by decide) hp hl
      ⟨rfl,rfl,Or.inr ⟨hmax,rfl⟩⟩ ds_min (seedCop 2 1 1)
      x y z w u hx hy hz hw hu h1 h2 h3 h4 h5 hne he hbound hb hd).elim

set_option maxHeartbeats 1700000 in
private lemma tail_cases (n v d f p R : ℕ)
    (hp : p.Prime) (hm : R = p ∨ p*p ≤ R)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 47 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (supp : p=x ∨ p=y ∨ p=z ∨ p=w ∨ p=u ∨ p=q)
    (he : n = 357975*x*y*z*w*u*q*(weight v d f*R)) (hb : n < 10^21)
    (hwt : weight v d f*R < 3480) (h3n : 3 ∣ n) (h11 : ¬11 ∣ n)
    (hd : ∀ a ∈ n.properDivisors, a.Deficient) : GoodSigma n := by
  have hlo : 47 ≤ p := by omega
  have applyP := select_prime n v d f p R hp hlo hm
  rcases supp with e|e|e|e|e|e <;> subst p
  · exact applyP y z w u q hy hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ac_rfl) hb hwt h3n h11 hd
  · exact applyP x z w u q hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ac_rfl) hb hwt h3n h11 hd
  · exact applyP x y w u q hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ac_rfl) hb hwt h3n h11 hd
  · exact applyP x y z u q hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ac_rfl) hb hwt h3n h11 hd
  · exact applyP x y z w q hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [he]; ac_rfl) hb hwt h3n h11 hd
  · exact applyP x y z w u hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      he hb hwt h3n h11 hd

set_option maxHeartbeats 2000000 in
theorem discharge : BlockStatement := by
  intro m x y z w u q R v d f hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hm hc hp hR hs hweird hd
  let n := 225*(5^v*m)
  have hn : 0 < n := by unfold n; positivity
  have heq : n = 357975*x*y*z*w*u*q*(weight v d f*R) := by
    unfold n weight
    rw [he, show 357975 = 225*37*43 by decide]
    ac_rfl
  have hpos : 0 < R := by
    by_contra! h
    rw [heq, show R = 0 by omega, mul_zero, mul_zero] at hn
    omega
  have hL : 1 ≤ weight v d f*R := Nat.mul_pos (by unfold weight; positivity) hpos
  have hb : 37*43*x*y*z ∣ m := by
    refine ⟨w*u*q*(37^d*43^f*R), ?_⟩
    rw [he]; ac_rfl
  have hden := blockDense n m (weight v d f*R) x y z w u q hx hy hz hw hu hq
    (by omega) h2 h3 h4 h5 h6 heq hs hL hb hp
  have hbase : 37*43 ∣ m := dvd_trans ⟨x*y*z,by ac_rfl⟩ hb
  refine no_weird m v hm hc hbase hden ?_ hweird hd
  have h3n : 3 ∣ n := dvd_mul_of_dvd_left (by decide : 3 ∣ 225) _
  have h5n : 5 ∣ n := dvd_mul_of_dvd_left (by decide : 5 ∣ 225) _
  have h11 : ¬11 ∣ n := by
    have hpr : Nat.Prime 11 := by decide
    have cn (p : ℕ) (h : p.Prime) (hl : 47 ≤ p) : Nat.Coprime 11 p :=
      (Nat.coprime_primes hpr h).mpr (by omega)
    have hr : Nat.Coprime 11 R := hpr.coprime_iff_not_dvd.mpr fun hdv => by
      have := hR 11 hpr hdv
      omega
    have cw : Nat.Coprime 11 (weight v d f*R) := by
      unfold weight
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨(by decide : Nat.Coprime 11 5).pow_right v, (by decide : Nat.Coprime 11 37).pow_right d⟩,
        (by decide : Nat.Coprime 11 43).pow_right f⟩,hr⟩
    apply hpr.coprime_iff_not_dvd.mp
    rw [heq]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,cn x hx h1⟩,cn y hy (by omega)⟩,cn z hz (by omega)⟩,
      cn w hw (by omega)⟩,cn u hu (by omega)⟩,cn q hq (by omega)⟩,Nat.coprime_mul_iff_right.mp cw⟩
  by_cases hbig : 3480 ≤ weight v d f*R
  · exact (too_large n _ x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq hs hbig hd).elim
  have hl : weight v d f*R < 3480 := by omega
  by_cases hunit : R = 1
  · rw [hunit,mul_one] at heq hl
    exact plain n v d f x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
      (by unfold base; rw [heq]; ac_rfl) hl h3n h5n h11
  have hprime := Nat.minFac_prime hunit
  have supp := hR R.minFac hprime (Nat.minFac_dvd R)
  have hsquare : R = R.minFac ∨ R.minFac*R.minFac ≤ R := by
    by_cases h : Nat.Prime R
    · exact Or.inl h.minFac_eq.symm
    · right
      rw [← pow_two]
      exact Nat.minFac_sq_le_self hpos h
  exact tail_cases n v d f R.minFac R hprime hsquare x y z w u q hx hy hz hw hu hq
    h1 h2 h3 h4 h5 h6 supp heq hs hl h3n h11 hd

end P43

-- Branch module MP47
open CommonD
namespace P47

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

end P47

namespace P47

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

end P47

namespace P47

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

end P47

namespace P47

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

end P47

namespace P47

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

end P47

namespace P47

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

end P47

namespace P47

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

end P47

-- Branch module MP53
open CommonD
namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53


namespace P53
open StandardD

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
  closes [(3, 2, true), (5, 2, false), (37, 1, false)] 49 7 (10 ^ 21)

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m d x y z w u q R v F : ℕ, d.Prime → x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  53 ≤ d → d < x → x < y → y < z → z < w → w < u → u < q →
  m = 37*d*x*y*z*w*u*q*(37^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : Six := by
  unfold Six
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

end P53

namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53

namespace P53.SieveAfter37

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

end P53.SieveAfter37

namespace P53.SieveAfter37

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

end P53.SieveAfter37
namespace P53
open StandardD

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

end P53

namespace P53.TwoSquares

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

end P53.TwoSquares

namespace P53.Sieve37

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

end P53.Sieve37

namespace P53.Sieve37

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

end P53.Sieve37

namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53

namespace P53
open StandardD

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

end P53

-- Branch module MFortyOne
open CommonD
namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne


def Case41 : Prop :=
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
  closes [(3, 2, true), (5, 2, false), (41, 1, false)] 43 7 (10 ^ 21)

namespace FortyOne
open StandardD

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m d x y z w u q R v F : ℕ, d.Prime → x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  43 ≤ d → d < x → x < y → y < z → z < w → w < u → u < q →
  m = 41*d*x*y*z*w*u*q*(41^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : Case41 := by
  unfold Case41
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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne.Six41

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

end FortyOne.Six41

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne.Sieve41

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

end FortyOne.Sieve41

namespace FortyOne.Sieve41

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

end FortyOne.Sieve41

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

namespace FortyOne
open StandardD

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

end FortyOne

-- Branch module MOddSix
open CommonD
namespace OddSix
open StandardD

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 47 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 47 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_base : Dense (43*47) := by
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

end OddSix

namespace OddSix
open StandardD

set_option maxHeartbeats 2200000 in
lemma seedBase {m : ℕ} (h43 : 43 ∣ m) (h47 : 47 ∣ m) :
    Fills (pool m 47) (110+178*47) := by
  have h0 := seed
  have h1 := h0.addOne (d := 43) (by decide) (by decide)
  have h2 := h1.addOne (d := 47) (by decide) (by decide)
  have h3 := h2.addOne (d := 129) (by decide) (by decide)
  have h4 := h3.addOne (d := 215) (by decide) (by decide)
  have h5 := h4.addOne (d := 387) (by decide) (by decide)
  have h6 := h5.addOne (d := 645) (by decide) (by decide)
  have h7 := h6.addOne (d := 1075) (by decide) (by decide)
  have h8 := h7.addOne (d := 1935) (by decide) (by decide)
  have h9 := h8.addOne (d := 3225) (by decide) (by decide)
  have h10 := h9.addOne (d := 141) (by decide) (by decide)
  have h11 := h10.addOne (d := 235) (by decide) (by decide)
  have h12 := h11.addOne (d := 423) (by decide) (by decide)
  refine h12.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨47,h47,by decide,9,by decide,by decide⟩
  · exact ⟨47,h47,by decide,5,by decide,by decide⟩
  · exact ⟨47,h47,by decide,3,by decide,by decide⟩
  · exact ⟨43,h43,by decide,75,by decide,by decide⟩
  · exact ⟨43,h43,by decide,45,by decide,by decide⟩
  · exact ⟨43,h43,by decide,25,by decide,by decide⟩
  · exact ⟨43,h43,by decide,15,by decide,by decide⟩
  · exact ⟨43,h43,by decide,9,by decide,by decide⟩
  · exact ⟨43,h43,by decide,5,by decide,by decide⟩
  · exact ⟨43,h43,by decide,3,by decide,by decide⟩
  · exact ⟨47,h47,by decide,1,by decide,by decide⟩
  · exact ⟨43,h43,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 47) hd

end OddSix

namespace OddSix
open StandardD

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h43 : 43 ∣ m) (h47 : 47 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 47 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 47
    · subst d
      exact seedBase h43 h47
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 43*47 ∣ m)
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

end OddSix


namespace OddSix
open StandardD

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
  closes [(3, 2, true), (5, 2, false), (43, 1, false), (47, 1, false)] 49 6 (10 ^ 21)

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q L v : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  49 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 43*47*x*y*z*w*u*q*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p = 43 ∨ p = 47 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : Six := by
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
  obtain rfl : 43 = c := hc.2.1
  obtain rfl : 47 = d := hd.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 43^c' * (47^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let L := 43^(c'-1) * 47^(d'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 43*47*x*y*z*w*u*q*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 43 c' hc.2.2.1, splitpow 47 d' hd.2.2.1,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 43 ∨ p = 47 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp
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
    have small (p : ℕ) (hp : p.Prime) (hlt : p < 43) : Nat.Coprime p m :=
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

end OddSix

namespace OddSix
open StandardD

set_option maxHeartbeats 1200000 in
/-- At least one of the first four tail primes is a singleton. -/
theorem congruences (n x y z w u q L : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (heq : n = 225*43*47*x*y*z*w*u*q*L) (hp : 0 < n) (hs : n < 10^21)
    (hbad : ¬ 47 ∣ L) : 12 ∣ ∑ d ∈ n.divisors, d := by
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
    have hy' : 49 ≤ y := by omega
    have hz' : 49 ≤ z := by omega
    have hw' : 49 ≤ w := by omega
    have hu' : 49 ≤ u := by omega
    have hq' : 49 ≤ q := by omega
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*43*47*49*49*49*49*49*49*(49*49*49*49) := by decide
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ h1) hy') hz') hw') hu') hq')
        ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz') hw').trans hl)
  obtain ⟨a,t,r,s,ha,ht,hr,sp,alo,tlo,rlo,slo,au,at',ar,as',aL,prod⟩ :
      ∃ a t r s : ℕ, a.Prime ∧ t.Prime ∧ r.Prime ∧ s.Prime ∧
        49 ≤ a ∧ 49 ≤ t ∧ 49 ≤ r ∧ 49 ≤ s ∧ a < u ∧ a ≠ t ∧ a ≠ r ∧ a ≠ s ∧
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
  let M := 225*43*47*t*r*s*u*q*L
  have haM : a.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 47) : a.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) ha
    unfold M
    rw [show 225 = 15*15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 43 (by decide) (by decide)⟩, small 47 (by decide) (by decide)⟩,
      (Nat.coprime_primes ha ht).mpr at'⟩, (Nat.coprime_primes ha hr).mpr ar⟩,
      (Nat.coprime_primes ha sp).mpr as'⟩, (Nat.coprime_primes ha hu).mpr au.ne⟩,
      (Nat.coprime_primes ha hq).mpr (by omega)⟩, ha.coprime_iff_not_dvd.mpr aL⟩
  have h6m : 6 ∣ ∑ d ∈ M.divisors, d := by
    have hm : M = 47*(225*43*t*r*s*u*q*L) := by unfold M; ac_rfl
    rw [hm]
    apply (show 6 ∣ 47+1 by decide).trans
    have hpr : Nat.Prime 47 := by decide
    apply sigma_dvd 47 _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hr).mpr (by omega)⟩, (Nat.coprime_primes hpr sp).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hu).mpr (by omega)⟩, (Nat.coprime_primes hpr hq).mpr (by omega)⟩,
      hpr.coprime_iff_not_dvd.mpr hbad⟩
  have hn : n = a*M := by
    rw [heq, show 225*43*47*x*y*z*w = 225*43*47*(x*y*z*w) by ac_rfl, prod]
    unfold M
    ac_rfl
  have ha2 : 2 ∣ a+1 := by have := ha.eq_two_or_odd; omega
  rw [hn, haM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr ha, add_comm 1]
  exact Nat.mul_dvd_mul ha2 h6m

end OddSix

namespace OddSix
open StandardD

private theorem boundsSix (n L : ℕ) (x y z w u q : ℕ) (_hx : x.Prime) (_hy : y.Prime) (_hz : z.Prime) (_hw : w.Prime) (_hu : u.Prime) (_hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*47*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L) :
    x ≤ 43*47 ∧ y ≤ 43*47*x ∧ z ≤ 43*47*x*y ∧ q ≤ 43*47*x*y*z := by
  have h0b : x ≤ 2021 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*47*2021*2021*2021*2021*2021*2021*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 2021 ≤ x)) (by omega : 2021 ≤ y)) (by omega : 2021 ≤ z)) (by omega : 2021 ≤ w)) (by omega : 2021 ≤ u)) (by omega : 2021 ≤ q)) hL
  have h1b : y ≤ 99029 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*47*49*99029*99029*99029*99029*99029*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 49 ≤ x)) (by omega : 99029 ≤ y)) (by omega : 99029 ≤ z)) (by omega : 99029 ≤ w)) (by omega : 99029 ≤ u)) (by omega : 99029 ≤ q)) hL
  have h2b : z ≤ 4852421 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*47*49*49*4852421*4852421*4852421*4852421*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 49 ≤ x)) (by omega : 49 ≤ y)) (by omega : 4852421 ≤ z)) (by omega : 4852421 ≤ w)) (by omega : 4852421 ≤ u)) (by omega : 4852421 ≤ q)) hL
  have h3b : q ≤ 237768629 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*47*49*49*49*49*49*237768629*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 49 ≤ x)) (by omega : 49 ≤ y)) (by omega : 49 ≤ z)) (by omega : 49 ≤ w)) (by omega : 49 ≤ u)) (by omega : 237768629 ≤ q)) hL
  have hby := Nat.mul_le_mul_left (43*47) h1
  have hbz := Nat.mul_le_mul hby (by omega : 49 ≤ y)
  have hbq := Nat.mul_le_mul hbz (by omega : 49 ≤ z)
  exact ⟨h0b, h1b.trans hby, h2b.trans hbz, h3b.trans hbq⟩

theorem blockDense (n m L : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*47*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 43*47*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) : Dense m := by
  obtain ⟨ax,ay,az,aq⟩ := boundsSix n L x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hb hL
  have hdx := dense_mul _ x (by decide) hx.pos ax dense_base
  have hdy := dense_mul _ y (by omega) hy.pos ay hdx
  have hdz := dense_mul _ z (by omega) hz.pos az hdy
  exact dense_of m _ (by omega : 47 ≤ 43*47*x*y*z) hdz hm (fun p pr d => (hp p pr d).trans aq)

end OddSix

namespace OddSix
open StandardD

def candidates : List ℕ := [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277]

set_option maxHeartbeats 2500000 in
theorem primeList : ∀ k ∈ List.range 230, Nat.Prime (k+49) → (k+49)%3 = 1 →
    k+49 ∈ candidates := by decide +kernel

set_option maxHeartbeats 6000000 in
/-- Check necessary divisibilities after writing j modulo the smallest prime p.
First filter the remainder r, then inspect j = r+p*(64*i+l). -/
theorem excludeOne : ∀ p ∈ candidates, p ≤ 203 →
    ∀ r ∈ List.range p, p ∣ 1164842493+1280675968*r →
    ∀ i ∈ List.range ((36534/p)/64+1), ∀ l ∈ List.range 64,
    let j := r+p*(64*i+l)
    let Q := 1164842493+1280675968*j
    let U := 19439032+21372075*j
    p+1 ∣ 2*U → Q%3 = 1 → j ≤ 36534 →
    ∀ y ∈ candidates, p < y → y ∣ Q → ¬y+1 ∣ 2*U := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem exclude25 : ∀ p ∈ candidates, p ≤ 203 →
    ∀ j ∈ List.range 58, p ∣ 23832464517+32264771968*j →
      ¬p+1 ∣ 2*(394663582+534301875*j) := by
  decide +kernel

end OddSix

namespace OddSix
open StandardD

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
    (hx' : x ≤ 203) (hp : 0 < x) (hxy : x < y) (hj : j ≤ 36534)
    (hxq : x ∣ 1164842493+1280675968*j) (hyq : y ∣ 1164842493+1280675968*j)
    (hxu : x+1 ∣ 2*(19439032+21372075*j)) (hyu : y+1 ∣ 2*(19439032+21372075*j))
    (h3 : (1164842493+1280675968*j)%3 = 1) : False := by
  have hr : x ∣ 1164842493+1280675968*(j%x) := by
    have e := (Nat.mod_add_div j x).symm
    rw [e, Nat.mul_add, Nat.mul_left_comm 1280675968 x, ← Nat.add_assoc] at hxq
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
    (pairs : A = 40021124 ∧ B = 21372075 ∨ A = 1008274124 ∧ B = 534301875)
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
  · obtain ⟨j, rfl, rfl⟩ := progression 21372075 1280675968 1164842493 19439032
      Q U (by decide) (by decide) hel
    have hj : j ≤ 36534 := by
      by_contra! h
      have := Nat.mul_le_mul_left 21372075
        (Nat.add_le_add_left (Nat.mul_le_mul_left 1280675968 h) 1164842493)
      exact (show ¬21372075*(1164842493+1280675968*36535) < 10^21 by decide)
        (lt_of_le_of_lt this hq)
    exact useOne x y j hx hy hx' hp hxy hj hxq hyq hxu hyu h3
  · obtain ⟨j, rfl, rfl⟩ := progression 534301875 32264771968 23832464517 394663582
      Q U (by decide) (by decide) hel
    have hj : j < 58 := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_left 534301875
        (Nat.add_le_add_left (Nat.mul_le_mul_left 32264771968 h) 23832464517)
      exact (show ¬534301875*(23832464517+32264771968*58) < 10^21 by decide)
        (lt_of_le_of_lt this hq)
    exact exclude25 x hx hx' j (List.mem_range.mpr hj) hxq hxu

end OddSix

namespace OddSix
open StandardD

private lemma two_extra {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) : 2 ∣ p+1 := by
  have := hp.eq_two_or_odd
  omega

private lemma mod3prime (p V : ℕ) (hp : p.Prime) (hl : 49 ≤ p) (hd : p+1 ∣ V)
    (hv : ¬3 ∣ V) : p%3 = 1 := by
  have h₁ : ¬3 ∣ p := fun h =>
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).not_lt (by omega)
  have h₂ : ¬3 ∣ p+1 := fun h => hv (h.trans hd)
  omega

private lemma within (p : ℕ) (hp : p.Prime) (hl : 49 ≤ p) (hh : p ≤ 278)
    (h : p%3 = 1) : p ∈ candidates := by
  have ht := primeList (p-49) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at ht
  exact ht hp h

set_option maxHeartbeats 1400000 in
theorem noGap (A B x y z w u q : ℕ)
    (pairs : A = 40021124 ∧ B = 21372075 ∨ A = 1008274124 ∧ B = 534301875)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : B*(x*y*z*w*u*q) < 10^21) (e : ℕ) (he : e = 2 ∨ e = 22)
    (hs : A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) = 2*(B*(x*y*z*w*u*q))+e) : False := by
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have bmin : 21372075 ≤ B := by omega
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
    exact (show ¬49*279*279*279*279*279 ≤ 71457537251707 by decide) (this.trans hsmall)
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

end OddSix

namespace OddSix
open StandardD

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

lemma ds_five (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 49 ≤ p → Nat.Coprime A p)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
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

lemma ds_six (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 49 ≤ p → Nat.Coprime A p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    ds (A*x*y*z*w*u*q) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) := by
  have c : Nat.Coprime (A*x*y*z*w*u) q := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨ha q hq (by omega), (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩, (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩, (Nat.coprime_primes hu hq).mpr (by omega)⟩
  rw [ds_append hq c, ds_five A ha x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, Nat.mul_assoc]

lemma ds_seed (b d f : ℕ) :
    ds (9*5^b*43^d*47^f) = 13*ds (5^b)*ds (43^d)*ds (47^f) := by
  have h₁ : Nat.Coprime (9*5^b) (43^d) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 43).pow_left _⟩
  have h₂ : Nat.Coprime (9*5^b*43^d) (47^f) := by
    apply Nat.Coprime.pow_right
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨by decide, (by decide : Nat.Coprime 5 47).pow_left _⟩,
      (by decide : Nat.Coprime 43 47).pow_left _⟩
  rw [ds_mul h₂, ds_mul h₁, ds_mul ((by decide : Nat.Coprime 9 5).pow_right b),
    show ds 9 = 13 by decide]

lemma seedCop (b d f p : ℕ) (hp : p.Prime) (hl : 49 ≤ p) : Nat.Coprime (9*5^b*43^d*47^f) p := by
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 47) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left b⟩,
    (sm 43 (by decide) (by decide)).pow_left d⟩, (sm 47 (by decide) (by decide)).pow_left f⟩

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

lemma sum47_1 : ds (47^1) = 48 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 47)]
  decide

lemma sum47_2 : ds (47^2) = 2257 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 47)]
  decide

lemma sum47_3 : ds (47^3) = 106080 := by
  unfold ds
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 47)]
  decide

lemma deficientBound (n T : ℕ) (ht : T ∈ n.properDivisors)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) : ds T < 2*T := by
  have h := hd T ht
  unfold Nat.Deficient at h
  unfold ds
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
  omega

end OddSix

namespace OddSix
open StandardD

/-- For each possible distinguished prime, pick a coefficient M for the
five-variable arithmetic–geometric mean inequality. -/
lemma chooseM (B S p c : ℕ) (_hp : p.Prime) (hl : 49 ≤ p)
    (h : B=454725 ∧ S=851136 ∧ p≤97 ∧ c=5170) :
    ∃ M : ℕ, 0 < M ∧ 10^21 ≤ B*p*c*M^5 ∧ M*(2*(B*p)) ≤ S*(p+1)*(M+5) := by
  let M := (5*S*(p+1))/(2*B*p-S*(p+1))
  refine ⟨M, ?_⟩
  unfold M
  rcases h with ⟨rfl,rfl,hu,rfl⟩
  · have test : ∀ r ∈ Finset.Icc 49 97,
        let m := (5*851136*(r+1))/(2*454725*r-851136*(r+1))
        0 < m ∧ 10^21 ≤ 454725*r*5170*m^5 ∧ m*(2*(454725*r)) ≤ 851136*(r+1)*(m+5) := by
      decide +kernel
    exact test p (Finset.mem_Icc.mpr ⟨hl,hu⟩)

set_option maxHeartbeats 1000000 in
theorem fiveCase (n B S p c r : ℕ) (hB : 0 < B)
    (hp : p.Prime) (hl : 49 ≤ p)
    (hcases : B=454725 ∧ S=851136 ∧ p≤97 ∧ c=5170)
    (hds : ds B = S) (hcop : ∀ a : ℕ, a.Prime → 49 ≤ a → Nat.Coprime B a)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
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

end OddSix

namespace OddSix
open StandardD

theorem large_case (n t : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*47*x*y*z*w*u*q*(47*t)) (hb : n < 10^21)
    (ht : 110 ≤ t) (hd : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hx' : x ≤ 97 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*47*98*98*98*98*98*98*(47*110) := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 98 ≤ x)) (by omega : 98 ≤ y)) (by omega : 98 ≤ z)) (by omega : 98 ≤ w)) (by omega : 98 ≤ u)) (by omega : 98 ≤ q)) (Nat.mul_le_mul_left _ ht)
  have hs : ds 454725 = 851136 := by
    rw [show 454725 = 9*5^2*43^1*47^1 by decide]
    rw [ds_seed, sum5_2, sum43_1, sum47_1]
  exact fiveCase n 454725 851136 x 5170 (47*t) (by decide) hx h1
    ⟨rfl,rfl,hx',rfl⟩ hs (seedCop 2 1 1)
    y z w u q hy hz hw hu hq (by omega) h3 h4 h5 h6
    (by omega) (by rw [he]; ring) (by omega) hb hd

end OddSix

namespace OddSix
open StandardD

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

private lemma pair_mod (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hl : 49 ≤ x) (hm : 49 ≤ y) :
    ((x+1)*(y+1))%3 = 0 ∨ ((x+1)*(y+1))%3 = 1 := by
  have evenmod (a : ℕ) (ha : a.Prime) (h : 49 ≤ a) :
      (a+1)%3 = 0 ∨ (a+1)%3 = 2 := by
    have h₁ : ¬3 ∣ a := fun hd =>
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp hd).not_lt (by omega)
    omega
  rw [Nat.mul_mod]
  rcases evenmod x hx hl with e|e <;> rcases evenmod y hy hm with f|f <;> rw [e,f] <;> decide

set_option maxHeartbeats 1700000 in
theorem one_repeat (n p : ℕ) (hp : p.Prime) (hl : 49 ≤ p)
(x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p)
    (he : n = 21372075*x*y*z*w*u*p*p) (h3n : 3 ∣ n) :
    GoodSigma n := by
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)
  have hcop (a : ℕ) (ha : a.Prime) (hh : 49 ≤ a) : Nat.Coprime 21372075 a := seedCop 2 1 2 a ha hh
  have hds : ds 21372075 = 40021124 := by
    rw [show 21372075 = 9*5^2*43^1*47^2 by decide, ds_seed, sum5_2, sum43_1, sum47_2]
  have h11 : ¬11 ∣ n := by
    apply (show Nat.Prime 11 by decide).coprime_iff_not_dvd.mp
    rw [he]
    have cn (a : ℕ) (ha : a.Prime) (h : 49 ≤ a) : Nat.Coprime 11 a :=
      (Nat.coprime_of_lt_prime (by decide) (by omega) ha).symm
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,cn x hx h1⟩,cn y hy (by omega)⟩,cn z hz (by omega)⟩,
      cn w hw (by omega)⟩,cn u hu (by omega)⟩,cn p hp hl⟩,cn p hp hl⟩
  have cp : Nat.Coprime (21372075*x*y*z*w*u) (p^2) := by
    apply Nat.Coprime.pow_right
    obtain ⟨hxp,hyp,hzp,hwp,hup⟩ := hne
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨hcop p hp hl, (Nat.coprime_primes hx hp).mpr hxp⟩,
      (Nat.coprime_primes hy hp).mpr hyp⟩, (Nat.coprime_primes hz hp).mpr hzp⟩,
      (Nat.coprime_primes hw hp).mpr hwp⟩, (Nat.coprime_primes hu hp).mpr hup⟩
  have hs : ds n = 40021124*(p*p+p+1)*V := by
    have ep : n = 21372075*x*y*z*w*u*p^2 := by rw [he, pow_two]; ac_rfl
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
  have bad : (40021124*(p*p+p+1)*V)%3 = 2 := by omega
  unfold V at bad
  rw [Nat.mul_assoc ((x+1)*(y+1)) (z+1), Nat.mul_mod, Nat.mul_mod 40021124, Nat.mul_mod _ (u+1),
    Nat.mul_mod ((x+1)*(y+1)) ((z+1)*(w+1))] at bad
  rcases hp3 with a|a <;> rcases hu3 with b|b <;> rcases hxy with c|c <;>
    rcases hzw with d|d <;> rw [a,b,c,d] at bad <;> revert bad <;> decide

set_option maxHeartbeats 1700000 in
theorem tail_repeated (n t : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*47*x*y*z*w*u*q*(47*t))
    (ht : t.Prime) (hl : 49 ≤ t)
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

end OddSix

namespace OddSix
open StandardD

set_option maxHeartbeats 1800000 in
theorem exact_case (n t : ℕ)
(x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 49 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*47*x*y*z*w*u*q*(47*t)) (hb : n < 10^21)
    (ht : t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 43 ∨ t = 47) : GoodSigma n := by
  let Q := x*y*z*w*u*q
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have h3n : 3 ∣ n := by
    rw [he]
    repeat apply dvd_mul_of_dvd_left
    decide
  have calcSum (b d f : ℕ) (heq : n = 9*5^b*43^d*47^f*x*y*z*w*u*q) :
      ds n = 13*ds (5^b)*ds (43^d)*ds (47^f)*V := by
    rw [heq, ds_six _ (seedCop b d f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_seed]
  have done (A B : ℕ) (pairs : A=40021124 ∧ B=21372075 ∨ A=1008274124 ∧ B=534301875)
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
    rw [sum5_2,sum43_1,sum47_2] at hs
    exact done 40021124 21372075 (Or.inl ⟨rfl,rfl⟩) (by unfold Q; rw [he]; ring) hs
  · have hs := calcSum 3 1 2 (by rw [he]; ring)
    rw [sum5_3,sum43_1,sum47_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact dvd_mul_of_dvd_left (by decide) _
  · have hs := calcSum 4 1 2 (by rw [he]; ring)
    rw [sum5_4,sum43_1,sum47_2] at hs
    exact done 1008274124 534301875 (Or.inr ⟨rfl,rfl⟩) (by unfold Q; rw [he]; ring) hs
  · have hs := calcSum 2 2 2 (by rw [he]; ring)
    rw [sum5_2,sum43_2,sum47_2] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    have tu : 2 ∣ u+1 := by have := hu.eq_two_or_odd; omega
    have tq : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
    have hv : 4 ∣ V := by
      unfold V
      rw [Nat.mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul tu tq) _
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*31*1893*2257) hv
  · have hs := calcSum 2 1 3 (by rw [he]; ring)
    rw [sum5_2,sum43_1,sum47_3] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact dvd_mul_of_dvd_left (by decide) _

end OddSix

namespace OddSix
open StandardD

/-- Prime support restricts t below 110. -/
private lemma small_factor : ∀ t ∈ Finset.Icc 1 109,
    (∀ p ∈ Finset.Icc 2 109, Nat.Prime p → p ∣ t → p = 5 ∨ p = 43 ∨ p = 47 ∨ 49 ≤ p) →
    (t = 1 ∨ t = 5 ∨ t = 25 ∨ t = 43 ∨ t = 47) ∨ (Nat.Prime t ∧ 49 ≤ t) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem discharge : BlockStatement := by
  intro m x y z w u q L v hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*43*47*x*y*z*w*u*q*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! h
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hb : 43*47*x*y*z ∣ m := by
    refine ⟨w*u*q*L, ?_⟩
    rw [he]; ac_rfl
  have hpq (p : ℕ) (pr : p.Prime) (d : p ∣ m) : p ≤ q := by
    have := hp p pr d
    omega
  have hden := blockDense _ m (5^v*L) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
    heq hs hL hb hpq
  have hbase : 43*47 ∣ m := dvd_trans ⟨x*y*z, by ac_rfl⟩ hb
  have h3n : 3 ∣ 225*(5^v*m) := dvd_mul_of_dvd_left (by decide) _
  refine no_weird m v hm hc hbase hden ?_ hweird hd
  by_cases h47 : 47 ∣ 5^v*L
  · obtain ⟨t, ht⟩ := h47
    rw [ht] at heq hL
    by_cases h110 : 110 ≤ t
    · exact (large_case _ t x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
        heq hs h110 hd).elim
    have hLm : L ∣ m := he.symm ▸ dvd_mul_left L (43*47*x*y*z*w*u*q)
    have htL : t ∣ 5^v*L := by rw [ht]; exact dvd_mul_left _ _
    have hsupp (p : ℕ) (hpr : p.Prime) (hpt : p ∣ t) :
        p = 5 ∨ p = 43 ∨ p = 47 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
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
    (congruences _ x y z w u q (5^v*L) hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq hn hs h47)

end OddSix

-- Branch module MOddSeven
open CommonD
namespace OddSeven
open StandardD

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 43 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 43 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_start (d : ℕ) (hd : 0 < d) (hu : d ≤ 67*43) : Dense (43*d) := by
  intro x hx hxm
  by_cases h : x ≤ 67*43
  · exact ⟨43,dvd_mul_right _ _,by decide,hx,h⟩
  · have : 43 < d := by omega
    exact ⟨d,dvd_mul_left _ _,by omega,by omega,by omega⟩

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

end OddSeven

namespace OddSeven
open StandardD

set_option maxHeartbeats 2200000 in
set_option maxHeartbeats 2400000 in
private lemma bridge : Fills (insert 129 (insert 43 (↑digits : Set ℕ))) 282 := by
  intro t hl hu
  by_cases h : t ≤ 153
  · exact ((seed.addOne (d := 43) (by decide) (by decide)) t hl h).enlarge (Set.subset_insert _ _)
  by_cases h' : 197 ≤ t
  · obtain ⟨S,hs,he⟩ := (seed.addOne (d := 43) (by decide) (by decide)) (t-129)
      (by omega) (by omega)
    refine ⟨insert 129 S, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact Set.mem_insert _ _
      exact Set.mem_insert_of_mem _ (hs _ hv)
    · have hn : 129 ∉ S := fun hS => (by decide : 129 ∉ insert 43 (↑digits : Set ℕ)) (hs _ hS)
      rw [Finset.sum_insert hn, he]
      omega
  interval_cases t
  · exact ⟨{1, 3, 5, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 25, 75, 43}, by decide, by decide⟩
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
  · exact ⟨{1, 3, 5, 15, 25, 75, 43}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 15, 25, 75, 43}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 25, 75, 43}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{5, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 43, 129}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 9, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 25, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{3, 9, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{5, 9, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 5, 25, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15, 45, 75, 43}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15, 45, 75, 43}, by decide, by decide⟩

lemma seedBase {m : ℕ} (h43 : 43 ∣ m) :
    Fills (pool m 43) (110+178*43) := by
  have h2 := bridge
  have h3 := h2.addOne (d := 215) (by decide) (by decide)
  have h4 := h3.addOne (d := 387) (by decide) (by decide)
  have h5 := h4.addOne (d := 645) (by decide) (by decide)
  have h6 := h5.addOne (d := 1075) (by decide) (by decide)
  have h7 := h6.addOne (d := 1935) (by decide) (by decide)
  have h8 := h7.addOne (d := 3225) (by decide) (by decide)
  refine h8.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨43,h43,by decide,75,by decide,by decide⟩
  · exact ⟨43,h43,by decide,45,by decide,by decide⟩
  · exact ⟨43,h43,by decide,25,by decide,by decide⟩
  · exact ⟨43,h43,by decide,15,by decide,by decide⟩
  · exact ⟨43,h43,by decide,9,by decide,by decide⟩
  · exact ⟨43,h43,by decide,5,by decide,by decide⟩
  · exact ⟨43,h43,by decide,3,by decide,by decide⟩
  · exact ⟨43,h43,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 43) hd

end OddSeven

namespace OddSeven
open StandardD

/-- The exceptional sums 2 and 22 have been eliminated arithmetically.
The induction step adds the eight distinct divisors d,3d,...,75d, of total
weight 178d. Each interval is long enough to meet its translate. -/
theorem coverage (m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (h43 : 43 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 43 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 43
    · subst d
      exact seedBase h43
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 43 ∣ m)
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

end OddSeven

namespace OddSeven
open StandardD

set_option maxHeartbeats 1600000 in
theorem sevenBounds (n m L d x y z w u q : ℕ)
    (hd : d.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h0 : 53 ≤ d) (h1 : d < x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*43*d*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 43*d*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) :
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
      10^21 ≤ 225*43*53*59*61*67*71*73*79*24000 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 59 ≤ x)) (by omega : 61 ≤ y)) (by omega : 67 ≤ z)) (by omega : 71 ≤ w)) (by omega : 73 ≤ u)) (by omega : 79 ≤ q)) h
  have upd : d ≤ 2881 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*2881*2881*2881*2881*2881*2881*2881*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 2881 ≤ d)) (by omega : 2881 ≤ x)) (by omega : 2881 ≤ y)) (by omega : 2881 ≤ z)) (by omega : 2881 ≤ w)) (by omega : 2881 ≤ u)) (by omega : 2881 ≤ q)) hL
  have upx : x ≤ 2279 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*53*2279*2279*2279*2279*2279*2279*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 2279 ≤ x)) (by omega : 2279 ≤ y)) (by omega : 2279 ≤ z)) (by omega : 2279 ≤ w)) (by omega : 2279 ≤ u)) (by omega : 2279 ≤ q)) hL
  have upy : y ≤ 120787 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*53*53*120787*120787*120787*120787*120787*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 53 ≤ x)) (by omega : 120787 ≤ y)) (by omega : 120787 ≤ z)) (by omega : 120787 ≤ w)) (by omega : 120787 ≤ u)) (by omega : 120787 ≤ q)) hL
  have upz : z ≤ 6401711 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*53*53*53*6401711*6401711*6401711*6401711*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 53 ≤ x)) (by omega : 53 ≤ y)) (by omega : 6401711 ≤ z)) (by omega : 6401711 ≤ w)) (by omega : 6401711 ≤ u)) (by omega : 6401711 ≤ q)) hL
  have upq : q ≤ 339290683 := by
    by_contra! h
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*43*53*53*53*53*53*53*339290683*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 53 ≤ d)) (by omega : 53 ≤ x)) (by omega : 53 ≤ y)) (by omega : 53 ≤ z)) (by omega : 53 ≤ w)) (by omega : 53 ≤ u)) (by omega : 339290683 ≤ q)) hL
  have base := dense_start d hd.pos upd
  have bd := Nat.mul_le_mul_left 43 h0
  have bx' := Nat.mul_le_mul bd (by omega : 53 ≤ x)
  have by' := Nat.mul_le_mul bx' (by omega : 53 ≤ y)
  have bz' := Nat.mul_le_mul by' (by omega : 53 ≤ z)
  have dx := dense_mul _ x (by omega) hx.pos (upx.trans bd) base
  have dy := dense_mul _ y (by omega) hy.pos (upy.trans bx') dx
  have dz := dense_mul _ z (by omega) hz.pos (upz.trans by') dy
  exact ⟨dense_of m _ (by omega : 43 ≤ 43*d*x*y*z) dz hm
    (fun p pr h => (hp p pr h).trans (upq.trans bz')),small⟩

end OddSeven


namespace OddSeven
open StandardD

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
  closes [(3, 2, true), (5, 2, false), (43, 1, false)] 49 7 (10 ^ 21)

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m d x y z w u q R v F : ℕ, d.Prime → x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  53 ≤ d → d < x → x < y → y < z → z < w → w < u → u < q →
  m = 43*d*x*y*z*w*u*q*(43^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : Seven := by
  unfold Seven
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
  obtain rfl : 43 = c := hc.2.1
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
  let m := 43^c' * (d^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let R :=
    d^(d'-1) * x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 43*d*x*y*z*w*u*q*(43^(c'-1)*R) := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m R
    rw [splitpow 43 c' hc.2.2.1, splitpow d d' hdp0,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 43 ∨ p = d ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp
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

end OddSeven

namespace OddSeven
open StandardD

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

def weight (v f : ℕ) := 5^v*43^f
def base (v f : ℕ) := 9675 * weight v f
def geom (p k : ℕ) := ∑ i ∈ Finset.range (k+1), p^i
def coeff (v f : ℕ) := 13*geom 5 (v+2)*geom 43 (f+1)

lemma base_eq (v f : ℕ) : base v f = 9*5^(v+2)*43^(f+1) := by
  unfold base weight
  rw [pow_add, pow_add 43]
  ring

lemma ds_base (v f : ℕ) : ds (base v f) = coeff v f := by
  have cop : Nat.Coprime (9*5^(v+2)) (43^(f+1)) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_mul_iff_left.mpr ⟨by decide, (by decide : Nat.Coprime 5 43).pow_left _⟩
  rw [base_eq, ds_mul cop, ds_mul ((by decide : Nat.Coprime 9 5).pow_right _),
    show ds 9 = 13 by decide]
  unfold ds coeff geom
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 43)]

lemma base_cop (v f p : ℕ) (hp : p.Prime) (hl : 53 ≤ p) : Nat.Coprime (base v f) p := by
  rw [base_eq]
  have sm (q : ℕ) (hq : q ≠ 0) (he : q ≤ 43) : q.Coprime p :=
    (Nat.coprime_of_lt_prime hq (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨sm 9 (by decide) (by decide), (sm 5 (by decide) (by decide)).pow_left _⟩,
    (sm 43 (by decide) (by decide)).pow_left _⟩

abbrev patterns (v f : ℕ) : Prop :=
  let S := coeff v f
  let b := base v f
  let l := weight v f
  3 ∣ S ∨ 5 ∣ S ∨
    (S%3 = 2 ∧ 11 ∣ S ∧
    (l ≤ 452 → (S=17732 ∧ b=9675) ∨ (S=446732 ∧ b=241875)) ∧
    (l ≤ 8 → S=17732 ∧ b=9675))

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
    f (Finset.mem_range.mpr (small 43 f 3 (by decide) (by decide) (dvd_mul_left _ _))) hl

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

end OddSeven

namespace OddSeven
open StandardD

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

theorem good_of_pattern (n v f V : ℕ) (hn : Residues n) (he : ds n = coeff v f * V)
    (h4 : 4 ∣ V) (hw : weight v f < 24000)
    (hgap : coeff v f % 3 = 2 →
      (weight v f ≤ 452 → (coeff v f = 17732 ∧ base v f = 9675) ∨
        (coeff v f = 446732 ∧ base v f = 241875)) →
      (weight v f ≤ 8 → coeff v f = 17732 ∧ base v f = 9675) →
      coeff v f * V ≠ 2*n+2) : GoodSigma n := by
  obtain ⟨h3,h5,h11⟩ := hn
  change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
  rw [he]
  refine ⟨dvd_mul_of_dvd_right h4 _, ?_⟩
  rcases fixed_patterns v f hw with h|h|⟨h,ht,hlo,hsm⟩
  · have := dvd_mul_of_dvd_left h V
    omega
  · have := dvd_mul_of_dvd_left h V
    omega
  · refine ⟨hgap h hlo hsm,?_⟩
    have := dvd_mul_of_dvd_left ht V
    omega

lemma good_odd (n v f V : ℕ) (hn : Residues n) (he : ds n = coeff v f * V)
    (h4 : 4 ∣ V) (hw : weight v f < 24000) (hV : Res V 2) : GoodSigma n := by
  refine good_of_pattern n v f V hn he h4 hw ?_
  intro hc _ _
  have hs : Res (coeff v f) 2 := Or.inr hc
  have hs' : Res (coeff v f * V) 1 := hs.mul hV
  have := hn.1
  unfold Res at hs'
  omega

end OddSeven

namespace OddSeven.Sieve43

/-- The possible two smallest tail primes after reduction modulo three. -/
def choices : List ℕ := [61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229]

set_option maxHeartbeats 4000000 in
theorem few : ∀ j ∈ List.range 181, (j+53).Prime → (j+53)%3 = 1 → j+53 ∈ choices := by
  decide +kernel

/-- After absorbing the smallest prime x into the coefficients, the five
remaining primes have product T. A packed word provides one candidate inverse
per x. Lean verifies the modular identities and the exclusion of every
remaining residue using the two necessary divisibilities at y. -/
def hint (s x : ℕ) : ℕ := (s >>> (56*choices.idxOf x)) % (2^56)

abbrev Good (A B s : ℕ) : Prop :=
  ∀ x ∈ choices, x ≤ 182 → B*x^6 < 10^21 →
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
  [ 0x195a2b12d10000125314a2f700000466ae9fc90000181bf95a830000000000000000000cfcd9723b0000000000000000000ddacba57300000941a3a6e500000000000000000005d54e809d00000c898d8bd7000005501177a9,0x2224f4579700001cd34938a9000006aea611a3000000000000000000069aab945b0000000000000000000ea0fb7093000001c1402ac5000000000000000000112fc1b47d00000c124e1e7700000dae401a89,0,
    0xc2bb569ef0000208c47f1d100000d85cd93db00000000000000000005d2c657530000000000000000001573706c4b00000224cf6fcd0000000000000000000e4b87abc5000011b14292cf0000001ebda2b1,0,0x11e99c74d900001bad8f2f330000000000000000002472c2fa6b000000000000000000190cb983230000289919dc3500000000000000000017548cb86d0000153d5979c700000cfbdd5139,
    0x1e7c33641b0000000000000000000c1cb475930000000000000000000d3fcc5a8b00002698b9950d000000000000000000018af60a050000106332200f00001d7c367a71,0x1abb05f7a3000000000000000000104cabe11b0000275552917d0000000000000000000d8e519ef500001e6ac26a5f0000128dbda321,0x53c40319b0000000000000000000037b895d3000020c5d9568500000000000000000008f57b5abd0000285b6425b700000aad3bd5c9,
    0x4498ab3e3300001c4f2d60250000000000000000000e262f3add00000c9152bb9700000878f02f69,0x30cf378bc30000000000000000001a9ad33a3b000008d38bae5d00000000000000000001308b3b55000007ac216bff00002a7086e801,0x38aa0cb0730000000000000000004cae86386b0000000000000000000000000000000018b02f7d2500000000000000000036f81cf091,
    0x3bd6481a0b00000000000000000026242d89c3000029b92fe51500000000000000000009f2071d4d000011142dd2e700000d44353519,0x384f2f280b00000000000000000005b9e325c30000298710a8150000000000000000004f2f556fcd00000d4dce65e70000110c062419,0x6f515ffa7300000000000000000078160ef26b00002150e6412d000000000000000000000000000000004ac7380b6f00001c9d08f391,
    0,0x5c3a23d2fb0000000000000000000000000000000035c750b8a500000000000000000040234002dd00005a1c5a6c970000593e808369,0,
    0x5130035f1b00000000000000000000000000000000733691abf500005a74510b5f00001539a1f5a1,0xa38d0da48b0000213b96758d00000000000000000068c9463605000029878ff50f00003ea0fb8471,0x199413ef2300008d97961bb5000000000000000000923f82156d0000325cdc9ac700003635464d39,
    0x3a1579a0630000971d37caf50000000000000000001981d62f2d0000087a0fbe0700004cb8dc3e79,0x423ed7984b000096aca0cc4d0000000000000000000000000000000071a5823fcf0000227f6f8bb1,0xc55defcb5b00001b9cdf253d0000000000000000008c3a621135000034ebbb8c9f00006cb8816161,
    0x15b88ce89300007d99b1844500000000000000000011602981fd00009ac3d52577000010bd1ab309,0x446d82417300000000000000000000000000000000a86c966e9d00001f0c2eb5d700002ebf802e29,0,
    0x8c3c9d48ab000021dadc526d00000000000000000031f1b2b0650000ad47cbe0af000091c4451d51,0,0x57703483030000c4d2e741d500000000000000000000000000000000c3dbb9372700002807c25559,
    0x1001dd2942b0000aa38eb456d000000000000000000bd93df616500001b1e717a2f00006998f27a51,0xe20b29107b000108529cc21d0000000000000000010627612a1500002643df5e3f0000c236aae5c1,0x22dbd424f300000000000000000000000000000000b2e076bb1d0000ffa020a75700008cf75827a9,
    0,0x1bfeb4e2db000099fe389f3d0000000000000000001542747b3500010b6632e41f00000000000000,0x999b8c26cb00001026b31dcd0000000000000000001190d44fc50000c1b3585c4f000078b8c97731,
    0xc7a1666be30000219ec735f500000000000000000047e1fbfdad00001a306013870000d8457b31f9,0,0x1254047f60b00009ff762cd0d0000000000000000012fe95bb80500010e80258a8f0000ba68d39971,
    0x3556f8bf9b0000000000000000000000000000000079c86aedf5000113f44c40df0000c29cb879a1,0x228e0dee153000077a5f77e8500000000000000000045cf67753d0001487993033700013d504014c9,0,
    0xff9d3d425d0000000000000000011b930043550000000000000000008aa35dbf81,0x1ea822581ad0000000000000000018e318166250001207043c2ef0000d890ed8e11,0x1c4823d001500000000000000000063643161cd00010fe2795b67000149317b3019,
    0x19b291c64950000000000000000007aa6f0624d000000000000000000a31986ce19,0x14965bb742500007044f660ef00014b2db7c291,0x1f3ebb0d75d00000000000000000130869b97550000af1914f77f00017b4daa3381 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest0 : ∀ i ∈ List.range 48,
    let p := 53+6*(0+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints0.getD i 0) := by
  decide +kernel

def sqHints1 : List ℕ :=
  [ 0,0x2dc717a39050000000000000000011d0dd3613d0000c5b70fd937000078eadff049,0x18912725ff50001fae06b13df0000ae4ffd6c21,
    0x2196f437a8500022f5071598f0001f22a86e271,0x2d1fd0b46d00019ad797e2470001e564d96839,0xfaaadf7ead00000184e8d7870001434b40abf9,
    0,0x1e645f4f0b50000897162851f0000b1b7ebd261,0x23b3943f4fd0001cdbbedc0f70001823c1c7889,
    0x4c22d3399d00016ff3777f5700021b50907da9,0x120fe2d3295000245e1ad983f000214a153e5c1,0,
    0x321180eaf8d0000ca93407d2700000000000000,0xfdb091258d000109a6a5a8a700025dd6e24cd9,0x1e3621b92e50000000000000000017ae2ce9ad1,
    0x242b2aade15000000000000000001d522d3c5c1,0x14df4cc9c9d00019c8cf5a0d70000797d7e80a9,0xfb61c647fd0001f39f197d7700030ceee25889,
    0x223f8bfd2b50003665afd2b9f0000153f3545e1,0,0x362b2b35aad0003005871e507000318b7f455f9,
    0x375455764ed000130bf755cc70001f1150f5039,0,0,
    0x2b01a8c9dbd0001184a8e9cb700031b64074149,0x33f5b8215d000241bbf2c997000146eb7a31e9,0xdf51fc60d50002b54c18ebff0002e0d505a081,
    0x4342ac27a50000a64357426f00009de8c02691,0,0x3542f2431cd00014c2fcc56e700043968ec8119,
    0x2846ba7e02500042e8bf9906f0002cbd2fdbf91,0,0,
    0,0x389ef4e9a7500001ce094d35f000070ec070321,0x126160173050003bf25f33b0f000137c1939b71,
    0x23b09e4366d00033fc6996ac7000002d301a939,0x3c292138cad0000606ed62f070001d1977dc7f9,0x8ce251a1c50004c95aafafcf00052eea460731,
    0x4953a426d9f0000c706b4f261,0x11b8a85ea7d00010997d29d77000377d9779109,0x4edcfd7db1d00009b2e5681d70004406ca385a9,
    0x56d32f4fa150004faac565ebf0002ebc841f241,0x32f94869ee5000580150bd4af0003f49b448dd1,0,
    0,0x6b919e89465000556352f432f0004bc5f6d44d1,0x563a9e0e515000297d4c4453f00000000000000 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest1 : ∀ i ∈ List.range 48,
    let p := 53+6*(48+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints1.getD i 0) := by
  decide +kernel

def sqHints2 : List ℕ :=
  [ 0x526afd80629,0x727b48a877d00031ad70e78f70002bf5535bf89,0x103f8590db5000668d2dde21f0005f4235d3f61,
    0xa9ad3fb4c500074992e27c4f0004414a0c52b1,0x379b7425d2d0000396514308700000e04d17179,0x6d6f1084fed00039e9b16e447000457013c4eb9,
    0x42f78c2448f0001e545263571,0,0x63f82469d3d00072eb02b4137000519c45c6349,
    0x73a51a6cadd00009027846917000451616f3c69,0,0x2bff71ca8a500005ca75f11ef00072878d82d91,
    0x63d275f4d0007ba8d3b9e67000620db6aa899,0x6542a7f74d00000000000000000734e87e6619,0,
    0x353743cb1d5000183b509c47f00027dbf6a7181,0x902fe141add00030405530e17000246582011e9,0x2778401dbd000000000000000006402a3a75c9,
    0,0x5541e6b07850005a5f2a7c38f0005b8db526471,0xa33d181c16d00059ba0a7fa470007ed6d3a3d39,
    0x3356a5cefad00072be2fd258700015b99b430f9,0x98d185e8d4500043063ed444f00070c91fbd3b1,0,
    0x731e7d7e1fd00001a0869a0f70004f8909fa089,0x913af7a599d000a86b91b995700000000000000,0x6a6f771051500022fbce9c73f00078b1217d1c1,
    0x70aa12164e50007c9b4d1372f0002f65ea19cd1,0x380efcced0d0007f4fb0c6c27000a0d70badb59,0,
    0x1dde76df1e500081b233187af00068aa87e52d1,0x630dc8248950000aa34e595bf00078b34a4db41,0xa625ce1139d000753c21e85d700099b47d34929,
    0x9a7b7c7a97700093cd6c49209,0xfa5603ac61,0x2902acce6cf0008c40690bdb1,
    0,0x146c6ac42c70001c06d16eb39,0x964e7d1010f0007df9734d4f1,
    0x7adb9d2ef5f000663d9f44c21,0,0xa84a911549700014cea59ca69,
    0xb5f554b5cff000bddd10b0801,0x3cafd6b166f000948a2107711,0x505b9a291e700027d93574799,
    0,0xc6db748b86f0002cd4ff73311,0x8263af8c4ff000009c5e2ae81 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest2 : ∀ i ∈ List.range 48,
    let p := 53+6*(96+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints2.getD i 0) := by
  decide +kernel

def sqHints3 : List ℕ :=
  [ 0xe6e03730797000cfa9da83169,0,0xed70526035f000bc66df55fa1,
    0,0x2e0f8ca5ac7000b0f063e8239,0xc9a84d5190700052f4f729679,
    0x545443696cf0004f552834cb1,0xf1878cc49f0004f23c55c7e1,0xe8d998f7677000e0351601c09,
    0xc981407aad70005db22dfcf29,0xa0076daa2bf000750ca1f35c1,0xa26c803aaaf00008519b39751,
    0xcf0da7f9ba700000000000000,0,0,
    0x229aa447b3f00011f28033d41,0x1201903caa57000f136a7f07a9,0x3467d4318f700031666850389,
    0,0x89c3e5d4a4f0003517525b231,0x1057f11f5579,
    0xcd0c41c904700042079d8fd39,0xc30bac01e8f00075ea3dfb9f1,0x1175e34bb7df0009f5c1ebe0a1,
    0xc0df2ebc337000be564002ec9,0,0x89b0359bd81,
    0,0,0xb000e0a5119,
    0x1324f48e0a11,0x68ce76c7481,0x134fdf2fcfe9,
    0x4b812921e49,0xfc284a1fd21,0x8af552b40f1,
    0,0xa82447c9a79,0,
    0xc9705b85161,0,0x5c1faff96a9,
    0xa88f50e0f41,0xcafd9b8a051,0x1587cca14a59,
    0x157ca22676d9,0x161ba7fc3851,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest3 : ∀ i ∈ List.range 48,
    let p := 53+6*(144+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints3.getD i 0) := by
  decide +kernel

def sqHints4 : List ℕ :=
  [ 0x119f5b103a9,0x106e018ea989,0xae3c5babfe1,
    0x116970783d31,0x97cc9fab579,0,
    0xc7577cf12f1,0xd3fb82b9d21,0,
    0x4ab7246c069,0,0,
    0x181382bf1d19,0,0x10c444d94a11,
    0xd6545968801,0xb4b87ddc369,0x6c4ea717c9,
    0,0xe5fcfbc21f1,0xe9d06396eb9,
    0,0x16943aa257b1,0x87929563061,
    0x18d95f452389,0,0x1b8b35d72d41,
    0x17c8a03f3651,0x1474538b41d9,0x4756ac6e959,
    0x15f0868ecbd1,0,0,
    0x1bfb73681c09,0x18336c433461,0xbd9c0c2d631,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest4 : ∀ i ∈ List.range 48,
    let p := 53+6*(192+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints4.getD i 0) := by
  decide +kernel

def sqHints5 : List ℕ :=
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
theorem sqTest5 : ∀ i ∈ List.range 48,
    let p := 53+6*(240+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints5.getD i 0) := by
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
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints6.getD i 0) := by
  decide +kernel

def sqHints7 : List ℕ :=
  [ 0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sqTest7 : ∀ i ∈ List.range 16,
    let p := 53+6*(336+i)
    Good (17732*(p*p+p+1)) (9675*p^2) (sqHints7.getD i 0) := by
  decide +kernel

theorem sqGood (j : ℕ) (hj : j < 352) :
    let p := 53+6*j
    ∃ s, Good (17732*(p*p+p+1)) (9675*p^2) s := by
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
  [ 0x10d6ac2e76b000129c5c440ad00000000000000000083fbff452500011f06e9846f0000833c412c11,0x1f5a735428d00000000000000000062c1f890850000345dc0450f00011afeb61af1,0,
    0,0,0x24a1a8b24f50000b874b189df0002cd61fc2921,
    0x32c4dd04c4d00037374aa3767000334dc389b19,0x368cdcf983d00008a157ce8370002501cc44ec9,0x474841dd6c500012c5f40d14f00004751110631,
    0x35133432c650004166381292f00017000610dd1,0x52085e2b89d0000dd1aa020d70004483baae3a9,0x4f73b4cdfed00000000000000000354baee2639,
    0x29d34273b5500049e2f7b98ff00041412636881,0x6954b7becd50000ab52ba8dff00028d5bc2e301,0x1175cc08ac700057441c56eb9,
    0,0x59a99384c650005e4a9b6ba2f0002887a2e8dd1,0x4ad116fc4c50001b3c20deb4f00000000000000,
    0x28564f12dbd00023ee9752537000872d1f60e49,0x121fb39b66700059d98b5d199,0x39523a9dadf000a047b5a34a1,
    0xbb19787671f000c034fe658e1,0x5b5e3451b270004b5bff141d9,0xf16f7a395770004e564297709,
    0xe17ea96970f000bcbeb61f8f1,0xd1ba1c8b86f0004a948a47a91,0,
    0x7729b2afe79,0,0x8883acd1541,
    0x6c3458271f9,0xec5b2f380e9,0x1cc76b8fc11,
    0,0,0x19dea25b4cd9,
    0xe82d604a0e1,0,0x19ad3f817599,
    0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sq25Test0 : ∀ i ∈ List.range 40,
    let p := 53+6*(0+i)
    Good (446732*(p*p+p+1)) (241875*p^2) (sq25Hints0.getD i 0) := by
  decide +kernel

def sq25Hints1 : List ℕ :=
  [ 0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem sq25Test1 : ∀ i ∈ List.range 24,
    let p := 53+6*(40+i)
    Good (446732*(p*p+p+1)) (241875*p^2) (sq25Hints1.getD i 0) := by
  decide +kernel

theorem sq25Good (j : ℕ) (hj : j < 64) :
    let p := 53+6*j
    ∃ s, Good (446732*(p*p+p+1)) (241875*p^2) s := by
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
  [ 0,0,0,
    0,0x4421b3df5100006843da147300001e0e70a50d,0,
    0,0,0,
    0,0,0x7c491f9743700005937cc5e250004e5b214265b,
    0,0,0x8e0bd3f4d8500050a0c8c690f00050d689db071,
    0,0,0,
    0,0,0,
    0,0,0,
    0,0,0xf2f99b876a9,
    0,0,0,
    0,0x1cda058e3e3 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem cuTest0 : ∀ i ∈ List.range 32,
    let p := 53+2*(0+i)
    Good (17732*(p^3+p^2+p+1)) (9675*p^3) (cuHints0.getD i 0) := by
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
    0,0 ]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem cuTest1 : ∀ i ∈ List.range 26,
    let p := 53+2*(32+i)
    Good (17732*(p^3+p^2+p+1)) (9675*p^3) (cuHints1.getD i 0) := by
  decide +kernel

theorem cuGood (j : ℕ) (hj : j < 58) :
    let p := 53+2*j
    ∃ s, Good (17732*(p^3+p^2+p+1)) (9675*p^3) s := by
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

end OddSeven.Sieve43

namespace OddSeven.Sieve43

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
    (hy : y ∈ choices) (hx' : x ≤ 182) (hxy : x < y)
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

private lemma choice (x : ℕ) (hp : x.Prime) (hl : 53 ≤ x) (hh : x ≤ 233)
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
    (hr : (A = 17732*(p*p+p+1) ∧ B = 9675*p^2) ∨
      (A = 446732*(p*p+p+1) ∧ B = 241875*p^2) ∨
      (A = 17732*(p^3+p^2+p+1) ∧ B = 9675*p^3))
    (hb : B*53^6 < 10^21) (hA : ¬3 ∣ A) : ∃ s, Good A B s := by
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : p < 2160 := by
      by_contra! h
      exact (show ¬9675*2160^2*53^6 < 10^21 by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) hb)
    have t := sqGood ((p-53)/6) (by omega)
    dsimp only at t
    rw [← squareIndex hp hl (fun h => hA (Nat.dvd_mul_left_of_dvd h _))] at t
    exact t
  · have h : p < 432 := by
      by_contra! h
      exact (show ¬241875*432^2*53^6 < 10^21 by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) hb)
    have t := sq25Good ((p-53)/6) (by omega)
    dsimp only at t
    rw [← squareIndex hp hl (fun h => hA (Nat.dvd_mul_left_of_dvd h _))] at t
    exact t
  · have h : p < 168 := by
      by_contra! h
      exact (show ¬9675*168^3*53^6 < 10^21 by decide)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))) hb)
    have t := cuGood ((p-53)/2) (by omega)
    have odd := hp.eq_two_or_odd
    dsimp only at t
    rw [show 53+2*((p-53)/2)=p by omega] at t
    exact t

end OddSeven.Sieve43
namespace OddSeven
open StandardD

open Sieve43 in
set_option maxHeartbeats 1800000 in
theorem seven_sieve (A B p : ℕ) (hp : p.Prime) (hl : 53 ≤ p)
    (hr : (A = 17732*(p*p+p+1) ∧ B = 9675*p^2) ∨
      (A = 446732*(p*p+p+1) ∧ B = 241875*p^2) ∨
      (A = 17732*(p^3+p^2+p+1) ∧ B = 9675*p^3))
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
  have hB : 9675*53^2 ≤ B := by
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
  have hx' : x ≤ 182 := by
    by_contra! hx'
    exact (show ¬9675*53^2*183^6 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul hB (Nat.pow_le_pow_left hx' 6)) hmax)
  have hy' : y ≤ 233 := by
    by_contra! hy'
    have hmin : 53*234*234*234*234*234 ≤ Q := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 hy') (by omega)) (by omega)) (by omega)) (by omega)
    exact (show ¬9675*53^2*(53*234*234*234*234*234) < 10^21 by decide)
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

end OddSeven

namespace OddSeven
open StandardD

set_option maxHeartbeats 1200000 in
lemma plain (n v f d : ℕ) (hd : d.Prime) (hd0 : 53 ≤ d)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hdx : d < x) (hn : Residues n) (hwf : weight v f < 24000)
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
  exact good_odd n v f V hn hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) hwf
    ((hr.mul (resPrime hq (by omega))).mul (resPrime hd hd0))

set_option maxHeartbeats 1500000 in
lemma two_repeat (n v f p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp0 : 53 ≤ p) (hq0 : 53 ≤ q) (hpq : p ≠ q)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 53 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u)
    (hne : x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ w ≠ p ∧ u ≠ p) (hne' : x ≠ q ∧ y ≠ q ∧ z ≠ q ∧ w ≠ q ∧ u ≠ q)
    (hn : Residues n) (hwf : weight v f < 24000)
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
  exact good_odd n v f V hn hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) hwf
    ((hr.mul (resSquare p)).mul (resSquare q))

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
  obtain ⟨_,four⟩ := resFive x y z w u hx hy hz hw hu h1 h2 h3 h4 h5
  have hv : 4 ∣ V := dvd_mul_of_dvd_left four _
  rcases hc with ⟨he,ht⟩|⟨he,ht⟩
  · have hsmall : weight v f ≤ 452 := by
      have := Nat.mul_le_mul_left (weight v f) hp0
      omega
    have hs : ds n = coeff v f*((p*p+p+1)*V) := by
      rw [he, ds_mul (cpp.pow_right 2), ds_six _ (base_cop v f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_base, sqSum hp]
      unfold V
      ac_rfl
    refine good_of_pattern _ _ _ _ hn hs (dvd_mul_of_dvd_right hv _) (by omega) ?_
    intro _ low _
    have eq : n = base v f*p^2*Q := by rw [he]; unfold Q; ac_rfl
    rw [eq] at hb ⊢
    rw [← Nat.mul_assoc (coeff v f)]
    exact seven_sieve _ _ p hp hp0
      (by rcases low hsmall with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp)
      x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hb
  · have hsmall : weight v f ≤ 8 := by
      have := Nat.mul_le_mul_left (weight v f) (Nat.mul_le_mul hp0 hp0)
      omega
    have hs : ds n = coeff v f*((p^3+p^2+p+1)*V) := by
      rw [he, ds_mul (cpp.pow_right 3), ds_six _ (base_cop v f) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6, ds_base, cubeSum hp]
      unfold V
      ac_rfl
    refine good_of_pattern _ _ _ _ hn hs (dvd_mul_of_dvd_right hv _) (by omega) ?_
    intro _ _ low
    have eq : n = base v f*p^3*Q := by rw [he]; unfold Q; ac_rfl
    rw [eq] at hb ⊢
    rw [← Nat.mul_assoc (coeff v f)]
    exact seven_sieve _ _ p hp hp0 (by obtain ⟨a,b⟩ := low hsmall; rw [a,b]; simp)
      x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hb

end OddSeven

namespace OddSeven
open StandardD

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
      (by omega) (by omega) hn low (by rw [he, pow_two x]; ac_rfl)
  · exact two_repeat n v f p y hp hy hp0 (by omega) (by omega)
      x z w u q hx hz hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low (by rw [he, pow_two y]; ac_rfl)
  · exact two_repeat n v f p z hp hz hp0 (by omega) (by omega)
      x y w u q hx hy hw hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low (by rw [he, pow_two z]; ac_rfl)
  · exact two_repeat n v f p w hp hw hp0 (by omega) (by omega)
      x y z u q hx hy hz hu hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low (by rw [he, pow_two w]; ac_rfl)
  · exact two_repeat n v f p u hp hu hp0 (by omega) (by omega)
      x y z w q hx hy hz hw hq
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low (by rw [he, pow_two u]; ac_rfl)
  · exact two_repeat n v f p q hp hq hp0 (by omega) (by omega)
      x y z w u hx hy hz hw hu
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hn low (by rw [he, pow_two q]; ac_rfl)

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

end OddSeven

namespace OddSeven
open StandardD

set_option maxHeartbeats 1800000 in
theorem discharge : BlockStatement := by
  intro m d x y z w u q R v f hd hx hy hz hw hu hq h0 h1 h2 h3 h4 h5 h6 he hm hc hp hR hs hweird hdef
  let n := 225*(5^v*m)
  have hn : 0 < n := by unfold n; positivity
  have heq : n = 225*43*d*x*y*z*w*u*q*(weight v f*R) := by
    unfold n weight
    rw [he]
    ac_rfl
  have hpos : 0 < R := by
    by_contra! h
    rw [heq,show R = 0 by omega,mul_zero,mul_zero] at hn
    omega
  have hwpos : 0 < weight v f := by unfold weight; positivity
  have hL : 1 ≤ weight v f*R := Nat.mul_pos hwpos hpos
  have hb : 43*d*x*y*z ∣ m := by
    refine ⟨w*u*q*(43^f*R), ?_⟩
    rw [he]; ac_rfl
  obtain ⟨hden,hl⟩ := sevenBounds n m (weight v f*R) d x y z w u q hd hx hy hz hw hu hq
    h0 h1 h2 h3 h4 h5 h6 heq hs hL hb hp
  have hbase : 43 ∣ m := dvd_trans ⟨d*x*y*z,by ac_rfl⟩ hb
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
        (by decide : Nat.Coprime 11 43).pow_right f⟩
    apply hpr.coprime_iff_not_dvd.mp
    rw [heq]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩,cn d hd h0⟩,cn x hx (by omega)⟩,
      cn y hy (by omega)⟩,cn z hz (by omega)⟩,cn w hw (by omega)⟩,cn u hu (by omega)⟩,
        cn q hq (by omega)⟩,cw,hr⟩
  have hres : Residues n := ⟨dvd_mul_of_dvd_left (by decide : 3 ∣ 225) _,
    dvd_mul_of_dvd_left (by decide : 5 ∣ 225) _,h11⟩
  have form : n = base v f*d*x*y*z*w*u*q*R := by
    rw [heq,show 225*43 = 9675 by decide]
    unfold base
    ac_rfl
  by_cases hunit : R = 1
  · rw [hunit,mul_one] at form hl
    exact plain n v f d hd h0 x y z w u q hx hy hz hw hu hq (by omega) h2 h3 h4 h5 h6
      h1 hres hl form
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

end OddSeven

-- Branch module MAll8
open CommonD
namespace All8
open StandardD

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

end All8

namespace All8
open StandardD

lemma Fills.gap {A : Set ℕ} {u d : ℕ} (h : Fills A u) (ha : d ∉ A)
    (hg : ∀ t, u < t → t ≤ 67+d → Reaches (insert d A) t) : Fills (insert d A) (u+d) := by
  intro t ht hu
  by_cases hv : t ≤ u
  · exact (h t ht hv).enlarge (Set.subset_insert _ _)
  by_cases he : t ≤ 67+d
  · exact hg t (by omega) he
  obtain ⟨S, hs, e⟩ := h (t-d) (by omega) (by omega)
  have hd : d ∉ S := fun hd => ha (hs _ hd)
  refine ⟨insert d S, ?_, ?_⟩
  · intro a h'
    rcases Finset.mem_insert.mp h' with rfl|h'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hs _ h')
  · rw [Finset.sum_insert hd, e]
    omega

lemma first_few (p : ℕ) (hp : p.Prime) (hl : 47 ≤ p) (hu : p ≤ 71) :
    p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 := by
  have t : ∀ q ∈ Finset.Icc 47 71, q.Prime → q=47 ∨ q=53 ∨ q=59 ∨ q=61 ∨ q=67 ∨ q=71 := by decide
  exact t p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp

set_option maxHeartbeats 3400000 in
lemma start_a (a : ℕ) (ha : a.Prime) (hl : 47 ≤ a) (hu : a ≤ 61) :
    Fills (insert a (↑digits : Set ℕ)) (110+a) := by
  apply Fills.gap seed
  · simp [digits]; omega
  intro t ht he
  rcases first_few a ha hl (by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · have hh : 111 ≤ t := by omega
    have hj : t ≤ 114 := by omega
    interval_cases t
    · exact ⟨{1,3,15,45,47}, by decide, by decide⟩
    · exact ⟨{3,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,9,25,75}, by decide, by decide⟩
    · exact ⟨{5,9,25,75}, by decide, by decide⟩
  · have hh : 111 ≤ t := by omega
    have hj : t ≤ 120 := by omega
    interval_cases t
    · exact ⟨{1,3,5,9,15,25,53}, by decide, by decide⟩
    · exact ⟨{3,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,9,25,75}, by decide, by decide⟩
    · exact ⟨{5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,15,25,75}, by decide, by decide⟩
    · exact ⟨{3,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,15,25,75}, by decide, by decide⟩
    · exact ⟨{5,15,25,75}, by decide, by decide⟩
  · have hh : 111 ≤ t := by omega
    have hj : t ≤ 126 := by omega
    interval_cases t
    · exact ⟨{3,9,15,25,59}, by decide, by decide⟩
    · exact ⟨{3,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,9,25,75}, by decide, by decide⟩
    · exact ⟨{5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,15,25,75}, by decide, by decide⟩
    · exact ⟨{3,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,15,25,75}, by decide, by decide⟩
    · exact ⟨{5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,45,59}, by decide, by decide⟩
    · exact ⟨{3,5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,9,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,45,75}, by decide, by decide⟩
  · have hh : 111 ≤ t := by omega
    have hj : t ≤ 128 := by omega
    interval_cases t
    · exact ⟨{1,9,15,25,61}, by decide, by decide⟩
    · exact ⟨{3,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,9,25,75}, by decide, by decide⟩
    · exact ⟨{5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,15,25,75}, by decide, by decide⟩
    · exact ⟨{3,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,15,25,75}, by decide, by decide⟩
    · exact ⟨{5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,15,45,61}, by decide, by decide⟩
    · exact ⟨{3,5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,5,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,9,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,5,45,75}, by decide, by decide⟩
    · exact ⟨{3,9,15,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,75}, by decide, by decide⟩
  · omega
  · omega

set_option maxHeartbeats 4000000 in
lemma start_ab (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hl : 47 ≤ a)
    (hu : a ≤ 61) (hab : a < b) (hbu : b ≤ 71) :
    Fills (insert (3*a) (insert b (insert a (↑digits : Set ℕ)))) (110+a+b+3*a) := by
  have h := (start_a a ha hl hu).addOne (d:=b) (by simp [digits];omega) (by omega)
  apply Fills.gap h (by simp [digits];omega)
  intro t ht he
  have casesA := first_few a ha hl (by omega)
  have casesB := first_few b hb (by omega) hbu
  have choices : (a=53 ∧ b=59) ∨ (a=53 ∧ b=61) ∨ (a=59 ∧ b=61) ∨ (a=59 ∧ b=67) ∨ (a=59 ∧ b=71) ∨ (a=61 ∧ b=67) ∨ (a=61 ∧ b=71) := by omega
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh : 223 ≤ t := by omega
    have hj : t ≤ 226 := by omega
    interval_cases t
    · exact ⟨{1,9,15,25,45,75,53}, by decide, by decide⟩
    · exact ⟨{5,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{3,9,15,25,45,75,53}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,53}, by decide, by decide⟩
  · have hh : 225 ≤ t := by omega
    have hj : t ≤ 226 := by omega
    interval_cases t
    · exact ⟨{3,9,15,25,45,75,53}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,53}, by decide, by decide⟩
  · have hh : 231 ≤ t := by omega
    have hj : t ≤ 244 := by omega
    interval_cases t
    · exact ⟨{3,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{5,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{1,5,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{5,9,15,25,45,75,61}, by decide, by decide⟩
    · exact ⟨{3,5,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{3,5,9,15,25,45,75,61}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,15,25,45,75,61}, by decide, by decide⟩
    · exact ⟨{5,15,25,75,59,61}, by decide, by decide⟩
    · exact ⟨{1,5,15,25,75,59,61}, by decide, by decide⟩
    · exact ⟨{5,15,45,177}, by decide, by decide⟩
    · exact ⟨{3,5,15,25,75,59,61}, by decide, by decide⟩
    · exact ⟨{1,3,5,15,25,75,59,61}, by decide, by decide⟩
  · have hh : 237 ≤ t := by omega
    have hj : t ≤ 244 := by omega
    interval_cases t
    · exact ⟨{1,3,5,9,15,25,45,75,59}, by decide, by decide⟩
    · exact ⟨{3,9,25,75,59,67}, by decide, by decide⟩
    · exact ⟨{3,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{5,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{1,5,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{3,5,9,25,75,59,67}, by decide, by decide⟩
    · exact ⟨{3,5,9,15,25,45,75,67}, by decide, by decide⟩
  · have hh : 241 ≤ t := by omega
    have hj : t ≤ 244 := by omega
    interval_cases t
    · exact ⟨{1,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{3,9,25,75,59,71}, by decide, by decide⟩
    · exact ⟨{3,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,71}, by decide, by decide⟩
  · have hh : 239 ≤ t := by omega
    have hj : t ≤ 250 := by omega
    interval_cases t
    · exact ⟨{1,3,5,9,15,25,45,75,61}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{5,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{1,5,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{1,5,9,25,75,61,67}, by decide, by decide⟩
    · exact ⟨{3,5,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,15,25,45,75,67}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,25,75,61,67}, by decide, by decide⟩
    · exact ⟨{1,3,15,25,75,61,67}, by decide, by decide⟩
    · exact ⟨{5,15,25,75,61,67}, by decide, by decide⟩
    · exact ⟨{1,5,15,25,75,61,67}, by decide, by decide⟩
    · exact ⟨{1,5,61,183}, by decide, by decide⟩
  · have hh : 243 ≤ t := by omega
    have hj : t ≤ 250 := by omega
    interval_cases t
    · exact ⟨{3,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{1,3,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{5,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{1,5,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{1,5,9,25,75,61,71}, by decide, by decide⟩
    · exact ⟨{3,5,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,15,25,45,75,71}, by decide, by decide⟩
    · exact ⟨{1,3,5,9,25,75,61,71}, by decide, by decide⟩

set_option maxHeartbeats 3900000 in
lemma seedBase {m a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hl : 47 ≤ a)
    (hu : a ≤ 61) (hab : a < b) (hbu : b ≤ 71) (da : a ∣ m) (db : b ∣ m) :
    Fills (pool m b) (110+178*b) := by
  have h0 := start_ab a b ha hb hl hu hab hbu
  have h1 := h0.addOne (d := 3*b) (by simp [digits]; omega) (by omega)
  have h2 := h1.addOne (d := 5*a) (by simp [digits]; omega) (by omega)
  have h3 := h2.addOne (d := 5*b) (by simp [digits]; omega) (by omega)
  have h4 := h3.addOne (d := 9*a) (by simp [digits]; omega) (by omega)
  have h5 := h4.addOne (d := 9*b) (by simp [digits]; omega) (by omega)
  have h6 := h5.addOne (d := 15*a) (by simp [digits]; omega) (by omega)
  have h7 := h6.addOne (d := 15*b) (by simp [digits]; omega) (by omega)
  have h8 := h7.addOne (d := 25*a) (by simp [digits]; omega) (by omega)
  have h9 := h8.addOne (d := 25*b) (by simp [digits]; omega) (by omega)
  have h10 := h9.addOne (d := 45*a) (by simp [digits]; omega) (by omega)
  have h11 := h10.addOne (d := 45*b) (by simp [digits]; omega) (by omega)
  have h12 := h11.addOne (d := 75*a) (by simp [digits]; omega) (by omega)
  refine h12.enlarge ?_ (by omega)
  intro d hd
  simp only [Set.mem_insert_iff] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨a,da,by omega,75,by decide,by simp⟩
  · exact ⟨b,db,by omega,45,by decide,by simp⟩
  · exact ⟨a,da,by omega,45,by decide,by simp⟩
  · exact ⟨b,db,by omega,25,by decide,by simp⟩
  · exact ⟨a,da,by omega,25,by decide,by simp⟩
  · exact ⟨b,db,by omega,15,by decide,by simp⟩
  · exact ⟨a,da,by omega,15,by decide,by simp⟩
  · exact ⟨b,db,by omega,9,by decide,by simp⟩
  · exact ⟨a,da,by omega,9,by decide,by simp⟩
  · exact ⟨b,db,by omega,5,by decide,by simp⟩
  · exact ⟨a,da,by omega,5,by decide,by simp⟩
  · exact ⟨b,db,by omega,3,by decide,by simp⟩
  · exact ⟨a,da,by omega,3,by decide,by simp⟩
  · exact ⟨d,db,by omega,1,by decide,by simp⟩
  · exact ⟨d,da,by omega,1,by decide,by simp⟩
  · exact seedToPool (by omega : 1 ≤ b) hd

end All8

namespace All8
open StandardD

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

theorem no_weird (b m j : ℕ) (hl : 47 ≤ b) (hstart : Fills (pool m b) (110+178*b)) (hm : 0 < m) (hc : Nat.Coprime 225 m)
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

end All8

namespace All8
open StandardD

/-- Below 151 the eligible single primes are exactly 61, 67, 73, 97, 103, 127. -/
def rank (p : ℕ) := if p < 61 then 0 else if p < 67 then 1 else if p < 73 then 2 else
    if p < 97 then 3 else if p < 103 then 4 else if p < 127 then 5 else
    if p < 151 then 6 else 7 + (p-151)

def Suitable (p e : ℕ) : Prop := e = 0 → ¬3 ∣ p+1 ∧ ¬5 ∣ p+1

theorem rank_mono (p q : ℕ) (h : p ≤ q) : rank p ≤ rank q := by
  unfold rank
  split_ifs <;> omega

lemma rank_high {p : ℕ} (h : 151 ≤ p) : rank p = 7+(p-151) := by
  unfold rank
  split_ifs <;> omega

set_option maxHeartbeats 1200000 in
theorem rank_step {p q e : ℕ} (hq : q.Prime) (hl : 47 ≤ q) (hlt : p < q) (h : Suitable q e) :
    rank p + 1 ≤ rank q + e := by
  by_cases he : e = 0
  · have ht : ∀ x ∈ Finset.Icc 47 150, Nat.Prime x → ¬3 ∣ x+1 ∧ ¬5 ∣ x+1 →
        rank (x-1) + 1 ≤ rank x := by decide +kernel
    have hu := rank_mono p (q-1) (by omega)
    have hs : rank (q-1) + 1 ≤ rank q := by
      by_cases hb : q ≤ 150
      · exact ht q (Finset.mem_Icc.mpr ⟨hl,hb⟩) hq (h he)
      by_cases hl : q = 151
      · subst q; decide
      rw [rank_high (by omega : 151 ≤ q-1),rank_high (by omega : 151 ≤ q)]
      omega
    omega
  have := rank_mono p q hlt.le
  omega

lemma rank1 {p : ℕ} (h : 1 ≤ rank p) : 61 ≤ p := by
  by_contra! t
  have := rank_mono p 60 (by omega)
  rw [show rank 60 = 0 by decide] at this
  omega

lemma rank2 {p : ℕ} (h : 2 ≤ rank p) : 67 ≤ p := by
  by_contra! t
  have := rank_mono p 66 (by omega)
  rw [show rank 66 = 1 by decide] at this
  omega

lemma rank3 {p : ℕ} (h : 3 ≤ rank p) : 73 ≤ p := by
  by_contra! t
  have := rank_mono p 72 (by omega)
  rw [show rank 72 = 2 by decide] at this
  omega

lemma rank4 {p : ℕ} (h : 4 ≤ rank p) : 97 ≤ p := by
  by_contra! t
  have := rank_mono p 96 (by omega)
  rw [show rank 96 = 3 by decide] at this
  omega

lemma rank5 {p : ℕ} (h : 5 ≤ rank p) : 103 ≤ p := by
  by_contra! t
  have := rank_mono p 102 (by omega)
  rw [show rank 102 = 4 by decide] at this
  omega

lemma rank6 {p : ℕ} (h : 6 ≤ rank p) : 127 ≤ p := by
  by_contra! t
  have := rank_mono p 126 (by omega)
  rw [show rank 126 = 5 by decide] at this
  omega

lemma rank7 {p : ℕ} (h : 7 ≤ rank p) : 151 ≤ p := by
  by_contra! t
  have := rank_mono p 150 (by omega)
  rw [show rank 150 = 6 by decide] at this
  omega

end All8

namespace All8
open StandardD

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

end All8

namespace All8
open StandardD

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
  h0 : 47 ≤ a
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
  have helper (p : ℕ) (hp : p.Prime) (hl : 47 ≤ p) (e : ℕ) : Nat.Coprime 225 (pp p e) := by
    have cp : Nat.Coprime p 15 := Nat.coprime_of_lt_prime (by decide) (by omega) hp
    exact (Nat.coprime_mul_iff_left.mpr ⟨cp.symm,cp.symm⟩ : Nat.Coprime (15*15) p).pow_right _
  simp only [m, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (helper _ r.ap r.h0 _) (helper _ r.bp (le_trans r.h0 (le_of_lt r.h1)) _)) (helper _ r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (helper _ r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (helper _ r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (helper _ r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (helper _ r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (helper _ r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))

lemma cop_base (p : ℕ) (hp : p.Prime) (hl : 47 ≤ p) : Nat.Coprime (base r.v) p := by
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

lemma wgt_lb : 47^r.count ≤ r.wgt := by
  unfold count wgt
  simp only [pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left r.h0 _) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt r.h1)) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))

lemma size (hb : r.n < 10^21) : r.count ≤ 2 := by
  by_contra! h
  apply hb.not_ge
  rw [form]
  have lower : 53 ≤ r.b := by
    have h := r.h0
    have g := r.h1
    by_contra! hh
    have test : ∀ p ∈ Finset.Icc 48 52, ¬ Nat.Prime p := by decide
    exact test r.b (Finset.mem_Icc.mpr (by omega)) r.bp
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have lo : 47*53*53*53*53*53*53*53 ≤ r.P :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 53 ≤ r.b)) (by omega : 53 ≤ r.x)) (by omega : 53 ≤ r.y)) (by omega : 53 ≤ r.z)) (by omega : 53 ≤ r.w)) (by omega : 53 ≤ r.u)) (by omega : 53 ≤ r.q))
  have ww := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 47) h) r.wgt_lb
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 225 lo)
    (Nat.mul_le_mul (show 1 ≤ 5^r.v from Nat.one_le_pow _ _ (by decide)) ww))

end Row
end All8

namespace All8
open StandardD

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

theorem bounds (ab : r.n.Abundant) : r.a ≤ 61 ∧ r.b ≤ 71 := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  constructor
  · by_contra! bad
    have la := next_lb r.ap 62 67 (by omega) (by decide)
    have lb := next_lb r.bp 68 71 (by omega) (by decide)
    have lx := next_lb r.xp 72 73 (by omega) (by decide)
    have ly := next_lb r.yp 74 79 (by omega) (by decide)
    have lz := next_lb r.zp 80 83 (by omega) (by decide)
    have lw := next_lb r.wp 84 89 (by omega) (by decide)
    have lu := next_lb r.up 90 97 (by omega) (by decide)
    have lq := next_lb r.qp 98 101 (by omega) (by decide)
    exact r.bound_sum ab (base_ratio r.v) 67 71 73 79 83 89 97 101
      la lb lx ly lz lw lu lq (by decide) (by decide)
  · by_contra! bad
    have lb := next_lb r.bp 72 73 (by omega) (by decide)
    have lx := next_lb r.xp 74 79 (by omega) (by decide)
    have ly := next_lb r.yp 80 83 (by omega) (by decide)
    have lz := next_lb r.zp 84 89 (by omega) (by decide)
    have lw := next_lb r.wp 90 97 (by omega) (by decide)
    have lu := next_lb r.up 98 101 (by omega) (by decide)
    have lq := next_lb r.qp 102 103 (by omega) (by decide)
    exact r.bound_sum ab (base_ratio r.v) 47 73 79 83 89 97 101 103
      h0 lb lx ly lz lw lu lq (by decide) (by decide)

end Row
end All8

namespace All8.Six53

abbrev Test (b C K : ℕ) : Prop :=
  C ∣ 1+K*b ∧ ∀ e ∈ [1,11], ∀ j ∈ List.range (10^21/b/C+1),
    let T := (K*e)%C+C*j
    b*T < 10^21 →
      ∀ i ∈ List.range 64, i+43 ∣ T → ¬i+43+1 ∣ 2*((b*T+e)/C)

theorem tested : Test 1396143225 (32*2604101773) 44290584855 := by decide +kernel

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

end All8.Six53

namespace All8
open StandardD

open Six53 in
set_option maxHeartbeats 1200000 in
theorem six_sieve53 (E : ℕ)
    (hE : E = 2 ∨ E = 22)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : 1396143225*(x*y*z*w*u*q) < 10^21) :
    2604101773*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) ≠
      2*(1396143225*(x*y*z*w*u*q))+E := by
  intro he
  let A := 2604101773
  let B := 1396143225
  let T := x*y*z*w*u*q
  let W := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  change A*W = 2*(B*T)+E at he
  have hx' : x ≤ 106 := by
    by_contra! hx'
    have hmin : 107^6 ≤ T := atLeast _ _ _ _ _ _ _ hx' (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact (show ¬1396143225*107^6 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 1396143225 hmin) hb)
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
  exact impossible B (32*A) _ T U e x tested h1 hx' he' (by unfold B; decide) hc hel hb
    ⟨y*z*w*u*q, by unfold T; ac_rfl⟩ hxU

end All8

namespace All8.Six59

abbrev Test (b C K : ℕ) : Prop :=
  C ∣ 1+K*b ∧ ∀ e ∈ [1,11], ∀ j ∈ List.range (10^21/b/C+1),
    let T := (K*e)%C+C*j
    b*T < 10^21 →
      ∀ i ∈ List.range 64, i+43 ∣ T → ¬i+43+1 ∣ 2*((b*T+e)/C)

theorem tested : Test 1730144025 (32*3220790911) 46959737111 := by decide +kernel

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

end All8.Six59

namespace All8
open StandardD

open Six59 in
set_option maxHeartbeats 1200000 in
theorem six_sieve59 (E : ℕ)
    (hE : E = 2 ∨ E = 22)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 43 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (hb : 1730144025*(x*y*z*w*u*q) < 10^21) :
    3220790911*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) ≠
      2*(1730144025*(x*y*z*w*u*q))+E := by
  intro he
  let A := 3220790911
  let B := 1730144025
  let T := x*y*z*w*u*q
  let W := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  change A*W = 2*(B*T)+E at he
  have hx' : x ≤ 106 := by
    by_contra! hx'
    have hmin : 107^6 ≤ T := atLeast _ _ _ _ _ _ _ hx' (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact (show ¬1730144025*107^6 < 10^21 by decide)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 1730144025 hmin) hb)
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
  exact impossible B (32*A) _ T U e x tested h1 hx' he' (by unfold B; decide) hc hel hb
    ⟨y*z*w*u*q, by unfold T; ac_rfl⟩ hxU

end All8

namespace All8
open StandardD

lemma singleton (p : ℕ) (hp : p.Prime) : ds (pp p 0) = p+1 := by
  unfold pp ds
  rw [show p^(0+1) = p by simp, Nat.sum_divisors_eq_sum_properDivisors_add_self,
     Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm]

lemma square (p : ℕ) (hp : p.Prime) : ds (pp p 1) = p*p+p+1 := by
  unfold pp ds
  rw [Nat.sum_divisors_prime_pow hp,show 1+1+1=3 by decide]
  simp [Finset.sum_range_succ]; ring

lemma weight_pow (p i : ℕ) (hp : p.Prime) (hl : 47 ≤ p) : 2^(1-i) ∣ ds (pp p i) := by
  cases i with
  | zero =>
    rw [singleton p hp]
    have := hp.eq_two_or_odd
    simp only [Nat.sub_zero,pow_one]
    omega
  | succ i => simp

namespace Row
variable (r : Row)

theorem four (h : r.count ≤ 2) : 4 ∣ r.sig := by
  have e := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (weight_pow _ r.c r.ap r.h0) (weight_pow _ r.d r.bp (le_trans r.h0 (le_of_lt r.h1)))) (weight_pow _ r.i r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))))) (weight_pow _ r.j r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))))) (weight_pow _ r.k r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))))) (weight_pow _ r.l r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))))) (weight_pow _ r.t r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))))) (weight_pow _ r.g r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7)))))
  have c : 2 ≤ (1-r.c)+(1-r.d)+(1-r.i)+(1-r.j)+(1-r.k)+(1-r.l)+(1-r.t)+(1-r.g) := by
    unfold count at h;omega
  have f : 4 ∣ 2^(1-r.c)*2^(1-r.d)*2^(1-r.i)*2^(1-r.j)*2^(1-r.k)*2^(1-r.l)*2^(1-r.t)*2^(1-r.g) := by
    simp only [← pow_add]
    exact pow_dvd_pow 2 c
  have v := dvd_mul_of_dvd_right (f.trans e) (ds (base r.v))
  simp only [← Nat.mul_assoc] at v
  exact v

lemma exceptional (hb : r.n < 10^21) (hcount : r.count = 2)
    (h0 : r.a=47) (h1 : r.b=53 ∨ r.b=59) (h2 : r.v=0) (hc : 0 < r.c) (hd : 0 < r.d)
    (E : ℕ) (he : E=2 ∨ E=22) : r.sig ≠ 2*r.n+E := by
  unfold count at hcount
  have ec : r.c = 1 := by omega
  have ed : r.d = 1 := by omega
  have ei : r.i = 0 := by omega
  have ej : r.j = 0 := by omega
  have ek : r.k = 0 := by omega
  have el : r.l = 0 := by omega
  have et : r.t = 0 := by omega
  have eg : r.g = 0 := by omega
  have hbase : base 0 = 225 := by decide
  have hds : ds 225 = 403 := by unfold ds; decide
  unfold n at hb ⊢
  unfold sig
  simp only [ec, ed, ei, ej, ek, el, et, eg,h2,hds,hbase,square r.a r.ap,square r.b r.bp,
    singleton r.x r.xp, singleton r.y r.yp, singleton r.z r.zp, singleton r.w r.wp, singleton r.u r.up, singleton r.q r.qp] at hb ⊢
  simp only [pp,Nat.add_zero,show 0+1=1 by decide,pow_one,h0] at hb ⊢
  have hx : 43 ≤ r.x := (show 43 ≤ 47 by decide).trans (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2)))
  rcases h1 with h1|h1
  · rw [h1] at hb ⊢
    rw [show 225*47^(1+1)*53^(1+1) = 1396143225 by decide] at hb ⊢
    rw [show 403*(47*47+47+1)*(53*53+53+1) = 2604101773 by decide]
    simp only [Nat.mul_assoc] at hb ⊢
    have hs := six_sieve53 E he r.x r.y r.z r.w r.u r.q r.xp r.yp r.zp r.wp r.up r.qp
      hx r.h3 r.h4 r.h5 r.h6 r.h7 (by simpa only [Nat.mul_assoc] using hb)
    simpa only [Nat.mul_assoc] using hs
  · rw [h1] at hb ⊢
    rw [show 225*47^(1+1)*59^(1+1) = 1730144025 by decide] at hb ⊢
    rw [show 403*(47*47+47+1)*(59*59+59+1) = 3220790911 by decide]
    simp only [Nat.mul_assoc] at hb ⊢
    have hs := six_sieve59 E he r.x r.y r.z r.w r.u r.q r.xp r.yp r.zp r.wp r.up r.qp
      hx r.h3 r.h4 r.h5 r.h6 r.h7 (by simpa only [Nat.mul_assoc] using hb)
    simpa only [Nat.mul_assoc] using hs

end Row
end All8

namespace All8
open StandardD

namespace Row
variable (r : Row)

set_option maxHeartbeats 4500000 in
theorem no_exception (E : ℕ) (hE : E=2 ∨ E=22) (hb : r.n < 10^21)
    (ab : r.n.Abundant) : r.sig ≠ 2*r.n+E := by
  intro he
  have h3 : 3 ∣ r.n := by rw [r.expand]; exact dvd_mul_of_dvd_left (by decide) _
  have h5 : 5 ∣ r.n := by rw [r.expand]; exact dvd_mul_of_dvd_left (by decide) _
  have ok (p e : ℕ) (hp : p.Prime) (hd : ds (pp p e) ∣ r.sig) : Suitable p e := by
    intro h
    subst e
    rw [singleton _ hp] at hd
    constructor
    · intro g
      have := dvd_trans g hd
      omega
    · intro g
      have := dvd_trans g hd
      omega
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have oka : Suitable r.a r.c := by
    apply ok _ _ r.ap
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _) _)
  have ta := rank_step (p := 0) r.ap (by omega) (by omega) oka
  rw [show rank 0 = 0 by decide] at ta
  have okb : Suitable r.b r.d := by
    apply ok _ _ r.bp
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _) _)
  have tb := rank_step (p := r.a) r.bp (by omega) (by omega) okb
  have okx : Suitable r.x r.i := by
    apply ok _ _ r.xp
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
  have tx := rank_step (p := r.b) r.xp (by omega) (by omega) okx
  have oky : Suitable r.y r.j := by
    apply ok _ _ r.yp
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
  have ty := rank_step (p := r.x) r.yp (by omega) (by omega) oky
  have okz : Suitable r.z r.k := by
    apply ok _ _ r.zp
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
  have tz := rank_step (p := r.y) r.zp (by omega) (by omega) okz
  have okw : Suitable r.w r.l := by
    apply ok _ _ r.wp
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  have tw := rank_step (p := r.z) r.wp (by omega) (by omega) okw
  have oku : Suitable r.u r.t := by
    apply ok _ _ r.up
    unfold sig
    exact (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have tu := rank_step (p := r.w) r.up (by omega) (by omega) oku
  have okq : Suitable r.q r.g := by
    apply ok _ _ r.qp
    unfold sig
    exact (dvd_mul_left _ _)
  have tq := rank_step (p := r.u) r.qp (by omega) (by omega) okq

  have cnt := r.size hb
  have hlo : 53 ≤ r.b := next_lb r.bp 48 53 (by omega) (by decide)
  by_cases lt : r.count ≤ 1
  · unfold count at lt
    exact r.bound_sum ab (base_ratio r.v) 47 61 67 73 97 103 127 151
      h0 (rank1 (p:=r.b) (by omega)) (rank2 (p:=r.x) (by omega)) (rank3 (p:=r.y) (by omega)) (rank4 (p:=r.z) (by omega)) (rank5 (p:=r.w) (by omega)) (rank6 (p:=r.u) (by omega)) (rank7 (p:=r.q) (by omega)) (by decide) (by decide)
  have c2 : r.count = 2 := by omega
  have terms := c2
  unfold count at terms
  have lx := rank1 (p:=r.x) (by omega)
  have ly := rank2 (p:=r.y) (by omega)
  have lz := rank3 (p:=r.z) (by omega)
  have lw := rank4 (p:=r.w) (by omega)
  have lu := rank5 (p:=r.u) (by omega)
  have lq := rank6 (p:=r.q) (by omega)
  have hv : r.v = 0 := by
    by_contra hv
    have wt := r.wgt_lb
    rw [c2] at wt
    have h5v : 5 ≤ 5^r.v := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 1 ≤ r.v)
    have po : 47*53*61*67*73*97*103*127 ≤ r.P :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 hlo) lx) ly) lz) lw) lu) lq)
    apply hb.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 225 po) (Nat.mul_le_mul h5v wt))
  have cap : Ratio (ds (base r.v)) (base r.v) (13*31) (9*25) := by rw [hv]; exact base_zero
  have ha : r.a = 47 := by
    by_contra h
    have la := next_lb r.ap 48 53 (by omega) (by decide)
    have lb := next_lb r.bp 54 59 (by omega) (by decide)
    exact r.bound_sum ab cap 53 59 61 67 73 97 103 127 la lb lx ly lz lw lu lq (by decide) (by decide)
  have h59 : r.b=53 ∨ r.b=59 := by
    by_contra h
    have lb : 61 ≤ r.b := by
      by_contra! g
      have test : ∀ n ∈ Finset.Icc 53 60, n.Prime → n=53 ∨ n=59 := by decide
      exact h (test _ (Finset.mem_Icc.mpr (by omega)) r.bp)
    have hx := next_lb r.xp 62 67 (by omega) (by decide)
    have hy := next_lb r.yp 68 71 (by omega) (by decide)
    exact r.bound_sum ab cap 47 61 67 71 73 97 103 127 h0 lb hx hy lz lw lu lq (by decide) (by decide)
  have hc : 0 < r.c := by
    by_contra! h
    have t := oka (by omega)
    omega
  have hd : 0 < r.d := by
    by_contra! h
    have t := okb (by omega)
    omega
  exact r.exceptional hb c2 ha h59 hv hc hd E hE he

theorem good (hb : r.n < 10^21) (ab : r.n.Abundant) : GoodSigma r.n := by
  change 4 ∣ ds r.n ∧ ds r.n ≠ 2*r.n+2 ∧ ds r.n ≠ 2*r.n+22
  rw [ds_eq]
  exact ⟨r.four (r.size hb),r.no_exception 2 (Or.inl rfl) hb ab,r.no_exception 22 (Or.inr rfl) hb ab⟩

end Row
end All8

namespace All8
open StandardD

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
  have upx : r.x ≤ 2209 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 47 ≤ r.a) (by omega : 47 ≤ r.b)) (by omega : 2209 ≤ r.x)) (by omega : 2209 ≤ r.y)) (by omega : 2209 ≤ r.z)) (by omega : 2209 ≤ r.w)) (by omega : 2209 ≤ r.u)) (by omega : 2209 ≤ r.q))) hp)
  have upy : r.y ≤ 103823 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 47 ≤ r.a) (by omega : 47 ≤ r.b)) (by omega : 47 ≤ r.x)) (by omega : 103823 ≤ r.y)) (by omega : 103823 ≤ r.z)) (by omega : 103823 ≤ r.w)) (by omega : 103823 ≤ r.u)) (by omega : 103823 ≤ r.q))) hp)
  have upz : r.z ≤ 4879681 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 47 ≤ r.a) (by omega : 47 ≤ r.b)) (by omega : 47 ≤ r.x)) (by omega : 47 ≤ r.y)) (by omega : 4879681 ≤ r.z)) (by omega : 4879681 ≤ r.w)) (by omega : 4879681 ≤ r.u)) (by omega : 4879681 ≤ r.q))) hp)
  have upq : r.q ≤ 229345007 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 47 ≤ r.a) (by omega : 47 ≤ r.b)) (by omega : 47 ≤ r.x)) (by omega : 47 ≤ r.y)) (by omega : 47 ≤ r.z)) (by omega : 47 ≤ r.w)) (by omega : 47 ≤ r.u)) (by omega : 229345007 ≤ r.q))) hp)
  have lim : r.b ≤ 80 := by omega
  have hb0 : r.b ≤ r.a*r.b := Nat.le_mul_of_pos_left _ r.ap.pos
  have pre2 := Nat.mul_le_mul h0 (by omega : 47 ≤ r.b)
  have pre3 := Nat.mul_le_mul pre2 (by omega : 47 ≤ r.x)
  have pre4 := Nat.mul_le_mul pre3 (by omega : 47 ≤ r.y)
  have pre5 := Nat.mul_le_mul pre4 (by omega : 47 ≤ r.z)
  have hb1 := hb0.trans (Nat.le_mul_of_pos_right _ r.xp.pos)
  have hb2 := hb1.trans (Nat.le_mul_of_pos_right _ r.yp.pos)
  have hb3 := hb2.trans (Nat.le_mul_of_pos_right _ r.zp.pos)
  have dx := dense_mul lim _ _ hb0 r.xp.pos (upx.trans pre2) (r.start_dense la)
  have dy := dense_mul lim _ _ hb1 r.yp.pos (upy.trans pre3) dx
  have dz := dense_mul lim _ _ hb2 r.zp.pos (upz.trans pre4) dy
  refine dense_of lim r.m _ hb3 dz ?_ ?_
  · rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.w*r.u*r.q, by unfold P; ac_rfl⟩ _
  · intro p pr hd
    have hs := r.support p pr hd
    exact le_trans (by omega : p ≤ r.q) (upq.trans pre5)

theorem close (hb : r.n < 10^21) (hw : r.n.Weird)
    (hd : ∀ d ∈ r.n.properDivisors, d.Deficient) : False := by
  obtain ⟨la,lb⟩ := r.bounds hw.1
  have hs := r.good hb hw.1
  have da : r.a ∣ r.m := by
    rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.b*r.x*r.y*r.z*r.w*r.u*r.q, by unfold P; ac_rfl⟩ _
  have db : r.b ∣ r.m := by
    rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.a*r.x*r.y*r.z*r.w*r.u*r.q, by unfold P; ac_rfl⟩ _
  have seed := seedBase r.ap r.bp r.h0 la r.h1 lb da db
  rw [expand] at hw hs hd
  exact no_weird r.b r.m r.v (le_trans r.h0 r.h1.le) seed r.mpos r.cop225 db (r.tail_dense hb la lb) hs hw hd

end Row
end All8

namespace All8
open StandardD

def Eight : Prop :=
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
  closes [(3, 2, true), (5, 2, false)] 47 8 (10 ^ 21)

set_option maxHeartbeats 2100000 in
theorem eight : Eight := by
  unfold Eight
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨s,s'⟩,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨f,f'⟩,xs,hf,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain rfl := List.forall₂_nil_left_iff.mp h₂
  obtain rfl : 3 = s := ha.2.1
  obtain rfl : 2 = s' := ha.2.2.2 rfl
  obtain rfl : 5 = f := hf.2.1
  have fx : 2 ≤ f' := hf.2.2.1
  obtain ⟨⟨a,c⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨b,d⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,g⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨h0,_,hap,_,hc,h1,_,hbp,_,hd,h2,_,hxp,_,hi,h3,_,hyp,_,hj,h4,_,hzp,_,hk,h5,_,hwp,_,hl,h6,_,hup,_,ht,h7,_,hqp,_,hg,_⟩ := hys
  let r : Row := ⟨a,b,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,f'-2,
    hap,hbp,hxp,hyp,hzp,hwp,hup,hqp,h0,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^f' * (a^c * (b^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,base,pp,r, Nat.sub_add_cancel fx, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide]
    ac_rfl
  rw [fm]
  exact r.close

end All8

-- Branch module Conclusion
open CommonD
def Case37 : Prop :=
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
  closes [(3, 2, true), (5, 2, false), (37, 1, false)] 39 7 (10 ^ 21)

namespace Full37
open StandardD

set_option maxHeartbeats 1600000 in
theorem combine (s : P41.Six) (t : P43.Six) (u : P47.Six) (v : P53.Six) : Case37 := by
  unfold P41.Six at s
  unfold P43.Six at t
  unfold P47.Six at u
  unfold P53.Six at v
  unfold Case37
  dsimp only at s t u v ⊢
  intro xs ys hs hv
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨p,k⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  simp only [List.foldr_cons] at hys
  obtain ⟨hlo,h2,hp,ho,hk,ht⟩ := hys
  change 39 ≤ p at hlo
  change Nat.Prime p at hp
  by_cases h : 49 ≤ p
  · exact v xs ((p,k)::ys) ⟨hxs, ⟨h,h2,hp,ho,hk,ht⟩,hlen⟩ hv
  have equ : p = 41 ∨ p = 43 ∨ p = 47 := by
    have test : ∀ r ∈ Finset.Icc 39 48, Nat.Prime r → r = 41 ∨ r = 43 ∨ r = 47 := by decide
    exact test p (Finset.mem_Icc.mpr (by omega)) hp
  obtain ⟨a,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨b,xs,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨c,xs,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  rcases equ with rfl|rfl|rfl
  · refine s [a,b,c,(41,k)] ys ⟨?_,ht,by simpa using hlen⟩ hv
    exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
      (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil)))
  · refine t [a,b,c,(43,k)] ys ⟨?_,ht,by simpa using hlen⟩ hv
    exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
      (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil)))
  · refine u [a,b,c,(47,k)] ys ⟨?_,?_,by simpa using hlen⟩ hv
    · exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
        (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil)))
    cases ys with
    | nil => trivial
    | cons e es =>
      obtain ⟨hl,hh,he,hr⟩ := ht
      change 49 ≤ e.1 at hl
      refine ⟨?_,hh,he,hr⟩
      by_contra! h'
      have test : ∀ r ∈ Finset.Icc 49 52, ¬ Nat.Prime r := by decide
      exact test e.1 (Finset.mem_Icc.mpr (by omega)) he

end Full37

open CommonD
def Case43 : Prop :=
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
  closes [(3, 2, true), (5, 2, false), (43, 1, false)] 45 7 (10 ^ 21)

namespace Full43
open StandardD

set_option maxHeartbeats 1600000 in
theorem combine (six : OddSix.Six) (seven : OddSeven.Seven) : Case43 := by
  unfold OddSix.Six at six
  unfold OddSeven.Seven at seven
  unfold Case43
  dsimp only at six seven ⊢
  intro xs ys hs hv
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨p,k⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  simp only [List.foldr_cons] at hys
  obtain ⟨hlo,h2,hp,ho,hk,ht⟩ := hys
  change 45 ≤ p at hlo
  change Nat.Prime p at hp
  by_cases h : 49 ≤ p
  · exact seven xs ((p,k)::ys) ⟨hxs, ⟨h,h2,hp,ho,hk,ht⟩,hlen⟩ hv
  have equ : p = 47 := by
    have test : ∀ r ∈ Finset.Icc 45 48, Nat.Prime r → r = 47 := by decide
    exact test p (Finset.mem_Icc.mpr (by omega)) hp
  subst p
  obtain ⟨a,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨b,xs,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨c,xs,hc,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  refine six [a,b,c,(47,k)] ys ⟨?_,ht,by simpa using hlen⟩ hv
  exact List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc
    (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil)))

end Full43


set_option maxHeartbeats 1600000 in
theorem whole33 (t37 : Case37) (t41 : Case41) (t43 : Case43)
    (eight : All8.Eight) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  unfold Case37 at t37
  unfold Case41 at t41
  unfold Case43 at t43
  unfold All8.Eight at eight
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1
  dsimp only at t37 t41 t43 eight ⊢
  intro xs ys hs hv
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨p,k⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  simp only [List.foldr_cons] at hys
  obtain ⟨hlo,h2,hp,ho,hk,ht⟩ := hys
  change 33 ≤ p at hlo
  change Nat.Prime p at hp
  by_cases h : 47 ≤ p
  · exact eight xs ((p,k)::ys) ⟨hxs, ⟨h,h2,hp,ho,hk,ht⟩,hlen⟩ hv
  have equ : p = 37 ∨ p = 41 ∨ p = 43 := by
    have test : ∀ r ∈ Finset.Icc 33 46, Nat.Prime r → r = 37 ∨ r = 41 ∨ r = 43 := by decide
    exact test p (Finset.mem_Icc.mpr (by omega)) hp
  obtain ⟨a,xs,ha,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨b,xs,hb,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain rfl := List.forall₂_nil_left_iff.mp h₂
  rcases equ with rfl|rfl|rfl
  · refine t37 [a,b,(37,k)] ys ⟨?_,ht,by simpa using hlen⟩ hv
    exact List.Forall₂.cons ha (List.Forall₂.cons hb
      (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil))
  · refine t41 [a,b,(41,k)] ys ⟨?_,ht,by simpa using hlen⟩ hv
    exact List.Forall₂.cons ha (List.Forall₂.cons hb
      (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil))
  · refine t43 [a,b,(43,k)] ys ⟨?_,ht,by simpa using hlen⟩ hv
    exact List.Forall₂.cons ha (List.Forall₂.cons hb
      (List.Forall₂.cons ⟨hp,rfl,hk,by simp⟩ .nil))

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := whole33 (Full37.combine (P41.wrap P41.discharge) (P43.wrap P43.discharge) (P47.proveSix P47.discharge) (P53.wrap P53.discharge)) (FortyOne.wrap FortyOne.discharge) (Full43.combine (OddSix.wrap OddSix.discharge) (OddSeven.wrap OddSeven.discharge)) All8.eight
