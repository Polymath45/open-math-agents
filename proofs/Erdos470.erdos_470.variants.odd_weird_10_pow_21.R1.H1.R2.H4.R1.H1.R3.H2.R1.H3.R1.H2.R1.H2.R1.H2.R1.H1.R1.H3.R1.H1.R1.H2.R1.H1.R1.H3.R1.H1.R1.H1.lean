import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
It suffices to use the first three given branches. Every eight-prime tail starting at 47 or above is proved directly.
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


set_option maxHeartbeats 1600000 in
theorem start33 (eight : All8.Eight) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  unfold All8.Eight at eight
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1
  dsimp only at eight ⊢
  rintro ⟨t37,t41,t43,_⟩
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := start33 All8.eight
