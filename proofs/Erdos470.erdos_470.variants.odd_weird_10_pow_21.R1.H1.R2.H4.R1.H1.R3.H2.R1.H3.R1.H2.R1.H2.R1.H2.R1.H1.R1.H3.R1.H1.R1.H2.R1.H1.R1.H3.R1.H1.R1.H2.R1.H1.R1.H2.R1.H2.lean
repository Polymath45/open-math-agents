import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
The 37,43 branch with six further primes. The subset sums are extended
through 37 and 43, leaving only excess 2 and excess 22 to exclude.
A five-variable AM-GM bound controls the total residual cofactor.
If the tail contains a repetition, distinguish its smallest repeated
prime. The remaining possibility gives an explicit congruence for the
product of five primes. Lean checks the finite list of modular witnesses
and the entire divisibility sieve by kernel reduction.
-/

namespace OddBlock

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

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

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

end OddBlock

namespace OddBlock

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

end OddBlock

-- Original target for isolated testing.

namespace OddBlock

-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q R v D F : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  47 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 37*43*x*y*z*w*u*q*(37^D*43^F*R) → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) →
  (∀ p : ℕ, p.Prime → p ∣ R → p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
  225*(5^v*m) < 10^21 → (225*(5^v*m)).Weird → (∀ d ∈ (225*(5^v*m)).properDivisors, d.Deficient) → False

set_option maxHeartbeats 1600000 in
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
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

end OddBlock

namespace OddBlock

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

end OddBlock

namespace OddBlock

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

end OddBlock

namespace OddBlock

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

end OddBlock

namespace OddBlock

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

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := OddBlock.wrap OddBlock.discharge
