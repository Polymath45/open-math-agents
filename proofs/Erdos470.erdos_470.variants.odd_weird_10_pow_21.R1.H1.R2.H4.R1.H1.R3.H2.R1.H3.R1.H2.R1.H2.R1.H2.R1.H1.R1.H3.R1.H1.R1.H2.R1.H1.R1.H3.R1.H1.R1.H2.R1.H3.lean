import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
All seven-prime tails after 43 in the primitive ten-prime branch.
Separate off the possibility of 47. For larger primes a short
subset-sum bridge suffices with 43 alone. The size cutoff permits
at most two extra tail factors. Distinct repeated primes and the
squarefree case are excluded by residues. A remaining repeated
prime gives a linear progression with kernel-verified witnesses
for the inadmissible smallest prime factors.
-/

namespace OddSix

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

end OddSix

namespace OddSix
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

end OddSix

namespace OddSix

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

end OddSix

namespace OddSix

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

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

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

-- Original target for isolated testing.


namespace OddSix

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

end OddSix

namespace OddSix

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

namespace OddSeven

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

end OddSeven

namespace OddSeven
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

end OddSeven

namespace OddSeven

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

end OddSeven

namespace OddSeven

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

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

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

-- Original target for isolated testing.


namespace OddSeven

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


namespace Full43

set_option maxHeartbeats 1600000 in
theorem combine (six : OddSix.Six) (seven : OddSeven.Seven) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  unfold OddSix.Six at six
  unfold OddSeven.Seven at seven
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3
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

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := Full43.combine (OddSix.wrap OddSix.discharge) (OddSeven.wrap OddSeven.discharge)
