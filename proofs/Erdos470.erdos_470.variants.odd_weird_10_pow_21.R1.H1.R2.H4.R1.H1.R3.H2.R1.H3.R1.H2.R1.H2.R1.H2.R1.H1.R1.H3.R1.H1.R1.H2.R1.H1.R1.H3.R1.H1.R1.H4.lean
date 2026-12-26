import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
Both specified subcases follow from a stronger six-prime statement
after 47 and 53. If one occurs only once, use divisibility by 12.
Otherwise the remaining cofactor is smaller than 17. Its support
leaves 1 and 5, and a short modular certificate concludes.
-/

namespace OddBlock

def Dense (m : ℕ) : Prop :=
  ∀ x : ℕ, 53 < x → x ≤ m → ∃ d : ℕ, d ∣ m ∧ 53 ≤ d ∧ d < x ∧ x ≤ 67*d

theorem dense_base : Dense (47*53) := by
  intro x hx hm
  exact ⟨53, by decide, by decide, hx, by omega⟩

theorem dense_mul (M p : ℕ) (hM : 53 ≤ M) (hp : 0 < p) (hle : p ≤ M)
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

theorem dense_of (m A : ℕ) (ha : 53 ≤ A) (had : Dense A) (hb : A ∣ m)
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
lemma seedBase {m : ℕ} (h47 : 47 ∣ m) (h53 : 53 ∣ m) :
    Fills (pool m 53) (110+178*53) := by
  have h0 := seed
  have h1 : Fills (insert 47 (↑digits : Set ℕ)) (110+47) := by
    intro t ht hu
    by_cases he : t ≤ 110
    · exact (h0 t ht he).enlarge (Set.subset_insert _ _)
    by_cases hv : t ≥ 115
    · obtain ⟨S, hs, e⟩ := h0 (t-47) (by omega) (by omega)
      have ha : 47 ∉ S := fun h => (by decide : 47 ∉ digits) (hs _ h)
      refine ⟨insert 47 S, ?_, ?_⟩
      · intro a h
        rcases Finset.mem_insert.mp h with rfl|h'
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hs _ h')
      · rw [Finset.sum_insert ha, e]
        omega
    have : t = 111 ∨ t = 112 ∨ t = 113 ∨ t = 114 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact ⟨{1,3,15,45,47}, by decide, by decide⟩
    · exact ⟨{3,9,25,75}, by decide, by decide⟩
    · exact ⟨{1,3,9,25,75}, by decide, by decide⟩
    · exact ⟨{5,9,25,75}, by decide, by decide⟩
  have h2 := h1.addOne (d := 53) (by decide) (by decide)
  have h3 := h2.addOne (d := 141) (by decide) (by decide)
  have h4 := h3.addOne (d := 235) (by decide) (by decide)
  have h5 := h4.addOne (d := 423) (by decide) (by decide)
  have h6 := h5.addOne (d := 705) (by decide) (by decide)
  have h7 := h6.addOne (d := 1175) (by decide) (by decide)
  have h8 := h7.addOne (d := 2115) (by decide) (by decide)
  have h9 := h8.addOne (d := 3525) (by decide) (by decide)
  have h10 := h9.addOne (d := 159) (by decide) (by decide)
  have h11 := h10.addOne (d := 265) (by decide) (by decide)
  have h12 := h11.addOne (d := 477) (by decide) (by decide)
  have h13 := h12.addOne (d := 795) (by decide) (by decide)
  have h14 := h13.addOne (d := 1325) (by decide) (by decide)
  refine h14.enlarge ?_ (by decide)
  intro v hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨53,h53,by decide,25,by decide,by decide⟩
  · exact ⟨53,h53,by decide,15,by decide,by decide⟩
  · exact ⟨53,h53,by decide,9,by decide,by decide⟩
  · exact ⟨53,h53,by decide,5,by decide,by decide⟩
  · exact ⟨53,h53,by decide,3,by decide,by decide⟩
  · exact ⟨47,h47,by decide,75,by decide,by decide⟩
  · exact ⟨47,h47,by decide,45,by decide,by decide⟩
  · exact ⟨47,h47,by decide,25,by decide,by decide⟩
  · exact ⟨47,h47,by decide,15,by decide,by decide⟩
  · exact ⟨47,h47,by decide,9,by decide,by decide⟩
  · exact ⟨47,h47,by decide,5,by decide,by decide⟩
  · exact ⟨47,h47,by decide,3,by decide,by decide⟩
  · exact ⟨53,h53,by decide,1,by decide,by decide⟩
  · exact ⟨47,h47,by decide,1,by decide,by decide⟩
  · exact seedToPool (by decide : 1 ≤ 53) hd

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
    (h47 : 47 ∣ m) (h53 : 53 ∣ m) (dense : Dense m)
    (d : ℕ) (hd : d ∣ m) (hl : 53 ≤ d) :
    Fills (pool m d) (110 + 178*d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 53
    · subst d
      exact seedBase h47 h53
    obtain ⟨e, he, he0, hed, hr⟩ := dense d (by omega) (Nat.le_of_dvd hm hd)
    exact grow hm hc hd hed (by omega) (by omega) (ih e hed he he0)

lemma usable {m : ℕ} (hm : 0 < m) : pool m m ⊆ allowed m := by
  rintro v ⟨d,hd,hmd,r,hr,rfl⟩
  obtain ⟨_, hlt, hdv⟩ := digitFacts r hr
  exact ⟨Nat.mul_dvd_mul hdv hd,
    lt_of_le_of_lt (Nat.mul_le_mul_left r hmd) (Nat.mul_lt_mul_of_pos_right hlt hm)⟩

theorem no_weird (m j : ℕ) (hm : 0 < m) (hc : Nat.Coprime 225 m)
    (hb : 47*53 ∣ m)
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
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*47*53*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L) :
    x ≤ 47*53 ∧ y ≤ 47*53*x ∧ z ≤ 47*53*x*y ∧ q ≤ 47*53*x*y*z := by
  have h0b : x ≤ 2491 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*47*53*2491*2491*2491*2491*2491*2491*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 2491 ≤ x)) (by omega : 2491 ≤ y)) (by omega : 2491 ≤ z)) (by omega : 2491 ≤ w)) (by omega : 2491 ≤ u)) (by omega : 2491 ≤ q)) hL
  have h1b : y ≤ 146969 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*47*53*59*146969*146969*146969*146969*146969*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 59 ≤ x)) (by omega : 146969 ≤ y)) (by omega : 146969 ≤ z)) (by omega : 146969 ≤ w)) (by omega : 146969 ≤ u)) (by omega : 146969 ≤ q)) hL
  have h2b : z ≤ 8671171 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*47*53*59*59*8671171*8671171*8671171*8671171*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 59 ≤ x)) (by omega : 59 ≤ y)) (by omega : 8671171 ≤ z)) (by omega : 8671171 ≤ w)) (by omega : 8671171 ≤ u)) (by omega : 8671171 ≤ q)) hL
  have h3b : q ≤ 511599089 := by
    by_contra! hh
    apply hb.not_ge
    rw [he]
    calc
      10^21 ≤ 225*47*53*59*59*59*59*59*511599089*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 59 ≤ x)) (by omega : 59 ≤ y)) (by omega : 59 ≤ z)) (by omega : 59 ≤ w)) (by omega : 59 ≤ u)) (by omega : 511599089 ≤ q)) hL
  have hby := Nat.mul_le_mul_left (47*53) h1
  have hbz := Nat.mul_le_mul hby (by omega : 59 ≤ y)
  have hbq := Nat.mul_le_mul hbz (by omega : 59 ≤ z)
  exact ⟨h0b, h1b.trans hby, h2b.trans hbz, h3b.trans hbq⟩

theorem blockDense (n m L : ℕ) (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*47*53*x*y*z*w*u*q*L) (hb : n < 10^21) (hL : 1 ≤ L)
    (hm : 47*53*x*y*z ∣ m) (hp : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ q) : Dense m := by
  obtain ⟨ax,ay,az,aq⟩ := boundsSix n L x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hb hL
  have hdx := dense_mul _ x (by decide) hx.pos ax dense_base
  have hdy := dense_mul _ y (by omega) hy.pos ay hdx
  have hdz := dense_mul _ z (by omega) hz.pos az hdy
  exact dense_of m _ (by omega : 53 ≤ 47*53*x*y*z) hdz hm (fun p pr d => (hp p pr d).trans aq)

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
  closes [(3, 2, true), (5, 2, false), (47, 1, false), (53, 1, false)] 59 6 (10 ^ 21)



-- BEGIN WRAP
def BlockStatement : Prop :=
  ∀ m x y z w u q L v : ℕ, x.Prime → y.Prime → z.Prime → w.Prime → u.Prime → q.Prime →
  59 ≤ x → x < y → y < z → z < w → w < u → u < q →
  m = 47*53*x*y*z*w*u*q*L → 0 < m → Nat.Coprime 225 m →
  (∀ p : ℕ, p.Prime → p ∣ m → p = 47 ∨ p = 53 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q) →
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
  obtain rfl : 47 = c := hc.2.1
  obtain rfl : 53 = d := hd.2.1
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,r⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨hx,_,hxp,_,hi,hy,_,hyp,_,hj,hz,_,hzp,_,hk,hw,_,hwp,_,hl,hu,_,hup,_,ht,hq,_,hqp,_,hr,_⟩ := hys
  let m := 47^c' * (53^d' * (x^i * (y^j * (z^k * (w^l * (u^t * q^r))))))
  let L := 47^(c'-1) * 53^(d'-1) *
    x^(i-1) * y^(j-1) * z^(k-1) * w^(l-1) * u^(t-1) * q^(r-1)
  have hfac : m = 47*53*x*y*z*w*u*q*L := by
    have splitpow (a e : ℕ) (hpos : 1 ≤ e) : a ^ e = a ^ (e-1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    unfold m L
    rw [splitpow 47 c' hc.2.2.1, splitpow 53 d' hd.2.2.1,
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
  have hsupport (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : p = 47 ∨ p = 53 ∨ p = x ∨ p = y ∨ p = z ∨ p = w ∨ p = u ∨ p = q := by
    simp only [m, hp.dvd_mul] at hpm
    rcases hpm with hpm | hpm | hpm | hpm | hpm | hpm | hpm | hpm
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47)).mp
        (hp.dvd_of_dvd_pow hpm)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 53)).mp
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
    have small (p : ℕ) (hp : p.Prime) (hlt : p < 47) : Nat.Coprime p m :=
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
theorem wrap (h : BlockStatement) : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  have all := proveSix h
  unfold Six at all
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4
  dsimp only at all ⊢
  refine ⟨?_ , ?_ ⟩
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
      exact Tail.lower (s := 59) rest (by decide)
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
      refine ⟨(by decide : 59 ≤ 61), (by decide : 2 < 61), hi.1, ⟨30,rfl⟩, hi.2.2.1, ?_⟩
      refine ⟨(by decide : 63 ≤ 67), (by decide : 2 < 67), hj.1, ⟨33,rfl⟩, hj.2.2.1, ?_⟩
      exact Tail.lower (s := 69) rest (by decide)
    · simpa using hlen

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1200000 in
/-- At least one of the first four tail primes is a singleton. -/
theorem congruences (n x y z w u q L : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (heq : n = 225*47*53*x*y*z*w*u*q*L) (hp : 0 < n) (hs : n < 10^21)
    (hbad : ¬ 53 ∣ L) : 12 ∣ ∑ d ∈ n.divisors, d := by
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
    have hy' : 59 ≤ y := by omega
    have hz' : 59 ≤ z := by omega
    have hw' : 59 ≤ w := by omega
    have hu' : 59 ≤ u := by omega
    have hq' : 59 ≤ q := by omega
    apply hs.not_ge
    rw [heq]
    calc
      10^21 ≤ 225*47*53*59*59*59*59*59*59*(59*59*59*59) := by decide
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ h1) hy') hz') hw') hu') hq')
        ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hy') hz') hw').trans hl)
  obtain ⟨a,t,r,s,ha,ht,hr,sp,alo,tlo,rlo,slo,au,at',ar,as',aL,prod⟩ :
      ∃ a t r s : ℕ, a.Prime ∧ t.Prime ∧ r.Prime ∧ s.Prime ∧
        59 ≤ a ∧ 59 ≤ t ∧ 59 ≤ r ∧ 59 ≤ s ∧ a < u ∧ a ≠ t ∧ a ≠ r ∧ a ≠ s ∧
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
  let M := 225*47*53*t*r*s*u*q*L
  have haM : a.Coprime M := by
    have small (d : ℕ) (h : d ≠ 0) (hd : d ≤ 53) : a.Coprime d :=
      Nat.coprime_of_lt_prime h (by omega) ha
    unfold M
    rw [show 225 = 15*15 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨small 15 (by decide) (by decide), small 15 (by decide) (by decide)⟩,
      small 47 (by decide) (by decide)⟩, small 53 (by decide) (by decide)⟩,
      (Nat.coprime_primes ha ht).mpr at'⟩, (Nat.coprime_primes ha hr).mpr ar⟩,
      (Nat.coprime_primes ha sp).mpr as'⟩, (Nat.coprime_primes ha hu).mpr au.ne⟩,
      (Nat.coprime_primes ha hq).mpr (by omega)⟩, ha.coprime_iff_not_dvd.mpr aL⟩
  have h6m : 6 ∣ ∑ d ∈ M.divisors, d := by
    have hm : M = 53*(225*47*t*r*s*u*q*L) := by unfold M; ac_rfl
    rw [hm]
    apply (show 6 ∣ 53+1 by decide).trans
    have hpr : Nat.Prime 53 := by decide
    apply sigma_dvd 53 _ hpr
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩, (Nat.coprime_primes hpr ht).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hr).mpr (by omega)⟩, (Nat.coprime_primes hpr sp).mpr (by omega)⟩,
      (Nat.coprime_primes hpr hu).mpr (by omega)⟩, (Nat.coprime_primes hpr hq).mpr (by omega)⟩,
      hpr.coprime_iff_not_dvd.mpr hbad⟩
  have hn : n = a*M := by
    rw [heq, show 225*47*53*x*y*z*w = 225*47*53*(x*y*z*w) by ac_rfl, prod]
    unfold M
    ac_rfl
  have ha2 : 2 ∣ a+1 := by have := ha.eq_two_or_odd; omega
  rw [hn, haM.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr ha, add_comm 1]
  exact Nat.mul_dvd_mul ha2 h6m

end OddBlock

namespace OddBlock.Six53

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

end OddBlock.Six53

namespace OddBlock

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

lemma ds_five (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 59 ≤ p → Nat.Coprime A p)
    (x y z w u : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) :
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

lemma ds_six (A : ℕ) (ha : ∀ p : ℕ, p.Prime → 59 ≤ p → Nat.Coprime A p)
    (x y z w u q : ℕ) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q) :
    ds (A*x*y*z*w*u*q) = ds A*((x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)) := by
  have c : Nat.Coprime (A*x*y*z*w*u) q := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨ha q hq (by omega), (Nat.coprime_primes hx hq).mpr (by omega)⟩,
      (Nat.coprime_primes hy hq).mpr (by omega)⟩, (Nat.coprime_primes hz hq).mpr (by omega)⟩,
      (Nat.coprime_primes hw hq).mpr (by omega)⟩, (Nat.coprime_primes hu hq).mpr (by omega)⟩
  rw [ds_append hq c, ds_five A ha x y z w u hx hy hz hw hu h1 h2 h3 h4 h5, Nat.mul_assoc]

lemma base_sum (v : ℕ) (hv : v=1 ∨ v=5) :
    ds (1396143225*v) = if v=1 then 2604101773 else (13*156*2257*2863) := by
  have form : ∀ A : ℕ, Nat.Coprime A 47 → Nat.Coprime A 53 →
      ds (A*47^2*53^2) = ds A * 2257 * 2863 := by
    intro A ha hb
    have h : Nat.Coprime (A*47^2) (53^2) :=
      (Nat.coprime_mul_iff_left.mpr ⟨hb,(by decide : Nat.Coprime 47 53).pow_left _⟩).pow_right _
    rw [ds_mul h, ds_mul (ha.pow_right _)]
    have p : ds (47^2) = 2257 := by
      unfold ds
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 47)]
      decide
    have q : ds (53^2) = 2863 := by
      unfold ds
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 53)]
      decide
    rw [p,q]
  rcases hv with rfl|rfl
  · rw [show 1396143225*1=225*47^2*53^2 by decide, form 225 (by decide) (by decide),
      show ds 225 = 403 by decide]
    decide
  · rw [show 1396143225*5=1125*47^2*53^2 by decide, form 1125 (by decide) (by decide),
      show 1125=9*125 by decide, ds_mul (by decide : Nat.Coprime 9 125),
      show ds 9 = 13 by decide,show ds 125 = 156 by decide]
    decide

lemma base_cop (v : ℕ) (hv : v=1 ∨ v=5) (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) :
    Nat.Coprime (1396143225*v) p := by
  rw [show 1396143225=15*15*47*47*53*53 by decide]
  have c (a : ℕ) (lo : 0 < a) (hi : a ≤ 53) : Nat.Coprime a p :=
    (Nat.coprime_of_lt_prime lo.ne' (by omega) hp).symm
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨⟨⟨c 15 (by decide) (by decide),c 15 (by decide) (by decide)⟩,
    c 47 (by decide) (by decide)⟩,c 47 (by decide) (by decide)⟩,
    c 53 (by decide) (by decide)⟩,c 53 (by decide) (by decide)⟩,c v (by omega) (by omega)⟩

end OddBlock

namespace OddBlock

lemma first_solo (n x y z w u q L : ℕ)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 225*47*53*x*y*z*w*u*q*L) (h3n : 3 ∣ n) (hL : ¬47 ∣ L) : GoodSigma n := by
  apply good12 n h3n
  have so (p : ℕ) (hp : p.Prime) (hl : 59 ≤ p) : Nat.Coprime 47 p :=
    (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm
  have hs : Nat.Coprime 47 (225*53*x*y*z*w*u*q*L) := by
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨by decide,by decide⟩,so x hx h1⟩,so y hy (by omega)⟩,
      so z hz (by omega)⟩,so w hw (by omega)⟩,so u hu (by omega)⟩,so q hq (by omega)⟩,
      (by decide : Nat.Prime 47).coprime_iff_not_dvd.mpr hL⟩
  rw [show n = 47*(225*53*x*y*z*w*u*q*L) by rw [he]; ac_rfl,
    hs.sum_divisors_mul]
  exact dvd_mul_of_dvd_left (by decide) _

set_option maxHeartbeats 1200000 in
lemma both_repeat (n x y z w u q t : ℕ)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime) (hq : q.Prime)
    (h1 : 59 ≤ x) (h2 : x < y) (h3 : y < z) (h4 : z < w) (h5 : w < u) (h6 : u < q)
    (he : n = 1396143225*t*x*y*z*w*u*q) (h3n : 3 ∣ n) (ht : t=1 ∨ t=5)
    (hb : n < 10^21) : GoodSigma n := by
  let V := (x+1)*(y+1)*(z+1)*(w+1)*(u+1)*(q+1)
  have hv : 4 ∣ V := by
    have a : 2 ∣ x+1 := by have := hx.eq_two_or_odd; omega
    have b : 2 ∣ y+1 := by have := hy.eq_two_or_odd; omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Nat.mul_dvd_mul a b) _) _) _) _
  have hs : ds n = (if t=1 then 2604101773 else 13*156*2257*2863)*V := by
    rw [he,ds_six _ (base_cop t ht) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6,base_sum t ht]
  rcases ht with rfl|rfl
  · rw [if_pos rfl] at hs
    have he' : n = 1396143225*(x*y*z*w*u*q) := by rw [he,mul_one];ac_rfl
    rw [he'] at hb
    change 4 ∣ ds n ∧ ds n ≠ 2*n+2 ∧ ds n ≠ 2*n+22
    rw [hs,he']
    exact ⟨dvd_mul_of_dvd_right hv _,
      six_sieve53 2 (Or.inl rfl) x y z w u q hx hy hz hw hu hq (by omega) h2 h3 h4 h5 h6 hb,
      six_sieve53 22 (Or.inr rfl) x y z w u q hx hy hz hw hu hq (by omega) h2 h3 h4 h5 h6 hb⟩
  · rw [if_neg (by decide : (5:ℕ) ≠ 1)] at hs
    apply good12 n h3n
    change 12 ∣ ds n
    rw [hs]
    exact Nat.mul_dvd_mul (by decide : 3 ∣ 13*156*2257*2863) hv

end OddBlock

namespace OddBlock

set_option maxHeartbeats 1500000 in
theorem discharge : BlockStatement := by
  intro m x y z w u q L v hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 he hm hc hp hs hweird hd
  have hn : 0 < 225*(5^v*m) := by positivity
  have heq : 225*(5^v*m) = 225*47*53*x*y*z*w*u*q*(5^v*L) := by rw [he]; ac_rfl
  have hL : 1 ≤ 5^v*L := by
    by_contra! h
    rw [heq, show 5^v*L = 0 by omega, mul_zero] at hn
    omega
  have hb : 47*53*x*y*z ∣ m := by
    refine ⟨w*u*q*L, ?_⟩
    rw [he]; ac_rfl
  have hpq (p : ℕ) (pr : p.Prime) (d : p ∣ m) : p ≤ q := by
    have := hp p pr d
    omega
  have hden := blockDense _ m (5^v*L) x y z w u q hx hy hz hw hu hq h1 h2 h3 h4 h5 h6
    heq hs hL hb hpq
  have hbase : 47*53 ∣ m := dvd_trans ⟨x*y*z, by ac_rfl⟩ hb
  have h3n : 3 ∣ 225*(5^v*m) := dvd_mul_of_dvd_left (by decide) _
  refine no_weird m v hm hc hbase hden ?_ hweird hd
  by_cases h53 : 53 ∣ 5^v*L
  case neg =>
    exact good12 _ h3n (congruences _ x y z w u q (5^v*L) hx hy hz hw hu hq
      h1 h2 h3 h4 h5 h6 heq hn hs h53)
  by_cases h47 : 47 ∣ 5^v*L
  case neg =>
    exact first_solo _ x y z w u q (5^v*L) hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 heq h3n h47
  obtain ⟨t,ht⟩ := (by decide : Nat.Coprime 47 53).mul_dvd_of_dvd_of_dvd h47 h53
  have hf : 225*(5^v*m)=1396143225*t*x*y*z*w*u*q := by rw [heq,ht]; ring
  have low : t < 17 := by
    by_contra! h
    apply hs.not_ge
    rw [hf]
    calc
      10^21 ≤ 1396143225*17*59*59*59*59*59*59 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h1) (by omega : 59 ≤ y))
        (by omega : 59 ≤ z)) (by omega : 59 ≤ w)) (by omega : 59 ≤ u)) (by omega : 59 ≤ q)
  have test : ∀ a ∈ Finset.Icc 1 16, (∀ p ∈ Finset.Icc 2 16, p.Prime → p ∣ a → p=5) →
      a=1 ∨ a=5 := by decide
  have small := test t (Finset.mem_Icc.mpr (by omega)) (by
    intro p h pr e
    have : p ∣ 5^v*L := by rw [ht]; exact dvd_mul_of_dvd_right e _
    rcases pr.dvd_mul.mp this with e|e
    · exact (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp (pr.dvd_of_dvd_pow e)
    have hm' : p ∣ m := by rw [he]; exact dvd_mul_of_dvd_right e _
    have := hp p pr hm'
    have := Finset.mem_Icc.mp h
    omega)
  exact both_repeat _ x y z w u q t hx hy hz hw hu hq h1 h2 h3 h4 h5 h6 hf h3n small hs

end OddBlock

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := OddBlock.wrap OddBlock.discharge
