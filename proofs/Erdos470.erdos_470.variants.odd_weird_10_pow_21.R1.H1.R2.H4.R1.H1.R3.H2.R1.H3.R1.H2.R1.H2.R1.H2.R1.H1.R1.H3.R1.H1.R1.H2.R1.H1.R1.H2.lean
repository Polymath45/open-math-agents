import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
Two cases with 5 to the first power and one with exponent at least two.
For one factor of 5, bootstrap the subset sums using residues. For higher powers
use the divisor-sum interval and a four-prime congruence in the exceptional cases.
The 29 case with higher powers overlaps a desk report by @para1lel.
-/

namespace Div45

def Rep (A : ℕ → Prop) (t : ℕ) := ∃ S : Finset ℕ, (∀ d ∈ S, A d) ∧ ∑ d ∈ S, d = t

def Ok (m d : ℕ) := d ∣ 45*m ∧ d < 45*m

def Rich (m : ℕ) := ∀ t : ℕ, t ≤ 10*m → (146 ≤ t ∨ t%12 = 6) → Rep (Ok m) t

def mask : List ℕ → ℕ
  | [] => 1
  | a::as => let M := mask as; M ||| (M <<< a)

theorem sound {A : ℕ → Prop} (L : List ℕ) (hn : L.Nodup)
    (h : ∀ d ∈ L, A d) (t : ℕ) (ht : (mask L).testBit t) : Rep A t := by
  suffices Rep (fun d => d ∈ L) t by
    obtain ⟨S,hS,he⟩ := this
    exact ⟨S,fun d hd => h d (hS d hd),he⟩
  clear h
  induction L generalizing t with
  | nil =>
    change (2^0 : ℕ).testBit t = true at ht
    rw [Nat.testBit_two_pow] at ht
    obtain rfl := of_decide_eq_true ht
    exact ⟨∅,by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rw [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true] at ht
    rcases ht with ht|⟨hl,ht⟩
    · obtain ⟨S,hS,he⟩ := ih hn t ht
      exact ⟨S,fun d hd => List.mem_cons_of_mem _ (hS d hd),he⟩
    obtain ⟨S,hS,he⟩ := ih hn _ ht
    have : a ∉ S := fun e => ha (hS _ e)
    refine ⟨insert a S,?_,?_⟩
    · intro d hd
      rcases Finset.mem_insert.mp hd with rfl|e
      · simp
      · exact List.mem_cons_of_mem _ (hS d e)
    have := of_decide_eq_true hl
    rw [Finset.sum_insert (show a ∉ S from fun e => ha (hS _ e)),he]
    omega

def block (p : ℕ) : List ℕ := [p,3*p,5*p,9*p,15*p,45*p]

def seeds (a b : ℕ) := block 1 ++ block a ++ block b ++ [a*b,3*(a*b),5*(a*b),9*(a*b)]

abbrev Test (a b : ℕ) :=
  let L := seeds a b
  L.Nodup ∧ (∀ d ∈ L, d ∣ 45*(a*b) ∧ d < 45*(a*b)) ∧
  (mask L >>> 146) &&& (2^(10*(a*b)-145)-1) = 2^(10*(a*b)-145)-1 ∧
  (∀ t ∈ Finset.range 146, t%12=6 → (mask L).testBit t = true)

abbrev RTest (p q : ℕ) :=
  let L := block 1 ++ block q
  L.Nodup ∧ (∀ d ∈ L, d ∣ 45*(p*q) ∧ d < 45*(p*q) ∧ ¬ p ∣ d) ∧
  ∀ r ∈ Finset.range p, ∃ k ∈ Finset.range 4, (mask L).testBit (r+p*k) = true

def Small (a b : ℕ) : Prop := (a=29 ∧ b ∈ [31,37,41,43,47,53]) ∨ (a=37 ∧ b=41)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6000000 in
lemma tested {a b : ℕ} (h : Small a b) : Test a b ∧ RTest a b ∧ RTest b a := by
  rcases h with ⟨rfl,h⟩|⟨rfl,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · decide +kernel

lemma full {a b : ℕ} (h : Small a b) : Rich (a*b) := by
  obtain ⟨hn,hd,hb,hs⟩ := (tested h).1
  intro t ht hu
  apply sound (seeds a b) hn hd
  by_cases he : 146 ≤ t
  · have e := congrArg (fun z : ℕ => z.testBit (t-146)) hb
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
      show 146+(t-146)=t by omega,decide_eq_true (show t-146 < 10*(a*b)-145 by omega)] at e
    simpa using e
  exact hs t (Finset.mem_range.mpr (by omega)) (hu.resolve_left he)
end Div45

namespace Div45

lemma Ok.lift {m n d : ℕ} (h : Ok m d) (hn : 0 < n) (hd : m ∣ n) : Ok n d :=
  ⟨h.1.trans (Nat.mul_dvd_mul_left 45 hd),h.2.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hn hd))⟩

lemma Rep.lift {m n t : ℕ} (h : Rep (Ok m) t) (hn : 0 < n) (hd : m ∣ n) : Rep (Ok n) t := by
  obtain ⟨S,hS,he⟩ := h
  exact ⟨S,fun d e => (hS _ e).lift hn hd,he⟩

lemma scale {m p s r : ℕ} (hm : 0 < m) (hp : 0 < p) (h : Rep (Ok m) s)
    (u : Rep (fun d => Ok m d ∧ ¬p ∣ d) r) : Rep (Ok (m*p)) (p*s+r) := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := u
  have hd : Disjoint (S.image (p * ·)) T := by
    rw [Finset.disjoint_left]
    intro d hd he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
    exact (hT _ he).2 (dvd_mul_right _ _)
  refine ⟨S.image (p * ·) ∪ T,?_,?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hdv,hlt⟩ := hS a ha
      unfold Ok
      rw [show 45*(m*p) = p*(45*m) by ac_rfl]
      exact ⟨Nat.mul_dvd_mul_left _ hdv, Nat.mul_lt_mul_of_pos_left hlt hp⟩
    · exact (hT _ hv).1.lift (by positivity) (dvd_mul_right _ _)
  · rw [Finset.sum_union hd,Finset.sum_image (by
      intro a _ b _ he
      exact Nat.eq_of_mul_eq_mul_left hp he)]
    change (∑ d ∈ S, p*d) + (∑ d ∈ T, d) = p*s+r
    rw [← Finset.mul_sum,hs,ht]

def Digits (m p : ℕ) : Prop :=
  ∀ t : ℕ, 10*m < t → ∃ s r, p*s+r=t ∧ (146 ≤ s ∨ s%12=6) ∧
    Rep (fun d => Ok m d ∧ ¬p ∣ d) r

theorem smallDigits {p q : ℕ} (hp : 0 < p) (hl : 149*p ≤ 10*(p*q)) (h : RTest p q) :
    Digits (p*q) p := by
  obtain ⟨hn,hd,hc⟩ := h
  intro t ht
  obtain ⟨k,hk,hr⟩ := hc (t%p) (Finset.mem_range.mpr (Nat.mod_lt _ hp))
  have hu := Finset.mem_range.mp hk
  have ht' := (Nat.le_div_iff_mul_le hp).mpr (hl.trans ht.le)
  refine ⟨t/p-k,t%p+p*k,?_,Or.inl (by omega),?_⟩
  · rw [Nat.mul_sub]
    have h0 := Nat.div_add_mod t p
    have h1 := Nat.mul_le_mul_left p (show k ≤ t/p by omega)
    omega
  apply sound (block 1 ++ block q) hn _ _ hr
  intro d hd'
  obtain ⟨h₁,h₂,h₃⟩ := hd d hd'
  exact ⟨⟨h₁,h₂⟩,h₃⟩

theorem largeDigits {m p : ℕ} (h : Rich m) (hp : p.Prime) (hc : p.Coprime (45*m))
    (hl : 146+12*p ≤ 10*m) : Digits m p := by
  intro t ht
  let v := (t-146)/p
  have hv : 12 ≤ v := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  let s := 12*((v-6)/12)+6
  have hs : s ≤ v := by unfold s;omega
  have hs' : v < s+12 := by unfold s;omega
  have h₁ : p*s ≤ t-146 := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp.pos).mp hs
  have h₂ : t-146 < p*(s+12) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp.pos).mp hs'
  rw [Nat.mul_add,Nat.mul_comm p 12] at h₂
  refine ⟨s,t-p*s,by omega,Or.inr (by unfold s;omega),?_⟩
  obtain ⟨S,hS,he⟩ := h (t-p*s) (by omega) (Or.inl (by omega))
  exact ⟨S,fun d e => ⟨hS _ e,fun hy => hp.coprime_iff_not_dvd.mp hc (hy.trans (hS d e).1)⟩,he⟩

theorem increase {a m p : ℕ} (ha : a ∣ m) (hm : 0 < m) (hp : 0 < p)
    (dig : Digits a p) (h : Rich m) : Rich (m*p) := by
  intro t hu ht
  by_cases hl : t ≤ 10*m
  · exact (h _ hl ht).lift (by positivity) (dvd_mul_right _ _)
  obtain ⟨s,r,he,hs,T,hT,hr⟩ := dig t (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm ha)) (by omega))
  have hle : s ≤ 10*m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p*(10*m) = 10*(m*p) by ac_rfl]
    omega
  rw [← he]
  exact scale hm hp (h s hle hs) ⟨T,fun d hd => ⟨(hT _ hd).1.lift hm ha,(hT _ hd).2⟩,hr⟩

theorem repeatPower {a m p : ℕ} (ha : a ∣ m) (hm : 0 < m) (hp : 0 < p)
    (dig : Digits a p) (h : Rich m) (k : ℕ) : Rich (m*p^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc]
    exact increase (ha.trans (dvd_mul_right _ _)) (by positivity) hp dig ih

end Div45

namespace Div45

def ds (k : ℕ) := ∑ i ∈ k.divisors, i
def pp (p i : ℕ) := p^(i+1)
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

end Div45

namespace Div45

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
  ap : Nat.Prime a
  bp : Nat.Prime b
  xp : Nat.Prime x
  yp : Nat.Prime y
  zp : Nat.Prime z
  wp : Nat.Prime w
  up : Nat.Prime u
  qp : Nat.Prime q
  h0 : 29 ≤ a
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
def n := 45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l*pp r.u r.t*pp r.q r.g
def sig := ds 45*ds (pp r.a r.c)*ds (pp r.b r.d)*ds (pp r.x r.i)*ds (pp r.y r.j)*ds (pp r.z r.k)*ds (pp r.w r.l)*ds (pp r.u r.t)*ds (pp r.q r.g)
def P := r.a*r.b*r.x*r.y*r.z*r.w*r.u*r.q

lemma expand : r.n = 45*r.m := by
  unfold n m
  ac_rfl

lemma unfold_m : r.m = r.P*r.wgt := by
  unfold m P wgt pp
  simp only [pow_succ]
  ac_rfl

lemma form : r.n = 45*r.P*r.wgt := by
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
  have helper (p : ℕ) (hp : p.Prime) (hl : 29 ≤ p) (e : ℕ) : Nat.Coprime 225 (pp p e) := by
    have cp : Nat.Coprime p 15 := Nat.coprime_of_lt_prime (by decide) (by omega) hp
    exact (Nat.coprime_mul_iff_left.mpr ⟨cp.symm,cp.symm⟩ : Nat.Coprime (15*15) p).pow_right _
  simp only [m, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (helper _ r.ap r.h0 _) (helper _ r.bp (le_trans r.h0 (le_of_lt r.h1)) _)) (helper _ r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (helper _ r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (helper _ r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (helper _ r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (helper _ r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (helper _ r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))

lemma cop_base (p : ℕ) (hp : p.Prime) (hl : 29 ≤ p) : Nat.Coprime 45 p := by
  have h := (Nat.coprime_of_lt_prime (by decide : 15 ≠ 0) (by omega : 15 < p) hp).symm
  exact (h.mul_left h).of_dvd_left (by decide)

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
  have ca := cop_base _ r.ap r.h0
  have cb : Nat.Coprime (45*pp r.a r.c) r.b := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (cop_base _ r.bp (by omega)) (((Nat.coprime_primes r.ap r.bp).mpr (by omega)).pow_left _))
  have cx : Nat.Coprime (45*pp r.a r.c*pp r.b r.d) r.x := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (cop_base _ r.xp (by omega)) (((Nat.coprime_primes r.ap r.xp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.xp).mpr (by omega)).pow_left _))
  have cy : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i) r.y := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (cop_base _ r.yp (by omega)) (((Nat.coprime_primes r.ap r.yp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.yp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.yp).mpr (by omega)).pow_left _))
  have cz : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j) r.z := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (cop_base _ r.zp (by omega)) (((Nat.coprime_primes r.ap r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.zp).mpr (by omega)).pow_left _))
  have cw : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k) r.w := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (cop_base _ r.wp (by omega)) (((Nat.coprime_primes r.ap r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.wp).mpr (by omega)).pow_left _))
  have cu : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l) r.u := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (cop_base _ r.up (by omega)) (((Nat.coprime_primes r.ap r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.wp r.up).mpr (by omega)).pow_left _))
  have cq : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l*pp r.u r.t) r.q := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (cop_base _ r.qp (by omega)) (((Nat.coprime_primes r.ap r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.wp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.up r.qp).mpr (by omega)).pow_left _))
  unfold n sig
  rw [factor cq, factor cu, factor cw, factor cz, factor cy, factor cx, factor cb, factor ca]

lemma wgt_lb : 29^r.count ≤ r.wgt := by
  unfold count wgt
  simp only [pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left r.h0 _) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt r.h1)) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))



lemma size (h : r.n < 10^21) : r.count ≤ 5 := by
  by_contra! bad
  apply h.not_ge
  rw [r.form]
  have hp : 29^8 ≤ r.P := by
    have h0 := r.h0; have h1 := r.h1; have h2 := r.h2; have h3 := r.h3
    have h4 := r.h4; have h5 := r.h5; have h6 := r.h6; have h7 := r.h7
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x))
      (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 29 ≤ r.w)) (by omega : 29 ≤ r.u)) (by omega : 29 ≤ r.q)
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 hp)
    ((Nat.pow_le_pow_right (by decide : 0 < 29) bad).trans r.wgt_lb))

end Row
end Div45

namespace Div45

lemma singleton (p : ℕ) (hp : p.Prime) : ds (pp p 0) = p+1 := by
  unfold pp ds
  rw [show p^(0+1) = p by simp, Nat.sum_divisors_eq_sum_properDivisors_add_self,
     Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm]

lemma square (p : ℕ) (hp : p.Prime) : ds (pp p 1) = p*p+p+1 := by
  unfold pp ds
  rw [Nat.sum_divisors_prime_pow hp,show 1+1+1=3 by decide]
  simp [Finset.sum_range_succ]; ring

lemma weight_pow (p i : ℕ) (hp : p.Prime) (hl : 29 ≤ p) : 2^(1-i) ∣ ds (pp p i) := by
  cases i with
  | zero =>
    rw [singleton p hp]
    have := hp.eq_two_or_odd
    simp only [Nat.sub_zero,pow_one]
    omega
  | succ i => simp

namespace Row
variable (r : Row)

theorem four (h : r.count ≤ 5) : 4 ∣ r.sig := by
  have e := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (weight_pow _ r.c r.ap r.h0) (weight_pow _ r.d r.bp (le_trans r.h0 (le_of_lt r.h1)))) (weight_pow _ r.i r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))))) (weight_pow _ r.j r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))))) (weight_pow _ r.k r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))))) (weight_pow _ r.l r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))))) (weight_pow _ r.t r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))))) (weight_pow _ r.g r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7)))))
  have c : 2 ≤ (1-r.c)+(1-r.d)+(1-r.i)+(1-r.j)+(1-r.k)+(1-r.l)+(1-r.t)+(1-r.g) := by
    unfold count at h;omega
  have f : 4 ∣ 2^(1-r.c)*2^(1-r.d)*2^(1-r.i)*2^(1-r.j)*2^(1-r.k)*2^(1-r.l)*2^(1-r.t)*2^(1-r.g) := by
    simp only [← pow_add]
    exact pow_dvd_pow 2 c
  have v := dvd_mul_of_dvd_right (f.trans e) (ds 45)
  simp only [← Nat.mul_assoc] at v
  exact v


end Row
end Div45

namespace Div45

namespace Row
variable (r : Row)

lemma next_lb {p : ℕ} (hp : p.Prime) (x y : ℕ)
    (hl : x ≤ p) (gap : ∀ a ∈ Finset.Icc x (y-1), ¬ Nat.Prime a) : y ≤ p := by
  by_contra! h
  exact gap p (Finset.mem_Icc.mpr (by omega)) hp

theorem bound_sum (ab : r.n.Abundant) {c d : ℕ}
    (hb : Ratio (ds 45) 45 c d)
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


theorem choose (hab : r.n.Abundant) (ha : r.a=29) : Small r.a r.b := by
  have h1 := r.h1; have h2 := r.h2; have h3 := r.h3; have h4 := r.h4
  have h5 := r.h5; have h6 := r.h6; have h7 := r.h7
  have up : r.b ≤ 53 := by
    by_contra! h
    have lb := next_lb r.bp 54 59 (by omega) (by decide)
    have lx := next_lb r.xp 60 61 (by omega) (by decide)
    have ly := next_lb r.yp 62 67 (by omega) (by decide)
    have lz := next_lb r.zp 68 71 (by omega) (by decide)
    have lw := next_lb r.wp 72 73 (by omega) (by decide)
    have lu := next_lb r.up 74 79 (by omega) (by decide)
    have lq := next_lb r.qp 80 83 (by omega) (by decide)
    exact r.bound_sum hab (show Ratio (ds 45) 45 78 45 by unfold Ratio;decide)
      29 59 61 67 71 73 79 83 r.h0 lb lx ly lz lw lu lq (by decide) (by decide)
  have cases : ∀ b ∈ Finset.Icc 30 53, b.Prime → b ∈ [31,37,41,43,47,53] := by decide
  exact Or.inl ⟨ha,cases r.b (Finset.mem_Icc.mpr (by omega)) r.bp⟩

end Row
end Div45

namespace Div45

namespace Row
variable (r : Row)

theorem close (hs : r.n < 10^21) (hw : r.n.Weird)
    (hd : ∀ d ∈ r.n.properDivisors, d.Deficient) (rich : Rich r.m) : False := by
  have h4 : 4 ∣ ds r.n := by rw [ds_eq];exact r.four (r.size hs)
  have h3 : 3 ∣ ds r.n := by
    rw [ds_eq]
    unfold sig
    simp only [Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  have hc : Nat.Coprime 9 (5*r.m) :=
    Nat.coprime_mul_iff_right.mpr ⟨by decide,r.cop225.of_dvd_left (by decide)⟩
  have hm := r.mpos
  rw [expand] at hd hw h4 h3
  have ho : ¬ 2 ∣ r.m := by
    intro h
    exact (show ¬ Nat.Deficient 6 by decide)
      (hd 6 (Nat.mem_properDivisors.mpr ⟨by omega, by omega⟩))
  have h3c : Nat.Coprime 3 (5*r.m) := hc.of_dvd_left (by decide)
  have hs' : 4 * (∑ d ∈ (5*r.m).divisors, d) < 30*r.m := by
    have hx := hd (3*(5*r.m)) (Nat.mem_properDivisors.mpr
      ⟨⟨3, by omega⟩, by omega⟩)
    unfold Nat.Deficient at hx
    rw [← show (∑ d ∈ (3 : ℕ).divisors, d) = 4 by decide,
      ← h3c.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hbound : (∑ d ∈ (45*r.m).divisors, d) < 100*r.m := by
    rw [show 45*r.m = 9*(5*r.m) by omega, hc.sum_divisors_mul,
      show (∑ d ∈ (9 : ℕ).divisors, d) = 13 by decide]
    omega
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  let E := (∑ d ∈ (45*r.m).divisors, d) - 2 * (45*r.m)
  unfold ds at h3 h4
  obtain ⟨S,hS,hsum⟩ := rich E (by unfold E;omega) (Or.inr (by unfold E;omega))
  have sub : S ⊆ (45*r.m).properDivisors := fun {_} e => Nat.mem_properDivisors.mpr (hS _ e)
  apply hw.2
  refine ⟨by omega, (45*r.m).properDivisors \ S, Finset.sdiff_subset, ?_⟩
  have hpair := Finset.sum_sdiff (f := fun d => d) sub
  have hsum' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 45*r.m)
  unfold E at hsum
  omega

end Row
end Div45

namespace Div45
namespace Row
variable (r : Row)

lemma start (hab : Small r.a r.b) : Rich (pp r.a r.c*pp r.b r.d) := by
  obtain ⟨_,ta,tb⟩ := tested hab
  have h0 := r.h0
  have h1 := r.h1
  have ma := smallDigits r.ap.pos (by
    have hi := Nat.mul_le_mul_right r.a (by omega : 149 ≤ 10*r.b)
    rw [show 10*r.b*r.a=10*(r.a*r.b) by ac_rfl] at hi
    exact hi) ta
  have mb := smallDigits r.bp.pos (by
    have hi := Nat.mul_le_mul_right r.b (by omega : 149 ≤ 10*r.a)
    rw [show 10*r.a*r.b=10*(r.b*r.a) by ac_rfl] at hi
    exact hi) tb
  rw [Nat.mul_comm r.b r.a] at mb
  have hp := r.ap.pos
  have hq := r.bp.pos
  have ra := repeatPower (dvd_refl _) (by positivity) hp ma (full hab) r.c
  have rb := repeatPower (dvd_mul_right _ _) (by positivity) hq mb ra r.d
  unfold pp
  rw [pow_succ,pow_succ,show r.a^r.c*r.a*(r.b^r.d*r.b) = r.a*r.b*r.a^r.c*r.b^r.d by ac_rfl]
  exact rb

lemma nextRich (m p k : ℕ) (h : Rich m) (hp : p.Prime) (hc : Nat.Coprime (45*m) p)
    (hl : 146+12*p ≤ 10*m) : Rich (m*pp p k) :=
  repeatPower (dvd_refl _) (show 0 < m by omega) hp.pos (largeDigits h hp hc.symm hl) h (k+1)

lemma ppLower (p i : ℕ) (h : 29 ≤ p) : 29 ≤ pp p i := by
  unfold pp
  rw [pow_succ']
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

set_option maxHeartbeats 4400000 in
theorem complete (hs : r.n < 10^21) (hab : Small r.a r.b) : Rich r.m := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have cx : Nat.Coprime (45*pp r.a r.c*pp r.b r.d) r.x := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (cop_base _ r.xp (by omega)) (((Nat.coprime_primes r.ap r.xp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.xp).mpr (by omega)).pow_left _))
  have cy : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i) r.y := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (cop_base _ r.yp (by omega)) (((Nat.coprime_primes r.ap r.yp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.yp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.yp).mpr (by omega)).pow_left _))
  have cz : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j) r.z := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (cop_base _ r.zp (by omega)) (((Nat.coprime_primes r.ap r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.zp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.zp).mpr (by omega)).pow_left _))
  have cw : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k) r.w := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (cop_base _ r.wp (by omega)) (((Nat.coprime_primes r.ap r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.wp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.wp).mpr (by omega)).pow_left _))
  have cu : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l) r.u := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (cop_base _ r.up (by omega)) (((Nat.coprime_primes r.ap r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.up).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.wp r.up).mpr (by omega)).pow_left _))
  have cq : Nat.Coprime (45*pp r.a r.c*pp r.b r.d*pp r.x r.i*pp r.y r.j*pp r.z r.k*pp r.w r.l*pp r.u r.t) r.q := by
    simp only [Nat.coprime_mul_iff_left]
    exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (cop_base _ r.qp (by omega)) (((Nat.coprime_primes r.ap r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.bp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.xp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.yp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.zp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.wp r.qp).mpr (by omega)).pow_left _)) (((Nat.coprime_primes r.up r.qp).mpr (by omega)).pow_left _))
  have hwt : 1 ≤ r.wgt := (Nat.one_le_pow r.count 29 (by decide)).trans r.wgt_lb
  have first := r.start hab
  have lo1 := Nat.mul_le_mul (ppLower _ r.c h0) (ppLower r.b r.d (by omega))
  have upx : r.x ≤ 650 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 651 ≤ r.x)) (by omega : 651 ≤ r.y)) (by omega : 651 ≤ r.z)) (by omega : 651 ≤ r.w)) (by omega : 651 ≤ r.u)) (by omega : 651 ≤ r.q))) hwt)
  have richx := nextRich _ _ r.i first r.xp (by
    simp only [← Nat.mul_assoc]; exact cx) (le_trans (by omega : 146+12*r.x ≤ 10*841) (Nat.mul_le_mul_left 10 lo1))
  have lo2 := Nat.mul_le_mul lo1 (ppLower r.x r.i (by omega))
  have upy : r.y ≤ 12194 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 12195 ≤ r.y)) (by omega : 12195 ≤ r.z)) (by omega : 12195 ≤ r.w)) (by omega : 12195 ≤ r.u)) (by omega : 12195 ≤ r.q))) hwt)
  have richy := nextRich _ _ r.j richx r.yp (by
    simp only [← Nat.mul_assoc]; exact cy) (le_trans (by omega : 146+12*r.y ≤ 10*24389) (Nat.mul_le_mul_left 10 lo2))
  have lo3 := Nat.mul_le_mul lo2 (ppLower r.y r.j (by omega))
  have upz : r.z ≤ 353640 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 353641 ≤ r.z)) (by omega : 353641 ≤ r.w)) (by omega : 353641 ≤ r.u)) (by omega : 353641 ≤ r.q))) hwt)
  have richz := nextRich _ _ r.k richy r.zp (by
    simp only [← Nat.mul_assoc]; exact cz) (le_trans (by omega : 146+12*r.z ≤ 10*707281) (Nat.mul_le_mul_left 10 lo3))
  have lo4 := Nat.mul_le_mul lo3 (ppLower r.z r.k (by omega))
  have upw : r.w ≤ 10255574 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 10255575 ≤ r.w)) (by omega : 10255575 ≤ r.u)) (by omega : 10255575 ≤ r.q))) hwt)
  have richw := nextRich _ _ r.l richz r.wp (by
    simp only [← Nat.mul_assoc]; exact cw) (le_trans (by omega : 146+12*r.w ≤ 10*20511149) (Nat.mul_le_mul_left 10 lo4))
  have lo5 := Nat.mul_le_mul lo4 (ppLower r.w r.l (by omega))
  have upu : r.u ≤ 297411660 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 29 ≤ r.w)) (by omega : 297411661 ≤ r.u)) (by omega : 297411661 ≤ r.q))) hwt)
  have richu := nextRich _ _ r.t richw r.up (by
    simp only [← Nat.mul_assoc]; exact cu) (le_trans (by omega : 146+12*r.u ≤ 10*594823321) (Nat.mul_le_mul_left 10 lo5))
  have lo6 := Nat.mul_le_mul lo5 (ppLower r.u r.t (by omega))
  have upq : r.q ≤ 8624938154 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 29 ≤ r.w)) (by omega : 29 ≤ r.u)) (by omega : 8624938155 ≤ r.q))) hwt)
  have richq := nextRich _ _ r.g richu r.qp (by
    simp only [← Nat.mul_assoc]; exact cq) (le_trans (by omega : 146+12*r.q ≤ 10*17249876309) (Nat.mul_le_mul_left 10 lo6))
  exact richq

end Row
end Div45

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
def H1 : Prop :=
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
  closes [(3, 2, true), (5, 1, true), (29, 1, false)] 31 7 (10 ^ 21)
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

namespace Div45

set_option maxHeartbeats 2200000 in
theorem wrap461 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨s,s'⟩,xs,hsa,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨f,f'⟩,xs,hf,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨a,c⟩,xs,ha,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  obtain rfl : 3 = s := hsa.2.1
  obtain rfl : 2 = s' := hsa.2.2.2 rfl
  obtain rfl : 5 = f := hf.2.1
  obtain rfl : 1 = f' := hf.2.2.2 rfl
  obtain rfl : 29 = a := ha.2.1
  have hc : 1 ≤ c := ha.2.2.1
  obtain ⟨⟨b,d⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,g⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨h1,_,hbp,_,hd,h2,_,hxp,_,hi,h3,_,hyp,_,hj,h4,_,hzp,_,hk,h5,_,hwp,_,hl,h6,_,hup,_,ht,h7,_,hqp,_,hg,_⟩ := hys
  let r : Row := ⟨29,b,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,
    ha.1,hbp,hxp,hyp,hzp,hwp,hup,hqp,le_rfl,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^1 * (29^c * (b^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,pp,r, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide,pow_one,show (45:ℕ)=9*5 by decide]
    ac_rfl
  rw [fm]
  intro hs hw hf
  have hx : Small r.a r.b := r.choose hw.1 rfl
  exact r.close hs hw hf (r.complete hs hx)

end Div45

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
def H2 : Prop :=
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
  closes [(3, 2, true), (5, 1, true), (37, 1, false), (41, 1, false)] 43 6 (10 ^ 21)
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

namespace Div45

set_option maxHeartbeats 2200000 in
theorem wrap462 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2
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
  obtain rfl : 1 = f' := hf.2.2.2 rfl
  obtain rfl : 37 = a := ha.2.1
  obtain rfl : 41 = b := hb.2.1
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
  let r : Row := ⟨37,41,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,
    ha.1,hb.1,hxp,hyp,hzp,hwp,hup,hqp,by decide,by decide,by omega,by omega,by omega,
    by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^1 * (37^c * (41^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,pp,r, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide,pow_one,show (45:ℕ)=9*5 by decide]
    ac_rfl
  rw [fm]
  intro hs hw hf
  have hx : Small r.a r.b := Or.inr ⟨rfl,rfl⟩
  exact r.close hs hw hf (r.complete hs hx)

end Div45

namespace First29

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

end First29

namespace First29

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

end First29

namespace First29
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
lemma seedNext : Fills (insert (3*29) (insert (1*29) (↑digits : Set ℕ))) 226 := by
  have h := seed.addOne (d := 1*29) (by decide) (by decide)
  intro t ht hu
  by_cases h0 : t ≤ 139
  · exact (h t ht h0).enlarge (Set.subset_insert _ _)
  by_cases h1 : 155 ≤ t
  · obtain ⟨S,hs,he⟩ := h (t-3*29) (by omega) (by omega)
    have hn : 3*29 ∉ S := fun e => (by decide : 3*29 ∉ (insert (1*29) (↑digits : Set ℕ))) (hs _ e)
    refine ⟨insert (3*29) S,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|e
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hs _ e)
    rw [Finset.sum_insert hn, he]
    omega
  have hl : 140 ≤ t := by omega
  have hu' : t ≤ 154 := by omega
  interval_cases t
  · exact ⟨{3, 5, 45, 87}, by decide, by decide⟩
  · exact ⟨{9, 45, 87}, by decide, by decide⟩
  · exact ⟨{1, 9, 45, 87}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 45, 75}, by decide, by decide⟩
  · exact ⟨{3, 9, 45, 87}, by decide, by decide⟩
  · exact ⟨{25, 45, 75}, by decide, by decide⟩
  · exact ⟨{1, 25, 45, 75}, by decide, by decide⟩
  · exact ⟨{15, 45, 87}, by decide, by decide⟩
  · exact ⟨{1, 15, 45, 87}, by decide, by decide⟩
  · exact ⟨{45, 75, 29}, by decide, by decide⟩
  · exact ⟨{1, 45, 75, 29}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 45, 87}, by decide, by decide⟩
  · exact ⟨{3, 45, 75, 29}, by decide, by decide⟩
  · exact ⟨{1, 3, 45, 75, 29}, by decide, by decide⟩
  · exact ⟨{5, 45, 75, 29}, by decide, by decide⟩

lemma seedBase {m : ℕ} (da : 29 ∣ m) :
    Fills (pool m 29) (110+178*29) := by
  have h2 := seedNext
  have h3 := h2.addOne (d := 5*29) (by decide) (by decide)
  have h4 := h3.addOne (d := 9*29) (by decide) (by decide)
  have h5 := h4.addOne (d := 15*29) (by decide) (by decide)
  have h6 := h5.addOne (d := 25*29) (by decide) (by decide)
  have h7 := h6.addOne (d := 45*29) (by decide) (by decide)
  have h8 := h7.addOne (d := 75*29) (by decide) (by decide)
  refine h8.enlarge ?_ (by decide)
  intro d hd
  simp only [Set.mem_insert_iff] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hd
  · exact ⟨29,da,le_rfl,75,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,45,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,25,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,15,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,9,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,5,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,3,by decide,rfl⟩
  · exact ⟨29,da,le_rfl,1,by decide,rfl⟩
  · exact seedToPool (by decide : 1 ≤ 29) hd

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

end First29

namespace First29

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

end First29

namespace First29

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

theorem no_weird (b m j : ℕ) (hl : 29 ≤ b) (hstart : Fills (pool m b) (110+178*b)) (hm : 0 < m) (hc : Nat.Coprime 225 m)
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

end First29

namespace First29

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

end First29

namespace First29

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
  h0 : 29 ≤ a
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
  have helper (p : ℕ) (hp : p.Prime) (hl : 29 ≤ p) (e : ℕ) : Nat.Coprime 225 (pp p e) := by
    have cp : Nat.Coprime p 15 := Nat.coprime_of_lt_prime (by decide) (by omega) hp
    exact (Nat.coprime_mul_iff_left.mpr ⟨cp.symm,cp.symm⟩ : Nat.Coprime (15*15) p).pow_right _
  simp only [m, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (helper _ r.ap r.h0 _) (helper _ r.bp (le_trans r.h0 (le_of_lt r.h1)) _)) (helper _ r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (helper _ r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (helper _ r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (helper _ r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (helper _ r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (helper _ r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))

lemma cop_base (p : ℕ) (hp : p.Prime) (hl : 29 ≤ p) : Nat.Coprime (base r.v) p := by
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

lemma wgt_lb : 29^r.count ≤ r.wgt := by
  unfold count wgt
  simp only [pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left r.h0 _) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt r.h1)) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))


lemma lower : 31 ≤ r.b ∧ 37 ≤ r.x ∧ 41 ≤ r.y ∧ 43 ≤ r.z ∧
    47 ≤ r.w ∧ 53 ≤ r.u ∧ 59 ≤ r.q := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have lb : 31 ≤ r.b := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 30 30, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.bp
  have lx : 37 ≤ r.x := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 32 36, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.xp
  have ly : 41 ≤ r.y := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 38 40, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.yp
  have lz : 43 ≤ r.z := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 42 42, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.zp
  have lw : 47 ≤ r.w := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 44 46, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.wp
  have lu : 53 ≤ r.u := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 48 52, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.up
  have lq : 59 ≤ r.q := by
    by_contra! h
    have test : ∀ p ∈ Finset.Icc 54 58, ¬ p.Prime := by decide
    exact test _ (Finset.mem_Icc.mpr (by omega)) r.qp
  exact ⟨lb,lx,ly,lz,lw,lu,lq⟩

lemma small (hb : r.n < 10^21) : 5^r.v*r.wgt < 516000 := by
  obtain ⟨lb,lx,ly,lz,lw,lu,lq⟩ := r.lower
  have h0 := r.h0
  by_contra! h
  apply hb.not_ge
  rw [form]
  have lo : 29*31*37*41*43*47*53*59 ≤ r.P :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 lb) lx) ly) lz) lw) lu) lq)
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 225 lo) h)

lemma size (hb : r.n < 10^21) : r.count ≤ 3 := by
  by_contra! h
  apply (r.small hb).not_ge
  have ww := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 29) h) r.wgt_lb
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.one_le_pow r.v 5 (by decide)) ww)

end Row
end First29

namespace First29

namespace Row
variable (r : Row)

lemma start_dense (ha : r.a=29) (hb : r.b ≤ 89) : Dense 29 (r.a*r.b) := by
  intro i hi hj
  have := r.h1
  by_cases h : i ≤ 80*29
  · refine ⟨29,?_,le_rfl,hi,h⟩
    rw [ha]
    exact dvd_mul_right _ _
  exact ⟨r.b, dvd_mul_left _ _, by omega, by omega, hj.trans (Nat.mul_le_mul_right _ (by omega))⟩

set_option maxHeartbeats 1800000 in
lemma tail_dense (hb : r.n < 10^21) (la : r.a = 29) (lb : r.b ≤ 89) :
    Dense 29 r.m := by
  have h0 := r.h0
  have h1 := r.h1
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have hp : 1 ≤ 5^r.v*r.wgt := Nat.mul_pos (by positivity) (lt_of_lt_of_le (by positivity) r.wgt_lb)
  have upx : r.x ≤ 841 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 29 ≤ r.a) (by omega : 29 ≤ r.b)) (by omega : 841 ≤ r.x)) (by omega : 841 ≤ r.y)) (by omega : 841 ≤ r.z)) (by omega : 841 ≤ r.w)) (by omega : 841 ≤ r.u)) (by omega : 841 ≤ r.q))) hp)
  have upy : r.y ≤ 24389 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 29 ≤ r.a) (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 24389 ≤ r.y)) (by omega : 24389 ≤ r.z)) (by omega : 24389 ≤ r.w)) (by omega : 24389 ≤ r.u)) (by omega : 24389 ≤ r.q))) hp)
  have upz : r.z ≤ 707281 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 29 ≤ r.a) (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 707281 ≤ r.z)) (by omega : 707281 ≤ r.w)) (by omega : 707281 ≤ r.u)) (by omega : 707281 ≤ r.q))) hp)
  have upw : r.w ≤ 20511149 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 29 ≤ r.a) (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 20511149 ≤ r.w)) (by omega : 20511149 ≤ r.u)) (by omega : 20511149 ≤ r.q))) hp)
  have upq : r.q ≤ 594823321 := by
    by_contra! hx
    apply hb.not_ge
    rw [form]
    exact le_trans (by decide)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 225
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 29 ≤ r.a) (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 29 ≤ r.w)) (by omega : 29 ≤ r.u)) (by omega : 594823321 ≤ r.q))) hp)
  have lim : 29 ≤ 80 := by decide
  have hb0 : 29 ≤ r.a*r.b := h0.trans (Nat.le_mul_of_pos_right _ r.bp.pos)
  have pre2 := Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)
  have pre3 := Nat.mul_le_mul pre2 (by omega : 29 ≤ r.x)
  have pre4 := Nat.mul_le_mul pre3 (by omega : 29 ≤ r.y)
  have pre5 := Nat.mul_le_mul pre4 (by omega : 29 ≤ r.z)
  have pre6 := Nat.mul_le_mul pre5 (by omega : 29 ≤ r.w)
  have hb1 := hb0.trans (Nat.le_mul_of_pos_right _ r.xp.pos)
  have hb2 := hb1.trans (Nat.le_mul_of_pos_right _ r.yp.pos)
  have hb3 := hb2.trans (Nat.le_mul_of_pos_right _ r.zp.pos)
  have dx := dense_mul lim _ _ hb0 r.xp.pos (upx.trans pre2) (r.start_dense la lb)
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
end First29

namespace First29

lemma singleton (p : ℕ) (hp : p.Prime) : ds (pp p 0) = p+1 := by
  unfold pp ds
  rw [show p^(0+1) = p by simp, Nat.sum_divisors_eq_sum_properDivisors_add_self,
     Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm]

lemma square (p : ℕ) (hp : p.Prime) : ds (pp p 1) = p*p+p+1 := by
  unfold pp ds
  rw [Nat.sum_divisors_prime_pow hp,show 1+1+1=3 by decide]
  simp [Finset.sum_range_succ]; ring

lemma weight_pow (p i : ℕ) (hp : p.Prime) (hl : 29 ≤ p) : 2^(1-i) ∣ ds (pp p i) := by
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
end First29

namespace First29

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

theorem bounds (ab : r.n.Abundant) : r.b ≤ 89 := by
  by_contra! h
  have h2 := r.h2
  have h3 := r.h3
  have h4 := r.h4
  have h5 := r.h5
  have h6 := r.h6
  have h7 := r.h7
  have lb := next_lb r.bp 90 97 h (by decide)
  have lx := next_lb r.xp 98 101 (by omega) (by decide)
  have ly := next_lb r.yp 102 103 (by omega) (by decide)
  have lz := next_lb r.zp 104 107 (by omega) (by decide)
  have lw := next_lb r.wp 108 109 (by omega) (by decide)
  have lu := next_lb r.up 110 113 (by omega) (by decide)
  have lq := next_lb r.qp 114 127 (by omega) (by decide)
  exact r.bound_sum ab (base_ratio r.v) 29 97 101 103 107 109 113 127
    r.h0 lb lx ly lz lw lu lq (by decide) (by decide)

end Row
end First29

namespace First29

def g (p i : ℕ) := if i=1 then p+1 else if i=2 then p*p+p+1 else p^3+p^2+p+1

def Zones (b A B : ℕ) := (b=31 ∧ A=282984416 ∧ B=146649375) ∨
  (b=31 ∧ A=7076784416 ∧ B=3666234375) ∨
  (b=37 ∧ A=13338494 ∧ B=7001325) ∨
  (b=37 ∧ A=11218132874 ∧ B=5888114325) ∨
  (b=37 ∧ A=336043994 ∧ B=175033125) ∨
  (b=37 ∧ A=8403681494 ∧ B=4375828125) ∨
  (b=37 ∧ A=210094618994 ∧ B=109395703125) ∨
  (b=41 ∧ A=604795399 ∧ B=318087225) ∨
  (b=41 ∧ A=15236942149 ∧ B=7952180625) ∨
  (b=43 ∧ A=15444572 ∧ B=8136675) ∨
  (b=43 ∧ A=12989417012 ∧ B=6842943675) ∨
  (b=43 ∧ A=389103572 ∧ B=203416875) ∨
  (b=43 ∧ A=9730578572 ∧ B=5085421875) ∨
  (b=47 ∧ A=792236341 ∧ B=417998025) ∨
  (b=47 ∧ A=19959244591 ∧ B=10449950625) ∨
  (b=53 ∧ A=1004950219 ∧ B=531533025) ∨
  (b=53 ∧ A=25318261969 ∧ B=13288325625) ∨
  (b=59 ∧ A=1242937033 ∧ B=658692225) ∨
  (b=59 ∧ A=31313994283 ∧ B=16467305625) ∨
  (b=61 ∧ A=21762806 ∧ B=11542725) ∨
  (b=61 ∧ A=18303269426 ∧ B=9707431725) ∨
  (b=61 ∧ A=548282306 ∧ B=288568125) ∨
  (b=61 ∧ A=13711269806 ∧ B=7214203125) ∨
  (b=71 ∧ A=1794729469 ∧ B=953883225) ∨
  (b=73 ∧ A=25974962 ∧ B=13813425) ∨
  (b=73 ∧ A=654401462 ∧ B=345335625) ∨
  (b=83 ∧ A=2447613649 ∧ B=1303571025) ∨
  (b=89 ∧ A=2811965143 ∧ B=1498851225)

namespace Pairs

/-- Euclidean recurrence for a possible witness K to the divisibility C ∣ 1+DK.
The check below verifies the witness explicitly. -/
def hint : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | f+1,d,c => if d=0 then 0 else ((d-hint f (c%d) d)*c-1)/d

abbrev Pass (D C : ℕ) :=
  ∀ e ∈ [1,11], Nat.gcd C D ∣ e →
  let K := hint 96 D C
  let T := K*e%C
  C ∣ 1+K*D ∧ 10^21 ≤ D*C ∧ (10^21 ≤ D*T ∨ 3 ∣ T ∨ 11 ∣ T)

def primes1 : List ℕ := [37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397]

def primes2 : List ℕ := [41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499]

def primes3 : List ℕ := [37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139]


def ps (i : ℕ) := if i=1 then primes1 else if i=2 then primes2 else primes3

abbrev Check (b A B i j : ℕ) :=
  ∀ p ∈ ps i, b < p → B*p^i*37^5 < 10^21 →
    ∀ q ∈ ps j, b < q → q < 400 → (i=j → p<q) → p ≠ q →
      B*p^i*q^j*(if j=1 then q else 37)^4 < 10^21 →
      Pass (B*p^i*q^j) (8*(A*g p i*g q j))

abbrev Four (b A B : ℕ) := Check b A B 1 1 ∧ Check b A B 2 1 ∧
    Check b A B 3 1 ∧ Check b A B 2 2

end Pairs
end First29

namespace First29
namespace Pairs
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4400 in
theorem eligible1 : ∀ p ∈ List.range 400, 37 ≤ p → ¬3 ∣ g p 1 → Nat.gcd p 200560490130 = 1 → p ∈ primes1 := by
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4400 in
theorem eligible2 : ∀ p ∈ List.range 1500, 37 ≤ p → ¬3 ∣ g p 2 → Nat.gcd p 200560490130 = 1 → p ∈ primes2 := by
  decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4400 in
theorem eligible3 : ∀ p ∈ List.range 150, 37 ≤ p → ¬3 ∣ g p 3 → Nat.gcd p 200560490130 = 1 → p ∈ primes3 := by
  decide +kernel

end Pairs
end First29

namespace First29

def geom (p e : ℕ) := ∑ i ∈ Finset.range (e+1), p^i
def coeff (b v c d : ℕ) := 13*geom 5 (v+2)*geom 29 (c+1)*geom b (d+1)
def w0 (b v c d : ℕ) := 5^v*29^c*b^d
def fixed (b v c d : ℕ) := 225*29*b*w0 b v c d

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4400 in
set_option maxHeartbeats 35000000 in
lemma enumerate :
    ∀ b ∈ [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89], ∀ v ∈ Finset.range 9, ∀ c ∈ Finset.range 4, ∀ d ∈ Finset.range 4,
    w0 b v c d < 516000 →
    225*29*b*(b+1)*(b+2)*(b+3)*(b+4)*(b+5)*(b+6)*w0 b v c d < 10^21 →
    let A := coeff b v c d
    3 ∣ A ∨ 5 ∣ A ∨ 29 ∣ A ∨ b ∣ A ∨
      (29 ≤ w0 b v c d ∧ Zones b A (fixed b v c d)) := by
  unfold Zones
  decide +kernel

namespace Row

variable (r : Row)

def front := base r.v*pp r.a r.c*pp r.b r.d
def sumfront := ds (base r.v)*ds (pp r.a r.c)*ds (pp r.b r.d)
def tailwt := r.x^r.i*r.y^r.j*r.z^r.k*r.w^r.l*r.u^r.t*r.q^r.g
def cnt := r.i+r.j+r.k+r.l+r.t+r.g

lemma simple (ha : r.a=29) : r.front = fixed r.b r.v r.c r.d := by
  unfold front base pp fixed w0
  rw [ha,pow_add,pow_succ,pow_succ]
  ring

lemma sumsimple (ha : r.a=29) : r.sumfront = coeff r.b r.v r.c r.d := by
  have h : ds (base r.v) = ds 9*ds (5^(r.v+2)) :=
    ((by decide : Nat.Coprime 9 5).pow_right _).sum_divisors_mul
  unfold sumfront
  rw [ha,h, show ds 9=13 by decide]
  unfold coeff geom ds pp
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 29),Nat.sum_divisors_prime_pow r.bp]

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

set_option maxRecDepth 4400 in
set_option maxHeartbeats 1600000 in
lemma zone (ha : r.a=29) (hb : 31 ≤ r.b ∧ r.b ≤ 89) (hs : r.n < 10^21)
    (E : ℕ) (hE : E=2 ∨ E=22) (he : r.sig = 2*r.n+E) :
    Zones r.b r.sumfront r.front ∧ r.cnt ≤ 2 := by
  have h3 : 3 ∣ r.n := by rw [expand];exact dvd_mul_of_dvd_left (by decide) _
  have h5 : 5 ∣ r.n := by rw [expand];exact dvd_mul_of_dvd_left (by decide) _
  have hp : 29*r.b ∣ r.n := by
    rw [form]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact ⟨r.x*r.y*r.z*r.w*r.u*r.q,by unfold P;rw [ha];ac_rfl⟩
  have d1 : 29 ∣ r.n := dvd_trans (dvd_mul_right _ _) hp
  have d2 : r.b ∣ r.n := dvd_trans (dvd_mul_left _ _) hp
  have lim : w0 r.b r.v r.c r.d*r.tailwt < 516000 := by
    have h := r.small hs
    rw [show w0 r.b r.v r.c r.d*r.tailwt = 5^r.v*r.wgt by unfold w0 wgt tailwt;rw [ha];ac_rfl]
    exact h
  have ht : 37^r.cnt ≤ r.tailwt := by
    unfold cnt tailwt
    simp only [pow_add]
    obtain ⟨_,hx,hy,hz,hw,hu,hq⟩ := r.lower
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left (by omega : 37 ≤ r.y) _))
      (Nat.pow_le_pow_left (by omega : 37 ≤ r.z) _)) (Nat.pow_le_pow_left (by omega : 37 ≤ r.w) _))
      (Nat.pow_le_pow_left (by omega : 37 ≤ r.u) _)) (Nat.pow_le_pow_left (by omega : 37 ≤ r.q) _)
  have lw := lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (lt_of_lt_of_le (by positivity : 0 < 37^r.cnt) ht)) lim
  have cnt := r.size hs
  unfold count at cnt
  have hv : r.v < 9 := by
    by_contra! h
    apply lw.not_ge
    unfold w0
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 5) h) (Nat.one_le_pow r.c 29 (by decide)))
      (Nat.one_le_pow r.d r.b r.bp.pos))
  have hx0 := r.h2
  have hy0 := r.h3
  have hz0 := r.h4
  have hw0 := r.h5
  have hu0 := r.h6
  have hq0 := r.h7
  have ms : 225*29*r.b*(r.b+1)*(r.b+2)*(r.b+3)*(r.b+4)*(r.b+5)*(r.b+6)*w0 r.b r.v r.c r.d < 10^21 := by
    apply lt_of_le_of_lt _ hs
    rw [r.form, show 5^r.v*r.wgt = w0 r.b r.v r.c r.d*r.tailwt by
      unfold wgt tailwt w0
      rw [ha]
      ac_rfl]
    refine Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by positivity : 0 < 37^r.cnt) ht))
    unfold P
    rw [ha]
    simp only [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have plist : ∀ p ∈ Finset.Icc 31 89, Nat.Prime p → p ∈ [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] := by decide
  have cases := enumerate r.b (plist _ (Finset.mem_Icc.mpr hb) r.bp) r.v (Finset.mem_range.mpr hv)
    r.c (Finset.mem_range.mpr (by omega)) r.d (Finset.mem_range.mpr (by omega)) lw ms
  dsimp only at cases
  rw [← r.sumsimple ha,← r.simple ha] at cases
  have hd := r.sig_dvd
  rw [he] at hd
  rcases cases with h|h|h|h|⟨low,hz⟩
  · have := h.trans hd;omega
  · have := h.trans hd;omega
  · have := h.trans hd;omega
  · have ht := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d2 2)).mpr (h.trans hd)
    have := Nat.le_of_dvd (by omega : 0 < E) ht
    omega
  refine ⟨hz,?_⟩
  · by_contra! h
    exact lim.not_ge (le_trans (by decide) (Nat.mul_le_mul low
      ((Nat.pow_le_pow_right (by decide : 0 < 37) h).trans ht)))
  
end Row
end First29

namespace First29

lemma zone_data {b A B : ℕ} (h : Zones b A B) : 7000000 ≤ B ∧ 3 ∣ B ∧ 0 < A := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

lemma prodnot {p y z w u : ℕ} (pr : p.Prime) (py : y.Prime) (pz : z.Prime)
    (pw : w.Prime) (pu : u.Prime) (hy : p < y) (hz : p < z) (hw : p < w) (hu : p < u) :
    ¬ p ∣ y*z*w*u := by
  have eh {v : ℕ} (hp : v.Prime) (h : p < v) : ¬p ∣ v :=
    fun e => h.ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp e)
  simp only [pr.dvd_mul,eh py hy,eh pz hz,eh pw hw,eh pu hu,or_self,not_false_eq_true]

namespace Pairs

lemma wheel {p : ℕ} (hp : p.Prime) (hl : 37 ≤ p) : Nat.gcd p 200560490130 = 1 := by
  have co (d : ℕ) (hd : d ≠ 0) (hlt : d < p) : p.Coprime d :=
    Nat.coprime_of_lt_prime hd hlt hp
  have h : p.Coprime (2*3*5*7*11*13*17*19*23*29*31) := by
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | apply co _ (by decide) (by omega)
  exact h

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



theorem eliminate (D C T U e : ℕ) (cert : Pass D C)
    (hs : C*U=D*T+e) (he : e ∈ [1,11]) (hb : D*T < 10^21)
    (n3 : ¬3 ∣ T) (n11 : ¬11 ∣ T) : False := by
  have hg : Nat.gcd C D ∣ e := by
    have u : Nat.gcd C D ∣ C*U := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have t : Nat.gcd C D ∣ D*T := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rw [hs] at u
    exact (Nat.dvd_add_iff_right t).mpr u
  let K := hint 96 D C
  obtain ⟨⟨H,hH⟩,high,test⟩ := cert e he hg
  have ht : T < C := by
    by_contra! h
    exact hb.not_ge (high.trans (Nat.mul_le_mul_left _ h))
  have hT := residue D C K H T U e hH hs
  rw [Nat.mod_eq_of_lt ht] at hT
  change 10^21 ≤ D*(K*e%C) ∨ 3 ∣ K*e%C ∨ 11 ∣ K*e%C at test
  rw [← hT] at test
  exact test.elim hb.not_ge (fun h => h.elim n3 n11)

def Shape (i j : ℕ) := (i=1 ∧ j=1) ∨ (i=2 ∧ j=1) ∨ (i=3 ∧ j=1) ∨ (i=2 ∧ j=2)

set_option maxHeartbeats 1900000 in
theorem useCheck (b A B p q i j : ℕ) (tab : Four b A B) (hl : 7000000 ≤ B)
    (shape : Shape i j) (hp : p.Prime) (hq : q.Prime)
    (lp : 37 ≤ p) (lq : 37 ≤ q) (bp : b < p) (bq : b < q)
    (ord : i=j → p<q) (distinct : p≠q)
    (h3p : ¬3 ∣ g p i) (h3q : ¬3 ∣ g q j)
    (hi : B*p^i*q^j*(if j=1 then q else 37)^4 < 10^21) :
    Pass (B*p^i*q^j) (8*(A*g p i*g q j)) := by
  have ij : 1 ≤ i ∧ 1 ≤ j := by unfold Shape at shape;omega
  have np : 37 ≤ p^i := lp.trans (Nat.le_self_pow (by omega) p)
  have nq : 37 ≤ q^j := lq.trans (Nat.le_self_pow (by omega) q)
  have fq : 37 ≤ (if j=1 then q else 37) := by split <;> omega
  have hi' : B*p^i*37^5 < 10^21 := by
    apply lt_of_le_of_lt _ hi
    rw [show 37^5=37*37^4 by decide,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ nq) (Nat.pow_le_pow_left fq _)
  have uq : q < 400 := by
    by_contra! hq'
    apply hi.not_ge
    by_cases hj : j = 1
    · rw [hj,pow_one,if_pos rfl]
      exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl np) hq')
        (Nat.pow_le_pow_left hq' _))
    · have hii : i=2 ∧ j=2 := by unfold Shape at shape;omega
      rw [hii.1,hii.2,if_neg (by decide : (2:ℕ) ≠ 1)]
      exact le_trans (by decide) (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul hl (Nat.pow_le_pow_left lp _)) (Nat.pow_le_pow_left hq' _)) (le_refl _))
  have ep : p ∈ ps i := by
    rcases (show i=1 ∨ i=2 ∨ i=3 by unfold Shape at shape;omega) with hi0|hi0|hi0
    · have := ord (by unfold Shape at shape;omega)
      rw [hi0] at h3p ⊢
      exact eligible1 p (List.mem_range.mpr (by omega)) lp h3p (wheel hp lp)
    · rw [hi0] at hi' h3p ⊢
      have ub : p < 1500 := by
        by_contra! h
        exact hi'.not_ge (le_trans (by decide) (Nat.mul_le_mul
          (Nat.mul_le_mul hl (Nat.pow_le_pow_left h _)) (le_refl _)))
      exact eligible2 p (List.mem_range.mpr ub) lp h3p (wheel hp lp)
    · rw [hi0] at hi' h3p ⊢
      have ub : p < 150 := by
        by_contra! h
        exact hi'.not_ge (le_trans (by decide) (Nat.mul_le_mul
          (Nat.mul_le_mul hl (Nat.pow_le_pow_left h _)) (le_refl _)))
      exact eligible3 p (List.mem_range.mpr ub) lp h3p (wheel hp lp)
  have eq : q ∈ ps j := by
    rcases (show j=1 ∨ j=2 by unfold Shape at shape;omega) with hj|hj
    · rw [hj] at h3q ⊢
      exact eligible1 q (List.mem_range.mpr uq) lq h3q (wheel hq lq)
    · rw [hj] at h3q ⊢
      exact eligible2 q (List.mem_range.mpr (by omega)) lq h3q (wheel hq lq)
  have ht : Check b A B i j := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tab.1
    · exact tab.2.1
    · exact tab.2.2.1
    · exact tab.2.2.2
  exact ht p ep bp hi' q eq bq uq ord distinct hi

end Pairs
end First29

namespace First29

lemma writeG (p i : ℕ) (hp : p.Prime) (il : 1 ≤ i) (ih : i ≤ 3) :
    ds (p^i) = g p i := by
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · exact singleton p hp
  · exact square p hp
  · unfold ds
    rw [Nat.sum_divisors_prime_pow hp]
    simp [Finset.sum_range_succ,g];ring

set_option maxHeartbeats 2800000 in
theorem equation (b A B p q i j y z w u E : ℕ) (hzones : Zones b A B)
    (htab : Pairs.Four b A B)
    (shape : Pairs.Shape i j) (hp : p.Prime) (hq : q.Prime)
    (hy : y.Prime) (hz : z.Prime) (hw : w.Prime) (hu : u.Prime)
    (lp : 37 ≤ p) (lq : 37 ≤ q) (bp : b < p) (bq : b < q)
    (ord : i=j → p<q) (distinct : p≠q)
    (ly : 37 ≤ y) (yz : y < z) (zw : z < w) (wu : w < u) (small : j=1 → q < y)
    (hE : E=2 ∨ E=22) (hn : B*p^i*q^j*(y*z*w*u) < 10^21)
    (he : A*ds (p^i)*ds (q^j)*((y+1)*(z+1)*(w+1)*(u+1)) = 2*(B*p^i*q^j*(y*z*w*u))+E) : False := by
  obtain ⟨hb,h3,_⟩ := zone_data hzones
  have hij : 1 ≤ i ∧ 1 ≤ j ∧ i ≤ 3 ∧ j ≤ 2 := by unfold Pairs.Shape at shape;omega
  rw [writeG p i hp hij.1 hij.2.2.1,writeG q j hq hij.2.1 (by omega)] at he
  have hn3 : 3 ∣ B*p^i*q^j*(y*z*w*u) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _) _
  have ng : ¬3 ∣ A*g p i*g q j*((y+1)*(z+1)*(w+1)*(u+1)) := by rw [he]; omega
  have h3p : ¬3 ∣ g p i := fun h => ng (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have h3q : ¬3 ∣ g q j := fun h => ng (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have bound : (if j=1 then q else 37)^4 ≤ y*z*w*u := by
    have le : (if j=1 then q else 37) ≤ y := by split <;> omega
    refine (Nat.pow_le_pow_left le 4).trans ?_
    rw [show y^4=y*y*y*y by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl y) yz.le) (by omega)) (by omega)
  have cert := Pairs.useCheck b A B p q i j htab hb shape hp hq lp lq bp bq ord distinct
    h3p h3q (lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) hn)
  have ev {x : ℕ} (pr : x.Prime) (h : 37 ≤ x) : 2 ∣ x+1 := by
    have := pr.eq_two_or_odd
    omega
  have dv : 16 ∣ (y+1)*(z+1)*(w+1)*(u+1) := by
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (ev hy ly) (ev hz (by omega)))
      (ev hw (by omega))) (ev hu (by omega))
  obtain ⟨U,hU⟩ := dv
  obtain ⟨e,he',rfl⟩ : ∃ e ∈ [1,11], E = 2*e := by
    rcases hE with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
  refine Pairs.eliminate _ _ _ U e cert ?_ he' hn ?_ ?_
  · rw [hU] at he
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_add 2 (B*p^i*q^j*(y*z*w*u)) e, ← he, show 16=2*8 by decide]
    ac_rfl
  · exact prodnot (by decide) hy hz hw hu (by omega) (by omega) (by omega) (by omega)
  · exact prodnot (by decide) hy hz hw hu (by omega) (by omega) (by omega) (by omega)

end First29

namespace First29
namespace Row
variable (r : Row)

set_option maxHeartbeats 1200000 in
private lemma noxy (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ek : r.k=0) (el : r.l=0) (et : r.t=0) (eg : r.g=0) (pa : r.i≠0) (pb : r.j≠0) : False := by
  have eqn : r.n = r.front*pp r.x r.i*pp r.y r.j*(r.z*r.w*r.u*r.q) := by
    unfold n front
    simp only [ek, el, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*ds (pp r.y r.j)*((r.z+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ek, el, et, eg, singleton _ r.zp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.x r.y (r.i+1) (r.j+1) r.z r.w r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.xp r.yp r.zp r.wp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noxz (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (el : r.l=0) (et : r.t=0) (eg : r.g=0) (pa : r.i≠0) (pb : r.k≠0) : False := by
  have eqn : r.n = r.front*pp r.x r.i*pp r.z r.k*(r.y*r.w*r.u*r.q) := by
    unfold n front
    simp only [ej, el, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*ds (pp r.z r.k)*((r.y+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ej, el, et, eg, singleton _ r.yp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.x r.z (r.i+1) (r.k+1) r.y r.w r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.xp r.zp r.yp r.wp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noxw (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (et : r.t=0) (eg : r.g=0) (pa : r.i≠0) (pb : r.l≠0) : False := by
  have eqn : r.n = r.front*pp r.x r.i*pp r.w r.l*(r.y*r.z*r.u*r.q) := by
    unfold n front
    simp only [ej, ek, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*ds (pp r.w r.l)*((r.y+1)*(r.z+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ej, ek, et, eg, singleton _ r.yp, singleton _ r.zp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.x r.w (r.i+1) (r.l+1) r.y r.z r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.xp r.wp r.yp r.zp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noxu (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (el : r.l=0) (eg : r.g=0) (pa : r.i≠0) (pb : r.t≠0) : False := by
  have eqn : r.n = r.front*pp r.x r.i*pp r.u r.t*(r.y*r.z*r.w*r.q) := by
    unfold n front
    simp only [ej, ek, el, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*ds (pp r.u r.t)*((r.y+1)*(r.z+1)*(r.w+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ej, ek, el, eg, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.x r.u (r.i+1) (r.t+1) r.y r.z r.w r.q E hz tab
    (by unfold Pairs.Shape;omega) r.xp r.up r.yp r.zp r.wp r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noxq (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (el : r.l=0) (et : r.t=0) (pa : r.i≠0) (pb : r.g≠0) : False := by
  have eqn : r.n = r.front*pp r.x r.i*pp r.q r.g*(r.y*r.z*r.w*r.u) := by
    unfold n front
    simp only [ej, ek, el, et, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*ds (pp r.q r.g)*((r.y+1)*(r.z+1)*(r.w+1)*(r.u+1)) := by
    unfold sig sumfront
    rw [ej, ek, el, et, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.up]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.x r.q (r.i+1) (r.g+1) r.y r.z r.w r.u E hz tab
    (by unfold Pairs.Shape;omega) r.xp r.qp r.yp r.zp r.wp r.up (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noyz (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (el : r.l=0) (et : r.t=0) (eg : r.g=0) (pa : r.j≠0) (pb : r.k≠0) : False := by
  have eqn : r.n = r.front*pp r.y r.j*pp r.z r.k*(r.x*r.w*r.u*r.q) := by
    unfold n front
    simp only [ei, el, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.y r.j)*ds (pp r.z r.k)*((r.x+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ei, el, et, eg, singleton _ r.xp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.y r.z (r.j+1) (r.k+1) r.x r.w r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.yp r.zp r.xp r.wp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noyw (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ek : r.k=0) (et : r.t=0) (eg : r.g=0) (pa : r.j≠0) (pb : r.l≠0) : False := by
  have eqn : r.n = r.front*pp r.y r.j*pp r.w r.l*(r.x*r.z*r.u*r.q) := by
    unfold n front
    simp only [ei, ek, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.y r.j)*ds (pp r.w r.l)*((r.x+1)*(r.z+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ei, ek, et, eg, singleton _ r.xp, singleton _ r.zp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.y r.w (r.j+1) (r.l+1) r.x r.z r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.yp r.wp r.xp r.zp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noyu (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ek : r.k=0) (el : r.l=0) (eg : r.g=0) (pa : r.j≠0) (pb : r.t≠0) : False := by
  have eqn : r.n = r.front*pp r.y r.j*pp r.u r.t*(r.x*r.z*r.w*r.q) := by
    unfold n front
    simp only [ei, ek, el, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.y r.j)*ds (pp r.u r.t)*((r.x+1)*(r.z+1)*(r.w+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ei, ek, el, eg, singleton _ r.xp, singleton _ r.zp, singleton _ r.wp, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.y r.u (r.j+1) (r.t+1) r.x r.z r.w r.q E hz tab
    (by unfold Pairs.Shape;omega) r.yp r.up r.xp r.zp r.wp r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noyq (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ek : r.k=0) (el : r.l=0) (et : r.t=0) (pa : r.j≠0) (pb : r.g≠0) : False := by
  have eqn : r.n = r.front*pp r.y r.j*pp r.q r.g*(r.x*r.z*r.w*r.u) := by
    unfold n front
    simp only [ei, ek, el, et, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.y r.j)*ds (pp r.q r.g)*((r.x+1)*(r.z+1)*(r.w+1)*(r.u+1)) := by
    unfold sig sumfront
    rw [ei, ek, el, et, singleton _ r.xp, singleton _ r.zp, singleton _ r.wp, singleton _ r.up]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.y r.q (r.j+1) (r.g+1) r.x r.z r.w r.u E hz tab
    (by unfold Pairs.Shape;omega) r.yp r.qp r.xp r.zp r.wp r.up (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nozw (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ej : r.j=0) (et : r.t=0) (eg : r.g=0) (pa : r.k≠0) (pb : r.l≠0) : False := by
  have eqn : r.n = r.front*pp r.z r.k*pp r.w r.l*(r.x*r.y*r.u*r.q) := by
    unfold n front
    simp only [ei, ej, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.z r.k)*ds (pp r.w r.l)*((r.x+1)*(r.y+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ei, ej, et, eg, singleton _ r.xp, singleton _ r.yp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.z r.w (r.k+1) (r.l+1) r.x r.y r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.zp r.wp r.xp r.yp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nozu (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ej : r.j=0) (el : r.l=0) (eg : r.g=0) (pa : r.k≠0) (pb : r.t≠0) : False := by
  have eqn : r.n = r.front*pp r.z r.k*pp r.u r.t*(r.x*r.y*r.w*r.q) := by
    unfold n front
    simp only [ei, ej, el, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.z r.k)*ds (pp r.u r.t)*((r.x+1)*(r.y+1)*(r.w+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ei, ej, el, eg, singleton _ r.xp, singleton _ r.yp, singleton _ r.wp, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.z r.u (r.k+1) (r.t+1) r.x r.y r.w r.q E hz tab
    (by unfold Pairs.Shape;omega) r.zp r.up r.xp r.yp r.wp r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nozq (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ej : r.j=0) (el : r.l=0) (et : r.t=0) (pa : r.k≠0) (pb : r.g≠0) : False := by
  have eqn : r.n = r.front*pp r.z r.k*pp r.q r.g*(r.x*r.y*r.w*r.u) := by
    unfold n front
    simp only [ei, ej, el, et, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.z r.k)*ds (pp r.q r.g)*((r.x+1)*(r.y+1)*(r.w+1)*(r.u+1)) := by
    unfold sig sumfront
    rw [ei, ej, el, et, singleton _ r.xp, singleton _ r.yp, singleton _ r.wp, singleton _ r.up]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.z r.q (r.k+1) (r.g+1) r.x r.y r.w r.u E hz tab
    (by unfold Pairs.Shape;omega) r.zp r.qp r.xp r.yp r.wp r.up (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nowu (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ej : r.j=0) (ek : r.k=0) (eg : r.g=0) (pa : r.l≠0) (pb : r.t≠0) : False := by
  have eqn : r.n = r.front*pp r.w r.l*pp r.u r.t*(r.x*r.y*r.z*r.q) := by
    unfold n front
    simp only [ei, ej, ek, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.w r.l)*ds (pp r.u r.t)*((r.x+1)*(r.y+1)*(r.z+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ei, ej, ek, eg, singleton _ r.xp, singleton _ r.yp, singleton _ r.zp, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.w r.u (r.l+1) (r.t+1) r.x r.y r.z r.q E hz tab
    (by unfold Pairs.Shape;omega) r.wp r.up r.xp r.yp r.zp r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nowq (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ej : r.j=0) (ek : r.k=0) (et : r.t=0) (pa : r.l≠0) (pb : r.g≠0) : False := by
  have eqn : r.n = r.front*pp r.w r.l*pp r.q r.g*(r.x*r.y*r.z*r.u) := by
    unfold n front
    simp only [ei, ej, ek, et, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.w r.l)*ds (pp r.q r.g)*((r.x+1)*(r.y+1)*(r.z+1)*(r.u+1)) := by
    unfold sig sumfront
    rw [ei, ej, ek, et, singleton _ r.xp, singleton _ r.yp, singleton _ r.zp, singleton _ r.up]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.w r.q (r.l+1) (r.g+1) r.x r.y r.z r.u E hz tab
    (by unfold Pairs.Shape;omega) r.wp r.qp r.xp r.yp r.zp r.up (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nouq (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ei : r.i=0) (ej : r.j=0) (ek : r.k=0) (el : r.l=0) (pa : r.t≠0) (pb : r.g≠0) : False := by
  have eqn : r.n = r.front*pp r.u r.t*pp r.q r.g*(r.x*r.y*r.z*r.w) := by
    unfold n front
    simp only [ei, ej, ek, el, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.u r.t)*ds (pp r.q r.g)*((r.x+1)*(r.y+1)*(r.z+1)*(r.w+1)) := by
    unfold sig sumfront
    rw [ei, ej, ek, el, singleton _ r.xp, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.u r.q (r.t+1) (r.g+1) r.x r.y r.z r.w E hz tab
    (by unfold Pairs.Shape;omega) r.up r.qp r.xp r.yp r.zp r.wp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noyx (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ek : r.k=0) (el : r.l=0) (et : r.t=0) (eg : r.g=0) (pa : r.j≠0) (ei : r.i=0) : False := by
  have eqn : r.n = r.front*pp r.y r.j*pp r.x r.i*(r.z*r.w*r.u*r.q) := by
    unfold n front
    simp only [ek, el, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.y r.j)*ds (pp r.x r.i)*((r.z+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ek, el, et, eg, singleton _ r.zp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.y r.x (r.j+1) (r.i+1) r.z r.w r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.yp r.xp r.zp r.wp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nozx (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (el : r.l=0) (et : r.t=0) (eg : r.g=0) (pa : r.k≠0) (ei : r.i=0) : False := by
  have eqn : r.n = r.front*pp r.z r.k*pp r.x r.i*(r.y*r.w*r.u*r.q) := by
    unfold n front
    simp only [ej, el, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.z r.k)*ds (pp r.x r.i)*((r.y+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ej, el, et, eg, singleton _ r.yp, singleton _ r.wp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.z r.x (r.k+1) (r.i+1) r.y r.w r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.zp r.xp r.yp r.wp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma nowx (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (et : r.t=0) (eg : r.g=0) (pa : r.l≠0) (ei : r.i=0) : False := by
  have eqn : r.n = r.front*pp r.w r.l*pp r.x r.i*(r.y*r.z*r.u*r.q) := by
    unfold n front
    simp only [ej, ek, et, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.w r.l)*ds (pp r.x r.i)*((r.y+1)*(r.z+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ej, ek, et, eg, singleton _ r.yp, singleton _ r.zp, singleton _ r.up, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.w r.x (r.l+1) (r.i+1) r.y r.z r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.wp r.xp r.yp r.zp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noux (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (el : r.l=0) (eg : r.g=0) (pa : r.t≠0) (ei : r.i=0) : False := by
  have eqn : r.n = r.front*pp r.u r.t*pp r.x r.i*(r.y*r.z*r.w*r.q) := by
    unfold n front
    simp only [ej, ek, el, eg, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.u r.t)*ds (pp r.x r.i)*((r.y+1)*(r.z+1)*(r.w+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ej, ek, el, eg, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.u r.x (r.t+1) (r.i+1) r.y r.z r.w r.q E hz tab
    (by unfold Pairs.Shape;omega) r.up r.xp r.yp r.zp r.wp r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noqx (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (el : r.l=0) (et : r.t=0) (pa : r.g≠0) (ei : r.i=0) : False := by
  have eqn : r.n = r.front*pp r.q r.g*pp r.x r.i*(r.y*r.z*r.w*r.u) := by
    unfold n front
    simp only [ej, ek, el, et, pp, show 0+1=1 by decide, pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.q r.g)*ds (pp r.x r.i)*((r.y+1)*(r.z+1)*(r.w+1)*(r.u+1)) := by
    unfold sig sumfront
    rw [ej, ek, el, et, singleton _ r.yp, singleton _ r.zp, singleton _ r.wp, singleton _ r.up]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.q r.x (r.g+1) (r.i+1) r.y r.z r.w r.u E hz tab
    (by unfold Pairs.Shape;omega) r.qp r.xp r.yp r.zp r.wp r.up (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 1200000 in
private lemma noxy0 (E : ℕ) (hE : E=2 ∨ E=22) (hs : r.n < 10^21) (he : r.sig=2*r.n+E)
    (hz : Zones r.b r.sumfront r.front) (tab : Pairs.Four r.b r.sumfront r.front)
    (lim : r.cnt ≤ 2) (ej : r.j=0) (ek : r.k=0) (el : r.l=0) (et : r.t=0) (eg : r.g=0) : False := by
  have eqn : r.n = r.front*pp r.x r.i*pp r.y r.j*(r.z*r.w*r.u*r.q) := by
    unfold n front
    simp only [ek,el,et,eg,pp,show 0+1=1 by decide,pow_one]
    ac_rfl
  have eqs : r.sig = r.sumfront*ds (pp r.x r.i)*ds (pp r.y r.j)*((r.z+1)*(r.w+1)*(r.u+1)*(r.q+1)) := by
    unfold sig sumfront
    rw [ek,el,et,eg,singleton _ r.zp,singleton _ r.wp,singleton _ r.up,singleton _ r.qp]
    ac_rfl
  rw [eqn] at hs he
  rw [eqs] at he
  have h2 := r.h2;have h3 := r.h3;have h4 := r.h4;have h5 := r.h5;have h6 := r.h6;have h7 := r.h7
  have hx := (r.lower).2.1
  unfold cnt at lim
  exact equation r.b r.sumfront r.front r.x r.y (r.i+1) (r.j+1) r.z r.w r.u r.q E hz tab
    (by unfold Pairs.Shape;omega) r.xp r.yp r.zp r.wp r.up r.qp (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro;omega) hE hs he

set_option maxHeartbeats 2800000 in
lemma no_gap (ha : r.a=29) (hb : 31 ≤ r.b ∧ r.b ≤ 89) (hs : r.n < 10^21) (E : ℕ)
    (hE : E=2 ∨ E=22) (table : Zones r.b r.sumfront r.front → Pairs.Four r.b r.sumfront r.front) :
    r.sig ≠ 2*r.n+E := by
  intro he
  obtain ⟨hz,lim⟩ := r.zone ha hb hs E hE he
  have tab := table hz
  have hh := lim
  unfold cnt at hh
  by_cases hi : r.i=0
  · by_cases hj : r.j=0
    · by_cases hk : r.k=0
      · by_cases hl : r.l=0
        · by_cases ht : r.t=0
          · by_cases hg : r.g=0
            · exact r.noxy0 E hE hs he hz tab lim hj hk hl ht hg
            · exact r.noqx E hE hs he hz tab lim hj hk hl ht hg hi
          · by_cases hg : r.g=0
            · exact r.noux E hE hs he hz tab lim hj hk hl hg ht hi
            · exact r.nouq E hE hs he hz tab lim hi hj hk hl ht hg
        · by_cases ht : r.t=0
          · by_cases hg : r.g=0
            · exact r.nowx E hE hs he hz tab lim hj hk ht hg hl hi
            · exact r.nowq E hE hs he hz tab lim hi hj hk ht hl hg
          · exact r.nowu E hE hs he hz tab lim hi hj hk (by omega) hl ht
      · by_cases hl : r.l=0
        · by_cases ht : r.t=0
          · by_cases hg : r.g=0
            · exact r.nozx E hE hs he hz tab lim hj hl ht hg hk hi
            · exact r.nozq E hE hs he hz tab lim hi hj hl ht hk hg
          · exact r.nozu E hE hs he hz tab lim hi hj hl (by omega) hk ht
        · exact r.nozw E hE hs he hz tab lim hi hj (by omega) (by omega) hk hl
    · by_cases hk : r.k=0
      · by_cases hl : r.l=0
        · by_cases ht : r.t=0
          · by_cases hg : r.g=0
            · exact r.noyx E hE hs he hz tab lim hk hl ht hg hj hi
            · exact r.noyq E hE hs he hz tab lim hi hk hl ht hj hg
          · exact r.noyu E hE hs he hz tab lim hi hk hl (by omega) hj ht
        · exact r.noyw E hE hs he hz tab lim hi hk (by omega) (by omega) hj hl
      · exact r.noyz E hE hs he hz tab lim hi (by omega) (by omega) (by omega) hj hk
  · by_cases hj : r.j=0
    · by_cases hk : r.k=0
      · by_cases hl : r.l=0
        · by_cases ht : r.t=0
          · by_cases hg : r.g=0
            · exact r.noxy0 E hE hs he hz tab lim hj hk hl ht hg
            · exact r.noxq E hE hs he hz tab lim hj hk hl ht hi hg
          · exact r.noxu E hE hs he hz tab lim hj hk hl (by omega) hi ht
        · exact r.noxw E hE hs he hz tab lim hj hk (by omega) (by omega) hi hl
      · exact r.noxz E hE hs he hz tab lim hj (by omega) (by omega) (by omega) hi hk
    · exact r.noxy E hE hs he hz tab lim (by omega) (by omega) (by omega) (by omega) hi hj

theorem close (ha : r.a=29) (hs : r.n < 10^21) (hw : r.n.Weird)
    (hd : ∀ d ∈ r.n.properDivisors, d.Deficient)
    (table : Zones r.b r.sumfront r.front → Pairs.Four r.b r.sumfront r.front) : False := by
  have hb := And.intro r.lower.1 (r.bounds hw.1)
  have hsig : GoodSigma r.n := by
    change 4 ∣ ds r.n ∧ ds r.n ≠ 2*r.n+2 ∧ ds r.n ≠ 2*r.n+22
    rw [ds_eq]
    exact ⟨r.four (r.size hs),r.no_gap ha hb hs 2 (Or.inl rfl) table,r.no_gap ha hb hs 22 (Or.inr rfl) table⟩
  have da : 29 ∣ r.m := by
    rw [unfold_m]
    exact dvd_mul_of_dvd_left ⟨r.b*r.x*r.y*r.z*r.w*r.u*r.q, by unfold P;rw [ha];ac_rfl⟩ _
  have seed := seedBase da
  rw [expand] at hw hsig hd
  exact no_weird 29 r.m r.v le_rfl seed r.mpos r.cop225 da
    (r.tail_dense hs ha hb.2) hsig hw hd

end Row
end First29

namespace First29
namespace Pairs
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair0 : Four 31 282984416 146649375 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair1 : Four 31 7076784416 3666234375 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair2 : Four 37 13338494 7001325 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair3 : Four 37 11218132874 5888114325 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair4 : Four 37 336043994 175033125 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair5 : Four 37 8403681494 4375828125 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair6 : Four 37 210094618994 109395703125 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair7 : Four 41 604795399 318087225 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair8 : Four 41 15236942149 7952180625 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair9 : Four 43 15444572 8136675 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair10 : Four 43 12989417012 6842943675 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair11 : Four 43 389103572 203416875 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair12 : Four 43 9730578572 5085421875 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair13 : Four 47 792236341 417998025 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair14 : Four 47 19959244591 10449950625 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair15 : Four 53 1004950219 531533025 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair16 : Four 53 25318261969 13288325625 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair17 : Four 59 1242937033 658692225 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair18 : Four 59 31313994283 16467305625 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair19 : Four 61 21762806 11542725 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair20 : Four 61 18303269426 9707431725 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair21 : Four 61 548282306 288568125 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair22 : Four 61 13711269806 7214203125 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair23 : Four 71 1794729469 953883225 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair24 : Four 73 25974962 13813425 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair25 : Four 73 654401462 345335625 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair26 : Four 83 2447613649 1303571025 := by
  unfold Four Check Pass
  decide +kernel
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 28000000 in
theorem pair27 : Four 89 2811965143 1498851225 := by
  unfold Four Check Pass
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem pairs {b A B : ℕ} (hz : Zones b A B) : Four b A B := by
  rcases hz with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact pair0
  · exact pair1
  · exact pair2
  · exact pair3
  · exact pair4
  · exact pair5
  · exact pair6
  · exact pair7
  · exact pair8
  · exact pair9
  · exact pair10
  · exact pair11
  · exact pair12
  · exact pair13
  · exact pair14
  · exact pair15
  · exact pair16
  · exact pair17
  · exact pair18
  · exact pair19
  · exact pair20
  · exact pair21
  · exact pair22
  · exact pair23
  · exact pair24
  · exact pair25
  · exact pair26
  · exact pair27

end Pairs
end First29

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
def H3 : Prop :=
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
  closes [(3, 2, true), (5, 2, false), (29, 1, false)] 31 7 (10 ^ 21)
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

namespace First29

set_option maxHeartbeats 2200000 in
theorem wrap : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3
  dsimp only
  intro xs ys hs _
  obtain ⟨hxs,hys,hlen⟩ := hs
  obtain ⟨⟨s,s'⟩,xs,hsa,h₁,rfl⟩ := List.forall₂_cons_left_iff.mp hxs
  obtain ⟨⟨f,f'⟩,xs,hf,h₂,rfl⟩ := List.forall₂_cons_left_iff.mp h₁
  obtain ⟨⟨a,c⟩,xs,ha,h₃,rfl⟩ := List.forall₂_cons_left_iff.mp h₂
  obtain rfl := List.forall₂_nil_left_iff.mp h₃
  obtain rfl : 3 = s := hsa.2.1
  obtain rfl : 2 = s' := hsa.2.2.2 rfl
  obtain rfl : 5 = f := hf.2.1
  have fx : 2 ≤ f' := hf.2.2.1
  obtain rfl : 29 = a := ha.2.1
  have hc : 1 ≤ c := ha.2.2.1
  obtain ⟨⟨b,d⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨x,i⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨⟨y,j⟩,ys,rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; simp [h] at hlen)
  have hlen4 : ys.length = 4 := by simpa using hlen
  obtain ⟨⟨z,k⟩,⟨w,l⟩,⟨u,t⟩,⟨q,g⟩,rfl⟩ := List.length_eq_four.mp hlen4
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨h1,_,hbp,_,hd,h2,_,hxp,_,hi,h3,_,hyp,_,hj,h4,_,hzp,_,hk,h5,_,hwp,_,hl,h6,_,hup,_,ht,h7,_,hqp,_,hg,_⟩ := hys
  let r : Row := ⟨29,b,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,f'-2,
    ha.1,hbp,hxp,hyp,hzp,hwp,hup,hqp,le_rfl,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^f' * (29^c * (b^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,base,pp,r, Nat.sub_add_cancel fx, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide]
    ac_rfl
  rw [fm]
  intro hs hw hdef
  exact r.close rfl hs hw hdef Pairs.pairs

end First29

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := ⟨Div45.wrap461,Div45.wrap462,First29.wrap⟩
