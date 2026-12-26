import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Credit: @Polymath45
-- Source: https://www.erdosproblems.com/470
/-!
All seven-prime tails after 3 squared and 5 and 23. The excess
is 6 modulo 12. Initial subset sums are checked using a bitset,
then lifted by each remaining prime, with residues chosen from
smaller divisors not involving that prime.
-/

namespace Seed23

def Rep (A : ℕ → Prop) (t : ℕ) := ∃ S : Finset ℕ, (∀ d ∈ S, A d) ∧ ∑ d ∈ S, d = t

def Ok (m d : ℕ) := d ∣ 45*m ∧ d < 45*m

def Rich (m : ℕ) := ∀ t : ℕ, t ≤ 12*m → (146 ≤ t ∨ t%12 = 6) → Rep (Ok m) t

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
  (mask L >>> 146) &&& (2^(12*(a*b)-145)-1) = 2^(12*(a*b)-145)-1 ∧
  (∀ t ∈ Finset.range 146, t%12=6 → (mask L).testBit t = true)

abbrev RTest (p q : ℕ) :=
  let L := block 1 ++ block q
  L.Nodup ∧ (∀ d ∈ L, d ∣ 45*(p*q) ∧ d < 45*(p*q) ∧ ¬ p ∣ d) ∧
  ∀ r ∈ Finset.range p, ∃ k ∈ Finset.range 4, (mask L).testBit (r+p*k) = true

def Small (a b : ℕ) : Prop := a=23 ∧ b ∈ [29,31,37,41,43,47,53,59]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 9000000 in
lemma tested {a b : ℕ} (h : Small a b) : Test a b ∧ RTest a b ∧ RTest b a := by
  rcases h with ⟨rfl,h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma full {a b : ℕ} (h : Small a b) : Rich (a*b) := by
  obtain ⟨hn,hd,hb,hs⟩ := (tested h).1
  intro t ht hu
  apply sound (seeds a b) hn hd
  by_cases he : 146 ≤ t
  · have e := congrArg (fun z : ℕ => z.testBit (t-146)) hb
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
      show 146+(t-146)=t by omega,decide_eq_true (show t-146 < 12*(a*b)-145 by omega)] at e
    simpa using e
  exact hs t (Finset.mem_range.mpr (by omega)) (hu.resolve_left he)
end Seed23

namespace Seed23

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
  ∀ t : ℕ, 12*m < t → ∃ s r, p*s+r=t ∧ (146 ≤ s ∨ s%12=6) ∧
    Rep (fun d => Ok m d ∧ ¬p ∣ d) r

theorem smallDigits {p q : ℕ} (hp : 0 < p) (hl : 149*p ≤ 12*(p*q)) (h : RTest p q) :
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
    (hl : 146+12*p ≤ 12*m) : Digits m p := by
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
  by_cases hl : t ≤ 12*m
  · exact (h _ hl ht).lift (by positivity) (dvd_mul_right _ _)
  obtain ⟨s,r,he,hs,T,hT,hr⟩ := dig t (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd hm ha)) (by omega))
  have hle : s ≤ 12*m := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p*(12*m) = 12*(m*p) by ac_rfl]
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

end Seed23

namespace Seed23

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

end Seed23

namespace Seed23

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
  h0 : 23 ≤ a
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
  have helper (p : ℕ) (hp : p.Prime) (hl : 23 ≤ p) (e : ℕ) : Nat.Coprime 225 (pp p e) := by
    have cp : Nat.Coprime p 15 := Nat.coprime_of_lt_prime (by decide) (by omega) hp
    exact (Nat.coprime_mul_iff_left.mpr ⟨cp.symm,cp.symm⟩ : Nat.Coprime (15*15) p).pow_right _
  simp only [m, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  exact (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (helper _ r.ap r.h0 _) (helper _ r.bp (le_trans r.h0 (le_of_lt r.h1)) _)) (helper _ r.xp (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (helper _ r.yp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (helper _ r.zp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (helper _ r.wp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (helper _ r.up (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (helper _ r.qp (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))

lemma cop_base (p : ℕ) (hp : p.Prime) (hl : 23 ≤ p) : Nat.Coprime 45 p := by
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

lemma wgt_lb : 23^r.count ≤ r.wgt := by
  unfold count wgt
  simp only [pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left r.h0 _) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt r.h1)) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans r.h1 r.h2))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans r.h1 r.h2) r.h3))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6))) _)) (Nat.pow_le_pow_left (le_trans r.h0 (le_of_lt (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans r.h1 r.h2) r.h3) r.h4) r.h5) r.h6) r.h7))) _))



lemma size (h : r.n < 10^21) : r.count ≤ 6 := by
  by_contra! bad
  apply h.not_ge
  rw [r.form]
  have hp : 23^8 ≤ r.P := by
    have h0 := r.h0; have h1 := r.h1; have h2 := r.h2; have h3 := r.h3
    have h4 := r.h4; have h5 := r.h5; have h6 := r.h6; have h7 := r.h7
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 23 ≤ r.b)) (by omega : 23 ≤ r.x))
      (by omega : 23 ≤ r.y)) (by omega : 23 ≤ r.z)) (by omega : 23 ≤ r.w)) (by omega : 23 ≤ r.u)) (by omega : 23 ≤ r.q)
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 hp)
    ((Nat.pow_le_pow_right (by decide : 0 < 23) bad).trans r.wgt_lb))

end Row
end Seed23

namespace Seed23

lemma singleton (p : ℕ) (hp : p.Prime) : ds (pp p 0) = p+1 := by
  unfold pp ds
  rw [show p^(0+1) = p by simp, Nat.sum_divisors_eq_sum_properDivisors_add_self,
     Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,add_comm]

lemma square (p : ℕ) (hp : p.Prime) : ds (pp p 1) = p*p+p+1 := by
  unfold pp ds
  rw [Nat.sum_divisors_prime_pow hp,show 1+1+1=3 by decide]
  simp [Finset.sum_range_succ]; ring

lemma weight_pow (p i : ℕ) (hp : p.Prime) (hl : 23 ≤ p) : 2^(1-i) ∣ ds (pp p i) := by
  cases i with
  | zero =>
    rw [singleton p hp]
    have := hp.eq_two_or_odd
    simp only [Nat.sub_zero,pow_one]
    omega
  | succ i => simp

namespace Row
variable (r : Row)

theorem four (h : r.count ≤ 6) : 4 ∣ r.sig := by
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
end Seed23

namespace Seed23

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


theorem choose (hab : r.n.Abundant) (ha : r.a=23) (hl : 29 ≤ r.b) : Small r.a r.b := by
  have h1 := r.h1; have h2 := r.h2; have h3 := r.h3; have h4 := r.h4
  have h5 := r.h5; have h6 := r.h6; have h7 := r.h7
  have up : r.b ≤ 59 := by
    by_contra! h
    have lb := next_lb r.bp 60 61 (by omega) (by decide)
    have lx := next_lb r.xp 62 67 (by omega) (by decide)
    have ly := next_lb r.yp 68 71 (by omega) (by decide)
    have lz := next_lb r.zp 72 73 (by omega) (by decide)
    have lw := next_lb r.wp 74 79 (by omega) (by decide)
    have lu := next_lb r.up 80 83 (by omega) (by decide)
    have lq := next_lb r.qp 84 89 (by omega) (by decide)
    exact r.bound_sum hab (show Ratio (ds 45) 45 78 45 by unfold Ratio;decide)
      23 61 67 71 73 79 83 89 r.h0 lb lx ly lz lw lu lq (by decide) (by decide)
  have cases : ∀ b ∈ Finset.Icc 29 59, b.Prime → b ∈ [29,31,37,41,43,47,53,59] := by decide
  exact ⟨ha,cases r.b (Finset.mem_Icc.mpr (by omega)) r.bp⟩

end Row
end Seed23

namespace Seed23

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
  have hbound : (∑ d ∈ (45*r.m).divisors, d) < 102*r.m := by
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
end Seed23

namespace Seed23
namespace Row
variable (r : Row)

lemma start (hab : Small r.a r.b) : Rich (pp r.a r.c*pp r.b r.d) := by
  obtain ⟨_,ta,tb⟩ := tested hab
  have h0 := r.h0
  have h1 := r.h1
  have ma := smallDigits r.ap.pos (by
    have hi := Nat.mul_le_mul_right r.a (by omega : 149 ≤ 12*r.b)
    rw [show 12*r.b*r.a=12*(r.a*r.b) by ac_rfl] at hi
    exact hi) ta
  have mb := smallDigits r.bp.pos (by
    have hi := Nat.mul_le_mul_right r.b (by omega : 149 ≤ 12*r.a)
    rw [show 12*r.a*r.b=12*(r.b*r.a) by ac_rfl] at hi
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
    (hl : 146+12*p ≤ 12*m) : Rich (m*pp p k) :=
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
  have hwt : 1 ≤ r.wgt := (Nat.one_le_pow r.count 23 (by decide)).trans r.wgt_lb
  have first := r.start hab
  have hb : 29 ≤ r.b := by
    obtain ⟨_,h⟩ := hab
    simp at h
    omega
  have ha : 23 ≤ pp r.a r.c := by
    unfold pp
    rw [pow_succ']
    exact h0.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos r.ap.pos))
  have lo1 := Nat.mul_le_mul ha (ppLower r.b r.d hb)
  have upx : r.x ≤ 650 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 651 ≤ r.x)) (by omega : 651 ≤ r.y)) (by omega : 651 ≤ r.z)) (by omega : 651 ≤ r.w)) (by omega : 651 ≤ r.u)) (by omega : 651 ≤ r.q))) hwt)
  have richx := nextRich _ _ r.i first r.xp (by
    simp only [← Nat.mul_assoc]; exact cx) (le_trans (by omega : 146+12*r.x ≤ 12*667) (Nat.mul_le_mul_left 12 lo1))
  have lo2 := Nat.mul_le_mul lo1 (ppLower r.x r.i (by omega))
  have upy : r.y ≤ 9671 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 9672 ≤ r.y)) (by omega : 9672 ≤ r.z)) (by omega : 9672 ≤ r.w)) (by omega : 9672 ≤ r.u)) (by omega : 9672 ≤ r.q))) hwt)
  have richy := nextRich _ _ r.j richx r.yp (by
    simp only [← Nat.mul_assoc]; exact cy) (le_trans (by omega : 146+12*r.y ≤ 12*19343) (Nat.mul_le_mul_left 12 lo2))
  have lo3 := Nat.mul_le_mul lo2 (ppLower r.y r.j (by omega))
  have upz : r.z ≤ 280473 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 280474 ≤ r.z)) (by omega : 280474 ≤ r.w)) (by omega : 280474 ≤ r.u)) (by omega : 280474 ≤ r.q))) hwt)
  have richz := nextRich _ _ r.k richy r.zp (by
    simp only [← Nat.mul_assoc]; exact cz) (le_trans (by omega : 146+12*r.z ≤ 12*560947) (Nat.mul_le_mul_left 12 lo3))
  have lo4 := Nat.mul_le_mul lo3 (ppLower r.z r.k (by omega))
  have upw : r.w ≤ 8133731 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 8133732 ≤ r.w)) (by omega : 8133732 ≤ r.u)) (by omega : 8133732 ≤ r.q))) hwt)
  have richw := nextRich _ _ r.l richz r.wp (by
    simp only [← Nat.mul_assoc]; exact cw) (le_trans (by omega : 146+12*r.w ≤ 12*16267463) (Nat.mul_le_mul_left 12 lo4))
  have lo5 := Nat.mul_le_mul lo4 (ppLower r.w r.l (by omega))
  have upu : r.u ≤ 235878213 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 29 ≤ r.w)) (by omega : 235878214 ≤ r.u)) (by omega : 235878214 ≤ r.q))) hwt)
  have richu := nextRich _ _ r.t richw r.up (by
    simp only [← Nat.mul_assoc]; exact cu) (le_trans (by omega : 146+12*r.u ≤ 12*471756427) (Nat.mul_le_mul_left 12 lo5))
  have lo6 := Nat.mul_le_mul lo5 (ppLower r.u r.t (by omega))
  have upq : r.q ≤ 6840468191 := by
    by_contra! hx
    apply hs.not_ge
    rw [r.form]
    exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left 45 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (by omega : 29 ≤ r.b)) (by omega : 29 ≤ r.x)) (by omega : 29 ≤ r.y)) (by omega : 29 ≤ r.z)) (by omega : 29 ≤ r.w)) (by omega : 29 ≤ r.u)) (by omega : 6840468192 ≤ r.q))) hwt)
  have richq := nextRich _ _ r.g richu r.qp (by
    simp only [← Nat.mul_assoc]; exact cq) (le_trans (by omega : 146+12*r.q ≤ 12*13680936383) (Nat.mul_le_mul_left 12 lo6))
  exact richq

end Row
end Seed23


namespace Seed23

set_option maxHeartbeats 2200000 in
theorem wrap : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2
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
  obtain rfl : 23 = a := ha.2.1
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
  let r : Row := ⟨23,b,x,y,z,w,u,q,c-1,d-1,i-1,j-1,k-1,l-1,t-1,g-1,
    ha.1,hbp,hxp,hyp,hzp,hwp,hup,hqp,le_rfl,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega⟩
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have fm : 3^2 * (5^1 * (23^c * (b^d * (x^i * (y^j * (z^k * (w^l * (u^t * q^g)))))))) = r.n := by
    simp only [Row.n,pp,r, Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hk, Nat.sub_add_cancel hl, Nat.sub_add_cancel ht, Nat.sub_add_cancel hg,show (3:ℕ)^2 = 9 by decide,pow_one,show (45:ℕ)=9*5 by decide]
    ac_rfl
  rw [fm]
  intro hs hw hf
  have hx : Small r.a r.b := r.choose hw.1 rfl h1
  exact r.close hs hw hf (r.complete hs hx)

end Seed23

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := Seed23.wrap
