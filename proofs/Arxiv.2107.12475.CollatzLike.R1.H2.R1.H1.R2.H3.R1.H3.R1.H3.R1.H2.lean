import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1

-- Attribution retained from the earlier proof on main.
-- Credit: @bigdegenenergy

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1
-- Credit: @Polymath45

/-!
# A digit 2 along translated families of exponents

The centered families at offsets 2 and 8 are motivated by the reductions
of @bigdegenenergy in the Stérin–Woods conjecture (arXiv:2107.12475).
We also cover offset 0, start at v=6, and allow every w in 1..65536
and all positive translates by 3^42. This is the digit-two part of the
infinite-family certificate, with no dependence on a finite bound on n.
-/
namespace PowerLifts

def M : Nat := 3^42

def scan : Nat → Nat → Bool
  | 0, _ => false
  | i+1, x => x%3 == 2 || scan i (x/3)

def hit (i u : Nat) : Bool :=
  scan i u && scan i (4*u) && scan i (256*u)

def nextU (p u : Nat) : Nat :=
  (u + p*u*u + p*(p/3)*u*u*u) % M

def certify : Nat → Nat → Nat → Bool
  | 0, _, u => hit 42 u
  | h+1, p, u =>
    hit (42-(h+1)) u ||
      (hit 42 u && certify h (3*p) (nextU p u))

def combine (x y : Nat) : Nat :=
  (x+y+2187*x*y)%M

def seed : Nat → Nat
  | 0 => 0
  | r+1 => combine (seed r) ((4^(3^6)/2187)%M)

def prog : Nat → Nat → Nat → Bool
  | 0, x, _ => certify 35 2187 x
  | i+1, x, y =>
    let z := combine y y
    prog i x z && prog i (combine x y) z

def row (r : Nat) : Bool :=
  prog 10 (seed r) (seed 64)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_1 : row 1 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_2 : row 2 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_3 : row 3 = true := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_4 : row 4 = true := by decide +kernel
end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_5 : row 5 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_6 : row 6 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_7 : row 7 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_8 : row 8 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_9 : row 9 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_10 : row 10 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_11 : row 11 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_12 : row 12 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_13 : row 13 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_14 : row 14 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_15 : row 15 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_16 : row 16 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_17 : row 17 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_18 : row 18 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_19 : row 19 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_20 : row 20 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_21 : row 21 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_22 : row 22 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_23 : row 23 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_24 : row 24 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_25 : row 25 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_26 : row 26 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_27 : row 27 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_28 : row 28 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_29 : row 29 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_30 : row 30 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_31 : row 31 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_32 : row 32 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_33 : row 33 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_34 : row 34 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_35 : row 35 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_36 : row 36 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_37 : row 37 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_38 : row 38 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_39 : row 39 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_40 : row 40 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_41 : row 41 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_42 : row 42 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_43 : row 43 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_44 : row 44 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_45 : row 45 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_46 : row 46 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_47 : row 47 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_48 : row 48 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_49 : row 49 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_50 : row 50 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_51 : row 51 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_52 : row 52 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_53 : row 53 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_54 : row 54 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_55 : row 55 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_56 : row 56 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_57 : row 57 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_58 : row 58 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_59 : row 59 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_60 : row 60 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_61 : row 61 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_62 : row 62 = true := by decide +kernel

end PowerLifts


namespace PowerLifts

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_63 : row 63 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem row_64 : row 64 = true := by decide +kernel

end PowerLifts

namespace PowerLifts

/- The normalized units use the *full* multiplier w. Increasing v by one
cubes 1 + 3^(v+1)u and gives exactly the polynomial below. -/
private def unitStep (p u : ℕ) : ℕ :=
  u + p*u*u + p*(p/3)*u*u*u

private theorem cube (v u : ℕ) :
    (1 + 3^(v+1)*u)^3 = 1 + 3^(v+1+1)*unitStep (3^(v+1)) u := by
  unfold unitStep
  rw [pow_succ (3:ℕ) (v+1), pow_succ (3:ℕ) v, Nat.mul_div_cancel _ (by decide)]
  ring

private theorem raise (v w u : ℕ)
    (eq : 4^(3^v*w) = 1+3^(v+1)*u) :
    4^(3^(v+1)*w) = 1+3^(v+1+1)*unitStep (3^(v+1)) u := by
  rw [show 3^(v+1)*w = 3^v*w*3 by rw [pow_succ];ring, pow_mul, eq, cube]

private theorem stable (v w u z : ℕ) (eq : 4^(3^v*w) = 1+3^(v+1)*u)
    (hz : v ≤ z) :
    ∃ t, 4^(3^z*w) = 1 + 3^(z+1)*t ∧ t ≡ u [MOD 3^(v+1)] := by
  induction z with
  | zero =>
    obtain rfl : v = 0 := by omega
    exact ⟨u,eq,Nat.ModEq.refl _⟩
  | succ z ih =>
    by_cases h : z+1=v
    · rw [h]
      exact ⟨u,eq,Nat.ModEq.refl _⟩
    obtain ⟨t,e,a⟩ := ih (by omega)
    refine ⟨_,raise z w t e,?_⟩
    have p : 3^(z+1) ≡ 0 [MOD 3^(v+1)] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 3 (by omega))
    have b := (p.mul_right t).mul_right t
    have c := (((p.mul_right (3^(z+1)/3)).mul_right t).mul_right t).mul_right t
    simpa only [unitStep, zero_mul, add_zero] using (a.add b).add c

private def Rep (v w x : ℕ) : Prop :=
  ∃ u, 4^(3^v*w) = 1+3^(v+1)*u ∧ u ≡ x [MOD M]

private theorem nextRep {v w x : ℕ} (a : Rep v w x) :
    Rep (v+1) w (nextU (3^(v+1)) x) := by
  obtain ⟨u,e,b⟩ := a
  refine ⟨_,raise _ _ _ e,?_⟩
  have c := (b.mul_left (3^(v+1))).mul b
  have d := ((b.mul_left (3^(v+1)*(3^(v+1)/3))).mul b).mul b
  exact ((b.add c).add d).trans (Nat.mod_modEq _ _).symm

private theorem combineRep {r s x y : ℕ} (a : Rep 6 r x) (b : Rep 6 s y) :
    Rep 6 (r+s) (combine x y) := by
  obtain ⟨u,e,f⟩ := a
  obtain ⟨t,h,g⟩ := b
  refine ⟨u+t+2187*u*t,?_,?_⟩
  · rw [mul_add,pow_add,e,h]
    ring
  · exact ((f.add g).add ((f.mul_left 2187).mul g)).trans (Nat.mod_modEq _ _).symm

private theorem seedRep (r : ℕ) : Rep 6 r (seed r) := by
  induction r with
  | zero => exact ⟨0,by decide,Nat.ModEq.refl _⟩
  | succ r ih =>
    apply combineRep ih
    exact ⟨4^(3^6)/2187, by decide +kernel, by decide +kernel⟩

private def GoodAt (v w : ℕ) : Prop :=
  ∀ m : ℕ, (m=1 ∨ m=4 ∨ m=256) → 2 ∈ Nat.digits 3 (m * 4^(3^v*w))


private theorem digit {n j : ℕ} (h : n / 3^j % 3 = 2) :
    2 ∈ Nat.digits 3 n := by
  have hn : n ≠ 0 := by intro e; simp [e] at h
  induction j generalizing n with
  | zero =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    rw [pow_zero,Nat.div_one] at h
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    exact List.mem_cons.mpr (Or.inr (ih h (by intro e; simp [e] at h)))

private theorem scan_sound (x t i : ℕ) (c : scan t (x/3^i) = true) :
    ∃ j < i+t, x / 3^j % 3 = 2 := by
  induction t generalizing i with
  | zero => simp [scan] at c
  | succ t ih =>
    rw [scan,Bool.or_eq_true] at c
    rcases c with c | c
    · exact ⟨i,by omega,beq_iff_eq.mp c⟩
    rw [Nat.div_div_eq_div_mul,← pow_succ] at c
    obtain ⟨j,h,e⟩ := ih (i+1) c
    exact ⟨j,by omega,e⟩

private theorem hit_sound (v w u x i : ℕ) (b : 6 ≤ v)
    (e : 4^(3^v*w) = 1+3^(v+1)*u) (c : u ≡ x [MOD 3^i])
    (h : hit i x = true) : GoodAt v w := by
  intro m hm
  have small : m < 3^(v+1) :=
    lt_of_lt_of_le (show m < 3^7 by norm_num; omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have cast : scan i (m*x) = true := by
    simp only [hit,Bool.and_eq_true] at h
    rcases hm with rfl|rfl|rfl
    · rw [one_mul]; exact h.1.1
    · exact h.1.2
    · exact h.2
  obtain ⟨j,hj,d⟩ := scan_sound (m*x) i 0 (by simpa using cast)
  have dmod : (m*u) % (3^j*3) = (m*x) % (3^j*3) :=
    (c.mul_left m).of_dvd (by rw [← pow_succ];exact Nat.pow_dvd_pow 3 (by omega))
  have q : m*4^(3^v*w)/3^(v+1) = m*u := by
    rw [e,mul_add,mul_one,mul_left_comm m,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt small,zero_add]
  apply digit (j:=v+1+j)
  rw [pow_add,← Nat.div_div_eq_div_mul,q,← Nat.mod_mul_right_div_self,dmod,
    Nat.mod_mul_right_div_self,d]

private theorem hit_forever {v w x z i : ℕ} (a : Rep v w x)
    (b : 6 ≤ v) (hz : v ≤ z) (hi : i ≤ v+1) (lim : i ≤ 42)
    (h : hit i x = true) : GoodAt z w := by
  obtain ⟨u,e,c⟩ := a
  obtain ⟨t,f,d⟩ := stable v w u z e hz
  exact hit_sound z w t x i (b.trans hz) f
    ((d.of_dvd (Nat.pow_dvd_pow 3 hi)).trans (c.of_dvd (Nat.pow_dvd_pow 3 lim))) h

private theorem certified (h v w x z : ℕ)
    (b : 6 ≤ v) (hz : v ≤ z) (len : 41 ≤ v+h)
    (a : Rep v w x) (c : certify h (3^(v+1)) x = true) : GoodAt z w := by
  induction h generalizing v x with
  | zero => exact hit_forever a b hz (by omega) le_rfl c
  | succ h ih =>
    rw [certify,Bool.or_eq_true,Bool.and_eq_true] at c
    rcases c with stop|⟨stop,c⟩
    · exact hit_forever a b hz (by omega) (by omega) stop
    by_cases endp : v=z
    · subst z
      obtain ⟨u,e,d⟩ := a
      exact hit_sound _ _ _ _ 42 b e d stop
    rw [← pow_succ'] at c
    exact ih (v+1) _ (by omega) (by omega) (by omega) (nextRep a) c

private theorem prog_sound (j r s x y k z : ℕ)
    (b : 6 ≤ z) (a : Rep 6 r x) (d : Rep 6 s y) (hk : k < 2^j)
    (c : prog j x y = true) : GoodAt z (r+s*k) := by
  induction j generalizing r s x y k with
  | zero =>
    rw [pow_zero] at hk
    rw [show k=0 by omega,mul_zero,add_zero]
    exact certified 35 6 _ _ _ le_rfl b le_rfl a c
  | succ j ih =>
    rw [prog,Bool.and_eq_true] at c
    have half : k/2 < 2^j := by rw [pow_succ] at hk;omega
    by_cases h : k%2=0
    · have e : r+s*k = r+(s+s)*(k/2) := by
        rw [show s+s= s*2 by omega,mul_assoc,show 2*(k/2)=k by omega]
      rw [e]
      exact ih r (s+s) _ _ _ a (combineRep d d) half c.1
    have e : r+s*k = r+s+(s+s)*(k/2) := by
      rw [show s+s=s*2 by omega,mul_assoc,add_assoc]
      rw [show s+s*(2*(k/2))=s*(1+2*(k/2)) by ring,show 1+2*(k/2)=k by omega]
    rw [e]
    exact ih _ _ _ _ _ (combineRep a d) (combineRep d d) half c.2

private theorem translate {r x : ℕ} (a : Rep 6 r x) (t : ℕ) :
    Rep 6 (r+3^42*t) x := by
  obtain ⟨u,e,_⟩ := seedRep t
  obtain ⟨d,g,_⟩ := stable 6 t u (6+42) e (by decide)
  have big : Rep 6 (3^42*t) 0 := by
    refine ⟨M*d,?_,Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M d)⟩
    rw [← mul_assoc,← pow_add,g]
    change 1+3^(6+42+1)*d = 1+3^(6+1)*(3^42*d)
    rw [← mul_assoc,← pow_add]
  obtain ⟨s,h,c⟩ := combineRep a big
  refine ⟨s,h,c.trans ?_⟩
  simpa only [combine,add_zero,mul_zero] using Nat.mod_modEq x M

private theorem checked (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ 64) : row r = true := by
  by_cases h32 : r ≤ 32
  · by_cases h16 : r ≤ 16
    · by_cases h8 : r ≤ 8
      · by_cases h4 : r ≤ 4
        · by_cases h2 : r ≤ 2
          · by_cases h1 : r ≤ 1
            · have h : r = 1 := by omega
              exact h.symm ▸ row_1
            have h : r = 2 := by omega
            exact h.symm ▸ row_2
          by_cases h3 : r ≤ 3
          · have h : r = 3 := by omega
            exact h.symm ▸ row_3
          have h : r = 4 := by omega
          exact h.symm ▸ row_4
        by_cases h6 : r ≤ 6
        · by_cases h5 : r ≤ 5
          · have h : r = 5 := by omega
            exact h.symm ▸ row_5
          have h : r = 6 := by omega
          exact h.symm ▸ row_6
        by_cases h7 : r ≤ 7
        · have h : r = 7 := by omega
          exact h.symm ▸ row_7
        have h : r = 8 := by omega
        exact h.symm ▸ row_8
      by_cases h12 : r ≤ 12
      · by_cases h10 : r ≤ 10
        · by_cases h9 : r ≤ 9
          · have h : r = 9 := by omega
            exact h.symm ▸ row_9
          have h : r = 10 := by omega
          exact h.symm ▸ row_10
        by_cases h11 : r ≤ 11
        · have h : r = 11 := by omega
          exact h.symm ▸ row_11
        have h : r = 12 := by omega
        exact h.symm ▸ row_12
      by_cases h14 : r ≤ 14
      · by_cases h13 : r ≤ 13
        · have h : r = 13 := by omega
          exact h.symm ▸ row_13
        have h : r = 14 := by omega
        exact h.symm ▸ row_14
      by_cases h15 : r ≤ 15
      · have h : r = 15 := by omega
        exact h.symm ▸ row_15
      have h : r = 16 := by omega
      exact h.symm ▸ row_16
    by_cases h24 : r ≤ 24
    · by_cases h20 : r ≤ 20
      · by_cases h18 : r ≤ 18
        · by_cases h17 : r ≤ 17
          · have h : r = 17 := by omega
            exact h.symm ▸ row_17
          have h : r = 18 := by omega
          exact h.symm ▸ row_18
        by_cases h19 : r ≤ 19
        · have h : r = 19 := by omega
          exact h.symm ▸ row_19
        have h : r = 20 := by omega
        exact h.symm ▸ row_20
      by_cases h22 : r ≤ 22
      · by_cases h21 : r ≤ 21
        · have h : r = 21 := by omega
          exact h.symm ▸ row_21
        have h : r = 22 := by omega
        exact h.symm ▸ row_22
      by_cases h23 : r ≤ 23
      · have h : r = 23 := by omega
        exact h.symm ▸ row_23
      have h : r = 24 := by omega
      exact h.symm ▸ row_24
    by_cases h28 : r ≤ 28
    · by_cases h26 : r ≤ 26
      · by_cases h25 : r ≤ 25
        · have h : r = 25 := by omega
          exact h.symm ▸ row_25
        have h : r = 26 := by omega
        exact h.symm ▸ row_26
      by_cases h27 : r ≤ 27
      · have h : r = 27 := by omega
        exact h.symm ▸ row_27
      have h : r = 28 := by omega
      exact h.symm ▸ row_28
    by_cases h30 : r ≤ 30
    · by_cases h29 : r ≤ 29
      · have h : r = 29 := by omega
        exact h.symm ▸ row_29
      have h : r = 30 := by omega
      exact h.symm ▸ row_30
    by_cases h31 : r ≤ 31
    · have h : r = 31 := by omega
      exact h.symm ▸ row_31
    have h : r = 32 := by omega
    exact h.symm ▸ row_32
  by_cases h48 : r ≤ 48
  · by_cases h40 : r ≤ 40
    · by_cases h36 : r ≤ 36
      · by_cases h34 : r ≤ 34
        · by_cases h33 : r ≤ 33
          · have h : r = 33 := by omega
            exact h.symm ▸ row_33
          have h : r = 34 := by omega
          exact h.symm ▸ row_34
        by_cases h35 : r ≤ 35
        · have h : r = 35 := by omega
          exact h.symm ▸ row_35
        have h : r = 36 := by omega
        exact h.symm ▸ row_36
      by_cases h38 : r ≤ 38
      · by_cases h37 : r ≤ 37
        · have h : r = 37 := by omega
          exact h.symm ▸ row_37
        have h : r = 38 := by omega
        exact h.symm ▸ row_38
      by_cases h39 : r ≤ 39
      · have h : r = 39 := by omega
        exact h.symm ▸ row_39
      have h : r = 40 := by omega
      exact h.symm ▸ row_40
    by_cases h44 : r ≤ 44
    · by_cases h42 : r ≤ 42
      · by_cases h41 : r ≤ 41
        · have h : r = 41 := by omega
          exact h.symm ▸ row_41
        have h : r = 42 := by omega
        exact h.symm ▸ row_42
      by_cases h43 : r ≤ 43
      · have h : r = 43 := by omega
        exact h.symm ▸ row_43
      have h : r = 44 := by omega
      exact h.symm ▸ row_44
    by_cases h46 : r ≤ 46
    · by_cases h45 : r ≤ 45
      · have h : r = 45 := by omega
        exact h.symm ▸ row_45
      have h : r = 46 := by omega
      exact h.symm ▸ row_46
    by_cases h47 : r ≤ 47
    · have h : r = 47 := by omega
      exact h.symm ▸ row_47
    have h : r = 48 := by omega
    exact h.symm ▸ row_48
  by_cases h56 : r ≤ 56
  · by_cases h52 : r ≤ 52
    · by_cases h50 : r ≤ 50
      · by_cases h49 : r ≤ 49
        · have h : r = 49 := by omega
          exact h.symm ▸ row_49
        have h : r = 50 := by omega
        exact h.symm ▸ row_50
      by_cases h51 : r ≤ 51
      · have h : r = 51 := by omega
        exact h.symm ▸ row_51
      have h : r = 52 := by omega
      exact h.symm ▸ row_52
    by_cases h54 : r ≤ 54
    · by_cases h53 : r ≤ 53
      · have h : r = 53 := by omega
        exact h.symm ▸ row_53
      have h : r = 54 := by omega
      exact h.symm ▸ row_54
    by_cases h55 : r ≤ 55
    · have h : r = 55 := by omega
      exact h.symm ▸ row_55
    have h : r = 56 := by omega
    exact h.symm ▸ row_56
  by_cases h60 : r ≤ 60
  · by_cases h58 : r ≤ 58
    · by_cases h57 : r ≤ 57
      · have h : r = 57 := by omega
        exact h.symm ▸ row_57
      have h : r = 58 := by omega
      exact h.symm ▸ row_58
    by_cases h59 : r ≤ 59
    · have h : r = 59 := by omega
      exact h.symm ▸ row_59
    have h : r = 60 := by omega
    exact h.symm ▸ row_60
  by_cases h62 : r ≤ 62
  · by_cases h61 : r ≤ 61
    · have h : r = 61 := by omega
      exact h.symm ▸ row_61
    have h : r = 62 := by omega
    exact h.symm ▸ row_62
  by_cases h63 : r ≤ 63
  · have h : r = 63 := by omega
    exact h.symm ▸ row_63
  have h : r = 64 := by omega
  exact h.symm ▸ row_64

private theorem good_at (v w t : ℕ) (hv : 6 ≤ v) (hw : 1 ≤ w) (top : w ≤ 65536) :
    GoodAt v (w + 3^42*t) := by
  let r := (w-1)%64 + 1
  let k := (w-1)/64
  have e : (r+3^42*t)+64*k = w+3^42*t := by unfold r k; omega
  have c := checked r (by unfold r; omega) (by unfold r; omega)
  have h := prog_sound 10 _ _ _ _ k v hv (translate (seedRep r) t)
    (seedRep 64) (by unfold k;omega) c
  rwa [e] at h


theorem progressions (s v w t : ℕ) (hs : s=0 ∨ s=2 ∨ s=8) (hv : 6 ≤ v)
    (hw : 1 ≤ w) (top : w ≤ 65536) :
    2 ∈ Nat.digits 3 (2^(s + 2*(3^v*(w+3^42*t)))) := by
  rw [pow_add,pow_mul]
  apply good_at v w t hv hw top (2^s)
  rcases hs with rfl|rfl|rfl <;> decide

end PowerLifts

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H2 := by
  intro v w hv lo hi _
  constructor
  · simpa only [Nat.mul_zero,Nat.add_zero] using
      PowerLifts.progressions 2 v w 0 (by decide) (by omega) (by omega) (by omega)
  · simpa only [Nat.mul_zero,Nat.add_zero] using
      PowerLifts.progressions 8 v w 0 (by decide) (by omega) (by omega) (by omega)
