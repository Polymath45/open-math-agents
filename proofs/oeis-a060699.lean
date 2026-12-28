import OMAStatements.S_oeis_a060699

/-!
# Extending the fixed prefix in OEIS A060699
Credit: @Polymath45
Source: https://oeis.org/A060699

1. Use Lucas certificates and rational enclosures to check the first twenty
   floors on a short interval and locate an entire prime cell at index 21.
   Both ends of every enclosure are checked by raising to integer powers.
2. At each later index, keep the central three fifths of a prime cell.
   Its next image has length at least four squared logarithms. Even after
   discarding either half, the shift bound gives room for the next cell.
3. A nested intersection supplies a parameter. By excluding a different
   arbitrary number at each stage, we can avoid any prescribed countable list.

All applications of a bound on prime gaps use the exact ShiftBound hypothesis.
-/

open OMA.S_oeis_a060699
namespace A060699

theorem Xpos {A : ℝ} (h : 0 < A) (n : ℕ) : 0 < X A n :=
  Real.rpow_pos_of_pos h _

theorem Cpos : 0 < C := by norm_num [C]

theorem Cgt : 1 < C := by norm_num [C]

theorem Xsucc {A : ℝ} (h : 0 ≤ A) (n : ℕ) :
    X A (n+1) = (X A n) ^ C := by
  rw [X, X, pow_succ, Real.rpow_mul h]

theorem Xmono {A B : ℝ} (ha : 0 ≤ A) (hb : A ≤ B) (n : ℕ) :
    X A n ≤ X B n := Real.rpow_le_rpow ha hb (pow_nonneg Cpos.le _)

theorem Xcont (n : ℕ) : Continuous fun a => X a n :=
  Real.continuous_rpow_const (pow_nonneg Cpos.le _)

theorem pre_pos {A : ℝ} (h : Prefix A) : 0 < A := by
  exact lt_of_lt_of_le (by norm_num) h.1

end A060699

/- Lucas certificates. The recursion depth bounds the numerator bit length. -/

namespace A060699

def powTest (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | k + 1, n =>
    ((powTest p a k (n / 2)) ^ 2 * a ^ (n % 2)) % p

theorem powTest_eq (p a k n : ℕ) (h : n < 2 ^ k) :
    powTest p a k n = a^n % p := by
  induction k generalizing n with
  | zero =>
    rw [show n = 0 by simpa using h, powTest, pow_zero]
  | succ k ih =>
    rw [pow_succ] at h
    rw [powTest, ih _ (by omega)]
    calc
      _ = ((a ^ (n / 2)) ^ 2 * a ^ (n % 2)) % p := by
        rw [pow_two, pow_two, Nat.mul_mod _ (a^(n%2)), Nat.mul_mod (a ^ (n/2) * _) (a ^ (n%2)),
          Nat.mul_mod (a ^ (n/2) % p), Nat.mod_mod, Nat.mul_mod (a ^ (n/2))]
      _ = a^n % p := by
        rw [← pow_mul, ← pow_add, show n / 2 * 2 + n % 2 = n by omega]

theorem primeCert (p a : ℕ) (l : List ℕ)
    (test : 1 < p ∧ p < 2^80 ∧ l.prod = p-1 ∧ powTest p a 80 (p-1) = 1 ∧
      ∀ q ∈ l, powTest p a 80 ((p-1)/q) ≠ 1)
    (prime : ∀ q ∈ l, Nat.Prime q) : Nat.Prime p := by
  obtain ⟨hp,hi,he,hx,hy⟩ := test
  have hr (n : ℕ) (hn : n < p) : (a : ZMod p)^n = 1 ↔ powTest p a 80 n = 1 := by
    rw [powTest_eq _ _ _ _ (by omega), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality p (a : ZMod p) ((hr _ (by omega)).mpr hx)
  intro q hq hqp
  rw [Ne, hr ((p-1)/q) (Nat.lt_of_le_of_lt (Nat.div_le_self (p-1) q) (by omega))]
  apply hy
  rw [← he] at hqp
  clear he hx hy
  induction l with
  | nil => exact False.elim (hq.not_dvd_one hqp)
  | cons b t ih =>
    rw [List.prod_cons, hq.dvd_mul] at hqp
    rcases hqp with hqb | hqt
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (prime b List.mem_cons_self)).mp hqb))
    · exact List.mem_cons.mpr (.inr (ih (fun n hn => prime n (List.mem_cons_of_mem _ hn)) hqt))
end A060699

namespace A060699
theorem p2 : Nat.Prime 2 := by decide +kernel
theorem p3 : Nat.Prime 3 := by decide +kernel
theorem p5 : Nat.Prime 5 := by decide +kernel
theorem p7 : Nat.Prime 7 := by decide +kernel
theorem p11 : Nat.Prime 11 := by decide +kernel
theorem p19 : Nat.Prime 19 := by decide +kernel
theorem p37 : Nat.Prime 37 := by decide +kernel
theorem p83 : Nat.Prime 83 := by decide +kernel
theorem p223 : Nat.Prime 223 := by
  apply primeCert 223 3 [2, 3, 37] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p37
theorem p41 : Nat.Prime 41 := by decide +kernel
theorem p739 : Nat.Prime 739 := by
  apply primeCert 739 3 [2, 3, 3, 41] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p3
  · exact p41
theorem p53 : Nat.Prime 53 := by decide +kernel
theorem p3181 : Nat.Prime 3181 := by
  apply primeCert 3181 7 [2, 2, 3, 5, 53] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p3
  · exact p5
  · exact p53
theorem p31 : Nat.Prime 31 := by decide +kernel
theorem p61 : Nat.Prime 61 := by decide +kernel
theorem p18911 : Nat.Prime 18911 := by
  apply primeCert 18911 14 [2, 5, 31, 61] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p5
  · exact p31
  · exact p61
theorem p43 : Nat.Prime 43 := by decide +kernel
theorem p947 : Nat.Prime 947 := by
  apply primeCert 947 2 [2, 11, 43] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p11
  · exact p43
theorem p41669 : Nat.Prime 41669 := by
  apply primeCert 41669 2 [2, 2, 11, 947] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p11
  · exact p947
theorem p83339 : Nat.Prime 83339 := by
  apply primeCert 83339 2 [2, 41669] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact p2
  · exact p41669
theorem p166679 : Nat.Prime 166679 := by
  apply primeCert 166679 7 [2, 83339] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact p2
  · exact p83339
theorem p113 : Nat.Prime 113 := by
  apply primeCert 113 3 [2, 2, 2, 2, 7] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p2
  · exact p7
theorem p701 : Nat.Prime 701 := by
  apply primeCert 701 2 [2, 2, 5, 5, 7] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p5
  · exact p5
  · exact p7
theorem p2376391 : Nat.Prime 2376391 := by
  apply primeCert 2376391 3 [2, 3, 5, 113, 701] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p5
  · exact p113
  · exact p701
theorem p67 : Nat.Prime 67 := by decide +kernel
theorem p32491 : Nat.Prime 32491 := by
  apply primeCert 32491 2 [2, 3, 3, 5, 19, 19] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p3
  · exact p5
  · exact p19
  · exact p19
theorem p60953117 : Nat.Prime 60953117 := by
  apply primeCert 60953117 3 [2, 2, 7, 67, 32491] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p7
  · exact p67
  · exact p32491
theorem p127 : Nat.Prime 127 := by
  apply primeCert 127 3 [2, 3, 3, 7] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p3
  · exact p7
theorem p151 : Nat.Prime 151 := by
  apply primeCert 151 6 [2, 3, 5, 5] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p5
  · exact p5
theorem p2719 : Nat.Prime 2719 := by
  apply primeCert 2719 3 [2, 3, 3, 151] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p3
  · exact p151
theorem p4637 : Nat.Prime 4637 := by
  apply primeCert 4637 2 [2, 2, 19, 61] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p19
  · exact p61
theorem p3202432763 : Nat.Prime 3202432763 := by
  apply primeCert 3202432763 2 [2, 127, 2719, 4637] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p127
  · exact p2719
  · exact p4637
theorem p23 : Nat.Prime 23 := by decide +kernel
theorem p139 : Nat.Prime 139 := by
  apply primeCert 139 2 [2, 3, 23] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p23
theorem p269 : Nat.Prime 269 := by
  apply primeCert 269 2 [2, 2, 67] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p67
theorem p1614001 : Nat.Prime 1614001 := by
  apply primeCert 1614001 19 [2, 2, 2, 2, 3, 5, 5, 5, 269] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p5
  · exact p5
  · exact p5
  · exact p269
theorem p403823050201 : Nat.Prime 403823050201 := by
  apply primeCert 403823050201 11 [2, 2, 2, 3, 3, 5, 5, 139, 1614001] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p3
  · exact p5
  · exact p5
  · exact p139
  · exact p1614001
theorem p101 : Nat.Prime 101 := by
  apply primeCert 101 2 [2, 2, 5, 5] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p5
  · exact p5
theorem p229 : Nat.Prime 229 := by
  apply primeCert 229 6 [2, 2, 3, 19] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p3
  · exact p19
theorem p29 : Nat.Prime 29 := by decide +kernel
theorem p1777 : Nat.Prime 1777 := by
  apply primeCert 1777 5 [2, 2, 2, 2, 3, 37] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p37
theorem p10663 : Nat.Prime 10663 := by
  apply primeCert 10663 3 [2, 3, 1777] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p1777
theorem p5566087 : Nat.Prime 5566087 := by
  apply primeCert 5566087 3 [2, 3, 3, 29, 10663] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p3
  · exact p29
  · exact p10663
theorem p33396523 : Nat.Prime 33396523 := by
  apply primeCert 33396523 2 [2, 3, 5566087] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p5566087
theorem p801516553 : Nat.Prime 801516553 := by
  apply primeCert 801516553 10 [2, 2, 2, 3, 33396523] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p33396523
theorem p148306210834697 : Nat.Prime 148306210834697 := by
  apply primeCert 148306210834697 3 [2, 2, 2, 101, 229, 801516553] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p101
  · exact p229
  · exact p801516553
theorem p17 : Nat.Prime 17 := by decide +kernel
theorem p409 : Nat.Prime 409 := by
  apply primeCert 409 21 [2, 2, 2, 3, 17] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p17
theorem p353 : Nat.Prime 353 := by
  apply primeCert 353 3 [2, 2, 2, 2, 2, 11] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p2
  · exact p2
  · exact p11
theorem p4943 : Nat.Prime 4943 := by
  apply primeCert 4943 7 [2, 7, 353] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p7
  · exact p353
theorem p13 : Nat.Prime 13 := by decide +kernel
theorem p47 : Nat.Prime 47 := by decide +kernel
theorem p1223 : Nat.Prime 1223 := by
  apply primeCert 1223 5 [2, 13, 47] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact p2
  · exact p13
  · exact p47
theorem p2591 : Nat.Prime 2591 := by
  apply primeCert 2591 7 [2, 5, 7, 37] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p5
  · exact p7
  · exact p37
theorem p253919 : Nat.Prime 253919 := by
  apply primeCert 253919 7 [2, 7, 7, 2591] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p7
  · exact p7
  · exact p2591
theorem p12421717481 : Nat.Prime 12421717481 := by
  apply primeCert 12421717481 6 [2, 2, 2, 5, 1223, 253919] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p5
  · exact p1223
  · exact p253919
theorem p100451298996041789 : Nat.Prime 100451298996041789 := by
  apply primeCert 100451298996041789 2 [2, 2, 409, 4943, 12421717481] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p409
  · exact p4943
  · exact p12421717481
theorem p200902597992083579 : Nat.Prime 200902597992083579 := by
  apply primeCert 200902597992083579 2 [2, 100451298996041789] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact p2
  · exact p100451298996041789
theorem p10151 : Nat.Prime 10151 := by
  apply primeCert 10151 7 [2, 5, 5, 7, 29] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p5
  · exact p5
  · exact p7
  · exact p29
theorem p933893 : Nat.Prime 933893 := by
  apply primeCert 933893 2 [2, 2, 23, 10151] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p23
  · exact p10151
theorem p601 : Nat.Prime 601 := by
  apply primeCert 601 7 [2, 2, 2, 3, 5, 5] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p5
  · exact p5
theorem p7213 : Nat.Prime 7213 := by
  apply primeCert 7213 5 [2, 2, 3, 601] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p3
  · exact p601
theorem p2423569 : Nat.Prime 2423569 := by
  apply primeCert 2423569 13 [2, 2, 2, 2, 3, 7, 7213] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p2
  · exact p2
  · exact p3
  · exact p7
  · exact p7213
theorem p189038383 : Nat.Prime 189038383 := by
  apply primeCert 189038383 5 [2, 3, 13, 2423569] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact p2
  · exact p3
  · exact p13
  · exact p2423569
theorem p1339508149258475742349 : Nat.Prime 1339508149258475742349 := by
  apply primeCert 1339508149258475742349 6 [2, 2, 3, 11, 47, 1223, 933893, 189038383] (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p3
  · exact p11
  · exact p47
  · exact p1223
  · exact p933893
  · exact p189038383
end A060699

/- Each row gives a lower bound on the left endpoint, an upper bound on the right,
   the target floor, an upper bound on the left and a lower bound on the right.
   All four bounds are scaled by D. -/

open OMA.S_oeis_a060699
namespace A060699

def D : ℕ := 10^44

def boxes : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (208455111220728561100000000000000000000000000,208455111220728561113000000000000000000000000,2,208455111220728561100000000000000000000000000,208455111220728561113000000000000000000000000),
  (245196530941589844387929002044604462880418049,245196530941589844406599710154585498865485372,2,245196530941589844387929002044604462880418050,245196530941589844406599710154585498865485371),
  (298948918417179867462992158938144341143302002,298948918417179867490786675102014199441072995,2,298948918417179867462992158938144341143302004,298948918417179867490786675102014199441072993),
  (380806120991171561514695683480409895985453967,380806120991171561557925333181908674574563852,3,380806120991171561514695683480409895985453971,380806120991171561557925333181908674574563848),
  (511728360828222143634248247921875667356319430,511728360828222143705178735751763021239204387,5,511728360828222143634248247921875667356319438,511728360828222143705178735751763021239204379),
  (734069556983471458873932323118193649799860464,734069556983471458998168001941875834730407582,7,734069556983471458873932323118193649799860479,734069556983471458998168001941875834730407567),
  (1140420821047011474954003277358843643525564925,1140420821047011475189665476155919031281598231,11,1140420821047011474954003277358843643525564954,1140420821047011475189665476155919031281598202),
  (1952884386555917026971433990938128337732770033,1952884386555917027464173044335950264705670582,19,1952884386555917026971433990938128337732770095,1952884386555917027464173044335950264705670520),
  (3766309858659277846877311917735149728509928654,3766309858659277848037616914853953548858371686,37,3766309858659277846877311917735149728509928801,3766309858659277848037616914853953548858371539),
  (8398340787830523566065159866270000632312475759,8398340787830523569224273683061315507223835994,83,8398340787830523566065159866270000632312476160,8398340787830523569224273683061315507223835593),
  (22358376006202178867486430170075736097363967269,22358376006202178877755419414406600867353180214,223,22358376006202178867486430170075736097363968574,22358376006202178877755419414406600867353178909),
  (73903762966689821788829568546728318149443651408,73903762966689821830274331442521892166930295663,739,73903762966689821788829568546728318149443656675,73903762966689821830274331442521892166930290395),
  (318157276234137571634107861770235374317436665018,318157276234137571851959400266185483711225153996,3181,318157276234137571634107861770235374317436692705,318157276234137571851959400266185483711225126304),
  (1891148841499680754620120043162681566940984826267,1891148841499680756201222983527332236678894800494,18911,1891148841499680754620120043162681566940985027212,1891148841499680756201222983527332236678894599512),
  (16667946321521146183897030244701967732148341415602,16667946321521146200912039607346505465453377536495,166679,16667946321521146183897030244701967732148343578068,16667946321521146200912039607346505465453375373630),
  (237639174867608168816764839506404345569040692329998,237639174867608169112963983397394595094124192748373,2376391,237639174867608168816764839506404345569040729974443,237639174867608169112963983397394595094124155096981),
  (6095311732555318414594640897179783466323067479849031,6095311732555318423870995648039315217570744919495580,60953117,6095311732555318414594640897179783466323068658796484,6095311732555318423870995648039315217570743740330561),
  (320243276367963537772553392308937009939321922083813915,320243276367963538367635799895827409901800835456499996,3202432763,320243276367963537772553392308937009939321997713833206,320243276367963538367635799895827409901800759812523746),
  (40382305020112225187702223805088798605484320648108053402,40382305020112225279325087124219967266014078328607187636,403823050201,40382305020112225187702223805088798605484332292611120502,40382305020112225279325087124219967266014066681955213879),
  (14830621083469708988116009139102846225463702065595615194975,14830621083469709029201431694199809677999055657987403427662,148306210834697,14830621083469708988116009139102846225463707287210740772813,14830621083469709029201431694199809677999050435408667514631),
  (20090259799208357929490398610785273613750194389742186881317273,20090259799208357997446684670096426010740368210559859271095256,200902597992083579,20090259799208357929490398610785273613750203026420334453944634,20090259799208357997446684670096426010740359572287876817001873)]
-- Last interval spans offsets 0.29490398610785273 to 0.9744668467009643

def bot (i : ℕ) := (boxes.getD i (0,0,0,0,0)).1
def top (i : ℕ) := (boxes.getD i (0,0,0,0,0)).2.1
def seed (i : ℕ) := (boxes.getD i (0,0,0,0,0)).2.2.1
def innerL (i : ℕ) := (boxes.getD i (0,0,0,0,0)).2.2.2.1
def innerR (i : ℕ) := (boxes.getD i (0,0,0,0,0)).2.2.2.2

theorem box_step : ∀ i : ℕ, i < 20 →
    bot (i+1)^1000 * D^221 ≤ bot i ^1221 ∧
    top i ^1221 ≤ top (i+1)^1000 * D^221 := by
  decide +kernel

theorem inner_step : ∀ i : ℕ, i < 20 →
    innerR (i+1)^1000 * D^221 ≤ innerR i ^1221 ∧
    innerL i ^1221 ≤ innerL (i+1)^1000 * D^221 := by
  decide +kernel

theorem box_floor : ∀ i : ℕ, i ≤ 20 →
    seed i * D ≤ bot i ∧ top i < (seed i + 1) * D := by decide +kernel

theorem box_data : ∀ i : ℕ, 1 ≤ i → i ≤ 18 →
    seed i = data.getD (i-1) 0 := by decide +kernel

theorem box_prime : ∀ i : ℕ, 1 ≤ i → i ≤ 20 → Nat.Prime (seed i) := by
  intro i hlo hhi
  have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p2
  · exact p2
  · exact p3
  · exact p5
  · exact p7
  · exact p11
  · exact p19
  · exact p37
  · exact p83
  · exact p223
  · exact p739
  · exact p3181
  · exact p18911
  · exact p166679
  · exact p2376391
  · exact p60953117
  · exact p3202432763
  · exact p403823050201
  · exact p148306210834697
  · exact p200902597992083579
end A060699

open OMA.S_oeis_a060699
namespace A060699

noncomputable def scale (j : ℕ) : ℝ := (j : ℝ) / D
noncomputable def left : ℝ := scale (bot 0)
noncomputable def right : ℝ := scale (top 0)

theorem d_pos : (0:ℝ) < D := by unfold D; positivity

theorem scale_pos (j : ℕ) : 0 ≤ scale j :=
  div_nonneg (Nat.cast_nonneg j) d_pos.le

theorem pow_C (x : ℝ) (hx : 0 ≤ x) :
    (x ^ C) ^ (1000:ℕ) = x ^ (1221:ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x]
  congr 1
  norm_num [C]

theorem lower {j k : ℕ} (h : k^1000 * D^221 ≤ j^1221) :
    scale k ≤ (scale j) ^ C := by
  apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (Real.rpow_nonneg (scale_pos j) C)
  rw [pow_C _ (scale_pos j), scale, scale, div_pow, div_pow, le_div_iff₀ (pow_pos d_pos _)]
  rw [show (D:ℝ)^1221 = (D:ℝ)^1000 * (D:ℝ)^221 from pow_add _ 1000 221,
    ← mul_assoc, div_mul_cancel₀ _ (pow_pos d_pos 1000).ne']
  exact_mod_cast h

theorem upper {j k : ℕ} (h : j^1221 ≤ k^1000 * D^221) :
    (scale j) ^ C ≤ scale k := by
  apply le_of_pow_le_pow_left₀ (n:=1000) (by decide) (scale_pos k)
  rw [pow_C _ (scale_pos j), scale, scale, div_pow, div_pow, div_le_iff₀ (pow_pos d_pos _)]
  rw [show (D:ℝ)^1221 = (D:ℝ)^1000 * (D:ℝ)^221 from pow_add _ 1000 221,
    ← mul_assoc, div_mul_cancel₀ _ (pow_pos d_pos 1000).ne']
  exact_mod_cast h

theorem lower_chain (a : ℝ) (ha : 0 ≤ a) (f : ℕ → ℕ) (h0 : scale (f 0) ≤ a)
    (h : ∀ i : ℕ, i < 20 → (f (i+1))^1000 * D^221 ≤ (f i)^1221) :
    ∀ i : ℕ, i ≤ 20 → scale (f i) ≤ X a i := by
  intro i hi
  induction i with
  | zero => simpa [X] using h0
  | succ i ih =>
    rw [Xsucc ha]
    exact (lower (h i hi)).trans (Real.rpow_le_rpow (scale_pos _) (ih (by omega)) Cpos.le)

theorem upper_chain (a : ℝ) (ha : 0 ≤ a) (f : ℕ → ℕ) (h0 : a ≤ scale (f 0))
    (h : ∀ i : ℕ, i < 20 → (f i)^1221 ≤ (f (i+1))^1000 * D^221) :
    ∀ i : ℕ, i ≤ 20 → X a i ≤ scale (f i) := by
  intro i hi
  induction i with
  | zero => simpa [X] using h0
  | succ i ih =>
    rw [Xsucc ha]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg ha _) (ih (by omega)) Cpos.le).trans (upper (h i hi))

theorem good_prefix {a : ℝ} (ha : a ∈ Set.Icc left right) : Prefix a := by
  constructor
  · exact le_trans (by norm_num [left,scale,bot,boxes,D,List.getD]) ha.1
  · exact lt_of_le_of_lt ha.2 (by norm_num [right,scale,top,boxes,D,List.getD])

theorem good_floor {a : ℝ} (ha : a ∈ Set.Icc left right) (i : ℕ) (hi : i ≤ 20) :
    Y a i = seed i := by
  have ha' := (pre_pos (good_prefix ha)).le
  have hlo := lower_chain a ha' bot ha.1 (fun k hk => (box_step k hk).1) i hi
  have hhi := upper_chain a ha' top ha.2 (fun k hk => (box_step k hk).2) i hi
  obtain ⟨u,v⟩ := box_floor i hi
  apply (Nat.floor_eq_iff (Real.rpow_nonneg ha' _)).mpr
  constructor
  · exact le_trans (show (seed i : ℝ) ≤ scale (bot i) by
      rw [scale, le_div_iff₀ d_pos]
      exact_mod_cast u) hlo
  · exact lt_of_le_of_lt hhi (show scale (top i) < (seed i : ℝ) + 1 by
      rw [scale, div_lt_iff₀ d_pos]
      exact_mod_cast v)
end A060699

open OMA.S_oeis_a060699
namespace A060699

theorem log_lb {x : ℝ} (hx : 10^(20:ℕ) ≤ x) : 45 ≤ Real.log x := by
  have he : Real.exp 45 ≤ 10 ^ (20:ℕ) := by
    calc
      _ = Real.exp 1 ^ (45:ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72:ℝ)^45 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  exact (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr (he.trans hx)

/-- By exponentiating half of the increment in log x, a linear lower bound
  becomes quadratic. This estimate holds already at 10^20 and improves thereafter. -/
theorem expansion {x : ℝ} (hx : 10^(20:ℕ) ≤ x) :
    7 * (Real.log x)^2 ≤ x ^ (C-1) := by
  have h0 : 7 * (45:ℝ)^2 ≤ Real.exp (45 * (C-1)) := by
    calc
      _ ≤ (2.7:ℝ)^9 * (0.945+1) := by norm_num
      _ ≤ Real.exp 1 ^ (9:ℕ) * Real.exp 0.945 :=
        mul_le_mul
          (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
          (Real.add_one_le_exp _) (by norm_num) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num [C]
  have hl := log_lb hx
  let d := (Real.log x - 45)*(C-1)/2
  have h1 : Real.log x / 45 ≤ Real.exp d := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold d C
    linarith
  calc
    _ = 7 * (45:ℝ)^2 * (Real.log x / 45)^2 := by ring
    _ ≤ Real.exp (45 * (C-1)) * (Real.exp d)^2 :=
      mul_le_mul h0 (pow_le_pow_left₀ (by linarith) h1 _) (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos (by linarith : 0 < x)]
      congr 1
      unfold d
      ring

theorem width {x z : ℝ} (hx : 10^(20:ℕ) ≤ x) (hw : 3/5 ≤ z - x) :
    4 * (Real.log x)^2 ≤ z ^ C - x ^ C := by
  have hx' : 0 < x := by linarith
  have hz' : 0 < z := by linarith
  have hpow (a : ℝ) (ha : 0 < a) : a ^ C = a ^ (C-1) * a := by
    rw [Real.rpow_sub_one ha.ne', div_mul_cancel₀ _ ha.ne']
  rw [hpow z hz', hpow x hx']
  calc
    _ ≤ 7 * (Real.log x)^2 * (3/5) := by nlinarith [sq_nonneg (Real.log x)]
    _ ≤ x ^ (C-1) * (z-x) := mul_le_mul (expansion hx) hw (by norm_num)
      (Real.rpow_nonneg hx'.le _)
    _ = x ^ (C-1)*z - x ^ (C-1)*x := by ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx'.le (by linarith) (sub_nonneg.mpr Cgt.le)) hz'.le) le_rfl

theorem size_does_not_decrease {x : ℝ} (hx : 10^(20:ℕ) ≤ x) : x ≤ x ^ C := by
  simpa using (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) Cgt.le)

theorem radius {x z m : ℝ} (hx : 10^(20:ℕ) ≤ x)
    (hu : z ≤ x + 1) (hm : 1 ≤ m) (hmz : m ≤ z ^ C) (hz : 0 ≤ z) :
    (Real.log m)^2 / 2 + 2 ≤ (Real.log x)^2 := by
  have hl := log_lb hx
  have hx' : 0 < x := by linarith
  have hm' : 0 < m := by linarith
  have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hb : Real.log m ≤ 1.3 * Real.log x := by
    calc
      _ ≤ Real.log ((2*x) ^ C) := Real.log_le_log hm' (hmz.trans
        (Real.rpow_le_rpow hz (by linarith) Cpos.le))
      _ = C * (Real.log 2 + Real.log x) := by
        rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hx'.ne']
      _ ≤ _ := by unfold C; linarith
  have hs := pow_le_pow_left₀ (Real.log_nonneg hm) hb 2
  nlinarith [sq_nonneg (Real.log x-45)]
end A060699

open OMA.S_oeis_a060699
namespace A060699

structure Segment (n : ℕ) where
  l : ℝ
  r : ℝ
  ord : l ≤ r
  sub : Set.Icc l r ⊆ Set.Icc left right
  prior : ∀ a ∈ Set.Icc l r, ∀ i : ℕ, 1 ≤ i → i ≤ n → Nat.Prime (Y a i)
  large : 10^(20:ℕ) ≤ X l n
  wide : 3/5 ≤ X r n - X l n
  narrow : X r n ≤ X l n + 1

def Segment.range {n : ℕ} (s : Segment n) := Set.Icc s.l s.r

/-- Pull back the middle three fifths of a prime cell, preserving all prior terms. -/
theorem carve {n p : ℕ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc left right)
    (hprior : ∀ y ∈ Set.Icc a b, ∀ i : ℕ, 1 ≤ i → i < n → Nat.Prime (Y y i))
    (hp : Nat.Prime p) (hlarge : 10^(20:ℕ) ≤ (p:ℝ))
    (ha : X a n ≤ (p:ℝ) + 1/5) (hb : (p:ℝ) + 4/5 ≤ X b n) :
    ∃ s : Segment n, s.range ⊆ Set.Icc a b ∧
      ∀ y ∈ s.range, X y n ∈ Set.Icc ((p:ℝ)+1/5) ((p:ℝ)+4/5) := by
  have iv := intermediate_value_Icc hab (Xcont n).continuousOn
  obtain ⟨l,hl,el⟩ := iv (show (p:ℝ)+1/5 ∈ Set.Icc (X a n) (X b n) from ⟨ha, by linarith⟩)
  obtain ⟨r,hr,er⟩ := iv (show (p:ℝ)+4/5 ∈ Set.Icc (X a n) (X b n) from ⟨by linarith, hb⟩)
  have pos (y : ℝ) (hy : y ∈ Set.Icc a b) := pre_pos (good_prefix (hsub hy))
  have hlr : l ≤ r := by
    by_contra! hh
    have := Xmono (pos _ hr).le hh.le n
    linarith
  have hsubset : Set.Icc l r ⊆ Set.Icc a b := Set.Icc_subset_Icc hl.1 hr.2
  have hnew (y : ℝ) (hy : y ∈ Set.Icc l r) :
      X y n ∈ Set.Icc ((p:ℝ)+1/5) ((p:ℝ)+4/5) :=
    ⟨el.symm.le.trans (Xmono (pos _ hl).le hy.1 n),
      (Xmono (pos _ (hsubset hy)).le hy.2 n).trans er.le⟩
  have hprime (y : ℝ) (hy : y ∈ Set.Icc l r) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      Nat.Prime (Y y i) := by
    rcases hin.eq_or_lt with hh | hh
    · subst i
      obtain ⟨h1,h2⟩ := hnew y hy
      have eq : Y y n = p := (Nat.floor_eq_iff (Xpos (pos _ (hsubset hy)) n).le).mpr
        ⟨by linarith, by linarith⟩
      rwa [eq]
    · exact hprior y (hsubset hy) i hi hh
  exact ⟨⟨l,r,hlr,Set.Subset.trans hsubset hsub,hprime,by linarith,by linarith,by linarith⟩,
    hsubset,hnew⟩

def startPrime : ℕ := 1339508149258475742349

/-- The first 21 primes can be reached without the shift bound. -/
theorem initial : Nonempty (Segment 21) := by
  have ord : left ≤ right := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by decide +kernel : bot 0 ≤ top 0)) d_pos.le
  have hlo : X left 21 ≤ (startPrime:ℝ) + 1/5 := by
    have h := upper_chain left (scale_pos _) innerL le_rfl (fun i hi => (inner_step i hi).2)
      20 le_rfl
    have h' := upper (j:=innerL 20) (k:=startPrime * D) (by decide +kernel)
    rw [scale, scale, Nat.cast_mul, mul_div_cancel_right₀ _ d_pos.ne'] at h'
    rw [show 21 = 20 + 1 by decide, Xsucc (show 0 ≤ left from scale_pos _)]
    exact (Real.rpow_le_rpow (show 0 ≤ X left 20 from Real.rpow_nonneg (scale_pos _) _) h Cpos.le).trans
      (h'.trans (by linarith))
  have hhi : (startPrime:ℝ) + 4/5 ≤ X right 21 := by
    have h := lower_chain right (scale_pos _) innerR le_rfl (fun i hi => (inner_step i hi).1)
      20 le_rfl
    have h' := lower (j:=innerR 20) (k:=(startPrime+1) * D) (by decide +kernel)
    rw [scale, Nat.cast_mul, mul_div_cancel_right₀ _ d_pos.ne', Nat.cast_add, Nat.cast_one] at h'
    rw [show 21 = 20 + 1 by decide, Xsucc (show 0 ≤ right from scale_pos _)]
    exact le_trans (by linarith) (h'.trans (Real.rpow_le_rpow (scale_pos _) h Cpos.le))
  have prev (y : ℝ) (hy : y ∈ Set.Icc left right) (i : ℕ) (ilo : 1 ≤ i) (ihi : i < 21) :
      Nat.Prime (Y y i) := by
    rw [good_floor hy i (by omega)]
    exact box_prime i ilo (by omega)
  obtain ⟨s,-⟩ := carve ord (Set.Subset.refl _) prev p1339508149258475742349
    (by norm_num) hlo hhi
  exact ⟨s⟩
end A060699

open OMA.S_oeis_a060699
namespace A060699

/-- Pick the quarter point in the half which avoids the prohibited value. -/
theorem quarter (lo hi z r : ℝ) (hr : 0 ≤ r) (h : 4*r ≤ hi-lo) :
    ∃ t : ℝ, lo + r ≤ t ∧ t + r ≤ hi ∧ (z ≤ t-r ∨ t+r ≤ z) := by
  rcases le_total z ((lo+hi)/2) with h' | h'
  · exact ⟨hi-r, by linarith, by linarith, .inl (by linarith)⟩
  · exact ⟨lo+r, by linarith, by linarith, .inr (by linarith)⟩

/-- In one application of the power map, the image is sufficiently long to
  discard either half and still capture a whole prime cell in the other half. -/
theorem step (hs : ShiftBound) {n : ℕ} (hn : 21 ≤ n) (s : Segment n) (b : ℝ) :
    ∃ s' : Segment (n+1), s'.range ⊆ s.range ∧ b ∉ s'.range := by
  let x := X s.l n
  let z := X s.r n
  let R := (Real.log x)^2
  have prev (y : ℝ) (hy : y ∈ s.range) (i : ℕ) (ilo : 1 ≤ i) (ihi : i < n+1) :=
    s.prior y hy i ilo (by omega)
  have pr (y : ℝ) (hy : y ∈ s.range) := good_prefix (s.sub hy)
  have pl := pre_pos (pr s.l (Set.left_mem_Icc.mpr s.ord))
  have pu := pre_pos (pr s.r (Set.right_mem_Icc.mpr s.ord))
  have el : X s.l (n+1) = x ^ C := Xsucc pl.le n
  have eu : X s.r (n+1) = z ^ C := Xsucc pu.le n
  have big : 10^(20:ℕ) ≤ x := s.large
  have len : 4 * R ≤ X s.r (n+1) - X s.l (n+1) := by
    rw [el,eu]
    exact width big s.wide
  obtain ⟨t, tl, tu, avoid⟩ := quarter _ _ (X b (n+1)) _ (sq_nonneg _) len
  have hl : 10^(20:ℕ) ≤ X s.l (n+1) := el.symm ▸ (big.trans (size_does_not_decrease big))
  have hR : 0 ≤ R := sq_nonneg _
  have hit : t ∈ Set.Icc (X s.l (n+1)) (X s.r (n+1)) := ⟨by linarith,by linarith⟩
  obtain ⟨A,hA,hAt⟩ := intermediate_value_Icc s.ord (Xcont (n+1)).continuousOn hit
  obtain ⟨p,hp,dist⟩ := hs A (pr _ hA) (n+1) (by omega) (prev A hA)
  let m := (Y A (n+1):ℝ)
  have mlo : m ≤ t := hAt ▸ Nat.floor_le (Xpos (pre_pos (pr _ hA)) _).le
  have mhi : t < m+1 := hAt ▸ Nat.lt_floor_add_one _
  have gap : (Real.log m)^2/2 + 2 ≤ R :=
    radius big s.narrow (by linarith) (mlo.trans (by rw [← eu]; linarith)) (Xpos pu n).le
  have dist' : |(p:ℝ)-m| ≤ (Real.log m)^2/2 := dist
  obtain ⟨dlo,dhi⟩ := abs_le.mp dist'
  have low : t - R < (p:ℝ) := by linarith only [dlo,gap,mhi]
  have high : (p:ℝ)+1 < t + R := by linarith only [dhi,gap,mlo]
  have big' : 10^(20:ℕ) ≤ (p:ℝ) := by linarith only [low,tl,hl]
  have pa : X s.l (n+1) ≤ (p:ℝ) + 1/5 := by linarith only [low,tl]
  have pb : (p:ℝ) + 4/5 ≤ X s.r (n+1) := by linarith only [high,tu]
  obtain ⟨s',sub',image⟩ := carve s.ord s.sub prev hp big' pa pb
  refine ⟨s',sub',?_⟩
  intro hy
  obtain ⟨u,v⟩ := image b hy
  rcases avoid with hh | hh
  · linarith only [u,low,hh]
  · linarith only [v,high,hh]
end A060699

open OMA.S_oeis_a060699
namespace A060699

/-- Avoiding one specified value per step allows avoidance of every countable list. -/
theorem continuation (hs : ShiftBound) (b : ℕ → ℝ) :
    ∃ A : ℝ, Prefix A ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 18 → Y A n = data.getD (n - 1) 0) ∧
      (∀ n : ℕ, 1 ≤ n → Nat.Prime (Y A n)) ∧ (∀ k, A ≠ b k) := by
  let advance (k : ℕ) (s : Segment (21 + k)) : Segment (21 + k.succ) :=
    (step hs (by omega) s (b k)).choose
  let F : ∀ k : ℕ, Segment (21 + k) :=
    Nat.rec (motive:=fun k => Segment (21 + k)) (Classical.choice initial) advance
  have spec (k : ℕ) : (F (k+1)).range ⊆ (F k).range ∧ b k ∉ (F (k+1)).range :=
    (step hs (by omega) (F k) (b k)).choose_spec
  let t (k : ℕ) := (F k).range
  have nested (k : ℕ) : t (k+1) ⊆ t k := (spec k).1
  have nonempty (k : ℕ) : (t k).Nonempty := Set.nonempty_Icc.mpr (F k).ord
  obtain ⟨A,hA⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    nested nonempty isCompact_Icc (fun _ => isClosed_Icc)
  have mem := Set.mem_iInter.mp hA
  have base := (F 0).sub (mem 0)
  refine ⟨A, good_prefix base, ?_, ?_, ?_⟩
  · intro n hn h18
    exact (good_floor base n (by omega)).trans (box_data n hn h18)
  · intro n hn
    exact (F n).prior A (mem n) n hn (by omega)
  · intro k he
    exact (spec k).2 (he ▸ mem (k+1))

end A060699

theorem OMA.solution : type_of% @OMA.S_oeis_a060699.main := by
  intro hs
  obtain ⟨A,ha,hdata,hp,-⟩ := A060699.continuation hs (fun _ => 0)
  exact ⟨A,ha,hdata,hp⟩
