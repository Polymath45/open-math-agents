import OMAReductions.R_mo_450483_R1_H2_R1

-- Credit: @jacobtop-tcg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-450483.R1.H2.R1.H2.lean
-- Work modulo q itself. Squaring each base first handles q = 9 as well.

theorem OMA.solution : OMA.R_mo_450483_R1_H2_R1.H2 := by
  intro n r u v q _ hn hq ho hu he
  lift q to ℕ using hq.le
  have test : ∀ a b : ZMod q, a^4 + b^4 = 0 → a^2 = 0 ∧ b^2 = 0 := by
    obtain ⟨t,ht⟩ := ho
    have h : q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 ∨ q = 15 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have key (a b : ℤ) (h : (q : ℤ) ∣ a^4 + b^4) :
      (q : ℤ) ∣ a^2 ∧ (q : ℤ) ∣ b^2 := by
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow] at h ⊢
    exact test _ _ h
  obtain ⟨ha,hb⟩ := key u v (he.symm ▸ dvd_mul_left _ _)
  have h : (q : ℤ) * q ∣ n * q := by
    rw [← he, show 4 = 2 + 2 by rfl, pow_add, pow_add]
    exact dvd_add (mul_dvd_mul ha ha) (mul_dvd_mul hb hb)
  have d := (mul_dvd_mul_iff_right hq.ne').mp h
  have one := (key r 1 (by simpa using d.trans hn)).2
  rw [one_pow] at one
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) one
  omega
