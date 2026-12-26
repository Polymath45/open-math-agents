import OMAReductions.R_mo_513120_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-513120.R3.H1.lean

open OMA.S_mo_513120

-- Use the game rule of R1 in its pointwise form.
private theorem rule (n : ℕ) (hn : 2 ≤ n) :
    losing n = true ↔ ∀ p ∈ n.primeFactors, losing (n-p) = false := by
  rw [losing, dif_pos hn]
  simp [Nat.mem_primeFactors]

theorem OMA.solution : OMA.R_mo_513120_R3.H1 := by
  intro n he hc hl p hp h7
  obtain ⟨pp,dp,hn⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
  have two : 2 ≤ n := le_trans pp.two_le (Nat.le_of_dvd (by omega) dp)
  have big : 2*p < n := by
    have dvd : 2*p ∣ n :=
      ((Nat.coprime_primes Nat.prime_two pp).mpr (by omega)).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp he) dp
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) dvd) ?_
    rintro rfl
    rw [Nat.primeFactors_mul (by decide) pp.ne_zero, Nat.prime_two.primeFactors,
      pp.primeFactors, Finset.singleton_union, Finset.erase_insert (by simp; omega)] at hc
    simp at hc
  have win := (rule n two).mp hl p (Finset.mem_of_mem_erase hp)
  have h : ¬ losing (n-p) = true := by simp [win]
  rw [rule _ (by omega)] at h
  push Not at h
  obtain ⟨s,hs,ls⟩ := h
  obtain ⟨sp,ds,_⟩ := Nat.mem_primeFactors.mp hs
  have sl : s < n-p := by
    apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) ds)
    intro eq
    have d : p ∣ s := eq.symm ▸ Nat.dvd_sub dp (dvd_refl _)
    have := (Nat.prime_dvd_prime_iff_eq pp sp).mp d
    omega
  have ne : s ≠ 2 := by
    rintro rfl
    have := even_iff_two_dvd.mp he
    have := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    omega
  exact ⟨s,n-p-s,sp,ne,Nat.dvd_sub ds (dvd_refl _),by omega,by omega,by simpa using ls⟩
