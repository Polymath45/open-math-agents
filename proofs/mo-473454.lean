import OMAStatements.S_mo_473454

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363570 (MonMothma1ABY)
-- We combine the representation and evaluation inductions.

/-!
The degree-one generators suffice. Compare the two sums giving 9 in
Jaume Gotanegra's answer https://mathoverflow.net/a/514872 and then use
Bertrand's postulate to express each odd prime as a sum of distinct
smaller entries. No higher-degree homogenization is needed.
-/

open Finset MvPolynomial OMA.S_mo_473454

private lemma ternary (S : Finset ℕ) (m : ℕ →₀ ℕ) :
    coeff m (∑ i ∈ S, X i : MvPolynomial ℕ ℂ) = 0 ∨
    coeff m (∑ i ∈ S, X i : MvPolynomial ℕ ℂ) = 1 := by
  rw [coeff_sum]
  by_cases h : ∃ i, Finsupp.single i 1 = m
  · obtain ⟨i,rfl⟩ := h
    have inj := Finsupp.single_left_injective (α := ℕ) (one_ne_zero : (1:ℕ) ≠ 0)
    simp only [coeff_X, inj.eq_iff, sum_ite_eq']
    split <;> simp
  · push Not at h
    simp [coeff_X,h]

private lemma transfer {y : ℕ → ℂ} (hy : ∀ f ∈ Ideal.span K, eval y f = 0)
    (S T : Finset ℕ) (h : ∑ i ∈ S, primePoint i = ∑ i ∈ T, primePoint i) :
    ∑ i ∈ S, y i = ∑ i ∈ T, y i := by
  have hom (U : Finset ℕ) : IsHomogeneous (∑ i ∈ U, X i : MvPolynomial ℕ ℂ) 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ _
  have he : (∑ i ∈ S, X i) - (∑ i ∈ T, X i) ∈ K := by
    refine ⟨⟨1, le_rfl, (hom S).sub (hom T)⟩, ?_, by simp [h]⟩
    intro m
    rw [coeff_sub]
    rcases ternary S m with a|a <;> rcases ternary T m with b|b <;> simp [a,b]
  simpa [sub_eq_zero] using hy _ (Ideal.subset_span he)

theorem OMA.solution : type_of% @OMA.S_mo_473454.main := by
  ext y
  change (y 0 = 1 ∧ ∀ f ∈ Ideal.span K, eval y f = 0) ↔ y = primePoint
  constructor
  · rintro ⟨h0,hy⟩
    have h3 := transfer hy {0,1} {2} (by norm_num [primePoint])
    have h7 := transfer hy {1,3} {4} (by norm_num [primePoint])
    have h9 := transfer hy {0,2,3} {1,4} (by norm_num [primePoint])
    norm_num [h0] at h3 h7 h9
    have h2 : y 1 = 2 := by linear_combination h7 - h9 - h3
    let w (i : ℕ) := if i = 0 then 1 else Nat.nth Nat.Prime (i-1)
    have hw (i : ℕ) : primePoint i = (w i : ℂ) := by simp [primePoint,w, apply_ite Nat.cast]
    have rep (n : ℕ) : ∃ S : Finset ℕ, (∑ i ∈ S, w i) = n ∧ ∑ i ∈ S, y i = n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n ≤ 2
        · interval_cases n
          · exact ⟨∅,by simp⟩
          · exact ⟨{0},by simp [w,h0]⟩
          · exact ⟨{1},by norm_num [w,h2]⟩
        obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
        have pt : p < n := by have := hp.eq_two_or_odd; omega
        let j := Nat.count Nat.Prime p + 1
        have hj : w j = p := by simp [w,j,Nat.nth_count hp]
        obtain ⟨T,ht,et⟩ := ih p pt
        have hyj : y j = p := by
          simpa [et] using transfer hy {j} T (by simp [hw,← Nat.cast_sum,ht,hj])
        obtain ⟨S,hs,es⟩ := ih (n-p) (by omega)
        have hj' : j ∉ S := fun h => by
          have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) h
          omega
        refine ⟨insert j S, ?_, ?_⟩ <;> simp [sum_insert hj',hj,hs,hyj,es,← Nat.cast_add,
          Nat.add_sub_of_le pt.le]
    funext i
    obtain ⟨S,hs,es⟩ := rep (w i)
    simpa [hw,es] using transfer hy {i} S (by simp [hw,← Nat.cast_sum,hs])
  · rintro rfl
    refine ⟨by simp [primePoint], fun f hf => ?_⟩
    have h : Ideal.span K ≤ RingHom.ker (eval primePoint) :=
      Ideal.span_le.mpr fun _ hg => hg.2.2
    exact h hf
