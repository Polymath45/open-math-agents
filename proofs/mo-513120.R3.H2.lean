import OMAReductions.R_mo_513120_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-513120.R3.H2.lean

theorem OMA.solution : OMA.R_mo_513120_R3.H2 := by
  intro n R hc hr
  let S := n.primeFactors.erase 2
  have color (p : ℕ) (hp : p ∈ S) : ∃ s : ℕ, (s = 3 ∨ s = 5) ∧
      (s = p ∨ (7 ≤ p ∧ ¬ s ∣ n ∧ ∃ w, s ∣ w ∧ w+s+p = n ∧ R w)) := by
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    by_cases h : 7 ≤ p
    · obtain ⟨s,w,e,d,eq,r⟩ := hr p hp h
      have nd : ¬ s ∣ n := by
        intro sd
        rw [← eq] at sd
        have sp : s ∣ p := (Nat.dvd_add_right (dvd_add d (dvd_refl _))).mp sd
        have ps : s.Prime := by rcases e with rfl|rfl <;> norm_num
        have := (Nat.prime_dvd_prime_iff_eq ps pp).mp sp
        omega
      exact ⟨s,e,Or.inr ⟨h,nd,w,d,eq,r⟩⟩
    · have := Nat.odd_iff.mp (pp.odd_of_ne_two (Finset.ne_of_mem_erase hp))
      have := pp.two_le
      exact ⟨p,by omega,Or.inl rfl⟩
  choose! f hf using color
  have small : ({3,5} : Finset ℕ).card < S.card := by
    rw [Finset.card_pair (by decide : (3:ℕ) ≠ 5)]
    exact hc
  obtain ⟨p,hp,q,hq,ne,fe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    small (f:=f) (fun x hx => by simpa using (hf x hx).1)
  wlog lt : q < p generalizing p q
  · exact this q hq p hp ne.symm fe.symm (by omega)
  obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
  obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)
  have cq := (hf q hq).2
  rw [← fe] at cq
  rcases (hf p hp).2 with e|⟨_,nd,w,sw,ew,rw⟩
  · rcases cq with e'|⟨_,nd,_⟩
    · omega
    · exact (nd (e.symm ▸ dp)).elim
  · rcases cq with e'|⟨h7,_,v,sv,ev,rv⟩
    · exact (nd (e'.symm ▸ dq)).elim
    · exact ⟨p,q,f p,w,v,pp,pq,dp,dq,h7,lt,(hf p hp).1,sw,sv,ew,ev,rw,rv⟩
