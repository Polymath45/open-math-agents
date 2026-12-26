import OMAReductions.R_mo_199861_R1_H1_R1_H2_R1

-- Step mo-199861.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction mo-199861.R1.H1.R1.H2.R1
-- Credit: @Polymath45
-- H2 := ∀ t : ℕ, t % 4 = 2 → (∀ q, (st 0 (0, 1) t).black ((0, -1) - q) = (st 0 (0, 1) t).black q) →     ∀ q, (st 0 (0, 1) t).black q = false

open OMA.S_mo_199861

/- Each pair of turns makes one horizontal move and one vertical move.
   The argument uses only parity of the direction and works for either seed. -/
private lemma parity_after_pairs (d : ℤ × ℤ) (hd : (d.1 + d.2) % 2 = 1) (k : ℕ) :
    let s := st 0 d (2*k)
    (s.dir.1 + s.dir.2) % 2 = 1 ∧ (show ℤ from s.pos.1) % 2 = (k : ℤ) % 2 := by
  let X (s : St 0) : ℤ := s.pos.1
  have turn (s : St 0) :
      (step s).dir = (s.dir.2, -s.dir.1) ∨ (step s).dir = (-s.dir.2, s.dir.1) := by
    cases h : s.black s.pos <;> simp [step, h]
  have move (s : St 0) : X (step s) = X s + (step s).dir.1 := rfl
  have succ (n : ℕ) : st 0 d (n+1) = step (st 0 d n) := Function.iterate_succ_apply' ..
  induction k with
  | zero => exact ⟨hd, rfl⟩
  | succ k ih =>
    rw [show 2*k.succ = 2*k+1+1 by omega, succ, succ]
    let s := st 0 d (2*k)
    change (s.dir.1 + s.dir.2) % 2 = 1 ∧ X s % 2 = (k : ℤ) % 2 at ih
    change ((step (step s)).dir.1 + (step (step s)).dir.2) % 2 = 1 ∧
      X (step (step s)) % 2 = (k.succ : ℤ) % 2
    rw [move, move]
    rcases turn s with h₁ | h₁ <;> rcases turn (step s) with h₂ | h₂ <;>
      rw [h₂, h₁] <;> simp only <;> omega

theorem OMA.solution : OMA.R_mo_199861_R1_H1_R1_H2_R1.H2 := by
  intro t ht hsym
  have hp := (OMA.R_mo_199861_R1_H1_R1.pose_of_symmetry (0, 1) (Or.inr rfl) t
      (by rw [show -((((0, 1) : ℤ × ℤ).1, ((0, 1) : ℤ × ℤ).2) : ZMod 0 × ZMod 6) = (0, -1) by decide]; exact hsym)).1
  have h := (parity_after_pairs (0, 1) (by decide) (t / 2)).2
  rw [show 2*(t/2) = t by omega, hp] at h
  change (0 : ℤ) % 2 = (↑(t/2) : ℤ) % 2 at h
  omega
