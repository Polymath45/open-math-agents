import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R2.H2.R1
-- Credit: @Polymath45

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R2_H2_R1.H1 := by

  intro E hE
  refine ⟨0, ?_⟩
  intro n _ _ hbig _ _ _ _ hle
  exact False.elim ((by decide : ¬ (500 : ℕ) < 300) (Nat.lt_of_lt_of_le hbig (Nat.le_trans hle hE)))
