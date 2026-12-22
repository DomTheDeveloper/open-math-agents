import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2

-- Credit: @weed1231
-- This step is lemma window_factorization of the ancestor reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2.H1 := by
  intros
  apply OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.window_factorization <;> first | assumption | omega
