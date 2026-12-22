import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3

-- This step is lemma small_two_exponent of the ancestor reduction Erdos1052.erdos_1052.R2.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3.H1 := by
  intros
  apply OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent <;> first | assumption | omega
