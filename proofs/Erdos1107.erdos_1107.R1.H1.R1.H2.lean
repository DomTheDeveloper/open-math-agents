import OMAReductions.R_Erdos1107_erdos_1107_R1_H1_R1

-- Credit: @longvvy
-- This step is lemma scale_sum of the ancestor reduction Erdos1107.erdos_1107.R1.H1.R1.
theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_R1_H1_R1.H2 := by
  intros
  apply OMA.R_Erdos1107_erdos_1107_R1_H1_R1.scale_sum <;> first | assumption | omega
