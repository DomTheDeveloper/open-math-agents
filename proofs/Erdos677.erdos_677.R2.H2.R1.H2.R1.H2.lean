import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1

-- This step is lemma ne_of_large_prime of the ancestor reduction Erdos677.erdos_677.R2.H2.R1.H2.R1.
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.H2 := by
  intros
  apply OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1.ne_of_large_prime <;> first | assumption | omega
