import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H2_R1

-- Credit: @jacobtop-tcg
-- This step is lemma card_primeFactors_le of the ancestor reduction Erdos1052.erdos_1052.R1.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intros
  apply OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le <;> first | assumption | omega
