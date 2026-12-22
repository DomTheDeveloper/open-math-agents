import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1

-- Credit: @YevhenDiachenko0 (assembly). The lemmas below, including finite_of_primeFactors_card, are copied
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R6.H3.R3.lean
-- This step is lemma finite_card_primeFactors of the ancestor reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R1.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1.H3 := by
  intros
  apply OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1.finite_card_primeFactors <;> first | assumption | omega
