import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R2.H2.R1.H2.lean (via LTS Wiki)
-- Credit: @jacobtop-tcg
-- This step is lemma card_primeFactors_le of the ancestor reduction Erdos1052.erdos_1052.R1.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3_H2_R1.H2 := by
  intros
  apply OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le <;> first | assumption | omega
