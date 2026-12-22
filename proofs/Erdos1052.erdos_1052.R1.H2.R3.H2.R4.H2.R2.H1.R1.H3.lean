import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H1_R1

-- Credit: @dogaozden
-- The unitary divisor product formula ∏ (1 + p^a) = 2n (lemmas of reduction Erdos1052.erdos_1052.R1).
open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2_H1_R1.H3 := fun _ h => prod_eq_two_mul h
