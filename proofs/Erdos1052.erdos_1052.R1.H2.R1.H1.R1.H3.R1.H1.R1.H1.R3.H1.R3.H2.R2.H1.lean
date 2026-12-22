import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R2

-- The unitary divisor product formula ∏ (1 + p^a) = 2n (lemmas of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1).
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R2.H1 := fun _ h => (Finset.prod_congr rfl fun _ _ => add_comm _ _).trans (prod_eq_two_mul h)
