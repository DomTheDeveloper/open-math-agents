import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1

-- Credit: @cristianuibar
-- The unitary divisor sum equals the proper sum plus n and the product of (1 + p^a) (root reduction lemmas).
open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1.H1 := fun n h => by
  linarith [sum_udiv_eq_prod h.2.ne', sum_udiv_eq_sum_proper_add h.2.ne', h.1]
