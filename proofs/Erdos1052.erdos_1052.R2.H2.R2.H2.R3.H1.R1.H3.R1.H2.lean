import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R1

-- Credit: @cristianuibar
-- The unitary divisor sum equals the proper sum plus n and the product of (1 + p^a) (root reduction lemmas).
open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1_H3_R1.H2 := fun n h => by
  linarith [sum_udiv_eq_prod h.2.ne', sum_udiv_eq_sum_proper_add h.2.ne', h.1]
