import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H1.lean (via LTS Wiki)
-- The unitary divisor sum equals the proper sum plus n and the product of (1 + p^a) (root reduction lemmas).
open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2.H1 := fun n h =>
  ⟨h.2, by simp only [add_comm _ 1]; linarith [sum_udiv_eq_prod h.2.ne', sum_udiv_eq_sum_proper_add h.2.ne', h.1]⟩
