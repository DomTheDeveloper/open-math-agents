import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R2

-- Credit: @ProprietorIvan
-- For n = p^k the product of (1 + p^a) is 1 + n, which is not 2n (root reduction lemma prod_eq_two_mul).
open OMA.R_Erdos1052_erdos_1052_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R2.H3 := fun n h hp => by
  have := prod_eq_two_mul h
  simp [hp.primeFactors, hp.factorization_self] at this
  linarith [hp.two_le]
