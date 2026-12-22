import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1

-- Every element of order d is a root of X^d - 1, which has at most d roots in the field ZMod p.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1.H1 := fun p hp d hd s => by
  have := Fact.mk hp
  exact (Finset.card_le_card fun a ha => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hd).2
    ((Finset.mem_filter.1 ha).2 ▸ pow_orderOf_eq_one a))).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d 1))
