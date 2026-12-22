import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R2

-- Credit: @ProprietorIvan
-- ordProj * ordCompl = n (Nat.ordProj_mul_ordCompl_eq_self), and the 2-free part is odd.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R2.H1 := fun n hn =>
  ⟨by rw [← Nat.factorization_def n Nat.prime_two, Nat.ordProj_mul_ordCompl_eq_self],
    Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hn.ne')⟩
