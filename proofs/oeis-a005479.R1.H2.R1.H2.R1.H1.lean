import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1

-- This step is lemma not_prime_of_mod_iter of the ancestor reduction oeis-a005479.R1.H2.R1.H2.R1.
theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a005479_R1_H2_R1_H2_R1.not_prime_of_mod_iter <;> first | assumption | omega
