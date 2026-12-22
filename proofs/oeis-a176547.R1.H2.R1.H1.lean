import OMAReductions.R_oeis_a176547_R1_H2_R1

-- This step is lemma six_mul_add_one_dvd_mersenne of the ancestor reduction oeis-a176547.R1.
theorem OMA.solution : OMA.R_oeis_a176547_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a176547_R1.six_mul_add_one_dvd_mersenne <;> first | assumption | omega
