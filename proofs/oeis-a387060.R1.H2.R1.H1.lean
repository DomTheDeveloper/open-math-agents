import OMAReductions.R_oeis_a387060_R1_H2_R1

-- This step is lemma kill of the ancestor reduction oeis-a387060.R1.
theorem OMA.solution : OMA.R_oeis_a387060_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a387060_R1.kill <;> first | assumption | omega
