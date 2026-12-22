import OMAReductions.R_oeis_a373421_R1_H2_R1_H2_R1

-- This step is lemma five_window of the ancestor reduction oeis-a373421.R1.H2.R1.H2.R1.
theorem OMA.solution : OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H2 := by
  intros
  apply PracticalPentagonal.five_window <;> first | assumption | omega
