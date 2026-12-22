import OMAReductions.R_oeis_a338489_R1

-- This step is lemma small_not_square of the ancestor reduction oeis-a338489.R1.
theorem OMA.solution : OMA.R_oeis_a338489_R1.H1 := by
  intros
  apply OMA.R_oeis_a338489_R1.small_not_square <;> first | assumption | omega
