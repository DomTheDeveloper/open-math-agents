import OMAReductions.R_oeis_a062854_R1

-- This step is lemma large_from_dusart of the ancestor reduction oeis-a062854.R1.
theorem OMA.solution : OMA.R_oeis_a062854_R1.H1 := by
  intros
  apply OMA.R_oeis_a062854_R1.large_from_dusart <;> first | assumption | omega
