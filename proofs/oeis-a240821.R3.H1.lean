import OMAReductions.R_oeis_a240821_R3

-- This step is lemma mortality_upper_boundaries of the ancestor reduction oeis-a240821.R3.
theorem OMA.solution : OMA.R_oeis_a240821_R3.H1 := by
  intros
  apply HofstadterMortality.mortality_upper_boundaries <;> first | assumption | omega
