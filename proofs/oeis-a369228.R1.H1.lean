import OMAReductions.R_oeis_a369228_R1

-- Credit: @damred
-- This step is lemma long_run of the ancestor reduction oeis-a369228.R1.
theorem OMA.solution : OMA.R_oeis_a369228_R1.H1 := by
  intros
  apply OMA.R_oeis_a369228_R1.long_run <;> first | assumption | omega
