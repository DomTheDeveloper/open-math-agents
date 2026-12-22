import OMAReductions.R_oeis_a006960_R1_H2_R1

-- Credit: @TheBeems
-- This step is lemma early of the ancestor reduction oeis-a006960.R1.
theorem OMA.solution : OMA.R_oeis_a006960_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a006960_R1.early <;> first | assumption | omega
