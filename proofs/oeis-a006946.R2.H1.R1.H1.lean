import OMAReductions.R_oeis_a006946_R2_H1_R1

-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- Credit: @liquidk
-- This step is lemma finite_lower of the ancestor reduction oeis-a006946.R2.H1.R1.
theorem OMA.solution : OMA.R_oeis_a006946_R2_H1_R1.H1 := by
  intros
  apply OddCycleParityScout.finite_lower <;> first | assumption | omega
