import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1

-- Credit: @MatEE404
-- This step is lemma window of the ancestor reduction oeis-a339624.R1.H2.R1.H1.R1.H1.R1.
theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intros
  apply OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1.window <;> first | assumption | omega
