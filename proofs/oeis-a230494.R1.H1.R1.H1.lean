import OMAReductions.R_oeis_a230494_R1_H1_R1

-- This step is lemma small_quartic of the ancestor reduction oeis-a230494.R1.H1.R1.
theorem OMA.solution : OMA.R_oeis_a230494_R1_H1_R1.H1 := by
  intros
  apply OMA.R_oeis_a230494_R1_H1_R1.small_quartic <;> first | assumption | omega
