import OMAReductions.R_oeis_a391205_R1_H1_R3_H1_R1

-- Credit: @longvvy
-- This step is lemma leadingHit of the ancestor reduction oeis-a391205.R1.H1.R3.
theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R3_H1_R1.H1 := by
  intros
  apply OMA.R_oeis_a391205_R1_H1_R3.leadingHit <;> first | assumption | omega
