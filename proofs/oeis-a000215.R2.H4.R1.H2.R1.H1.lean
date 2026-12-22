import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R1

-- This step is lemma twentyfour_fails of the ancestor reduction oeis-a000215.R2.H4.R1.
theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a000215_R2_H4_R1.twentyfour_fails <;> first | assumption | omega
