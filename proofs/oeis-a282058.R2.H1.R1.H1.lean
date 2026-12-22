import OMAReductions.R_oeis_a282058_R2_H1_R1

-- Credit: @MBimrose
-- This step is lemma mod_five_and_three_subfamily of the ancestor reduction oeis-a282058.R2.H1.R1.
theorem OMA.solution : OMA.R_oeis_a282058_R2_H1_R1.H1 := by
  intros
  apply ThreeSquares.mod_five_and_three_subfamily <;> first | assumption | omega
