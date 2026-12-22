import OMAReductions.R_oeis_a025064_R1_H2_R2

-- Credit: @shtorin
-- This step is lemma rep_three of the ancestor reduction oeis-a025064.R1.
theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R2.H1 := by
  intros
  apply OMA.R_oeis_a025064_R1.rep_three <;> first | assumption | omega
