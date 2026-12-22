import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1

-- This step is lemma no_cubic_factor_of_large_odd of the ancestor reduction OeisA115257.conjecture.R1.H2.R1.H2.R1.H1.R1.
theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intros
  apply OMA.A115257Cubic.ParentLemmas.no_cubic_factor_of_large_odd <;> first | assumption | omega
