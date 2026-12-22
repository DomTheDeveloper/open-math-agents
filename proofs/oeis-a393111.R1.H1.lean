import OMAReductions.R_oeis_a393111_R1

-- This step is lemma pow_not_pal_of_mod10_zero of the ancestor reduction oeis-a393111.R1.
theorem OMA.solution : OMA.R_oeis_a393111_R1.H1 := by
  intros
  apply OMA.R_oeis_a393111_R1.pow_not_pal_of_mod10_zero <;> first | assumption | omega
