import OMAReductions.R_oeis_a097267_R1

-- This step is lemma prime_bound_of_formula of the ancestor reduction oeis-a097267.R1.
theorem OMA.solution : OMA.R_oeis_a097267_R1.H1 := by
  intros
  apply OMA.R_oeis_a097267_R1.prime_bound_of_formula <;> first | assumption | omega
