import OMAReductions.R_oeis_a019434_R1

-- This step is lemma not_prime_of_iter of the ancestor reduction oeis-a019434.R1.
theorem OMA.solution : OMA.R_oeis_a019434_R1.H1 := by
  intros
  apply OMA.R_oeis_a019434_R1.not_prime_of_iter <;> first | assumption | omega
