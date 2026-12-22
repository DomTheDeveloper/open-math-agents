import OMAReductions.R_oeis_a352968_R2

-- This step is lemma all_primes of the ancestor reduction oeis-a352968.R2.
theorem OMA.solution : OMA.R_oeis_a352968_R2.H1 := by
  intros
  apply OMA.R_oeis_a352968_R2.all_primes <;> first | assumption | omega
