import OMAReductions.R_oeis_a282058_R2

-- This step is lemma small_prime_lifts of the ancestor reduction oeis-a282058.R2.
theorem OMA.solution : OMA.R_oeis_a282058_R2.H2 := by
  intros
  apply OMA.R_oeis_a282058_R2.small_prime_lifts <;> first | assumption | omega
