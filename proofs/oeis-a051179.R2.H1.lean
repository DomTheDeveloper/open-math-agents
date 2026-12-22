import OMAReductions.R_oeis_a051179_R2

-- This step is lemma finite_case of the ancestor reduction oeis-a051179.R2.
theorem OMA.solution : OMA.R_oeis_a051179_R2.H1 := by
  intros
  apply OMA.R_oeis_a051179_R2.finite_case <;> first | assumption | omega
