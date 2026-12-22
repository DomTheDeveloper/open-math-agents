import OMAReductions.R_oeis_a373611_R2

-- This step is lemma abundant_progression of the ancestor reduction oeis-a373611.R2.
theorem OMA.solution : OMA.R_oeis_a373611_R2.H2 := by
  intros
  apply PracticalNonagonal.abundant_progression <;> first | assumption | omega
