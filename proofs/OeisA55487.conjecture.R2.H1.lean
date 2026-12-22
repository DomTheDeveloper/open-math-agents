import OMAReductions.R_OeisA55487_conjecture_R2

-- This step is lemma of_short_pair of the ancestor reduction OeisA55487.conjecture.R2.
theorem OMA.solution : OMA.R_OeisA55487_conjecture_R2.H1 := by
  intros
  apply OMA.R_OeisA55487_conjecture_R2.of_short_pair <;> first | assumption | omega
