import OMAReductions.R_OeisA229969_conjecture_5a_R2

-- This step is lemma exception_witness of the ancestor reduction OeisA229969.conjecture_5a.R2.
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5a_R2.H1 := by
  intros
  apply OMA.R_OeisA229969_conjecture_5a_R2.exception_witness <;> first | assumption | omega
