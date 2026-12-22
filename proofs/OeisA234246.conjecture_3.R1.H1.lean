import OMAReductions.R_OeisA234246_conjecture_3_R1

-- This step is lemma witness of the ancestor reduction OeisA234246.conjecture_3.R1.
theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1.H1 := by
  intros
  apply OMA.R_OeisA234246_conjecture_3_R1.witness <;> first | assumption | omega
