import OMAReductions.R_OeisA230507_conjecture_1_R2

-- This step is lemma pos_of_ordered_triple of the ancestor reduction OeisA230507.conjecture_1.R2.
theorem OMA.solution : OMA.R_OeisA230507_conjecture_1_R2.H1 := by
  intros
  apply OMA.R_OeisA230507_conjecture_1_R2.pos_of_ordered_triple <;> first | assumption | omega
