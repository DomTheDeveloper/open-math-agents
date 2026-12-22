import OMAReductions.R_OeisA7918_conjecture2_R2_H2_R1_H2_R1

-- This step is lemma large of the ancestor reduction OeisA7918.conjecture2.R2.H2.R1.
theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R2_H2_R1_H2_R1.H1 := by
  intros
  apply OMA.R_OeisA7918_conjecture2_R2_H2_R1.large <;> first | assumption | omega
