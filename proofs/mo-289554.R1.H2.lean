import OMAReductions.R_mo_289554_R1

-- This step is lemma infinite_neg of the ancestor reduction mo-289554.R1.
theorem OMA.solution : OMA.R_mo_289554_R1.H2 := by
  intros
  apply OMA.R_mo_289554_R1.infinite_neg <;> first | assumption | omega
