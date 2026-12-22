import OMAReductions.R_mo_478556_R1

-- This step is lemma pell_seed of the ancestor reduction mo-478556.R1.
theorem OMA.solution : OMA.R_mo_478556_R1.H1 := by
  intros
  apply OMA.R_mo_478556_R1.pell_seed <;> first | assumption | omega
