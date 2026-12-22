import OMAReductions.R_mo_30590_R1

-- This step is lemma ordered_case of the ancestor reduction mo-30590.R1.
theorem OMA.solution : OMA.R_mo_30590_R1.H1 := by
  intros
  apply OMA.R_mo_30590_R1.ordered_case <;> first | assumption | omega
