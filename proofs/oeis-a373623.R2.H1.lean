import OMAReductions.R_oeis_a373623_R2

-- Credit: @para1lel
-- This step is lemma historical of the ancestor reduction oeis-a373623.R2.
theorem OMA.solution : OMA.R_oeis_a373623_R2.H1 := by
  intros
  apply OMA.R_oeis_a373623_R2.historical <;> first | assumption | omega
