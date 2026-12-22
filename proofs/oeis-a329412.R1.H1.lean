import OMAReductions.R_oeis_a329412_R1

-- Credit: @sashaMSU
-- This step is lemma Ext_two of the ancestor reduction oeis-a329412.R1.
theorem OMA.solution : OMA.R_oeis_a329412_R1.H1 := by
  intros
  apply OMA.R_oeis_a329412_R1.Ext_two <;> first | assumption | omega
