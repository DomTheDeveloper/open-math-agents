import OMAReductions.R_mo_338528_R2

-- Credit: @bigdegenenergy
-- This step is lemma pair_ncard of the ancestor reduction mo-338528.R2.
theorem OMA.solution : OMA.R_mo_338528_R2.H1 := by
  intros
  apply OMA.R_mo_338528_R2.pair_ncard <;> first | assumption | omega
