import OMAReductions.R_mo_479729_R1

-- This step is lemma sparse of the ancestor reduction mo-479729.R1.
theorem OMA.solution : OMA.R_mo_479729_R1.H2 := by
  intros
  apply PartitionBoundary.sparse <;> first | assumption | omega
