import OMAReductions.R_mo_479729_R2

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)
-- This step is lemma above_last_row of the ancestor reduction mo-479729.R2.
theorem OMA.solution : OMA.R_mo_479729_R2.H2 := by
  intros
  apply PartitionBoundary.above_last_row <;> first | assumption | omega
