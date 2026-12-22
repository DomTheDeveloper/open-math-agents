import OMAReductions.R_oeis_a372916_R1

-- Credit: @yxchen-leo
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-- This step is lemma early of the ancestor reduction oeis-a372916.R1.
theorem OMA.solution : OMA.R_oeis_a372916_R1.H1 := by
  intros
  apply OMA.R_oeis_a372916_R1.early <;> first | assumption | omega
