import OMAReductions.R_oeis_a073117_R2_H2_R1

-- Credit: @shingokmg
-- This step is lemma bMono of the ancestor reduction oeis-a073117.R2.
theorem OMA.solution : OMA.R_oeis_a073117_R2_H2_R1.H2 := by
  intros
  apply OMA.R_oeis_a073117_R2.bMono <;> first | assumption | omega
