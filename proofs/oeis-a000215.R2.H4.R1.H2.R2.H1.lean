import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0d977f83697fb1713cf403339b366f22c52743b/proofs/oeis-a000215.R2.H4.R1.H2.R1.H1.lean (via LTS Wiki)
-- This step is lemma twentyfour_fails of the ancestor reduction oeis-a000215.R2.H4.R1.
theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H2_R2.H1 := by
  intros
  apply OMA.R_oeis_a000215_R2_H4_R1.twentyfour_fails <;> first | assumption | omega
