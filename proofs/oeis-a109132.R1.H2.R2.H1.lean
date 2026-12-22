import OMAReductions.R_oeis_a109132_R1_H2_R2

-- Credit: @mjkang-estrella
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L6-L11 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L12-L18 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L19-L40 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean#L41-L45 (via LTS Wiki)
-- This step is lemma wilson_family of the ancestor reduction oeis-a109132.R1.H2.R2.
theorem OMA.solution : OMA.R_oeis_a109132_R1_H2_R2.H1 := by
  intros
  apply OMA.R_oeis_a109132_R1_H2_R2.wilson_family <;> first | assumption | omega
