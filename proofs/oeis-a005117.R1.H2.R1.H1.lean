import OMAReductions.R_oeis_a005117_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c1b8a940500b3ae93bae28a5e503552f261d554/reductions/oeis-a005117.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @perturbedmuffin (parent reduction).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c1b8a940500b3ae93bae28a5e503552f261d554/proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H2.lean (via LTS Wiki)
-- This step is lemma small_7_to_9 of the ancestor reduction oeis-a005117.R1.H2.R1.
theorem OMA.solution : OMA.R_oeis_a005117_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a005117_R1_H2_R1.small_7_to_9 <;> first | assumption | omega
