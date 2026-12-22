import OMAReductions.R_oeis_a273045_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/proofs/oeis-a273045.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/193426 (A117769, rotation and sweep)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/265202 (A117770, adapted to nondecreasing digits)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/193426 (A117769, adapted for Fibonacci numbers)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/265202 (A117770, adapted to nondecreasing digits)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/265202 (A117770, adapted to nondecreasing digits)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/193426 (A117769, adapted for Fibonacci numbers)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/265202 (A117770, adapted to nondecreasing digits)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/193426 (A117769, adapted for Fibonacci numbers)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/265202 (A117770, residue pruning and lifting)
-- This step is lemma not_digits_upto_forty of the ancestor reduction oeis-a273045.R1.H2.R1.
theorem OMA.solution : OMA.R_oeis_a273045_R1_H2_R1.H2 := by
  intros
  apply OMA.R_oeis_a273045_R1_H2_R1.not_digits_upto_forty <;> first | assumption | omega
