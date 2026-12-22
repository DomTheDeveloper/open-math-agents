import OMAReductions.R_oeis_a284027_R2_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L14-L16 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L18-L22 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L24-L31 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L33-L37 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L39-L42 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L44-L47 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L49-L53 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L55-L64 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L66-L68 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L70-L108 (via LTS Wiki)
-- Credit: @MatEE404
-- This step is lemma support_from_core of the ancestor reduction oeis-a284027.R2.
theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1_H2_R1.H1 := by
  intros
  apply OMA.R_oeis_a284027_R2.support_from_core <;> first | assumption | omega
