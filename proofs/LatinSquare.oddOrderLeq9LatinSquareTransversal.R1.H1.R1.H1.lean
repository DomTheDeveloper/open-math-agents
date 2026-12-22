import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1

-- Credit: @tkaiman
-- This step is lemma orderNine of the ancestor reduction LatinSquare.oddOrderLeq9LatinSquareTransversal.R1.H1.R1.
theorem OMA.solution : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1.H1 := by
  intros
  apply OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1.orderNine <;> first | assumption | omega
