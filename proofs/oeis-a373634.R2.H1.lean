import OMAReductions.R_oeis_a373634_R2

-- This step is lemma square_divisor_tail of the ancestor reduction oeis-a373634.R2.
theorem OMA.solution : OMA.R_oeis_a373634_R2.H1 := by
  intros
  apply PracticalPolygonal.square_divisor_tail <;> first | assumption | omega
