import OMAReductions.R_oeis_a219930_R2

-- Credit: @zianyan233
-- This step is lemma odd_multiples of the ancestor reduction oeis-a219930.R2.
theorem OMA.solution : OMA.R_oeis_a219930_R2.H2 := by
  intros
  apply OMA.TotientLeft.odd_multiples <;> first | assumption | omega
