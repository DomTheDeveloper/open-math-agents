import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2

-- This step is lemma of_divisor of the ancestor reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.
theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2.H1 := by
  intros
  apply FiveTrial.of_divisor <;> first | assumption | omega
