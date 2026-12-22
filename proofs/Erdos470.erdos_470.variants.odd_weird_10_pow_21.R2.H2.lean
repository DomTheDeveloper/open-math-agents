import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2

-- This step is lemma pp_of_dvd of the ancestor reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R2.
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2.H2 := by
  intros
  apply OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2.pp_of_dvd <;> first | assumption | omega
