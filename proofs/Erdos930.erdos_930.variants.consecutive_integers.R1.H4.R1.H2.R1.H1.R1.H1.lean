import OMAReductions.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1

-- This step is lemma finite930 of the ancestor reduction Erdos930.erdos_930.variants.consecutive_integers.R1.H4.R1.H2.R1.H1.R1.
theorem OMA.solution : OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intros
  apply OMA.R_Erdos930_erdos_930_variants_consecutive_integers_R1_H4_R1_H2_R1_H1_R1.finite930 <;> first | assumption | omega
