import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

-- This step is lemma finite_two_of_common_codes of the ancestor reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3.H2 := by
  intros
  apply BSDCompactH1Torsion.finite_two_of_common_codes <;> first | assumption | omega
