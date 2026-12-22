import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

-- This step is lemma tripleCollision of the ancestor reduction Arxiv.2607.08366.min_modulus.R2.H2.R1.
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H3 := by
  intros
  apply OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.tripleCollision <;> first | assumption | omega
