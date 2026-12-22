import OMAReductions.R_arxiv_2203_16439_R1

-- This step is lemma regular_seed of the ancestor reduction arxiv-2203.16439.R1.
theorem OMA.solution : OMA.R_arxiv_2203_16439_R1.H3 := by
  intros
  apply OMA.R_arxiv_2203_16439_R1.regular_seed <;> first | assumption | omega
