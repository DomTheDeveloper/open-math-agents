import OMAReductions.R_arxiv_1908_11300_R1_H1_R1

-- This step is lemma gdl_small of the ancestor reduction arxiv-1908.11300.R1.H1.R1.
theorem OMA.solution : OMA.R_arxiv_1908_11300_R1_H1_R1.H1 := by
  intros
  apply OMA.R_arxiv_1908_11300_R1_H1_R1.gdl_small <;> first | assumption | omega
