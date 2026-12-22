import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H4_R1

-- This step is lemma concyclic_bound of the ancestor reduction Erdos1082.erdos_1082.parts.i.R1.
theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H4_R1.H1 := by
  intros
  apply OMA.R_Erdos1082_erdos_1082_parts_i_R1.concyclic_bound <;> first | assumption | omega
