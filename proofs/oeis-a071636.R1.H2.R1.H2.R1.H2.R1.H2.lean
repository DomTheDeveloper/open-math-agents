import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1

-- This step is lemma exists_block_12_31 of the ancestor reduction oeis-a071636.R1.H2.R1.H2.R1.
theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intros
  apply OMA.R_oeis_a071636_R1_H2_R1_H2_R1.exists_block_12_31 <;> first | assumption | omega
