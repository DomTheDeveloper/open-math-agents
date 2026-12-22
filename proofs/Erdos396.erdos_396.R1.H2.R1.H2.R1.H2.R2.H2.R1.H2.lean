import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- If B ≥ p then 2B^2 ≥ 2p^2 > p(p + d).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := fun B p d h1 h2 => Nat.lt_of_not_le fun c => by nlinarith [Nat.mul_le_mul c c]
