import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R1

-- Credit: @dogaozden
-- All points lie on the line through a fixed base point with a fixed direction vector.
open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R1_H3_R1.H2 := fun c S hS =>
  (collinear_iff_exists_forall_eq_smul_vadd S).2 ⟨EuclideanSpace.single 1 c, EuclideanSpace.single 0 1,
    fun p hp => ⟨p 0, by ext i; fin_cases i <;> simp [hS p hp]⟩⟩
