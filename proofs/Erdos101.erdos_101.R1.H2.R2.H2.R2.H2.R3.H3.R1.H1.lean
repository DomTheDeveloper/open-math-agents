import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1

-- Credit: @dogaozden
-- All points lie on the line through a fixed base point with a fixed direction vector.
open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1 := fun c S hS =>
  (collinear_iff_exists_forall_eq_smul_vadd S).2 ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 1 1,
    fun p hp => ⟨p 1, by ext i; fin_cases i <;> simp [hS p hp]⟩⟩
