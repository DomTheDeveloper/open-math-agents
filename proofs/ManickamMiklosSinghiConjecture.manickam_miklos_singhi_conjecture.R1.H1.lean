import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1

-- This step is lemma dvd_case of the ancestor reduction ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.
theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1.H1 := by
  intros
  apply OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1.dvd_case <;> first | assumption | omega
