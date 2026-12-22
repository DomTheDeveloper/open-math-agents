import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1

-- Credit: @dogaozden
-- If d were odd it would divide e; v_2(d) ≤ v_2(2e) = v_2(e) + 1, and v_2(d) ≤ v_2(e) would give d ∣ e via ordProj·ordCompl.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1 := fun d e hd h hn => by
  have e0 : e ≠ 0 := by rintro rfl; simp at hn
  have c := Nat.coprime_ordCompl Nat.prime_two hd
  refine ⟨by_contra fun c => hn ((Nat.prime_two.coprime_iff_not_dvd.2 c).symm.dvd_of_dvd_mul_left h), le_antisymm ?_ (by_contra fun l => hn ?_)⟩
  · have := (padicValNat_dvd_iff_le (p := 2) (by omega : 2 * e ≠ 0)).1 (pow_padicValNat_dvd.trans h)
    rwa [padicValNat.mul (by norm_num) e0, padicValNat.self (by norm_num), add_comm] at this
  · rw [← Nat.ordProj_mul_ordCompl_eq_self d 2, Nat.factorization_def _ Nat.prime_two]
    exact (c.pow_left _).mul_dvd_of_dvd_of_dvd ((pow_dvd_pow 2 (by omega)).trans pow_padicValNat_dvd) (c.symm.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd d 2).trans h))
