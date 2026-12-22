import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2

-- Credit: @azmiozgen
-- If d were odd it would divide e; v_2(d) ≤ v_2(2e) = v_2(e) + 1, and v_2(d) ≤ v_2(e) would give d ∣ e via ordProj·ordCompl.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2.H1 := fun d r hd h hn => by
  have r0 : r ≠ 0 := by rintro rfl; simp at hn
  have c := Nat.coprime_ordCompl Nat.prime_two hd
  refine ⟨by_contra fun c => hn ((Nat.prime_two.coprime_iff_not_dvd.2 c).symm.dvd_of_dvd_mul_left h), le_antisymm ?_ (by_contra fun l => hn ?_)⟩
  · have := (padicValNat_dvd_iff_le (p := 2) (by omega : 2 * r ≠ 0)).1 (pow_padicValNat_dvd.trans h)
    rwa [padicValNat.mul (by norm_num) r0, padicValNat.self (by norm_num), add_comm] at this
  · rw [← Nat.ordProj_mul_ordCompl_eq_self d 2, Nat.factorization_def _ Nat.prime_two]
    exact (c.pow_left _).mul_dvd_of_dvd_of_dvd ((pow_dvd_pow 2 (by omega)).trans pow_padicValNat_dvd) (c.symm.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd d 2).trans h))
