import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2

-- Credit: @dogaozden
-- Legendre's digit-sum formula (sub_one_mul_padicValNat_choose_eq_sub_sum_digits') with v_p(C(2n, n)) ≥ 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2.H2 := fun p n hp h => by
  have : Fact p.Prime := ⟨hp⟩
  have := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at h
  have := Nat.mul_pos (by have := hp.two_le; omega : 0 < p - 1) (one_le_padicValNat_of_dvd (Nat.choose_pos (by omega)).ne' h)
  generalize (p - 1) * _ = x at *
  rw [two_mul]
  omega
