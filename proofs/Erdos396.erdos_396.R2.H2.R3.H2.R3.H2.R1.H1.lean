import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1

-- Credit: @weed1231
-- Legendre's digit-sum formula (sub_one_mul_padicValNat_choose_eq_sub_sum_digits'): (p - 1) v_p(C(2n, n)) = 2 S(n) - S(2n).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1.H1 := fun n p hp => by
  have : Fact p.Prime := ⟨hp⟩
  have := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, two_mul]
  refine ⟨fun h => dvd_of_one_le_padicValNat (by grind), fun h => ?_⟩
  have := Nat.mul_pos (by have := hp.two_le; omega : 0 < p - 1) (one_le_padicValNat_of_dvd (Nat.choose_pos (by omega)).ne' h)
  generalize (p - 1) * _ = x at *
  omega
