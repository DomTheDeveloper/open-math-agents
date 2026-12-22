import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

-- Credit: @weed1231
-- 1 + 2^v is a factor of ∏ (1 + p^a) = 2n and is odd, so it divides the odd part n / 2^v, which is therefore > 2^v > v (lemmas of reduction Erdos1052.erdos_1052.R2).
open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.H1 := fun n h => by
  have := Nat.lt_two_pow_self (n := padicValNat 2 n)
  have d := pow_padicValNat_dvd (p := 2) (n := n)
  rcases Nat.eq_zero_or_pos (padicValNat 2 n) with hv | hv
  · simp [hv, h.2]
  have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p)
    (Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_of_one_le_padicValNat hv, h.2.ne'⟩)
  rw [← sum_udiv_eq_prod h.2.ne', (sum_udiv_of_isUnitaryPerfect h).2, Nat.factorization_def n Nat.prime_two] at this
  have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd h.2 d) (by positivity))
    (((Nat.even_pow.2 ⟨even_two, hv.ne'⟩).one_add.coprime_two_right.pow_right (padicValNat 2 n + 1)).dvd_of_dvd_mul_left
      (by rwa [pow_succ', mul_assoc, Nat.mul_div_cancel' d]))
  omega
