import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H1_R1

-- Credit: @shingokmg
-- Write c as the product of p^(v_p c) over its prime factors; powerful means each v_p c ≥ 2.
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H1_R1.H1 := fun c hc h => by
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hc.ne']
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
    Nat.pow_dvd_pow p (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hc.ne').1 (h p hp))
