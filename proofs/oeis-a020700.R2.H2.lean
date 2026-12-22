import OMAReductions.R_oeis_a020700_R2

-- primeFactorsList of a product is a permutation of the concatenation (Nat.perm_primeFactorsList_mul).
theorem OMA.solution : OMA.R_oeis_a020700_R2.H2 := fun {a r} ha hr => by
  rw [(Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero three_ne_zero ha.ne_zero) hr.ne').sum_eq, List.sum_append,
    (Nat.perm_primeFactorsList_mul three_ne_zero ha.ne_zero).sum_eq, Nat.primeFactorsList_prime Nat.prime_three, Nat.primeFactorsList_prime ha]
  simp [add_assoc]
