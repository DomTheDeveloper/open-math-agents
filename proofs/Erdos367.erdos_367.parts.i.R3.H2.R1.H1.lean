import OMAReductions.R_Erdos367_erdos_367_parts_i_R3_H2_R1

-- Step Erdos367.erdos_367.parts.i.R3.H2.R1.H1: hypothesis H1 of reduction Erdos367.erdos_367.parts.i.R3.H2.R1
-- Credit: @DomTheDeveloper
-- H1 := ∀ m : ℕ, 1 ≤ m →     Erdos367.B 2 m * (∏ p ∈ m.primeFactors, p) ^ 2 ≤ m ^ 2

/-!
Write `m = ∏ p ^ e p`. Then `B₂(m) * rad(m)^2 = ∏ p ^ (e p + 2)` over the primes with `e p ≥ 2`
times `∏ p ^ 2` over the primes with `e p = 1`, and `m ^ 2 = ∏ p ^ (2 * e p)`. Compare factorwise:
`e + 2 ≤ 2 * e` when `e ≥ 2`, and `p ^ 2 = p ^ (2 * 1)` when `e = 1`.
-/

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1.H1 := by
  intro m hm
  classical
  have hm0 : m ≠ 0 := by omega
  have hB : Erdos367.B 2 m = ∏ p ∈ m.factorization.support,
      (if 2 ≤ m.factorization p then p ^ m.factorization p else 1) := by
    unfold Erdos367.B
    rw [Finset.prod_filter]
  have hrad : (∏ p ∈ m.primeFactors, p) = ∏ p ∈ m.factorization.support, p := by
    rw [Nat.support_factorization]
  have hm2 : m ^ 2 = ∏ p ∈ m.factorization.support, p ^ (2 * m.factorization p) := by
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
    rw [Finsupp.prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hB, hrad, hm2, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hpos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hpm : p ∈ m.primeFactors := by rwa [Nat.support_factorization] at hp
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hpm).one_lt.le
  split_ifs with h
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hp1 (by omega)
  · have h1 : m.factorization p = 1 := by omega
    rw [h1]
    simp
