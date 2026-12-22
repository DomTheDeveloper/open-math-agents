import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2

-- Credit: @lennyRug
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
-- σ*(n) = ∏ (1 + p^(v_p n)) = 2n (unitary divisors ↔ subsets of prime factors); each odd prime gives an even factor, so 2^(#odd primes) ∣ 2n.
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R2_H2_R2.H1 := by
  have key (n : ℕ) (hn : 0 < n) : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    have pos : ∀ T ⊆ n.primeFactors, 0 < ∏ p ∈ T, p ^ n.factorization p :=
      fun T hT => prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (hT hp)) _
    have u : ∀ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d ∣ n ∧ d.Coprime (n / d) := by
      simp [Erdos1052.properUnitaryDivisors, Nat.div_self hn]
    have l : ∀ d ∈ insert n (Erdos1052.properUnitaryDivisors n), ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := fun d hd => by
      obtain ⟨⟨k, rfl⟩, c⟩ := u d hd
      have d0 : 0 < d := Nat.pos_of_mul_pos_right hn
      rw [Nat.mul_div_cancel_left _ d0] at c
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self d0.ne', Finsupp.prod, Nat.support_factorization]
      exact prod_congr rfl fun p hp => by rw [Nat.factorization_eq_of_coprime_left c (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hp)]
    rw [prod_one_add, add_comm, ← sum_insert (f := fun d => d) (s := Erdos1052.properUnitaryDivisors n) (by simp [Erdos1052.properUnitaryDivisors])]
    refine sum_nbij' (·.primeFactors) (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d hd => ?_)
      (fun T hT => ?_) (fun d hd => l d hd) (fun T hT => ?_) fun d hd => (l d hd).symm
    · exact mem_powerset.2 (Nat.primeFactors_mono (u d hd).1 hn.ne')
    · rw [mem_powerset] at hT
      have e := (prod_sdiff hT).trans (Nat.prod_factorization_pow_eq_self hn.ne')
      have le := Nat.le_of_dvd hn (Dvd.intro_left _ e)
      simp only [Erdos1052.properUnitaryDivisors, mem_insert, mem_filter, mem_Ico, Dvd.intro_left _ e,
        ← Nat.eq_div_of_mul_eq_left (pos T hT).ne' e, true_and]
      refine (eq_or_lt_of_le le).imp_right fun h => ⟨⟨pos T hT, h⟩, Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
        Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hT hp)) (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hq).1) fun h => (mem_sdiff.1 hq).2 (h ▸ hp)⟩
    · rw [mem_powerset] at hT
      ext q
      simp only [Nat.mem_primeFactors, (pos T hT).ne', ne_eq, not_false_eq_true, and_true]
      refine ⟨fun ⟨hq, hd⟩ => ?_, fun h => ⟨Nat.prime_of_mem_primeFactors (hT h), (dvd_pow_self q
        ((Nat.prime_of_mem_primeFactors (hT h)).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors (hT h))).ne').trans (dvd_prod_of_mem _ h)⟩⟩
      obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (hT hp))).1 (hq.dvd_of_dvd_pow hqp)]
  have P (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← key n h.2, h.1, two_mul]
  intro n h
  have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← P n h, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
      (mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (ne_of_mem_erase hp)).pow).two_dvd).trans
      (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by simp [h.2.ne'])).1 this
  simp [Nat.factorization_mul, h.2.ne', Nat.prime_two.factorization_self] at this
  omega
