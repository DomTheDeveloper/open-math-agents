import OMAReductions.R_mse_3336724_R1

-- Step mse-3336724.R1.H1: hypothesis H1 of reduction mse-3336724.R1
-- Credit: @DomTheDeveloper
-- H1 := ∀ n e : ℕ, Squarefree n → (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 3 ∧ p - 1 ∣ e) → 3 ^ e ≡ 1 [MOD n]

theorem OMA.solution : OMA.R_mse_3336724_R1.H1 := by
  intro n e hn h
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))]
  rw [← Nat.prod_primeFactors_of_squarefree hn]
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨h3, ⟨c, hc⟩⟩ := h p hpp (Nat.dvd_of_mem_primeFactors hp)
    have hcop : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hpp).2 (Ne.symm h3)
    have hf : 3 ^ (p - 1) ≡ 1 [MOD p] := by
      have := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hpp] at this
    have : 3 ^ e ≡ 1 [MOD p] := by
      rw [hc, pow_mul]; simpa using hf.pow c
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).1 this.symm
