import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R3

-- Step WilsonPrime.infinitely_many_wilson_primes.R3.H1: hypothesis H1 of reduction WilsonPrime.infinitely_many_wilson_primes.R3
-- Credit: @DomTheDeveloper
-- H1 := ∀ n : ℕ, 0 < n → n.factorial.Coprime ((2*n+1)^2) → (2*n+1).Prime

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R3.H1 := by
  intro n hn h
  by_contra hp
  obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : 2*n+1 ≠ 1)
  have hle : p ≤ n := by
    obtain ⟨k, hk⟩ := hpd
    have hk1 : k ≠ 1 := by rintro rfl; exact hp (by simpa [hk] using hpp)
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hk2 : k ≠ 2 := by rintro rfl; omega
    have : 3 ≤ k := by omega
    nlinarith [hpp.two_le]
  exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_factorial hpp.pos hle)
    (dvd_pow hpd two_ne_zero))
