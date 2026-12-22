import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1

-- r = 0 gives p ∣ 2, so p = 2; and p ∣ q with r > 0 gives p ∣ 1.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H1 := fun p q r hp h2 h => by
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hq => ?_))⟩
  · subst h0; exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  · rcases r with _ | r
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
    · exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow hq (by omega))).1 (add_comm 1 _ ▸ h)))
