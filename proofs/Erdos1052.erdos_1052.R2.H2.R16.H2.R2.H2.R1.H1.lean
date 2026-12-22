import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1

-- Fermat: 2^(r-1)(r-1) + 1 ≡ 0 (mod r), so if n ≥ r - 1 that prime equals r, but it exceeds r.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1.H1 := fun r n hr h2 h => Nat.lt_of_not_le fun hn => by
  have := Fact.mk hr
  have d : r ∣ 2 ^ (r - 1) * (r - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast
    rw [ZMod.pow_card_sub_one_eq_one (by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).not.2 fun d => by have := Nat.le_of_dvd two_pos d; omega), Nat.cast_sub hr.one_lt.le]; simp
  have := (Nat.prime_dvd_prime_iff_eq hr (h _ (by omega))).1 d
  have := Nat.mul_le_mul_right (r - 1) (Nat.one_lt_two_pow (n := r - 1) (by omega))
  omega
