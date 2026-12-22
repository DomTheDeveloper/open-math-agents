import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1

-- p ∤ q (else p ∣ 1), so q^(p-1) = 1 in ZMod p (ZMod.pow_card_sub_one_eq_one) and q^e = q^(e mod (p-1)).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1.H1 := fun p q e hp _ he h => by
  have := Fact.mk hp
  have hq : (q : ZMod p) ≠ 0 := fun h0 => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_left (dvd_pow ((ZMod.natCast_eq_zero_iff q p).1 h0) he.ne')).1 h))
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  rwa [← Nat.mod_add_div e (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hq, one_pow, mul_one] at h
