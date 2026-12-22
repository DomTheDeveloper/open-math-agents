import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R2

-- Credit: @filandra (clone of merged proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2.H2.R2.H2)
-- Base-12 digits: colour the last digit by a 3-colouring of ZMod 12 with no monochromatic 3-term progression (checked by decide), then induct on the number of digits.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R2.H2 := fun k => by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k h =>
    obtain ⟨c, h⟩ := h
    let g : ZMod 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]
    refine ⟨fun a => finProdFinEquiv (c (a / 12), g a), fun a t x y => ?_⟩
    replace x := Prod.mk.inj (finProdFinEquiv.injective x)
    replace y := Prod.mk.inj (finProdFinEquiv.injective y)
    obtain ⟨u, rfl⟩ := (ZMod.natCast_eq_zero_iff t 12).1 ((by decide : ∀ r s : ZMod 12, g r = g (r + s) → g (r + s) = g (r + 2 * s) → s = 0) a t (mod_cast x.2) (mod_cast y.2))
    rw [show (a + 12 * u) / 12 = a / 12 + u by omega] at x y
    rw [show (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u by omega] at y
    exact pow_succ' 12 k ▸ Nat.mul_dvd_mul_left 12 (h _ _ x.1 y.1)
