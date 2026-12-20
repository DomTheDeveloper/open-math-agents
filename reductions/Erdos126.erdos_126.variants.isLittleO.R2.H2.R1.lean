import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2

-- Credit: @DomTheDeveloper

/-!
# A density criterion for the upper bound in Erdős 126

Think of x as L equally likely tickets. Labels may repeat, so this permits
arbitrary rational weights. Two independent draws succeed when their labels
are distinct and every prime dividing their sum belongs to S.

For n = r + 2, a failure probability strictly below 1 / (n - 1) suffices.
H1 is the finite extraction step. H2 asks for the distributions at each
large scale. It contains no extremal function or product over a candidate set.
The strict threshold matters. With n - 1 equally likely distinct labels and
all sums supported, the failure probability equals 1 / (n - 1).
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1

open Finset

/-- A dense collection of supported pairs contains a fully supported set. -/
def H1 : Prop :=
  ∀ (r L : ℕ) (x : Fin L → ℕ) (S : Finset ℕ),
    r * L ^ 2 < (r + 1) *
      (univ.filter fun p : Fin L × Fin L =>
        x p.1 ≠ x p.2 ∧ (x p.1 + x p.2).primeFactors ⊆ S).card →
    ∃ A : Finset ℕ, A.card = r + 2 ∧
      (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors ⊆ S

/-- Construct a small prime support and a distribution with few failures. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    ∃ (L : ℕ) (x : Fin L → ℕ) (S : Finset ℕ),
      (r + 2) ^ (m * S.card) ≤ 2 ^ (r + 2) ∧
      r * L ^ 2 < (r + 1) *
        (univ.filter fun p : Fin L × Fin L =>
          x p.1 ≠ x p.2 ∧ (x p.1 + x p.2).primeFactors ⊆ S).card

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H2 := by
  intro extract build f hf m hm
  obtain ⟨R, hR⟩ := build m hm
  refine ⟨R + 2, ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
  obtain ⟨L, x, S, budget, dense⟩ := hR r (by omega)
  obtain ⟨A, size, supp⟩ := extract r L x S dense
  have bound : f (r + 2) ≤ S.card := ((hf (r + 2)).1 A size).trans (card_le_card supp)
  exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m bound)) budget

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1
