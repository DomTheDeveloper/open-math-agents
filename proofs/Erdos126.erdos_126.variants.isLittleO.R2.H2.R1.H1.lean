import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Associated

-- Credit: @DomTheDeveloper

open Finset SimpleGraph
open scoped Classical
namespace PairSumDensity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e5b8e84a105b31213c6b6432ec058e9b3c9028e/proofs/Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H1.lean#L97-L109 (via LTS Wiki)
private lemma turan_edges {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : ℕ) (hH : H.CliqueFree (r+2)) :
    2 * (r+1) * H.edgeFinset.card ≤ r * (Fintype.card W)^2 := by
  have h1 : (⊤ : SimpleGraph (Fin (r+2))).Free H := by
    rw [← cliqueFree_iff_top_free]; simpa using hH
  have h2 := card_edgeFinset_le_extremalNumber h1
  rw [extremalNumber_top] at h2
  have h3 := @mul_card_edgeFinset_turanGraph_le (Fintype.card W) (r+1)
  simp only [Nat.add_sub_cancel] at h3
  have h4 : Fintype.card (Fin (r + 2)) - 1 = r + 1 := by simp
  rw [h4] at h2
  calc 2 * (r+1) * H.edgeFinset.card
      ≤ 2 * (r+1) * (turanGraph (Fintype.card W) (r+1)).edgeFinset.card := Nat.mul_le_mul_left _ h2
    _ ≤ r * (Fintype.card W)^2 := h3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e5b8e84a105b31213c6b6432ec058e9b3c9028e/reductions/Erdos126.erdos_126.variants.isLittleO.R1.H2.R2.lean#L152-L159 (via LTS Wiki)
private theorem supportsProduct {members support : Finset ℕ}
    (edges : ∀ left ∈ members, ∀ right ∈ members, left ≠ right → (left + right).primeFactors ⊆ support) :
    (∏ pair ∈ members.offDiag, (pair.1 + pair.2)).primeFactors ⊆ support := by
  intro prime member
  obtain ⟨prim, dvd, _⟩ := Nat.mem_primeFactors.mp member
  obtain ⟨pair, inside, factor⟩ := (prim.prime.dvd_finsetProd_iff _).mp dvd
  obtain ⟨first, second, different⟩ := mem_offDiag.mp inside
  exact edges _ first _ second different (Nat.mem_primeFactors.mpr ⟨prim, factor, by omega⟩)

end PairSumDensity

open PairSumDensity

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2_H2_R1.H1 := by
  intro r L x S dense
  let G : SimpleGraph (Fin L) :=
    { Adj := fun i j => x i ≠ x j ∧ (x i + x j).primeFactors ⊆ S
      symm := ⟨fun i j h => ⟨Ne.symm h.1, by rw [Nat.add_comm]; exact h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun i j =>
    inferInstanceAs (Decidable (x i ≠ x j ∧ (x i + x j).primeFactors ⊆ S))
  have existsClique : ∃ t, G.IsNClique (r + 2) t := by
    by_contra! hf
    have upper := turan_edges G r hf
    rw [Fintype.card_fin, mul_comm 2 (r + 1), mul_assoc, G.two_mul_card_edgeFinset] at upper
    exact (not_lt_of_ge upper) dense
  obtain ⟨t, ht⟩ := existsClique
  have hinj : Set.InjOn x (↑t : Set (Fin L)) := by
    intro i hi j hj eq
    by_contra ne
    exact (ht.isClique hi hj ne).1 eq
  refine ⟨t.image x, (card_image_iff.mpr hinj).trans ht.card_eq, supportsProduct ?_⟩
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  exact (ht.isClique hi hj (fun e => hab (congrArg x e))).2
