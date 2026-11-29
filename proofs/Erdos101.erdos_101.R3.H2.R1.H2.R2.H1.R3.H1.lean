import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3

/-! The four-point incidence identity and its point-pencil bound. -/

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H1.R3.H1: the incidence identity
-- and point-pencil bound for four-point lines.
-- Credit: @DomTheDeveloper; structural lemmas from @ubuwaits.
-- The second bound uses that two distinct lines through a point share no other point.

open scoped Classical BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R3.H1 := by
  intro S A hA
  refine ⟨?_, ?_⟩
  · have hcount :
        (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
          ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun L p => p ∈ L)
    rw [← hcount]
    calc
      (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
          ∑ _L ∈ A, 4 :=
        Finset.sum_congr rfl fun L hL =>
          OMA.R_Erdos101_erdos_101_R3_H2_R1.four_points (hA L hL)
      _ = 4 * A.card := by simp [Nat.mul_comm]
  · intro p hp
    exact OMA.R_Erdos101_erdos_101_R3_H2_R1.pencil_bound hA hp
