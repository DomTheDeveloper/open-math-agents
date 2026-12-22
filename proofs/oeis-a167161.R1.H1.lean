import OMAReductions.R_oeis_a167161_R1

-- Credit: @RGerhardt-Pressmind
-- Each step permutes positions, so every arrangement is injective; position i is fixed from step i on, so a i = arr (max i j) i.
open OMA.S_oeis_a167161 in
theorem OMA.solution : OMA.R_oeis_a167161_R1.H1 := fun i j h => by
  have inj (n) : Function.Injective (arr n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih => intro x y h; simp only [arr, step] at h; split_ifs at h <;> have := ih h <;> omega
  have fix (i n) (hin : i ≤ n) : arr n i = a i := by
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih => simpa [arr, step, hn] using ih
  exact inj (max i j) (by rw [fix i _ (le_max_left i j), fix j _ (le_max_right i j)]; exact h)
