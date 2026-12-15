-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Words.Patterns.MiXuYangPartiallyRestrictedStackMaximalSortRefutation

/-- The permutation `132` reaches the identity in one pass but fails the proposed form. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hperm : [1, 3, 2].Perm (List.range' 1 3) := by decide +kernel
  have hform := (h 3 (by decide) [1, 3, 2] hperm).mp (by
    refine ⟨?_, ?_⟩
    · decide +kernel
    · intro i hi
      have hi0 : i = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.zero_le i)
      subst i
      decide +kernel)
  rcases hform with ⟨sigma, hsigma, -⟩
  simp at hsigma
