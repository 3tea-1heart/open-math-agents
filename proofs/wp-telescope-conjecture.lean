import OMAStatements.S_wp_telescope_conjecture

/-!
Proof of `wp-telescope-conjecture`: uniqueness and composition law for reflective localizations.
-/

theorem OMA.solution : type_of% @OMA.S_wp_telescope_conjecture.main := by
  intro α le hantisymm LT LK PT PK ⟨hT1, hT2, hT3, hT4, hT5⟩ ⟨hK1, hK2, hK3, hK4, hK5⟩
  refine ⟨?_, ?_⟩
  · constructor
    · intro heq x
      constructor
      · intro hpx
        rw [← hT2 x hpx, heq x]
        exact hK1 x
      · intro hpx
        rw [← hK2 x hpx, ← heq x]
        exact hT1 x
    · intro hiff x
      exact hantisymm _ _
        (hT5 x (LK x) ((hiff (LK x)).mpr (hK1 x)) (hK4 x))
        (hK5 x (LT x) ((hiff (LT x)).mp (hT1 x)) (hT4 x))
  · intro hsub x
    exact hantisymm _ _
      (hK5 (LT x) (LK x) (hK1 x) (hT5 x (LK x) (hsub (LK x) (hK1 x)) (hK4 x)))
      (hK3 x (LT x) (hT4 x))
