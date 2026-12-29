import OMAStatements.S_mo_12667

open OMA.S_mo_12667

theorem OMA.solution : type_of% @OMA.S_mo_12667.main := by
  intro V adj hirr hsym
  refine ⟨?_, ?_⟩
  · intro u v
    constructor
    · intro ⟨huv, hnot⟩
      exact Classical.byContradiction (fun h => hnot ⟨huv, h⟩)
    · intro h
      refine ⟨fun heq => by subst heq; exact hirr u h, ?_⟩
      intro ⟨_, hna⟩
      exact hna h
  · intro x y hfar u v
    by_cases huv : u = v
    · exact Or.inl huv
    · by_cases hna : ¬ adj u v
      · exact Or.inr ⟨v, ⟨huv, hna⟩, Or.inl rfl⟩
      · have hadj : adj u v := Classical.not_not.mp hna
        by_cases h1 : (u ≠ x ∧ ¬ adj u x) ∧ (v ≠ x ∧ ¬ adj v x)
        · exact Or.inr ⟨x, h1.1, Or.inr ⟨v, ⟨h1.2.1.symm, fun h => h1.2.2 (hsym _ _ h)⟩, rfl⟩⟩
        · by_cases h2 : (u ≠ y ∧ ¬ adj u y) ∧ (v ≠ y ∧ ¬ adj v y)
          · exact Or.inr ⟨y, h2.1, Or.inr ⟨v, ⟨h2.2.1.symm, fun h => h2.2.2 (hsym _ _ h)⟩, rfl⟩⟩
          · have hx_near : DistLe adj 1 x u ∨ DistLe adj 1 x v := by
              by_cases hu1 : u = x ∨ adj u x
              · exact Or.inl (hu1.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨u, hsym _ _ h, rfl⟩))
              · by_cases hv1 : v = x ∨ adj v x
                · exact Or.inr (hv1.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨v, hsym _ _ h, rfl⟩))
                · exfalso
                  apply h1
                  exact ⟨⟨fun h => hu1 (Or.inl h), fun h => hu1 (Or.inr h)⟩,
                         ⟨fun h => hv1 (Or.inl h), fun h => hv1 (Or.inr h)⟩⟩
            have hy_near : DistLe adj 1 u y ∨ DistLe adj 1 v y := by
              by_cases hu2 : u = y ∨ adj u y
              · exact Or.inl (hu2.elim Or.inl (fun h => Or.inr ⟨y, h, rfl⟩))
              · by_cases hv2 : v = y ∨ adj v y
                · exact Or.inr (hv2.elim Or.inl (fun h => Or.inr ⟨y, h, rfl⟩))
                · exfalso
                  apply h2
                  exact ⟨⟨fun h => hu2 (Or.inl h), fun h => hu2 (Or.inr h)⟩,
                         ⟨fun h => hv2 (Or.inl h), fun h => hv2 (Or.inr h)⟩⟩
            have step1 : ∀ a b c, DistLe adj 1 a b → DistLe adj 1 b c → DistLe adj 3 a c := by
              intro a b c hab hbc
              rcases hab with rfl | ⟨w, haw, rfl⟩
              · rcases hbc with rfl | ⟨z, hbz, rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨z, hbz, Or.inl rfl⟩
              · rcases hbc with rfl | ⟨z, hbz, rfl⟩
                · exact Or.inr ⟨w, haw, Or.inl rfl⟩
                · exact Or.inr ⟨w, haw, Or.inr ⟨z, hbz, Or.inl rfl⟩⟩
            have step2 : ∀ a b c d, DistLe adj 1 a b → adj b c → DistLe adj 1 c d → DistLe adj 3 a d := by
              intro a b c d hab hbc hcd
              rcases hab with rfl | ⟨w, haw, rfl⟩
              · rcases hcd with rfl | ⟨z, hcz, rfl⟩
                · exact Or.inr ⟨c, hbc, Or.inl rfl⟩
                · exact Or.inr ⟨c, hbc, Or.inr ⟨z, hcz, Or.inl rfl⟩⟩
              · rcases hcd with rfl | ⟨z, hcz, rfl⟩
                · exact Or.inr ⟨w, haw, Or.inr ⟨c, hbc, Or.inl rfl⟩⟩
                · exact Or.inr ⟨w, haw, Or.inr ⟨c, hbc, Or.inr ⟨z, hcz, rfl⟩⟩⟩
            exfalso
            apply hfar
            rcases hx_near with hxu | hxv <;> rcases hy_near with huy | hvy
            · exact step1 x u y hxu huy
            · exact step2 x u v y hxu hadj hvy
            · exact step2 x v u y hxv (hsym _ _ hadj) huy
            · exact step1 x v y hxv hvy
