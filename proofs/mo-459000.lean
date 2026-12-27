import OMAStatements.S_mo_459000

-- Both halves of the recollement are the same abstract statement about two objects with zero product.
open CategoryTheory Limits MonoidalCategory Pretriangulated MonoidalClosed
open scoped CartesianClosed

theorem OMA.solution : type_of% @OMA.S_mo_459000.main := by
  rintro C _ _ _ _ _ _ _ _ _ ⟨X, _, Z, f, g, w⟩ - rfl a t h
  have F {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} : (∃ U : Triangle C, U ∈ distTriang C ∧ U.obj₁ = X ∧ U.obj₂ = Y ∧
      U.obj₃ = Z ∧ HEq U.mor₁ f ∧ HEq U.mor₂ g) → (IsIso f ↔ IsZero Z) ∧ (IsIso g ↔ IsZero X) := by
    rintro ⟨U, h, rfl, rfl, rfl, ⟨⟩, ⟨⟩⟩
    exact ⟨(U.isZero₃_iff_isIso₁ h).symm, (U.isZero₁_iff_isIso₂ h).symm⟩
  have S {A B : C} {P : C → Prop} (h : IsZero (A ⊗ B)) (p : ∀ N, P N ↔ IsZero (B ⟹ N))
      (q : ∀ N, P N → Nonempty (N ≅ A ⟹ N)) :
      (∀ M, P (A ⟹ M) ∧ Nonempty (A ⟹ A ⟹ M ≅ A ⟹ M) ∧ IsZero (B ⟹ A ⟹ M)) ∧
      ∀ N, (P N ↔ ∃ M, Nonempty (N ≅ A ⟹ M)) ∧ ((∃ M, Nonempty (N ≅ A ⟹ M)) ↔ IsZero (B ⟹ N)) := by
    have a M : IsZero (B ⟹ A ⟹ M) := .of_iso ((IsZero.iff_id_eq_zero _).2 (uncurry_injective
      ((cancel_epi (β_ _ _).hom).1 (curry_injective (h.eq_of_src _ _))))) (ihomCurryIso _ _ _).symm
    have j N : (∃ M, Nonempty (N ≅ A ⟹ M)) ↔ IsZero (B ⟹ N) :=
      ⟨fun ⟨M, ⟨i⟩⟩ => (a M).of_iso ((ihom B).mapIso i), fun h => ⟨N, q N ((p N).2 h)⟩⟩
    exact ⟨fun M => ⟨(p _).2 (a M), (q _ ((p _).2 (a M))).map .symm, a M⟩, fun N => ⟨(p N).trans (j N).symm, j N⟩⟩
  have b := (F (t X)).1.1 a
  have c := b.of_iso (β_ Z X)
  have d := (F (t Z)).2.2 c
  have u := S b (fun N => (F (h N)).2) fun N _ => ⟨unitNatIso.app N ≪≫ asIso ((pre f).app N)⟩
  have v := S c (fun N => (F (h N)).1) fun N _ => ⟨unitNatIso.app N ≪≫ (asIso ((pre g).app N)).symm⟩
  exact ⟨b, c, d, (NatIso.isIso_map_iff (BraidedCategory.tensorLeftIsoTensorRight Z) g).1 d,
    ⟨(asIso (Z ◁ g)).symm ≪≫ ρ_ _⟩, u.1, v.1, u.2, v.2⟩
