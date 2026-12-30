import OMAStatements.S_mo_330050

noncomputable section

open CategoryTheory MonoidalCategory Limits OMA.S_mo_330050

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasFiniteLimits C] [HasFiniteColimits C]
  {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b) {r s : Mon C} (x : Bimod r s)

lemma rmod_hom_ext {M N : RMod r} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; congr

lemma relativeTensor_π_act (M : RMod r) :
    (relativeTensorπ x M ▷ s.X) ≫ relativeTensorAct adj x M =
      (α_ _ _ _).hom ≫ (_ ◁ x.actRight) ≫ relativeTensorπ x M := by
  have := (adj s.X).leftAdjoint_preservesColimits.{0, 0}
  exact map_π_preserves_coequalizer_inv_desc (tensorRight s.X) _ _ _ _

lemma rightHom_eq_iff (N : RMod s) {A : C} (g : A ⟶ (ihom x.X).obj N.X) :
    g ≫ rightHomLeft adj x N = g ≫ rightHomRight adj x N ↔
      (((adj x.X).homEquiv _ _).symm g ▷ s.X) ≫ N.act =
        (α_ _ _ _).hom ≫ (_ ◁ x.actRight) ≫ ((adj x.X).homEquiv _ _).symm g := by
  simp only [rightHomLeft, rightHomRight, ← Adjunction.homEquiv_naturality_left,
    Equiv.apply_eq_iff_eq, Functor.flip_obj_map, curriedTensor_map_app]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    Iso.inv_comp_eq]
  rfl

lemma rightHom_act_ι (N : RMod s) :
    (rightHomAct adj x N ▷ x.X) ≫ ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) =
      (α_ _ _ _).hom ≫ (_ ◁ x.actLeft) ≫ ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) :=
  ((adj x.X).homEquiv_naturality_left_symm _ _).symm.trans (by simp [rightHomAct])

def tensorHomEquiv (M : RMod r) (N : RMod s) :
    ((relativeTensor adj x).obj M ⟶ N) ≃ (M ⟶ (rightHom adj x).obj N) where
  toFun (φ : relativeTensorObj adj x M ⟶ N) :=
    ⟨equalizer.lift ((adj x.X).homEquiv _ _ (relativeTensorπ x M ≫ φ.hom)) (by
      rw [rightHom_eq_iff, Equiv.symm_apply_apply, comp_whiskerRight_assoc, ← φ.act_hom]
      exact (reassoc_of% relativeTensor_π_act adj x M) _), by
    apply equalizer.hom_ext
    apply ((adj x.X).homEquiv _ _).symm.injective
    simp only [rightHom, Category.assoc, Adjunction.homEquiv_naturality_left_symm, equalizer.lift_ι,
      Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app, rightHom_act_ι]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    erw [← (adj x.X).homEquiv_naturality_left_symm, equalizer.lift_ι, Equiv.symm_apply_apply]
    exact (coequalizer.condition_assoc ..).trans (Category.assoc ..)⟩
  invFun (θ : M ⟶ rightHomObj adj x N) :=
    ⟨coequalizer.desc (((adj x.X).homEquiv _ _).symm (θ.hom ≫ rightHomι adj x N)) (by
      dsimp only [relativeTensorLeft, relativeTensorRight]
      rw [Adjunction.homEquiv_naturality_left_symm]
      dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
      rw [← comp_whiskerRight_assoc, θ.act_hom, comp_whiskerRight_assoc, rightHom_act_ι,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, Category.assoc]), by
    have := (adj s.X).leftAdjoint_preservesColimits.{0, 0}
    refine (cancel_epi ((tensorRight s.X).map (relativeTensorπ x M))).1 ?_
    dsimp only [relativeTensor, Functor.flip_obj_map, curriedTensor_map_app]
    simp only [reassoc_of% relativeTensor_π_act adj x M, ← comp_whiskerRight_assoc,
      coequalizer.π_desc]
    exact ((rightHom_eq_iff adj x N _).1
      (by rw [Category.assoc, Category.assoc, equalizer.condition])).symm⟩
  left_inv φ := rmod_hom_ext (coequalizer.hom_ext (by simp [rightHomι]))
  right_inv θ := rmod_hom_ext (equalizer.hom_ext (by simp))

theorem OMA.solution : type_of% @OMA.S_mo_330050.main := by
  intro C _ _ _ _ ihom adj r s x
  exact ⟨Adjunction.mkOfHomEquiv
    { homEquiv := tensorHomEquiv adj x
      homEquiv_naturality_left_symm := fun f θ => rmod_hom_ext (coequalizer.hom_ext
        (by
          simp [relativeTensor, CategoryStruct.comp]
          erw [coequalizer.π_desc, coequalizer.π_desc, Category.assoc]
          exact Adjunction.homEquiv_naturality_left_symm ..))
      homEquiv_naturality_right := fun φ g => rmod_hom_ext (equalizer.hom_ext
        (by
          simp [rightHom, CategoryStruct.comp]
          erw [equalizer.lift_ι, equalizer.lift_ι_assoc, ← Category.assoc]
          exact Adjunction.homEquiv_naturality_right ..)) }⟩

end
