import OMAStatements.S_mo_488825

section

open CategoryTheory Category Functor OMA.S_mo_488825

universe v₁ v₂ u₁ u₂

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

private lemma lc (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S) {x : p.Fiber R} {z : p.Fiber S}
    (u : x ⟶ (reindexing p f).obj z) : p.IsHomLift f (u.1 ≫ IsPreFibered.pullbackMap z.2 f) := by
  dsimp [reindexing] at u ⊢
  have := u.2
  infer_instance

private lemma rext (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S) {x : p.Fiber R} {z : p.Fiber S}
    {v w : x ⟶ (reindexing p f).obj z}
    (h : v.1 ≫ IsPreFibered.pullbackMap z.2 f = w.1 ≫ IsPreFibered.pullbackMap z.2 f) : v = w := by
  dsimp [reindexing] at v w h ⊢
  have := v.2
  have := w.2
  exact Subtype.ext (IsCartesian.ext p f (IsPreFibered.pullbackMap z.2 f) _ _ h)

private lemma homEquiv_fac (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S)
    {L : p.Fiber R ⥤ p.Fiber S} (adj : L ⊣ reindexing p f) {x : p.Fiber R} {z : p.Fiber S}
    (χ : L.obj x ⟶ z) :
    (adj.homEquiv x z χ).1 ≫ IsPreFibered.pullbackMap z.2 f =
      ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) ≫ χ.1 := by
  rw [adj.homEquiv_unit]
  change (_ ≫ ((reindexing p f).map χ).1) ≫ _ = _
  dsimp [reindexing]
  simp

private lemma adjUnitCocartesian (p : 𝒳 ⥤ 𝒮) [p.IsFibered] {R S : 𝒮} (f : R ⟶ S)
    {L : p.Fiber R ⥤ p.Fiber S} (adj : L ⊣ reindexing p f) (x : p.Fiber R) :
    p.IsCocartesian f ((adj.unit.app x).1 ≫ IsPreFibered.pullbackMap (L.obj x).2 f) := by
  refine { toIsHomLift := lc p f (adj.unit.app x), universal_property := fun {b} ψ _ => ?_ }
  let z : p.Fiber S := ⟨b, IsHomLift.codomain_eq p f ψ⟩
  let u : x ⟶ (reindexing p f).obj z :=
    ⟨IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) ψ,
      IsCartesian.map_isHomLift p f (IsPreFibered.pullbackMap z.2 f) ψ⟩
  have k := IsCartesian.fac p f (IsPreFibered.pullbackMap z.2 f) ψ
  refine ⟨((adj.homEquiv x z).symm u).1, ⟨((adj.homEquiv x z).symm u).2,
    (homEquiv_fac p f adj _).symm.trans ?_⟩, fun τ ⟨h, e⟩ => ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact k
  · have : adj.homEquiv x z ⟨τ, h⟩ = u :=
      rext p f ((homEquiv_fac p f adj _).trans (e.trans k.symm))
    exact congrArg Subtype.val ((adj.homEquiv x z).eq_symm_apply.2 this)

theorem OMA.solution : type_of% @OMA.S_mo_488825.main :=
  by
  refine ⟨fun p _ _ _ f => ⟨fun ⟨L, ⟨adj⟩⟩ x => ⟨_, _, adjUnitCocartesian p f adj x⟩,
      fun h => ?_⟩,
    fun p _ _ _ _ _ f _ f' g' hsq _ _ adj adj' => ?_,
    fun p _ _ _ f => ⟨fun _ => inferInstance, fun ⟨L, ⟨adj⟩⟩ => ⟨L.unop, ⟨adj.unop⟩⟩⟩,
    fun p _ _ _ _ _ _ _ _ _ hpb _ _ adj adj' => ?_⟩
  · choose y φ hφ using h
    have := hφ
    exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (F_obj := y) (G := reindexing p f) (fun x z =>
      { toFun := fun g =>
          have := g.2
          ⟨IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ g.1),
            IsCartesian.map_isHomLift p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ g.1)⟩
        invFun := fun u =>
          have := lc p f u
          ⟨IsCocartesian.map p f (φ x) (u.1 ≫ IsPreFibered.pullbackMap z.2 f), inferInstance⟩
        left_inv := fun g => by
          have := g.2
          apply Subtype.ext
          change IsCocartesian.map p f (φ x) (IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f)
            (φ x ≫ g.1) ≫ IsPreFibered.pullbackMap z.2 f) = g.1
          apply IsCocartesian.ext p f (φ x)
          simp
        right_inv := fun u => by
          have := lc p f u
          apply rext p f
          change IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫
            IsCocartesian.map p f (φ x) (u.1 ≫ IsPreFibered.pullbackMap z.2 f)) ≫ _ = _
          simp })
      fun x z z' g w => rext p f (by
        have := g.2
        have := w.2
        change IsCartesian.map p f (IsPreFibered.pullbackMap z'.2 f) (φ x ≫ w.1 ≫ g.1) ≫ _ =
          (IsCartesian.map p f (IsPreFibered.pullbackMap z.2 f) (φ x ≫ w.1) ≫
            ((reindexing p f).map g).1) ≫ _
        dsimp [reindexing]
        simp)⟩⟩
  · rw [NatTrans.isIso_iff_isIso_app]
    refine forall_congr' fun x => ?_
    obtain ⟨φ, _, e⟩ : ∃ φ : ((reindexing p g').obj x).1 ⟶ _, p.IsCocartesian f' φ ∧
        φ ≫ ((beckChevalleySum p hsq adj adj').app x).1 = pulledBackCocartesianArrow p hsq adj x :=
      ⟨_, adjUnitCocartesian p f' adj' _, (homEquiv_fac p f' adj' _).symm.trans (by
        dsimp only [beckChevalleySum]
        erw [Equiv.apply_symm_apply]
        exact assoc _ _ _)⟩
    rw [← e]
    generalize (beckChevalleySum p hsq adj adj').app x = τ
    have := τ.2
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have : IsIso τ.1 := (Fiber.fiberInclusion.mapIso (asIso τ)).isIso_hom
      have : p.IsHomLift (𝟙 _) (asIso τ.1).hom := τ.2
      exact IsCocartesian.of_comp_iso p f' φ (asIso τ.1)
    · have : IsIso τ.1 := by
        rw [IsCocartesian.map_uniq p f' φ (φ ≫ τ.1) τ.1 rfl]
        exact (IsCocartesian.codomainUniqueUpToIso p f' φ _).isIso_hom
      exact ⟨⟨⟨inv τ.1, inferInstance⟩, Fiber.hom_ext (IsIso.hom_inv_id _),
        Fiber.hom_ext (IsIso.inv_hom_id _)⟩⟩
  · have happ x : (beckChevalleyOpSum p hpb.w adj.op adj'.op).app (Opposite.op x) =
        ((beckChevalleyProd p hpb.w adj adj').app x).op := rfl
    simp only [NatTrans.isIso_iff_isIso_app, Opposite.op_surjective.forall, happ, isIso_op_iff]

end
