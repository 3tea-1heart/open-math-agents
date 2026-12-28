import OMAStatements.S_mo_444806

section
open CategoryTheory
open scoped TensorProduct
open OMA.S_mo_444806

namespace OMA.P_mo_444806

lemma gr0 {A : Type*} [Semiring A] [Algebra ℝ A] (f g : Grassmann 0 →ₐ[ℝ] A) : f = g :=
  ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)

lemma map_gr0 {A : Type} [CommRing A] [Algebra ℝ A] (f : Grassmann 0 →ₐ[ℝ] Grassmann 0) :
    Algebra.TensorProduct.map (AlgHom.id ℝ A) f = AlgHom.id ℝ _ := by
  rw [gr0 f (AlgHom.id ℝ _)]; exact Algebra.TensorProduct.map_id

abbrev reduceObj (X : FormalChart false) : FormalChart true :=
  ⟨X.dim, 0, X.weil, fun _ => rfl⟩

lemma parity_eq_id_true (Y : FormalChart true) : Y.parity = AlgHom.id ℝ Y.functions := by
  obtain ⟨d, q, w, h⟩ := Y
  obtain rfl := h rfl
  exact map_gr0 _

noncomputable def chartProj (X : FormalChart false) :
    X.functions →ₐ[ℝ] (reduceObj X).functions :=
  Algebra.TensorProduct.map (AlgHom.id ℝ _) (ExteriorAlgebra.map 0)

noncomputable def chartIncl (X : FormalChart false) :
    (reduceObj X).functions →ₐ[ℝ] X.functions :=
  Algebra.TensorProduct.map (AlgHom.id ℝ _) (ExteriorAlgebra.map 0)

lemma chartProj_comp_chartIncl (X : FormalChart false) :
    (chartProj X).comp (chartIncl X) = AlgHom.id ℝ (reduceObj X).functions := by
  rw [chartProj, chartIncl, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  exact map_gr0 _

lemma chartProj_comp_parity (X : FormalChart false) :
    (chartProj X).comp X.parity = chartProj X := by
  rw [chartProj, FormalChart.parity, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  congr 1
  exact ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp [grassmannParity])

lemma parity_comp_chartIncl (X : FormalChart false) :
    X.parity.comp (chartIncl X) = chartIncl X := by
  rw [chartIncl, FormalChart.parity, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
    gr0 ((grassmannParity _).comp _)]

lemma algHom_comp_chartIncl_chartProj {X : FormalChart false} {q : Bool} {Y : FormalChart q}
    (f : X.functions →ₐ[ℝ] Y.functions) (hf : f.comp X.parity = f) :
    f.comp ((chartIncl X).comp (chartProj X)) = f := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun a => by simp [chartIncl, chartProj])
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_))
  have h : f (1 ⊗ₜ (-ExteriorAlgebra.ι ℝ v)) = f (1 ⊗ₜ ExteriorAlgebra.ι ℝ v) := by
    simpa [FormalChart.parity, grassmannParity] using
      AlgHom.congr_fun hf (1 ⊗ₜ ExteriorAlgebra.ι ℝ v)
  rw [TensorProduct.tmul_neg] at h
  change f (chartIncl X (chartProj X (1 ⊗ₜ ExteriorAlgebra.ι ℝ v))) = f (1 ⊗ₜ ExteriorAlgebra.ι ℝ v)
  rw [(smul_eq_zero.mp ((two_smul ℝ _).trans
      (neg_eq_iff_add_eq_zero.mp ((map_neg f _).symm.trans h)))).resolve_left two_ne_zero,
    show chartProj X (1 ⊗ₜ ExteriorAlgebra.ι ℝ v) = 0 by simp [chartProj]]
  exact (f.comp (chartIncl X)).map_zero'

noncomputable def reduce : FormalChart false ⥤ FormalChart true where
  obj := reduceObj
  map {X Y} f := ⟨(chartProj X).comp (f.val.comp (chartIncl Y)), by simp [parity_eq_id_true]⟩
  map_id X := Subtype.ext (chartProj_comp_chartIncl X)
  map_comp {X Y Z} f g := Subtype.ext (by
    have hpf : ((chartProj X).comp f.val).comp Y.parity = (chartProj X).comp f.val := by
      rw [AlgHom.comp_assoc, ← f.property, ← AlgHom.comp_assoc, chartProj_comp_parity]
    exact congrArg (·.comp (g.val.comp (chartIncl Z))) (algHom_comp_chartIncl_chartProj _ hpf).symm)

lemma reduce_map_openInclusion (X : FormalChart false) (c : OpenChart X.dim) :
    reduce.map (X.openInclusion c) = (reduceObj X).openInclusion c := by
  apply Subtype.ext
  simp only [reduce, chartProj, chartIncl, FormalChart.openInclusion,
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  exact congrArg _ (gr0 _ _)

noncomputable def inclToReduce (X : FormalChart false) :
    X ⟶ includeOrdinary.obj (reduceObj X) :=
  ⟨chartIncl X, (parity_comp_chartIncl X).trans (congrArg (chartIncl X).comp (map_gr0 _)).symm⟩

lemma comp_parity {X : FormalChart false} {Y : FormalChart true} (f : includeOrdinary.obj Y ⟶ X) :
    f.val.comp X.parity = f.val :=
  f.property.symm.trans (congrArg (·.comp f.val) (parity_eq_id_true Y))

noncomputable def adjIncludeReduce : includeOrdinary ⊣ reduce :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun f => ⟨f.val.comp (chartIncl X), by rw [parity_eq_id_true, parity_eq_id_true]; rfl⟩
          invFun := fun (g : Y ⟶ reduceObj X) => ⟨g.val.comp (chartProj X),
            (congrArg (fun x => x.comp (g.val.comp (chartProj X))) (parity_eq_id_true Y)).trans
              (congrArg g.val.comp (chartProj_comp_parity X)).symm⟩
          left_inv := fun f => Subtype.ext (algHom_comp_chartIncl_chartProj f.val (comp_parity f))
          right_inv := fun g => Subtype.ext (congrArg g.val.comp (chartProj_comp_chartIncl X)) }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun f k => Subtype.ext
        (congrArg (·.comp (k.val.comp (chartIncl _)))
          (algHom_comp_chartIncl_chartProj _ (comp_parity f)).symm) }

lemma cocont {p q : Bool} (F : FormalChart p ⥤ FormalChart q)
    (H : ∀ X Z (f : F.obj X ⟶ Z) (U : Set (OpenChart Z.dim)), OpenChart.IsGoodCover U →
      ((Sieve.generate (Presieve.ofArrows (fun _ : U => Z) fun c => Z.openInclusion c.val)).pullback
        f).functorPullback F ∈ chartTopology p X) :
    F.IsCocontinuous (chartTopology p) (chartTopology q) := by
  refine ⟨fun {X S} hS => ?_⟩
  have key : ∀ Z (T : Sieve Z), T ∈ chartTopology q Z → ∀ X (f : F.obj X ⟶ Z),
      (T.pullback f).functorPullback F ∈ chartTopology p X := by
    intro Z T hT
    induction hT with
    | of Z R hR =>
      obtain ⟨U, hU, rfl⟩ := hR
      exact fun X f => H X Z f U hU
    | top Z => exact fun X _ => (chartTopology p).top_mem X
    | pullback Z T _ W g ih =>
      intro X f
      simpa [Sieve.pullback_comp] using ih X (f ≫ g)
    | transitive Z T R _ _ ihT ihR =>
      intro X f
      refine (chartTopology p).transitive (ihT X f) _ fun X' u hu => ?_
      simpa [Sieve.functorPullback_pullback, Sieve.pullback_comp] using ihR hu X' (𝟙 _)
  simpa using key _ S hS X (𝟙 _)

instance : includeOrdinary.IsCocontinuous (chartTopology true) (chartTopology false) :=
  cocont _ fun Y Z f U hU => by
    refine (chartTopology true).superset_covering ?_
      ((chartTopology true).pullback_stable (adjIncludeReduce.homEquiv Y Z f)
        (Precoverage.generate_mem_toGrothendieck
          (R := Presieve.ofArrows _ fun c : U => (reduce.obj Z).openInclusion c.val) ⟨U, hU, rfl⟩))
    rintro Y' u ⟨W, h, g, ⟨c⟩, heq⟩
    refine ⟨_, (adjIncludeReduce.homEquiv Y' Z).symm h, _, ⟨c⟩, ?_⟩
    rw [← Adjunction.homEquiv_naturality_right_symm, reduce_map_openInclusion]
    refine (congrArg _ heq).trans ?_
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]

instance : reduce.IsContinuous (chartTopology false) (chartTopology true) :=
  adjIncludeReduce.isContinuous_of_isCocontinuous _ _

instance : reduce.IsCocontinuous (chartTopology false) (chartTopology true) :=
  cocont _ fun X Z f U hU => by
    obtain ⟨d, q, w, hq⟩ := Z
    obtain rfl := hq rfl
    refine (chartTopology false).superset_covering ?_
      ((chartTopology false).pullback_stable (inclToReduce X ≫ includeOrdinary.map f)
        (Precoverage.generate_mem_toGrothendieck
          (R := Presieve.ofArrows _ fun c : U =>
            (includeOrdinary.obj ⟨d, 0, w, hq⟩).openInclusion c.val) ⟨U, hU, rfl⟩))
    rintro X' u ⟨W, h, g, ⟨c⟩, heq⟩
    refine ⟨_, reduce.map h, _, ⟨c⟩, ?_⟩
    have hf : reduce.map (inclToReduce X ≫ includeOrdinary.map f) = f := Subtype.ext (by
      change (chartProj X).comp (((chartIncl X).comp f.val).comp
        (chartIncl (includeOrdinary.obj ⟨d, 0, w, hq⟩))) = f.val
      rw [show chartIncl (includeOrdinary.obj ⟨d, 0, w, hq⟩) = AlgHom.id ℝ _ from map_gr0 _]
      exact congrArg (·.comp f.val) (chartProj_comp_chartIncl X))
    have h1 := congrArg reduce.map heq
    rw [reduce.map_comp, reduce.map_comp, hf,
      reduce_map_openInclusion (includeOrdinary.obj ⟨d, 0, w, hq⟩) c.val] at h1
    exact h1

noncomputable def discIsoPushforward :
    disc ≅ reduce.sheafPushforwardContinuous (Type 1) (chartTopology false) (chartTopology true) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      ((includeOrdinary.op.ranAdjunction (Type 1)).rightAdjointUniq
        (adjIncludeReduce.op.whiskerLeft (Type 1))) _) ≪≫
    Functor.isoWhiskerLeft
      (reduce.sheafPushforwardContinuous (Type 1) (chartTopology false) (chartTopology true))
      (asIso (sheafificationAdjunction (chartTopology false) (Type 1)).counit)

end OMA.P_mo_444806

theorem OMA.solution : type_of% @OMA.S_mo_444806.main := by
  exact ⟨_, ⟨(OMA.P_mo_444806.reduce.sheafAdjunctionCocontinuous (Type 1) (chartTopology false)
    (chartTopology true)).ofNatIsoLeft OMA.P_mo_444806.discIsoPushforward.symm⟩⟩

end
