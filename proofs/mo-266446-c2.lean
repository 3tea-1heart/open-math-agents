import OMAStatements.S_mo_266446_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_266446_c2

universe w v u₁ u₂ v₃ u₃ v₄ u₄

private theorem flat_of_right {X : Type u₃} [Category.{v₃} X]
    {Y : Type u₄} [Category.{v₄} Y] (R : X ⥤ Y) [R.IsRightAdjoint] :
    AbsolutelyFlat.{w} R := by
  intro y κ hκ
  letI := isRightAdjoint_iff_hasInitial_structuredArrow.mp
    (inferInstance : R.IsRightAdjoint) y
  exact isCardinalFiltered_of_hasTerminal _ _

private theorem split_structured {X : Type u₃} [Category.{v₃} X]
    [IsIdempotentComplete X] {Y : Type u₄} [Category.{v₄} Y]
    (R : X ⥤ Y) (y : Y) : IsIdempotentComplete (StructuredArrow y R) := by
  constructor
  intro d e he
  have he' : e.right ≫ e.right = e.right := congrArg CommaMorphism.right he
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split d.right e.right he'
  let d' := StructuredArrow.mk (d.hom ≫ R.map r)
  have hw : d.hom ≫ R.map e.right = d.hom := StructuredArrow.w e
  let i' : d' ⟶ d := StructuredArrow.homMk i (by
    change (d.hom ≫ R.map r) ≫ R.map i = d.hom
    rw [Category.assoc, ← R.map_comp, hri, hw])
  let r' : d ⟶ d' := StructuredArrow.homMk r rfl
  exact ⟨d', i', r', StructuredArrow.ext _ _ hir, StructuredArrow.ext _ _ hri⟩

private theorem initial_of_flat {D : Type u₃} [Category.{v₃} D]
    [LocallySmall.{w} D] [IsIdempotentComplete D]
    (hf : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], IsCardinalFiltered Dᵒᵖ κ)
    {ι : Type w} (A : ι → D) (hA : ∀ d, ∃ j, Nonempty (A j ⟶ d)) :
    HasInitial D := by
  classical
  have cone (J : Type w) [SmallCategory J] (F : J ⥤ D) :
      Nonempty (Cone F) := by
    obtain ⟨κ, hκ, hJ⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Arrow Jᵒᵖ)
    letI : Fact κ.IsRegular := ⟨hκ⟩
    letI := hf κ
    exact ⟨(IsCardinalFiltered.cocone F.op hJ).unop⟩
  obtain ⟨c⟩ := cone (Discrete ι) (Discrete.functor A)
  let P := c.pt
  have weak (d : D) : Nonempty (P ⟶ d) := by
    obtain ⟨j, ⟨f⟩⟩ := hA d
    exact ⟨c.π.app ⟨j⟩ ≫ f⟩
  let E := Shrink.{w} (P ⟶ P)
  let a : E → (P ⟶ P) := (equivShrink (P ⟶ P)).symm
  obtain ⟨b⟩ := cone (WalkingParallelFamily E) (parallelFamily a)
  let q : b.pt ⟶ P := b.π.app WalkingParallelFamily.zero
  have fix (x : P ⟶ P) : q ≫ x = q := by
    have hx : q ≫ x = b.π.app WalkingParallelFamily.one := by
      simpa [q, a] using b.w (WalkingParallelFamily.Hom.line (equivShrink (P ⟶ P) x))
    have hi : q ≫ 𝟙 P = b.π.app WalkingParallelFamily.one := by
      simpa [q, a] using b.w (WalkingParallelFamily.Hom.line (equivShrink (P ⟶ P) (𝟙 P)))
    rw [hx, ← hi, Category.comp_id]
  obtain ⟨p⟩ := weak b.pt
  let e := p ≫ q
  have absorb (x : P ⟶ P) : e ≫ x = e := by
    simp only [e, Category.assoc, fix]
  obtain ⟨I, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split P e (absorb e)
  have ie : i ≫ e = i := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
  refine IsInitial.hasInitial (IsInitial.ofUniqueHom (fun d => i ≫ (weak d).some) ?_)
  intro d f
  let g := i ≫ (weak d).some
  letI : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  letI := hf Cardinal.aleph0.{w}
  letI := isFiltered_of_isCardinalFiltered Dᵒᵖ Cardinal.aleph0.{w}
  let h := (IsFiltered.coeqHom f.op g.op).unop
  have hh : h ≫ f = h ≫ g :=
    congrArg Quiver.Hom.unop (IsFiltered.coeq_condition f.op g.op)
  let k := (weak _).some ≫ h
  have hk : i ≫ k = 𝟙 I := by
    have H : i ≫ (k ≫ i) = i := by
      calc
        i ≫ (k ≫ i) = (i ≫ e) ≫ (k ≫ i) := congrArg (fun z => z ≫ (k ≫ i)) ie.symm
        _ = i := by rw [Category.assoc, absorb, ie]
    have H' := congrArg (fun z => z ≫ r) H
    simpa only [Category.assoc, hir, Category.comp_id] using H'
  calc
    f = (i ≫ k) ≫ f := by rw [hk, Category.id_comp]
    _ = (i ≫ k) ≫ g := by simp only [k, Category.assoc, hh]
    _ = g := by rw [hk, Category.id_comp]

theorem OMA.solution : type_of% @OMA.S_mo_266446_c2.main := by
  constructor
  · intro X _ _ _ Y _ R
    constructor
    · intro h
      letI := h
      exact ⟨flat_of_right R, solutionSetCondition_of_isRightAdjoint R⟩
    · rintro ⟨hf, hs⟩
      apply isRightAdjoint_iff_hasInitial_structuredArrow.mpr
      intro y
      obtain ⟨ι, A, f, h⟩ := hs y
      letI := split_structured R y
      exact initial_of_flat (hf y) (fun j => StructuredArrow.mk (f j)) (by
        intro d
        obtain ⟨j, g, hg⟩ := h d.right d.hom
        exact ⟨j, ⟨StructuredArrow.homMk g hg⟩⟩)
  · intro A _ B _ C _ _ F
    letI : IsIdempotentComplete Cᵒᵖ :=
      (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent Cᵒᵖ).mpr
        (fun _ _ _ => inferInstance)
    letI : IsIdempotentComplete C :=
      Idempotents.isIdempotentComplete_of_isIdempotentComplete_opposite inferInstance
    letI : (precomp F C).IsRightAdjoint := (F.lanAdjunction C).isRightAdjoint
    exact ⟨⟨inferInstance, flat_of_right _, solutionSetCondition_of_isRightAdjoint _⟩, fun G => inferInstance⟩
