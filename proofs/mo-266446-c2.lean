import OMAStatements.S_mo_266446_c2

namespace OMA.P_mo_266446_c2

open CategoryTheory OMA.S_mo_266446_c2 Opposite

universe w v u₁ u₂ v₃ u₃ v₄ u₄

section general

variable {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒴 : Type u₄} [Category.{v₄} 𝒴] (R : 𝒳 ⥤ 𝒴)

lemma flat_of_initial (h : ∀ Y, Limits.HasInitial (StructuredArrow Y R)) : AbsolutelyFlat.{w} R := by
  intro Y κ _
  have := h Y
  exact isCardinalFiltered_of_hasTerminal _ κ

lemma solution_of_initial (h : ∀ Y, Limits.HasInitial (StructuredArrow Y R)) :
    SolutionSetCondition.{w} R := by
  intro Y
  have := h Y
  refine ⟨PUnit, fun _ => (⊥_ (StructuredArrow Y R)).right, fun _ => (⊥_ (StructuredArrow Y R)).hom, ?_⟩
  intro X f
  exact ⟨⟨⟩, (Limits.initial.to (StructuredArrow.mk f)).right,
    StructuredArrow.w (Limits.initial.to (StructuredArrow.mk f))⟩

/-- A regular cardinal above a given type. -/
lemma exists_regular (ι : Type w) : ∃ κ : Cardinal.{w}, κ.IsRegular ∧ HasCardinalLT ι κ := by
  refine ⟨Order.succ (max Cardinal.aleph0 (Cardinal.mk ι)),
    Cardinal.isRegular_succ (le_max_left _ _), ?_⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)

/-- Lower bounds of small families in the comma category. -/
lemma lower (hR : AbsolutelyFlat.{w} R) (Y : 𝒴) {ι : Type w} (j : ι → StructuredArrow Y R) :
    ∃ x : StructuredArrow Y R, ∀ i, Nonempty (x ⟶ j i) := by
  obtain ⟨κ, hκ, hι⟩ := exists_regular ι
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := hR Y κ
  exact ⟨(IsCardinalFiltered.max (fun i => op (j i)) hι).unop,
    fun i => ⟨(IsCardinalFiltered.toMax (fun i => op (j i)) hι i).unop⟩⟩

/-- Small families of parallel arrows are equalized in the comma category. -/
lemma equalize (hR : AbsolutelyFlat.{w} R) (Y : 𝒴) {ι : Type w} {x y : StructuredArrow Y R}
    (f : ι → (x ⟶ y)) : ∃ (l : StructuredArrow Y R) (e : l ⟶ x) (b : l ⟶ y), ∀ i, e ≫ f i = b := by
  obtain ⟨κ, hκ, hι⟩ := exists_regular ι
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := hR Y κ
  refine ⟨_, (IsCardinalFiltered.coeqHom (fun i => (f i).op) hι).unop,
    (IsCardinalFiltered.toCoeq (fun i => (f i).op) hι).unop, fun i => ?_⟩
  exact congrArg Quiver.Hom.unop (IsCardinalFiltered.coeq_condition (fun i => (f i).op) hι i)

lemma hasInitial [LocallySmall.{w} 𝒳] [IsIdempotentComplete 𝒳] (hR : AbsolutelyFlat.{w} R)
    (hS : SolutionSetCondition.{w} R) (Y : 𝒴) : Limits.HasInitial (StructuredArrow Y R) := by
  obtain ⟨ι, B, f, hf⟩ := hS Y
  -- a weakly initial object
  obtain ⟨x, hx⟩ := lower R hR Y (fun i => StructuredArrow.mk (f i))
  have weak : ∀ t : StructuredArrow Y R, Nonempty (x ⟶ t) := by
    intro t
    obtain ⟨i, g, hg⟩ := hf t.right t.hom
    exact ⟨(hx i).some ≫ StructuredArrow.homMk g hg⟩
  -- an arrow equalizing all endomorphisms of `x`
  have : Small.{w} (x.right ⟶ x.right) := LocallySmall.hom_small _ _
  have : Small.{w} (x ⟶ x) :=
    small_of_injective (β := (x.right ⟶ x.right)) (f := fun a => a.right)
      (fun a b h => StructuredArrow.hom_ext _ _ h)
  obtain ⟨l, e, b, he⟩ := equalize R hR Y (fun a : Shrink.{w} (x ⟶ x) => (equivShrink _).symm a)
  have he' : ∀ a : x ⟶ x, e ≫ a = e := by
    intro a
    have h1 := he (equivShrink _ a)
    have h2 := he (equivShrink _ (𝟙 x))
    simp only [Equiv.symm_apply_apply, Category.comp_id] at h1 h2
    rw [h1, h2]
  obtain ⟨s⟩ := weak l
  have hp : ∀ a : x ⟶ x, (s ≫ e) ≫ a = s ≫ e := fun a => by rw [Category.assoc, he']
  -- split the idempotent `s ≫ e`
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split x.right (s ≫ e).right
    (congrArg (fun a => a.right) (hp (s ≫ e)))
  let z : StructuredArrow Y R := StructuredArrow.mk (x.hom ≫ R.map r)
  let i' : z ⟶ x := StructuredArrow.homMk i (by
    change (x.hom ≫ R.map r) ≫ R.map i = x.hom
    rw [Category.assoc, ← R.map_comp, hri]
    exact StructuredArrow.w (s ≫ e))
  let r' : x ⟶ z := StructuredArrow.homMk r rfl
  have hir' : i' ≫ r' = 𝟙 z := StructuredArrow.hom_ext _ _ hir
  have hri' : r' ≫ i' = s ≫ e := StructuredArrow.hom_ext _ _ hri
  have uniq : ∀ (t : StructuredArrow Y R) (g h : z ⟶ t), g = h := by
    intro t g h
    obtain ⟨m, c, d, hc⟩ := equalize R hR Y (fun q : ULift.{w} Bool => if q.down then g else h)
    have h1 : c ≫ g = d := by simpa using hc ⟨true⟩
    have h2 : c ≫ h = d := by simpa using hc ⟨false⟩
    obtain ⟨q⟩ := weak m
    have h3 : i' ≫ q ≫ c = 𝟙 z := by
      have h4 := hp (q ≫ c ≫ i')
      rw [← hri'] at h4
      calc i' ≫ q ≫ c = (i' ≫ r') ≫ (i' ≫ q ≫ c) ≫ (i' ≫ r') := by rw [hir']; simp
        _ = i' ≫ ((r' ≫ i') ≫ q ≫ c ≫ i') ≫ r' := by simp only [Category.assoc]
        _ = (i' ≫ r') ≫ (i' ≫ r') := by rw [h4]; simp only [Category.assoc]
        _ = 𝟙 z := by rw [hir']; simp
    calc g = (i' ≫ q ≫ c) ≫ g := by rw [h3]; simp
      _ = (i' ≫ q ≫ c) ≫ h := by simp only [Category.assoc, h1, h2]
      _ = h := by rw [h3]; simp
  exact (Limits.IsInitial.ofUniqueHom (fun t => i' ≫ (weak t).some) (fun t m => uniq t _ _)).hasInitial

/-- The more general adjoint functor theorem. -/
theorem mgaft [LocallySmall.{w} 𝒳] [IsIdempotentComplete 𝒳] :
    R.IsRightAdjoint ↔ AbsolutelyFlat.{w} R ∧ SolutionSetCondition.{w} R := by
  constructor
  · intro h
    have h' : ∀ Y, Limits.HasInitial (StructuredArrow Y R) := fun Y =>
      (mkInitialOfLeftAdjoint R (Adjunction.ofIsRightAdjoint R) Y).hasInitial
    exact ⟨flat_of_initial R h', solution_of_initial R h'⟩
  · rintro ⟨h1, h2⟩
    have := hasInitial R h1 h2
    exact isRightAdjointOfStructuredArrowInitials R

end general

section kan

variable {𝒜 : Type v} [SmallCategory 𝒜] {ℬ : Type u₁} [Category.{v} ℬ]
  (𝒞 : Type u₂) [Category.{v} 𝒞] [Limits.HasColimits 𝒞] (F : 𝒜 ⥤ ℬ)

omit [SmallCategory 𝒜] in
lemma cauchy : IsIdempotentComplete (ℬ ⥤ 𝒞) := by
  rw [← Idempotents.isIdempotentComplete_iff_opposite,
    Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p _
  infer_instance

/-- The pointwise formula: the colimits of `G` over the comma categories `F ↓ b` give an initial object. -/
lemma initial_elements (G : 𝒜 ⥤ 𝒞) : Limits.HasInitial (StructuredArrow G (precomp F 𝒞)) :=
  (F.pointwiseLeftKanExtensionIsUniversal G).hasInitial

lemma hypotheses : IsIdempotentComplete (ℬ ⥤ 𝒞) ∧ AbsolutelyFlat.{w} (precomp F 𝒞) ∧
    SolutionSetCondition.{w} (precomp F 𝒞) :=
  ⟨cauchy 𝒞, flat_of_initial _ (initial_elements 𝒞 F), solution_of_initial _ (initial_elements 𝒞 F)⟩

/-- The Kan extensions, as a corollary of `mgaft` and `hypotheses`. -/
lemma kan (G : 𝒜 ⥤ 𝒞) : F.HasLeftKanExtension G := by
  obtain ⟨h1, h2, h3⟩ := hypotheses.{max u₁ v} 𝒞 F
  have : LocallySmall.{max u₁ v} (ℬ ⥤ 𝒞) := ⟨fun _ _ => inferInstance⟩
  have h : (precomp F 𝒞).IsRightAdjoint := (mgaft.{max u₁ v} (precomp F 𝒞)).2 ⟨h2, h3⟩
  exact (mkInitialOfLeftAdjoint _ (Adjunction.ofIsRightAdjoint (precomp F 𝒞)) G).hasInitial

end kan

end OMA.P_mo_266446_c2

theorem OMA.solution : type_of% @OMA.S_mo_266446_c2.main := by
  refine ⟨?_, ?_⟩
  · intro 𝒳 _ _ _ 𝒴 _ R
    exact OMA.P_mo_266446_c2.mgaft R
  · intro 𝒜 _ ℬ _ 𝒞 _ _ F
    exact ⟨OMA.P_mo_266446_c2.hypotheses 𝒞 F, OMA.P_mo_266446_c2.kan 𝒞 F⟩
