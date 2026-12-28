import OMAStatements.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Category

namespace OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

variable {C D : Type*} [Category* C] [Category* D]

-- 全忠实函子的源若幂等完备，本质像就对收缩封闭。
private lemma retract_image [IsIdempotentComplete C] {F : C ⥤ D}
    (ff : F.FullyFaithful) : F.essImage.IsStableUnderRetracts := by
  refine ⟨fun r ⟨A, ⟨e⟩⟩ => ?_⟩
  let s := r.trans (Retract.ofIso e.symm)
  have hp : F.map (ff.preimage (s.r ≫ s.i)) = s.r ≫ s.i := ff.map_preimage _
  obtain ⟨B, i, q, hi, hq⟩ := IsIdempotentComplete.idempotents_split A (ff.preimage (s.r ≫ s.i))
    (ff.map_injective (by rw [F.map_comp, hp, assoc, s.retract_assoc]))
  have h : F.map q ≫ F.map i = s.r ≫ s.i := by rw [← F.map_comp, hq, hp]
  refine ⟨B, ⟨⟨F.map i ≫ s.r, s.i ≫ F.map q, ?_, by simp [reassoc_of% h]⟩⟩⟩
  rw [assoc, ← assoc s.r, ← h]
  simp only [assoc, ← F.map_comp, hi, F.map_id, comp_id]

-- 伴随同构将 R 在 Hom 上的作用识别为与余单位预合成。
private lemma test_iff_map {W : D ⥤ C} {R : C ⥤ D} (adj : W ⊣ R) (X Y : C) :
    Function.Bijective (fun f : X ⟶ Y => adj.counit.app X ≫ f) ↔
      Function.Bijective (R.map : (X ⟶ Y) → _) := by
  rw [← (adj.homEquiv (R.obj X) Y).bijective.of_comp_iff']
  simp [Function.comp_def, Adjunction.homEquiv_unit]

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

-- 两个正合函子间的自然变换在生成元上可逆，便在整个厚包络上可逆。
private lemma iso_on_envelope {F H : C ⥤ D} [F.CommShift ℤ] [H.CommShift ℤ]
    [F.IsTriangulated] [H.IsTriangulated] (τ : F ⟶ H) [NatTrans.CommShift τ ℤ]
    (G : ObjectProperty C) [G.Nonempty] (h : ∀ X, G X → IsIso (τ.app X)) :
    ∀ X, G.triangEnvelope X → IsIso (τ.app X) := by
  let P : ObjectProperty C := fun X => IsIso (τ.app X)
  have : P.IsStableUnderRetracts := ⟨fun r hY =>
    MorphismProperty.of_retract (P := .isomorphisms D) (τ.retractArrowApp r) hY⟩
  have : P.Nonempty := ObjectProperty.nonempty_of_prop (P := P) (h _ G.prop_arbitrary)
  have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X (_ : IsIso (τ.app X)) =>
    show IsIso (τ.app (X⟦n⟧)) by rw [τ.app_shift]; infer_instance⟩⟩
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    isIso₂_of_isIso₁₃ (Triangle.homMk (F.mapTriangle.obj T) (H.mapTriangle.obj T)
      (τ.app _) (τ.app _) (τ.app _) (τ.naturality _) (τ.naturality _)
      ((assoc _ _ _).trans ((congrArg _ (τ.shift_app_comm _ _)).trans (τ.naturality_assoc _ _))))
      (F.map_distinguished T hT) (H.map_distinguished T hT) h₁ h₃
  have : P.IsTriangulated := {}
  exact (G.triangEnvelope_le_iff (Q := P)).2 h

-- 若预合成在生成元的所有移位上都是双射，则锥与这些移位左正交。
private lemma shifted_tests (G : ObjectProperty C) {U V : C} (f : U ⟶ V)
    (h : ∀ Y, G Y → ∀ n : ℤ, Function.Bijective (fun g : V ⟶ Y⟦n⟧ => f ≫ g)) :
    (G.shiftClosure ℤ).leftOrthogonal.trW f := by
  obtain ⟨Z, i, δ, ht⟩ := distinguished_cocone_triangle f
  refine ⟨Z, i, δ, ht, fun Y g ⟨A, n, e, hA⟩ => ?_⟩
  have hi : i ≫ g ≫ e.hom = 0 := by
    apply (h A hA n).injective
    simp [reassoc_of% (show f ≫ i = 0 from comp_distTriang_mor_zero₁₂ _ ht)]
  obtain ⟨k, hk⟩ : ∃ k, g ≫ e.hom = δ ≫ k := Triangle.yoneda_exact₃ _ ht _ hi
  let s := (shiftFunctorAdd' C (n - 1) 1 n (by omega)).app A
  obtain ⟨k', hk'⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (k ≫ s.hom)
  obtain ⟨l, rfl⟩ := (h A hA (n - 1)).surjective k'
  rw [← cancel_mono (e.hom ≫ s.hom), zero_comp, reassoc_of% hk, ← hk']
  simp [reassoc_of% (show δ ≫ f⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ ht)]

-- 在左正交子范畴的 Verdier 商中，余单位在生成元上成为同构。
private lemma extend_tests [IsTriangulated C] {F : C ⥤ C}
    [F.CommShift ℤ] [F.IsTriangulated] (τ : F ⟶ 𝟭 C) [NatTrans.CommShift τ ℤ]
    (G : ObjectProperty C) [G.Nonempty]
    (h : ∀ X Y, G X → G Y → ∀ n : ℤ,
      Function.Bijective (fun g : X ⟶ Y⟦n⟧ => τ.app X ≫ g)) :
    ∀ X Y, G.triangEnvelope X → G.triangEnvelope Y →
      Function.Bijective (fun g : X ⟶ Y => τ.app X ≫ g) := by
  intro X Y hX hY
  let P := (G.shiftClosure ℤ).leftOrthogonal
  let Q := P.trW.Q
  have : P.rightOrthogonal.IsStableUnderRetracts := ⟨fun r hY Z g hZ => by
    rw [← cancel_mono r.i, hY (g ≫ r.i) hZ, zero_comp]⟩
  have hY' : P.rightOrthogonal Y := (G.triangEnvelope_le_iff (Q := P.rightOrthogonal)).2
    (fun A hA Z g hZ => hZ g (G.le_shiftClosure A hA)) Y hY
  have hf := iso_on_envelope (Functor.whiskerRight τ Q) G (fun A hA =>
    Localization.inverts Q P.trW (τ.app A) (shifted_tests G _ fun B => h A B hA)) X hX
  apply ((ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated hY' Q _).of_comp_iff' _).mp
  simp only [Function.comp_def, Functor.map_comp]
  exact ((isIso_iff_coyoneda_map_bijective _).mp hf _).comp
    (ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated hY' _ _)

end OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

open OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065

theorem OMA.solution : type_of% @OMA.S_the_categorical_local_langlands_conjecture_of_fargues_and_sc_p_0065.main := by
  intro S A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ split W R _ _ adj ha G _ gen
  rw [← gen] at split ⊢
  cases ha
  constructor
  · intro tests
    -- 全忠实性来自生成元判据的延拓。
    obtain ⟨f⟩ : Nonempty (G.triangEnvelope.ι ⋙ R).FullyFaithful :=
      (Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun X Y =>
        ((test_iff_map adj _ _).1 (extend_tests adj.counit G tests _ _ X.2 Y.2)).comp
          (G.triangEnvelope.fullyFaithfulι.map_bijective X Y)
    refine ⟨⟨f⟩, le_antisymm ?_ ?_⟩
    -- 正合性给出一个包含方向。反向利用全性提升三角形，再用幂等分裂提升收缩。
    · rintro _ ⟨X, hX, ⟨e⟩⟩
      let T := (G.map R).triangEnvelope
      have : (T.inverseImage R).IsStableUnderRetracts :=
        ⟨fun r h => T.prop_of_retract (r.map R) h⟩
      exact T.prop_of_iso e ((G.triangEnvelope_le_iff (Q := T.inverseImage R)).2
        (fun X hX => (G.map R).le_triangEnvelope _ (G.prop_map_obj R hX)) X hX)
    · have := f.full
      have := retract_image f
      rw [← R.essImage_ι_comp G.triangEnvelope]
      refine (G.map R).triangEnvelope_le_iff.2 ?_
      rw [R.essImage_ι_comp]
      exact ObjectProperty.map_monotone G.le_triangEnvelope R
  · rintro ⟨⟨f⟩, _⟩ X Y hX hY n
    apply (test_iff_map adj _ _).2
    exact ((f.map_bijective ⟨X, G.le_triangEnvelope _ hX⟩
      ⟨Y⟦n⟧, G.triangEnvelope.le_shift n Y (G.le_triangEnvelope _ hY)⟩).comp
      G.triangEnvelope.fullyFaithfulι.homEquiv.symm.bijective :)

end
