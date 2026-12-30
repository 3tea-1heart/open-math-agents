import OMAStatements.S_mo_442996

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

theorem OMA.solution : type_of% @OMA.S_mo_442996.main := by
  intro C _ _ _ _ _ _ _ A E G _ ρ _ c
  constructor
  · rintro ⟨hnat, hone, hmul⟩
    -- 在恒等态射上取值，利用自然性恢复所有分量。
    let r : A.X ⟶ E.X := (c A.X (𝟙 A.X)).1
    have hrep (X : C) (a : X ⟶ A.X) : (c X a).1 = a ≫ r := by
      simpa only [Category.comp_id] using hnat X A.X a (𝟙 A.X)
    have hrone : η[A.X] ≫ r = η[E.X] := (hrep _ _).symm.trans hone
    have hrmul : μ[A.X] ≫ r = (r ⊗ₘ r) ≫ μ[E.X] := by
      rw [← hrep]
      simpa only [id_tensorHom_id, Category.id_comp] using hmul A.X A.X (𝟙 A.X) (𝟙 A.X)
    let cl : A ⟶ E := Mon.Hom.mk' r hrone hrmul
    refine ⟨cl, ⟨?_, hrep, ?_⟩, ?_⟩
    · intro g
      exact Mon.Hom.ext' ((c A.X (𝟙 A.X)).2 g)
    · -- 用乘积的各个投影检验不变性。
      let d : E.X ⟶ ∏ᶜ fun _ : G => E.X :=
        Pi.lift (f := fun _ : G => E.X) (fun g => (ρ g).hom - 𝟙 E.X)
      have hd (g : G) : d ≫ Pi.π (fun _ : G => E.X) g = (ρ g).hom - 𝟙 E.X :=
        Pi.lift_π (f := fun _ : G => E.X) (fun k => (ρ k).hom - 𝟙 E.X) g
      have hfix (X : C) (y : X ⟶ E.X) :
          (∀ g : G, y ≫ (ρ g).hom = y) ↔ y ≫ d = 0 := by
        constructor
        · intro hy
          apply Pi.hom_ext
          intro g
          rw [Category.assoc, hd, Preadditive.comp_sub, Category.comp_id, hy, sub_self, zero_comp]
        · intro hy g
          have h := congrArg (fun z => z ≫ Pi.π (fun _ : G => E.X) g) hy
          simpa only [Category.assoc, hd, Preadditive.comp_sub, Category.comp_id,
            zero_comp, sub_eq_zero] using h
      obtain ⟨F, i, s, hF⟩ := distinguished_cocone_triangle₁ d
      obtain ⟨D, q, t, hD⟩ := distinguished_cocone_triangle r
      refine ⟨F, D, i, q, s, t, hF, hD, ?_⟩
      intro X
      constructor
      · -- 通过 i 得到的类都是不变类。满射性使它们都通过 r 分解。
        intro hsurj u
        have hi : i ≫ d = 0 := comp_distTriang_mor_zero₁₂ _ hF
        have hq : r ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hD
        obtain ⟨a, ha⟩ := hsurj ⟨u ≫ i, (hfix X _).mpr (by rw [Category.assoc, hi, comp_zero])⟩
        have he : a ≫ r = u ≫ i := (hrep X a).symm.trans (congrArg Subtype.val ha)
        rw [← Category.assoc, ← he, Category.assoc, hq, comp_zero]
      · -- 先沿纤维三角提升不变类，再沿余纤维三角提升到 A。
        intro hzero y
        obtain ⟨u, hu⟩ : ∃ u : X ⟶ F, y.1 = u ≫ i :=
          Triangle.coyoneda_exact₂ _ hF y.1 ((hfix X _).mp y.2)
        have hy : y.1 ≫ q = 0 := by
          rw [hu, Category.assoc]
          exact hzero u
        obtain ⟨a, ha⟩ : ∃ a : X ⟶ A.X, y.1 = a ≫ r :=
          Triangle.coyoneda_exact₂ _ hD y.1 hy
        exact ⟨a, Subtype.ext ((hrep X a).trans ha.symm)⟩
    · rintro cl' ⟨_, hrep', _⟩
      apply Mon.Hom.ext'
      simpa only [Category.id_comp] using (hrep' A.X (𝟙 A.X)).symm
  · -- 环态射诱导的后合成保持拉回、单位和外积。
    rintro ⟨cl, ⟨_, hrep, _⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro X Y f a
      rw [hrep, hrep, Category.assoc]
    · rw [hrep, IsMonHom.one_hom]
    · intro X Y a b
      rw [hrep, hrep, hrep, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
