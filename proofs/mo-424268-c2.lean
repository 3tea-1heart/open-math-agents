import OMAStatements.S_mo_424268_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_424268_c2

namespace OMA.P_mo_424268_c2

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- A homotopy factoring through a zero complex is killed. -/
lemma kill (H : HorizontalComposition V) {X A Z : CochainComplex V ℤ} (hZ : ∀ i, IsZero (Z.X i))
    (a : A ⟶ Z) (b : Z ⟶ A) (α : Homotopy (0 : X ⟶ A) 0) :
    (H.hcomp α (Homotopy.refl (a ≫ b))).hom = 0 := by
  have h1 : H.hcomp α (Homotopy.refl a) = Homotopy.refl _ := by
    ext i j
    exact (hZ j).eq_of_tgt _ _
  rw [← H.hcomp_refl a b, ← H.assoc, h1, H.hcomp_refl]
  rfl

/-- If the identity of `A` is homotopic to a map through a zero complex, closed 2-cells into `A`
vanish. -/
lemma vanish (H : HorizontalComposition V) {X A Z : CochainComplex V ℤ}
    (hZ : ∀ i, IsZero (Z.X i)) (a : A ⟶ Z) (b : Z ⟶ A) (β : Homotopy (𝟙 A) (a ≫ b))
    (α : Homotopy (0 : X ⟶ A) 0) : α.hom = 0 := by
  have h1 := H.interchange α (Homotopy.refl 0) (Homotopy.refl (𝟙 A)) β
  have h2 := H.interchange (Homotopy.refl 0) α β (Homotopy.refl (a ≫ b))
  have e1 : α.trans (Homotopy.refl 0) = (Homotopy.refl 0).trans α := by
    ext i j; simp [Homotopy.trans]
  have e2 : (Homotopy.refl (𝟙 A)).trans β = β.trans (Homotopy.refl (a ≫ b)) := by
    ext i j; simp [Homotopy.trans]
  rw [e1, e2, h2] at h1
  have h3 := congrArg Homotopy.hom h1
  change (H.hcomp (Homotopy.refl 0) β).hom + (H.hcomp α (Homotopy.refl (a ≫ b))).hom =
    (H.hcomp α (Homotopy.refl (𝟙 A))).hom + (H.hcomp (Homotopy.refl 0) β).hom at h3
  rw [H.hcomp_id, kill H hZ, add_zero] at h3
  exact left_eq_add.mp (h3.trans (add_comm _ _))

lemma rel01 : (ComplexShape.up ℤ).Rel 0 1 := by simp

variable [HasZeroObject V]

open scoped ZeroObject

/-- The contractible complex `M ⟶ M` in degrees `0` and `1`. -/
noncomputable abbrev D (M : V) : CochainComplex V ℤ := HomologicalComplex.double (𝟙 M) rel01

/-- The contraction. -/
noncomputable def con (M : V) (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) :
    (D M).X i ⟶ (D M).X j :=
  if h : i = 1 ∧ j = 0 then
    eqToHom (by rw [h.1]) ≫ (HomologicalComplex.doubleXIso₁ (𝟙 M) rel01 (by simp)).hom ≫
      (HomologicalComplex.doubleXIso₀ (𝟙 M) rel01).inv ≫ eqToHom (by rw [h.2])
  else 0

lemma con_eq (M : V) : Homotopy.nullHomotopicMap' (con M) = 𝟙 (D M) := by
  apply HomologicalComplex.from_double_hom_ext (hi₀₁ := rel01)
  · rw [Homotopy.nullHomotopicMap'_f (k₂ := -1) (k₁ := 0) (k₀ := 1) (by simp) (by simp)]
    simp [con, HomologicalComplex.double_d]
  · rw [Homotopy.nullHomotopicMap'_f (k₂ := 0) (k₁ := 1) (k₀ := 2) (by simp) (by simp)]
    simp [con, HomologicalComplex.double_d]

/-- The complex `M` in degree `2`. -/
noncomputable abbrev E (M : V) : CochainComplex V ℤ :=
  (HomologicalComplex.single V (ComplexShape.up ℤ) 2).obj M

/-- A closed family of degree `-1`. -/
noncomputable def al (M : V) (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) :
    (E M).X i ⟶ (D M).X j :=
  if h : i = 2 ∧ j = 1 then
    eqToHom (by rw [h.1]) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2 M).hom ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 M) rel01 (by simp)).inv ≫ eqToHom (by rw [h.2])
  else 0

lemma al_eq (M : V) : Homotopy.nullHomotopicMap' (al M) = 0 := by
  apply HomologicalComplex.to_double_hom_ext (hi₀₁ := rel01)
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _

lemma isZero_of (H : HorizontalComposition V) (M : V) : IsZero M := by
  have h := vanish H (X := E M) (A := D M) (Z := 0)
    (fun i => (HomologicalComplex.eval V (ComplexShape.up ℤ) i).map_isZero (isZero_zero _))
    0 0 ((Homotopy.ofEq (con_eq M).symm).trans
      ((Homotopy.nullHomotopy' (con M)).trans (Homotopy.ofEq (by simp))))
    ((Homotopy.ofEq (al_eq M).symm).trans (Homotopy.nullHomotopy' (al M)))
  have h2 := congrFun (congrFun h 2) 1
  have h4 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2 M).hom ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 M) rel01 (by simp)).inv = 0 := by
    simpa [Homotopy.trans, Homotopy.ofEq, Homotopy.nullHomotopy', Homotopy.nullHomotopy, al]
      using h2
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 M = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2 M).inv ≫
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 2 M).hom ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 M) rel01 (by simp)).inv) ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 M) rel01 (by simp)).hom := by simp
    _ = 0 := by rw [h4]; simp

end OMA.P_mo_424268_c2

open OMA.P_mo_424268_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_424268_c2.main := by
  intro V _ _ _
  have : HasZeroObject V := hasZeroObject_of_hasFiniteBiproducts V
  constructor
  · rintro ⟨H⟩ M
    exact isZero_of H M
  · intro h
    exact ⟨{
      hcomp := fun {A B C f f' g g'} _ _ => Homotopy.ofEq (by
        ext i; exact (h _).eq_of_src _ _)
      assoc := by intros; ext i j; exact (h _).eq_of_src _ _
      id_hcomp := by intros; ext i j; exact (h _).eq_of_src _ _
      hcomp_id := by intros; ext i j; exact (h _).eq_of_src _ _
      hcomp_refl := by intros; ext i j; exact (h _).eq_of_src _ _
      interchange := by intros; ext i j; exact (h _).eq_of_src _ _ }⟩
