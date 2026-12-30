import OMAStatements.S_mo_317644
-- Earlier partial proof by: claude-opus-5-6

namespace OMA.H9b

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

open scoped ZeroObject

universe w v u

section Tri

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

omit [IsTriangulated D] in
theorem tri_congr {X Y Z X' Y' Z' : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ X'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f' g' h' ∈ distTriang D) (e1 : X ≅ X') (e2 : Y ≅ Y') (e3 : Z ≅ Z')
    (c1 : f ≫ e2.hom = e1.hom ≫ f') (c2 : g ≫ e3.hom = e2.hom ≫ g')
    (c3 : h ≫ ((shiftFunctor _ (1 : ℤ)).map e1.hom) = e3.hom ≫ h') : Triangle.mk f g h ∈ distTriang D :=
  isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e1 e2 e3 c1 c2 c3)

omit [IsTriangulated D] in
theorem shifted_tri {P H L : D} {p : P ⟶ H} {r : H ⟶ L} {s : L ⟶ P⟦(1 : ℤ)⟧}
    (hH : Triangle.mk p r s ∈ distTriang D) :
    Triangle.mk (((shiftFunctor _ (1 : ℤ)).map p)) (((shiftFunctor _ (1 : ℤ)).map r)) (-((shiftFunctor _ (1 : ℤ)).map s)) ∈ distTriang D := by
  have h3 : Triangle.mk (-((shiftFunctor _ (1 : ℤ)).map p)) (-((shiftFunctor _ (1 : ℤ)).map r)) (-((shiftFunctor _ (1 : ℤ)).map s)) ∈ distTriang D :=
    rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hH))
  exact tri_congr h3 (Iso.refl _) ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩ (Iso.refl _)
    (by simp) (by simp) (by simp)

theorem cone_step {P X X' H G0 G1 L : D}
    {i : P ⟶ X} {a : X ⟶ X'} {d : X' ⟶ P⟦(1 : ℤ)⟧} (hX : Triangle.mk i a d ∈ distTriang D)
    {u : X' ⟶ G0} {v : G0 ⟶ G1} {w : G1 ⟶ X'⟦(1 : ℤ)⟧} (hG : Triangle.mk u v w ∈ distTriang D)
    {ε : G0 ⟶ P⟦(1 : ℤ)⟧} (hε : d = u ≫ ε)
    (q : X ⟶ H) {r : H ⟶ L} {s : L ⟶ P⟦(1 : ℤ)⟧}
    (hH : Triangle.mk (i ≫ q) r s ∈ distTriang D)
    (hz : ∀ f : G1 ⟶ H⟦(1 : ℤ)⟧, f = 0) :
    ∃ (Z : D) (y : H ⊞ G0 ⟶ Z) (z : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift q (a ≫ u)) y z ∈ distTriang D ∧ Nonempty (Z ≅ L ⊞ G1) := by
  obtain ⟨E, s', t, hE⟩ := distinguished_cocone_triangle (a ≫ u)
  have h1 : Triangle.mk a d (-((shiftFunctor _ (1 : ℤ)).map i)) ∈ distTriang D := rot_of_distTriang _ hX
  have o1 := someOctahedron rfl h1 hG hE
  have hz1 : w ≫ ((shiftFunctor _ (1 : ℤ)).map d) = 0 := by
    have h31 : w ≫ ((shiftFunctor _ (1 : ℤ)).map u) = 0 := comp_distTriang_mor_zero₃₁ _ hG
    rw [hε, Functor.map_comp, ← Category.assoc, h31, zero_comp]
  obtain ⟨Z, y, z, hZ⟩ := distinguished_cocone_triangle (biprod.lift q (a ≫ u))
  have hB : Triangle.mk (biprod.snd : H ⊞ G0 ⟶ G0) (0 : G0 ⟶ H⟦(1 : ℤ)⟧)
      (-((shiftFunctor _ (1 : ℤ)).map (biprod.inl : H ⟶ H ⊞ G0))) ∈ distTriang D :=
    rot_of_distTriang _ (binaryBiproductTriangle_distinguished H G0)
  have o2 := someOctahedron (biprod.lift_snd q (a ≫ u)) hZ hB hE
  have hn : o2.m₃ = -(t ≫ ((shiftFunctor _ (1 : ℤ)).map q)) := by
    have h5 : (t ≫ ((shiftFunctor _ (1 : ℤ)).map (biprod.lift q (a ≫ u)))) ≫ ((shiftFunctor _ (1 : ℤ)).map (biprod.fst : H ⊞ G0 ⟶ H)) =
        t ≫ ((shiftFunctor _ (1 : ℤ)).map q) := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, biprod.lift_fst]
    have h6 : (o2.m₃ ≫ (-((shiftFunctor _ (1 : ℤ)).map (biprod.inl : H ⟶ H ⊞ G0)))) ≫
        ((shiftFunctor _ (1 : ℤ)).map (biprod.fst : H ⊞ G0 ⟶ H)) = -o2.m₃ := by
      rw [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
        ← CategoryTheory.Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [← h5, o2.comm₄, h6, neg_neg]
  have hP : o1.m₁ ≫ o2.m₃ = ((shiftFunctor _ (1 : ℤ)).map (i ≫ q)) := by
    rw [hn, Preadditive.comp_neg, ← Category.assoc, o1.comm₂, Preadditive.neg_comp, neg_neg,
      Functor.map_comp]
  have o3 := someOctahedron hP o1.mem (rot_of_distTriang _ o2.mem) (shifted_tri hH)
  have hm : o3.m₁ = 0 := by
    obtain ⟨σ, hσ'⟩ : ∃ σ : G1 ⟶ E, 𝟙 G1 = σ ≫ o1.m₃ :=
      Triangle.coyoneda_exact₃ _ o1.mem (𝟙 G1) ((Category.id_comp _).trans hz1)
    rw [← Category.id_comp o3.m₁, hσ', Category.assoc, o3.comm₁, ← Category.assoc,
      hz (σ ≫ o2.m₃), zero_comp]
  refine ⟨Z, y, z, hZ, ?_⟩
  have hT := inv_rot_of_distTriang _ (inv_rot_of_distTriang _ o3.mem)
  obtain ⟨e, _⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT (by
    change o3.m₁ ≫ _ = 0
    rw [hm]
    exact zero_comp)
  exact ⟨(shiftShiftNeg Z (1 : ℤ)).symm ≪≫ e ≪≫
    biprod.mapIso (shiftShiftNeg L (1 : ℤ)) (Iso.refl _)⟩

end Tri

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Finite direct sums of objects `W` in degree `n` with `T W n`. -/
inductive ShiftSum (T : C → ℤ → Prop) : DerivedCategory C → Prop
  | zero (Z : DerivedCategory C) : IsZero Z → ShiftSum T Z
  | single (W : C) (n : ℤ) : T W n → ShiftSum T ((singleFunctor C n).obj W)
  | sum (X Y : DerivedCategory C) : ShiftSum T X → ShiftSum T Y → ShiftSum T (X ⊞ Y)
  | iso (X Y : DerivedCategory C) : (X ≅ Y) → ShiftSum T X → ShiftSum T Y

/-- Every map from `X` to a shifted single object factors through `u`. -/
def Coapprox {X G : DerivedCategory C} (f : X ⟶ G) : Prop :=
  ∀ (W : C) (n : ℤ) (g : X ⟶ (singleFunctor C n).obj W), ∃ h, g = f ≫ h

theorem ShiftSum.bind {S T : C → ℤ → Prop}
    (H : ∀ W n, S W n → ShiftSum T ((singleFunctor C n).obj W)) {X : DerivedCategory C}
    (h : ShiftSum S X) : ShiftSum T X := by
  induction h with
  | zero Z h => exact .zero _ h
  | single W n h => exact H W n h
  | sum X Y _ _ hX hY => exact .sum _ _ hX hY
  | iso X Y e _ h => exact .iso _ _ e h

theorem proj_vanish {P : C} [Projective P] {Z : DerivedCategory C} {n i : ℤ} (hn : n < i)
    [Z.IsLE n] (f : (singleFunctor C i).obj P ⟶ Z) : f = 0 := by
  obtain ⟨K, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE Z n
  rw [← cancel_mono e.hom, zero_comp]
  exact from_singleFunctor_obj_eq_zero_of_projective (P := P) (L := K) (i := i) (f ≫ e.hom) n hn

theorem single_tri {S : ShortComplex C} (hS : S.ShortExact) (n : ℤ) :
    ∃ d, Triangle.mk ((singleFunctor C n).map S.f) ((singleFunctor C n).map S.g) d ∈
      distTriang (DerivedCategory C) :=
  ⟨_, triangleOfSES_distinguished
    (hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) n))⟩

/-- The induction step data: a projective in the top degree and the cone of its map to `X`. -/
theorem peel [EnoughProjectives C] (X : DerivedCategory C) (a b : ℤ) (hab : a ≤ b - 1)
    [X.IsGE a] [X.IsLE b] :
    ∃ (P H K : C) (_ : Projective P) (i : (singleFunctor C b).obj P ⟶ X)
      (q : X ⟶ (singleFunctor C b).obj H)
      (r : (singleFunctor C b).obj H ⟶ ((singleFunctor C b).obj K)⟦(1 : ℤ)⟧) (s : _)
      (X' : DerivedCategory C) (p : X ⟶ X') (d : X' ⟶ ((singleFunctor C b).obj P)⟦(1 : ℤ)⟧),
      Triangle.mk (i ≫ q) r s ∈ distTriang (DerivedCategory C) ∧
      Triangle.mk i p d ∈ distTriang (DerivedCategory C) ∧
      X'.IsGE a ∧ X'.IsLE (b - 1) ∧
      ∀ (W : C) (g : X ⟶ (singleFunctor C b).obj W), ∃ h, g = q ≫ h := by
  obtain ⟨Y, H', hY, hH', j, q', h, hT⟩ := TStructure.t.exists_triangle X (b - 1) b (by lia)
  have hYle : Y.IsLE (b - 1) := ⟨hY⟩
  have hHge : H'.IsGE b := ⟨hH'⟩
  have hHle : H'.IsLE b := TStructure.t.isLE₂ _ (rot_of_distTriang _ hT) b ‹X.IsLE b›
    (haveI := TStructure.t.isLE_shift Y (b - 1) 1 (b - 2)
     TStructure.t.isLE_of_le (Y⟦(1 : ℤ)⟧) (b - 2) b)
  have hYge : Y.IsGE a := TStructure.t.isGE₂ _ (inv_rot_of_distTriang _ hT) a
    (haveI := TStructure.t.isGE_shift H' b (-1) (b + 1)
     TStructure.t.isGE_of_ge (H'⟦(-1 : ℤ)⟧) a (b + 1))
    ‹X.IsGE a›
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE H' b
  have hT' : Triangle.mk j (q' ≫ e.hom) (e.inv ≫ h) ∈ distTriang (DerivedCategory C) :=
    tri_congr hT (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp)
  have hS : (ShortComplex.mk (kernel.ι (Projective.π H)) (Projective.π H)
      (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  obtain ⟨d0, hd0⟩ := single_tri hS b
  have hYs : (Y⟦(1 : ℤ)⟧).IsLE (b - 2) := TStructure.t.isLE_shift Y (b - 1) 1 (b - 2)
  obtain ⟨i, hi'⟩ : ∃ i : (singleFunctor C b).obj (Projective.over H) ⟶ X,
      (singleFunctor C b).map (Projective.π H) = i ≫ q' ≫ e.hom :=
    Triangle.coyoneda_exact₃ _ hT' ((singleFunctor C b).map (Projective.π H))
      (proj_vanish (Z := Y⟦(1 : ℤ)⟧) (n := b - 2) (by lia) _)
  have hH : Triangle.mk ((singleFunctor C b).map (Projective.π H)) d0
      (-((shiftFunctor _ (1 : ℤ)).map ((singleFunctor C b).map (kernel.ι (Projective.π H))))) ∈
        distTriang (DerivedCategory C) := rot_of_distTriang _ hd0
  obtain ⟨X', p, d, hX'⟩ := distinguished_cocone_triangle i
  have o := someOctahedron hi'.symm hX' (rot_of_distTriang _ hT') hH
  have ho := inv_rot_of_distTriang _ o.mem
  have hK1 : (((singleFunctor C b).obj (kernel (Projective.π H)))⟦(1 : ℤ)⟧).IsLE (b - 1) :=
    TStructure.t.isLE_shift _ b 1 (b - 1)
  have hK2 : (((singleFunctor C b).obj (kernel (Projective.π H)))⟦(1 : ℤ)⟧).IsGE (b - 1) :=
    TStructure.t.isGE_shift _ b 1 (b - 1)
  have hZ1 : (Y⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧).IsLE (b - 1) :=
    TStructure.t.isLE_of_iso (shiftShiftNeg Y (1 : ℤ)).symm _
  have hZ2 : (Y⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧).IsGE a :=
    TStructure.t.isGE_of_iso (shiftShiftNeg Y (1 : ℤ)).symm _
  refine ⟨Projective.over H, H, kernel (Projective.π H), inferInstance, i, q' ≫ e.hom, _, _, X', p,
    d, hi' ▸ hH, hX', ?_, ?_, ?_⟩
  · have hK3 := TStructure.t.isGE_of_ge
      (((singleFunctor C b).obj (kernel (Projective.π H)))⟦(1 : ℤ)⟧) a (b - 1) hab
    exact TStructure.t.isGE₂ _ ho a hZ2 hK3
  · exact TStructure.t.isLE₂ _ ho (b - 1) hZ1 hK1
  · intro W g
    have h0 : j ≫ g = 0 := TStructure.t.zero _ (b - 1) b
    exact Triangle.yoneda_exact₂ _ hT' g h0

theorem exists_coapprox_aux [EnoughProjectives C] (n : ℕ) : ∀ (X : DerivedCategory C) (a b : ℤ),
    b = a + n → X.IsGE a → X.IsLE b →
    ∃ (G0 G1 : DerivedCategory C) (f : X ⟶ G0) (g : G0 ⟶ G1) (h : G1 ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory C) ∧
      ShiftSum (fun (_ : C) m => a ≤ m ∧ m ≤ b) G0 ∧
      ShiftSum (fun (_ : C) m => a ≤ m ∧ m ≤ b) G1 ∧
      G0.IsLE b ∧ G1.IsLE (b - 1) ∧ Coapprox f := by
  induction n with
  | zero =>
    intro X a b hb _ _
    obtain rfl : b = a := by simpa using hb
    obtain ⟨H, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X b
    refine ⟨X, 0, 𝟙 X, 0, 0, contractible_distinguished X, .iso _ _ e.symm (.single H b ⟨le_rfl, le_rfl⟩),
      .zero _ (isZero_zero _), inferInstance, ?_, fun W n g => ⟨g, (Category.id_comp g).symm⟩⟩
    exact (isLE_iff _ _).2 fun i _ => (homologyFunctor C i).map_isZero (isZero_zero _)
  | succ n ih =>
    intro X a b hb _ _
    obtain ⟨P, H, K, _, i, q, r, s, X', p, d, hH, hX, _, _, hq⟩ :=
      peel X a b (by push_cast at hb; lia)
    obtain ⟨G0, G1, f, g, h, hG, h0, h1, _, _, hf⟩ :=
      ih X' a (b - 1) (by push_cast at hb; lia) ‹_› ‹_›
    let e : ((singleFunctor C b).obj P)⟦(1 : ℤ)⟧ ≅ (singleFunctor C (b - 1)).obj P :=
      ((singleFunctors C).shiftIso 1 (b - 1) b (by lia)).app P
    let eK : ((singleFunctor C b).obj K)⟦(1 : ℤ)⟧ ≅ (singleFunctor C (b - 1)).obj K :=
      ((singleFunctors C).shiftIso 1 (b - 1) b (by lia)).app K
    have hw : ∀ (W : C) (m : ℤ), a ≤ m ∧ m ≤ b - 1 →
        ShiftSum (fun (_ : C) m => a ≤ m ∧ m ≤ b) ((singleFunctor C m).obj W) :=
      fun W m hm => .single W m ⟨hm.1, by lia⟩
    obtain ⟨ε, hε⟩ := hf P (b - 1) (d ≫ e.hom)
    have hH1 : (((singleFunctor C b).obj H)⟦(1 : ℤ)⟧).IsGE (b - 1) :=
      TStructure.t.isGE_shift _ b 1 (b - 1)
    have hK1 : (((singleFunctor C b).obj K)⟦(1 : ℤ)⟧).IsLE (b - 1) :=
      TStructure.t.isLE_shift _ b 1 (b - 1)
    obtain ⟨Z, y, z, hZ, ⟨eZ⟩⟩ := cone_step hX hG (ε := ε ≫ e.inv)
      (by rw [← Category.assoc, ← hε, Category.assoc, e.hom_inv_id, Category.comp_id]) q hH
      (fun f => TStructure.t.zero f (b - 1 - 1) (b - 1))
    have hG0 : G0.IsLE b := TStructure.t.isLE_of_le G0 (b - 1) b
    have hG1 : G1.IsLE (b - 1) := TStructure.t.isLE_of_le G1 (b - 1 - 1) (b - 1)
    refine ⟨_, Z, _, y, z, hZ, .sum _ _ (.single H b ⟨by lia, le_rfl⟩) (h0.bind hw),
      .iso _ _ eZ.symm (.sum _ _ (.iso _ _ eK.symm (.single K (b - 1) ⟨by lia, by lia⟩))
        (h1.bind hw)), ?_, ?_, ?_⟩
    · exact TStructure.t.isLE₂ _ (binaryBiproductTriangle_distinguished _ _) b
        (inferInstanceAs (((singleFunctor C b).obj H).IsLE b)) hG0
    · have : (((singleFunctor C b).obj K)⟦(1 : ℤ)⟧ ⊞ G1).IsLE (b - 1) :=
        TStructure.t.isLE₂ _ (binaryBiproductTriangle_distinguished _ _) (b - 1) hK1 hG1
      exact TStructure.t.isLE_of_iso eZ.symm _
    · intro W m g'
      by_cases hm : m = b
      · subst hm
        obtain ⟨h', hh'⟩ := hq W g'
        exact ⟨biprod.fst ≫ h', by rw [biprod.lift_fst_assoc, hh']⟩
      · have h0 : i ≫ g' = 0 := by
          rcases lt_or_gt_of_ne hm with h | h
          · exact proj_vanish h _
          · exact TStructure.t.zero _ b m h
        obtain ⟨g1, hg1⟩ := Triangle.yoneda_exact₂ _ hX g' h0
        obtain ⟨g2, hg2⟩ := hf W m g1
        have hg1' : g' = p ≫ g1 := hg1
        exact ⟨biprod.snd ≫ g2, by rw [biprod.lift_snd_assoc, Category.assoc, ← hg2, hg1']⟩

/-- Finite direct sums of objects satisfying `T`. -/
inductive FinSum (T : C → Prop) : C → Prop
  | zero (Z : C) : IsZero Z → FinSum T Z
  | base (W : C) : T W → FinSum T W
  | sum (X Y : C) : FinSum T X → FinSum T Y → FinSum T (X ⊞ Y)
  | iso (X Y : C) : (X ≅ Y) → FinSum T X → FinSum T Y

omit [HasDerivedCategory.{w} C] in
theorem FinSum.bind {S T : C → Prop} (H : ∀ W, S W → FinSum T W) {X : C} (h : FinSum S X) :
    FinSum T X := by
  induction h with
  | zero Z h => exact .zero _ h
  | base W h => exact H W h
  | sum X Y _ _ hX hY => exact .sum _ _ hX hY
  | iso X Y e _ h => exact .iso _ _ e h

theorem FinSum.shiftSum {S : C → Prop} {T : C → ℤ → Prop} {X : C} (h : FinSum S X) (n : ℤ)
    (H : ∀ W, S W → T W n) : ShiftSum T ((singleFunctor C n).obj X) := by
  induction h with
  | zero Z h => exact .zero _ ((singleFunctor C n).map_isZero h)
  | base W h => exact .single W n (H W h)
  | sum X Y _ _ hX hY =>
    have := preservesBinaryBiproducts_of_preservesBiproducts (singleFunctor C n)
    exact .iso _ _ ((singleFunctor C n).mapBiprod X Y).symm (.sum _ _ hX hY)
  | iso X Y e _ h => exact .iso _ _ ((singleFunctor C n).mapIso e) h

theorem Coapprox.factor {T : C → ℤ → Prop} {X G Z : DerivedCategory C} {f : X ⟶ G} (hf : Coapprox f)
    (h : ShiftSum T Z) (g : X ⟶ Z) : ∃ k, g = f ≫ k := by
  induction h with
  | zero Z h => exact ⟨0, h.eq_of_tgt _ _⟩
  | single W n _ => exact hf W n g
  | sum X Y _ _ hX hY =>
    obtain ⟨a, ha⟩ := hX (g ≫ biprod.fst)
    obtain ⟨b, hb⟩ := hY (g ≫ biprod.snd)
    refine ⟨biprod.lift a b, biprod.hom_ext _ _ ?_ ?_⟩
    · rw [Category.assoc, biprod.lift_fst, ha]
    · rw [Category.assoc, biprod.lift_snd, hb]
  | iso X Y e _ h =>
    obtain ⟨k, hk⟩ := h (g ≫ e.inv)
    exact ⟨k ≫ e.hom, by rw [← Category.assoc, ← hk, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩

theorem ShiftSum.bounded {T : C → ℤ → Prop} {X : DerivedCategory C} (h : ShiftSum T X) :
    TStructure.t.bounded X := by
  induction h with
  | zero Z h =>
    exact ⟨⟨0, (isGE_iff _ _).2 fun i _ => (homologyFunctor C i).map_isZero h⟩,
      ⟨0, (isLE_iff _ _).2 fun i _ => (homologyFunctor C i).map_isZero h⟩⟩
  | single W n _ =>
    exact ⟨⟨n, inferInstanceAs (((singleFunctor C n).obj W).IsGE n)⟩,
      ⟨n, inferInstanceAs (((singleFunctor C n).obj W).IsLE n)⟩⟩
  | sum X Y _ _ hX hY =>
    exact TStructure.t.bounded.ext_of_isTriangulatedClosed₂ _
      (binaryBiproductTriangle_distinguished X Y) hX hY
  | iso X Y e _ h => exact TStructure.t.bounded.prop_of_iso e h

section Modules

variable {A : Type} [Ring A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
theorem fg_surjective {X Y : FGModuleCat.{0} A} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.hom := by
  have : (forget₂ (FGModuleCat.{0} A) (ModuleCat.{0} A)).PreservesEpimorphisms :=
    preservesEpimorphisms_of_preservesColimitsOfShape _
  have h : Epi ((forget₂ (FGModuleCat.{0} A) (ModuleCat.{0} A)).map f) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 h

omit [IsNoetherianRing A] in
theorem fg_epi {X Y : FGModuleCat.{0} A} (f : X ⟶ Y) (hf : Function.Surjective f.hom.hom) :
    Epi f := by
  have h : Epi ((forget₂ (FGModuleCat.{0} A) (ModuleCat.{0} A)).map f) :=
    (ModuleCat.epi_iff_surjective _).2 hf
  exact (forget₂ (FGModuleCat.{0} A) (ModuleCat.{0} A)).epi_of_epi_map h

omit [IsNoetherianRing A] in
theorem fg_free_projective (n : ℕ) : Projective (FGModuleCat.of A (Fin n → A)) where
  factors {E X} f e he := by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom (fg_surjective e)
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), FGModuleCat.hom_ext hg⟩

instance fg_enoughProjectives : EnoughProjectives (FGModuleCat.{0} A) where
  presentation X := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A X
    exact ⟨{ p := FGModuleCat.of A (Fin n → A)
             projective := fg_free_projective n
             f := ObjectProperty.homMk (ModuleCat.ofHom f)
             epi := fg_epi _ hf }⟩

omit [IsNoetherianRing A] in
theorem fg_isZero {X : FGModuleCat.{0} A} (h : Module.length A X = 0) : IsZero X := by
  have := Module.length_eq_zero_iff.1 h
  rw [IsZero.iff_id_eq_zero]
  apply FGModuleCat.hom_ext
  ext x
  exact Subsingleton.elim (α := X) _ _

theorem fg_length_biprod (Y Z : FGModuleCat.{0} A) :
    Module.length A (Y ⊞ Z : FGModuleCat.{0} A) = Module.length A Y + Module.length A Z := by
  have a1 : ∀ y : Y, (biprod.fst : Y ⊞ Z ⟶ Y).hom.hom ((biprod.inl : Y ⟶ Y ⊞ Z).hom.hom y) = y :=
    fun y => congrArg (fun f : Y ⟶ Y => f.hom.hom y) biprod.inl_fst
  have a2 : ∀ y : Y, (biprod.snd : Y ⊞ Z ⟶ Z).hom.hom ((biprod.inl : Y ⟶ Y ⊞ Z).hom.hom y) = 0 :=
    fun y => congrArg (fun f : Y ⟶ Z => f.hom.hom y) biprod.inl_snd
  have a3 : ∀ z : Z, (biprod.fst : Y ⊞ Z ⟶ Y).hom.hom ((biprod.inr : Z ⟶ Y ⊞ Z).hom.hom z) = 0 :=
    fun z => congrArg (fun f : Z ⟶ Y => f.hom.hom z) biprod.inr_fst
  have a4 : ∀ z : Z, (biprod.snd : Y ⊞ Z ⟶ Z).hom.hom ((biprod.inr : Z ⟶ Y ⊞ Z).hom.hom z) = z :=
    fun z => congrArg (fun f : Z ⟶ Z => f.hom.hom z) biprod.inr_snd
  have a5 : ∀ x : (Y ⊞ Z : FGModuleCat.{0} A),
      (biprod.inl : Y ⟶ Y ⊞ Z).hom.hom ((biprod.fst : Y ⊞ Z ⟶ Y).hom.hom x) +
      (biprod.inr : Z ⟶ Y ⊞ Z).hom.hom ((biprod.snd : Y ⊞ Z ⟶ Z).hom.hom x) = x :=
    fun x => congrArg (fun f : Y ⊞ Z ⟶ Y ⊞ Z => f.hom.hom x) biprod.total
  have E : (Y ⊞ Z : FGModuleCat.{0} A) ≃ₗ[A] Y × Z :=
    LinearEquiv.ofLinearMap
      ((biprod.fst : Y ⊞ Z ⟶ Y).hom.hom.prod (biprod.snd : Y ⊞ Z ⟶ Z).hom.hom)
      ((biprod.inl : Y ⟶ Y ⊞ Z).hom.hom.coprod (biprod.inr : Z ⟶ Y ⊞ Z).hom.hom)
      (LinearMap.ext fun x => Prod.ext
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) (a1 x.1) (a3 x.2)).trans (add_zero _)))
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) (a2 x.1) (a4 x.2)).trans (zero_add _))))
      (LinearMap.ext a5)
  rw [E.length_eq, Module.length_prod]

/-- Existence half of Krull-Schmidt: every finite module is a finite sum of indecomposables. -/
theorem fg_finSum_indecomposable [IsArtinianRing A] (X : FGModuleCat.{0} A) :
    FinSum (fun W : FGModuleCat.{0} A => Indecomposable W) X := by
  have key : ∀ (n : ℕ) (X : FGModuleCat.{0} A), Module.length A X ≤ n →
      FinSum (fun W : FGModuleCat.{0} A => Indecomposable W) X := by
    intro n
    induction n with
    | zero => exact fun X hX => .zero _ (fg_isZero (by simpa using hX))
    | succ n ih =>
      intro X hX
      by_cases h0 : IsZero X
      · exact .zero _ h0
      by_cases h1 : Indecomposable X
      · exact .base _ h1
      obtain ⟨Y, Z, e, hY, hZ⟩ : ∃ (Y Z : FGModuleCat.{0} A) (_ : X ≅ Y ⊞ Z),
          ¬ IsZero Y ∧ ¬ IsZero Z := by
        by_contra hc
        refine h1 ⟨h0, fun Y Z e => ?_⟩
        by_contra hc'
        exact hc ⟨Y, Z, e, fun h => hc' (Or.inl h), fun h => hc' (Or.inr h)⟩
      have hl : Module.length A X = Module.length A Y + Module.length A Z :=
        (FGModuleCat.isoToLinearEquiv e).length_eq.trans (fg_length_biprod Y Z)
      have hY' : Module.length A Y ≠ 0 := fun h => hY (fg_isZero h)
      have hZ' : Module.length A Z ≠ 0 := fun h => hZ (fg_isZero h)
      obtain ⟨y, hy⟩ := ENat.ne_top_iff_exists.1 (Module.length_ne_top (R := A) (M := Y))
      obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.1 (Module.length_ne_top (R := A) (M := Z))
      rw [hl, ← hy, ← hz] at hX
      rw [← hy] at hY'
      rw [← hz] at hZ'
      norm_cast at hX hY' hZ'
      refine .iso _ _ e.symm (.sum _ _ (ih Y ?_) (ih Z ?_))
      · rw [← hy]; norm_cast; omega
      · rw [← hz]; norm_cast; omega
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Module.length_ne_top (R := A) (M := X))
  exact key n X hn.symm.le

/-- (L3), module part: over a representation-finite ring one finite list is enough. -/
theorem finite_list [IsArtinianRing A] (h : OMA.S_mo_317644.FiniteRepresentationType A) :
    ∃ (n : ℕ) (V : Fin n → FGModuleCat.{0} A), (∀ i, Indecomposable (V i)) ∧
      ∀ X : FGModuleCat.{0} A, FinSum (fun W => ∃ i, W = V i) X := by
  obtain ⟨n, V, hV, H⟩ := h
  refine ⟨n, V, hV, fun X => (fg_finSum_indecomposable X).bind fun W hW => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := H W hW
  exact .iso _ _ e.symm (.base _ ⟨i, rfl⟩)

end Modules

section Lift

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Extension classes killed by every map to an object of `𝒢`. -/
def Cog (𝒢 : D → Prop) {Z X : D} (ε : Z ⟶ X⟦(1 : ℤ)⟧) : Prop :=
  ∀ G, 𝒢 G → ∀ k : X ⟶ G, ε ≫ ((shiftFunctor _ (1 : ℤ)).map k) = 0

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] in
theorem Cog.comp {𝒢 : D → Prop} {Z X Y : D} {ε : Z ⟶ X⟦(1 : ℤ)⟧} (h : Cog 𝒢 ε) (f : X ⟶ Y) :
    Cog 𝒢 (ε ≫ ((shiftFunctor _ (1 : ℤ)).map f)) := fun G hG k => by
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, h G hG]

theorem extend_iff {N C0 C1 G : D} {i : N ⟶ C0} {p : C0 ⟶ C1} {d : C1 ⟶ N⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p d ∈ distTriang D) (k : N ⟶ G) :
    d ≫ ((shiftFunctor _ (1 : ℤ)).map k) = 0 ↔ ∃ l : C0 ⟶ G, k = i ≫ l := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ : ∃ g : C0⟦(1 : ℤ)⟧ ⟶ G⟦(1 : ℤ)⟧, ((shiftFunctor _ (1 : ℤ)).map k) = (-((shiftFunctor _ (1 : ℤ)).map i)) ≫ g :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (((shiftFunctor _ (1 : ℤ)).map k)) h
    obtain ⟨g', rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective g
    refine ⟨-g', (shiftFunctor D (1 : ℤ)).map_injective ?_⟩
    rw [hg, Preadditive.comp_neg, CategoryTheory.Functor.map_neg,
      CategoryTheory.Functor.map_comp, Preadditive.neg_comp]
  · rintro ⟨l, rfl⟩
    have h : d ≫ ((shiftFunctor _ (1 : ℤ)).map i) = 0 := comp_distTriang_mor_zero₃₁ _ hT
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, h, zero_comp]

end Lift

section Heart

/-- Relative injectivity: every coghost class with values in `X` is zero. -/
def RelInj (𝒢 : DerivedCategory C → Prop) (X : C) : Prop :=
  ∀ (Z : C) (ε : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧),
    Cog 𝒢 ε → ε = 0

/-- `f` is a right approximation of `Y` by objects of `C` in degree `0`. -/
def RightApprox {R : C} {Y : DerivedCategory C} (f : (singleFunctor C 0).obj R ⟶ Y) : Prop :=
  ∀ (N : C) (k : (singleFunctor C 0).obj N ⟶ Y), ∃ l : N ⟶ R, k = (singleFunctor C 0).map l ≫ f

theorem inj_vanish {I : C} [Injective I] {Z : DerivedCategory C} {n i : ℤ} (hn : i < n)
    [Z.IsGE n] (f : Z ⟶ (singleFunctor C i).obj I) : f = 0 := by
  obtain ⟨K, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE Z n
  rw [← cancel_epi e.inv, comp_zero]
  exact to_singleFunctor_obj_eq_zero_of_injective (I := I) (K := K) (i := i) (e.inv ≫ f) n hn

theorem relInj_of_injective (𝒢 : DerivedCategory C → Prop) (I : C) [Injective I] :
    RelInj 𝒢 I := by
  intro Z ε _
  let e : ((singleFunctor C 0).obj I)⟦(1 : ℤ)⟧ ≅ (singleFunctor C (-1)).obj I :=
    ((singleFunctors C).shiftIso 1 (-1) 0 (by lia)).app I
  rw [← cancel_mono e.hom, zero_comp]
  exact inj_vanish (n := 0) (by lia) _

theorem relInj_of_minimal {𝒢 : DerivedCategory C → Prop} {R : C} {Y : DerivedCategory C}
    (hY : 𝒢 Y) {f : (singleFunctor C 0).obj R ⟶ Y} (hf : RightApprox f)
    (hm : ∀ φ : R ⟶ R, (singleFunctor C 0).map φ ≫ f = f → IsIso φ) : RelInj 𝒢 R := by
  intro Z ε hε
  obtain ⟨E, j, g, hT⟩ := distinguished_cocone_triangle₂ ε
  have h1 : E.IsLE 0 := TStructure.t.isLE₂ _ hT 0
    (inferInstanceAs (((singleFunctor C 0).obj R).IsLE 0))
    (inferInstanceAs (((singleFunctor C 0).obj Z).IsLE 0))
  have h2 : E.IsGE 0 := TStructure.t.isGE₂ _ hT 0
    (inferInstanceAs (((singleFunctor C 0).obj R).IsGE 0))
    (inferInstanceAs (((singleFunctor C 0).obj Z).IsGE 0))
  obtain ⟨E', ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE E 0
  obtain ⟨l, hl⟩ := (extend_iff hT f).1 (hε Y hY f)
  obtain ⟨m, hm'⟩ := hf E' (e.inv ≫ l)
  obtain ⟨j', hj'⟩ := (singleFunctor C 0).map_surjective (j ≫ e.hom)
  have hφ : (singleFunctor C 0).map (j' ≫ m) ≫ f = f := by
    rw [CategoryTheory.Functor.map_comp, Category.assoc, ← hm', hj', Category.assoc,
      e.hom_inv_id_assoc, ← hl]
  have := hm _ hφ
  have hs : j ≫ e.hom ≫ (singleFunctor C 0).map (m ≫ inv (j' ≫ m)) = 𝟙 _ := by
    rw [← Category.assoc, ← hj', ← CategoryTheory.Functor.map_comp, ← Category.assoc,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  have h0 := (extend_iff hT (𝟙 ((singleFunctor C 0).obj R))).2 ⟨_, hs.symm⟩
  rw [CategoryTheory.Functor.map_id] at h0
  exact (Category.comp_id ε).symm.trans h0

theorem relInj_of_sum {𝒢 : DerivedCategory C → Prop} {X : C} {ι : Type} [Fintype ι]
    {M : ι → C} (hM : ∀ j, RelInj 𝒢 (M j)) (a : ∀ j, X ⟶ M j) (b : ∀ j, M j ⟶ X)
    (h : ∑ j, a j ≫ b j = 𝟙 X) : RelInj 𝒢 X := by
  intro Z ε hε
  have h1 : ε = ε ≫ ((shiftFunctor _ (1 : ℤ)).map ((singleFunctor C 0).map (∑ j, a j ≫ b j))) := by
    rw [h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id ε).symm
  rw [h1, CategoryTheory.Functor.map_sum, CategoryTheory.Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← Category.assoc,
    hM j Z _ (hε.comp _), zero_comp]

/-- Induction step for right approximations: strip the lowest cohomology with an injective. -/
theorem copeel [EnoughInjectives C] (Y : DerivedCategory C) (a : ℤ) (ha : a < 0)
    [Y.IsGE a] [Y.IsLE 0] :
    ∃ (W : DerivedCategory C) (j : W ⟶ Y), W.IsGE (a + 1) ∧ W.IsLE 0 ∧
      ∀ (N : C) (k : (singleFunctor C 0).obj N ⟶ Y), ∃ l, k = l ≫ j := by
  obtain ⟨H', Y', hH', hY', i, q, h, hT⟩ := TStructure.t.exists_triangle Y a (a + 1) rfl
  have h1 : H'.IsLE a := ⟨hH'⟩
  have h2 : Y'.IsGE (a + 1) := ⟨hY'⟩
  have h3 : (Y'⟦(-1 : ℤ)⟧).IsGE (a + 2) := TStructure.t.isGE_shift Y' (a + 1) (-1) (a + 2)
  have h3' : (Y'⟦(-1 : ℤ)⟧).IsGE a := TStructure.t.isGE_of_ge _ a (a + 2)
  have h4 : H'.IsGE a := TStructure.t.isGE₂ _ (inv_rot_of_distTriang _ hT) a h3' ‹Y.IsGE a›
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE H' a
  have hS : (ShortComplex.mk (Injective.ι H) (cokernel.π (Injective.ι H))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  obtain ⟨d0, hd0⟩ := single_tri hS a
  have hT' : Triangle.mk (e.inv ≫ i) q (h ≫ ((shiftFunctor _ (1 : ℤ)).map e.hom)) ∈
      distTriang (DerivedCategory C) :=
    tri_congr hT e.symm (Iso.refl _) (Iso.refl _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by
        have hc : ((shiftFunctor _ (1 : ℤ)).map e.hom) ≫ ((shiftFunctor _ (1 : ℤ)).map e.symm.hom) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, Iso.symm_hom, e.hom_inv_id,
            CategoryTheory.Functor.map_id]
        rw [Category.assoc, hc]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let eI : ((singleFunctor C a).obj (Injective.under H))⟦(1 : ℤ)⟧ ≅
      (singleFunctor C (a - 1)).obj (Injective.under H) :=
    ((singleFunctors C).shiftIso 1 (a - 1) a (by lia)).app _
  have h5 : (h ≫ ((shiftFunctor _ (1 : ℤ)).map e.hom)) ≫ ((shiftFunctor _ (1 : ℤ)).map ((singleFunctor C a).map (Injective.ι H))) = 0 := by
    rw [← cancel_mono eI.hom, zero_comp]
    exact inj_vanish (n := a + 1) (by lia) _
  obtain ⟨g, hg⟩ := (extend_iff hT' _).1 h5
  obtain ⟨W, j, w, hW⟩ := distinguished_cocone_triangle₁ g
  have o := someOctahedron hg.symm hT' (rot_of_distTriang _ hW) hd0
  have hK : ((singleFunctor C a).obj (cokernel (Injective.ι H))).IsGE a := inferInstance
  have h6 : (Y'⟦(1 : ℤ)⟧).IsGE a := TStructure.t.isGE_shift Y' (a + 1) 1 a
  have h7 : (W⟦(1 : ℤ)⟧).IsGE a := TStructure.t.isGE₂ _ (rot_of_distTriang _ o.mem) a hK h6
  have h8 : (((singleFunctor C a).obj (Injective.under H))⟦(-1 : ℤ)⟧).IsLE (a + 1) :=
    TStructure.t.isLE_shift _ a (-1) (a + 1)
  have h9 : (((singleFunctor C a).obj (Injective.under H))⟦(-1 : ℤ)⟧).IsLE 0 :=
    TStructure.t.isLE_of_le _ (a + 1) 0
  refine ⟨W, j, TStructure.t.isGE_of_shift W (a + 1) 1 a,
    TStructure.t.isLE₂ _ (inv_rot_of_distTriang _ hW) 0 h9 ‹Y.IsLE 0›, fun N k => ?_⟩
  have h10 : k ≫ g = 0 := inj_vanish (n := 0) ha _
  exact Triangle.coyoneda_exact₂ _ hW k h10

theorem exists_rightApprox_aux [EnoughInjectives C] (n : ℕ) : ∀ (Y : DerivedCategory C),
    Y.IsGE (-(n : ℤ)) → Y.IsLE 0 →
    ∃ (R : C) (f : (singleFunctor C 0).obj R ⟶ Y), RightApprox f := by
  induction n with
  | zero =>
    intro Y h1 h2
    have h1' : Y.IsGE 0 := by simpa using h1
    obtain ⟨R, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
    refine ⟨R, e.inv, fun N k => ?_⟩
    obtain ⟨l, hl⟩ := (singleFunctor C 0).map_surjective (k ≫ e.hom)
    exact ⟨l, by rw [hl, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  | succ n ih =>
    intro Y h1 h2
    obtain ⟨W, j, h3, h4, hj⟩ := copeel Y (-((n + 1 : ℕ) : ℤ)) (by push_cast; lia)
    have h3' : W.IsGE (-(n : ℤ)) := by
      have : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rwa [this] at h3
    obtain ⟨R, f, hf⟩ := ih W h3' h4
    refine ⟨R, f ≫ j, fun N k => ?_⟩
    obtain ⟨l, hl⟩ := hj N k
    obtain ⟨m, hm⟩ := hf N l
    exact ⟨m, by rw [hl, hm, Category.assoc]⟩

/-- (b) Every bounded object has a right approximation by an object of `C` in degree `0`. -/
theorem exists_rightApprox [EnoughInjectives C] (Y : DerivedCategory C)
    (hY : TStructure.t.bounded Y) :
    ∃ (R : C) (f : (singleFunctor C 0).obj R ⟶ Y), RightApprox f := by
  obtain ⟨⟨a, _⟩, -⟩ := hY
  obtain ⟨W, Y', hW, hY', i, q, h, hT⟩ := TStructure.t.exists_triangle Y 0 1 rfl
  have h1 : W.IsLE 0 := ⟨hW⟩
  have h2 : Y'.IsGE 1 := ⟨hY'⟩
  have h3 : (Y'⟦(-1 : ℤ)⟧).IsGE 2 := TStructure.t.isGE_shift Y' 1 (-1) 2
  have h4 : (Y'⟦(-1 : ℤ)⟧).IsGE (-((-a).toNat : ℤ)) := TStructure.t.isGE_of_ge _ _ 2
  have h5 : Y.IsGE (-((-a).toNat : ℤ)) := TStructure.t.isGE_of_ge _ _ a
  have h6 : W.IsGE (-((-a).toNat : ℤ)) :=
    TStructure.t.isGE₂ _ (inv_rot_of_distTriang _ hT) _ h4 h5
  obtain ⟨R, f, hf⟩ := exists_rightApprox_aux _ W h6 h1
  refine ⟨R, f ≫ i, fun N k => ?_⟩
  have h0 : k ≫ q = 0 := TStructure.t.zero _ 0 1
  obtain ⟨l, hl⟩ : ∃ l, k = l ≫ i := Triangle.coyoneda_exact₂ _ hT k h0
  obtain ⟨m, hm⟩ := hf N l
  exact ⟨m, by rw [hl, hm, Category.assoc]⟩

end Heart

section Core

/-- `X` is a summand of a finite power of `M`, by a decomposition of the identity. -/
def Add {C : Type u} [Category.{v} C] [Preadditive C] (M X : C) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → (X ⟶ M)) (b : ι → (M ⟶ X)), ∑ j, a j ≫ b j = 𝟙 X

omit [HasDerivedCategory.{w} C] in
theorem sum_mid {M X Y Z : C} {ι : Type} [Fintype ι] (a : ι → (X ⟶ M)) (b : ι → (M ⟶ X))
    (h : ∑ j, a j ≫ b j = 𝟙 X) (f : Y ⟶ X) (g : X ⟶ Z) :
    ∑ j, (f ≫ a j) ≫ (b j ≫ g) = f ≫ g := by
  have h1 : f ≫ (∑ j, a j ≫ b j) ≫ g = f ≫ g := by rw [h, Category.id_comp]
  rw [← h1, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Category.assoc]

omit [HasDerivedCategory.{w} C] in
theorem Add.biprod {M X Y : C} (hX : Add M X) (hY : Add M Y) : Add M (X ⊞ Y) := by
  obtain ⟨ι, _, a, b, h⟩ := hX
  obtain ⟨κ, _, a', b', h'⟩ := hY
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim (fun j => biprod.fst ≫ a j) (fun j => biprod.snd ≫ a' j),
    Sum.elim (fun j => b j ≫ biprod.inl) (fun j => b' j ≫ biprod.inr), ?_⟩
  rw [Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (sum_mid a b h biprod.fst (biprod.inl : X ⟶ X ⊞ Y))
    (sum_mid a' b' h' biprod.snd (biprod.inr : Y ⟶ X ⊞ Y))).trans biprod.total

omit [HasDerivedCategory.{w} C] in
theorem Add.retract {M X Y : C} (hX : Add M X) (f : Y ⟶ X) (g : X ⟶ Y) (h : f ≫ g = 𝟙 Y) :
    Add M Y := by
  obtain ⟨ι, _, a, b, hs⟩ := hX
  exact ⟨ι, inferInstance, fun j => f ≫ a j, fun j => b j ≫ g, (sum_mid a b hs f g).trans h⟩

omit [HasDerivedCategory.{w} C] in
theorem Add.of_retract {M J X : C} (hX : Add J X) (f : J ⟶ M) (g : M ⟶ J) (h : f ≫ g = 𝟙 J) :
    Add M X := by
  obtain ⟨ι, _, a, b, hs⟩ := hX
  refine ⟨ι, inferInstance, fun j => a j ≫ f, fun j => g ≫ b j, ?_⟩
  rw [← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, ← Category.assoc f, h, Category.id_comp]

theorem single_bounded (W : C) (n : ℤ) : TStructure.t.bounded ((singleFunctor C n).obj W) :=
  ⟨⟨n, inferInstanceAs (((singleFunctor C n).obj W).IsGE n)⟩,
    ⟨n, inferInstanceAs (((singleFunctor C n).obj W).IsLE n)⟩⟩

/-- An object of `C` in degree `0`, in the bounded derived category. -/
noncomputable def Sb (N : C) : DerivedCategory.Bounded C :=
  ⟨(singleFunctor C 0).obj N, single_bounded N 0⟩

universe w' v' u'

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']

/-- (L1) inside the bounded derived category, with a window for the degrees. -/
theorem exists_coapprox_bounded [EnoughProjectives C] {S : C → Prop} (hS : ∀ W, FinSum S W)
    (X : DerivedCategory.Bounded C) (a b : ℤ) (hab : a ≤ b) (h1 : X.obj.IsGE a)
    (h2 : X.obj.IsLE b) :
    ∃ (G0 G1 : DerivedCategory.Bounded C) (f : X ⟶ G0) (g : G0 ⟶ G1) (h : G1 ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory.Bounded C) ∧
      ShiftSum (fun W n => S W ∧ a ≤ n ∧ n ≤ b) G0.obj ∧
      ShiftSum (fun _ _ => True) G1.obj ∧
      ∀ Z : DerivedCategory.Bounded C, ShiftSum (fun _ _ => True) Z.obj →
        ∀ k : X ⟶ Z, ∃ l, k = f ≫ l := by
  obtain ⟨G0, G1, f, g, h, hG, h0, h1, _, _, hf⟩ :=
    exists_coapprox_aux (b - a).toNat X.obj a b (by lia) h1 h2
  let F : X ⟶ (⟨G0, h0.bounded⟩ : DerivedCategory.Bounded C) := ObjectProperty.homMk f
  let F' : (⟨G0, h0.bounded⟩ : DerivedCategory.Bounded C) ⟶
    (⟨G1, h1.bounded⟩ : DerivedCategory.Bounded C) := ObjectProperty.homMk g
  let H : (⟨G1, h1.bounded⟩ : DerivedCategory.Bounded C) ⟶ X⟦(1 : ℤ)⟧ :=
    ObjectProperty.homMk (h ≫ (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).inv.app X)
  refine ⟨_, _, F, F', H, ?_, h0.bind fun W n hn => (hS W).shiftSum n fun _ hW => ⟨hW, hn⟩,
    h1.bind fun W n _ => .single W n trivial, ?_⟩
  · refine (DerivedCategory.Bounded.ι.map_distinguished_iff _).1 ?_
    refine tri_congr hG (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · have h3 : (h ≫ (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).inv.app X) ≫
          (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app X = h := by
        rw [Category.assoc, Iso.inv_hom_id_app]
        exact Category.comp_id h
      exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.comp_id _).trans (h3.trans (Category.id_comp _).symm))
  · intro Z hZ k
    obtain ⟨l, hl⟩ := hf.factor hZ k.hom
    exact ⟨ObjectProperty.homMk l, ObjectProperty.hom_ext _ hl⟩

/-- (L1) carried along a triangle equivalence and read in the unbounded derived category. -/
theorem exists_coapprox_transport [EnoughProjectives C] {S : C → Prop} (hS : ∀ W, FinSum S W)
    (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C') [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] (X : DerivedCategory.Bounded C') (a b : ℤ) (hab : a ≤ b)
    (h1 : (e.inverse.obj X).obj.IsGE a) (h2 : (e.inverse.obj X).obj.IsLE b) :
    ∃ (G0 G1 : DerivedCategory.Bounded C) (f : X.obj ⟶ (e.functor.obj G0).obj)
      (g : (e.functor.obj G0).obj ⟶ (e.functor.obj G1).obj)
      (h : (e.functor.obj G1).obj ⟶ X.obj⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory C') ∧
      ShiftSum (fun W n => S W ∧ a ≤ n ∧ n ≤ b) G0.obj ∧
      ShiftSum (fun _ _ => True) G1.obj ∧
      ∀ Z : DerivedCategory.Bounded C, ShiftSum (fun _ _ => True) Z.obj →
        ∀ k : X.obj ⟶ (e.functor.obj Z).obj, ∃ l, k = f ≫ l := by
  obtain ⟨G0, G1, f, g, h, hG, h0, h1, hf⟩ :=
    exists_coapprox_bounded hS (e.inverse.obj X) a b hab h1 h2
  have h2 : Triangle.mk (e.functor.map f) (e.functor.map g)
      (e.functor.map h ≫ (e.functor.commShiftIso (1 : ℤ)).hom.app (e.inverse.obj X)) ∈
        distTriang (DerivedCategory.Bounded C') := e.functor.map_distinguished _ hG
  let c : X ≅ e.functor.obj (e.inverse.obj X) := (e.counitIso.app X).symm
  have h3 : Triangle.mk (c.hom ≫ e.functor.map f) (e.functor.map g)
      ((e.functor.map h ≫ (e.functor.commShiftIso (1 : ℤ)).hom.app (e.inverse.obj X)) ≫
      ((shiftFunctor _ (1 : ℤ)).map c.inv)) ∈ distTriang (DerivedCategory.Bounded C') := by
    refine tri_congr h2 c (Iso.refl _) (Iso.refl _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    have hc : ((shiftFunctor _ (1 : ℤ)).map c.inv) ≫ ((shiftFunctor _ (1 : ℤ)).map c.hom) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, c.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [Category.assoc, hc]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨G0, G1, (c.hom ≫ e.functor.map f).hom, (e.functor.map g).hom, _,
    DerivedCategory.Bounded.ι.map_distinguished _ h3, h0, h1, ?_⟩
  intro Z hZ k
  obtain ⟨k', hk'⟩ := e.functor.map_surjective (c.inv ≫ ObjectProperty.homMk k)
  obtain ⟨l, hl⟩ := hf Z hZ k'
  refine ⟨(e.functor.map l).hom, ?_⟩
  have h4 : (ObjectProperty.homMk k : X ⟶ e.functor.obj Z) =
      (c.hom ≫ e.functor.map f) ≫ e.functor.map l := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ← hl, hk', c.hom_inv_id_assoc]
  exact congrArg (fun m => m.hom) h4

end Core

section Amplitude

universe w' v' u'

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']

theorem inverse_triangulated (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C')
    [e.functor.CommShift ℤ] [h : e.functor.IsTriangulated] :
    ∃ _ : e.inverse.CommShift ℤ, e.inverse.IsTriangulated := by
  let _ := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  exact ⟨_, e.toAdjunction.isTriangulated_rightAdjoint⟩

theorem bounded_tri {X Y Z : DerivedCategory.Bounded C} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    {h : Z.obj ⟶ X.obj⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang (DerivedCategory C)) :
    ∃ h' : Z ⟶ X⟦(1 : ℤ)⟧, Triangle.mk (ObjectProperty.homMk f : X ⟶ Y)
      (ObjectProperty.homMk g : Y ⟶ Z) h' ∈ distTriang (DerivedCategory.Bounded C) := by
  refine ⟨ObjectProperty.homMk (h ≫ (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).inv.app X),
    (DerivedCategory.Bounded.ι.map_distinguished_iff _).1 ?_⟩
  refine tri_congr hT (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h3 : (h ≫ (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).inv.app X) ≫
        (DerivedCategory.Bounded.ι.commShiftIso (1 : ℤ)).hom.app X = h := by
      rw [Category.assoc, Iso.inv_hom_id_app]
      exact Category.comp_id h
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.comp_id _).trans (h3.trans (Category.id_comp _).symm))

/-- The preimage of `N` under the equivalence lives in degrees `[a, b]`. -/
def Amp (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C') (a b : ℤ) (N : C') : Prop :=
  (e.inverse.obj (Sb N)).obj.IsGE a ∧ (e.inverse.obj (Sb N)).obj.IsLE b

theorem Amp.ext {e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C'}
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] {a b : ℤ} {S : ShortComplex C'}
    (hS : S.ShortExact) (h1 : Amp e a b S.X₁) (h3 : Amp e a b S.X₃) : Amp e a b S.X₂ := by
  obtain ⟨d, hd⟩ := single_tri hS 0
  obtain ⟨d', hd'⟩ := bounded_tri (X := Sb S.X₁) (Y := Sb S.X₂) (Z := Sb S.X₃) hd
  obtain ⟨_, _⟩ := inverse_triangulated e
  have hT := DerivedCategory.Bounded.ι.map_distinguished _
    (e.inverse.map_distinguished _ hd')
  exact ⟨TStructure.t.isGE₂ _ hT a h1.1 h3.1, TStructure.t.isLE₂ _ hT b h1.2 h3.2⟩

omit [HasDerivedCategory.{w} C] in
theorem isZero_retract {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) (hY : IsZero Y) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← h, hY.eq_of_tgt f 0, zero_comp]

theorem Amp.retract {e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C'} {a b : ℤ}
    {X Y : C'} (hY : Amp e a b Y) (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) : Amp e a b X := by
  let F : Sb X ⟶ Sb Y := ObjectProperty.homMk ((singleFunctor C' 0).map f)
  let G : Sb Y ⟶ Sb X := ObjectProperty.homMk ((singleFunctor C' 0).map g)
  have h1 : F ≫ G = 𝟙 (Sb X) := ObjectProperty.hom_ext _ (by
    change (singleFunctor C' 0).map f ≫ (singleFunctor C' 0).map g = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id])
  have h2 : e.inverse.map F ≫ e.inverse.map G = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, h1, CategoryTheory.Functor.map_id]
  have h3 : (e.inverse.map F).hom ≫ (e.inverse.map G).hom = 𝟙 _ :=
    congrArg (fun m => m.hom) h2
  have h4 : ∀ i, (homologyFunctor C i).map (e.inverse.map F).hom ≫
      (homologyFunctor C i).map (e.inverse.map G).hom = 𝟙 _ := fun i => by
    rw [← CategoryTheory.Functor.map_comp, h3, CategoryTheory.Functor.map_id]
  exact ⟨(isGE_iff _ _).2 fun i hi => isZero_retract _ _ (h4 i) ((isGE_iff _ _).1 hY.1 i hi),
    (isLE_iff _ _).2 fun i hi => isZero_retract _ _ (h4 i) ((isLE_iff _ _).1 hY.2 i hi)⟩

end Amplitude

section Final

open OMA.S_mo_317644

/-- X is a direct summand of a finite power of M. -/
def SplitPower {B : Type} [Ring B] (M X : FGModuleCat.{0} B) : Prop :=
  ∃ (n : ℕ) (i : X →ₗ[B] (Fin n → M)) (p : (Fin n → M) →ₗ[B] X),
    Function.LeftInverse p i

/-- An exact N → M₀ → M₁ → 0 with M₀, M₁ summands of powers of M, along which maps to M extend. -/
def HasCoapproximation {B : Type} [Ring B] (M N : FGModuleCat.{0} B) : Prop :=
  ∃ (M₀ M₁ : FGModuleCat.{0} B) (i : N →ₗ[B] M₀) (p : M₀ →ₗ[B] M₁),
    SplitPower M M₀ ∧ SplitPower M M₁ ∧ Function.Exact i p ∧ Function.Surjective p ∧
    ∀ f : N →ₗ[B] M, ∃ g : M₀ →ₗ[B] M, g.comp i = f

section Dual

variable (k B : Type) [Field k] [Ring B] [Algebra k B]

/-- The `k`-dual of the right module `B`, a left `B`-module. -/
def DualMod : Type := B →ₗ[k] k

noncomputable instance : AddCommGroup (DualMod k B) := inferInstanceAs (AddCommGroup (B →ₗ[k] k))
noncomputable instance : Module k (DualMod k B) := inferInstanceAs (Module k (B →ₗ[k] k))

variable {k B} in
/-- The underlying linear form. -/
def ev (f : DualMod k B) : B →ₗ[k] k := f

variable {k B} in
theorem dual_ext {f g : DualMod k B} (h : ∀ c, ev f c = ev g c) : f = g := LinearMap.ext h

noncomputable instance : Module B (DualMod k B) where
  smul b f := (ev f).comp (LinearMap.mulRight k b)
  one_smul f := dual_ext fun c => congrArg (ev f) (mul_one c)
  mul_smul b b' f := dual_ext fun c => congrArg (ev f) (mul_assoc c b b').symm
  smul_zero _ := dual_ext fun _ => rfl
  smul_add _ _ _ := dual_ext fun _ => rfl
  add_smul b b' f := dual_ext fun c =>
    (congrArg (ev f) (mul_add c b b')).trans (map_add (ev f) _ _)
  zero_smul f := dual_ext fun c =>
    (congrArg (ev f) (mul_zero c)).trans (map_zero (ev f))

instance : IsScalarTower k B (DualMod k B) where
  smul_assoc r b f := dual_ext fun c =>
    (congrArg (ev f) (mul_smul_comm r c b)).trans (map_smul (ev f) r _)

variable {k B}

/-- The `B`-linear map to the dual module given by a `k`-linear form. -/
def toDual {Y : Type} [AddCommGroup Y] [Module B Y] [Module k Y] [IsScalarTower k B Y]
    (g : Y →ₗ[k] k) : Y →ₗ[B] DualMod k B where
  toFun y := g.comp ((LinearMap.toSpanSingleton B Y y).restrictScalars k)
  map_add' y y' := dual_ext fun c => (congrArg g (smul_add c y y')).trans (map_add g _ _)
  map_smul' b y := dual_ext fun c => congrArg g (smul_smul c b y)

theorem dual_extend {X Y : Type} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
    (m : X →ₗ[B] Y) (hm : Function.Injective m) (f : X →ₗ[B] DualMod k B) :
    ∃ g : Y →ₗ[B] DualMod k B, g.comp m = f := by
  let _ : Module k X := Module.compHom X (algebraMap k B)
  let _ : Module k Y := Module.compHom Y (algebraMap k B)
  have : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k B Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f0 : X →ₗ[k] k :=
    { toFun := fun x => ev (f x) 1
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by
        have h1 : f (r • x) = r • f x := (f.restrictScalars k).map_smul r x
        rw [h1]; rfl }
  obtain ⟨l, hl⟩ := (m.restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hm)
  refine ⟨toDual (f0.comp l), LinearMap.ext fun x => dual_ext fun c => ?_⟩
  have h2 : l (c • m x) = c • x := by
    rw [← map_smul]
    exact LinearMap.congr_fun hl (c • x)
  have h3 : ev (f (c • x)) 1 = ev (f x) c := by
    rw [map_smul]
    exact congrArg (ev (f x)) (one_mul c)
  exact (congrArg f0 h2).trans h3

variable [FiniteDimensional k B]

instance dual_finite : Module.Finite B (DualMod k B) := by
  have : Module.Finite k (DualMod k B) := inferInstanceAs (Module.Finite k (B →ₗ[k] k))
  exact Module.Finite.of_restrictScalars_finite k B _

theorem dual_embed (X : Type) [AddCommGroup X] [Module B X] [Module.Finite B X] :
    ∃ (n : ℕ) (j : X →ₗ[B] (Fin n → DualMod k B)), Function.Injective j := by
  let _ : Module k X := Module.compHom X (algebraMap k B)
  have : IsScalarTower k B X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite k X := Module.Finite.trans B X
  let β := Module.finBasis k X
  refine ⟨_, LinearMap.pi fun i => toDual (β.coord i), ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine β.forall_coord_eq_zero_iff.1 fun i => ?_
  have h1 : ev (toDual (B := B) (β.coord i) x) 1 = 0 :=
    LinearMap.congr_fun (congrFun hx i) 1
  exact (congrArg (β.coord i) (one_smul B x)).symm.trans h1

variable [IsNoetherianRing B]

theorem fg_injective {X Y : FGModuleCat.{0} B} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : (forget₂ (FGModuleCat.{0} B) (ModuleCat.{0} B)).PreservesMonomorphisms :=
    preservesMonomorphisms_of_preservesLimitsOfShape _
  have h : Mono ((forget₂ (FGModuleCat.{0} B) (ModuleCat.{0} B)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 h

theorem fg_mono {X Y : FGModuleCat.{0} B} (f : X ⟶ Y) (hf : Function.Injective f.hom.hom) :
    Mono f := by
  have h : Mono ((forget₂ (FGModuleCat.{0} B) (ModuleCat.{0} B)).map f) :=
    (ModuleCat.mono_iff_injective _).2 hf
  exact (forget₂ (FGModuleCat.{0} B) (ModuleCat.{0} B)).mono_of_mono_map h

theorem dual_pow_injective (n : ℕ) :
    Injective (FGModuleCat.of B (Fin n → DualMod k B)) where
  factors {X Y} f m hm := by
    choose g hg using fun i => dual_extend (k := k) m.hom.hom (fg_injective m)
      ((LinearMap.proj i).comp f.hom.hom)
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.pi g)), FGModuleCat.hom_ext
      (LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (hg i) x)⟩

end Dual

section Assemble

universe w₂

variable {B : Type} [Ring B] [IsNoetherianRing B]

theorem fg_exact {S : ShortComplex (FGModuleCat.{0} B)} :
    S.Exact ↔ Function.Exact S.f.hom.hom S.g.hom.hom := by
  rw [← S.exact_map_iff_of_faithful (forget₂ (FGModuleCat.{0} B) (ModuleCat.{0} B))]
  exact ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _

theorem fg_minimal [IsArtinianRing B] [HasDerivedCategory.{w} (FGModuleCat.{0} B)]
    [EnoughInjectives (FGModuleCat.{0} B)] (Y : DerivedCategory (FGModuleCat.{0} B))
    (hY : TStructure.t.bounded Y) :
    ∃ (R : FGModuleCat.{0} B) (f : (singleFunctor (FGModuleCat.{0} B) 0).obj R ⟶ Y),
      RightApprox f ∧
        ∀ φ : R ⟶ R, (singleFunctor (FGModuleCat.{0} B) 0).map φ ≫ f = f → IsIso φ := by
  let s : Set ℕ∞ := {x | ∃ (R : FGModuleCat.{0} B)
    (f : (singleFunctor (FGModuleCat.{0} B) 0).obj R ⟶ Y), RightApprox f ∧ Module.length B R = x}
  have hs : s.Nonempty := by
    obtain ⟨R, f, hf⟩ := exists_rightApprox Y hY
    exact ⟨_, R, f, hf, rfl⟩
  obtain ⟨x, ⟨R, f, hf, hx⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ∞)) s hs
  refine ⟨R, f, hf, fun φ hφ => ?_⟩
  have hsurj : Function.Surjective φ.hom.hom := by
    by_contra hns
    have hlt : Module.length B (LinearMap.range φ.hom.hom) < Module.length B R :=
      Submodule.length_lt fun h => hns (LinearMap.range_eq_top.1 h)
    let R1 : FGModuleCat.{0} B := FGModuleCat.of B (LinearMap.range φ.hom.hom)
    let p : R ⟶ R1 := ObjectProperty.homMk (ModuleCat.ofHom φ.hom.hom.rangeRestrict)
    let i : R1 ⟶ R := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.range φ.hom.hom).subtype)
    have hpi : p ≫ i = φ := FGModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    refine hmin (Module.length B R1) ⟨R1, (singleFunctor (FGModuleCat.{0} B) 0).map i ≫ f, ?_, rfl⟩
      (hx ▸ hlt)
    intro N k
    obtain ⟨l, hl⟩ := hf N k
    refine ⟨l ≫ p, ?_⟩
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc, hpi,
      CategoryTheory.Functor.map_comp, Category.assoc, hφ, hl]
  have h1 : Epi φ := fg_epi φ hsurj
  have h2 : Mono φ := fg_mono φ (IsNoetherian.injective_of_surjective_endomorphism _ hsurj)
  exact isIso_of_mono_of_epi φ

theorem fg_shortExact {X Y Z : Type} [AddCommGroup X] [Module B X] [Module.Finite B X]
    [AddCommGroup Y] [Module B Y] [Module.Finite B Y] [AddCommGroup Z] [Module B Z]
    [Module.Finite B Z] (f : X →ₗ[B] Y) (g : Y →ₗ[B] Z) (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) :
    ∃ w, (ShortComplex.mk (FGModuleCat.ofHom f) (FGModuleCat.ofHom g) w).ShortExact := by
  have w : FGModuleCat.ofHom f ≫ FGModuleCat.ofHom g = 0 :=
    FGModuleCat.hom_ext (LinearMap.ext fun x => h.apply_apply_eq_zero x)
  exact ⟨w, { exact := fg_exact.2 h, mono_f := fg_mono _ hf, epi_g := fg_epi _ hg }⟩

theorem exists_amp [IsArtinianRing B] {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w₂} (FGModuleCat.{0} B)]
    (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded (FGModuleCat.{0} B))
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] :
    ∃ a b : ℤ, a ≤ b ∧ ∀ N : FGModuleCat.{0} B, Amp e a b N := by
  let Q := B ⧸ Ring.jacobson B
  obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := (e.inverse.obj (Sb (FGModuleCat.of B Q))).property
  have hQ : Amp e (min a0 b0) b0 (FGModuleCat.of B Q) :=
    ⟨TStructure.t.isGE_of_ge _ (min a0 b0) a0 (min_le_left _ _), hb0⟩
  refine ⟨min a0 b0, b0, min_le_right _ _, ?_⟩
  have hss : IsSemisimpleModule B Q := by
    have : RingHomSurjective (Ideal.Quotient.mk (Ring.jacobson B)) :=
      ⟨Ideal.Quotient.mk_surjective⟩
    let l : Q →ₛₗ[Ideal.Quotient.mk (Ring.jacobson B)] Q :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun b x => by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          rfl }
    exact (l.isSemisimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  have hsimple : ∀ (S : Type) [AddCommGroup S] [Module B S] [Module.Finite B S]
      [IsSimpleModule B S], Amp e (min a0 b0) b0 (FGModuleCat.of B S) := by
    intro S _ _ _ hS
    obtain ⟨I, hI, ⟨q⟩⟩ := isSimpleModule_iff_quot_maximal.1 hS
    let g : Q →ₗ[B] S := q.symm.toLinearMap.comp
      (Submodule.factor (Ring.jacobson_le_of_isMaximal I))
    have hg : Function.Surjective g :=
      q.symm.surjective.comp (Submodule.factor_surjective _)
    obtain ⟨f, hf⟩ := IsSemisimpleModule.lifting_property g hg LinearMap.id
    exact hQ.retract (FGModuleCat.ofHom f) (FGModuleCat.ofHom g) (FGModuleCat.hom_ext hf)
  have hall : ∀ (M : Type) [AddCommGroup M] [Module B M] (_ : IsFiniteLength B M)
      [Module.Finite B M], Amp e (min a0 b0) b0 (FGModuleCat.of B M) := by
    intro M _ _ h
    induction h with
    | of_subsingleton =>
      intro _
      exact hQ.retract 0 0 (FGModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _))
    | @of_simple_quotient M _ _ N hN h ih =>
      intro _
      obtain ⟨w, hS⟩ := fg_shortExact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N)
      exact Amp.ext hS ih (hsimple (M ⧸ N))
  intro N
  exact hall N (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)

omit [IsNoetherianRing B] in
theorem Add.splitPower {M X : FGModuleCat.{0} B} (h : Add M X) : SplitPower M X := by
  obtain ⟨ι, _, a, b, h⟩ := h
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, LinearMap.pi fun j => (a (σ.symm j)).hom.hom,
    ∑ j, (b (σ.symm j)).hom.hom.comp (LinearMap.proj j), fun x => ?_⟩
  let ψ : (X ⟶ X) →+ X :=
    { toFun := fun f => f.hom.hom x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h1 : ψ (∑ j, a j ≫ b j) = x := congrArg ψ h
  rw [map_sum, ← σ.symm.sum_comp] at h1
  rw [LinearMap.sum_apply]
  exact h1

omit [IsNoetherianRing B] in
theorem add_pow (J : FGModuleCat.{0} B) (n : ℕ) : Add J (FGModuleCat.of B (Fin n → J)) := by
  refine ⟨Fin n, inferInstance, fun j => ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.proj j)),
    fun j => ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.single B (fun _ => J) j)), ?_⟩
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let ψ : (FGModuleCat.of B (Fin n → J) ⟶ FGModuleCat.of B (Fin n → J)) →+ (Fin n → J) :=
    { toFun := fun f => f.hom.hom x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (map_sum ψ _ _).trans (Finset.univ_sum_single x)

end Assemble

end Final

end OMA.H9b

namespace OMA.H4

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian OMA.S_mo_317644
open OMA.H9b (SplitPower HasCoapproximation)


noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private def mkSC {R : Type} [Ring R] {X Y Z : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Function.Exact f g) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk f g h.linearMap_comp_eq_zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private lemma mkSC_exact {R : Type} [Ring R] {X Y Z : Type}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (mkSC f g h).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => (h x).mp hx
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

private abbrev EndRing {B : Type} [Ring B] (M : FGModuleCat.{0} B) := Module.End B M

section Endomorphisms

variable {B : Type} [Ring B] (M : FGModuleCat.{0} B)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private def coords (n : ℕ) : ((Fin n → M) →ₗ[B] M) ≃ₗ[EndRing M] (Fin n → EndRing M) :=
  (LinearMap.lsum B (fun _ : Fin n => (M : Type)) (EndRing M)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private lemma projHomPower (n : ℕ) : Projective (ModuleCat.of (EndRing M) ((Fin n → M) →ₗ[B] M)) := by
  classical
  exact Projective.of_iso (coords M n).symm.toModuleIso
    (ModuleCat.projective_of_free (Pi.basisFun (EndRing M) (Fin n)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private lemma homProjective (X : FGModuleCat.{0} B) (h : SplitPower M X) :
    Projective (ModuleCat.of (EndRing M) (X →ₗ[B] M)) := by
  obtain ⟨n, i, p, hp⟩ := h
  letI := projHomPower M n
  let r : Retract (ModuleCat.of (EndRing M) (X →ₗ[B] M))
      (ModuleCat.of (EndRing M) ((Fin n → M) →ₗ[B] M)) :=
    { i := ModuleCat.ofHom (LinearMap.lcomp (EndRing M) M p)
      r := ModuleCat.ofHom (LinearMap.lcomp (EndRing M) M i)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        apply LinearMap.ext
        intro x
        change f (p (i x)) = f x
        rw [hp x] }
  exact r.projective

/-- Hom(-, M) turns a coapproximation into a projective resolution of length one. -/
private lemma homBound (N : FGModuleCat.{0} B) (h : HasCoapproximation M N) :
    HasProjectiveDimensionLE (ModuleCat.of (EndRing M) (N →ₗ[B] M)) 1 := by
  obtain ⟨M₀, M₁, i, p, h₀, h₁, hex, hp, hi⟩ := h
  have hex' : Function.Exact (LinearMap.lcomp (EndRing M) M p)
      (LinearMap.lcomp (EndRing M) M i) := by
    intro u
    change u.comp i = 0 ↔ ∃ v : M₁ →ₗ[B] M, v.comp p = u
    constructor
    · intro hu
      have hu' : LinearMap.ker p ≤ LinearMap.ker u := by
        intro x hx
        obtain ⟨y, rfl⟩ := (hex x).mp hx
        exact LinearMap.congr_fun hu y
      refine ⟨((LinearMap.ker p).liftQ u hu').comp
        (p.quotKerEquivOfSurjective hp).symm.toLinearMap, ?_⟩
      apply LinearMap.ext
      intro x
      have hx : (p.quotKerEquivOfSurjective hp).symm (p x) = (LinearMap.ker p).mkQ x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      change (LinearMap.ker p).liftQ u hu' ((p.quotKerEquivOfSurjective hp).symm (p x)) = u x
      rw [hx]
      rfl
    · rintro ⟨v, rfl⟩
      apply LinearMap.ext
      intro x
      change v (p (i x)) = 0
      rw [(hex (i x)).mpr ⟨x, rfl⟩, map_zero]
  have hS : (mkSC _ _ hex').ShortExact :=
    mkSC_exact _ _ _ (LinearMap.lcomp_injective_of_surjective p hp) hi
  have hS₂ : Projective (mkSC _ _ hex').X₂ := homProjective M M₀ h₀
  have hS₁ : HasProjectiveDimensionLT (mkSC _ _ hex').X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (homProjective M M₁ h₁)
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0 hS₂).2 hS₁

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
set_option maxHeartbeats 800000 in
/-- A finite set of generators of a left ideal gives a map of powers of M.
    The maps that vanish on its image are the maps from its cokernel. -/
private lemma cyclicBound [IsNoetherianRing (EndRing M)]
    (h : ∀ N : FGModuleCat.{0} B, HasCoapproximation M N) (I : Submodule (EndRing M) (EndRing M)) :
    HasProjectiveDimensionLE (ModuleCat.of (EndRing M) (EndRing M ⧸ I)) 3 := by
  classical
  let E := EndRing M
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' (EndRing M) I
  let d : M →ₗ[B] (Fin n → M) := LinearMap.pi fun j => (r (Pi.single j 1) : E)
  let f : ((Fin n → M) →ₗ[B] M) →ₗ[E] E := LinearMap.lcomp E M d
  have he : f.comp (coords M n).symm.toLinearMap = I.subtype.comp r := by
    apply (Pi.basisFun E (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    apply LinearMap.ext
    intro x
    change LinearMap.lsum B (fun _ : Fin n => (M : Type)) E (Pi.single j 1) (d x) = _
    simp [LinearMap.lsum_apply, Pi.single_apply, d]
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  have hfr : LinearMap.range f = I := by
    rw [← LinearMap.range_comp_of_range_eq_top f
      (LinearMap.range_eq_top.mpr (coords M n).symm.surjective), he,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hr),
      Submodule.range_subtype]
  let Q := FGModuleCat.of B ((Fin n → M) ⧸ LinearMap.range d)
  let q : (Fin n → M) →ₗ[B] Q := (LinearMap.range d).mkQ
  let g := LinearMap.lcomp E M q
  have hex : Function.Exact g f := by
    intro u
    change u.comp d = 0 ↔ ∃ v : Q →ₗ[B] M, v.comp q = u
    constructor
    · intro hu
      have hu' : LinearMap.range d ≤ LinearMap.ker u := by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.congr_fun hu x
      exact ⟨(LinearMap.range d).liftQ u hu', Submodule.liftQ_mkQ _ _ _⟩
    · rintro ⟨v, rfl⟩
      apply LinearMap.ext
      intro x
      change v (q (d x)) = 0
      have hx : q (d x) = 0 := by
        change d x ∈ LinearMap.ker ((LinearMap.range d).mkQ)
        rw [Submodule.ker_mkQ]
        exact LinearMap.mem_range_self d x
      rw [hx, map_zero]
  let f' := f.codRestrict I (fun x => hfr ▸ LinearMap.mem_range_self f x)
  have hf' : Function.Surjective f' := by
    intro x
    have hx : (x : E) ∈ LinearMap.range f := hfr.symm ▸ x.property
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, Subtype.ext hy⟩
  have hex' : Function.Exact g f' := fun u =>
    (Subtype.ext_iff (a1 := f' u) (a2 := 0)).trans (hex u)
  let S := mkSC g f' hex'
  let T := mkSC I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I)
  have hS : S.ShortExact := mkSC_exact _ _ _ (LinearMap.lcomp_injective_of_surjective q
    (LinearMap.range d).mkQ_surjective) hf'
  have hT : T.ShortExact := mkSC_exact _ _ _ Subtype.val_injective I.mkQ_surjective
  have hS₂ : Projective S.X₂ := projHomPower M n
  have hT₂ : Projective T.X₂ := by
    change Projective (ModuleCat.of E E)
    exact ModuleCat.projective_of_free (Module.Basis.singleton Unit E)
  have hQ : HasProjectiveDimensionLT S.X₁ 2 := homBound M Q (h Q)
  have hI : HasProjectiveDimensionLT T.X₁ 3 := (hS.hasProjectiveDimensionLT_X₃_iff 1 hS₂).2 hQ
  exact (hT.hasProjectiveDimensionLT_X₃_iff 2 hT₂).2 hI

end Endomorphisms

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private lemma baerFromExt {R : Type} [Ring R] (N : ModuleCat.{0} R)
    (h : ∀ I : Submodule R R, Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) N 1)) :
    Injective N := by
  apply (Module.injective_iff_injective_object R N).mp
  apply Module.Baer.iff_injective.mp
  intro I f
  let S := mkSC I.subtype I.mkQ (LinearMap.exact_subtype_mkQ I)
  have hS : S.ShortExact := mkSC_exact _ _ _ Subtype.val_injective I.mkQ_surjective
  let t : S.X₁ ⟶ N := ModuleCat.ofHom f
  have hz : hS.extClass.comp (Ext.mk₀ t) (show 1 + 0 = 1 from rfl) = 0 :=
    (h I).elim _ _
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hS N (Ext.mk₀ t) (n₁ := 1) rfl hz
  refine ⟨(Ext.homEquiv₀ e).hom, ?_⟩
  rw [← Ext.mk₀_homEquiv₀_apply e, Ext.mk₀_comp_mk₀] at he
  have he' := Ext.homEquiv₀.symm.injective he
  intro x hx
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he') (⟨x, hx⟩ : I)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private def cosyz {R : Type} [Ring R] (N : ModuleCat.{0} R) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.cokernelSequence (Injective.ι N)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-317644.R1.H1.lean (via LTS Wiki), credit @bigdegenenergy
private lemma cosyz_exact {R : Type} [Ring R] (N : ModuleCat.{0} R) : (cosyz N).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := inferInstanceAs (Mono (Injective.ι N))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι N)))

/-- Injective dimension is tested on cyclic modules. -/
private lemma injBound {R : Type} [Ring R] (n : ℕ) : ∀ N : ModuleCat.{0} R,
    (∀ I : Submodule R R, Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) N (n + 1))) →
    HasInjectiveDimensionLT N (n + 1) := by
  induction n with
  | zero =>
    intro N h
    exact injective_iff_hasInjectiveDimensionLT_one.mp (baerFromExt N h)
  | succ n ih =>
    intro N h
    let S := cosyz N
    have hS : S.ShortExact := cosyz_exact N
    have hS₂ : Injective S.X₂ := inferInstanceAs (Injective (Injective.under N))
    have hS₃ : HasInjectiveDimensionLT S.X₃ (n + 1) := by
      apply ih
      intro I
      have step (e : Ext (ModuleCat.of R (R ⧸ I)) S.X₃ (n + 1)) : e = 0 := by
        obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ _ hS e (n₁ := n + 2) rfl
          ((h I).elim _ _)
        have hv' : v = 0 := Ext.eq_zero_of_injective (n := n) v
        rw [hv', Ext.zero_comp] at hv
        exact hv.symm
      exact ⟨fun a b => (step a).trans (step b).symm⟩
    letI := injective_iff_hasInjectiveDimensionLT_one.mp hS₂
    exact hS.hasInjectiveDimensionLT_X₁ (n + 1) hS₃
      (hasInjectiveDimensionLT_of_ge S.X₂ 1 _ (by omega))

/-- Projective dimension of all modules is bounded by that of the cyclic ones. -/
private lemma allBound {R : Type} [Ring R] (d : ℕ)
    (h : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) d)
    (Y : ModuleCat.{0} R) : HasProjectiveDimensionLE Y d := by
  apply HasProjectiveDimensionLT.mk
  intro n hn N x
  letI : HasInjectiveDimensionLT N (d + 1) := injBound d N fun I => by
    letI := h I
    exact ⟨fun a b => (Ext.eq_zero_of_hasProjectiveDimensionLT a (d + 1) le_rfl).trans
      (Ext.eq_zero_of_hasProjectiveDimensionLT b (d + 1) le_rfl).symm⟩
  exact Ext.eq_zero_of_hasInjectiveDimensionLT x (d + 1) hn

theorem hasProjectiveDimensionLE_three (k : Type) {B : Type} [Field k] [Ring B] [Algebra k B]
    [FiniteDimensional k B] (M : FGModuleCat.{0} B)
    (h : ∀ N : FGModuleCat.{0} B, HasCoapproximation M N)
    (Y : ModuleCat.{0} (Module.End B M)) : HasProjectiveDimensionLE Y 3 := by
  letI : Module k M := Module.restrictScalars k B M
  letI : IsScalarTower k B M := IsScalarTower.restrictScalars k B M
  letI : Module.Finite k M := Module.Finite.trans B M
  letI : IsNoetherianRing (Module.End B M) := IsNoetherianRing.of_finite k _
  exact allBound 3 (cyclicBound M h) Y

/-- The approximation criterion, with M₀ and M₁ any summands of powers of M. -/
theorem representationDimensionLEThree_of_coapproximation (k : Type) {B : Type} [Field k] [Ring B]
    [Algebra k B] [FiniteDimensional k B] (M : FGModuleCat.{0} B) (hM : GeneratorCogenerator M)
    (h : ∀ N : FGModuleCat.{0} B, HasCoapproximation M N) : RepresentationDimensionLEThree B :=
  ⟨M, hM, hasProjectiveDimensionLE_three k M h⟩

end

end OMA.H4

namespace OMA.H9b

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory
open scoped ZeroObject

universe w v u w' v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Right orthogonality in degree one to the projectives of the heart. -/
def NoExt (W : DerivedCategory C) : Prop :=
  ∀ (P : C) [Projective P] (f : (singleFunctor C 0).obj P ⟶ W⟦(1 : ℤ)⟧), f = 0

theorem noExt_of_le {W : DerivedCategory C} [W.IsLE 0] : NoExt W := by
  intro P _ f
  have h : (W⟦(1 : ℤ)⟧).IsLE (-1) := TStructure.t.isLE_shift W 0 1 (-1)
  exact proj_vanish (n := -1) (by decide) f

theorem noExt_single (X : C) : NoExt ((singleFunctor C 0).obj X) :=
  noExt_of_le

theorem noExt_shift_single (X : C) : NoExt (((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧) := by
  have h : (((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧).IsLE (-1) :=
    TStructure.t.isLE_shift _ 0 1 (-1)
  have h' := TStructure.t.isLE_of_le (((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧) (-1) 0
  exact noExt_of_le

/-- The fibre of a left approximation by projectives. -/
structure Frame (X : C) where
  K : DerivedCategory C
  Q : C
  proj : Projective Q
  κ : K ⟶ (singleFunctor C 0).obj X
  e : (singleFunctor C 0).obj X ⟶ (singleFunctor C 0).obj Q
  ν : (singleFunctor C 0).obj Q ⟶ K⟦(1 : ℤ)⟧
  tri : Triangle.mk κ e ν ∈ distTriang (DerivedCategory C)
  orth : ∀ (P : C) [Projective P] (f : K ⟶ (singleFunctor C 0).obj P), f = 0

/-- Dually, complete a right projective approximation of G shifted by one. -/
structure Twist (G W : DerivedCategory C) where
  T : C
  proj : Projective T
  u : G ⟶ W
  v : W ⟶ (singleFunctor C 0).obj T
  w : (singleFunctor C 0).obj T ⟶ G⟦(1 : ℤ)⟧
  tri : Triangle.mk u v w ∈ distTriang (DerivedCategory C)
  orth : NoExt W

theorem frame_of_approx {X Q : C} [Projective Q] (e : X ⟶ Q)
    (he : ∀ (P : C) [Projective P] (f : X ⟶ P), ∃ g, f = e ≫ g) :
    Nonempty (Frame X) := by
  obtain ⟨K, κ, ν, hT⟩ := distinguished_cocone_triangle₁ ((singleFunctor C 0).map e)
  refine ⟨⟨K, Q, inferInstance, κ, _, ν, hT, ?_⟩⟩
  intro P hP f
  obtain ⟨g, hg⟩ := (extend_iff hT f).1 (noExt_single P Q _)
  obtain ⟨g', rfl⟩ := (singleFunctor C 0).map_surjective g
  obtain ⟨l, hl⟩ := he P g'
  have hκ : κ ≫ (singleFunctor C 0).map e = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [hg, hl, CategoryTheory.Functor.map_comp, ← Category.assoc, hκ, zero_comp]

theorem exists_twist [EnoughInjectives C] [EnoughProjectives C] (G : DerivedCategory C)
    (hG : TStructure.t.bounded G) :
    ∃ W, Nonempty (Twist G W) ∧ TStructure.t.bounded W := by
  have hb : TStructure.t.bounded (G⟦(1 : ℤ)⟧) := by
    obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hG
    exact ⟨⟨a - 1, TStructure.t.isGE_shift G a 1 (a - 1)⟩,
      ⟨b - 1, TStructure.t.isLE_shift G b 1 (b - 1)⟩⟩
  obtain ⟨R, r, hr⟩ := exists_rightApprox _ hb
  let w := (singleFunctor C 0).map (Projective.π R) ≫ r
  obtain ⟨W, u, v, hT⟩ := distinguished_cocone_triangle₂ w
  refine ⟨W, ⟨⟨Projective.over R, inferInstance, u, v, w, hT, ?_⟩⟩,
    TStructure.t.bounded.ext_of_isTriangulatedClosed₂ _ hT hG (single_bounded _ 0)⟩
  intro P hP f
  obtain ⟨l, hl⟩ : ∃ l, f = l ≫ ((shiftFunctor _ (1 : ℤ)).map u) :=
    Triangle.coyoneda_exact₂ _ (shifted_tri hT) f (noExt_single (Projective.over R) P _)
  obtain ⟨m, hm⟩ := hr P l
  have h0 : w ≫ ((shiftFunctor _ (1 : ℤ)).map u) = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have h1 : l = (singleFunctor C 0).map (Projective.factorThru m (Projective.π R)) ≫ w := by
    unfold w
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Projective.factorThru_comp, hm]
  rw [hl, h1, Category.assoc, h0, comp_zero]

variable {X Z : C} {G W : DerivedCategory C}

theorem Frame.extend (F : Frame X) (h : NoExt W) (f : F.K ⟶ W) :
    ∃ g, f = F.κ ≫ g := by
  have := F.proj
  exact (extend_iff F.tri f).1 (h F.Q _)

theorem Frame.detect (F : Frame X) (h : NoExt W)
    (f : (singleFunctor C 0).obj X ⟶ W⟦(1 : ℤ)⟧) (hf : F.κ ≫ f = 0) : f = 0 := by
  have := F.proj
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ F.tri f hf
  exact hg.trans ((congrArg (F.e ≫ ·) (h F.Q g)).trans comp_zero)

theorem Twist.lift (t : Twist G W) (F : Frame X) (a : F.K ⟶ W) :
    ∃ f, a = f ≫ t.u := by
  have := t.proj
  exact Triangle.coyoneda_exact₂ _ t.tri a (F.orth t.T _)

theorem Twist.detect (t : Twist G W) (F : Frame X)
    (f : F.K ⟶ G⟦(1 : ℤ)⟧) (hf : f ≫ ((shiftFunctor _ (1 : ℤ)).map t.u) = 0) : f = 0 := by
  have := t.proj
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ t.tri f hf
  exact hg.trans ((congrArg (· ≫ t.w) (F.orth t.T g)).trans zero_comp)

/-- Test objects on the module side of the two approximations. -/
def Tests (𝒢 : DerivedCategory C → Prop) (W : DerivedCategory C) : Prop :=
  (∃ P : C, Projective P ∧ (singleFunctor C 0).obj P = W) ∨
  ∃ G, 𝒢 G ∧ Nonempty (Twist G W)

variable {𝒢 : DerivedCategory C → Prop}

theorem lift_class (F : Frame X) (H : Frame Z)
    (δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧)
    (hd : δ ≫ ((shiftFunctor _ (1 : ℤ)).map F.e) = 0) :
    ∃ θ : H.K ⟶ F.K⟦(1 : ℤ)⟧, θ ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ) = H.κ ≫ δ := by
  obtain ⟨θ, hθ⟩ : ∃ θ, H.κ ≫ δ = θ ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ) :=
    Triangle.coyoneda_exact₂ _ (shifted_tri F.tri) (H.κ ≫ δ)
      (by change (H.κ ≫ δ) ≫ ((shiftFunctor _ (1 : ℤ)).map F.e) = 0
          rw [Category.assoc, hd, comp_zero])
  exact ⟨θ, hθ.symm⟩

theorem kill_of_twist (F : Frame X) (H : Frame Z)
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    {θ : H.K ⟶ F.K⟦(1 : ℤ)⟧} (hc : θ ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ) = H.κ ≫ δ)
    (t : Twist G W) (h : ∀ a : (singleFunctor C 0).obj X ⟶ W, δ ≫ ((shiftFunctor _ (1 : ℤ)).map a) = 0)
    (d : F.K ⟶ G) : θ ≫ ((shiftFunctor _ (1 : ℤ)).map d) = 0 := by
  obtain ⟨a, ha⟩ := F.extend t.orth (d ≫ t.u)
  apply t.detect H
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, ha, CategoryTheory.Functor.map_comp,
    ← Category.assoc, hc, Category.assoc, h, comp_zero]

theorem cog_of_lift (F : Frame X) (H : Frame Z)
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    {θ : H.K ⟶ F.K⟦(1 : ℤ)⟧} (hc : θ ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ) = H.κ ≫ δ)
    (hθ : Cog 𝒢 θ) : Cog (Tests 𝒢) δ := by
  rintro W (⟨P, hP, rfl⟩ | ⟨G, hG, ⟨t⟩⟩) a
  · apply H.detect (noExt_single P)
    rw [← Category.assoc, ← hc, Category.assoc, ← CategoryTheory.Functor.map_comp,
      F.orth P (F.κ ≫ a), CategoryTheory.Functor.map_zero, comp_zero]
  · obtain ⟨d, hd⟩ := t.lift F (F.κ ≫ a)
    apply H.detect t.orth
    rw [← Category.assoc, ← hc, Category.assoc, ← CategoryTheory.Functor.map_comp,
      hd, CategoryTheory.Functor.map_comp, ← Category.assoc, hθ G hG, zero_comp]

/-- The finite tests for a fixed amplitude interval. -/
structure Resolution {ι : Type} (Y : ι → DerivedCategory C)
    (𝒢 : DerivedCategory C → Prop) (U : DerivedCategory C) where
  G₀ : DerivedCategory C
  G₁ : DerivedCategory C
  v : U ⟶ G₀
  p : G₀ ⟶ G₁
  c : G₁ ⟶ U⟦(1 : ℤ)⟧
  tri : Triangle.mk v p c ∈ distTriang (DerivedCategory C)
  gen₁ : 𝒢 G₁
  bdd : TStructure.t.bounded G₁
  approx : ∀ G, 𝒢 G → ∀ d : U ⟶ G, ∃ f, d = v ≫ f
  detect : ∀ (V : DerivedCategory C) (θ : V ⟶ U⟦(1 : ℤ)⟧),
    (∀ j, ∀ d : U ⟶ Y j, θ ≫ ((shiftFunctor _ (1 : ℤ)).map d) = 0) → θ ≫ ((shiftFunctor _ (1 : ℤ)).map v) = 0

variable {ι : Type} {Y : ι → DerivedCategory C}

theorem Resolution.cog {U : DerivedCategory C} (r : Resolution Y 𝒢 U) :
    Cog 𝒢 r.c := by
  intro G hG d
  obtain ⟨f, rfl⟩ := r.approx G hG d
  have h0 : r.c ≫ ((shiftFunctor _ (1 : ℤ)).map r.v) = 0 := comp_distTriang_mor_zero₃₁ _ r.tri
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, h0, zero_comp]

def Captures (M : C) (G : DerivedCategory C) : Prop :=
  ∃ (W : DerivedCategory C) (_ : Twist G W) (R : C) (f : (singleFunctor C 0).obj R ⟶ W),
    Add M R ∧ RightApprox f

def Vanishes (M : C) (δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧) :
    Prop :=
  ∀ R : C, Add M R ∨ Projective R → ∀ a : (singleFunctor C 0).obj X ⟶ (singleFunctor C 0).obj R,
    δ ≫ ((shiftFunctor _ (1 : ℤ)).map a) = 0

theorem factor_class {M : C} (F : Frame X) (H : Frame Z) (r : Resolution Y 𝒢 F.K)
    (hm : ∀ j, Captures M (Y j))
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    (hd : Vanishes M δ) :
    ∃ d : H.K ⟶ r.G₁, (d ≫ r.c) ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ) = H.κ ≫ δ := by
  obtain ⟨θ, hc⟩ := lift_class F H δ (hd F.Q (.inr F.proj) F.e)
  have h0 : θ ≫ ((shiftFunctor _ (1 : ℤ)).map r.v) = 0 := by
    apply r.detect
    intro j d
    obtain ⟨W, t, R, f, hR, hf⟩ := hm j
    refine kill_of_twist F H hc t ?_ d
    intro a
    obtain ⟨g, rfl⟩ := hf X a
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hd R (.inl hR), zero_comp]
  obtain ⟨d, hd⟩ : ∃ d, θ = d ≫ r.c := Triangle.coyoneda_exact₁ _ r.tri θ h0
  exact ⟨d, hd ▸ hc⟩

theorem precomp_cog {U V L : DerivedCategory C} {c : V ⟶ U⟦(1 : ℤ)⟧}
    (hc : Cog 𝒢 c) (d : L ⟶ V) : Cog 𝒢 (d ≫ c) := by
  intro G hG f
  rw [Category.assoc, hc G hG f, comp_zero]

theorem test_class {M : C} (F : Frame X) (H : Frame Z) (r : Resolution Y 𝒢 F.K)
    (hm : ∀ j, Captures M (Y j))
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    (hd : Vanishes M δ) : Cog (Tests 𝒢) δ := by
  obtain ⟨d, hc⟩ := factor_class F H r hm hd
  exact cog_of_lift F H hc (precomp_cog r.cog d)

/-- Pull the extension back from the next approximation.  Pass through a right
projective approximation of the last term of the resolution, so the lift is
made using maps of ordinary modules into its triangle. -/
theorem extend_class [EnoughProjectives C] [EnoughInjectives C] {M L : C}
    (F : Frame X) (H : Frame Z) (J : Frame L) (r : Resolution Y 𝒢 F.K)
    (hm : ∀ j, Captures M (Y j))
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    (hd : Vanishes M δ) (q : (singleFunctor C 0).obj Z ⟶ (singleFunctor C 0).obj L)
    (hq : ∀ W, Tests 𝒢 W → ∀ a : (singleFunctor C 0).obj Z ⟶ W, ∃ a', a = q ≫ a') :
    ∃ δ' : (singleFunctor C 0).obj L ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧,
      q ≫ δ' = δ ∧ Cog (Tests 𝒢) δ' := by
  obtain ⟨d, hc⟩ := factor_class F H r hm hd
  obtain ⟨W, ⟨t⟩, _⟩ := exists_twist r.G₁ r.bdd
  have := t.proj
  obtain ⟨a, ha⟩ := H.extend t.orth (d ≫ t.u)
  obtain ⟨a', ha'⟩ := hq W (.inr ⟨r.G₁, r.gen₁, ⟨t⟩⟩) a
  obtain ⟨b, hb⟩ := (extend_iff t.tri (r.c ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ))).1 (noExt_shift_single X t.T _)
  change r.c ≫ ((shiftFunctor _ (1 : ℤ)).map F.κ) = t.u ≫ b at hb
  refine ⟨a' ≫ b, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply H.detect (noExt_single X)
    rw [Preadditive.comp_sub, ← Category.assoc q, ← ha', ← Category.assoc, ← ha,
      Category.assoc, ← hb, ← Category.assoc, hc, sub_self]
  · obtain ⟨d', hd'⟩ := t.lift J (J.κ ≫ a')
    refine cog_of_lift F J ?_ (precomp_cog r.cog d')
    rw [Category.assoc, hb, ← Category.assoc, ← hd', Category.assoc]

/-- If an extension can be lifted across q with its middle term still
relatively injective for the lifted class, then q is a split monomorphism. -/
theorem split_via_class {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {N M₀ K M₁ : D} {i : N ⟶ M₀} {p : M₀ ⟶ K} {δ : K ⟶ N⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang D)
    (q : K ⟶ M₁) (hq : ∀ f : K ⟶ M₀, ∃ g, f = q ≫ g)
    (δ' : M₁ ⟶ N⟦(1 : ℤ)⟧) (hδ : q ≫ δ' = δ) (hi : δ' ≫ ((shiftFunctor _ (1 : ℤ)).map i) = 0) :
    ∃ u, q ≫ u = 𝟙 K := by
  obtain ⟨u, hu⟩ : ∃ u, δ' = u ≫ δ := Triangle.coyoneda_exact₁ _ hT δ' hi
  have h0 : (q ≫ u - 𝟙 K) ≫ δ = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, ← hu, hδ, Category.id_comp, sub_self]
  obtain ⟨f, hf⟩ : ∃ f, q ≫ u - 𝟙 K = f ≫ p :=
    Triangle.coyoneda_exact₃ _ hT _ h0
  obtain ⟨g, rfl⟩ := hq f
  refine ⟨u - g ≫ p, ?_⟩
  rw [Preadditive.comp_sub, ← Category.assoc q g, ← hf, sub_sub_cancel]

/-- The left approximation property with all projectives included. -/
def Extends {C : Type u} [Category.{v} C] [Preadditive C] (M : C) {X L : C} (i : X ⟶ L) :
    Prop :=
  ∀ R : C, Add M R ∨ Projective R → ∀ f : X ⟶ R, ∃ g, f = i ≫ g

theorem Extends.single {L R M : C} {i : X ⟶ L} (hi : Extends M i)
    (hR : Add M R ∨ Projective R)
    (f : (singleFunctor C 0).obj X ⟶ (singleFunctor C 0).obj R) :
    ∃ g, f = (singleFunctor C 0).map i ≫ g := by
  obtain ⟨f', rfl⟩ := (singleFunctor C 0).map_surjective f
  obtain ⟨g, rfl⟩ := hi R hR f'
  exact ⟨_, (singleFunctor C 0).map_comp i g⟩

theorem Extends.vanishes {L M : C} {i : X ⟶ L} (hi : Extends M i)
    {p : (singleFunctor C 0).obj L ⟶ (singleFunctor C 0).obj Z}
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((singleFunctor C 0).map i) p δ ∈ distTriang (DerivedCategory C)) :
    Vanishes M δ :=
  fun _ hR f => (extend_iff hT f).2 (hi.single hR f)

theorem split_second [EnoughProjectives C] [EnoughInjectives C] {M M₀ M₁ L : C}
    (fr : ∀ N : C, Nonempty (Frame N))
    (res : ∀ (N : C) (F : Frame N), Nonempty (Resolution Y 𝒢 F.K))
    (hm : ∀ j, Captures M (Y j)) (hM : RelInj (Tests 𝒢) M)
    (hM₀ : Add M M₀) (hM₁ : Add M M₁) {i : X ⟶ M₀} {q : Z ⟶ M₁}
    (hi : Extends M i) (hq : Extends M q)
    {p : (singleFunctor C 0).obj M₀ ⟶ (singleFunctor C 0).obj Z}
    {δ : (singleFunctor C 0).obj Z ⟶ ((singleFunctor C 0).obj X)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((singleFunctor C 0).map i) p δ ∈ distTriang (DerivedCategory C))
    {p' : (singleFunctor C 0).obj M₁ ⟶ (singleFunctor C 0).obj L}
    {ε : (singleFunctor C 0).obj L ⟶ ((singleFunctor C 0).obj Z)⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk ((singleFunctor C 0).map q) p' ε ∈ distTriang (DerivedCategory C)) :
    Add M Z := by
  obtain ⟨F⟩ := fr X
  obtain ⟨H⟩ := fr Z
  obtain ⟨J⟩ := fr M₁
  obtain ⟨D⟩ := fr L
  obtain ⟨r⟩ := res X F
  obtain ⟨s⟩ := res Z H
  have hε := test_class H D s hm (hq.vanishes hT')
  obtain ⟨δ', hδ', hc⟩ := extend_class F H J r hm (hi.vanishes hT)
    ((singleFunctor C 0).map q) (fun W hW a => (extend_iff hT' a).1 (hε W hW a))
  have hRel : RelInj (Tests 𝒢) M₀ := by
    obtain ⟨κ, _, a, b, h⟩ := hM₀
    exact relInj_of_sum (fun _ => hM) a b h
  obtain ⟨u, hu⟩ := split_via_class hT ((singleFunctor C 0).map q)
    (hq.single (.inl hM₀)) δ' hδ' (hRel M₁ _ (hc.comp _))
  obtain ⟨u', rfl⟩ := (singleFunctor C 0).map_surjective u
  refine hM₁.retract q u' ((singleFunctor C 0).map_injective ?_)
  rw [CategoryTheory.Functor.map_comp, hu, CategoryTheory.Functor.map_id]

theorem build_tests [EnoughInjectives C] [EnoughProjectives C] [Fintype ι]
    (Y : ι → DerivedCategory C) (𝒢 : DerivedCategory C → Prop)
    (hy : ∀ j, 𝒢 (Y j)) (hb : ∀ j, TStructure.t.bounded (Y j))
    (P J : C) [Projective P] [Injective J]
    (hmin : ∀ W : DerivedCategory C, TStructure.t.bounded W →
      ∃ (R : C) (f : (singleFunctor C 0).obj R ⟶ W), RightApprox f ∧
        ∀ φ : R ⟶ R, (singleFunctor C 0).map φ ≫ f = f → IsIso φ) :
    ∃ M : C, Add M P ∧ Add M J ∧ RelInj (Tests 𝒢) M ∧ ∀ j, Captures M (Y j) := by
  classical
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  choose W ht hw using fun j => exists_twist (Y j) (hb j)
  choose R f hf hR using fun j => hmin (W j) (hw j)
  let F : Option (Option ι) → C := fun j => j.elim P (fun i => i.elim J R)
  have hF : ∀ j, RelInj (Tests 𝒢) (F j) := by
    rintro (_ | (_ | j))
    · change RelInj (Tests 𝒢) P
      intro Z ε hε
      have h0 := hε _ (.inl ⟨P, inferInstance, rfl⟩) (𝟙 _)
      rw [CategoryTheory.Functor.map_id, Category.comp_id] at h0
      exact h0
    · exact relInj_of_injective (Tests 𝒢) J
    · exact relInj_of_minimal (𝒢 := Tests 𝒢) (.inr ⟨Y j, hy j, ht j⟩) (hf j) (hR j)
  let M : C := ⨁ F
  have hM : RelInj (Tests 𝒢) M := relInj_of_sum hF (fun j => biproduct.π F j)
    (fun j => biproduct.ι F j) biproduct.total
  have hadd : ∀ j, Add M (F j) := fun j => ⟨Unit, inferInstance, fun _ => biproduct.ι F j,
    fun _ => biproduct.π F j, by
      rw [Fintype.sum_unique]
      exact biproduct.ι_π_self F j⟩
  refine ⟨M, hadd none, hadd (some none), hM, fun j => ?_⟩
  obtain ⟨t⟩ := ht j
  exact ⟨W j, t, R j, f j, hadd (some (some j)), hf j⟩

theorem Frame.bounded (F : Frame X) : TStructure.t.bounded F.K :=
  TStructure.t.bounded.ext_of_isTriangulatedClosed₁ _ F.tri (single_bounded X 0)
    (single_bounded F.Q 0)

noncomputable def Frame.obj (F : Frame X) : DerivedCategory.Bounded C :=
  ⟨F.K, F.bounded⟩

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']

theorem frame_amp (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C')
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] {a b : ℤ} (hamp : ∀ N : C', Amp e a b N)
    {N : C'} (F : Frame N) :
    (e.inverse.obj F.obj).obj.IsGE a ∧ (e.inverse.obj F.obj).obj.IsLE (b + 1) := by
  obtain ⟨d, hd⟩ := bounded_tri (X := F.obj) (Y := Sb N) (Z := Sb F.Q) F.tri
  obtain ⟨_, _⟩ := inverse_triangulated e
  have hT := DerivedCategory.Bounded.ι.map_distinguished _ (e.inverse.map_distinguished _ hd)
  have hT' := inv_rot_of_distTriang _ hT
  have h1 : (e.inverse.obj (Sb F.Q)).obj.IsGE a := (hamp F.Q).1
  have h2 : (e.inverse.obj (Sb F.Q)).obj.IsLE b := (hamp F.Q).2
  have h3 : (e.inverse.obj (Sb N)).obj.IsLE b := (hamp N).2
  have h4 : ((e.inverse.obj (Sb F.Q)).obj⟦(-1 : ℤ)⟧).IsGE (a + 1) :=
    TStructure.t.isGE_shift _ a (-1) (a + 1)
  have h5 : ((e.inverse.obj (Sb F.Q)).obj⟦(-1 : ℤ)⟧).IsLE (b + 1) :=
    TStructure.t.isLE_shift _ b (-1) (b + 1)
  have h6 := TStructure.t.isGE_of_ge ((e.inverse.obj (Sb F.Q)).obj⟦(-1 : ℤ)⟧) a (a + 1)
  have h7 := TStructure.t.isLE_of_le (e.inverse.obj (Sb N)).obj b (b + 1)
  exact ⟨TStructure.t.isGE₂ _ hT' a h6 (hamp N).1, TStructure.t.isLE₂ _ hT' (b + 1) h5 h7⟩

def Family (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C')
    (Y : DerivedCategory C') : Prop :=
  ∃ Z : DerivedCategory.Bounded C, ShiftSum (fun _ _ => True) Z.obj ∧
    (e.functor.obj Z).obj = Y

def Kills {U V : DerivedCategory C'} (θ : V ⟶ U⟦(1 : ℤ)⟧) (G : DerivedCategory C') : Prop :=
  ∀ d : U ⟶ G, θ ≫ ((shiftFunctor _ (1 : ℤ)).map d) = 0

theorem Kills.sum {U V : DerivedCategory C'} {θ : V ⟶ U⟦(1 : ℤ)⟧}
    {Y Y1 Y2 : DerivedCategory C'} (h1 : Kills θ Y1) (h2 : Kills θ Y2)
    (a1 : Y ⟶ Y1) (b1 : Y1 ⟶ Y) (a2 : Y ⟶ Y2) (b2 : Y2 ⟶ Y)
    (h : a1 ≫ b1 + a2 ≫ b2 = 𝟙 Y) : Kills θ Y := by
  intro d
  have hd : d = (d ≫ a1) ≫ b1 + (d ≫ a2) ≫ b2 := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, h, Category.comp_id]
  rw [hd, CategoryTheory.Functor.map_add, Preadditive.comp_add,
    CategoryTheory.Functor.map_comp _ (d ≫ a1), CategoryTheory.Functor.map_comp _ (d ≫ a2),
    ← Category.assoc, h1, zero_comp, zero_add, ← Category.assoc, h2, zero_comp]

theorem kills_of_shiftSum {T : C → ℤ → Prop} {U V : DerivedCategory C'}
    (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C') [e.functor.Additive]
    (θ : V ⟶ U⟦(1 : ℤ)⟧)
    (hT : ∀ W n, T W n → Kills θ (e.functor.obj ⟨(singleFunctor C n).obj W,
      single_bounded W n⟩).obj) {Y : DerivedCategory C} (h : ShiftSum T Y) :
    ∀ hY : TStructure.t.bounded Y, Kills θ (e.functor.obj ⟨Y, hY⟩).obj := by
  have key : ∀ (Z Z1 Z2 : DerivedCategory.Bounded C) (_ : Kills θ (e.functor.obj Z1).obj)
      (_ : Kills θ (e.functor.obj Z2).obj) (a1 : Z.obj ⟶ Z1.obj) (b1 : Z1.obj ⟶ Z.obj)
      (a2 : Z.obj ⟶ Z2.obj) (b2 : Z2.obj ⟶ Z.obj), a1 ≫ b1 + a2 ≫ b2 = 𝟙 Z.obj →
      Kills θ (e.functor.obj Z).obj := by
    intro Z Z1 Z2 h1 h2 a1 b1 a2 b2 h
    let A1 : Z ⟶ Z1 := ObjectProperty.homMk a1
    let B1 : Z1 ⟶ Z := ObjectProperty.homMk b1
    let A2 : Z ⟶ Z2 := ObjectProperty.homMk a2
    let B2 : Z2 ⟶ Z := ObjectProperty.homMk b2
    have hh : A1 ≫ B1 + A2 ≫ B2 = 𝟙 Z := ObjectProperty.hom_ext _ h
    have hh' : e.functor.map A1 ≫ e.functor.map B1 + e.functor.map A2 ≫ e.functor.map B2 =
        𝟙 (e.functor.obj Z) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_add, hh, CategoryTheory.Functor.map_id]
    exact h1.sum h2 (e.functor.map A1).hom (e.functor.map B1).hom (e.functor.map A2).hom
      (e.functor.map B2).hom (congrArg (fun m => m.hom) hh')
  induction h with
  | zero Z h =>
    intro hY k
    have h1 : 𝟙 (⟨Z, hY⟩ : DerivedCategory.Bounded C) = 0 :=
      ObjectProperty.hom_ext _ (h.eq_of_src _ _)
    have h2 : 𝟙 (e.functor.obj ⟨Z, hY⟩) = 0 := by
      rw [← CategoryTheory.Functor.map_id, h1, CategoryTheory.Functor.map_zero]
    have h3 : 𝟙 (e.functor.obj ⟨Z, hY⟩).obj = 0 := congrArg (fun m => m.hom) h2
    have hk : k = 0 := (Category.comp_id k).symm.trans
      ((congrArg (k ≫ ·) h3).trans comp_zero)
    rw [hk, CategoryTheory.Functor.map_zero, comp_zero]
  | single W n h => exact fun _ => hT W n h
  | sum X Y hX' hY' hX hY =>
    intro hXY
    exact key ⟨X ⊞ Y, hXY⟩ ⟨X, hX'.bounded⟩ ⟨Y, hY'.bounded⟩ (hX _) (hY _) biprod.fst biprod.inl
      biprod.snd biprod.inr biprod.total
  | iso X Y f hX' hX =>
    intro hY
    exact key ⟨Y, hY⟩ ⟨X, hX'.bounded⟩ ⟨X, hX'.bounded⟩ (hX _) (hX _) f.inv f.hom 0 0
      (by rw [f.inv_hom_id, comp_zero, add_zero])


noncomputable def window {n : ℕ} (V : Fin n → C)
    (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C') (a b : ℤ)
    (j : Fin n × ↥(Finset.Icc a b)) : DerivedCategory C' :=
  (e.functor.obj ⟨(singleFunctor C j.2.1).obj (V j.1), single_bounded _ _⟩).obj

theorem exists_resolution [EnoughProjectives C] {n : ℕ} (V : Fin n → C)
    (hV : ∀ W, FinSum (fun W => ∃ i, W = V i) W)
    (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C') [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] [e.functor.Additive] (a b : ℤ) (hab : a ≤ b)
    (hamp : ∀ N : C', Amp e a b N) (N : C') (F : Frame N) :
    Nonempty (Resolution (window V e a (b + 1)) (Family e) F.K) := by
  obtain ⟨h1, h2⟩ := frame_amp e hamp F
  obtain ⟨G0, G1, v, p, c, hT, hG0, hG1, hv⟩ :=
    exists_coapprox_transport hV e F.obj a (b + 1) (by lia) h1 h2
  refine ⟨⟨(e.functor.obj G0).obj, (e.functor.obj G1).obj, v, p, c, hT,
    ⟨G1, hG1, rfl⟩, (e.functor.obj G1).property, ?_, ?_⟩⟩
  · rintro _ ⟨G, hG, rfl⟩ d
    exact hv G hG d
  · intro U θ hd
    refine kills_of_shiftSum e θ ?_ hG0 G0.property v
    rintro _ m ⟨⟨i, rfl⟩, hm⟩
    exact hd (i, ⟨m, Finset.mem_Icc.2 hm⟩)

theorem core [EnoughProjectives C] [EnoughProjectives C'] [EnoughInjectives C'] {n : ℕ}
    (V : Fin n → C) (hV : ∀ W, FinSum (fun W => ∃ i, W = V i) W)
    (e : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded C') [e.functor.CommShift ℤ]
    [e.functor.IsTriangulated] [e.functor.Additive] (a b : ℤ) (hab : a ≤ b)
    (hamp : ∀ N : C', Amp e a b N)
    (hmin : ∀ W : DerivedCategory C', TStructure.t.bounded W →
      ∃ (R : C') (f : (singleFunctor C' 0).obj R ⟶ W), RightApprox f ∧
        ∀ φ : R ⟶ R, (singleFunctor C' 0).map φ ≫ f = f → IsIso φ)
    (P J : C') [Projective P] [Injective J]
    (fr : ∀ N : C', Nonempty (Frame N))
    (left : ∀ M : C', Add M P → Add M J → ∀ X : C',
      ∃ (R Z : C') (i : X ⟶ R) (p : R ⟶ Z) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).ShortExact ∧ Add M R ∧ Extends M i) :
    ∃ M : C', Add M P ∧ Add M J ∧ ∀ X : C',
      ∃ (R Z : C') (i : X ⟶ R) (p : R ⟶ Z) (w : i ≫ p = 0),
        (ShortComplex.mk i p w).ShortExact ∧ Add M R ∧ Add M Z ∧ Extends M i := by
  classical
  have hY : ∀ j, Family e (window V e a (b + 1) j) := fun j =>
    ⟨⟨(singleFunctor C j.2.1).obj (V j.1), single_bounded _ _⟩, .single _ _ trivial, rfl⟩
  have hb : ∀ j, TStructure.t.bounded (window V e a (b + 1) j) := fun j =>
    (e.functor.obj ⟨(singleFunctor C j.2.1).obj (V j.1), single_bounded _ _⟩).property
  obtain ⟨M, hP, hJ, hM, hm⟩ := build_tests _ _ hY hb P J hmin
  refine ⟨M, hP, hJ, fun X => ?_⟩
  obtain ⟨R, Z, i, p, w, hs, hr, hi⟩ := left M hP hJ X
  obtain ⟨R', L, q, t, w', hs', hr', hq⟩ := left M hP hJ Z
  obtain ⟨δ, hT⟩ := single_tri hs 0
  obtain ⟨ε, hT'⟩ := single_tri hs' 0
  exact ⟨R, Z, i, p, w, hs, hr,
    split_second fr (exists_resolution V hV e a b hab hamp) hm hM hr hr' hi hq hT hT', hi⟩

omit [HasDerivedCategory.{w} C] in
theorem Add.self (M : C) : Add M M := by
  exact ⟨Unit, inferInstance, fun _ => 𝟙 M, fun _ => 𝟙 M, by
    rw [Fintype.sum_unique, Category.id_comp]⟩

omit [HasDerivedCategory.{w} C] in
theorem Add.trans {M P R : C} (hp : Add M P) (hr : Add P R) : Add M R := by
  obtain ⟨ι, _, a, b, h⟩ := hp
  obtain ⟨κ, _, c, d, h'⟩ := hr
  refine ⟨κ × ι, inferInstance, fun j => c j.1 ≫ a j.2, fun j => b j.2 ≫ d j.1, ?_⟩
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun i _ => sum_mid a b h (c i) (d i)).trans h'

omit [HasDerivedCategory.{w} C] in
theorem Add.extend {M P N R : C} (hp : Add M P) {i : N ⟶ R}
    (hi : ∀ f : N ⟶ M, ∃ g, f = i ≫ g) (f : N ⟶ P) : ∃ g, f = i ≫ g := by
  obtain ⟨ι, _, a, b, h⟩ := hp
  choose g hg using fun j => hi (f ≫ a j)
  refine ⟨∑ j, g j ≫ b j, ?_⟩
  have hf : (∑ j, (f ≫ a j) ≫ b j) = f := by
    simp only [Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id]
  rw [Preadditive.comp_sum]
  refine hf.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [hg j, Category.assoc]

section FiniteModules

variable {B : Type} [Ring B]
/-- Finite left approximations: `Hom_B(N, M)` is finite over `k`. -/
theorem exists_left_approx (k : Type) [Field k] [Algebra k B] [FiniteDimensional k B]
    (N M : Type) [AddCommGroup N] [Module B N] [Module.Finite B N] [AddCommGroup M] [Module B M]
    [Module.Finite B M] :
    ∃ (n : ℕ) (i : N →ₗ[B] (Fin n → M)), ∀ f : N →ₗ[B] M, ∃ g : (Fin n → M) →ₗ[B] M,
      g.comp i = f := by
  let _ : Module k N := Module.compHom N (algebraMap k B)
  let _ : Module k M := Module.compHom M (algebraMap k B)
  have : IsScalarTower k B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite k N := Module.Finite.trans B N
  have : Module.Finite k M := Module.Finite.trans B M
  have : SMulCommClass B k M := ⟨fun b r x => by
    rw [← algebraMap_smul B r x, ← algebraMap_smul B r (b • x), smul_smul, smul_smul,
      Algebra.commutes]⟩
  have : Module.Finite k (N →ₗ[B] M) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ k B N M k)
      (LinearMap.restrictScalars_injective k)
  let β := Module.finBasis k (N →ₗ[B] M)
  refine ⟨_, LinearMap.pi fun j => β j, fun f => ⟨∑ j, β.repr f j • LinearMap.proj j, ?_⟩⟩
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun (β.sum_repr f) x
  rw [LinearMap.sum_apply] at h1
  rw [LinearMap.comp_apply, LinearMap.sum_apply]
  exact h1

theorem fg_reg_projective : Projective (FGModuleCat.of B B) where
  factors {E X} f e he := by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom (fg_surjective e)
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), FGModuleCat.hom_ext hg⟩

set_option maxHeartbeats 800000 in
theorem fg_projective_add [IsNoetherianRing B] (P : FGModuleCat.{0} B) [Projective P] :
    Add (FGModuleCat.of B B) P := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B P
  let p : FGModuleCat.of B (Fin n → B) ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom f)
  have : Epi p := fg_epi p hf
  exact (add_pow (FGModuleCat.of B B) n).retract (Projective.factorThru (𝟙 P) p) p
    (Projective.factorThru_comp (𝟙 P) p)

theorem fg_approx (k : Type) [Field k] [Algebra k B] [FiniteDimensional k B]
    (X M : FGModuleCat.{0} B) :
    ∃ (n : ℕ) (i : X ⟶ FGModuleCat.of B (Fin n → M)), ∀ f : X ⟶ M, ∃ g, f = i ≫ g := by
  obtain ⟨n, i, hi⟩ := exists_left_approx k (B := B) X M
  refine ⟨n, ObjectProperty.homMk (ModuleCat.ofHom i), fun f => ?_⟩
  obtain ⟨g, hg⟩ := hi f.hom.hom
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), FGModuleCat.hom_ext hg.symm⟩

variable [IsNoetherianRing B]

theorem fg_frames (k : Type) [Field k] [Algebra k B] [FiniteDimensional k B]
    [HasDerivedCategory.{w} (FGModuleCat.{0} B)] (X : FGModuleCat.{0} B) :
    Nonempty (Frame X) := by
  obtain ⟨n, i, hi⟩ := fg_approx k X (FGModuleCat.of B B)
  have : Projective (FGModuleCat.of B (Fin n → B)) := fg_free_projective n
  exact frame_of_approx i (fun P _ => (fg_projective_add P).extend hi)

theorem fg_left (k : Type) [Field k] [Algebra k B] [FiniteDimensional k B] (J : FGModuleCat.{0} B)
    (hJ : ∀ X : FGModuleCat.{0} B, ∃ (I : FGModuleCat.{0} B) (j : X ⟶ I), Mono j ∧ Add J I)
    (M : FGModuleCat.{0} B) (hP : Add M (FGModuleCat.of B B)) (hj : Add M J)
    (X : FGModuleCat.{0} B) :
    ∃ (R Z : FGModuleCat.{0} B) (i : X ⟶ R) (p : R ⟶ Z) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧ Add M R ∧ Extends M i := by
  obtain ⟨n, i, hi⟩ := fg_approx k X M
  obtain ⟨I, j, hm, hI⟩ := hJ X
  obtain ⟨g, hg⟩ := (hj.trans hI).extend hi j
  have : Mono i := mono_of_mono_fac hg.symm
  have hs : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  refine ⟨_, _, i, cokernel.π i, _, hs, add_pow M n, ?_⟩
  rintro R (hr | hr)
  · exact hr.extend hi
  · exact (hP.trans (fg_projective_add R)).extend hi

end FiniteModules
end OMA.H9b

open OMA.S_mo_317644 OMA.H9b CategoryTheory

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_317644.main := by
  intro k _ A B _ _ _ _ _ _
  have := IsNoetherianRing.of_finite k A
  have := IsNoetherianRing.of_finite k B
  have := IsArtinianRing.of_finite k A
  have := IsArtinianRing.of_finite k B
  intro hA hAB
  let _ := HasDerivedCategory.standard (FGModuleCat.{0} A)
  let _ := HasDerivedCategory.standard (FGModuleCat.{0} B)
  obtain ⟨n, V, _, hV⟩ := finite_list hA
  obtain ⟨e, _, _, _⟩ := hAB
  obtain ⟨a, b, hab, hamp⟩ := exists_amp e
  let J : FGModuleCat.{0} B := FGModuleCat.of B (DualMod k B)
  have hinj : ∀ n, Injective (FGModuleCat.of B (Fin n → DualMod k B)) := dual_pow_injective
  have hJ : ∀ N : FGModuleCat.{0} B, ∃ (I : FGModuleCat.{0} B) (j : N ⟶ I),
      Mono j ∧ Add J I ∧ Injective I := by
    intro N
    obtain ⟨n, j, hj⟩ := dual_embed (k := k) (B := B) N
    exact ⟨FGModuleCat.of B (Fin n → DualMod k B), ObjectProperty.homMk (ModuleCat.ofHom j),
      fg_mono _ hj, add_pow J n, hinj n⟩
  have : EnoughInjectives (FGModuleCat.{0} B) := ⟨fun N => by
    obtain ⟨I, j, hj, _, hI⟩ := hJ N
    exact ⟨{ J := I, injective := hI, f := j, mono := hj }⟩⟩
  have : Injective J :=
    { factors := fun {X Y} f m _ => by
        obtain ⟨g, hg⟩ := dual_extend (k := k) m.hom.hom (fg_injective m) f.hom.hom
        exact ⟨ObjectProperty.homMk (ModuleCat.ofHom g), FGModuleCat.hom_ext hg⟩ }
  let P : FGModuleCat.{0} B := FGModuleCat.of B B
  have : Projective P := fg_reg_projective
  have hleft := fg_left k J (fun N => (hJ N).imp fun I h => h.imp fun j h => ⟨h.1, h.2.1⟩)
  obtain ⟨M, hP, _, hM⟩ := core V hV e a b hab hamp fg_minimal P J (fg_frames k) hleft
  have hGC : GeneratorCogenerator M := by
    intro X
    constructor
    · obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' B X
      obtain ⟨n, i, p, h⟩ := (hP.trans (add_pow P m)).splitPower
      exact ⟨n, f.comp p, hf.comp h.surjective⟩
    · obtain ⟨M0, M1, g, p, w, hS, h0, _, _⟩ := hM X
      obtain ⟨n, i, q, hq⟩ := h0.splitPower
      have := hS.mono_f
      exact ⟨n, i.comp g.hom.hom, hq.injective.comp (fg_injective g)⟩
  refine OMA.H4.representationDimensionLEThree_of_coapproximation k M hGC (fun N => ?_)
  obtain ⟨M0, M1, g, p, w, hS, h0, h1, h2⟩ := hM N
  have := hS.epi_g
  refine ⟨M0, M1, g.hom.hom, p.hom.hom, h0.splitPower, h1.splitPower, fg_exact.1 hS.exact,
    fg_surjective p, fun f => ?_⟩
  obtain ⟨f', hf'⟩ := h2 M (.inl (OMA.H9b.Add.self M)) (ObjectProperty.homMk (ModuleCat.ofHom f))
  exact ⟨f'.hom.hom, congrArg (fun m => m.hom.hom) hf'.symm⟩
