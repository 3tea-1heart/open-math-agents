import OMAStatements.S_mo_86041

-- The crux is that for every field k of characteristic two, every k-scheme
-- b : B ⟶ Spec k, and every f : B ⟶ A¹_k over Spec k, the square-root cover of f
-- is a torsor under the pullback along b of the kernel of squaring on the
-- additive line. For every Z over B and every two Z-points of the cover, a
-- unique Z-point of this kernel acts from the first point to the second.

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory
open scoped Polynomial MonObj

namespace Counter86041
universe u
noncomputable section

variable {k : Type u} [Field k]

abbrev S (k : Type u) [Field k] := Spec (CommRingCat.of k)
abbrev A (k : Type u) [Field k] := Spec (CommRingCat.of k[X])

def ar : A k ⟶ S k := Spec.map (CommRingCat.ofHom Polynomial.C)

def globalMap {T : Scheme.{u}} {R : CommRingCat.{u}} (f : T ⟶ Spec R) :
    R ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

lemma globalMap_inj {T : Scheme.{u}} {R : CommRingCat.{u}} {f g : T ⟶ Spec R}
    (h : globalMap f = globalMap g) : f = g :=
  ext_of_isAffine ((cancel_epi _).mp h)

@[simp] lemma globalMap_ofMap {T : Scheme.{u}} {R : CommRingCat.{u}} (φ : R ⟶ Γ(T, ⊤)) :
    globalMap ((ΓSpec.adjunction.homEquiv T (Opposite.op R)) φ.op) = φ :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ

@[simp] lemma globalMap_map {R R' : CommRingCat.{u}} (f : R ⟶ R') :
    globalMap (Spec.map f) = f ≫ (Scheme.ΓSpecIso R').inv :=
  (Scheme.ΓSpecIso_inv_naturality f).symm

lemma globalMap_precomp {T U : Scheme.{u}} {R : CommRingCat.{u}}
    (f : T ⟶ U) (g : U ⟶ Spec R) :
    globalMap (f ≫ g) = globalMap g ≫ f.appTop := by
  simp [globalMap]

lemma globalMap_postcomp {T : Scheme.{u}} {R R' : CommRingCat.{u}}
    (f : T ⟶ Spec R') (g : R ⟶ R') :
    globalMap (f ≫ Spec.map g) = g ≫ globalMap f := by
  rw [globalMap_precomp, globalMap_map, Category.assoc]
  rfl

def point {T : Scheme.{u}} (b : T ⟶ S k) (x : Γ(T, ⊤)) : T ⟶ A k :=
  (ΓSpec.adjunction.homEquiv T (Opposite.op (CommRingCat.of k[X])))
    (CommRingCat.ofHom (Polynomial.eval₂RingHom (globalMap b).hom x)).op

def coord {T : Scheme.{u}} (f : T ⟶ A k) : Γ(T, ⊤) :=
  globalMap f Polynomial.X

@[simp] lemma point_over {T : Scheme.{u}} (b : T ⟶ S k) (x : Γ(T, ⊤)) :
    point b x ≫ ar = b := by
  apply globalMap_inj
  rw [ar, globalMap_postcomp, point, globalMap_ofMap]
  ext; simp

@[simp] lemma coord_point {T : Scheme.{u}} (b : T ⟶ S k) (x : Γ(T, ⊤)) :
    coord (point b x) = x := by
  rw [coord, point, globalMap_ofMap]
  exact Polynomial.eval₂_X _ _

lemma coord_precomp {T U : Scheme.{u}} (f : T ⟶ U) (g : U ⟶ A k) :
    coord (f ≫ g) = f.appTop (coord g) := by
  rw [coord, globalMap_precomp]
  rfl

lemma point_ext {T : Scheme.{u}} {f g : T ⟶ A k}
    (h : f ≫ ar = g ≫ ar) (hx : coord f = coord g) : f = g := by
  refine globalMap_inj (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) hx))
  have H := congrArg globalMap h
  rw [ar, globalMap_postcomp, globalMap_postcomp] at H
  exact ConcreteCategory.congr_hom H a

def sq : A k ⟶ A k := Spec.map (CommRingCat.ofHom (Polynomial.expand k 2).toRingHom)

@[simp] lemma sq_over : sq (k := k) ≫ ar = ar := by
  rw [sq, ar, ← Spec.map_comp]
  congr 1
  ext; simp

@[simp] lemma coord_sq {T : Scheme.{u}} (f : T ⟶ A k) :
    coord (f ≫ sq) = coord f ^ 2 := by
  simp [coord, sq, globalMap_postcomp]

lemma line_smooth : Smooth (ar (k := k)) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr <|
    RingHom.smooth_algebraMap.mpr (⟨inferInstance, inferInstance⟩ : Algebra.Smooth k k[X])

lemma no_square_coord (z : Γ(A k, ⊤)) : z ^ 2 ≠ coord (𝟙 (A k)) := by
  intro h
  have ht := congrArg
    (fun y => ((Scheme.ΓSpecIso (CommRingCat.of k[X])).hom y : k[X]).natDegree) h
  simp [coord, globalMap, Polynomial.natDegree_pow] at ht

lemma two_zero {T : Scheme.{u}} [CharP k 2] (b : T ⟶ S k) : (2 : Γ(T, ⊤)) = 0 := by
  rw [← map_ofNat (globalMap b).hom 2, CharTwo.two_eq_zero, map_zero]

lemma square_add {T : Scheme.{u}} [CharP k 2] (b : T ⟶ S k) (x y : Γ(T, ⊤)) :
    (x + y)^2 = x^2 + y^2 := by
  rw [add_sq, two_zero b]; ring

open OMA.S_mo_86041
open MonoidalLeftAction

-- The points of this pullback are the square roots of the pulled-back coordinate.
section Roots

variable {B : Scheme.{u}} (f : B ⟶ A k)

abbrev roots : Over B := Over.mk (pullback.snd sq f)

def rootVal {Z : Over B} (v : Z ⟶ roots f) : Γ(Z.left, ⊤) :=
  coord (v.left ≫ pullback.fst sq f)

lemma rootVal_comp {Z W : Over B} (v : Z ⟶ W) (w : W ⟶ roots f) :
    rootVal f (v ≫ w) = v.left.appTop (rootVal f w) := by
  simp only [rootVal, Over.comp_left, Category.assoc, coord_precomp]

lemma rootVal_sq {Z : Over B} (v : Z ⟶ roots f) :
    rootVal f v ^ 2 = coord (Z.hom ≫ f) := by
  rw [rootVal, ← coord_sq, Category.assoc, pullback.condition, ← Category.assoc]
  exact congr(coord ($(v.w) ≫ f))

lemma rootOver {Z : Over B} (v : Z ⟶ roots f) :
    (v.left ≫ pullback.fst sq f) ≫ ar = Z.hom ≫ f ≫ ar := by
  simpa [← pullback.condition_assoc] using congr($(v.w) ≫ f ≫ ar)

lemma rootExt {Z : Over B} {v w : Z ⟶ roots f}
    (h : rootVal f v = rootVal f w) : v = w :=
  Over.OverMorphism.ext (pullback.hom_ext
    (point_ext ((rootOver f v).trans (rootOver f w).symm) h) (v.w.trans w.w.symm))

def rootLift {Z : Over B} (x : Γ(Z.left, ⊤))
    (hx : x ^ 2 = coord (Z.hom ≫ f)) : Z ⟶ roots f :=
  Over.homMk (pullback.lift (point (Z.hom ≫ f ≫ ar) x) Z.hom
    (point_ext (by simp) (by simpa using hx))) (pullback.lift_snd _ _ _)

@[simp] lemma rootVal_rootLift {Z : Over B} (x : Γ(Z.left, ⊤)) (hx) :
    rootVal f (rootLift f x hx : Z ⟶ _) = x :=
  (congrArg coord (pullback.lift_fst _ _ _)).trans (coord_point _ _)

end Roots

abbrev zeroPoint (k : Type u) [Field k] : S k ⟶ A k := point (𝟙 _) 0

lemma coord_comp_zero {T : Scheme.{u}} (b : T ⟶ S k) : coord (b ≫ zeroPoint k) = 0 := by
  simp [coord_precomp]

abbrev K (k : Type u) [Field k] := roots (zeroPoint k)

def kOne : 𝟙_ (Over (S k)) ⟶ K k :=
  rootLift _ 0 (by simp)

def kMul [CharP k 2] : K k ⊗ K k ⟶ K k :=
  rootLift _ (rootVal _ (fst _ _) + rootVal _ (snd _ _)) (by
    rw [square_add (K k ⊗ K k).hom, rootVal_sq, rootVal_sq, coord_comp_zero]
    simp)

lemma kOne_val {Z : Over (S k)} (v : Z ⟶ 𝟙_ _) :
    rootVal (zeroPoint k) (v ≫ kOne) = 0 := by
  simp [kOne, rootVal_comp]

lemma kMul_val [CharP k 2] {Z : Over (S k)} (v : Z ⟶ K k ⊗ K k) :
    rootVal (zeroPoint k) (v ≫ kMul) =
      rootVal _ (v ≫ fst _ _) + rootVal _ (v ≫ snd _ _) := by
  simp [kMul, rootVal_comp]

lemma kMul_val_assoc [CharP k 2] {Z W : Over (S k)} (v : Z ⟶ W) (w : W ⟶ K k ⊗ K k) :
    rootVal (zeroPoint k) (v ≫ w ≫ kMul) =
      rootVal _ (v ≫ w ≫ fst _ _) + rootVal _ (v ≫ w ≫ snd _ _) := by
  simpa only [Category.assoc] using kMul_val (v ≫ w)

-- In characteristic two every point of the kernel is its own inverse.
lemma kMul_self [CharP k 2] : lift (𝟙 (K k)) (𝟙 (K k)) ≫ kMul = toUnit _ ≫ kOne := by
  apply rootExt (zeroPoint k)
  rw [kMul_val, lift_fst, lift_snd, kOne_val, ← two_mul, two_zero (K k).hom, zero_mul]

abbrev kernel (k : Type u) [Field k] [CharP k 2] : Grp (Over (S k)) where
  X := K k
  grp := {
    one := kOne
    mul := kMul
    inv := 𝟙 _
    one_mul := rootExt _ (by simp [kMul_val, kOne_val, leftUnitor_hom])
    mul_one := rootExt _ (by simp [kMul_val, kOne_val, rightUnitor_hom])
    mul_assoc := rootExt _ (by simp [kMul_val, kMul_val_assoc, add_assoc])
    left_inv := kMul_self
    right_inv := kMul_self }

section Base

variable {B : Scheme.{u}} (b : B ⟶ S k)

def proj {Z : Over B} {U : Over (S k)} (v : Z ⟶ (Over.pullback b).obj U) :
    (Over.map b).obj Z ⟶ U :=
  ((Over.mapPullbackAdj b).homEquiv Z U).symm v

lemma proj_map {Z : Over B} {U V : Over (S k)} (v : Z ⟶ (Over.pullback b).obj U)
    (h : U ⟶ V) : proj b (v ≫ (Over.pullback b).map h) = proj b v ≫ h :=
  (Over.mapPullbackAdj b).homEquiv_naturality_right_symm v h

variable [CharP k 2]

abbrev H := (baseGroup (kernel k) b).X

def baseVal {Z : Over B} (v : Z ⟶ H b) : Γ(Z.left, ⊤) :=
  rootVal (zeroPoint k) (proj b (U := K k) v)

lemma baseVal_sq {Z : Over B} (v : Z ⟶ H b) : baseVal b v ^ 2 = 0 := by
  rw [baseVal, rootVal_sq, coord_comp_zero]

lemma baseExt {Z : Over B} {v w : Z ⟶ H b} (h : baseVal b v = baseVal b w) :
    v = w :=
  ((Over.mapPullbackAdj b).homEquiv Z (K k)).symm.injective (rootExt (zeroPoint k) h)

def baseLift {Z : Over B} (x : Γ(Z.left, ⊤)) (hx : x ^ 2 = 0) : Z ⟶ H b :=
  ((Over.mapPullbackAdj b).homEquiv Z (K k))
    (rootLift (zeroPoint k) x (hx.trans (coord_comp_zero _).symm))

@[simp] lemma baseVal_baseLift {Z : Over B} (x : Γ(Z.left, ⊤)) (hx) :
    baseVal b (baseLift b x hx : Z ⟶ H b) = x := by
  simp [baseVal, baseLift, proj]

lemma baseVal_comp {Z W : Over B} (v : Z ⟶ W) (w : W ⟶ H b) :
    baseVal b (v ≫ w) = v.left.appTop (baseVal b w) := by
  unfold baseVal proj
  erw [Adjunction.homEquiv_naturality_left_symm, rootVal_comp]
  rfl

lemma baseOne_val {Z : Over B} (v : Z ⟶ 𝟙_ _) : baseVal b (v ≫ η[H b]) = 0 := by
  change rootVal (zeroPoint k) (proj b (v ≫
    (Functor.LaxMonoidal.ε (Over.pullback b) ≫ (Over.pullback b).map kOne))) = 0
  rw [← Category.assoc, proj_map, kOne_val]

lemma baseMul_val {Z : Over B} (v : Z ⟶ H b ⊗ H b) :
    baseVal b (v ≫ μ[H b]) = baseVal b (v ≫ fst _ _) + baseVal b (v ≫ snd _ _) := by
  change rootVal (zeroPoint k) (proj b (v ≫
    (Functor.LaxMonoidal.μ (Over.pullback b) (K k) (K k) ≫ (Over.pullback b).map kMul))) = _
  erw [← Category.assoc, proj_map, kMul_val, ← proj_map, ← proj_map, Category.assoc,
    Category.assoc, Functor.Monoidal.μ_fst, Functor.Monoidal.μ_snd]
  rfl

variable (f : B ⟶ A k)

def actionMap : H b ⊗ roots f ⟶ roots f :=
  rootLift f (baseVal b (fst _ _) + rootVal f (snd _ _)) (by
    rw [square_add ((H b ⊗ roots f).hom ≫ b), baseVal_sq, rootVal_sq, zero_add])

lemma action_val {Z : Over B} (v : Z ⟶ H b ⊗ roots f) :
    rootVal f (v ≫ actionMap b f) =
      baseVal b (v ≫ fst _ _) + rootVal f (v ≫ snd _ _) := by
  simp [actionMap, baseVal_comp, rootVal_comp]

lemma action_val_assoc {Z W : Over B} (v : Z ⟶ W) (w : W ⟶ H b ⊗ roots f) :
    rootVal f (v ≫ w ≫ actionMap b f) =
      baseVal b (v ≫ w ≫ fst _ _) + rootVal f (v ≫ w ≫ snd _ _) := by
  simpa only [Category.assoc] using action_val b f (v ≫ w)

def action : ModObj (H b) (roots f) where
  smul := actionMap b f
  one_smul := rootExt f (by simp [action_val, baseOne_val, leftUnitor_hom])
  mul_smul := rootExt f (by simp [action_val, action_val_assoc, baseMul_val, add_assoc])

lemma actionST : letI := action b f
    IsIso (ModObj.leftSMul (H b) (roots f)) := by
  let := action b f
  rw [ModObj.isIso_leftSMul_iff]
  intro Z x y
  have hd : (rootVal f y - rootVal f x) ^ 2 = 0 := by
    rw [sub_eq_add_neg, square_add (Z.hom ≫ b), even_two.neg_pow,
      rootVal_sq, rootVal_sq, ← two_mul, two_zero (Z.hom ≫ b), zero_mul]
  refine ⟨baseLift b _ hd, rootExt f ?_, fun m hm => baseExt b ?_⟩
  · change rootVal f (lift _ _ ≫ actionMap b f) = _
    simp [action_val]
  · have he := congrArg (rootVal f) hm
    change rootVal f (lift _ _ ≫ actionMap b f) = _ at he
    simp [action_val] at he ⊢
    exact eq_sub_of_add_eq he

end Base

lemma sqIntegral [CharP k 2] : (Polynomial.expand k 2).toRingHom.IsIntegral := fun p =>
  ⟨Polynomial.X ^ 2 - Polynomial.C (p.map (frobenius k 2)),
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
      simp [← Polynomial.map_expand, Polynomial.map_frobenius_expand]⟩

-- The polynomial ring is integral and of finite type over its subring of even powers.
instance sqFinite [CharP k 2] : IsFinite (sq (k := k)) := by
  refine (IsFinite.SpecMap_iff _).mpr (sqIntegral.to_finite
    (.of_comp_finiteType (f := Polynomial.C) ?_))
  rw [show (Polynomial.expand k 2).toRingHom.comp Polynomial.C = algebraMap k k[X] from
    RingHom.ext (Polynomial.expand_C 2)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

instance sqFlat : Flat (sq (k := k)) := by
  apply (Flat.SpecMap_iff (f := CommRingCat.ofHom (Polynomial.expand k 2).toRingHom)).mpr
  let a : Algebra k[X] k[X] := (Polynomial.expand k 2).toRingHom.toAlgebra
  let : Module k[X] k[X] := @Algebra.toModule _ _ _ _ a
  change Module.Flat k[X] k[X]
  have := (faithfulSMul_iff_algebraMap_injective k[X] k[X]).mpr
    (Polynomial.expand_injective (R := k) two_pos)
  infer_instance

instance sqSurj [CharP k 2] : Surjective (sq (k := k)) :=
  ⟨sqIntegral.comap_surjective (Polynomial.expand_injective two_pos)⟩

def counterTorsor {B : Scheme.{u}} [CharP k 2] (b : B ⟶ S k) (f : B ⟶ A k) :
    Torsor (baseGroup (kernel k) b) where
  obj := { X := roots f, mod := action b f }
  flat := inferInstanceAs (Flat (pullback.snd sq f))
  surjective := inferInstanceAs (Surjective (pullback.snd sq f))
  locallyOfFinitePresentation := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd sq f))
  simplyTransitive := actionST b f

abbrev line (k : Type u) [Field k] : Over (S k) := Over.mk ar

def sectionAt (r : Γ(S k, ⊤)) : Over.mk (𝟙 (S k)) ⟶ line k :=
  Over.homMk (point (𝟙 _) r) (point_over _ _)

def xy : pullback (line k).hom (line k).hom ⟶ A k :=
  point (pullback.snd _ _ ≫ (line k).hom) (coord (pullback.fst (line k).hom (line k).hom) *
    coord (pullback.snd (line k).hom (line k).hom))

lemma xy_fiber (r : Γ(S k, ⊤)) :
    coord (fiberInclusion (line k) (line k) (sectionAt r) ≫ xy) =
      ar.appTop r * coord (𝟙 (A k)) := by
  rw [coord_precomp, xy, coord_point, map_mul, ← coord_precomp, ← coord_precomp]
  change coord (pullback.lift _ _ _ ≫ pullback.fst _ _) * coord (pullback.lift _ _ _ ≫ _) = _
  rw [pullback.lift_fst, pullback.lift_snd]
  simp [sectionAt, coord_precomp]

-- A section of the first fiber would give a section of the second under an isomorphism.
lemma fibers_differ {B : Scheme.{u}} (f : B ⟶ A k) (i j : A k ⟶ B)
    (hi : coord (i ≫ f) = 0) (hj : coord (j ≫ f) = coord (𝟙 (A k)))
    (e : (Over.pullback i).obj (roots f) ≅ (Over.pullback j).obj (roots f)) : False := by
  let Q : Over (A k) := Over.mk (𝟙 (A k))
  let v := ((Over.mapPullbackAdj j).homEquiv Q (roots f)).symm
    ((Over.mapPullbackAdj i).homEquiv Q (roots f) (rootLift f 0 (by simp [Q, hi])) ≫ e.hom)
  exact no_square_coord _ ((rootVal_sq f v).trans (by simp [Q, hj]))

end
end Counter86041

open Counter86041 OMA.S_mo_86041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86041.main) := by
  intro h
  let k := AlgebraicClosure (ULift (ZMod 2))
  have hc : ConnectedSpace (line k).left :=
    @IrreducibleSpace.connectedSpace (PrimeSpectrum k[X]) _ PrimeSpectrum.irreducibleSpace
  obtain ⟨e, -⟩ := h k (line k) (line k) line_smooth line_smooth hc hc (kernel k)
    (inferInstanceAs (IsFinite (pullback.snd sq (zeroPoint k)))) (sectionAt 0) (sectionAt 1)
  exact fibers_differ xy (fiberInclusion (line k) (line k) (sectionAt 0))
    (fiberInclusion (line k) (line k) (sectionAt 1)) (by simp [xy_fiber]) (by simp [xy_fiber])
    (e (counterTorsor _ xy))

end
