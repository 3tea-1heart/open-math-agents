import OMAStatements.S_mo_407472

open CategoryTheory Rep groupCohomology
open OMA.S_mo_407472

namespace SignQuotient

noncomputable section
variable {G : Type} [Group G] {k : Type} [Field k] (S : Subgroup G) [S.Normal]

/-- 对核取不变向量仍保持满射。 -/
lemma invariant_epi [Fintype S] [Invertible (Fintype.card S : k)]
    {E X : Rep.{0} k G} (e : E ⟶ X) [Epi e] :
    Epi ((quotientToInvariantsFunctor k S).map e) := by
  apply (Rep.epi_iff_surjective _).mpr
  intro x
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective e).mp inferInstance x.val
  refine ⟨⟨_, Representation.averageMap_invariant (E.ρ.comp S.subtype) y⟩, Subtype.ext ?_⟩
  change e.hom (Representation.averageMap (E.ρ.comp S.subtype) y) = x.val
  rw [← Representation.averageMap_id (X.ρ.comp S.subtype) x.val x.property]
  simp [Representation.averageMap, GroupAlgebra.average, map_sum, Rep.hom_comm_apply, hy]

/-- 将商群表示沿商映射拉回时，投射对象仍是投射对象。 -/
lemma preserves [Fintype S] [Invertible (Fintype.card S : k)] :
    (resFunctor.{0} (k := k) (QuotientGroup.mk' S)).PreservesProjectiveObjects where
  projective_obj {P} hp := by
    constructor
    intro E X f e he
    let i : res (QuotientGroup.mk' S) P ⟶ X.toInvariants S :=
      ofHom ⟨f.hom.toLinearMap.codRestrict _ (by
        intro x s
        change X.ρ s.val (f.hom x) = f.hom x
        rw [← Rep.hom_comm_apply f]
        change f.hom (P.ρ (s.val : G ⧸ S) x) = _
        rw [(QuotientGroup.eq_one_iff _).mpr s.property, map_one]
        rfl), fun g => LinearMap.ext fun x => Subtype.ext (Rep.hom_comm_apply f g x)⟩
    let j : P ⟶ X.quotientToInvariants S :=
      liftHomOfSurj (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective S) i
    obtain ⟨t, ht⟩ := @Projective.factors _ _ _ hp _ _ j
      ((quotientToInvariantsFunctor k S).map e) (invariant_epi S e)
    refine ⟨resMap (QuotientGroup.mk' S) t ≫ ofHom (E.ρ.quotientToInvariants_lift S), ?_⟩
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun u : P ⟶ X.quotientToInvariants S => (u.hom x).val) ht

section Comparison

variable {H : Type} [Group H] (p : G →* H)
open Finsupp TensorProduct

/-- 商映射在非齐次 bar 分解的自由生成元上逐项作用。 -/
def barPart (k : Type) [Field k] (n : ℕ) :
    free k G (Fin n → G) ⟶ res p (free k H (Fin n → H)) :=
  freeLift k G _ fun x => single (p ∘ x) (.single 1 1)

lemma barPart_single {n : ℕ} (x : Fin n → G) (g : G) (r : k) :
    (barPart p k n).hom (single x (.single g r)) = single (p ∘ x) (.single (p g) r) := by
  simp [barPart, Rep.freeLift, Rep.free, Rep.res]

lemma barPart_comm (n : ℕ) :
    barPart p k (n+1) ≫ resMap p (barComplex.d k H n) =
      barComplex.d k G n ≫ barPart p k n := by
  refine free_ext k G _ _ _ fun x => ?_
  change (barComplex.d k H n).hom ((barPart p k (n+1)).hom (single x (.single 1 1))) =
    (barPart p k n).hom ((barComplex.d k G n).hom (single x (.single 1 1)))
  rw [barPart_single, map_one, barComplex.d_single, barComplex.d_single, map_add, map_sum]
  rw [barPart_single]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [barPart_single, map_one, Fin.comp_contractNth (· * ·) (· * ·) (map_mul p)]

def barMap (k : Type) [Field k] :
    barComplex k G ⟶ ((resFunctor p).mapHomologicalComplex _).obj (barComplex k H) where
  f := barPart p k
  comm' i j (h : j + 1 = i) := by
    subst i
    change barPart p k _ ≫ resMap p ((barComplex k H).d (j+1) j) =
      (barComplex k G).d (j+1) j ≫ barPart p k _
    rw [barComplex.d_def, barComplex.d_def]
    exact barPart_comm p j

set_option maxHeartbeats 800000 in
lemma augmentation (x : Fin 0 → G) :
    ((barResolution k G).π.f 0).hom (single x (.single 1 1)) = (1 : k) := by
  change (standardComplex.ε k G).hom
    ((diagonalSuccIsoFree k G 0).inv.hom (single x (.single 1 1))) = _
  have e : (diagonalSuccIsoFree k G 0).inv.hom (single x (.single 1 1)) =
      MonoidAlgebra.single ((Action.diagonalSuccIsoTensorTrivial G 0).inv.hom ((1 : G), x))
        ((1 : k) * 1) := by
    change (diagonalSuccIsoTensorTrivial k G 0).inv.hom
      ((leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom (single x (.single 1 1))) = _
    have h : (leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom
        (single x (.single 1 1)) = .single 1 1 ⊗ₜ[k] .single x 1 :=
      Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x 1 1
    rw [h]
    have hμ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
      (X := Action.leftRegular G) (Y := Action.trivial G (Fin 0 → G)) (1 : G) x 1 1
    have hm := Representation.linearizeMap_single (k := k)
      (Action.diagonalSuccIsoTensorTrivial G 0).inv ((1 : G), x) ((1 : k) * 1)
    exact (congrArg (fun v => (Representation.linearizeMap
      (Action.diagonalSuccIsoTensorTrivial G 0).inv) v) hμ).trans hm
  rw [e]
  simp [standardComplex.ε]

variable [(resFunctor.{0} (k := k) p).PreservesProjectiveObjects]

/-- 两个投射分解之间提升恒等态射的具体比较映射。 -/
def comparison : ProjectiveResolution.Hom (barResolution k G)
    ((resFunctor p).mapProjectiveResolution (barResolution k H)) (𝟙 (Rep.trivial k G k)) where
  hom := barMap p k
  hom_f_zero_comp_π_f_zero := by
    refine free_ext k G _ _ _ fun x => ?_
    change ((barResolution k H).π.f 0).hom ((barPart p k 0).hom (single x (.single 1 1))) =
      ((barResolution k G).π.f 0).hom (single x (.single 1 1))
    rw [barPart_single, map_one, augmentation, augmentation]

end Comparison

/-- 任一提升恒等态射的映射都是链同伦等价。 -/
def liftEquiv {X : Rep.{0} k G} {P Q : ProjectiveResolution X}
    (f : ProjectiveResolution.Hom P Q (𝟙 X)) :
    HomotopyEquiv P.complex Q.complex where
  hom := f.hom
  inv := ProjectiveResolution.lift (𝟙 X) Q P
  homotopyHomInvId := by
    apply ProjectiveResolution.liftHomotopy (𝟙 X) <;> simp
  homotopyInvHomId := by
    apply ProjectiveResolution.liftHomotopy (𝟙 X) <;> simp

/-- 在 Hom 复形上预合成上述同伦等价。 -/
def precomp {C D : ChainComplex (Rep.{0} k G) ℕ} (e : HomotopyEquiv C D) (A : Rep k G) :
    D.linearYonedaObj k A ⟶ C.linearYonedaObj k A :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda k _).obj A).rightOp.mapHomotopyEquiv e).hom.op)

lemma precomp_quasi {C D : ChainComplex (Rep.{0} k G) ℕ} (e : HomotopyEquiv C D) (A : Rep k G) :
    QuasiIso (precomp e A) := by
  let e' := ((linearYoneda k (Rep.{0} k G)).obj A).rightOp.mapHomotopyEquiv e
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff e'.hom).mpr e'.quasiIso_hom

section Inflation
variable {H : Type} [Group H] (p : G →* H)
open Finsupp

/-- 满同态的拉回在表示之间的 Hom 空间上给出线性同构。 -/
def homRes (hp : Function.Surjective p) (X Y : Rep.{0} k H) :
    (X ⟶ Y) ≃ₗ[k] (res p X ⟶ res p Y) where
  toFun := resMap p
  invFun := liftHomOfSurj p hp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def resIso (hp : Function.Surjective p) (A : Rep.{0} k H) :
    (barComplex k H).linearYonedaObj k A ≅
    ChainComplex.linearYonedaObj
      (((resFunctor p).mapHomologicalComplex _).obj (barComplex k H)) k (res p A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (homRes p hp ((barComplex k H).X n) A).toModuleIso)
    (fun _ _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

variable [(resFunctor.{0} (k := k) p).PreservesProjectiveObjects]

set_option maxHeartbeats 600000 in
lemma identify (hp : Function.Surjective p) (A : Rep.{0} k H) :
    cochainsMap (A := A) p (𝟙 _) ≫ (inhomogeneousCochainsIso (res p A)).hom =
    ((inhomogeneousCochainsIso A) ≪≫ resIso p hp A).hom ≫
      precomp (liftEquiv (comparison (k := k) p)) (res p A) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  refine free_ext k G _ _ _ fun x => ?_
  change (freeLift k G (res p A) (fun y : Fin n → G => f (p ∘ y))).hom (single x (.single 1 1)) =
    (freeLift k H A f).hom ((barPart p k n).hom (single x (.single 1 1)))
  rw [barPart_single, map_one]
  simp [Rep.freeLift]

lemma inflation (hp : Function.Surjective p) (A : Rep.{0} k H) (n : ℕ) :
    IsIso (groupCohomology.map (A := A) p (𝟙 _) n) := by
  have h : QuasiIso (cochainsMap (A := A) p (𝟙 _)) := by
    rw [← quasiIso_iff_comp_right _ (inhomogeneousCochainsIso (res p A)).hom,
      identify p hp A]
    exact (quasiIso_iff_comp_left ((inhomogeneousCochainsIso A) ≪≫ resIso p hp A).hom
      (precomp (liftEquiv (comparison (k := k) p)) (res p A))).mpr (precomp_quasi _ _)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp (h.quasiIsoAt n)

end Inflation

lemma quotient_iso (hc : (Nat.card S : k) ≠ 0) (A : Rep.{0} k (G ⧸ S)) (n : ℕ) :
    IsIso (groupCohomology.map (A := A) (QuotientGroup.mk' S) (𝟙 _) n) := by
  have : Finite S := Nat.finite_of_card_ne_zero (by intro h; simp [h] at hc)
  let _ := Fintype.ofFinite S
  let _ : Invertible (Fintype.card S : k) :=
    invertibleOfNonzero (by rwa [← Nat.card_eq_fintype_card])
  have := preserves (k := k) S
  exact inflation (QuotientGroup.mk' S) (QuotientGroup.mk'_surjective S) A n

end
end SignQuotient

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_407472.main := by
  intro Q hQ
  let m : symplecticGroup (Fin 28) ℤ := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have hm : m ∈ integralStabilizer Q := by
    intro v
    change Q ((Int.castRingHom ℝ).mapMatrix (-1 : Matrix Coord Coord ℤ) *ᵥ v) = Q v
    rw [map_neg, map_one, neg_mulVec, one_mulVec]
    have hv := hQ (-1) v
    norm_num at hv
    exact hv
  let z : integralStabilizer Q := ⟨m, hm⟩
  have hz : orderOf z = 2 := by
    apply orderOf_eq_prime
    · rw [sq]
      apply Subtype.ext
      apply Subtype.ext
      change (-1 : Matrix Coord Coord ℤ) * (-1) = 1
      simp
    · intro h
      have he : (-1 : Matrix Coord Coord ℤ) = 1 :=
        congrArg (fun x : integralStabilizer Q => x.val.val) h
      have h' := congrArg (fun M : Matrix Coord Coord ℤ => M (.inl 0) (.inl 0)) he
      norm_num at h'
  have central : z ∈ Subgroup.center (integralStabilizer Q) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    apply Subtype.ext
    change g.val.val * (-1) = (-1) * g.val.val
    simp
  have hn : (Subgroup.zpowers z).Normal := by
    constructor
    intro a ha b
    rw [Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr central ha) b, mul_inv_cancel_right]
    exact ha
  refine ⟨z, rfl, hz, central, hn, ?_⟩
  intro k _ hk A n
  apply SignQuotient.quotient_iso _ _ A n
  rwa [Nat.card_zpowers, hz, Nat.cast_ofNat]
