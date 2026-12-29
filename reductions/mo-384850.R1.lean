import OMAStatements.S_mo_384850
import Mathlib

/-!
# Finite maps from products of curves by interpolation at closed points

Credit: @PythonProgrammer77. An earlier note by @alecdibble proposed
inductively avoiding translates by degree bounds on complete intersections.
Here we use open projection and quasi-compactness to reduce avoidance to
a finite set of closed points. The curve can be any map hitting those points.

The two inputs below are projectivity of abelian varieties and the curve case
of Poonen, Bertini theorems over finite fields, Corollary 3.4. All geometric
fibers of a projection from a product with a curve have dimension one.
We use the actual fibers over residue fields to show finiteness at every step.

The affine dimension arguments in Curves.Ruling adapt my earlier work
on mo-370312.R2.H2 (pull request 386625).
-/

namespace OMA.R_mo_384850_R1
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj
open OMA.S_mo_384850

/-- Projectivity of abelian varieties over finite fields. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [IsProper X.hom] [GeometricallyIntegral X.hom] [GrpObj X], ProjectiveOver X

/-- Interpolation by a curve. Poonen's Corollary 3.4 for y = 1 even allows
one to take i to be a closed immersion. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [Smooth X.hom] [GeometricallyIntegral X.hom], ProjectiveOver X →
    ∀ n : ℕ, 0 < n → topologicalKrullDim X.left = n →
    ∀ s : Set X.left, s.Finite → s ⊆ closedPoints X.left →
      ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
        ∃ i : C ⟶ X, s ⊆ Set.range i.left

namespace Curves
noncomputable section

variable {S : Scheme.{0}} {A B X : Over S}

lemma pb_right (f : A ⟶ X) (B : Over S) :
    IsPullback (fst A B).left (f ▷ B).left f.left (fst X B).left := by
  have hb : IsPullback (fst X B).left (snd X B).left X.hom B.hom :=
    IsPullback.of_hasPullback _ _
  apply IsPullback.of_bot _ _ hb
  · rw [Over.snd_left, Over.whiskerRight_left_snd,Over.w]
    exact IsPullback.of_hasPullback _ _
  · rw [Over.fst_left, Over.fst_left, Over.whiskerRight_left_fst]

lemma pb_left (A : Over S) (f : B ⟶ X) :
    IsPullback (snd A B).left (A ◁ f).left f.left (snd A X).left := by
  have hb : IsPullback (snd A X).left (fst A X).left X.hom A.hom :=
    (IsPullback.of_hasPullback _ _).flip
  apply IsPullback.of_bot _ _ hb
  · rw [Over.fst_left, Over.whiskerLeft_left_fst,Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  · rw [Over.snd_left, Over.snd_left, Over.whiskerLeft_left_snd]

lemma finite_left (A : Over S) (f : B ⟶ X) [IsFinite f.left] :
    IsFinite (A ◁ f).left :=
  MorphismProperty.of_isPullback (P := @IsFinite) (pb_left A f) inferInstance

lemma range_right (f : A ⟶ X) (B : Over S) (p : (X ⊗ B).left)
    (hp : (fst X B).left p ∈ Set.range f.left) :
    p ∈ Set.range (f ▷ B).left := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨q,_,hq⟩ := Scheme.exists_preimage_of_isPullback (pb_right f B) x p hx
  exact ⟨q,hq⟩

lemma shear [GrpObj X] (i : A ⟶ X) :
    ∃ e : A ⊗ X ≅ A ⊗ X,
      e.hom ≫ fst _ _ = fst _ _ ∧
      e.inv ≫ snd _ _ = (fst _ _ ≫ i)⁻¹ * snd _ _ := by
  let a := fst A X ≫ i
  let l := lift (fst A X) (a * snd A X)
  let r := lift (fst A X) (a⁻¹ * snd A X)
  have lr : l ≫ r = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l,r]
    · simp [l,r,a,GrpObj.comp_inv,MonObj.comp_mul]
  have rl : r ≫ l = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l,r]
    · simp [l,r,a,MonObj.comp_mul]
  exact ⟨⟨l,r,lr,rl⟩,lift_fst _ _,lift_snd _ _⟩

end
end Curves

namespace Curves
noncomputable section

variable {k : Type} [Field k]
variable (X : Over (Spec (.of k)))

lemma open_sample (W : Set (X ⊗ X).left) (hW : IsOpen W)
    (v : X.left) (hv : IsClosed {v}) :
    IsOpen ((snd X X).left '' (W ∩ (fst X X).left ⁻¹' {v})) := by
  let g := X.left.fromSpecResidueField v
  have hg : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp hv
  let V := Over.mk (g ≫ X.hom)
  let i : V ⟶ X := Over.homMk g rfl
  have hi : Set.range i.left = {v} := Scheme.range_fromSpecResidueField ..
  have hu : UniversallyOpen (snd V X).left := by
    change UniversallyOpen (pullback.snd (g ≫ X.hom) X.hom)
    infer_instance
  have hr : Set.range (i ▷ X).left = (fst X X).left ⁻¹' {v} := by
    rw [← hi]
    refine Set.Subset.antisymm ?_ (fun p hp => range_right i X p hp)
    rintro _ ⟨p,rfl⟩
    refine ⟨(fst V X).left p,?_⟩
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,Over.fst_left,
      Over.fst_left,Over.whiskerRight_left_fst]
  rw [← hr,← Set.image_preimage_eq_inter_range,← Set.image_comp]
  have he : (i ▷ X).left ≫ (snd X X).left = (snd V X).left :=
    Over.whiskerRight_left_snd _
  change IsOpen (((i ▷ X).left ≫ (snd X X).left) '' _)
  rw [he]
  exact (snd V X).left.isOpenMap _ (hW.preimage (i ▷ X).left.continuous)

variable [IsProper X.hom]

lemma sample (W : Set (X ⊗ X).left) (hW : IsOpen W)
    (hw : ∀ x : X.left, ∃ p ∈ W, (snd X X).left p = x) :
    ∃ s : Set X.left, s.Finite ∧ s ⊆ closedPoints X.left ∧
      ∀ x : X.left, ∃ p ∈ W, (fst X X).left p ∈ s ∧ (snd X X).left p = x := by
  let U := fun v : closedPoints X.left =>
    (snd X X).left '' (W ∩ (fst X X).left ⁻¹' {v.val})
  have hU : ∀ v, IsOpen (U v) := fun v => open_sample X W hW v.val v.property
  have hJ : JacobsonSpace X.left :=
    LocallyOfFiniteType.jacobsonSpace (Y:=Spec _) X.hom
  have ht : LocallyOfFiniteType (fst X X).left := by
    rw [Over.fst_left]
    infer_instance
  have hJ' : JacobsonSpace (X ⊗ X).left :=
    LocallyOfFiniteType.jacobsonSpace (fst X X).left
  have hc : Set.univ ⊆ ⋃ v, U v := by
    by_contra h
    obtain ⟨x,_,hx⟩ := Set.not_subset.mp h
    obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints
      (show ((⋃ v, U v)ᶜ).Nonempty from ⟨x,hx⟩) (isOpen_iUnion hU).isClosed_compl.isLocallyClosed
    obtain ⟨p,hp,he⟩ := hw y
    have has : (W ∩ (snd X X).left ⁻¹' {y}).Nonempty := ⟨p,hp,he⟩
    obtain ⟨z,⟨hz,hzy⟩,hzc⟩ := nonempty_inter_closedPoints has
      (hW.isLocallyClosed.inter (IsClosed.isLocallyClosed
        ((show IsClosed {y} from hy').preimage (snd X X).left.continuous)))
    exact hy (Set.mem_iUnion.mpr ⟨⟨_,(fst X X).left.closePoints_subset_preimage_closedPoints hzc⟩,
      z,⟨hz,rfl⟩,hzy⟩)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hc
  refine ⟨Subtype.val '' (s:Set (closedPoints X.left)),s.finite_toSet.image _,
    ?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · intro x
    obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨p,⟨hp,hv'⟩,he⟩ := hx
    exact ⟨p,hp,⟨v,hv,(show (fst X X).left p = v.val from hv').symm⟩,he⟩

end
end Curves

namespace Curves
noncomputable section

variable {k : Type} [Field k]
variable {X : Over (Spec (.of k))} [IsProper X.hom] [GrpObj X]

/-- Any proper closed subset admits a finite sample of closed points
that meets the complement of every translate, over every residue field. -/
lemma escape {Z : Set X.left} (hz : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ s : Set X.left, s.Finite ∧ s ⊆ closedPoints X.left ∧
      ∀ (C : Over (Spec (.of k))) (i : C ⟶ X), s ⊆ Set.range i.left →
        ∀ x : X.left, ∃ p : (C ⊗ X).left, (snd C X).left p = x ∧
          ((fst C X ≫ i)⁻¹ * snd C X).left p ∉ Z := by
  let D : X ⊗ X ⟶ X := (fst X X)⁻¹ * snd X X
  let W := D.left ⁻¹' Zᶜ
  have ho : IsOpen W := hz.isOpen_compl.preimage D.left.continuous
  have hb (x : X.left) : ∃ p ∈ W, (snd X X).left p = x := by
    obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hn
    obtain ⟨p,hp,hq⟩ := Scheme.Pullback.exists_preimage_pullback
      (f:=X.hom) (g:=X.hom) y x (Subsingleton.elim _ _)
    let u : X ⊗ X ⟶ X ⊗ X := lift (snd X X * (fst X X)⁻¹) (snd X X)
    have h1 : u ≫ D = fst X X := by
      simp [u,D,MonObj.comp_mul,GrpObj.comp_inv]
    have h2 : u ≫ snd X X = snd X X := lift_snd _ _
    refine ⟨u.left p,?_,?_⟩
    · change D.left (u.left p) ∉ Z
      change (u ≫ D).left p ∉ Z
      rw [h1,Over.fst_left,hp]
      exact hy
    · change (u ≫ snd X X).left p = x
      rw [h2]
      exact hq
  obtain ⟨s,hf,hc,hs⟩ := sample X W ho hb
  refine ⟨s,hf,hc,?_⟩
  intro C i hi x
  obtain ⟨p,hp,hv,he⟩ := hs x
  obtain ⟨q,hq⟩ := range_right i X p (hi hv)
  have h1 : i ▷ X ≫ D = (fst C X ≫ i)⁻¹ * snd C X := by
    simp [D,MonObj.comp_mul,GrpObj.comp_inv]
  refine ⟨q,?_,?_⟩
  · rw [← whiskerRight_snd i X]
    change (snd X X).left ((i ▷ X).left q) = x
    rw [hq,he]
  · rw [← h1]
    change D.left ((i ▷ X).left q) ∉ Z
    rw [hq]
    exact hp

end
end Curves

namespace Curves
noncomputable section

section
variable {U V : Type} [TopologicalSpace U] [T0Space U] [QuasiSober U]
variable [TopologicalSpace V] [T0Space V] [QuasiSober V]

omit [T0Space V] in
lemma miss_generic [IrreducibleSpace V] {s : Set V} (hc : IsClosed s) (hn : s ≠ Set.univ) :
    genericPoint V ∉ s := by
  intro h
  apply hn
  exact Set.eq_univ_of_forall fun x =>
    closure_minimal (Set.singleton_subset_iff.mpr h) hc
      (specializes_iff_mem_closure.mp (genericPoint_specializes x))

lemma dim_cmp {f : U → V} (hf : Continuous f) (hc : IsClosedMap f)
    (hd : ∀ y, IsDiscrete (f ⁻¹' {y})) (hs : Function.Surjective f) :
    topologicalKrullDim V ≤ topologicalKrullDim U := by
  let := specializationOrder U
  let := specializationOrder V
  have hm : StrictMono f := by
    intro a b h
    refine lt_of_le_of_ne ?_ ?_
    · exact Specializes.map h.le hf
    intro e
    exact h.ne ((hd (f b)).eq_of_specializes h.le rfl e).symm
  have lift' (a : U) (b : V) (h : b < f a) : ∃ a', a' < a ∧ f a' = b := by
    have hb : b ∈ closure (f '' {a}) := by
      rw [Set.image_singleton]
      exact specializes_iff_mem_closure.mp h.le
    rw [hc.closure_image_eq_of_continuous hf] at hb
    obtain ⟨x,hx,rfl⟩ := hb
    exact ⟨x,lt_of_le_of_ne (specializes_iff_mem_closure.mpr hx)
      (fun h' => h.ne (congrArg f h')),rfl⟩
  rw [topologicalKrullDim,topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=V)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=U)),
    Order.krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  obtain ⟨x,rfl⟩ := hs y
  rw [← Order.height_eq_of_strictMono f hm lift']
  exact Order.height_le_krullDim x

lemma dim_drop [IrreducibleSpace V] {f : U → V} (hf : Continuous f)
    (hc : IsClosed (Set.range f)) (hd : ∀ y, IsDiscrete (f ⁻¹' {y}))
    (hn : Set.range f ≠ Set.univ) (n : ℕ) (h : topologicalKrullDim V = n) :
    topologicalKrullDim U < n := by
  let := specializationOrder U
  let := specializationOrder V
  have hm : StrictMono f := by
    intro a b ha
    refine lt_of_le_of_ne ?_ ?_
    · exact Specializes.map ha.le hf
    intro e
    exact ha.ne ((hd (f b)).eq_of_specializes ha.le rfl e).symm
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=V))] at h
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=U))]
  apply Order.krullDim_lt_coe_iff.mpr
  intro l
  have hlt : f l.last < genericPoint V :=
    lt_of_le_of_ne (genericPoint_specializes _) (fun e => miss_generic hc hn ⟨_,e⟩)
  let p : LTSeries V := (l.map f hm).snoc (genericPoint V) hlt
  have hh := (Order.LTSeries.length_le_krullDim p).trans_eq h
  change (↑(l.length + 1) : WithBot ℕ∞) ≤ ↑n at hh
  exact_mod_cast hh

lemma curve_finite [IrreducibleSpace V] [TopologicalSpace.NoetherianSpace V] (h : topologicalKrullDim V = 1)
    {s : Set V} (hc : IsClosed s) (hn : s ≠ Set.univ) : s.Finite := by
  let := specializationOrder V
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=V))] at h
  have hmiss := miss_generic hc hn
  obtain ⟨T,hT,hcT,hiT,rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  apply hT.sUnion
  intro t ht
  let y := (hiT t ht).genericPoint
  have hy : IsGenericPoint y t := (hiT t ht).isGenericPoint_genericPoint (hcT t ht)
  have hlt : y < genericPoint V := by
    refine lt_of_le_of_ne ?_ ?_
    · exact genericPoint_specializes _
    intro e
    exact hmiss (Set.mem_sUnion_of_mem (e ▸ hy.mem : genericPoint V ∈ t) ht)
  apply (Set.finite_singleton y).subset
  intro x hx
  change x = y
  by_contra hxy
  have h1 : x < y := lt_of_le_of_ne (hy.specializes hx) hxy
  let p : LTSeries V := ((RelSeries.singleton _ x).snoc y h1).snoc (genericPoint V)
    (by exact lt_of_eq_of_lt (RelSeries.last_snoc _ _ _) hlt)
  have hh := (Order.LTSeries.length_le_krullDim p).trans_eq h
  change (↑(2 : ℕ) : WithBot ℕ∞) ≤ 1 at hh
  norm_num at hh

end

lemma finite_step {A B X : Scheme.{0}} (h : A ⟶ B) (g : B ⟶ X)
    [IsFinite h] [IsProper g] [GeometricallyIntegral g]
    (d : ∀ x, topologicalKrullDim (g.fiber x) = 1)
    (avoid : ∀ x : X, ∃ p : B, g p = x ∧ p ∉ Set.range h) :
    IsFinite (h ≫ g) := by
  have hq : LocallyQuasiFinite (h ≫ g) := by
    apply locallyQuasiFinite_iff_finite_preimage_singleton.mpr
    intro x
    let j := g.fiberι x
    have ht : (j ⁻¹' Set.range h).Finite := by
      have : IsProper (g.fiberToSpecResidueField x) :=
        inferInstanceAs (IsProper (pullback.snd g (X.fromSpecResidueField x)))
      have : IsLocallyNoetherian (g.fiber x) :=
        LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField x)
      have : CompactSpace (g.fiber x) :=
        QuasiCompact.compactSpace_of_compactSpace (g.fiberToSpecResidueField x)
      have : AlgebraicGeometry.IsNoetherian (g.fiber x) := {}
      apply curve_finite (d x) ((h.isClosedMap.isClosed_range).preimage j.continuous)
      obtain ⟨p,hp,hn⟩ := avoid x
      obtain ⟨q,rfl⟩ : p ∈ Set.range j := (g.range_fiberι x).ge hp
      intro e
      exact hn (show q ∈ j ⁻¹' Set.range h from e.symm ▸ Set.mem_univ q)
    apply (h.finite_preimage (ht.image j)).subset
    intro a ha
    obtain ⟨q,hq⟩ : h a ∈ Set.range j := (g.range_fiberι x).ge ha
    exact ⟨q,⟨a,hq.symm⟩,hq⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end
end Curves

namespace Curves
noncomputable section
open scoped TensorProduct
namespace Ruling
open Algebra
variable {K A B : Type} [CommRing A] [CommRing B]

lemma integral_dim [Algebra A B] [Algebra.IsIntegral A B]
    (h : Function.Injective (algebraMap A B)) : ringKrullDim B = ringKrullDim A := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q hp
    exact Ideal.IsIntegral.comap_lt_comap (R := A) (show p.asIdeal < q.asIdeal from hp)
  · apply sSup_le
    rintro _ ⟨l,rfl⟩
    have le : Ideal.comap (algebraMap A B) ⊥ ≤ l.head.asIdeal := by
      intro x hx
      rw [show x = 0 from h ((show algebraMap A B x = 0 from hx).trans (map_zero _).symm)]
      exact Ideal.zero_mem _
    obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ le
    have : P.LiesOver l.head.asIdeal := ⟨he.symm⟩
    obtain ⟨L,hL,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    change (l.length : WithBot ℕ∞) ≤ ringKrullDim B
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

lemma affine_dim (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = d ∧ trdeg K A = d := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral P A := ⟨fun x => hi x⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  refine ⟨d,?_,?_⟩
  · rw [integral_dim (A := P) (B := A) hf]
    simp [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  · rw [← trdeg_add_eq K P,(show trdeg P A = 0 from trdeg_eq_zero),add_zero]
    simp [P,MvPolynomial.trdeg_of_isDomain]
end Ruling
namespace Ruling
open TopologicalSpace Topology Order

lemma local_bound {X : Type} [TopologicalSpace X] (d : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (g : Y → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim Y ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_coheight]
  apply iSup_le
  intro A
  rw [coheight_eq_krullDim_Ici]
  obtain ⟨x,hx⟩ := A.isIrreducible'.nonempty
  obtain ⟨Y,t,g,hg,⟨y,rfl⟩,hd⟩ := h x
  have hy (U : Set.Ici A) : g y ∈ U.val := (show A ≤ U.val from U.property) hx
  let f : Set.Ici A → IrreducibleCloseds Y := fun U =>
    ⟨g ⁻¹' (U.val : Set X), U.val.isIrreducible'.preimage hg ⟨g y,hy U,y,rfl⟩,
      U.val.isClosed'.preimage hg.continuous⟩
  have he (U : Set.Ici A) : closure (g '' (f U : Set Y)) = (U.val : Set X) :=
    closure_image_preimage_of_isPreirreducible g hg.isOpenMap _ ⟨y,hy U⟩
      U.val.isIrreducible'.isPreirreducible U.val.isClosed'
  refine (krullDim_le_of_strictMono f ?_).trans hd
  intro U V huv
  apply lt_of_le_not_ge
  · exact fun _ hu => (show (U.val : Set X) ⊆ V.val from huv.le) hu
  intro hv
  apply huv.not_ge
  change (V.val : Set X) ⊆ U.val
  rw [← he V,← he U]
  exact closure_mono (Set.image_mono hv)
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology Algebra

lemma dim_away (K : Type) [Field K] {B : Type} [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.FiniteType K B] (t : B) (ht : t ≠ 0) :
    ringKrullDim (Localization.Away t) = ringKrullDim B := by
  let A := Localization.Away t
  have : IsDomain A := Localization.Away.isDomain ht
  have : Algebra.FiniteType K A := Algebra.FiniteType.trans (R := K) (S := B) (A := A)
    inferInstance inferInstance
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr
    (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors ht))
  have : Algebra.IsAlgebraic B A := IsLocalization.isAlgebraic A (Submonoid.powers t)
  obtain ⟨d,hd,h⟩ := affine_dim K B
  obtain ⟨e,he,u⟩ := affine_dim K A
  rw [← trdeg_add_eq K B,show Algebra.trdeg B A = 0 from trdeg_eq_zero,
    add_zero,h] at u
  exact he.trans ((congrArg (Nat.cast : ℕ → WithBot ℕ∞) (show e = d by exact_mod_cast u.symm)).trans hd.symm)

set_option maxHeartbeats 900000 in
lemma chart_dim {K : Type} [Field K] {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType p] {R : Type} [CommRing R] [IsDomain R] (a : Spec (.of R) ⟶ Z)
    [IsOpenImmersion a] : topologicalKrullDim Z = ringKrullDim R := by
  rw [← topologicalKrullDim_eq_ringKrullDim]
  refine le_antisymm (local_bound _ ?_) a.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  intro x
  obtain ⟨B,i,hi,b,hb⟩ : ∃ (B : CommRingCat.{0}) (i : Spec B ⟶ Z),
      IsOpenImmersion i ∧ ∃ b, i b = x := ⟨_, Z.affineCover.f (Z.affineCover.idx x),
        inferInstanceAs (IsOpenImmersion (Z.affineCover.f (Z.affineCover.idx x))),
        Z.affineCover.covers x⟩
  refine ⟨Spec B,inferInstance,i,i.isOpenEmbedding,⟨b,hb⟩,?_⟩
  have : Nonempty (Spec B) := ⟨b⟩
  have : IsDomain B := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion i)
  let g := Spec.preimage (i ≫ p)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := nonempty_preirreducible_inter i.isOpenEmbedding.isOpen_range
    a.isOpenEmbedding.isOpen_range (Set.range_nonempty i) (Set.range_nonempty a)
  have hn : i ⁻¹' Set.range a ∈ 𝓝 c := (a.isOpenEmbedding.isOpen_range.preimage i.continuous).mem_nhds hc
  obtain ⟨_,⟨t,rfl⟩,ht,he⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp hn
  have ht' : t ≠ 0 := fun h => ht (h.symm ▸ c.asIdeal.zero_mem)
  let A := Localization.Away t
  let l := Spec.map (CommRingCat.ofHom (algebraMap B A))
  have hl : Set.range (l ≫ i) ⊆ Set.range a := by
    rintro _ ⟨d,rfl⟩
    apply he
    change l d ∈ (basicOpen t : Set (PrimeSpectrum B))
    rw [← localization_away_comap_range A t]
    exact ⟨d,rfl⟩
  let u := IsOpenImmersion.lift a (l ≫ i) hl
  have hu : IsInducing u := by
    apply IsInducing.of_comp u.continuous a.continuous
    change IsInducing (u ≫ a)
    rw [IsOpenImmersion.lift_fac]
    exact (l ≫ i).isOpenEmbedding.isEmbedding.isInducing
  change topologicalKrullDim (PrimeSpectrum B) ≤ _
  rw [topologicalKrullDim_eq_ringKrullDim,← dim_away K t ht',
    ← topologicalKrullDim_eq_ringKrullDim]
  exact hu.topologicalKrullDim_le
end Ruling

namespace Ruling
open Algebra

set_option maxHeartbeats 900000 in
lemma tensor_dim (K A B : Type) [Field K] [CommRing A] [CommRing B] [IsDomain A]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [IsNoetherianRing B]
    (hd : ringKrullDim A = 1) :
    ringKrullDim (A ⊗[K] B) = ringKrullDim B + 1 := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have : Algebra.IsIntegral P A := ⟨fun x => hi x⟩
  have hfin : f.toRingHom.Finite :=
    RingHom.finite_algebraMap.mpr (Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨inferInstance,Algebra.FiniteType.of_restrictScalars_finiteType K P A⟩)
  have h1 : (↑d : WithBot ℕ∞) = 1 := by
    rw [integral_dim (A := P) (B := A) hf] at hd
    simpa [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field] using hd
  let g := Algebra.TensorProduct.map f (AlgHom.id K B)
  have hinj : Function.Injective g :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap (LinearMap.id (R:=K) (M:=B))
      hf Function.injective_id
  have hg : g.toRingHom.Finite :=
    RingHom.Finite.tensorProductMap (f:=f) hfin (g:=AlgHom.id K B) (RingHom.Finite.id _)
  let : Algebra (P ⊗[K] B) (A ⊗[K] B) := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (P ⊗[K] B) (A ⊗[K] B) := ⟨hg.to_isIntegral⟩
  let e : B ⊗[K] P ≃ₐ[B] MvPolynomial (Fin d) B := MvPolynomial.scalarRTensorAlgEquiv
  rw [integral_dim (A := P ⊗[K] B) (B := A ⊗[K] B) hinj,
    ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm K P B).toRingEquiv,
    ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,Nat.card_fin,h1]

end Ruling

end
end Curves

namespace Curves
noncomputable section

open scoped TensorProduct
open Ruling
variable {K : Type} [Field K]

lemma chart (C : Over (Spec (.of K))) [IsIntegral C.left] [LocallyOfFiniteType C.hom] :
    ∃ (A : CommRingCat.{0}) (_ : IsDomain A) (_ : Algebra K A)
       (_ : Algebra.FiniteType K A) (i : Spec A ⟶ C.left),
      IsOpenImmersion i ∧ Spec.map (CommRingCat.ofHom (algebraMap K A)) = i ≫ C.hom ∧
      topologicalKrullDim C.left = ringKrullDim A := by
  obtain ⟨x⟩ : Nonempty C.left := inferInstance
  obtain ⟨A,i,hi,b,hb⟩ : ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ C.left),
      IsOpenImmersion i ∧ ∃ b, i b = x :=
    ⟨_,C.left.affineCover.f (C.left.affineCover.idx x),inferInstanceAs
      (IsOpenImmersion (C.left.affineCover.f (C.left.affineCover.idx x))),C.left.affineCover.covers x⟩
  have : Nonempty (Spec A) := ⟨b⟩
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion i)
  let g := Spec.preimage (i ≫ C.hom)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  exact ⟨A,inferInstance,inferInstance,inferInstance,i,hi,Spec.map_preimage _,chart_dim C.hom i⟩

set_option maxHeartbeats 900000 in
lemma prod_chart (C Y : Over (Spec (.of K))) [IsIntegral (C ⊗ Y).left]
    {F : Type} [Field F] (p : (C ⊗ Y).left ⟶ Spec (.of F)) [LocallyOfFiniteType p]
    {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra K A] [Algebra K B]
    (i : Spec (.of A) ⟶ C.left) (j : Spec (.of B) ⟶ Y.left)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : Spec.map (CommRingCat.ofHom (algebraMap K A)) = i ≫ C.hom)
    (hj : Spec.map (CommRingCat.ofHom (algebraMap K B)) = j ≫ Y.hom) :
    topologicalKrullDim (C ⊗ Y).left = ringKrullDim (A ⊗[K] B) := by
  let U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  let V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K B)))
  let a : U ⟶ C := Over.homMk i hi.symm
  let b : V ⟶ Y := Over.homMk j hj.symm
  let e : (U ⊗ V).left ≅ Spec (.of (A ⊗[K] B)) := pullbackSpecIso K A B
  let l := e.inv ≫ (a ▷ V).left ≫ (C ◁ b).left
  have : IsOpenImmersion (a ▷ V).left :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (pb_right a V)
      (show IsOpenImmersion a.left from ‹IsOpenImmersion i›)
  have : IsOpenImmersion (C ◁ b).left :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (pb_left C b)
      (show IsOpenImmersion b.left from ‹IsOpenImmersion j›)
  have : IsOpenImmersion l := by unfold l; infer_instance
  obtain ⟨x⟩ : Nonempty (Spec (.of A)) := inferInstance
  obtain ⟨y⟩ : Nonempty (Spec (.of B)) := inferInstance
  obtain ⟨q,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f:=U.hom) (g:=V.hom) x y (Subsingleton.elim _ _)
  have : Nonempty (Spec (.of (A ⊗[K] B))) := ⟨e.hom q⟩
  have : IsDomain (A ⊗[K] B) :=
    (affine_isIntegral_iff (.of (A ⊗[K] B))).mp (isIntegral_of_isOpenImmersion l)
  exact chart_dim p l

end
end Curves

namespace Curves
noncomputable section

open Ruling
variable {K : Type} [Field K]

lemma product_integral (C Y : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] : IsIntegral (C ⊗ Y).left := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  exact inferInstanceAs (IsIntegral (pullback C.hom Y.hom))

lemma product_dim (C Y : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] (hd : topologicalKrullDim C.left = 1) :
    topologicalKrullDim (C ⊗ Y).left = topologicalKrullDim Y.left + 1 := by
  have := product_integral C Y
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : LocallyOfFiniteType (C ⊗ Y).hom := by dsimp; infer_instance
  obtain ⟨A,ha,ka,ta,i,oi,ei,di⟩ := chart C
  obtain ⟨B,hb,kb,tb,j,oj,ej,dj⟩ := chart Y
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  rw [prod_chart C Y (C ⊗ Y).hom i j ei ej,tensor_dim K A B (di.symm.trans hd),dj]

lemma extension_dim (C : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    (hd : topologicalKrullDim C.left = 1) {F : Type} [Field F]
    (q : Spec (.of F) ⟶ Spec (.of K)) :
    topologicalKrullDim (C ⊗ Over.mk q).left = 1 := by
  let Y := Over.mk q
  have : IsIntegral (C ⊗ Y).left := inferInstanceAs (IsIntegral (pullback C.hom q))
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : LocallyOfFiniteType (snd C Y).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd C.hom q))
  obtain ⟨A,ha,ka,ta,i,oi,ei,di⟩ := chart C
  let g := Spec.preimage q
  let : Algebra K F := g.hom.toAlgebra
  have ej : Spec.map (CommRingCat.ofHom (algebraMap K F)) = 𝟙 (Spec (.of F)) ≫ Y.hom := by
    rw [Category.id_comp]
    exact Spec.map_preimage q
  change topologicalKrullDim (C ⊗ Y).left = 1
  rw [prod_chart C Y (F:=F) (snd C Y).left i (𝟙 (Spec (.of F))) ei ej,
    tensor_dim K A F (di.symm.trans hd),ringKrullDim_eq_zero_of_field,zero_add]

lemma fiber_dim (C X : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    (hd : topologicalKrullDim C.left = 1) (x : X.left) :
    topologicalKrullDim ((snd C X).left.fiber x) = 1 := by
  let g := (snd C X).left
  let j := X.left.fromSpecResidueField x
  have pb : IsPullback (g.fiberToSpecResidueField x) (g.fiberι x) j g :=
    (IsPullback.of_hasPullback g j).flip
  have p : IsPullback g (fst C X).left X.hom C.hom :=
    (IsPullback.of_hasPullback C.hom X.hom).flip
  let e : g.fiber x ≅ (C ⊗ Over.mk (j ≫ X.hom)).left := (pb.paste_vert p).flip.isoPullback
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
    (extension_dim C hd (j ≫ X.hom))

end
end Curves

namespace Curves
noncomputable section

variable {K : Type} [Field K]
variable {B X : Over (Spec (.of K))} [IsProper X.hom] [GrpObj X]

lemma grow (f : B ⟶ X) [IsFinite f.left] (hn : Set.range f.left ≠ Set.univ) :
    ∃ s : Set X.left, s.Finite ∧ s ⊆ closedPoints X.left ∧
      ∀ (C : Over (Spec (.of K))) [IsProper C.hom] [Smooth C.hom] [GeometricallyIntegral C.hom],
        topologicalKrullDim C.left = 1 → ∀ (i : C ⟶ X), s ⊆ Set.range i.left →
          ∃ g : C ⊗ B ⟶ X, IsFinite g.left := by
  obtain ⟨s,hs,hc,H⟩ := escape (X:=X) f.left.isClosedMap.isClosed_range hn
  refine ⟨s,hs,hc,?_⟩
  intro C hC hsm hgi hd i hi
  obtain ⟨e,_,he⟩ := shear i
  let a := (C ◁ f) ≫ e.hom
  let b := e.inv ≫ snd C X
  have hf : a ≫ b = snd C B ≫ f := by simp [a,b]
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have := finite_left C f
  have : IsFinite a.left := by
    change IsFinite ((C ◁ f).left ≫ e.hom.left)
    infer_instance
  have : IsProper (snd C X).left := inferInstanceAs (IsProper (pullback.snd C.hom X.hom))
  have : GeometricallyIntegral (snd C X).left :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom X.hom))
  refine ⟨a ≫ snd C X,finite_step a.left (snd C X).left (fiber_dim C X hd) ?_⟩
  intro x
  obtain ⟨p,hp,hq⟩ := H C i hi x
  refine ⟨p,hp,?_⟩
  rintro ⟨q,rfl⟩
  apply hq
  rw [← he]
  change (a ≫ b).left q ∈ Set.range f.left
  rw [hf]
  exact ⟨(snd C B).left q,rfl⟩

end
end Curves

namespace Curves
noncomputable section

variable {K : Type} [Field K]

lemma proper_proj (N : ℕ) : IsProper (projectiveSpaceMap K N) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := K)
  let : Algebra K (projectiveGrading K N 0) := (constantPolynomial K N).toAlgebra
  have :=
    IsScalarTower.of_algebraMap_eq (R:=K) (S:=projectiveGrading K N 0)
      (A:=MvPolynomial (Fin (N+1)) K) (fun _ => rfl)
  have hfin : Algebra.FiniteType (projectiveGrading K N 0) (MvPolynomial (Fin (N+1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have hs : Function.Surjective (constantPolynomial K N) := by
    intro f
    have hc : f.val ∈ (1 : Submodule K (MvPolynomial (Fin (N+1)) K)) := by
      rw [← MvPolynomial.homogeneousSubmodule_zero]
      exact f.property
    obtain ⟨x,hx⟩ := Submodule.mem_one.mp hc
    exact ⟨x,Subtype.ext hx⟩
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (constantPolynomial K N))) :=
    IsClosedImmersion.spec_of_surjective _ hs
  unfold projectiveSpaceMap projectiveSpace
  infer_instance

lemma proper {C : Over (Spec (.of K))} (hc : ProjectiveOver C) : IsProper C.hom := by
  obtain ⟨N,j,hj,e⟩ := hc
  have := proper_proj (K:=K) N
  rw [← e]
  infer_instance

lemma smooth (X : Over (Spec (.of K))) [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GrpObj X] : Smooth X.hom := by
  have : GrpObj (Over.mk X.hom) := ‹GrpObj X›
  exact smooth_of_grpObj X.hom

end
end Curves

open Curves

theorem main : H1 → H2 → type_of% @OMA.S_mo_384850.main := by
  intro h1 h2 k _ _ n X _ _ _ hx
  have hxI : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have hxS : Smooth X.hom := smooth X
  have build (m : ℕ) (hm : m ≤ n) :
      ∃ C : Fin m → Over (Spec (.of k)), (∀ i, IsSmoothProjectiveCurve (C i)) ∧
        IsIntegral (prodOver C).left ∧ LocallyOfFiniteType (prodOver C).hom ∧
        topologicalKrullDim (prodOver C).left = m ∧
        ∃ f : prodOver C ⟶ X, IsFinite f.left := by
    induction m with
    | zero =>
      refine ⟨Fin.elim0,fun i => i.elim0,?_,?_,?_,η[X],?_⟩
      · exact inferInstanceAs (IsIntegral (Spec (.of k)))
      · exact inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
      · change topologicalKrullDim (PrimeSpectrum k) = ↑(0 : ℕ)
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,ringKrullDim_eq_zero_of_field,
          Nat.cast_zero]
      · exact inferInstanceAs (IsFinite η[X].left)
    | succ m ih =>
      obtain ⟨C,hC,hI,hT,hd,f,hf⟩ := ih (by omega)
      have hn : Set.range f.left ≠ Set.univ := by
        intro e
        have h := dim_cmp f.left.continuous f.left.isClosedMap f.left.isDiscrete_preimage_singleton
          (Set.range_eq_univ.mp e)
        rw [hx,hd] at h
        have : n ≤ m := by exact_mod_cast h
        omega
      obtain ⟨s,hs,ht,H⟩ := grow f hn
      obtain ⟨D,hD,i,hi⟩ := h2 k X (h1 k X) n (by omega) hx s hs ht
      obtain ⟨hsm,hproj,hgi,hdd⟩ := hD
      have := proper hproj
      obtain ⟨g,hg⟩ := H D hdd i hi
      let E : Fin (m+1) → Over (Spec (.of k)) := Fin.cons D C
      have hE (i : Fin (m+1)) : IsSmoothProjectiveCurve (E i) := by
        cases i using Fin.cases with
        | zero => exact ⟨hsm,hproj,hgi,hdd⟩
        | succ j => exact hC j
      have eq : prodOver E = D ⊗ prodOver C := by simp [E,prodOver]
      refine ⟨E,hE,?_⟩
      rw [eq]
      refine ⟨product_integral D _,?_,?_,g,hg⟩
      · dsimp; infer_instance
      · rw [product_dim D _ hdd,hd,Nat.cast_succ]
  obtain ⟨C,hC,_,_,hd,f,hf⟩ := build n le_rfl
  refine ⟨C,hC,f,hf,⟨Set.range_eq_univ.mp ?_⟩⟩
  by_contra hn
  have h := dim_drop f.left.continuous f.left.isClosedMap.isClosed_range
    f.left.isDiscrete_preimage_singleton hn n hx
  exact h.ne hd

end OMA.R_mo_384850_R1
