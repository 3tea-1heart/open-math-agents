import OMAReductions.R_mo_370312_R2_H2_R1
import Mathlib

/-!
# Affine parametrizations imply uniruledness

The parameter ring B is a finite type domain. A dominant affine
presentation Spec C of the target admits a parametrization by
a field of fractions of B[T]. Clear denominators on generators,
then embed this principal open set densely in Spec B times the
projective line with the precise grading used in MO 370312.
-/

namespace Ruling
open AlgebraicGeometry CategoryTheory OMA.S_mo_370312
variable (K : Type) [Field K]

-- Adapted from @bigdegenenergy's chart over a finite field to arbitrary fields.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
abbrev grading : ℕ → Submodule K (MvPolynomial (Fin 2) K) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) K
noncomputable instance : GradedRing (grading K) := MvPolynomial.gradedAlgebra

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma hX0 : MvPolynomial.X (R := K) (0 : Fin 2) ∈ (grading K) 1 :=
  MvPolynomial.isHomogeneous_X K 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma hX1 : MvPolynomial.X (R := K) (1 : Fin 2) ∈ (grading K) 1 :=
  MvPolynomial.isHomogeneous_X K 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
noncomputable def evHom : MvPolynomial (Fin 2) K →+* (Polynomial K) :=
  MvPolynomial.eval₂Hom (algebraMap K (Polynomial K)) ![1, Polynomial.X]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma evHom_X0 : (evHom K) (MvPolynomial.X 0) = 1 := by
  simp [evHom]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma evHom_X1 : (evHom K) (MvPolynomial.X 1) = Polynomial.X := by
  simp [evHom]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
noncomputable def awayValHom :
    HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0) →+*
      Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))) :=
  { toFun := HomogeneousLocalization.val
    map_one' := HomogeneousLocalization.val_one
    map_mul' := HomogeneousLocalization.val_mul
    map_zero' := HomogeneousLocalization.val_zero
    map_add' := HomogeneousLocalization.val_add }

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
noncomputable def phiHom :
    HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0) →+* (Polynomial K) :=
  (IsLocalization.Away.lift (MvPolynomial.X (R := K) (0 : Fin 2))
    (by rw [evHom_X0]; exact isUnit_one)).comp (awayValHom K)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma phiHom_mk (n : ℕ) (a : MvPolynomial (Fin 2) K) (ha : a ∈ (grading K) (n • 1)) :
    (phiHom K) (HomogeneousLocalization.Away.mk (grading K) (hX0 K) n a ha) = (evHom K) a := by
  have hval : (awayValHom K) (HomogeneousLocalization.Away.mk (grading K) (hX0 K) n a ha) =
      Localization.mk a ⟨(MvPolynomial.X 0) ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers _) n⟩ :=
    HomogeneousLocalization.Away.val_mk (grading K) n (hX0 K) a ha
  unfold phiHom
  rw [RingHom.comp_apply, hval, Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec
    (S := Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
    (M := Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2)))
    (g := (evHom K)) _ _ _ _).mpr (by simp [evHom_X0])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
noncomputable def tElem : HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0) :=
  HomogeneousLocalization.Away.mk (grading K) (hX0 K) 1 (MvPolynomial.X 1) (by simpa using (hX1 K))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma phiHom_tElem : (phiHom K) (tElem K) = Polynomial.X := by
  rw [tElem, phiHom_mk, evHom_X1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
noncomputable def cMap : K →+* HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0) :=
  (algebraMap ((grading K) 0) (HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0))).comp
    (MvPolynomial.C.codRestrict (SetLike.GradeZero.subring (grading K))
      (MvPolynomial.isHomogeneous_C (Fin 2)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma phiHom_cMap (c : K) : (phiHom K) ((cMap K) c) = Polynomial.C c := by
  have h1 : (cMap K) c =
      HomogeneousLocalization.Away.mk (grading K) (hX0 K) 0 (MvPolynomial.C c)
        (by simp) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    simp [cMap]
    rfl
  rw [h1, phiHom_mk]
  simp [evHom, Polynomial.algebraMap_eq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
noncomputable def psiHom :
    Polynomial K →+* HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0) :=
  Polynomial.eval₂RingHom (cMap K) (tElem K)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma phiHom_comp_psiHom :
    (phiHom K).comp (psiHom K) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [psiHom, phiHom_cMap]
  · simp [psiHom, phiHom_tElem]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4addeb240d04c14ba087a3ae2a019ce762e00e04/proofs/mo-297895.lean#L115 (via LTS Wiki)
lemma psiHom_surjective : Function.Surjective (psiHom K) := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading K) (hX0 K) z
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] a, ?_⟩
  have h_eq : ∀ (m : ℕ) (p : MvPolynomial (Fin 2) K) (hp : p ∈ (grading K) (m • 1)),
      (psiHom K) (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] p) =
        HomogeneousLocalization.Away.mk (grading K) (hX0 K) m p hp := by
    intro m p hp
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.Away.val_mk]
    let valHom : HomogeneousLocalization.Away (grading K) (MvPolynomial.X 0) →+*
        Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))) :=
      { toFun := HomogeneousLocalization.val
        map_one' := HomogeneousLocalization.val_one
        map_mul' := HomogeneousLocalization.val_mul
        map_zero' := HomogeneousLocalization.val_zero
        map_add' := HomogeneousLocalization.val_add }
    have hmul : algebraMap (MvPolynomial (Fin 2) K)
        (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2)))) ((MvPolynomial.X 0) ^ m) *
        valHom ((psiHom K) (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] p)) =
        algebraMap (MvPolynomial (Fin 2) K)
          (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2)))) p := by
      conv_lhs => rw [p.as_sum]
      conv_rhs => rw [p.as_sum]
      simp only [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_deg : d 0 + d 1 = m := by
        have hhom := hp (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hhom
      have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
          MvPolynomial.C (MvPolynomial.coeff d p) *
            (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, mul_assoc]
      rw [hmon]
      simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        psiHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hc : valHom ((cMap K) (MvPolynomial.coeff d p)) =
          algebraMap (MvPolynomial (Fin 2) K)
            (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
            (MvPolynomial.C (MvPolynomial.coeff d p)) := by
        change ((cMap K) (MvPolynomial.coeff d p)).val = _
        simp [cMap]
        rfl
      have ht : valHom (tElem K) =
          IsLocalization.mk'
            (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
            (MvPolynomial.X (R := K) (1 : Fin 2))
            ⟨MvPolynomial.X (R := K) (0 : Fin 2), Submonoid.mem_powers _⟩ := by
        change ((tElem K)).val = _
        rw [tElem, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
        simp
      have hspec := IsLocalization.mk'_spec'
        (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
        (MvPolynomial.X (R := K) (1 : Fin 2))
        ⟨MvPolynomial.X (R := K) (0 : Fin 2), Submonoid.mem_powers _⟩
      rw [hc, ht, ← hd_deg, pow_add]
      set a0 := algebraMap (MvPolynomial (Fin 2) K)
        (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
        (MvPolynomial.X 0)
      set a1 := algebraMap (MvPolynomial (Fin 2) K)
        (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
        (MvPolynomial.X 1)
      set ac := algebraMap (MvPolynomial (Fin 2) K)
        (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
        (MvPolynomial.C (MvPolynomial.coeff d p))
      set m1 := IsLocalization.mk'
        (Localization (Submonoid.powers (MvPolynomial.X (R := K) (0 : Fin 2))))
        (MvPolynomial.X (R := K) (1 : Fin 2))
        ⟨MvPolynomial.X (R := K) (0 : Fin 2), Submonoid.mem_powers _⟩
      have hspec' : a0 * m1 = a1 := hspec
      calc (a0 ^ d 0 * a0 ^ d 1) * (ac * m1 ^ d 1)
          = ac * a0 ^ d 0 * (a0 * m1) ^ d 1 := by rw [mul_pow]; ring
        _ = ac * a0 ^ d 0 * a1 ^ d 1 := by rw [hspec']
    rw [Localization.mk_eq_mk']
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_comm]
    exact hmul.symm
  exact h_eq n a ha


lemma chart_iso : IsIso (CommRingCat.ofHom (phiHom K)) := by
  have h : Function.LeftInverse (phiHom K) (psiHom K) :=
    fun t => RingHom.congr_fun (phiHom_comp_psiHom K) t
  have he : Function.Bijective (phiHom K) := by
    refine ⟨?_,h.surjective⟩
    intro x y hxy
    obtain ⟨a,rfl⟩ := psiHom_surjective K x
    obtain ⟨b,rfl⟩ := psiHom_surjective K y
    exact congrArg _ ((h a).symm.trans (hxy.trans (h b)))
  exact (RingEquiv.ofBijective _ he).toCommRingCatIso.isIso_hom

noncomputable def lineOpen : Spec (.of (Polynomial K)) ⟶ projectiveSpace (.of K) 1 :=
  Spec.map (CommRingCat.ofHom (phiHom K)) ≫ Proj.awayι (grading K) _ (hX0 K) (by decide)

set_option maxHeartbeats 1000000 in
lemma line_base : lineOpen K ≫ projectiveSpaceToSpec (.of K) 1 =
    Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  change (Spec.map (CommRingCat.ofHom (phiHom K)) ≫ Proj.awayι (grading K) _ (hX0 K) (by decide)) ≫
    Proj.toSpecZero (grading K) ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.C.codRestrict (SetLike.GradeZero.subring (grading K))
        (MvPolynomial.isHomogeneous_C (Fin 2)))) = _
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,
    ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((phiHom K).comp (cMap K))) = _
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact phiHom_cMap K c
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
variable {K B : Type} [CommRing K] [CommRing B]

lemma poly_square (i : K →+* B) :
    IsPullback (Spec.map (CommRingCat.ofHom (C (R := B))))
      (Spec.map (CommRingCat.ofHom (mapRingHom i)))
      (Spec.map (CommRingCat.ofHom i)) (Spec.map (CommRingCat.ofHom C)) := by
  apply isPullback_SpecMap_of_isPushout
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (Polynomial.map_C i).symm
  · intro R f g h k
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · exact fun x => ConcreteCategory.congr_hom h x
    · have he := ConcreteCategory.congr_hom k (X : Polynomial K)
      change f.hom (mapRingHom i X) = g.hom (mapRingHom i X) at he
      simpa using he
  intro R f g h
  let j := eval₂RingHom f.hom (g.hom X)
  refine ⟨CommRingCat.ofHom j,?_,?_⟩
  · ext x
    exact eval₂_C _ _
  · apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change j (mapRingHom i (C x)) = g.hom _
      simpa [j] using (show f.hom (i x) = g.hom (C x) from ConcreteCategory.congr_hom h x)
    · change j (mapRingHom i X) = g.hom X
      simp [j]
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_370312
variable (K : Type) [Field K]

lemma line_imm : IsOpenImmersion (lineOpen K) := by
  have := chart_iso K
  exact inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (phiHom K)) ≫
    Proj.awayι (grading K) _ (hX0 K) (by decide)))

lemma line_dom : IsDominant (lineOpen K) := by
  have := chart_iso K
  let u := Proj.awayι (grading K) _ (hX0 K) (by decide)
  suffices h : IsDominant u from inferInstanceAs (IsDominant
    (Spec.map (CommRingCat.ofHom (phiHom K)) ≫ u))
  let η : ProjectiveSpectrum (grading K) :=
    ⟨⊥,Ideal.isPrime_bot,fun h =>
      MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)
        (h (HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (hX0 K)))⟩
  have hη : η ∈ Set.range u := by
    rw [← Scheme.Hom.coe_opensRange,Proj.opensRange_awayι]
    exact (ProjectiveSpectrum.mem_basicOpen _ _ _).mpr (MvPolynomial.X_ne_zero _)
  constructor
  intro x
  apply closure_mono (Set.singleton_subset_iff.mpr hη)
  exact (ProjectiveSpectrum.le_iff_mem_closure (grading K) η x).mp
    ((ProjectiveSpectrum.as_ideal_le_as_ideal _ η x).mp bot_le)

lemma dom_pull {W P U A : Scheme.{0}} (w : W ⟶ A) (p : P ⟶ A) (u : U ⟶ P)
    [UniversallyOpen w] [IsDominant u] :
    IsDominant (pullback.fst (pullback.snd w p) u) := by
  constructor
  change Dense (Set.range _)
  rw [Scheme.Pullback.range_fst]
  exact Dense.preimage u.denseRange (pullback.snd w p).isOpenMap
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_370312

lemma open_product {W U V P S : Scheme.{0}}
    (w : W ⟶ S) (p : P ⟶ S) (u : U ⟶ P)
    [UniversallyOpen w] [IsOpenImmersion u] [IsDominant u]
    (v : V ⟶ W) (j : V ⟶ U) (sq : IsPullback v j w (u ≫ p)) :
    ∃ i : V ⟶ pullback w p, IsOpenImmersion i ∧ IsDominant i ∧ i ≫ pullback.fst w p = v := by
  let r := pullback.snd w p
  have h := (IsPullback.of_hasPullback r u).paste_horiz (IsPullback.of_hasPullback w p)
  let e := sq.isoPullback ≪≫ h.isoPullback.symm
  have := dom_pull w p u
  refine ⟨e.hom ≫ pullback.fst r u,inferInstance,inferInstance,?_⟩
  rw [Category.assoc,← h.isoPullback_hom_fst]
  simp [e,sq.isoPullback_hom_fst]

lemma affine_product (K B : Type) [Field K] [CommRing B] [Algebra K B] [Algebra.FiniteType K B] :
    let w := Spec.map (CommRingCat.ofHom (algebraMap K B))
    let p := projectiveSpaceToSpec (.of K) 1
    ∃ i : Spec (.of (Polynomial B)) ⟶ pullback w p, IsOpenImmersion i ∧ IsDominant i ∧
      i ≫ pullback.fst w p = Spec.map (CommRingCat.ofHom Polynomial.C) := by
  intro w p
  have h : LocallyOfFiniteType w := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have := line_imm K
  have := line_dom K
  apply open_product w p (lineOpen K) _ (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
  dsimp only [p]
  rw [line_base]
  exact poly_square (algebraMap K B)
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_370312

lemma partial_of_chart {X Y S D : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S)
    (i : D ⟶ X) [IsOpenImmersion i] [IsDominant i] (f : D ⟶ Y) [IsDominant f]
    (h : f ≫ q = i ≫ p) :
    ∃ φ : X ⤏ Y, φ.IsDominant ∧ φ.compHom q = p.toRationalMap := by
  let : X.Over S := ⟨p⟩
  let : Y.Over S := ⟨q⟩
  let a : X.PartialMap Y := ⟨i.opensRange,i.denseRange,i.isoOpensRange.inv ≫ f⟩
  have : IsDominant a.hom := inferInstanceAs (IsDominant (i.isoOpensRange.inv ≫ f))
  have ha : a.IsOver S := by
    apply Scheme.PartialMap.isOver_iff.mpr
    change (i.isoOpensRange.inv ≫ f) ≫ q = i.opensRange.ι ≫ p
    rw [Category.assoc,h,i.isoOpensRange_inv_comp_assoc]
  exact ⟨a.toRationalMap,inferInstance,Scheme.RationalMap.isOver_iff (S := S) |>.mp
    (show a.toRationalMap.IsOver S from ⟨a,ha,rfl⟩)⟩

lemma dom_spec {R T : Type} [CommRing R] [CommRing T] (g : R →+* T)
    (hg : Function.Injective g) :
    IsDominant (Spec.map (CommRingCat.ofHom g)) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr
  intro x hx
  rw [show x = 0 from hg ((RingHom.mem_ker.mp hx).trans (map_zero g).symm)]
  exact Ideal.zero_mem _

lemma chart_cover {K : Type} [Field K] {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K))
    (B : Type) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (d : ℕ) (hb : topologicalKrullDim (PrimeSpectrum B) = (d : WithBot ℕ∞))
    (hz : topologicalKrullDim Z = ((d+1 : ℕ) : WithBot ℕ∞))
    (b : Polynomial B) (h : b ≠ 0)
    (f : Spec (.of (Localization.Away b)) ⟶ Z) [IsDominant f]
    (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away b)))) :
    IsUniruled p := by
  let w := Spec.map (CommRingCat.ofHom (algebraMap K B))
  have hw : LocallyOfFiniteType w :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  refine ⟨Spec (.of B),w,d,inferInstance,hw,inferInstance,hb,hz,?_⟩
  obtain ⟨i,hi,hd,he⟩ := affine_product K B
  let a := algebraMap (Polynomial B) (Localization.Away b)
  have ha : IsDominant (Spec.map (CommRingCat.ofHom a)) :=
    dom_spec a (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h))
  apply partial_of_chart _ p (Spec.map (CommRingCat.ofHom a) ≫ i) f
  rw [hf,Category.assoc,← Category.assoc i,he]
  dsimp only [w]
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
end Ruling

namespace Ruling
open scoped nonZeroDivisors
variable {K C R L : Type} [Field K] [CommRing C] [CommRing R] [IsDomain R] [Field L]
    [Algebra K C] [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L]
    [IsFractionRing R L]

lemma spread_map [Algebra.FiniteType K C] (f : C →ₐ[K] L) (hf : Function.Injective f) :
    ∃ t : R, t ≠ 0 ∧ ∃ g : C →ₐ[K] Localization.Away t, Function.Injective g := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := K) (A := C)
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples R⁰ s f
  have tn : (t : R) ≠ 0 := nonZeroDivisors.ne_zero t.property
  let A := Localization.Away (t : R)
  let e := IsScalarTower.toAlgHom K R L
  have ei : Function.Injective e := IsFractionRing.injective R L
  have et : e t ≠ 0 := (map_ne_zero_iff e ei).mpr tn
  let i : A →ₐ[K] L := IsLocalization.Away.liftAlgHom (t : R) (f := e) (isUnit_iff_ne_zero.mpr et)
  have hi (x : R) : i (algebraMap R A x) = e x := by simp [i]
  have ii : Function.Injective i := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (t : R)) i.toRingHom).mpr
    intro x y
    refine ⟨fun h => congrArg i h,?_⟩
    change i (algebraMap R A x) = i (algebraMap R A y) → _
    rw [hi,hi]
    exact fun h => congrArg _ (ei h)
  have le : ⊤ ≤ i.range.comap f := by
    rw [← hs,Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨a,ha⟩ := ht x hx
    let r := IsLocalization.Away.invSelf (t : R) (S := A)
    refine ⟨algebraMap R A a * r,?_⟩
    change i (algebraMap R A a * r) = f x
    have hr : i (algebraMap R A t) * i r = 1 := by
      rw [← map_mul,IsLocalization.Away.mul_invSelf,map_one]
    rw [map_mul,hi]
    change e a = (t : R) • f x at ha
    rw [ha,Algebra.smul_def, mul_right_comm]
    change e t * i r * f x = _
    rw [← hi,hr,one_mul]
  let j := f.codRestrict i.range fun x => le (show x ∈ (⊤ : Subalgebra K C) from trivial)
  refine ⟨t,tn,(AlgEquiv.ofInjective i ii).symm.toAlgHom.comp j,?_⟩
  apply (AlgEquiv.ofInjective i ii).symm.injective.comp
  exact fun _ _ h => hf (congrArg Subtype.val h)
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory OMA.S_mo_370312

lemma affine_ruling {K : Type} [Field K] {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K))
    (B C : Type) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (d : ℕ) (hb : topologicalKrullDim (PrimeSpectrum B) = (d : WithBot ℕ∞))
    (hz : topologicalKrullDim Z = ((d+1 : ℕ) : WithBot ℕ∞))
    (u : Spec (.of C) ⟶ Z) [IsDominant u]
    (hu : u ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K C)))
    (f : C →ₐ[K] FractionRing (Polynomial B)) (hf : Function.Injective f) :
    IsUniruled p := by
  obtain ⟨t,ht,g,hg⟩ := spread_map (R := Polynomial B) f hf
  have := dom_spec g.toRingHom hg
  apply chart_cover p B d hb hz t ht (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ u)
  rw [Category.assoc,hu,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact fun x => g.commutes x
end Ruling

theorem OMA.solution : OMA.R_mo_370312_R2_H2_R1.H2 := by
  intro K _ Z p B C _ _ _ _ _ _ _ d hb hz u _ hu f hf
  exact Ruling.affine_ruling p B C d hb hz u hu f hf
