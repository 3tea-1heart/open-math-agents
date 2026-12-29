import OMAStatements.S_mo_74097
import Mathlib

-- Problem: mo-74097
-- Upstream: https://mathoverflow.net/questions/74097
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open OMA.S_mo_74097
namespace OMA.Aux_mo_74097
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

lemma divInj (h : ∀ a : R, a ≠ 0 → ∀ x : P, ∃ y : P, a • y = x) :
    Module.Injective R P := by
  apply Module.Baer.injective
  intro I f
  let a := Submodule.IsPrincipal.generator I
  let z : I := ⟨a, Submodule.IsPrincipal.generator_mem I⟩
  have hh : ∃ y : P, a • y = f z := by
    by_cases ha : a = 0
    · exact ⟨0, by rw [show z = 0 from Subtype.ext ha, map_zero, smul_zero]⟩
    exact h a ha _
  obtain ⟨y, hy⟩ := hh
  refine ⟨LinearMap.id.smulRight y, fun x hx => ?_⟩
  obtain ⟨s, rfl⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
  change (s • a) • y = f (s • z)
  rw [map_smul, ← hy, smul_assoc]

lemma inc : Function.Injective (inclR R) := IsFractionRing.injective R _

lemma divQ (a : R) (ha : a ≠ 0) (x : FractionRing R) : ∃ y : FractionRing R, a • y = x :=
  ⟨_, (Algebra.smul_def _ _).trans (mul_inv_cancel_left₀ ((map_ne_zero_iff _ inc).mpr ha) x)⟩

lemma injD : Module.Injective R (QModR R) := divInj fun a ha x => by
  obtain ⟨t⟩ := x
  obtain ⟨y,hy⟩ := divQ a ha t
  exact ⟨Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩

lemma factor (inj : Module.Injective R P) (d : M →ₗ[R] N) (f : M →ₗ[R] P)
    (hf : ∀ x, d x = 0 → f x = 0) : ∃ g : N →ₗ[R] P, ∀ x, g (d x) = f x := by
  obtain ⟨g,hg⟩ := inj.out (d.ker.liftQ d le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (d.ker.liftQ f hf)
  exact ⟨g, fun x => hg (d.ker.mkQ x)⟩

lemma liftD [Module.Free R M] (g : M →ₗ[R] QModR R) :
    ∃ h : M →ₗ[R] FractionRing R, ∀ x, projQ R (h x) = g x :=
  (Module.projective_lifting_property (projQ R) g (rSubQ R).mkQ_surjective).imp
    fun _ => LinearMap.congr_fun

lemma integral (f : M →ₗ[R] FractionRing R) (hf : ∀ x, projQ R (f x) = 0) :
    ∃ g : M →ₗ[R] R, ∀ x, inclR R (g x) = f x :=
  ⟨(LinearEquiv.ofInjective _ inc).symm.toLinearMap ∘ₗ f.codRestrict _ fun x =>
    (Submodule.Quotient.mk_eq_zero _).mp (hf x), fun _ => by simp⟩

lemma extend (inj : Module.Injective R P) (S : Submodule R M) (f : S →ₗ[R] P) :
    ∃ g : M →ₗ[R] P, ∀ z : S, g z.val = f z :=
  inj.out S.subtype Subtype.val_injective f

variable {A : CochainComplexR R} {n : ℤ}
abbrev iq (A : CochainComplexR R) (n : ℤ) := (homICoboundaryMap A n).range.mkQ

lemma second (c : HomICocycle A n) (x : A.X (n+1)) :
    projQ R (c.val.1 x) + c.val.2 (A.d (n+1) x) = 0 :=
  LinearMap.congr_fun (congrArg Prod.snd c.isCocycle) x

lemma ev (c : HomICocycle A n) (z : cocycles A (n+1)) :
    inclR R (evalMap A n (iq A n c) ((coboundaries A n).mkQ z)) = c.val.1 z.val := by
  have h := second c z.val
  rw [show A.d (n+1) z.val = 0 from z.2, map_zero, add_zero] at h
  exact Classical.choose_spec ((Submodule.Quotient.mk_eq_zero _).mp h)

lemma bz (m : ℤ) (x : A.X m) : (coboundaries A m).mkQ (coboundaryIntoZ A m x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

lemma bij (fr : ∀ i, Module.Free R (A.X i)) : Function.Bijective (coaugCohom A n) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · rintro ⟨c⟩ hq
    obtain ⟨⟨h,k⟩,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    have hv := congrArg HomICocycle.val he
    obtain ⟨l,hl⟩ := liftD k
    obtain ⟨g,hg⟩ := integral (h + l.comp (A.d (n+1+1))) fun w => by
      simp [hl]
      exact LinearMap.congr_fun (congrArg Prod.snd hv) w
    refine (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨g, (HomRCocycle.mk.injEq _ _ _ _).mpr (LinearMap.ext fun x => inc ?_)⟩
    change inclR R (-g (A.d (n+1) x)) = _
    simp [hg, A.d_comp_d]
    exact LinearMap.congr_fun (congrArg Prod.fst hv) x
  · rintro ⟨c⟩
    obtain ⟨h,hh⟩ := liftD c.val.2
    obtain ⟨g,hg⟩ := integral (c.val.1 + h.comp (A.d (n+1))) fun x => by
      simp [hh]
      exact second c x
    have hc : homRDiff A n g = 0 := LinearMap.ext fun x => inc <| by
      change inclR R (-g (A.d n x)) = inclR R 0
      simp [hg, A.d_comp_d]
      exact neg_eq_zero.mp (LinearMap.congr_fun (congrArg Prod.fst c.isCocycle) x)
    refine ⟨Submodule.Quotient.mk ⟨g,hc⟩, ((Submodule.Quotient.eq _).mpr ⟨(h,0),
      (HomICocycle.mk.injEq _ _ _ _).mpr (Prod.ext (LinearMap.ext fun x => ?_)
        (LinearMap.ext fun w => ?_))⟩ : Submodule.Quotient.mk c =
          coaugCohom A n (Submodule.Quotient.mk ⟨g,hc⟩)).symm⟩
    · change -h (A.d (n+1) x) = c.val.1 x - inclR R (g x)
      simp [hg]
    · change projQ R (h w) + 0 = c.val.2 w - 0
      simp [hh]

lemma onto : Function.Surjective (evalMap A n) := by
  intro u
  obtain ⟨f,hf⟩ := extend (divInj divQ) (cocycles A (n+1))
    ((inclR R).comp (u.comp (coboundaries A n).mkQ))
  obtain ⟨g,hg⟩ := factor injD (A.d (n+1)) ((projQ R).comp f) fun x hx =>
    (congrArg _ (hf ⟨x,hx⟩)).trans ((Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩)
  have hc : homIDiff A n (f,-g) = 0 := by
    refine Prod.ext (LinearMap.ext fun x => neg_eq_zero.mpr
      ((hf (coboundaryIntoZ A n x)).trans ?_)) (LinearMap.ext fun x => ?_)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, bz, map_zero, map_zero]
    · change projQ R (f x) + -g (A.d (n+1) x) = 0
      rw [hg, LinearMap.comp_apply, add_neg_cancel]
  refine ⟨iq A n ⟨(f,-g),hc⟩, LinearMap.ext fun q => ?_⟩
  obtain ⟨z⟩ := q
  exact inc ((ev _ z).trans (hf z))

def pureS (A : CochainComplexR R) (n : ℤ) : Submodule R (HomICocycle A n) :=
  LinearMap.ker (⟨⟨fun c => c.val.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    HomICocycle A n →ₗ[R] A.X (n+1) →ₗ[R] FractionRing R)

abbrev K (A : CochainComplexR R) (n : ℤ) := (evalMap A n).ker
abbrev T (A : CochainComplexR R) (n : ℤ) := TorsionCohom A (n+1)
abbrev B (A : CochainComplexR R) (n : ℤ) := coboundaries A (n+1)

def toK (A : CochainComplexR R) (n : ℤ) : pureS A n →ₗ[R] K A n :=
  ((iq A n).comp (pureS A n).subtype).codRestrict _ fun c => LinearMap.ext fun q => by
    obtain ⟨z⟩ := q
    exact inc ((ev _ z).trans ((LinearMap.congr_fun c.2 _).trans (map_zero _).symm))

def descend (c : pureS A n) : Cohom A (n+1) →ₗ[R] QModR R :=
  (B A n).liftQ (c.val.val.2.comp (cocycles A (n+1+1)).subtype) (by
    rintro z ⟨x,rfl⟩
    have h := second c.val x
    rwa [show c.val.val.1 = 0 from c.2, LinearMap.zero_apply, map_zero, zero_add] at h)

def restrictT (A : CochainComplexR R) (n : ℤ) :
    pureS A n →ₗ[R] (T A n →ₗ[R] QModR R) where
  toFun c := (descend c).comp (T A n).subtype
  map_add' a b := by
    ext ⟨⟨w⟩,_⟩
    rfl
  map_smul' r a := by
    ext ⟨⟨w⟩,_⟩
    rfl

lemma normalize (c : HomICocycle A n) (hc : iq A n c ∈ K A n) :
    ∃ (b : pureS A n) (h : A.X (n+1+1) →ₗ[R] FractionRing R),
      toK A n b = ⟨iq A n c,hc⟩ ∧ (∀ x, h (A.d (n+1) x) = c.val.1 x) ∧
      ∀ w, b.val.val.2 w = c.val.2 w + projQ R (h w) := by
  obtain ⟨h,hh⟩ := factor (divInj divQ) (A.d (n+1)) c.val.1 fun x hx =>
    (ev c ⟨x,hx⟩).symm.trans (by rw [show evalMap A n (iq A n c) = 0 from hc]; exact map_zero _)
  refine ⟨⟨c + homICoboundaryMap A n (h,0), LinearMap.ext fun x => ?_⟩, h,
    Subtype.ext ((Submodule.Quotient.eq _).mpr ⟨(h,0), (add_sub_cancel_left _ _).symm⟩), hh,
    fun w => congrArg (c.val.2 w + ·) (add_zero (projQ R (h w)))⟩
  change c.val.1 x + -h (A.d (n+1) x) = 0
  rw [hh, add_neg_cancel]

lemma surK : Function.Surjective (toK A n) := by
  rintro ⟨⟨c⟩,hq⟩
  obtain ⟨b,_,hb,_⟩ := normalize c hq
  exact ⟨b,hb⟩

lemma surT : Function.Surjective (restrictT A n) := by
  intro u
  obtain ⟨v,hv⟩ := extend injD (T A n) u
  obtain ⟨g,hg⟩ := extend injD (cocycles A (n+1+1)) (v.comp (B A n).mkQ)
  have hc : homIDiff A n (0,g) = 0 :=
    Prod.ext (LinearMap.ext fun x => neg_zero) (LinearMap.ext fun x => by
      change projQ R 0 + g (A.d (n+1) x) = 0
      rw [map_zero, zero_add]
      refine (hg (coboundaryIntoZ A (n+1) x)).trans ?_
      rw [LinearMap.comp_apply, bz, map_zero])
  refine ⟨⟨⟨(0,g),hc⟩,rfl⟩,LinearMap.ext ?_⟩
  rintro ⟨⟨w⟩,hq⟩
  exact (hg w).trans (hv ⟨_,hq⟩)

lemma forward : (toK A n).ker ≤ (restrictT A n).ker := by
  intro b hb
  obtain ⟨⟨h,k⟩,he⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg Subtype.val hb : iq A n b.val = 0)
  refine LinearMap.ext ?_
  rintro ⟨⟨w⟩,a,ha⟩
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
  have e : h ((a : R) • w.val) = 0 := (congrArg (fun z => h z.val) hx).symm.trans
    (neg_eq_zero.mp (LinearMap.congr_fun
      (show (homICoboundaryMap A n (h,k)).val.1 = 0 from he ▸ b.2) x))
  rw [map_smul] at e
  change b.val.val.2 w.val = 0
  rw [← show _ = b.val from he]
  change projQ R (h w.val) + k (A.d (n+1+1) w.val) = 0
  rw [(smul_eq_zero.mp e).resolve_left (nonZeroDivisors.ne_zero a.2),
    show A.d (n+1+1) w.val = 0 from w.2, map_zero, map_zero, add_zero]

lemma backward [Module.Finite R (Cohom A (n+1))] :
    (restrictT A n).ker ≤ (toK A n).ker := by
  intro b hb
  let S := Submodule.torsion R (Cohom A (n+1))
  have hs : S ≤ (descend b).ker := fun x hx =>
    LinearMap.congr_fun (show restrictT A n b = 0 from hb) ⟨x,hx⟩
  have : Module.Free R (Cohom A (n+1) ⧸ S) := Module.free_of_finite_type_torsion_free'
  obtain ⟨l,hl⟩ := liftD (S.liftQ (descend b) hs)
  obtain ⟨h,hh⟩ := extend (divInj divQ) (cocycles A (n+1+1)) (l.comp (S.mkQ.comp (B A n).mkQ))
  obtain ⟨k,hk⟩ := factor injD (A.d (n+1+1)) (b.val.val.2 - (projQ R).comp h) fun w hw => by
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hh ⟨w,hw⟩, LinearMap.comp_apply, hl]
    exact sub_self _
  refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨(h,k),
    (HomICocycle.mk.injEq _ _ _ _).mpr (Prod.ext ?_ (LinearMap.ext fun w => ?_))⟩)
  · rw [show b.val.val.1 = 0 from b.2]
    refine LinearMap.ext fun x => neg_eq_zero.mpr ((hh (coboundaryIntoZ A (n+1) x)).trans ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bz, map_zero, map_zero]
  · change projQ R (h w) + k (A.d (n+1+1) w) = _
    rw [hk, LinearMap.sub_apply, LinearMap.comp_apply, add_sub_cancel]

lemma pairing [Module.Finite R (Cohom A (n+1))] :
    ∃ e : K A n ≃ₗ[R] (T A n →ₗ[R] QModR R), ∀ b, e (toK A n b) = restrictT A n b := by
  refine ⟨((toK A n).quotKerEquivOfSurjective surK).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (le_antisymm forward backward) ≪≫ₗ
    (restrictT A n).quotKerEquivOfSurjective surT, fun b => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    ← (toK A n).quotKerEquivOfSurjective_apply_mk surK, LinearEquiv.symm_apply_apply]
  rfl

end OMA.Aux_mo_74097

open OMA.Aux_mo_74097

theorem OMA.solution : type_of% @OMA.S_mo_74097.main := by
  intro R _ _ _ A fr n
  refine ⟨bij fr, onto, fun fin => ?_, fun fin fin' => ?_⟩
  · obtain ⟨e,he⟩ := pairing (A := A) (n := n)
    refine ⟨e, fun c hc w hw r hr x hx => ?_⟩
    obtain ⟨b,h,hb,hh,hg⟩ := normalize c hc
    have eq : h w.val = (algebraMap R (FractionRing R) r)⁻¹ * c.val.1 x := by
      rw [← hh, ← hx, map_smul, Algebra.smul_def]
      exact (inv_mul_cancel_left₀ ((map_ne_zero_iff _ inc).mpr hr) _).symm
    change e ⟨iq A n c,hc⟩ _ = _
    rw [← hb, he, ← eq]
    exact hg w.val
  · obtain ⟨e,_⟩ := pairing (A := A) (n := n)
    have : Module.Free R (Cohom A n →ₗ[R] R) := Module.free_of_finite_type_torsion_free'
    obtain ⟨s,hs⟩ := (evalMap A n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    exact ⟨LinearEquiv.ofBijective _ (bij fr) ≪≫ₗ
      ((LinearMap.exact_subtype_ker_map _).splitSurjectiveEquiv Subtype.val_injective ⟨s,hs⟩).1 ≪≫ₗ
      LinearEquiv.prodComm _ _ _ ≪≫ₗ (LinearEquiv.refl R _).prodCongr e⟩

end
