import OMAStatements.S_mo_120273
import Mathlib

-- Problem: mo-120273
-- Upstream: https://mathoverflow.net/questions/120273
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_120273

open OMA.S_mo_120273
open scoped TensorProduct
open IsLocalRing
open Algebra.TensorProduct

universe u

noncomputable def residueTo {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T]
    (h : Function.Surjective ((residue T).comp (algebraMap k T))) : T →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (ResidueField T))
    ⟨(algebraMap k (ResidueField T)).injective, h⟩).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k T (ResidueField T))

lemma ker_eq_max {k T : Type u} [Field k] [CommRing T] [Algebra k T] [IsLocalRing T]
    (p : T →ₐ[k] k) : RingHom.ker p = maximalIdeal T :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective p fun x => ⟨_, p.commutes x⟩)

lemma algHom_to_field_unique {k T F : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] [Field F] [Algebra k F]
    (p : T →ₐ[k] k) (f : T →ₐ[k] F) (hf : RingHom.ker f = maximalIdeal T) :
    f = (Algebra.ofId k F).comp p :=
  AlgHom.ext fun x => by
    have hx : x - algebraMap k T (p x) ∈ RingHom.ker f :=
      hf.ge ((ker_eq_max p).le (by simp [RingHom.mem_ker]))
    simpa [sub_eq_zero, Algebra.ofId_apply] using hx

lemma hom_to_k_unique {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] (p f : T →ₐ[k] k) : f = p :=
  algHom_to_field_unique p f (ker_eq_max f)

lemma residue_surjective_of_hom {k T : Type u} [Field k] [CommRing T] [Algebra k T]
    [IsLocalRing T] (p : T →ₐ[k] k) :
    Function.Surjective ((residue T).comp (algebraMap k T)) := fun x => by
  obtain ⟨t, rfl⟩ := residue_surjective x
  refine ⟨p t, (Ideal.Quotient.eq.2 ((ker_eq_max p).le ?_)).symm⟩
  simp [RingHom.mem_ker]

section Tensor

variable {k S A R : Type u} [Field k] [CommRing S] [CommRing A] [CommRing R]
  [Algebra k S] [Algebra k A] [Algebra k R]
  [Algebra S A] [Algebra S R] [IsScalarTower k S A] [IsScalarTower k S R]

noncomputable abbrev leftHom : A →ₐ[k] A ⊗[S] R := includeLeft

noncomputable abbrev rightHom : R →ₐ[k] A ⊗[S] R :=
  (includeRight (R := S) (A := A) (B := R)).restrictScalars k

lemma hom_agree :
    (leftHom (k := k) (S := S) (A := A) (R := R)).comp (IsScalarTower.toAlgHom k S A) =
    (rightHom (k := k) (S := S) (A := A) (R := R)).comp (IsScalarTower.toAlgHom k S R) :=
  AlgHom.coe_ringHom_injective includeLeftRingHom_comp_algebraMap

noncomputable def tensorLift {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C)
    (h : f.comp (IsScalarTower.toAlgHom k S A) =
      g.comp (IsScalarTower.toAlgHom k S R)) : A ⊗[S] R →ₐ[k] C := by
  letI := (f.comp (IsScalarTower.toAlgHom k S A)).toRingHom.toAlgebra
  letI : IsScalarTower k S C := .of_algebraMap_eq fun x =>
    ((f.comp (IsScalarTower.toAlgHom k S A)).commutes x).symm
  exact (lift ({ f with commutes' := fun _ => rfl } : A →ₐ[S] C)
    { g with commutes' := fun s => (DFunLike.congr_fun h s).symm }
    fun _ _ => .all _ _).restrictScalars k

lemma tensorLift_left {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C) (h) :
    (tensorLift (S := S) f g h).comp leftHom = f :=
  AlgHom.ext fun a => show f a * g 1 = f a by simp

lemma tensorLift_right {C : Type u} [CommRing C] [Algebra k C]
    (f : A →ₐ[k] C) (g : R →ₐ[k] C) (h) :
    (tensorLift (S := S) f g h).comp rightHom = g :=
  AlgHom.ext fun r => show f 1 * g r = g r by simp

lemma tensorHom_ext {C : Type u} [CommRing C] [Algebra k C]
    {f g : A ⊗[S] R →ₐ[k] C}
    (hl : f.comp leftHom = g.comp leftHom) (hr : f.comp rightHom = g.comp rightHom) :
    f = g :=
  AlgHom.ext fun x => x.induction_on (by simp)
    (fun a r => by
      rw [show a ⊗ₜ[S] r = leftHom (k := k) a * rightHom (k := k) r by simp, map_mul, map_mul]
      exact congr_arg₂ _ (DFunLike.congr_fun hl a) (DFunLike.congr_fun hr r))
    fun x y hx hy => by simp [hx, hy]

noncomputable def repEquiv (X : ArtLocalAlg k) [Algebra S X.carrier] [IsScalarTower k S X.carrier]
    (C : ArtLocalAlg k) (g : X.carrier →ₐ[k] C.carrier) :
    { f : X.carrier ⊗[S] R →ₐ[k] C.carrier // f.comp leftHom = g } ≃
      Fiber k (IsScalarTower.toAlgHom k S R) (IsScalarTower.toAlgHom k S X.carrier) C g where
  toFun f := ⟨f.1.comp rightHom, (congrArg f.1.comp hom_agree.symm).trans
    (congrArg (·.comp (IsScalarTower.toAlgHom k S X.carrier)) f.2)⟩
  invFun e := ⟨tensorLift g e.1 e.2.symm, tensorLift_left _ _ _⟩
  left_inv f := Subtype.ext <| tensorHom_ext (by simp only [f.2]; exact tensorLift_left _ _ _)
    (by dsimp only; exact tensorLift_right _ _ _)
  right_inv _ := Subtype.ext (by dsimp only; exact tensorLift_right _ _ _)

variable [IsLocalRing S] [IsLocalRing R] [Module.Finite S R]

lemma tensor_local [IsLocalRing A] [IsArtinianRing A] (pA : A →ₐ[k] k) (pR : R →ₐ[k] k) :
    IsLocalRing (A ⊗[S] R) := by
  let p : A ⊗[S] R →ₐ[k] k := tensorLift pA pR (hom_to_k_unique _ _)
  have hp : (RingHom.ker p).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective p fun a => ⟨_, p.commutes a⟩
  refine .of_unique_max_ideal ⟨_, hp, fun Q hQ => ?_⟩
  let := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mkₐ k Q
  let f := q.comp (leftHom (S := S) (A := A) (R := R))
  let g := q.comp (rightHom (S := S) (A := A) (R := R))
  have := RingHom.ker_isPrime f
  have hf := algHom_to_field_unique pA f (eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime _))
  have := RingHom.ker_isPrime g
  have h : g.comp (IsScalarTower.toAlgHom k S R) =
      (Algebra.ofId k _).comp (pA.comp (IsScalarTower.toAlgHom k S A)) := by
    rw [← AlgHom.comp_assoc, ← hf]
    simp only [f, g, AlgHom.comp_assoc, hom_agree]
  have hm : maximalIdeal S ≤ (RingHom.ker g).comap (algebraMap S R) := fun s hs => by
    rw [← ker_eq_max (pA.comp (IsScalarTower.toAlgHom k S A)), RingHom.mem_ker] at hs
    rw [Ideal.mem_comap, RingHom.mem_ker]
    exact (DFunLike.congr_fun h s).trans ((congrArg (algebraMap k _) hs).trans (map_zero _))
  have hg := algHom_to_field_unique pR g (eq_maximalIdeal
    (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := S) (RingHom.ker g) (by
      rw [← (maximalIdeal.isMaximal S).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hm]
      infer_instance)))
  have heq : q = (Algebra.ofId k _).comp p := by
    apply tensorHom_ext <;> rw [AlgHom.comp_assoc]
    · rwa [show p.comp leftHom = pA from tensorLift_left _ _ _]
    · rwa [show p.comp rightHom = pR from tensorLift_right _ _ _]
  refine (hp.eq_of_le hQ.ne_top fun t ht => Ideal.Quotient.eq_zero_iff_mem.1 ?_).symm
  exact (DFunLike.congr_fun heq t).trans
    ((congrArg (algebraMap k _) (RingHom.mem_ker.1 ht)).trans (map_zero _))

noncomputable abbrev tensorArt [IsLocalRing A] [IsArtinianRing A]
    (pA : A →ₐ[k] k) (pR : R →ₐ[k] k) : ArtLocalAlg k where
  carrier := A ⊗[S] R
  isLocalRing := tensor_local pA pR
  isArtinianRing := IsArtinianRing.of_finite A _
  residueSurjective :=
    have := tensor_local (S := S) pA pR
    residue_surjective_of_hom (tensorLift (S := S) pA pR (hom_to_k_unique _ _))

lemma representedFlat (X : ArtLocalAlg k) [Algebra S X.carrier] [IsScalarTower k S X.carrier]
    (pR : R →ₐ[k] k) (H : HasFiniteFlatArtinianFibers (IsScalarTower.toAlgHom k S R)) :
    Module.Flat X.carrier (X.carrier ⊗[S] R) := by
  obtain ⟨B, ι, -, hflat, α, hn⟩ := H X (IsScalarTower.toAlgHom k S X.carrier)
  let := ι.toRingHom.toAlgebra
  have : Module.Flat X.carrier B.carrier := hflat
  let T := tensorArt (S := S) (residueTo X.residueSurjective) pR
  let l : X.carrier →ₐ[k] T.carrier := leftHom
  let r : R →ₐ[k] T.carrier := rightHom
  let e := α B ι ⟨_, AlgHom.id_comp _⟩
  have key : ∀ C g f, (α C g f).1 = f.1.comp e.1 := by
    rintro C _ ⟨f, rfl⟩
    exact hn B C ι f ⟨_, AlgHom.id_comp _⟩
  let v : T.carrier →ₐ[k] B.carrier := tensorLift ι e.1 e.2.symm
  let w := (α T l).symm ⟨r, hom_agree.symm⟩
  have we : w.1.comp e.1 = r :=
    (key _ _ w).symm.trans (congrArg Subtype.val ((α T l).apply_symm_apply _))
  have vl : v.comp l = ι := tensorLift_left _ _ _
  have vr : v.comp r = e.1 := tensorLift_right _ _ _
  have htv : w.1.comp v = AlgHom.id k T.carrier :=
    tensorHom_ext ((congrArg w.1.comp vl).trans w.2) ((congrArg w.1.comp vr).trans we)
  have h : (⟨v.comp w.1, (congrArg v.comp w.2).trans vl⟩ :
      { f : B.carrier →ₐ[k] B.carrier // f.comp ι = ι }) = ⟨_, AlgHom.id_comp _⟩ :=
    (α B ι).injective <| Subtype.ext <| (key _ _ _).trans <| (congrArg v.comp we).trans vr
  exact .of_linearEquiv (AlgEquiv.ofRingEquiv (R := X.carrier)
    (f := (AlgEquiv.ofAlgHom v w.1 (congrArg Subtype.val h) htv).toRingEquiv)
    (DFunLike.congr_fun vl)).toLinearEquiv

end Tensor

section Criterion

variable {S M : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [AddCommGroup M] [Module S M] [Module.Finite S M]

instance powQuot_local (n : ℕ) : IsLocalRing (S ⧸ maximalIdeal S ^ (n+1)) :=
  have := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal S).ne_top (Ideal.pow_le_self n.succ_ne_zero))
  .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

instance powQuot_artinian (n : ℕ) : IsArtinianRing (S ⧸ maximalIdeal S ^ (n+1)) :=
  quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _
    ⟨⟨inferInstance, Ideal.pow_le_self n.succ_ne_zero⟩, fun _ hJ _ => hJ.1.le_of_pow_le hJ.2⟩

lemma flat_of_powQuot
    (h : ∀ n : ℕ, Module.Flat (S ⧸ maximalIdeal S ^ (n+1))
      ((S ⧸ maximalIdeal S ^ (n+1)) ⊗[S] M)) : Module.Flat S M := by
  let F := ResidueField S
  let b := Module.Free.chooseBasis F (F ⊗[S] M)
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective S M F Ideal.Quotient.mk_surjective).comp_left b
  have hvspan : Submodule.span S (Set.range v) = ⊤ :=
    span_eq_top_of_tmul_eq_basis v b (congr_fun hv)
  have hlin : LinearIndependent S v := by
    refine linearIndependent_iff'.2 fun s a ha i hi => ?_
    have hmem : ∀ n : ℕ, a i ∈ maximalIdeal S ^ (n+1) := fun n => by
      let A := S ⧸ maximalIdeal S ^ (n+1)
      have := h n
      have : Module.Free A (A ⊗[S] M) := Module.free_of_flat_of_isLocalRing
      let : Algebra A F := (Ideal.Quotient.factor (Ideal.pow_le_self n.succ_ne_zero)).toAlgebra
      have : IsScalarTower S A F := .of_algebraMap_eq fun _ => rfl
      have hspan : Submodule.span A (Set.range (TensorProduct.mk S A M 1 ∘ v)) = ⊤ := by
        rw [Set.range_comp, ← Submodule.baseChange_span, hvspan, Submodule.baseChange_top]
      have hl := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by
        rw [← Module.finrank_baseChange (R := F),
          (TensorProduct.AlgebraTensorModule.cancelBaseChange S A F F M).finrank_eq,
          Module.finrank_eq_card_basis b])
      refine Ideal.Quotient.eq_zero_iff_mem.1
        (linearIndependent_iff'.1 hl s (algebraMap S A ∘ a) ?_ i hi)
      simp only [Function.comp_apply, IsScalarTower.algebraMap_smul, ← map_smul, ← map_sum,
        ha, map_zero]
    exact (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top).le
      (Submodule.mem_iInf _ |>.2 fun n => Ideal.pow_le_pow_right n.le_succ (hmem n))
  have := Module.Free.of_basis (.mk hlin hvspan.ge)
  infer_instance

end Criterion

noncomputable abbrev quotientArt {k S : Type u} [Field k] [CommRing S]
    [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
    (p : S →ₐ[k] k) (n : ℕ) : ArtLocalAlg k where
  carrier := S ⧸ maximalIdeal S ^ (n+1)
  residueSurjective := residue_surjective_of_hom (Ideal.Quotient.liftₐ _ p fun _ ha =>
    (ker_eq_max p).ge (Ideal.pow_le_self n.succ_ne_zero ha))

end OMA.Aux_mo_120273

open OMA.S_mo_120273 OMA.Aux_mo_120273 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_120273.main := by
  intro k _ S R _ _ _ _ _ _ _ _ _ _ _ hs hr
  constructor
  · intro hflat X ξ
    let : Algebra S X.carrier := ξ.toRingHom.toAlgebra
    have : IsScalarTower k S X.carrier := .of_algebraMap_eq fun x => (ξ.commutes x).symm
    have heq : (leftHom : X.carrier →ₐ[k] X.carrier ⊗[S] R).toRingHom.toAlgebra =
        Algebra.TensorProduct.leftAlgebra := Algebra.algebra_ext _ _ fun _ => rfl
    exact ⟨tensorArt (S := S) (residueTo X.residueSurjective) (residueTo hr), leftHom,
      heq.symm ▸ Module.Finite.base_change S X.carrier R,
      heq.symm ▸ Module.Flat.baseChange S X.carrier R, repEquiv X, fun _ _ _ _ _ => rfl⟩
  · exact fun H => flat_of_powQuot fun n =>
      representedFlat (quotientArt (residueTo hs) n) (residueTo hr) H
