import OMAReductions.R_mo_320319_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_320319_R1_H1_R1

open Manifold Set Topology
open scoped Manifold ContDiff
open OMA.S_mo_320319 (R HalfSpace IsBoundaryRealization IsDouble)

-- Separate connected pieces suffice. This leaves the construction of the
-- punctured exotic piece and individual doubles, without a twist or a sum atlas.
-- For the standard piece one can double the exterior of a ball as a sphere
-- times a line and embed that double by positive radial rescaling.
def H1 : Prop :=
  ∃ (P Q B U V : Type)
    (_ : TopologicalSpace P) (_ : T2Space P) (_ : SecondCountableTopology P)
    (_ : ChartedSpace HalfSpace P) (_ : IsManifold (𝓡∂ 4) ∞ P)
    (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : SecondCountableTopology Q)
    (_ : ChartedSpace HalfSpace Q) (_ : IsManifold (𝓡∂ 4) ∞ Q)
    (_ : TopologicalSpace B) (_ : T2Space B) (_ : SecondCountableTopology B)
    (_ : ChartedSpace (R 3) B) (_ : IsManifold (𝓡 3) ∞ B)
    (_ : TopologicalSpace U) (_ : T2Space U) (_ : SecondCountableTopology U)
    (_ : ChartedSpace (R 4) U) (_ : IsManifold (𝓡 4) ∞ U)
    (_ : TopologicalSpace V) (_ : T2Space V) (_ : SecondCountableTopology V)
    (_ : ChartedSpace (R 4) V) (_ : IsManifold (𝓡 4) ∞ V)
    (p : B → P) (q : B → Q) (e : P ≃ₜ Q),
    Nonempty B ∧ IsPreconnected (univ : Set P) ∧ IsPreconnected (univ : Set Q) ∧
    IsBoundaryRealization p ∧ IsBoundaryRealization q ∧
    (∀ z, e (p z) = q z) ∧
    (¬ ∃ f : Q → R 4, Function.Injective f ∧
      ∀ x, ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ f x ∧
        Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) f x)) ∧
    IsDouble (D := U) p (Diffeomorph.refl (𝓡 3) B ∞) ∧
    IsDouble (D := V) q (Diffeomorph.refl (𝓡 3) B ∞) ∧
    (∃ f : U → R 4, Function.Injective f ∧
      ∀ x, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f x ∧
        Function.Injective (mfderiv (𝓡 4) (𝓡 4) f x))

def H2 : Prop :=
  ∀ (P Q B C U V : Type)
    [TopologicalSpace P] [ChartedSpace HalfSpace P] [IsManifold (𝓡∂ 4) ∞ P]
    [TopologicalSpace Q] [ChartedSpace HalfSpace Q] [IsManifold (𝓡∂ 4) ∞ Q]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [TopologicalSpace C] [ChartedSpace (R 3) C] [IsManifold (𝓡 3) ∞ C]
    [TopologicalSpace U] [ChartedSpace (R 4) U] [IsManifold (𝓡 4) ∞ U]
    [TopologicalSpace V] [ChartedSpace (R 4) V] [IsManifold (𝓡 4) ∞ V]
    (p : B → P) (q : C → Q),
    IsDouble (D := U) p (Diffeomorph.refl (𝓡 3) B ∞) →
    IsDouble (D := V) q (Diffeomorph.refl (𝓡 3) C ∞) →
    IsDouble (D := U ⊕ V) (Sum.map p q) (Diffeomorph.refl (𝓡 3) (B ⊕ C) ∞)

section SumMaps

variable {P Q U V : Type}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace U] [TopologicalSpace V]

theorem closedEmbedding_sumMap {f : P → U} {g : Q → V}
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g) :
    IsClosedEmbedding (Sum.map f g) := by
  have hinl : IsClosedEmbedding (Sum.inl ∘ f : P → U ⊕ V) :=
    IsClosedEmbedding.inl.comp hf
  have hinr : IsClosedEmbedding (Sum.inr ∘ g : Q → U ⊕ V) :=
    IsClosedEmbedding.inr.comp hg
  apply hinl.sumElim hinr
  intro x y h
  cases x <;> cases y
  · exact congrArg Sum.inl (hf.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (hg.injective (Sum.inr.inj h))

variable {E F H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [ChartedSpace H P] [ChartedSpace H Q] [ChartedSpace K U] [ChartedSpace K V]

theorem mfderiv_sumMap_injective {f : P → U} {g : Q → V}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hf' : ∀ x, Function.Injective (mfderiv I J f x))
    (hg' : ∀ x, Function.Injective (mfderiv I J g x)) :
    ∀ x, Function.Injective (mfderiv I J (Sum.map f g) x) := by
  have hsum := hf.sumMap hg
  intro x
  cases x with
  | inl x =>
    have he : Sum.map f g ∘ (Sum.inl : P → P ⊕ Q) = (Sum.inl : U → U ⊕ V) ∘ f := rfl
    have h := congrArg (fun k : P → U ⊕ V => show TangentSpace I x →L[ℝ] TangentSpace J (Sum.inl (f x) : U ⊕ V) from by
      with_unfolding_all exact mfderiv I J k x) he
    rw [mfderiv_comp x (hsum.mdifferentiableAt (by simp))
      (hasMFDerivAt_inl (I := I)).mdifferentiableAt,
      mfderiv_comp x (hasMFDerivAt_inl (I := J)).mdifferentiableAt
        (hf.mdifferentiableAt (by simp)),
      mfderiv_sumInl (p := (Sum.inl x : P ⊕ Q)),
      mfderiv_sumInl (p := (Sum.inl (f x) : U ⊕ V))] at h
    change mfderiv I J (Sum.map f g) (Sum.inl x) = mfderiv I J f x at h
    rw [h]
    exact hf' x
  | inr x =>
    have he : Sum.map f g ∘ (Sum.inr : Q → P ⊕ Q) = (Sum.inr : V → U ⊕ V) ∘ g := rfl
    have h := congrArg (fun k : Q → U ⊕ V => show TangentSpace I x →L[ℝ] TangentSpace J (Sum.inr (g x) : U ⊕ V) from by
      with_unfolding_all exact mfderiv I J k x) he
    rw [mfderiv_comp x (hsum.mdifferentiableAt (by simp))
      (hasMFDerivAt_inr (I := I)).mdifferentiableAt,
      mfderiv_comp x (hasMFDerivAt_inr (I := J)).mdifferentiableAt
        (hg.mdifferentiableAt (by simp)),
      mfderiv_sumInr, mfderiv_sumInr] at h
    change mfderiv I J (Sum.map f g) (Sum.inr x) = mfderiv I J g x at h
    rw [h]
    exact hg' x

end SumMaps

section Extension

variable {P Q E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [TopologicalSpace Q]
  [ChartedSpace H P] [ChartedSpace H Q]

private theorem restrict_right {f : P ⊕ Q → R 4}
    (hf : (range (Sum.inr : Q → P ⊕ Q)).InjOn f)
    (hm : ∀ x ∈ range (Sum.inr : Q → P ⊕ Q),
      ContMDiffAt I (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv I (𝓡 4) f x)) :
    ∃ g : Q → R 4, Function.Injective g ∧ ∀ x,
      ContMDiffAt I (𝓡 4) ∞ g x ∧ Function.Injective (mfderiv I (𝓡 4) g x) := by
  refine ⟨f ∘ Sum.inr, ?_, ?_⟩
  · intro x y h
    exact Sum.inr.inj (hf (mem_range_self x) (mem_range_self y) h)
  · intro x
    obtain ⟨hs, hd⟩ := hm (Sum.inr x) (mem_range_self x)
    refine ⟨hs.comp x ContMDiff.inr.contMDiffAt, ?_⟩
    rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (hasMFDerivAt_inr (I := I)).mdifferentiableAt, mfderiv_sumInr]
    exact hd

private theorem extend_left {f : P → R 4} (hf : Function.Injective f)
    (hm : ∀ x, ContMDiffAt I (𝓡 4) ∞ f x ∧ Function.Injective (mfderiv I (𝓡 4) f x)) :
    ∃ g : P ⊕ Q → R 4, (range (Sum.inl : P → P ⊕ Q)).InjOn g ∧
      ∀ x ∈ range (Sum.inl : P → P ⊕ Q),
        ContMDiffAt I (𝓡 4) ∞ g x ∧ Function.Injective (mfderiv I (𝓡 4) g x) := by
  let g : P ⊕ Q → R 4 := Sum.elim f (fun _ => 0)
  have hsm : ContMDiff I (𝓡 4) ∞ g :=
    ContMDiff.sumElim (fun x => (hm x).1) contMDiff_const
  refine ⟨g, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact congrArg Sum.inl (hf h)
  · rintro _ ⟨x, rfl⟩
    refine ⟨hsm.contMDiffAt, ?_⟩
    have hd := (hm x).2
    change Function.Injective (mfderiv I (𝓡 4) (g ∘ Sum.inl) x) at hd
    rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp))
      (hasMFDerivAt_inl (I := I)).mdifferentiableAt, mfderiv_sumInl (p := (Sum.inl x : P ⊕ Q))] at hd
    exact hd

end Extension

theorem main : H1 → H2 → OMA.R_mo_320319_R1.H1 := by
  intro hw hglue
  obtain ⟨P, Q, B, U, V, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, p, q, e, ⟨z⟩, hP, hQ, hp, hq, he,
    hobstruction, hU, hV, f, hfinj, hf⟩ := hw
  let b : B ⊕ B → P ⊕ Q := Sum.map p q
  let τ := Diffeomorph.sumComm (𝓡 3) B ∞ B
  let h : P ⊕ Q ≃ₜ P ⊕ Q := (e.sumCongr e.symm).trans (Homeomorph.sumComm Q P)
  let A : Set (P ⊕ Q) := range Sum.inl
  let S : Set (U ⊕ V) := range Sum.inl
  have hAcompl : Aᶜ = range (Sum.inr : Q → P ⊕ Q) := Set.compl_range_inl
  obtain ⟨hpc, hps, hpd, hpr⟩ := hp
  obtain ⟨hqc, hqs, hqd, hqr⟩ := hq
  have hB : IsBoundaryRealization b := by
    refine ⟨closedEmbedding_sumMap hpc hqc, hps.sumMap hqs,
      mfderiv_sumMap_injective hps hqs hpd hqd, ?_⟩
    rw [ModelWithCorners.boundary_disjointUnion, ← hpr, ← hqr]
    ext x
    constructor
    · rintro ⟨a | a, rfl⟩
      · exact Or.inl ⟨p a, mem_range_self a, rfl⟩
      · exact Or.inr ⟨q a, mem_range_self a, rfl⟩
    · rintro (⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
  have hD := hglue P Q B B U V p q hU hV
  obtain ⟨left, right, hmaps, _, _⟩ := hU
  obtain ⟨hlc, hls, hld⟩ := hmaps left (by simp)
  have hPu : ∃ g : P → R 4, Function.Injective g ∧ ∀ x,
      ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ g x ∧
        Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) g x) := by
    refine ⟨f ∘ left, hfinj.comp hlc.injective, fun x => ?_⟩
    obtain ⟨hs, hd⟩ := hf (left x)
    refine ⟨hs.comp x hls.contMDiffAt, ?_⟩
    rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (hls.mdifferentiableAt (by simp))]
    exact hd.comp (hld x)
  obtain ⟨g, hg, hg'⟩ := hPu
  refine ⟨P ⊕ Q, B ⊕ B, U ⊕ V, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    b, τ, h, A, S, hB, ?_, ?_, ⟨Sum.inl z, mem_range_self (p z)⟩,
    ⟨isClosed_range_inl, isOpen_range_inl⟩, ?_, ?_, extend_left hg hg', ?_,
    hD, ⟨isClosed_range_inl, isOpen_range_inl⟩, ⟨Sum.inl (left (p z)), mem_range_self _⟩,
    extend_left hfinj hf⟩
  · rintro (a | a)
    · exact congrArg Sum.inr (he a)
    · exact congrArg Sum.inl (e.symm_apply_eq.mpr (he a).symm)
  · rintro (a | a) <;> simp [b, τ, A]
  · simpa [A] using hP.image (Sum.inl : P → P ⊕ Q) continuous_inl.continuousOn
  · rw [hAcompl]
    simpa using hQ.image (Sum.inr : Q → P ⊕ Q) continuous_inr.continuousOn
  · rw [hAcompl]
    rintro ⟨f, hi, hm⟩
    exact hobstruction (restrict_right hi hm)

end OMA.R_mo_320319_R1_H1_R1
