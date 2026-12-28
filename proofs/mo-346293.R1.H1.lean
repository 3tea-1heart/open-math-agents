import OMAReductions.R_mo_346293_R1
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Convex.Topology

-- Step mo-346293.R1.H1: exponential exact sequence of sheaves 0 → ℤ → 𝒪 → 𝒪ˣ → 1
-- Credit: @scipher888

noncomputable section

open CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_346293
open scoped Manifold ContDiff

namespace ExponentialSequenceH1

variable (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Presheaf of constant `ℤ`-sections. -/
abbrev P₁ : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) :=
  (Functor.const _).obj (AddCommGrpCat.of ℤ)

/-- Presheaf of holomorphic functions `U → ℂ` as additive groups. -/
abbrev P₂ : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) :=
  (smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0})

/-- Presheaf of nonvanishing holomorphic functions (units of `𝒪(U)`, written additively). -/
abbrev P₃ : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) :=
  (smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙ unitsToAddCommGrp

/-- The constant map `n ↦ 2πin`. -/
def fPre : P₁ X ⟶ P₂ d X where
  app U := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (G := (P₂ d X).obj U)
    (fun n : ℤ => ⟨fun _ => n • (2 * Real.pi * Complex.I), contMDiff_const⟩)
    fun _ _ => Subtype.ext <| funext fun _ => add_zsmul _ _ _
  naturality _ _ _ := by
    ext
    rfl

/-- The exponential map `h ↦ exp h`. -/
def gPre : P₂ d X ⟶ P₃ d X where
  app U := AddCommGrpCat.ofHom <| MonoidHom.toAdditiveRight <| MonoidHom.toHomUnits
    (G := Multiplicative ((P₂ d X).obj U))
    { toFun := fun h => ⟨fun y => Complex.exp (h.toAdd.1 y),
        Complex.contDiff_exp.contMDiff.comp h.toAdd.2⟩
      map_one' := Subtype.ext <| funext fun _ => Complex.exp_zero
      map_mul' := fun _ _ => Subtype.ext <| funext fun _ => Complex.exp_add _ _ }
  naturality _ _ _ := rfl

/-- The presheaf short complex `ℤ → 𝒪 → 𝒪ˣ`. -/
def preComplex : ShortComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X)) :=
  ShortComplex.mk (fPre d X) (gPre d X) <| by
    ext U n
    exact Additive.toMul.injective <| Units.ext <| Subtype.ext <| funext fun _ =>
      (congrArg Complex.exp (zsmul_eq_mul _ n)).trans (Complex.exp_int_mul_two_pi_mul_I n)

/-- Exactness of the presheaf complex on stalks. -/
lemma stalk_exact (x : X) :
    ((preComplex d X).map (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro t ht
  obtain ⟨U, hxU, h, rfl⟩ := (P₂ d X).exists_germ_eq t
  obtain ⟨V, hxV, iVU, _, heq⟩ := (P₃ d X).germ_eq x hxU hxU ((gPre d X).app (op U) h) 0 <| by
    rw [map_zero, ← TopCat.Presheaf.stalkFunctor_map_germ_apply]; exact ht
  have := ChartedSpace.locallyConnectedSpace (Fin d → ℂ) X
  obtain ⟨W, ⟨hW, hxW, hc⟩, hWV⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (V.isOpen.mem_nhds hxV)
  have : PreconnectedSpace W := Subtype.preconnectedSpace hc.isPreconnected
  have hWU : (⟨W, hW⟩ : Opens (TopCat.of X)) ≤ U := hWV.trans iVU.le
  let r : C^∞⟮𝓘(ℂ, Fin d → ℂ), (⟨W, hW⟩ : Opens X); 𝓘(ℂ, ℂ), ℂ⟯ :=
    (P₂ d X).map (homOfLE hWU).op h
  have hexp (y : W) : Complex.exp (r.1 y) = 1 :=
    congrArg (fun u : (P₃ d X).obj (op V) => (Additive.toMul u).val.1 ⟨y, hWV y.2⟩) heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hexp ⟨x, hxW⟩)
  have key (y : W) : r.1 ⟨x, hxW⟩ = r.1 y := isPreconnected_univ.constant_of_mapsTo
    ⟨NormedSpace.discreteTopology_zmultiples (2 * Real.pi * Complex.I : ℂ)⟩
    r.contMDiff.continuous.continuousOn
    (fun y _ => (Complex.exp_eq_one_iff.1 (hexp y)).imp fun n h => (zsmul_eq_mul _ n).trans h.symm)
    trivial trivial
  refine ⟨(P₁ X).germ ⟨W, hW⟩ x hxW n,
    (TopCat.Presheaf.stalkFunctor_map_germ_apply _ x hxW (fPre d X) n).trans ?_⟩
  rw [← (P₂ d X).germ_res_apply (homOfLE hWU) x hxW h]
  congr 1
  exact Subtype.ext <| funext fun y => (zsmul_eq_mul _ n).trans <| hn.symm.trans <| key y

/-- The sheafified exponential short complex `0 → ℤ → 𝒪 → 𝒪ˣ → 1`. -/
def expSheafComplex :=
  ShortComplex.map (C := (Opens (TopCat.of X))ᵒᵖ ⥤ AddCommGrpCat.{0}) (preComplex d X)
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0})

lemma expSheafComplex_shortExact : (expSheafComplex d X).ShortExact where
  exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).2 fun x => by
    let τ := Functor.whiskerRight (sheafificationAdjunction
      (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).unit
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)
    have : IsIso τ := (NatTrans.isIso_iff_isIso_app _).2 fun P =>
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P
    let e := asIso τ
    exact ShortComplex.exact_of_iso (ShortComplex.isoMk (e.app _) (e.app _) (e.app _)
      (τ.naturality _).symm (τ.naturality _).symm) (stalk_exact d X x)
  mono_f := by
    have : Sheaf.IsLocallyInjective (expSheafComplex d X).f :=
      (Presheaf.isLocallyInjective_presheafToSheaf_map_iff
        (Opens.grothendieckTopology (TopCat.of X)) (fPre d X)).2
        ⟨fun a b h x hx => ⟨_, 𝟙 _, smul_left_injective ℤ Complex.two_pi_I_ne_zero
          (congrArg (fun s : (P₂ d X).obj _ => s.1 ⟨x, hx⟩) h), hx⟩⟩
    exact Sheaf.mono_of_isLocallyInjective _
  epi_g := by
    have : Sheaf.IsLocallySurjective (expSheafComplex d X).g :=
      (Presheaf.isLocallySurjective_presheafToSheaf_map_iff
        (Opens.grothendieckTopology (TopCat.of X)) (gPre d X)).2 ⟨fun {U} u x hxU => by
      let f : C^∞⟮𝓘(ℂ, Fin d → ℂ), U; 𝓘(ℂ, ℂ), ℂ⟯ := (Additive.toMul u).val
      let c := f ⟨x, hxU⟩
      have hc : c ≠ 0 := left_ne_zero_of_mul_eq_one
        (congrArg (fun s => s.1 ⟨x, hxU⟩) (Additive.toMul u).val_inv)
      let W : Opens X := ⟨Subtype.val '' {y : U | f y * c⁻¹ ∈ Complex.slitPlane},
        U.isOpen.isOpenMap_subtype_val _ <| Complex.isOpen_slitPlane.preimage <|
          f.contMDiff.continuous.mul continuous_const⟩
      have hWU : W ≤ U := Subtype.coe_image_subset _ _
      have hs (y : W) : f (Set.inclusion hWU y) * c⁻¹ ∈ Complex.slitPlane := by
        obtain ⟨_, z, hz, rfl⟩ := y
        exact hz
      let h : C^∞⟮𝓘(ℂ, Fin d → ℂ), W; 𝓘(ℂ, ℂ), ℂ⟯ := ⟨fun y =>
        Complex.log (f (Set.inclusion hWU y) * c⁻¹) + Complex.log c, fun y =>
        ((Complex.contDiffAt_log (hs y)).contMDiffAt.comp y
          (((f.contMDiff.comp (contMDiff_inclusion hWU)) y).mul contMDiffAt_const)).add
          contMDiffAt_const⟩
      refine ⟨W, homOfLE hWU, ⟨h, Additive.toMul.injective <| Units.ext <| Subtype.ext <|
        funext fun y => (Complex.exp_add _ _).trans ?_⟩, ⟨x, hxU⟩,
        (by simp [hc] : c * c⁻¹ ∈ Complex.slitPlane), rfl⟩
      rw [Complex.exp_log (Complex.slitPlane_ne_zero (hs y)), Complex.exp_log hc,
        inv_mul_cancel_right₀ hc]
      rfl⟩
    exact Sheaf.epi_of_isLocallySurjective _

end ExponentialSequenceH1

theorem OMA.solution : OMA.R_mo_346293_R1.H1 := by
  intro d X _ _ _ _ _
  exact ⟨ExponentialSequenceH1.expSheafComplex d X,
    ExponentialSequenceH1.expSheafComplex_shortExact d X,
    ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩

end
