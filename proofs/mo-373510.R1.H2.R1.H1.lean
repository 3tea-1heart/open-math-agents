import OMAReductions.R_mo_373510_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of Ehresmann Fibration Theorem (`mo-373510.R1.H2.R1.H1`)

This file reduces `OMA.R_mo_373510_R1_H2_R1.H1` (a smooth proper 1-parameter submersion
over `ℝ` induces a smooth diffeomorphism between its fibers over `0` and `1`) to two
clean, independent lemmas:

1. `H1` (Smooth compactly-supported horizontal lift): Every proper smooth submersion
   `π : E → ℝ` admits a smooth compactly-supported vector field `w` on `E` satisfying
   `mfderiv π p (w p) = 1` on `π ⁻¹' (-1, 2)`.
2. `H2` (Smooth local ODE flows in Euclidean space): Every `C^∞` vector field on an open
   subset of `ℝ × ComplexCoordinates 2` admits a `C^∞` local flow solving the autonomous
   ODE with respect to time and initial condition.

Inside `main`, we prove the full manifold gluing part of Ehresmann's theorem from `H1`
and `H2`: global completeness of the compactly-supported vector field via Mathlib's
uniform-time theorem, semigroup property and `C^∞` smoothness of the time-`±1` flows,
exact fiber transport `π (flow 1 p) = 1` and `π (flow (-1) q) = 0` via connectedness,
and smoothness of the induced fiber diffeomorphism via the slice chart assumptions.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H1_R1

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology

/-- `H1` (Smooth compactly-supported horizontal lift): Every proper smooth submersion
`π : E → ℝ` admits a smooth vector field `w` vanishing outside a compact set `K` such
that `mfderiv π p (w p) = 1` whenever `π p ∈ (-1, 2)`. -/
def H1 : Prop :=
  let C2 := ComplexCoordinates 2
  let IE := 𝓘(ℝ, ℝ × C2)
  ∀ (E : Type 0) [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [ChartedSpace (ℝ × C2) E] [IsManifold IE ∞ E] (π : E → ℝ),
    IsProperMap π →
    (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) →
    ∃ (w : (p : E) → TangentSpace IE p) (K : Set E),
      ContMDiff IE IE.tangent ∞ (fun p => (⟨p, w p⟩ : TangentBundle IE E)) ∧
      IsCompact K ∧
      (∀ p ∉ K, w p = 0) ∧
      (∀ p : E, π p ∈ Set.Ioo (-1 : ℝ) 2 → mfderiv IE 𝓘(ℝ, ℝ) π p (w p) = 1)

/-- `H2` (Smooth local ODE flow in Euclidean space): Every smooth autonomous vector field
on an open subset of `ℝ × ComplexCoordinates 2` admits a smooth local flow. -/
def H2 : Prop :=
  let V := ℝ × ComplexCoordinates 2
  ∀ (f : V → V) (U : Set V) (x₀ : V),
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U →
    ∃ (W : Set V) (ε : ℝ) (Φ : ℝ → V → V),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ (Function.uncurry Φ) (Set.Ioo (-ε) ε ×ˢ W) ∧
      (∀ x ∈ W, Φ 0 x = x) ∧
      (∀ x ∈ W, ∀ t ∈ Set.Ioo (-ε) ε,
        Φ t x ∈ U ∧ HasDerivAt (fun s => Φ s x) (f (Φ t x)) t)

section Helpers

private abbrev V := ℝ × ComplexCoordinates 2

private lemma closedComplexManifold_isManifoldReal {n : ℕ} (X : ClosedComplexManifold.{0} n) :
    IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ X.carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ComplexCoordinates n) ∞ X.carrier fun e e' he he' => ?_
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates n)) he he').1
  have hcont : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  have hreal : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    (hcont.restrict_scalars ℝ).of_le le_top
  simpa using hreal

private lemma contMDiff_proj_of_submersion
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ}
    (hsub : ∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π := by
  intro p
  obtain ⟨φ, hφ_mem, hp_src, hφ_eq⟩ := hsub p
  have hφ_cmd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ p :=
    contMDiffAt_of_mem_maximalAtlas hφ_mem hp_src
  have hfst : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q).1) p :=
    contDiffAt_fst.contMDiffAt.comp p hφ_cmd
  refine hfst.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hp_src] with q hq
  exact (hφ_eq q hq).symm

private lemma local_smooth_flow_of_H2
    (h2 : H2)
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {w : (p : E) → TangentSpace 𝓘(ℝ, V) p}
    (hw : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ (fun p => (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, V) E)))
    (p₀ : E) :
    ∃ (U : Set E) (ε : ℝ) (Ψ : ℝ → E → E),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧
      (∀ p ∈ U, Ψ 0 p = p ∧ IsMIntegralCurveOn (fun t => Ψ t p) w (Set.Ioo (-ε) ε)) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Ψ t) U) := by
  let IE := 𝓘(ℝ, V)
  let e := extChartAt IE p₀
  let s : E → TangentBundle IE E := fun p => ⟨p, w p⟩
  let f : V → V := fun z =>
    tangentCoordChange IE (e.symm z) p₀ (e.symm z) (w (e.symm z))
  have he_open : IsOpen e.target := isOpen_extChartAt_target p₀
  have hp₀_tgt : e p₀ ∈ e.target := mem_extChartAt_target p₀
  have hf_smooth : ContDiffOn ℝ ∞ f e.target := by
    intro z hz
    have hq_src : e.symm z ∈ (chartAt V p₀).source := by
      rw [← extChartAt_source IE p₀]
      exact e.map_target hz
    have hsq_src : s (e.symm z) ∈ (chartAt (ModelProd V V) (s p₀)).source := by
      simpa [s, TangentBundle.chartAt, FiberBundle.chartedSpace_chartAt] using hq_src
    have hcmd : ContMDiffAt IE IE.tangent ∞ s (e.symm z) := hw (e.symm z)
    rw [contMDiffAt_iff_of_mem_source hq_src hsq_src] at hcmd
    have hcd : ContDiffAt ℝ ∞
        (extChartAt IE.tangent (s p₀) ∘ s ∘ e.symm) z := by
      have h1 := hcmd.2
      rw [e.right_inv hz] at h1
      have hrange : Set.range IE = Set.univ := Set.range_id
      rw [hrange, contDiffWithinAt_univ] at h1
      exact h1
    have hcd2 : ContDiffAt ℝ ∞ (fun y => (extChartAt IE.tangent (s p₀) (s (e.symm y))).2) z :=
      contDiffAt_snd.comp z hcd
    refine (hcd2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [he_open.mem_nhds hz] with y hy
    rfl
  obtain ⟨W, ε, Φ, hW_open, hp₀W, hWU, hε, hΦ_smooth, hΦ0, hΦ_ode⟩ :=
    h2 f e.target (e p₀) he_open hp₀_tgt hf_smooth
  let U : Set E := e.source ∩ e ⁻¹' W
  let Ψ : ℝ → E → E := fun t p => e.symm (Φ t (e p))
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀) hW_open
  have hp₀U : p₀ ∈ U := ⟨mem_extChartAt_source p₀, hp₀W⟩
  refine ⟨U, ε, Ψ, hU_open, hp₀U, hε, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · simp only [Ψ, hΦ0 (e p) hp.2, e.left_inv hp.1]
    · intro t ht
      have hode := hΦ_ode (e p) hp.2 t ht
      have hmem_tgt : Φ t (e p) ∈ e.target := hode.1
      have hdrv : HasDerivAt (fun u => Φ u (e p)) (f (Φ t (e p))) t := hode.2
      let q : E := e.symm (Φ t (e p))
      have hq_src : q ∈ e.source := e.map_target hmem_tgt
      have hq_self : q ∈ (extChartAt IE q).source := mem_extChartAt_source q
      apply HasMFDerivAt.hasMFDerivWithinAt
      have hcont_at : ContinuousAt (fun u => e.symm (Φ u (e p))) t :=
        ContinuousAt.comp (g := e.symm) (f := fun u => Φ u (e p))
          (continuousAt_extChartAt_symm'' hmem_tgt) hdrv.continuousAt
      refine ⟨hcont_at, ?_⟩
      have htc : HasFDerivAt (extChartAt IE q ∘ e.symm)
          (tangentCoordChange IE p₀ q q) (Φ t (e p)) := by
        have h1 := hasFDerivWithinAt_tangentCoordChange (I := IE) (x := p₀) (y := q) (z := q)
          ⟨hq_src, hq_self⟩
        rw [e.right_inv hmem_tgt] at h1
        have hrange : Set.range IE = Set.univ := Set.range_id
        rw [hrange, hasFDerivWithinAt_univ] at h1
        exact h1
      have hdrv_q : HasDerivAt ((extChartAt IE q ∘ e.symm) ∘ (fun u => Φ u (e p)))
          ((w q : V)) t := by
        have h1 := htc.comp_hasDerivAt t hdrv
        let vq : V := w q
        have h2 : tangentCoordChange IE p₀ q q (f (Φ t (e p))) = vq := by
          change tangentCoordChange IE p₀ q q (tangentCoordChange IE q p₀ q vq) = vq
          rw [tangentCoordChange_comp (I := IE) (x := p₀) ⟨⟨hq_self, hq_src⟩, hq_self⟩,
            tangentCoordChange_self (I := IE) (x := q) (z := q) hq_self]
        rwa [h2] at h1
      have hfderiv_q : HasFDerivWithinAt ((extChartAt IE q ∘ e.symm) ∘ (fun u => Φ u (e p)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w q : V)) Set.univ t :=
        hdrv_q.hasDerivWithinAt.hasFDerivWithinAt
      have hrange_r : Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ) = Set.univ := Set.range_id
      rw [← hrange_r] at hfderiv_q
      exact hfderiv_q
  · intro t ht
    have hU_sub : U ⊆ e.source := Set.inter_subset_left
    have hmaps : Set.MapsTo (Ψ t) U e.source := by
      intro p hp
      exact e.map_target (hΦ_ode (e p) hp.2 t ht).1
    have hΦt_cd : ContDiffOn ℝ ∞ (fun z => Φ t z) W := by
      have h1 : ContDiffOn ℝ ∞ (fun z => ((t, z) : ℝ × V)) W :=
        contDiffOn_const.prodMk contDiffOn_id
      have h2' : ContDiffOn ℝ ∞ (Function.uncurry Φ ∘ fun z => (t, z)) W :=
        hΦ_smooth.comp h1 (fun z hz => ⟨ht, hz⟩)
      exact h2'
    have hcont : ContinuousOn (Ψ t) U := by
      have h1 : ContinuousOn (fun p => Φ t (e p)) U :=
        hΦt_cd.continuousOn.comp (continuousOn_extChartAt p₀ |>.mono hU_sub) (fun p hp => hp.2)
      exact (continuousOn_extChartAt_symm p₀).comp h1 (fun p hp => (hΦ_ode (e p) hp.2 t ht).1)
    intro p hp
    have hq_src : Ψ t p ∈ (chartAt V p₀).source := by
      rw [← extChartAt_source IE p₀]
      exact hmaps hp
    have hp_src : p ∈ (chartAt V p₀).source := by
      rw [← extChartAt_source IE p₀]
      exact hp.1
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_of_mem_source hp_src hq_src]
    refine ⟨hcont.continuousAt (hU_open.mem_nhds hp), ?_⟩
    have hcd_at : ContDiffAt ℝ ∞ (fun z => Φ t z) (e p) :=
      hΦt_cd.contDiffAt (hW_open.mem_nhds hp.2)
    refine (hcd_at.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW_open.mem_nhds hp.2] with z hz
    simp only [Function.comp_apply, Ψ]
    have hzs : e.symm z ∈ e.source := e.map_target (hWU hz)
    rw [e.right_inv (hWU hz), e.right_inv (hΦ_ode z hz t ht).1]

private lemma const_isMIntegralCurve_of_zero
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {w : (p : E) → TangentSpace 𝓘(ℝ, V) p}
    {p : E} (hp : w p = 0) :
    IsMIntegralCurve (fun _ : ℝ => p) w := by
  intro t
  show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun _ : ℝ => p) t ((1 : ℝ →L[ℝ] ℝ).smulRight (w p))
  rw [hp, ContinuousLinearMap.smulRight_zero]
  exact hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) p t

private lemma proj_flow_affine
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ} (hπ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π)
    {w : (p : E) → TangentSpace 𝓘(ℝ, V) p}
    (hw_lift : ∀ p : E, π p ∈ Set.Ioo (-1 : ℝ) 2 → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π p (w p) = 1)
    {γ : ℝ → E} (hγ : IsMIntegralCurve γ w)
    {c a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b) (hγ0 : π (γ 0) = c)
    (hsub_ioo : ∀ t ∈ Set.Icc a b, c + t ∈ Set.Ioo (-1 : ℝ) 2) :
    ∀ t ∈ Set.Icc a b, π (γ t) = c + t := by
  let S : Set ℝ := {t : ℝ | π (γ t) = c + t}
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hS_closed : IsClosed S :=
    isClosed_eq (hπ.continuous.comp hγ_cont) (continuous_const.add continuous_id)
  have h_loc : ∀ t₀ ∈ Set.Icc a b ∩ S, ∃ δ > 0, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), t ∈ S := by
    rintro t₀ ⟨ht₀_icc, ht₀_S⟩
    have ht₀_ioo : π (γ t₀) ∈ Set.Ioo (-1 : ℝ) 2 := by
      rw [ht₀_S]
      exact hsub_ioo t₀ ht₀_icc
    have hnhds : (fun t => π (γ t)) ⁻¹' Set.Ioo (-1 : ℝ) 2 ∈ 𝓝 t₀ :=
      (hπ.continuous.comp hγ_cont).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht₀_ioo)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hderiv_on : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        DifferentiableAt ℝ (fun s : ℝ => π (γ s) - (c + s)) u ∧
        fderiv ℝ (fun s : ℝ => π (γ s) - (c + s)) u = 0 := by
      intro u hu
      have hu_ball : u ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hu_ioo : π (γ u) ∈ Set.Ioo (-1 : ℝ) 2 := hball hu_ball
      have hcomp :=
        ((hπ (γ u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u (hγ u)
      let L : ℝ →L[ℝ] ℝ :=
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (w (γ u)))
      have hf1 : HasFDerivAt (fun s : ℝ => π (γ s)) L u := hcomp.hasFDerivAt
      have hf2 : HasFDerivAt (fun s : ℝ => c + s) (ContinuousLinearMap.id ℝ ℝ) u :=
        (hasFDerivAt_id u).const_add c
      have hdiff : DifferentiableAt ℝ (fun s : ℝ => π (γ s) - (c + s)) u :=
        hf1.differentiableAt.sub hf2.differentiableAt
      refine ⟨hdiff, ?_⟩
      have hsub_fd : HasFDerivAt (fun s : ℝ => π (γ s) - (c + s))
          (L - ContinuousLinearMap.id ℝ ℝ) u :=
        hf1.sub hf2
      rw [hsub_fd.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      have hLv : L v = v := by
        change ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)) (v • w (γ u)) : ℝ) = v
        have hsmul : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)) (v • w (γ u)) =
            v • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)) (w (γ u)) :=
          map_smul _ _ _
        rw [hsmul, hw_lift (γ u) hu_ioo]
        exact mul_one v
      show L v - v = 0
      rw [hLv, sub_self]
    have hconst : (π (γ t) - (c + t)) = (π (γ t₀) - (c + t₀)) := by
      have hconv : Convex ℝ (Set.Ioo (t₀ - δ) (t₀ + δ)) := convex_Ioo _ _
      exact hconv.is_const_of_fderivWithin_eq_zero
        (fun u hu => (hderiv_on u hu).1.differentiableWithinAt)
        (fun u hu => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hu]
          exact (hderiv_on u hu).2)
        ht ⟨by linarith, by linarith⟩
    have ht₀_zero : π (γ t₀) - (c + t₀) = 0 := sub_eq_zero.mpr ht₀_S
    exact sub_eq_zero.mp (hconst.trans ht₀_zero)
  have hsub : Set.Icc a b ⊆ S := by
    have hconn : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
    have h_open_in : IsOpen {x : Set.Icc a b | (x : ℝ) ∈ S} := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨δ, hδ, hδS⟩ := h_loc x.1 ⟨x.2, hx⟩
      refine ⟨(Subtype.val : Set.Icc a b → ℝ) ⁻¹' Set.Ioo (x.1 - δ) (x.1 + δ),
        fun y hy => hδS y.1 hy, isOpen_Ioo.preimage continuous_subtype_val,
        ⟨by linarith, by linarith⟩⟩
    have h_closed_in : IsClosed {x : Set.Icc a b | (x : ℝ) ∈ S} :=
      hS_closed.preimage continuous_subtype_val
    have hclopen : IsClopen {x : Set.Icc a b | (x : ℝ) ∈ S} := ⟨h_closed_in, h_open_in⟩
    have : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace hconn
    have hne : ({x : Set.Icc a b | (x : ℝ) ∈ S}).Nonempty :=
      ⟨⟨0, h0⟩, by simp [S, hγ0]⟩
    have huniv := hclopen.eq_univ hne
    intro t ht
    have : (⟨t, ht⟩ : Set.Icc a b) ∈ Set.univ := trivial
    rw [← huniv] at this
    exact this
  exact fun t ht => hsub ht

private lemma contMDiff_fiber_induced
    {X Y : ClosedComplexManifold.{0} 2}
    {E : Type 0} [TopologicalSpace E] [T2Space E]
    [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ} {t₀ : ℝ}
    {ι₀ : X.carrier → E} {ι₁ : Y.carrier → E}
    (hι₀_range : Set.range ι₀ = π ⁻¹' {t₀})
    (hι₁_inj : Function.Injective ι₁)
    (hι₁_cont : Continuous ι₁)
    (hι₀_slice : ∀ x : X.carrier,
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ComplexCoordinates 2) ∞ X.carrier,
        ι₀ x ∈ φ.source ∧ x ∈ ψ.source ∧
        (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι₀ x' ∈ φ.source ∧ (φ (ι₀ x')).2 = ψ x'))
    (hι₁_slice : ∀ y : Y.carrier,
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ComplexCoordinates 2) ∞ Y.carrier,
        ι₁ y ∈ φ.source ∧ y ∈ ψ.source ∧
        (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ y' ∈ ψ.source, ι₁ y' ∈ φ.source ∧ (φ (ι₁ y')).2 = ψ y'))
    {F : E → E} (hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ F)
    {g : X.carrier → Y.carrier} (hg : ∀ x : X.carrier, ι₁ (g x) = F (ι₀ x)) :
    ContMDiff 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ g := by
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 2) ∞ X.carrier :=
    closedComplexManifold_isManifoldReal X
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 2) ∞ Y.carrier :=
    closedComplexManifold_isManifoldReal Y
  have hπ_eq : ∀ x' : X.carrier, π (ι₀ x') = t₀ := fun x' => by
    have hmem : ι₀ x' ∈ π ⁻¹' {t₀} := hι₀_range ▸ Set.mem_range_self x'
    exact hmem
  have hι₁_ind : Topology.IsInducing ι₁ :=
    (hι₁_cont.isClosedEmbedding hι₁_inj).isInducing
  have hg_cont : Continuous g := by
    rw [hι₁_ind.continuous_iff]
    have hcomp : ι₁ ∘ g = F ∘ ι₀ := funext hg
    rw [hcomp]
    refine hF.continuous.comp (continuous_iff_continuousAt.mpr fun x => ?_)
    obtain ⟨φ, _, ψ, _, hxφ, hxψ, hφπ, hψeq⟩ := hι₀_slice x
    have hlocal : ∀ x' ∈ ψ.source, ι₀ x' = φ.symm (t₀, ψ x') := by
      intro x' hx'
      have hmem : ι₀ x' ∈ φ.source := (hψeq x' hx').1
      have hpair : φ (ι₀ x') = (t₀, ψ x') :=
        Prod.ext ((hφπ (ι₀ x') hmem).trans (hπ_eq x')) (hψeq x' hx').2
      rw [← hpair, φ.left_inv hmem]
    have hcont_rhs : ContinuousAt (fun x' => φ.symm (t₀, ψ x')) x := by
      have hpair : (t₀, ψ x) ∈ φ.target := by
        have heq : φ (ι₀ x) = (t₀, ψ x) :=
          Prod.ext ((hφπ (ι₀ x) hxφ).trans (hπ_eq x)) (hψeq x hxψ).2
        rw [← heq]
        exact φ.map_source hxφ
      have hpair_cont : ContinuousAt (fun x' => (t₀, ψ x')) x :=
        continuousAt_const.prodMk (ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds hxψ))
      have hsymm_cont : ContinuousAt φ.symm (t₀, ψ x) :=
        φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hpair)
      exact ContinuousAt.comp (g := φ.symm) (f := fun x' => (t₀, ψ x')) hsymm_cont hpair_cont
    exact hcont_rhs.congr (Filter.eventually_of_mem (ψ.open_source.mem_nhds hxψ) fun x' hx' =>
      (hlocal x' hx').symm)
  intro x
  obtain ⟨φ₀, hφ₀_mem, ψ₀, hψ₀_mem, hxφ₀, hxψ₀, hφ₀π, hψ₀eq⟩ := hι₀_slice x
  obtain ⟨φ₁, hφ₁_mem, ψ₁, hψ₁_mem, hyφ₁, hyψ₁, _, hψ₁eq⟩ := hι₁_slice (g x)
  have h1 : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, V) ∞
      (fun z : ComplexCoordinates 2 => ((t₀, z) : V)) (ψ₀ x) :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hpair_x : φ₀ (ι₀ x) = (t₀, ψ₀ x) :=
    Prod.ext ((hφ₀π (ι₀ x) hxφ₀).trans (hπ_eq x)) (hψ₀eq x hxψ₀).2
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ₀.symm (t₀, ψ₀ x) := by
    rw [← hpair_x]
    exact contMDiffAt_symm_of_mem_maximalAtlas hφ₀_mem (φ₀.map_source hxφ₀)
  have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ F (ι₀ x) := hF (ι₀ x)
  have h4 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ₁ (F (ι₀ x)) := by
    rw [← hg x]
    exact contMDiffAt_of_mem_maximalAtlas hφ₁_mem hyφ₁
  have h5 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ComplexCoordinates 2) ∞ Prod.snd (φ₁ (F (ι₀ x))) :=
    contDiffAt_snd.contMDiffAt
  have hpair0 : φ₀.symm (t₀, ψ₀ x) = ι₀ x := by
    rw [← hpair_x, φ₀.left_inv hxφ₀]
  have hcomp_cmd : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞
      (fun z => (φ₁ (F (φ₀.symm (t₀, z)))).2) (ψ₀ x) := by
    have h23 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (F ∘ φ₀.symm) (t₀, ψ₀ x) :=
      (hpair0.symm ▸ h3).comp (t₀, ψ₀ x) h2
    have h234 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (φ₁ ∘ F ∘ φ₀.symm) (t₀, ψ₀ x) :=
      (hpair0.symm ▸ h4).comp (t₀, ψ₀ x) h23
    have h2345 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ComplexCoordinates 2) ∞
        (Prod.snd ∘ φ₁ ∘ F ∘ φ₀.symm) (t₀, ψ₀ x) :=
      (hpair0.symm ▸ h5).comp (t₀, ψ₀ x) h234
    exact h2345.comp (ψ₀ x) h1
  have hψ₀_cmd : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ ψ₀ x :=
    contMDiffAt_of_mem_maximalAtlas hψ₀_mem hxψ₀
  have hψ₁_symm : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞
      ψ₁.symm (ψ₁ (g x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hψ₁_mem (ψ₁.map_source hyψ₁)
  have hval : (φ₁ (F (φ₀.symm (t₀, ψ₀ x)))).2 = ψ₁ (g x) := by
    rw [hpair0, ← hg x]
    exact (hψ₁eq (g x) hyψ₁).2
  have hfull : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞
      (fun x' => ψ₁.symm (φ₁ (F (φ₀.symm (t₀, ψ₀ x')))).2) x :=
    (hval.symm ▸ hψ₁_symm).comp x (hcomp_cmd.comp x hψ₀_cmd)
  refine hfull.congr_of_eventuallyEq ?_
  have hnhds1 : ψ₀.source ∈ 𝓝 x := ψ₀.open_source.mem_nhds hxψ₀
  have hnhds2 : g ⁻¹' ψ₁.source ∈ 𝓝 x :=
    hg_cont.continuousAt.preimage_mem_nhds (ψ₁.open_source.mem_nhds hyψ₁)
  filter_upwards [hnhds1, hnhds2] with x' hx'0 hx'1
  have hpair' : φ₀ (ι₀ x') = (t₀, ψ₀ x') :=
    Prod.ext ((hφ₀π (ι₀ x') (hψ₀eq x' hx'0).1).trans (hπ_eq x')) (hψ₀eq x' hx'0).2
  have hsymm' : φ₀.symm (t₀, ψ₀ x') = ι₀ x' := by
    rw [← hpair', φ₀.left_inv (hψ₀eq x' hx'0).1]
  rw [hsymm', ← hg x', (hψ₁eq (g x') hx'1).2, ψ₁.left_inv hx'1]

end Helpers

theorem main : H1 → H2 → OMA.R_mo_373510_R1_H2_R1.H1 := by
  classical
  intro h1 h2 X Y hstep
  rcases hstep with
    ⟨E, hTop, hT2, hSC, hChart, hMan, π, ι₀, ι₁, hproper, hsub,
      ⟨hι₀_inj, hι₀_range, hι₀_smooth, hι₀_slice⟩,
      ⟨hι₁_inj, hι₁_range, hι₁_smooth, hι₁_slice⟩⟩
  let _ : TopologicalSpace E := hTop
  have _ : T2Space E := hT2
  have _ : SecondCountableTopology E := hSC
  let _ : ChartedSpace V E := hChart
  have _ : IsManifold 𝓘(ℝ, V) ∞ E := hMan
  obtain ⟨w, K, hw_smooth, hK_compact, hw_zero, hw_lift⟩ := h1 E π hproper hsub
  have hw1 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1
      (fun p => (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, V) E)) :=
    hw_smooth.of_le (by simp)
  have hπ_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π := contMDiff_proj_of_submersion hsub
  have hloc : ∀ p₀ : E, ∃ (U : Set E) (ε : ℝ) (Ψ : ℝ → E → E),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧
      (∀ p ∈ U, Ψ 0 p = p ∧ IsMIntegralCurveOn (fun t => Ψ t p) w (Set.Ioo (-ε) ε)) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Ψ t) U) :=
    fun p₀ => local_smooth_flow_of_H2 h2 hw_smooth p₀
  choose U_of ε_of Ψ_of hU_open hpU hε_pos hΨ_ic hΨ_smooth using hloc
  obtain ⟨F, hKF⟩ := hK_compact.elim_finite_subcover U_of hU_open fun p _ =>
    Set.mem_iUnion.mpr ⟨p, hpU p⟩
  let δ : ℝ := F.fold min (1 : ℝ) ε_of
  have hδ_pos : 0 < δ := by
    have : ∀ (S : Finset E), 0 < S.fold min (1 : ℝ) ε_of := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact lt_min (hε_pos a) ih
    exact this F
  have hδ_le : ∀ a ∈ F, δ ≤ ε_of a := by
    intro a ha
    have : ∀ (S : Finset E), a ∈ S → S.fold min (1 : ℝ) ε_of ≤ ε_of a := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact False.elim (Finset.notMem_empty a hS)
      | insert b s hb ih =>
        rw [Finset.fold_insert hb]
        rcases Finset.mem_insert.mp hS with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact this F ha
  have hunif : ∀ p : E, ∃ γ : ℝ → E, γ 0 = p ∧ IsMIntegralCurveOn γ w (Set.Ioo (-δ) δ) := by
    intro p
    by_cases hpK : p ∈ K
    · obtain ⟨a, haF, hpa⟩ := Set.mem_iUnion₂.mp (hKF hpK)
      refine ⟨fun t => Ψ_of a t p, (hΨ_ic a p hpa).1, ?_⟩
      have hle := hδ_le a haF
      exact (hΨ_ic a p hpa).2.mono (Set.Ioo_subset_Ioo (neg_le_neg hle) hle)
    · exact ⟨fun _ => p, rfl, (const_isMIntegralCurve_of_zero (hw_zero p hpK)).isMIntegralCurveOn _⟩
  have hglobal : ∀ p : E, ∃ γ : ℝ → E, γ 0 = p ∧ IsMIntegralCurve γ w :=
    fun p => exists_isMIntegralCurve_of_isMIntegralCurveOn hw1 hδ_pos hunif p
  choose γ_of hγ0 hγ_ic using hglobal
  let flow : ℝ → E → E := fun t p => γ_of p t
  have hflow0 : ∀ p, flow 0 p = p := hγ0
  have hflow_add : ∀ t s p, flow (t + s) p = flow t (flow s p) := by
    intro t s p
    have h1' : IsMIntegralCurve (fun u => flow (u + s) p) w := (hγ_ic p).comp_add s
    have h2' : IsMIntegralCurve (fun u => flow u (flow s p)) w := hγ_ic (flow s p)
    have h0' : (fun u => flow (u + s) p) 0 = (fun u => flow u (flow s p)) 0 := by
      simp [flow, hγ0]
    exact congr_fun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hw1 h1' h2' h0') t
  have hflow_small_smooth : ∀ t ∈ Set.Ioo (-δ) δ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow t) := by
    intro t ht p
    by_cases hpK : p ∈ K
    · obtain ⟨a, haF, hpa⟩ := Set.mem_iUnion₂.mp (hKF hpK)
      have hle := hδ_le a haF
      have ht_a : t ∈ Set.Ioo (-(ε_of a)) (ε_of a) :=
        Set.Ioo_subset_Ioo (neg_le_neg hle) hle ht
      have hcmd_a : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Ψ_of a t) p :=
        (hΨ_smooth a t ht_a).contMDiffAt ((hU_open a).mem_nhds hpa)
      refine hcmd_a.congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds hpa] with q hq
      have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
        (t₀ := (0 : ℝ)) ⟨neg_lt_zero.mpr (hε_pos a), hε_pos a⟩ hw1
        ((hγ_ic q).isMIntegralCurveOn _) (hΨ_ic a q hq).2
        (by rw [hγ0 q, (hΨ_ic a q hq).1]) ht_a
      exact heq
    · have hKc_open : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKc_open.mem_nhds hpK] with q hq
      have hconst := const_isMIntegralCurve_of_zero (hw_zero q hq)
      exact congr_fun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
        hw1 (hγ_ic q) hconst (hγ0 q)) t
  have hflow_iter : ∀ (n : ℕ) (s : ℝ) (p : E), flow ((n : ℝ) * s) p = (flow s)^[n] p := by
    intro n s
    induction n with
    | zero =>
      intro p
      simp [hflow0]
    | succ k ih =>
      intro p
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, hflow_add, ih, Function.iterate_succ_apply']
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hδ_pos) hN
  have hs_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  have hflow1_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow 1) := by
    have hstep_s : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow (1 / (N : ℝ))) :=
      hflow_small_smooth (1 / (N : ℝ)) ⟨by linarith [one_div_pos.mpr hN_pos], hs_lt⟩
    have heq : flow 1 = (flow (1 / (N : ℝ)))^[N] := by
      funext p
      have h1N : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hN_pos)
      calc flow 1 p = flow ((N : ℝ) * (1 / (N : ℝ))) p := by rw [h1N]
        _ = (flow (1 / (N : ℝ)))^[N] p := hflow_iter N (1 / (N : ℝ)) p
    rw [heq]
    exact hstep_s.iterate N
  have hflowm1_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow (-1)) := by
    have hstep_s : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow (-(1 / (N : ℝ)))) :=
      hflow_small_smooth (-(1 / (N : ℝ))) ⟨by linarith, by linarith [one_div_pos.mpr hN_pos]⟩
    have heq : flow (-1) = (flow (-(1 / (N : ℝ))))^[N] := by
      funext p
      have h1N : (N : ℝ) * (-(1 / (N : ℝ))) = -1 := by
        rw [mul_neg, mul_one_div_cancel (ne_of_gt hN_pos)]
      calc flow (-1) p = flow ((N : ℝ) * (-(1 / (N : ℝ)))) p := by rw [h1N]
        _ = (flow (-(1 / (N : ℝ))))^[N] p := hflow_iter N (-(1 / (N : ℝ))) p
    rw [heq]
    exact hstep_s.iterate N
  have hto_ex : ∀ x : X.carrier, ∃ y : Y.carrier, ι₁ y = flow 1 (ι₀ x) := by
    intro x
    have hπ0 : π (ι₀ x) = 0 := by
      have hmem : ι₀ x ∈ π ⁻¹' {0} := hι₀_range ▸ Set.mem_range_self x
      exact hmem
    have hπ1 : π (flow 1 (ι₀ x)) = 1 := by
      have := proj_flow_affine hπ_smooth hw_lift (hγ_ic (ι₀ x))
        (c := 0) (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ (by simpa [hγ0] using hπ0)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        1 ⟨zero_le_one, le_rfl⟩
      linarith
    have hmem : flow 1 (ι₀ x) ∈ Set.range ι₁ := by
      rw [hι₁_range]
      exact hπ1
    exact hmem
  have hinv_ex : ∀ y : Y.carrier, ∃ x : X.carrier, ι₀ x = flow (-1) (ι₁ y) := by
    intro y
    have hπ1 : π (ι₁ y) = 1 := by
      have hmem : ι₁ y ∈ π ⁻¹' {1} := hι₁_range ▸ Set.mem_range_self y
      exact hmem
    have hπ0 : π (flow (-1) (ι₁ y)) = 0 := by
      have := proj_flow_affine hπ_smooth hw_lift (hγ_ic (ι₁ y))
        (c := 1) (a := -1) (b := 0) ⟨by norm_num, le_rfl⟩ (by simpa [hγ0] using hπ1)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (-1) ⟨le_rfl, by norm_num⟩
      linarith
    have hmem : flow (-1) (ι₁ y) ∈ Set.range ι₀ := by
      rw [hι₀_range]
      exact hπ0
    exact hmem
  choose g hg using hto_ex
  choose ginv hginv using hinv_ex
  have hleft : Function.LeftInverse ginv g := by
    intro x
    apply hι₀_inj
    rw [hginv (g x), hg x, ← hflow_add]
    simp [hflow0]
  have hright : Function.RightInverse ginv g := by
    intro y
    apply hι₁_inj
    rw [hg (ginv y), hginv y, ← hflow_add]
    simp [hflow0]
  have hg_smooth : ContMDiff 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ g :=
    contMDiff_fiber_induced hι₀_range hι₁_inj hι₁_smooth.continuous
      hι₀_slice hι₁_slice hflow1_smooth hg
  have hginv_smooth : ContMDiff 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ ginv :=
    contMDiff_fiber_induced hι₁_range hι₀_inj hι₀_smooth.continuous
      hι₁_slice hι₀_slice hflowm1_smooth hginv
  exact ⟨{ toEquiv := ⟨g, ginv, hleft, hright⟩
           contMDiff_toFun := hg_smooth
           contMDiff_invFun := hginv_smooth }⟩

end OMA.R_mo_373510_R1_H2_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

/-!
# Proof of Smooth Compactly-Supported Horizontal Lift (`mo-373510.R1.H2.R1.H1.R1.H1`)

Given a Hausdorff, second-countable smooth manifold `E` modeled on `ℝ × ComplexCoordinates 2`
and a proper smooth submersion `π : E → ℝ`, we construct a smooth vector field `w` on `E`
vanishing outside the compact set `K = π ⁻¹' [-2, 3]` such that `mfderiv π p (w p) = 1`
for every `p` with `π p ∈ (-1, 2)`:

1. Locally in each submersion chart `φ`, the pushforward of `(1, 0)` along `φ.symm` is a
   smooth local vector field `s_loc` satisfying `mfderiv π q (s_loc q) = 1`.
2. Since `{v | mfderiv π q v = 1}` is convex in every tangent space, Mathlib's
   `exists_contMDiffSection_forall_mem_convex_of_local` glues these local lifts via a
   smooth partition of unity into a global smooth horizontal vector field `v`.
3. Multiplying `v` by `χ ∘ π`, where `χ : ℝ → ℝ` is a smooth bump function equal to `1`
   on `[-1, 2]` and `0` outside `(-2, 3)`, yields the desired compactly-supported lift `w`.
-/

namespace OMA.P_mo_373510_R1_H2_R1_H1_R1_H1

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology

private abbrev V := ℝ × ComplexCoordinates 2

private lemma contMDiff_proj_of_submersion
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ}
    (hsub : ∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π := by
  intro p
  obtain ⟨φ, hφ_mem, hp_src, hφ_eq⟩ := hsub p
  have hφ_cmd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ p :=
    contMDiffAt_of_mem_maximalAtlas hφ_mem hp_src
  have hfst : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q).1) p :=
    contDiffAt_fst.contMDiffAt.comp p hφ_cmd
  refine hfst.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hp_src] with q hq
  exact (hφ_eq q hq).symm

private lemma local_horizontal_lift
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ} (hπ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π)
    {φ : OpenPartialHomeomorph E V} (hφ_mem : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E)
    (hφ_eq : ∀ q ∈ φ.source, (φ q).1 = π q) :
    let v₀ : V := ((1 : ℝ), (0 : ComplexCoordinates 2))
    let s_loc : (q : E) → TangentSpace 𝓘(ℝ, V) q :=
      fun q => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ q) v₀
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun q => (⟨q, s_loc q⟩ : TangentBundle 𝓘(ℝ, V) E)) φ.source ∧
    ∀ q ∈ φ.source, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π q (s_loc q) = 1 := by
  let IE := 𝓘(ℝ, V)
  let v₀ : V := ((1 : ℝ), (0 : ComplexCoordinates 2))
  let s_loc : (q : E) → TangentSpace IE q :=
    fun q => mfderiv IE IE φ.symm (φ q) v₀
  have hlift : ∀ q ∈ φ.source, mfderiv IE 𝓘(ℝ, ℝ) π q (s_loc q) = 1 := by
    intro q hq
    have hq_tgt : φ q ∈ φ.target := φ.map_source hq
    have hφsymm_md : MDifferentiableAt IE IE φ.symm (φ q) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hφ_mem hq_tgt).mdifferentiableAt (by simp)
    have hπ_md : MDifferentiableAt IE 𝓘(ℝ, ℝ) π (φ.symm (φ q)) :=
      (hπ (φ.symm (φ q))).mdifferentiableAt (by simp)
    have hcomp : mfderiv IE 𝓘(ℝ, ℝ) (π ∘ φ.symm) (φ q) =
        (mfderiv IE 𝓘(ℝ, ℝ) π (φ.symm (φ q))).comp (mfderiv IE IE φ.symm (φ q)) :=
      mfderiv_comp (φ q) hπ_md hφsymm_md
    have hev : (π ∘ φ.symm) =ᶠ[𝓝 (φ q)] Prod.fst := by
      filter_upwards [φ.open_target.mem_nhds hq_tgt] with z hz
      simp only [Function.comp_apply]
      rw [← hφ_eq (φ.symm z) (φ.map_target hz), φ.right_inv hz]
    have hfst_mf : mfderiv IE 𝓘(ℝ, ℝ) (π ∘ φ.symm) (φ q) =
        mfderiv IE 𝓘(ℝ, ℝ) Prod.fst (φ q) :=
      hev.mfderiv_eq
    have hfst_eval : mfderiv IE 𝓘(ℝ, ℝ) Prod.fst (φ q) v₀ = (1 : ℝ) := by
      have hfd : HasMFDerivAt IE 𝓘(ℝ, ℝ) Prod.fst (φ q) (ContinuousLinearMap.fst ℝ ℝ (ComplexCoordinates 2)) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ComplexCoordinates 2) (p := φ q)).hasMFDerivAt
      rw [hfd.mfderiv]
      rfl
    have heval : mfderiv IE 𝓘(ℝ, ℝ) (π ∘ φ.symm) (φ q) v₀ =
        mfderiv IE 𝓘(ℝ, ℝ) π (φ.symm (φ q)) (s_loc q) :=
      congr_arg (fun L => L v₀) hcomp
    have hq_inv : φ.symm (φ q) = q := φ.left_inv hq
    rw [hq_inv] at heval
    rw [← heval, hfst_mf]
    exact hfst_eval
  refine ⟨?_, hlift⟩
  intro q₀ hq₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := extChartAt IE q₀
  have hq₀_src : q₀ ∈ (chartAt V q₀).source := mem_chart_source V q₀
  have hsq₀_src : (⟨q₀, s_loc q₀⟩ : TangentBundle IE E) ∈
      (chartAt (ModelProd V V) (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)).source :=
    mem_chart_source _ _
  have hU_open : IsOpen (e.source ∩ φ.source) :=
    (isOpen_extChartAt_source q₀).inter φ.open_source
  have hq₀U : q₀ ∈ e.source ∩ φ.source := ⟨mem_extChartAt_source q₀, hq₀⟩
  have hW_open : IsOpen (e.target ∩ e.symm ⁻¹' φ.source) :=
    (continuousOn_extChartAt_symm q₀).isOpen_inter_preimage (isOpen_extChartAt_target q₀) φ.open_source
  have hq₀W : e q₀ ∈ e.target ∩ e.symm ⁻¹' φ.source := by
    refine ⟨mem_extChartAt_target q₀, ?_⟩
    simpa [e.left_inv (mem_extChartAt_source q₀)] using hq₀
  have htr1 : ContDiffAt ℝ ∞ (e ∘ φ.symm) (φ q₀) := by
    have h1 : ContMDiffAt IE IE ∞ φ.symm (φ q₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hq₀)
    have h2 : ContMDiffAt IE IE ∞ e (φ.symm (φ q₀)) := by
      rw [φ.left_inv hq₀]
      exact contMDiffAt_extChartAt
    have h3 : ContMDiffAt IE IE ∞ (e ∘ φ.symm) (φ q₀) := h2.comp (φ q₀) h1
    exact h3.contDiffAt
  have htr2 : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e q₀) := by
    have h1 : ContMDiffAt IE IE ∞ e.symm (e q₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q₀)
        ((chartAt V q₀).map_source (mem_chart_source V q₀))
    have h2 : ContMDiffAt IE IE ∞ φ (e.symm (e q₀)) := by
      rw [e.left_inv (mem_extChartAt_source q₀)]
      exact contMDiffAt_of_mem_maximalAtlas hφ_mem hq₀
    have h3 : ContMDiffAt IE IE ∞ (φ ∘ e.symm) (e q₀) := h2.comp (e q₀) h1
    exact h3.contDiffAt
  have hderiv_cd : ContDiffAt ℝ ∞ (fun w : V => fderiv ℝ (e ∘ φ.symm) w v₀) (φ q₀) := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ φ.symm)) (φ q₀) :=
      htr1.fderiv_right (m := ∞) (by simp)
    exact ((ContinuousLinearMap.apply ℝ V v₀).contDiff.contDiffAt).comp (φ q₀) hfd
  have hcomp_cd : ContDiffAt ℝ ∞ (fun z : V => fderiv ℝ (e ∘ φ.symm) (φ (e.symm z)) v₀) (e q₀) := by
    have hval : (φ ∘ e.symm) (e q₀) = φ q₀ := by
      simp [e.left_inv (mem_extChartAt_source q₀)]
    exact (hval ▸ hderiv_cd).comp (e q₀) htr2
  have hsec_eq : ∀ z ∈ e.target ∩ e.symm ⁻¹' φ.source,
      (extChartAt IE.tangent (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)
        (⟨e.symm z, s_loc (e.symm z)⟩ : TangentBundle IE E)) =
      (z, fderiv ℝ (e ∘ φ.symm) (φ (e.symm z)) v₀) := by
    intro z hz
    have hx_e : e.symm z ∈ e.source := e.map_target hz.1
    have hx_φ : e.symm z ∈ φ.source := hz.2
    let x : E := e.symm z
    have hx_self : x ∈ (extChartAt IE x).source := mem_extChartAt_source x
    refine Prod.ext (e.right_inv hz.1) ?_
    change tangentCoordChange IE x q₀ x (s_loc x) = fderiv ℝ (e ∘ φ.symm) (φ x) v₀
    have hφs_md : MDifferentiableAt IE IE φ.symm (φ x) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hx_φ)).mdifferentiableAt (by simp)
    have hx_e_chart : x ∈ (chartAt V q₀).source := by
      rw [← extChartAt_source IE q₀]
      exact hx_e
    have he_md : MDifferentiableAt IE IE e x :=
      (contMDiffAt_extChartAt' (I := IE) (n := ∞) hx_e_chart).mdifferentiableAt (by simp)
    have he_mf : mfderiv IE IE e x = tangentCoordChange IE x q₀ x := by
      have hfd : HasFDerivWithinAt (e ∘ (extChartAt IE x).symm)
          (tangentCoordChange IE x q₀ x) (Set.range IE) (extChartAt IE x x) :=
        hasFDerivWithinAt_tangentCoordChange (I := IE) (x := x) (y := q₀) (z := x) ⟨hx_self, hx_e⟩
      have hmf : HasMFDerivAt IE IE e x (tangentCoordChange IE x q₀ x) :=
        ⟨continuousAt_extChartAt' hx_e, hfd⟩
      exact hmf.mfderiv
    have hcomp_mf : mfderiv IE IE (e ∘ φ.symm) (φ x) =
        (mfderiv IE IE e (φ.symm (φ x))).comp (mfderiv IE IE φ.symm (φ x)) :=
      mfderiv_comp (φ x) (by rw [φ.left_inv hx_φ]; exact he_md) hφs_md
    have heval : mfderiv IE IE (e ∘ φ.symm) (φ x) v₀ =
        mfderiv IE IE e (φ.symm (φ x)) (s_loc x) :=
      congr_arg (fun L => L v₀) hcomp_mf
    have hfx : φ.symm (φ x) = x := φ.left_inv hx_φ
    rw [hfx] at heval
    have heval3 : mfderiv IE IE e x (s_loc x) = tangentCoordChange IE x q₀ x (s_loc x) :=
      congr_arg (fun L => L (s_loc x)) he_mf
    rw [← heval3, ← heval, mfderiv_eq_fderiv]
    rfl
  have hchart_cd : ContDiffAt ℝ ∞
      (extChartAt IE.tangent (⟨q₀, s_loc q₀⟩ : TangentBundle IE E) ∘
        (fun q => (⟨q, s_loc q⟩ : TangentBundle IE E)) ∘ e.symm) (e q₀) := by
    have hpair : ContDiffAt ℝ ∞
        (fun z : V => (z, fderiv ℝ (e ∘ φ.symm) (φ (e.symm z)) v₀)) (e q₀) :=
      contDiffAt_id.prodMk hcomp_cd
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [hW_open.mem_nhds hq₀W] with z hz
    exact hsec_eq z hz
  have hcont_at : ContinuousAt (fun q => (⟨q, s_loc q⟩ : TangentBundle IE E)) q₀ := by
    let eT := extChartAt IE.tangent (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)
    have hpt_eq : (e q₀, fderiv ℝ (e ∘ φ.symm) (φ q₀) v₀) =
        eT (⟨q₀, s_loc q₀⟩ : TangentBundle IE E) := by
      have h := hsec_eq (e q₀) hq₀W
      rw [e.left_inv (mem_extChartAt_source q₀)] at h
      exact h.symm
    have hpt : (e q₀, fderiv ℝ (e ∘ φ.symm) (φ q₀) v₀) ∈ eT.target := by
      rw [hpt_eq]
      exact mem_extChartAt_target (I := IE.tangent) (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)
    have h1 : ContinuousAt (fun q => eT.symm (e q, fderiv ℝ (e ∘ φ.symm) (φ q) v₀)) q₀ := by
      have hsymm_c : ContinuousAt eT.symm (e q₀, fderiv ℝ (e ∘ φ.symm) (φ q₀) v₀) :=
        continuousAt_extChartAt_symm'' hpt
      have hsnd_c : ContinuousAt (fun q => fderiv ℝ (e ∘ φ.symm) (φ q) v₀) q₀ :=
        ContinuousAt.comp (g := fun w : V => fderiv ℝ (e ∘ φ.symm) w v₀) (f := φ)
          hderiv_cd.continuousAt (φ.continuousOn.continuousAt (φ.open_source.mem_nhds hq₀))
      have hpair_c : ContinuousAt (fun q => (e q, fderiv ℝ (e ∘ φ.symm) (φ q) v₀)) q₀ :=
        (continuousAt_extChartAt q₀).prodMk hsnd_c
      exact ContinuousAt.comp (g := eT.symm)
        (f := fun q => (e q, fderiv ℝ (e ∘ φ.symm) (φ q) v₀)) hsymm_c hpair_c
    refine h1.congr ?_
    filter_upwards [hU_open.mem_nhds hq₀U] with q hq
    have hqW : e q ∈ e.target ∩ e.symm ⁻¹' φ.source := by
      refine ⟨e.map_source hq.1, ?_⟩
      simpa [e.left_inv hq.1] using hq.2
    have heq := hsec_eq (e q) hqW
    rw [e.left_inv hq.1] at heq
    rw [← heq]
    have hmemT : (⟨q, s_loc q⟩ : TangentBundle IE E) ∈ eT.source := by
      rw [extChartAt_source]
      have hq_chart : q ∈ (chartAt V q₀).source := by
        rw [← extChartAt_source IE q₀]
        exact hq.1
      simpa [TangentBundle.chartAt, FiberBundle.chartedSpace_chartAt] using hq_chart
    exact eT.left_inv hmemT
  rw [contMDiffAt_iff_of_mem_source hq₀_src hsq₀_src]
  refine ⟨hcont_at, ?_⟩
  have hrange : Set.range IE = Set.univ := Set.range_id
  rw [hrange, contDiffWithinAt_univ]
  exact hchart_cd

lemma solution_aux : OMA.R_mo_373510_R1_H2_R1_H1_R1.H1 := by
  intro E hTop hT2 hSC hChart hMan π hproper hsub
  let IE := 𝓘(ℝ, ℝ × ComplexCoordinates 2)
  have : LocallyCompactSpace E := ChartedSpace.locallyCompactSpace (ℝ × ComplexCoordinates 2) E
  have : SigmaCompactSpace E := inferInstance
  have hπ : ContMDiff IE 𝓘(ℝ, ℝ) ∞ π := contMDiff_proj_of_submersion hsub
  let t : (p : E) → Set (TangentSpace IE p) :=
    fun p => {v : TangentSpace IE p | mfderiv IE 𝓘(ℝ, ℝ) π p v = 1}
  have ht_conv : ∀ p : E, Convex ℝ (t p) := by
    intro p v₁ hv₁ v₂ hv₂ a b _ _ hab
    show mfderiv IE 𝓘(ℝ, ℝ) π p (a • v₁ + b • v₂) = 1
    rw [map_add, map_smul, map_smul, hv₁, hv₂]
    have h1 : a • (1 : ℝ) + b • (1 : ℝ) = a + b := by simp
    exact h1.trans hab
  have hloc : ∀ p₀ : E, ∃ U ∈ 𝓝 p₀, ∃ s_loc : (p : E) → TangentSpace IE p,
      ContMDiffOn IE IE.tangent ∞ (fun p => (⟨p, s_loc p⟩ : TangentBundle IE E)) U ∧
      ∀ q ∈ U, s_loc q ∈ t q := by
    intro p₀
    obtain ⟨φ, hφ_mem, hp₀_src, hφ_eq⟩ := hsub p₀
    obtain ⟨hcmd, hlift⟩ := local_horizontal_lift hπ hφ_mem hφ_eq
    exact ⟨φ.source, φ.open_source.mem_nhds hp₀_src, _, hcmd, hlift⟩
  obtain ⟨v_sec, hv_mem⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := IE) (F_fiber := ℝ × ComplexCoordinates 2) (V := TangentSpace IE)
    (n := (⊤ : ℕ∞)) t ht_conv hloc
  have hdisj : Disjoint (Set.Ioo (-2 : ℝ) 3)ᶜ (Set.Icc (-1 : ℝ) 2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx1 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := (⊤ : ℕ∞)) isOpen_Ioo.isClosed_compl isClosed_Icc hdisj
  let f : E → ℝ := fun p => χ (π p)
  have hf_cmd : ContMDiff IE 𝓘(ℝ, ℝ) ∞ f := χ.contMDiff.comp hπ
  let w : (p : E) → TangentSpace IE p := fun p => f p • v_sec p
  let K : Set E := π ⁻¹' Set.Icc (-2 : ℝ) 3
  refine ⟨w, K, ?_, hproper.isCompact_preimage isCompact_Icc, ?_, ?_⟩
  · exact hf_cmd.smul_section v_sec.contMDiff
  · intro p hpK
    have hnot : π p ∉ Set.Ioo (-2 : ℝ) 3 := fun hioo =>
      hpK ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
    have hf0 : f p = 0 := hχ0 hnot
    simp [w, hf0]
  · intro p hp
    have hmem : π p ∈ Set.Icc (-1 : ℝ) 2 := ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    have hf1 : f p = 1 := hχ1 hmem
    simp only [w, hf1, one_smul]
    exact hv_mem p

end OMA.P_mo_373510_R1_H2_R1_H1_R1_H1

theorem result : OMA.R_mo_373510_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_373510_R1_H2_R1_H1_R1_H1.solution_aux

end Child0

namespace Child1

-- Credit: @bigdegenenergy
-- Smooth local ODE flow proof adapted from Evan Smith (@evnsnclr), mo-301200.lean.

namespace OMA.P_mo_373510_R1_H2_R1_H1_R1_H2

open scoped BigOperators ContDiff Topology
open Set Filter ContinuousLinearMap

variable {K E G : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def postcomp (F : E → G) (hF : Continuous F) (u : C(K, E)) : C(K, G) :=
  (⟨F, hF⟩ : C(E, G)).comp u

private noncomputable def pointwiseApp :
    C(K, E →L[ℝ] G) →L[ℝ] C(K, E) →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(K, E →L[ℝ] G)) (u : C(K, E)) =>
      (⟨fun k => a k (u k), a.continuous.clm_apply u.continuous⟩ : C(K, G)))
      (by intros; ext; simp [add_apply])
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp))
    1 (by
      intro a u
      rw [one_mul]
      change ‖(⟨fun k => a k (u k), _⟩ : C(K, G))‖ ≤ ‖a‖ * ‖u‖
      refine (ContinuousMap.norm_le (⟨fun k => a k (u k),
        a.continuous.clm_apply u.continuous⟩ : C(K, G))
        (mul_nonneg (norm_nonneg a) (norm_nonneg u))).2 fun k => ?_
      exact ((a k).le_opNorm (u k)).trans
        (mul_le_mul (a.norm_coe_le_norm k) (u.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _)))

private theorem postcomp_hasFDerivAt {F : E → G}
    (hF : ContDiff ℝ ∞ F) (u : C(K, E)) :
    HasFDerivAt (postcomp F hF.continuous)
      (pointwiseApp (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := hF.continuous_fderiv (by simp)
  have hcompact : IsCompact (Metric.closedBall (0 : E) (‖u‖ + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hcont.continuousOn) c hc
  refine Filter.mem_of_superset (Metric.ball_mem_nhds u (lt_min hδ zero_lt_one)) ?_
  intro v hv
  have hv' : ‖v - u‖ < min δ 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have hk : ‖v k - u k‖ ≤ ‖v - u‖ := (v - u).norm_coe_le_norm k
  have hu : u k ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [u.norm_coe_le_norm k]
  have hmem : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      z ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z (u k) 0).trans (by
      linarith [show dist (u k) 0 ≤ ‖u‖ by simpa using u.norm_coe_le_norm k,
        hv'.trans_le (min_le_right δ 1)])
  have hdiff : ∀ z : E, HasFDerivAt (fun y => F y - fderiv ℝ F (u k) y)
      (fderiv ℝ F z - fderiv ℝ F (u k)) z := fun z =>
    ((hF.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hbound : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      ‖fderiv ℝ F z - fderiv ℝ F (u k)‖ ≤ c := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hδbound z (hmem z hz) (u k) hu
      ((Metric.mem_closedBall.mp hz).trans_lt (hv'.trans_le (min_le_left δ 1)))).le
  have hm := (convex_closedBall (u k) ‖v - u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hdiff z).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg (v - u)))
    (show v k ∈ Metric.closedBall (u k) ‖v - u‖ by simpa [Metric.mem_closedBall, dist_eq_norm] using hk)
  change ‖F (v k) - F (u k) - fderiv ℝ F (u k) (v k - u k)‖ ≤ c * ‖v - u‖
  rw [map_sub]
  calc
    _ = ‖(F (v k) - fderiv ℝ F (u k) (v k)) -
          (F (u k) - fderiv ℝ F (u k) (u k))‖ := congrArg norm (by abel)
    _ ≤ c * ‖v k - u k‖ := hm
    _ ≤ c * ‖v - u‖ := mul_le_mul_of_nonneg_left hk hc.le

private theorem postcomp_contDiff_nat (n : ℕ) {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (postcomp (K := K) F hF.continuous) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
      (postcomp_hasFDerivAt hF u).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd := fun u : C(K, E) => postcomp_hasFDerivAt hF u
    refine ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (postcomp F hF.continuous) =
        fun u : C(K, E) => pointwiseApp
          (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u) :=
      funext fun u => (hd u).fderiv
    rw [he]
    exact (pointwiseApp (K := K) (E := E) (G := G)).contDiff.comp
      (ih ((contDiff_infty_iff_fderiv.mp hF).2))

private theorem postcomp_contDiff {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (postcomp (K := K) F hF.continuous) :=
  contDiff_infty.mpr fun n => postcomp_contDiff_nat n hF

open MeasureTheory intervalIntegral

private abbrev FlowInterval := Icc (-1 : ℝ) 1

private theorem zero_mem_flowInterval : (0 : ℝ) ∈ FlowInterval := by norm_num [FlowInterval]

private def flowOne : FlowInterval := ⟨1, right_mem_Icc.mpr (by norm_num)⟩

private noncomputable def clampTime : ℝ → FlowInterval := projIcc (-1) 1 (by norm_num)

private theorem clampTime_continuous : Continuous clampTime := continuous_projIcc

private theorem clampTime_apply (s : FlowInterval) : clampTime s = s :=
  projIcc_of_mem (by norm_num) s.property

private theorem uIcc_subset_flowInterval (s : FlowInterval) : uIcc (0 : ℝ) (s : ℝ) ⊆ FlowInterval := by
  apply uIcc_subset_Icc zero_mem_flowInterval s.property

variable [CompleteSpace E]

private noncomputable def pathIntegral :
    C(FlowInterval, E) →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r),
        (differentiable_integral_of_continuous
          (u.continuous.comp clampTime_continuous)).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext s
        exact integral_add ((u.continuous.comp clampTime_continuous).intervalIntegrable _ _)
          ((v.continuous.comp clampTime_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro a u
        ext s
        exact intervalIntegral.integral_smul a (fun r => u (clampTime r)) }
    1 (by
      intro u
      change ‖(⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r), _⟩ : C(FlowInterval, E))‖ ≤ 1 * ‖u‖
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
      change ‖∫ r in 0..(s : ℝ), u (clampTime r)‖ ≤ ‖u‖
      refine (norm_integral_le_of_norm_le_const fun r _ => u.norm_coe_le_norm (clampTime r)).trans ?_
      simp only [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))

private noncomputable def constPath : E →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by
      intro x
      change ‖ContinuousMap.const FlowInterval x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)

private theorem smoothInverseOn {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {a : A} {L : A ≃L[ℝ] B}
    (_hf : ContDiffAt ℝ ∞ f a) (hL : HasFDerivAt f (L : A →L[ℝ] B) a)
    (W : Set A) (hW : IsOpen W) (haW : a ∈ W)
    (hsm : ContDiffOn ℝ ∞ f W)
    (e : OpenPartialHomeomorph A B) (he : (e : A → B) = f) (ha : a ∈ e.source) :
    ∃ T : Set B, IsOpen T ∧ f a ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm T := by
  let R : Set (A →L[ℝ] B) := Set.range ((↑) : (A ≃L[ℝ] B) → A →L[ℝ] B)
  let S := W ∩ (fderiv ℝ f) ⁻¹' R
  have hS : IsOpen S := (hsm.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage
    hW ContinuousLinearEquiv.isOpen
  have haS : a ∈ S := ⟨haW, ⟨L, hL.fderiv.symm⟩⟩
  let T := e.target ∩ e.symm ⁻¹' S
  have hT : IsOpen T := e.continuousOn_symm.isOpen_inter_preimage e.open_target hS
  have haT : f a ∈ T := by
    rw [← he]
    exact ⟨e.map_source ha, by simpa only [mem_preimage, e.left_inv ha] using haS⟩
  refine ⟨T, hT, haT, inter_subset_left, fun y hy => ?_⟩
  have hyW : e.symm y ∈ W := hy.2.1
  obtain ⟨M, hM⟩ := hy.2.2
  have hyS := hsm.contDiffAt (hW.mem_nhds hyW)
  have hyM := (hyS.differentiableAt (by simp)).hasFDerivAt
  rw [← hM] at hyM
  rw [← he] at hyM hyS
  exact (e.contDiffAt_symm hy.1 hyM hyS).contDiffWithinAt

private noncomputable def rescaledPath (u : C(FlowInterval, E)) (r : ℝ) : C(FlowInterval, E) :=
  ⟨fun s => u (clampTime (r * s)), u.continuous.comp
    (clampTime_continuous.comp (continuous_const.mul continuous_subtype_val))⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem norm_rescaledPath_sub_const_le (u : C(FlowInterval, E)) (r : ℝ) (p : E) :
    ‖rescaledPath u r - constPath p‖ ≤ ‖u - constPath p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s =>
    (u - constPath p).norm_coe_le_norm (clampTime (r * s))

private theorem scaledTime_mem {r : ℝ} (hr : |r| ≤ 1) (s : FlowInterval) :
    r * (s : ℝ) ∈ FlowInterval := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul hr (abs_le.mpr s.property) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [FiniteDimensional ℝ E] in
private theorem rescaledPath_eq {F : E → E} (hF : Continuous F) {q : E} {T r : ℝ}
    (u : C(FlowInterval, E)) (hr : |r| ≤ 1)
    (hu : u = constPath q + T • pathIntegral (postcomp F hF u)) :
    rescaledPath u r =
      constPath q + (T * r) • pathIntegral (postcomp F hF (rescaledPath u r)) := by
  ext s
  let s' : FlowInterval := ⟨r * (s : ℝ), scaledTime_mem hr s⟩
  have hcl : clampTime (r * (s : ℝ)) = s' := clampTime_apply s'
  have hEq := congrArg (fun f : C(FlowInterval, E) => f s') hu
  change u s' = q + T • ∫ z in 0..(s' : ℝ), F (u (clampTime z)) at hEq
  change u (clampTime (r * (s : ℝ))) =
    q + (T * r) • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  rw [hcl, hEq, mul_smul]
  congr 2
  change (∫ z in 0..r * (s : ℝ), F (u (clampTime z))) =
    r • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  have hsub :
      (∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))) =
      ∫ z in 0..(s : ℝ), F (u (clampTime (r * z))) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' := uIcc_subset_flowInterval s hz
    change F (u (clampTime (r * (clampTime z : ℝ)))) = F (u (clampTime (r * z)))
    rw [show clampTime z = ⟨z, hz'⟩ from projIcc_of_mem (by norm_num) hz']
  rw [hsub]
  symm
  simpa only [mul_zero] using
    (smul_integral_comp_mul_left (fun z => F (u (clampTime z))) (a := 0) (b := s) r)

private theorem smoothFlowGlobal (F : E → E) (hF : ContDiff ℝ ∞ F) (p : E) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ 0 < ε ∧ ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q, t))) t := by
  let B := C(FlowInterval, E)
  let J : B → B := fun u => pathIntegral (postcomp F hF.continuous u)
  have hJ : ContDiff ℝ ∞ J := (pathIntegral (E := E)).contDiff.comp (postcomp_contDiff hF)
  let f : (E × ℝ) × B → (E × ℝ) × B := fun z =>
    (z.1, z.2 - constPath z.1.1 - z.1.2 • J z.2)
  let b : (E × ℝ) × B := ((p, 0), constPath p)
  let D : E × ℝ →L[ℝ] B := -(constPath.comp (fst ℝ E ℝ) +
    (snd ℝ E ℝ).smulRight (J (constPath p)))
  let L : ((E × ℝ) × B) ≃L[ℝ] ((E × ℝ) × B) :=
    (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _) D
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    fun_prop
  have hL : HasFDerivAt f (L : ((E × ℝ) × B) →L[ℝ] ((E × ℝ) × B)) b := by
    have h₁ := (fst ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have h₂ := (snd ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have hq := (constPath.comp ((fst ℝ E ℝ).comp (fst ℝ (E × ℝ) B))).hasFDerivAt (x := b)
    have ht := ((snd ℝ E ℝ).comp (fst ℝ (E × ℝ) B)).hasFDerivAt (x := b)
    have hJu := ((hJ.differentiable (by simp) (constPath p)).hasFDerivAt).comp b h₂
    have h := h₁.prodMk ((h₂.sub hq).sub (ht.smul hJu))
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · symm
      change y.2 + D y.1 =
        y.2 - constPath y.1.1 -
          ((0 : ℝ) • (fderiv ℝ J (constPath p) y.2) + y.1.2 • J (constPath p))
      simp only [D, neg_apply, add_apply, comp_apply, smulRight_apply,
        zero_smul, zero_add]
      abel
  have hfb : f b = ((p, 0), 0) := by simp [f, b]
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hL (by simp)
  have he : (e : (E × ℝ) × B → (E × ℝ) × B) = f := rfl
  have hb : b ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp)
  obtain ⟨T, hT, hfbT, hTt, heSmooth⟩ :=
    smoothInverseOn hf.contDiffAt hL univ isOpen_univ (mem_univ _) hf.contDiffOn e he hb
  let S := (fun z : E × ℝ => (z, (0 : B))) ⁻¹' T
  let Y : E × ℝ → B := fun z => (e.symm (z, 0)).2
  have hS : IsOpen S := hT.preimage (continuous_id.prodMk continuous_const)
  have hbase : (p, (0 : ℝ)) ∈ S := by simpa only [S, mem_preimage, ← hfb] using hfbT
  have hY : ContDiffOn ℝ ∞ Y S := (contDiff_snd.contDiffOn.comp
    (heSmooth.comp (by fun_prop) fun _ hz => hz) (mapsTo_univ _ _))
  have hYbase : Y (p, 0) = constPath p := by
    change (e.symm ((p, 0), 0)).2 = _
    rw [← hfb, ← he, e.left_inv hb]
  have hgraph : ∀ z ∈ S, (z, Y z) ∈ e.source ∧ f (z, Y z) = (z, (0 : B)) := by
    intro z hz
    have hzT := hTt hz
    have h := e.right_inv hzT
    have hfst : (e.symm (z, 0)).1 = z := congrArg Prod.fst h
    have heq : (z, Y z) = e.symm (z, 0) := Prod.ext hfst.symm rfl
    rw [heq]
    exact ⟨e.map_target hzT, h⟩
  have heqn : ∀ z ∈ S, Y z = constPath z.1 + z.2 • J (Y z) := by
    intro z hz
    have hz' : Y z - constPath z.1 - z.2 • J (Y z) = 0 := congrArg Prod.snd (hgraph z hz).2
    exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub, hz'])
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hb)
  have hclose : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), z ∈ S ∧ dist (Y z) (constPath p) < δ := by
    have hcy := hY.continuousOn.continuousAt (hS.mem_nhds hbase)
    have ht := hcy (Metric.ball_mem_nhds (Y (p, 0)) hδ)
    rw [hYbase] at ht
    filter_upwards [hS.mem_nhds hbase, ht] with z hz1 hz2 using ⟨hz1, hz2⟩
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp hclose
  let R := min ρ δ
  let ε := R / 2
  let P := Metric.ball p R
  have hR : 0 < R := lt_min hρ hδ
  have hε : 0 < ε := half_pos hR
  have hεR : ε < R := half_lt_self hR
  have hparams : ∀ q ∈ P, ∀ t ∈ Metric.ball (0 : ℝ) R,
      (q, t) ∈ S ∧ ‖Y (q, t) - constPath p‖ < δ := by
    intro q hq t ht
    have hball : (q, t) ∈ Metric.ball (p, (0 : ℝ)) R := by
      rw [← ball_prod_same]
      exact ⟨hq, ht⟩
    have hh := hρb (Metric.ball_subset_ball (min_le_left ρ δ) hball)
    exact ⟨hh.1, (dist_eq_norm (Y (q, t)) (constPath p)) ▸ hh.2⟩
  have hts : ∀ t ∈ Ioo (-ε) ε, t ∈ Metric.ball (0 : ℝ) R := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans hεR
  have hεball : ε ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεR
  let Φ : E × ℝ → E := fun z => Y z flowOne
  refine ⟨P, ε, Φ, Metric.isOpen_ball, Metric.mem_ball_self hR, hε, ?_, ?_⟩
  · exact ((ContinuousMap.evalCLM ℝ flowOne (M := E)).contDiff.comp_contDiffOn hY).mono
      (fun z hz => (hparams z.1 hz.1 z.2 (hts z.2 hz.2)).1)
  intro q hq
  have hq0 := heqn (q, 0) (hparams q hq 0 (Metric.mem_ball_self hR)).1
  have hzero : Φ (q, 0) = q := by
    change Y (q, 0) flowOne = q
    have hh : Y (q, 0) = constPath q := hq0.trans (by rw [zero_smul, add_zero])
    exact congrArg (fun v : B => v flowOne) hh
  refine ⟨hzero, fun t ht => ?_⟩
  let u := Y (q, ε)
  have hu := heqn (q, ε) (hparams q hq ε hεball).1
  have heval : ∀ t' ∈ Ioo (-ε) ε, Φ (q, t') = u (clampTime (t' / ε)) := by
    intro t' ht'
    let r := t' / ε
    have hr : |r| ≤ 1 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hrε : ε * r = t' := by
      dsimp [r]
      field_simp
    have hres := rescaledPath_eq hF.continuous u hr hu
    rw [hrε] at hres
    have hz : (q, t') ∈ S := (hparams q hq t' (hts t' ht')).1
    have hsrc : ((q, t'), rescaledPath u r) ∈ e.source := by
      apply hδb
      change ((q, t'), rescaledPath u r) ∈ Metric.ball ((p, (0 : ℝ)), constPath p) δ
      rw [← ball_prod_same]
      refine ⟨?_, ?_⟩
      · apply Metric.ball_subset_ball (min_le_right ρ δ)
        rw [← ball_prod_same]
        exact ⟨hq, hts t' ht'⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_rescaledPath_sub_const_le u r p).trans_lt (hparams q hq ε hεball).2
    have hy : f ((q, t'), rescaledPath u r) = ((q, t'), 0) := by
      change ((q, t'), rescaledPath u r - constPath q - t' • J (rescaledPath u r)) = _
      rw [← sub_add_eq_sub_sub, sub_eq_zero.mpr hres]
    have hsame := e.injOn (hgraph (q, t') hz).1 hsrc
      ((hgraph (q, t') hz).2.trans hy.symm)
    change Y (q, t') flowOne = _
    have hss : Y (q, t') = rescaledPath u r := congrArg Prod.snd hsame
    rw [hss]
    change u (clampTime (r * 1)) = u (clampTime r)
    rw [mul_one]
  have hre : ∀ t' ∈ Ioo (-ε) ε,
      Φ (q, t') = q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)) := by
    intro t' ht'
    rw [heval t' ht']
    have hr : t' / ε ∈ FlowInterval := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hv := congrArg (fun U : B => U (clampTime (t' / ε))) hu
    change u (clampTime (t' / ε)) =
      q + ε • ∫ z in 0..(clampTime (t' / ε) : ℝ), F (u (clampTime z)) at hv
    have hcoe : ((clampTime (t' / ε) : FlowInterval) : ℝ) = t' / ε :=
      congrArg Subtype.val (projIcc_of_mem (by norm_num) hr)
    simpa only [hcoe] using hv
  have hc : Continuous (fun z => F (u (clampTime z))) :=
    hF.continuous.comp (u.continuous.comp clampTime_continuous)
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t / ε))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have htdiv : HasDerivAt (fun z : ℝ => z / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have hd : HasDerivAt (fun t' => q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)))
      (ε • ((1 / ε) • F (u (clampTime (t / ε))))) t := by
    exact ((hder.scomp t htdiv).const_smul ε).const_add q
  rw [← heval t ht] at hd
  have hcoef : ε • ((1 / ε) • F (Φ (q, t))) = F (Φ (q, t)) := by
    rw [smul_smul, mul_one_div_cancel hε.ne', one_smul]
  rw [hcoef] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo (-ε) ε, isOpen_Ioo.mem_nhds ht, fun z hz => hre z hz⟩)

theorem smoothFlow {W : Set E} (hW : IsOpen W) {F : E → E}
    (hF : ContDiffOn ℝ ∞ F W) {p : E} (hp : p ∈ W) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ P ⊆ W ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        Φ (q, t) ∈ W ∧ HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q, t))) t := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let φ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let G : E → E := fun x => φ x • F x
  have hg : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · exact φ.contDiffAt.smul (hF.contDiffAt (hW.mem_nhds hx))
    · have ht : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro h
        apply hx
        apply hrW
        have hh := Metric.mem_closedBall.mp h
        exact lt_of_le_of_lt hh (by change r / 2 < r; linarith)
      exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp ht).mono fun y hy => by
          change G y = (0 : E)
          change φ y = 0 at hy
          simp [G, hy])
  obtain ⟨P₀, ε₀, Φ, hP, hpP, hε, hΦ, hflow⟩ := smoothFlowGlobal G hg p
  have hI : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_neg_of_pos hε, hε⟩
  let O := P₀ ×ˢ Ioo (-ε₀) ε₀
  have hO : IsOpen O := hP.prod isOpen_Ioo
  have hpO : (p, (0 : ℝ)) ∈ O := ⟨hpP, hI⟩
  have hcont := hΦ.continuousOn.continuousAt (hO.mem_nhds hpO)
  have hφ : ∀ᶠ q in 𝓝 p, q ∈ W ∧ G q = F q := by
    filter_upwards [hW.mem_nhds hp, φ.eventuallyEq_one] with q hq h
    exact ⟨hq, by change φ q = 1 at h; simp [G, h]⟩
  have hgood : ∀ᶠ z : E × ℝ in 𝓝 (p, (0 : ℝ)),
      z ∈ O ∧ z.1 ∈ W ∧ Φ z ∈ W ∧ G (Φ z) = F (Φ z) := by
    have hφ' : ∀ᶠ y in 𝓝 (Φ (p, 0)), y ∈ W ∧ G y = F y := by
      simpa only [(hflow p hpP).1] using hφ
    filter_upwards [hO.mem_nhds hpO, continuous_fst.continuousAt (hW.mem_nhds hp),
      hcont hφ'] with z hz hzw hy using ⟨hz, hzw, hy⟩
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hgood
  let P := Metric.ball p δ
  have hz : ∀ q ∈ P, ∀ t ∈ Ioo (-δ) δ,
      (q, t) ∈ O ∧ q ∈ W ∧ Φ (q, t) ∈ W ∧ G (Φ (q, t)) = F (Φ (q, t)) := by
    intro q hq t ht
    apply hδb
    rw [← ball_prod_same]
    exact ⟨hq, by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  refine ⟨P, δ, Φ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    fun q hq => (hz q hq 0 h0).2.1, hδ,
    hΦ.mono (fun z hz' => (hz z.1 hz'.1 z.2 hz'.2).1), ?_⟩
  intro q hq
  refine ⟨(hflow q (hz q hq 0 h0).1.1).1, fun t ht => ?_⟩
  obtain ⟨⟨hqP, htI⟩, -, hΦW, hGF⟩ := hz q hq t ht
  exact ⟨hΦW, hGF ▸ (hflow q hqP).2 t htI⟩

end OMA.P_mo_373510_R1_H2_R1_H1_R1_H2

theorem result : OMA.R_mo_373510_R1_H2_R1_H1_R1.H2 := by
  intro f U x₀ hU hx₀ hf
  obtain ⟨W, ε, Φ', hW, hx₀W, hWU, hε, hΦ', hflow⟩ :=
    OMA.P_mo_373510_R1_H2_R1_H1_R1_H2.smoothFlow hU hf hx₀
  refine ⟨W, ε, fun t x => Φ' (x, t), hW, hx₀W, hWU, hε, ?_, ?_, ?_⟩
  · exact hΦ'.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun z hz => ⟨hz.2, hz.1⟩)
  · exact fun x hx => (hflow x hx).1
  · exact fun x hx t ht => (hflow x hx).2 t ht

end Child1

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1.H1 :=
  OMA.R_mo_373510_R1_H2_R1_H1_R1.main Child0.result Child1.result
