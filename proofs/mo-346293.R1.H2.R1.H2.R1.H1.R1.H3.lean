import OMAReductions.R_mo_346293_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H3

open TopologicalSpace Metric Set MeasureTheory Filter
open scoped ContDiff Real Topology
open OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1

private def polydisc {N : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) : Opens (Fin N → ℂ) :=
  ⟨{z | ∀ j, ‖z j - c j‖ < r j}, by
    have : {z : Fin N → ℂ | ∀ j, ‖z j - c j‖ < r j} = ⋂ j, {z | ‖z j - c j‖ < r j} := by
      ext z; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const⟩

private lemma aestronglyMeasurable_of_continuousOn_ae
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {s : Set α} (hs_meas : MeasurableSet s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s)
    {W : Type*} [TopologicalSpace W] [PseudoMetrizableSpace W] {f : α → W} (hf : ContinuousOn f s) :
    AEStronglyMeasurable f μ := by
  have hres : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hs_ae
  rw [← hres]
  exact hf.aestronglyMeasurable hs_meas

/-- Smoothness of a Bochner integral over a finite measure supported on a compact set `s`,
when the integrand is `C^∞` in `x ∈ U` (over `ℂ`) with jointly continuous `k`-th derivatives
on `U ×ˢ s`. -/
private lemma contDiffOn_integral_of_continuousOn_iteratedFDeriv
    {α : Type} [TopologicalSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs_comp : IsCompact s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) :
    ∀ (n : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (F : E → α → V),
      (∀ a ∈ s, ContDiffOn ℂ (n : ℕ∞) (fun x => F x a) U) →
      (∀ k ≤ n, ContinuousOn (fun p : E × α => iteratedFDeriv ℂ k (fun x => F x p.2) p.1) (U ×ˢ s)) →
      ContDiffOn ℂ (n : ℕ∞) (fun x => ∫ a, F x a ∂μ) U ∧
      ∀ x ∈ U, iteratedFDeriv ℂ n (fun y => ∫ a, F y a ∂μ) x =
        ∫ a, iteratedFDeriv ℂ n (fun y => F y a) x ∂μ := by
  have hs_meas : MeasurableSet s := hs_comp.isClosed.measurableSet
  intro n
  induction n with
  | zero =>
    intro V _ _ _ F _ hcont
    have hcont0 : ContinuousOn (fun p : E × α => F p.1 p.2) (U ×ˢ s) := by
      have h0 := hcont 0 le_rfl
      have hcomp := (continuousMultilinearCurryFin0 ℂ E V).continuous.comp_continuousOn h0
      refine hcomp.congr fun p _ => ?_
      simp [iteratedFDeriv_zero_apply]
    have hcont_int : ContinuousOn (fun x => ∫ a, F x a ∂μ) U := by
      intro x₀ hx₀
      obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
      have hcbU : closedBall x₀ (δ / 2) ⊆ U :=
        (closedBall_subset_ball (half_lt_self hδpos)).trans hδU
      have hKcomp : IsCompact (closedBall x₀ (δ / 2) ×ˢ s) :=
        (isCompact_closedBall x₀ (δ / 2)).prod hs_comp
      obtain ⟨M, hM⟩ := hKcomp.exists_bound_of_continuousOn
        (hcont0.mono (Set.prod_mono hcbU Subset.rfl))
      have hcat : ContinuousAt (fun x => ∫ a, F x a ∂μ) x₀ := by
        refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
        · filter_upwards [ball_mem_nhds x₀ (half_pos hδpos)] with x hx
          have hxc : ContinuousOn (fun a => F x a) s :=
            hcont0.comp (continuousOn_const.prodMk continuousOn_id)
              (fun a ha => ⟨hcbU (ball_subset_closedBall hx), ha⟩)
          exact aestronglyMeasurable_of_continuousOn_ae hs_meas hs_ae hxc
        · filter_upwards [ball_mem_nhds x₀ (half_pos hδpos)] with x hx
          filter_upwards [hs_ae] with a ha
          exact (hM (x, a) ⟨ball_subset_closedBall hx, ha⟩).trans (le_max_left _ _)
        · filter_upwards [hs_ae] with a ha
          have hca : ContinuousOn (fun x => F x a) U :=
            hcont0.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, ha⟩)
          exact hca.continuousAt (hU.mem_nhds hx₀)
      exact hcat.continuousWithinAt
    refine ⟨contDiffOn_zero.mpr hcont_int, fun x _ => ?_⟩
    let L0c := (continuousMultilinearCurryFin0 ℂ E V).symm.toContinuousLinearEquiv
    let L0 : V ≃L[ℝ] ContinuousMultilinearMap ℂ (fun _ : Fin 0 => E) V :=
      { toLinearEquiv := L0c.toLinearEquiv.restrictScalars ℝ
        continuous_toFun := L0c.continuous
        continuous_invFun := L0c.symm.continuous }
    have hcur : iteratedFDeriv ℂ 0 (fun y => ∫ a, F y a ∂μ) x = L0 (∫ a, F x a ∂μ) := by
      ext m; simp [L0, L0c, iteratedFDeriv_zero_apply]
    rw [hcur, ← L0.integral_comp_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    ext m; simp [L0, L0c, iteratedFDeriv_zero_apply]
  | succ n ih =>
    intro V _ _ _ F hCD hcont
    have hcont0 : ContinuousOn (fun p : E × α => F p.1 p.2) (U ×ˢ s) := by
      have h0 := hcont 0 (Nat.zero_le _)
      exact ((continuousMultilinearCurryFin0 ℂ E V).continuous.comp_continuousOn h0).congr fun p _ => by
        simp [iteratedFDeriv_zero_apply]
    have hcont1 : ContinuousOn (fun p : E × α => fderiv ℂ (fun x => F x p.2) p.1) (U ×ˢ s) := by
      have h1 := hcont 1 (Nat.succ_le_succ (Nat.zero_le _))
      exact ((continuousMultilinearCurryFin1 ℂ E V).continuous.comp_continuousOn h1).congr fun p _ => by
        ext v; simp [iteratedFDeriv_one_apply]
    have hfderiv : ∀ x₀ ∈ U,
        HasFDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, fderiv ℂ (fun y => F y a) x₀ ∂μ) x₀ := by
      intro x₀ hx₀
      obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
      have hcbU : closedBall x₀ (δ / 2) ⊆ U :=
        (closedBall_subset_ball (half_lt_self hδpos)).trans hδU
      have hKcomp : IsCompact (closedBall x₀ (δ / 2) ×ˢ s) :=
        (isCompact_closedBall x₀ (δ / 2)).prod hs_comp
      obtain ⟨M0, hM0⟩ := hKcomp.exists_bound_of_continuousOn
        (hcont0.mono (Set.prod_mono hcbU Subset.rfl))
      obtain ⟨M1, hM1⟩ := hKcomp.exists_bound_of_continuousOn
        (hcont1.mono (Set.prod_mono hcbU Subset.rfl))
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
        (F := F) (F' := fun x a => fderiv ℂ (fun y => F y a) x) (μ := μ)
        (ball_mem_nhds x₀ (half_pos hδpos))
        ?_ ?_ ?_ ?_ (integrable_const (max M1 0)) ?_
      · filter_upwards [ball_mem_nhds x₀ (half_pos hδpos)] with x hx
        have hxc : ContinuousOn (fun a => F x a) s :=
          hcont0.comp (continuousOn_const.prodMk continuousOn_id)
            (fun a ha => ⟨hcbU (ball_subset_closedBall hx), ha⟩)
        exact aestronglyMeasurable_of_continuousOn_ae hs_meas hs_ae hxc
      · have hxc : ContinuousOn (fun a => F x₀ a) s :=
          hcont0.comp (continuousOn_const.prodMk continuousOn_id)
            (fun a ha => ⟨hx₀, ha⟩)
        refine Integrable.mono' (integrable_const (max M0 0))
          (aestronglyMeasurable_of_continuousOn_ae hs_meas hs_ae hxc) ?_
        filter_upwards [hs_ae] with a ha
        exact (hM0 (x₀, a) ⟨mem_closedBall_self (half_pos hδpos).le, ha⟩).trans (le_max_left _ _)
      · have hxc : ContinuousOn (fun a => fderiv ℂ (fun y => F y a) x₀) s :=
          hcont1.comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨hx₀, ha⟩)
        exact aestronglyMeasurable_of_continuousOn_ae hs_meas hs_ae hxc
      · filter_upwards [hs_ae] with a ha
        intro x hx
        exact (hM1 (x, a) ⟨ball_subset_closedBall hx, ha⟩).trans (le_max_left _ _)
      · filter_upwards [hs_ae] with a ha
        intro x hx
        have hdiff : DifferentiableAt ℂ (fun y => F y a) x :=
          ((hCD a ha).contDiffAt (hU.mem_nhds (hcbU (ball_subset_closedBall hx)))).differentiableAt
            (by exact_mod_cast Nat.succ_ne_zero n)
        exact hdiff.hasFDerivAt
    let F1 : E → α → (E →L[ℂ] V) := fun x a => fderiv ℂ (fun y => F y a) x
    have hF1_CD : ∀ a ∈ s, ContDiffOn ℂ (n : ℕ∞) (fun x => F1 x a) U := by
      intro a ha
      have hsucc : ContDiffOn ℂ ((n : ℕ∞) + 1) (fun x => F x a) U := by
        simpa [Nat.cast_add, Nat.cast_one] using hCD a ha
      exact ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hsucc).2.2
    have hF1_cont : ∀ k ≤ n, ContinuousOn
        (fun p : E × α => iteratedFDeriv ℂ k (fun x => F1 x p.2) p.1) (U ×ˢ s) := by
      intro k hk
      have hk1 := hcont (k + 1) (Nat.succ_le_succ hk)
      have hcomp := (continuousMultilinearCurryRightEquiv' ℂ k E V).continuous.comp_continuousOn hk1
      refine hcomp.congr fun p _ => ?_
      change iteratedFDeriv ℂ k (fun x => F1 x p.2) p.1 =
        continuousMultilinearCurryRightEquiv' ℂ k E V
          (iteratedFDeriv ℂ (k + 1) (fun x => F x p.2) p.1)
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp [F1]
    obtain ⟨hCD1, hiter1⟩ := ih F1 hF1_CD hF1_cont
    have hfderiv_eq : EqOn (fderiv ℂ (fun x => ∫ a, F x a ∂μ)) (fun x => ∫ a, F1 x a ∂μ) U :=
      fun x hx => (hfderiv x hx).fderiv
    have hCD_succ : ContDiffOn ℂ ((n + 1 : ℕ) : ℕ∞) (fun x => ∫ a, F x a ∂μ) U := by
      rw [show (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 by
        simp [Nat.cast_add, Nat.cast_one]]
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hfderiv x hx).differentiableAt.differentiableWithinAt,
        by simp, hCD1.congr hfderiv_eq⟩
    refine ⟨hCD_succ, fun x hx => ?_⟩
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    have hcongr : iteratedFDeriv ℂ n (fun y => fderiv ℂ (fun z => ∫ a, F z a ∂μ) y) x =
        iteratedFDeriv ℂ n (fun y => ∫ a, F1 y a ∂μ) x :=
      ((hfderiv_eq.eventuallyEq_of_mem (hU.mem_nhds hx)).iteratedFDeriv ℂ n).self_of_nhds
    rw [hcongr, hiter1 x hx]
    let Lrc : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) (E →L[ℂ] V) →L[ℂ]
        ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => E) V :=
      (continuousMultilinearCurryRightEquiv' ℂ n E V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hint_F1 : Integrable (fun a => iteratedFDeriv ℂ n (fun y => F1 y a) x) μ := by
      have hxc : ContinuousOn (fun a => iteratedFDeriv ℂ n (fun y => F1 y a) x) s :=
        (hF1_cont n le_rfl).comp (continuousOn_const.prodMk continuousOn_id) (fun a ha => ⟨hx, ha⟩)
      obtain ⟨Mn, hMn⟩ := hs_comp.exists_bound_of_continuousOn hxc
      refine Integrable.mono' (integrable_const (max Mn 0))
        (aestronglyMeasurable_of_continuousOn_ae hs_meas hs_ae hxc) ?_
      filter_upwards [hs_ae] with a ha
      exact (hMn a ha).trans (le_max_left _ _)
    change Lrc (∫ a, iteratedFDeriv ℂ n (fun y => F1 y a) x ∂μ) = _
    rw [← Lrc.integral_comp_comm hint_F1]
    congr 1; funext a
    change (continuousMultilinearCurryRightEquiv' ℂ n E V).symm
        (iteratedFDeriv ℂ n (fun y => fderiv ℂ (fun z => F z a) y) x) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    rfl

private lemma contDiffOn_infty_integral_of_contDiffOn_prod
    {α : Type} [TopologicalSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs_comp : IsCompact s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) (F : E → α → ℂ)
    (hCD : ∀ a ∈ s, ContDiffOn ℂ ∞ (fun x => F x a) U)
    (hcont : ∀ k : ℕ, ContinuousOn (fun p : E × α => iteratedFDeriv ℂ k (fun x => F x p.2) p.1) (U ×ˢ s)) :
    ContDiffOn ℂ ∞ (fun x => ∫ a, F x a ∂μ) U := by
  rw [contDiffOn_infty]
  intro n
  exact (contDiffOn_integral_of_continuousOn_iteratedFDeriv hs_comp hs_ae hU n F
    (fun a ha => (hCD a ha).of_le (WithTop.coe_le_coe.mpr le_top)) (fun k _ => hcont k)).1

/-- Special case: `F x a = g a * K x a` where `g` is continuous on `s` and `K` is `C^∞` in `x`
with jointly continuous derivatives on `U ×ˢ s`. -/
private lemma contDiffOn_infty_integral_mul
    {α : Type} [TopologicalSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs_comp : IsCompact s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) (g : α → ℂ) (hg : ContinuousOn g s) (K : E → α → ℂ)
    (hK_CD : ∀ a ∈ s, ContDiffOn ℂ ∞ (fun x => K x a) U)
    (hK_cont : ∀ k : ℕ, ContinuousOn (fun p : E × α => iteratedFDeriv ℂ k (fun x => K x p.2) p.1) (U ×ˢ s)) :
    ContDiffOn ℂ ∞ (fun x => ∫ a, g a * K x a ∂μ) U := by
  refine contDiffOn_infty_integral_of_contDiffOn_prod hs_comp hs_ae hU (fun x a => g a * K x a)
    (fun a ha => contDiffOn_const.mul (hK_CD a ha)) fun k => ?_
  have hsmul : ContinuousOn (fun p : E × α => g p.2 • iteratedFDeriv ℂ k (fun x => K x p.2) p.1) (U ×ˢ s) :=
    (hg.comp continuousOn_snd (fun p hp => hp.2)).smul (hK_cont k)
  refine hsmul.congr fun p hp => ?_
  have hcdAt : ContDiffAt ℂ k (fun x => K x p.2) p.1 :=
    ((hK_CD p.2 hp.2).contDiffAt (hU.mem_nhds hp.1)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : iteratedFDeriv ℂ k (fun x => g p.2 • K x p.2) p.1 =
      g p.2 • iteratedFDeriv ℂ k (fun x => K x p.2) p.1 :=
    iteratedFDeriv_const_smul_apply (𝕜 := ℂ) (R := ℂ) hcdAt
  simpa [smul_eq_mul] using h1

/-- Joint continuity of `iteratedFDeriv ℂ k (fun v => G (v, y)) x` when `G : E × Y → ℂ` is `ContDiffOn ℂ ∞` on open `W`. -/
private lemma continuousOn_iteratedFDeriv_fst
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {W : Set (E × Y)} (hW : IsOpen W) {G : E × Y → ℂ} (hG : ContDiffOn ℂ ∞ G W) (k : ℕ) :
    ContinuousOn (fun x : E × Y => iteratedFDeriv ℂ k (fun v => G (v, x.2)) x.1) W := by
  have hG_iter : ContinuousOn (iteratedFDeriv ℂ k G) W :=
    (hG.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hW.uniqueDiffOn).congr fun x hx =>
      (iteratedFDerivWithin_of_isOpen k hW hx).symm
  let inl : E →L[ℂ] E × Y := ContinuousLinearMap.inl ℂ E Y
  let pull : ContinuousMultilinearMap ℂ (fun _ : Fin k => E × Y) ℂ →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun m => m.compContinuousLinearMap fun _ => inl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun m => by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg m) fun v => ?_
      calc ‖m (fun i => inl (v i))‖
          ≤ ‖m‖ * ∏ i, ‖inl (v i)‖ := m.le_opNorm _
        _ ≤ ‖m‖ * ∏ i, ‖v i‖ := by
          gcongr with i
          simp [inl, Prod.norm_def]
  refine (pull.continuous.comp_continuousOn hG_iter).congr fun x hx => ?_
  change iteratedFDeriv ℂ k (fun v => G (v, x.2)) x.1 =
    (iteratedFDeriv ℂ k G x).compContinuousLinearMap (fun _ => inl)
  let W' : Set (E × Y) := {y | y + (0, x.2) ∈ W}
  have hW'_open : IsOpen W' := hW.preimage (continuous_id.add continuous_const)
  have hpre_open : IsOpen (inl ⁻¹' W') := hW'_open.preimage inl.continuous
  have hG'_cd : ContDiffOn ℂ k (fun y => G (y + (0, x.2))) W' :=
    (hG.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiffOn_id.add contDiffOn_const) fun _ hy => hy
  have hinx : inl x.1 ∈ W' := by
    change inl x.1 + (0, x.2) ∈ W
    have : inl x.1 + (0, x.2) = x := by ext <;> simp [inl]
    rwa [this]
  have haff : (fun v => G (v, x.2)) = (fun y => G (y + (0, x.2))) ∘ inl := by
    ext v; simp [inl]
  rw [haff, ← iteratedFDerivWithin_of_isOpen k hpre_open hinx]
  rw [ContinuousLinearMap.iteratedFDerivWithin_comp_right inl hG'_cd hW'_open.uniqueDiffOn
    hpre_open.uniqueDiffOn hinx le_rfl]
  rw [iteratedFDerivWithin_of_isOpen k hW'_open hinx]
  have htrans : iteratedFDeriv ℂ k (fun y => G (y + (0, x.2))) (inl x.1) = iteratedFDeriv ℂ k G x := by
    rw [iteratedFDeriv_comp_add_right]
    congr 1; ext <;> simp [inl]
  rw [htrans]

private lemma contDiffOn_infty_integral_comp_snd
    {α : Type} [TopologicalSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs_comp : IsCompact s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s)
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {U : Set E} (hU : IsOpen U) {W : Set (E × Y)} (hW : IsOpen W)
    {G : E × Y → ℂ} (hG : ContDiffOn ℂ ∞ G W)
    {γ : α → Y} (hγ : Continuous γ)
    (hmem : ∀ p ∈ U ×ˢ s, (p.1, γ p.2) ∈ W) :
    ContDiffOn ℂ ∞ (fun x => ∫ a, G (x, γ a) ∂μ) U :=
  contDiffOn_infty_integral_of_contDiffOn_prod hs_comp hs_ae hU (fun x a => G (x, γ a))
    (fun a ha => hG.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx => hmem (x, a) ⟨hx, ha⟩)
    fun k => (continuousOn_iteratedFDeriv_fst hW hG k).comp
      (continuousOn_fst.prodMk (hγ.comp continuous_snd).continuousOn) hmem

private lemma contDiffOn_infty_integral_mul_comp_snd
    {α : Type} [TopologicalSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} (hs_comp : IsCompact s) (hs_ae : ∀ᵐ a ∂μ, a ∈ s)
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {U : Set E} (hU : IsOpen U) {W : Set (E × Y)} (hW : IsOpen W)
    (g : α → ℂ) (hg : ContinuousOn g s)
    {K : E × Y → ℂ} (hK : ContDiffOn ℂ ∞ K W)
    {γ : α → Y} (hγ : Continuous γ)
    (hmem : ∀ p ∈ U ×ˢ s, (p.1, γ p.2) ∈ W) :
    ContDiffOn ℂ ∞ (fun x => ∫ a, g a * K (x, γ a) ∂μ) U :=
  contDiffOn_infty_integral_mul hs_comp hs_ae hU g hg (fun x a => K (x, γ a))
    (fun a ha => hK.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx => hmem (x, a) ⟨hx, ha⟩)
    fun k => (continuousOn_iteratedFDeriv_fst hW hK k).comp
      (continuousOn_fst.prodMk (hγ.comp continuous_snd).continuousOn) hmem

/-- Hadamard's lemma (Part 3 of H3) via 1D Cauchy integral on a circle of radius `r`. -/
private lemma prove_H3_hadamard :
    ∀ (N : ℕ) (U : Opens (Fin (N + 1) → ℂ)) (p : Fin (N + 1) → ℂ),
      p ∈ (U : Set (Fin (N + 1) → ℂ)) → p (Fin.last N) = 0 →
      ∀ (f : (Fin (N + 1) → ℂ) → ℂ), ContDiffOn ℂ ∞ f (U : Set (Fin (N + 1) → ℂ)) →
      (∀ z ∈ (U : Set (Fin (N + 1) → ℂ)), z (Fin.last N) = 0 → f z = 0) →
        ∃ (V : Opens (Fin (N + 1) → ℂ)) (q : (Fin (N + 1) → ℂ) → ℂ),
          p ∈ (V : Set (Fin (N + 1) → ℂ)) ∧ V ≤ U ∧ ContDiffOn ℂ ∞ q (V : Set (Fin (N + 1) → ℂ)) ∧
          ∀ z ∈ (V : Set (Fin (N + 1) → ℂ)), f z = z (Fin.last N) * q z := by
  intro N U p hpU hplast f hf hf0
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp U.isOpen p hpU
  let r := r₀ / 3
  have hr : 0 < r := by positivity
  have hball2r : closedBall p (2 * r) ⊆ (U : Set (Fin (N + 1) → ℂ)) := by
    refine (closedBall_subset_ball ?_).trans hr₀U
    dsimp only [r]; linarith
  let V : Opens (Fin (N + 1) → ℂ) := ⟨ball p r, isOpen_ball⟩
  have hVU : V ≤ U := fun z hz => hball2r (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
  let upd : (Fin (N + 1) → ℂ) → ℂ → (Fin (N + 1) → ℂ) :=
    fun v ζ => Function.update v (Fin.last N) ζ
  have hupd_mem : ∀ v ∈ ball p r, ∀ ζ ∈ closedBall (0 : ℂ) r, upd v ζ ∈ closedBall p (2 * r) := by
    intro v hv ζ hζ
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply]
    by_cases hi : i = Fin.last N
    · subst hi
      simp only [upd, Function.update_self, hplast, sub_zero]
      have hζr : ‖ζ‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hζ
      linarith
    · simp only [upd, Function.update_of_ne hi]
      have hv' : ‖v i - p i‖ ≤ dist v p := by rw [dist_eq_norm]; exact norm_le_pi_norm (v - p) i
      have hvr : dist v p < r := mem_ball.mp hv
      linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  haveI : IsFiniteMeasure μ := by
    unfold μ
    exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let q : (Fin (N + 1) → ℂ) → ℂ := fun v =>
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ, f (upd v (circleMap 0 r θ)) * (circleMap 0 r θ - v (Fin.last N))⁻¹ ∂μ
  refine ⟨V, q, mem_ball_self hr, hVU, ?_, ?_⟩
  · refine contDiffOn_const.mul ?_
    let G : (Fin (N + 1) → ℂ) × ℂ → ℂ := fun x => f (upd x.1 x.2) * (x.2 - x.1 (Fin.last N))⁻¹
    let W : Set ((Fin (N + 1) → ℂ) × ℂ) :=
      {x | x.1 ∈ ball p r ∧ ‖x.2‖ < 2 * r ∧ x.2 ≠ x.1 (Fin.last N)}
    have hW_open : IsOpen W :=
      (isOpen_ball.preimage continuous_fst).inter
        ((isOpen_lt continuous_snd.norm continuous_const).inter
          (isOpen_ne_fun continuous_snd ((continuous_apply (Fin.last N)).comp continuous_fst)))
    have hupd_clm : ContDiff ℂ ∞ (fun x : (Fin (N + 1) → ℂ) × ℂ => upd x.1 x.2) := by
      refine contDiff_pi.mpr fun i => ?_
      by_cases hi : i = Fin.last N
      · subst hi
        have : (fun x : (Fin (N + 1) → ℂ) × ℂ => upd x.1 x.2 (Fin.last N)) = Prod.snd := by
          ext x; simp [upd]
        rw [this]; exact contDiff_snd
      · have : (fun x : (Fin (N + 1) → ℂ) × ℂ => upd x.1 x.2 i) = fun x => x.1 i := by
          ext x; simp [upd, hi]
        rw [this]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i).contDiff.comp contDiff_fst
    have hG_CD : ContDiffOn ℂ ∞ G W := by
      have h1 : ContDiffOn ℂ ∞ (fun x : (Fin (N + 1) → ℂ) × ℂ => f (upd x.1 x.2)) W := by
        refine hf.comp hupd_clm.contDiffOn fun x hx => hball2r ?_
        rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        simp only [Pi.sub_apply]
        by_cases hi : i = Fin.last N
        · subst hi; simp only [upd, Function.update_self, hplast, sub_zero]; exact hx.2.1.le
        · simp only [upd, Function.update_of_ne hi]
          have hv' : ‖x.1 i - p i‖ ≤ dist x.1 p := by rw [dist_eq_norm]; exact norm_le_pi_norm (x.1 - p) i
          have hvr : dist x.1 p < r := mem_ball.mp hx.1
          linarith
      have h2 : ContDiffOn ℂ ∞ (fun x : (Fin (N + 1) → ℂ) × ℂ => (x.2 - x.1 (Fin.last N))⁻¹) W :=
        (contDiffOn_snd.sub ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) (Fin.last N)).contDiff.comp contDiff_fst).contDiffOn).inv
          fun x hx => sub_ne_zero.mpr hx.2.2
      exact h1.mul h2
    have hmemW : ∀ x ∈ ball p r ×ˢ Icc (0 : ℝ) (2 * Real.pi), (x.1, circleMap 0 r x.2) ∈ W := by
      intro x hx
      refine ⟨hx.1, ?_, ?_⟩
      · simp [circleMap, abs_of_pos hr]; linarith
      · intro heq
        dsimp only at heq
        have h1 : ‖circleMap 0 r x.2‖ = r := by simp [circleMap, abs_of_pos hr]
        have h2 : ‖x.1 (Fin.last N)‖ < r := by
          have := norm_le_pi_norm (x.1 - p) (Fin.last N)
          have hlt : dist x.1 p < r := mem_ball.mp hx.1
          rw [dist_eq_norm] at hlt
          simpa [hplast] using lt_of_le_of_lt this hlt
        rw [heq] at h1; linarith
    exact contDiffOn_infty_integral_comp_snd isCompact_Icc
      (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun θ hθ => Ioc_subset_Icc_self hθ)
      isOpen_ball hW_open hG_CD (continuous_circleMap 0 r) hmemW
  · intro z hz
    by_cases hz0 : z (Fin.last N) = 0
    · rw [hz0, zero_mul]
      exact hf0 z (hVU hz) hz0
    · let g : ℂ → ℂ := fun ζ => f (upd z ζ)
      have hg_CD : ContDiffOn ℂ ∞ g (closedBall 0 r) := by
        have hcl : ContDiff ℂ ∞ (fun ζ => upd z ζ) := by
          refine contDiff_pi.mpr fun i => ?_
          by_cases hi : i = Fin.last N
          · subst hi
            have : (fun ζ => upd z ζ (Fin.last N)) = id := by ext ζ; simp [upd]
            rw [this]; exact contDiff_id
          · have : (fun ζ => upd z ζ i) = fun _ => z i := by ext ζ; simp [upd, hi]
            rw [this]; exact contDiff_const
        exact hf.comp hcl.contDiffOn fun ζ hζ => hball2r (hupd_mem z hz ζ hζ)
      have hg_cont : ContinuousOn g (closedBall 0 r) := hg_CD.continuousOn
      have hg_diff : ∀ ζ ∈ ball (0 : ℂ) r \ ∅, DifferentiableAt ℂ g ζ := by
        intro ζ hζ
        exact ((hg_CD.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hζ.1)).differentiableAt (by simp)
      have hzr : z (Fin.last N) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right]
        have h1 := norm_le_pi_norm (z - p) (Fin.last N)
        have h2 : dist z p < r := mem_ball.mp hz
        rw [dist_eq_norm] at h2
        simpa [hplast] using lt_of_le_of_lt h1 h2
      have hcauchy_z := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
        countable_empty hzr hg_cont hg_diff
      have hcauchy_0 := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
        countable_empty (mem_ball_self hr) hg_cont hg_diff
      have hg0 : g 0 = 0 := hf0 (upd z 0) (hball2r (hupd_mem z hz 0 (mem_closedBall_self hr.le)))
        (by simp [upd])
      have hgz : g (z (Fin.last N)) = f z := by
        dsimp [g, upd]; congr 1; exact Function.update_eq_self _ _
      rw [hg0, mul_zero] at hcauchy_0
      rw [hgz] at hcauchy_z
      have hdiff_ci : (∮ ζ in C(0, r), g ζ / (ζ - z (Fin.last N))) - (∮ ζ in C(0, r), g ζ / (ζ - 0)) =
          2 * Real.pi * Complex.I * f z := by
        rw [hcauchy_z, hcauchy_0, sub_zero]
      have hrewrite : (2 * Real.pi * Complex.I : ℂ) * (z (Fin.last N) * q z) =
          (∮ ζ in C(0, r), g ζ / (ζ - z (Fin.last N))) - (∮ ζ in C(0, r), g ζ / (ζ - 0)) := by
        have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        have hq_eq : (2 * Real.pi * Complex.I : ℂ) * (z (Fin.last N) * q z) =
            Complex.I * z (Fin.last N) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              g (circleMap 0 r θ) * (circleMap 0 r θ - z (Fin.last N))⁻¹ := by
          dsimp only [q]
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          field_simp [h2pi_ne]
          rfl
        rw [hq_eq]
        unfold circleIntegral
        rw [← intervalIntegral.integral_sub]
        · rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hcm_ne : circleMap 0 r θ ≠ 0 := by
            intro h; have h1 : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr]
            rw [h, norm_zero] at h1; linarith
          have hsub_ne : circleMap 0 r θ - z (Fin.last N) ≠ 0 := by
            intro h
            have h1 : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr]
            have h2 : ‖z (Fin.last N)‖ < r := by simpa [mem_ball, dist_zero_right] using hzr
            rw [sub_eq_zero.mp h] at h1; linarith
          rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
          field_simp [hcm_ne, hsub_ne]
          ring
        · refine ContinuousOn.intervalIntegrable ?_
          refine ((continuous_circleMap 0 r).mul (continuous_const (y := Complex.I)) |>.continuousOn.congr fun θ _ => by
            rw [deriv_circleMap]; rfl).smul ?_
          have h1 : ContinuousOn (fun θ => g (circleMap 0 r θ)) (uIcc 0 (2 * Real.pi)) :=
            hg_cont.comp (continuous_circleMap 0 r).continuousOn fun θ _ => by
              simp [mem_closedBall, dist_zero_right, circleMap, abs_of_pos hr]
          refine h1.div ((continuous_circleMap 0 r).continuousOn.sub continuousOn_const) fun θ _ => ?_
          intro h
          have h1' : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr]
          have h2' : ‖z (Fin.last N)‖ < r := by simpa [mem_ball, dist_zero_right] using hzr
          rw [sub_eq_zero.mp h] at h1'; linarith
        · refine ContinuousOn.intervalIntegrable ?_
          refine ((continuous_circleMap 0 r).mul (continuous_const (y := Complex.I)) |>.continuousOn.congr fun θ _ => by
            rw [deriv_circleMap]; rfl).smul ?_
          have h1 : ContinuousOn (fun θ => g (circleMap 0 r θ)) (uIcc 0 (2 * Real.pi)) :=
            hg_cont.comp (continuous_circleMap 0 r).continuousOn fun θ _ => by
              simp [mem_closedBall, dist_zero_right, circleMap, abs_of_pos hr]
          refine h1.div ((continuous_circleMap 0 r).continuousOn.sub continuousOn_const) fun θ _ => ?_
          intro h
          have h1' : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr]
          rw [sub_zero] at h; rw [h, norm_zero] at h1'; linarith
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact mul_left_cancel₀ h2piI (hdiff_ci.symm.trans hrewrite.symm)

/-! Multivariate Cauchy integral formula on a polydisc via `Measure.pi` -/

private noncomputable def μ1 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

private instance : IsFiniteMeasure μ1 :=
  ⟨by unfold μ1; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private noncomputable def μN (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => μ1)

private instance (N : ℕ) : IsFiniteMeasure (μN N) := by
  unfold μN; infer_instance

private def torusBox (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) (2 * Real.pi))

private lemma isCompact_torusBox (N : ℕ) : IsCompact (torusBox N) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma ae_mem_torusBox (N : ℕ) : ∀ᵐ θ ∂(μN N), θ ∈ torusBox N := by
  have h1 : ∀ i : Fin N, ∀ᵐ t ∂μ1, t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun _ => by
    unfold μ1
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t ht => Ioc_subset_Icc_self ht
  have hcompl : (torusBox N)ᶜ = ⋃ i : Fin N, (fun θ : Fin N → ℝ => θ i) ⁻¹' (Set.Icc (0 : ℝ) (2 * Real.pi))ᶜ := by
    ext θ; simp only [torusBox, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_iUnion, Set.mem_preimage]
    push_neg; rfl
  rw [ae_iff]
  change (μN N) (torusBox N)ᶜ = 0
  rw [hcompl, measure_iUnion_null_iff]
  intro i
  have hpi : (fun θ : Fin N → ℝ => θ i) ⁻¹' (Set.Icc (0 : ℝ) (2 * Real.pi))ᶜ =
      Set.univ.pi (fun j : Fin N => if j = i then (Set.Icc (0 : ℝ) (2 * Real.pi))ᶜ else Set.univ) := by
    ext θ; simp [Set.mem_univ_pi]
  rw [hpi]
  unfold μN
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  exact ae_iff.mp (h1 i)

private noncomputable def torusMap {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ) (θ : Fin N → ℝ) :
    Fin N → ℂ :=
  fun j => circleMap (c j) (ρ j) (θ j)

private lemma continuous_torusMap {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ) :
    Continuous (torusMap c ρ) :=
  continuous_pi fun j => (continuous_circleMap (c j) (ρ j)).comp (continuous_apply j)

private noncomputable def cauchyKernel {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ)
    (w : Fin N → ℂ) (θ : Fin N → ℝ) : ℂ :=
  ∏ j : Fin N, ((circleMap (c j) (ρ j) (θ j) - c j) * (circleMap (c j) (ρ j) (θ j) - w j)⁻¹)

private noncomputable def closedPolydisc {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ) : Set (Fin N → ℂ) :=
  {z | ∀ j, ‖z j - c j‖ ≤ ρ j}

/-- Iterated 1D Cauchy integral reproduction formula on a polydisc. -/
private lemma cauchy_repro :
    ∀ (N : ℕ) (c : Fin N → ℂ) (ρ : Fin N → ℝ), (∀ j, 0 < ρ j) →
      ∀ (f : (Fin N → ℂ) → ℂ) (U : Set (Fin N → ℂ)), IsOpen U →
        closedPolydisc c ρ ⊆ U → ContDiffOn ℂ ∞ f U →
        ∀ w ∈ (polydisc c ρ : Set (Fin N → ℂ)),
          ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ θ, f (torusMap c ρ θ) * cauchyKernel c ρ w θ ∂(μN N) = f w := by
  intro N
  induction N with
  | zero =>
    intro c ρ _ f U _ hsub _ w _
    have hμ : μN 0 Set.univ = 1 := by
      unfold μN
      rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp, Measure.pi_pi]
      simp
    have hconst : ∀ θ : Fin 0 → ℝ, f (torusMap c ρ θ) * cauchyKernel c ρ w θ = f w := fun θ => by
      simp only [cauchyKernel, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      congr 1; exact Subsingleton.elim _ _
    simp_rw [hconst]
    rw [integral_const, Measure.real, hμ]
    simp
  | succ N ih =>
    intro c ρ hρ f U hU hsub hf w hw
    let e : (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e (μN (N + 1)) (μ1.prod (μN N)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ1) 0
    let F : (Fin (N + 1) → ℝ) → ℂ := fun θ => f (torusMap c ρ θ) * cauchyKernel c ρ w θ
    have hF_int : Integrable F (μN (N + 1)) := by
      have hcont : ContinuousOn F (torusBox (N + 1)) := by
        refine (hf.continuousOn.comp (continuous_torusMap c ρ).continuousOn fun θ _ => hsub fun j => ?_).mul ?_
        · simp [torusMap, circleMap, abs_of_pos (hρ j)]
        · refine continuousOn_finset_prod _ fun j _ => ?_
          refine (((continuous_circleMap (c j) (ρ j)).comp (continuous_apply j)).sub continuous_const).continuousOn.mul ?_
          refine (((continuous_circleMap (c j) (ρ j)).comp (continuous_apply j)).sub continuous_const).continuousOn.inv₀ ?_
          intro θ _ hzero
          have h1 : ‖circleMap (c j) (ρ j) (θ j) - c j‖ = ρ j := by simp [circleMap, abs_of_pos (hρ j)]
          have h2 : ‖w j - c j‖ < ρ j := hw j
          have h3 : circleMap (c j) (ρ j) (θ j) = w j := sub_eq_zero.mp hzero
          rw [h3] at h1; linarith
      obtain ⟨M, hM⟩ := (isCompact_torusBox (N + 1)).exists_bound_of_continuousOn hcont
      refine Integrable.mono' (integrable_const (max M 0))
        (aestronglyMeasurable_of_continuousOn_ae (isCompact_torusBox (N + 1)).isClosed.measurableSet
          (ae_mem_torusBox (N + 1)) hcont) ?_
      filter_upwards [ae_mem_torusBox (N + 1)] with θ hθ
      exact (hM θ hθ).trans (le_max_left _ _)
    have hint_eq : ∫ θ, F θ ∂(μN (N + 1)) = ∫ p : ℝ × (Fin N → ℝ), F (e.symm p) ∂(μ1.prod (μN N)) := by
      rw [← hmp.integral_comp' (g := fun p => F (e.symm p))]
      congr 1; funext θ; simp
    have hF_int' : Integrable (fun p : ℝ × (Fin N → ℝ) => F (e.symm p)) (μ1.prod (μN N)) :=
      hmp.symm.integrable_comp_of_integrable hF_int
    have hint_eq : ∫ θ, F θ ∂(μN (N + 1)) = ∫ p : ℝ × (Fin N → ℝ), F (e.symm p) ∂(μ1.prod (μN N)) :=
      (hmp.symm.integral_comp' F).symm
    rw [hint_eq, integral_prod _ hF_int']
    have hinner : ∀ t : ℝ,
        ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ θ', F (e.symm (t, θ')) ∂(μN N) =
          f (Fin.cons (circleMap (c 0) (ρ 0) t) (Fin.tail w)) *
            ((circleMap (c 0) (ρ 0) t - c 0) * (circleMap (c 0) (ρ 0) t - w 0)⁻¹) := by
      intro t
      let ζ := circleMap (c 0) (ρ 0) t
      let c' : Fin N → ℂ := Fin.tail c
      let ρ' : Fin N → ℝ := Fin.tail ρ
      let w' : Fin N → ℂ := Fin.tail w
      let f' : (Fin N → ℂ) → ℂ := fun z => f (Fin.cons (α := fun _ => ℂ) ζ z)
      let U' : Set (Fin N → ℂ) := (fun z : Fin N → ℂ => Fin.cons (α := fun _ => ℂ) ζ z) ⁻¹' U
      have hcons_cd : ContDiff ℂ ∞ (fun z : Fin N → ℂ => Fin.cons (α := fun _ => ℂ) ζ z) := by
        refine contDiff_pi.mpr fun i => Fin.cases ?_ (fun j => ?_) i
        · have : (fun z : Fin N → ℂ => Fin.cons (α := fun _ => ℂ) ζ z 0) = fun _ => ζ := by
            ext z; simp
          rw [this]; exact contDiff_const
        · have : (fun z : Fin N → ℂ => Fin.cons (α := fun _ => ℂ) ζ z j.succ) = fun z => z j := by
            ext z; simp
          rw [this]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff
      have hU' : IsOpen U' := hU.preimage hcons_cd.continuous
      have hsub' : closedPolydisc c' ρ' ⊆ U' := by
        intro z hz
        apply hsub
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [ζ, circleMap, abs_of_pos (hρ 0)]
        · simpa [c', ρ', Fin.tail] using hz j
      have hf' : ContDiffOn ℂ ∞ f' U' := hf.comp hcons_cd.contDiffOn (fun _ hz => hz)
      have hw' : w' ∈ (polydisc c' ρ' : Set (Fin N → ℂ)) := fun j => hw j.succ
      have hih := ih c' ρ' (fun j => hρ j.succ) f' U' hU' hsub' hf' w' hw'
      have hfactor : ∀ θ' : Fin N → ℝ,
          F (e.symm (t, θ')) =
            ((ζ - c 0) * (ζ - w 0)⁻¹) * (f' (torusMap c' ρ' θ') * cauchyKernel c' ρ' w' θ') := by
        intro θ'
        have he_eq : e.symm (t, θ') = Fin.cons (α := fun _ => ℝ) t θ' := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
        have htm : torusMap c ρ (Fin.cons (α := fun _ => ℝ) t θ') =
            Fin.cons (α := fun _ => ℂ) ζ (torusMap c' ρ' θ') := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [torusMap, ζ, c', ρ', Fin.tail]
        have hck : cauchyKernel c ρ w (Fin.cons (α := fun _ => ℝ) t θ') =
            ((ζ - c 0) * (ζ - w 0)⁻¹) * cauchyKernel c' ρ' w' θ' := by
          unfold cauchyKernel
          rw [Fin.prod_univ_succ]
          simp [ζ, c', ρ', w', Fin.tail]
        dsimp only [F]
        rw [he_eq, htm, hck]
        dsimp only [f']
        ring
      simp_rw [hfactor]
      rw [integral_const_mul]
      calc ((2 * Real.pi : ℂ) ^ N)⁻¹ * (((ζ - c 0) * (ζ - w 0)⁻¹) *
              ∫ θ', f' (torusMap c' ρ' θ') * cauchyKernel c' ρ' w' θ' ∂(μN N))
          = (((2 * Real.pi : ℂ) ^ N)⁻¹ *
              ∫ θ', f' (torusMap c' ρ' θ') * cauchyKernel c' ρ' w' θ' ∂(μN N)) *
              ((ζ - c 0) * (ζ - w 0)⁻¹) := by ring
        _ = f' w' * ((ζ - c 0) * (ζ - w 0)⁻¹) := by rw [hih]
    have hpow : ((2 * Real.pi : ℂ) ^ (N + 1))⁻¹ = (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℂ) ^ N)⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [hpow, mul_assoc, ← integral_const_mul]
    simp_rw [hinner]
    let g : ℂ → ℂ := fun ζ => f (Fin.cons (α := fun _ => ℂ) ζ (Fin.tail w))
    have hg_cd : ContDiffOn ℂ ∞ g (closedBall (c 0) (ρ 0)) := by
      have hcl : ContDiff ℂ ∞ (fun ζ : ℂ => Fin.cons (α := fun _ => ℂ) ζ (Fin.tail w)) := by
        refine contDiff_pi.mpr fun i => Fin.cases ?_ (fun j => ?_) i
        · have : (fun ζ : ℂ => Fin.cons (α := fun _ => ℂ) ζ (Fin.tail w) 0) = id := by ext ζ; simp
          rw [this]; exact contDiff_id
        · have : (fun ζ : ℂ => Fin.cons (α := fun _ => ℂ) ζ (Fin.tail w) j.succ) = fun _ => Fin.tail w j := by
            ext ζ; simp
          rw [this]; exact contDiff_const
      refine hf.comp hcl.contDiffOn fun ζ hζ => hsub fun i => Fin.cases ?_ (fun j => ?_) i
      · simpa [mem_closedBall, dist_eq_norm] using hζ
      · simpa [Fin.tail] using (hw j.succ).le
    have hg_cont : ContinuousOn g (closedBall (c 0) (ρ 0)) := hg_cd.continuousOn
    have hg_diff : ∀ ζ ∈ ball (c 0) (ρ 0) \ ∅, DifferentiableAt ℂ g ζ := fun ζ hζ =>
      ((hg_cd.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hζ.1)).differentiableAt (by simp)
    have hw0 : w 0 ∈ ball (c 0) (ρ 0) := by simpa [mem_ball, dist_eq_norm] using hw 0
    have hc1 := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      countable_empty hw0 hg_cont hg_diff
    have hgw : g (w 0) = f w := by dsimp [g]; congr 1; exact Fin.cons_self_tail w
    rw [hgw] at hc1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    apply mul_left_cancel₀ h2piI
    rw [← hc1]
    unfold circleIntegral μ1
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hlhs : (2 * Real.pi * Complex.I : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ t, g (circleMap (c 0) (ρ 0) t) * ((circleMap (c 0) (ρ 0) t - c 0) * (circleMap (c 0) (ρ 0) t - w 0)⁻¹)
          ∂volume.restrict (Ioc 0 (2 * Real.pi))) =
        ∫ t, Complex.I * (g (circleMap (c 0) (ρ 0) t) *
          ((circleMap (c 0) (ρ 0) t - c 0) * (circleMap (c 0) (ρ 0) t - w 0)⁻¹))
          ∂volume.restrict (Ioc 0 (2 * Real.pi)) := by
      have hcanc : (2 * Real.pi * Complex.I : ℂ) * (2 * Real.pi : ℂ)⁻¹ = Complex.I := by
        field_simp [h2pi]
      rw [← mul_assoc, hcanc, integral_const_mul]
    rw [hlhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [deriv_circleMap, smul_eq_mul, div_eq_mul_inv]
    have hcm : circleMap (c 0) (ρ 0) t - c 0 = circleMap 0 (ρ 0) t := by
      simp [circleMap]
    rw [hcm]
    ring

/-- Smoothness of `w ↦ ∫ θ, g θ * cauchyKernel c ρ w θ ∂(μN N)` on `polydisc c ρ` for any continuous `g`. -/
private lemma contDiffOn_cauchy_integral {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ) (hρ : ∀ j, 0 < ρ j)
    (g : (Fin N → ℝ) → ℂ) (hg : ContinuousOn g (torusBox N)) :
    ContDiffOn ℂ ∞ (fun w => ∫ θ, g θ * cauchyKernel c ρ w θ ∂(μN N))
      (polydisc c ρ : Set (Fin N → ℂ)) := by
  let W : Set ((Fin N → ℂ) × (Fin N → ℂ)) :=
    {x | x.1 ∈ (polydisc c ρ : Set (Fin N → ℂ)) ∧ ∀ j, x.2 j ≠ x.1 j}
  have hW_open : IsOpen W := by
    have h2 : IsOpen {x : (Fin N → ℂ) × (Fin N → ℂ) | ∀ j, x.2 j ≠ x.1 j} := by
      have : {x : (Fin N → ℂ) × (Fin N → ℂ) | ∀ j, x.2 j ≠ x.1 j} =
          ⋂ j, {x | x.2 j ≠ x.1 j} := by ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_ne_fun ((continuous_apply j).comp continuous_snd) ((continuous_apply j).comp continuous_fst)
    exact ((polydisc c ρ).isOpen.preimage continuous_fst).inter h2
  let K : (Fin N → ℂ) × (Fin N → ℂ) → ℂ :=
    fun x => ∏ j : Fin N, ((x.2 j - c j) * (x.2 j - x.1 j)⁻¹)
  have hK_CD : ContDiffOn ℂ ∞ K W := by
    refine contDiffOn_prod fun j _ => ?_
    have h1 : ContDiffOn ℂ ∞ (fun x : (Fin N → ℂ) × (Fin N → ℂ) => x.2 j - c j) W :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff.comp contDiff_snd).contDiffOn.sub contDiffOn_const
    have h2 : ContDiffOn ℂ ∞ (fun x : (Fin N → ℂ) × (Fin N → ℂ) => (x.2 j - x.1 j)⁻¹) W :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff.comp contDiff_snd).contDiffOn.sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff.comp contDiff_fst).contDiffOn).inv
        fun x hx => sub_ne_zero.mpr (hx.2 j)
    exact h1.mul h2
  have hmemW : ∀ p ∈ (polydisc c ρ : Set (Fin N → ℂ)) ×ˢ torusBox N,
      (p.1, torusMap c ρ p.2) ∈ W := by
    intro p hp
    refine ⟨hp.1, fun j hzero => ?_⟩
    dsimp only at hzero
    have h1 : ‖torusMap c ρ p.2 j - c j‖ = ρ j := by simp [torusMap, circleMap, abs_of_pos (hρ j)]
    have h2 : ‖p.1 j - c j‖ < ρ j := hp.1 j
    rw [hzero] at h1; linarith
  exact contDiffOn_infty_integral_mul_comp_snd (isCompact_torusBox N) (ae_mem_torusBox N)
    (polydisc c ρ).isOpen hW_open g hg hK_CD (continuous_torusMap c ρ) hmemW

/-- Truncated polynomial kernel of degree `< M` in each coordinate. -/
private noncomputable def polyKernel {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ) (M : ℕ)
    (w : Fin N → ℂ) (θ : Fin N → ℝ) : ℂ :=
  ∏ j : Fin N, ∑ m ∈ Finset.range M, ((w j - c j) * (circleMap (c j) (ρ j) (θ j) - c j)⁻¹) ^ m

private lemma contDiff_poly_integral {N : ℕ} (c : Fin N → ℂ) (ρ : Fin N → ℝ) (hρ : ∀ j, 0 < ρ j)
    (M : ℕ) (g : (Fin N → ℝ) → ℂ) (hg : ContinuousOn g (torusBox N)) :
    ContDiff ℂ ∞ (fun w => ∫ θ, g θ * polyKernel c ρ M w θ ∂(μN N)) := by
  rw [← contDiffOn_univ]
  let W : Set ((Fin N → ℂ) × (Fin N → ℂ)) := {x | ∀ j, x.2 j ≠ c j}
  have hW_open : IsOpen W := by
    have : W = ⋂ j, {x : (Fin N → ℂ) × (Fin N → ℂ) | x.2 j ≠ c j} := by ext x; simp [W]
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_ne_fun ((continuous_apply j).comp continuous_snd) continuous_const
  let K : (Fin N → ℂ) × (Fin N → ℂ) → ℂ :=
    fun x => ∏ j : Fin N, ∑ m ∈ Finset.range M, ((x.1 j - c j) * (x.2 j - c j)⁻¹) ^ m
  have hK_CD : ContDiffOn ℂ ∞ K W := by
    refine contDiffOn_prod fun j _ => ContDiffOn.sum fun m _ => ?_
    have h1 : ContDiffOn ℂ ∞ (fun x : (Fin N → ℂ) × (Fin N → ℂ) => x.1 j - c j) W :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff.comp contDiff_fst).contDiffOn.sub contDiffOn_const
    have h2 : ContDiffOn ℂ ∞ (fun x : (Fin N → ℂ) × (Fin N → ℂ) => (x.2 j - c j)⁻¹) W :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).contDiff.comp contDiff_snd).contDiffOn.sub contDiffOn_const).inv
        fun x hx => sub_ne_zero.mpr (hx j)
    exact (h1.mul h2).pow m
  have hmemW : ∀ p ∈ (Set.univ : Set (Fin N → ℂ)) ×ˢ torusBox N,
      (p.1, torusMap c ρ p.2) ∈ W := by
    intro p _ j hzero
    dsimp only at hzero
    have h1 : ‖torusMap c ρ p.2 j - c j‖ = ρ j := by simp [torusMap, circleMap, abs_of_pos (hρ j)]
    rw [hzero, sub_self, norm_zero] at h1
    linarith [hρ j]
  exact contDiffOn_infty_integral_mul_comp_snd (isCompact_torusBox N) (ae_mem_torusBox N)
    isOpen_univ hW_open g hg hK_CD (continuous_torusMap c ρ) hmemW

/-- Telescoping bound on difference of finite products:
`‖∏ j, a j - ∏ j, b j‖ ≤ ∑ j, (∏ i < j, ‖a i‖) * ‖a j - b j‖ * (∏ i > j, ‖b i‖)` (simpler uniform bound). -/
private lemma norm_prod_sub_prod_le {N : ℕ} (a b : Fin N → ℂ) {C δ : ℝ}
    (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (ha : ∀ j, ‖a j‖ ≤ C) (hb : ∀ j, ‖b j‖ ≤ C) (hab : ∀ j, ‖a j - b j‖ ≤ δ) :
    ‖∏ j, a j - ∏ j, b j‖ ≤ (N : ℝ) * C ^ N * δ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * ∏ i : Fin N, a i.succ - b 0 * ∏ i : Fin N, b i.succ =
        (a 0 - b 0) * ∏ i : Fin N, a i.succ + b 0 * (∏ i : Fin N, a i.succ - ∏ i : Fin N, b i.succ) := by
      ring
    rw [hsplit]
    have hprod_a : ‖∏ i : Fin N, a i.succ‖ ≤ C ^ N := by
      rw [norm_prod]
      calc ∏ i : Fin N, ‖a i.succ‖ ≤ ∏ _ : Fin N, C :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ha i.succ)
        _ = C ^ N := by simp
    have hih := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
      (fun i => hab i.succ)
    have hCpos : 0 ≤ C := by linarith
    have h1 : ‖(a 0 - b 0) * ∏ i : Fin N, a i.succ‖ ≤ C ^ N * δ := by
      rw [norm_mul]
      calc ‖a 0 - b 0‖ * ‖∏ i : Fin N, a i.succ‖ ≤ δ * C ^ N :=
            mul_le_mul (hab 0) hprod_a (norm_nonneg _) hδ
        _ = C ^ N * δ := mul_comm _ _
    have h2 : ‖b 0 * (∏ i : Fin N, a i.succ - ∏ i : Fin N, b i.succ)‖ ≤ C * ((N : ℝ) * C ^ N * δ) := by
      rw [norm_mul]
      exact mul_le_mul (hb 0) hih (norm_nonneg _) hCpos
    have hCN : C ^ N ≤ C ^ (N + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hCpos N) hC
    calc ‖(a 0 - b 0) * ∏ i : Fin N, a i.succ + b 0 * (∏ i : Fin N, a i.succ - ∏ i : Fin N, b i.succ)‖
        ≤ ‖(a 0 - b 0) * ∏ i : Fin N, a i.succ‖ + ‖b 0 * (∏ i : Fin N, a i.succ - ∏ i : Fin N, b i.succ)‖ :=
          norm_add_le _ _
      _ ≤ C ^ N * δ + C * ((N : ℝ) * C ^ N * δ) := add_le_add h1 h2
      _ ≤ C ^ (N + 1) * δ + (N : ℝ) * C ^ (N + 1) * δ := by
          have : C * ((N : ℝ) * C ^ N * δ) = (N : ℝ) * C ^ (N + 1) * δ := by rw [pow_succ]; ring
          rw [this]
          gcongr
      _ = ((N + 1 : ℕ) : ℝ) * C ^ (N + 1) * δ := by push_cast; ring

/-- Part 1 of H3: uniform entire (polynomial) approximation on a smaller concentric polydisc. -/
private lemma prove_H3_approx :
    ∀ (N : ℕ) (c : Fin N → ℂ) (r r' : Fin N → ℝ),
      (∀ j, 0 < r' j) → (∀ j, r' j < r j) →
      ∀ (f : (Fin N → ℂ) → ℂ), ContDiffOn ℂ ∞ f (polydisc c r : Set (Fin N → ℂ)) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : (Fin N → ℂ) → ℂ, ContDiff ℂ ∞ g ∧
          ∀ z ∈ (polydisc c r' : Set (Fin N → ℂ)), ‖f z - g z‖ < ε := by
  intro N c r r' hr'pos hr'lt f hf ε hε
  by_cases hN : N = 0
  · subst hN
    refine ⟨fun _ => f c, contDiff_const, fun z _ => ?_⟩
    have : z = c := Subsingleton.elim z c
    subst this; simpa using hε
  let ρ : Fin N → ℝ := fun j => (r' j + r j) / 2
  have hρpos : ∀ j, 0 < ρ j := fun j => by dsimp [ρ]; linarith [hr'pos j, hr'lt j]
  have hr'ρ : ∀ j, r' j < ρ j := fun j => by dsimp [ρ]; linarith [hr'lt j]
  have hρr : ∀ j, ρ j < r j := fun j => by dsimp [ρ]; linarith [hr'lt j]
  have hcl_sub : closedPolydisc c ρ ⊆ (polydisc c r : Set (Fin N → ℂ)) :=
    fun z hz j => lt_of_le_of_lt (hz j) (hρr j)
  have hf_torus_cont : ContinuousOn (fun θ => f (torusMap c ρ θ)) (torusBox N) :=
    hf.continuousOn.comp (continuous_torusMap c ρ).continuousOn fun θ _ =>
      hcl_sub fun j => by simp [torusMap, circleMap, abs_of_pos (hρpos j)]
  obtain ⟨B₀, hB₀⟩ := (isCompact_torusBox N).exists_bound_of_continuousOn hf_torus_cont
  let B : ℝ := max B₀ 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  haveI : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  let q : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N => r' j / ρ j)
  have hq_nonneg : 0 ≤ q := le_trans (div_nonneg (hr'pos _).le (hρpos _).le)
    (Finset.le_sup' (f := fun j : Fin N => r' j / ρ j) (Finset.mem_univ (Classical.arbitrary (Fin N))))
  have hq_lt_one : q < 1 := by
    rw [Finset.sup'_lt_iff]
    intro j _
    exact (div_lt_one (hρpos j)).mpr (hr'ρ j)
  have hq_ge : ∀ j, r' j / ρ j ≤ q := fun j =>
    Finset.le_sup' (f := fun j : Fin N => r' j / ρ j) (Finset.mem_univ j)
  let C : ℝ := 1 / (1 - q) + 1
  have hC1 : 1 ≤ C := by
    have : 0 < 1 - q := sub_pos.mpr hq_lt_one
    have : 0 ≤ 1 / (1 - q) := by positivity
    dsimp [C]; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have htend : Tendsto (fun M : ℕ => B * ((N : ℝ) * C ^ N * (C * q ^ M))) atTop (𝓝 0) := by
    have hq0 : Tendsto (fun M : ℕ => q ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
    have hmul := (hq0.const_mul C).const_mul ((N : ℝ) * C ^ N) |>.const_mul B
    simpa using hmul
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hM_bound : B * ((N : ℝ) * C ^ N * (C * q ^ M)) < ε := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  let g : (Fin N → ℂ) → ℂ := fun w =>
    ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ θ, f (torusMap c ρ θ) * polyKernel c ρ M w θ ∂(μN N)
  refine ⟨g, contDiff_const.mul (contDiff_poly_integral c ρ hρpos M _ hf_torus_cont), ?_⟩
  intro w hw
  have hwρ : w ∈ (polydisc c ρ : Set (Fin N → ℂ)) := fun j => lt_trans (hw j) (hr'ρ j)
  have hrepro := cauchy_repro N c ρ hρpos f (polydisc c r : Set (Fin N → ℂ)) (polydisc c r).isOpen
    hcl_sub hf w hwρ
  rw [← hrepro]
  dsimp only [g]
  rw [← mul_sub, norm_mul, norm_inv, norm_pow]
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h2pi_norm]
  have hdiff_int : ∫ θ, f (torusMap c ρ θ) * cauchyKernel c ρ w θ ∂(μN N) -
      ∫ θ, f (torusMap c ρ θ) * polyKernel c ρ M w θ ∂(μN N) =
      ∫ θ, f (torusMap c ρ θ) * (cauchyKernel c ρ w θ - polyKernel c ρ M w θ) ∂(μN N) := by
    have hint1 : Integrable (fun θ => f (torusMap c ρ θ) * cauchyKernel c ρ w θ) (μN N) := by
      have hcont : ContinuousOn (fun θ => f (torusMap c ρ θ) * cauchyKernel c ρ w θ) (torusBox N) := by
        refine hf_torus_cont.mul (continuousOn_finset_prod _ fun j _ => ?_)
        refine (((continuous_circleMap (c j) (ρ j)).comp (continuous_apply j)).sub continuous_const).continuousOn.mul ?_
        refine (((continuous_circleMap (c j) (ρ j)).comp (continuous_apply j)).sub continuous_const).continuousOn.inv₀ ?_
        intro θ _ hzero
        change circleMap (c j) (ρ j) (θ j) - w j = 0 at hzero
        have h1 : ‖circleMap (c j) (ρ j) (θ j) - c j‖ = ρ j := by simp [circleMap, abs_of_pos (hρpos j)]
        rw [sub_eq_zero.mp hzero] at h1; linarith [hwρ j]
      obtain ⟨K1, hK1⟩ := (isCompact_torusBox N).exists_bound_of_continuousOn hcont
      refine Integrable.mono' (integrable_const (max K1 0))
        (aestronglyMeasurable_of_continuousOn_ae (isCompact_torusBox N).isClosed.measurableSet
          (ae_mem_torusBox N) hcont) ?_
      filter_upwards [ae_mem_torusBox N] with θ hθ
      exact (hK1 θ hθ).trans (le_max_left _ _)
    have hint2 : Integrable (fun θ => f (torusMap c ρ θ) * polyKernel c ρ M w θ) (μN N) := by
      have hcont : ContinuousOn (fun θ => f (torusMap c ρ θ) * polyKernel c ρ M w θ) (torusBox N) := by
        refine hf_torus_cont.mul (continuousOn_finsetProd _ fun j _ => continuousOn_finset_sum _ fun m _ => ?_)
        refine (continuousOn_const.mul
          ((((continuous_circleMap (c j) (ρ j)).comp
            (continuous_apply j : Continuous (fun θ : Fin N → ℝ => θ j))).sub
            continuous_const).continuousOn.inv₀ ?_)).pow m
        intro θ _ hzero
        change circleMap (c j) (ρ j) (θ j) - c j = 0 at hzero
        have h1 : ‖circleMap (c j) (ρ j) (θ j) - c j‖ = ρ j := by simp [circleMap, abs_of_pos (hρpos j)]
        rw [hzero, norm_zero] at h1; linarith [hρpos j]
      obtain ⟨K2, hK2⟩ := (isCompact_torusBox N).exists_bound_of_continuousOn hcont
      refine Integrable.mono' (integrable_const (max K2 0))
        (aestronglyMeasurable_of_continuousOn_ae (isCompact_torusBox N).isClosed.measurableSet
          (ae_mem_torusBox N) hcont) ?_
      filter_upwards [ae_mem_torusBox N] with θ hθ
      exact (hK2 θ hθ).trans (le_max_left _ _)
    rw [← integral_sub hint1 hint2]
    congr 1; funext θ; ring
  rw [hdiff_int]
  have hpt : ∀ θ ∈ torusBox N,
      ‖f (torusMap c ρ θ) * (cauchyKernel c ρ w θ - polyKernel c ρ M w θ)‖ ≤
        B * ((N : ℝ) * C ^ N * (C * q ^ M)) := by
    intro θ hθ
    rw [norm_mul]
    have hfb : ‖f (torusMap c ρ θ)‖ ≤ B := (hB₀ θ hθ).trans (le_max_left _ _)
    have hkb : ‖cauchyKernel c ρ w θ - polyKernel c ρ M w θ‖ ≤ (N : ℝ) * C ^ N * (C * q ^ M) := by
      refine norm_prod_sub_prod_le _ _ hC1 (by positivity) ?_ ?_ ?_
      · intro j
        set ζ := circleMap (c j) (ρ j) (θ j)
        have hζ : ‖ζ - c j‖ = ρ j := by simp [ζ, circleMap, abs_of_pos (hρpos j)]
        have hdenom : ρ j - r' j ≤ ‖ζ - w j‖ := by
          have htri : ‖ζ - c j‖ ≤ ‖ζ - w j‖ + ‖w j - c j‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (ζ - w j) (w j - c j)
          linarith [hw j]
        have hpos_d : 0 < ρ j - r' j := sub_pos.mpr (hr'ρ j)
        rw [norm_mul, norm_inv, hζ]
        have hle1 : ρ j * ‖ζ - w j‖⁻¹ ≤ ρ j / (ρ j - r' j) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos_d hdenom) (hρpos j).le
        have hle2 : ρ j / (ρ j - r' j) ≤ 1 / (1 - q) := by
          have heq : ρ j / (ρ j - r' j) = 1 / (1 - r' j / ρ j) := by
            field_simp [(hρpos j).ne']
          rw [heq]
          exact one_div_le_one_div_of_le h1q (by linarith [hq_ge j])
        linarith
      · intro j
        set ζ := circleMap (c j) (ρ j) (θ j)
        have hζ : ‖ζ - c j‖ = ρ j := by simp [ζ, circleMap, abs_of_pos (hρpos j)]
        set t : ℂ := (w j - c j) * (ζ - c j)⁻¹
        have ht_le : ‖t‖ ≤ q := by
          rw [norm_mul, norm_inv, hζ, ← div_eq_mul_inv]
          exact le_trans (div_le_div_of_nonneg_right (hw j).le (hρpos j).le) (hq_ge j)
        calc ‖∑ m ∈ Finset.range M, t ^ m‖
            ≤ ∑ m ∈ Finset.range M, ‖t ^ m‖ := norm_sum_le _ _
          _ = ∑ m ∈ Finset.range M, ‖t‖ ^ m := by simp [norm_pow]
          _ ≤ ∑ m ∈ Finset.range M, q ^ m := Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ht_le m
          _ = (1 - q ^ M) / (1 - q) := by
              rw [geom_sum_eq hq_lt_one.ne]
              have : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
                field_simp [sub_ne_zero.mpr hq_lt_one.ne, sub_ne_zero.mpr hq_lt_one.ne']
                ring
              exact this
          _ ≤ 1 / (1 - q) := by
              apply div_le_div_of_nonneg_right _ h1q.le
              linarith [pow_nonneg hq_nonneg M]
          _ ≤ C := by dsimp [C]; linarith
      · intro j
        set ζ := circleMap (c j) (ρ j) (θ j)
        have hζ : ‖ζ - c j‖ = ρ j := by simp [ζ, circleMap, abs_of_pos (hρpos j)]
        have hζ_ne : ζ - c j ≠ 0 := by intro h; rw [h, norm_zero] at hζ; linarith [hρpos j]
        set t : ℂ := (w j - c j) * (ζ - c j)⁻¹
        have ht_lt : ‖t‖ < 1 := by
          rw [norm_mul, norm_inv, hζ, ← div_eq_mul_inv]
          exact lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right (hw j).le (hρpos j).le) (hq_ge j)) hq_lt_one
        have ht_ne : t ≠ 1 := by intro h; rw [h, norm_one] at ht_lt; exact lt_irrefl _ ht_lt
        have h1t_ne : (1 : ℂ) - t ≠ 0 := sub_ne_zero.mpr ht_ne.symm
        have hkern_eq : (ζ - c j) * (ζ - w j)⁻¹ = (1 - t)⁻¹ := by
          have hsub_eq : ζ - w j = (ζ - c j) * (1 - t) := by
            dsimp [t]; field_simp [hζ_ne]; ring
          rw [hsub_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul]
        rw [hkern_eq, geom_sum_eq ht_ne]
        have halg : (1 - t)⁻¹ - (t ^ M - 1) / (t - 1) = t ^ M * (1 - t)⁻¹ := by
          have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht_ne
          field_simp [h1t_ne, ht1]; ring
        rw [halg, norm_mul, norm_pow, norm_inv]
        have ht_le : ‖t‖ ≤ q := by
          rw [norm_mul, norm_inv, hζ, ← div_eq_mul_inv]
          exact le_trans (div_le_div_of_nonneg_right (hw j).le (hρpos j).le) (hq_ge j)
        have h1t_ge : 1 - q ≤ ‖(1 : ℂ) - t‖ := by
          have h := norm_sub_norm_le (1 : ℂ) t
          rw [norm_one] at h; linarith
        calc ‖t‖ ^ M * ‖(1 : ℂ) - t‖⁻¹
            ≤ q ^ M * (1 - q)⁻¹ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht_le M)
              (inv_anti₀ h1q h1t_ge) (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg hq_nonneg M)
          _ = (1 / (1 - q)) * q ^ M := by ring
          _ ≤ C * q ^ M := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hq_nonneg M)
    exact mul_le_mul hfb hkb (norm_nonneg _) hBpos.le
  have hμ_univ : (μN N).real Set.univ = (2 * Real.pi) ^ N := by
    unfold μN μ1
    rw [Measure.real, show (Set.univ : Set (Fin N → ℝ)) = Set.univ.pi (fun _ => Set.univ) by ext; simp, Measure.pi_pi]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  have hint_le : ‖∫ θ, f (torusMap c ρ θ) * (cauchyKernel c ρ w θ - polyKernel c ρ M w θ) ∂(μN N)‖ ≤
      (2 * Real.pi) ^ N * (B * ((N : ℝ) * C ^ N * (C * q ^ M))) := by
    have h1 := norm_integral_le_of_norm_le_const (C := B * ((N : ℝ) * C ^ N * (C * q ^ M)))
      (ae_mem_torusBox N |>.mono fun θ hθ => hpt θ hθ)
    rw [hμ_univ, mul_comm] at h1
    exact h1
  calc ((2 * Real.pi) ^ N)⁻¹ * ‖∫ θ, f (torusMap c ρ θ) * (cauchyKernel c ρ w θ - polyKernel c ρ M w θ) ∂(μN N)‖
      ≤ ((2 * Real.pi) ^ N)⁻¹ * ((2 * Real.pi) ^ N * (B * ((N : ℝ) * C ^ N * (C * q ^ M)))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = B * ((N : ℝ) * C ^ N * (C * q ^ M)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ < ε := hM_bound

/-- Part 2 of H3: uniform holomorphic series limit is `ContDiffOn ℂ ∞`. -/
private lemma prove_H3_tsum :
    ∀ (N : ℕ) (U : Opens (Fin N → ℂ)) (f : ℕ → (Fin N → ℂ) → ℂ) (u : ℕ → ℝ),
      Summable u → (∀ k, ContDiffOn ℂ ∞ (f k) (U : Set (Fin N → ℂ))) →
      (∀ k, ∀ z ∈ (U : Set (Fin N → ℂ)), ‖f k z‖ ≤ u k) →
        ContDiffOn ℂ ∞ (fun z => ∑' k, f k z) (U : Set (Fin N → ℂ)) := by
  intro N U f u hu hf hbound p hp
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp U.isOpen p hp
  let ρ : Fin N → ℝ := fun _ => r₀ / 3
  have hρpos : ∀ j, 0 < ρ j := fun _ => by dsimp [ρ]; positivity
  have hcl_sub : closedPolydisc p ρ ⊆ (U : Set (Fin N → ℂ)) := by
    intro z hz
    apply hr₀U
    rw [mem_ball, dist_eq_norm]
    have hle : ‖z - p‖ ≤ r₀ / 3 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact hz
    linarith
  have hS_cont : ContinuousOn (fun θ => ∑' k, f k (torusMap p ρ θ)) (torusBox N) := by
    refine continuousOn_tsum (u := u) (fun k => (hf k).continuousOn.comp (continuous_torusMap p ρ).continuousOn
      fun θ _ => hcl_sub fun j => by simp [torusMap, circleMap, abs_of_pos (hρpos j)]) hu ?_
    intro k θ _
    exact hbound k _ (hcl_sub fun j => by simp [torusMap, circleMap, abs_of_pos (hρpos j)])
  have hCD_int : ContDiffOn ℂ ∞
      (fun w => ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ θ, (∑' k, f k (torusMap p ρ θ)) * cauchyKernel p ρ w θ ∂(μN N))
      (polydisc p ρ : Set (Fin N → ℂ)) :=
    contDiffOn_const.mul (contDiffOn_cauchy_integral p ρ hρpos _ hS_cont)
  have heq : EqOn (fun w => ∑' k, f k w)
      (fun w => ((2 * Real.pi : ℂ) ^ N)⁻¹ * ∫ θ, (∑' k, f k (torusMap p ρ θ)) * cauchyKernel p ρ w θ ∂(μN N))
      (polydisc p ρ : Set (Fin N → ℂ)) := by
    intro w hw
    have hK_cont : ContinuousOn (fun θ => cauchyKernel p ρ w θ) (torusBox N) := by
      refine continuousOn_finset_prod _ fun j _ => ?_
      refine (((continuous_circleMap (p j) (ρ j)).comp (continuous_apply j)).sub continuous_const).continuousOn.mul ?_
      refine (((continuous_circleMap (p j) (ρ j)).comp (continuous_apply j)).sub continuous_const).continuousOn.inv₀ ?_
      intro θ _ hzero
      change circleMap (p j) (ρ j) (θ j) - w j = 0 at hzero
      have h1 : ‖circleMap (p j) (ρ j) (θ j) - p j‖ = ρ j := by simp [circleMap, abs_of_pos (hρpos j)]
      rw [sub_eq_zero.mp hzero] at h1; linarith [hw j]
    obtain ⟨CK, hCK⟩ := (isCompact_torusBox N).exists_bound_of_continuousOn hK_cont
    have htsum_mul : ∀ θ ∈ torusBox N,
        (∑' k, f k (torusMap p ρ θ)) * cauchyKernel p ρ w θ =
          ∑' k, (f k (torusMap p ρ θ) * cauchyKernel p ρ w θ) := by
      intro θ _
      have hsum : Summable (fun k => f k (torusMap p ρ θ)) :=
        Summable.of_norm_bounded hu fun k => hbound k _ (hcl_sub fun j => by
          simp [torusMap, circleMap, abs_of_pos (hρpos j)])
      exact (tsum_mul_right (f := fun k => f k (torusMap p ρ θ)) (a := cauchyKernel p ρ w θ)).symm
    have hint_eq : ∫ θ, (∑' k, f k (torusMap p ρ θ)) * cauchyKernel p ρ w θ ∂(μN N) =
        ∫ θ, (∑' k, f k (torusMap p ρ θ) * cauchyKernel p ρ w θ) ∂(μN N) :=
      integral_congr_ae ((ae_mem_torusBox N).mono fun θ hθ => htsum_mul θ hθ)
    dsimp only
    rw [hint_eq]
    have hmeas : ∀ k, AEStronglyMeasurable (fun θ => f k (torusMap p ρ θ) * cauchyKernel p ρ w θ) (μN N) := by
      intro k
      have hc : ContinuousOn (fun θ => f k (torusMap p ρ θ) * cauchyKernel p ρ w θ) (torusBox N) :=
        ((hf k).continuousOn.comp (continuous_torusMap p ρ).continuousOn fun θ _ =>
          hcl_sub fun j => by simp [torusMap, circleMap, abs_of_pos (hρpos j)]).mul hK_cont
      exact aestronglyMeasurable_of_continuousOn_ae (isCompact_torusBox N).isClosed.measurableSet
        (ae_mem_torusBox N) hc
    have hlintegral_sum : ∑' k, ∫⁻ θ, ‖f k (torusMap p ρ θ) * cauchyKernel p ρ w θ‖ₑ ∂(μN N) ≠ ⊤ := by
      have hle : ∀ k, ∫⁻ θ, ‖f k (torusMap p ρ θ) * cauchyKernel p ρ w θ‖ₑ ∂(μN N) ≤
          ENNReal.ofReal (max (u k) 0 * max CK 0) * μN N Set.univ := by
        intro k
        calc ∫⁻ θ, ‖f k (torusMap p ρ θ) * cauchyKernel p ρ w θ‖ₑ ∂(μN N)
            ≤ ∫⁻ _θ, ENNReal.ofReal (max (u k) 0 * max CK 0) ∂(μN N) := by
              refine lintegral_mono_ae ((ae_mem_torusBox N).mono fun θ hθ => ?_)
              rw [← ofReal_norm, norm_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul ((hbound k _ (hcl_sub fun j => by
                simp [torusMap, circleMap, abs_of_pos (hρpos j)])).trans (le_max_left _ _))
                ((hCK θ hθ).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
          _ = ENNReal.ofReal (max (u k) 0 * max CK 0) * μN N Set.univ := by
              rw [lintegral_const]
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ (measure_lt_top (μN N) Set.univ)
      have hsu : Summable (fun k => max (u k) 0 * max CK 0) := by
        have hpos : ∀ k, 0 ≤ u k := fun k => le_trans (norm_nonneg _) (hbound k p hp)
        have : (fun k => max (u k) 0 * max CK 0) = fun k => u k * max CK 0 := by
          ext k; rw [max_eq_left (hpos k)]
        rw [this]
        exact hu.mul_right _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsu]
      exact ENNReal.ofReal_lt_top
    rw [MeasureTheory.integral_tsum hmeas hlintegral_sum, ← tsum_mul_left]
    congr 1; funext k
    exact (cauchy_repro N p ρ hρpos (f k) (U : Set (Fin N → ℂ)) U.isOpen hcl_sub (hf k) w hw).symm
  have hp_mem : p ∈ (polydisc p ρ : Set (Fin N → ℂ)) := fun j => by simpa using hρpos j
  exact ((hCD_int.congr heq).contDiffAt ((polydisc p ρ).isOpen.mem_nhds hp_mem)).contDiffWithinAt

theorem prove_H3 : OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1.H3 := ⟨prove_H3_approx, prove_H3_tsum, prove_H3_hadamard⟩

end OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H3



theorem OMA.solution : OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H3.prove_H3
