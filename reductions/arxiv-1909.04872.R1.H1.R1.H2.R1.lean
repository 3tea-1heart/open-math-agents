import OMAReductions.R_arxiv_1909_04872_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1

open OMA.S_arxiv_1909_04872 OMA.R_arxiv_1909_04872_R1 OMA.R_arxiv_1909_04872_R1_H1_R1
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Convolution

noncomputable section

variable {n : ℕ}

lemma inner_gradient_eq_sum (u v : Space n → ℝ) (z : Space n) :
    ⟪OMA.S_arxiv_1909_04872.gradient u z, OMA.S_arxiv_1909_04872.gradient v z⟫_ℝ =
      ∑ i : Fin n, fderiv ℝ u z (EuclideanSpace.single i 1) *
        fderiv ℝ v z (EuclideanSpace.single i 1) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [OMA.S_arxiv_1909_04872.gradient, mul_comm]

lemma contDiff_coordinate {k : ℕ∞} {v : Space n → ℝ} (hv : ContDiff ℝ (k + 1) v) (i : Fin n) :
    ContDiff ℝ k (fun z => fderiv ℝ v z (EuclideanSpace.single i 1)) := by
  have h1 : ContDiff ℝ k (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h1

lemma contDiff_gradient {k : ℕ∞} {v : Space n → ℝ} (hv : ContDiff ℝ (k + 1) v) :
    ContDiff ℝ k (OMA.S_arxiv_1909_04872.gradient v) := by
  have h1 : ContDiff ℝ k (fun z (i : Fin n) => fderiv ℝ v z (EuclideanSpace.single i 1)) :=
    contDiff_pi.mpr fun i => contDiff_coordinate hv i
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp h1

lemma laplacian_coordinates {v : Space n → ℝ} (hv : ContDiff ℝ 2 v) (z : Space n) :
    Laplacian.laplacian v z =
      ∑ i : Fin n, fderiv ℝ (fun x => fderiv ℝ v x (EuclideanSpace.single i 1))
        z (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  let e : Space n := EuclideanSpace.single i 1
  have hv' : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hd := (hv'.differentiable one_ne_zero z).hasFDerivAt
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z hd
  change fderiv ℝ (fderiv ℝ v) z e e = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ e) ∘ fderiv ℝ v) z e
  rw [hcomp.fderiv]
  rfl

lemma continuous_laplacian {v : Space n → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (Laplacian.laplacian v) := by
  simp_rw [show Laplacian.laplacian v = _ from funext (laplacian_coordinates hv)]
  refine continuous_finset_sum _ fun i _ => ?_
  exact (contDiff_coordinate (k := 0) (contDiff_coordinate (k := 1) hv i) i).continuous

theorem ibp_compactSupport (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    {φ w : Space n → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hw : ContDiff ℝ 2 w) :
    ∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ = - ∫ z in Ω, φ z * Laplacian.laplacian w z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R, hR_sub⟩ := hcs.isBounded.subset_closedBall (0 : Space (m + 1))
  let R' := max 1 R + 1
  have hR'_pos : 0 < R' := by positivity
  let a : Fin (m + 1) → ℝ := fun _ => -R'
  let b : Fin (m + 1) → ℝ := fun _ => R'
  have hab : a ≤ b := fun _ => by dsimp only [a, b]; linarith
  let eL : (Fin (m + 1) → ℝ) ≃L[ℝ] Space (m + 1) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  let F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x => φ (eL x) * fderiv ℝ w (eL x) (EuclideanSpace.single i 1)
  have hF_diff : ∀ i, Differentiable ℝ (F i) := fun i x =>
    (((hφ.differentiable one_ne_zero) (eL x)).comp x eL.differentiableAt).mul
      ((((contDiff_coordinate (k := 1) hw i).differentiable one_ne_zero) (eL x)).comp x eL.differentiableAt)
  have hdiv_eq : ∀ x, ∑ i : Fin (m + 1), fderiv ℝ (F i) x (Pi.single i 1) =
      ⟪OMA.S_arxiv_1909_04872.gradient φ (eL x), OMA.S_arxiv_1909_04872.gradient w (eL x)⟫_ℝ + φ (eL x) * Laplacian.laplacian w (eL x) := by
    intro x
    rw [inner_gradient_eq_sum, laplacian_coordinates hw, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : HasFDerivAt (fun y => φ (eL y)) ((fderiv ℝ φ (eL x)).comp eL.toContinuousLinearMap) x :=
      ((hφ.differentiable one_ne_zero) (eL x)).hasFDerivAt.comp x eL.hasFDerivAt
    have h2 : HasFDerivAt (fun y => fderiv ℝ w (eL y) (EuclideanSpace.single i 1))
        ((fderiv ℝ (fun y => fderiv ℝ w y (EuclideanSpace.single i 1)) (eL x)).comp eL.toContinuousLinearMap) x :=
      (((contDiff_coordinate (k := 1) hw i).differentiable one_ne_zero) (eL x)).hasFDerivAt.comp x eL.hasFDerivAt
    have hmul : HasFDerivAt (F i)
        (φ (eL x) • ((fderiv ℝ (fun y => fderiv ℝ w y (EuclideanSpace.single i 1)) (eL x)).comp eL.toContinuousLinearMap) +
         fderiv ℝ w (eL x) (EuclideanSpace.single i 1) • ((fderiv ℝ φ (eL x)).comp eL.toContinuousLinearMap)) x := h1.mul h2
    rw [hmul.fderiv]
    have heL : eL (Pi.single i 1) = EuclideanSpace.single i 1 := by
      ext j
      simp [eL]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heL]
    ring
  have hdiv_cont : Continuous (fun x => ∑ i : Fin (m + 1), fderiv ℝ (F i) x (Pi.single i 1)) := by
    have hcont_rhs : Continuous (fun x => ⟪OMA.S_arxiv_1909_04872.gradient φ (eL x), OMA.S_arxiv_1909_04872.gradient w (eL x)⟫_ℝ +
        φ (eL x) * Laplacian.laplacian w (eL x)) := by
      have hgφ : Continuous (OMA.S_arxiv_1909_04872.gradient φ) := (contDiff_gradient (k := 0) hφ).continuous
      have hgw : Continuous (OMA.S_arxiv_1909_04872.gradient w) := (contDiff_gradient (k := 1) hw).continuous
      exact ((hgφ.comp eL.continuous).inner (hgw.comp eL.continuous)).add
        ((hφ.continuous.comp eL.continuous).mul ((continuous_laplacian hw).comp eL.continuous))
    exact hcont_rhs.congr (fun x => (hdiv_eq x).symm)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab F
    (fun i x => fderiv ℝ (F i) x) ∅ countable_empty
    (fun i => (hF_diff i).continuous.continuousOn)
    (fun x _ i => (hF_diff i x).hasFDerivAt)
    (hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc)
  -- On every face, ‖eL (...)‖ ≥ R' > R, so φ = 0 and F = 0
  have hF_zero_out : ∀ i (y : Fin (m + 1) → ℝ), R < ‖eL y‖ → F i y = 0 := by
    intro i y hy
    have hnot : eL y ∉ tsupport φ := fun h => by
      have hle : ‖eL y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub h
      linarith
    have hφ0 : φ (eL y) = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [F, hφ0]
  have hrhs_zero : (∑ i : Fin (m + 1),
      ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) x)) -
       (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) x)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hfront : ∀ x, F i (i.insertNth (b i) x) = 0 := fun x => hF_zero_out i _ (by
      have hcoord : |eL (i.insertNth (b i) x) i| ≤ ‖eL (i.insertNth (b i) x)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (eL (i.insertNth (b i) x)) i
      have hval : eL (i.insertNth (b i) x) i = R' := by simp [eL, b]
      rw [hval, abs_of_pos hR'_pos] at hcoord
      have : R < R' := lt_of_le_of_lt (le_max_right 1 R) (by linarith)
      linarith)
    have hback : ∀ x, F i (i.insertNth (a i) x) = 0 := fun x => hF_zero_out i _ (by
      have hcoord : |eL (i.insertNth (a i) x) i| ≤ ‖eL (i.insertNth (a i) x)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (eL (i.insertNth (a i) x)) i
      have hval : eL (i.insertNth (a i) x) i = -R' := by simp [eL, a]
      rw [hval, abs_neg, abs_of_pos hR'_pos] at hcoord
      have : R < R' := lt_of_le_of_lt (le_max_right 1 R) (by linarith)
      linarith)
    simp [hfront, hback]
  rw [hrhs_zero] at hdiv
  -- Change variables back to Space (m + 1)
  let G : Space (m + 1) → ℝ := fun z => ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ + φ z * Laplacian.laplacian w z
  have hbox_zero : ∫ z in eL '' Icc a b, G z = 0 := by
    have hmp : MeasurePreserving eL volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
    have hemb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    rw [hmp.setIntegral_image_emb hemb]
    convert hdiv using 1
    exact setIntegral_congr_fun measurableSet_Icc fun x _ => (hdiv_eq x).symm
  -- Support of G is contained in tsupport φ ⊆ Ω ∩ eL '' Icc a b
  have hG_supp : ∀ z, z ∉ tsupport φ → G z = 0 := by
    intro z hz
    have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hgrad0 : OMA.S_arxiv_1909_04872.gradient φ z = 0 := by
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      ext i
      simp [OMA.S_arxiv_1909_04872.gradient, hfd]
    simp [G, hφ0, hgrad0]
  have htsupp_box : tsupport φ ⊆ eL '' Icc a b := by
    intro z hz
    refine ⟨eL.symm z, ?_, eL.apply_symm_apply z⟩
    have hbd : ∀ i, |z i| ≤ R := fun i =>
      (show |z i| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hz)
    have hRlt : R ≤ R' := (le_max_right 1 R).trans (by linarith)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.mp (hbd i)).1
      show -R' ≤ (eL.symm z) i
      have heq : (eL.symm z) i = z i := rfl
      rw [heq]; linarith
    · have := (abs_le.mp (hbd i)).2
      show (eL.symm z) i ≤ R'
      have heq : (eL.symm z) i = z i := rfl
      rw [heq]; linarith
  have hΩ_eq_box : ∫ z in Ω, G z = ∫ z in eL '' Icc a b, G z := by
    have h1 : ∫ z in Ω, G z = ∫ z, G z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hG_supp z (fun h => hz (hsub h))
    have h2 : ∫ z in eL '' Icc a b, G z = ∫ z, G z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hG_supp z (fun h => hz (htsupp_box h))
    rw [h1, h2]
  have hΩ_zero : ∫ z in Ω, G z = 0 := hΩ_eq_box.trans hbox_zero
  have hint1 : IntegrableOn (fun z => ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) Ω volume := by
    have hcont : Continuous (fun z => ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) :=
      (contDiff_gradient (k := 0) hφ).continuous.inner (contDiff_gradient (k := 1) hw).continuous
    have hsupp : HasCompactSupport (fun z => ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs ?_
      intro z hz
      by_contra hnot
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      have hg0 : OMA.S_arxiv_1909_04872.gradient φ z = 0 := by ext i; simp [OMA.S_arxiv_1909_04872.gradient, hfd]
      exact hz (by simp [hg0])
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hint2 : IntegrableOn (fun z => φ z * Laplacian.laplacian w z) Ω volume := by
    have hcont : Continuous (fun z => φ z * Laplacian.laplacian w z) :=
      hφ.continuous.mul (continuous_laplacian hw)
    exact (hcont.integrable_of_hasCompactSupport hcs.mul_right).integrableOn
  have hadd : (∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) + (∫ z in Ω, φ z * Laplacian.laplacian w z) = 0 := by
    rw [← integral_add hint1 hint2]
    exact hΩ_zero
  linarith

theorem ibp_hasZeroTraceGradient (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) {w : Space n → ℝ} (hw : ContDiff ℝ 2 w) :
    ∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ = - ∫ z in Ω, u z * Laplacian.laplacian w z := by
  let μ := volume.restrict Ω
  obtain ⟨hu2, hDu2, happrox⟩ := hu
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hfin : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  -- Bound OMA.S_arxiv_1909_04872.gradient w and Laplacian.laplacian w on closure Ω
  obtain ⟨M₁', hM₁'⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 1) hw).continuous.continuousOn
  obtain ⟨M₂', hM₂'⟩ := hcl_compact.exists_bound_of_continuousOn
    (continuous_laplacian hw).continuousOn
  let M := max 1 (max M₁' M₂')
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgw_mem : MemLp (OMA.S_arxiv_1909_04872.gradient w) 2 μ := by
    refine MemLp.of_bound (contDiff_gradient (k := 1) hw).continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hM₁' z (subset_closure hz)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hlap_mem : MemLp (Laplacian.laplacian w) 2 μ := by
    refine MemLp.of_bound (continuous_laplacian hw).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hM₂' z (subset_closure hz)).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Show |(∫ ⟪Du, ∇w⟫) + (∫ u Δw)| < ε for every ε > 0
  suffices hzero : (∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) + (∫ z in Ω, u z * Laplacian.laplacian w z) = 0 by linarith
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_zero_right, Real.norm_eq_abs]
  -- Pick η > 0 so η * (C_g + C_l) ≤ ε
  let C_g := (eLpNorm (OMA.S_arxiv_1909_04872.gradient w) 2 μ).toReal + 1
  let C_l := (eLpNorm (Laplacian.laplacian w) 2 μ).toReal + 1
  have hCg_pos : 0 < C_g := by positivity
  have hCl_pos : 0 < C_l := by positivity
  let η : ℝ := ε / (C_g + C_l)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_sub, hφ_u, hφ_Du⟩ := happrox (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
  have hibp_φ : (∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) + (∫ z in Ω, φ z * Laplacian.laplacian w z) = 0 := by
    have := ibp_compactSupport hn hopen (hφ_cd.of_le (by simp)) hφ_cs hφ_sub hw
    linarith
  obtain ⟨B_φ, hB_φ⟩ := hcl_compact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  have hφ_mem : MemLp φ 2 μ :=
    MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable B_φ
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
          exact hB_φ z (subset_closure hz))
  obtain ⟨B_gφ, hB_gφ⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.continuousOn
  have hgφ_mem : MemLp (OMA.S_arxiv_1909_04872.gradient φ) 2 μ :=
    MemLp.of_bound (contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.aestronglyMeasurable B_gφ
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
          exact hB_gφ z (subset_closure hz))
  have hint_inner : ∀ {F G : Space n → Space n}, MemLp F 2 μ → MemLp G 2 μ →
      Integrable (fun z => ⟪F z, G z⟫_ℝ) μ := fun {F G} hF hG =>
    (hF.norm.integrable_mul hG.norm).mono'
      (continuous_inner.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
      (Eventually.of_forall fun z => norm_inner_le_norm (F z) (G z))
  have hint_Du : Integrable (fun z => ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) μ := hint_inner hDu2 hgw_mem
  have hint_gφ : Integrable (fun z => ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) μ := hint_inner hgφ_mem hgw_mem
  have hint_u : Integrable (fun z => u z * Laplacian.laplacian w z) μ := hu2.integrable_mul hlap_mem
  have hint_φ : Integrable (fun z => φ z * Laplacian.laplacian w z) μ := hφ_mem.integrable_mul hlap_mem
  have hdiff1 : |(∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) - (∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ)| ≤
      η * C_g := by
    rw [← integral_sub hint_Du hint_gφ]
    calc |∫ z, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ - ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ ∂μ|
        ≤ ∫ z, |⟪Du z - OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ| ∂μ := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; ext z; rw [inner_sub_left]
      _ ≤ ∫ z, ‖Du z - OMA.S_arxiv_1909_04872.gradient φ z‖ * ‖OMA.S_arxiv_1909_04872.gradient w z‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hDu2.sub hgφ_mem).norm.integrable_mul hgw_mem.norm) (Eventually.of_forall fun z => ?_)
          exact abs_real_inner_le_norm _ _
      _ ≤ (eLpNorm (fun z => Du z - OMA.S_arxiv_1909_04872.gradient φ z) 2 μ).toReal * (eLpNorm (OMA.S_arxiv_1909_04872.gradient w) 2 μ).toReal := by
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (f := fun z => ‖Du z - OMA.S_arxiv_1909_04872.gradient φ z‖ₑ) (g := fun z => ‖OMA.S_arxiv_1909_04872.gradient w z‖ₑ)
            (hDu2.sub hgφ_mem).aestronglyMeasurable.enorm hgw_mem.aestronglyMeasurable.enorm
          have h1 : ENNReal.ofReal (∫ z, ‖Du z - OMA.S_arxiv_1909_04872.gradient φ z‖ * ‖OMA.S_arxiv_1909_04872.gradient w z‖ ∂μ) =
              ∫⁻ z, ‖Du z - OMA.S_arxiv_1909_04872.gradient φ z‖ₑ * ‖OMA.S_arxiv_1909_04872.gradient w z‖ₑ ∂μ := by
            have hint_prod : Integrable (fun z => ‖Du z - OMA.S_arxiv_1909_04872.gradient φ z‖ * ‖OMA.S_arxiv_1909_04872.gradient w z‖) μ :=
              (hDu2.sub hgφ_mem).norm.integrable_mul hgw_mem.norm
            rw [ofReal_integral_eq_lintegral_ofReal hint_prod
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hne1 : eLpNorm (fun z => Du z - OMA.S_arxiv_1909_04872.gradient φ z) 2 μ ≠ ⊤ := (hDu2.sub hgφ_mem).eLpNorm_lt_top.ne
          have hne2 : eLpNorm (OMA.S_arxiv_1909_04872.gradient w) 2 μ ≠ ⊤ := hgw_mem.eLpNorm_lt_top.ne
          have hle_e : ENNReal.ofReal (∫ z, ‖Du z - OMA.S_arxiv_1909_04872.gradient φ z‖ * ‖OMA.S_arxiv_1909_04872.gradient w z‖ ∂μ) ≤
              eLpNorm (fun z => Du z - OMA.S_arxiv_1909_04872.gradient φ z) 2 μ * eLpNorm (OMA.S_arxiv_1909_04872.gradient w) 2 μ := by
            rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simpa [ENNReal.toReal_ofNat] using hcs
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hle_e
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.toReal_mul] at htr
      _ ≤ η * C_g := by
          have h1 : (eLpNorm (fun z => Du z - OMA.S_arxiv_1909_04872.gradient φ z) 2 μ).toReal ≤ η := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_Du.le
            rwa [ENNReal.toReal_ofReal hη_pos.le] at this
          have h2 : (eLpNorm (OMA.S_arxiv_1909_04872.gradient w) 2 μ).toReal ≤ C_g := by dsimp [C_g]; linarith
          exact mul_le_mul h1 h2 ENNReal.toReal_nonneg hη_pos.le
  have hdiff2 : |(∫ z in Ω, u z * Laplacian.laplacian w z) - (∫ z in Ω, φ z * Laplacian.laplacian w z)| ≤ η * C_l := by
    rw [← integral_sub hint_u hint_φ]
    calc |∫ z, (u z * Laplacian.laplacian w z - φ z * Laplacian.laplacian w z) ∂μ|
        ≤ ∫ z, ‖u z - φ z‖ * ‖Laplacian.laplacian w z‖ ∂μ := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; ext z
          rw [← sub_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (eLpNorm (fun z => u z - φ z) 2 μ).toReal * (eLpNorm (Laplacian.laplacian w) 2 μ).toReal := by
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (f := fun z => ‖u z - φ z‖ₑ) (g := fun z => ‖Laplacian.laplacian w z‖ₑ)
            (hu2.sub hφ_mem).aestronglyMeasurable.enorm hlap_mem.aestronglyMeasurable.enorm
          have h1 : ENNReal.ofReal (∫ z, ‖u z - φ z‖ * ‖Laplacian.laplacian w z‖ ∂μ) =
              ∫⁻ z, ‖u z - φ z‖ₑ * ‖Laplacian.laplacian w z‖ₑ ∂μ := by
            have hint_prod : Integrable (fun z => ‖u z - φ z‖ * ‖Laplacian.laplacian w z‖) μ :=
              (hu2.sub hφ_mem).norm.integrable_mul hlap_mem.norm
            rw [ofReal_integral_eq_lintegral_ofReal hint_prod
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hne1 : eLpNorm (fun z => u z - φ z) 2 μ ≠ ⊤ := (hu2.sub hφ_mem).eLpNorm_lt_top.ne
          have hne2 : eLpNorm (Laplacian.laplacian w) 2 μ ≠ ⊤ := hlap_mem.eLpNorm_lt_top.ne
          have hle_e : ENNReal.ofReal (∫ z, ‖u z - φ z‖ * ‖Laplacian.laplacian w z‖ ∂μ) ≤
              eLpNorm (fun z => u z - φ z) 2 μ * eLpNorm (Laplacian.laplacian w) 2 μ := by
            rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simpa [ENNReal.toReal_ofNat] using hcs
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hle_e
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.toReal_mul] at htr
      _ ≤ η * C_l := by
          have h1 : (eLpNorm (fun z => u z - φ z) 2 μ).toReal ≤ η := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_u.le
            rwa [ENNReal.toReal_ofReal hη_pos.le] at this
          have h2 : (eLpNorm (Laplacian.laplacian w) 2 μ).toReal ≤ C_l := by dsimp [C_l]; linarith
          exact mul_le_mul h1 h2 ENNReal.toReal_nonneg hη_pos.le
  have hsum_eq : (∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) + (∫ z in Ω, u z * Laplacian.laplacian w z) =
      ((∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) - (∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ)) +
      ((∫ z in Ω, u z * Laplacian.laplacian w z) - (∫ z in Ω, φ z * Laplacian.laplacian w z)) := by linarith [hibp_φ]
  rw [hsum_eq]
  calc |((∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) - (∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ)) +
        ((∫ z in Ω, u z * Laplacian.laplacian w z) - (∫ z in Ω, φ z * Laplacian.laplacian w z))|
      ≤ |(∫ z in Ω, ⟪Du z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ) - (∫ z in Ω, ⟪OMA.S_arxiv_1909_04872.gradient φ z, OMA.S_arxiv_1909_04872.gradient w z⟫_ℝ)| +
        |(∫ z in Ω, u z * Laplacian.laplacian w z) - (∫ z in Ω, φ z * Laplacian.laplacian w z)| := abs_add_le _ _
    _ ≤ η * C_g + η * C_l := add_le_add hdiff1 hdiff2
    _ = ε := by dsimp only [η]; field_simp [(by linarith : C_g + C_l ≠ 0)]

/-- Mollification puts any C¹ compactly supported function in Ω into HasZeroTraceGradient. -/
theorem hasZeroTraceGradient_of_contDiff_compactSupport {Ω : Set (Space n)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω) :
    HasZeroTraceGradient Ω f (OMA.S_arxiv_1909_04872.gradient f) := by
  let μ := volume.restrict Ω
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hμ_lt : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ_lt⟩
  obtain ⟨Bf, hBf⟩ := hcl_compact.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hgf_cont : Continuous (OMA.S_arxiv_1909_04872.gradient f) := (contDiff_gradient (k := 0) hf).continuous
  obtain ⟨Bgf, hBgf⟩ := hcl_compact.exists_bound_of_continuousOn hgf_cont.continuousOn
  refine ⟨MemLp.of_bound hf.continuous.aestronglyMeasurable Bf
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBf z (subset_closure hz)),
    MemLp.of_bound hgf_cont.aestronglyMeasurable Bgf
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBgf z (subset_closure hz)), ?_⟩
  intro ε hε
  -- Find η > 0 so ENNReal.ofReal η * (μ univ)^(1/2) < ε
  let vol_r : ℝ := (μ univ).toReal ^ (1 / 2 : ℝ) + 1
  have hvol_pos : 0 < vol_r := by positivity
  obtain ⟨η, hη_pos, hη_lt⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * (μ univ) ^ (1 / 2 : ℝ) < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_lt.ne)⟩
    · let εr : ℝ := ε.toReal
      have hεr_pos : 0 < εr := ENNReal.toReal_pos hε.ne' hε_top
      refine ⟨εr / (2 * vol_r), div_pos hεr_pos (by positivity), ?_⟩
      have hμr : (μ univ) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((μ univ).toReal ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hμ_lt.ne]
      rw [hμr, ← ENNReal.ofReal_mul (by positivity), show ε = ENNReal.ofReal εr from (ENNReal.ofReal_toReal hε_top).symm]
      apply (ENNReal.ofReal_lt_ofReal_iff hεr_pos).mpr
      have hle : (μ univ).toReal ^ (1 / 2 : ℝ) < vol_r := by dsimp [vol_r]; linarith
      have h1 : εr / (2 * vol_r) * (μ univ).toReal ^ (1 / 2 : ℝ) < εr / (2 * vol_r) * vol_r :=
        mul_lt_mul_of_pos_left hle (div_pos hεr_pos (by positivity))
      have h2 : εr / (2 * vol_r) * vol_r = εr / 2 := by field_simp [hvol_pos.ne']
      linarith
  -- Uniform continuity of f and OMA.S_arxiv_1909_04872.gradient f
  have huc_f := hcs.uniformContinuous_of_continuous hf.continuous
  have hcs_gf : HasCompactSupport (OMA.S_arxiv_1909_04872.gradient f) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs ?_
    intro z hz
    by_contra hnot
    have hev : f =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ f z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hz (by ext i; simp [OMA.S_arxiv_1909_04872.gradient, hfd])
  have huc_gf := hcs_gf.uniformContinuous_of_continuous hgf_cont
  rw [Metric.uniformContinuous_iff] at huc_f huc_gf
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc_f η hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := huc_gf η hη_pos
  -- Distance from compact tsupport f to Ωᶜ is positive
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ : ∃ δ₃ > 0, ∀ z ∈ tsupport f, Metric.closedBall z δ₃ ⊆ Ω := by
    have hcov : tsupport f ⊆ ⋃ z : tsupport f, Metric.ball (z : Space n)
        ((Classical.choose (Metric.isOpen_iff.mp hopen z.1 (hsub z.2))) / 2) := by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self
        (half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hopen z (hsub hz))).1)⟩
    obtain ⟨U, hU⟩ := hcs.isCompact.elim_finite_subcover
      (fun z : tsupport f => Metric.ball (z : Space n)
        ((Classical.choose (Metric.isOpen_iff.mp hopen z.1 (hsub z.2))) / 2))
      (fun _ => Metric.isOpen_ball) hcov
    by_cases hUne : U.Nonempty
    · let rfun : tsupport f → ℝ := fun z =>
        (Classical.choose (Metric.isOpen_iff.mp hopen z.1 (hsub z.2))) / 4
      obtain ⟨z₀, hz₀U, hz₀_min⟩ := U.exists_min_image rfun hUne
      have hpos : 0 < rfun z₀ := by
        dsimp [rfun]; linarith [(Classical.choose_spec (Metric.isOpen_iff.mp hopen z₀.1 (hsub z₀.2))).1]
      refine ⟨rfun z₀, hpos, fun z hz y hy => ?_⟩
      obtain ⟨u, huU, hzu⟩ := mem_iUnion₂.mp (hU hz)
      have hspec := Classical.choose_spec (Metric.isOpen_iff.mp hopen u.1 (hsub u.2))
      apply hspec.2
      rw [Metric.mem_ball] at hzu ⊢
      have h1 : dist y z ≤ rfun u := (Metric.mem_closedBall.mp hy).trans (hz₀_min u huU)
      have h2 := dist_triangle y z u.1
      dsimp [rfun] at h1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      have := hU hz
      simp [hUne] at this
  let δ := min (min (δ₁ / 2) (δ₂ / 2)) (δ₃ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let b : ContDiffBump (0 : Space n) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let k : Space n → ℝ := b.normed volume
  let φ : Space n → ℝ := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hk_int : ∫ y, k y = 1 := b.integral_normed
  have hk_nn : ∀ y, 0 ≤ k y := fun y => b.nonneg_normed y
  have hk_supp : ∀ y, δ ≤ ‖y‖ → k y = 0 := fun y hy => by
    have hnot : y ∉ Function.support k := by
      rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right]; linarith
    exact Function.notMem_support.mp hnot
  have hφ_cd : ContDiff ℝ ∞ φ :=
    b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hf.continuous.locallyIntegrable
  have hφ_cs : HasCompactSupport φ :=
    b.hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hcs
  have hφ_sub : tsupport φ ⊆ Ω := by
    let S' : Set (Space n) := (fun p : Space n × Space n => p.1 + p.2) '' (Metric.closedBall 0 δ ×ˢ tsupport f)
    have hS'_compact : IsCompact S' :=
      ((isCompact_closedBall (0 : Space n) δ).prod hcs.isCompact).image continuous_add
    have hS'_sub : S' ⊆ Ω := by
      rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      apply hδ₃ y hy
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      have hx_le : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact hx_le.trans ((min_le_right _ _).trans (by linarith))
    have hsupp_sub : Function.support φ ⊆ S' := by
      intro z hz
      by_contra hz_not
      apply hz
      show ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (k t) (f (z - t)) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases ht : ‖t‖ ≤ δ
      · have hzt : z - t ∉ tsupport f := fun hmem => hz_not
          ⟨(t, z - t), ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using ht, hmem⟩, add_sub_cancel t z⟩
        rw [image_eq_zero_of_notMem_tsupport hzt, mul_zero]
      · rw [hk_supp t (le_of_not_ge ht), zero_mul]
    exact (closure_minimal hsupp_sub hS'_compact.isClosed).trans hS'_sub
  -- Pointwise bound |f x - φ x| ≤ η
  have hbd_f : ∀ x : Space n, ‖f x - φ x‖ ≤ η := by
    intro x
    have hint1 : Integrable (fun y => k y * f (x - y)) volume :=
      ((b.contDiff_normed (n := 0)).continuous.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        b.hasCompactSupport_normed.mul_right
    have hint2 : Integrable (fun y => k y * f x) volume :=
      ((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const (f x)
    have hdiff : φ x - f x = ∫ y, k y * (f (x - y) - f x) := by
      have h1 : φ x = ∫ y, k y * f (x - y) := rfl
      have h2 : ∫ y, k y * f x = f x := by rw [integral_mul_const, hk_int, one_mul]
      have hsub : (∫ y, k y * f (x - y)) - (∫ y, k y * f x) = ∫ y, k y * (f (x - y) - f x) := by
        rw [← integral_sub hint1 hint2]; congr 1; ext y; ring
      rw [h1, ← hsub, h2]
    rw [norm_sub_rev, hdiff]
    calc ‖∫ y, k y * (f (x - y) - f x)‖
        ≤ ∫ y, ‖k y * (f (x - y) - f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, k y * η := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const η)
            (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : ‖y‖ < δ
          · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hk_nn y)]
            refine mul_le_mul_of_nonneg_left ?_ (hk_nn y)
            have hdist : dist (x - y) x < δ₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hy.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
            rw [← dist_eq_norm]
            exact (hδ₁ hdist).le
          · rw [hk_supp y (not_lt.mp hy)]; simp
      _ = η := by rw [integral_mul_const, hk_int, one_mul]
  -- Pointwise bound ‖OMA.S_arxiv_1909_04872.gradient f x - OMA.S_arxiv_1909_04872.gradient φ x‖ ≤ η
  have hbd_gf : ∀ x : Space n, ‖OMA.S_arxiv_1909_04872.gradient f x - OMA.S_arxiv_1909_04872.gradient φ x‖ ≤ η := by
    intro x
    have hk_cont : Continuous k := (b.contDiff_normed (μ := volume) (n := 0)).continuous
    have hfd_conv := hcs.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (hk_cont.locallyIntegrable (μ := volume)) hf x
    have hgrad_eq : OMA.S_arxiv_1909_04872.gradient φ x = ∫ y, k y • OMA.S_arxiv_1909_04872.gradient f (x - y) := by
      have hconv_int : Integrable (fun y => k y • fderiv ℝ f (x - y)) volume := by
        have hcont : Continuous (fun y => k y • fderiv ℝ f (x - y)) :=
          (b.contDiff_normed (n := 0)).continuous.smul
            ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
      have hgrad_int : Integrable (fun y => k y • OMA.S_arxiv_1909_04872.gradient f (x - y)) volume := by
        have hcont : Continuous (fun y => k y • OMA.S_arxiv_1909_04872.gradient f (x - y)) :=
          (b.contDiff_normed (n := 0)).continuous.smul (hgf_cont.comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
      ext i
      change fderiv ℝ _ x (EuclideanSpace.single i 1) = _
      rw [hfd_conv.fderiv]
      change (((k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n), volume] fderiv ℝ f) x)
        (EuclideanSpace.single i 1)) = (∫ y, k y • OMA.S_arxiv_1909_04872.gradient f (x - y)) i
      have heval_l : ((k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n), volume] fderiv ℝ f) x)
          (EuclideanSpace.single i 1) =
          ∫ y, k y * fderiv ℝ f (x - y) (EuclideanSpace.single i 1) := by
        unfold convolution
        have hcongr : (fun t => ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n)) (k t) (fderiv ℝ f (x - t))) =
            fun t => k t • fderiv ℝ f (x - t) := by
          ext t v; simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.lsmul_apply]
        rw [hcongr]
        let ev : (Space n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
        simpa [ev] using (ev.integral_comp_comm hconv_int).symm
      have heval_r : (∫ y, k y • OMA.S_arxiv_1909_04872.gradient f (x - y)) i =
          ∫ y, k y * fderiv ℝ f (x - y) (EuclideanSpace.single i 1) := by
        let proj : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
        simpa [proj, OMA.S_arxiv_1909_04872.gradient] using (proj.integral_comp_comm hgrad_int).symm
      rw [heval_l, heval_r]
    have hint1 : Integrable (fun y => k y • OMA.S_arxiv_1909_04872.gradient f (x - y)) volume :=
      ((b.contDiff_normed (n := 0)).continuous.smul (hgf_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        b.hasCompactSupport_normed.smul_right
    have hint2 : Integrable (fun y => k y • OMA.S_arxiv_1909_04872.gradient f x) volume :=
      ((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).smul_const (OMA.S_arxiv_1909_04872.gradient f x)
    have hdiff : OMA.S_arxiv_1909_04872.gradient φ x - OMA.S_arxiv_1909_04872.gradient f x = ∫ y, k y • (OMA.S_arxiv_1909_04872.gradient f (x - y) - OMA.S_arxiv_1909_04872.gradient f x) := by
      have h2 : ∫ y, k y • OMA.S_arxiv_1909_04872.gradient f x = OMA.S_arxiv_1909_04872.gradient f x := by rw [integral_smul_const, hk_int, one_smul]
      have hsub : (∫ y, k y • OMA.S_arxiv_1909_04872.gradient f (x - y)) - (∫ y, k y • OMA.S_arxiv_1909_04872.gradient f x) =
          ∫ y, k y • (OMA.S_arxiv_1909_04872.gradient f (x - y) - OMA.S_arxiv_1909_04872.gradient f x) := by
        rw [← integral_sub hint1 hint2]; congr 1; ext y; rw [smul_sub]
      rw [hgrad_eq, ← hsub, h2]
    rw [norm_sub_rev, hdiff]
    calc ‖∫ y, k y • (OMA.S_arxiv_1909_04872.gradient f (x - y) - OMA.S_arxiv_1909_04872.gradient f x)‖
        ≤ ∫ y, ‖k y • (OMA.S_arxiv_1909_04872.gradient f (x - y) - OMA.S_arxiv_1909_04872.gradient f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, k y * η := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const η)
            (Eventually.of_forall fun y => ?_)
          dsimp only
          by_cases hy : ‖y‖ < δ
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk_nn y)]
            refine mul_le_mul_of_nonneg_left ?_ (hk_nn y)
            have hdist : dist (x - y) x < δ₂ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hy.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (by linarith)))
            rw [← dist_eq_norm]
            exact (hδ₂ hdist).le
          · rw [hk_supp y (not_lt.mp hy)]; simp
      _ = η := by rw [integral_mul_const, hk_int, one_mul]
  refine ⟨φ, hφ_cd, hφ_cs, hφ_sub, ?_, ?_⟩
  · have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := fun z => f z - φ z) (C := η)
      (Eventually.of_forall hbd_f)
    rw [ENNReal.toReal_ofNat, ← one_div, mul_comm] at h1
    exact h1.trans_lt hη_lt
  · have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := fun z => OMA.S_arxiv_1909_04872.gradient f z - OMA.S_arxiv_1909_04872.gradient φ z) (C := η)
      (Eventually.of_forall hbd_gf)
    rw [ENNReal.toReal_ofNat, ← one_div, mul_comm] at h1
    exact h1.trans_lt hη_lt


def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ (C : ℝ) (w : Space n → ℝ),
      0 < C ∧ Continuous w ∧
      (∀ z ∈ Ω, 0 ≤ w z ∧ w z ≤ C * Metric.infDist z (frontier Ω)) ∧
      ∀ (g φ : Space n → ℝ), Integrable g (volume.restrict Ω) →
        (∀ᵐ z ∂volume.restrict Ω, g z ≤ Metric.infDist z (frontier Ω) ^ (-γ)) →
        ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∀ z ∈ Ω, 0 ≤ φ z) →
        (∫ z in Ω, g z * φ z) ≤ ∫ z in Ω, w z * (-Laplacian.laplacian φ z)

/- The remaining estimate involves only nonnegative sources. It has no singular
absorption or exponent parameter. A Sobolev function with zero trace below v
provides the nonnegative boundary condition for the supersolution v. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
    ∃ c : ℝ, 0 < c ∧
    ∀ (v u h : Space n → ℝ) (Du : Space n → Space n),
      let μ := volume.restrict Ω
      let d := fun z => Metric.infDist z (frontier Ω)
      MemLp v ⊤ μ → HasZeroTraceGradient Ω u Du → (∀ᵐ z ∂μ, u z ≤ v z) →
      MemLp h ⊤ μ → (∀ᵐ z ∂μ, 0 ≤ h z) → Integrable (fun z => d z * h z) μ →
      (∀ φ : Space n → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∀ z ∈ Ω, 0 ≤ φ z) →
        (∫ z in Ω, h z * φ z) ≤ ∫ z in Ω, v z * (-Laplacian.laplacian φ z)) →
      ∀ᵐ z ∂μ, (c * (∫ y in Ω, d y * h y)) * d z ≤ v z

theorem main : H1 → H2 → OMA.R_arxiv_1909_04872_R1_H1_R1.H2 := by
  intro hb hp n hn Ω hΩ γ hγ
  obtain ⟨C, w, hC, hw, hwd, hbarrier⟩ := hb n hn Ω hΩ γ hγ
  obtain ⟨c, hc, hpositive⟩ := hp n hn Ω hΩ
  refine ⟨c, C, hc, hC, ?_⟩
  intro ℓ hℓ u g h Du μ d hu hub hhb hg hsign hdhi hweak R
  have hopen := hΩ.1
  have hbdd := hΩ.2.2.1
  have hcl := hbdd.isCompact_closure
  have hm : ∀ᵐ z ∂μ, z ∈ Ω := ae_restrict_mem hopen.measurableSet
  have hfin : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl.measure_lt_top⟩
  let v : Space n → ℝ := fun z => u z + w z
  let f : Space n → ℝ := fun z => ℓ * h z
  obtain ⟨B, hB⟩ := hcl.exists_bound_of_continuousOn hw.continuousOn
  have hwb : MemLp w ⊤ μ :=
    MemLp.of_bound hw.aestronglyMeasurable B (hm.mono fun z hz => hB z (subset_closure hz))
  have hvb : MemLp v ⊤ μ := hub.add hwb
  have huv : ∀ᵐ z ∂μ, u z ≤ v z := hm.mono fun z hz => le_add_of_nonneg_right (hwd z hz).1
  have hfb : MemLp f ⊤ μ := hhb.const_mul ℓ
  have hf : ∀ᵐ z ∂μ, 0 ≤ f z := hsign.mono fun z hz => mul_nonneg hℓ.le hz.1
  have hdf : Integrable (fun z => d z * f z) μ := by
    convert hdhi.const_mul ℓ using 1
    ext z
    dsimp [f]
    ring
  have hdist : ∀ φ : Space n → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∀ z ∈ Ω, 0 ≤ φ z) →
      (∫ z in Ω, f z * φ z) ≤ ∫ z in Ω, v z * (-Laplacian.laplacian φ z) := by
    intro φ hφ hcs hsub hφn
    have ht := hasZeroTraceGradient_of_contDiff_compactSupport hopen hbdd (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hcs hsub
    obtain ⟨_, hhφ, he⟩ := hweak φ (OMA.S_arxiv_1909_04872.gradient φ) ht
    rw [ibp_hasZeroTraceGradient hn hopen hbdd hu hφ] at he
    have hwφ := hbarrier g φ hg (hsign.mono fun _ hz => hz.2.2) hφ hcs hsub hφn
    obtain ⟨M, hM⟩ := hcl.exists_bound_of_continuousOn (continuous_laplacian hφ).neg.continuousOn
    have hL : MemLp (fun z => -Laplacian.laplacian φ z) ⊤ μ :=
      MemLp.of_bound (continuous_laplacian hφ).neg.aestronglyMeasurable M
        (hm.mono fun z hz => hM z (subset_closure hz))
    have hui : Integrable (fun z => u z * (-Laplacian.laplacian φ z)) μ := by
      convert (hu.1.integrable one_le_two).mul_of_top_right hL using 1
      ext z
      exact mul_comm _ _
    have hwi : Integrable (fun z => w z * (-Laplacian.laplacian φ z)) μ := by
      convert (hwb.integrable le_top).mul_of_top_right hL using 1
      ext z
      exact mul_comm _ _
    have hleft : (∫ z in Ω, f z * φ z) = ℓ * (∫ z in Ω, h z * φ z) := by
      simp only [f, mul_assoc, integral_const_mul]
    have hright : (∫ z in Ω, v z * (-Laplacian.laplacian φ z)) =
        -(∫ z in Ω, u z * Laplacian.laplacian φ z) + (∫ z in Ω, w z * (-Laplacian.laplacian φ z)) := by
      change (∫ z, (u z + w z) * (-Laplacian.laplacian φ z) ∂μ) = _
      simp only [add_mul]
      rw [integral_add hui hwi]
      simp only [mul_neg, integral_neg]
      rfl
    rw [hleft, hright]
    linarith
  have hlower := hpositive v u f Du hvb hu huv hfb hf hdf hdist
  have hmass : (∫ z in Ω, d z * f z) = R := by
    have eq : (fun z => d z * f z) = fun z => ℓ * (d z * h z) := by
      ext z
      dsimp [f]
      ring
    rw [eq, integral_const_mul]
  filter_upwards [hlower, hm] with z hz hzΩ
  change c * (∫ y in Ω, d y * f y) * d z ≤ u z + w z at hz
  rw [hmass] at hz
  have hwz := (hwd z hzΩ).2
  change (c * R - C) * d z ≤ u z
  rw [sub_mul]
  linarith

end

end OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1
