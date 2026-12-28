import OMAReductions.R_arxiv_1909_04872_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1909_04872_R1_H1_R1_H1

open OMA.S_arxiv_1909_04872 OMA.R_arxiv_1909_04872_R1 OMA.R_arxiv_1909_04872_R1_H1_R1
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Convolution

noncomputable section

variable {n : ℕ}

abbrev grad {n : ℕ} := @OMA.S_arxiv_1909_04872.gradient n

def coordDeriv (i : Fin n) (v : Space n → ℝ) (z : Space n) : ℝ :=
  fderiv ℝ v z (EuclideanSpace.single i 1)

def laplacian (v : Space n → ℝ) (z : Space n) : ℝ :=
  ∑ i : Fin n, coordDeriv i (coordDeriv i v) z

lemma gradient_apply (v : Space n → ℝ) (z : Space n) (i : Fin n) :
    grad v z i = coordDeriv i v z := rfl

lemma inner_gradient_eq_sum (u v : Space n → ℝ) (z : Space n) :
    ⟪grad u z, grad v z⟫_ℝ = ∑ i : Fin n, coordDeriv i u z * coordDeriv i v z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradient_apply, mul_comm]

lemma inner_gradient_vec_eq_fderiv {v : Space n → ℝ} {z : Space n}
    (w : Space n) :
    ⟪grad v z, w⟫_ℝ = fderiv ℝ v z w := by
  have hw : w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, gradient_apply, coordDeriv, RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_sq_gradient (v : Space n → ℝ) (z : Space n) :
    ‖grad v z‖ ^ 2 = ∑ i : Fin n, coordDeriv i v z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma contDiff_coordDeriv {k : ℕ∞} {v : Space n → ℝ} (hv : ContDiff ℝ (k + 1) v) (i : Fin n) :
    ContDiff ℝ k (coordDeriv i v) := by
  have h1 : ContDiff ℝ k (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp h1

lemma contDiff_gradient {k : ℕ∞} {v : Space n → ℝ} (hv : ContDiff ℝ (k + 1) v) :
    ContDiff ℝ k (grad v) := by
  have h1 : ContDiff ℝ k (fun z (i : Fin n) => coordDeriv i v z) :=
    contDiff_pi.mpr fun i => contDiff_coordDeriv hv i
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.comp h1

lemma continuous_laplacian {v : Space n → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (laplacian v) := by
  unfold laplacian
  refine continuous_finset_sum _ fun i _ => ?_
  have h1 : ContDiff ℝ 1 (coordDeriv i v) := contDiff_coordDeriv (k := 1) hv i
  exact (contDiff_coordDeriv (k := 0) h1 i).continuous

lemma coordDeriv_mul {u v : Space n → ℝ} {z : Space n}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (i : Fin n) :
    coordDeriv i (fun x => u x * v x) z = coordDeriv i u z * v z + u z * coordDeriv i v z := by
  unfold coordDeriv
  rw [fderiv_fun_mul hu hv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma coordDeriv_comp_real {f : ℝ → ℝ} {v : Space n → ℝ} {z : Space n}
    (hf : DifferentiableAt ℝ f (v z)) (hv : DifferentiableAt ℝ v z) (i : Fin n) :
    coordDeriv i (fun x => f (v x)) z = deriv f (v z) * coordDeriv i v z := by
  unfold coordDeriv
  have h := (hf.hasDerivAt.comp_hasFDerivAt z hv.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ v) z (EuclideanSpace.single i 1) = _
  rw [h]
  simp [smul_eq_mul, mul_comm]

lemma laplacian_comp_real {f : ℝ → ℝ} {v : Space n → ℝ} {z : Space n}
    (hf : ContDiff ℝ 2 f) (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => f (v x)) z =
      deriv f (v z) * laplacian v z + deriv (deriv f) (v z) * ‖grad v z‖ ^ 2 := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : Differentiable ℝ (deriv f) := by
    have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2, contDiff_succ_iff_deriv] at hf
    exact hf.2.2.differentiable one_ne_zero
  have hstep : ∀ i : Fin n, coordDeriv i (fun x => f (v x)) =
      fun x => deriv f (v x) * coordDeriv i v x := by
    intro i; ext x
    exact coordDeriv_comp_real (hf1 (v x)) (hv1 x) i
  unfold laplacian
  rw [norm_sq_gradient, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hstep i]
  have hci : DifferentiableAt ℝ (coordDeriv i v) z :=
    ((contDiff_coordDeriv (k := 1) hv i).differentiable (by norm_num)) z
  have hdfc : DifferentiableAt ℝ (fun x => deriv f (v x)) z := (hf' (v z)).comp z (hv1 z)
  rw [coordDeriv_mul hdfc hci i, coordDeriv_comp_real (hf' (v z)) (hv1 z) i]
  ring

/-! Part A: Smooth boundary-distance defining function -/

lemma ball_infDist_subset {Ω : Set (Space n)} (hopen : IsOpen Ω) {z : Space n} (hz : z ∈ Ω) :
    Metric.ball z (Metric.infDist z (frontier Ω)) ⊆ Ω := by
  let B := Metric.ball z (Metric.infDist z (frontier Ω))
  have hdisj : Disjoint B (frontier Ω) := by
    rw [Set.disjoint_left]
    intro w hw hfr
    have hle : Metric.infDist z (frontier Ω) ≤ dist z w := Metric.infDist_le_dist_of_mem hfr
    rw [Metric.mem_ball, dist_comm] at hw
    exact not_le.mpr hw hle
  intro y hy
  by_contra hyΩ
  have hrad : 0 < Metric.infDist z (frontier Ω) :=
    lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
  have hpc : IsPreconnected B := (convex_ball z _).isPreconnected
  have hsub : B ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro w hw
    by_cases hwcl : w ∈ closure Ω
    · left
      by_contra hwΩ
      exact Set.disjoint_left.mp hdisj hw ⟨hwcl, fun h => hwΩ (interior_subset h)⟩
    · exact Or.inr hwcl
  have hne1 : (B ∩ Ω).Nonempty := ⟨z, Metric.mem_ball_self hrad, hz⟩
  have hne2 : (B ∩ (closure Ω)ᶜ).Nonempty := by
    refine ⟨y, hy, fun hycl => ?_⟩
    exact Set.disjoint_left.mp hdisj hy ⟨hycl, fun h => hyΩ (interior_subset h)⟩
  obtain ⟨w, _, hw1, hw2⟩ := hpc Ω (closure Ω)ᶜ hopen isClosed_closure.isOpen_compl hsub hne1 hne2
  exact hw2 (subset_closure hw1)

theorem exists_smooth_defining_fn (hn : 2 ≤ n) {Ω : Set (Space n)} (hΩ : IsC2Domain Ω) :
    let d := fun z => Metric.infDist z (frontier Ω)
    ∃ (ψ : Space n → ℝ) (c₀ C₀ c₁ M₀ δ₀ : ℝ),
      0 < c₀ ∧ 0 < C₀ ∧ 0 < c₁ ∧ 0 < M₀ ∧ 0 < δ₀ ∧
      ContDiff ℝ 2 ψ ∧
      (∀ z ∈ frontier Ω, ψ z = 0) ∧
      (∀ z ∈ Ω, c₀ * d z ≤ ψ z ∧ ψ z ≤ C₀ * d z) ∧
      (∀ z ∈ Ω, d z ≤ δ₀ → c₁ ≤ ‖grad ψ z‖) ∧
      (∀ z ∈ Ω, |laplacian ψ z| ≤ M₀) := by
  intro d
  obtain ⟨hopen, hconn, hbdd, hbdry⟩ := hΩ
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfr_ne : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr
    ⟨hconn.nonempty, fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ hbdd)⟩
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hfr_compact : IsCompact (frontier Ω) :=
    hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_not_mem : ∀ z ∈ frontier Ω, z ∉ Ω := fun z hz h => hz.2 (hopen.interior_eq.symm ▸ h)
  have hchart : ∀ z ∈ frontier Ω, ∃ (V : Set (Space n)) (g : Space n → ℝ) (b : ContDiffBump z),
      IsOpen V ∧ z ∈ V ∧ Metric.closedBall z b.rOut ⊆ V ∧
      ContDiffOn ℝ 2 g V ∧ g z = 0 ∧
      (∀ y ∈ Metric.closedBall z b.rOut, fderiv ℝ g y ≠ 0) ∧
      (∀ y ∈ V, y ∈ Ω ↔ g y < 0) := by
    intro z hz
    obtain ⟨V, g, hVo, hzV, hgc, hgz, hgf, hiff⟩ := hbdry z hz
    have hcont_fd : ContinuousAt (fderiv ℝ g) z :=
      ((hgc.contDiffAt (hVo.mem_nhds hzV)).fderiv_right (m := 1) (by decide)).continuousAt
    have hnhds_ne : ∀ᶠ y in 𝓝 z, fderiv ℝ g y ≠ 0 :=
      hcont_fd.eventually (isOpen_ne.mem_nhds hgf)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hVo.mem_nhds hzV) hnhds_ne)
    refine ⟨V, g, ⟨r / 4, r / 2, by positivity, by linarith⟩, hVo, hzV, ?_, hgc, hgz, ?_, hiff⟩
    · intro y hy
      exact (hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))).1
    · intro y hy
      exact (hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith))).2
  choose V g b hVo hzV hbV hgc hgz hgf hiff using hchart
  have hcov_fr : frontier Ω ⊆ ⋃ z : frontier Ω, Metric.ball (z : Space n) (b z.1 z.2).rIn := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (b z hz).rIn_pos⟩
  obtain ⟨S, hS⟩ := hfr_compact.elim_finite_subcover
    (fun z : frontier Ω => Metric.ball (z : Space n) (b z.1 z.2).rIn)
    (fun _ => Metric.isOpen_ball) hcov_fr
  have hpiece_cd : ∀ s : frontier Ω, ContDiff ℝ 2 (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) := by
    intro s
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V s.1 s.2
    · exact (b s.1 s.2).contDiffAt.mul ((hgc s.1 s.2).contDiffAt ((hVo s.1 s.2).mem_nhds hy)).neg
    · have hnot : y ∉ Metric.closedBall s.1 (b s.1 s.2).rOut := fun h => hy (hbV s.1 s.2 h)
      have hev : (fun x => (b s.1 s.2) x * (-g s.1 s.2 x)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with x hx
        have hx' : (b s.1 s.2).rOut ≤ dist x s.1 := le_of_lt (not_le.mp hx)
        simp [(b s.1 s.2).zero_of_le_dist hx']
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hg_zero_fr : ∀ (s : frontier Ω) {y : Space n}, y ∈ V s.1 s.2 → y ∈ frontier Ω →
      g s.1 s.2 y = 0 := by
    intro s y hyV hyfr
    have hge : 0 ≤ g s.1 s.2 y := not_lt.mp ((hiff s.1 s.2 y hyV).not.mp (hfr_not_mem y hyfr))
    have hle : g s.1 s.2 y ≤ 0 := by
      have hcont : ContinuousAt (g s.1 s.2) y :=
        ((hgc s.1 s.2).continuousOn).continuousAt ((hVo s.1 s.2).mem_nhds hyV)
      have hmem : y ∈ closure Ω := hyfr.1
      rw [mem_closure_iff_seq_limit] at hmem
      obtain ⟨u, huΩ, hu_lim⟩ := hmem
      have hev : ∀ᶠ k in atTop, g s.1 s.2 (u k) ≤ 0 := by
        filter_upwards [hu_lim.eventually ((hVo s.1 s.2).mem_nhds hyV)] with k hk
        exact ((hiff s.1 s.2 (u k) hk).mp (huΩ k)).le
      exact le_of_tendsto (hcont.tendsto.comp hu_lim) hev
    exact le_antisymm hle hge
  let U_fr : Set (Space n) := ⋃ s ∈ S, Metric.ball (s : Space n) (b s.1 s.2).rIn
  let K_int : Set (Space n) := closure Ω \ U_fr
  have hU_fr_open : IsOpen U_fr := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK_int_compact : IsCompact K_int := hcl_compact.diff hU_fr_open
  have hK_int_sub : K_int ⊆ Ω := by
    intro y ⟨hycl, hynU⟩
    by_contra hyΩ
    have hyfr : y ∈ frontier Ω := ⟨hycl, fun h => hyΩ (interior_subset h)⟩
    exact hynU (hS hyfr)
  have hint_bump : ∀ y ∈ K_int, ∃ bi : ContDiffBump y, Metric.closedBall y bi.rOut ⊆ Ω := by
    intro y hy
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y (hK_int_sub hy)
    refine ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, ?_⟩
    intro x hx
    exact hr_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  choose bi hbi_sub using hint_bump
  obtain ⟨T, hT⟩ := hK_int_compact.elim_finite_subcover
    (fun y : K_int => Metric.ball (y : Space n) (bi y.1 y.2).rIn)
    (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (bi y hy).rIn_pos⟩)
  let χ₀ : Space n → ℝ := fun y => ∑ t ∈ T, (bi t.1 t.2) y
  let ψ : Space n → ℝ := fun y => χ₀ y + ∑ s ∈ S, (b s.1 s.2) y * (-g s.1 s.2 y)
  have hχ₀_cd : ContDiff ℝ 2 χ₀ :=
    ContDiff.sum fun t _ => (bi t.1 t.2).contDiff
  have hψ_cd : ContDiff ℝ 2 ψ :=
    hχ₀_cd.add (ContDiff.sum fun s _ => hpiece_cd s)
  have hχ₀_zero_nhds : ∀ z ∈ frontier Ω, χ₀ =ᶠ[𝓝 z] 0 := by
    intro z hz
    have hnot : ∀ t ∈ T, z ∉ Metric.closedBall t.1 (bi t.1 t.2).rOut := fun t _ h =>
      hfr_not_mem z hz (hbi_sub t.1 t.2 h)
    have hopen_c : IsOpen (⋂ t ∈ T, (Metric.closedBall t.1 (bi t.1 t.2).rOut)ᶜ) :=
      isOpen_biInter_finset fun t _ => Metric.isClosed_closedBall.isOpen_compl
    have hz_mem : z ∈ ⋂ t ∈ T, (Metric.closedBall t.1 (bi t.1 t.2).rOut)ᶜ :=
      mem_iInter₂.mpr hnot
    filter_upwards [hopen_c.mem_nhds hz_mem] with y hy
    simp only [Pi.zero_apply, χ₀]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hy' : y ∉ Metric.closedBall t.1 (bi t.1 t.2).rOut := by
      simpa using mem_iInter₂.mp hy t ht
    exact (bi t.1 t.2).zero_of_le_dist (le_of_lt (not_le.mp hy'))
  have hψ_fr : ∀ z ∈ frontier Ω, ψ z = 0 := by
    intro z hz
    have h0 : χ₀ z = 0 := (hχ₀_zero_nhds z hz).eq_of_nhds
    simp only [ψ, h0, zero_add]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : z ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
    · rw [hg_zero_fr s (hbV s.1 s.2 hs) hz]; simp
    · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
  have hψ_pos : ∀ z ∈ Ω, 0 < ψ z := by
    intro z hz
    have hterm_χ₀ : ∀ t ∈ T, 0 ≤ (bi t.1 t.2) z := fun t _ => (bi t.1 t.2).nonneg
    have hterm_S : ∀ s ∈ S, 0 ≤ (b s.1 s.2) z * (-g s.1 s.2 z) := by
      intro s _
      by_cases hs : z ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
      · exact mul_nonneg (b s.1 s.2).nonneg (neg_nonneg.mpr ((hiff s.1 s.2 z (hbV s.1 s.2 hs)).mp hz).le)
      · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
    by_cases hU : z ∈ U_fr
    · obtain ⟨s, hsS, hzb⟩ := mem_iUnion₂.mp hU
      have hpos_b : 0 < (b s.1 s.2) z :=
        (b s.1 s.2).pos_of_mem_ball (Metric.ball_subset_ball (b s.1 s.2).rIn_lt_rOut.le hzb)
      have hzV_s : z ∈ V s.1 s.2 :=
        hbV s.1 s.2 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (b s.1 s.2).rIn_lt_rOut.le hzb))
      have hpos_g : 0 < -g s.1 s.2 z := neg_pos.mpr ((hiff s.1 s.2 z hzV_s).mp hz)
      have hsum_pos : 0 < ∑ s' ∈ S, (b s'.1 s'.2) z * (-g s'.1 s'.2 z) :=
        Finset.sum_pos' hterm_S ⟨s, hsS, mul_pos hpos_b hpos_g⟩
      exact lt_of_lt_of_le hsum_pos (le_add_of_nonneg_left (Finset.sum_nonneg hterm_χ₀))
    · have hzK : z ∈ K_int := ⟨subset_closure hz, hU⟩
      obtain ⟨t, htT, hzt⟩ := mem_iUnion₂.mp (hT hzK)
      have hpos_bi : 0 < (bi t.1 t.2) z :=
        (bi t.1 t.2).pos_of_mem_ball (Metric.ball_subset_ball (bi t.1 t.2).rIn_lt_rOut.le hzt)
      have hχ₀_pos : 0 < χ₀ z := Finset.sum_pos' hterm_χ₀ ⟨t, htT, hpos_bi⟩
      exact lt_of_lt_of_le hχ₀_pos (le_add_of_nonneg_right (Finset.sum_nonneg hterm_S))
  have hgrad_ne : ∀ z ∈ frontier Ω, grad ψ z ≠ 0 := by
    intro z hz
    obtain ⟨s₀, hs₀S, hzs₀⟩ := mem_iUnion₂.mp (hS hz)
    have hzs₀_out : z ∈ Metric.ball s₀.1 (b s₀.1 s₀.2).rOut :=
      Metric.ball_subset_ball (b s₀.1 s₀.2).rIn_lt_rOut.le hzs₀
    have hzs₀_cl : z ∈ Metric.closedBall s₀.1 (b s₀.1 s₀.2).rOut :=
      Metric.ball_subset_closedBall hzs₀_out
    have hzs₀V : z ∈ V s₀.1 s₀.2 := hbV s₀.1 s₀.2 hzs₀_cl
    have hb₀_pos : 0 < (b s₀.1 s₀.2) z := (b s₀.1 s₀.2).pos_of_mem_ball hzs₀_out
    have hgf_z : fderiv ℝ (g s₀.1 s₀.2) z ≠ 0 := hgf s₀.1 s₀.2 z hzs₀_cl
    obtain ⟨v, hv_ne⟩ : ∃ v, fderiv ℝ (g s₀.1 s₀.2) z v ≠ 0 := by
      by_contra h
      push Not at h
      exact hgf_z (ContinuousLinearMap.ext h)
    let w : Space n := if fderiv ℝ (g s₀.1 s₀.2) z v < 0 then v else -v
    have hw_neg : fderiv ℝ (g s₀.1 s₀.2) z w < 0 := by
      dsimp only [w]
      split_ifs with h
      · exact h
      · rw [map_neg]
        exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp h) hv_ne.symm)
    have hg₀_diff : HasFDerivAt (g s₀.1 s₀.2) (fderiv ℝ (g s₀.1 s₀.2) z) z :=
      (((hgc s₀.1 s₀.2).contDiffAt ((hVo s₀.1 s₀.2).mem_nhds hzs₀V)).differentiableAt (by norm_num)).hasFDerivAt
    have hcurve_g₀ : HasDerivAt (fun t : ℝ => g s₀.1 s₀.2 (z + t • w)) (fderiv ℝ (g s₀.1 s₀.2) z w) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
      have hg₀_diff' : HasFDerivAt (g s₀.1 s₀.2) (fderiv ℝ (g s₀.1 s₀.2) z) (z + (0 : ℝ) • w) := by
        simpa using hg₀_diff
      exact hg₀_diff'.comp_hasDerivAt 0 hlin
    have hzero_g₀ : g s₀.1 s₀.2 (z + (0 : ℝ) • w) = 0 := by
      simpa using hg_zero_fr s₀ hzs₀V hz
    have hmem_Ω_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • w ∈ Ω := by
      have hslope : Tendsto (fun t : ℝ => (g s₀.1 s₀.2 (z + t • w) - 0) / t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ (g s₀.1 s₀.2) z w)) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcurve_g₀).mono_left
          (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
        refine hs.congr fun t => ?_
        rw [zero_add, hzero_g₀, smul_eq_mul, div_eq_inv_mul]
      have hV_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • w ∈ V s₀.1 s₀.2 := by
        have hcont_l : Continuous (fun t : ℝ => z + t • w) := by fun_prop
        have h0V : z + (0 : ℝ) • w ∈ V s₀.1 s₀.2 := by simpa using hzs₀V
        exact (hcont_l.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually ((hVo s₀.1 s₀.2).mem_nhds h0V)
      filter_upwards [hslope.eventually (gt_mem_nhds hw_neg), self_mem_nhdsWithin, hV_ev] with t ht htpos htV
      have hg_neg : g s₀.1 s₀.2 (z + t • w) < 0 := by
        have h1 : g s₀.1 s₀.2 (z + t • w) / t < 0 := by rwa [sub_zero] at ht
        have h2 := mul_lt_mul_of_pos_right h1 htpos
        rwa [div_mul_cancel₀ _ htpos.ne', zero_mul] at h2
      exact (hiff s₀.1 s₀.2 (z + t • w) htV).mpr hg_neg
    have hfd_χ₀ : fderiv ℝ χ₀ z = 0 := by
      rw [(hχ₀_zero_nhds z hz).fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    have hfd_piece : ∀ s ∈ S, 0 ≤ fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z w := by
      intro s _
      have hdiff_p : HasFDerivAt (fun y => (b s.1 s.2) y * (-g s.1 s.2 y))
          (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z) z :=
        ((hpiece_cd s).differentiable (by norm_num) z).hasFDerivAt
      have hcurve_p : HasDerivAt (fun t : ℝ => (b s.1 s.2) (z + t • w) * (-g s.1 s.2 (z + t • w)))
          (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z w) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
        have hdiff_p' : HasFDerivAt (fun y => (b s.1 s.2) y * (-g s.1 s.2 y))
            (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z) (z + (0 : ℝ) • w) := by
          simpa using hdiff_p
        exact hdiff_p'.comp_hasDerivAt 0 hlin
      have hp0 : (b s.1 s.2) z * (-g s.1 s.2 z) = 0 := by
        by_cases hs : z ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
        · rw [hg_zero_fr s (hbV s.1 s.2 hs) hz]; simp
        · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
      have hslope : Tendsto (fun t : ℝ => ((b s.1 s.2) (z + t • w) * (-g s.1 s.2 (z + t • w)) - 0) / t)
          (𝓝[>] 0) (𝓝 (fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z w)) := by
        have hp0' : (b s.1 s.2) (z + (0 : ℝ) • w) * (-g s.1 s.2 (z + (0 : ℝ) • w)) = 0 := by simpa using hp0
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcurve_p).mono_left
          (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
        refine hs.congr fun t => ?_
        rw [zero_add, hp0', smul_eq_mul, div_eq_inv_mul]
      refine ge_of_tendsto hslope ?_
      filter_upwards [hmem_Ω_ev, self_mem_nhdsWithin] with t htΩ htpos
      rw [sub_zero]
      apply div_nonneg _ htpos.le
      by_cases hs : z + t • w ∈ Metric.closedBall s.1 (b s.1 s.2).rOut
      · exact mul_nonneg (b s.1 s.2).nonneg
          (neg_nonneg.mpr ((hiff s.1 s.2 _ (hbV s.1 s.2 hs)).mp htΩ).le)
      · rw [(b s.1 s.2).zero_of_le_dist (le_of_lt (not_le.mp hs))]; simp
    have hfd_s₀ : 0 < fderiv ℝ (fun y => (b s₀.1 s₀.2) y * (-g s₀.1 s₀.2 y)) z w := by
      have hb_diff : DifferentiableAt ℝ (b s₀.1 s₀.2) z := ((b s₀.1 s₀.2).contDiffAt (n := 1)).differentiableAt one_ne_zero
      have hng_diff : DifferentiableAt ℝ (fun y => -g s₀.1 s₀.2 y) z := hg₀_diff.differentiableAt.neg
      rw [fderiv_fun_mul hb_diff hng_diff]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        hg_zero_fr s₀ hzs₀V hz, neg_zero, zero_mul, add_zero, fderiv_fun_neg, ContinuousLinearMap.neg_apply]
      exact mul_pos hb₀_pos (neg_pos.mpr hw_neg)
    have hfd_ψ_pos : 0 < fderiv ℝ ψ z w := by
      have hsum_diff : DifferentiableAt ℝ (fun y => ∑ s ∈ S, (b s.1 s.2) y * (-g s.1 s.2 y)) z :=
        DifferentiableAt.fun_sum fun s _ => (hpiece_cd s).differentiable (by norm_num) z
      have hχ_diff : DifferentiableAt ℝ χ₀ z := hχ₀_cd.differentiable (by norm_num) z
      have hψ_fd : fderiv ℝ ψ z = fderiv ℝ χ₀ z + ∑ s ∈ S, fderiv ℝ (fun y => (b s.1 s.2) y * (-g s.1 s.2 y)) z := by
        show fderiv ℝ (fun y => χ₀ y + ∑ s ∈ S, (b s.1 s.2) y * (-g s.1 s.2 y)) z = _
        rw [fderiv_fun_add hχ_diff hsum_diff, fderiv_fun_sum fun s _ => (hpiece_cd s).differentiable (by norm_num) z]
      rw [hψ_fd, hfd_χ₀, zero_add, ContinuousLinearMap.sum_apply]
      exact Finset.sum_pos' hfd_piece ⟨s₀, hs₀S, hfd_s₀⟩
    intro hzero
    rw [← inner_gradient_vec_eq_fderiv w, hzero, inner_zero_left] at hfd_ψ_pos
    exact lt_irrefl 0 hfd_ψ_pos
  obtain ⟨M₀', hM₀'⟩ := hcl_compact.exists_bound_of_continuousOn (continuous_laplacian hψ_cd).continuousOn
  let M₀ := max 1 M₀'
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₀_bound : ∀ z ∈ Ω, |laplacian ψ z| ≤ M₀ := fun z hz =>
    (show |laplacian ψ z| ≤ M₀' by simpa only [Real.norm_eq_abs] using hM₀' z (subset_closure hz)).trans
      (le_max_right _ _)
  have hcont_fdψ : Continuous (fderiv ℝ ψ) := (hψ_cd.fderiv_right (m := 1) (by decide)).continuous
  obtain ⟨L₀', hL₀'⟩ := hcl_compact.exists_bound_of_continuousOn hcont_fdψ.continuousOn
  let C₀ := max 1 L₀'
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨R_dom, hR_dom⟩ := hbdd.subset_closedBall (0 : Space n)
  have hcl_sub_ball : closure Ω ⊆ Metric.closedBall (0 : Space n) R_dom :=
    closure_minimal hR_dom Metric.isClosed_closedBall
  have hcomp_ball : IsCompact (Metric.closedBall (0 : Space n) R_dom) := isCompact_closedBall (0 : Space n) R_dom
  let hessNorm : Space n → ℝ := fun x => ∑ i : Fin n, ∑ j : Fin n, |coordDeriv i (coordDeriv j ψ) x|
  have hhess_cont : Continuous hessNorm :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((contDiff_coordDeriv (k := 0) (contDiff_coordDeriv (k := 1) hψ_cd j) i).continuous).abs
  obtain ⟨M₂', hM₂'⟩ := hcomp_ball.exists_bound_of_continuousOn hhess_cont.continuousOn
  have hM₂'_norm : ∀ x ∈ Metric.closedBall (0 : Space n) R_dom, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ M₂' := by
    intro x hx
    have hM₂'_ge : hessNorm x ≤ M₂' := by
      have hnn : 0 ≤ hessNorm x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hb := hM₂' x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hb
      exact hb
    have hM₂'_nn : 0 ≤ M₂' := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hM₂'_ge
    have hbasis : ∀ v : Space n, v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := fun v => by
      ext k; simp [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single_apply, Pi.single_apply]
    have hfd_ij : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        coordDeriv i (coordDeriv j ψ) x := fun i j => by
      have hdiff1 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
        (hψ_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hdiff1.hasFDerivAt
      have heq : ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ ψ) = coordDeriv j ψ := rfl
      rw [heq] at hcomp
      change _ = fderiv ℝ (coordDeriv j ψ) x (EuclideanSpace.single i 1)
      rw [hcomp.fderiv]
      rfl
    refine ContinuousLinearMap.opNorm_le_bound _ hM₂'_nn fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₂'_nn (norm_nonneg v)) fun w => ?_
    calc ‖fderiv ℝ (fderiv ℝ ψ) x v w‖
        = |∑ i : Fin n, ∑ j : Fin n, v i * w j * coordDeriv i (coordDeriv j ψ) x| := by
          rw [Real.norm_eq_abs]
          congr 1
          conv_lhs => rw [hbasis v]
          rw [map_sum, ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          conv_lhs => rw [hbasis w]
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, hfd_ij i j]; ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * w j * coordDeriv i (coordDeriv j ψ) x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖v‖ * ‖w‖ * |coordDeriv i (coordDeriv j ψ) x| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hvi : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hwj : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
          exact mul_le_mul_of_nonneg_right (mul_le_mul hvi hwj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = hessNorm x * ‖v‖ * ‖w‖ := by
          dsimp only [hessNorm]
          simp only [← Finset.mul_sum]; ring
      _ ≤ M₂' * ‖v‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₂'_ge (norm_nonneg _)) (norm_nonneg _)
  let M₂ := max 1 M₂'
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcont_grad : Continuous (fun z => ‖grad ψ z‖) :=
    (contDiff_gradient (k := 1) hψ_cd).continuous.norm
  obtain ⟨z_min, hz_min_fr, hz_min⟩ := hfr_compact.exists_isMinOn hfr_ne hcont_grad.continuousOn
  let c₁_fr := ‖grad ψ z_min‖
  have hc₁_fr_pos : 0 < c₁_fr := norm_pos_iff.mpr (hgrad_ne z_min hz_min_fr)
  let c₁ := c₁_fr / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have huc_grad : UniformContinuousOn (fun z => ‖grad ψ z‖) (closure Ω) :=
    hcl_compact.uniformContinuousOn_of_continuous hcont_grad.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_grad
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ := huc_grad c₁ hc₁_pos
  let δ₀ := min (δ_g / 2) (c₁ / (2 * M₂))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hgrad_bdry : ∀ z ∈ Ω, d z ≤ δ₀ → c₁ ≤ ‖grad ψ z‖ := by
    intro z hz hdz
    obtain ⟨z₀, hz₀_fr, hdz₀⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne z
    have hdist_lt : dist z z₀ < δ_g := by
      rw [← hdz₀]
      exact lt_of_le_of_lt (hdz.trans (min_le_left _ _)) (by linarith)
    have hclose := hδ_g z (subset_closure hz) z₀ (frontier_subset_closure hz₀_fr) hdist_lt
    rw [Real.dist_eq, abs_lt] at hclose
    have hz₀_ge : c₁_fr ≤ ‖grad ψ z₀‖ := hz_min hz₀_fr
    dsimp only [c₁] at *
    linarith
  have hψ_upper : ∀ z ∈ Ω, ψ z ≤ C₀ * d z := by
    intro z hz
    obtain ⟨z₀, hz₀_fr, hdz₀⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne z
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ closure Ω := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simpa using frontier_subset_closure hz₀_fr
      · apply subset_closure
        apply ball_infDist_subset hopen hz
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : z₀ + t • (z - z₀) - z = -(1 - t) • (z - z₀) := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [ht.2]), ← dist_eq_norm,
          ← hdz₀]
        have hpos_d : 0 < d z := (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
          (fun h => hfr_not_mem z h hz)
        nlinarith
    let γ : ℝ → Space n := fun t => z₀ + t • (z - z₀)
    have hderiv_γ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (z - z₀)) t := by
      intro t _
      have hlin : HasDerivAt γ (z - z₀) t := by
        have h := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
        rwa [one_smul] at h
      exact (hψ_cd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (γ t) (z - z₀)‖ ≤ C₀ * d z := by
      intro t ht
      have hfd_le : ‖fderiv ℝ ψ (γ t)‖ ≤ C₀ :=
        (hL₀' (γ t) (hseg t ht)).trans (le_max_right _ _)
      calc ‖fderiv ℝ ψ (γ t) (z - z₀)‖
          ≤ ‖fderiv ℝ ψ (γ t)‖ * ‖z - z₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₀ * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hfd_le (norm_nonneg _)
        _ = C₀ * d z := by rw [← dist_eq_norm, ← hdz₀]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => ψ (γ s)) (f' := fun s => fderiv ℝ ψ (γ s) (z - z₀))
      (s := Icc 0 1) (x := 0) (y := 1)
      (fun t ht => (hderiv_γ t ht).hasDerivWithinAt) hbound
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hγ0 : ψ (γ 0) = 0 := by simp [γ, hψ_fr z₀ hz₀_fr]
    have hγ1 : ψ (γ 1) = ψ z := by simp [γ]
    rw [hγ1, hγ0, sub_zero, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
    exact (le_abs_self _).trans hmvt
  have hψ_lower_near : ∀ z ∈ Ω, d z ≤ δ₀ → c₁ * d z ≤ ψ z := by
    intro z hz hdz
    have hpos_d : 0 < d z := (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp
      (fun h => hfr_not_mem z h hz)
    obtain ⟨z₀, hz₀_fr, hdz₀⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne z
    have hnorm_eq : ‖z - z₀‖ = d z := by rw [← dist_eq_norm, ← hdz₀]
    have hfd_pos_dir : ∀ v : Space n, 0 < ⟪v, z - z₀⟫_ℝ → 0 ≤ fderiv ℝ ψ z₀ v := by
      intro v hv
      have hcurve : HasDerivAt (fun t : ℝ => ψ (z₀ + t • v)) (fderiv ℝ ψ z₀ v) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => z₀ + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z₀
        have hψd : HasFDerivAt ψ (fderiv ℝ ψ z₀) (z₀ + (0 : ℝ) • v) := by
          simpa using (hψ_cd.differentiable (by norm_num) z₀).hasFDerivAt
        exact hψd.comp_hasDerivAt 0 hlin
      have hslope : Tendsto (fun t : ℝ => (ψ (z₀ + t • v) - 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ ψ z₀ v)) := by
        have h0 : ψ (z₀ + (0 : ℝ) • v) = 0 := by simpa using hψ_fr z₀ hz₀_fr
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcurve).mono_left
          (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
        refine hs.congr fun t => ?_
        rw [zero_add, h0, smul_eq_mul, div_eq_inv_mul]
      refine ge_of_tendsto hslope ?_
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ ^ 2 < 2 * ⟪v, z - z₀⟫_ℝ := by
        have ht0 : Tendsto (fun t : ℝ => t * ‖v‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖v‖ ^ 2)) :=
          (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_mul] at ht0
        exact ht0.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hsmall, self_mem_nhdsWithin] with t ht htpos
      have hin_ball : z₀ + t • v ∈ Metric.ball z (d z) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖z₀ + t • v - z‖ ^ 2 < (d z) ^ 2 := by
          have heq : z₀ + t • v - z = t • v - (z - z₀) := by module
          rw [heq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
            mul_pow, real_inner_smul_left, hnorm_eq]
          have hmul : t ^ 2 * ‖v‖ ^ 2 < 2 * (t * ⟪v, z - z₀⟫_ℝ) := by
            have h1 := mul_lt_mul_of_pos_left ht htpos
            linarith [show t * (t * ‖v‖ ^ 2) = t ^ 2 * ‖v‖ ^ 2 by ring,
              show t * (2 * ⟪v, z - z₀⟫_ℝ) = 2 * (t * ⟪v, z - z₀⟫_ℝ) by ring]
          linarith
        nlinarith [norm_nonneg (z₀ + t • v - z)]
      rw [sub_zero]
      exact div_nonneg (hψ_pos _ (ball_infDist_subset hopen hz hin_ball)).le htpos.le
    have hfd_orth : ∀ v : Space n, ⟪v, z - z₀⟫_ℝ = 0 → fderiv ℝ ψ z₀ v = 0 := by
      intro v hv
      have hge : ∀ w : Space n, ⟪w, z - z₀⟫_ℝ = 0 → 0 ≤ fderiv ℝ ψ z₀ w := by
        intro w hw
        have hlim : Tendsto (fun k : ℕ => fderiv ℝ ψ z₀ (w + ((k : ℝ) + 1)⁻¹ • (z - z₀))) atTop
            (𝓝 (fderiv ℝ ψ z₀ w)) := by
          have h1 : Tendsto (fun k : ℕ => w + ((k : ℝ) + 1)⁻¹ • (z - z₀)) atTop (𝓝 (w + (0 : ℝ) • (z - z₀))) :=
            tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k => one_div _)).smul_const _)
          rw [zero_smul, add_zero] at h1
          exact (fderiv ℝ ψ z₀).continuous.continuousAt.tendsto.comp h1
        refine ge_of_tendsto hlim (Eventually.of_forall fun k => hfd_pos_dir _ ?_)
        rw [inner_add_left, hw, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_eq]
        positivity
      have h1 := hge v hv
      have h2 := hge (-v) (by rw [inner_neg_left, hv, neg_zero])
      rw [map_neg] at h2
      linarith
    have hfd_main : fderiv ℝ ψ z₀ (z - z₀) = ‖grad ψ z₀‖ * d z := by
      let u := grad ψ z₀
      let w₀ := (d z)⁻¹ • (z - z₀)
      have hw₀_norm : ‖w₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_d), hnorm_eq, inv_mul_cancel₀ hpos_d.ne']
      let u_perp := u - ⟪u, w₀⟫_ℝ • w₀
      have horth : ⟪u_perp, z - z₀⟫_ℝ = 0 := by
        dsimp only [u_perp, w₀]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hnorm_eq]
        field_simp [hpos_d.ne']
        ring
      have hu_perp_zero : u_perp = 0 := by
        have h0 : ⟪u, u_perp⟫_ℝ = 0 := by
          rw [inner_gradient_vec_eq_fderiv]; exact hfd_orth u_perp horth
        have hw₀_perp : ⟪w₀, u_perp⟫_ℝ = 0 := by
          dsimp only [w₀]
          rw [real_inner_smul_left, real_inner_comm, horth, mul_zero]
        have hsq : ‖u_perp‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          calc ⟪u_perp, u_perp⟫_ℝ = ⟪u - ⟪u, w₀⟫_ℝ • w₀, u_perp⟫_ℝ := rfl
            _ = ⟪u, u_perp⟫_ℝ - ⟪u, w₀⟫_ℝ * ⟪w₀, u_perp⟫_ℝ := by
              rw [inner_sub_left, real_inner_smul_left]
            _ = 0 := by rw [h0, hw₀_perp, mul_zero, sub_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hu_eq : u = ⟪u, w₀⟫_ℝ • w₀ := sub_eq_zero.mp hu_perp_zero
      have hge0 : 0 ≤ ⟪u, z - z₀⟫_ℝ := by
        rw [inner_gradient_vec_eq_fderiv]
        apply hfd_pos_dir
        rw [real_inner_self_eq_norm_sq, hnorm_eq]
        positivity
      have hcoeff_nn : 0 ≤ ⟪u, w₀⟫_ℝ := by
        dsimp only [w₀]
        rw [real_inner_smul_right]
        exact mul_nonneg (inv_nonneg.mpr hpos_d.le) hge0
      have hnorm_u : ‖u‖ = ⟪u, w₀⟫_ℝ := by
        conv_lhs => rw [hu_eq]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn, hw₀_norm, mul_one]
      rw [← inner_gradient_vec_eq_fderiv]
      change ⟪u, z - z₀⟫_ℝ = ‖u‖ * d z
      rw [hnorm_u]
      dsimp only [w₀]
      rw [real_inner_smul_right]
      field_simp [hpos_d.ne']
    let γ : ℝ → Space n := fun t => z₀ + t • (z - z₀)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : Space n) R_dom := by
      intro t ht
      have hmem0 : z₀ ∈ Metric.closedBall (0 : Space n) R_dom := hcl_sub_ball (frontier_subset_closure hz₀_fr)
      have hmem1 : z ∈ Metric.closedBall (0 : Space n) R_dom := hcl_sub_ball (subset_closure hz)
      have hconv := convex_closedBall (0 : Space n) R_dom
      have hγ_eq : γ t = (1 - t) • z₀ + t • z := by dsimp only [γ]; module
      rw [hγ_eq]
      exact hconv hmem0 hmem1 (by linarith [ht.2]) ht.1 (by ring)
    have hfd_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀‖ ≤ M₂ * d z := by
      intro t ht
      have hderiv_fd : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivAt (fun r => fderiv ℝ ψ (γ r)) (fderiv ℝ (fderiv ℝ ψ) (γ s) (z - z₀)) s := by
        intro s _
        have hlin : HasDerivAt γ (z - z₀) s := by
          have h := ((hasDerivAt_id s).smul_const (z - z₀)).const_add z₀
          rwa [one_smul] at h
        exact ((hψ_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s hlin
      have hbound_fd : ∀ s ∈ Icc (0 : ℝ) t, ‖fderiv ℝ (fderiv ℝ ψ) (γ s) (z - z₀)‖ ≤ M₂ * d z := by
        intro s hs
        have hmem_s : γ s ∈ Metric.closedBall (0 : Space n) R_dom := hγ_ball s ⟨hs.1, hs.2.trans ht.2⟩
        have hle : ‖fderiv ℝ (fderiv ℝ ψ) (γ s)‖ ≤ M₂ := (hM₂'_norm (γ s) hmem_s).trans (le_max_right _ _)
        calc ‖fderiv ℝ (fderiv ℝ ψ) (γ s) (z - z₀)‖
            ≤ ‖fderiv ℝ (fderiv ℝ ψ) (γ s)‖ * ‖z - z₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M₂ * ‖z - z₀‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = M₂ * d z := by rw [hnorm_eq]
      have hmvt_fd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => fderiv ℝ ψ (γ r)) (f' := fun r => fderiv ℝ (fderiv ℝ ψ) (γ r) (z - z₀))
        (s := Icc 0 t) (x := 0) (y := t)
        (fun s hs => (hderiv_fd s hs).hasDerivWithinAt) hbound_fd
        (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      have hγ0 : γ 0 = z₀ := by simp [γ]
      rw [hγ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt_fd
      exact hmvt_fd.trans (mul_le_of_le_one_right (by positivity) ht.2)
    let F : ℝ → ℝ := fun t => ψ (γ t) - t * fderiv ℝ ψ z₀ (z - z₀)
    have hderiv_F : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt F ((fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀)) t := by
      intro t _
      have hlin : HasDerivAt γ (z - z₀) t := by
        have h := ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
        rwa [one_smul] at h
      have h1 : HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (z - z₀)) t :=
        (hψ_cd.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
      have h2 : HasDerivAt (fun s => s * fderiv ℝ ψ z₀ (z - z₀)) (fderiv ℝ ψ z₀ (z - z₀)) t := by
        simpa using (hasDerivAt_id t).mul_const (fderiv ℝ ψ z₀ (z - z₀))
      have h12 := h1.sub h2
      rw [← ContinuousLinearMap.sub_apply] at h12
      exact h12
    have hbound_F : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀)‖ ≤ M₂ * (d z) ^ 2 := by
      intro t ht
      calc ‖(fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀)‖
          ≤ ‖fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀‖ * ‖z - z₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M₂ * d z) * d z := by rw [hnorm_eq]; exact mul_le_mul_of_nonneg_right (hfd_lip t ht) hpos_d.le
        _ = M₂ * (d z) ^ 2 := by ring
    have hmvt_F := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := fun t => (fderiv ℝ ψ (γ t) - fderiv ℝ ψ z₀) (z - z₀))
      (s := Icc 0 1) (x := 0) (y := 1)
      (fun t ht => (hderiv_F t ht).hasDerivWithinAt) hbound_F
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hF0 : F 0 = 0 := by simp [F, γ, hψ_fr z₀ hz₀_fr]
    have hF1 : F 1 = ψ z - fderiv ℝ ψ z₀ (z - z₀) := by simp [F, γ]
    rw [hF1, hF0, sub_zero, Real.norm_eq_abs, sub_zero, norm_one, mul_one, abs_le] at hmvt_F
    have hge_grad : c₁_fr ≤ ‖grad ψ z₀‖ := hz_min hz₀_fr
    have hdz_le : d z ≤ c₁ / (2 * M₂) := hdz.trans (min_le_right _ _)
    have hM2_d : M₂ * d z ≤ c₁ / 2 := by
      have := mul_le_mul_of_nonneg_left hdz_le hM₂_pos.le
      have heq : M₂ * (c₁ / (2 * M₂)) = c₁ / 2 := by field_simp [hM₂_pos.ne']
      linarith
    have hrem : M₂ * (d z) ^ 2 ≤ (c₁ / 2) * d z := by
      have : M₂ * (d z) ^ 2 = (M₂ * d z) * d z := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hM2_d hpos_d.le
    have hlin_ge : 2 * c₁ * d z ≤ fderiv ℝ ψ z₀ (z - z₀) := by
      rw [hfd_main]
      have : 2 * c₁ = c₁_fr := by dsimp only [c₁]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hge_grad hpos_d.le
    linarith [hmvt_F.1]
  let K_far : Set (Space n) := {z ∈ closure Ω | δ₀ ≤ d z}
  have hK_far_compact : IsCompact K_far :=
    hcl_compact.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
      (fun _ h => h.1)
  have hK_far_sub : K_far ⊆ Ω := by
    intro z ⟨hzcl, hzd⟩
    by_contra hzΩ
    have hzfr : z ∈ frontier Ω := ⟨hzcl, fun h => hzΩ (interior_subset h)⟩
    have h0 : d z = 0 := Metric.infDist_zero_of_mem hzfr
    linarith
  obtain ⟨D_max', hD_max'⟩ := hcl_compact.exists_bound_of_continuousOn
    (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  let D_max := max 1 D_max'
  have hD_max_pos : 0 < D_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd_le_D : ∀ z ∈ Ω, d z ≤ D_max := fun z hz =>
    (le_abs_self _).trans ((show |d z| ≤ D_max' by
      simpa only [Real.norm_eq_abs] using hD_max' z (subset_closure hz)).trans (le_max_right _ _))
  have hex_c₀ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ Ω, c₀ * d z ≤ ψ z := by
    by_cases hne : K_far.Nonempty
    · obtain ⟨z_f, hzf_mem, hzf_min⟩ := hK_far_compact.exists_isMinOn hne hψ_cd.continuous.continuousOn
      have hmf_pos : 0 < ψ z_f := hψ_pos z_f (hK_far_sub hzf_mem)
      refine ⟨min c₁ (ψ z_f / D_max), lt_min hc₁_pos (div_pos hmf_pos hD_max_pos), ?_⟩
      intro z hz
      by_cases hdz : d z ≤ δ₀
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) Metric.infDist_nonneg).trans
          (hψ_lower_near z hz hdz)
      · have hzK : z ∈ K_far := ⟨subset_closure hz, le_of_not_ge hdz⟩
        have hψ_ge : ψ z_f ≤ ψ z := hzf_min hzK
        calc min c₁ (ψ z_f / D_max) * d z
            ≤ (ψ z_f / D_max) * d z := mul_le_mul_of_nonneg_right (min_le_right _ _) Metric.infDist_nonneg
          _ ≤ (ψ z_f / D_max) * D_max := mul_le_mul_of_nonneg_left (hd_le_D z hz) (div_pos hmf_pos hD_max_pos).le
          _ = ψ z_f := div_mul_cancel₀ _ hD_max_pos.ne'
          _ ≤ ψ z := hψ_ge
    · refine ⟨c₁, hc₁_pos, fun z hz => hψ_lower_near z hz ?_⟩
      by_contra hgt
      exact hne ⟨z, subset_closure hz, le_of_not_ge hgt⟩
  obtain ⟨c₀, hc₀_pos, hψ_lower⟩ := hex_c₀
  exact ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀_pos, hC₀_pos, hc₁_pos, hM₀_pos, hδ₀_pos,
    hψ_cd, hψ_fr, fun z hz => ⟨hψ_lower z hz, hψ_upper z hz⟩, hgrad_bdry, hM₀_bound⟩

/-! Part B: Integration by parts, mollification, and Kato inequality -/

theorem ibp_compactSupport (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    {φ w : Space n → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω)
    (hw : ContDiff ℝ 2 w) :
    ∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ = - ∫ z in Ω, φ z * laplacian w z := by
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
    fun i x => φ (eL x) * coordDeriv i w (eL x)
  have hF_diff : ∀ i, Differentiable ℝ (F i) := fun i x =>
    (((hφ.differentiable one_ne_zero) (eL x)).comp x eL.differentiableAt).mul
      ((((contDiff_coordDeriv (k := 1) hw i).differentiable one_ne_zero) (eL x)).comp x eL.differentiableAt)
  have hdiv_eq : ∀ x, ∑ i : Fin (m + 1), fderiv ℝ (F i) x (Pi.single i 1) =
      ⟪grad φ (eL x), grad w (eL x)⟫_ℝ + φ (eL x) * laplacian w (eL x) := by
    intro x
    rw [inner_gradient_eq_sum, laplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : HasFDerivAt (fun y => φ (eL y)) ((fderiv ℝ φ (eL x)).comp eL.toContinuousLinearMap) x :=
      ((hφ.differentiable one_ne_zero) (eL x)).hasFDerivAt.comp x eL.hasFDerivAt
    have h2 : HasFDerivAt (fun y => coordDeriv i w (eL y))
        ((fderiv ℝ (coordDeriv i w) (eL x)).comp eL.toContinuousLinearMap) x :=
      (((contDiff_coordDeriv (k := 1) hw i).differentiable one_ne_zero) (eL x)).hasFDerivAt.comp x eL.hasFDerivAt
    have hmul : HasFDerivAt (F i)
        (φ (eL x) • ((fderiv ℝ (coordDeriv i w) (eL x)).comp eL.toContinuousLinearMap) +
         coordDeriv i w (eL x) • ((fderiv ℝ φ (eL x)).comp eL.toContinuousLinearMap)) x := h1.mul h2
    rw [hmul.fderiv]
    have heL : eL (Pi.single i 1) = EuclideanSpace.single i 1 := by
      ext j
      simp [eL]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, heL]
    unfold coordDeriv
    ring
  have hdiv_cont : Continuous (fun x => ∑ i : Fin (m + 1), fderiv ℝ (F i) x (Pi.single i 1)) := by
    have hcont_rhs : Continuous (fun x => ⟪grad φ (eL x), grad w (eL x)⟫_ℝ +
        φ (eL x) * laplacian w (eL x)) := by
      have hgφ : Continuous (grad φ) := (contDiff_gradient (k := 0) hφ).continuous
      have hgw : Continuous (grad w) := (contDiff_gradient (k := 1) hw).continuous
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
  let G : Space (m + 1) → ℝ := fun z => ⟪grad φ z, grad w z⟫_ℝ + φ z * laplacian w z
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
    have hgrad0 : grad φ z = 0 := by
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      ext i
      simp [grad, OMA.S_arxiv_1909_04872.gradient, hfd]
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
  have hint1 : IntegrableOn (fun z => ⟪grad φ z, grad w z⟫_ℝ) Ω volume := by
    have hcont : Continuous (fun z => ⟪grad φ z, grad w z⟫_ℝ) :=
      (contDiff_gradient (k := 0) hφ).continuous.inner (contDiff_gradient (k := 1) hw).continuous
    have hsupp : HasCompactSupport (fun z => ⟪grad φ z, grad w z⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs ?_
      intro z hz
      by_contra hnot
      have hev : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      have hg0 : grad φ z = 0 := by ext i; simp [grad, OMA.S_arxiv_1909_04872.gradient, hfd]
      exact hz (by simp [hg0])
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hint2 : IntegrableOn (fun z => φ z * laplacian w z) Ω volume := by
    have hcont : Continuous (fun z => φ z * laplacian w z) :=
      hφ.continuous.mul (continuous_laplacian hw)
    exact (hcont.integrable_of_hasCompactSupport hcs.mul_right).integrableOn
  have hadd : (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ) + (∫ z in Ω, φ z * laplacian w z) = 0 := by
    rw [← integral_add hint1 hint2]
    exact hΩ_zero
  linarith

theorem ibp_hasZeroTraceGradient (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) {w : Space n → ℝ} (hw : ContDiff ℝ 2 w) :
    ∫ z in Ω, ⟪Du z, grad w z⟫_ℝ = - ∫ z in Ω, u z * laplacian w z := by
  let μ := volume.restrict Ω
  obtain ⟨hu2, hDu2, happrox⟩ := hu
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hfin : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  -- Bound grad w and laplacian w on closure Ω
  obtain ⟨M₁', hM₁'⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 1) hw).continuous.continuousOn
  obtain ⟨M₂', hM₂'⟩ := hcl_compact.exists_bound_of_continuousOn
    (continuous_laplacian hw).continuousOn
  let M := max 1 (max M₁' M₂')
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgw_mem : MemLp (grad w) 2 μ := by
    refine MemLp.of_bound (contDiff_gradient (k := 1) hw).continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hM₁' z (subset_closure hz)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hlap_mem : MemLp (laplacian w) 2 μ := by
    refine MemLp.of_bound (continuous_laplacian hw).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hM₂' z (subset_closure hz)).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Show |(∫ ⟪Du, ∇w⟫) + (∫ u Δw)| < ε for every ε > 0
  suffices hzero : (∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) + (∫ z in Ω, u z * laplacian w z) = 0 by linarith
  apply eq_of_forall_dist_le
  intro ε hε
  rw [dist_zero_right, Real.norm_eq_abs]
  -- Pick η > 0 so η * (C_g + C_l) ≤ ε
  let C_g := (eLpNorm (grad w) 2 μ).toReal + 1
  let C_l := (eLpNorm (laplacian w) 2 μ).toReal + 1
  have hCg_pos : 0 < C_g := by positivity
  have hCl_pos : 0 < C_l := by positivity
  let η : ℝ := ε / (C_g + C_l)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨φ, hφ_cd, hφ_cs, hφ_sub, hφ_u, hφ_Du⟩ := happrox (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos)
  have hibp_φ : (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ) + (∫ z in Ω, φ z * laplacian w z) = 0 := by
    have := ibp_compactSupport hn hopen (hφ_cd.of_le (by simp)) hφ_cs hφ_sub hw
    linarith
  obtain ⟨B_φ, hB_φ⟩ := hcl_compact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  have hφ_mem : MemLp φ 2 μ :=
    MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable B_φ
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
          exact hB_φ z (subset_closure hz))
  obtain ⟨B_gφ, hB_gφ⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.continuousOn
  have hgφ_mem : MemLp (grad φ) 2 μ :=
    MemLp.of_bound (contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.aestronglyMeasurable B_gφ
      (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
          exact hB_gφ z (subset_closure hz))
  have hint_inner : ∀ {F G : Space n → Space n}, MemLp F 2 μ → MemLp G 2 μ →
      Integrable (fun z => ⟪F z, G z⟫_ℝ) μ := fun {F G} hF hG =>
    (hF.norm.integrable_mul hG.norm).mono'
      (continuous_inner.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
      (Eventually.of_forall fun z => norm_inner_le_norm (F z) (G z))
  have hint_Du : Integrable (fun z => ⟪Du z, grad w z⟫_ℝ) μ := hint_inner hDu2 hgw_mem
  have hint_gφ : Integrable (fun z => ⟪grad φ z, grad w z⟫_ℝ) μ := hint_inner hgφ_mem hgw_mem
  have hint_u : Integrable (fun z => u z * laplacian w z) μ := hu2.integrable_mul hlap_mem
  have hint_φ : Integrable (fun z => φ z * laplacian w z) μ := hφ_mem.integrable_mul hlap_mem
  have hdiff1 : |(∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)| ≤
      η * C_g := by
    rw [← integral_sub hint_Du hint_gφ]
    calc |∫ z, ⟪Du z, grad w z⟫_ℝ - ⟪grad φ z, grad w z⟫_ℝ ∂μ|
        ≤ ∫ z, |⟪Du z - grad φ z, grad w z⟫_ℝ| ∂μ := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; ext z; rw [inner_sub_left]
      _ ≤ ∫ z, ‖Du z - grad φ z‖ * ‖grad w z‖ ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            ((hDu2.sub hgφ_mem).norm.integrable_mul hgw_mem.norm) (Eventually.of_forall fun z => ?_)
          exact abs_real_inner_le_norm _ _
      _ ≤ (eLpNorm (fun z => Du z - grad φ z) 2 μ).toReal * (eLpNorm (grad w) 2 μ).toReal := by
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (f := fun z => ‖Du z - grad φ z‖ₑ) (g := fun z => ‖grad w z‖ₑ)
            (hDu2.sub hgφ_mem).aestronglyMeasurable.enorm hgw_mem.aestronglyMeasurable.enorm
          have h1 : ENNReal.ofReal (∫ z, ‖Du z - grad φ z‖ * ‖grad w z‖ ∂μ) =
              ∫⁻ z, ‖Du z - grad φ z‖ₑ * ‖grad w z‖ₑ ∂μ := by
            have hint_prod : Integrable (fun z => ‖Du z - grad φ z‖ * ‖grad w z‖) μ :=
              (hDu2.sub hgφ_mem).norm.integrable_mul hgw_mem.norm
            rw [ofReal_integral_eq_lintegral_ofReal hint_prod
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hne1 : eLpNorm (fun z => Du z - grad φ z) 2 μ ≠ ⊤ := (hDu2.sub hgφ_mem).eLpNorm_lt_top.ne
          have hne2 : eLpNorm (grad w) 2 μ ≠ ⊤ := hgw_mem.eLpNorm_lt_top.ne
          have hle_e : ENNReal.ofReal (∫ z, ‖Du z - grad φ z‖ * ‖grad w z‖ ∂μ) ≤
              eLpNorm (fun z => Du z - grad φ z) 2 μ * eLpNorm (grad w) 2 μ := by
            rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simpa [ENNReal.toReal_ofNat] using hcs
          have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hle_e
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.toReal_mul] at htr
      _ ≤ η * C_g := by
          have h1 : (eLpNorm (fun z => Du z - grad φ z) 2 μ).toReal ≤ η := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_Du.le
            rwa [ENNReal.toReal_ofReal hη_pos.le] at this
          have h2 : (eLpNorm (grad w) 2 μ).toReal ≤ C_g := by dsimp [C_g]; linarith
          exact mul_le_mul h1 h2 ENNReal.toReal_nonneg hη_pos.le
  have hdiff2 : |(∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z)| ≤ η * C_l := by
    rw [← integral_sub hint_u hint_φ]
    calc |∫ z, (u z * laplacian w z - φ z * laplacian w z) ∂μ|
        ≤ ∫ z, ‖u z - φ z‖ * ‖laplacian w z‖ ∂μ := by
          refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
          congr 1; ext z
          rw [← sub_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (eLpNorm (fun z => u z - φ z) 2 μ).toReal * (eLpNorm (laplacian w) 2 μ).toReal := by
          have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
            (f := fun z => ‖u z - φ z‖ₑ) (g := fun z => ‖laplacian w z‖ₑ)
            (hu2.sub hφ_mem).aestronglyMeasurable.enorm hlap_mem.aestronglyMeasurable.enorm
          have h1 : ENNReal.ofReal (∫ z, ‖u z - φ z‖ * ‖laplacian w z‖ ∂μ) =
              ∫⁻ z, ‖u z - φ z‖ₑ * ‖laplacian w z‖ₑ ∂μ := by
            have hint_prod : Integrable (fun z => ‖u z - φ z‖ * ‖laplacian w z‖) μ :=
              (hu2.sub hφ_mem).norm.integrable_mul hlap_mem.norm
            rw [ofReal_integral_eq_lintegral_ofReal hint_prod
              (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            refine lintegral_congr fun z => ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          have hne1 : eLpNorm (fun z => u z - φ z) 2 μ ≠ ⊤ := (hu2.sub hφ_mem).eLpNorm_lt_top.ne
          have hne2 : eLpNorm (laplacian w) 2 μ ≠ ⊤ := hlap_mem.eLpNorm_lt_top.ne
          have hle_e : ENNReal.ofReal (∫ z, ‖u z - φ z‖ * ‖laplacian w z‖ ∂μ) ≤
              eLpNorm (fun z => u z - φ z) 2 μ * eLpNorm (laplacian w) 2 μ := by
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
          have h2 : (eLpNorm (laplacian w) 2 μ).toReal ≤ C_l := by dsimp [C_l]; linarith
          exact mul_le_mul h1 h2 ENNReal.toReal_nonneg hη_pos.le
  have hsum_eq : (∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) + (∫ z in Ω, u z * laplacian w z) =
      ((∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)) +
      ((∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z)) := by linarith [hibp_φ]
  rw [hsum_eq]
  calc |((∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)) +
        ((∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z))|
      ≤ |(∫ z in Ω, ⟪Du z, grad w z⟫_ℝ) - (∫ z in Ω, ⟪grad φ z, grad w z⟫_ℝ)| +
        |(∫ z in Ω, u z * laplacian w z) - (∫ z in Ω, φ z * laplacian w z)| := abs_add_le _ _
    _ ≤ η * C_g + η * C_l := add_le_add hdiff1 hdiff2
    _ = ε := by dsimp only [η]; field_simp [(by linarith : C_g + C_l ≠ 0)]

/-- Mollification puts any C¹ compactly supported function in Ω into HasZeroTraceGradient. -/
theorem hasZeroTraceGradient_of_contDiff_compactSupport {Ω : Set (Space n)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f : Space n → ℝ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (hsub : tsupport f ⊆ Ω) :
    HasZeroTraceGradient Ω f (grad f) := by
  let μ := volume.restrict Ω
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hμ_lt : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ_lt⟩
  obtain ⟨Bf, hBf⟩ := hcl_compact.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hgf_cont : Continuous (grad f) := (contDiff_gradient (k := 0) hf).continuous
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
  -- Uniform continuity of f and grad f
  have huc_f := hcs.uniformContinuous_of_continuous hf.continuous
  have hcs_gf : HasCompactSupport (grad f) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs ?_
    intro z hz
    by_contra hnot
    have hev : f =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ f z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hz (by ext i; simp [grad, OMA.S_arxiv_1909_04872.gradient, hfd])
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
  -- Pointwise bound ‖grad f x - grad φ x‖ ≤ η
  have hbd_gf : ∀ x : Space n, ‖grad f x - grad φ x‖ ≤ η := by
    intro x
    have hk_cont : Continuous k := (b.contDiff_normed (μ := volume) (n := 0)).continuous
    have hfd_conv := hcs.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (hk_cont.locallyIntegrable (μ := volume)) hf x
    have hgrad_eq : grad φ x = ∫ y, k y • grad f (x - y) := by
      have hconv_int : Integrable (fun y => k y • fderiv ℝ f (x - y)) volume := by
        have hcont : Continuous (fun y => k y • fderiv ℝ f (x - y)) :=
          (b.contDiff_normed (n := 0)).continuous.smul
            ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
      have hgrad_int : Integrable (fun y => k y • grad f (x - y)) volume := by
        have hcont : Continuous (fun y => k y • grad f (x - y)) :=
          (b.contDiff_normed (n := 0)).continuous.smul (hgf_cont.comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport b.hasCompactSupport_normed.smul_right
      ext i
      rw [gradient_apply, coordDeriv, hfd_conv.fderiv]
      change (((k ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space n), volume] fderiv ℝ f) x)
        (EuclideanSpace.single i 1)) = (∫ y, k y • grad f (x - y)) i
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
      have heval_r : (∫ y, k y • grad f (x - y)) i =
          ∫ y, k y * fderiv ℝ f (x - y) (EuclideanSpace.single i 1) := by
        let proj : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
        simpa [proj, gradient_apply, coordDeriv] using (proj.integral_comp_comm hgrad_int).symm
      rw [heval_l, heval_r]
    have hint1 : Integrable (fun y => k y • grad f (x - y)) volume :=
      ((b.contDiff_normed (n := 0)).continuous.smul (hgf_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        b.hasCompactSupport_normed.smul_right
    have hint2 : Integrable (fun y => k y • grad f x) volume :=
      ((b.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport_normed).smul_const (grad f x)
    have hdiff : grad φ x - grad f x = ∫ y, k y • (grad f (x - y) - grad f x) := by
      have h2 : ∫ y, k y • grad f x = grad f x := by rw [integral_smul_const, hk_int, one_smul]
      have hsub : (∫ y, k y • grad f (x - y)) - (∫ y, k y • grad f x) =
          ∫ y, k y • (grad f (x - y) - grad f x) := by
        rw [← integral_sub hint1 hint2]; congr 1; ext y; rw [smul_sub]
      rw [hgrad_eq, ← hsub, h2]
    rw [norm_sub_rev, hdiff]
    calc ‖∫ y, k y • (grad f (x - y) - grad f x)‖
        ≤ ∫ y, ‖k y • (grad f (x - y) - grad f x)‖ := norm_integral_le_integral_norm _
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
  · have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (f := fun z => grad f z - grad φ z) (C := η)
      (Eventually.of_forall hbd_gf)
    rw [ENNReal.toReal_ofNat, ← one_div, mul_comm] at h1
    exact h1.trans_lt hη_lt

/-- Chain rule and product with a smooth function preserves HasZeroTraceGradient. -/
theorem hasZeroTraceGradient_comp_mul {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    {L : ℝ} (hL : 0 ≤ L) (hF' : ∀ t, |deriv F t| ≤ L)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ 2 φ) :
    HasZeroTraceGradient Ω (fun z => F (u z) * φ z)
      (fun z => (deriv F (u z) * φ z) • Du z + F (u z) • grad φ z) := by
  let μ := volume.restrict Ω
  obtain ⟨hu2, hDu2, happrox⟩ := hu
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  have hF_lip : ∀ a b : ℝ, |F a - F b| ≤ L * |a - b| := by
    intro a b
    have hd : ∀ t ∈ Icc (min a b) (max a b), HasDerivWithinAt F (deriv F t) (Icc (min a b) (max a b)) t :=
      fun t _ => ((hF.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt
    have hbd : ∀ t ∈ Icc (min a b) (max a b), ‖deriv F t‖ ≤ L := fun t _ => by
      simpa only [Real.norm_eq_abs] using hF' t
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Icc _ _)
      (show b ∈ Icc (min a b) (max a b) from ⟨min_le_right _ _, le_max_right _ _⟩)
      (show a ∈ Icc (min a b) (max a b) from ⟨min_le_left _ _, le_max_left _ _⟩)
    simpa only [Real.norm_eq_abs] using hm
  have hF_lin : ∀ a : ℝ, |F a| ≤ L * |a| := fun a => by simpa [hF0] using hF_lip a 0
  obtain ⟨Mφ', hMφ'⟩ := hcl_compact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨Mgφ', hMgφ'⟩ := hcl_compact.exists_bound_of_continuousOn
    (contDiff_gradient (k := 1) hφ).continuous.continuousOn
  let Mφ := max 1 Mφ'
  let Mgφ := max 1 Mgφ'
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMgφ_pos : 0 < Mgφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_bd : ∀ᵐ z ∂μ, |φ z| ≤ Mφ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (show |φ z| ≤ Mφ' by simpa only [Real.norm_eq_abs] using hMφ' z (subset_closure hz)).trans (le_max_right _ _)
  have hgφ_bd : ∀ᵐ z ∂μ, ‖grad φ z‖ ≤ Mgφ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
    exact (hMgφ' z (subset_closure hz)).trans (le_max_right _ _)
  -- MemLp of v = F(u) * φ and Dv
  let v := fun z => F (u z) * φ z
  let Dv := fun z => (deriv F (u z) * φ z) • Du z + F (u z) • grad φ z
  have hv_meas : AEStronglyMeasurable v μ :=
    (hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable
  have hv_mem : MemLp v 2 μ := by
    refine (hu2.norm.const_mul (L * Mφ)).mono' hv_meas ?_
    filter_upwards [hφ_bd] with z hz
    simp only [v, norm_mul, Real.norm_eq_abs]
    calc |F (u z)| * |φ z| ≤ (L * |u z|) * Mφ := mul_le_mul (hF_lin _) hz (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
      _ = L * Mφ * |u z| := by ring
  have hF'_cont : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  have hDv_meas : AEStronglyMeasurable Dv μ :=
    ((hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable).smul
      hDu2.aestronglyMeasurable |>.add
    ((hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).smul
      (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable)
  have hDv_mem : MemLp Dv 2 μ := by
    have h1 : MemLp (fun z => (deriv F (u z) * φ z) • Du z) 2 μ := by
      refine (hDu2.norm.const_mul (L * Mφ)).mono'
        (((hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable).mul hφ.continuous.aestronglyMeasurable).smul
          hDu2.aestronglyMeasurable) ?_
      filter_upwards [hφ_bd] with z hz
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hF' _) hz (abs_nonneg _) hL) (norm_nonneg _)
    have h2 : MemLp (fun z => F (u z) • grad φ z) 2 μ := by
      refine (hu2.norm.const_mul (L * Mgφ)).mono'
        ((hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).smul
          (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable) ?_
      filter_upwards [hgφ_bd] with z hz
      simp only [norm_smul, Real.norm_eq_abs]
      calc |F (u z)| * ‖grad φ z‖ ≤ (L * |u z|) * Mgφ :=
            mul_le_mul (hF_lin _) hz (norm_nonneg _) (mul_nonneg hL (abs_nonneg _))
        _ = L * Mgφ * |u z| := by ring
    exact h1.add h2
  refine ⟨hv_mem, hDv_mem, ?_⟩
  -- Pick sequence ψ_k ∈ C_c^∞(Ω) converging to (u, Du) in H^1
  have hseq : ∀ k : ℕ, ∃ ψk : Space n → ℝ, ContDiff ℝ ∞ ψk ∧ HasCompactSupport ψk ∧ tsupport ψk ⊆ Ω ∧
      eLpNorm (fun z => u z - ψk z) 2 μ < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ∧
      eLpNorm (fun z => Du z - grad ψk z) 2 μ < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ :=
    fun k => happrox _ (ENNReal.ofReal_pos.mpr (by positivity))
  choose ψk hψk_cd hψk_cs hψk_sub hψk_u hψk_Du using hseq
  -- Extract a.e. convergent subsequence of ψk → u
  have htim : TendstoInMeasure μ ψk atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun k => (hψk_cd k).continuous.aestronglyMeasurable) hu2.aestronglyMeasurable ?_
    have hlim0 : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa [one_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ => bot_le) (fun k => ?_)
    have hrev : eLpNorm (ψk k - u) 2 μ = eLpNorm (fun z => u z - ψk k z) 2 μ := by
      have : (fun z => u z - ψk k z) = -(ψk k - u) := by ext z; simp
      rw [this, eLpNorm_neg]
    rw [hrev]
    exact (hψk_u k).le
  obtain ⟨ns, hns_mono, hns_ae⟩ := htim.exists_seq_tendsto_ae
  -- By DCT, eLpNorm (fun z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z) 2 μ → 0
  have hdct : Tendsto (fun j => eLpNorm
      (fun z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z) 2 μ) atTop (𝓝 0) := by
    let g : ℕ → Space n → Space n := fun j z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z
    have heq_lp : ∀ j, eLpNorm (g j) 2 μ = (∫⁻ z, ‖g j z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := fun j => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num
    simp_rw [show (fun j => eLpNorm (fun z => ((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z) 2 μ) =
        fun j => (∫⁻ z, ‖g j z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) from funext heq_lp]
    have hbd_mem : MemLp (fun z => 2 * L * Mφ * ‖Du z‖) 2 μ := hDu2.norm.const_mul (2 * L * Mφ)
    have hbd_fin : ∫⁻ z, ‖2 * L * Mφ * ‖Du z‖‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
      have hlt := hbd_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl ⊤ hlt
    have hmeas_g : ∀ j, AEMeasurable (fun z => ‖g j z‖ₑ ^ (2 : ℝ)) μ := fun j =>
      ((((hF'_cont.comp (hψk_cd (ns j)).continuous).aestronglyMeasurable.sub
        (hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable)).mul
        hφ.continuous.aestronglyMeasurable).smul hDu2.aestronglyMeasurable).enorm.pow_const (2 : ℝ)
    have hlint : Tendsto (fun j => ∫⁻ z, ‖g j z‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
      have hraw := tendsto_lintegral_of_dominated_convergence'
        (F := fun j z => ‖g j z‖ₑ ^ (2 : ℝ))
        (bound := fun z => ‖2 * L * Mφ * ‖Du z‖‖ₑ ^ (2 : ℝ))
        (f := fun _ => (0 : ℝ≥0∞))
        hmeas_g
        (fun j => by
          filter_upwards [hφ_bd] with z hz
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          change ‖((deriv F (ψk (ns j) z) - deriv F (u z)) * φ z) • Du z‖ ≤ 2 * L * Mφ * ‖Du z‖
          rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |deriv F (ψk (ns j) z) - deriv F (u z)| ≤ 2 * L :=
            (abs_sub _ _).trans (by linarith [hF' (ψk (ns j) z), hF' (u z)])
          calc |deriv F (ψk (ns j) z) - deriv F (u z)| * |φ z| * ‖Du z‖
              ≤ (2 * L) * Mφ * ‖Du z‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul h1 hz (abs_nonneg _) (by positivity)) (norm_nonneg _)
            _ = 2 * L * Mφ * ‖Du z‖ := by ring)
        hbd_fin
        (by
          filter_upwards [hns_ae] with z hz
          have h0 : Tendsto (fun j => deriv F (ψk (ns j) z) - deriv F (u z)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun j => deriv F (ψk (ns j) z)) atTop (𝓝 (deriv F (u z))) :=
              (hF'_cont.continuousAt.tendsto).comp hz
            have h2 := h1.sub (tendsto_const_nhds (x := deriv F (u z)))
            rwa [sub_self] at h2
          have hgz : Tendsto (fun j => g j z) atTop (𝓝 0) := by
            have h1 := (h0.mul (tendsto_const_nhds (x := φ z))).smul (tendsto_const_nhds (x := Du z))
            rwa [zero_mul, zero_smul] at h1
          have hen : Tendsto (fun j => ‖g j z‖ₑ) atTop (𝓝 0) := by
            have h1 := ENNReal.tendsto_ofReal hgz.norm
            rw [norm_zero, ENNReal.ofReal_zero] at h1
            exact h1.congr fun j => ofReal_norm (g j z)
          have hp2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hen
          rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp2
          exact hp2)
      rwa [lintegral_zero] at hraw
    have hp12 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hlint
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hp12
    exact hp12
  -- Now given ε > 0, pick j large enough so w_j = F(ψk(ns j)) * φ is within ε/2 of (v, Dv) in H^1,
  -- then mollify w_j via hasZeroTraceGradient_of_contDiff_compactSupport within ε/2
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε6 : 0 < ε / 6 := ENNReal.div_pos hε.ne' (by norm_num)
  have hsmall_u : ∀ᶠ j in atTop,
      ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ < ε / 2 ∧
      ENNReal.ofReal (L * Mgφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ < ε / 6 ∧
      ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => Du z - grad (ψk (ns j)) z) 2 μ < ε / 6 := by
    have hlim_eps : Tendsto (fun j => ENNReal.ofReal (((ns j : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa [one_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hns_mono.tendsto_atTop
    have ht1 : Tendsto (fun j => eLpNorm (fun z => u z - ψk (ns j) z) 2 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_eps
        (fun _ => bot_le) (fun j => (hψk_u (ns j)).le)
    have ht2 : Tendsto (fun j => eLpNorm (fun z => Du z - grad (ψk (ns j)) z) 2 μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_eps
        (fun _ => bot_le) (fun j => (hψk_Du (ns j)).le)
    have hA : Tendsto (fun j => ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top))
    have hB : Tendsto (fun j => ENNReal.ofReal (L * Mgφ) * eLpNorm (fun z => u z - ψk (ns j) z) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top))
    have hC : Tendsto (fun j => ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => Du z - grad (ψk (ns j)) z) 2 μ) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul ht2 (Or.inr ENNReal.ofReal_ne_top))
    exact (hA.eventually (gt_mem_nhds hε2)).and ((hB.eventually (gt_mem_nhds hε6)).and (hC.eventually (gt_mem_nhds hε6)))
  obtain ⟨j, ⟨hj1, hj2, hj3⟩, hj4⟩ := (hsmall_u.and (hdct.eventually (gt_mem_nhds hε6))).exists
  let ψj := ψk (ns j)
  let wj : Space n → ℝ := fun z => F (ψj z) * φ z
  have hwj_cd : ContDiff ℝ 1 wj :=
    (hF.of_le (by decide)).comp ((hψk_cd (ns j)).of_le (by simp)) |>.mul (hφ.of_le (by decide))
  have hwj_cs : HasCompactSupport wj := by
    refine HasCompactSupport.of_support_subset_isCompact (hψk_cs (ns j)) ?_
    intro z hz
    by_contra hnot
    have h0 : ψj z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hz (by simp [wj, h0, hF0])
  have hwj_sub : tsupport wj ⊆ Ω := by
    refine (closure_minimal ?_ (isClosed_tsupport ψj)).trans (hψk_sub (ns j))
    intro z hz
    by_contra hnot
    have h0 : ψj z = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hz (by simp [wj, h0, hF0])
  have hwj_grad : ∀ z, grad wj z = (deriv F (ψj z) * φ z) • grad ψj z + F (ψj z) • grad φ z := by
    intro z
    ext i
    rw [gradient_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, gradient_apply, gradient_apply]
    have h1 : DifferentiableAt ℝ (fun x => F (ψj x)) z :=
      (hF.differentiable (by norm_num) (ψj z)).comp z ((hψk_cd (ns j)).differentiable (by simp) z)
    have h2 : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
    rw [coordDeriv_mul h1 h2 i, coordDeriv_comp_real (hF.differentiable (by norm_num) (ψj z))
      ((hψk_cd (ns j)).differentiable (by simp) z) i]
    simp only [smul_eq_mul]
    ring
  have hwj_htrace := hasZeroTraceGradient_of_contDiff_compactSupport hopen hbdd hwj_cd hwj_cs hwj_sub
  obtain ⟨ηφ, hηφ_cd, hηφ_cs, hηφ_sub, hηφ_w, hηφ_Dw⟩ := hwj_htrace.2.2 (ε / 2) hε2
  refine ⟨ηφ, hηφ_cd, hηφ_cs, hηφ_sub, ?_, ?_⟩
  · -- eLpNorm (v - ηφ) ≤ eLpNorm (v - wj) + eLpNorm (wj - ηφ) < ε/2 + ε/2 = ε
    have hvw : eLpNorm (fun z => v z - wj z) 2 μ < ε / 2 := by
      have hle : eLpNorm (fun z => v z - wj z) 2 μ ≤
          ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => u z - ψj z) 2 μ := by
        rw [← Real.enorm_eq_ofReal (mul_nonneg hL hMφ_pos.le), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae ?_
        filter_upwards [hφ_bd] with z hz
        simp only [v, wj, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg hL hMφ_pos.le)]
        rw [← sub_mul, abs_mul]
        calc |F (u z) - F (ψj z)| * |φ z| ≤ (L * |u z - ψj z|) * Mφ :=
              mul_le_mul (hF_lip _ _) hz (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
          _ = L * Mφ * |u z - ψj z| := by ring
      exact hle.trans_lt hj1
    have htri : eLpNorm (fun z => v z - ηφ z) 2 μ ≤
        eLpNorm (fun z => v z - wj z) 2 μ + eLpNorm (fun z => wj z - ηφ z) 2 μ := by
      have heq : (fun z => v z - ηφ z) = (fun z => v z - wj z) + (fun z => wj z - ηφ z) := by
        ext z; simp
      rw [heq]
      exact eLpNorm_add_le (hv_meas.sub hwj_cd.continuous.aestronglyMeasurable)
        (hwj_cd.continuous.aestronglyMeasurable.sub hηφ_cd.continuous.aestronglyMeasurable) one_le_two
    calc eLpNorm (fun z => v z - ηφ z) 2 μ
        ≤ eLpNorm (fun z => v z - wj z) 2 μ + eLpNorm (fun z => wj z - ηφ z) 2 μ := htri
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hvw hηφ_w
      _ = ε := ENNReal.add_halves ε
  · -- eLpNorm (Dv - ∇ηφ) ≤ eLpNorm (Dv - ∇wj) + eLpNorm (∇wj - ∇ηφ) < ε/2 + ε/2 = ε
    let t1 : Space n → Space n := fun z => ((deriv F (u z) - deriv F (ψj z)) * φ z) • Du z
    let t2 : Space n → Space n := fun z => (deriv F (ψj z) * φ z) • (Du z - grad ψj z)
    let t3 : Space n → Space n := fun z => (F (u z) - F (ψj z)) • grad φ z
    have hsplit : (fun z => Dv z - grad wj z) = (t1 + t2) + t3 := by
      ext z i
      simp only [Dv, hwj_grad, t1, t2, t3, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have ht1_meas : AEStronglyMeasurable t1 μ :=
      (((hF'_cont.comp_aestronglyMeasurable hu2.aestronglyMeasurable).sub
        (hF'_cont.comp (hψk_cd (ns j)).continuous).aestronglyMeasurable).mul
        hφ.continuous.aestronglyMeasurable).smul hDu2.aestronglyMeasurable
    have ht2_meas : AEStronglyMeasurable t2 μ :=
      (((hF'_cont.comp (hψk_cd (ns j)).continuous).mul hφ.continuous).aestronglyMeasurable).smul
        (hDu2.aestronglyMeasurable.sub (contDiff_gradient (k := 0) ((hψk_cd (ns j)).of_le (by simp))).continuous.aestronglyMeasurable)
    have ht3_meas : AEStronglyMeasurable t3 μ :=
      ((hF.continuous.comp_aestronglyMeasurable hu2.aestronglyMeasurable).sub
        (hF.continuous.comp (hψk_cd (ns j)).continuous).aestronglyMeasurable).smul
        (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable
    have ht1_lt : eLpNorm t1 2 μ < ε / 6 := by
      have hneg : t1 = -(fun z => ((deriv F (ψj z) - deriv F (u z)) * φ z) • Du z) := by
        ext z i; simp [t1, Pi.neg_apply]; ring
      rw [hneg, eLpNorm_neg]
      exact hj4
    have ht2_lt : eLpNorm t2 2 μ < ε / 6 := by
      have hle : eLpNorm t2 2 μ ≤ ENNReal.ofReal (L * Mφ) * eLpNorm (fun z => Du z - grad ψj z) 2 μ := by
        rw [← Real.enorm_eq_ofReal (mul_nonneg hL hMφ_pos.le), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae ?_
        filter_upwards [hφ_bd] with z hz
        simp only [t2, Pi.smul_apply, norm_smul, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hL, abs_of_nonneg hMφ_pos.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hF' _) hz (abs_nonneg _) hL) (norm_nonneg _)
      exact hle.trans_lt hj3
    have ht3_lt : eLpNorm t3 2 μ < ε / 6 := by
      have hle : eLpNorm t3 2 μ ≤ ENNReal.ofReal (L * Mgφ) * eLpNorm (fun z => u z - ψj z) 2 μ := by
        rw [← Real.enorm_eq_ofReal (mul_nonneg hL hMgφ_pos.le), ← eLpNorm_const_smul]
        refine eLpNorm_mono_ae ?_
        filter_upwards [hgφ_bd] with z hz
        simp only [t3, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hL hMgφ_pos.le)]
        calc |F (u z) - F (ψj z)| * ‖grad φ z‖ ≤ (L * |u z - ψj z|) * Mgφ :=
              mul_le_mul (hF_lip _ _) hz (norm_nonneg _) (mul_nonneg hL (abs_nonneg _))
          _ = L * Mgφ * |u z - ψj z| := by ring
      exact hle.trans_lt hj2
    have hDw : eLpNorm (fun z => Dv z - grad wj z) 2 μ < ε / 2 := by
      have htri1 := eLpNorm_add_le (ht1_meas.add ht2_meas) ht3_meas one_le_two
      have htri2 := eLpNorm_add_le ht1_meas ht2_meas one_le_two
      rw [hsplit]
      have hsum3 : ε / 6 + ε / 6 + ε / 6 = ε / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← add_mul,
          show ε + ε + ε = ε * 3 by ring, mul_assoc]
        congr 1
        rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact (htri1.trans (add_le_add htri2 le_rfl)).trans_lt
        ((ENNReal.add_lt_add (ENNReal.add_lt_add ht1_lt ht2_lt) ht3_lt).trans_eq hsum3)
    have htri : eLpNorm (fun z => Dv z - grad ηφ z) 2 μ ≤
        eLpNorm (fun z => Dv z - grad wj z) 2 μ + eLpNorm (fun z => grad wj z - grad ηφ z) 2 μ := by
      have heq : (fun z => Dv z - grad ηφ z) =
          (fun z => Dv z - grad wj z) + (fun z => grad wj z - grad ηφ z) := by
        ext z; simp
      rw [heq]
      exact eLpNorm_add_le (hDv_meas.sub (contDiff_gradient (k := 0) hwj_cd).continuous.aestronglyMeasurable)
        ((contDiff_gradient (k := 0) hwj_cd).continuous.aestronglyMeasurable.sub
          (contDiff_gradient (k := 0) (hηφ_cd.of_le (by simp))).continuous.aestronglyMeasurable) one_le_two
    exact htri.trans_lt ((ENNReal.add_lt_add hDw hηφ_Dw).trans_eq (ENNReal.add_halves ε))

/-- Kato inequality for nonnegative C² test functions on Ω (without boundary vanishing). -/
theorem kato_inequality (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u g h : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) (hh : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z ∧ 0 ≤ g z)
    (hweak : ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) (volume.restrict Ω) ∧
      Integrable (fun z => h z * v z) (volume.restrict Ω) ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z))
    {φ : Space n → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_nn : ∀ z ∈ Ω, 0 ≤ φ z) :
    ∫ z in Ω, max (u z) 0 * (-laplacian φ z) ≤ ℓ * ∫ z in Ω, h z * φ z := by
  let μ := volume.restrict Ω
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  obtain ⟨Mφ', hMφ'⟩ := hcl_compact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨MΔ', hMΔ'⟩ := hcl_compact.exists_bound_of_continuousOn (continuous_laplacian hφ).continuousOn
  let Mφ := max 1 Mφ'
  let MΔ := max 1 MΔ'
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMΔ_pos : 0 < MΔ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Step 1: for each ε > 0, prove ∫ J_ε(u) (-Δφ) ≤ ℓ ∫ h φ
  let χ : ℝ → ℝ → ℝ := fun ε t => Real.smoothTransition (t / ε)
  let J : ℝ → ℝ → ℝ := fun ε t => ∫ s in (0 : ℝ)..t, χ ε s
  have hstep : ∀ ε : ℝ, 0 < ε → ∫ z in Ω, J ε (u z) * (-laplacian φ z) ≤ ℓ * ∫ z in Ω, h z * φ z := by
    intro ε hε
    have hχ_cd : ContDiff ℝ 2 (χ ε) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)
    have hχ0 : χ ε 0 = 0 := by simp [χ]
    have hχ_nn : ∀ t, 0 ≤ χ ε t := fun t => Real.smoothTransition.nonneg _
    have hχ_le1 : ∀ t, χ ε t ≤ 1 := fun t => Real.smoothTransition.le_one _
    have hχ_mono : Monotone (χ ε) := fun a b hab =>
      Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hε.le)
    have hχ'_nn : ∀ t, 0 ≤ deriv (χ ε) t := fun t => hχ_mono.deriv_nonneg
    -- deriv (χ ε) is compactly supported in [0, ε], hence bounded
    have hχ'_bd : ∃ L : ℝ, 0 ≤ L ∧ ∀ t, |deriv (χ ε) t| ≤ L := by
      have hcont : Continuous (deriv (χ ε)) := hχ_cd.continuous_deriv (by norm_num)
      obtain ⟨L', hL'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max 0 L', le_max_left _ _, fun t => ?_⟩
      by_cases ht : t ∈ Icc (0 : ℝ) ε
      · exact (show |deriv (χ ε) t| ≤ L' by simpa only [Real.norm_eq_abs] using hL' t ht).trans (le_max_right _ _)
      · have hzero : deriv (χ ε) t = 0 := by
          rcases not_and_or.mp ht with hlt | hgt
          · have hlt' : t < 0 := not_le.mp hlt
            have hev : χ ε =ᶠ[𝓝 t] 0 := by
              filter_upwards [Iio_mem_nhds hlt'] with s hs
              exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_lt hs) hε.le)
            rw [hev.deriv_eq]; simp
          · have hgt' : ε < t := not_le.mp hgt
            have hev : χ ε =ᶠ[𝓝 t] 1 := by
              filter_upwards [Ioi_mem_nhds hgt'] with s hs
              exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (le_of_lt hs))
            rw [hev.deriv_eq]; simp
        rw [hzero, abs_zero]; exact le_max_left _ _
    obtain ⟨L, hL_nn, hL_bd⟩ := hχ'_bd
    -- Test weak PDE with v = χ ε (u) * φ
    have hv_trace := hasZeroTraceGradient_comp_mul hopen hbdd hu hχ_cd hχ0 hL_nn hL_bd hφ
    obtain ⟨hgv, hhv, heq⟩ := hweak _ _ hv_trace
    -- Also J ε (u) ∈ H^1_0 with grad χ ε (u) • Du
    have hJ_deriv : ∀ t, HasDerivAt (J ε) (χ ε t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hχ_cd.continuous.intervalIntegrable 0 t)
        (hχ_cd.continuous.stronglyMeasurableAtFilter _ _) hχ_cd.continuous.continuousAt
    have hJ_deriv_eq : deriv (J ε) = χ ε := funext fun t => (hJ_deriv t).deriv
    have hJ_cd : ContDiff ℝ 2 (J ε) := by
      have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
      rw [h2, contDiff_succ_iff_deriv]
      exact ⟨fun t => (hJ_deriv t).differentiableAt, fun h => by simp at h, hJ_deriv_eq ▸ (hχ_cd.of_le (by decide))⟩
    have hJ0 : J ε 0 = 0 := by simp [J]
    have hJ'_bd : ∀ t, |deriv (J ε) t| ≤ 1 := fun t => by
      rw [hJ_deriv_eq, abs_of_nonneg (hχ_nn t)]; exact hχ_le1 t
    have hJ_trace := hasZeroTraceGradient_comp_mul hopen hbdd hu hJ_cd hJ0 zero_le_one hJ'_bd
      (contDiff_const (c := (1 : ℝ)))
    -- Simplify hJ_trace to (J ε ∘ u, fun z => χ ε (u z) • Du z)
    have hJ_ibp := ibp_hasZeroTraceGradient hn hopen hbdd hJ_trace hφ
    have hgrad1 : ∀ z, grad (fun _ : Space n => (1 : ℝ)) z = 0 := fun z => by
      ext i; simp [grad, OMA.S_arxiv_1909_04872.gradient]
    have hJ_ibp' : ∫ z in Ω, χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ =
        ∫ z in Ω, J ε (u z) * (-laplacian φ z) := by
      have h1 : (fun z => ⟪(deriv (J ε) (u z) * 1) • Du z + J ε (u z) • grad (fun _ => (1 : ℝ)) z,
          grad φ z⟫_ℝ) = fun z => χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ := by
        ext z
        rw [hJ_deriv_eq, mul_one, hgrad1, smul_zero, add_zero, real_inner_smul_left]
      have h2 : (fun z => J ε (u z) * 1 * laplacian φ z) = fun z => J ε (u z) * laplacian φ z := by
        ext z; ring
      rw [h1, h2] at hJ_ibp
      rw [hJ_ibp, ← integral_neg]
      congr 1; ext z; ring
    -- Drop the nonnegative terms in heq
    have hgv_nn : 0 ≤ ∫ z in Ω, g z * (χ ε (u z) * φ z) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hsign, ae_restrict_mem hopen.measurableSet] with z ⟨_, hgz⟩ hz
      exact mul_nonneg hgz (mul_nonneg (hχ_nn _) (hφ_nn z hz))
    have hhv_le : ∫ z in Ω, h z * (χ ε (u z) * φ z) ≤ ∫ z in Ω, h z * φ z := by
      have hφ_int : Integrable (fun z => h z * φ z) μ := by
        have hφ_mem : MemLp φ 2 μ := MemLp.of_bound hφ.continuous.aestronglyMeasurable Mφ
          (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
              exact (show |φ z| ≤ Mφ' by simpa only [Real.norm_eq_abs] using hMφ' z (subset_closure hz)).trans (le_max_right _ _))
        exact (hh.mono_exponent (p := 2) le_top).integrable_mul hφ_mem
      refine integral_mono_ae hhv hφ_int ?_
      filter_upwards [hsign, ae_restrict_mem hopen.measurableSet] with z ⟨hhz, _⟩ hz
      have h1 : χ ε (u z) * φ z ≤ 1 * φ z := mul_le_mul_of_nonneg_right (hχ_le1 _) (hφ_nn z hz)
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_left h1 hhz
    have hgrad_le : ∫ z in Ω, χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ ≤
        ∫ z in Ω, ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z + χ ε (u z) • grad φ z⟫_ℝ := by
      have hint_inner : ∀ {F G : Space n → Space n}, MemLp F 2 μ → MemLp G 2 μ →
          Integrable (fun z => ⟪F z, G z⟫_ℝ) μ := fun {F G} hF hG =>
        (hF.norm.integrable_mul hG.norm).mono'
          (continuous_inner.comp_aestronglyMeasurable (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable))
          (Eventually.of_forall fun z => norm_inner_le_norm (F z) (G z))
      have hint_l : Integrable (fun z => χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ) μ := by
        have h1 : MemLp (fun z => χ ε (u z) • Du z) 2 μ :=
          MemLp.ae_eq (Eventually.of_forall fun z => by simp [hJ_deriv_eq, hgrad1]) hJ_trace.2.1
        have hgw_mem : MemLp (grad φ) 2 μ :=
          MemLp.of_bound (contDiff_gradient (k := 1) hφ).continuous.aestronglyMeasurable
            (Classical.choose (hcl_compact.exists_bound_of_continuousOn
              (contDiff_gradient (k := 1) hφ).continuous.continuousOn))
            (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
                exact Classical.choose_spec (hcl_compact.exists_bound_of_continuousOn
                  (contDiff_gradient (k := 1) hφ).continuous.continuousOn) z (subset_closure hz))
        simpa [real_inner_smul_left] using hint_inner h1 hgw_mem
      have hint_r : Integrable (fun z => ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z +
          χ ε (u z) • grad φ z⟫_ℝ) μ := hint_inner hu.2.1 hv_trace.2.1
      refine integral_mono_ae hint_l hint_r ?_
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hnn : 0 ≤ deriv (χ ε) (u z) * φ z * ⟪Du z, Du z⟫_ℝ :=
        mul_nonneg (mul_nonneg (hχ'_nn _) (hφ_nn z hz)) real_inner_self_nonneg
      linarith
    rw [← hJ_ibp']
    calc ∫ z in Ω, χ ε (u z) * ⟪Du z, grad φ z⟫_ℝ
        ≤ ∫ z in Ω, ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z + χ ε (u z) • grad φ z⟫_ℝ := hgrad_le
      _ ≤ (∫ z in Ω, ⟪Du z, (deriv (χ ε) (u z) * φ z) • Du z + χ ε (u z) • grad φ z⟫_ℝ) +
          (∫ z in Ω, g z * (χ ε (u z) * φ z)) := le_add_of_nonneg_right hgv_nn
      _ = ℓ * ∫ z in Ω, h z * (χ ε (u z) * φ z) := heq
      _ ≤ ℓ * ∫ z in Ω, h z * φ z := mul_le_mul_of_nonneg_left hhv_le hℓ.le
  -- Step 2: pass to limit ε = 1/(k+1) → 0 using |J ε t - max t 0| ≤ ε
  have hJ_approx : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, |J ε t - max t 0| ≤ ε := by
    intro ε hε t
    by_cases ht : t ≤ 0
    · have hmax : max t 0 = 0 := max_eq_right ht
      have hJ0 : J ε t = 0 := by
        dsimp [J]
        have hcongr : ∀ s ∈ uIcc (0 : ℝ) t, χ ε s = 0 := fun s hs => by
          have hs0 : s ≤ 0 := (Set.uIcc_of_ge ht ▸ hs).2
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs0 hε.le)
        rw [intervalIntegral.integral_congr hcongr]
        simp
      rw [hmax, hJ0, sub_zero, abs_zero]
      exact hε.le
    · push Not at ht
      have hmax : max t 0 = t := max_eq_left ht.le
      rw [hmax]
      have h1 : t = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by simp
      have hsub : J ε t - t = ∫ s in (0 : ℝ)..t, (χ ε s - 1) := by
        dsimp [J]
        have hχ_int : IntervalIntegrable (χ ε) volume 0 t :=
          (Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).intervalIntegrable 0 t
        rw [intervalIntegral.integral_sub hχ_int intervalIntegrable_const]
        simp
      rw [hsub, abs_le]
      constructor
      · have hcont_sub : Continuous (fun s => χ ε s - 1) :=
          (Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).sub continuous_const
        by_cases hte : t ≤ ε
        · have hle : ∫ _ in (0 : ℝ)..t, (-1 : ℝ) ≤ ∫ s in (0 : ℝ)..t, (χ ε s - 1) :=
            intervalIntegral.integral_mono_on ht.le intervalIntegrable_const
              (hcont_sub.intervalIntegrable (μ := volume) 0 t)
              (fun s _ => by linarith [Real.smoothTransition.nonneg (s / ε)])
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
          linarith
        · push Not at hte
          have hsplit := (intervalIntegral.integral_add_adjacent_intervals
            (hcont_sub.intervalIntegrable (μ := volume) 0 ε)
            (hcont_sub.intervalIntegrable (μ := volume) ε t)).symm
          rw [hsplit]
          have h1 : ∫ _ in (0 : ℝ)..ε, (-1 : ℝ) ≤ ∫ s in (0 : ℝ)..ε, (χ ε s - 1) :=
            intervalIntegral.integral_mono_on hε.le intervalIntegrable_const
              (hcont_sub.intervalIntegrable (μ := volume) 0 ε)
              (fun s _ => by linarith [Real.smoothTransition.nonneg (s / ε)])
          simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
          have h2 : ∫ s in ε..t, (χ ε s - 1) = 0 := by
            have hcongr : ∀ s ∈ uIcc ε t, χ ε s - 1 = 0 := fun s hs => by
              have hge : ε ≤ s := (Set.uIcc_of_le hte.le ▸ hs).1
              have h1' : χ ε s = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hge)
              linarith
            rw [intervalIntegral.integral_congr hcongr]
            simp
          linarith
      · have hle : ∫ s in (0 : ℝ)..t, (χ ε s - 1) ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
          intervalIntegral.integral_mono_on ht.le
            (((Real.smoothTransition.continuous.comp (continuous_id.div_const ε)).sub continuous_const).intervalIntegrable (μ := volume) 0 t)
            intervalIntegrable_const
            (fun s _ => sub_nonpos.mpr (Real.smoothTransition.le_one _))
        simp at hle
        linarith
  have hlim : Tendsto (fun k : ℕ => ∫ z in Ω, J ((k : ℝ) + 1)⁻¹ (u z) * (-laplacian φ z)) atTop
      (𝓝 (∫ z in Ω, max (u z) 0 * (-laplacian φ z))) := by
    have hbound_dom : Integrable (fun z => (|u z| + 1) * MΔ) μ :=
      ((hu.1.integrable one_le_two).norm.add (integrable_const (1 : ℝ))).mul_const MΔ
    refine tendsto_integral_of_dominated_convergence (fun z => (|u z| + 1) * MΔ) ?_ hbound_dom ?_ ?_
    · intro k
      have hJ_cont : Continuous (J ((k : ℝ) + 1)⁻¹) :=
        (intervalIntegral.continuous_primitive (fun a b =>
          (Real.smoothTransition.continuous.comp (continuous_id.div_const _)).intervalIntegrable a b) 0)
      exact (hJ_cont.comp_aestronglyMeasurable hu.1.aestronglyMeasurable).mul
        (continuous_laplacian hφ).neg.aestronglyMeasurable
    · intro k
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      have hεpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hεle1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hJa := hJ_approx _ hεpos (u z)
      have hJbd : |J ((k : ℝ) + 1)⁻¹ (u z)| ≤ |u z| + 1 := by
        have h1 : |J ((k : ℝ) + 1)⁻¹ (u z)| ≤ |max (u z) 0| + |J ((k : ℝ) + 1)⁻¹ (u z) - max (u z) 0| := by
          have := abs_add_le (max (u z) 0) (J ((k : ℝ) + 1)⁻¹ (u z) - max (u z) 0)
          rwa [add_sub_cancel] at this
        have h2 : |max (u z) 0| ≤ |u z| := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _)
        linarith
      have hΔbd : |-laplacian φ z| ≤ MΔ := by
        rw [abs_neg]
        exact (show |laplacian φ z| ≤ MΔ' by simpa only [Real.norm_eq_abs] using hMΔ' z (subset_closure hz)).trans (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hJbd hΔbd (abs_nonneg _) (by positivity)
    · refine Eventually.of_forall fun z => ?_
      have hJ_lim : Tendsto (fun k : ℕ => J ((k : ℝ) + 1)⁻¹ (u z)) atTop (𝓝 (max (u z) 0)) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have h1 := hJ_approx _ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹) (u z)
        have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith
      exact hJ_lim.mul tendsto_const_nhds
  exact le_of_tendsto hlim (Eventually.of_forall fun k => hstep _ (by positivity))

/-! Part D.1-D.3: Smooth concave caps and explicit C² barriers -/

lemma smoothTransition_one_sub (u : ℝ) :
    Real.smoothTransition (1 - u) + Real.smoothTransition u = 1 := by
  unfold Real.smoothTransition
  have hsub : 1 - (1 - u) = u := by ring
  rw [hsub]
  have hpos : 0 < expNegInvGlue u + expNegInvGlue (1 - u) := by
    by_cases hu : 0 < u
    · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hu) (expNegInvGlue.nonneg _)
    · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))
  have hne1 : expNegInvGlue u + expNegInvGlue (1 - u) ≠ 0 := hpos.ne'
  have hne2 : expNegInvGlue (1 - u) + expNegInvGlue u ≠ 0 := by linarith
  field_simp [hne1, hne2]
  all_goals ring

def smoothCap (a b t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition ((s - a) / (b - a)))

lemma hasDerivAt_smoothCap (a b t : ℝ) :
    HasDerivAt (smoothCap a b) (1 - Real.smoothTransition ((t - a) / (b - a))) t := by
  have hcont : Continuous (fun s => 1 - Real.smoothTransition ((s - a) / (b - a))) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma deriv_smoothCap (a b t : ℝ) :
    deriv (smoothCap a b) t = 1 - Real.smoothTransition ((t - a) / (b - a)) :=
  (hasDerivAt_smoothCap a b t).deriv

lemma contDiff_smoothCap (a b : ℝ) : ContDiff ℝ 2 (smoothCap a b) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothCap a b t).differentiableAt, fun h => by simp at h, ?_⟩
  have heq : deriv (smoothCap a b) = fun t => 1 - Real.smoothTransition ((t - a) / (b - a)) :=
    funext (deriv_smoothCap a b)
  rw [heq]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma deriv2_smoothCap_nonpos {a b : ℝ} (hab : a < b) (t : ℝ) :
    deriv (deriv (smoothCap a b)) t ≤ 0 := by
  have heq : deriv (smoothCap a b) = fun s => -(Real.smoothTransition ((s - a) / (b - a)) - 1) := by
    ext s; rw [deriv_smoothCap]; ring
  rw [heq, deriv.fun_neg]
  have hmono : Monotone (fun s => Real.smoothTransition ((s - a) / (b - a)) - 1) := fun x y hxy =>
    sub_le_sub_right (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le)) 1
  linarith [hmono.deriv_nonneg (x := t)]

lemma smoothCap_bounds {a b t : ℝ} (ht : 0 ≤ t) :
    0 ≤ smoothCap a b t ∧ smoothCap a b t ≤ t := by
  have hcont : Continuous (fun s => 1 - Real.smoothTransition ((s - a) / (b - a))) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))
  constructor
  · have h0 := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hcont.intervalIntegrable (μ := volume) 0 t)
      (fun s _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
    simpa [smoothCap] using h0
  · have h1 := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable (μ := volume) 0 t) intervalIntegrable_const
      (fun s _ => show 1 - Real.smoothTransition ((s - a) / (b - a)) ≤ 1 by linarith [Real.smoothTransition.nonneg ((s - a) / (b - a))])
    simpa [smoothCap] using h1

def smoothMin1 (t : ℝ) : ℝ :=
  - ∫ s in t..(1 : ℝ), (1 - Real.smoothTransition ((s + 1) / 2))

lemma hasDerivAt_smoothMin1 (t : ℝ) :
    HasDerivAt smoothMin1 (1 - Real.smoothTransition ((t + 1) / 2)) t := by
  have hcont : Continuous (fun s => 1 - Real.smoothTransition ((s + 1) / 2)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  have h := intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable t 1)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h2 := h.neg
  rw [neg_neg] at h2
  exact h2

lemma deriv_smoothMin1 (t : ℝ) :
    deriv smoothMin1 t = 1 - Real.smoothTransition ((t + 1) / 2) :=
  (hasDerivAt_smoothMin1 t).deriv

lemma contDiff_smoothMin1 : ContDiff ℝ 2 smoothMin1 := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_smoothMin1 t).differentiableAt, fun h => by simp at h, ?_⟩
  have heq : deriv smoothMin1 = fun t => 1 - Real.smoothTransition ((t + 1) / 2) :=
    funext deriv_smoothMin1
  rw [heq]
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))

lemma deriv2_smoothMin1_nonpos (t : ℝ) : deriv (deriv smoothMin1) t ≤ 0 := by
  have heq : deriv smoothMin1 = fun s => -(Real.smoothTransition ((s + 1) / 2) - 1) := by
    ext s; rw [deriv_smoothMin1]; ring
  rw [heq, deriv.fun_neg]
  have hmono : Monotone (fun s => Real.smoothTransition ((s + 1) / 2) - 1) := fun x y hxy =>
    sub_le_sub_right (Real.smoothTransition.monotone (by linarith)) 1
  linarith [hmono.deriv_nonneg (x := t)]

lemma smoothMin1_integral_eq_one :
    ∫ s in (-1 : ℝ)..(1 : ℝ), (1 - Real.smoothTransition ((s + 1) / 2)) = 1 := by
  let f : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s + 1) / 2)
  have hf_cont : Continuous f :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  have hf_neg_cont : Continuous (fun s => f (-s)) := hf_cont.comp continuous_neg
  have hneg : ∫ s in (-1 : ℝ)..(1 : ℝ), f (-s) = ∫ s in (-1 : ℝ)..(1 : ℝ), f s := by
    simp [intervalIntegral.integral_comp_neg]
  have hsum : ∀ s, f s + f (-s) = 1 := fun s => by
    dsimp [f]
    have h1 : (-s + 1) / 2 = 1 - (s + 1) / 2 := by ring
    rw [h1]
    linarith [smoothTransition_one_sub ((s + 1) / 2)]
  have h2 : (∫ s in (-1 : ℝ)..(1 : ℝ), f s) + (∫ s in (-1 : ℝ)..(1 : ℝ), f (-s)) = 2 := by
    rw [← intervalIntegral.integral_add (hf_cont.intervalIntegrable _ _) (hf_neg_cont.intervalIntegrable _ _)]
    simp_rw [hsum]
    simp; norm_num
  linarith

lemma smoothMin1_of_le {t : ℝ} (ht : t ≤ -1) : smoothMin1 t = t := by
  have hf_cont : Continuous (fun s => 1 - Real.smoothTransition ((s + 1) / 2)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  unfold smoothMin1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable t (-1)) (hf_cont.intervalIntegrable (-1) 1)]
  rw [smoothMin1_integral_eq_one]
  have hcongr : ∀ s ∈ uIcc t (-1), (1 - Real.smoothTransition ((s + 1) / 2)) = 1 := fun s hs => by
    have hle : s ≤ -1 := (Set.uIcc_of_le ht ▸ hs).2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma smoothMin1_of_ge {t : ℝ} (ht : 1 ≤ t) : smoothMin1 t = 0 := by
  unfold smoothMin1
  have hcongr : ∀ s ∈ uIcc t 1, (1 - Real.smoothTransition ((s + 1) / 2)) = 0 := fun s hs => by
    have hge : 1 ≤ s := (Set.uIcc_of_ge ht ▸ hs).1
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma smoothMin1_bounds (t : ℝ) : min t 0 - 1 ≤ smoothMin1 t ∧ smoothMin1 t ≤ t ∧ smoothMin1 t ≤ 0 := by
  have hf_cont : Continuous (fun s => 1 - Real.smoothTransition ((s + 1) / 2)) :=
    continuous_const.sub (Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).div_const _))
  have hle0 : smoothMin1 t ≤ 0 := by
    by_cases ht : 1 ≤ t
    · rw [smoothMin1_of_ge ht]
    · push Not at ht
      unfold smoothMin1
      have hnn : 0 ≤ ∫ s in t..(1 : ℝ), (1 - Real.smoothTransition ((s + 1) / 2)) :=
        intervalIntegral.integral_nonneg ht.le (fun s _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
      linarith
  have hle_t : smoothMin1 t ≤ t := by
    by_cases ht : t ≤ -1
    · rw [smoothMin1_of_le ht]
    · push Not at ht
      have hdiff : smoothMin1 t - smoothMin1 (-1) = ∫ s in (-1 : ℝ)..t, (1 - Real.smoothTransition ((s + 1) / 2)) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_smoothMin1 x)
          (hf_cont.intervalIntegrable _ _)).symm
      rw [smoothMin1_of_le le_rfl] at hdiff
      have hup := intervalIntegral.integral_mono_on ht.le (hf_cont.intervalIntegrable (μ := volume) (-1) t) intervalIntegrable_const
        (fun s _ => show 1 - Real.smoothTransition ((s + 1) / 2) ≤ 1 by linarith [Real.smoothTransition.nonneg ((s + 1) / 2)])
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hup
      linarith
  have hge : min t 0 - 1 ≤ smoothMin1 t := by
    by_cases ht : 1 ≤ t
    · rw [smoothMin1_of_ge ht]
      have : min t 0 = 0 := min_eq_right (by linarith)
      linarith
    · push Not at ht
      unfold smoothMin1
      have hup := intervalIntegral.integral_mono_on ht.le (hf_cont.intervalIntegrable (μ := volume) t 1) intervalIntegrable_const
        (fun s _ => show 1 - Real.smoothTransition ((s + 1) / 2) ≤ 1 by linarith [Real.smoothTransition.nonneg ((s + 1) / 2)])
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hup
      linarith [min_le_left t 0]
  exact ⟨hge, hle_t, hle0⟩

lemma laplacian_norm_sq (z : Space n) :
    laplacian (fun x : Space n => ‖x‖ ^ 2) z = 2 * (n : ℝ) := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x : Space n => ‖x‖ ^ 2) = fun x => 2 * x i := by
    intro i; ext x
    unfold coordDeriv
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
    have hsq : (fun y : Space n => ‖y‖ ^ 2) = fun y => ⟪id y, id y⟫_ℝ := funext fun y => (real_inner_self_eq_norm_sq y).symm
    rw [hsq, h1.fderiv]
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, two_mul]
  unfold laplacian
  have hsum : ∀ i : Fin n, coordDeriv i (coordDeriv i (fun x : Space n => ‖x‖ ^ 2)) z = 2 := by
    intro i
    rw [hcd i]
    unfold coordDeriv
    have hfd : HasFDerivAt (fun x : Space n => (2 : ℝ) * x i)
        ((2 : ℝ) • (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)) z :=
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.const_mul (2 : ℝ)
    rw [hfd.fderiv]
    simp
  simp [hsum, mul_comm]

lemma laplacian_add {u v : Space n → ℝ} {z : Space n} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => u x + v x) z = laplacian u z + laplacian v z := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x => u x + v x) = fun x => coordDeriv i u x + coordDeriv i v x := by
    intro i; ext x
    show fderiv ℝ (fun x => u x + v x) x (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_add (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]; rfl
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]
  show fderiv ℝ (fun x => coordDeriv i u x + coordDeriv i v x) z (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_add ((contDiff_coordDeriv (k := 1) hu i).differentiable one_ne_zero z)
    ((contDiff_coordDeriv (k := 1) hv i).differentiable one_ne_zero z)]; rfl

lemma laplacian_sub {u v : Space n → ℝ} {z : Space n} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => u x - v x) z = laplacian u z - laplacian v z := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x => u x - v x) = fun x => coordDeriv i u x - coordDeriv i v x := by
    intro i; ext x
    show fderiv ℝ (fun x => u x - v x) x (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sub (hu.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)]; rfl
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]
  show fderiv ℝ (fun x => coordDeriv i u x - coordDeriv i v x) z (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_sub ((contDiff_coordDeriv (k := 1) hu i).differentiable one_ne_zero z)
    ((contDiff_coordDeriv (k := 1) hv i).differentiable one_ne_zero z)]; rfl

lemma laplacian_const_mul {c : ℝ} {v : Space n → ℝ} {z : Space n} (hv : ContDiff ℝ 2 v) :
    laplacian (fun x => c * v x) z = c * laplacian v z := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun x => c * v x) = fun x => c * coordDeriv i v x := by
    intro i; ext x
    show fderiv ℝ (fun x => c * v x) x (EuclideanSpace.single i 1) = _
    rw [fderiv_const_mul (hv.differentiable (by norm_num) x)]; rfl
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]
  show fderiv ℝ (fun x => c * coordDeriv i v x) z (EuclideanSpace.single i 1) = _
  rw [fderiv_const_mul ((contDiff_coordDeriv (k := 1) hv i).differentiable one_ne_zero z)]; rfl

lemma laplacian_const (c : ℝ) (z : Space n) : laplacian (fun _ : Space n => c) z = 0 := by
  have hcd : ∀ i : Fin n, coordDeriv i (fun _ : Space n => c) = fun _ => 0 := by
    intro i; ext x; simp [coordDeriv, fderiv_const_apply]
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hcd i]; simp [coordDeriv, fderiv_const_apply]

lemma laplacian_exp_barrier {A K : ℝ} {ψ : Space n → ℝ} (hψ : ContDiff ℝ 2 ψ) (z : Space n) :
    laplacian (fun x => A * (1 - Real.exp (-K * ψ x))) z =
      A * Real.exp (-K * ψ z) * (K * laplacian ψ z - K ^ 2 * ‖grad ψ z‖ ^ 2) := by
  let f : ℝ → ℝ := fun t => A * (1 - Real.exp (-K * t))
  have hf_cd : ContDiff ℝ 2 f :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hf1 : ∀ t, HasDerivAt f (A * K * Real.exp (-K * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => -K * s) (-K) t := by simpa using (hasDerivAt_id t).const_mul (-K)
    have h2 : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := h1.exp
    have h3 : HasDerivAt (fun s => 1 - Real.exp (-K * s)) (0 - Real.exp (-K * t) * (-K)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h2
    exact (show A * (0 - Real.exp (-K * t) * -K) = A * K * Real.exp (-K * t) by ring) ▸ h3.const_mul A
  have hf1_eq : deriv f = fun t => A * K * Real.exp (-K * t) := funext fun t => (hf1 t).deriv
  have hf2 : ∀ t, HasDerivAt (deriv f) (-A * K ^ 2 * Real.exp (-K * t)) t := fun t => by
    rw [hf1_eq]
    have h1 : HasDerivAt (fun s => -K * s) (-K) t := by simpa using (hasDerivAt_id t).const_mul (-K)
    exact (show A * K * (Real.exp (-K * t) * -K) = -A * K ^ 2 * Real.exp (-K * t) by ring) ▸ (h1.exp).const_mul (A * K)
  have hlap := laplacian_comp_real (f := f) (v := ψ) (z := z) hf_cd hψ
  rw [(hf2 (ψ z)).deriv, hf1_eq] at hlap
  dsimp only [f] at hlap
  rw [hlap]; ring

/-- Core barrier: w_core ∈ C²(ℝⁿ), 0 ≤ w_core ≤ C_core * d on Ω, and -Δ w_core ≥ 1 on Ω. -/
theorem exists_core_barrier (hn : 2 ≤ n) {Ω : Set (Space n)} (hΩ : IsC2Domain Ω) :
    let d := fun z => Metric.infDist z (frontier Ω)
    ∃ (w : Space n → ℝ) (C_core : ℝ), 0 < C_core ∧ ContDiff ℝ 2 w ∧
      (∀ z ∈ Ω, 0 ≤ w z ∧ w z ≤ C_core * d z) ∧
      (∀ z ∈ Ω, 1 ≤ -laplacian w z) := by
  intro d
  obtain ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀, hC₀, hc₁, hM₀, hδ₀, hψ_cd, hψ_fr, hψ_d, hψ_grad, hψ_lap⟩ :=
    exists_smooth_defining_fn hn hΩ
  obtain ⟨R_dom, hR_dom⟩ := hΩ.2.2.1.subset_closedBall (0 : Space n)
  let B₁ : Space n → ℝ := fun z => R_dom ^ 2 + 2 - ‖z‖ ^ 2
  have hnsq_cd : ContDiff ℝ 2 (fun x : Space n => ‖x‖ ^ 2) := by
    have heq : (fun x : Space n => ‖x‖ ^ 2) = fun x => ⟪x, x⟫_ℝ := funext fun x => (real_inner_self_eq_norm_sq x).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  have hB₁_cd : ContDiff ℝ 2 B₁ := contDiff_const.sub hnsq_cd
  have hB₁_lap : ∀ z, laplacian B₁ z = -(2 * (n : ℝ)) := fun z => by
    dsimp only [B₁]
    rw [laplacian_sub contDiff_const hnsq_cd, laplacian_const, laplacian_norm_sq, zero_sub]
  have hB₁_bounds : ∀ z ∈ Ω, 2 ≤ B₁ z ∧ B₁ z ≤ R_dom ^ 2 + 2 := fun z hz => by
    have hnorm : ‖z‖ ≤ R_dom := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_dom hz
    have hR0 : 0 ≤ R_dom := (norm_nonneg z).trans hnorm
    have hsq : ‖z‖ ^ 2 ≤ R_dom ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
    exact ⟨by dsimp [B₁]; linarith, by dsimp [B₁]; nlinarith [sq_nonneg ‖z‖]⟩
  let K := max 1 ((M₀ + 1) / c₁ ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ge : (M₀ + 1) / c₁ ^ 2 ≤ K := le_max_right _ _
  have hK_quad : ∀ z ∈ Ω, d z ≤ δ₀ → 1 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 - K * laplacian ψ z := by
    intro z hz hdz
    have hg : c₁ ≤ ‖grad ψ z‖ := hψ_grad z hz hdz
    have hg2 : c₁ ^ 2 ≤ ‖grad ψ z‖ ^ 2 := pow_le_pow_left₀ hc₁.le hg 2
    have hlap_le : laplacian ψ z ≤ M₀ := (le_abs_self _).trans (hψ_lap z hz)
    have h1 : M₀ + 1 ≤ K * c₁ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc₁)).mp hK_ge
    have h2 : K * (M₀ + 1) ≤ K ^ 2 * c₁ ^ 2 := by nlinarith
    have h3 : K ^ 2 * c₁ ^ 2 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg K)
    have h4 : K * laplacian ψ z ≤ K * M₀ := mul_le_mul_of_nonneg_left hlap_le hK_pos.le
    have hK1 : 1 ≤ K := le_max_left _ _
    nlinarith
  have h1m_pos : 0 < 1 - Real.exp (-K * c₀ * δ₀) := by
    have : Real.exp (-K * c₀ * δ₀) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hK_pos hc₀])
    linarith
  let A₂ := max (Real.exp (K * C₀ * δ₀)) ((R_dom ^ 2 + 3) / (1 - Real.exp (-K * c₀ * δ₀)))
  have hA₂_pos : 0 < A₂ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let B₂ : Space n → ℝ := fun z => A₂ * (1 - Real.exp (-K * ψ z))
  have hB₂_cd : ContDiff ℝ 2 B₂ :=
    contDiff_const.mul (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hψ_cd)))
  have hB₂_nn : ∀ z ∈ Ω, 0 ≤ B₂ z := fun z hz => by
    have hψ0 : 0 ≤ ψ z := (mul_nonneg hc₀.le Metric.infDist_nonneg).trans (hψ_d z hz).1
    have hexp : Real.exp (-K * ψ z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_nonneg hA₂_pos.le (by linarith)
  have hB₂_le : ∀ z ∈ Ω, B₂ z ≤ A₂ * K * C₀ * d z := fun z hz => by
    have hψ_le : ψ z ≤ C₀ * d z := (hψ_d z hz).2
    have h1 : 1 - Real.exp (-K * ψ z) ≤ K * ψ z := by linarith [Real.add_one_le_exp (-K * ψ z)]
    calc B₂ z = A₂ * (1 - Real.exp (-K * ψ z)) := rfl
      _ ≤ A₂ * (K * ψ z) := mul_le_mul_of_nonneg_left h1 hA₂_pos.le
      _ ≤ A₂ * (K * (C₀ * d z)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_le hK_pos.le) hA₂_pos.le
      _ = A₂ * K * C₀ * d z := by ring
  have hB₂_lap : ∀ z ∈ Ω, d z ≤ δ₀ → 1 ≤ -laplacian B₂ z := by
    intro z hz hdz
    rw [laplacian_exp_barrier hψ_cd z]
    have hq := hK_quad z hz hdz
    have hψ_le : ψ z ≤ C₀ * δ₀ := (hψ_d z hz).2.trans (mul_le_mul_of_nonneg_left hdz hC₀.le)
    have hexp_ge : Real.exp (-K * C₀ * δ₀) ≤ Real.exp (-K * ψ z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hA_ge : Real.exp (K * C₀ * δ₀) ≤ A₂ := le_max_left _ _
    have hprod : 1 ≤ A₂ * Real.exp (-K * ψ z) := by
      calc (1 : ℝ) = Real.exp (K * C₀ * δ₀) * Real.exp (-K * C₀ * δ₀) := by rw [← Real.exp_add]; simp
        _ ≤ A₂ * Real.exp (-K * ψ z) := mul_le_mul hA_ge hexp_ge (Real.exp_pos _).le hA₂_pos.le
    have hneg : -(A₂ * Real.exp (-K * ψ z) * (K * laplacian ψ z - K ^ 2 * ‖grad ψ z‖ ^ 2)) =
        (A₂ * Real.exp (-K * ψ z)) * (K ^ 2 * ‖grad ψ z‖ ^ 2 - K * laplacian ψ z) := by ring
    rw [hneg]
    nlinarith
  let w : Space n → ℝ := fun z => B₁ z + smoothMin1 (B₂ z - B₁ z)
  have hw_cd : ContDiff ℝ 2 w :=
    hB₁_cd.add (contDiff_smoothMin1.comp (hB₂_cd.sub hB₁_cd))
  refine ⟨w, A₂ * K * C₀, by positivity, hw_cd, ?_, ?_⟩
  · intro z hz
    obtain ⟨hge_m, hle_t, hle_0⟩ := smoothMin1_bounds (B₂ z - B₁ z)
    constructor
    · by_cases hB2_small : B₂ z ≤ 1
      · have hle_m1 : B₂ z - B₁ z ≤ -1 := by linarith [(hB₁_bounds z hz).1]
        have heq : w z = B₂ z := by dsimp [w]; rw [smoothMin1_of_le hle_m1]; ring
        rw [heq]; exact hB₂_nn z hz
      · dsimp [w]
        have hmin : min (B₂ z - B₁ z) 0 - 1 ≤ smoothMin1 (B₂ z - B₁ z) := hge_m
        by_cases hcmp : B₂ z ≤ B₁ z
        · have : min (B₂ z - B₁ z) 0 = B₂ z - B₁ z := min_eq_left (by linarith)
          linarith
        · have : min (B₂ z - B₁ z) 0 = 0 := min_eq_right (by linarith)
          linarith [(hB₁_bounds z hz).1]
    · calc w z = B₁ z + smoothMin1 (B₂ z - B₁ z) := rfl
        _ ≤ B₁ z + (B₂ z - B₁ z) := by linarith
        _ = B₂ z := by ring
        _ ≤ A₂ * K * C₀ * d z := hB₂_le z hz
  · intro z hz
    have hlap_w : laplacian w z = (1 - deriv smoothMin1 (B₂ z - B₁ z)) * laplacian B₁ z +
        deriv smoothMin1 (B₂ z - B₁ z) * laplacian B₂ z +
        deriv (deriv smoothMin1) (B₂ z - B₁ z) * ‖grad (fun x => B₂ x - B₁ x) z‖ ^ 2 := by
      dsimp only [w]
      have hsm_cd : ContDiff ℝ 2 (fun x => smoothMin1 (B₂ x - B₁ x)) :=
        contDiff_smoothMin1.comp (hB₂_cd.sub hB₁_cd)
      rw [laplacian_add hB₁_cd hsm_cd,
        laplacian_comp_real contDiff_smoothMin1 (hB₂_cd.sub hB₁_cd),
        laplacian_sub hB₂_cd hB₁_cd]
      ring
    have hB1_l : laplacian B₁ z ≤ -1 := by
      rw [hB₁_lap]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hd1_nn : 0 ≤ deriv smoothMin1 (B₂ z - B₁ z) := by
      rw [deriv_smoothMin1]; exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have hd1_le1 : deriv smoothMin1 (B₂ z - B₁ z) ≤ 1 := by
      rw [deriv_smoothMin1]; linarith [Real.smoothTransition.nonneg ((B₂ z - B₁ z + 1) / 2)]
    have hd2_np : deriv (deriv smoothMin1) (B₂ z - B₁ z) * ‖grad (fun x => B₂ x - B₁ x) z‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv2_smoothMin1_nonpos _) (sq_nonneg _)
    by_cases hdz : d z ≤ δ₀
    · have hB2_l : laplacian B₂ z ≤ -1 := by linarith [hB₂_lap z hz hdz]
      have hconv : (1 - deriv smoothMin1 (B₂ z - B₁ z)) * laplacian B₁ z +
          deriv smoothMin1 (B₂ z - B₁ z) * laplacian B₂ z ≤ -1 := by nlinarith
      linarith
    · push Not at hdz
      have hψ_ge : c₀ * δ₀ ≤ ψ z := (mul_le_mul_of_nonneg_left hdz.le hc₀.le).trans (hψ_d z hz).1
      have hB2_ge : R_dom ^ 2 + 3 ≤ B₂ z := by
        have hA2_ge : (R_dom ^ 2 + 3) / (1 - Real.exp (-K * c₀ * δ₀)) ≤ A₂ := le_max_right _ _
        have hexp : Real.exp (-K * ψ z) ≤ Real.exp (-K * c₀ * δ₀) := Real.exp_le_exp.mpr (by nlinarith)
        calc R_dom ^ 2 + 3 = ((R_dom ^ 2 + 3) / (1 - Real.exp (-K * c₀ * δ₀))) * (1 - Real.exp (-K * c₀ * δ₀)) :=
              (div_mul_cancel₀ _ h1m_pos.ne').symm
          _ ≤ A₂ * (1 - Real.exp (-K * ψ z)) := mul_le_mul hA2_ge (by linarith) h1m_pos.le hA₂_pos.le
      have hdiff_ge : 1 ≤ B₂ z - B₁ z := by linarith [(hB₁_bounds z hz).2]
      have hd1_zero : deriv smoothMin1 (B₂ z - B₁ z) = 0 := by
        rw [deriv_smoothMin1, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      rw [hd1_zero, sub_zero, one_mul, zero_mul, add_zero] at hlap_w
      linarith

/-- Boundary-scale barrier for small radii r < r_max. -/
theorem exists_scale_barrier (hn : 2 ≤ n) {Ω : Set (Space n)} (hΩ : IsC2Domain Ω) :
    let d := fun z => Metric.infDist z (frontier Ω)
    ∃ (r_max C_scale : ℝ), 0 < r_max ∧ 0 < C_scale ∧
      ∀ r : ℝ, 0 < r → r < r_max →
        ∃ v : Space n → ℝ, ContDiff ℝ 2 v ∧
          (∀ z ∈ Ω, 0 ≤ v z ∧ v z ≤ C_scale * r * d z) ∧
          (∀ z ∈ Ω, 0 ≤ -laplacian v z) ∧
          (∀ z ∈ Ω, d z ≤ 3 * r → 1 ≤ -laplacian v z) := by
  intro d
  obtain ⟨ψ, c₀, C₀, c₁, M₀, δ₀, hc₀, hC₀, hc₁, hM₀, hδ₀, hψ_cd, _, hψ_d, hψ_grad, hψ_lap⟩ :=
    exists_smooth_defining_fn hn hΩ
  let K := max 1 ((M₀ + 1) / c₁ ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ge : (M₀ + 1) / c₁ ^ 2 ≤ K := le_max_right _ _
  let r_max := min (c₀ * δ₀ / (6 * C₀)) 1
  have hr_max_pos : 0 < r_max := lt_min (by positivity) zero_lt_one
  let A := Real.exp (3 * K * C₀)
  have hA_pos : 0 < A := Real.exp_pos _
  refine ⟨r_max, A * K * C₀, hr_max_pos, by positivity, ?_⟩
  intro r hr_pos hr_lt
  have hr_le1 : r ≤ 1 := (hr_lt.trans_le (min_le_right _ _)).le
  have hr_bd : 3 * C₀ * r < c₀ * δ₀ := by
    have h1 : r < c₀ * δ₀ / (6 * C₀) := hr_lt.trans_le (min_le_left _ _)
    have h2 : 6 * C₀ * r < c₀ * δ₀ := by
      have := (lt_div_iff₀ (by positivity : 0 < 6 * C₀)).mp h1; linarith
    nlinarith [mul_pos hC₀ hr_pos]
  let a_r := 1 - Real.exp (-3 * K * C₀)
  let b_r := 1 - Real.exp (-K * c₀ * δ₀ / r)
  have hab : a_r < b_r := by
    dsimp [a_r, b_r]
    have h1 : -K * c₀ * δ₀ / r < -3 * K * C₀ := by
      rw [div_lt_iff₀ hr_pos]; nlinarith
    linarith [Real.exp_lt_exp.mpr h1]
  let w : Space n → ℝ := fun z => 1 - Real.exp (-(K / r) * ψ z)
  have hw_cd : ContDiff ℝ 2 w :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul hψ_cd))
  let v : Space n → ℝ := fun z => A * r ^ 2 * smoothCap a_r b_r (w z)
  have hv_cd : ContDiff ℝ 2 v :=
    contDiff_const.mul ((contDiff_smoothCap a_r b_r).comp hw_cd)
  have hw_lap : ∀ z ∈ Ω, d z ≤ δ₀ →
      laplacian w z ≤ -(Real.exp (-(K / r) * ψ z) / r ^ 2) := by
    intro z hz hdz
    have h1 := laplacian_exp_barrier (A := 1) (K := K / r) hψ_cd z
    simp only [one_mul] at h1
    have hweq : w = fun x => 1 * (1 - Real.exp (-(K / r) * ψ x)) := by ext x; simp [w]
    rw [hweq, laplacian_exp_barrier hψ_cd z]
    simp only [one_mul]
    have hg2 : c₁ ^ 2 ≤ ‖grad ψ z‖ ^ 2 := pow_le_pow_left₀ hc₁.le (hψ_grad z hz hdz) 2
    have hlap_le : laplacian ψ z ≤ M₀ := (le_abs_self _).trans (hψ_lap z hz)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKc : M₀ + 1 ≤ K * c₁ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc₁)).mp hK_ge
    have hquad : 1 / r ^ 2 ≤ (K / r) ^ 2 * ‖grad ψ z‖ ^ 2 - (K / r) * laplacian ψ z := by
      have hnum : 1 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 - K * r * laplacian ψ z := by
        have h3 : K ^ 2 * c₁ ^ 2 ≤ K ^ 2 * ‖grad ψ z‖ ^ 2 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg K)
        have h4 : K * r * laplacian ψ z ≤ K * M₀ := by
          have : r * laplacian ψ z ≤ M₀ := by
            by_cases hlp : 0 ≤ laplacian ψ z
            · exact (mul_le_of_le_one_left hlp hr_le1).trans hlap_le
            · linarith [mul_nonpos_of_nonneg_of_nonpos hr_pos.le (le_of_not_ge hlp)]
          nlinarith
        nlinarith
      have hrew : (K / r) ^ 2 * ‖grad ψ z‖ ^ 2 - (K / r) * laplacian ψ z =
          (K ^ 2 * ‖grad ψ z‖ ^ 2 - K * r * laplacian ψ z) / r ^ 2 := by field_simp [hr_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg r)
    have hexp_pos : 0 < Real.exp (-(K / r) * ψ z) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hquad hexp_pos.le
    have hrew2 : Real.exp (-(K / r) * ψ z) * (1 / r ^ 2) = Real.exp (-(K / r) * ψ z) / r ^ 2 := by ring
    linarith
  refine ⟨v, hv_cd, ?_, ?_, ?_⟩
  · intro z hz
    have hψ0 : 0 ≤ ψ z := (mul_nonneg hc₀.le Metric.infDist_nonneg).trans (hψ_d z hz).1
    have hw_nn : 0 ≤ w z := by
      dsimp [w]; linarith [Real.exp_le_one_iff.mpr (show -(K / r) * ψ z ≤ 0 by nlinarith [div_pos hK_pos hr_pos])]
    obtain ⟨hcap_nn, hcap_le⟩ := smoothCap_bounds (a := a_r) (b := b_r) hw_nn
    refine ⟨mul_nonneg (by positivity) hcap_nn, ?_⟩
    have hw_le : w z ≤ (K / r) * ψ z := by dsimp [w]; linarith [Real.add_one_le_exp (-(K / r) * ψ z)]
    calc v z = A * r ^ 2 * smoothCap a_r b_r (w z) := rfl
      _ ≤ A * r ^ 2 * w z := mul_le_mul_of_nonneg_left hcap_le (by positivity)
      _ ≤ A * r ^ 2 * ((K / r) * ψ z) := mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ A * r ^ 2 * ((K / r) * (C₀ * d z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_d z hz).2 (div_pos hK_pos hr_pos).le) (by positivity)
      _ = A * K * C₀ * r * d z := by field_simp [hr_pos.ne']
  · intro z hz
    have hlap_v : laplacian v z = A * r ^ 2 *
        (deriv (smoothCap a_r b_r) (w z) * laplacian w z +
         deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2) := by
      dsimp only [v]
      have hcw : ContDiff ℝ 2 (fun x => smoothCap a_r b_r (w x)) := (contDiff_smoothCap a_r b_r).comp hw_cd
      rw [laplacian_const_mul hcw, laplacian_comp_real (contDiff_smoothCap a_r b_r) hw_cd]
    have hd2_np : deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv2_smoothCap_nonpos hab _) (sq_nonneg _)
    have hd1_nn : 0 ≤ deriv (smoothCap a_r b_r) (w z) := by
      rw [deriv_smoothCap]; exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    by_cases hdz : d z ≤ δ₀
    · have hwl := hw_lap z hz hdz
      have hwl_np : laplacian w z ≤ 0 := hwl.trans (neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le (sq_nonneg r)))
      have hsum_np : deriv (smoothCap a_r b_r) (w z) * laplacian w z +
          deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2 ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1_nn hwl_np) hd2_np
      have hv_np : laplacian v z ≤ 0 := by rw [hlap_v]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum_np
      linarith
    · push Not at hdz
      have hψ_ge : c₀ * δ₀ ≤ ψ z := (mul_le_mul_of_nonneg_left hdz.le hc₀.le).trans (hψ_d z hz).1
      have hw_ge : b_r ≤ w z := by
        dsimp [b_r, w]
        have h1 : -(K / r) * ψ z ≤ -K * c₀ * δ₀ / r := by
          have : -K * ψ z / r ≤ -K * (c₀ * δ₀) / r :=
            div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
          linarith [show -(K / r) * ψ z = -K * ψ z / r by ring,
            show -K * c₀ * δ₀ / r = -K * (c₀ * δ₀) / r by ring]
        linarith [Real.exp_le_exp.mpr h1]
      have hd1_zero : deriv (smoothCap a_r b_r) (w z) = 0 := by
        rw [deriv_smoothCap, Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith)), sub_self]
      have hv_np : laplacian v z ≤ 0 := by
        rw [hlap_v, hd1_zero, zero_mul, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hd2_np
      linarith
  · intro z hz hdz3
    have hψ_le : ψ z ≤ 3 * C₀ * r := (hψ_d z hz).2.trans (by nlinarith)
    have hdz_le : d z ≤ δ₀ := by
      have : c₀ * d z ≤ c₀ * δ₀ := (hψ_d z hz).1.trans (hψ_le.trans hr_bd.le)
      exact le_of_mul_le_mul_left this hc₀
    have hw_le_ar : w z ≤ a_r := by
      dsimp [w, a_r]
      have h1 : -3 * K * C₀ ≤ -(K / r) * ψ z := by
        have : -(K / r) * (3 * C₀ * r) ≤ -(K / r) * ψ z := by nlinarith [div_pos hK_pos hr_pos]
        have heq : -(K / r) * (3 * C₀ * r) = -3 * K * C₀ := by field_simp [hr_pos.ne']
        linarith
      linarith [Real.exp_le_exp.mpr h1]
    have hd1_one : deriv (smoothCap a_r b_r) (w z) = 1 := by
      rw [deriv_smoothCap, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hab).le), sub_zero]
    have hd2_np : deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (deriv2_smoothCap_nonpos hab _) (sq_nonneg _)
    have hlap_v : laplacian v z = A * r ^ 2 *
        (1 * laplacian w z + deriv (deriv (smoothCap a_r b_r)) (w z) * ‖grad w z‖ ^ 2) := by
      dsimp only [v]
      have hcw : ContDiff ℝ 2 (fun x => smoothCap a_r b_r (w x)) := (contDiff_smoothCap a_r b_r).comp hw_cd
      rw [laplacian_const_mul hcw, laplacian_comp_real (contDiff_smoothCap a_r b_r) hw_cd, hd1_one]
    have hwl := hw_lap z hz hdz_le
    have hexp_ge : Real.exp (-3 * K * C₀) ≤ Real.exp (-(K / r) * ψ z) := by
      apply Real.exp_le_exp.mpr
      have : -(K / r) * (3 * C₀ * r) ≤ -(K / r) * ψ z := by nlinarith [div_pos hK_pos hr_pos]
      have heq : -(K / r) * (3 * C₀ * r) = -3 * K * C₀ := by field_simp [hr_pos.ne']
      linarith
    have hprod : 1 ≤ A * r ^ 2 * (Real.exp (-(K / r) * ψ z) / r ^ 2) := by
      have hcancel : A * r ^ 2 * (Real.exp (-(K / r) * ψ z) / r ^ 2) = A * Real.exp (-(K / r) * ψ z) := by
        field_simp [hr_pos.ne']
      rw [hcancel]
      calc (1 : ℝ) = A * Real.exp (-3 * K * C₀) := by dsimp [A]; rw [← Real.exp_add]; simp
        _ ≤ A * Real.exp (-(K / r) * ψ z) := mul_le_mul_of_nonneg_left hexp_ge hA_pos.le
    rw [hlap_v]
    nlinarith [show 0 ≤ A * r ^ 2 by positivity]

/-! Part D.4: Radial smooth ball kernel and dyadic shell integrals -/

def radBump (s : ℝ) : ℝ := 1 - Real.smoothTransition (2 * s - 1)

lemma contDiff_radBump : ContDiff ℝ 2 radBump :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma radBump_nonneg (s : ℝ) : 0 ≤ radBump s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma radBump_le_one (s : ℝ) : radBump s ≤ 1 := by
  unfold radBump; linarith [Real.smoothTransition.nonneg (2 * s - 1)]

lemma radBump_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) : radBump s = 1 := by
  unfold radBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

lemma radBump_of_one_le {s : ℝ} (hs : 1 ≤ s) : radBump s = 0 := by
  unfold radBump
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

def radMass (n : ℕ) : ℝ := ∫ y : Space n, radBump ‖y‖
def radShellMass (n : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ (n - 1) * radBump u

lemma radBump_hasCompactSupport : HasCompactSupport (fun y : Space n => radBump ‖y‖) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (radBump_of_one_le (le_of_not_ge hlt))

lemma radBump_integrable : Integrable (fun y : Space n => radBump ‖y‖) volume :=
  (contDiff_radBump.continuous.comp continuous_norm).integrable_of_hasCompactSupport radBump_hasCompactSupport

lemma radMass_pos (n : ℕ) : 0 < radMass n := by
  unfold radMass
  have hball_pos : 0 < (volume (Metric.ball (0 : Space n) (1 / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  have hle : ∫ y in Metric.ball (0 : Space n) (1 / 2), (1 : ℝ) ≤ ∫ y : Space n, radBump ‖y‖ := by
    calc ∫ y in Metric.ball (0 : Space n) (1 / 2), (1 : ℝ)
        = ∫ y in Metric.ball (0 : Space n) (1 / 2), radBump ‖y‖ := by
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact (radBump_of_le_half hy.le).symm
      _ ≤ ∫ y : Space n, radBump ‖y‖ :=
          setIntegral_le_integral radBump_integrable (Eventually.of_forall fun y => radBump_nonneg _)
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
  linarith

lemma radShellMass_pos (hn : 2 ≤ n) : 0 < radShellMass n := by
  unfold radShellMass
  have hcont : Continuous (fun u : ℝ => u ^ (n - 1) * radBump u) :=
    (continuous_pow (n - 1)).mul contDiff_radBump.continuous
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  rw [hsplit]
  have h1 : ∫ u in (0 : ℝ)..(1 / 2), u ^ (n - 1) * radBump u = (1 / 2 : ℝ) ^ n / (n : ℝ) := by
    have hcongr : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), u ^ (n - 1) * radBump u = u ^ (n - 1) := fun u hu => by
      have hle : u ≤ 1 / 2 := (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) ▸ hu).2
      rw [radBump_of_le_half hle, mul_one]
    rw [intervalIntegral.integral_congr hcongr, integral_pow]
    have hn1 : n - 1 + 1 = n := by omega
    have hn1r : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
    rw [hn1, hn1r, zero_pow (by omega), sub_zero]
  have h2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..1, u ^ (n - 1) * radBump u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
      mul_nonneg (pow_nonneg (by linarith [hu.1]) _) (radBump_nonneg _)
  have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ n / (n : ℝ) := by positivity
  linarith

def radFlux (n : ℕ) (ε r t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r))

lemma radFlux_scale_piece (hn : 2 ≤ n) {a t : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..t, u ^ (n - 1) * (a⁻¹ ^ n * radBump (u / a)) =
      ∫ v in (0 : ℝ)..(t / a), v ^ (n - 1) * radBump v := by
  have hrew : (fun u : ℝ => u ^ (n - 1) * (a⁻¹ ^ n * radBump (u / a))) =
      fun u => a⁻¹ * ((u / a) ^ (n - 1) * radBump (u / a)) := by
    ext u
    rw [div_pow, div_eq_mul_inv]
    have hpow : a⁻¹ * (a ^ (n - 1))⁻¹ = a⁻¹ ^ n := by
      rw [← inv_pow, ← pow_succ', show n - 1 + 1 = n by omega]
    calc u ^ (n - 1) * (a⁻¹ ^ n * radBump (u / a))
        = u ^ (n - 1) * ((a⁻¹ * (a ^ (n - 1))⁻¹) * radBump (u / a)) := by rw [hpow]
      _ = a⁻¹ * (u ^ (n - 1) * (a ^ (n - 1))⁻¹ * radBump (u / a)) := by ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div (f := fun v => v ^ (n - 1) * radBump v) (a := (0 : ℝ)) (b := t) ha.ne'
  rw [zero_div] at hcomp
  rw [hcomp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

lemma radFlux_eq_interval (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    radFlux n ε r t = ∫ v in (t / r)..(t / ε), v ^ (n - 1) * radBump v := by
  unfold radFlux
  have hcont1 : Continuous (fun u : ℝ => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε))) :=
    (continuous_pow _).mul (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε)))
  have hcont2 : Continuous (fun u : ℝ => u ^ (n - 1) * (r⁻¹ ^ n * radBump (u / r))) :=
    (continuous_pow _).mul (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r)))
  have hsub : (fun u : ℝ => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r))) =
      fun u => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε)) - u ^ (n - 1) * (r⁻¹ ^ n * radBump (u / r)) := by
    ext u; ring
  rw [hsub, intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 t) (hcont2.intervalIntegrable 0 t),
    radFlux_scale_piece hn hε, radFlux_scale_piece hn hr]
  have hcontv : Continuous (fun v : ℝ => v ^ (n - 1) * radBump v) :=
    (continuous_pow _).mul contDiff_radBump.continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcontv.intervalIntegrable (μ := volume) 0 (t / r))
    (hcontv.intervalIntegrable (μ := volume) (t / r) (t / ε))
  linarith

lemma radFlux_bounds (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hεr : ε < r) (ht : 0 ≤ t) :
    0 ≤ radFlux n ε r t ∧ radFlux n ε r t ≤ radShellMass n := by
  have hr : 0 < r := hε.trans hεr
  rw [radFlux_eq_interval hn hε hr]
  have hle : t / r ≤ t / ε := div_le_div_of_nonneg_left ht hε hεr.le
  have hcontv : Continuous (fun v : ℝ => v ^ (n - 1) * radBump v) :=
    (continuous_pow _).mul contDiff_radBump.continuous
  constructor
  · exact intervalIntegral.integral_nonneg hle fun v hv =>
      mul_nonneg (pow_nonneg ((div_nonneg ht hr.le).trans hv.1) _) (radBump_nonneg _)
  · -- ∫_{t/r}^{t/ε} ≤ ∫_0^{max 1 (t/ε)} = ∫_0^1 = radShellMass n
    have hsplit1 : ∫ v in (0 : ℝ)..(t / ε), v ^ (n - 1) * radBump v =
        (∫ v in (0 : ℝ)..(t / r), v ^ (n - 1) * radBump v) +
        (∫ v in (t / r)..(t / ε), v ^ (n - 1) * radBump v) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontv.intervalIntegrable 0 (t / r)) (hcontv.intervalIntegrable (t / r) (t / ε))).symm
    have hnn1 : 0 ≤ ∫ v in (0 : ℝ)..(t / r), v ^ (n - 1) * radBump v :=
      intervalIntegral.integral_nonneg (div_nonneg ht hr.le) fun v hv =>
        mul_nonneg (pow_nonneg hv.1 _) (radBump_nonneg _)
    have hle_m : ∫ v in (0 : ℝ)..(t / ε), v ^ (n - 1) * radBump v ≤ radShellMass n := by
      unfold radShellMass
      by_cases h1 : t / ε ≤ 1
      · have hs := (intervalIntegral.integral_add_adjacent_intervals
          (hcontv.intervalIntegrable (μ := volume) 0 (t / ε))
          (hcontv.intervalIntegrable (μ := volume) (t / ε) 1)).symm
        have hnn2 : 0 ≤ ∫ v in (t / ε)..1, v ^ (n - 1) * radBump v :=
          intervalIntegral.integral_nonneg h1 fun v hv =>
            mul_nonneg (pow_nonneg ((div_nonneg ht hε.le).trans hv.1) _) (radBump_nonneg _)
        linarith
      · push Not at h1
        have hs := (intervalIntegral.integral_add_adjacent_intervals
          (hcontv.intervalIntegrable (μ := volume) 0 1)
          (hcontv.intervalIntegrable (μ := volume) 1 (t / ε))).symm
        have hz : ∫ v in (1 : ℝ)..(t / ε), v ^ (n - 1) * radBump v = 0 := by
          rw [intervalIntegral.integral_congr (fun v hv => by
            have hge : 1 ≤ v := (Set.uIcc_of_le h1.le ▸ hv).1
            rw [radBump_of_one_le hge, mul_zero])]
          simp
        linarith
    linarith

lemma radFlux_eq_zero_of_ge (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hεr : ε < r) (ht : r ≤ t) :
    radFlux n ε r t = 0 := by
  have hr : 0 < r := hε.trans hεr
  rw [radFlux_eq_interval hn hε hr]
  have h1 : 1 ≤ t / r := (one_le_div hr).mpr ht
  have hle : t / r ≤ t / ε := div_le_div_of_nonneg_left (hr.le.trans ht) hε hεr.le
  rw [intervalIntegral.integral_congr (fun v hv => by
    have hge : 1 ≤ v := h1.trans (Set.uIcc_of_le hle ▸ hv).1
    rw [radBump_of_one_le hge, mul_zero])]
  simp

lemma radFlux_of_le_half (hn : 2 ≤ n) {ε r t : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (ht0 : 0 ≤ t) (ht : t ≤ ε / 2) :
    radFlux n ε r t = (ε⁻¹ ^ n - r⁻¹ ^ n) * t ^ n / (n : ℝ) := by
  unfold radFlux
  have hcongr : ∀ u ∈ uIcc (0 : ℝ) t,
      u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r)) =
      (ε⁻¹ ^ n - r⁻¹ ^ n) * u ^ (n - 1) := by
    intro u hu
    have hu_le : u ≤ ε / 2 := (Set.uIcc_of_le ht0 ▸ hu).2.trans ht
    have h1 : radBump (u / ε) = 1 := radBump_of_le_half ((div_le_iff₀ hε).mpr (by linarith))
    have h2 : radBump (u / r) = 1 := radBump_of_le_half ((div_le_iff₀ (hε.trans hεr)).mpr (by linarith))
    rw [h1, h2]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_pow]
  have hn1 : n - 1 + 1 = n := by omega
  have hn1r : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
  rw [hn1, hn1r, zero_pow (by omega), sub_zero]
  ring

def radKernelIntegrand (n : ℕ) (ε r t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ (1 - (n : ℤ)) * radFlux n ε r t

def radKernelProfile (n : ℕ) (ε r s : ℝ) : ℝ :=
  (radMass n)⁻¹ * ∫ t in s..r, radKernelIntegrand n ε r t

lemma continuous_radKernelIntegrand (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) :
    Continuous (radKernelIntegrand n ε r) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : 0 < t₀
  · have hev : radKernelIntegrand n ε r =ᶠ[𝓝 t₀] fun t => t ^ (1 - (n : ℤ)) * radFlux n ε r t := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      simp [radKernelIntegrand, not_le.mpr (Set.mem_Ioi.mp ht)]
    refine ContinuousAt.congr ?_ hev.symm
    have hQcont : Continuous (radFlux n ε r) := intervalIntegral.continuous_primitive (fun a b =>
      ((continuous_pow _).mul ((continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε))).sub
        (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))))).intervalIntegrable a b) 0
    exact (continuousAt_zpow₀ t₀ (1 - (n : ℤ)) (Or.inl ht₀.ne')).mul hQcont.continuousAt
  · have hlt : t₀ < ε / 2 := lt_of_le_of_lt (not_lt.mp ht₀) (by positivity)
    let g : ℝ → ℝ := fun t => if t ≤ 0 then 0 else (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * t
    have hev : radKernelIntegrand n ε r =ᶠ[𝓝 t₀] g := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      dsimp only [radKernelIntegrand, g]
      split_ifs with hle
      · rfl
      · push Not at hle
        rw [radFlux_of_le_half hn hε hεr hle.le ht.le]
        have hpow : t ^ (1 - (n : ℤ)) * t ^ n = t := by
          rw [← zpow_natCast t n, ← zpow_add₀ hle.ne']
          have : (1 - (n : ℤ)) + (n : ℤ) = 1 := by ring
          rw [this, zpow_one]
        calc t ^ (1 - (n : ℤ)) * ((ε⁻¹ ^ n - r⁻¹ ^ n) * t ^ n / (n : ℝ))
            = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * (t ^ (1 - (n : ℤ)) * t ^ n) := by ring
          _ = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * t := by rw [hpow]
    refine ContinuousAt.congr ?_ hev.symm
    have hg_eq : g = fun t => (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * max t 0 := by
      ext t; dsimp [g]
      split_ifs with hle
      · rw [max_eq_right hle, mul_zero]
      · rw [max_eq_left (le_of_not_ge hle)]
    rw [hg_eq]
    exact (continuous_const.mul (continuous_id.max continuous_const)).continuousAt

lemma radKernelProfile_of_ge (hn : 2 ≤ n) {ε r s : ℝ} (hε : 0 < ε) (hεr : ε < r) (hs : r ≤ s) :
    radKernelProfile n ε r s = 0 := by
  unfold radKernelProfile
  have hcongr : ∀ t ∈ uIcc s r, radKernelIntegrand n ε r t = 0 := fun t ht => by
    have hge : r ≤ t := (Set.uIcc_of_ge hs ▸ ht).1
    have hpos : 0 < t := (hε.trans hεr).trans_le hge
    simp [radKernelIntegrand, not_le.mpr hpos, radFlux_eq_zero_of_ge hn hε hεr hge]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma radKernelProfile_of_le_half (hn : 2 ≤ n) {ε r s : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hs0 : 0 ≤ s) (hs : s ≤ ε / 2) :
    radKernelProfile n ε r s = radKernelProfile n ε r (ε / 2) +
      (radMass n)⁻¹ * ((ε⁻¹ ^ n - r⁻¹ ^ n) / (2 * (n : ℝ))) * ((ε / 2) ^ 2 - s ^ 2) := by
  have hcont := continuous_radKernelIntegrand hn hε hεr
  unfold radKernelProfile
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable s (ε / 2)) (hcont.intervalIntegrable (ε / 2) r), mul_add]
  have hpiece : ∫ t in s..(ε / 2), radKernelIntegrand n ε r t =
      ((ε⁻¹ ^ n - r⁻¹ ^ n) / (2 * (n : ℝ))) * ((ε / 2) ^ 2 - s ^ 2) := by
    have hcongr : ∀ t ∈ uIcc s (ε / 2), radKernelIntegrand n ε r t =
        ((ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ)) * t := fun t ht => by
      have ht_mem := Set.uIcc_of_le hs ▸ ht
      rcases eq_or_lt_of_le (hs0.trans ht_mem.1) with rfl | htpos
      · simp [radKernelIntegrand]
      · simp only [radKernelIntegrand, not_le.mpr htpos, ↓reduceIte]
        rw [radFlux_of_le_half hn hε hεr htpos.le ht_mem.2]
        have hpow : t ^ (1 - (n : ℤ)) * t ^ n = t := by
          rw [← zpow_natCast t n, ← zpow_add₀ htpos.ne']
          have : (1 - (n : ℤ)) + (n : ℤ) = 1 := by ring
          rw [this, zpow_one]
        calc t ^ (1 - (n : ℤ)) * ((ε⁻¹ ^ n - r⁻¹ ^ n) * t ^ n / (n : ℝ))
            = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * (t ^ (1 - (n : ℤ)) * t ^ n) := by ring
          _ = (ε⁻¹ ^ n - r⁻¹ ^ n) / (n : ℝ) * t := by rw [hpow]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hpiece]; ring

lemma laplacian_radial_at_ne {P : ℝ → ℝ} {x₀ y : Space n} (hne : y ≠ x₀)
    (hP : ContDiffOn ℝ 2 P (Ioi 0)) :
    ContDiffAt ℝ 2 (fun z => P ‖z - x₀‖) y ∧
    laplacian (fun z => P ‖z - x₀‖) y =
      deriv (deriv P) ‖y - x₀‖ + ((n : ℝ) - 1) / ‖y - x₀‖ * deriv P ‖y - x₀‖ := by
  have hsub_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hs_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr hsub_ne
  have hP_at : ContDiffAt ℝ 2 P ‖y - x₀‖ := hP.contDiffAt (isOpen_Ioi.mem_nhds hs_pos)
  have hnorm_cd : ContDiffAt ℝ 2 (fun z : Space n => ‖z - x₀‖) y :=
    (contDiffAt_norm ℝ hsub_ne).comp y (contDiffAt_id.sub contDiffAt_const)
  have hcomp_cd : ContDiffAt ℝ 2 (fun z : Space n => P ‖z - x₀‖) y := hP_at.comp y hnorm_cd
  refine ⟨hcomp_cd, ?_⟩
  have hcd_norm : ∀ᶠ z in 𝓝 y, ∀ i : Fin n,
      coordDeriv i (fun w : Space n => ‖w - x₀‖) z = (z i - x₀ i) / ‖z - x₀‖ := by
    filter_upwards [isOpen_ne.mem_nhds hne] with z hz i
    have hzne : z - x₀ ≠ 0 := sub_ne_zero.mpr hz
    have hsub : HasFDerivAt (fun w : Space n => w - x₀) (ContinuousLinearMap.id ℝ (Space n)) z := by
      have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const x₀ z)
      rwa [sub_zero] at h
    have hsq_raw := hsub.inner ℝ hsub
    have heq_sq : (fun w : Space n => ‖w - x₀‖ ^ 2) = fun w => ⟪w - x₀, w - x₀⟫_ℝ :=
      funext fun w => (real_inner_self_eq_norm_sq _).symm
    rw [← heq_sq] at hsq_raw
    have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hzne)).ne'
    have hc := hsqrt.comp_hasFDerivAt z hsq_raw
    have hrew : (Real.sqrt ∘ fun w : Space n => ‖w - x₀‖ ^ 2) = fun w => ‖w - x₀‖ :=
      funext fun w => Real.sqrt_sq (norm_nonneg _)
    rw [hrew, Real.sqrt_sq (norm_nonneg _)] at hc
    unfold coordDeriv
    rw [hc.fderiv]
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, PiLp.sub_apply]
    field_simp [(norm_pos_iff.mpr hzne).ne']
    all_goals ring
  have hcd_comp : ∀ i : Fin n,
      coordDeriv i (fun w : Space n => P ‖w - x₀‖) =ᶠ[𝓝 y]
      fun z => deriv P ‖z - x₀‖ * ((z i - x₀ i) / ‖z - x₀‖) := by
    intro i
    filter_upwards [hcd_norm, isOpen_ne.mem_nhds hne] with z hzn hzne
    have hz_pos : 0 < ‖z - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    have hPz : DifferentiableAt ℝ P ‖z - x₀‖ :=
      (hP.contDiffAt (isOpen_Ioi.mem_nhds hz_pos)).differentiableAt (by decide)
    have hnd : DifferentiableAt ℝ (fun w : Space n => ‖w - x₀‖) z :=
      ((contDiffAt_norm ℝ (sub_ne_zero.mpr hzne) : ContDiffAt ℝ 1 _ _).comp z
        (contDiffAt_id.sub contDiffAt_const)).differentiableAt one_ne_zero
    rw [coordDeriv_comp_real (v := fun w => ‖w - x₀‖) hPz hnd i, hzn i]
  have hP'_cd : ContDiffOn ℝ 1 (deriv P) (Ioi 0) := hP.deriv_of_isOpen isOpen_Ioi (by decide)
  have hP'_diff : DifferentiableAt ℝ (deriv P) ‖y - x₀‖ :=
    (hP'_cd.contDiffAt (isOpen_Ioi.mem_nhds hs_pos)).differentiableAt one_ne_zero
  have hnorm_diff : DifferentiableAt ℝ (fun w : Space n => ‖w - x₀‖) y := hnorm_cd.differentiableAt (by decide)
  have hnorm_cd_y : ∀ i : Fin n, coordDeriv i (fun w : Space n => ‖w - x₀‖) y = (y i - x₀ i) / ‖y - x₀‖ :=
    hcd_norm.self_of_nhds
  have hterm : ∀ i : Fin n, coordDeriv i (coordDeriv i (fun w : Space n => P ‖w - x₀‖)) y =
      deriv (deriv P) ‖y - x₀‖ * (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 2 +
      deriv P ‖y - x₀‖ * (1 / ‖y - x₀‖ - (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3) := by
    intro i
    have heq_f : fderiv ℝ (coordDeriv i (fun w : Space n => P ‖w - x₀‖)) y =
        fderiv ℝ (fun z => deriv P ‖z - x₀‖ * ((z i - x₀ i) / ‖z - x₀‖)) y := (hcd_comp i).fderiv_eq
    change fderiv ℝ (coordDeriv i (fun w => P ‖w - x₀‖)) y (EuclideanSpace.single i 1) = _
    rw [heq_f]
    have h1 : DifferentiableAt ℝ (fun z : Space n => deriv P ‖z - x₀‖) y :=
      show DifferentiableAt ℝ (deriv P ∘ fun w : Space n => ‖w - x₀‖) y from hP'_diff.comp y hnorm_diff
    have hnum_diff : DifferentiableAt ℝ (fun z : Space n => z i - x₀ i) y :=
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).differentiableAt.sub (differentiableAt_const _)
    have h2 : DifferentiableAt ℝ (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) y := by
      have hdiv : (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) = fun z => (z i - x₀ i) * ‖z - x₀‖⁻¹ :=
        funext fun z => div_eq_mul_inv _ _
      rw [hdiv]
      exact hnum_diff.mul (hnorm_diff.fun_inv hs_pos.ne')
    have hcd1 : coordDeriv i (fun z : Space n => deriv P ‖z - x₀‖) y =
        deriv (deriv P) ‖y - x₀‖ * ((y i - x₀ i) / ‖y - x₀‖) := by
      rw [coordDeriv_comp_real (v := fun z => ‖z - x₀‖) hP'_diff hnorm_diff i, hnorm_cd_y i]
    have hcd_num : fderiv ℝ (fun z : Space n => z i - x₀ i) y (EuclideanSpace.single i 1) = 1 := by
      have hfd : HasFDerivAt (fun z : Space n => z i - x₀ i) (EuclideanSpace.proj i : Space n →L[ℝ] ℝ) y := by
        have h := (EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.sub (hasFDerivAt_const (x₀ i) y)
        rwa [sub_zero] at h
      rw [hfd.fderiv]; simp
    have hcd2 : coordDeriv i (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) y =
        1 / ‖y - x₀‖ - (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3 := by
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖y - x₀‖ ^ 2)⁻¹) ‖y - x₀‖ :=
        hasDerivAt_inv hs_pos.ne'
      have hinv_c : DifferentiableAt ℝ (fun z : Space n => ‖z - x₀‖⁻¹) y :=
        hnorm_diff.fun_inv hs_pos.ne'
      have hdiv_eq : (fun z : Space n => (z i - x₀ i) / ‖z - x₀‖) = fun z => (z i - x₀ i) * ‖z - x₀‖⁻¹ := by
        ext z; rw [div_eq_mul_inv]
      rw [hdiv_eq, coordDeriv_mul hnum_diff hinv_c i,
        coordDeriv_comp_real (v := fun z => ‖z - x₀‖) hinv.differentiableAt hnorm_diff i,
        hinv.deriv, hnorm_cd_y i]
      show (fderiv ℝ (fun z : Space n => z i - x₀ i) y (EuclideanSpace.single i 1)) * ‖y - x₀‖⁻¹ + _ = _
      rw [hcd_num]
      field_simp [hs_pos.ne']
      all_goals ring
    show coordDeriv i (fun z => deriv P ‖z - x₀‖ * ((z i - x₀ i) / ‖z - x₀‖)) y = _
    rw [coordDeriv_mul h1 h2 i, hcd1, hcd2]
    field_simp [hs_pos.ne']
  unfold laplacian
  have hsum_sq : ∑ i : Fin n, (y i - x₀ i) ^ 2 = ‖y - x₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hS1 : ∑ i : Fin n, deriv (deriv P) ‖y - x₀‖ * (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 2 =
      deriv (deriv P) ‖y - x₀‖ := by
    have : ∀ i : Fin n, deriv (deriv P) ‖y - x₀‖ * (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 2 =
        (deriv (deriv P) ‖y - x₀‖ / ‖y - x₀‖ ^ 2) * (y i - x₀ i) ^ 2 := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_sq]
    field_simp [hs_pos.ne']
  have hS2 : ∑ i : Fin n, deriv P ‖y - x₀‖ * (1 / ‖y - x₀‖ - (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3) =
      ((n : ℝ) - 1) / ‖y - x₀‖ * deriv P ‖y - x₀‖ := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∀ i : Fin n, (y i - x₀ i) ^ 2 / ‖y - x₀‖ ^ 3 = (‖y - x₀‖ ^ 3)⁻¹ * (y i - x₀ i) ^ 2 := fun i => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_sq]
    field_simp [hs_pos.ne']
  rw [hS1, hS2]

def radPotentialBound (n : ℕ) (r s : ℝ) : ℝ :=
  if n = 2 then Real.log (r / s) else s ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)

lemma radKernel_props (hn : 2 ≤ n) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (x₀ : Space n) :
    let φ : Space n → ℝ := fun y => radKernelProfile n ε r ‖y - x₀‖
    ContDiff ℝ 2 φ ∧
    (∀ y, 0 ≤ φ y) ∧
    (∀ y, r ≤ ‖y - x₀‖ → φ y = 0) ∧
    (∀ y, 0 < ‖y - x₀‖ → ‖y - x₀‖ < r → φ y ≤ (radShellMass n / radMass n) * radPotentialBound n r ‖y - x₀‖) ∧
    (∀ y, -laplacian φ y =
      (radMass n * ε ^ n)⁻¹ * radBump (‖y - x₀‖ / ε) -
      (radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
  intro φ
  have hr : 0 < r := hε.trans hεr
  have hIpos : 0 < radMass n := radMass_pos n
  have hcont_int := continuous_radKernelIntegrand hn hε hεr
  -- Smoothness and ODE of radKernelProfile on Ioi 0
  have hQ_deriv : ∀ t : ℝ, HasDerivAt (radFlux n ε r)
      (t ^ (n - 1) * (ε⁻¹ ^ n * radBump (t / ε) - r⁻¹ ^ n * radBump (t / r))) t := fun t => by
    have hc : Continuous (fun u : ℝ => u ^ (n - 1) * (ε⁻¹ ^ n * radBump (u / ε) - r⁻¹ ^ n * radBump (u / r))) :=
      (continuous_pow _).mul ((continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε))).sub
        (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))))
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hP_deriv : ∀ s : ℝ, 0 < s → HasDerivAt (radKernelProfile n ε r)
      (-(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s)) s := fun s hs => by
    have h := intervalIntegral.integral_hasDerivAt_left (hcont_int.intervalIntegrable s r)
      (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt
    have hcm : HasDerivAt (radKernelProfile n ε r) ((radMass n)⁻¹ * -(radKernelIntegrand n ε r s)) s :=
      h.const_mul (radMass n)⁻¹
    simp only [radKernelIntegrand, not_le.mpr hs, ↓reduceIte] at hcm
    have hmul : (radMass n)⁻¹ * -(s ^ (1 - (n : ℤ)) * radFlux n ε r s) =
        -(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s) := by ring
    exact hmul ▸ hcm
  have hP_cd_pos : ContDiffOn ℝ 2 (radKernelProfile n ε r) (Ioi 0) := by
    have h2 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := rfl
    rw [h2, contDiffOn_succ_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun s hs => (hP_deriv s hs).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
    have heq : EqOn (derivWithin (radKernelProfile n ε r) (Ioi 0))
        (fun s => -(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s)) (Ioi 0) := by
      intro s hs
      rw [derivWithin_of_isOpen isOpen_Ioi hs, (hP_deriv s hs).deriv]
    refine ContDiffOn.congr ?_ heq
    have hQ_cd : ContDiff ℝ 1 (radFlux n ε r) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hQ_deriv t).differentiableAt, ?_⟩
      have hdq : deriv (radFlux n ε r) = fun t => t ^ (n - 1) * (ε⁻¹ ^ n * radBump (t / ε) - r⁻¹ ^ n * radBump (t / r)) :=
        funext fun t => (hQ_deriv t).deriv
      rw [hdq]
      exact (continuous_pow _).mul ((continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const ε))).sub
        (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))))
    have hzpow : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (1 - (n : ℤ))) (Ioi 0) := by
      have heq_z : EqOn (fun s : ℝ => s ^ (1 - (n : ℤ))) (fun s : ℝ => (s ^ (n - 1))⁻¹) (Ioi 0) := by
        intro s _
        dsimp only
        rw [show (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have hpow : ContDiffOn ℝ 1 (fun s : ℝ => s ^ (n - 1)) (Ioi 0) :=
        (contDiffOn_id (𝕜 := ℝ) (E := ℝ)).pow (n - 1)
      exact (hpow.inv (fun s (hs : 0 < s) => pow_ne_zero _ hs.ne')).congr heq_z
    exact contDiffOn_const.mul (hzpow.mul hQ_cd.contDiffOn)
  have hP_ode : ∀ s : ℝ, 0 < s →
      deriv (deriv (radKernelProfile n ε r)) s + ((n : ℝ) - 1) / s * deriv (radKernelProfile n ε r) s =
      -((radMass n * ε ^ n)⁻¹ * radBump (s / ε) - (radMass n * r ^ n)⁻¹ * radBump (s / r)) := by
    intro s hs
    have hev : deriv (radKernelProfile n ε r) =ᶠ[𝓝 s]
        fun t => -(radMass n)⁻¹ * (t ^ (1 - (n : ℤ)) * radFlux n ε r t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact (hP_deriv t ht).deriv
    have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - (n : ℤ))) ((1 - (n : ℝ)) * s ^ (-(n : ℤ))) s := by
      have hz := hasDerivAt_zpow (1 - (n : ℤ)) s (Or.inl hs.ne')
      have he1 : ((1 - (n : ℤ) : ℤ) : ℝ) = 1 - (n : ℝ) := by push_cast; ring
      have he2 : (1 - (n : ℤ)) - 1 = -(n : ℤ) := by ring
      rwa [he1, he2] at hz
    have h2 : HasDerivAt (fun t : ℝ => -(radMass n)⁻¹ * (t ^ (1 - (n : ℤ)) * radFlux n ε r t))
        (-(radMass n)⁻¹ * (((1 - (n : ℝ)) * s ^ (-(n : ℤ))) * radFlux n ε r s +
          s ^ (1 - (n : ℤ)) * (s ^ (n - 1) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r))))) s :=
      (h1.mul (hQ_deriv s)).const_mul (-(radMass n)⁻¹)
    have hd2 : deriv (deriv (radKernelProfile n ε r)) s =
        -(radMass n)⁻¹ * (((1 - (n : ℝ)) * s ^ (-(n : ℤ))) * radFlux n ε r s +
          s ^ (1 - (n : ℤ)) * (s ^ (n - 1) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r)))) := by
      rw [hev.deriv_eq, h2.deriv]
    rw [hd2, (hP_deriv s hs).deriv]
    have hp1 : s ^ (1 - (n : ℤ)) * s ^ (n - 1) = 1 := by
      rw [← zpow_natCast s (n - 1), ← zpow_add₀ hs.ne']
      have : (1 - (n : ℤ)) + ((n - 1 : ℕ) : ℤ) = 0 := by omega
      rw [this, zpow_zero]
    have hp2 : s ^ (1 - (n : ℤ)) / s = s ^ (-(n : ℤ)) := by
      rw [div_eq_mul_inv, ← zpow_neg_one s, ← zpow_add₀ hs.ne']
      congr 1; ring
    have hre1 : (radMass n)⁻¹ * ε⁻¹ ^ n = (radMass n * ε ^ n)⁻¹ := by rw [mul_inv, inv_pow]
    have hre2 : (radMass n)⁻¹ * r⁻¹ ^ n = (radMass n * r ^ n)⁻¹ := by rw [mul_inv, inv_pow]
    calc -(radMass n)⁻¹ * (((1 - (n : ℝ)) * s ^ (-(n : ℤ))) * radFlux n ε r s +
            s ^ (1 - (n : ℤ)) * (s ^ (n - 1) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r)))) +
          ((n : ℝ) - 1) / s * (-(radMass n)⁻¹ * (s ^ (1 - (n : ℤ)) * radFlux n ε r s))
        = -(radMass n)⁻¹ * ((1 - (n : ℝ)) * s ^ (-(n : ℤ)) * radFlux n ε r s +
            (s ^ (1 - (n : ℤ)) * s ^ (n - 1)) * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r))) -
          (radMass n)⁻¹ * (((n : ℝ) - 1) * (s ^ (1 - (n : ℤ)) / s) * radFlux n ε r s) := by ring
      _ = -(radMass n)⁻¹ * (ε⁻¹ ^ n * radBump (s / ε) - r⁻¹ ^ n * radBump (s / r)) := by
          rw [hp1, hp2, one_mul]; ring
      _ = -((radMass n * ε ^ n)⁻¹ * radBump (s / ε) - (radMass n * r ^ n)⁻¹ * radBump (s / r)) := by
          rw [← hre1, ← hre2]; ring
  -- Near x₀: φ agrees with a quadratic polynomial
  let c_q : ℝ := (radMass n)⁻¹ * ((ε⁻¹ ^ n - r⁻¹ ^ n) / (2 * (n : ℝ)))
  let poly : Space n → ℝ := fun y =>
    radKernelProfile n ε r (ε / 2) + c_q * ((ε / 2) ^ 2 - ‖y - x₀‖ ^ 2)
  have hpoly_cd : ContDiff ℝ 2 poly := by
    have hnsq : ContDiff ℝ 2 (fun y : Space n => ‖y - x₀‖ ^ 2) := by
      have heq : (fun y : Space n => ‖y - x₀‖ ^ 2) = fun y => ⟪y - x₀, y - x₀⟫_ℝ :=
        funext fun y => (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub hnsq))
  have hφ_eq_poly : ∀ᶠ y in 𝓝 x₀, φ y = poly y := by
    filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hε)] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact radKernelProfile_of_le_half hn hε hεr (norm_nonneg _) hy.le
  have hφ_cd : ContDiff ℝ 2 φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = x₀
    · subst hy
      exact hpoly_cd.contDiffAt.congr_of_eventuallyEq hφ_eq_poly
    · exact (laplacian_radial_at_ne hy hP_cd_pos).1
  refine ⟨hφ_cd, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : r ≤ ‖y - x₀‖
    · rw [show φ y = 0 from radKernelProfile_of_ge hn hε hεr hy]
    · push Not at hy
      unfold φ radKernelProfile
      apply mul_nonneg (inv_nonneg.mpr hIpos.le)
      refine intervalIntegral.integral_nonneg hy.le fun t ht => ?_
      dsimp [radKernelIntegrand]
      split_ifs with hle
      · exact le_rfl
      · push Not at hle
        exact mul_nonneg (zpow_nonneg hle.le _) (radFlux_bounds hn hε hεr hle.le).1
  · intro y hy
    exact radKernelProfile_of_ge hn hε hεr hy
  · intro y hy0 hyr
    unfold φ radKernelProfile
    have hle : ∫ t in ‖y - x₀‖..r, radKernelIntegrand n ε r t ≤
        ∫ t in ‖y - x₀‖..r, radShellMass n * t ^ (1 - (n : ℤ)) := by
      have hcont_r : ContinuousOn (fun t : ℝ => radShellMass n * t ^ (1 - (n : ℤ))) (uIcc ‖y - x₀‖ r) :=
        continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id _ fun t ht =>
          Or.inl (ne_of_gt (lt_of_lt_of_le hy0 (Set.uIcc_of_le hyr.le ▸ ht).1)))
      refine intervalIntegral.integral_mono_on hyr.le (hcont_int.intervalIntegrable _ _)
        (hcont_r.intervalIntegrable) fun t ht => ?_
      have htpos : 0 < t := lt_of_lt_of_le hy0 ht.1
      simp only [radKernelIntegrand, not_le.mpr htpos, ↓reduceIte]
      rw [mul_comm (radShellMass n)]
      exact mul_le_mul_of_nonneg_left (radFlux_bounds hn hε hεr htpos.le).2 (zpow_nonneg htpos.le _)
    rw [intervalIntegral.integral_const_mul] at hle
    have hint_pow : ∫ t in ‖y - x₀‖..r, t ^ (1 - (n : ℤ)) ≤ radPotentialBound n r ‖y - x₀‖ := by
      by_cases hn2 : n = 2
      · subst hn2
        have h1 : ∀ t ∈ uIcc ‖y - x₀‖ r, t ^ (1 - ((2 : ℕ) : ℤ)) = t⁻¹ := fun t _ => by
          have : (1 - ((2 : ℕ) : ℤ)) = -1 := by norm_num
          rw [this, zpow_neg_one]
        rw [intervalIntegral.integral_congr h1, integral_inv_of_pos hy0 hr]
        simp [radPotentialBound]
      · have hne : (1 - (n : ℤ)) ≠ -1 := by omega
        have hint := integral_zpow (a := ‖y - x₀‖) (b := r) (n := 1 - (n : ℤ))
          (Or.inr ⟨hne, fun h0 => by linarith [(Set.uIcc_of_le hyr.le ▸ h0).1]⟩)
        rw [hint]
        simp only [radPotentialBound, hn2, ↓reduceIte]
        have he1 : (1 - (n : ℤ)) + 1 = 2 - (n : ℤ) := by ring
        have he2 : ((1 - (n : ℤ) : ℤ) : ℝ) + 1 = -((n : ℝ) - 2) := by push_cast; ring
        rw [he1, he2]
        have hn2' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        have hr_nn : 0 ≤ r ^ (2 - (n : ℤ)) := zpow_nonneg hr.le _
        have hrew : (r ^ (2 - (n : ℤ)) - ‖y - x₀‖ ^ (2 - (n : ℤ))) / -((n : ℝ) - 2) =
            ‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2) - r ^ (2 - (n : ℤ)) / ((n : ℝ) - 2) := by
          field_simp [(by linarith : (n : ℝ) - 2 ≠ 0)]; ring
        rw [hrew]
        linarith [div_nonneg hr_nn (by linarith : 0 ≤ (n : ℝ) - 2)]
    have hmul := mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left hint_pow (radShellMass_pos hn).le))
      (inv_nonneg.mpr hIpos.le)
    calc (radMass n)⁻¹ * ∫ t in ‖y - x₀‖..r, radKernelIntegrand n ε r t
        ≤ (radMass n)⁻¹ * (radShellMass n * radPotentialBound n r ‖y - x₀‖) := hmul
      _ = (radShellMass n / radMass n) * radPotentialBound n r ‖y - x₀‖ := by ring
  · intro y
    by_cases hy : y = x₀
    · subst hy
      have hlap_eq : laplacian φ y = laplacian poly y := by
        have hcd_eq : ∀ i : Fin n, coordDeriv i φ =ᶠ[𝓝 y] coordDeriv i poly := fun i => by
          filter_upwards [hφ_eq_poly.eventually_nhds] with z hz
          show fderiv ℝ φ z (EuclideanSpace.single i 1) = fderiv ℝ poly z (EuclideanSpace.single i 1)
          rw [Filter.EventuallyEq.fderiv_eq hz]
        unfold laplacian
        refine Finset.sum_congr rfl fun i _ => ?_
        show fderiv ℝ (coordDeriv i φ) y (EuclideanSpace.single i 1) =
          fderiv ℝ (coordDeriv i poly) y (EuclideanSpace.single i 1)
        rw [Filter.EventuallyEq.fderiv_eq (hcd_eq i)]
      rw [hlap_eq]
      have hlap_nsq : laplacian (fun z : Space n => ‖z - y‖ ^ 2) y = 2 * (n : ℝ) := by
        have hcd : ∀ i : Fin n, coordDeriv i (fun z : Space n => ‖z - y‖ ^ 2) = fun z => 2 * (z i - y i) := by
          intro i; ext z; unfold coordDeriv
          have hsub_fd : HasFDerivAt (fun w : Space n => w - y) (ContinuousLinearMap.id ℝ (Space n)) z := by
            have h := (hasFDerivAt_id (𝕜 := ℝ) z).sub (hasFDerivAt_const y z)
            rw [sub_zero] at h
            exact h
          have h1 := hsub_fd.inner ℝ hsub_fd
          have hsq : (fun w : Space n => ‖w - y‖ ^ 2) = fun w => ⟪w - y, w - y⟫_ℝ :=
            funext fun w => (real_inner_self_eq_norm_sq _).symm
          rw [hsq, h1.fderiv]
          simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, two_mul, PiLp.sub_apply]
        unfold laplacian
        have hsum : ∀ i : Fin n, coordDeriv i (coordDeriv i (fun z : Space n => ‖z - y‖ ^ 2)) y = 2 := by
          intro i; rw [hcd i]; unfold coordDeriv
          have hfd : HasFDerivAt (fun z : Space n => (2 : ℝ) * (z i - y i))
              ((2 : ℝ) • (EuclideanSpace.proj i : Space n →L[ℝ] ℝ)) y := by
            have h := ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.sub (hasFDerivAt_const (y i) y)).const_mul (2 : ℝ)
            rwa [sub_zero] at h
          rw [hfd.fderiv]; simp
        simp [hsum, mul_comm]
      have hnsq_cd : ContDiff ℝ 2 (fun z : Space n => ‖z - y‖ ^ 2) := by
        have heq : (fun z : Space n => ‖z - y‖ ^ 2) = fun z => ⟪z - y, z - y⟫_ℝ :=
          funext fun z => (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
      dsimp only [poly]
      rw [laplacian_add contDiff_const (contDiff_const.mul (contDiff_const.sub hnsq_cd)),
        laplacian_const, zero_add, laplacian_const_mul (contDiff_const.sub hnsq_cd),
        laplacian_sub contDiff_const hnsq_cd, laplacian_const, zero_sub, hlap_nsq]
      simp only [sub_self, norm_zero, zero_div, radBump_of_le_half (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hre1 : (radMass n)⁻¹ * ε⁻¹ ^ n = (radMass n * ε ^ n)⁻¹ := by rw [mul_inv, inv_pow]
      have hre2 : (radMass n)⁻¹ * r⁻¹ ^ n = (radMass n * r ^ n)⁻¹ := by rw [mul_inv, inv_pow]
      dsimp only [c_q]
      rw [← hre1, ← hre2]
      field_simp [hn0]
    · have hrad := (laplacian_radial_at_ne hy hP_cd_pos).2
      have hode := hP_ode ‖y - x₀‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
      linarith

/-! Part D.5: Dyadic shell integrals, Besicovitch limit, and Upper Bound H1 -/

lemma ball_diff_singleton_subset_dyadic (x₀ : Space n) {r : ℝ} (hr : 0 < r) :
    Metric.ball x₀ r \ {x₀} ⊆ ⋃ k : ℕ,
      Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r) := by
  intro y ⟨hy_ball, hy_ne⟩
  have hy_pos : 0 < dist y x₀ := dist_pos.mpr hy_ne
  have hy_lt : dist y x₀ < r := Metric.mem_ball.mp hy_ball
  have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * r ≤ dist y x₀ := by
    have ht : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1) * r) atTop (𝓝 (0 * r)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).mul_const r
    rw [zero_mul] at ht
    obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hy_pos)).exists
    exact ⟨k, hk.le⟩
  classical
  let k := Nat.find hex
  have hk_ge : (2 : ℝ)⁻¹ ^ (k + 1) * r ≤ dist y x₀ := Nat.find_spec hex
  have hk_lt : dist y x₀ < (2 : ℝ)⁻¹ ^ k * r := by
    cases hk0 : k with
    | zero => simpa using hy_lt
    | succ m =>
      have hnot := Nat.find_min hex (show m < k by omega)
      exact lt_of_not_ge hnot
  exact mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr hk_lt, fun h => not_le_of_gt (Metric.mem_ball.mp h) hk_ge⟩

lemma volume_ball_scale (hn : 2 ≤ n) (x₀ : Space n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x₀ r) = ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : Space n) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 := Measure.addHaar_ball (μ := (volume : Measure (Space n))) (x := x₀) (r := r) hr
  have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  rw [hfin] at h1
  rw [h1, ENNReal.ofReal_pow hr]

lemma integral_rpow_ball_le (hn : 3 ≤ n) (x₀ : Space n) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) (Metric.ball x₀ r) volume ∧
    ∫ y in Metric.ball x₀ r, ‖y - x₀‖ ^ (2 - (n : ℤ)) ≤
      (2 : ℝ) ^ (n - 2) * (4 / 3) * (volume (Metric.ball (0 : Space n) 1)).toReal * r ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let V₁ := volume (Metric.ball (0 : Space n) 1)
  have hV₁_lt : V₁ < ⊤ := MeasureTheory.measure_ball_lt_top
  have hS_bound : ∀ k : ℕ,
      ∫⁻ y in Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r),
        ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k) * V₁ := by
    intro k
    let S := Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r)
    have hpt : ∀ y ∈ S, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) := by
      intro y ⟨_, hge⟩
      have hge' : (2 : ℝ)⁻¹ ^ (k + 1) * r ≤ ‖y - x₀‖ := by
        rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hge (Metric.mem_ball.mpr h))
      apply ENNReal.ofReal_le_ofReal
      have hpos_l : 0 < (2 : ℝ)⁻¹ ^ (k + 1) * r := by positivity
      have hpos_y : 0 < ‖y - x₀‖ := hpos_l.trans_le hge'
      have hexp : 2 - (n : ℤ) = -((n - 2 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hpow_le : ((2 : ℝ)⁻¹ ^ (k + 1) * r) ^ (n - 2) ≤ ‖y - x₀‖ ^ (n - 2) :=
        pow_le_pow_left₀ hpos_l.le hge' _
      have hinv := inv_anti₀ (by positivity) hpow_le
      refine hinv.trans_eq ?_
      rw [mul_pow, mul_inv, ← pow_mul, inv_pow, inv_inv, mul_comm]
    calc ∫⁻ y in S, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))
        ≤ ∫⁻ _ in S, ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) :=
          setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) * volume S := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ))) *
          volume (Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r)) := by
          gcongr; exact sdiff_subset
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k) * V₁ := by
          rw [volume_ball_scale (by omega) x₀ (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (zpow_nonneg hr.le _))]
          change ENNReal.ofReal _ * V₁ = ENNReal.ofReal _ * V₁
          congr 1; congr 1
          have hpow_r : r ^ (2 - (n : ℤ)) * r ^ n = r ^ 2 := by
            have h1 : r ^ n = r ^ (n : ℤ) := (zpow_natCast r n).symm
            rw [h1, ← zpow_add₀ hr.ne']
            have h2 : (2 - (n : ℤ)) + (n : ℤ) = (2 : ℕ) := by push_cast; ring
            rw [h2, zpow_natCast]
          have hpow_2 : (2 : ℝ) ^ ((k + 1) * (n - 2)) * (2 : ℝ)⁻¹ ^ (k * n) =
              (2 : ℝ) ^ (n - 2) * (1 / 4 : ℝ) ^ k := by
            have h1 : (2 : ℝ) ^ ((k + 1) * (n - 2)) = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (k * (n - 2)) := by
              rw [← pow_add]; congr 1; ring
            have h2 : (2 : ℝ)⁻¹ ^ (k * n) = ((2 : ℝ) ^ (k * (n - 2)))⁻¹ * ((2 : ℝ) ^ (2 * k))⁻¹ := by
              rw [inv_pow, ← mul_inv, ← pow_add]; congr 2
              have hkn : k * (n - 2) + 2 * k = k * n := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_comm 2 k, Nat.sub_add_cancel (Nat.mul_le_mul_left k (by omega))]
              exact hkn.symm
            have h3 : ((2 : ℝ) ^ (2 * k))⁻¹ = (1 / 4 : ℝ) ^ k := by
              rw [pow_mul, ← inv_pow]; norm_num
            rw [h1, h2, h3]
            have hne : (2 : ℝ) ^ (k * (n - 2)) ≠ 0 := by positivity
            field_simp [hne]
          rw [mul_pow, ← pow_mul]
          calc (2 : ℝ) ^ ((k + 1) * (n - 2)) * r ^ (2 - (n : ℤ)) * ((2 : ℝ)⁻¹ ^ (k * n) * r ^ n)
              = ((2 : ℝ) ^ ((k + 1) * (n - 2)) * (2 : ℝ)⁻¹ ^ (k * n)) * (r ^ (2 - (n : ℤ)) * r ^ n) := by ring
            _ = (2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k := by rw [hpow_2, hpow_r]; ring
  have hlt_lintegral : ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * (4 / 3) * r ^ 2) * V₁ := by
    have hdiff_le : ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) ≤
        ∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) := by
      have hsub : Metric.ball x₀ r ⊆ (Metric.ball x₀ r \ {x₀}) ∪ {x₀} := fun y hy => by
        by_cases h : y = x₀
        · exact Or.inr h
        · exact Or.inl ⟨hy, h⟩
      calc ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))
          ≤ ∫⁻ y in (Metric.ball x₀ r \ {x₀}) ∪ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))) +
            (∫⁻ y in ({x₀} : Set (Space n)), ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))) := lintegral_union_le _ _ _
        _ = ∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) := by
            rw [setLIntegral_measure_zero _ _ (measure_singleton x₀), add_zero]
    refine hdiff_le.trans ?_
    calc ∫⁻ y in Metric.ball x₀ r \ {x₀}, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))
        ≤ ∫⁻ y in ⋃ k : ℕ, Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r),
            ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) :=
          lintegral_mono_set (ball_diff_singleton_subset_dyadic x₀ hr)
      _ ≤ ∑' k : ℕ, ∫⁻ y in Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * r) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * r),
            ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k) * V₁ := ENNReal.tsum_le_tsum hS_bound
      _ = (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k)) * V₁ := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n - 2) * (4 / 3) * r ^ 2) * V₁ := by
          congr 1
          have hsum : HasSum (fun k : ℕ => (2 : ℝ) ^ (n - 2) * r ^ 2 * (1 / 4 : ℝ) ^ k)
              ((2 : ℝ) ^ (n - 2) * r ^ 2 * (1 - (1 / 4 : ℝ))⁻¹) :=
            (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
          congr 1; ring
  have hmeas : AEStronglyMeasurable (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) (volume.restrict (Metric.ball x₀ r)) := by
    have heq : (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) = fun y => (‖y - x₀‖ ^ (n - 2))⁻¹ := by
      ext y
      have hexp : 2 - (n : ℤ) = -((n - 2 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [heq]
    exact (((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const (n - 2)).inv).aestronglyMeasurable
  have hint : IntegrableOn (fun y : Space n => ‖y - x₀‖ ^ (2 - (n : ℤ))) (Metric.ball x₀ r) volume := by
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∫⁻ y in Metric.ball x₀ r, ‖‖y - x₀‖ ^ (2 - (n : ℤ))‖ₑ =
        ∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ))) :=
      lintegral_congr fun y => by rw [Real.enorm_eq_ofReal (zpow_nonneg (norm_nonneg _) _)]
    rw [hnorm]
    exact hlt_lintegral.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => zpow_nonneg (norm_nonneg _) _) hmeas]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₁_lt.ne) hlt_lintegral
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  calc (∫⁻ y in Metric.ball x₀ r, ENNReal.ofReal (‖y - x₀‖ ^ (2 - (n : ℤ)))).toReal
      ≤ (2 : ℝ) ^ (n - 2) * (4 / 3) * r ^ 2 * V₁.toReal := htr
    _ = (2 : ℝ) ^ (n - 2) * (4 / 3) * V₁.toReal * r ^ 2 := by ring

lemma integral_log_ball_le (x₀ : Space 2) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    IntegrableOn (fun y : Space 2 => Real.log (s / ‖y - x₀‖)) (Metric.ball x₀ t) volume ∧
    ∫ y in Metric.ball x₀ t, Real.log (s / ‖y - x₀‖) ≤
      (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * (volume (Metric.ball (0 : Space 2) 1)).toReal * t ^ 2 := by
  let V₁ := volume (Metric.ball (0 : Space 2) 1)
  have hV₁_lt : V₁ < ⊤ := MeasureTheory.measure_ball_lt_top
  have hlog_st_nn : 0 ≤ Real.log (s / t) := Real.log_nonneg ((one_le_div ht).mpr hts)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hS_bound : ∀ k : ℕ,
      ∫⁻ y in Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * t) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * t),
        ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
      ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2) * V₁ := by
    intro k
    let S := Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * t) \ Metric.ball x₀ ((2 : ℝ)⁻¹ ^ (k + 1) * t)
    have hpt : ∀ y ∈ S, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
        ENNReal.ofReal (Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2) := by
      intro y ⟨_, hge⟩
      have hge' : (2 : ℝ)⁻¹ ^ (k + 1) * t ≤ ‖y - x₀‖ := by
        rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hge (Metric.mem_ball.mpr h))
      apply ENNReal.ofReal_le_ofReal
      have hpos_l : 0 < (2 : ℝ)⁻¹ ^ (k + 1) * t := by positivity
      have hs_pos : 0 < s := ht.trans_le hts
      have hdiv_le : s / ‖y - x₀‖ ≤ (s / t) * (2 : ℝ) ^ (k + 1) := by
        calc s / ‖y - x₀‖ ≤ s / ((2 : ℝ)⁻¹ ^ (k + 1) * t) := div_le_div_of_nonneg_left hs_pos.le hpos_l hge'
          _ = (s / t) * (2 : ℝ) ^ (k + 1) := by rw [inv_pow]; field_simp [ht.ne']
      calc Real.log (s / ‖y - x₀‖)
          ≤ Real.log ((s / t) * (2 : ℝ) ^ (k + 1)) := Real.log_le_log (div_pos hs_pos (hpos_l.trans_le hge')) hdiv_le
        _ = Real.log (s / t) + Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_mul (div_pos hs_pos ht).ne' (by positivity)
        _ = Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hk_le : ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have h2k : (k : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ k := by
        have hnat : ∀ j : ℕ, j + 1 ≤ 2 * 2 ^ j := by
          intro j
          induction j with
          | zero => norm_num
          | succ m ih =>
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            calc m + 1 + 1 ≤ 2 * 2 ^ m + 1 := Nat.add_le_add_right ih 1
              _ ≤ 2 * 2 ^ m + 2 * 2 ^ m := Nat.add_le_add_left (by omega) _
              _ = 2 * 2 ^ (m + 1) := by ring
        exact_mod_cast hnat k
      calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k
          ≤ (2 * (2 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = 2 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ k := by rw [mul_pow]; ring
        _ = 2 * (1 / 2 : ℝ) ^ k := by norm_num
    calc ∫⁻ y in S, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))
        ≤ ENNReal.ofReal (Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2) * volume S := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
      _ ≤ ENNReal.ofReal (Real.log (s / t) + ((k : ℝ) + 1) * Real.log 2) *
          volume (Metric.ball x₀ ((2 : ℝ)⁻¹ ^ k * t)) := by
          gcongr; exact sdiff_subset
      _ ≤ ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2) * V₁ := by
          rw [volume_ball_scale (by omega) x₀ (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          change ENNReal.ofReal _ * V₁ ≤ ENNReal.ofReal _ * V₁
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hpow4 : ((2 : ℝ)⁻¹ ^ k * t) ^ 2 = (1 / 4 : ℝ) ^ k * t ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [hpow4]
          have hmul_k := mul_le_mul_of_nonneg_right hk_le hlog2_nn
          nlinarith [sq_nonneg t]
  have hlt_lintegral : ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
      ENNReal.ofReal ((4 / 3 * Real.log (s / t) + 4 * Real.log 2) * t ^ 2) * V₁ := by
    have hdiff_le : ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) ≤
        ∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) := by
      have hsub : Metric.ball x₀ t ⊆ (Metric.ball x₀ t \ {x₀}) ∪ {x₀} := fun y hy => by
        by_cases h : y = x₀
        · exact Or.inr h
        · exact Or.inl ⟨hy, h⟩
      calc ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))
          ≤ ∫⁻ y in (Metric.ball x₀ t \ {x₀}) ∪ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))) +
            (∫⁻ y in ({x₀} : Set (Space 2)), ENNReal.ofReal (Real.log (s / ‖y - x₀‖))) := lintegral_union_le _ _ _
        _ = ∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) := by
            rw [setLIntegral_measure_zero _ _ (measure_singleton x₀), add_zero]
    refine hdiff_le.trans ?_
    calc ∫⁻ y in Metric.ball x₀ t \ {x₀}, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))
        ≤ ∑' k : ℕ, ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2) * V₁ :=
          ((lintegral_mono_set (ball_diff_singleton_subset_dyadic x₀ ht)).trans (lintegral_iUnion_le _ _)).trans
            (ENNReal.tsum_le_tsum hS_bound)
      _ = (∑' k : ℕ, ENNReal.ofReal ((Real.log (s / t) * (1 / 4 : ℝ) ^ k + 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) * t ^ 2)) * V₁ :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal ((4 / 3 * Real.log (s / t) + 4 * Real.log 2) * t ^ 2) * V₁ := by
          congr 1
          have hs1 : HasSum (fun k : ℕ => Real.log (s / t) * (1 / 4 : ℝ) ^ k) (Real.log (s / t) * (1 - (1 / 4 : ℝ))⁻¹) :=
            (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          have hs2 : HasSum (fun k : ℕ => 2 * Real.log 2 * (1 / 2 : ℝ) ^ k) (2 * Real.log 2 * (1 - (1 / 2 : ℝ))⁻¹) :=
            (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          have hsum := (hs1.add hs2).mul_right (t ^ 2)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable, hsum.tsum_eq]
          congr 1; ring
  have hmeas : AEStronglyMeasurable (fun y : Space 2 => Real.log (s / ‖y - x₀‖)) (volume.restrict (Metric.ball x₀ t)) :=
    (Real.measurable_log.comp (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)).aestronglyMeasurable
  have hnn_ae : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ t), 0 ≤ Real.log (s / ‖y - x₀‖) := by
    have hnot_x0 : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ t), y ≠ x₀ :=
      ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hnot_x0] with y hy hne
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr (hy.le.trans hts))
  have hint : IntegrableOn (fun y : Space 2 => Real.log (s / ‖y - x₀‖)) (Metric.ball x₀ t) volume := by
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : ∫⁻ y in Metric.ball x₀ t, ‖Real.log (s / ‖y - x₀‖)‖ₑ =
        ∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖)) :=
      lintegral_congr_ae (hnn_ae.mono fun y hy => Real.enorm_eq_ofReal hy)
    rw [hnorm]
    exact hlt_lintegral.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt)
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn_ae hmeas]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₁_lt.ne) hlt_lintegral
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  calc (∫⁻ y in Metric.ball x₀ t, ENNReal.ofReal (Real.log (s / ‖y - x₀‖))).toReal
      ≤ (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * t ^ 2 * V₁.toReal := htr
    _ = (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁.toReal * t ^ 2 := by ring

lemma integral_radBump_scaled (x₀ : Space n) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : Space n, (radMass n * ε ^ n)⁻¹ * radBump (‖y - x₀‖ / ε) = 1 := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : Space n => radBump (‖y‖ / ε)) x₀]
  have hsmul : ∫ y : Space n, radBump (‖ε⁻¹ • y‖) =
      |(ε⁻¹) ^ Module.finrank ℝ (Space n)|⁻¹ * ∫ y : Space n, radBump ‖y‖ := by
    simpa [smul_eq_mul] using Measure.integral_comp_smul (μ := (volume : Measure (Space n)))
      (fun y : Space n => radBump ‖y‖) ε⁻¹
  have heq : (fun y : Space n => radBump (‖y‖ / ε)) = fun y => radBump ‖ε⁻¹ • y‖ := by
    ext y; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
  rw [heq, hsmul, finrank_euclideanSpace_fin, abs_of_pos (by positivity), inv_pow, inv_inv]
  change (radMass n * ε ^ n)⁻¹ * (ε ^ n * radMass n) = 1
  have hne1 : radMass n ≠ 0 := (radMass_pos n).ne'
  have hne2 : ε ^ n ≠ 0 := (pow_pos hε n).ne'
  field_simp [hne1, hne2]

/-- Radial mean-value inequality at all Lebesgue points of u⁺·1_Ω, simultaneously for all r > 0. -/
theorem radial_mean_value_ineq (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u g h : Space n → ℝ} {Du : Space n → Space n}
    (hu : HasZeroTraceGradient Ω u Du) (hh : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z ∧ 0 ≤ g z)
    (hweak : ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
      Integrable (fun z => g z * v z) (volume.restrict Ω) ∧
      Integrable (fun z => h z * v z) (volume.restrict Ω) ∧
      (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z))
    {Λ : ℝ} (hΛ_nn : 0 ≤ Λ) (hΛ : ∀ᵐ z ∂volume.restrict Ω, ℓ * h z ≤ Λ) :
    ∀ᵐ x₀ ∂volume.restrict Ω, ∀ r : ℝ, 0 < r →
      max (u x₀) 0 ≤ (radMass n * r ^ n)⁻¹ * (∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0) +
        (radShellMass n / radMass n) * ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ := by
  let μ := volume.restrict Ω
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcl_compact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl_compact.measure_lt_top⟩
  let U_ext : Space n → ℝ := Ω.indicator (fun y => max (u y) 0)
  have hU_int_Ω : Integrable (fun y => max (u y) 0) μ :=
    (hu.1.integrable one_le_two).sup (integrable_const 0)
  have hU_int : Integrable U_ext volume := (integrable_indicator_iff hopen.measurableSet).mpr hU_int_Ω
  have hleb := (Besicovitch.vitaliFamily (volume : Measure (Space n))).ae_tendsto_average_norm_sub
    hU_int.locallyIntegrable
  have hleb_Ω : ∀ᵐ x₀ ∂μ, Tendsto (fun s => ⨍ y in s, ‖U_ext y - U_ext x₀‖)
      ((Besicovitch.vitaliFamily volume).filterAt x₀) (𝓝 0) :=
    ae_restrict_of_ae hleb
  filter_upwards [hleb_Ω, ae_restrict_mem hopen.measurableSet] with x₀ hx₀ hx₀Ω r hr
  -- Apply Kato's inequality to radKernelProfile n ε_k r with ε_k = r / (k + 2)
  let ε : ℕ → ℝ := fun k => r / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_lt : ∀ k, ε k < r := fun k => by
    dsimp [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, one_div]; push_cast; ring_nf
    simpa [ε, div_eq_mul_inv] using h1.const_mul r
  -- For each k, bound ∫_Ω u⁺ * g_{ε_k} ≤ RHS
  have hstep : ∀ k : ℕ,
      ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y ≤
        (radMass n * r ^ n)⁻¹ * (∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0) +
        (radShellMass n / radMass n) * ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ := by
    intro k
    obtain ⟨hφ_cd, hφ_nn, hφ_zero, hφ_bd, hφ_lap⟩ := radKernel_props hn (hε_pos k) (hε_lt k) x₀
    let φ : Space n → ℝ := fun y => radKernelProfile n (ε k) r ‖y - x₀‖
    have hkato := kato_inequality hn hopen hbdd hℓ hu hh hsign hweak hφ_cd (fun z _ => hφ_nn z)
    -- Rewrite LHS of hkato using hφ_lap
    have hge_int : Integrable (fun y => max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) μ := by
      refine (hU_int_Ω.const_mul (radMass n * (ε k) ^ n)⁻¹).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact hU_int_Ω.aestronglyMeasurable.mul (continuous_const.mul (contDiff_radBump.continuous.comp
            ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const _))).aestronglyMeasurable
      · have hnn1 : 0 ≤ (radMass n * (ε k) ^ n)⁻¹ := inv_nonneg.mpr (by positivity [radMass_pos n])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (mul_nonneg hnn1 (radBump_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn1 (radBump_le_one _)) (le_max_right _ _)
    have hgr_int : Integrable (fun y => max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))) μ := by
      refine (hU_int_Ω.const_mul (radMass n * r ^ n)⁻¹).mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact hU_int_Ω.aestronglyMeasurable.mul (continuous_const.mul (contDiff_radBump.continuous.comp
            ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const _))).aestronglyMeasurable
      · have hnn1 : 0 ≤ (radMass n * r ^ n)⁻¹ := inv_nonneg.mpr (by positivity [radMass_pos n])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (mul_nonneg hnn1 (radBump_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hnn1 (radBump_le_one _)) (le_max_right _ _)
    have hlhs_eq : ∫ y in Ω, max (u y) 0 * (-laplacian φ y) =
        (∫ y in Ω, max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) -
        (∫ y in Ω, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))) := by
      have hfn : (fun y => max (u y) 0 * (-laplacian φ y)) =
          fun y => max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) -
            max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
        ext y; rw [hφ_lap y]; ring
      rw [hfn, integral_sub hge_int hgr_int]
    -- Bound the g_r term
    have hgr_le : ∫ y in Ω, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) ≤
        (radMass n * r ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 := by
      have hsupp : ∫ y in Ω, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) =
          ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r)) := by
        rw [← integral_indicator hopen.measurableSet, ← integral_indicator (hopen.inter Metric.isOpen_ball).measurableSet]
        congr 1; ext y
        by_cases hyΩ : y ∈ Ω
        · by_cases hyb : y ∈ Metric.ball x₀ r
          · simp [hyΩ, hyb]
          · have hge : r ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hyb (Metric.mem_ball.mpr h))
            simp [hyΩ, hyb, radBump_of_one_le ((one_le_div hr).mpr hge)]
        · simp [hyΩ]
      rw [hsupp, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_nonneg _)))
        ((IntegrableOn.mono_set hU_int_Ω inter_subset_left).const_mul _)
        (Eventually.of_forall fun y => ?_)
      have hnn1 : 0 ≤ (radMass n * r ^ n)⁻¹ := inv_nonneg.mpr (by positivity [radMass_pos n])
      calc max (u y) 0 * ((radMass n * r ^ n)⁻¹ * radBump (‖y - x₀‖ / r))
          = (radMass n * r ^ n)⁻¹ * (radBump (‖y - x₀‖ / r) * max (u y) 0) := by ring
        _ ≤ (radMass n * r ^ n)⁻¹ * max (u y) 0 :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (le_max_right _ _) (radBump_le_one _)) hnn1
    -- Bound the forcing term ℓ * ∫_Ω h * φ
    have hforce_le : ℓ * ∫ y in Ω, h y * φ y ≤
        (radShellMass n / radMass n) * ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ := by
      have hsupp : ∫ y in Ω, h y * φ y = ∫ y in Ω ∩ Metric.ball x₀ r, h y * φ y := by
        rw [← integral_indicator hopen.measurableSet, ← integral_indicator (hopen.inter Metric.isOpen_ball).measurableSet]
        congr 1; ext y
        by_cases hyΩ : y ∈ Ω
        · by_cases hyb : y ∈ Metric.ball x₀ r
          · simp [hyΩ, hyb]
          · have hge : r ≤ ‖y - x₀‖ := by rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hyb (Metric.mem_ball.mpr h))
            rw [Set.indicator_of_mem hyΩ, Set.indicator_of_notMem (fun h => hyb h.2), show φ y = 0 from hφ_zero y hge, mul_zero]
        · simp [hyΩ]
      rw [hsupp, ← integral_const_mul, ← integral_const_mul]
      -- Integrability of (ℓ * h) * radPotentialBound on Ω ∩ ball x₀ r
      have hpot_int : IntegrableOn (fun y => radPotentialBound n r ‖y - x₀‖) (Metric.ball x₀ r) volume := by
        by_cases hn2 : n = 2
        · subst hn2
          simpa [radPotentialBound] using (integral_log_ball_le x₀ hr le_rfl).1
        · have hn3 : 3 ≤ n := by omega
          have h1 := (integral_rpow_ball_le hn3 x₀ hr).1
          simp only [radPotentialBound, hn2, ↓reduceIte]
          exact h1.div_const ((n : ℝ) - 2)
      have hdom_int : IntegrableOn (fun y => (radShellMass n / radMass n) * ((ℓ * h y) * radPotentialBound n r ‖y - x₀‖))
          (Ω ∩ Metric.ball x₀ r) volume := by
        have hsub_int : IntegrableOn (fun y => radPotentialBound n r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume :=
          hpot_int.mono_set inter_subset_right
        have hhh : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound n r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume := by
          refine (hsub_int.const_mul Λ).mono' ?_ ?_
          · exact ((hh.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
              hsub_int.aestronglyMeasurable
          · have hae_h : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ r), 0 ≤ h y ∧ ℓ * h y ≤ Λ :=
              (ae_restrict_of_ae_restrict_of_subset (s := Ω ∩ Metric.ball x₀ r) inter_subset_left (hsign.and hΛ)).mono
                fun y ⟨⟨h0, _⟩, hL⟩ => ⟨h0, hL⟩
            have hnot_x0 : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ r), y ≠ x₀ :=
              ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
            filter_upwards [hae_h, ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet, hnot_x0] with y ⟨hh0, hL⟩ ⟨_, hyb⟩ hne
            have hpb_nn : 0 ≤ radPotentialBound n r ‖y - x₀‖ := by
              have hypos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
              have hylt : ‖y - x₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyb
              by_cases hn2 : n = 2
              · simp [radPotentialBound, hn2]; exact Real.log_nonneg ((one_le_div hypos).mpr hylt.le)
              · simp only [radPotentialBound, hn2, ↓reduceIte]
                have hn2' : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
                exact div_nonneg (zpow_nonneg hypos.le _) (by linarith)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) hpb_nn)]
            exact mul_le_mul_of_nonneg_right hL hpb_nn
        exact hhh.const_mul _
      have hlhs_int : IntegrableOn (fun y => ℓ * (h y * φ y)) (Ω ∩ Metric.ball x₀ r) volume := by
        have hφ_mem : MemLp φ 2 μ := by
          obtain ⟨Bφ, hBφ⟩ := hcl_compact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
          exact MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable Bφ
            (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBφ z (subset_closure hz))
        exact (IntegrableOn.mono_set ((hh.mono_exponent (p := 2) le_top).integrable_mul hφ_mem) inter_subset_left).const_mul ℓ
      refine integral_mono_ae hlhs_int hdom_int ?_
      have hnot_x0 : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ r), y ≠ x₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hsign,
        ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet, hnot_x0] with y ⟨hh0, _⟩ ⟨_, hyb⟩ hne
      have hypos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hylt : ‖y - x₀‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyb
      have h1 := hφ_bd y hypos hylt
      calc ℓ * (h y * φ y) = (ℓ * h y) * φ y := by ring
        _ ≤ (ℓ * h y) * ((radShellMass n / radMass n) * radPotentialBound n r ‖y - x₀‖) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hℓ.le hh0)
        _ = (radShellMass n / radMass n) * ((ℓ * h y) * radPotentialBound n r ‖y - x₀‖) := by ring
    -- Relate indicator integral to Ω integral
    have hind_eq : ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y =
        ∫ y in Ω, max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) := by
      have : (fun y : Space n => ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y) =
          Ω.indicator (fun y => max (u y) 0 * ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k))) := by
        ext y; by_cases hy : y ∈ Ω <;> simp [U_ext, hy, mul_comm]
      rw [this, integral_indicator hopen.measurableSet]
    rw [hind_eq]
    linarith
  -- Pass to limit k → ∞ on LHS using Besicovitch Lebesgue point hx₀
  have hlim_lhs : Tendsto (fun k : ℕ =>
      ∫ y : Space n, ((radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k)) * U_ext y)
      atTop (𝓝 (U_ext x₀)) := by
    have hV₁_pos : 0 < (volume (Metric.ball (0 : Space n) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' MeasureTheory.measure_ball_lt_top.ne
    let C_bes : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal / radMass n
    have havg := (hx₀.comp (Besicovitch.tendsto_filterAt volume x₀)).comp hε_lim
    simpa only [smul_eq_mul] using tendsto_integral_smul_of_tendsto_average_norm_sub C_bes havg
      (Eventually.of_forall fun k => hU_int.integrableOn)
      (tendsto_const_nhds.congr fun k => (integral_radBump_scaled x₀ (hε_pos k)).symm)
      (Eventually.of_forall fun k => by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt
        push Not at hgt
        have h1 : 1 ≤ ‖y - x₀‖ / ε k := (one_le_div (hε_pos k)).mpr hgt.le
        exact hy (by simp [radBump_of_one_le h1]))
      (Eventually.of_forall fun k y => by
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_nonneg _))]
        have hvol_eq : volume.real (Metric.closedBall x₀ (ε k)) = (ε k) ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := by
          rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_scale hn x₀ (hε_pos k).le,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        rw [hvol_eq]
        dsimp [C_bes]
        have hbd1 : (radMass n * (ε k) ^ n)⁻¹ * radBump (‖y - x₀‖ / ε k) ≤ (radMass n * (ε k) ^ n)⁻¹ :=
          mul_le_of_le_one_right (inv_nonneg.mpr (by positivity [radMass_pos n])) (radBump_le_one _)
        refine hbd1.trans_eq ?_
        have hne1 : radMass n ≠ 0 := (radMass_pos n).ne'
        have hne2 : (ε k) ^ n ≠ 0 := (pow_pos (hε_pos k) n).ne'
        have hne3 : (volume (Metric.ball (0 : Space n) 1)).toReal ≠ 0 := hV₁_pos.ne'
        field_simp [hne1, hne2, hne3])
  have hUx₀ : U_ext x₀ = max (u x₀) 0 := Set.indicator_of_mem hx₀Ω _
  rw [← hUx₀]
  exact le_of_tendsto hlim_lhs (Eventually.of_forall hstep)

def potConst (n : ℕ) : ℝ :=
  let V₁ : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  if n = 2 then (4 * Real.log 2 + 4 / 3 * (3 / 2) + 3 / 2) * max 1 V₁
  else ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ + 1) / ((n : ℝ) - 2)

lemma potConst_pos (hn : 2 ≤ n) : 0 < potConst n := by
  unfold potConst
  split_ifs with hn2
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    have : 0 ≤ (volume (Metric.ball (0 : Space n) 1)).toReal := ENNReal.toReal_nonneg
    positivity

lemma pot_same_r_le (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    {ℓ Λ r : ℝ} (hℓ : 0 < ℓ) (hΛ_pos : 0 < Λ) (hr_pos : 0 < r)
    {h : Space n → ℝ} (hhb : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z)
    (hΛ_ae : ∀ᵐ z ∂volume.restrict Ω, ℓ * h z ≤ Λ) (x₀ : Space n) :
    ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ ≤ potConst n * (Λ * r ^ 2) := by
  let V₁ : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  by_cases hn2 : n = 2
  · subst hn2
    obtain ⟨hlog_int, hlog_le⟩ := integral_log_ball_le x₀ hr_pos le_rfl
    have h1 : ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖ ≤
        ∫ y in Metric.ball x₀ r, Λ * Real.log (r / ‖y - x₀‖) := by
      have hnot_x0 : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r), y ≠ x₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
      have hnn_b : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r), 0 ≤ Λ * Real.log (r / ‖y - x₀‖) := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hnot_x0] with y hy hne
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact mul_nonneg hΛ_pos.le (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr hy.le))
      calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖
          ≤ ∫ y in Ω ∩ Metric.ball x₀ r, Λ * Real.log (r / ‖y - x₀‖) := by
            have hl_int : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume := by
              refine ((hlog_int.mono_set inter_subset_right).const_mul Λ).mono' ?_ ?_
              · exact ((hhb.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
                  (by simpa [radPotentialBound] using (hlog_int.mono_set inter_subset_right).aestronglyMeasurable)
              · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae),
                  ae_restrict_of_ae_restrict_of_subset inter_subset_right hnn_b] with y ⟨hh0, hL⟩ hnn
                have hln : 0 ≤ Real.log (r / ‖y - x₀‖) := nonneg_of_mul_nonneg_right hnn hΛ_pos
                simp only [radPotentialBound, ↓reduceIte, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) hln)]
                exact mul_le_mul_of_nonneg_right hL hln
            refine integral_mono_ae hl_int ((hlog_int.mono_set inter_subset_right).const_mul Λ) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hΛ_ae,
              ae_restrict_of_ae_restrict_of_subset inter_subset_right hnn_b] with y hL hnn
            have hln : 0 ≤ Real.log (r / ‖y - x₀‖) := nonneg_of_mul_nonneg_right hnn hΛ_pos
            simpa [radPotentialBound] using mul_le_mul_of_nonneg_right hL hln
        _ ≤ ∫ y in Metric.ball x₀ r, Λ * Real.log (r / ‖y - x₀‖) :=
            setIntegral_mono_set (hlog_int.const_mul Λ) hnn_b (Eventually.of_forall inter_subset_right)
    rw [integral_const_mul] at h1
    have hlog1 : Real.log (r / r) = 0 := by rw [div_self hr_pos.ne', Real.log_one]
    rw [hlog1, mul_zero, zero_add] at hlog_le
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hlog_le hΛ_pos.le)
    have hC_ge : 4 * Real.log 2 * V₁ ≤ potConst 2 := by
      dsimp [potConst, V₁]
      have hV : (volume (Metric.ball (0 : Space 2) 1)).toReal ≤ max 1 (volume (Metric.ball (0 : Space 2) 1)).toReal := le_max_right _ _
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith [show (0 : ℝ) ≤ max 1 (volume (Metric.ball (0 : Space 2) 1)).toReal by positivity]
    calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound 2 r ‖y - x₀‖
        ≤ Λ * (4 * Real.log 2 * V₁ * r ^ 2) := h2
      _ = (4 * Real.log 2 * V₁) * (Λ * r ^ 2) := by ring
      _ ≤ potConst 2 * (Λ * r ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · have hn3 : 3 ≤ n := by omega
    have hn2r : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    obtain ⟨hrp_int, hrp_le⟩ := integral_rpow_ball_le hn3 x₀ hr_pos
    have h1 : ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ ≤
        ∫ y in Metric.ball x₀ r, (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) := by
      have hnn_b : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r),
          0 ≤ (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) :=
        Eventually.of_forall fun y => mul_nonneg (div_pos hΛ_pos hn2r).le (zpow_nonneg (norm_nonneg _) _)
      calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖
          ≤ ∫ y in Ω ∩ Metric.ball x₀ r, (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) := by
            have hl_int : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound n r ‖y - x₀‖) (Ω ∩ Metric.ball x₀ r) volume := by
              refine ((hrp_int.mono_set inter_subset_right).const_mul (Λ / ((n : ℝ) - 2))).mono' ?_ ?_
              · exact ((hhb.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
                  (by simpa [radPotentialBound, hn2] using ((hrp_int.mono_set inter_subset_right).div_const ((n : ℝ) - 2)).aestronglyMeasurable)
              · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae)] with y ⟨hh0, hL⟩
                have hzn : 0 ≤ ‖y - x₀‖ ^ (2 - (n : ℤ)) := zpow_nonneg (norm_nonneg _) _
                simp only [radPotentialBound, hn2, ↓reduceIte, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) (div_nonneg hzn hn2r.le))]
                have hrew : (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) = Λ * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)) := by ring
                rw [hrew]; exact mul_le_mul_of_nonneg_right hL (div_nonneg hzn hn2r.le)
            refine integral_mono_ae hl_int ((hrp_int.mono_set inter_subset_right).const_mul _) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hΛ_ae] with y hL
            simp only [radPotentialBound, hn2, ↓reduceIte]
            have hrew : (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) = Λ * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)) := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right hL (div_nonneg (zpow_nonneg (norm_nonneg _) _) hn2r.le)
        _ ≤ ∫ y in Metric.ball x₀ r, (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) :=
            setIntegral_mono_set (hrp_int.const_mul _) hnn_b (Eventually.of_forall inter_subset_right)
    rw [integral_const_mul] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hrp_le (div_pos hΛ_pos hn2r).le)
    have hC_ge : (2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2) ≤ potConst n := by
      unfold potConst
      rw [if_neg hn2]
      exact div_le_div_of_nonneg_right (by linarith) hn2r.le
    calc ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖
        ≤ (Λ / ((n : ℝ) - 2)) * ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ * r ^ 2) := h2
      _ = ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2)) * (Λ * r ^ 2) := by ring
      _ ≤ potConst n * (Λ * r ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)

lemma pot_split_s_le (hn : 2 ≤ n) {Ω : Set (Space n)} (hopen : IsOpen Ω)
    {ℓ Λ R r s : ℝ} (hℓ : 0 < ℓ) (hΛ_pos : 0 < Λ) (hR_pos : 0 < R)
    (hr_pos : 0 < r) (hr_lt_s : r < s)
    (hr_pow : r ^ (n + 1) = R / Λ) (hr_scale : Λ * r ^ 2 = R / r ^ (n - 1))
    {h : Space n → ℝ} (hhb : MemLp h ⊤ (volume.restrict Ω))
    (hsign : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ h z)
    (hΛ_ae : ∀ᵐ z ∂volume.restrict Ω, ℓ * h z ≤ Λ)
    (hdhi : Integrable (fun z => Metric.infDist z (frontier Ω) * h z) (volume.restrict Ω))
    (hR_eq : R = ℓ * ∫ z in Ω, Metric.infDist z (frontier Ω) * h z)
    {x₀ : Space n} (hd_on_s : ∀ y ∈ Metric.ball x₀ s, s ≤ Metric.infDist y (frontier Ω)) :
    ∫ y in Ω ∩ Metric.ball x₀ s, (ℓ * h y) * radPotentialBound n s ‖y - x₀‖ ≤
      potConst n * (R / r ^ (n - 1)) := by
  let d := fun z : Space n => Metric.infDist z (frontier Ω)
  let V₁ : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  have hs_pos : 0 < s := hr_pos.trans hr_lt_s
  by_cases hn2 : n = 2
  · subst hn2
    let t : ℝ := Real.sqrt (R / (Λ * s))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = R / (Λ * s) := Real.sq_sqrt (by positivity)
    have ht_lt_r : t < r := by
      have h1 : t ^ 2 < r ^ 2 := by
        rw [ht_sq]
        have hr3 : r ^ 3 = R / Λ := hr_pow
        have : R / (Λ * s) = r ^ 3 / s := by rw [hr3, div_div, mul_comm Λ s, ← div_div]
        rw [this, div_lt_iff₀ hs_pos]
        nlinarith [sq_pos_of_pos hr_pos]
      nlinarith
    have ht_lt_s : t < s := ht_lt_r.trans hr_lt_s
    obtain ⟨hlog_s_int, _⟩ := integral_log_ball_le x₀ hs_pos le_rfl
    obtain ⟨hlog_t_int, hlog_t_le⟩ := integral_log_ball_le x₀ ht_pos ht_lt_s.le
    have hA_int : IntegrableOn (fun y => (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y)
        (Ω ∩ Metric.ball x₀ s) volume :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hlog_t_int.const_mul Λ)).integrableOn
    have hB_int : IntegrableOn (fun y => (Real.log (s / t) / s) * (ℓ * (d y * h y))) (Ω ∩ Metric.ball x₀ s) volume :=
      IntegrableOn.mono_set ((hdhi.const_mul ℓ).const_mul (Real.log (s / t) / s)) inter_subset_left
    have hl_int : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound 2 s ‖y - x₀‖) (Ω ∩ Metric.ball x₀ s) volume := by
      refine ((hlog_s_int.mono_set inter_subset_right).const_mul Λ).mono' ?_ ?_
      · exact ((hhb.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
          (by simpa [radPotentialBound] using (hlog_s_int.mono_set inter_subset_right).aestronglyMeasurable)
      · have hnot_x0 : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ s), y ≠ x₀ :=
          ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
        filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae),
          ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet, hnot_x0] with y ⟨hh0, hL⟩ ⟨_, hyb⟩ hne
        have hypos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hylt : ‖y - x₀‖ < s := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyb
        have hln : 0 ≤ Real.log (s / ‖y - x₀‖) := Real.log_nonneg ((one_le_div hypos).mpr hylt.le)
        simp only [radPotentialBound, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) hln)]
        exact mul_le_mul_of_nonneg_right hL hln
    have hlog_st_nn : 0 ≤ Real.log (s / t) := Real.log_nonneg ((one_le_div ht_pos).mpr ht_lt_s.le)
    have hdom_int : IntegrableOn (fun y => (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y +
        (Real.log (s / t) / s) * (ℓ * (d y * h y))) (Ω ∩ Metric.ball x₀ s) volume :=
      hA_int.add hB_int
    have hmono := integral_mono_ae hl_int hdom_int (by
      have hnot_x0 : ∀ᵐ y ∂volume.restrict (Ω ∩ Metric.ball x₀ s), y ≠ x₀ :=
        ae_restrict_of_ae (by rw [ae_iff]; simp [measure_singleton])
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae),
        ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet, hnot_x0] with y ⟨hh0, hL⟩ ⟨_, hyb⟩ hne
      have hypos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hylt : ‖y - x₀‖ < s := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyb
      have hln : 0 ≤ Real.log (s / ‖y - x₀‖) := Real.log_nonneg ((one_le_div hypos).mpr hylt.le)
      simp only [radPotentialBound, ↓reduceIte]
      by_cases hyt : y ∈ Metric.ball x₀ t
      · rw [Set.indicator_of_mem hyt]
        have hnn2 : 0 ≤ (Real.log (s / t) / s) * (ℓ * (d y * h y)) :=
          mul_nonneg (div_nonneg hlog_st_nn hs_pos.le) (mul_nonneg hℓ.le (mul_nonneg Metric.infDist_nonneg hh0))
        linarith [mul_le_mul_of_nonneg_right hL hln]
      · rw [Set.indicator_of_notMem hyt, zero_add]
        have ht_le_y : t ≤ ‖y - x₀‖ := by
          rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hyt (Metric.mem_ball.mpr h))
        have hlog_le : Real.log (s / ‖y - x₀‖) ≤ Real.log (s / t) :=
          Real.log_le_log (div_pos hs_pos hypos) (div_le_div_of_nonneg_left hs_pos.le ht_pos ht_le_y)
        have hdy_ge : 1 ≤ d y / s := (one_le_div hs_pos).mpr (hd_on_s y hyb)
        calc (ℓ * h y) * Real.log (s / ‖y - x₀‖)
            ≤ (ℓ * h y) * Real.log (s / t) := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hℓ.le hh0)
          _ ≤ (ℓ * h y) * Real.log (s / t) * (d y / s) := le_mul_of_one_le_right (by positivity) hdy_ge
          _ = (Real.log (s / t) / s) * (ℓ * (d y * h y)) := by ring)
    rw [integral_add hA_int hB_int] at hmono
    have hA_le : ∫ y in Ω ∩ Metric.ball x₀ s, (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y ≤
        (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁ * (R / s) := by
      have hsub1 : ∫ y in Ω ∩ Metric.ball x₀ s, (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y ≤
          ∫ y : Space 2, (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y := by
        refine setIntegral_le_integral
          ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hlog_t_int.const_mul Λ)) ?_
        have hnot_x0 : ∀ᵐ y : Space 2, y ≠ x₀ := by rw [ae_iff]; simp [measure_singleton]
        filter_upwards [hnot_x0] with y hne
        by_cases hyt : y ∈ Metric.ball x₀ t
        · rw [Set.indicator_of_mem hyt]
          have hylt : ‖y - x₀‖ < t := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hyt
          exact mul_nonneg hΛ_pos.le (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr (hylt.le.trans ht_lt_s.le)))
        · rw [Set.indicator_of_notMem hyt]; exact le_rfl
      have hsub2 : ∫ y : Space 2, (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y =
          Λ * ∫ y in Metric.ball x₀ t, Real.log (s / ‖y - x₀‖) := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
      have hmul := (hsub1.trans_eq hsub2).trans (mul_le_mul_of_nonneg_left hlog_t_le hΛ_pos.le)
      have hΛt : Λ * t ^ 2 = R / s := by rw [ht_sq]; field_simp [hΛ_pos.ne', hs_pos.ne']
      calc ∫ y in Ω ∩ Metric.ball x₀ s, (Metric.ball x₀ t).indicator (fun y => Λ * Real.log (s / ‖y - x₀‖)) y
          ≤ Λ * ((4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁ * t ^ 2) := hmul
        _ = (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁ * (Λ * t ^ 2) := by ring
        _ = (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁ * (R / s) := by rw [hΛt]
    have hB_le : ∫ y in Ω ∩ Metric.ball x₀ s, (Real.log (s / t) / s) * (ℓ * (d y * h y)) ≤
        Real.log (s / t) * (R / s) := by
      have h1 : ∫ y in Ω ∩ Metric.ball x₀ s, (Real.log (s / t) / s) * (ℓ * (d y * h y)) ≤
          ∫ y in Ω, (Real.log (s / t) / s) * (ℓ * (d y * h y)) :=
        setIntegral_mono_set ((hdhi.const_mul ℓ).const_mul (Real.log (s / t) / s))
          (hsign.mono fun y hy => mul_nonneg (div_nonneg hlog_st_nn hs_pos.le) (mul_nonneg hℓ.le (mul_nonneg Metric.infDist_nonneg hy)))
          (Eventually.of_forall inter_subset_left)
      refine h1.trans_eq ?_
      rw [integral_const_mul, integral_const_mul, hR_eq]
      ring
    have hlog_sr : Real.log (s / t) ≤ (3 / 2 : ℝ) * (s / r) := by
      have hsq_eq : (s / t) ^ 2 = (s / r) ^ 3 := by
        have hr3 : r ^ 3 = R / Λ := hr_pow
        have hR : R = Λ * r ^ 3 := by rw [hr3]; field_simp [hΛ_pos.ne']
        rw [div_pow, ht_sq, hR]
        field_simp [hΛ_pos.ne', hs_pos.ne', hr_pos.ne']
      have hlog_eq : 2 * Real.log (s / t) = 3 * Real.log (s / r) := by
        have h1 := congrArg Real.log hsq_eq
        rw [Real.log_pow, Real.log_pow] at h1
        push_cast at h1; exact h1
      have hlog_le_id : Real.log (s / r) ≤ s / r := (Real.log_le_sub_one_of_pos (div_pos hs_pos hr_pos)).trans (by linarith)
      linarith
    have hRs_le_Rr : R / s ≤ R / r := div_le_div_of_nonneg_left hR_pos.le hr_pos hr_lt_s.le
    have hlog_Rs : Real.log (s / t) * (R / s) ≤ (3 / 2 : ℝ) * (R / r) := by
      calc Real.log (s / t) * (R / s) ≤ ((3 / 2 : ℝ) * (s / r)) * (R / s) :=
            mul_le_mul_of_nonneg_right hlog_sr (by positivity)
        _ = (3 / 2 : ℝ) * (R / r) := by field_simp [hs_pos.ne', hr_pos.ne']
    have hV1_le : V₁ ≤ max 1 V₁ := le_max_right _ _
    have h1_le : (1 : ℝ) ≤ max 1 V₁ := le_max_left _ _
    have hsum := hmono.trans (add_le_add hA_le hB_le)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    unfold potConst
    rw [if_pos rfl]
    have hfin_pow : r ^ (2 - 1) = r := by norm_num
    rw [hfin_pow]
    have hM1 : (4 * Real.log 2 * max 1 V₁) * (R / s) ≤ (4 * Real.log 2 * max 1 V₁) * (R / r) :=
      mul_le_mul_of_nonneg_left hRs_le_Rr (by positivity)
    have hM2 : (4 / 3 * max 1 V₁) * (Real.log (s / t) * (R / s)) ≤ (4 / 3 * max 1 V₁) * (3 / 2 * (R / r)) :=
      mul_le_mul_of_nonneg_left hlog_Rs (by positivity)
    have hM3 : (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁ * (R / s) ≤
        (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * max 1 V₁ * (R / s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV1_le (by positivity)) (by positivity)
    have hM4 : max 1 V₁ * (Real.log (s / t) * (R / s)) ≤ max 1 V₁ * (3 / 2 * (R / r)) :=
      mul_le_mul_of_nonneg_left hlog_Rs (by positivity)
    have hM5 : Real.log (s / t) * (R / s) ≤ max 1 V₁ * (Real.log (s / t) * (R / s)) := by
      simpa using mul_le_mul_of_nonneg_right h1_le (show 0 ≤ Real.log (s / t) * (R / s) by positivity)
    calc ∫ y in Ω ∩ Metric.ball x₀ s, (ℓ * h y) * radPotentialBound 2 s ‖y - x₀‖
        ≤ (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * V₁ * (R / s) + Real.log (s / t) * (R / s) := hsum
      _ ≤ (4 / 3 * Real.log (s / t) + 4 * Real.log 2) * max 1 V₁ * (R / s) +
          max 1 V₁ * (Real.log (s / t) * (R / s)) := add_le_add hM3 hM5
      _ = (4 / 3 * max 1 V₁) * (Real.log (s / t) * (R / s)) + (4 * Real.log 2 * max 1 V₁) * (R / s) +
          max 1 V₁ * (Real.log (s / t) * (R / s)) := by ring
      _ ≤ (4 / 3 * max 1 V₁) * (3 / 2 * (R / r)) + (4 * Real.log 2 * max 1 V₁) * (R / r) +
          max 1 V₁ * (3 / 2 * (R / r)) := add_le_add (add_le_add hM2 hM1) hM4
      _ = (4 * Real.log 2 + 4 / 3 * (3 / 2) + 3 / 2) * max 1 V₁ * (R / r) := by ring
  · have hn3 : 3 ≤ n := by omega
    have hn2r : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      linarith
    obtain ⟨hrp_s_int, _⟩ := integral_rpow_ball_le hn3 x₀ hs_pos
    obtain ⟨hrp_r_int, hrp_r_le⟩ := integral_rpow_ball_le hn3 x₀ hr_pos
    have hA_int : IntegrableOn (fun y => (Metric.ball x₀ r).indicator
        (fun y => (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ))) y) (Ω ∩ Metric.ball x₀ s) volume :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hrp_r_int.const_mul _)).integrableOn
    have hB_int : IntegrableOn (fun y => (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y)))
        (Ω ∩ Metric.ball x₀ s) volume :=
      IntegrableOn.mono_set ((hdhi.const_mul ℓ).const_mul _) inter_subset_left
    have hl_int : IntegrableOn (fun y => (ℓ * h y) * radPotentialBound n s ‖y - x₀‖) (Ω ∩ Metric.ball x₀ s) volume := by
      refine ((hrp_s_int.mono_set inter_subset_right).const_mul (Λ / ((n : ℝ) - 2))).mono' ?_ ?_
      · exact ((hhb.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).const_mul ℓ).mul
          (by simpa [radPotentialBound, hn2] using ((hrp_s_int.mono_set inter_subset_right).div_const ((n : ℝ) - 2)).aestronglyMeasurable)
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae)] with y ⟨hh0, hL⟩
        have hzn : 0 ≤ ‖y - x₀‖ ^ (2 - (n : ℤ)) := zpow_nonneg (norm_nonneg _) _
        simp only [radPotentialBound, hn2, ↓reduceIte, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg hℓ.le hh0) (div_nonneg hzn hn2r.le))]
        have hrew : (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) = Λ * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hL (div_nonneg hzn hn2r.le)
    have hdom_int : IntegrableOn (fun y => (Metric.ball x₀ r).indicator
        (fun y => (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ))) y +
        (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y))) (Ω ∩ Metric.ball x₀ s) volume :=
      hA_int.add hB_int
    have hmono := integral_mono_ae hl_int hdom_int (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hsign.and hΛ_ae),
        ae_restrict_mem (hopen.inter Metric.isOpen_ball).measurableSet] with y ⟨hh0, hL⟩ ⟨_, hyb⟩
      simp only [radPotentialBound, hn2, ↓reduceIte]
      by_cases hyr : y ∈ Metric.ball x₀ r
      · rw [Set.indicator_of_mem hyr]
        have hnn2 : 0 ≤ (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y)) :=
          mul_nonneg (div_nonneg zero_le_one (mul_nonneg hn2r.le (pow_nonneg hr_pos.le _)))
            (mul_nonneg hℓ.le (mul_nonneg Metric.infDist_nonneg hh0))
        have hrew : (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ)) = Λ * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2)) := by ring
        linarith [hrew ▸ mul_le_mul_of_nonneg_right hL (div_nonneg (zpow_nonneg (norm_nonneg _) _) hn2r.le)]
      · rw [Set.indicator_of_notMem hyr, zero_add]
        have hr_le_y : r ≤ ‖y - x₀‖ := by
          rw [← dist_eq_norm]; exact le_of_not_gt (fun h => hyr (Metric.mem_ball.mpr h))
        have hpow_le : ‖y - x₀‖ ^ (2 - (n : ℤ)) ≤ r ^ (2 - (n : ℤ)) := by
          have hexp : 2 - (n : ℤ) = -((n - 2 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hr_le_y _)
        have hr_dy : r ^ (2 - (n : ℤ)) ≤ d y / r ^ (n - 1) := by
          have hdy_ge : r ≤ d y := hr_lt_s.le.trans (hd_on_s y hyb)
          have hrew : r ^ (2 - (n : ℤ)) = r / r ^ (n - 1) := by
            rw [div_eq_mul_inv, ← zpow_natCast r (n - 1), ← zpow_neg, ← zpow_one_add₀ hr_pos.ne']
            congr 1; omega
          rw [hrew]; exact div_le_div_of_nonneg_right hdy_ge (pow_nonneg hr_pos.le _)
        calc (ℓ * h y) * (‖y - x₀‖ ^ (2 - (n : ℤ)) / ((n : ℝ) - 2))
            ≤ (ℓ * h y) * ((d y / r ^ (n - 1)) / ((n : ℝ) - 2)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hpow_le.trans hr_dy) hn2r.le) (mul_nonneg hℓ.le hh0)
          _ = (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y)) := by
              rw [one_div, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring)
    rw [integral_add hA_int hB_int] at hmono
    have hA_le : ∫ y in Ω ∩ Metric.ball x₀ s, (Metric.ball x₀ r).indicator
        (fun y => (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ))) y ≤
        ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2)) * (R / r ^ (n - 1)) := by
      have h1 : ∫ y in Ω ∩ Metric.ball x₀ s, (Metric.ball x₀ r).indicator
          (fun y => (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ))) y ≤
          ∫ y : Space n, (Metric.ball x₀ r).indicator
          (fun y => (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ))) y :=
        setIntegral_le_integral
          ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hrp_r_int.const_mul (Λ / ((n : ℝ) - 2))))
        (Eventually.of_forall fun y => by
          by_cases h : y ∈ Metric.ball x₀ r
          · rw [Set.indicator_of_mem h]; exact mul_nonneg (div_pos hΛ_pos hn2r).le (zpow_nonneg (norm_nonneg _) _)
          · rw [Set.indicator_of_notMem h]; exact le_rfl)
      have h1_rhs : ∫ y : Space n, (Metric.ball x₀ r).indicator
          (fun y => (Λ / ((n : ℝ) - 2)) * ‖y - x₀‖ ^ (2 - (n : ℤ))) y =
          (Λ / ((n : ℝ) - 2)) * ∫ y in Metric.ball x₀ r, ‖y - x₀‖ ^ (2 - (n : ℤ)) := by
        rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
      have h2 := (h1.trans_eq h1_rhs).trans (mul_le_mul_of_nonneg_left hrp_r_le (div_pos hΛ_pos hn2r).le)
      rw [← hr_scale]
      calc ∫ y in Ω ∩ Metric.ball x₀ s, _ ≤ (Λ / ((n : ℝ) - 2)) * ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ * r ^ 2) := h2
        _ = ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2)) * (Λ * r ^ 2) := by ring
    have hB_le : ∫ y in Ω ∩ Metric.ball x₀ s, (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y)) ≤
        (1 / ((n : ℝ) - 2)) * (R / r ^ (n - 1)) := by
      have h1 : ∫ y in Ω ∩ Metric.ball x₀ s, (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y)) ≤
          ∫ y in Ω, (1 / (((n : ℝ) - 2) * r ^ (n - 1))) * (ℓ * (d y * h y)) :=
        setIntegral_mono_set ((hdhi.const_mul ℓ).const_mul (1 / (((n : ℝ) - 2) * r ^ (n - 1))))
          (hsign.mono fun y hy => mul_nonneg (div_nonneg zero_le_one (mul_nonneg hn2r.le (pow_nonneg hr_pos.le _)))
            (mul_nonneg hℓ.le (mul_nonneg Metric.infDist_nonneg hy)))
          (Eventually.of_forall inter_subset_left)
      refine h1.trans_eq ?_
      rw [integral_const_mul, integral_const_mul, hR_eq]
      dsimp only [d]
      rw [one_div, mul_inv, one_div, div_eq_mul_inv]
      ring
    have hsum := hmono.trans (add_le_add hA_le hB_le)
    unfold potConst
    rw [if_neg hn2]
    calc ∫ y in Ω ∩ Metric.ball x₀ s, (ℓ * h y) * radPotentialBound n s ‖y - x₀‖
        ≤ ((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ / ((n : ℝ) - 2)) * (R / r ^ (n - 1)) +
          (1 / ((n : ℝ) - 2)) * (R / r ^ (n - 1)) := hsum
      _ = (((2 : ℝ) ^ (n - 2) * (4 / 3) * V₁ + 1) / ((n : ℝ) - 2)) * (R / r ^ (n - 1)) := by ring

/-- Complete proof of the upper interpolation bound in H1. -/
theorem upper_bound_main :
    ∀ n : ℕ, 2 ≤ n → ∀ Ω : Set (Space n), IsC2Domain Ω →
      ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℝ), 0 < ℓ → ∀ (u g h : Space n → ℝ) (Du : Space n → Space n),
      let μ := volume.restrict Ω
      let d := fun z => Metric.infDist z (frontier Ω)
      HasZeroTraceGradient Ω u Du → MemLp u ⊤ μ → MemLp h ⊤ μ → Integrable g μ →
      (∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z ∧ g z ≤ d z ^ (-γ)) →
      Integrable (fun z => d z * h z) μ →
      (∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
        Integrable (fun z => g z * v z) μ ∧ Integrable (fun z => h z * v z) μ ∧
        (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, g z * v z) = ℓ * (∫ z in Ω, h z * v z)) →
      let R := ℓ * (∫ z in Ω, d z * h z)
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, (ℓ * h z) ^ (n - 1) ≤ M) →
        ∀ᵐ z ∂μ, (max (u z) 0) ^ (n + 1) ≤ C * R ^ 2 * M := by
  intro n hn Ω hΩ γ _
  have hopen : IsOpen Ω := hΩ.1
  have hbdd : Bornology.IsBounded Ω := hΩ.2.2.1
  let μ := volume.restrict Ω
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
  let d := fun z : Space n => Metric.infDist z (frontier Ω)
  obtain ⟨hd_pos, hd_int, _, _, D, hD1, hd_le_D⟩ := distance_control hn hΩ
  obtain ⟨w_core, C_core, hC_core_pos, hw_core_cd, hw_core_bd, hw_core_lap⟩ := exists_core_barrier hn hΩ
  obtain ⟨r_max, C_scale, hr_max_pos, hC_scale_pos, hscale⟩ := exists_scale_barrier hn hΩ
  let V₁ : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' MeasureTheory.measure_ball_lt_top.ne
  have hI_pos : 0 < radMass n := radMass_pos n
  have hJ_pos : 0 < radShellMass n := radShellMass_pos hn
  let Id : ℝ := ∫ z in Ω, d z
  have hId_pos : 0 < Id := by
    apply (integral_pos_iff_support_of_nonneg_ae (hd_pos.mono fun _ h => h.le) hd_int).mpr
    have hs : Function.support d =ᵐ[μ] univ := hd_pos.mono fun z hz => propext ⟨fun _ => mem_univ z, fun _ => hz.ne'⟩
    rw [measure_congr hs, Measure.restrict_apply_univ]
    exact hopen.measure_pos volume hΩ.2.1.nonempty
  let r_top : ℝ := max 1 (Id ^ (((n + 1 : ℕ) : ℝ)⁻¹))
  have hr_top_pos : 0 < r_top := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_pot : ℝ := potConst n
  have hC_pot_pos : 0 < C_pot := potConst_pos hn
  let C_u1 : ℝ := (radMass n * (r_max / 2))⁻¹ * C_core * r_top ^ (n - 1) +
    (radMass n)⁻¹ * C_scale + (radMass n * (r_max / 2) ^ n)⁻¹ * C_core * r_top ^ (n - 1)
  have hCu1_ge1 : (radMass n * (r_max / 2))⁻¹ * C_core * r_top ^ (n - 1) ≤ C_u1 := by
    have h1 : 0 ≤ (radMass n)⁻¹ * C_scale := by positivity
    have h2 : 0 ≤ (radMass n * (r_max / 2) ^ n)⁻¹ * C_core * r_top ^ (n - 1) := by positivity
    dsimp [C_u1]; linarith
  have hCu1_ge2 : (radMass n)⁻¹ * C_scale ≤ C_u1 := by
    have h1 : 0 ≤ (radMass n * (r_max / 2))⁻¹ * C_core * r_top ^ (n - 1) := by positivity
    have h2 : 0 ≤ (radMass n * (r_max / 2) ^ n)⁻¹ * C_core * r_top ^ (n - 1) := by positivity
    dsimp [C_u1]; linarith
  have hCu1_ge3 : (radMass n * (r_max / 2) ^ n)⁻¹ * C_core * r_top ^ (n - 1) ≤ C_u1 := by
    have h1 : 0 ≤ (radMass n * (r_max / 2))⁻¹ * C_core * r_top ^ (n - 1) := by positivity
    have h2 : 0 ≤ (radMass n)⁻¹ * C_scale := by positivity
    dsimp [C_u1]; linarith
  let C_u2 : ℝ := (radShellMass n / radMass n) * C_pot
  let C_u : ℝ := C_u1 + C_u2
  have hC_u_pos : 0 < C_u := by dsimp [C_u, C_u1, C_u2]; positivity
  refine ⟨C_u ^ (n + 1), by positivity, ?_⟩
  intro ℓ hℓ u g h Du _ _ hu hub hhb hg hsign hdhi hweak R M hM hM_ae
  have hsign2 : ∀ᵐ z ∂μ, 0 ≤ h z ∧ 0 ≤ g z := hsign.mono fun _ h0 => ⟨h0.1, h0.2.1⟩
  have hR_nn : 0 ≤ R := mul_nonneg hℓ.le (integral_nonneg_of_ae (hsign.mono fun z hz => mul_nonneg Metric.infDist_nonneg hz.1))
  -- Global L¹ bound on u⁺ from core barrier
  have hint_u_core : ∫ z in Ω, max (u z) 0 ≤ C_core * R := by
    have hU_int : Integrable (fun z => max (u z) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
    have h1 : ∫ z in Ω, max (u z) 0 ≤ ∫ z in Ω, max (u z) 0 * (-laplacian w_core z) := by
      have hdom : Integrable (fun z => max (u z) 0 * (-laplacian w_core z)) μ := by
        obtain ⟨MΔ, hMΔ⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
          (continuous_laplacian hw_core_cd).continuousOn
        refine (hU_int.const_mul (max 0 MΔ)).mono'
          (hU_int.aestronglyMeasurable.mul (continuous_laplacian hw_core_cd).neg.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (le_max_right _ _), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((show |laplacian w_core z| ≤ MΔ by simpa only [Real.norm_eq_abs] using hMΔ z (subset_closure hz)).trans (le_max_right _ _))
          (le_max_right _ _)
      refine integral_mono_ae hU_int hdom ?_
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      have := mul_le_mul_of_nonneg_left (hw_core_lap z hz) (le_max_right (u z) 0)
      linarith
    have h2 := kato_inequality hn hopen hbdd hℓ hu hhb hsign2 hweak hw_core_cd (fun z hz => (hw_core_bd z hz).1)
    have h3 : ∫ z in Ω, h z * w_core z ≤ C_core * ∫ z in Ω, d z * h z := by
      rw [← integral_const_mul]
      have hhl : Integrable (fun z => h z * w_core z) μ := by
        obtain ⟨Bw, hBw⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hw_core_cd.continuous.continuousOn
        have : IsFiniteMeasure μ := ⟨by
          rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
        have hw_mem : MemLp w_core 2 μ := MemLp.of_bound hw_core_cd.continuous.aestronglyMeasurable Bw
          (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBw z (subset_closure hz))
        exact (hhb.mono_exponent (p := 2) le_top).integrable_mul hw_mem
      refine integral_mono_ae hhl (hdhi.const_mul C_core) ?_
      filter_upwards [hsign, ae_restrict_mem hopen.measurableSet] with z hz hzΩ
      calc h z * w_core z ≤ h z * (C_core * d z) := mul_le_mul_of_nonneg_left (hw_core_bd z hzΩ).2 hz.1
        _ = C_core * (d z * h z) := by ring
    have h4 : ℓ * ∫ z in Ω, h z * w_core z ≤ C_core * R := by
      dsimp [R]
      calc ℓ * ∫ z in Ω, h z * w_core z ≤ ℓ * (C_core * ∫ z in Ω, d z * h z) := mul_le_mul_of_nonneg_left h3 hℓ.le
        _ = C_core * (ℓ * ∫ z in Ω, d z * h z) := by ring
    linarith
  -- Degenerate case R = 0 or M = 0
  by_cases hR0 : R = 0
  · rw [hR0, mul_zero] at hint_u_core
    have hU_int : Integrable (fun z => max (u z) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
    have hU0 : (fun z => max (u z) 0) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => le_max_right _ _) hU_int).mp
        (le_antisymm hint_u_core (integral_nonneg fun _ => le_max_right _ _))
    filter_upwards [hU0] with z hz
    simp only [Pi.zero_apply] at hz
    rw [hz, zero_pow (Nat.succ_ne_zero n)]
    positivity
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
  by_cases hM0 : M = 0
  · exfalso
    have hh0 : ∀ᵐ z ∂μ, d z * h z = 0 := by
      filter_upwards [hsign, hM_ae] with z hz hm
      rw [hM0] at hm
      have hpow0 : (ℓ * h z) ^ (n - 1) = 0 := le_antisymm hm (pow_nonneg (mul_nonneg hℓ.le hz.1) _)
      have hℓh0 : ℓ * h z = 0 := pow_eq_zero_iff (by omega : n - 1 ≠ 0) |>.mp hpow0
      have : h z = 0 := (mul_eq_zero.mp hℓh0).resolve_left hℓ.ne'
      simp [this]
    have hRzero : R = 0 := by
      dsimp [R]; rw [integral_congr_ae hh0, integral_zero, mul_zero]
    exact hR0 hRzero
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  -- Nondegenerate case 0 < R, 0 < M
  let Λ : ℝ := M ^ (((n - 1 : ℕ) : ℝ)⁻¹)
  have hΛ_pos : 0 < Λ := Real.rpow_pos_of_pos hM_pos _
  have hΛ_pow : Λ ^ (n - 1) = M := by
    dsimp [Λ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ (by exact_mod_cast (by omega : n - 1 ≠ 0)), Real.rpow_one]
  have hΛ_ae : ∀ᵐ z ∂μ, ℓ * h z ≤ Λ := by
    filter_upwards [hsign, hM_ae] with z hz hm
    have h1 : (ℓ * h z) ^ (n - 1) ≤ Λ ^ (n - 1) := by rwa [hΛ_pow]
    exact (pow_le_pow_iff_left₀ (mul_nonneg hℓ.le hz.1) hΛ_pos.le (by omega : n - 1 ≠ 0)).mp h1
  let r : ℝ := (R / Λ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hR_pos hΛ_pos) _
  have hr_pow : r ^ (n + 1) = R / Λ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hR_pos hΛ_pos).le,
      inv_mul_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero n)), Real.rpow_one]
  have hr_scale : Λ * r ^ 2 = R / r ^ (n - 1) := by
    have h1 : Λ * r ^ (n + 1) = R := by rw [hr_pow]; exact mul_div_cancel₀ R hΛ_pos.ne'
    have h2 : r ^ (n + 1) = r ^ 2 * r ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    rw [eq_div_iff (pow_pos hr_pos _).ne']
    linarith [show Λ * r ^ 2 * r ^ (n - 1) = Λ * (r ^ 2 * r ^ (n - 1)) by ring, h2 ▸ h1]
  have hr_target : (R / r ^ (n - 1)) ^ (n + 1) = R ^ 2 * M := by
    rw [div_pow, ← pow_mul, mul_comm (n - 1) (n + 1), pow_mul, hr_pow, div_pow, ← hΛ_pow]
    have hRpow : R ^ (n + 1) = R ^ 2 * R ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    rw [hRpow]
    field_simp [(pow_pos hR_pos _).ne', (pow_pos hΛ_pos _).ne']
  -- Bound r ≤ r_top since R = ∫ d (ℓ h) ≤ Λ * Id
  have hr_le_top : r ≤ r_top := by
    have hR_le : R ≤ Λ * Id := by
      dsimp [R, Id]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae (hdhi.const_mul ℓ) (hd_int.const_mul Λ) ?_
      filter_upwards [hΛ_ae] with z hz
      calc ℓ * (d z * h z) = d z * (ℓ * h z) := by ring
        _ ≤ d z * Λ := mul_le_mul_of_nonneg_left hz Metric.infDist_nonneg
        _ = Λ * d z := by ring
    have hdiv : R / Λ ≤ Id := (div_le_iff₀ hΛ_pos).mpr (by linarith)
    exact (Real.rpow_le_rpow (div_pos hR_pos hΛ_pos).le hdiv (by positivity)).trans (le_max_right _ _)
  -- Scale barrier L¹ bound for any ρ < r_max
  have hscale_int : ∀ ρ : ℝ, 0 < ρ → ρ < r_max →
      ∫ z in Ω ∩ {z | d z ≤ 3 * ρ}, max (u z) 0 ≤ C_scale * ρ * R := by
    intro ρ hρ_pos hρ_lt
    obtain ⟨v, hv_cd, hv_bd, hv_lap_nn, hv_lap_ge⟩ := hscale ρ hρ_pos hρ_lt
    have hU_int : Integrable (fun z => max (u z) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
    have hdom : Integrable (fun z => max (u z) 0 * (-laplacian v z)) μ := by
      obtain ⟨MΔ, hMΔ⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
        (continuous_laplacian hv_cd).continuousOn
      refine (hU_int.const_mul (max 0 MΔ)).mono'
        (hU_int.aestronglyMeasurable.mul (continuous_laplacian hv_cd).neg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (le_max_right _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((show |laplacian v z| ≤ MΔ by simpa only [Real.norm_eq_abs] using hMΔ z (subset_closure hz)).trans (le_max_right _ _))
        (le_max_right _ _)
    have hset_meas : MeasurableSet (Ω ∩ {z : Space n | d z ≤ 3 * ρ}) :=
      hopen.measurableSet.inter (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
    have h1 : ∫ z in Ω ∩ {z | d z ≤ 3 * ρ}, max (u z) 0 ≤ ∫ z in Ω, max (u z) 0 * (-laplacian v z) := by
      calc ∫ z in Ω ∩ {z | d z ≤ 3 * ρ}, max (u z) 0
          ≤ ∫ z in Ω ∩ {z | d z ≤ 3 * ρ}, max (u z) 0 * (-laplacian v z) := by
            refine integral_mono_ae (IntegrableOn.mono_set hU_int inter_subset_left) (IntegrableOn.mono_set hdom inter_subset_left) ?_
            filter_upwards [ae_restrict_mem hset_meas] with z ⟨hzΩ, hdz⟩
            have := mul_le_mul_of_nonneg_left (hv_lap_ge z hzΩ hdz) (le_max_right (u z) 0)
            linarith
        _ ≤ ∫ z in Ω, max (u z) 0 * (-laplacian v z) := by
            refine setIntegral_mono_set hdom ?_ (Eventually.of_forall inter_subset_left)
            filter_upwards [ae_restrict_mem hopen.measurableSet] with z hzΩ
            exact mul_nonneg (le_max_right _ _) (hv_lap_nn z hzΩ)
    have h2 := kato_inequality hn hopen hbdd hℓ hu hhb hsign2 hweak hv_cd (fun z hz => (hv_bd z hz).1)
    have h3 : ∫ z in Ω, h z * v z ≤ C_scale * ρ * ∫ z in Ω, d z * h z := by
      rw [← integral_const_mul]
      have hhl : Integrable (fun z => h z * v z) μ := by
        obtain ⟨Bv, hBv⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hv_cd.continuous.continuousOn
        have : IsFiniteMeasure μ := ⟨by
          rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
        have hv_mem : MemLp v 2 μ := MemLp.of_bound hv_cd.continuous.aestronglyMeasurable Bv
          (by filter_upwards [ae_restrict_mem hopen.measurableSet] with z hz; exact hBv z (subset_closure hz))
        exact (hhb.mono_exponent (p := 2) le_top).integrable_mul hv_mem
      refine integral_mono_ae hhl (hdhi.const_mul (C_scale * ρ)) ?_
      filter_upwards [hsign, ae_restrict_mem hopen.measurableSet] with z hz hzΩ
      calc h z * v z ≤ h z * (C_scale * ρ * d z) := mul_le_mul_of_nonneg_left (hv_bd z hzΩ).2 hz.1
        _ = C_scale * ρ * (d z * h z) := by ring
    have h4 : ℓ * ∫ z in Ω, h z * v z ≤ C_scale * ρ * R := by
      dsimp [R]
      calc ℓ * ∫ z in Ω, h z * v z ≤ ℓ * (C_scale * ρ * ∫ z in Ω, d z * h z) := mul_le_mul_of_nonneg_left h3 hℓ.le
        _ = C_scale * ρ * (ℓ * ∫ z in Ω, d z * h z) := by ring
    linarith
  -- Helper: bound the potential integral at radius r itself (used in Cases 1 and 2)
  have hsign1 : ∀ᵐ z ∂μ, 0 ≤ h z := hsign.mono fun _ h0 => h0.1
  have hpot_same_r : ∀ x₀ : Space n,
      ∫ y in Ω ∩ Metric.ball x₀ r, (ℓ * h y) * radPotentialBound n r ‖y - x₀‖ ≤ C_pot * (Λ * r ^ 2) :=
    pot_same_r_le hn hopen hℓ hΛ_pos hr_pos hhb hsign1 hΛ_ae
  -- Main pointwise bound at a.e. x₀ ∈ Ω
  filter_upwards [radial_mean_value_ineq hn hopen hbdd hℓ hu hhb hsign2 hweak hΛ_pos.le hΛ_ae,
    ae_restrict_mem hopen.measurableSet] with x₀ hmvi hx₀Ω
  suffices hpt : max (u x₀) 0 ≤ C_u * (R / r ^ (n - 1)) by
    calc (max (u x₀) 0) ^ (n + 1)
        ≤ (C_u * (R / r ^ (n - 1))) ^ (n + 1) := pow_le_pow_left₀ (le_max_right _ _) hpt _
      _ = C_u ^ (n + 1) * (R / r ^ (n - 1)) ^ (n + 1) := mul_pow _ _ _
      _ = C_u ^ (n + 1) * (R ^ 2 * M) := by rw [hr_target]
      _ = C_u ^ (n + 1) * R ^ 2 * M := by ring
  by_cases hcase1 : r_max / 2 ≤ r
  · -- Case 1: r ≥ r_max / 2
    have h1 := hmvi r hr_pos
    have havg : (radMass n * r ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 ≤ C_u1 * (R / r ^ (n - 1)) := by
      have hU_int : Integrable (fun y => max (u y) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
      have hsub : ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 ≤ ∫ y in Ω, max (u y) 0 :=
        setIntegral_mono_set hU_int (Eventually.of_forall fun _ => le_max_right _ _)
          (Eventually.of_forall inter_subset_left)
      have hle_core := hsub.trans hint_u_core
      have hinv_le : (radMass n * r ^ n)⁻¹ ≤ (radMass n * (r_max / 2))⁻¹ * (r ^ (n - 1))⁻¹ := by
        have hrew : radMass n * r ^ n = (radMass n * r) * r ^ (n - 1) := by
          have : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        rw [hrew, mul_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hcase1 hI_pos.le))
          (by positivity)
      have hr1 : 1 ≤ r_top ^ (n - 1) := one_le_pow₀ (le_max_left _ _)
      calc (radMass n * r ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0
          ≤ (radMass n * r ^ n)⁻¹ * (C_core * R) := mul_le_mul_of_nonneg_left hle_core (by positivity)
        _ ≤ ((radMass n * (r_max / 2))⁻¹ * (r ^ (n - 1))⁻¹) * (C_core * R) :=
            mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = (radMass n * (r_max / 2))⁻¹ * C_core * 1 * (R / r ^ (n - 1)) := by rw [div_eq_mul_inv]; ring
        _ ≤ (radMass n * (r_max / 2))⁻¹ * C_core * r_top ^ (n - 1) * (R / r ^ (n - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hR_pos.le (pow_nonneg hr_pos.le _))
            exact mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ ≤ C_u1 * (R / r ^ (n - 1)) := mul_le_mul_of_nonneg_right hCu1_ge1 (div_nonneg hR_pos.le (pow_nonneg hr_pos.le _))
    have hpot := mul_le_mul_of_nonneg_left (hpot_same_r x₀) (div_nonneg hJ_pos.le hI_pos.le)
    rw [hr_scale, ← mul_assoc] at hpot
    calc max (u x₀) 0 ≤ _ := h1
      _ ≤ C_u1 * (R / r ^ (n - 1)) + C_u2 * (R / r ^ (n - 1)) := add_le_add havg hpot
      _ = C_u * (R / r ^ (n - 1)) := by dsimp [C_u]; ring
  · push Not at hcase1
    have hr_lt_max : r < r_max := by linarith
    by_cases hcase2 : d x₀ ≤ 2 * r
    · -- Case 2: r < r_max / 2 and d x₀ ≤ 2 r
      have h1 := hmvi r hr_pos
      have hsub_set : Ω ∩ Metric.ball x₀ r ⊆ Ω ∩ {z | d z ≤ 3 * r} := by
        intro y ⟨hyΩ, hyb⟩
        refine ⟨hyΩ, ?_⟩
        have hlip : d y ≤ d x₀ + dist y x₀ := Metric.infDist_le_infDist_add_dist
        have hlt : dist y x₀ < r := Metric.mem_ball.mp hyb
        show d y ≤ 3 * r
        linarith
      have hU_int : Integrable (fun y => max (u y) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
      have hball_le : ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 ≤ C_scale * r * R := by
        have hm := setIntegral_mono_set (IntegrableOn.mono_set hU_int inter_subset_left)
          (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall hsub_set)
        exact hm.trans (hscale_int r hr_pos hr_lt_max)
      have havg : (radMass n * r ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0 ≤ C_u1 * (R / r ^ (n - 1)) := by
        have hrew : (radMass n * r ^ n)⁻¹ * (C_scale * r * R) = (radMass n)⁻¹ * C_scale * (R / r ^ (n - 1)) := by
          have hrn : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hrn]; field_simp [hI_pos.ne', hr_pos.ne', (pow_pos hr_pos _).ne']
        calc (radMass n * r ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ r, max (u y) 0
            ≤ (radMass n * r ^ n)⁻¹ * (C_scale * r * R) := mul_le_mul_of_nonneg_left hball_le (by positivity)
          _ = (radMass n)⁻¹ * C_scale * (R / r ^ (n - 1)) := hrew
          _ ≤ C_u1 * (R / r ^ (n - 1)) := mul_le_mul_of_nonneg_right hCu1_ge2 (div_nonneg hR_pos.le (pow_nonneg hr_pos.le _))
      have hpot := mul_le_mul_of_nonneg_left (hpot_same_r x₀) (div_nonneg hJ_pos.le hI_pos.le)
      rw [hr_scale, ← mul_assoc] at hpot
      calc max (u x₀) 0 ≤ _ := h1
        _ ≤ C_u1 * (R / r ^ (n - 1)) + C_u2 * (R / r ^ (n - 1)) := add_le_add havg hpot
        _ = C_u * (R / r ^ (n - 1)) := by dsimp [C_u]; ring
    · -- Case 3: r < r_max / 2 and 2 r < d x₀
      push Not at hcase2
      let s : ℝ := min (d x₀ / 2) (r_max / 2)
      have hr_lt_s : r < s := lt_min (by linarith) hcase1
      have hs_pos : 0 < s := hr_pos.trans hr_lt_s
      have hs_lt_max : s < r_max := (min_le_right _ _).trans_lt (by linarith)
      have h1 := hmvi s hs_pos
      have hd_on_s : ∀ y ∈ Metric.ball x₀ s, s ≤ Metric.infDist y (frontier Ω) := by
        intro y hy
        have hlip : d x₀ ≤ d y + dist x₀ y := Metric.infDist_le_infDist_add_dist
        have hlt : dist x₀ y < s := by rw [dist_comm]; exact Metric.mem_ball.mp hy
        have hs2 : 2 * s ≤ d x₀ := by have := min_le_left (d x₀ / 2) (r_max / 2); linarith
        linarith
      have havg_s : (radMass n * s ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ s, max (u y) 0 ≤ C_u1 * (R / r ^ (n - 1)) := by
        by_cases hsc : d x₀ / 2 ≤ r_max / 2
        · have hs_eq : s = d x₀ / 2 := min_eq_left hsc
          have hsub_set : Ω ∩ Metric.ball x₀ s ⊆ Ω ∩ {z | d z ≤ 3 * s} := by
            intro y ⟨hyΩ, hyb⟩
            refine ⟨hyΩ, ?_⟩
            have hlip : d y ≤ d x₀ + dist y x₀ := Metric.infDist_le_infDist_add_dist
            have hlt : dist y x₀ < s := Metric.mem_ball.mp hyb
            show d y ≤ 3 * s
            linarith [hs_eq]
          have hU_int : Integrable (fun y => max (u y) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
          have hball_le : ∫ y in Ω ∩ Metric.ball x₀ s, max (u y) 0 ≤ C_scale * s * R :=
            (setIntegral_mono_set (IntegrableOn.mono_set hU_int inter_subset_left)
              (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall hsub_set)).trans
              (hscale_int s hs_pos hs_lt_max)
          have hrew : (radMass n * s ^ n)⁻¹ * (C_scale * s * R) = (radMass n)⁻¹ * C_scale * (R / s ^ (n - 1)) := by
            have hsn : s ^ n = s * s ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
            rw [hsn]; field_simp [hI_pos.ne', hs_pos.ne', (pow_pos hs_pos _).ne']
          have hrs : R / s ^ (n - 1) ≤ R / r ^ (n - 1) :=
            div_le_div_of_nonneg_left hR_pos.le (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hr_lt_s.le _)
          calc (radMass n * s ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ s, max (u y) 0
              ≤ (radMass n * s ^ n)⁻¹ * (C_scale * s * R) := mul_le_mul_of_nonneg_left hball_le (by positivity)
            _ = (radMass n)⁻¹ * C_scale * (R / s ^ (n - 1)) := hrew
            _ ≤ (radMass n)⁻¹ * C_scale * (R / r ^ (n - 1)) := mul_le_mul_of_nonneg_left hrs (by positivity)
            _ ≤ C_u1 * (R / r ^ (n - 1)) := mul_le_mul_of_nonneg_right hCu1_ge2 (div_nonneg hR_pos.le (pow_nonneg hr_pos.le _))
        · have hs_eq : s = r_max / 2 := min_eq_right (le_of_not_ge hsc)
          have hU_int : Integrable (fun y => max (u y) 0) μ := (hu.1.integrable one_le_two).sup (integrable_const 0)
          have hball_le : ∫ y in Ω ∩ Metric.ball x₀ s, max (u y) 0 ≤ C_core * R :=
            (setIntegral_mono_set hU_int (Eventually.of_forall fun _ => le_max_right _ _)
              (Eventually.of_forall inter_subset_left)).trans hint_u_core
          have hr_pow_le : r ^ (n - 1) ≤ r_top ^ (n - 1) := pow_le_pow_left₀ hr_pos.le hr_le_top _
          have hR_le : R ≤ r_top ^ (n - 1) * (R / r ^ (n - 1)) := by
            rw [mul_div_assoc', le_div_iff₀ (pow_pos hr_pos _), mul_comm (r_top ^ (n - 1))]
            exact mul_le_mul_of_nonneg_left hr_pow_le hR_pos.le
          calc (radMass n * s ^ n)⁻¹ * ∫ y in Ω ∩ Metric.ball x₀ s, max (u y) 0
              ≤ (radMass n * s ^ n)⁻¹ * (C_core * R) := mul_le_mul_of_nonneg_left hball_le (by positivity)
            _ = (radMass n * (r_max / 2) ^ n)⁻¹ * (C_core * R) := by rw [hs_eq]
            _ ≤ (radMass n * (r_max / 2) ^ n)⁻¹ * (C_core * (r_top ^ (n - 1) * (R / r ^ (n - 1)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_le hC_core_pos.le) (by positivity)
            _ = (radMass n * (r_max / 2) ^ n)⁻¹ * C_core * r_top ^ (n - 1) * (R / r ^ (n - 1)) := by ring
            _ ≤ C_u1 * (R / r ^ (n - 1)) := mul_le_mul_of_nonneg_right hCu1_ge3 (div_nonneg hR_pos.le (pow_nonneg hr_pos.le _))
      have hpot_s : ∫ y in Ω ∩ Metric.ball x₀ s, (ℓ * h y) * radPotentialBound n s ‖y - x₀‖ ≤
          C_pot * (R / r ^ (n - 1)) :=
        pot_split_s_le hn hopen hℓ hΛ_pos hR_pos hr_pos hr_lt_s hr_pow hr_scale hhb hsign1 hΛ_ae hdhi rfl hd_on_s
      have hpot_mul := mul_le_mul_of_nonneg_left hpot_s (div_nonneg hJ_pos.le hI_pos.le)
      rw [← mul_assoc] at hpot_mul
      calc max (u x₀) 0 ≤ _ := h1
        _ ≤ C_u1 * (R / r ^ (n - 1)) + C_u2 * (R / r ^ (n - 1)) := add_le_add havg_s hpot_mul
        _ = C_u * (R / r ^ (n - 1)) := by dsimp [C_u]; ring

end

end OMA.P_arxiv_1909_04872_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_1909_04872_R1_H1_R1.H1 :=
  OMA.P_arxiv_1909_04872_R1_H1_R1_H1.upper_bound_main
