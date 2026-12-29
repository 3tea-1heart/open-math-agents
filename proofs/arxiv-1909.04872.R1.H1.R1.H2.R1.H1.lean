import OMAReductions.R_arxiv_1909_04872_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H1

open OMA.S_arxiv_1909_04872 OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace Manifold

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

private theorem laplacian_congr {v w : Space n → ℝ} {z : Space n}
    (h : v =ᶠ[𝓝 z] w) : laplacian v z = laplacian w z := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : coordDeriv i v =ᶠ[𝓝 z] coordDeriv i w := by
    filter_upwards [h.eventually_nhds] with y hy
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (Filter.EventuallyEq.fderiv_eq (show v =ᶠ[𝓝 y] w from hy))
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hh.fderiv_eq

private def patchPower (ε p t : ℝ) : ℝ :=
  Real.smoothTransition ((t - ε) / ε) * t ^ p

private theorem patchPower_eq {ε p t : ℝ} (he : 0 < ε) (ht : 2 * ε < t) :
    patchPower ε p =ᶠ[𝓝 t] fun x => x ^ p := by
  filter_upwards [Ioi_mem_nhds ht] with x hx
  have hh : 1 ≤ (x - ε) / ε := (le_div_iff₀ he).2 (by
    have := mem_Ioi.mp hx
    linarith)
  simp [patchPower, Real.smoothTransition.one_of_one_le hh]

private theorem patchPower_cd {ε p : ℝ} (he : 0 < ε) :
    ContDiff ℝ 2 (patchPower ε p) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have hh : patchPower ε p =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [Iio_mem_nhds he] with x hx
      have hh : (x - ε) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by
        have := mem_Iio.mp hx
        linarith) he.le
      simp [patchPower, Real.smoothTransition.zero_of_nonpos hh]
    exact contDiffAt_const.congr_of_eventuallyEq hh
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const ε)).contDiffAt.mul
      (Real.contDiffAt_rpow_const_of_ne ht))

private theorem patchPower_derivs {ε p x : ℝ} (he : 0 < ε) (hx : 2 * ε < x) :
    deriv (patchPower ε p) x = p * x ^ (p - 1) ∧
    deriv (deriv (patchPower ε p)) x = p * (p - 1) * x ^ (p - 2) := by
  have hpos : 0 < x := by linarith
  have hevent : deriv (patchPower ε p) =ᶠ[𝓝 x] fun t => p * t ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hl : 2 * ε < t := ht
    have htpos : 0 < t := by linarith
    rw [(patchPower_eq (p := p) he hl).deriv_eq]
    exact (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).deriv
  refine ⟨hevent.eq_of_nhds, ?_⟩
  rw [hevent.deriv_eq]
  have hp := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hpos.ne')).const_mul p).deriv
  rw [hp, show p - 1 - 1 = p - 2 by ring]
  ring

private theorem laplacian_eq_canonical {v : Space n → ℝ} (hv : ContDiff ℝ 2 v) :
    Laplacian.laplacian v = laplacian v :=
  funext (laplacian_coordinates hv)

private theorem absorption_bound :
    OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1.H1 := by
  intro n hn Ω hΩ γ hγ
  have hopen := hΩ.1
  have hbdd := hΩ.2.2.1
  have hcl := hbdd.isCompact_closure
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono subset_closure) hcl.measure_lt_top⟩
  let d := fun z => Metric.infDist z (frontier Ω)
  have hfr : (frontier Ω).Nonempty := nonempty_frontier_iff.mpr
    ⟨hΩ.2.1.nonempty, fun e => NormedSpace.unbounded_univ ℝ (Space n) (e ▸ hbdd)⟩
  have hd : ∀ z ∈ Ω, 0 < d z := by
    intro z hz
    apply (isClosed_frontier.notMem_iff_infDist_pos hfr).mp
    exact fun hzf => hzf.2 (hopen.interior_eq.symm ▸ hz)
  obtain ⟨ψ, a, b, m, M, δ, ha, hb, hm, hM, hδ, hψ, _, hψd, hψg, hψl⟩ :=
    exists_smooth_defining_fn hn hΩ
  obtain ⟨q, Q, hQ, hq, hqd, hql⟩ := exists_core_barrier hn hΩ
  have hψp : ∀ z ∈ Ω, 0 < ψ z := fun z hz => (mul_pos ha (hd z hz)).trans_le (hψd z hz).1
  obtain ⟨T₀, hT₀⟩ := hcl.exists_bound_of_continuousOn hψ.continuous.continuousOn
  let T := max 1 T₀
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hψT : ∀ z ∈ Ω, ψ z ≤ T := by
    intro z hz
    exact (le_abs_self _).trans ((hT₀ z (subset_closure hz)).trans (le_max_right _ _))
  let p : ℝ := 2 - γ
  have hp : 1 < p := by dsimp [p]; linarith [hγ.2]
  have hp₂ : p - 2 = -γ := by dsimp [p]; ring
  let L := p * T ^ (p - 1) + 1
  let K := (b ^ (-γ))⁻¹ / (p * (p - 1) * m ^ 2)
  have hK : 0 < K := div_pos (inv_pos.mpr (Real.rpow_pos_of_pos hb _)) (by positivity)
  have hK_eq : K * (p * (p - 1) * m ^ 2) = (b ^ (-γ))⁻¹ :=
    div_mul_cancel₀ _ (by positivity)
  let A := K * L * M + δ ^ (-γ)
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let w : Space n → ℝ := fun z => A * q z + K * (L * ψ z - ψ z ^ p)
  have hwp : Continuous w := by
    exact (continuous_const.mul hq.continuous).add (continuous_const.mul
      ((continuous_const.mul hψ.continuous).sub (hψ.continuous.rpow_const (fun _ => Or.inr (by linarith)))))
  have hpow : ∀ z ∈ Ω, ψ z ^ (p - 1) ≤ T ^ (p - 1) :=
    fun z hz => Real.rpow_le_rpow (hψp z hz).le (hψT z hz) (by linarith)
  have hcoeff : ∀ z ∈ Ω, 0 ≤ L - p * ψ z ^ (p - 1) ∧ L - p * ψ z ^ (p - 1) ≤ L := by
    intro z hz
    have h₁ := mul_le_mul_of_nonneg_left (hpow z hz) (by linarith : 0 ≤ p)
    have h₂ := mul_nonneg (by linarith : 0 ≤ p) (Real.rpow_nonneg (hψp z hz).le (p - 1))
    dsimp [L]
    constructor <;> linarith
  refine ⟨A * Q + K * L * b, w, by positivity, hwp, ?_, ?_⟩
  · intro z hz
    have hform : ψ z ^ p = ψ z * ψ z ^ (p - 1) := by
      nth_rw 1 [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add (hψp z hz), Real.rpow_one]
    have ht : ψ z ^ (p - 1) ≤ L := by
      have hle := mul_le_mul_of_nonneg_right hp.le (Real.rpow_nonneg hT.le (p - 1))
      rw [one_mul] at hle
      exact (hpow z hz).trans (hle.trans (by dsimp [L]; linarith))
    have hlow : ψ z ^ p ≤ L * ψ z := by
      rw [hform, mul_comm L]
      exact mul_le_mul_of_nonneg_left ht (hψp z hz).le
    have hhigh : L * ψ z - ψ z ^ p ≤ L * (b * d z) :=
      (sub_le_self _ (Real.rpow_nonneg (hψp z hz).le _)).trans
        (mul_le_mul_of_nonneg_left (hψd z hz).2 hL.le)
    change 0 ≤ A * q z + K * (L * ψ z - ψ z ^ p) ∧ _ ≤ _
    constructor
    · exact add_nonneg (mul_nonneg hA.le (hqd z hz).1) (mul_nonneg hK.le (sub_nonneg.mpr hlow))
    · calc
        _ ≤ A * (Q * d z) + K * (L * (b * d z)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hqd z hz).2 hA.le)
            (mul_le_mul_of_nonneg_left hhigh hK.le)
        _ = (A * Q + K * L * b) * d z := by ring
  · intro g φ hg hgcap hφ hφcs hsub hφn
    rw [laplacian_eq_canonical hφ]
    by_cases hne : (tsupport φ).Nonempty
    swap
    · have hzero : φ = 0 := by
        ext z
        exact image_eq_zero_of_notMem_tsupport (fun hz => hne ⟨z, hz⟩)
      have hlzero : laplacian (0 : Space n → ℝ) = 0 :=
        funext fun z => laplacian_const 0 z
      simp [hzero, hlzero]
    obtain ⟨x, hx, hmin⟩ := hφcs.exists_isMinOn hne hψ.continuous.continuousOn
    let ε := ψ x / 3
    have hε : 0 < ε := by dsimp [ε]; exact div_pos (hψp x (hsub hx)) (by norm_num)
    have hεψ : ∀ z ∈ tsupport φ, 2 * ε < ψ z := by
      intro z hz
      exact (show 2 * ε < ψ x by dsimp [ε]; linarith [hψp x (hsub hx)]).trans_le (hmin hz)
    let P := patchPower ε p
    have hP : ContDiff ℝ 2 P := patchPower_cd hε
    let W : Space n → ℝ := fun z => A * q z + K * (L * ψ z - P (ψ z))
    have hW : ContDiff ℝ 2 W := (contDiff_const.mul hq).add (contDiff_const.mul
      ((contDiff_const.mul hψ).sub (hP.comp hψ)))
    have hW_eq : ∀ z ∈ tsupport φ, W z = w z := by
      intro z hz
      have he := (patchPower_eq (p := p) hε (hεψ z hz)).eq_of_nhds
      simp [W, w, P, he]
    have hWlap : ∀ z ∈ tsupport φ, d z ^ (-γ) ≤ -laplacian W z := by
      intro z hzs
      have hz := hsub hzs
      have hdpos := hd z hz
      have hψpos := hψp z hz
      obtain ⟨hD, hD₂⟩ := patchPower_derivs (p := p) hε (hεψ z hzs)
      have hlap : -laplacian W z =
          A * (-laplacian q z) - K * ((L - p * ψ z ^ (p - 1)) * laplacian ψ z) +
          K * (p * (p - 1) * ψ z ^ (-γ) * ‖grad ψ z‖ ^ 2) := by
        have hP_lap := laplacian_comp_real (z := z) hP hψ
        change laplacian (P ∘ ψ) z = _ at hP_lap
        change -laplacian (fun y => A * q y + K * (L * ψ y - (P ∘ ψ) y)) z = _
        rw [laplacian_add (contDiff_const.mul hq)
          (contDiff_const.mul ((contDiff_const.mul hψ).sub (hP.comp hψ)))]
        rw [laplacian_const_mul hq, laplacian_const_mul ((contDiff_const.mul hψ).sub (hP.comp hψ)),
          laplacian_sub (contDiff_const.mul hψ) (hP.comp hψ), laplacian_const_mul hψ,
          hP_lap]
        change _ = _
        rw [show deriv P (ψ z) = _ from hD, show deriv (deriv P) (ψ z) = _ from hD₂, hp₂]
        ring
      rw [hlap]
      obtain ⟨hc₀, hc₁⟩ := hcoeff z hz
      have hbterm : K * ((L - p * ψ z ^ (p - 1)) * laplacian ψ z) ≤ K * (L * M) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψl z hz)) hc₀).trans
            (mul_le_mul_of_nonneg_right hc₁ hM.le)) hK.le
      have hbase : δ ^ (-γ) ≤
          A * (-laplacian q z) - K * ((L - p * ψ z ^ (p - 1)) * laplacian ψ z) := by
        have ht := mul_le_mul_of_nonneg_left (hql z hz) hA.le
        rw [mul_one] at ht
        dsimp [A] at ht
        linarith
      have hpowpos := Real.rpow_pos_of_pos hψpos (-γ)
      by_cases hsmall : d z ≤ δ
      · have hgm : m ^ 2 ≤ ‖grad ψ z‖ ^ 2 := pow_le_pow_left₀ hm.le (hψg z hz hsmall) 2
        have hcalc : d z ^ (-γ) ≤ K * (p * (p - 1) * ψ z ^ (-γ) * ‖grad ψ z‖ ^ 2) := by
          have hneg : -γ ≤ 0 := by linarith [hγ.1]
          have hmono := Real.rpow_le_rpow_of_nonpos hψpos (hψd z hz).2 hneg
          rw [Real.mul_rpow hb.le hdpos.le] at hmono
          have hbpow := Real.rpow_pos_of_pos hb (-γ)
          have hmono' : d z ^ (-γ) ≤ (b ^ (-γ))⁻¹ * ψ z ^ (-γ) := by
            rw [← div_eq_inv_mul, le_div_iff₀ hbpow, mul_comm]
            exact hmono
          calc
            _ ≤ (K * (p * (p - 1) * m ^ 2)) * ψ z ^ (-γ) := by
              rw [hK_eq]
              exact hmono'
            _ ≤ K * (p * (p - 1) * ψ z ^ (-γ) * ‖grad ψ z‖ ^ 2) := by
              have ht := mul_le_mul_of_nonneg_left hgm
                (show 0 ≤ K * (p * (p - 1) * ψ z ^ (-γ)) by positivity)
              calc
                _ = (K * (p * (p - 1) * ψ z ^ (-γ))) * m ^ 2 := by ring
                _ ≤ _ := ht
                _ = _ := by ring
        linarith [Real.rpow_pos_of_pos hδ (-γ)]
      · have hdlt : δ ≤ d z := le_of_lt (lt_of_not_ge hsmall)
        have hc := Real.rpow_le_rpow_of_nonpos hδ hdlt (show -γ ≤ 0 by linarith [hγ.1])
        have hnneg : 0 ≤ K * (p * (p - 1) * ψ z ^ (-γ) * ‖grad ψ z‖ ^ 2) := by positivity
        linarith
    obtain ⟨χ, hχ0, hχ1, _⟩ :=
      exists_contMDiffMap_zero_one_nhds_of_isClosed
        (I := 𝓘(ℝ, Space n)) (n := 2) hopen.isClosed_compl (isClosed_tsupport φ)
        (by exact disjoint_left.mpr fun z hz hz' => hz (hsub hz'))
    let J : Space n → ℝ := fun z => χ z * W z
    have hJ : ContDiff ℝ 2 J := χ.contMDiff.contDiff.mul hW
    have hJzero : ∀ z ∈ Ωᶜ, J =ᶠ[𝓝 z] 0 := by
      intro z hz
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hz)] with y hy
      simp [J, hy]
    have hJsub : tsupport J ⊆ Ω := by
      intro z hz
      by_contra hzn
      have hh := hJzero z hzn
      rw [tsupport, mem_closure_iff_frequently] at hz
      exact hz (hh.mono fun y hy => fun hy' => hy' hy)
    have hJcs : HasCompactSupport J :=
      hcl.of_isClosed_subset (isClosed_tsupport J) (hJsub.trans subset_closure)
    have hJeq : ∀ z ∈ tsupport φ, J =ᶠ[𝓝 z] W := by
      intro z hz
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with y hy
      simp [J, hy]
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hJ1 : ContDiff ℝ 1 J := hJ.of_le (by norm_num)
    have he₁ := ibp_compactSupport hn hopen hφ1 hφcs hsub hJ
    have he₂ := ibp_compactSupport hn hopen hJ1 hJcs hJsub hφ
    rw [laplacian_eq_canonical hJ] at he₁
    rw [laplacian_eq_canonical hφ] at he₂
    have heinner : (∫ z in Ω, ⟪grad φ z, grad J z⟫_ℝ) =
        ∫ z in Ω, ⟪grad J z, grad φ z⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    have hparts : (∫ z in Ω, φ z * (-laplacian J z)) =
        ∫ z in Ω, J z * (-laplacian φ z) := by
      simp only [mul_neg, integral_neg]
      rw [← he₁, ← he₂, heinner]
    have hφmem : MemLp φ ⊤ μ := by
      obtain ⟨B, hB⟩ := hcl.exists_bound_of_continuousOn hφ.continuous.continuousOn
      exact MemLp.of_bound hφ.continuous.aestronglyMeasurable B
        ((ae_restrict_mem hopen.measurableSet).mono fun z hz => hB z (subset_closure hz))
    have hgi : Integrable (fun z => g z * φ z) μ := by
      convert hg.mul_of_top_right hφmem using 1
      ext z
      exact mul_comm _ _
    have hji : Integrable (fun z => φ z * (-laplacian J z)) μ :=
      ((hφ.continuous.mul (continuous_laplacian hJ).neg).continuousOn.integrableOn_compact hcl).mono_set subset_closure
    have hle : (∫ z in Ω, g z * φ z) ≤ ∫ z in Ω, φ z * (-laplacian J z) :=
      integral_mono_ae hgi hji (by
        filter_upwards [hgcap, ae_restrict_mem hopen.measurableSet] with z hgz hz
        by_cases hzs : z ∈ tsupport φ
        · rw [mul_comm (φ z), laplacian_congr (hJeq z hzs)]
          exact mul_le_mul_of_nonneg_right (hgz.trans (hWlap z hzs)) (hφn z hz)
        · simp [image_eq_zero_of_notMem_tsupport hzs])
    rw [hparts] at hle
    refine hle.trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change J z * (-laplacian φ z) = w z * (-laplacian φ z)
    by_cases hzs : z ∈ tsupport φ
    · rw [(hJeq z hzs).eq_of_nhds, hW_eq z hzs]
    · have hv : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hzs] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hzero : laplacian φ z = 0 := (laplacian_congr hv).trans (laplacian_const 0 z)
      simp [hzero]

end

end OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1909_04872_R1_H1_R1_H2_R1.H1 :=
  OMA.P_arxiv_1909_04872_R1_H1_R1_H2_R1_H1.absorption_bound
