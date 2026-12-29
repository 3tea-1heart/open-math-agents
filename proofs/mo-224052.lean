import OMAStatements.S_mo_224052

open Filter Function Metric Set
open scoped Topology ComplexConjugate
open OMA.S_mo_224052

namespace Polydisc

-- 圆盘上交换 a 与 0 的 Möbius 对合。
private noncomputable def swapZero (a z : ℂ) : ℂ := (a - z) / (1 - z * conj a)

private lemma disc_ineq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖a - z‖ < ‖1 - z * conj a‖ := by
  have ha' : 0 < 1 - Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have hz' : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h : Complex.normSq (z - a) < Complex.normSq (1 - z * conj a) := by
    rw [Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_mul, Complex.normSq_conj, one_mul, Complex.conj_re]
    nlinarith [mul_pos ha' hz']
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_sub_rev z a] at h
  nlinarith [norm_nonneg (1 - z * conj a)]

private lemma denom_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - z * conj a ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (disc_ineq ha hz))

private lemma swap_mem {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖swapZero a z‖ < 1 := by
  rw [swapZero, norm_div, div_lt_one₀ (norm_pos_iff.mpr (denom_ne ha hz))]
  exact disc_ineq ha hz

private lemma swap_twice {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    swapZero a (swapZero a z) = z := by
  rw [swapZero, div_eq_iff (denom_ne ha (swap_mem ha hz))]
  unfold swapZero
  have h := denom_ne ha hz
  field_simp
  ring

variable {n : ℕ}

private noncomputable def reflect (a z : Fin n → ℂ) (i : Fin n) : ℂ := swapZero (a i) (z i)

private lemma reflect_spec {a : Fin n → ℂ} (ha : a ∈ ball (0 : Fin n → ℂ) 1) :
    let D := ball (0 : Fin n → ℂ) 1
    MapsTo (reflect a) D D ∧ InvOn (reflect a) (reflect a) D D ∧
      DifferentiableOn ℂ (reflect a) D := by
  intro D
  have coord : ∀ z ∈ D, ∀ i, ‖z i‖ < 1 := fun _ hz =>
    (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz)
  have inv : LeftInvOn (reflect a) (reflect a) D := by
    intro z hz
    exact funext fun i => swap_twice (coord a ha i) (coord z hz i)
  refine ⟨?_, ⟨inv, inv⟩, ?_⟩
  · intro z hz
    exact mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i =>
      swap_mem (coord a ha i) (coord z hz i))
  · refine differentiableOn_pi.mpr fun i => ?_
    have hi : DifferentiableOn ℂ (fun z : Fin n → ℂ => z i) D :=
      (differentiable_apply i).differentiableOn
    simp only [reflect, swapZero, div_eq_mul_inv]
    exact ((differentiableOn_const (a i)).sub hi).mul
      (((differentiableOn_const 1).sub (hi.mul (differentiableOn_const (conj (a i))))).inv
        (fun z hz => denom_ne (coord a ha i) (coord z hz i)))

private lemma homogeneous (n : ℕ) :
    HolomorphicallyHomogeneous (ball (0 : Fin n → ℂ) 1) := by
  intro x hx y hy
  obtain ⟨mx, ix, dx⟩ := reflect_spec hx
  obtain ⟨my, iy, dy⟩ := reflect_spec hy
  refine ⟨reflect y ∘ reflect x, reflect x ∘ reflect y, my.comp mx, mx.comp my,
    ix.comp iy mx my, dy.comp dx mx, dx.comp dy my, ?_⟩
  ext i : 1
  simp [reflect, swapZero]

-- 将统一的 Schwarz 估计与齐性结合，排除可由穿孔圆盘到达的缺点。
private lemma fill_center {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set E} (ho : IsOpen U) (hb : U ⊆ ball 0 1) (ht : HolomorphicallyHomogeneous U)
    {p : ℂ → E} {r : ℝ} (hr : 0 < r) (hp : DifferentiableOn ℂ p (ball 0 r))
    (hm : MapsTo p (ball 0 r \ {0}) U) : p 0 ∈ U := by
  have near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball 0 r \ {0} :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  obtain ⟨w, hw⟩ := near.exists
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho _ (hm hw)
  -- 先选靠近 0 的 z，再把 p z 移到固定内点 p w。
  have small : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 2 / r * dist z 0 < ε := by
    have hc : Continuous (fun z : ℂ => 2 / r * dist z 0) := by fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨z, hz, hsmall⟩ := (near.and small).exists
  obtain ⟨g, h, mg, mh, ih, dg, dh, hzw⟩ := ht _ (hm hz) _ (hm hw)
  -- 由有界性，全纯映射 g ∘ p 在穿孔处可延拓。
  let F := update (g ∘ p) 0 (limUnder (𝓝[≠] (0 : ℂ)) (g ∘ p))
  have hF : DifferentiableOn ℂ F (ball 0 r) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr)
      (dg.comp (hp.mono sdiff_subset) hm) ⟨1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (mem_ball_zero_iff.mp (hb (mg (hm hu)))).le
  have hFu : ∀ u ∈ ball 0 r \ {0}, F u = g (p u) := fun u hu =>
    update_of_ne (show u ≠ 0 from hu.2) _ _
  have hbound : ∀ u ∈ ball 0 r \ {0}, ‖F u‖ ≤ 1 := by
    intro u hu
    rw [hFu u hu]
    exact (mem_ball_zero_iff.mp (hb (mg (hm hu)))).le
  have hlim : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
    (hF.differentiableAt (ball_mem_nhds _ hr)).continuousAt.continuousWithinAt
  have h0 : ‖F 0‖ ≤ 1 := le_of_tendsto hlim.norm (near.mono hbound)
  have hball : MapsTo F (ball 0 r) (closedBall (F 0) 2) := by
    intro u hu
    by_cases he : u = 0
    · simp [he]
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hbound u ⟨hu, he⟩])
  have hin : F 0 ∈ U := by
    apply hsub
    rw [mem_ball, dist_comm, ← hzw, ← hFu z hz]
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hball hz.1).trans_lt hsmall
  -- 延拓值落在 U 内，故可对它应用逆映射。
  have hlim' : Tendsto p (𝓝[≠] (0 : ℂ)) (𝓝 (p 0)) :=
    (hp.differentiableAt (ball_mem_nhds _ hr)).continuousAt.continuousWithinAt
  have heq : p 0 = h (F 0) := by
    refine tendsto_nhds_unique_of_eventuallyEq hlim'
      ((dh.differentiableAt (ho.mem_nhds hin)).continuousAt.tendsto.comp hlim) ?_
    filter_upwards [near] with u hu
    rw [comp_apply, hFu u hu, ih.1 (hm hu)]
  exact heq.symm ▸ mh hin

end Polydisc

open Polydisc

theorem OMA.solution : type_of% @OMA.S_mo_224052.main := by
  intro n U f D ho hsub hf hex hmem
  constructor
  · intro ht
    obtain ⟨b, hb, hfb⟩ := hex
    refine Subset.antisymm hsub ?_
    intro a ha
    -- 沿 a 到 b 的复直线限制 f。实线段落在凸集 D 内，故可沿线段用恒等定理。
    let p := AffineMap.lineMap (k := ℂ) a b
    let S := p ⁻¹' D
    have hS : IsOpen S := isOpen_ball.preimage p.differentiable.continuous
    have hA : AnalyticOnNhd ℂ (f ∘ p) S :=
      (hf.comp p.differentiableOn (mapsTo_preimage p D)).analyticOnNhd hS
    let J := Complex.ofReal '' Icc (0 : ℝ) 1
    have hJ : IsPreconnected J :=
      isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    have h0 : (0 : ℂ) ∈ J := ⟨0, left_mem_Icc.mpr zero_le_one, Complex.ofReal_zero⟩
    have h1 : (1 : ℂ) ∈ J := ⟨1, right_mem_Icc.mpr zero_le_one, Complex.ofReal_one⟩
    have hJS : J ⊆ S := by
      rintro _ ⟨t, ht', rfl⟩
      exact (convex_ball (0 : Fin n → ℂ) 1).lineMap_mem ha hb ht'
    -- 限制函数在 1 处非零，故 0 的某个穿孔邻域内没有零点。
    have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (f ∘ p) z ≠ 0 := by
      refine (hA 0 (hJS h0)).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
      intro he
      have he1 := (hA.mono hJS).eqOn_zero_of_preconnected_of_eventuallyEq_zero hJ h0 he h1
      exact hfb (by simpa [p] using he1)
    have hu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z ∈ U := by
      filter_upwards [hn, mem_nhdsWithin_of_mem_nhds (hS.mem_nhds (hJS h0))] with z hz hsz
      exact hmem _ hsz hz
    obtain ⟨r, hr, hpu⟩ := Metric.mem_nhdsWithin_iff.mp hu
    have hm : MapsTo p (ball 0 r \ {0}) U := fun _ hz => hpu hz
    simpa [p] using fill_center ho hsub ht hr p.differentiableOn hm
  · intro he
    rw [he]
    exact homogeneous n
