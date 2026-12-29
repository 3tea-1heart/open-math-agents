import OMAStatements.S_mo_431828_c2

open scoped ContDiff Topology
open OMA.S_mo_431828_c2

namespace OMA.P_mo_431828_c2

lemma two_le : (2 : WithTop ℕ∞) ≤ ∞ := by
  have h : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact h

lemma scalar {a d ε : ℝ} (hε : 0 < ε) (h1 : ε * (1 - d * a) ^ 2 ≤ a * (1 - d * a))
    (h2 : d * a ≤ 1) (h3 : 1 - d * a ≠ 0) : (d + 1 / ε)⁻¹ ≤ a := by
  have hb : 0 < 1 - d * a := lt_of_le_of_ne (by linarith) (Ne.symm h3)
  have h4 : ε * (1 - d * a) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h4
  have h5 : 0 < 1 + ε * d := by
    by_contra hc
    push Not at hc
    nlinarith
  have h6 : d + 1 / ε = (1 + ε * d) / ε := by field_simp; ring
  rw [h6, inv_div, div_le_iff₀ h5]
  nlinarith

lemma lin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) {d ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ v, ε * ‖v - d • T v‖ ^ 2 ≤ inner ℝ (T v) (v - d • T v))
    (h2 : ∀ v, d * inner ℝ (T v) v ≤ ‖v‖ ^ 2)
    (h3 : ∀ v, v = d • T v → v = 0) (v : V) :
    (d + 1 / ε)⁻¹ * ‖v‖ ^ 2 ≤ inner ℝ (T v) v := by
  set b := hT.eigenvectorBasis rfl with hb
  have key : ∀ i, (d + 1 / ε)⁻¹ ≤ hT.eigenvalues rfl i := by
    intro i
    set a := hT.eigenvalues rfl i with ha
    have hTb : T (b i) = a • b i := 
      hT.apply_eigenvectorBasis rfl i
    have hn : ‖b i‖ = 1 := b.orthonormal.1 i
    have hne : b i ≠ 0 := by
      intro h; rw [h] at hn; simp at hn
    have e : b i - d • T (b i) = (1 - d * a) • b i := by
      rw [hTb]; module
    have hin : inner ℝ (b i) (b i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hn]; norm_num
    apply scalar hε
    · have := h1 (b i)
      rw [e, hTb, norm_smul, hn, inner_smul_left, inner_smul_right, hin] at this
      simpa using this
    · have := h2 (b i)
      rw [hTb, inner_smul_left, hin, hn] at this
      simpa using this
    · intro h
      apply hne
      apply h3
      rw [← sub_eq_zero, e, h, zero_smul]
  have e1 : ‖v‖ ^ 2 = ∑ i, (inner ℝ (b i) v) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right v]
    simp
  have e2 : inner ℝ (T v) v = ∑ i, hT.eigenvalues rfl i * (inner ℝ (b i) v) ^ 2 := by
    rw [← b.sum_inner_mul_inner (T v) v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTb : T (b i) = hT.eigenvalues rfl i • b i := 
      hT.apply_eigenvectorBasis rfl i
    rw [hT v (b i), hTb, inner_smul_right, real_inner_comm]
    ring
  rw [e1, e2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (key i) (sq_nonneg _)

variable {n : ℕ}

instance inst1 : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n)) := IsBoundedSMul.continuousSMul
instance inst2 : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  IsBoundedSMul.continuousSMul
instance inst3 : T2Space (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance
instance inst4 : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  IsBoundedSMul.continuousSMul

lemma grad_inner (f : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma grad_diff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (gradient f) A x ∧
      ∀ X Y, inner ℝ (A X) Y = fderiv ℝ (fderiv ℝ f) x X Y := by
  let L0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun l => (InnerProductSpace.toDual ℝ _).symm l
      map_add' := by intro a b; simp
      map_smul' := by intro a b; simp }
  let L := L0.toContinuousLinearMap
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨L.comp (fderiv ℝ (fderiv ℝ f) x), ?_, ?_⟩
  · exact L.hasFDerivAt.comp x h1.hasFDerivAt
  · intro X Y
    change inner ℝ ((InnerProductSpace.toDual ℝ _).symm _) Y = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl

/-- every point is over its foot point, with normal the gradient -/
lemma foot {S : Set (EuclideanSpace ℝ (Fin n))}
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : IsHypersurface S N) (hU : IsOpen U) (hd : IsSignedDistance S N U d)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) (hdy : DifferentiableAt ℝ d y) :
    ∃ p ∈ S, y = p + d y • N p ∧ N p = gradient d y ∧ ‖N p‖ = 1 := by
  have hN : ∀ q ∈ S, ‖N q‖ = 1 := by
    intro q hq
    obtain ⟨W, f, -, hqW, -, -, h⟩ := hS q hq
    obtain ⟨h1, h2⟩ := h q hqW hq
    rw [h2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]
  obtain ⟨p, hp, hyp⟩ := (hd y hy).2
  refine ⟨p, hp, hyp, ?_, hN p hp⟩
  by_cases h0 : d y = 0
  · -- `y = p` lies on `S`
    have hyp' : y = p := by rw [hyp, h0]; simp
    subst hyp'
    obtain ⟨W, f, hWo, hyW, hf, hfS, hfN⟩ := hS y hp
    obtain ⟨hg0, hNy⟩ := hfN y hyW hp
    have hst : HasStrictFDerivAt f (fderiv ℝ f y) y :=
      (hf.contDiffAt (hWo.mem_nhds hyW)).hasStrictFDerivAt (by simp)
    set g := ‖gradient f y‖ with hg
    have hgpos : 0 < g := norm_pos_iff.2 hg0
    have hNW : ContinuousWithinAt N S y := by
      have hc : ContinuousAt (fun z => ‖gradient f z‖⁻¹ • gradient f z) y := by
        obtain ⟨A, hA, -⟩ := grad_diff ((hf.contDiffAt (hWo.mem_nhds hyW)).of_le
          two_le : ContDiffAt ℝ 2 f y)
        exact (hA.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hg0)).smul hA.continuousAt
      refine (hc.continuousWithinAt (s := S)).congr_of_eventuallyEq ?_ hNy
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hyW)]
        with z hz hzW using (hfN z hzW hz).2
    -- f = g * d + o
    have hfd : HasFDerivAt f (g • fderiv ℝ d y) y := by
      have hfy : f y = 0 := (hfS y hyW).1 hp
      rw [hasFDerivAt_iff_isLittleO]
      have hdd := (hdy.hasFDerivAt).isLittleO.const_mul_left g
      suffices h : (fun z => f z - g * d z) =o[𝓝 y] fun z => z - y by
        refine (h.add hdd).congr_left ?_
        intro z
        simp [hfy, h0]; ring
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      -- strict derivative and continuity of N
      have e1 := (Asymptotics.isLittleO_iff.1 hst.isLittleO) (show 0 < c / 2 by positivity)
      have e2 : ∀ᶠ q in 𝓝[S] y, ‖N q - N y‖ < c / 2 / g := by
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hNW)
        exact this.eventually (gt_mem_nhds (by positivity))
      rw [Metric.eventually_nhds_iff] at e1
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at e2
      obtain ⟨r1, hr1, e1⟩ := e1
      obtain ⟨r2, hr2, e2⟩ := e2
      obtain ⟨r3, hr3, e3⟩ := Metric.isOpen_iff.1 hWo y hyW
      have hr : 0 < min r1 (min r2 r3) / 2 := by positivity
      filter_upwards [hU.mem_nhds hy, Metric.ball_mem_nhds y hr] with z hzU hz
      obtain ⟨hz1, q, hq, hzq⟩ := hd z hzU
      have hdz : |d z| ≤ ‖z - y‖ := by
        rw [hz1, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp
      have hzq' : z - q = d z • N q := by nth_rewrite 1 [hzq]; abel
      have hzqn : ‖z - q‖ = |d z| := by rw [hzq', norm_smul, hN q hq, mul_one]; rfl
      rw [Metric.mem_ball] at hz
      have hqy : dist q y < min r1 (min r2 r3) := by
        have := dist_triangle q z y
        rw [dist_comm q z, dist_eq_norm z q, hzqn] at this
        rw [← dist_eq_norm] at hdz
        linarith
      have l1 : min r1 (min r2 r3) ≤ r1 := min_le_left _ _
      have l2 : min r1 (min r2 r3) ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
      have l3 : min r1 (min r2 r3) ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
      have hqW : q ∈ W := e3 (Metric.mem_ball.2 (by linarith))
      have hfq : f q = 0 := (hfS q hqW).1 hq
      have a1 := @e1 (z, q) (by
        rw [Prod.dist_eq]; exact max_lt (by simp only; linarith) (by simp only; linarith))
      have a2 := e2 (y := q) (by linarith) hq
      simp only [hfq, sub_zero] at a1
      rw [hzqn] at a1
      have a3 : fderiv ℝ f y (z - q) = g * d z + d z * (g * inner ℝ (N y) (N q - N y)) := by
        rw [hzq', map_smul, ← grad_inner]
        have : gradient f y = g • N y := by
          rw [hNy, smul_smul, mul_inv_cancel₀ hgpos.ne', one_smul]
        rw [this, inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hN y hp]
        simp; ring
      have a4 : |inner ℝ (N y) (N q - N y)| ≤ c / 2 / g := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hN y hp, one_mul]; exact a2.le
      have a5 : |d z * (g * inner ℝ (N y) (N q - N y))| ≤ |d z| * (c / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hgpos]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc g * _ ≤ g * (c / 2 / g) := mul_le_mul_of_nonneg_left a4 hgpos.le
          _ = c / 2 := by field_simp
      rw [Real.norm_eq_abs] at a1 ⊢
      have a6 : f z - g * d z = (f z - fderiv ℝ f y (z - q))
          + d z * (g * inner ℝ (N y) (N q - N y)) := by rw [a3]; ring
      rw [a6]
      refine (abs_add_le _ _).trans ?_
      have a7 := mul_le_mul_of_nonneg_left hdz hc.le
      linarith
    have h1 := hfd.fderiv
    refine ext_inner_right ℝ fun v => ?_
    rw [grad_inner, hNy, inner_smul_left, grad_inner, h1]
    simp
    field_simp
  · -- `‖z - p‖² - d z²` has a minimum at `y`
    have hmin : IsLocalMin (fun z => ‖z - p‖ ^ 2 - d z ^ 2) y := by
      filter_upwards [hU.mem_nhds hy] with z hz
      have hyp2 : y - p = d y • N p := by nth_rewrite 1 [hyp]; abel
      have h1 : ‖y - p‖ ^ 2 - d y ^ 2 = 0 := by
        rw [hyp2, norm_smul, hN p hp, mul_one, Real.norm_eq_abs, sq_abs, sub_self]
      have h2 : |d z| ≤ ‖z - p‖ := by
        rw [(hd z hz).1, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp
      have h3 := sq_le_sq' (by linarith [abs_nonneg (d z), norm_nonneg (z - p)]) h2
      rw [sq_abs] at h3
      simp only [h1]; linarith
    have hder : HasFDerivAt (fun z => ‖z - p‖ ^ 2 - d z ^ 2) _ y :=
      (((hasFDerivAt_id y).sub_const p).norm_sq).sub (hdy.hasFDerivAt.pow 2)
    have h0' := hmin.hasFDerivAt_eq_zero hder
    refine ext_inner_right ℝ fun v => ?_
    have h4 := congrArg (fun l => l v) h0'
    have hyp2 : y - p = d y • N p := by nth_rewrite 1 [hyp]; abel
    simp [hyp2] at h4
    rw [grad_inner]
    have : d y * (inner ℝ (N p) v - fderiv ℝ d y v) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h0
    · linarith

/-- second order condition for the comparison with the distance to the foot point -/
lemma second {S : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin n))} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hd : ∀ z ∈ U, |d z| = Metric.infDist z S)
    {x p : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hdx : ContDiffAt ℝ 2 d x) (hp : p ∈ S)
    (hxp : ‖x - p‖ = |d x|) (hg : x - p = d x • gradient d x)
    {X : EuclideanSpace ℝ (Fin n)} (hX : fderiv ℝ d x X = 0) :
    d x * fderiv ℝ (fderiv ℝ d) x X X ≤ ‖X‖ ^ 2 := by
  let l : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x + t • X
  have hl : ∀ t, HasDerivAt l X t := fun t =>
    (((hasDerivAt_id t).smul_const X).const_add x).congr_deriv (one_smul ℝ X)
  have hl0 : l 0 = x := by simp [l]
  have hlc : Filter.Tendsto l (𝓝 0) (𝓝 x) := by
    have := (hl 0).continuousAt.tendsto; rwa [hl0] at this
  let φ : ℝ → ℝ := fun t => ‖l t - p‖ ^ 2 - d (l t) ^ 2
  have hφ0 : φ 0 = 0 := by simp only [φ, hl0, hxp, sq_abs, sub_self]
  have hφ : ∀ᶠ t in 𝓝 0, 0 ≤ φ t := by
    filter_upwards [hlc.eventually (hU.mem_nhds hx)] with t ht
    have h2 : |d (l t)| ≤ ‖l t - p‖ := by
      rw [hd _ ht, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp
    have h3 := sq_le_sq' (by linarith [abs_nonneg (d (l t)), norm_nonneg (l t - p)]) h2
    rw [sq_abs] at h3
    simp only [φ]; linarith
  have hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ d z := by
    filter_upwards [hdx.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  have hφ' : deriv φ =ᶠ[𝓝 0] fun t =>
      2 * inner ℝ (l t - p) X - 2 * d (l t) * fderiv ℝ d (l t) X := by
    filter_upwards [hlc.eventually hdiff] with t ht
    have h1 := ((hl t).sub_const p).norm_sq
    have h2 := (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).pow 2
    have h3 := (h1.sub h2).deriv
    refine Eq.trans h3 ?_
    simp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ d) x :=
    (hdx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ'' : deriv (deriv φ) 0 = 2 * (‖X‖ ^ 2 - d x * fderiv ℝ (fderiv ℝ d) x X X) := by
    rw [hφ'.deriv_eq]
    have h1 : HasDerivAt (fun t => inner ℝ (l t - p) X) (inner ℝ X X) 0 := by
      simpa using ((hl 0).sub_const p).inner ℝ (hasDerivAt_const (0:ℝ) X)
    have h2 : HasDerivAt (fun t => d (l t)) (fderiv ℝ d x X) 0 := by
      have := (hdx.differentiableAt (by simp)).hasFDerivAt
      rw [← hl0] at this
      have := this.comp_hasDerivAt 0 (hl 0)
      rwa [hl0] at this
    have h3 : HasDerivAt (fun t => fderiv ℝ d (l t) X) (fderiv ℝ (fderiv ℝ d) x X X) 0 := by
      have := hd2.hasFDerivAt
      rw [← hl0] at this
      have := (this.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const (0:ℝ) X)
      simpa [hl0] using this
    have h4 := ((h1.const_mul 2).sub ((h2.const_mul 2).mul h3)).deriv
    refine Eq.trans h4 ?_
    simp only [hl0, hX, real_inner_self_eq_norm_sq]
    ring
  by_contra hc
  push Not at hc
  have hneg : deriv (deriv φ) 0 < 0 := by rw [hφ'']; linarith
  have hd0 : deriv φ 0 = 0 := by
    rw [hφ'.eq_of_nhds]
    simp only [hl0, hX, hg, inner_smul_left, grad_inner]
    simp
  have hc0 : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun t => d (l t)) 0 :=
      ContinuousAt.comp (by rw [hl0]; exact hdx.continuousAt) (hl 0).continuousAt
    exact (((hl 0).continuousAt.sub continuousAt_const).norm.pow 2).sub (h1.pow 2)
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hd0 hc0
  have hz : φ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hφ, hmax] with t h1 h2
    rw [hφ0] at h2
    exact le_antisymm h2 h1
  have : deriv (deriv φ) 0 = 0 := by
    rw [(hz.deriv).deriv_eq]; simp
  linarith

end OMA.P_mo_431828_c2

open OMA.P_mo_431828_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_431828_c2.main := by
  intro n S N ε hε _ hS hconv U d hU hd x hx hdx X hX
  have hdx2 : ContDiffAt ℝ 2 d x := hdx.of_le two_le
  have hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ d z := by
    filter_upwards [hdx2.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  obtain ⟨A, hA, hA2⟩ := grad_diff hdx2
  obtain ⟨p, hp, hxp, hNp, hN1⟩ := foot hS hU hd hx hdiff.self_of_nhds
  set G := gradient d x with hG
  have hG1 : ‖G‖ = 1 := by rw [← hNp]; exact hN1
  obtain ⟨W, f, hWo, hpW, hf, hfS, hfN⟩ := hS p hp
  -- the foot point map
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => z - d z • gradient d z
  have hΦx : Φ x = p := by
    simp only [Φ]; rw [← hG, ← hNp]; nth_rewrite 1 [hxp]; abel
  have hΦ' : HasFDerivAt Φ (ContinuousLinearMap.id ℝ _ -
      (d x • A + (fderiv ℝ d x).smulRight G)) x :=
    (hasFDerivAt_id x).sub (hdiff.self_of_nhds.hasFDerivAt.smul hA)
  have hfoot : ∀ᶠ z in 𝓝 x, Φ z ∈ S ∧ N (Φ z) = gradient d z ∧ ‖gradient d z‖ = 1 := by
    filter_upwards [hdiff, hU.mem_nhds hx] with z hz hzU
    obtain ⟨q, hq, h1, h2, h3⟩ := foot hS hU hd hzU hz
    have : Φ z = q := by
      simp only [Φ]; rw [← h2]; nth_rewrite 1 [h1]; abel
    rw [this]
    exact ⟨hq, h2, by rw [← h2]; exact h3⟩
  -- a differentiable extension of N near p
  obtain ⟨hf0, hfNp⟩ := hfN p hpW hp
  obtain ⟨B, hB, -⟩ := grad_diff ((hf.contDiffAt (hWo.mem_nhds hpW)).of_le
          two_le : ContDiffAt ℝ 2 f p)
  obtain ⟨H, hH⟩ : ∃ H, HasFDerivAt (fun z => ‖gradient f z‖⁻¹ • gradient f z) H p := by
    have h1 : DifferentiableAt ℝ (fun z => ‖gradient f z‖⁻¹ • gradient f z) p :=
      ((hB.differentiableAt.norm ℝ hf0).inv (norm_ne_zero_iff.2 hf0)).smul hB.differentiableAt
    exact ⟨_, h1.hasFDerivAt⟩
  have hHN : HasFDerivWithinAt N H S p := by
    refine hH.hasFDerivWithinAt.congr_of_eventuallyEq ?_ hfNp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hpW)]
        with z hz hzW using (hfN z hzW hz).2
  have hcomp : ∀ Y, H (Y - (d x • A Y + fderiv ℝ d x Y • G)) = A Y := by
    have h0 : HasFDerivAt (fun z => ‖gradient f z‖⁻¹ • gradient f z) H (Φ x) := by
      rw [hΦx]; exact hH
    have h1 : HasFDerivAt (gradient d) (H.comp (ContinuousLinearMap.id ℝ _ -
        (d x • A + (fderiv ℝ d x).smulRight G))) x :=
      (h0.comp x hΦ').congr_of_eventuallyEq (by
        have hW : ∀ᶠ z in 𝓝 x, Φ z ∈ W :=
          hΦ'.continuousAt.eventually (by rw [hΦx]; exact hWo.mem_nhds hpW)
        filter_upwards [hfoot, hW] with z hz hzW
        rw [← hz.2.1]
        exact (hfN _ hzW hz.1).2)
    intro Y
    have := congrArg (fun l => l Y) (h1.unique hA)
    simpa using this
  -- A maps into the orthogonal complement of G
  have hAG : ∀ Y, inner ℝ (A Y) G = 0 := by
    have h1 : HasFDerivAt (fun z => ‖gradient d z‖ ^ 2) _ x := hA.norm_sq
    have h2 : HasFDerivAt (fun z => ‖gradient d z‖ ^ 2) 0 x :=
      (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).congr_of_eventuallyEq (by
        filter_upwards [hfoot] with z hz
        rw [hz.2.2]; norm_num)
    intro Y
    have := congrArg (fun l => l Y) (h1.unique h2)
    simp [← hG] at this
    rw [real_inner_comm]; exact this
  have hsymm : ∀ Y Z, inner ℝ (A Y) Z = inner ℝ Y (A Z) := by
    intro Y Z
    rw [real_inner_comm (A Z) Y, hA2, hA2]
    exact (hdx2.isSymmSndFDerivAt (by simp)).eq Y Z
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ G)ᗮ
  have hV : ∀ Y, Y ∈ V ↔ inner ℝ Y G = 0 := fun Y =>
    Submodule.mem_orthogonal_singleton_iff_inner_left
  have hmap : ∀ v ∈ V, (A : _ →ₗ[ℝ] _) v ∈ V := fun v _ => (hV _).2 (hAG v)
  let T : V →ₗ[ℝ] V := (A : _ →ₗ[ℝ] _).restrict hmap
  have hT : T.IsSymmetric := fun v w => hsymm v w
  have hVd : ∀ v ∈ V, fderiv ℝ d x v = 0 := by
    intro v hv
    rw [← grad_inner, real_inner_comm]; exact (hV v).1 hv
  have hcomp' : ∀ v ∈ V, H (v - d x • A v) = A v := by
    intro v hv
    have := hcomp v
    rwa [hVd v hv, zero_smul, add_zero] at this
  have hxp2 : x - p = d x • G := by rw [← hNp]; nth_rewrite 1 [hxp]; abel
  have := lin T hT (d := d x) hε ?_ ?_ ?_ ⟨X, (hV X).2 hX⟩
  · rw [← hA2]; exact this
  · rintro ⟨v, hv⟩
    have h1 := hconv p hp H hHN (v - d x • A v) (by
      rw [hNp]; exact (hV _).1 (V.sub_mem hv (V.smul_mem _ (hmap v hv))))
    rw [hcomp' v hv] at h1
    exact h1
  · rintro ⟨v, hv⟩
    have h1 := second hU (fun z hz => (hd z hz).1) hx hdx2 hp
      (by rw [hxp2, norm_smul, hG1, mul_one]; rfl) hxp2 (hVd v hv)
    rw [← hA2] at h1
    exact h1
  · rintro ⟨v, hv⟩ h
    have h1 : v = d x • A v := congrArg Subtype.val h
    have h2 := hcomp' v hv
    rw [← h1, sub_self, map_zero] at h2
    rw [← h2, smul_zero] at h1
    exact Subtype.ext h1
