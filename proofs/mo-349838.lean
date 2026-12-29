import OMAStatements.S_mo_349838
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

-- Credit: @Lavi246
-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/349838
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396436
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/275363

/-
@Lavi246 submitted the first full proof in #396436. This version
establishes simultaneous cancellation for arbitrary continuous tests
and smooth or analytic weights in any finite-dimensional real inner
product space. The weights may vanish or lie in a proper subspace.

The construction uses the same idea of correcting regularly spaced
samples using the integral of rank-one operators. We bound the total
derivative in a strip, construct the graph over a whole period, and
differentiate two polygon sums. Shifting one endpoint gives the integral
exactly. The analytic primitive lemma builds on @kimihiro64's scalar
argument in #275363.
-/

noncomputable section

/-
Uniform quadrature for translates of a continuous periodic function.
No derivative or modulus of continuity is part of the input.
-/

namespace PeriodicSampling
open Set Function Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F]

lemma uniform_forward {T : ℝ} (hT : 0 < T) {f : ℝ → F}
    (hf : Periodic f T) (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x y, x ≤ y → y ≤ x + δ → ‖f x - f y‖ ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) (T+1)) hc.continuousOn
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 (d/2), lt_min zero_lt_one (half_pos hd), ?_⟩
  intro x y hx hy
  let g := fun s => f s - f (s + (y-x))
  have hg : Periodic g T := by
    intro z
    unfold g
    rw [hf z, add_right_comm z T, hf]
  have hx' : g x ∈ g '' Icc 0 T := by
    have eq := hg.image_uIcc hT.ne' 0
    rw [zero_add, uIcc_of_le hT.le] at eq
    rw [eq]
    exact mem_range_self _
  obtain ⟨s,⟨hs,ht⟩,he⟩ := hx'
  change f s - f (s+(y-x)) = f x - f (x+(y-x)) at he
  rw [show x+(y-x)=y by ring] at he
  have hd1 := min_le_left (1:ℝ) (d/2)
  have hd2 := min_le_right (1:ℝ) (d/2)
  rw [← he, ← dist_eq_norm]
  refine (h (x := s) ⟨hs, by linarith⟩ (y := s + (y-x)) ⟨by linarith, by linarith⟩ ?_).le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

variable [NormedSpace ℝ F]

def avg (N : ℕ) (f : ℕ → F) : F :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, f j

lemma avg_const {N : ℕ} (hN : 0 < N) (a : F) : avg N (fun _ => a) = a := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  simp [avg, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

lemma avg_sub (N : ℕ) (f g : ℕ → F) :
    avg N (fun j => f j - g j) = avg N f - avg N g := by
  simp only [avg, Finset.sum_sub_distrib, smul_sub]

lemma avg_smul (N : ℕ) (r : ℝ) (f : ℕ → F) :
    avg N (fun j => r • f j) = r • avg N f := by
  simp only [avg, ← Finset.smul_sum, smul_comm r]

lemma norm_avg_le {N : ℕ} (hN : 0 < N) {f : ℕ → F} {c : ℝ}
    (hf : ∀ j : ℕ, ‖f j‖ ≤ c) : ‖avg N f‖ ≤ c := by
  have hn : (0:ℝ) < N := by positivity
  unfold avg
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (N:ℝ)⁻¹ * ∑ _j ∈ Finset.range N, c :=
      mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => hf j))
        (by positivity)
    _ = c := by simp [← Nat.cast_smul_eq_nsmul ℝ, inv_mul_cancel_left₀ hn.ne']

def mesh (T : ℝ) (N : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  t + (j:ℝ) * (T / N)

lemma mesh_end {T : ℝ} {N : ℕ} (hN : 0 < N) (t : ℝ) : mesh T N t N = t + T := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  simp [mesh, mul_div_cancel₀ _ hn]

lemma sample_periodic {T : ℝ} {N : ℕ} (hN : 0 < N) {f : ℝ → F} (hf : Periodic f T) :
    Periodic (fun t => avg N (fun j => f (mesh T N t j))) (T / N) := by
  intro t
  let g : ℕ → F := fun j => f (mesh T N t j)
  change avg N (fun j => f (mesh T N (t+T/N) j)) = avg N g
  have step : (fun j => f (mesh T N (t+T/N) j)) = fun j => g (j+1) := by
    funext j
    unfold g mesh
    congr 1
    push_cast
    ring
  have e : g N = g 0 := by simp [g, mesh_end hN, show mesh T N t 0 = t by simp [mesh], hf t]
  have h := Finset.sum_range_succ' g N
  rw [Finset.sum_range_succ, e] at h
  rw [step, avg, avg, add_right_cancel h]

variable [CompleteSpace F]

theorem uniform_samples {T : ℝ} (hT : 0 < T) {f : ℝ → F}
    (hf : Periodic f T) (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      ‖avg N (fun j => f (mesh T N t j)) - T⁻¹ • ∫ s in (0:ℝ)..T, f s‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := uniform_forward hT hf hc hε
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hδ)] with N hn hnd
  intro t
  let a := mesh T N t
  let d := T / (N:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : d ≤ δ := le_of_lt hnd
  have ha (j : ℕ) : a (j+1) = a j + d := by
    unfold a mesh d
    push_cast
    ring
  let U : ℕ → F := fun j => ∫ s in a j..a (j+1), f s
  have sum : ∑ j ∈ Finset.range N, U j = ∫ s in (0:ℝ)..T, f s := by
    dsimp only [U]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.intervalIntegrable _ _)]
    rw [show a 0=t by simp [a,mesh], show a N=t+T from mesh_end hn t,
      hf.intervalIntegral_add_eq t 0, zero_add]
  have scale : d⁻¹ • avg N U = T⁻¹ • ∫ s in (0:ℝ)..T, f s := by
    change d⁻¹ • ((N:ℝ)⁻¹ • ∑ j ∈ Finset.range N, U j) = _
    rw [sum, smul_smul, show d⁻¹ * (N:ℝ)⁻¹ = T⁻¹ by unfold d; field_simp]
  rw [← scale, ← avg_smul, ← avg_sub]
  apply norm_avg_le hn
  intro j
  have bound : ‖∫ s in a j..a (j+1), (f (a j) - f s)‖ ≤ ε * d := by
    rw [ha]
    have eq : |a j + d - a j| = d := by rw [add_sub_cancel_left, abs_of_pos hd]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans (by rw [eq])
    intro s hs
    rw [uIoc_of_le (by linarith : a j ≤ a j+d)] at hs
    exact h _ _ hs.1.le (hs.2.trans (add_le_add_right he _))
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, show a (j+1) - a j=d by rw [ha,add_sub_cancel_left] ] at bound
  have b' : ‖d⁻¹ • (d • f (a j) - U j)‖ ≤ ε := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le]
    exact (mul_le_mul_of_nonneg_left bound (inv_pos.mpr hd).le).trans_eq (by field_simp)
  rw [smul_sub, inv_smul_smul₀ hd.ne'] at b'
  exact b'

end PeriodicSampling

/-
Smooth and analytic dependence of a fixed point on a real parameter.
The product carries the maximum norm. Thus one derivative bound controls
both the vertical contraction and the Lipschitz constant of the graph.
-/

namespace PeriodicSampling
open Set Function Filter Metric
open scoped Topology ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n : ℕ∞ω}

theorem invert_defect {A : E →L[ℝ] E} (h : ‖A‖ < 1) :
    ContinuousLinearMap.IsInvertible (1 - A) := by
  obtain ⟨v,hv⟩ := isUnit_one_sub_of_norm_lt_one h
  rw [← hv]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (g := (↑v⁻¹ : E →L[ℝ] E)) v.val_inv v.inv_val

theorem contDiff_fixed {g : ℝ × E → E} (hn : n ≠ 0) (hg : ContDiff ℝ n g)
    {z : ℝ → E} (hzc : Continuous z) (hz : ∀ t, g (t,z t) = z t)
    (hd : ∀ t, ‖fderiv ℝ g (t,z t)‖ < 1) : ContDiff ℝ n z := by
  let f := fun x : ℝ × E => x.2 - g x
  have hf : ContDiff ℝ n f := contDiff_snd.sub hg
  have he (t : ℝ) : f (t,z t) = 0 := by simp only [f, hz, sub_self]
  rw [contDiff_iff_contDiffAt]
  intro t
  let u := (t, z t)
  let V := ContinuousLinearMap.inr ℝ ℝ E
  have hV : ‖V‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ E
  have h₁ : ‖fderiv ℝ g u ∘L V‖ < 1 :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) hV).trans_lt (hd t))
  have h₂ : (fderiv ℝ f u ∘L V).IsInvertible := by
    have a : fderiv ℝ f u ∘L V = 1 - fderiv ℝ g u ∘L V := by
      unfold f
      rw [fderiv_fun_sub (differentiableAt_snd) ((hg.differentiable hn) u), fderiv_snd]
      apply ContinuousLinearMap.ext
      intro y
      rfl
    rw [a]
    exact invert_defect h₁
  have hfu := hf.contDiffAt (x := u)
  refine (hfu.contDiffAt_implicitFunction hn h₂).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun x => (x,z x)) (𝓝 t) (𝓝 u) :=
    (continuous_id.prodMk hzc).continuousAt
  filter_upwards [ht.eventually (hfu.eventually_apply_eq_iff_implicitFunction hn h₂)] with x hx
  exact ((hx.mp ((he x).trans (he t).symm))).symm

theorem fixed_graph {r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hη1 : η < 1)
    {g : ℝ × E → E} (hn : n ≠ 0) (hg : ContDiff ℝ n g)
    (hs : ∀ t, ‖g (t,0)‖ ≤ (1-η)*r)
    (hd : ∀ x : ℝ × E, ‖x.2‖ ≤ r → ‖fderiv ℝ g x‖ ≤ η) :
    ∃ z : ℝ → E, ContDiff ℝ n z ∧ (∀ t, ‖z t‖ ≤ r) ∧ (∀ t, g (t,z t) = z t) ∧
      (∀ s t, ‖z s - z t‖ ≤ η * ‖s - t‖) ∧
      (∀ t y, ‖y‖ ≤ r → g (t,y) = y → y = z t) := by
  let B := closedBall (0:E) r
  let S : Set (ℝ × E) := univ ×ˢ B
  have hS : Convex ℝ S := convex_univ.prod (convex_closedBall _ _)
  have mv (x y : ℝ × E) (hx : x.2 ∈ B) (hy : y.2 ∈ B) :
      ‖g x - g y‖ ≤ η * max ‖x.1 - y.1‖ ‖x.2 - y.2‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun u _ => hg.differentiable hn u)
      (fun u hu => hd u (mem_closedBall_zero_iff.mp hu.2))
      ⟨mem_univ _,hy⟩ ⟨mem_univ _,hx⟩
  have hz : (0:E) ∈ B := mem_closedBall_self hr.le
  have vert (t : ℝ) (x y : E) (hx : x ∈ B) (hy : y ∈ B) :
      ‖g (t,x) - g (t,y)‖ ≤ η * ‖x-y‖ := by
    simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using mv (t,x) (t,y) hx hy
  let K : ℝ≥0 := ⟨η,hη⟩
  have ex (t : ℝ) : ∃ y ∈ B, g (t,y) = y := by
    let G := fun y : E => g (t,y)
    have maps : MapsTo G B B := by
      intro x hx
      apply mem_closedBall_zero_iff.mpr
      have h₁ := vert t x 0 hx hz
      rw [sub_zero] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hη
      change ‖g (t,x)‖ ≤ r
      linarith [norm_le_norm_sub_add (g (t,x)) (g (t,0)), hs t]
    have lc : LipschitzOnWith K G B := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [dist_eq_norm, dist_eq_norm]
      exact vert t x y hx hy
    have cc : ContractingWith K (maps.restrict G B B) :=
      ⟨hη1, lc.mapsToRestrict maps⟩
    obtain ⟨y,hy,hg',_⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete maps cc hz (edist_ne_top _ _)
    exact ⟨y,hy,hg'⟩
  choose z hB fix using ex
  have hb (t) : ‖z t‖ ≤ r := mem_closedBall_zero_iff.mp (hB t)
  have metric (s t : ℝ) (y : E) (hy : y ∈ B) (he : g (s,y) = y) :
      ‖y - z t‖ ≤ η * ‖s - t‖ := by
    have hm := mv (s,y) (t,z t) hy (hB t)
    rw [he, fix] at hm
    change ‖y - z t‖ ≤ η * max ‖s - t‖ ‖y - z t‖ at hm
    rcases le_total ‖y-z t‖ ‖s-t‖ with hl|hl
    · rwa [max_eq_left hl] at hm
    rw [max_eq_right hl] at hm
    have h₀ := mul_nonneg hη (norm_nonneg (s-t))
    nlinarith [norm_nonneg (y-z t)]
  have hl (s t : ℝ) := metric s t (z s) (hB s) (fix s)
  have hc : LipschitzWith K z := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm, dist_eq_norm]
    exact hl s t
  refine ⟨z,contDiff_fixed hn hg hc.continuous fix
    (fun t => (hd _ (hb t)).trans_lt hη1),hb,fix,hl,?_⟩
  intro t y hy he
  have h := metric t t y (mem_closedBall_zero_iff.mpr hy) he
  simpa [sub_eq_zero] using h

end PeriodicSampling

/-
The grid average of a continuous family whose central fibre has mean zero
is small throughout a thin strip. The conclusion is uniform in the shift.
-/

namespace PeriodicSampling
open Function Set Filter Metric
open scoped ContDiff Topology

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [ProperSpace E]

theorem small_normal {T : ℝ} (hT : 0 < T) {g : ℝ × E → F}
    (hg : Continuous g) (hp : ∀ z, Periodic (fun t => g (t,z)) T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ t z, ‖z‖ ≤ r → ‖g (t,z) - g (t,0)‖ ≤ ε := by
  have hu := (isCompact_Icc.prod (isCompact_closedBall (0:E) 1)).uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) T ×ˢ closedBall (0:E) 1) hg.continuousOn
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 (d/2),lt_min zero_lt_one (half_pos hd),?_⟩
  intro t z hzr
  have hz := le_min_iff.mp hzr
  let f := fun x => g (x,z) - g (x,0)
  have hP : Periodic f T := (hp z).sub (hp 0)
  have he := hP.image_uIcc hT.ne' 0
  rw [zero_add, uIcc_of_le hT.le] at he
  obtain ⟨u,hu',heq⟩ : f t ∈ f '' Icc 0 T := by rw [he]; exact mem_range_self t
  change ‖f t‖ ≤ ε
  rw [← heq]
  unfold f
  rw [← dist_eq_norm]
  refine (h (x := (u,z)) ⟨hu',mem_closedBall_zero_iff.mpr hz.1⟩
    (y := (u,0)) ⟨hu',mem_closedBall_self zero_le_one⟩ ?_).le
  rw [Prod.dist_eq]
  simp only [dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
  linarith [hz.2]

end

variable {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

def swept (T : ℝ) (N : ℕ) (f : ℝ × E → F) (x : ℝ × E) : F :=
  avg N (fun j => f (mesh T N x.1 j, x.2))

section
variable [NormedSpace ℝ E]

theorem swept_contDiff {g : ℝ × E → F} (hg : ContDiff ℝ n g) (T : ℝ) (N : ℕ) :
    ContDiff ℝ n (swept T N g) := by
  unfold swept avg
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro j _
  unfold mesh
  exact hg.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

theorem translate_derivative {g : ℝ × E → F} (hg : Differentiable ℝ g)
    (x : ℝ × E) (d : ℝ) :
    HasFDerivAt (fun y : ℝ × E => g (y.1 + d, y.2))
      (fderiv ℝ g (x.1+d,x.2)) x := by
  have h : HasFDerivAt (fun y : ℝ × E => (y.1+d,y.2)) (ContinuousLinearMap.id ℝ _) x := by
    have eq : (fun y : ℝ × E => (y.1+d,y.2)) = fun y => id y + (d,(0:E)) := by
      funext y
      apply Prod.ext
      · rfl
      · simp
    rw [eq]
    exact (hasFDerivAt_id (𝕜 := ℝ) x).add_const (d,(0:E))
  exact (hg _).hasFDerivAt.comp x h

theorem swept_derivative {g : ℝ × E → F} (hg : Differentiable ℝ g)
    (T : ℝ) (N : ℕ) (x : ℝ × E) :
    fderiv ℝ (swept T N g) x = swept T N (fderiv ℝ g) x := by
  apply HasFDerivAt.fderiv
  unfold swept avg
  apply HasFDerivAt.const_smul
  apply HasFDerivAt.fun_sum
  exact fun j _ => translate_derivative hg x ((j:ℝ)*(T/N))

theorem periodic_derivative {T : ℝ} {g : ℝ × E → F} (hg : Differentiable ℝ g)
    (hp : ∀ z, Periodic (fun t => g (t,z)) T) :
    ∀ z, Periodic (fun t => fderiv ℝ g (t,z)) T := by
  intro z t
  have eq : (fun y : ℝ × E => g (y.1 + T, y.2)) = g :=
    funext (fun y => hp y.2 y.1)
  have h := (translate_derivative hg (t,z) T).fderiv
  rw [eq] at h
  exact h.symm

end

variable [ProperSpace E] [CompleteSpace F]

theorem small_strip {T : ℝ} (hT : 0 < T) {g : ℝ × E → F}
    (hg : Continuous g) (hp : ∀ z, Periodic (fun t => g (t,z)) T)
    (hm : (∫ t in (0:ℝ)..T, g (t,0)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ x : ℝ × E, ‖x.2‖ ≤ r → ‖swept T N g x‖ ≤ ε := by
  obtain ⟨r, hr, hu⟩ := small_normal hT hg hp (half_pos hε)
  refine ⟨r,hr,?_⟩
  have hc : Continuous (fun t => g (t,0)) := hg.comp (continuous_id.prodMk continuous_const)
  filter_upwards [eventually_gt_atTop (0:ℕ), uniform_samples hT (hp 0) hc (half_pos hε)]
    with N hn h
  intro x hx
  have h₀ : ‖swept T N g (x.1,0)‖ ≤ ε/2 := by
    simpa only [swept, hm, smul_zero, sub_zero] using h x.1
  have h₁ : ‖swept T N g x - swept T N g (x.1,0)‖ ≤ ε/2 := by
    unfold swept
    rw [← avg_sub]
    exact norm_avg_le hn fun j => hu _ _ hx
  linarith [norm_le_norm_sub_add (swept T N g x) (swept T N g (x.1,0))]

end PeriodicSampling

/-
A vanishing average and a vanishing average derivative give a family
of small periodic fixed graphs for every sufficiently fine mesh.
-/

namespace PeriodicSampling
open Function Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {n : ℕ∞ω} {T : ℝ}

theorem small_periodic_graph {g : ℝ × E → E} (hn : n ≠ 0) (hT : 0 < T)
    (hg : ContDiff ℝ n g) (hp : ∀ z, Periodic (fun t => g (t,z)) T)
    (hv : (∫ t in (0:ℝ)..T, g (t,0)) = 0)
    (hd : (∫ t in (0:ℝ)..T, fderiv ℝ g (t,0)) = 0)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ N : ℕ in atTop, ∃ z : ℝ → E, ContDiff ℝ n z ∧ Periodic z (T/N) ∧
      (∀ t, ‖z t‖ ≤ ρ) ∧ (∀ s t, ‖z s - z t‖ ≤ η * ‖s-t‖) ∧
        ∀ t, swept T N g (t,z t) = z t := by
  obtain ⟨δ,hδ,hu⟩ := small_strip hT (hg.continuous_fderiv hn)
    (periodic_derivative (hg.differentiable hn) hp) hd hη
  let r := min ρ δ
  have hr : 0 < r := lt_min hρ hδ
  have hc : Continuous (fun t => g (t,0)) := hg.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [eventually_gt_atTop (0:ℕ),hu,
    uniform_samples hT (hp 0) hc (mul_pos (sub_pos.mpr hη1) hr)] with N hN h₁ h₂
  have sm (t : ℝ) : ‖swept T N g (t,0)‖ ≤ (1-η)*r := by
    simpa only [swept,hv,smul_zero,sub_zero] using h₂ t
  have der (x : ℝ × E) (hx : ‖x.2‖ ≤ r) : ‖fderiv ℝ (swept T N g) x‖ ≤ η := by
    rw [swept_derivative (hg.differentiable hn)]
    exact h₁ x (hx.trans (min_le_right _ _))
  obtain ⟨z,cz,bz,fz,lz,uz⟩ := fixed_graph hr hη.le hη1 hn (swept_contDiff hg T N) sm der
  refine ⟨z,cz,?_,fun t => (bz t).trans (min_le_left _ _),lz,fz⟩
  intro t
  apply uz t _ (bz _)
  exact (sample_periodic hN (hp (z (t+T/N))) t).symm.trans (fz _)

end PeriodicSampling

/-
Integrating a periodic family of real rank-one operators gives an
isomorphism exactly when the family has trivial orthogonal complement.
-/

namespace PeriodicSampling
open Function InnerProductSpace MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {T : ℝ} {w : ℝ → E}

theorem square_zero {f : ℝ → ℝ} (hT : 0 < T) (hp : Periodic f T)
    (hc : Continuous f) (hi : (∫ x in (0:ℝ)..T, (f x)^2) = 0) (t : ℝ) : f t = 0 := by
  have hsq := hc.pow 2
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (Eventually.of_forall fun x => sq_nonneg (f x)) (hsq.intervalIntegrable 0 T)).mp hi
  have eq := Measure.eqOn_Ioc_of_ae_eq volume hz hsq.continuousOn continuousOn_const
  obtain ⟨s,hs,he⟩ := hp.exists_mem_Ioc hT t 0
  rw [zero_add] at hs
  rw [he]
  have q : f s ^ 2 = 0 := eq hs
  by_contra hh
  exact (pow_ne_zero 2 hh) q

theorem frame_isomorphism (hT : 0 < T) (hp : Periodic w T) (hc : Continuous w)
    (hs : ∀ z : E, (∀ t, ⟪w t,z⟫ = 0) → z = 0) :
    ∃ J : E ≃L[ℝ] E, ∀ z, J z = ∫ t in (0:ℝ)..T, ⟪w t,z⟫ • w t := by
  let A := fun t => rankOne ℝ (w t) (w t)
  have ha : Continuous A := by
    unfold A
    exact ((rankOne ℝ).continuous.comp hc).clm_apply hc
  let J : E →L[ℝ] E := ∫ t in (0:ℝ)..T, A t
  have hJ (z : E) : J z = ∫ t in (0:ℝ)..T, ⟪w t,z⟫ • w t :=
    ContinuousLinearMap.intervalIntegral_apply (ha.intervalIntegrable _ _) z
  have hj0 (z : E) (hz : J z = 0) : z = 0 := by
    let f := fun t => ⟪w t,z⟫
    have hf : Continuous f := hc.inner continuous_const
    have per : Periodic f T := fun t => by unfold f; rw [hp t]
    have he : (∫ t in (0:ℝ)..T, (f t)^2) = 0 := by
      calc
        _ = ∫ t in (0:ℝ)..T, innerSL ℝ z (f t • w t) := by
          apply intervalIntegral.integral_congr
          intro t _
          change f t ^ 2 = innerSL ℝ z (f t • w t)
          rw [map_smul, innerSL_apply_apply, real_inner_comm (w t) z, smul_eq_mul, sq]
        _ = innerSL ℝ z (J z) := by
          rw [hJ]
          exact (innerSL ℝ z).intervalIntegral_comp_comm ((hf.smul hc).intervalIntegrable _ _)
        _ = 0 := by rw [hz, map_zero]
    exact hs z (square_zero hT per hf he)
  have hj : Injective J.toLinearMap := by
    intro x y h
    apply sub_eq_zero.mp
    apply hj0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact ⟨(LinearEquiv.ofInjectiveEndo J.toLinearMap hj).toContinuousLinearEquiv,hJ⟩

end PeriodicSampling

/-
The correction map for a closed curve. Its average value and the average of
its total derivative both vanish along the zero section.
-/

namespace PeriodicSampling
open Function Filter MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ∞ω} {T : ℝ} {w P : ℝ → E}

def shift (w : ℝ → E) (x : ℝ × E) : ℝ := x.1 + ⟪w x.1,x.2⟫

def correct (T : ℝ) (w P : ℝ → E) (A : E →L[ℝ] E) (L : E) (x : ℝ × E) : E :=
  x.2 - A (T • P (shift w x) - L)

theorem correct_smooth (hw : ContDiff ℝ n w) (hP : ContDiff ℝ n P)
    (A : E →L[ℝ] E) (L : E) : ContDiff ℝ n (correct T w P A L) := by
  have h : ContDiff ℝ n (shift w) :=
    contDiff_fst.add ((hw.comp contDiff_fst).inner ℝ contDiff_snd)
  exact contDiff_snd.sub (A.contDiff.comp (((hP.comp h).const_smul T).sub contDiff_const))

theorem correct_per (hw : Periodic w T) (hP : Periodic P T)
    (A : E →L[ℝ] E) (L z : E) : Periodic (fun t => correct T w P A L (t,z)) T := by
  intro t
  simp only [correct, shift, hw t, add_right_comm t T, hP (t + ⟪w t,z⟫)]

theorem correct_differential (hw : Differentiable ℝ w) (dp : ∀ t, HasDerivAt P (w t) t)
    (A : E →L[ℝ] E) (L : E) (t : ℝ) (e : ℝ × E) :
    fderiv ℝ (correct T w P A L) (t,0) e =
      e.2 - A (T • ((e.1 + ⟪w t,e.2⟫) • w t)) := by
  let x : ℝ × E := (t,0)
  have hx : shift w x = t := by simp [shift,x]
  have hf : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ E) x := hasFDerivAt_fst
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ E) x := hasFDerivAt_snd
  have hw' := (hw t).hasFDerivAt.comp x hf
  have du := hf.add (hw'.inner ℝ hs)
  have hp : HasDerivAt P (w t) (shift w x) := by rw [hx]; exact dp _
  have dj := hp.hasFDerivAt.comp x du
  have dk := (dj.const_smul T).sub_const L
  have eq := (hs.sub (A.hasFDerivAt.comp x dk)).fderiv
  change fderiv ℝ (correct T w P A L) x e = _
  change fderiv ℝ (correct T w P A L) x = _ at eq
  rw [eq]
  simp [x, fderivInnerCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,add_smul,smul_add]

variable [FiniteDimensional ℝ E]

theorem correct_zero (hP : Continuous P) (A : E →L[ℝ] E) (w : ℝ → E) :
    (∫ t in (0:ℝ)..T, correct T w P A (∫ u in (0:ℝ)..T, P u) (t,0)) = 0 := by
  let L := ∫ u in (0:ℝ)..T, P u
  have hi : IntervalIntegrable (fun t => T • P t - L) volume 0 T :=
    ((hP.const_smul T).sub continuous_const).intervalIntegrable _ _
  change (∫ t in (0:ℝ)..T, correct T w P A L (t,0)) = 0
  simp only [correct, shift, inner_zero_right, add_zero, zero_sub]
  have ht : IntervalIntegrable (fun t => T • P t) volume 0 T :=
    (hP.const_smul T).intervalIntegrable _ _
  rw [intervalIntegral.integral_neg, A.intervalIntegral_comp_comm hi,
    intervalIntegral.integral_sub ht
      intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_smul, sub_zero]
  simp [L]

theorem correct_derivative_zero (hn : n ≠ 0) (hw : ContDiff ℝ n w)
    (hP : ContDiff ℝ n P) (dp : ∀ t, HasDerivAt P (w t) t)
    (hw0 : (∫ t in (0:ℝ)..T, w t) = 0)
    {J : E ≃L[ℝ] E} (hJ : ∀ z, J z = ∫ t in (0:ℝ)..T, ⟪w t,z⟫ • w t)
    (L : E) : (∫ t in (0:ℝ)..T, fderiv ℝ (correct T w P J.symm.toContinuousLinearMap L) (t,0)) = 0 := by
  let A := J.symm.toContinuousLinearMap
  let C := correct T w P A L
  have hc : ContDiff ℝ n C := correct_smooth hw hP A L
  have hd : Continuous (fun t => fderiv ℝ C (t,0)) :=
    (hc.continuous_fderiv hn).comp (continuous_id.prodMk continuous_const)
  apply ContinuousLinearMap.ext
  intro e
  rw [ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable _ _)]
  simp_rw [correct_differential (hw.differentiable hn) dp]
  have hwc := hw.continuous
  have hm : Continuous (fun t => ⟪w t,e.2⟫) := hwc.inner continuous_const
  have hk : Continuous (fun t => (e.1 + ⟪w t,e.2⟫) • w t) :=
    (continuous_const.add hm).smul hwc
  have hm' : Continuous (fun t => ⟪w t,e.2⟫ • w t) := hm.smul hwc
  have hu : (∫ t in (0:ℝ)..T, (e.1 + ⟪w t,e.2⟫) • w t) = J e.2 := by
    simp_rw [add_smul]
    have he : IntervalIntegrable (fun t => e.1 • w t) volume 0 T :=
      (hwc.const_smul e.1).intervalIntegrable _ _
    rw [intervalIntegral.integral_add he
      (hm'.intervalIntegrable _ _),
      intervalIntegral.integral_smul, hw0, smul_zero, zero_add, ← hJ]
  have hk' : IntervalIntegrable (fun t => T • ((e.1 + ⟪w t,e.2⟫) • w t)) volume 0 T :=
    (hk.const_smul T).intervalIntegrable _ _
  have hy : IntervalIntegrable (fun t => A (T • ((e.1 + ⟪w t,e.2⟫) • w t))) volume 0 T :=
    (A.continuous.comp (hk.const_smul T)).intervalIntegrable _ _
  change (∫ t in (0:ℝ)..T, e.2 - A (T • ((e.1 + ⟪w t,e.2⟫) • w t))) = 0
  rw [intervalIntegral.integral_sub intervalIntegrable_const hy,
    intervalIntegral.integral_const, sub_zero,
    A.intervalIntegral_comp_comm hk', intervalIntegral.integral_smul, hu]
  simp [A]

end PeriodicSampling

/-
A small Lipschitz perturbation of the parameter of a periodic curve.
-/

namespace PeriodicSampling
open Function Set Filter
open scoped RealInnerProductSpace ContDiff Topology NNReal

variable {n : ℕ∞ω}

theorem shift_homeomorph {b : ℝ → ℝ} (hn : n ≠ 0) (hb : ContDiff ℝ n b)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (h : ∀ s t : ℝ, ‖b s - b t‖ ≤ a * ‖s-t‖) :
    ∃ v : ℝ ≃ₜ ℝ, (∀ t, v t = t + b t) ∧ ContDiff ℝ n (⇑v) ∧ ContDiff ℝ n (⇑v.symm) := by
  let f := fun t => t + b t
  have df (t : ℝ) : HasDerivAt f (1 + deriv b t) t :=
    (hasDerivAt_id' t).add ((hb.differentiable hn) t).hasDerivAt
  have pos (t : ℝ) : 0 < 1 + deriv b t := by
    have h0 : ‖deriv b t‖ ≤ a :=
      norm_deriv_le_of_lip' ha (Eventually.of_forall fun s => h s t)
    rw [Real.norm_eq_abs, abs_le] at h0
    linarith
  have mono : StrictMono f := strictMono_of_hasDerivAt_pos df pos
  have onto : Surjective f := by
    intro y
    let g := fun t => y - b t
    have con : ContractingWith (⟨a,ha⟩ : ℝ≥0) g := by
      refine ⟨ha', LipschitzWith.of_dist_le_mul ?_⟩
      intro s t
      change dist (y-b s) (y-b t) ≤ a * dist s t
      rw [dist_eq_norm, dist_eq_norm, show y-b s-(y-b t) = -(b s - b t) by ring, norm_neg]
      exact h s t
    let x := con.fixedPoint g
    have hx : y - b x = x := con.fixedPoint_isFixedPt
    exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
  let v := (mono.orderIsoOfSurjective f onto).toHomeomorph
  have cv : ContDiff ℝ n (⇑v) := contDiff_id.add hb
  exact ⟨v,fun _ => rfl,cv,v.contDiff_symm_deriv (f' := fun t => 1 + deriv b t)
    (fun t => (pos t).ne') df cv⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem periodic_size {w : ℝ → E} {T : ℝ} (hT : 0 < T) (hp : Periodic w T)
    (hn : 1 ≤ n) (hw : ContDiff ℝ n w) :
    ∃ B > (0:ℝ), (∀ t, ‖w t‖ ≤ B) ∧ (∀ s t, ‖w s - w t‖ ≤ B * ‖s - t‖) := by
  have dp : Periodic (deriv w) T := by
    intro t
    rw [← deriv_comp_add_const w T t, show (fun s => w (s+T)) = w from funext hp]
  obtain ⟨A,ha,hA⟩ := (hp.isBounded_of_continuous hT.ne' hw.continuous).exists_pos_norm_le
  obtain ⟨C,hc,hC⟩ := (dp.isBounded_of_continuous hT.ne'
    (hw.continuous_deriv hn)).exists_pos_norm_le
  have dn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
  refine ⟨max A C,lt_max_of_lt_left ha,fun t => (hA _ (mem_range_self t)).trans
    (le_max_left _ _),?_⟩
  intro s t
  exact Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ => hw.differentiable dn x) (fun x _ =>
      (hC _ (mem_range_self x)).trans (le_max_right _ _)) convex_univ (mem_univ t) (mem_univ s)

theorem curve_perturbation {w : ℝ → E} {T : ℝ} (hT : 0 < T) (hp : Periodic w T)
    (hn : 1 ≤ n) (hw : ContDiff ℝ n w) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ z : ℝ → E, ContDiff ℝ n z →
      (∀ t, ‖z t‖ ≤ ε) → (∀ s t, ‖z s - z t‖ ≤ ε * ‖s-t‖) →
      ∃ v : ℝ ≃ₜ ℝ, (∀ t, v t = t + ⟪w t,z t⟫) ∧
        ContDiff ℝ n (⇑v) ∧ ContDiff ℝ n (⇑v.symm) := by
  obtain ⟨B,hB,bw,lw⟩ := periodic_size hT hp hn hw
  let ε := 1 / (2*B+2)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * (2*B+2) = 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,hε,?_,?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 2*B+2)).mpr
    linarith
  intro z cz bz lz
  have dn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
  refine shift_homeomorph dn (hw.inner ℝ cz)
    (a := 2*B*ε) (by positivity) (by nlinarith) ?_
  intro s t
  have eq : ⟪w s,z s⟫ - ⟪w t,z t⟫ =
      ⟪w s,z s-z t⟫ + ⟪w s-w t,z t⟫ := by rw [inner_sub_right,inner_sub_left]; ring
  rw [eq]
  calc
    _ ≤ ‖w s‖ * ‖z s-z t‖ + ‖w s-w t‖ * ‖z t‖ :=
      (norm_add_le ..).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ B * (ε * ‖s-t‖) + (B * ‖s-t‖) * ε :=
      add_le_add (mul_le_mul (bw s) (lz s t) (norm_nonneg _) hB.le)
        (mul_le_mul (lw s t) (bz t) (norm_nonneg _) (by positivity))
    _ = _ := by ring

end PeriodicSampling

/-
Primitives of real analytic functions into a real Banach space.

The real-valued argument in @kimihiro64's proof on the odd-phase problem
motivated the series calculation here. We use vector-valued coefficients
and uniqueness of primitives on a ball.
Source: https://github.com/lefttosolve2/open-math-agents/pull/275363
-/

namespace PeriodicSampling
open Set Filter Metric
open scoped NNReal ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def primitiveSeries (p : FormalMultilinearSeries ℝ ℝ E) : FormalMultilinearSeries ℝ ℝ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) ((n:ℝ)⁻¹ • p.coeff (n-1))

theorem series_succ (p : FormalMultilinearSeries ℝ ℝ E) (n : ℕ) :
    (primitiveSeries p).coeff (n+1) = ((↑(n+1:ℕ):ℝ)⁻¹) • p.coeff n := by
  simp only [FormalMultilinearSeries.coeff,primitiveSeries,ContinuousMultilinearMap.mkPiRing_apply,
    Pi.one_apply, Finset.prod_const_one, one_smul]
  rfl

open scoped ENNReal in
theorem primitive_radius {p : FormalMultilinearSeries ℝ ℝ E} {r : ℝ≥0}
    (h : (r : ℝ≥0∞) < p.radius) : (r : ℝ≥0∞) ≤ (primitiveSeries p).radius := by
  have step (n : ℕ) : ‖primitiveSeries p (n+1)‖ ≤ ‖p n‖ := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, series_succ,
      FormalMultilinearSeries.norm_apply_eq_norm_coef (p := p), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact inv_le_one_of_one_le₀ (by push_cast; exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  apply FormalMultilinearSeries.le_radius_of_summable
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le _ _ ((p.summable_norm_mul_pow h).mul_right (r:ℝ))
  · intro i
    exact mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
  intro i
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (step i) (pow_nonneg r.coe_nonneg _)) r.coe_nonneg

theorem eval_derivative (p : FormalMultilinearSeries ℝ ℝ E) (n : ℕ) (x : ℝ) :
    (primitiveSeries p).derivSeries n (fun _ => x) 1 = p n (fun _ => x) := by
  have hn : (↑(n+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff (p := p),
    smul_apply, FormalMultilinearSeries.derivSeries_coeff_one, series_succ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn]

variable [CompleteSpace E]

open scoped ENNReal in
theorem analytic_of_derivative {w P : ℝ → E}
    (hd : ∀ t, HasDerivAt P (w t) t) {t : ℝ} (hw : AnalyticAt ℝ w t) :
    AnalyticAt ℝ P t := by
  obtain ⟨p,R,h⟩ := hw
  obtain ⟨r,hr,hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  have hr' := primitive_radius (hR.trans_le h.r_le)
  let Q := fun u => (primitiveSeries p).sum (u-t)
  have ser : HasFPowerSeriesOnBall Q (primitiveSeries p) t r := by
    refine ⟨hr', hr, ?_⟩
    intro u hu
    unfold Q
    rw [add_sub_cancel_left]
    exact (primitiveSeries p).hasSum (eball_subset_eball hr' hu)
  have derivQ (u : ℝ) (hu : u ∈ eball t (r:ℝ≥0∞)) : HasDerivAt Q (w u) u := by
    have ev := (ContinuousLinearMap.apply ℝ E (1:ℝ)).hasSum (ser.fderiv.hasSum_sub hu)
    have eq : deriv Q u = w u := by
      refine HasSum.unique ?_ (h.hasSum_sub (eball_subset_eball hR.le hu))
      exact ev.congr_fun fun n => (eval_derivative p n (u-t)).symm
    rw [← eq]
    exact (ser.analyticOnNhd u hu).differentiableAt.hasDerivAt
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (eball_mem_nhds t hr)
  obtain ⟨a,ha⟩ := (isOpen_ball (x := t) (ε := ε)).exists_eq_add_of_deriv_eq
    (convex_ball t ε).isPreconnected
    (f := P) (g := Q)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    (fun u h => (derivQ u (sub h)).differentiableAt.differentiableWithinAt)
    (fun u h => (hd u).deriv.trans (derivQ u (sub h)).deriv.symm)
  have hA : AnalyticAt ℝ (fun u => Q u + a) t := ser.analyticAt.add analyticAt_const
  apply hA.congr
  filter_upwards [ball_mem_nhds t hε] with y hy
  exact (ha hy).symm

theorem primitive_smooth {w P : ℝ → E} {n : ℕ∞ω} (hn : n = ∞ ∨ n = ω)
    (hw : ContDiff ℝ n w) (hp : ∀ t, HasDerivAt P (w t) t) : ContDiff ℝ n P := by
  rcases hn with rfl | rfl
  · apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun t => (hp t).differentiableAt,
      (show deriv P = w from funext fun t => (hp t).deriv).symm ▸ hw⟩
  rw [contDiff_omega_iff_analyticOnNhd] at hw ⊢
  exact fun t ht => analytic_of_derivative hp (hw t ht)

end PeriodicSampling

/-
An exact finite cancellation principle. A primitive of the weighted
integrand also has constant polygon sums. Moving the grid one step then
leaves only the difference of the two endpoint values of the primitive.
-/

namespace PeriodicSampling
open Function Filter Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} {T : ℝ}

def orbitSum (T : ℝ) (N : ℕ) (F : ℝ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range N, F (mesh T N t j)

theorem moving_endpoint (hN : 0 < N) {F : ℝ → E}
    (h : orbitSum T N F (T/N) = orbitSum T N F 0) : F T = F 0 := by
  let g : ℕ → E := fun j => F (mesh T N 0 j)
  have e₁ : orbitSum T N F (T/N) = ∑ j ∈ Finset.range N, g (j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold g
    congr 1
    unfold mesh
    push_cast
    ring
  have e₂ : orbitSum T N F 0 = ∑ j ∈ Finset.range N, g j := rfl
  have a := Finset.sum_range_succ' g N
  rw [Finset.sum_range_succ, ← e₁, ← e₂, h] at a
  have b := add_left_cancel a
  simpa only [g, mesh_end hN, zero_add, show mesh T N 0 0 = 0 by simp [mesh]] using b

variable [NormedSpace ℝ E]

theorem orbitSum_deriv {F F' : ℝ → E} (h : ∀ t, HasDerivAt F (F' t) t)
    (T : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (orbitSum T N F) (orbitSum T N F' t) t := by
  unfold orbitSum
  apply HasDerivAt.fun_sum
  intro j _
  exact HasDerivAt.comp_add_const t ((j:ℝ)*(T/N)) (h _)

theorem weighted_endpoint {F H f : ℝ → E} {c : E} {b : ℝ → ℝ}
    (hN : 0 < N) (hf : ∀ t, HasDerivAt F (f t) t)
    (hs : ∀ t, orbitSum T N F t = c)
    (hb : Periodic b (T/N)) (hh : ∀ t, HasDerivAt H (b t • f t) t) : H T = H 0 := by
  have h₀ (t : ℝ) : orbitSum T N f t = 0 := by
    have u := orbitSum_deriv hf T N t
    rw [show orbitSum T N F = fun _ => c from funext hs] at u
    exact u.unique (hasDerivAt_const t c)
  have hd (t : ℝ) : HasDerivAt (orbitSum T N H) 0 t := by
    have h := orbitSum_deriv (F' := fun s => b s • f s) hh T N t
    have e : orbitSum T N (fun s => b s • f s) t = b t • orbitSum T N f t := by
      unfold orbitSum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hj : b (mesh T N t j) = b t := by
        simpa only [mesh, nsmul_eq_mul] using hb.nsmul j t
      simp only [hj]
    rwa [e,h₀,smul_zero] at h
  apply moving_endpoint hN
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) _ _

def prim (w : ℝ → E) (x : ℝ) := ∫ s in (0:ℝ)..x, w s

theorem prim_periodic {w : ℝ → E} (h : Continuous w) (hp : Periodic w T)
    (hi : (∫ t in (0:ℝ)..T, w t) = 0) : Periodic (prim w) T := by
  intro x
  unfold prim
  rw [hp.intervalIntegral_add_eq_add 0 x (fun a b => h.intervalIntegrable a b),
    zero_add, hi, add_zero]

variable [CompleteSpace E]

theorem prim_deriv {w : ℝ → E} (h : Continuous w) (x : ℝ) :
    HasDerivAt (prim w) (w x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem cancellation {w P : ℝ → E} (hN : 0 < N) (hw : Continuous w) (wp : Periodic w T)
    (dp : ∀ t, HasDerivAt P (w t) t) {v : ℝ → ℝ} (hv : Differentiable ℝ v)
    (vt : ∀ t, v (t+T) = v t+T) {c : E} (hc : ∀ t, orbitSum T N (P ∘ v) t = c)
    {a : ℝ → ℝ} (ha : Continuous a) (ap : Periodic a T) (hs : Periodic (a ∘ v) (T/N)) :
    (∫ t in (0:ℝ)..T, a t • w t) = 0 := by
  let u := fun s => a s • w s
  have hu : Continuous u := ha.smul hw
  have up : Periodic u T := fun t => by unfold u; rw [ap t, wp t]
  let f := fun t => deriv v t • w (v t)
  have h₁ (t : ℝ) : HasDerivAt (P ∘ v) (f t) t :=
    (dp (v t)).scomp t (hv t).hasDerivAt
  have h₂ (t : ℝ) : HasDerivAt (prim u ∘ v) ((a ∘ v) t • f t) t := by
    have h := (prim_deriv hu (v t)).scomp t (hv t).hasDerivAt
    change HasDerivAt (prim u ∘ v) (deriv v t • a (v t) • w (v t)) t at h
    rw [smul_comm (deriv v t)] at h
    exact h
  have eq := weighted_endpoint hN h₁ hc hs h₂
  change prim u (v T) = prim u (v 0) at eq
  rw [show v T = v 0 + T by simpa only [zero_add] using vt 0] at eq
  have h := up.intervalIntegral_add_eq (v 0) 0
  rw [zero_add] at h
  change (∫ t in (0:ℝ)..T, u t) = 0
  rw [← h, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := prim u) (fun x _ => prim_deriv hu x) (hu.intervalIntegrable _ _),eq,sub_self]

end PeriodicSampling

/-
For a closed curve whose derivative spans, choose a diffeomorphic
parameter so each regular polygon of sufficiently large order samples
the same centroid.
-/

namespace PeriodicSampling
open Function Filter Set
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : ℝ} {N : ℕ}

theorem avg_map (A : E →L[ℝ] E) (f : ℕ → E) (N : ℕ) :
    avg N (fun j => A (f j)) = A (avg N f) := by
  rw [avg,avg,map_smul,map_sum]

theorem fixed_centroid (hT : 0 < T) (hN : 0 < N)
    (w P : ℝ → E) (J : E ≃L[ℝ] E) (L : E)
    {z : ℝ → E} (hz : Periodic z (T/N))
    (hf : ∀ t, swept T N (correct T w P J.symm.toContinuousLinearMap L) (t,z t) = z t)
    {v : ℝ → ℝ} (hv : ∀ t, v t = t + ⟪w t,z t⟫) (t : ℝ) :
    ∑ j ∈ Finset.range N, P (v (mesh T N t j)) = (N:ℝ) • (T⁻¹ • L) := by
  let p := fun j => P (v (mesh T N t j))
  have eq (j : ℕ) :
      P (shift w (mesh T N t j,z t)) = p j := by
    have hzt : z (mesh T N t j) = z t := by
      simpa only [mesh, nsmul_eq_mul] using hz.nsmul j t
    unfold p
    rw [hv, hzt]
    rfl
  have h := hf t
  unfold swept correct at h
  simp only [eq] at h
  rw [avg_sub, avg_const hN, avg_map, avg_sub, avg_smul, avg_const hN] at h
  have h₀ : J.symm (T • avg N p - L) = 0 := by
    exact sub_eq_self.mp h
  have h₁ : T • avg N p = L := sub_eq_zero.mp (J.symm.map_eq_zero_iff.mp h₀)
  rw [← h₁, inv_smul_smul₀ hT.ne',avg,smul_inv_smul₀ (by positivity : (N:ℝ) ≠ 0)]

variable [FiniteDimensional ℝ E] {n : ℕ∞ω}

theorem polygon_centroids {w P : ℝ → E} (hT : 0 < T) (hn : 1 ≤ n)
    (hw : ContDiff ℝ n w) (hwT : Periodic w T)
    (hs : ∀ z : E, (∀ t, ⟪w t,z⟫ = 0) → z = 0)
    (hw0 : (∫ t in (0:ℝ)..T, w t) = 0)
    (hP : ContDiff ℝ n P) (hPT : Periodic P T) (dp : ∀ t, HasDerivAt P (w t) t) :
    ∀ᶠ M : ℕ in atTop, ∃ v : ℝ ≃ₜ ℝ, ContDiff ℝ n (⇑v) ∧ ContDiff ℝ n (⇑v.symm) ∧
      (∀ t, v (t+T) = v t + T) ∧
      (∀ t, ∑ j ∈ Finset.range M, P (v (mesh T M t j)) =
        (M:ℝ) • (T⁻¹ • ∫ u in (0:ℝ)..T, P u)) := by
  have dn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
  obtain ⟨J,hJ⟩ := frame_isomorphism hT hwT hw.continuous hs
  obtain ⟨ε,hε,hε1,pert⟩ := curve_perturbation hT hwT hn hw
  let L := ∫ u in (0:ℝ)..T, P u
  let A := J.symm.toContinuousLinearMap
  have h := small_periodic_graph dn hT (correct_smooth hw hP A L)
    (correct_per hwT hPT A L) (correct_zero hP.continuous A w)
    (correct_derivative_zero dn hw hP dp hw0 hJ L) hε hε hε1
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with M hu hM
  obtain ⟨z,cz,pz,bz,lz,fz⟩ := hu
  obtain ⟨v,ev,cv,ci⟩ := pert z cz bz lz
  refine ⟨v,cv,ci,?_,fixed_centroid hT hM w P J L pz fz ev⟩
  intro t
  have zT : z (t+T) = z t := by
    have hm : (M:ℝ) ≠ 0 := by positivity
    simpa only [nsmul_eq_mul,mul_div_cancel₀ _ hm] using pz.nsmul M t
  rw [ev,ev,hwT t,zT,add_right_comm]

end PeriodicSampling

/-
The simultaneous cancellation theorem for an arbitrary continuous period
test after reparametrization. In particular the weight may vanish and
need not have constant length. No spanning assumption remains.
-/

namespace PeriodicSampling
open Function Set Filter
open scoped RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ∞ω} {T : ℝ} {w : ℝ → E}

theorem full_span_balance (hn : n = ∞ ∨ n = ω) (hT : 0 < T)
    (hw : ContDiff ℝ n w) (hp : Periodic w T)
    (hz : (∫ t in (0:ℝ)..T, w t) = 0)
    (hspan : ∀ z : E, (∀ t, ⟪w t,z⟫ = 0) → z = 0) :
    ∀ᶠ N : ℕ in atTop, ∃ v : ℝ ≃ₜ ℝ, ContDiff ℝ n (⇑v) ∧ ContDiff ℝ n (⇑v.symm) ∧
      (∀ t, v (t+T) = v t + T) ∧
      ∀ a : ℝ → ℝ, Continuous a → Periodic a T → Periodic (a ∘ v) (T/N) →
        (∫ t in (0:ℝ)..T, a t • w t) = 0 := by
  have h₁ : 1 ≤ n := by rcases hn with rfl|rfl <;> simp
  have dp := prim_deriv hw.continuous
  have cs := polygon_centroids hT h₁ hw hp hspan hz
    (primitive_smooth hn hw dp) (prim_periodic hw.continuous hp hz) dp
  filter_upwards [eventually_gt_atTop (0:ℕ),cs] with N hN h
  obtain ⟨v,cv,ci,vt,hc⟩ := h
  refine ⟨v,cv,ci,vt,?_⟩
  intro a ha ht hper
  have dn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) h₁)
  exact cancellation hN hw.continuous hp dp (cv.differentiable dn) vt hc ha ht hper

theorem vector_balance (hn : n = ∞ ∨ n = ω) (hT : 0 < T)
    (hw : ContDiff ℝ n w) (hp : Periodic w T)
    (hz : (∫ t in (0:ℝ)..T, w t) = 0) :
    ∀ᶠ N : ℕ in atTop, ∃ v : ℝ ≃ₜ ℝ, ContDiff ℝ n (⇑v) ∧ ContDiff ℝ n (⇑v.symm) ∧
      (∀ t, v (t+T) = v t + T) ∧
      ∀ a : ℝ → ℝ, Continuous a → Periodic a T → Periodic (a ∘ v) (T/N) →
        (∫ t in (0:ℝ)..T, a t • w t) = 0 := by
  let S := Submodule.span ℝ (range w)
  let u : ℝ → S := fun t => ⟨w t, Submodule.subset_span (mem_range_self t)⟩
  have eq : u = S.orthogonalProjectionOnto ∘ w := by
    funext t
    exact (S.orthogonalProjectionOnto_mem_subspace_eq_self (u t)).symm
  have hu : ContDiff ℝ n u := eq.symm ▸ (S.orthogonalProjectionOnto.contDiff.comp hw)
  have up : Periodic u T := fun t => Subtype.ext (hp t)
  have h₀ : (∫ t in (0:ℝ)..T, u t) = 0 := by
    apply S.subtype_injective
    change S.subtypeL (∫ t in (0:ℝ)..T, u t) = S.subtypeL 0
    rw [← S.subtypeL.intervalIntegral_comp_comm (hu.continuous.intervalIntegrable _ _), map_zero]
    exact hz
  have span (z : S) (h : ∀ t, ⟪u t,z⟫ = 0) : z = 0 := by
    let L := innerSL ℝ (z:E)
    have hs : S ≤ LinearMap.ker L.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨t,rfl⟩
      change ⟪(z:E),w t⟫ = 0
      rw [real_inner_comm (w t) (z:E)]
      exact h t
    have h' : ⟪(z:E),(z:E)⟫ = 0 := hs z.property
    exact Subtype.ext (inner_self_eq_zero.mp h')
  filter_upwards [full_span_balance hn hT hu up h₀ span] with N h
  obtain ⟨v,cv,ci,vt,ha⟩ := h
  refine ⟨v,cv,ci,vt,?_⟩
  intro a ac ap av
  have hc : Continuous (fun t => a t • u t) := ac.smul hu.continuous
  have he := congrArg S.subtypeL (ha a ac ap av)
  rw [← S.subtypeL.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),map_zero] at he
  exact he

end PeriodicSampling

/-
For every periodic vector weight with zero average there is a single
nonconstant function annihilating all continuous scalar tests.
-/

namespace PeriodicSampling
open Function Filter
open scoped ContDiff Topology Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ∞ω} {T : ℝ} {w : ℝ → E}

theorem all_tests (hn : n = ∞ ∨ n = ω) (hT : 0 < T)
    (hw : ContDiff ℝ n w) (hp : Periodic w T) (hz : (∫ t in (0:ℝ)..T, w t) = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ Periodic f T ∧ (∃ s t, f s ≠ f t) ∧
      ∀ ψ : ℝ → ℝ, Continuous ψ → (∫ t in (0:ℝ)..T, ψ (f t) • w t) = 0 := by
  obtain ⟨N,hN,v,_cv,ci,vt,kill⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (vector_balance hn hT hw hp hz)).exists
  let c := 2*π*(N:ℝ)/T
  have hc : 0 < c := by unfold c; positivity
  let f := fun t => Real.cos (c * v.symm t)
  have cf : ContDiff ℝ n f := (contDiff_const.mul ci).cos
  have per : Periodic (f ∘ v) (T/N) := by
    intro t
    have hc' : c * (T/N) = 2*π := by unfold c; field_simp
    simp only [comp_apply,f,Homeomorph.symm_apply_apply,mul_add,hc',Real.cos_add_two_pi]
  have pf : Periodic f T := by
    intro s
    obtain ⟨t,rfl⟩ := v.surjective s
    rw [← vt t]
    have hm : (N:ℝ) ≠ 0 := by positivity
    simpa only [comp_apply,nsmul_eq_mul,mul_div_cancel₀ _ hm] using per.nsmul N t
  refine ⟨f,cf,pf,⟨v 0,v (π/c),?_⟩,?_⟩
  · simp only [f, Homeomorph.symm_apply_apply,mul_zero,Real.cos_zero,
      mul_div_cancel₀ _ hc.ne', Real.cos_pi]
    norm_num
  · intro ψ hψ
    exact kill (ψ ∘ f) (hψ.comp cf.continuous) (pf.comp ψ) (per.comp ψ)

end PeriodicSampling

open scoped ContDiff
open Function

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro n hn θ hθ ht
  constructor
  · intro h
    let w := fun t => Complex.exp ((θ t : ℂ) * Complex.I)
    have hw : ContDiff ℝ n w :=
      ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp
    have hp : Periodic w (2 * Real.pi) := fun t => by unfold w; rw [ht t]
    obtain ⟨f,cf,pf,nf,kill⟩ := PeriodicSampling.all_tests hn
      (by positivity : (0:ℝ) < 2 * Real.pi) hw hp h
    refine ⟨f,cf,pf,nf,?_⟩
    intro m
    have he := kill (fun x => Real.cos ((m:ℝ)*x))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    simpa only [w,Complex.real_smul,mul_comm (Complex.exp _)] using he
  · rintro ⟨f,_,_,_,h⟩
    simpa using h 0
