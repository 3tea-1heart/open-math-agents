import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual

section

/-!
# A global weak Poisson solution in normalized projective charts

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I first prove a graph estimate on smooth test functions. A spectral
gap controls each test modulo constants by the L² norm of its weak
Laplacian. Hahn–Banach and the Riesz representation theorem produce
one L² function and one constant for all test pairs at once.

I obtain the gap locally by integrating derivatives along the first
half of a segment in a convex domain. Interchanging the endpoints
gives the other half. Only dilations between one half and one occur.
On overlapping regions I estimate the difference of the two constants
using the positive measure of the overlap. Connectedness propagates
the estimate, and compactness gives a finite bound.

For the geometric realization I use the imaginary part of the trace
form and the projector formula for the complex structure. I prove the
Gram change formula, glue the local volume measures by the area
formula, and define the energy with the inverse Gram matrix. Smooth
extensions of compactly supported tests and two local computations of
the energy give exactly the required weak equation.

Finally, on normalized charts I differentiate the determinant at one
by its permutation expansion. The remaining column identity follows
from the vanishing trace of three tangent matrices, symmetry of second
derivatives and the pairing of real and imaginary axes. The proof keeps
the two orders of matrix indices distinct.

Chart and compactness arguments build on my previous work drawing on
@AnilAlapati, @matthewalbert-tech, @tharunekam and @Baseball6438.
See also the in-file attribution and these commits.

https://github.com/William7743/open-math-agents/commit/4b9e86c6436c51a718db8deb9904d7d83b7ded88
https://github.com/William7743/open-math-agents/commit/5d8f31486168b28a5edd91dea5043737071f251a
https://github.com/William7743/open-math-agents/commit/12de75454bda9c97a6ec2555e43a7d1bade112bb
https://github.com/William7743/open-math-agents/commit/80c1555f9af54b174cde9278117ec695fb5267e3
https://github.com/William7743/open-math-agents/commit/ee23675c74bf07b569d2043868217a5348c0ac97
-/

end

section

section

/-
The following complex regularity theorem is taken from my proof of
wp-hodge-conjecture.R2.H1.R2.H2.R1.H2 in the same batch.
-/

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}
lemma line_shift (v : E) (hv : ‖v‖ ≤ 1) {t : ℂ}
    (ht : t ∈ closedBall (0:ℂ) r) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_closedBall,dist_zero_right] at ht
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht

lemma line_deriv (v : E) (t : ℂ)
    (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + t • v) v) t := by
  have a : HasDerivAt (fun z : ℂ => x + z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma cauchy_apply (pr : 0 < r)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x v‖ ≤ M/r := by
  let g := fun t : ℂ => f (x + t • v)
  have dg (t : ℂ) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ g t :=
    (line_deriv v t (df _ (line_shift v hv ht))).differentiableAt
  have de : deriv g 0 = fderiv ℂ f x v := by
    have e := (line_deriv v 0 (df _ (line_shift v hv (mem_closedBall_self pr.le)))).deriv
    exact e.trans (by rw [zero_smul,add_zero])
  rw [← de]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr ⟨?_,?_⟩ ?_
  · exact fun t ht => (dg t (ball_subset_closedBall ht)).differentiableWithinAt
  · exact fun t ht => (dg t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt
  · exact fun t ht => bound _ (line_shift v hv (sphere_subset_closedBall ht))

lemma cauchy_operator (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r :=
  ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
    (fun v hv => cauchy_apply pr df bound v hv.le)

omit [NormedSpace ℂ E] in
lemma inner_ball {y : E} (hy : y ∈ ball x r) :
    closedBall y r ⊆ ball x (2*r) := by
  intro w hw
  rw [mem_closedBall] at hw
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle w y x]

lemma cauchy_difference (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    (dg : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ g y)
    (bound : ∀ y ∈ ball x (2*r), dist (f y) (g y) ≤ M)
    {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ g y) ≤ M/r := by
  have sub := inner_ball hy
  have hm := sub (mem_closedBall_self pr.le)
  rw [dist_eq_norm,← fderiv_fun_sub (df y hm) (dg y hm)]
  apply cauchy_operator pr pm
  · exact fun z hz => (df z (sub hz)).sub (dg z (sub hz))
  · intro z hz
    rw [← dist_eq_norm]
    exact bound z (sub hz)

lemma uniform_holomorphic [CompleteSpace F] {a : ℕ → E → F}
    (pr : 0 < r) (da : ∀ n, ∀ y ∈ ball x (2*r), DifferentiableAt ℂ (a n) y)
    (lim : TendstoUniformlyOn a f atTop (ball x (2*r))) :
    DifferentiableAt ℂ f x := by
  let d := fun n => fderiv ℂ (a n)
  have cu : UniformCauchySeqOn d atTop (ball x r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have e : 0 < (ε/2)*r := mul_pos (half_pos hε) pr
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp lim.uniformCauchySeqOn _ e
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have h := cauchy_difference pr e.le (da i) (da j)
      (fun z hz => (hN i hi j hj z hz).le) hy
    rw [mul_div_cancel_right₀ _ pr.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  choose! D hD using fun y (hy : y ∈ ball x r) =>
    cauchy_map_iff_exists_tendsto.mp (cu.cauchy_map hy)
  have dd := cu.tendstoUniformlyOn_of_tendsto hD
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball dd
    (fun n z hz => (da n z (sub hz)).hasFDerivAt)
    (fun z hz => lim.tendsto_at (sub hz)) (mem_ball_self pr)).differentiableAt

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma shift_deriv (df : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun t => f (t+x)) (fderiv ℂ f x) (0:E) := by
  have d : HasFDerivAt f (fderiv ℂ f x) ((0:E)+x) := by rw [zero_add]; exact df.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using d.comp 0 ((hasFDerivAt_id _).add_const x)

lemma shift_difference (pr : 0 < r)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K f (ball x (2*r))) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f z) ≤ ((K:ℝ)/r) * dist y z := by
  have plus {a : E} (ha : a ∈ ball x r) {v : E} (hv : v ∈ closedBall (0:E) r) :
      v+a ∈ ball x (2*r) := by
    apply inner_ball ha
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hv
  have ny := plus hy (mem_closedBall_self pr.le)
  have nz := plus hz (mem_closedBall_self pr.le)
  rw [zero_add] at ny nz
  let h := fun v => f (v+y) - f (v+z)
  have e : fderiv ℂ h 0 = fderiv ℂ f y - fderiv ℂ f z :=
    ((shift_deriv (df y ny)).sub (shift_deriv (df z nz))).fderiv
  rw [dist_eq_norm (fderiv ℂ f y),← e,div_mul_eq_mul_div]
  refine cauchy_operator pr (by positivity) ?_ ?_
  · intro v hv
    exact ((df _ (plus hy hv)).comp v (differentiableAt_id.add_const y)).sub
      ((df _ (plus hz hv)).comp v (differentiableAt_id.add_const z))
  · intro v hv
    have p := lip.dist_le_mul _ (plus hy hv) _ (plus hz hv)
    rw [dist_eq_norm (v+y),add_sub_add_left_eq_sub,← dist_eq_norm,dist_eq_norm (f _)] at p
    exact p

lemma on_small_ball (hs : s ∈ 𝓝 x) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∃ r > (0:ℝ), ball x r ⊆ s ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ f) (ball x r) := by
  have cx := (df x (mem_of_mem_nhds hs)).continuousAt
  let M := ‖f x‖ + 1
  have pm : 0 < M := by unfold M; positivity
  have near : ∀ᶠ y in 𝓝 x, ‖f y‖ < M := cx.norm.eventually
    (gt_mem_nhds (show ‖f x‖ < M by unfold M; linarith))
  obtain ⟨a,pa,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hs near)
  let r := a/4
  have pr : 0 < r := by unfold r; positivity
  have big : ball x (2*(2*r)) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have med : ball x (2*r) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have d : ∀ z ∈ ball x (2*r), DifferentiableAt ℂ f z := fun z hz => df z (g (med hz)).1
  let K : ℝ≥0 := ⟨M/(2*r),by positivity⟩
  have lip : LipschitzOnWith K f (ball x (2*r)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le d ?_
    intro y hy
    have b := (inner_ball hy).trans big
    change ‖fderiv ℂ f y‖ ≤ M/(2*r)
    exact cauchy_operator (by positivity) pm.le (fun z hz => df z (g (b hz)).1)
      (fun z hz => (g (b hz)).2.le)
  refine ⟨r,pr,fun _ h => (g (ball_subset_ball (show r ≤ a by unfold r; linarith) h)).1,
    ⟨(K:ℝ)/r,by positivity⟩,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ h _ i => shift_difference pr d lip h i

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma step_error (df : ∀ y ∈ ball x r, DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x r))
    (y : E) (hy : y ∈ ball x r) (v : E) (t : ℂ)
    (ht : t ≠ 0) (hz : y + t • v ∈ ball x r) :
    dist (fderiv ℂ f y v) (t⁻¹ • (f (y + t • v)-f y)) ≤ (K:ℝ)*‖v‖^2*‖t‖ := by
  let z := y+t • v
  have sub : segment ℝ y z ⊆ ball x r := (convex_ball _ _).segment_subset hy hz
  have rem : ‖f z-f y-fderiv ℂ f y (z-y)‖ ≤ (K:ℝ)*‖z-y‖*‖z-y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => df u (sub h)) ?_ (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    intro u h
    have b := lip.dist_le_mul u (sub h) y hy
    rw [dist_eq_norm,dist_eq_norm] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hs : segment ℝ y z ⊆ closedBall y ‖z-y‖ :=
      (convex_closedBall y _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall,dist_eq_norm])
    simpa only [mem_closedBall,dist_eq_norm] using hs h
  have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e : z - y = t • v := add_sub_cancel_left _ _
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (f z-f y)-fderiv ℂ f y v‖ ≤ _
  rw [show t⁻¹ • (f z-f y)-fderiv ℂ f y v =
      t⁻¹ • (f z-f y-fderiv ℂ f y (z-y)) by rw [e,map_smul,smul_sub _ (f z-f y),inv_smul_smul₀ ht],
      norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [e,norm_smul]
  exact le_of_eq (by field_simp)

lemma partial_uniform (pr : 0 < r) (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x (2*r))) (v : E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → F, (∀ y ∈ ball x r, DifferentiableAt ℂ g y) ∧
      ∀ y ∈ ball x r, dist (fderiv ℂ f y v) (g y) < ε := by
  obtain ⟨a,pa,ha⟩ := exists_pos_mul_lt (lt_min hε pr) ((K:ℝ)*‖v‖^2+‖v‖)
  rw [add_mul,lt_min_iff] at ha
  let t := (a:ℂ)
  have ne : t ≠ 0 := by unfold t; exact_mod_cast pa.ne'
  have st (y : E) (hy : y ∈ ball x r) : y+t • v ∈ ball x (2*r) := by
    apply inner_ball hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ (K:ℝ)*‖v‖^2*a by positivity]
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  refine ⟨fun y => t⁻¹ • (f (y+t • v)-f y),?_,?_⟩
  · intro y hy
    exact (((df _ (st _ hy)).comp y (differentiableAt_id.add_const _)).sub
      (df y (sub hy))).const_smul _
  · intro y hy
    apply (step_error df lip y (sub hy) v t ne (st y hy)).trans_lt
    rw [show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ ‖v‖*a by positivity]

lemma partial_holomorphic [CompleteSpace F] (hs : s ∈ 𝓝 x)
    (df : ∀ y ∈ s, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨b,pb,bsub,K,lip⟩ := on_small_ball hs df
  let r := b/4
  have pr : 0 < r := by unfold r; positivity
  have e : 2*(2*r)=b := by unfold r; ring
  rw [← e] at bsub lip
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a da ba using fun n => partial_uniform (by positivity : 0 < 2*r)
    (fun y hy => df y (bsub hy)) lip v (ε n) (pos n)
  refine uniform_holomorphic pr da (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro δ hδ
  exact (lim.eventually (gt_mem_nhds hδ)).mono fun n hn y hy => (ba n y hy).trans hn

end ComplexLocal
end

end

section

open scoped ContDiff
open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

variable [FiniteDimensional ℂ E] [CompleteSpace F]

lemma fderiv_holomorphic (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let mk := fun i => ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have eq : fderiv ℂ f = fun y => ∑ i, mk i (fderiv ℂ f y (b i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv ℂ f y v = ∑ i, b.repr v i • fderiv ℂ f y (b i)
    simpa only [map_sum, map_smul] using congrArg (fderiv ℂ f y) (b.sum_repr v).symm
  rw [eq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mk i).differentiableAt.comp x (partial_holomorphic (hs.mem_nhds hx)
    (fun y hy => (df y hy).differentiableAt (hs.mem_nhds hy)) (b i))

theorem smooth (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.mpr df.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨df, by simp, ih (fderiv_holomorphic hs df)⟩

end ComplexLocal
end

end

end
section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

abbrev Ax (n : ℕ) := Fin (n+1)
abbrev Vec (n : ℕ) := Ax n → ℂ
abbrev Hil (n : ℕ) := EuclideanSpace ℂ (Ax n)
def mass (z : Vec n) : ℝ := ∑ i, Complex.normSq (z i)

lemma mass_pos {z : Vec n} (nz : z ≠ 0) : 0 < mass z := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

lemma mass_eq (z : Vec n) : (mass z : ℂ) = ∑ j, z j * star (z j) := by
  simp [mass,Complex.mul_conj]

lemma proj (z : Vec n) (i j : Ax n) : projPt z (i,j) = z i * star (z j) / (mass z:ℂ) := by
  rw [mass_eq]
  rfl

def action (P : HSpace n) (z : Vec n) : Vec n := fun i => ∑ j, P (i,j) * z j

def SelfAdj (U : HSpace n) : Prop := ∀ i j, star (U (i,j)) = U (j,i)

lemma projector (z : Vec n) : SelfAdj (projPt z) := by
  intro i j
  rw [proj,proj,star_div₀,star_mul,star_star,Complex.star_def,Complex.conj_ofReal]

lemma fixed {z : Vec n} (nz : z ≠ 0) : action (projPt z) z = z := by
  have ne : (mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos nz).ne'
  funext i
  have e : ∑ j, projPt z (i,j) * z j =
      (z i / (mass z:ℂ)) * ∑ j, z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [proj]
    ring
  exact e.trans (by rw [← mass_eq,div_mul_cancel₀ _ ne])

lemma project_pair {z : Vec n} (nz : z ≠ 0) (i j : Ax n) :
    ∑ k, projPt z (i,k) * projPt z (k,j) = projPt z (i,j) := by
  have e (k) : projPt z (i,k) * projPt z (k,j) =
      projPt z (i,k) * z k * (star (z j) / (mass z:ℂ)) := by rw [proj z k j]; ring
  simp_rw [e]
  rw [← Finset.sum_mul,show ∑ k, projPt z (i,k) * z k = z i from congrFun (fixed nz) i,
    proj,mul_div_assoc]

lemma trace_prod (z : Vec n) {U : HSpace n} (hu : SelfAdj U) (V : HSpace n) :
    (∑ i, ∑ j, ∑ k, projPt z (i,j) * (U (j,k) * V (k,i))) =
    (∑ k, action V z k * star (action U z k)) / (mass z : ℂ) := by
  rw [Finset.sum_div]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [action,action,star_sum,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proj,star_mul,hu k j]
  ring

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def plot (g : HChartSpace d → Vec n) := fun t => projPt (g t)

lemma smooth_at (h : HolLiftInto X U g) (ht : t ∈ U) : DifferentiableAt ℝ (plot g) t := by
  have dg := ((h.2.1 t ht).differentiableAt (h.1.mem_nhds ht)).restrictScalars ℝ
  have coord := differentiableAt_pi.mp dg
  have bar (i : Ax n) : DifferentiableAt ℝ (fun v => star (g v i)) t :=
    Complex.conjCLE.differentiableAt.comp t (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  have ne : ∑ i, g t i * star (g t i) ≠ 0 := by
    rw [← mass_eq]
    exact Complex.ofReal_ne_zero.mpr (mass_pos (h.2.2 t ht).1).ne'
  simp only [plot,projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum
    (u:=Finset.univ) (A:=fun i u => g u i * star (g u i))
    (fun i _ => (coord i).mul (bar i))).inv ne)

lemma diff_self (dg : DifferentiableAt ℝ (plot g) t) (v : HChartSpace d) :
    SelfAdj (fderiv ℝ (plot g) t v) := by
  intro i j
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  have f : HasFDerivAt (fun y => star (plot g y (i,j)))
      (Complex.conjCLE.toContinuousLinearMap.comp (b i j)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t (e i j)
  have eq : (fun y => star (plot g y (i,j))) = fun y => plot g y (j,i) :=
    funext fun y => projector (g y) i j
  rw [eq] at f
  exact DFunLike.congr_fun (f.unique (e j i)) v

lemma tangent (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) (i j : Ax n) :
    let P := plot g t
    let V := fderiv ℝ (plot g) t v
    (∑ k, P (i,k) * V (k,j)) + (∑ k, P (k,j) * V (i,k)) = V (i,j) := by
  have dg := smooth_at h ht
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  have f := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k : Ax n => (fun y => plot g y (i,k)) * (fun y => plot g y (k,j)))
    (A':=fun k => (plot g t (i,k)) • b k j + (plot g t (k,j)) • b i k)
    (fun k _ => (e i k).mul (e k j))
  have eq : (fun y => plot g y (i,j)) =ᶠ[𝓝 t]
      fun y => ∑ k, ((fun y => plot g y (i,k)) * (fun y => plot g y (k,j))) y := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    exact (project_pair (h.2.2 y hy).1 i j).symm
  have q := DFunLike.congr_fun ((f.congr_of_eventuallyEq eq).unique (e i j)) v
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib] at q
  exact q

lemma line_diff (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    action (fderiv ℝ (plot g) t v) (g t) =
      fderiv ℂ g t v - action (plot g t) (fderiv ℂ g t v) := by
  have ds := smooth_at h ht
  have dc := (h.2.1 t ht).differentiableAt (h.1.mem_nhds ht)
  have dg := dc.restrictScalars ℝ
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  let p (j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj j).comp (fderiv ℝ g t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t ds.hasFDerivAt
  have l (j : Ax n) : HasFDerivAt (fun y => g y j) (p j) t :=
    (ContinuousLinearMap.proj j : Vec n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  funext i
  have f := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k : Ax n => (fun y => plot g y (i,k)) * (fun y => g y k))
    (A':=fun k => (plot g t (i,k)) • p k + (g t k) • b i k)
    (fun k _ => (e i k).mul (l k))
  have eq : (fun y => g y i) =ᶠ[𝓝 t]
      fun y => ∑ k, ((fun y => plot g y (i,k)) * (fun y => g y k)) y := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    exact congrFun (fixed (h.2.2 y hy).1).symm i
  have q := DFunLike.congr_fun ((f.congr_of_eventuallyEq eq).unique (l i)) v
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,p,b,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,dc.fderiv_restrictScalars ℝ] at q
  rw [Pi.sub_apply,eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ q
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end
end ProjectiveFrame

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def removeLine (P : HSpace n) : Vec n →ₗ[ℂ] Vec n where
  toFun w := w - action P w
  map_add' u v := by
    funext i
    simp only [action,Pi.sub_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    funext i
    simp only [action,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,
      Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

def horizontal (g : HChartSpace d → Vec n) (t : HChartSpace d) :
    HChartSpace d →ₗ[ℂ] Vec n :=
  (removeLine (plot g t)).comp (fderiv ℂ g t).toLinearMap

lemma horizontal_eq (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    action (fderiv ℝ (plot g) t v) (g t) = horizontal g t v := line_diff h ht v

lemma plot_smooth (h : HolLiftInto X U g) (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plot g) x := by
  have glass : ContDiffAt ℝ ∞ g x :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hx)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [plot,projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (by rw [←mass_eq]; exact Complex.ofReal_ne_zero.mpr (mass_pos (h.2.2 x hx).1).ne'))
def right (P V : HSpace n) (i j : Ax n) := ∑ k, P (k,j) * V (i,k)

lemma right_eq (V : HSpace n) (z : Vec n) (i j : Ax n) :
    right (projPt z) V i j = action V z i * (star (z j) / (mass z : ℂ)) := by
  unfold right action
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by rw [proj]; ring)

lemma right_rotates (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d)
    (i j : Ax n) :
    right (plot g t) (fderiv ℝ (plot g) t (Complex.I • v)) i j =
      Complex.I * right (plot g t) (fderiv ℝ (plot g) t v) i j := by
  change right (projPt (g t)) _ i j = _ * right (projPt (g t)) _ i j
  rw [right_eq,right_eq,horizontal_eq h ht,horizontal_eq h ht,map_smul,
    Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma joined (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) (i j : Ax n) :
    let V := fderiv ℝ (plot g) t v
    star (right (plot g t) V j i) + right (plot g t) V i j = V (i,j) := by
  let V := fderiv ℝ (plot g) t v
  have eq : star (right (plot g t) V j i) = ∑ k, plot g t (i,k) * V (k,j) := by
    rw [right,star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have pv := diff_self (smooth_at h ht) v j k
    change star (V (j,k)) = V (k,j) at pv
    have pp := projector (g t) k i
    change star (plot g t (k,i)) = plot g t (i,k) at pp
    rw [star_mul,pv,pp,mul_comm]
  change star (right (plot g t) V j i) + _ = _
  rw [eq]
  exact tangent h ht _ _ _

def turnAux (P V : HSpace n) : HSpace n := fun ij =>
  Complex.I * (right P V ij.1 ij.2 - star (right P V ij.2 ij.1))

lemma turned (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    turnAux (plot g t) (fderiv ℝ (plot g) t v) = fderiv ℝ (plot g) t (Complex.I • v) := by
  funext ij
  rw [←joined h ht (Complex.I • v) ij.1 ij.2,right_rotates h ht,right_rotates h ht]
  simp only [turnAux,star_mul,Complex.star_def,Complex.conj_I]
  ring
end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

def turn (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun P := LinearMap.toContinuousLinearMap {
      toFun V := turnAux P V
      map_add' U V := by
        funext ij
        simp only [turnAux,right,Pi.add_apply,mul_add,Finset.sum_add_distrib,star_add]
        ring
      map_smul' c U := by
        funext ij
        simp only [turnAux,right,Pi.smul_apply,Complex.real_smul,RingHom.id_apply]
        simp_rw [mul_left_comm (P _) (c:ℂ) _,←Finset.mul_sum,star_mul,
          Complex.star_def,Complex.conj_ofReal]
        ring }
    map_add' P Q := by
      ext V ij
      change turnAux (P+Q) V ij = turnAux P V ij + turnAux Q V ij
      simp only [turnAux,right,Pi.add_apply,add_mul,Finset.sum_add_distrib,star_add]
      ring
    map_smul' c P := by
      ext V ij
      change turnAux (c • P) V ij = c • turnAux P V ij
      simp only [turnAux,right,Pi.smul_apply,Complex.real_smul,mul_assoc,
        ←Finset.mul_sum,star_mul,Complex.star_def,Complex.conj_ofReal]
      ring }

theorem rotation_field : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro n d X _ _
  refine ⟨turn n,(turn n).contDiff,?_⟩
  intro U g h t ht
  exact ⟨plot_smooth h t ht, fun v => turned h ht v⟩

end
end ProjectiveFrame

end

section

section

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
namespace FiberPiece
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)


end FiberPiece

end
section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace LocalPotential
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Set E} {x : E} {n d j : ℕ}

/- Smooth extension of any germ given by an open set of smooth points. -/
omit [FiniteDimensional ℝ F] in
lemma smooth_germ {p : E → F} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) :
    ∃ P : E → F, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 x] p := by
  obtain ⟨f,sf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (show {y | ContDiffAt ℝ ∞ p y} ∈ 𝓝 x from h)
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have bz : b 0 = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq,b])
  let P (y : E) := b (f y) • p y
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact (b.contDiff.contDiffAt.comp y df.contDiffAt).smul (sf hy)
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change f z = 0 at hz
      simp [P,hz,bz]
  · have hb : ∀ᶠ y in 𝓝 x, f y ∈ Metric.closedBall 1 b.rIn :=
      df.continuous.continuousAt.preimage_mem_nhds (by rw [fx]; exact Metric.closedBall_mem_nhds _ b.rIn_pos)
    filter_upwards [hb] with y hy
    simp [P,b.one_of_mem_closedBall hy]

/-- A smooth ambient extension of the inverse of an embedded parametrization. -/
lemma inverse_germ {U : Set F} {V : Set E} {p : F → E} {q : E → F} {u : F}
    (op : IsOpen U) (sm : ∀ v ∈ U, ContDiffAt ℝ ∞ p v) (hu : u ∈ U)
    (ov : IsOpen V) (img : p '' U = X ∩ V)
    (cq : ContinuousOn q (X ∩ V)) (left : ∀ v ∈ U, q (p v) = v)
    (reg : Injective (fderiv ℝ p u)) :
    ∃ Q : E → F, ContDiff ℝ ∞ Q ∧ ∀ᶠ y in 𝓝 (p u), y ∈ X → Q y = q y := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P := fderiv ℝ p u
  obtain ⟨l,hl⟩ := P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr reg)
  let L : E →L[ℝ] F := l.toContinuousLinearMap
  let f := L ∘ p
  have smooth (v) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    L.contDiff.contDiffAt.comp v (sm v hv)
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u := by
    have eq : L.comp P = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      ext x
      exact DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp u ((sm _ hu).differentiableAt (by simp)).hasFDerivAt
  let e := (smooth _ hu).toOpenPartialHomeomorph f d (by simp)
  have src : u ∈ e.source := (smooth _ hu).mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt : L (p u) ∈ e.target := e.map_source src
  have inv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v).IsInvertible := by
    exact ((smooth _ hu).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ F,d.fderiv.symm⟩)
  have te : Tendsto (e.symm ∘ L) (𝓝 (p u)) (𝓝 u) := by
    have z : e.symm (L (p u)) = u := e.left_inv src
    conv_rhs => rw [← z]
    exact (e.symm.continuousAt tgt).tendsto.comp L.continuous.continuousAt
  have hu' : p u ∈ X ∩ V := img ▸ mem_image_of_mem p hu
  have within : ∀ᶠ y in 𝓝 (p u), y ∈ X ∩ V → q y ∈ e.source := by
    rw [← eventually_nhdsWithin_iff]
    exact (cq (p u) hu').preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (by rwa [left _ hu]))
  have aux : ∀ᶠ y in 𝓝 (p u), ContDiffAt ℝ ∞ (e.symm ∘ L) y ∧ (y ∈ X → e.symm (L y) = q y) := by
    filter_upwards [te.eventually (inter_mem (op.mem_nhds hu) inv), within,
      L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tgt),
      ov.mem_nhds hu'.2] with y hy wy ty vy
    have hv : e.symm (L y) ∈ U := hy.1
    obtain ⟨A,hA⟩ : (fderiv ℝ f (e.symm (L y))).IsInvertible := hy.2
    have di : HasFDerivAt f (A : F →L[ℝ] F) (e.symm (L y)) := by
      rw [hA]
      exact ((smooth _ hv).differentiableAt (by simp)).hasFDerivAt
    have de : ContDiffAt ℝ ∞ e.symm (L y) := e.contDiffAt_symm ty di (smooth _ hv)
    refine ⟨de.comp y L.contDiff.contDiffAt,?_⟩
    · intro xy
      have h := wy ⟨xy,vy⟩
      obtain ⟨v,hv',rfl⟩ := (show y ∈ p '' U by rw [img];exact ⟨xy,vy⟩)
      rw [left _ hv'] at h
      rw [left _ hv']
      exact e.left_inv h
  obtain ⟨Q,sQ,eq⟩ := smooth_germ (aux.mono fun _ h => h.1)
  refine ⟨Q,sQ,?_⟩
  filter_upwards [aux,eq] with y hy ey hx
  exact ey.trans (hy.2 hx)

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture FiberPiece
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}

def plot (g : HChartSpace d → (Fin (n+1) → ℂ)) (x : HChartSpace d) := projPt (g x)

lemma plot_smooth (h : HolLiftInto X U g) (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plot g) x := by
  have glass : ContDiffAt ℝ ∞ g x :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hx)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [plot,projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' (h.2.2 x hx).1))

/-- Smooth global functions in both directions, inverse on the local patch.
The forward function agrees there with a holomorphic homogeneous lift. -/
structure Chart (X : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  P : HChartSpace d → HSpace n
  Q : HSpace n → HChartSpace d
  sm : ContDiff ℝ ∞ P
  sq : ContDiff ℝ ∞ Q
  hol : HolLiftInto X U g
  op : IsOpen V
  rep : ∀ u ∈ U, P u = plot g u
  into : ∀ u ∈ U, P u ∈ V
  left : ∀ u ∈ U, Q (P u) = u
  right : ∀ y ∈ X ∩ V, Q y ∈ U ∧ P (Q y) = y
  reg : ∀ u ∈ U, Injective (fderiv ℝ (plot g) u)

theorem charts (hx : SmoothProj n d X) (x : HSpace n) (mx : x ∈ X) :
    ∃ C : Chart X d, x ∈ C.V := by
  obtain ⟨U,V,g,q,h,ov,xv,img,cq,left,reg⟩ := hx.2.2 x mx
  change plot g '' U = X ∩ V at img
  obtain ⟨u,hu,ex⟩ := (show x ∈ plot g '' U by rw [img]; exact ⟨mx,xv⟩)
  have qx : q x = u := ex ▸ (show q (plot g u) = u from left _ hu)
  have sp : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (plot g) y := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    exact plot_smooth h y hy
  obtain ⟨P,sP,eP⟩ := smooth_germ sp
  obtain ⟨Q,sQ,eQ⟩ := inverse_germ (p:=plot g) h.1 (plot_smooth h) hu ov img cq left (reg _ hu)
  rw [ex] at eQ
  obtain ⟨D,dsub,dop,ud⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.1.mem_nhds hu) eP)
  have qx' : Q x = u := (eQ.self_of_nhds mx).trans qx
  have pre : ∀ᶠ y in 𝓝 x, Q y ∈ D :=
    sQ.continuous.continuousAt.preimage_mem_nhds (dop.mem_nhds (by rwa [qx']))
  obtain ⟨B,bsub,bop,xb⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ov.mem_nhds xv) (inter_mem eQ pre))
  let W := D ∩ P ⁻¹' B
  have sub : W ⊆ U := fun _ hw => (dsub hw.1).1
  have rep : ∀ v ∈ W, P v = plot g v := fun _ hw => (dsub hw.1).2
  have hw : HolLiftInto X W g := ⟨dop.inter (bop.preimage sP.continuous),h.2.1.mono sub,
    fun _ e => h.2.2 _ (sub e)⟩
  refine ⟨⟨W,B,g,P,Q,sP,sQ,hw,bop,rep,fun _ e => e.2,?_,?_,fun _ e => reg _ (sub e)⟩,xb⟩
  · intro v hv
    have pv : P v ∈ X := (rep v hv).symm ▸ (h.2.2 _ (sub hv)).2
    rw [(bsub hv.2).2.1 pv,rep _ hv]
    exact left _ (sub hv)
  · rintro y ⟨my,by'⟩
    have m : y ∈ X ∩ V := ⟨my,(bsub by').1⟩
    have eq : plot g (q y) = y := by
      rw [← img] at m
      obtain ⟨v,hv,rfl⟩ := m
      rw [show q (plot g v) = v from left _ hv]
    have hD : Q y ∈ D := (bsub by').2.2
    have right : P (Q y) = y := by
      calc
        _ = plot g (Q y) := (dsub hD).2
        _ = y := by rw [(bsub by').2.1 my,eq]
    exact ⟨⟨hD,show P (Q y) ∈ B by rwa [right]⟩,right⟩

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture FiberPiece

namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
  {θ : AmbientForm (HSpace n) 2}

namespace Chart
variable (C : Chart X d)

lemma map_mem {u : HChartSpace d} (hu : u ∈ C.U) : C.P u ∈ X ∩ C.V := by
  refine ⟨?_,C.into _ hu⟩
  rw [C.rep _ hu]
  exact (C.hol.2.2 _ hu).2

lemma agrees {u : HChartSpace d} (hu : u ∈ C.U) : C.P =ᶠ[𝓝 u] plot C.g := by
  filter_upwards [C.hol.1.mem_nhds hu] with y hy
  exact C.rep _ hy

end Chart
end
end LocalPotential

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

lemma annihilate (V : HSpace n) (z : Vec n) (zero : action V z = 0) (i j : Ax n) :
    ∑ k, projPt z (k,j) * V (i,k) = 0 := by
  have e (k) : projPt z (k,j) * V (i,k) =
      V (i,k) * z k * (star (z j) / (mass z:ℂ)) := by rw [proj]; ring
  simp_rw [e]
  rw [← Finset.sum_mul,show (∑ k, V (i,k) * z k) = 0 from congrFun zero i,zero_mul]

lemma separates (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) :
    Injective (horizontal g t) := by
  apply (injective_iff_map_eq_zero (horizontal g t)).mpr
  intro v hv
  let V := fderiv ℝ (plot g) t v
  have av : action V (g t) = 0 := (horizontal_eq h ht v).trans hv
  have sa : SelfAdj V := diff_self (smooth_at h ht) v
  apply inj
  rw [map_zero]
  funext ⟨i,j⟩
  have e : ∑ k, projPt (g t) (i,k) * V (k,j) = 0 := by
    have a := congrArg star (annihilate V _ av j i)
    rw [star_sum,star_zero] at a
    refine Eq.trans ?_ a
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul,projector _ k i,sa j k,mul_comm]
  exact (tangent h ht v i j).symm.trans ((congrArg₂ (· + ·) e (annihilate V _ av i j)).trans
    (zero_add _))

def unitLine (g : HChartSpace d → Vec n) (t : HChartSpace d) :
    HChartSpace d →ₗ[ℂ] Hil n :=
  ((Real.sqrt (2 / mass (g t)) : ℝ) : ℂ) •
    ((EuclideanSpace.equiv (Ax n) ℂ).symm.toLinearEquiv.toLinearMap.comp (horizontal g t))

lemma unitLine_injective (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) :
    Injective (unitLine g t) := by
  have pos := mass_pos (h.2.2 t ht).1
  have ne : ((Real.sqrt (2 / mass (g t)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact (smul_right_injective _ ne).comp
    ((EuclideanSpace.equiv (Ax n) ℂ).symm.injective.comp (separates h ht inj))

end
end ProjectiveFrame

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

lemma length (h : HolLiftInto X U g) (ht : t ∈ U) (v w : HChartSpace d) :
    ⟪unitLine g t v,unitLine g t w⟫_ℂ =
    2 * ((∑ k, horizontal g t w k * star (horizontal g t v k)) / (mass (g t):ℂ)) := by
  let a := Real.sqrt (2 / mass (g t))
  let y := fun v => (EuclideanSpace.equiv (Ax n) ℂ).symm (horizontal g t v)
  have m : 0 < mass (g t) := mass_pos (h.2.2 t ht).1
  have sq : (a:ℂ)^2 = 2 / (mass (g t):ℂ) := by
    rw [← Complex.ofReal_pow,show a^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ 2 / mass (g t)),
      Complex.ofReal_div,Complex.ofReal_ofNat]
  have e : ⟪y v,y w⟫_ℂ = ∑ k, horizontal g t w k * star (horizontal g t v k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  change ⟪(a:ℂ) • y v,(a:ℂ) • y w⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,e,← mul_assoc,← pow_two,sq]
  ring

lemma read_trace (h : HolLiftInto X U g) (ht : t ∈ U) (W : AmbientForm (HSpace n) 2)
    (hw : (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i)))) (v w : HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    2 * W (plot g t) ![D v,D w] =
      ⟪unitLine g t v,unitLine g t w⟫_ℂ - ⟪unitLine g t w,unitLine g t v⟫_ℂ := by
  intro D
  rw [hw,length h ht,length h ht]
  simp only [mul_sub,Finset.sum_sub_distrib]
  have ev := trace_prod (g t) (diff_self (smooth_at h ht) v) (D w)
  have ew := trace_prod (g t) (diff_self (smooth_at h ht) w) (D v)
  have hv : action (D v) (g t) = horizontal g t v := horizontal_eq h ht v
  have hu : action (D w) (g t) = horizontal g t w := horizontal_eq h ht w
  rw [← hv,← hu]
  exact congrArg₂ (· - ·) (congrArg (fun z : ℂ => 2*z) ev)
    (congrArg (fun z : ℂ => 2*z) ew)

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def axis (i : Fin d) : HChartSpace d := Pi.single i 1

lemma adapted (A : HChartSpace d →ₗ[ℂ] Hil n) (iA : Injective A) :
    ∃ L : HChartSpace d ≃L[ℂ] HChartSpace d, ∀ i j : Fin d,
      ⟪A (L (axis i)), A (L (axis j))⟫_ℂ = if i = j then 1 else 0 := by
  have dim : Module.finrank ℂ A.range = d :=
    (LinearMap.finrank_range_of_inj iA).trans (Module.finrank_fin_fun _)
  let b := (stdOrthonormalBasis ℂ A.range).reindex (finCongr dim)
  let e := (Pi.basisFun ℂ (Fin d)).equiv b.toBasis (Equiv.refl _)
  let f := LinearEquiv.ofInjective A iA
  let L := (e.trans f.symm).toContinuousLinearEquiv
  have val (i : Fin d) : A (L (axis i)) = (b i).val := by
    change (f (f.symm (e (axis i)))).val = _
    rw [LinearEquiv.apply_symm_apply]
    have h : e (axis i) = b i := by
      rw [show axis i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm]
      exact Module.Basis.equiv_apply _ _ _ _
    rw [h]
  refine ⟨L,fun i j => ?_⟩
  rw [val,val]
  exact b.inner_eq_ite i j

lemma scale_chart (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) (W : AmbientForm (HSpace n) 2)
    (hw : (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i)))) :
    ∃ L : HChartSpace d ≃L[ℂ] HChartSpace d,
      let D := fderiv ℝ (plot g) t
      let x := plot g t
      let e := fun i : Fin d => D (L (axis i))
      let f := fun i : Fin d => D (L (Complex.I • axis i))
      ∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
        W x ![e i,f j] = if i = j then Complex.I else 0 := by
  obtain ⟨L,H⟩ := adapted _ (unitLine_injective h ht inj)
  refine ⟨L,?_⟩
  intro D x e f i j
  have he := read_trace h ht W hw (L (axis i)) (L (axis j))
  have hf := read_trace h ht W hw (L (Complex.I • axis i)) (L (Complex.I • axis j))
  have hm := read_trace h ht W hw (L (axis i)) (L (Complex.I • axis j))
  have h2 : (2:ℂ) ≠ 0 := by norm_num
  refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩
  · refine he.trans ?_
    simp only [H,eq_comm (a:=j) (b:=i),sub_self,mul_zero]
  · refine hf.trans ?_
    simp only [map_smul,inner_smul_left,inner_smul_right,H,eq_comm (a:=j) (b:=i),sub_self,mul_zero]
  · refine hm.trans ?_
    simp only [map_smul,inner_smul_left,inner_smul_right,H,Complex.conj_I]
    by_cases ij : i = j
    · rw [if_pos ij,if_pos ij.symm,if_pos ij]
      ring
    · rw [if_neg ij,if_neg (Ne.symm ij),if_neg ij]
      ring

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

theorem normalized : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro n d X hx _ W hw x mx
  obtain ⟨U,V,g,_,h,_,hit,img,_,_,reg⟩ := hx.2.2 x mx
  obtain ⟨t,ht,e⟩ := img.symm.subset (show x ∈ X ∩ V from ⟨mx,hit⟩)
  have i : Injective (fderiv ℝ (plot g) t) := reg _ ht
  obtain ⟨L,H⟩ := scale_chart h ht i W hw
  let B := L ⁻¹' U
  let u := L.symm t
  have lu : L u = t := L.apply_symm_apply t
  have bu : u ∈ B := by
    change L u ∈ U
    rwa [lu]
  have hh : HolLiftInto X B (g ∘ L) := by
    refine ⟨h.1.preimage L.continuous,?_,fun v hv => h.2.2 _ hv⟩
    exact h.2.1.comp L.differentiable.differentiableOn (fun _ hv => hv)
  let D := fderiv ℝ (plot (g ∘ L)) u
  have dt (v) : D v = fderiv ℝ (plot g) t (L v) := by
    change fderiv ℝ (plot g ∘ L) u v = _
    have dg : DifferentiableAt ℝ (plot g) (L u) := lu.symm ▸ smooth_at h ht
    rw [fderiv_comp _ dg (L.differentiable.differentiableAt.restrictScalars ℝ),
      (L.differentiable.differentiableAt.fderiv_restrictScalars ℝ),
      ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,lu]
    rfl
  refine ⟨B,g ∘ L,hh,u,bu,?_,?_,?_⟩
  · rwa [Function.comp_apply,lu]
  · exact fun v w eq => L.injective (i ((dt v).symm.trans (eq.trans (dt w))))
  · intro a b
    rw [← e]
    change W (plot g t) ![D (axis a),D (axis b)] = 0 ∧
      W (plot g t) ![D (Complex.I • axis a),D (Complex.I • axis b)] = 0 ∧
      W (plot g t) ![D (axis a),D (Complex.I • axis b)] = _
    simp only [dt]
    exact H a b

end
end ProjectiveFrame

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace CoordinateTrace
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

abbrev Ind (d : ℕ) := Fin d ⊕ Fin d
abbrev ChartD (n d : ℕ) := HChartSpace d →L[ℝ] HSpace n
abbrev Square (d : ℕ) := Matrix (Ind d) (Ind d) ℂ

def v (i : Fin d) : HChartSpace d := Pi.single i (1 : ℂ)
def basis : Ind d → HChartSpace d := Sum.elim v (fun i => Complex.I • v i)
def coord (x : HChartSpace d) : Ind d → ℝ :=
  Sum.elim (fun i => (x i).re) (fun i => (x i).im)

lemma resolution (x : HChartSpace d) : ∑ i, coord x i • basis i = x := by
  rw [Fintype.sum_sum_type]
  funext j
  simp [basis,v,coord,Finset.sum_apply,Pi.single_apply,Complex.real_smul,
    mul_ite,Complex.re_add_im]

def localD (C : Chart X d) (x : HSpace n) : ChartD n d := fderiv ℝ C.P (C.Q x)

lemma through (C : Chart X d) {U : Set (HChartSpace d)} {g} (h : HolLiftInto X U g)
    {t} (ht : t ∈ U) (hit : plot g t ∈ C.V) (z : HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    localD C (plot g t) (fderiv ℝ C.Q (plot g t) (D z)) = D z := by
  have hs := plot_smooth h t ht
  have hh : C.P ∘ (C.Q ∘ plot g) =ᶠ[𝓝 t] plot g := by
    filter_upwards [h.1.mem_nhds ht,hs.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)]
      with y hy hv
    exact (C.right _ ⟨(h.2.2 _ hy).2,hv⟩).2
  have dd := hs.differentiableAt (by simp)
  have dh := (C.sq.differentiable (by simp) _).hasFDerivAt.comp t dd.hasFDerivAt
  have ee := (C.sm.differentiable (by simp) _).hasFDerivAt.comp t dh
  exact DFunLike.congr_fun ((ee.congr_of_eventuallyEq hh.symm).unique dd.hasFDerivAt) z

def pair (A : AmbientForm (HSpace n) 2) (x : HSpace n) :
    HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A x).curryLeft

lemma pair_apply (A : AmbientForm (HSpace n) 2) (x a b : HSpace n) :
    pair A x a b = A x ![a,b] := by
  change A x (Fin.cons a (fun _ : Fin 1 => b)) = _
  congr 1
  ext i
  fin_cases i <;> rfl

def read (A : AmbientForm (HSpace n) 2) (x : HSpace n) (D : ChartD n d) : Square d :=
  Matrix.of (fun i j => A x ![D (basis i), ProjectiveFrame.turn n x (D (basis j))])

lemma change (A : AmbientForm (HSpace n) 2) (x : HSpace n)
    (D H : ChartD n d) (M : Ind d → Ind d → ℝ)
    (h : ∀ i, D (basis i) = ∑ k, M i k • H (basis k)) :
    let N : Square d := Matrix.of (fun i j => (M i j : ℂ))
    read A x D = N * read A x H * Nᵀ := by
  intro N
  ext i j
  rw [read,Matrix.of_apply,←pair_apply,h,h,map_sum,map_sum]
  simp only [_root_.sum_apply, map_sum,map_smul,_root_.smul_apply, Complex.real_smul,
    Matrix.mul_apply,Matrix.transpose_apply,N,Matrix.of_apply,read]
  simp only [pair_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end CoordinateTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace CoordinateTrace
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

def metric (W : AmbientForm (HSpace n) 2) (x : HSpace n) (D : ChartD n d) : Square d :=
  (-Complex.I) • read W x D

def normal (W : AmbientForm (HSpace n) 2) (x : HSpace n) (D : ChartD n d) : Prop :=
  let e := fun i => D (v i)
  let f := fun i => D (Complex.I • v i)
  ∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
    W x ![e i,f j] = if i = j then Complex.I else 0

def rotates (x : HSpace n) (D : ChartD n d) : Prop :=
  ∀ z, ProjectiveFrame.turn n x (D z) = D (Complex.I • z)

variable {x : HSpace n} {D : ChartD n d} {W B : AmbientForm (HSpace n) 2}

lemma rotated_again (r : rotates x D) (i : Fin d) :
    ProjectiveFrame.turn n x (D (Complex.I • v i)) = - D (v i) := by
  rw [r,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

lemma standard (r : rotates x D) (w : normal W x D) : metric W x D = 1 := by
  have cross (i j : Fin d) : W x ![D (v i),D (Complex.I • v j)] =
      if i = j then Complex.I else 0 := (w i j).2.2
  ext i j
  rw [metric,Matrix.smul_apply,read,Matrix.of_apply,smul_eq_mul,Matrix.one_apply]
  rcases i with i|i <;> rcases j with j|j
  · simp only [basis,Sum.elim_inl,r (v j),cross,Sum.inl.injEq]
    split <;> simp
  · simp only [basis,Sum.elim_inl,Sum.elim_inr,rotated_again r]
    rw [←pair_apply,map_neg,pair_apply,show W x ![D (v i),D (v j)] = 0 from (w i j).1]
    simp
  · simp only [basis,Sum.elim_inl,Sum.elim_inr,r (v j),
      show W x ![D (Complex.I • v i),D (Complex.I • v j)] = 0 from (w i j).2.1]
    simp
  · simp only [basis,Sum.elim_inr,rotated_again r,OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.turn,
      cross,Sum.inr.injEq]
    by_cases h : i = j
    · simp [h]
    · simp [h,Ne.symm h]

lemma diagonal (r : rotates x D) (B : AmbientForm (HSpace n) 2) :
    (read B x D).trace = 2 * (∑ i, B x ![D (v i),D (Complex.I • v i)]) := by
  rw [Matrix.trace,Fintype.sum_sum_type,two_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.diag_apply,read,Matrix.of_apply,basis,Sum.elim_inl,r (v i)]
  · exact Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.diag_apply,read,Matrix.of_apply,basis,Sum.elim_inr,
        rotated_again r,OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.turn]

lemma matrix_change (C : Chart X d) {U : Set (HChartSpace d)} {g} (h : HolLiftInto X U g)
    {t} (ht : t ∈ U) (hit : plot g t ∈ C.V) :
    let D := fderiv ℝ (plot g) t
    let x := plot g t
    ∃ N : Square d, ∀ A : AmbientForm (HSpace n) 2,
      read A x D = N * read A x (localD C x) * Nᵀ := by
  intro D x
  let H := localD C x
  let Y := fun i => fderiv ℝ C.Q x (D (basis i))
  let M := fun i k => coord (Y i) k
  have rel (i) : D (basis i) = ∑ k, M i k • H (basis k) := by
    have e := congrArg H (resolution (Y i))
    rw [map_sum] at e
    simp only [map_smul] at e
    exact ((through C h ht hit (basis i)).symm.trans e.symm)
  exact ⟨Matrix.of (fun i j => (M i j : ℂ)),fun A => change A _ _ _ _ rel⟩

end
end CoordinateTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators
namespace SliceAtlas
noncomputable section
variable {E Z F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Z}

structure Patch (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Set Z) where
  U : Set E
  V : Set Z
  P : E → Z
  Q : Z → E
  op : IsOpen U
  ov : IsOpen V
  dp : ContDiff ℝ ∞ P
  dq : ContDiff ℝ ∞ Q
  inside : ∀ y ∈ U, P y ∈ S ∩ V
  left : ∀ y ∈ U, Q (P y) = y
  right : ∀ x ∈ S ∩ V, Q x ∈ U ∧ P (Q x) = x

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

structure Rep (S : Set Z) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (u : Z → F) where
  A : Patch E Z S
  B : E → F
  db : ContDiff ℝ ∞ B
  eq : u ∘ A.P =ᵐ[volume.restrict A.U] B

variable {u : Z → F}

def Rep.value (C : Rep S E u) : Z → F := C.B ∘ C.A.Q

lemma Rep.smooth (C : Rep S E u) : ContDiff ℝ ∞ C.value := C.db.comp C.A.dq

lemma Rep.ae_chart (C : Rep S E u) (D : Patch E Z S) :
    ∀ᵐ y ∂(volume : Measure E), y ∈ D.U → D.P y ∈ C.A.V →
      u (D.P y) = C.value (D.P y) := by
  let B := {x | ¬ (x ∈ C.A.U → (u ∘ C.A.P) x = C.B x)}
  have n : volume B = 0 := ae_iff.mp ((ae_restrict_iff' C.A.op.measurableSet).mp C.eq)
  let T := D.Q ∘ C.A.P
  have dt : ContDiff ℝ ∞ T := D.dq.comp C.A.dp
  have m := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (dt.differentiable (by simp)).differentiableOn n
  apply ae_iff.mpr
  refine measure_mono_null ?_ m
  intro y hy
  by_contra h
  apply hy
  intro z v
  obtain ⟨w,e⟩ := C.A.right (D.P y) ⟨(D.inside _ z).1,v⟩
  have g : C.A.Q (D.P y) ∉ B := by
    intro b
    exact h ⟨_,b,show D.Q (C.A.P (C.A.Q (D.P y))) = y by rw [e,D.left _ z]⟩
  have q := (not_not.mp g) w
  change u (C.A.P (C.A.Q (D.P y))) = _ at q
  rw [e] at q
  exact q

lemma Rep.overlap (C D : Rep S E u) {x : Z} (hx : x ∈ S ∩ C.A.V) (hy : x ∈ D.A.V) :
    C.value x = D.value x := by
  let V := C.A.U ∩ C.A.P ⁻¹' D.A.V
  have o : IsOpen V := C.A.op.inter (D.A.ov.preimage C.A.dp.continuous)
  have ae : C.value ∘ C.A.P =ᵐ[volume.restrict V] D.value ∘ C.A.P := by
    refine (ae_restrict_iff' o.measurableSet).mpr ?_
    filter_upwards [C.ae_chart C.A,D.ae_chart C.A] with y a b e
    exact (a e.1 (C.A.inside _ e.1).2).symm.trans (b e.1 e.2)
  obtain ⟨w,e⟩ := C.A.right _ hx
  have q : C.A.Q x ∈ V := ⟨w,show C.A.P (C.A.Q x) ∈ D.A.V by rwa [e]⟩
  have p := Measure.eqOn_open_of_ae_eq ae o
    (C.smooth.comp C.A.dp).continuous.continuousOn
    (D.smooth.comp C.A.dp).continuous.continuousOn q
  simpa only [Function.comp_apply,e] using p

end
end SliceAtlas

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators
namespace SliceAtlas
noncomputable section
variable {E Z F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Z}

lemma patch {p : E → Z} {Q : Z → E} {z : E}
    (dp : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ p y)
    (dq : ContDiff ℝ ∞ Q) (left : ∀ᶠ y in 𝓝 z, p y ∈ S ∧ Q (p y) = y)
    (right : ∀ᶠ x in 𝓝 (p z), x ∈ S → p (Q x) = x)
    {W : Set E} (hw : W ∈ 𝓝 z) :
    ∃ C : Patch E Z S, z ∈ C.U ∧ C.U ⊆ W ∧ ∀ y ∈ C.U, C.P y = p y := by
  obtain ⟨P,sm,e⟩ := smooth_germ dp
  obtain ⟨U,hU,o,u⟩ := _root_.mem_nhds_iff.mp (inter_mem hw (inter_mem left e))
  have inv : ∀ᶠ x in 𝓝 (p z), Q x ∈ U :=
    dq.continuous.continuousAt.preimage_mem_nhds
      (o.mem_nhds (by rwa [left.self_of_nhds.2]))
  obtain ⟨V,hV,ov,v⟩ := _root_.mem_nhds_iff.mp (inter_mem inv right)
  let A := U ∩ P ⁻¹' V
  have r (y) (hy : y ∈ A) : P y = p y := (hU hy.1).2.2
  refine ⟨⟨A,V,P,Q,o.inter (ov.preimage sm.continuous),ov,sm,dq,?_,?_,?_⟩,
    ⟨u,show P z ∈ V by rwa [e.self_of_nhds]⟩,
    fun y hy => (hU hy.1).1,r⟩
  · intro y hy
    exact ⟨(r _ hy).symm ▸ (hU hy.1).2.1.1,hy.2⟩
  · intro y hy
    rw [r _ hy]
    exact (hU hy.1).2.1.2
  · rintro x ⟨hx,hv⟩
    have m : Q x ∈ U := (hV hv).1
    have g : P (Q x) = x := Eq.trans (hU m).2.2 ((hV hv).2 hx)
    exact ⟨⟨m,show P (Q x) ∈ V by rwa [g]⟩,g⟩

lemma inverse_local {p : E → E} {z : E} (dp : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ p y)
    (inj : Injective (fderiv ℝ p z)) :
    ∃ q : E → E, ContDiff ℝ ∞ q ∧ (∀ᶠ y in 𝓝 z, q (p y) = y) ∧
      ∀ᶠ x in 𝓝 (p z), p (q x) = x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D := (fderiv ℝ p z).toLinearMap
  have i : Injective D := inj
  let L := (LinearEquiv.ofBijective D ⟨i,LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv
  have dz := dp.self_of_nhds
  have d : HasFDerivAt p (L : E →L[ℝ] E) z := (dz.differentiableAt (by simp)).hasFDerivAt
  let e := dz.toOpenPartialHomeomorph p d (by simp)
  have s : z ∈ e.source := dz.mem_toOpenPartialHomeomorph_source d (by simp)
  have t : p z ∈ e.target := e.map_source s
  have inv : ∀ᶠ v in 𝓝 z, (fderiv ℝ p v).IsInvertible :=
    (dz.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L,d.fderiv.symm⟩)
  have te : Tendsto e.symm (𝓝 (p z)) (𝓝 z) := by
    have w : e.symm (p z) = z := e.left_inv s
    conv_rhs => rw [←w]
    exact e.symm.continuousAt t
  have de : ∀ᶠ x in 𝓝 (p z), ContDiffAt ℝ ∞ e.symm x := by
    filter_upwards [te.eventually dp,te.eventually inv,e.open_target.mem_nhds t] with x hx hi ht
    obtain ⟨A,hA⟩ := hi
    refine e.contDiffAt_symm ht (f₀':=A) ?_ hx
    rw [hA]
    exact (hx.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨q,dq,hq⟩ := smooth_germ de
  refine ⟨q,dq,?_,?_⟩
  · filter_upwards [dz.continuousAt.tendsto.eventually hq,e.open_source.mem_nhds s] with y he hy
    exact he.trans (e.left_inv hy)
  · filter_upwards [hq,e.open_target.mem_nhds t] with x he hx
    exact (congrArg p he).trans (e.right_inv hx)

end
end SliceAtlas

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators
namespace SliceAtlas
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}

abbrev Vec (d : ℕ) := Fin (d+d) → ℝ

def realFrame (d : ℕ) : Vec d ≃L[ℝ] HChartSpace d :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun y i := (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ)
    invFun z := Fin.append (fun i => (z i).re) (fun i => (z i).im)
    map_add' y w := by
      funext i
      simp only [Pi.add_apply,Complex.ofReal_add]; ring
    map_smul' c y := by
      funext i
      simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul,smul_eq_mul,RingHom.id_apply]
      ring
    left_inv y := by
      funext i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> simp
    right_inv z := by
      funext i
      simp only [Fin.append_left,Fin.append_right]
      rw [mul_comm Complex.I,Complex.re_add_im] }

def recenter (t : HChartSpace d) (y : Vec d) : HChartSpace d := t + realFrame d y

@[simp] lemma recenter_zero (t : HChartSpace d) : recenter t 0 = t := by simp [recenter]

lemma recenter_smooth (t : HChartSpace d) : ContDiff ℝ ∞ (recenter t) :=
  contDiff_const.add (realFrame d).contDiff

def parametrization (g : HChartSpace d → (Fin (n+1) → ℂ)) (t : HChartSpace d) :
    Vec d → HSpace n := plot g ∘ recenter t

@[simp] lemma center (g : HChartSpace d → (Fin (n+1) → ℂ)) (t : HChartSpace d) :
    parametrization g t 0 = plot g t := by simp [parametrization]

lemma project_inverse (hx : SmoothProj n d X) (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) :
    ∃ q : HSpace n → HChartSpace d, ContDiff ℝ ∞ q ∧
      (∀ᶠ v in 𝓝 t, plot g v ∈ X ∧ q (plot g v) = v) ∧
      ∀ᶠ x in 𝓝 (plot g t), x ∈ X → plot g (q x) = x := by
  obtain ⟨C,hit⟩ := charts hx (plot g t) (h.2.2 _ ht).2
  have tsm := plot_smooth h t ht
  let p := C.Q ∘ plot g
  have dp : ∀ᶠ v in 𝓝 t, ContDiffAt ℝ ∞ p v := by
    filter_upwards [h.1.mem_nhds ht] with v hv
    exact C.sq.contDiffAt.comp v (plot_smooth h _ hv)
  have i : Injective (fderiv ℝ p t) := by
    intro v w he
    have e : fderiv ℝ p t = (fderiv ℝ C.Q (plot g t)).comp (fderiv ℝ (plot g) t) :=
      fderiv_comp _ (C.sq.differentiable (by simp) _) (tsm.differentiableAt (by simp))
    rw [e] at he
    apply inj
    exact (CoordinateTrace.through C h ht hit v).symm.trans
      ((congrArg (CoordinateTrace.localD C (plot g t)) he).trans
      (CoordinateTrace.through C h ht hit w))
  obtain ⟨q,sq,left,right⟩ := inverse_local dp i
  refine ⟨q ∘ C.Q,sq.comp C.sq,?_,?_⟩
  · filter_upwards [h.1.mem_nhds ht,left] with v hv ev
    exact ⟨(h.2.2 _ hv).2,ev⟩
  have qt : q (C.Q (plot g t)) = t := left.self_of_nhds
  have near : ∀ᶠ x in 𝓝 (plot g t), plot g (q (C.Q x)) ∈ X ∩ C.V := by
    have ev : ∀ᶠ v in 𝓝 t, plot g v ∈ X ∩ C.V := by
      filter_upwards [h.1.mem_nhds ht,tsm.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)]
        with v hv hh
      exact ⟨(h.2.2 _ hv).2,hh⟩
    have a : Tendsto (q ∘ C.Q) (𝓝 (plot g t)) (𝓝 t) := by
      simpa only [Function.comp_apply,qt] using (sq.comp C.sq).continuous.tendsto (plot g t)
    exact a.eventually ev
  filter_upwards [near,C.op.mem_nhds hit,C.sq.continuous.continuousAt.tendsto.eventually right]
    with x m xm eq xx
  change C.Q (plot g (q (C.Q x))) = C.Q x at eq
  exact (C.right _ m).2.symm.trans ((congrArg C.P eq).trans (C.right _ ⟨xx,xm⟩).2)

end
end SliceAtlas

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators
namespace SliceAtlas
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}

lemma chart_patch (hx : SmoothProj n d X) (h : HolLiftInto X U g) (ht : t ∈ U)
    (inj : Injective (fderiv ℝ (plot g) t)) {W : Set (Vec d)} (hw : W ∈ 𝓝 0) :
    ∃ C : Patch (Vec d) (HSpace n) X, 0 ∈ C.U ∧ C.U ⊆ W ∧
      ∀ y ∈ C.U, C.P y = parametrization g t y := by
  obtain ⟨q,sq,left,right⟩ := project_inverse hx h ht inj
  let Q (x : HSpace n) := (realFrame d).symm (q x - t)
  have dq : ContDiff ℝ ∞ Q := (realFrame d).symm.contDiff.comp (sq.sub contDiff_const)
  have lim : Tendsto (recenter t) (𝓝 0) (𝓝 t) := by
    simpa only [recenter_zero] using (recenter_smooth t).continuous.tendsto 0
  refine patch ?_ dq ?_ ?_ hw
  · filter_upwards [lim.eventually (h.1.mem_nhds ht)] with y hy
    exact (plot_smooth h _ hy).comp y (recenter_smooth t).contDiffAt
  · filter_upwards [lim.eventually left] with y hy
    refine ⟨hy.1,?_⟩
    change (realFrame d).symm (q (plot g (recenter t y)) - t) = y
    rw [hy.2]
    simp [recenter]
  · rw [center]
    filter_upwards [right] with x hx xx
    change plot g (t + realFrame d ((realFrame d).symm (q x - t))) = x
    rw [ContinuousLinearEquiv.apply_symm_apply,show t + (q x - t) = q x by abel,hx xx]

lemma realize {u : HSpace n → ℝ} (hx : SmoothProj n d X) (h : HolLiftInto X U g)
    (ht : t ∈ U) (inj : Injective (fderiv ℝ (plot g) t))
    {b : Vec d → ℝ} (db : ContDiff ℝ ∞ b) {W : Set (Vec d)} (hw : W ∈ 𝓝 0)
    (ae : u ∘ parametrization g t =ᵐ[volume.restrict W] b) :
    ∃ C : Rep X (Vec d) u, plot g t ∈ C.A.V ∧
      ∀ᶠ y in 𝓝 (0 : Vec d), parametrization g t y ∈ X ∩ C.A.V ∧
        C.value (parametrization g t y) = b y := by
  obtain ⟨A,z,sub,rep⟩ := chart_patch hx h ht inj hw
  have a : u ∘ A.P =ᵐ[volume.restrict A.U] b := by
    refine (ae_restrict_iff' A.op.measurableSet).mpr ?_
    have r : u ∘ parametrization g t =ᵐ[volume.restrict A.U] b :=
      ae.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
    filter_upwards [(ae_restrict_iff' A.op.measurableSet).mp r] with x eq hx
    exact (congrArg u (rep x hx)).trans (eq hx)
  have ht' : plot g t ∈ A.V := by
    simpa only [rep _ z,center] using (A.inside _ z).2
  refine ⟨⟨A,b,db,a⟩,ht',?_⟩
  filter_upwards [A.op.mem_nhds z] with y hy
  rw [← rep y hy]
  exact ⟨A.inside _ hy,congrArg b (A.left y hy)⟩

end
end SliceAtlas

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section

section
variable {M H : Type} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma dual_graph (A : M →ₗ[ℝ] H) (B : M →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ f, |B f| ≤ C * ‖A f‖) : ∃ u : H, ∀ f, ⟪u,A f⟫_ℝ = B f := by
  have im : Surjective A.rangeRestrict := by
    rintro ⟨y,⟨f,rfl⟩⟩
    exact ⟨f,rfl⟩
  obtain ⟨j,hj⟩ := A.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr im)
  have eq (x : A.range) : A (j x) = x := congrArg Subtype.val (DFunLike.congr_fun hj x)
  let p := C.toNNReal • normSeminorm ℝ H
  have pv (x : H) : p x = C * ‖x‖ := by
    change (C.toNNReal : ℝ) * ‖x‖ = _
    rw [Real.coe_toNNReal _ hc]
  have bd (x : A.range) : (B.comp j) x ≤ p x := by
    have v := (le_abs_self _).trans (h (j x))
    rw [eq] at v
    rw [pv]
    exact v
  obtain ⟨G,g,b⟩ := Module.Dual.exists_extension_of_le_seminorm_real _ _ bd
  let L : H →L[ℝ] ℝ := G.mkContinuous C (fun x => by rw [Real.norm_eq_abs]; exact (b x).trans_eq (pv _))
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ H).surjective L
  refine ⟨u,fun f => ?_⟩
  rw [←InnerProductSpace.toDual_apply_apply,hu]
  have k := h (j (A.rangeRestrict f) - f)
  rw [map_sub,map_sub,eq,show (A.rangeRestrict f).val = A f from rfl,sub_self,norm_zero,
    mul_zero,abs_nonpos_iff,sub_eq_zero] at k
  exact (g (A.rangeRestrict f)).trans k

lemma projected_bound (e x y F : H) (c : ℝ) (fc : ⟪F,e⟫_ℝ = 0)
    (yc : ⟪y,e⟫_ℝ = 0) {C : ℝ} (hc : 0 ≤ C)
    (h : ‖x - c • e‖^2 ≤ C * (-⟪y,x⟫_ℝ)) :
    |⟪F,x⟫_ℝ| ≤ (‖F‖ * C) * ‖y‖ := by
  have a (v : H) (z : ⟪v,e⟫_ℝ = 0) : ⟪v,x⟫_ℝ = ⟪v,x - c • e⟫_ℝ := by
    rw [inner_sub_right,real_inner_smul_right,z,mul_zero,sub_zero]
  rw [a y yc] at h
  have b := h.trans (mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (abs_real_inner_le_norm y _)) hc)
  rw [←mul_assoc] at b
  have k : ‖x - c • e‖ ≤ C * ‖y‖ := by
    by_contra! t
    have t' := mul_lt_mul_of_pos_right t ((mul_nonneg hc (norm_nonneg _)).trans_lt t)
    exact (not_lt_of_ge (show ‖x - c • e‖ * ‖x - c • e‖ ≤ _ by rwa [←sq])) t'
  rw [a F fc,mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _))

end

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}

abbrev L (μ : Measure Z) := Lp ℝ 2 μ

structure Form (μ : Measure Z) where
  toL : ∀ (f : Z → ℝ), ContDiff ℝ ∞ f → MemLp f 2 μ
  energy : (Z → ℝ) → (Z → ℝ) → ℝ
  add : ∀ {f g v : Z → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ v →
    energy (f+g) v = energy f v + energy g v
  smul : ∀ (c : ℝ) {f v : Z → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ v →
    energy (c • f) v = c * energy f v
  vanish : ∀ {f}, ContDiff ℝ ∞ f → energy f (fun _ => 1) = 0
  gap : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Z → ℝ), ContDiff ℝ ∞ f →
    ∃ c : ℝ, (∫ x, (f x - c)^2 ∂μ) ≤ C * energy f f

namespace Form

def graph (D : Form μ) : Submodule ℝ ((Z → ℝ) × L μ) where
  carrier := {x | ContDiff ℝ ∞ x.1 ∧ ∀ (v : Z → ℝ) (hv : ContDiff ℝ ∞ v),
    ⟪x.2,(D.toL v hv).toLp v⟫_ℝ = -D.energy x.1 v}
  zero_mem' := by
    refine ⟨contDiff_const,fun v hv => ?_⟩
    have h := D.smul 0 (f:=(0:Z → ℝ)) contDiff_const hv
    simp only [zero_smul,zero_mul] at h
    simp only [Prod.fst_zero,Prod.snd_zero,inner_zero_left,h,neg_zero]
  add_mem' := by
    rintro x y ⟨dx,hx⟩ ⟨dy,hy⟩
    refine ⟨dx.add dy,fun v hv => ?_⟩
    simp only [Prod.fst_add,Prod.snd_add,inner_add_left,hx v hv,hy v hv,D.add dx dy hv,neg_add]
  smul_mem' := by
    rintro c x ⟨dx,hx⟩
    refine ⟨contDiff_const.smul dx,fun v hv => ?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,hx v hv,D.smul c dx hv,mul_neg]

def first (D : Form μ) : D.graph →ₗ[ℝ] L μ where
  toFun x := (D.toL x.val.1 x.property.1).toLp x.val.1
  map_add' x y := (D.toL x.val.1 x.property.1).toLp_add (D.toL y.val.1 y.property.1)
  map_smul' c x := (D.toL x.val.1 x.property.1).toLp_const_smul c

def second (D : Form μ) : D.graph →ₗ[ℝ] L μ where
  toFun x := x.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def one (D : Form μ) : L μ := (D.toL (fun _ => 1) contDiff_const).toLp _

lemma against {f g : Z → ℝ} (mf : MemLp f 2 μ) (mg : MemLp g 2 μ) :
    ⟪mf.toLp f,mg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mf.coeFn_toLp,mg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma first_norm (D : Form μ) (x : D.graph) (c : ℝ) :
    ‖D.first x - c • D.one‖^2 = ∫ y, (x.val.1 y - c)^2 ∂μ := by
  let f := x.val.1
  let g := fun _ : Z => (1:ℝ)
  have mf := D.toL f x.property.1
  have mg := D.toL g contDiff_const
  change ‖mf.toLp f - c • mg.toLp g‖^2 = _
  rw [←mg.toLp_const_smul,←mf.toLp_sub,←real_inner_self_eq_norm_sq,against]
  simp only [g,f,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,sq]

end Form

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}

namespace Form

lemma constant (e F : L μ) : ∃ c : ℝ, ⟪c • e - F,e⟫_ℝ = 0 := by
  by_cases h : e = 0
  · exact ⟨0,by rw [h,inner_zero_right]⟩
  have nz : ⟪e,e⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  refine ⟨⟪F,e⟫_ℝ / ⟪e,e⟫_ℝ,?_⟩
  rw [inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ nz,sub_self]

lemma represent (D : Form μ) (F : L μ) :
    ∃ (u : L μ) (c : ℝ), ∀ f : D.graph, ⟪u,D.second f⟫_ℝ = ⟪c • D.one - F,D.first f⟫_ℝ := by
  obtain ⟨c,hc⟩ := constant D.one F
  obtain ⟨C,hC,p⟩ := D.gap
  let G := c • D.one - F
  let B : D.graph →ₗ[ℝ] ℝ := {
    toFun f := ⟪G,D.first f⟫_ℝ
    map_add' f g := by rw [map_add,inner_add_right]
    map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl }
  have est (f : D.graph) : |B f| ≤ (‖G‖ * C) * ‖D.second f‖ := by
    obtain ⟨k,hk⟩ := p f.val.1 f.property.1
    have a : ⟪D.second f,D.one⟫_ℝ = 0 := by
      exact (f.property.2 _ contDiff_const).trans ((congrArg Neg.neg (D.vanish f.property.1)).trans neg_zero)
    have b : ⟪D.second f,D.first f⟫_ℝ = -D.energy f.val.1 f.val.1 :=
      f.property.2 _ f.property.1
    refine projected_bound D.one (D.first f) (D.second f) G k hc a hC ?_
    rw [b,neg_neg,first_norm]
    exact hk
  obtain ⟨u,hu⟩ := dual_graph D.second B (mul_nonneg (norm_nonneg _) hC) est
  exact ⟨u,c,hu⟩

theorem solve (D : Form μ) {F : Z → ℝ} (dF : ContDiff ℝ ∞ F) :
    ∃ (u : Z → ℝ) (c : ℝ), Measurable u ∧ MemLp u 2 μ ∧
      ∀ (f k : Z → ℝ), ContDiff ℝ ∞ f → MemLp k 2 μ →
      (∀ v : Z → ℝ, ContDiff ℝ ∞ v → (∫ x, k x * v x ∂μ) = -D.energy f v) →
      (∫ x, u x * k x ∂μ) = ∫ x, (c - F x) * f x ∂μ := by
  have mf := D.toL F dF
  obtain ⟨u,c,eq⟩ := D.represent (mf.toLp F)
  refine ⟨u,c,(Lp.stronglyMeasurable u).measurable,Lp.memLp u,?_⟩
  intro f k df mk h
  have r : (f,mk.toLp k) ∈ D.graph := by
    refine ⟨df,fun v dv => ?_⟩
    exact (against mk (D.toL v dv)).trans (h v dv)
  have e := eq ⟨_,r⟩
  have mo := D.toL (fun _ => (1:ℝ)) contDiff_const
  change ⟪u,mk.toLp k⟫_ℝ =
    ⟪c • mo.toLp _ - mf.toLp F,(D.toL f df).toLp _⟫_ℝ at e
  rw [←mo.toLp_const_smul,←MemLp.toLp_sub,against] at e
  have lu : (Lp.memLp u).toLp (⇑u) = u := by simp
  rw [←against (Lp.memLp u) mk,lu,e]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]

end Form

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
variable [IsFiniteMeasure μ] {S : Set Z} {I : (Z → ℝ) → ℝ}
  {a b : (Z → ℝ) → ℝ} {U V : Set Z}

structure Full (μ : Measure Z) (S : Set Z) : Prop where
  compact : IsCompact S
  carried : ∀ᵐ x ∂μ, x ∈ S
  positive : ∀ {U : Set Z}, IsOpen U → (S ∩ U).Nonempty → 0 < μ.real U

lemma Full.inL (h : Full μ S) {f : Z → ℝ} (df : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C,m⟩ := h.compact.exists_bound_of_continuousOn df.continuousOn
  exact MemLp.of_bound df.aestronglyMeasurable C (h.carried.mono m)

lemma Full.integrable (h : Full μ S) {f : Z → ℝ} (df : Continuous f) : Integrable f μ :=
  (h.inL df).integrable (by norm_num)

def Gap (μ : Measure Z) (I a : (Z → ℝ) → ℝ) (U : Set Z) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Z → ℝ, ContDiff ℝ ∞ f →
    (∫ x in U, (f x - a f)^2 ∂μ) ≤ C * I f

lemma square_int (h : Full μ S) {f : Z → ℝ} (df : ContDiff ℝ ∞ f) (c : ℝ) (U : Set Z) :
    Integrable (fun x => (f x - c)^2) (μ.restrict U) :=
  (h.integrable ((df.continuous.sub continuous_const).pow 2)).integrableOn

lemma square_shift {f : Z → ℝ} (h : Full μ S) (df : ContDiff ℝ ∞ f)
    (a b : ℝ) (U : Set Z) :
    (∫ x in U, (f x - a)^2 ∂μ) ≤
      2 * ((∫ x in U, (f x - b)^2 ∂μ) + μ.real U * (a-b)^2) := by
  have p := (square_int h df b U).add (integrable_const (μ:=μ.restrict U) ((a-b)^2))
  have q := integral_mono (square_int h df a U) (p.const_mul 2) (fun x => by
    change (f x - a)^2 ≤ 2 * ((f x - b)^2 + (a-b)^2)
    nlinarith [sq_nonneg ((f x - b) + (a-b))])
  rw [integral_const_mul,integral_add' (square_int h df b U) (integrable_const _),
    setIntegral_const,smul_eq_mul] at q
  exact q

lemma square_diff {f : Z → ℝ} (h : Full μ S) (df : ContDiff ℝ ∞ f)
    (a b : ℝ) (U V : Set Z) :
    μ.real (U ∩ V) * (a-b)^2 ≤
      2 * ((∫ x in U, (f x - a)^2 ∂μ) + (∫ x in V, (f x - b)^2 ∂μ)) := by
  let A := U ∩ V
  have q (c : ℝ) (W : Set Z) (s : A ⊆ W) :
      (∫ x in A, (f x - c)^2 ∂μ) ≤ ∫ x in W, (f x - c)^2 ∂μ :=
    setIntegral_mono_set (square_int h df c W) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hx => s hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (q a U inter_subset_left) (q b V inter_subset_right)) (by norm_num : (0:ℝ) ≤ 2))
  have p := (square_int h df a A).add (square_int h df b A)
  have z := integral_mono (integrable_const (μ:=μ.restrict A) ((a-b)^2))
    (p.const_mul 2) (fun x => by
      change (a-b)^2 ≤ 2 * ((f x - a)^2 + (f x - b)^2)
      nlinarith [sq_nonneg ((f x - a) + (f x - b))])
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add' (square_int h df a A)
    (square_int h df b A)] at z
  exact z

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
variable [IsFiniteMeasure μ] {S : Set Z} {I : (Z → ℝ) → ℝ}
  {a b : (Z → ℝ) → ℝ} {U V : Set Z}

lemma transfer (h : Full μ S) (ou : IsOpen U) (ov : IsOpen V)
    (pos : (S ∩ (U ∩ V)).Nonempty) (hu : Gap μ I a U) (hv : Gap μ I b V) :
    Gap μ I a V := by
  obtain ⟨A,hA,pa⟩ := hu
  obtain ⟨B,hB,pb⟩ := hv
  have m := h.positive (ou.inter ov) pos
  let K := (2*(A+B))/μ.real (U ∩ V)
  have nn : 0 ≤ K := by unfold K; positivity
  have nv : 0 ≤ μ.real V := ENNReal.toReal_nonneg
  refine ⟨2*(B+μ.real V*K),by positivity,fun f df => ?_⟩
  have w := (square_diff h df (a f) (b f) U V).trans (mul_le_mul_of_nonneg_left
    (add_le_add (pa f df) (pb f df)) (by norm_num))
  have d : (a f - b f)^2 ≤ K * I f := by
    rw [show K * I f = 2 * (A*I f + B*I f) / μ.real (U ∩ V) by unfold K; ring]
    exact (le_div_iff₀' m).mpr w
  refine (square_shift h df (a f) (b f) V).trans ?_
  rw [mul_assoc 2,add_mul,mul_assoc (μ.real V)]
  exact mul_le_mul_of_nonneg_left (add_le_add (pb f df) (mul_le_mul_of_nonneg_left d nv))
    (by norm_num)

lemma spread (h : Full μ S) (co : IsConnected S)
    (loc : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ b, Gap μ I b V) :
    ∃ a, ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧ Gap μ I a V := by
  obtain ⟨x,xs⟩ := co.1
  obtain ⟨U,ou,xu,a,r⟩ := loc x xs
  let A : Set Z := {x | ∃ V, IsOpen V ∧ x ∈ V ∧ Gap μ I a V}
  have op : IsOpen A := isOpen_iff_mem_nhds.mpr (by
    rintro y ⟨B,o,m,g⟩
    exact mem_of_superset (o.mem_nhds m) (fun z hz => ⟨B,o,hz,g⟩))
  have cov : S ⊆ A ∪ (closure (S ∩ A))ᶜ := by
    intro y ys
    by_cases k : y ∈ closure (S ∩ A)
    · obtain ⟨V,ov,hv,b,q⟩ := loc y ys
      obtain ⟨z,zv,zs,za⟩ := mem_closure_iff.mp k V ov hv
      obtain ⟨B,ob,zb,f⟩ := za
      exact Or.inl ⟨V,ov,hv,transfer h ob ov ⟨z,zs,zb,zv⟩ f q⟩
    · exact Or.inr k
  refine ⟨a,fun y ys => ?_⟩
  by_contra k
  have t : y ∈ (closure (S ∩ A))ᶜ := (cov ys).resolve_left k
  obtain ⟨z,zs,za,nz⟩ := co.2 _ _ op isClosed_closure.isOpen_compl cov
    ⟨x,xs,U,ou,xu,r⟩ ⟨y,ys,t⟩
  exact nz (subset_closure ⟨zs,za⟩)

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
variable [IsFiniteMeasure μ] {S : Set Z} {I : (Z → ℝ) → ℝ}
  {a b : (Z → ℝ) → ℝ} {U V : Set Z}

lemma full_gap (h : Full μ S) (co : IsConnected S)
    (loc : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ b, Gap μ I b V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Z → ℝ, ContDiff ℝ ∞ f →
      ∃ c : ℝ, (∫ x, (f x - c)^2 ∂μ) ≤ C * I f := by
  classical
  obtain ⟨b,good⟩ := spread h co loc
  choose V op m C nn est using fun x : ↥S => good x x.property
  have cov : S ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,m _⟩
  obtain ⟨s,sub⟩ := h.compact.elim_finite_subcover V op cov
  refine ⟨∑ i ∈ s, C i,Finset.sum_nonneg (fun i _ => nn i),fun f df => ⟨b f,?_⟩⟩
  let w (x : Z) := (f x - b f)^2
  have mw : Integrable w μ := h.integrable ((df.continuous.sub continuous_const).pow 2)
  let q (i : ↥S) := (V i).indicator w
  have iq (i) (_ : i ∈ s) : Integrable (q i) μ := mw.indicator (op i).measurableSet
  have le : w ≤ᵐ[μ] fun x => ∑ i ∈ s, q i x := by
    filter_upwards [h.carried] with x hx
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (sub hx)
    have a (j : ↥S) (_ : j ∈ s) : 0 ≤ q j x := by
      by_cases t : x ∈ V j
      · simpa only [q,indicator_of_mem t,w] using sq_nonneg (f x - b f)
      · simp [q,t]
    have r := Finset.single_le_sum a hi
    rw [show q i x = w x from indicator_of_mem mem _] at r
    exact r
  refine (integral_mono_ae mw (integrable_finsetSum _ iq) le).trans ?_
  rw [integral_finsetSum _ iq,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  rw [show q i = (V i).indicator w from rfl,integral_indicator (op i).measurableSet]
  exact est i f df

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {B : Set E} {f g : E → ℝ}

def point (y : E) (t : ℝ) (x : E) : E := (1 - t/2) • x + (t/2) • y
def speed (x y : E) : E := (-(1/2:ℝ)) • x + (1/2:ℝ) • y

lemma point_zero (x y : E) : point y 0 x = x := by simp [point]
lemma mid_symm (x y : E) : point y 1 x = point x 1 y := by
  simp only [point,show (1:ℝ)-1/2 = 1/2 by norm_num,add_comm]

lemma point_inside (cv : Convex ℝ B) {x y : E} (hx : x ∈ B) (hy : y ∈ B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : point y t x ∈ B :=
  cv hx hy (by linarith [ht.2] : 0 ≤ 1 - t/2) (by linarith [ht.1] : 0 ≤ t/2) (by ring)

lemma half_deriv (x y : E) (t : ℝ) :
    HasDerivAt (fun t => point y t x) (speed x y) t := by
  have d := (hasDerivAt_id' t).div_const (2:ℝ)
  exact ((d.const_sub 1).smul_const x).add (d.smul_const y)

lemma half_control (cv : Convex ℝ B) (df : ContDiff ℝ ∞ f) (dg : Continuous g)
    (ctrl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (fderiv ℝ f z (speed x y))^2 ≤ g z)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    (f (point y 1 x) - f x)^2 ≤ ∫ t in Icc (0:ℝ) 1, g (point y t x) := by
  let p (t : ℝ) := point y t x
  let v (t : ℝ) := fderiv ℝ f (p t) (speed x y)
  let a := f (point y 1 x) - f x
  have cp : Continuous p := by unfold p point; fun_prop
  have dv : Continuous v := (df.continuous_fderiv (by simp) |>.comp cp).clm_apply continuous_const
  have d (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) : HasDerivAt (f ∘ p) (v t) t :=
    ((df.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (half_deriv x y t)
  have eq : (∫ t in Icc (0:ℝ) 1, v t) = a := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt d (dv.intervalIntegrable _ _)]
    simp only [Function.comp_apply,p,point_zero,a]
  have iv := dv.continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have ig := (dg.comp cp).continuousOn.integrableOn_compact
    (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  have q := setIntegral_mono_on ((iv.const_mul (2*a)).sub (integrable_const (a^2))) ig
    measurableSet_Icc (fun t ht => by
      change 2 * a * v t - a^2 ≤ g (point y t x)
      have w : (v t)^2 ≤ g (point y t x) := ctrl _ hx _ hy _ (point_inside cv hx hy ht)
      nlinarith [sq_nonneg (a - v t)])
  rw [integral_sub' (iv.const_mul (2*a)) (integrable_const (a^2)),
    integral_const_mul,eq,setIntegral_const,Real.volume_real_Icc,smul_eq_mul] at q
  norm_num at q
  exact le_trans (show a^2 ≤ 2 * a * a - a^2 by nlinarith) (sub_le_iff_le_add.mpr q)

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {B : Set E} {f g : E → ℝ}

lemma dilate_control (cp : IsCompact B) (cv : Convex ℝ B) (dg : Continuous g)
    (nn : ∀ z ∈ B, 0 ≤ g z) {y : E} (hy : y ∈ B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in B, g (point y t x)) ≤ (2:ℝ)^Module.finrank ℝ E * ∫ x in B, g x := by
  let s : ℝ := 1 - t/2
  have a : 1/2 ≤ s := by unfold s;linarith [ht.2]
  have pos : 0 < s := by linarith
  let L := s • ContinuousLinearMap.id ℝ E
  have df (x : E) : HasFDerivAt (point y t) L x :=
    ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul s).add_const ((t/2) • y)
  have inj : InjOn (point y t) B := by
    intro x _ z _ e
    exact (smul_right_inj pos.ne').mp (add_right_cancel (show s • x + (t/2) • y =
      s • z + (t/2) • y from e))
  have sub : (point y t) '' B ⊆ B := by
    rintro x ⟨z,hz,rfl⟩
    exact point_inside cv hz hy ht
  have le : (∫ x in (point y t) '' B, g x) ≤ ∫ x in B, g x :=
    setIntegral_mono_set (dg.continuousOn.integrableOn_compact cp)
      ((ae_restrict_iff' cp.measurableSet).mpr (Eventually.of_forall nn))
      (Eventually.of_forall fun _ hx => sub hx)
  have eq := integral_image_eq_integral_abs_det_fderiv_smul volume cp.measurableSet
    (fun x _ => (df x).hasFDerivWithinAt) inj g
  have det : L.det = s^Module.finrank ℝ E := by
    change LinearMap.det (s • (LinearMap.id : E →ₗ[ℝ] E)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  rw [eq,det,abs_of_pos (pow_pos pos _),integral_smul,smul_eq_mul] at le
  have ge : 0 ≤ ∫ x in B, g (point y t x) :=
    setIntegral_nonneg cp.measurableSet (fun x hx => nn _ (point_inside cv hx hy ht))
  have z := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a
    (Module.finrank ℝ E)) ge).trans le
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at z
  exact z

lemma half_integral (cp : IsCompact B) (cv : Convex ℝ B) (df : ContDiff ℝ ∞ f)
    (dg : Continuous g) (nn : ∀ z ∈ B, 0 ≤ g z)
    (ctrl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (fderiv ℝ f z (speed x y))^2 ≤ g z)
    {y : E} (hy : y ∈ B) :
    (∫ x in B, (f (point y 1 x) - f x)^2) ≤
      (2:ℝ)^Module.finrank ℝ E * ∫ z in B, g z := by
  let G := fun (x : E) (t : ℝ) => g (point y t x)
  have c : Continuous (uncurry G) := by unfold G uncurry point; fun_prop
  have ig : Integrable (uncurry G) ((volume.restrict B).prod
      (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact c.continuousOn.integrableOn_compact (cp.prod isCompact_Icc)
  have cf : Continuous (fun x => (f (point y 1 x) - f x)^2) :=
    ((df.continuous.comp (show Continuous (point y 1) by unfold point; fun_prop)).sub df.continuous).pow _
  refine (setIntegral_mono_on (cf.continuousOn.integrableOn_compact cp)
    ig.integral_prod_left cp.measurableSet (fun x hx => half_control cv df dg ctrl hx hy)).trans ?_
  refine (integral_integral_swap ig).le.trans ?_
  let A := (2:ℝ)^Module.finrank ℝ E * ∫ z in B, g z
  have h := setIntegral_mono_on ig.integral_prod_right (integrable_const A)
    measurableSet_Icc (fun t ht => dilate_control cp cv dg nn hy ht)
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul] at h
  rw [sub_zero,max_eq_left zero_le_one,one_mul] at h
  exact h

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  {B : Set E} {f g : E → ℝ}

lemma symmetric_average (cp : IsCompact B) (pos : volume B ≠ 0)
    (D : E → E → ℝ) (dD : Continuous (uncurry D)) {A : ℝ}
    (bd : ∀ y ∈ B, (∫ x in B, D x y) ≤ A) :
    ∃ y ∈ B, (∫ x in B, D y x) ≤ A := by
  have i : Integrable (uncurry D) ((volume.restrict B).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact dD.continuousOn.integrableOn_compact (cp.prod cp)
  obtain ⟨x,hx,b⟩ := exists_le_setAverage pos cp.measure_lt_top.ne i.integral_prod_left
  have p : 0 < volume.real B := ENNReal.toReal_pos pos cp.measure_lt_top.ne
  have ic : IntegrableOn (fun _ => A) B := integrableOn_const cp.measure_lt_top.ne
  refine ⟨x,hx,b.trans ?_⟩
  rw [setAverage_eq,smul_eq_mul,inv_mul_le_iff₀ p]
  refine (integral_integral_swap i).le.trans ?_
  have q := setIntegral_mono_on i.integral_prod_right ic cp.measurableSet (fun x hx => bd x hx)
  rw [setIntegral_const,smul_eq_mul] at q
  exact q

theorem convex_gap (cp : IsCompact B) (cv : Convex ℝ B) (pos : volume B ≠ 0)
    (df : ContDiff ℝ ∞ f) (dg : Continuous g) (nn : ∀ z ∈ B, 0 ≤ g z)
    (ctrl : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, (fderiv ℝ f z (speed x y))^2 ≤ g z) :
    ∃ c : ℝ, (∫ x in B, (f x - c)^2) ≤
      (4 * (2:ℝ)^Module.finrank ℝ E) * ∫ z in B, g z := by
  let D (x y : E) := (f (point y 1 x) - f x)^2
  have cont := df.continuous
  have d : Continuous (uncurry D) := by unfold D point uncurry; fun_prop
  let A := (2:ℝ)^Module.finrank ℝ E * ∫ z in B, g z
  have bd (y : E) (hy : y ∈ B) : (∫ x in B, D x y) ≤ A :=
    half_integral cp cv df dg nn ctrl hy
  obtain ⟨y,hy,w⟩ := symmetric_average cp pos D d bd
  have h₁ : IntegrableOn (fun x => D x y) B :=
    (d.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact cp
  have h₂ : IntegrableOn (D y) B :=
    (d.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact cp
  have h₃ : IntegrableOn (fun x => (f x - f y)^2) B :=
    ((cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact cp
  have q := setIntegral_mono_on h₃ ((h₁.add h₂).const_mul 2) cp.measurableSet (fun x _ => by
    change (f x - f y)^2 ≤ 2 * (D x y + D y x)
    unfold D
    rw [mid_symm x y]
    nlinarith [sq_nonneg (2*f (point x 1 y) - f x - f y)])
  rw [integral_const_mul,integral_add' h₁ h₂] at q
  refine ⟨f y,q.trans ?_⟩
  rw [mul_assoc 4]
  change 2 * ((∫ x in B, D x y) + (∫ x in B, D y x)) ≤ 4*A
  linarith only [bd y hy,w]

end
end WeakGraph

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

abbrev R (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev Field (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  Z → Z →L[ℝ] Z →L[ℝ] ℝ

def e (i : Fin m) : R m := Pi.single i (1:ℝ)

lemma decompose (x : R m) : ∑ i, x i • e i = x := by
  funext j
  simp [e,Pi.single_apply,Finset.sum_apply]

def coord (A : Patch (R m) Z S) (y : R m) (i : Fin m) :=
  fderiv ℝ A.P y (e i)

def gram (b : Field Z) (A : Patch (R m) Z S) (y : R m) : Mat m :=
  Matrix.of (fun i j => b (A.P y) (coord A y i) (coord A y j))

def diff (A : Patch (R m) Z S) (f : Z → ℝ) (y : R m) : R m :=
  fun i => fderiv ℝ (f ∘ A.P) y (e i)

def move (C D : Patch (R m) Z S) := D.Q ∘ C.P

def rows (C D : Patch (R m) Z S) (y : R m) : Mat m :=
  Matrix.of (fun i => fderiv ℝ (move C D) y (e i))

def overlap (C D : Patch (R m) Z S) := C.U ∩ C.P ⁻¹' D.V

lemma move_smooth (C D : Patch (R m) Z S) : ContDiff ℝ ∞ (move C D) :=
  D.dq.comp C.dp

lemma move_mem {C D : Patch (R m) Z S} {y : R m} (h : y ∈ overlap C D) :
    move C D y ∈ overlap D C ∧ D.P (move C D y) = C.P y := by
  have u := C.inside _ h.1
  obtain ⟨m,q⟩ := D.right _ ⟨u.1,h.2⟩
  exact ⟨⟨m,show D.P (D.Q (C.P y)) ∈ C.V by rw [q]; exact u.2⟩,q⟩

lemma move_back {C D : Patch (R m) Z S} {y : R m} (h : y ∈ overlap C D) :
    move D C (move C D y) = y := by
  change C.Q (D.P (move C D y)) = _
  rw [(move_mem h).2,C.left _ h.1]

lemma move_inj (C D : Patch (R m) Z S) : InjOn (move C D) (overlap C D) :=
  fun _ hx _ hy eq => (move_back hx).symm.trans ((congrArg _ eq).trans (move_back hy))

lemma coord_change {C D : Patch (R m) Z S} {y : R m} (h : y ∈ overlap C D) (i : Fin m) :
    coord C y i = ∑ j, rows C D y i j • coord D (move C D y) j := by
  have op : IsOpen (overlap C D) := C.op.inter (D.ov.preimage C.dp.continuous)
  have eq : C.P =ᶠ[𝓝 y] (D.P ∘ move C D) := by
    filter_upwards [op.mem_nhds h] with z hz
    exact (move_mem hz).2.symm
  unfold coord
  rw [eq.fderiv_eq,fderiv_comp _ (D.dp.differentiable (by simp) _)
    ((move_smooth C D).differentiable (by simp) _),ContinuousLinearMap.comp_apply]
  rw [←decompose (fderiv ℝ (move C D) y (e i)),map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

variable {C D : Patch (R m) Z S} {y : R m}

lemma rows_det (C D : Patch (R m) Z S) (y : R m) :
    (rows C D y).det = (fderiv ℝ (move C D) y).det := by
  let L := (fderiv ℝ (move C D) y).toLinearMap
  have eq : (rows C D y)ᵀ = LinearMap.toMatrix' L := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [←Matrix.det_transpose,eq,LinearMap.det_toMatrix']

lemma gram_change (b : Field Z) (h : y ∈ overlap C D) :
    gram b C y = rows C D y * gram b D (move C D y) * (rows C D y)ᵀ := by
  ext i j
  rw [gram,Matrix.of_apply,coord_change h i,coord_change h j,map_sum,map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.transpose_apply,gram,Matrix.of_apply,(move_mem h).2]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma diff_local (C : Patch (R m) Z S) {f : Z → ℝ} (df : ContDiff ℝ ∞ f)
    (y : R m) (i : Fin m) :
    diff C f y i = fderiv ℝ f (C.P y) (coord C y i) := by
  rw [diff,fderiv_comp _ (df.differentiable (by simp) _) (C.dp.differentiable (by simp) _)]
  rfl

lemma diff_change {f : Z → ℝ} (df : ContDiff ℝ ∞ f) (h : y ∈ overlap C D) :
    diff C f y = rows C D y *ᵥ diff D f (move C D y) := by
  funext i
  rw [diff_local C df,coord_change h i,map_sum,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diff_local D df,(move_mem h).2,map_smul,smul_eq_mul]

def bil (A : Mat m) (x y : R m) : ℝ := x ⬝ᵥ A *ᵥ y

lemma bil_sum (A : Mat m) (x y : R m) :
    bil A x y = ∑ i, ∑ j, A i j * x i * y j := by
  simp only [bil,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bil_cov (M A : Mat m) (x y : R m) (h : M.det ≠ 0) :
    bil (M*A*Mᵀ)⁻¹ (M *ᵥ x) (M *ᵥ y) = bil A⁻¹ x y := by
  have t : Mᵀ * (M*A*Mᵀ)⁻¹ * M = A⁻¹ := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr h),
      one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),mul_one]
  unfold bil
  conv_lhs => lhs; rw [←Matrix.vecMul_transpose]
  rw [←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,t]

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

structure Box (S : Set Z) (b : Field Z) (m : ℕ) where
  c : Patch (R m) Z S
  z : 0 ∈ c.U
  small : c.U ⊆ Metric.ball 0 1
  ρ : R m → ℝ
  A : R m → Mat m
  dρ : ContDiff ℝ ∞ ρ
  dA : ∀ i j, ContDiff ℝ ∞ (fun y => A y i j)
  bounds : ∀ y ∈ c.U, 1/2 < ρ y ∧ ρ y < 2
  dens : ∀ y ∈ c.U, (ρ y)^2 = (gram b c y).det
  rel : ∀ y ∈ c.U, A y = ρ y • (gram b c y)⁻¹
  coerce : ∀ y ∈ c.U, ∀ v : R m, (∑ i, (v i)^2) ≤ 2 * bil (A y) v v

variable {b : Field Z} {C D : Box S b m} {y : R m}

lemma Box.pos (h : y ∈ C.c.U) : 0 < C.ρ y := by linarith [(C.bounds _ h).1]

lemma weight_change (h : y ∈ overlap C.c D.c) :
    C.ρ y = |(fderiv ℝ (move C.c D.c) y).det| * D.ρ (move C.c D.c y) := by
  have t : move C.c D.c y ∈ D.c.U := (move_mem h).1.1
  have p := Box.pos (C:=C) h.1
  have q := Box.pos (C:=D) t
  have eq : (C.ρ y)^2 =
      (|(fderiv ℝ (move C.c D.c) y).det| * D.ρ (move C.c D.c y))^2 := by
    rw [C.dens _ h.1,gram_change b h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      rows_det,mul_pow,sq_abs,D.dens _ t]
    ring
  exact (sq_eq_sq₀ p.le (mul_nonneg (abs_nonneg _) q.le)).mp eq

lemma box_regular (h : y ∈ overlap C.c D.c) : (rows C.c D.c y).det ≠ 0 := by
  have eq := weight_change (C:=C) (D:=D) h
  rw [rows_det]
  intro z
  rw [z,abs_zero,zero_mul] at eq
  exact (Box.pos (C:=C) h.1).ne' eq

def reading (C : Box S b m) (f g : Z → ℝ) (y : R m) :=
  bil (gram b C.c y)⁻¹ (diff C.c f y) (diff C.c g y)

lemma reading_move {f g : Z → ℝ} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (h : y ∈ overlap C.c D.c) :
    reading C f g y = reading D f g (move C.c D.c y) := by
  unfold reading
  rw [diff_change df h,diff_change dg h,gram_change b h,
    bil_cov _ _ _ _ (box_regular (C:=C) (D:=D) h)]

lemma bil_scale (A : Mat m) (v w : R m) (c : ℝ) : bil (c • A) v w = c * bil A v w := by
  simp only [bil_sum,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma Box.density (C : Box S b m) (f g : Z → ℝ) (hy : y ∈ C.c.U) :
    C.ρ y * reading C f g y = bil (C.A y) (diff C.c f y) (diff C.c g y) := by
  rw [C.rel _ hy,bil_scale]
  rfl

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}

def Box.area (C : Box S b m) : Measure (R m) :=
  (volume.restrict C.c.U).withDensity (fun y => ENNReal.ofReal (C.ρ y))

def Box.vol (C : Box S b m) : Measure Z := C.area.map C.c.P

def Box.region (C : Box S b m) (T : Set Z) := C.c.U ∩ C.c.P ⁻¹' T

lemma Box.region_meas (C : Box S b m) {T : Set Z} (ht : MeasurableSet T) :
    MeasurableSet (C.region T) :=
  C.c.op.measurableSet.inter (C.c.dp.continuous.measurable ht)

lemma Box.vol_apply (C : Box S b m) {T : Set Z} (ht : MeasurableSet T) :
    C.vol T = ∫⁻ y in C.region T, ENNReal.ofReal (C.ρ y) := by
  have mp := C.c.dp.continuous.measurable
  rw [vol,Measure.map_apply mp ht,area,withDensity_apply _ (mp ht),
    Measure.restrict_restrict (mp ht),inter_comm]
  rfl

lemma slide {T : Set Z} (h : T ⊆ D.c.V) :
    C.region T ⊆ overlap C.c D.c := fun _ e => ⟨e.1,h e.2⟩

lemma region_move {T : Set Z} (hc : T ⊆ C.c.V) (hd : T ⊆ D.c.V) :
    move C.c D.c '' C.region T = D.region T := by
  ext y
  constructor
  · rintro ⟨x,mx,rfl⟩
    have hx := slide (C:=C) hd mx
    obtain ⟨v,s⟩ := move_mem hx
    exact ⟨v.1,show D.c.P (move C.c D.c x) ∈ T by rw [s]; exact mx.2⟩
  · intro my
    have hy := slide (C:=D) hc my
    obtain ⟨v,s⟩ := move_mem hy
    refine ⟨_,⟨v.1,?_⟩,move_back hy⟩
    change C.c.P (move D.c C.c y) ∈ T
    rw [s]
    exact my.2

lemma vol_agrees {T : Set Z} (ht : MeasurableSet T) (hc : T ⊆ C.c.V) (hd : T ⊆ D.c.V) :
    C.vol T = D.vol T := by
  have md := (move_smooth C.c D.c).differentiable (by simp)
  rw [C.vol_apply ht,D.vol_apply ht,←region_move hc hd,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (C.region_meas ht)
      (fun x _ => (md x).hasFDerivAt.hasFDerivWithinAt) ((move_inj _ _).mono (slide hd))]
  refine setLIntegral_congr_fun (C.region_meas ht) (fun x hx => ?_)
  rw [weight_change (C:=C) (D:=D) (slide hd hx),ENNReal.ofReal_mul (abs_nonneg _)]

lemma Box.finite (C : Box S b m) : IsFiniteMeasure C.vol := by
  refine ⟨?_⟩
  rw [C.vol_apply MeasurableSet.univ]
  have a : volume (C.region univ) < ⊤ :=
    (measure_mono (inter_subset_left.trans C.small)).trans_lt measure_ball_lt_top
  have q := setLIntegral_mono' (μ:=volume) (C.region_meas MeasurableSet.univ)
    (f:=fun y => ENNReal.ofReal (C.ρ y)) (g:=fun _ => ENNReal.ofReal 2)
    (fun y hy => ENNReal.ofReal_le_ofReal (C.bounds _ hy.1).2.le)
  exact q.trans_lt (by rw [setLIntegral_const];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top a)

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}

lemma Box.localizes (C : Box S b m) {T : Set Z} (ht : MeasurableSet T) {U : Set Z}
    (hu : MeasurableSet U) (s : S ∩ C.c.V ⊆ U) :
    C.vol (T ∩ U) = C.vol T := by
  rw [C.vol_apply (ht.inter hu),C.vol_apply ht]
  have eq : C.region (T ∩ U) = C.region T := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,s (C.c.inside x h.1)⟩⟩
  rw [eq]

def cover (s : Finset (Box S b m)) := ⋃ C ∈ s, C.c.V

lemma cover_meas (s : Finset (Box S b m)) : MeasurableSet (cover s) :=
  (isOpen_biUnion (fun C _ => C.c.ov)).measurableSet

lemma partial_volume (s : Finset (Box S b m)) :
    ∃ μ : Measure Z, IsFiniteMeasure μ ∧
      ∀ C : Box S b m, ∀ T : Set Z, MeasurableSet T → T ⊆ C.c.V →
        μ T = C.vol (T ∩ cover s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,inferInstance,fun C T _ _ => by simp [cover]⟩
  | insert C s _ ih =>
    obtain ⟨μ,hμ,h⟩ := ih
    haveI := C.finite
    refine ⟨C.vol + μ.restrict C.c.Vᶜ,inferInstance,fun D T ht t => ?_⟩
    have o := C.c.ov.measurableSet
    have z : T ∩ cover (insert C s) = (T ∩ C.c.V) ∪ ((T ∩ C.c.Vᶜ) ∩ cover s) := by
      rw [show cover (insert C s) = C.c.V ∪ cover s by simp [cover]]
      grind
    have dis : Disjoint (T ∩ C.c.V) ((T ∩ C.c.Vᶜ) ∩ cover s) :=
      disjoint_left.mpr (fun _ hx hy => hy.1.2 hx.2)
    rw [Measure.add_apply,Measure.restrict_apply ht,z,
      measure_union dis ((ht.inter o.compl).inter (cover_meas s)),
      h D _ (ht.inter o.compl) (inter_subset_left.trans t),
      ←C.localizes ht o inter_subset_right,
      vol_agrees (C:=C) (D:=D) (ht.inter o) inter_subset_right (inter_subset_left.trans t)]

def Covers (S : Set Z) (b : Field Z) (m : ℕ) : Prop :=
  ∀ z ∈ S, ∃ C : Box S b m, z ∈ C.c.V

lemma local_volume (cp : IsCompact S) (cov : Covers S b m) :
    ∃ μ : Measure Z, IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧
      ∀ C : Box S b m, μ.restrict C.c.V = C.vol := by
  have h : S ⊆ ⋃ C : Box S b m, C.c.V := fun _ hz => mem_iUnion.mpr (cov _ hz)
  obtain ⟨s,hs⟩ := cp.elim_finite_subcover _ (fun C => C.c.ov) h
  obtain ⟨μ,fin,a⟩ := partial_volume s
  refine ⟨μ.restrict S,inferInstance,ae_restrict_mem cp.measurableSet,fun C => ?_⟩
  ext T ht
  rw [Measure.restrict_apply ht,Measure.restrict_apply (ht.inter C.c.ov.measurableSet),
    a C _ ((ht.inter C.c.ov.measurableSet).inter cp.measurableSet)
      (inter_subset_left.trans inter_subset_right),
    C.localizes ((ht.inter C.c.ov.measurableSet).inter cp.measurableSet)
      (cover_meas s) (inter_subset_left.trans hs),
    C.localizes (ht.inter C.c.ov.measurableSet) cp.measurableSet inter_subset_left,
    C.localizes ht C.c.ov.measurableSet inter_subset_right]

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}

lemma Box.dominates (C : Box S b m) :
    volume.restrict C.c.U ≤ ENNReal.ofReal 2 • C.area := by
  have aux : (1 : R m → ℝ≥0∞) ≤ᵐ[volume.restrict C.c.U]
      ENNReal.ofReal 2 • (fun y => ENNReal.ofReal (C.ρ y)) := by
    filter_upwards [ae_restrict_mem C.c.op.measurableSet] with y hy
    change 1 ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C.ρ y)
    rw [←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(C.bounds _ hy).1])
  have q := withDensity_mono aux
  rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top] at q
  rw [withDensity_one] at q
  exact q

lemma Box.vol_pos (C : Box S b m) {x : Z} {T : Set Z} (ht : IsOpen T) (xt : x ∈ T)
    (hx : x ∈ S ∩ C.c.V) : 0 < C.vol T := by
  rw [vol,Measure.map_apply C.c.dp.continuous.measurable ht.measurableSet]
  have p : 0 < volume (C.c.P ⁻¹' T ∩ C.c.U) := by
    obtain ⟨u,v⟩ := C.c.right _ hx
    apply IsOpen.measure_pos _ ((ht.preimage C.c.dp.continuous).inter C.c.op)
    exact ⟨C.c.Q x,show C.c.P (C.c.Q x) ∈ T by rwa [v],u⟩
  rw [←Measure.restrict_apply (C.c.dp.continuous.measurable ht.measurableSet)] at p
  have h := p.trans_le (C.dominates (C.c.P ⁻¹' T))
  rw [Measure.smul_apply,smul_eq_mul] at h
  exact pos_of_ne_zero (fun z => by rw [z,mul_zero] at h;exact (lt_irrefl _) h)

structure Atlas (S : Set Z) (b : Field Z) (m : ℕ) (μ : Measure Z) : Prop where
  cov : Covers S b m
  full : Full μ S
  vol : ∀ C : Box S b m, μ.restrict C.c.V = C.vol

lemma construct (cp : IsCompact S) (cov : Covers S b m) :
    ∃ μ : Measure Z, IsFiniteMeasure μ ∧ Atlas S b m μ := by
  obtain ⟨μ,fin,hμ,q⟩ := local_volume cp cov
  refine ⟨μ,fin,cov,⟨cp,hμ,?_⟩,q⟩
  rintro V o ⟨x,hx,xv⟩
  obtain ⟨C,hit⟩ := cov x hx
  have l : 0 < (μ.restrict C.c.V) V := by
    rw [q]; exact C.vol_pos o xv ⟨hx,hit⟩
  exact ENNReal.toReal_pos (l.trans_le (Measure.restrict_le_self V)).ne' (measure_ne_top _ _)

variable {μ : Measure Z}
lemma Atlas.local_L2 (H : Atlas S b m μ) (C : Box S b m) {u : Z → ℝ}
    (hu : MemLp u 2 μ) : MemLp (u ∘ C.c.P) 2 (volume.restrict C.c.U) := by
  have s := hu.mono_measure (Measure.restrict_le_self (s:=C.c.V))
  rw [H.vol] at s
  have r := (memLp_map_measure_iff (μ:=C.area) s.aestronglyMeasurable
    C.c.dp.continuous.aemeasurable).mp s
  exact r.of_measure_le_smul ENNReal.ofReal_ne_top C.dominates

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}

lemma Atlas.integrate (H : Atlas S b m μ) (C : Box S b m)
    {T : Set Z} (t : T ⊆ C.c.V) (ht : MeasurableSet T) (hf : Integrable f μ) :
    (∫ x in T, f x ∂μ) = ∫ y in C.region T, C.ρ y * f (C.c.P y) := by
  have map : μ.restrict T = ((volume.restrict (C.region T)).withDensity
      (fun y => ENNReal.ofReal (C.ρ y))).map C.c.P := by
    have mp := C.c.dp.continuous.measurable
    have ho := congrArg (fun ν : Measure Z => ν.restrict T) (H.vol C)
    dsimp only [Box.vol,Box.area] at ho
    rw [Measure.restrict_restrict ht,inter_eq_self_of_subset_left t,Measure.restrict_map mp ht,
      restrict_withDensity (mp ht),Measure.restrict_restrict (mp ht),inter_comm] at ho
    exact ho
  have mf : Integrable f (μ.restrict T) := hf.integrableOn
  rw [map] at mf ⊢
  rw [integral_map C.c.dp.continuous.aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (C.dρ.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (C.region_meas ht) (fun y hy => ?_)
  rw [ENNReal.toReal_ofReal (Box.pos (C:=C) hy.1).le,smul_eq_mul]

lemma Atlas.on_box (H : Atlas S b m μ) (C : Box S b m) (hf : Integrable f μ) :
    (∫ x in C.c.V, f x ∂μ) = ∫ y in C.c.U, C.ρ y * f (C.c.P y) := by
  rw [H.integrate C Subset.rfl C.c.ov.measurableSet hf]
  have h : C.region C.c.V = C.c.U :=
    inter_eq_self_of_subset_left (fun _ hy => (C.c.inside _ hy).2)
  rw [h]

lemma Atlas.focus (H : Atlas S b m μ) (C : Box S b m) (hf : Integrable f μ)
    (z : ∀ x ∈ S, x ∉ C.c.V → f x = 0) :
    (∫ x, f x ∂μ) = ∫ y in C.c.U, C.ρ y * f (C.c.P y) := by
  rw [←H.on_box C hf,←integral_indicator C.c.ov.measurableSet]
  apply integral_congr_ae
  filter_upwards [H.full.carried] with x hx
  by_cases i : x ∈ C.c.V
  · rw [indicator_of_mem i]
  · rw [indicator_of_notMem i,z _ hx i]

lemma diff_smooth (C : Patch (R m) Z S) (df : ContDiff ℝ ∞ f) (i : Fin m) :
    ContDiff ℝ ∞ (fun y => diff C f y i) :=
  ((df.comp C.dp).fderiv_right (by simp)).clm_apply contDiff_const

def pair (C : Box S b m) (f g : Z → ℝ) (y : R m) : ℝ :=
  bil (C.A y) (diff C.c f y) (diff C.c g y)

lemma pair_smooth (C : Box S b m) (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pair C f g) := by
  unfold pair
  simp_rw [bil_sum]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((C.dA i j).mul (diff_smooth _ df i)).mul (diff_smooth _ dg j)

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}

def Atlas.gamma (H : Atlas S b m μ) (f g : Z → ℝ) (x : Z) : ℝ := by
  classical
  exact if h : x ∈ S then
    let C := (H.cov x h).choose
    reading C f g (C.c.Q x)
  else 0

lemma Atlas.val_at (H : Atlas S b m μ) (C : Box S b m) (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) {x : Z} (h : x ∈ S ∩ C.c.V) :
    H.gamma f g x = reading C f g (C.c.Q x) := by
  classical
  simp only [gamma,dif_pos h.1]
  let D := (H.cov x h.1).choose
  have d : x ∈ S ∩ D.c.V := ⟨h.1,(H.cov x h.1).choose_spec⟩
  obtain ⟨u,v⟩ := D.c.right _ d
  have i : D.c.Q x ∈ overlap D.c C.c :=
    ⟨u,show D.c.P (D.c.Q x) ∈ C.c.V by rw [v]; exact h.2⟩
  have q := reading_move (C:=D) (D:=C) df dg i
  rw [show move D.c C.c (D.c.Q x) = C.c.Q x by simp [move,v]] at q
  exact q

lemma Atlas.val_coord (H : Atlas S b m μ) (C : Box S b m) (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) (hy : y ∈ C.c.U) :
    C.ρ y * H.gamma f g (C.c.P y) = pair C f g y := by
  rw [H.val_at C df dg (C.c.inside _ hy),C.c.left _ hy,C.density f g hy]
  rfl

lemma Atlas.val_div (H : Atlas S b m μ) (C : Box S b m) (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) {x : Z} (h : x ∈ S ∩ C.c.V) :
    H.gamma f g x = pair C f g (C.c.Q x) / C.ρ (C.c.Q x) := by
  obtain ⟨m,e⟩ := C.c.right _ h
  refine (eq_div_iff (Box.pos (C:=C) m).ne').mpr ?_
  have a := H.val_coord C df dg m
  rwa [e,mul_comm] at a

lemma Atlas.gamma_cont (H : Atlas S b m μ) (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) : ContinuousOn (H.gamma f g) S := by
  intro x hx
  obtain ⟨C,hit⟩ := H.cov _ hx
  have hs : x ∈ S ∩ C.c.V := ⟨hx,hit⟩
  have p := ((pair_smooth C df dg).comp C.c.dq).continuous.continuousAt (x:=x)
  have q := (C.dρ.comp C.c.dq).continuous.continuousAt (x:=x)
  refine (p.div q (Box.pos (C:=C) (C.c.right _ hs).1).ne').continuousWithinAt.congr_of_eventuallyEq
    ?_ (H.val_div C df dg hs)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (C.c.ov.mem_nhds hit)]
    with y ys yv
  exact H.val_div C df dg ⟨ys,yv⟩

lemma Atlas.gamma_int [IsFiniteMeasure μ] (H : Atlas S b m μ) (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) : Integrable (H.gamma f g) μ := by
  have p := (H.gamma_cont df dg).integrableOn_compact (μ:=μ) H.full.compact
  unfold IntegrableOn at p
  rwa [Measure.restrict_eq_self_of_ae_mem H.full.carried] at p

lemma pair_nonneg (C : Box S b m) (hy : y ∈ C.c.U) (f : Z → ℝ) :
    0 ≤ pair C f f y := by
  let u := diff C.c f y
  have q : 0 ≤ ∑ i, (u i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_right (q.trans (C.coerce _ hy u)) (by norm_num : (0:ℝ)<2)

lemma Atlas.gamma_nonneg (H : Atlas S b m μ) (df : ContDiff ℝ ∞ f) :
    0 ≤ᵐ[μ] H.gamma f f := by
  filter_upwards [H.full.carried] with x hx
  obtain ⟨C,hc⟩ := H.cov x hx
  have m := (C.c.right _ ⟨hx,hc⟩).1
  rw [Pi.zero_apply,H.val_div C df df ⟨hx,hc⟩]
  exact div_nonneg (pair_nonneg C m _) (Box.pos (C:=C) m).le

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}

lemma diff_add (C : Patch (R m) Z S) (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (y : R m) : diff C (f+g) y = diff C f y + diff C g y := by
  funext i
  rw [diff_local C (show ContDiff ℝ ∞ (f+g) from df.add dg),fderiv_add (df.differentiable (by simp) _)
    (dg.differentiable (by simp) _),Pi.add_apply,diff_local C df,diff_local C dg]
  rfl

lemma diff_smul (C : Patch (R m) Z S) (df : ContDiff ℝ ∞ f) (c : ℝ)
    (y : R m) : diff C (c • f) y = c • diff C f y := by
  funext i
  have h : ContDiff ℝ ∞ (c • f) := contDiff_const.smul df
  rw [diff_local C h,fderiv_const_smul (df.differentiable (by simp) _),
    Pi.smul_apply,diff_local C df]
  rfl

lemma diff_const (C : Patch (R m) Z S) (c : ℝ) (y : R m) :
    diff C (fun _ => c) y = 0 := by
  funext i
  rw [diff_local C contDiff_const]
  change fderiv ℝ (const Z c) _ _ = _
  rw [fderiv_const];rfl

def Atlas.energy (H : Atlas S b m μ) (f g : Z → ℝ) := ∫ x, H.gamma f g x ∂μ

lemma Atlas.energy_add [IsFiniteMeasure μ] (H : Atlas S b m μ)
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (dv : ContDiff ℝ ∞ v) :
    H.energy (f+g) v = H.energy f v + H.energy g v := by
  unfold energy
  rw [←integral_add (H.gamma_int df dv) (H.gamma_int dg dv)]
  apply integral_congr_ae
  filter_upwards [H.full.carried] with x hx
  obtain ⟨C,hc⟩ := H.cov _ hx
  have p := H.val_at C (show ContDiff ℝ ∞ (f+g) from df.add dg) dv ⟨hx,hc⟩
  rw [p,H.val_at C df dv ⟨hx,hc⟩,H.val_at C dg dv ⟨hx,hc⟩]
  simp only [reading,diff_add _ df dg,bil,add_dotProduct]

lemma Atlas.energy_smul (H : Atlas S b m μ) (c : ℝ) (df : ContDiff ℝ ∞ f)
    (dv : ContDiff ℝ ∞ v) : H.energy (c • f) v = c * H.energy f v := by
  unfold energy
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [H.full.carried] with x hx
  obtain ⟨C,hc⟩ := H.cov _ hx
  have p := H.val_at C (show ContDiff ℝ ∞ (c • f) from contDiff_const.smul df) dv ⟨hx,hc⟩
  rw [p,H.val_at C df dv ⟨hx,hc⟩]
  simp only [reading,diff_smul _ df,bil,smul_dotProduct,smul_eq_mul]

lemma Atlas.energy_one (H : Atlas S b m μ) (df : ContDiff ℝ ∞ f) :
    H.energy f (fun _ => 1) = 0 := by
  refine (integral_eq_zero_of_ae ?_)
  filter_upwards [H.full.carried] with x hx
  obtain ⟨C,hc⟩ := H.cov _ hx
  rw [H.val_at C df contDiff_const ⟨hx,hc⟩]
  simp only [reading,diff_const,bil,Matrix.mulVec_zero,dotProduct_zero,Pi.zero_apply]

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}

lemma speed_norm {x y : R m} (hx : x ∈ C.c.U) (hy : y ∈ C.c.U) :
    ‖speed x y‖ ≤ 1 := by
  have h (z : R m) (hz : z ∈ C.c.U) : ‖z‖ < 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using C.small hz
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith [h x hx,h y hy]

lemma Box.control (C : Box S b m) (f : Z → ℝ) (x : R m) (hx : x ∈ C.c.U)
    (y : R m) (hy : y ∈ C.c.U) (z : R m) (hz : z ∈ C.c.U) :
    (fderiv ℝ (f ∘ C.c.P) z (speed x y))^2 ≤ (m:ℝ) * 2 * pair C f f z := by
  let w := speed x y
  let a := diff C.c f z
  have eq : fderiv ℝ (f ∘ C.c.P) z w = ∑ i, w i * a i := by
    conv_lhs => rw [←decompose w,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have nw : ∑ i, (w i)^2 ≤ (m:ℝ) := by
    have r (i : Fin m) : (w i)^2 ≤ 1 := by
      have q := (norm_le_pi_norm w i).trans (speed_norm (C:=C) hx hy)
      simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) q 2
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => r i)
  rw [show speed x y = w from rfl,eq,mul_assoc]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ w a).trans
    (mul_le_mul nw (C.coerce z hz a) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

lemma Box.gap (C : Box S b m) (df : ContDiff ℝ ∞ f) {B : Set (R m)} (cp : IsCompact B)
    (cv : Convex ℝ B) (p : volume B ≠ 0) (sub : B ⊆ C.c.U) :
    ∃ c : ℝ, (∫ y in B, (f (C.c.P y) - c)^2) ≤
      ((4 * (2:ℝ)^Module.finrank ℝ (R m)) * ((m:ℝ)*2)) * ∫ y in B, pair C f f y := by
  let g := fun y => ((m:ℝ)*2) * pair C f f y
  have dg : Continuous g := continuous_const.mul (pair_smooth C df df).continuous
  obtain ⟨c,bc⟩ := convex_gap cp cv p (df.comp C.c.dp) dg
    (fun y hy => mul_nonneg (by positivity) (pair_nonneg C (sub hy) _))
    (fun x hx y hy z hz => C.control f x (sub hx) y (sub hy) z (sub hz))
  unfold g at bc
  rw [integral_const_mul,←mul_assoc] at bc
  exact ⟨c,bc⟩

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}

variable [IsFiniteMeasure μ]

lemma Atlas.bound_region (H : Atlas S b m μ) (C : Box S b m)
    {B : Set (R m)} (cp : IsCompact B) (sub : B ⊆ C.c.U) (df : ContDiff ℝ ∞ f) :
    (∫ y in B, pair C f f y) ≤ H.energy f f := by
  have d := H.gamma_int df df
  have q : (∫ x in C.c.V, H.gamma f f x ∂μ) ≤ H.energy f f :=
    setIntegral_le_integral d (H.gamma_nonneg df)
  rw [H.on_box C d] at q
  have a : (∫ y in C.c.U, C.ρ y * H.gamma f f (C.c.P y)) =
      ∫ y in C.c.U, pair C f f y :=
    setIntegral_congr_fun C.c.op.measurableSet fun _ hy => H.val_coord C df df hy
  rw [a] at q
  have k : IntegrableOn (pair C f f) C.c.U :=
    ((pair_smooth C df df).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set (C.small.trans Metric.ball_subset_closedBall)
  exact (setIntegral_mono_set k ((ae_restrict_iff' C.c.op.measurableSet).mpr
    (Eventually.of_forall fun _ hy => pair_nonneg C hy f))
    (Eventually.of_forall fun _ h => sub h)).trans q

lemma Atlas.bound_local (H : Atlas S b m μ) (C : Box S b m)
    {B : Set (R m)} (cp : IsCompact B) {V : Set Z} (op : IsOpen V) (sub : V ⊆ C.c.V)
    (reg : C.region V ⊆ B) (df : ContDiff ℝ ∞ f) (c : ℝ) :
    (∫ x in V, (f x - c)^2 ∂μ) ≤ 2 * ∫ y in B, (f (C.c.P y) - c)^2 := by
  let q := fun y => (f (C.c.P y) - c)^2
  have d : Continuous q := ((df.continuous.comp C.c.dp.continuous).sub continuous_const).pow 2
  have h : IntegrableOn q B := d.continuousOn.integrableOn_compact cp
  have j : Integrable (fun x => (f x - c)^2) μ := H.full.integrable ((df.continuous.sub (continuous_const (y:=c))).pow 2)
  rw [H.integrate C sub op.measurableSet j]
  have it := (C.dρ.continuous.mul d).continuousOn.integrableOn_compact (μ:=volume) cp
  refine (setIntegral_mono_on (it.mono_set reg) ((h.mono_set reg).const_mul 2)
    (C.region_meas op.measurableSet) (fun y hy =>
      mul_le_mul_of_nonneg_right (C.bounds _ hy.1).2.le (sq_nonneg _))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set h
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ ht => reg ht))
    (by norm_num)

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C D : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}

variable [IsFiniteMeasure μ]

lemma Atlas.local_gap (H : Atlas S b m μ) (x : Z) (hx : x ∈ S) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ a, Gap μ (fun f => H.energy f f) a V := by
  classical
  obtain ⟨C,hit⟩ := H.cov _ hx
  let z := C.c.Q x
  have t : z ∈ C.c.U := (C.c.right _ ⟨hx,hit⟩).1
  obtain ⟨r,pr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (C.c.op.mem_nhds t)
  let B := Metric.closedBall z r
  let V := C.c.V ∩ C.c.Q ⁻¹' Metric.ball z r
  have cp : IsCompact B := isCompact_closedBall _ _
  have cv : Convex ℝ B := convex_closedBall _ _
  have pos : volume B ≠ 0 :=
    ((Metric.isOpen_ball.measure_pos volume ⟨z,Metric.mem_ball_self pr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
  have o : IsOpen V := C.c.ov.inter (Metric.isOpen_ball.preimage C.c.dq.continuous)
  have reg : C.region V ⊆ B := by
    rintro y ⟨hy,hv⟩
    have mem : C.c.Q (C.c.P y) ∈ Metric.ball z r := hv.2
    rw [C.c.left _ hy] at mem
    exact Metric.ball_subset_closedBall mem
  let K := (4 * (2:ℝ)^Module.finrank ℝ (R m)) * ((m:ℝ)*2)
  have k : 0 ≤ K := by unfold K; positivity
  have est (f : Z → ℝ) (df : ContDiff ℝ ∞ f) :
      ∃ a : ℝ, (∫ y in V, (f y - a)^2 ∂μ) ≤ (2*K) * H.energy f f := by
    obtain ⟨a,ha⟩ := C.gap df cp cv pos sub
    refine ⟨a,(H.bound_local C cp o inter_subset_left reg df a).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ha.trans (mul_le_mul_of_nonneg_left (H.bound_region C cp sub df) k)) (by norm_num)
  choose! a ha using est
  exact ⟨V,o,⟨hit,Metric.mem_ball_self pr⟩,a,2*K,by positivity,ha⟩

def Atlas.form (H : Atlas S b m μ) (co : IsConnected S) : Form μ where
  toL f df := H.full.inL df.continuous
  energy := H.energy
  add := H.energy_add
  smul c _ _ df dg := H.energy_smul c df dg
  vanish := H.energy_one
  gap := full_gap H.full co H.local_gap

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}
variable {φ ψ : R m → ℝ}
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

open scoped Manifold

lemma Box.lift (C : Box S b m) (dφ : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (s : tsupport φ ⊆ C.c.U) :
    ∃ F : Z → ℝ, ContDiff ℝ ∞ F ∧ tsupport F ⊆ C.c.V ∧
      EqOn (F ∘ C.c.P) φ C.c.U := by
  have t : C.c.P '' tsupport φ ⊆ C.c.V := by
    rintro _ ⟨y,hy,rfl⟩
    exact (C.c.inside _ (s hy)).2
  have dis : Disjoint C.c.Vᶜ (C.c.P '' tsupport φ) :=
    disjoint_left.mpr fun _ hx hy => hx (t hy)
  obtain ⟨w,z,r,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,Z)
    C.c.ov.isClosed_compl (k.image C.c.dp.continuous).isClosed dis (n:=⊤)
  let F (x : Z) := w x * φ (C.c.Q x)
  refine ⟨F,(contMDiff_iff_contDiff.mp w.contMDiff).mul (dφ.comp C.c.dq),?_,?_⟩
  · intro x hx
    by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [z.filter_mono (nhds_le_nhdsSet (show x ∈ C.c.Vᶜ from h))] with y hy
    change w y * _ = (0:ℝ)
    rw [hy,zero_mul]
  · intro y hy
    change w (C.c.P y) * φ (C.c.Q (C.c.P y)) = φ y
    rw [C.c.left _ hy]
    by_cases h : φ y = 0
    · rw [h,mul_zero]
    rw [r.self_of_nhdsSet _ (mem_image_of_mem C.c.P (subset_tsupport φ h)),one_mul]

def D (i : Fin m) (φ : R m → ℝ) (y : R m) := fderiv ℝ φ y (e i)
def flux (C : Box S b m) (φ : R m → ℝ) (i j : Fin m) : R m → ℝ :=
  (fun y => C.A y i j) * D i φ
def lapTest (C : Box S b m) (φ : R m → ℝ) (y : R m) :=
  ∑ i, ∑ j, D j (flux C φ i j) y

lemma flux_smooth (C : Box S b m) (dφ : ContDiff ℝ ∞ φ) (i j : Fin m) :
    ContDiff ℝ ∞ (flux C φ i j) :=
  (C.dA i j).mul (derivative_smooth dφ _)

lemma residual_support (C : Box S b m) (φ : R m → ℝ) :
    tsupport (lapTest C φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (support_operator e (fun i j y => C.A y i j) φ h)

lemma residual_smooth (C : Box S b m) (dφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (lapTest C φ) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    derivative_smooth (flux_smooth C dφ i j) _

lemma residual_lift (C : Box S b m) (dφ : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (s : tsupport φ ⊆ C.c.U) :
    ∃ K : Z → ℝ, ContDiff ℝ ∞ K ∧ tsupport K ⊆ C.c.V ∧
      ∀ y ∈ C.c.U, C.ρ y * K (C.c.P y) = lapTest C φ y := by
  let h := lapTest C φ / C.ρ
  have a := residual_support C φ
  have u : tsupport h ⊆ tsupport φ := by
    unfold h; rw [div_eq_mul_inv];exact tsupport_mul_subset_left.trans a
  have dh : ContDiff ℝ ∞ h := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases m : y ∈ tsupport φ
    · exact (residual_smooth C dφ).contDiffAt.div C.dρ.contDiffAt (Box.pos (C:=C) (s m)).ne'
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun hy => m (u hy))
  obtain ⟨K,dK,sK,eq⟩ := C.lift dh (k.of_isClosed_subset (isClosed_tsupport _) u) (u.trans s)
  refine ⟨K,dK,sK,fun y hy => ?_⟩
  rw [show K (C.c.P y) = lapTest C φ y / C.ρ y from eq hy]
  exact mul_div_cancel₀ _ (Box.pos (C:=C) hy).ne'

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}
variable {φ ψ : R m → ℝ}
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

def dir (C : Box S b m) (φ ψ : R m → ℝ) (y : R m) :=
  ∑ i, ∑ j, D j ψ y * flux C φ i j y

lemma dir_zero (C : Box S b m) (ψ : R m → ℝ) (hy : y ∉ tsupport φ) :
    dir C φ ψ y = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp only [flux,Pi.mul_apply,D,fderiv_of_notMem_tsupport ℝ hy,
    _root_.zero_apply,mul_zero]

lemma dir_chart (C : Box S b m) (g : Z → ℝ)
    (eq : EqOn (f ∘ C.c.P) φ C.c.U) (h : y ∈ C.c.U) :
    pair C f g y = dir C φ (g ∘ C.c.P) y := by
  have w : (f ∘ C.c.P) =ᶠ[𝓝 y] φ :=
    by filter_upwards [C.c.op.mem_nhds h] with z hz using eq hz
  rw [pair,bil_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [flux,Pi.mul_apply,diff,D,w.fderiv_eq]
  exact mul_comm _ _

lemma dir_parts (C : Box S b m) (dφ : ContDiff ℝ ∞ φ)
    (k : HasCompactSupport φ) (dψ : ContDiff ℝ ∞ ψ) :
    (∫ y, ψ y * lapTest C φ y) = -(∫ y, dir C φ ψ y) := by
  let P (p : Fin m × Fin m) := D p.2 (flux C φ p.1 p.2)
  let Q (p : Fin m × Fin m) (y : R m) := D p.2 ψ y * flux C φ p.1 p.2 y
  have cp (p : Fin m × Fin m) : HasCompactSupport (flux C φ p.1 p.2) :=
    (k.fderiv_apply ℝ (e p.1)).mul_left
  have ip (p : Fin m × Fin m) : Integrable (fun y => ψ y * P p y) :=
    multiply_integrable dψ (derivative_smooth (flux_smooth C dφ p.1 p.2) _)
      ((cp p).fderiv_apply ℝ _)
  have iq (p : Fin m × Fin m) : Integrable (Q p) :=
    multiply_integrable (derivative_smooth dψ _) (flux_smooth C dφ p.1 p.2) (cp p)
  have h : (∫ y, ψ y * ∑ p, P p y) = -(∫ y, ∑ p, Q p y) := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun p _ => ip p),integral_finsetSum _ (fun p _ => iq p),
      ←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => parts dψ (flux_smooth C dφ p.1 p.2) (cp p) _)
  simpa only [Fintype.sum_prod_type,P,Q,lapTest,dir] using h

lemma dir_restrict (C : Box S b m) (dφ : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
    (s : tsupport φ ⊆ C.c.U) (dψ : ContDiff ℝ ∞ ψ) :
    (∫ y in C.c.U, ψ y * lapTest C φ y) = -(∫ y in C.c.U, dir C φ ψ y) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero,dir_parts C dφ k dψ]
  · exact fun _ hy => dir_zero C ψ (fun i => hy (s i))
  · intro y hy
    have z : lapTest C φ y = 0 := notMem_support.mp (fun i =>
      hy (s (residual_support C φ (subset_tsupport _ i))))
    rw [z,mul_zero]

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}
variable {φ ψ : R m → ℝ}
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

variable [IsFiniteMeasure μ]

lemma Atlas.outside (H : Atlas S b m μ) (C : Box S b m) (df : ContDiff ℝ ∞ f)
    (s : tsupport f ⊆ C.c.V) (dv : ContDiff ℝ ∞ v) (x : Z) (hx : x ∈ S)
    (h : x ∉ C.c.V) : H.gamma f v x = 0 := by
  obtain ⟨B,hB⟩ := H.cov x hx
  have m : x ∉ tsupport f := fun t => h (s t)
  have z : diff B.c f (B.c.Q x) = 0 := by
    funext i
    rw [diff_local _ df,(B.c.right _ ⟨hx,hB⟩).2,fderiv_of_notMem_tsupport ℝ m]
    rfl
  rw [H.val_at B df dv ⟨hx,hB⟩,reading,z,bil,zero_dotProduct]

lemma Atlas.energy_local (H : Atlas S b m μ) (C : Box S b m) (df : ContDiff ℝ ∞ f)
    (s : tsupport f ⊆ C.c.V) (eq : EqOn (f ∘ C.c.P) φ C.c.U) (dv : ContDiff ℝ ∞ v) :
    H.energy f v = ∫ y in C.c.U, dir C φ (v ∘ C.c.P) y := by
  rw [energy,H.focus C (H.gamma_int df dv) (H.outside C df s dv)]
  exact setIntegral_congr_fun C.c.op.measurableSet (fun _ hy =>
    (H.val_coord C df dv hy).trans (dir_chart C v eq hy))

lemma Atlas.lap_local (H : Atlas S b m μ) (C : Box S b m) {k v : Z → ℝ}
    (dk : ContDiff ℝ ∞ k) (s : tsupport k ⊆ C.c.V)
    (eq : ∀ y ∈ C.c.U, C.ρ y * k (C.c.P y) = lapTest C φ y) (mv : MemLp v 2 μ) :
    (∫ x, v x * k x ∂μ) = ∫ y in C.c.U, v (C.c.P y) * lapTest C φ y := by
  have ik : Integrable (fun x => v x * k x) μ :=
    mv.integrable_mul (H.full.inL dk.continuous)
  have z (x) (_ : x ∈ S) (hx : x ∉ C.c.V) : v x * k x = 0 :=
    mul_eq_zero_of_right _ (notMem_support.mp (fun q => hx (s (subset_tsupport _ q))))
  rw [H.focus C ik z]
  refine setIntegral_congr_fun C.c.op.measurableSet (fun y hy => ?_)
  rw [mul_left_comm,eq _ hy]

lemma Atlas.green (H : Atlas S b m μ) (C : Box S b m)
    (dφ : ContDiff ℝ ∞ φ) (hφ : HasCompactSupport φ) (sφ : tsupport φ ⊆ C.c.U)
    (df : ContDiff ℝ ∞ f) (sf : tsupport f ⊆ C.c.V) (eq : EqOn (f ∘ C.c.P) φ C.c.U)
    {k : Z → ℝ} (dk : ContDiff ℝ ∞ k) (sk : tsupport k ⊆ C.c.V)
    (ek : ∀ y ∈ C.c.U, C.ρ y * k (C.c.P y) = lapTest C φ y)
    (v : Z → ℝ) (dv : ContDiff ℝ ∞ v) :
    (∫ x, k x * v x ∂μ) = -H.energy f v := by
  rw [H.energy_local C df sf eq dv,show (fun x => k x * v x) = (fun x => v x * k x)
    from funext (fun x => mul_comm _ _),H.lap_local C dk sk ek (H.full.inL dv.continuous)]
  exact dir_restrict C dφ hφ sφ (dv.comp C.c.dp)

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
variable [MeasurableSpace Z] [BorelSpace Z]
variable {b : Field Z} {C : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}
variable {φ ψ : R m → ℝ}
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

def source (C : Box S b m) (F : Z → ℝ) (c : ℝ) (y : R m) :=
  C.ρ y * (c - F (C.c.P y))

lemma source_smooth (C : Box S b m) {F : Z → ℝ} (dF : ContDiff ℝ ∞ F) (c : ℝ) :
    ContDiff ℝ ∞ (source C F c) :=
  C.dρ.mul (contDiff_const.sub (dF.comp C.c.dp))

lemma Atlas.source_local [IsFiniteMeasure μ] (H : Atlas S b m μ) (C : Box S b m)
    (df : ContDiff ℝ ∞ f) (s : tsupport f ⊆ C.c.V) (eq : EqOn (f ∘ C.c.P) φ C.c.U)
    {F : Z → ℝ} (dF : ContDiff ℝ ∞ F) (c : ℝ) :
    (∫ x, (c - F x) * f x ∂μ) = ∫ y in C.c.U, source C F c y * φ y := by
  have h : Integrable (fun x => (c - F x) * f x) μ :=
    H.full.integrable ((continuous_const.sub dF.continuous).mul df.continuous)
  have z (x) (_ : x ∈ S) (hx : x ∉ C.c.V) : (c - F x) * f x = 0 :=
    mul_eq_zero_of_right _ (notMem_support.mp (fun q => hx (s (subset_tsupport _ q))))
  rw [H.focus C h z]
  refine setIntegral_congr_fun C.c.op.measurableSet (fun y hy => ?_)
  rw [show f (C.c.P y) = φ y from eq hy,source,mul_assoc]

def Solves (S : Set Z) (b : Field Z) (m : ℕ) (F u : Z → ℝ) (c : ℝ) : Prop :=
  ∀ C : Box S b m, MemLp (u ∘ C.c.P) 2 (volume.restrict C.c.U) ∧
    ∀ φ : R m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ C.c.U →
      (∫ y in C.c.U, u (C.c.P y) * lapTest C φ y) =
        ∫ y in C.c.U, source C F c y * φ y

theorem solve_boxes (cp : IsCompact S) (co : IsConnected S) (cov : Covers S b m)
    {F : Z → ℝ} (dF : ContDiff ℝ ∞ F) :
    ∃ (u : Z → ℝ) (c : ℝ), Solves S b m F u c := by
  obtain ⟨μ,fin,H⟩ := construct cp cov
  obtain ⟨u,c,_,mu,w⟩ := (H.form co).solve dF
  refine ⟨u,c,fun C => ⟨H.local_L2 C mu,?_⟩⟩
  intro φ dφ hφ sφ
  obtain ⟨f,df,sf,eq⟩ := C.lift dφ hφ sφ
  obtain ⟨k,dk,sk,ek⟩ := residual_lift C dφ hφ sφ
  have hg := H.green C dφ hφ sφ df sf eq dk sk ek
  exact (H.lap_local C dk sk ek mu).symm.trans
    ((w f k df (H.full.inL dk.continuous) hg).trans (H.source_local C df sf eq dF c))

lemma Solves.alias {F u : Z → ℝ} {c : ℝ} (sol : Solves S b m F u c)
    (C : Box S b m) {p : R m → Z} (eq : EqOn C.c.P p C.c.U) :
    MemLp (u ∘ p) 2 (volume.restrict C.c.U) ∧
    ∀ φ : R m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ C.c.U →
      (∫ y, u (p y) * lapTest C φ y) = ∫ y, source C F c y * φ y := by
  obtain ⟨mu,t⟩ := sol C
  refine ⟨mu.ae_eq ?_,?_⟩
  · filter_upwards [ae_restrict_mem C.c.op.measurableSet] with y hy
    exact congrArg u (eq hy)
  intro φ dφ k sub
  have l (y) (h : y ∉ C.c.U) : u (p y) * lapTest C φ y = 0 :=
    mul_eq_zero_of_right _ (notMem_support.mp fun a => h (sub (residual_support C φ
      (subset_tsupport _ a))))
  have r (y) (h : y ∉ C.c.U) : source C F c y * φ y = 0 :=
    mul_eq_zero_of_right _ (notMem_support.mp fun a => h (sub (subset_tsupport _ a)))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero l,
    ←setIntegral_eq_integral_of_forall_compl_eq_zero r,←t φ dφ k sub]
  exact setIntegral_congr_fun C.c.op.measurableSet (fun y hy => by rw [eq hy])

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

lemma move_other {ι : Type} [DecidableEq ι] {σ : Equiv.Perm ι} (h : σ ≠ 1) (i : ι) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! q
  apply h
  ext j
  change σ j = j
  by_cases k : j = i
  · subst j
    by_contra w
    exact w (σ.injective (q _ w))
  · exact q j k

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Z → Matrix ι ι ℝ} {z : Z}

lemma det_first (dg : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) z)
    (h : G z = 1) (v : Z) :
    fderiv ℝ (fun x => (G x).det) z v =
      ∑ i, fderiv ℝ (fun x => G x i i) z v := by
  let d (i j : ι) := fderiv ℝ (fun x => G x i j) z
  let t (σ : Equiv.Perm ι) := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let A (σ : Equiv.Perm ι) (x : Z) := t σ * ∏ i, G x (σ i) i
  let B (σ : Equiv.Perm ι) :=
    (t σ) • (∑ i, (∏ j ∈ Finset.univ.erase i, G z (σ j) j) • d (σ i) i)
  have f (σ) : HasFDerivAt (A σ) (B σ) z := by
    have q := HasFDerivAt.finsetProd (u:=Finset.univ) (g:=fun i x => G x (σ i) i)
      (g':=fun i => d (σ i) i) (fun i _ => (dg (σ i) i).hasFDerivAt)
    exact q.const_smul (t σ)
  have e : (fun x => (G x).det) = (fun x => ∑ σ, A σ x) := funext fun _ => Matrix.det_apply' _
  rw [e,(HasFDerivAt.fun_sum (u:=Finset.univ) (fun σ _ => f σ)).fderiv]
  have n (σ : Equiv.Perm ι) (_ : σ ∈ Finset.univ) (hs : σ ≠ 1) : B σ = 0 := by
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero (fun i _ => ?_))
    obtain ⟨j,ne,r⟩ := move_other hs i
    have z' : (∏ k ∈ Finset.univ.erase i, G z (σ k) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩)
        (by rw [h];exact Matrix.one_apply_ne r)
    rw [z',zero_smul]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) n]
  have diag (i : ι) : G z i i = 1 := by rw [h];exact Matrix.one_apply_eq _
  simp [B,t,d,_root_.sum_apply,diag]

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {G A : Z → Matrix ι ι ℝ} {z : Z} {ρ : Z → ℝ}

lemma dprod {f g : Z → ℝ} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z)
    (v : Z) :
    fderiv ℝ (fun x => f x * g x) z v =
      f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
  change fderiv ℝ (f * g) z v = _
  rw [fderiv_mul df dg]
  rfl

lemma rho_first (dg : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) z)
    (dr : DifferentiableAt ℝ ρ z) (h : G z = 1) (r : ρ z = 1)
    (eq : ∀ᶠ y in 𝓝 z, (ρ y)^2 = (G y).det) (v : Z) :
    2 * fderiv ℝ ρ z v = ∑ i, fderiv ℝ (fun x => G x i i) z v := by
  have same : (fun y => ρ y * ρ y) =ᶠ[𝓝 z] fun y => (G y).det :=
    eq.mono fun y hy => (sq (ρ y)).symm.trans hy
  rw [←det_first dg h,←same.fderiv_eq,dprod dr dr,r,one_mul,two_mul]

lemma coeff_first (dg : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) z)
    (da : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) z) (dr : DifferentiableAt ℝ ρ z)
    (h : G z = 1) (k : A z = 1)
    (eq : ∀ᶠ y in 𝓝 z, A y * G y = ρ y • (1 : Matrix ι ι ℝ)) (i j : ι) (v : Z) :
    fderiv ℝ (fun x => A x i j) z v =
      (if i = j then fderiv ℝ ρ z v else 0) - fderiv ℝ (fun x => G x i j) z v := by
  let t (l : ι) (x : Z) := A x i l * G x l j
  have same : (fun x => ∑ l, t l x) =ᶠ[𝓝 z]
      fun x => ρ x * (1 : Matrix ι ι ℝ) i j := by
    filter_upwards [eq] with y he
    exact congrArg (fun M : Matrix ι ι ℝ => M i j) he
  have d (l) (_ : l ∈ Finset.univ) : DifferentiableAt ℝ (t l) z := (da i l).mul (dg l j)
  have u := DFunLike.congr_fun (same.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_fun_sum d,_root_.sum_apply,dprod dr (differentiableAt_const _)] at u
  simp only [t,dprod (da i _) (dg _ j),h,k,Matrix.one_apply,Finset.sum_add_distrib,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true] at u
  have dz : fderiv ℝ (fun _ : Z => if i = j then (1:ℝ) else 0) z v = 0 := by
    change fderiv ℝ (const Z (if i = j then (1:ℝ) else 0)) z v = _
    rw [fderiv_const];rfl
  rw [dz,mul_zero,zero_add] at u
  exact eq_sub_of_add_eq (by rw [add_comm];exact u)

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

def TraceJet (G : R m → Mat m) : Prop :=
  ∀ j : Fin m, 2 * (∑ i, fderiv ℝ (fun y => G y i j) 0 (e i)) =
    ∑ i, fderiv ℝ (fun y => G y i i) 0 (e j)

variable {b : Field Z}

lemma Box.density_zero (C : Box S b m) (h : gram b C.c 0 = 1) : C.ρ 0 = 1 := by
  have p := Box.pos (C:=C) C.z
  have eq := C.dens _ C.z
  rw [h,Matrix.det_one] at eq
  nlinarith

lemma Box.coeff_zero (C : Box S b m) (h : gram b C.c 0 = 1) : C.A 0 = 1 := by
  rw [C.rel _ C.z,h,C.density_zero h,one_smul,inv_one]

lemma Box.first_jet (C : Box S b m)
    (d : ∀ i j, DifferentiableAt ℝ (fun x => gram b C.c x i j) 0)
    (h : gram b C.c 0 = 1) (t : TraceJet (gram b C.c)) (j : Fin m) :
    ∑ i, fderiv ℝ (fun x => C.A x i j) 0 (e i) = 0 := by
  have dr := C.dρ.differentiable (by simp) 0
  have da (i j) := (C.dA i j).differentiable (by simp) 0
  have k := rho_first d dr h (C.density_zero h)
    (Eventually.mono (C.c.op.mem_nhds C.z) C.dens) (e j)
  have eq : ∀ᶠ x in 𝓝 0, C.A x * gram b C.c x = C.ρ x • (1 : Mat m) := by
    filter_upwards [C.c.op.mem_nhds C.z] with x hx
    have reg : IsUnit (gram b C.c x).det := by
      rw [←C.dens _ hx]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (Box.pos (C:=C) hx).ne')
    rw [C.rel _ hx,Matrix.smul_mul,Matrix.nonsing_inv_mul _ reg]
  simp_rw [coeff_first d da dr h (C.coeff_zero h) eq]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
  linarith [t j]

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

lemma near_unit {A : Mat m} {B : ℝ} (hB : 0 ≤ B) (h : 2 * m * B ≤ 1/2)
    (a : ∀ i j, |(1 : Mat m) i j - A i j| ≤ B) (v : R m) :
    (∑ i, (v i)^2) ≤ 2 * bil A v v := by
  let L := ∑ i, (v i)^2
  have p (i j) : ((1:Mat m) i j - A i j) * v i * v j ≤ B*((v i)^2 + (v j)^2) := by
    rw [mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (a i j) (by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v i + v j),sq_nonneg (v i - v j),
        sq_nonneg (v i),sq_nonneg (v j)]) (abs_nonneg _) hB
  have q : bil (1:Mat m) v v - bil A v v ≤ 2 * m * B * L := by
    simp only [bil_sum,←Finset.sum_sub_distrib,←sub_mul]
    refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => p i j))).trans ?_
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,L]
    ring_nf
    exact le_rfl
  have r : bil (1:Mat m) v v = L := by simp [bil,Matrix.one_mulVec,dotProduct,L,sq]
  have nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [r] at q
  change L ≤ _
  linarith [mul_le_mul_of_nonneg_right h nn]

lemma uniform_elliptic {A : R m → Mat m} (d : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (h : A 0 = 1) :
    ∀ᶠ y in 𝓝 (0 : R m), ∀ v : R m, (∑ i, (v i)^2) ≤ 2 * bil (A y) v v := by
  let B : ℝ := 1 / (4 * ((m:ℝ)+1))
  have p : 0 < B := by unfold B; positivity
  have q : 2 * m * B ≤ 1/2 := by unfold B; field_simp; linarith
  have ev : ∀ᶠ y in 𝓝 (0 : R m), ∀ i j, |(1:Mat m) i j - A y i j| < B := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have u : Continuous (fun y => |(1:Mat m) i j - A y i j|) :=
      (continuous_const.sub (d i j).continuous).abs
    refine (isOpen_lt u continuous_const).mem_nhds ?_
    change |(1:Mat m) i j - A 0 i j| < B
    rwa [h,sub_self,abs_zero]
  exact ev.mono (fun y hy => near_unit p.le q (fun i j => (hy i j).le))

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {x : E}

lemma prod_sm {f : ι → E → ℝ} (s : Finset ι)
    (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _).mul ih

variable [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ}

lemma det_sm (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (prod_sm _ (fun i => h (σ i) i))

lemma inv_sm (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x)
    (reg : (M x).det ≠ 0) (i j : ι) :
    ContDiffAt ℝ ∞ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  refine ((det_sm h).inv reg).mul ?_
  apply det_sm (M := fun y => (M y).updateRow j (Pi.single i 1))
  intro k l
  by_cases hk : k = j
  · simp [hk]; exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hk] using h k l


end

lemma coefficients (G : R m → Mat m) (d : ∀ i j, ContDiff ℝ ∞ (fun y => G y i j))
    (h : G 0 = 1) :
    ∃ (ρ : R m → ℝ) (A : R m → Mat m), ContDiff ℝ ∞ ρ ∧
      (∀ i j, ContDiff ℝ ∞ (fun y => A y i j)) ∧ A 0 = 1 ∧
      ∀ᶠ y in 𝓝 0, (1/2 < ρ y ∧ ρ y < 2) ∧ (ρ y)^2 = (G y).det ∧
        A y = ρ y • (G y)⁻¹ := by
  have det (y : R m) : ContDiffAt ℝ ∞ (fun z => (G z).det) y :=
    det_sm (M:=G) (fun i j => (d i j).contDiffAt)
  have pos : 0 < (G 0).det := by rw [h,Matrix.det_one]; norm_num
  have near : ∀ᶠ y in 𝓝 0, 0 < (G y).det :=
    (det 0).continuousAt.eventually (Ioi_mem_nhds pos)
  have sq (y) (hy : 0 < (G y).det) :
      ContDiffAt ℝ ∞ (fun x => Real.sqrt (G x).det) y := (det y).sqrt hy.ne'
  obtain ⟨ρ,dρ,eρ⟩ := LocalPotential.smooth_germ (near.mono sq)
  have r : ρ 0 = 1 := by simpa only [h,Matrix.det_one,Real.sqrt_one] using eρ.self_of_nhds
  have p (i j : Fin m) : ∃ a : R m → ℝ, ContDiff ℝ ∞ a ∧
      a =ᶠ[𝓝 0] fun x => ρ x * (G x)⁻¹ i j := by
    apply LocalPotential.smooth_germ
    exact near.mono fun y hy => dρ.contDiffAt.mul
      (inv_sm (M:=G) (fun k l => (d k l).contDiffAt) hy.ne' i j)
  choose a da ea using p
  let A : R m → Mat m := fun x => Matrix.of (fun i j => a i j x)
  have q : ∀ᶠ y in 𝓝 0, ∀ i j, a i j y = ρ y * (G y)⁻¹ i j :=
    eventually_all.mpr fun i => eventually_all.mpr (ea i)
  have e : ∀ᶠ y in 𝓝 0, A y = ρ y • (G y)⁻¹ :=
    q.mono fun y hy => Matrix.ext (fun i j => hy i j)
  have b : ∀ᶠ y in 𝓝 0, ρ y ∈ Ioo (1/2) 2 :=
    dρ.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [r];norm_num))
  refine ⟨ρ,A,dρ,da,?_,?_⟩
  · rw [e.self_of_nhds,h,r,one_smul,inv_one]
  · filter_upwards [b,near,eρ,e] with y by' posy ey ty
    exact ⟨by',by rw [ey,Real.sq_sqrt posy.le],ty⟩

end
end VolumePatch

end

section

open Set Filter Function MeasureTheory SliceAtlas WeakGraph
open scoped ContDiff Topology BigOperators ENNReal Matrix
namespace VolumePatch
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {m : ℕ} {S : Set Z}

variable {b : Field Z}

def narrow (C : Patch (R m) Z S) (V : Set (R m)) (o : IsOpen V) : Patch (R m) Z S where
  U := C.U ∩ V
  V := C.V ∩ C.Q ⁻¹' V
  P := C.P
  Q := C.Q
  op := C.op.inter o
  ov := C.ov.inter (o.preimage C.dq.continuous)
  dp := C.dp
  dq := C.dq
  inside y hy := by
    have a := C.inside _ hy.1
    exact ⟨a.1,a.2,show C.Q (C.P y) ∈ V by rw [C.left _ hy.1];exact hy.2⟩
  left _ hy := C.left _ hy.1
  right x h := by
    obtain ⟨u,v⟩ := C.right x ⟨h.1,h.2.1⟩
    exact ⟨⟨u,h.2.2⟩,v⟩

def Centered (C : Box S b m) : Prop :=
  C.ρ 0 = 1 ∧ C.A 0 = 1 ∧ ∀ j, ∑ i, D i (fun y => C.A y i j) 0 = 0

lemma normalize (C : Patch (R m) Z S) (z : 0 ∈ C.U)
    (dg : ∀ i j, ContDiff ℝ ∞ (fun y => gram b C y i j))
    (h : gram b C 0 = 1) (jet : TraceJet (gram b C)) :
    ∃ B : Box S b m, Centered B ∧ B.c.P = C.P ∧ B.c.U ⊆ C.U := by
  obtain ⟨ρ,A,dρ,dA,a,ev⟩ := coefficients (gram b C) dg h
  obtain ⟨V,s,o,v⟩ := _root_.mem_nhds_iff.mp
    (inter_mem ev (inter_mem (uniform_elliptic dA a) (Metric.ball_mem_nhds 0 zero_lt_one)))
  let B : Box S b m := {
    c := narrow C V o
    z := ⟨z,v⟩
    small := fun _ hy => (s hy.2).2.2
    ρ := ρ
    A := A
    dρ := dρ
    dA := dA
    bounds := fun _ hy => (s hy.2).1.1
    dens := fun _ hy => (s hy.2).1.2.1
    rel := fun _ hy => (s hy.2).1.2.2
    coerce := fun _ hy => (s hy.2).2.1 }
  exact ⟨B,⟨B.density_zero h,a,B.first_jet (fun i j =>
    (dg i j).differentiable (by simp) _) h jet⟩,rfl,inter_subset_left⟩

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}

def Canonical (W : AmbientForm (HSpace n) 2) : Prop :=
  ∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
    x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))

def formAt (W : AmbientForm (HSpace n) 2) (x : HSpace n) :
    HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (HSpace n) ℂ ℝ) Complex.imCLM).comp
    (CoordinateTrace.pair W x)

lemma formAt_apply (W : AmbientForm (HSpace n) 2) (x u v : HSpace n) :
    formAt W x u v = (W x ![u,v]).im := by
  rw [←CoordinateTrace.pair_apply]
  rfl

def tri (hw : Canonical W) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := formAt W
    map_add' x y := by
      ext u v
      change formAt W (x+y) u v = formAt W x u v + formAt W y u v
      simp only [formAt_apply,hw _ _ _,Pi.add_apply,add_mul,Finset.sum_add_distrib,
        Complex.add_im]
    map_smul' c x := by
      ext u v
      change formAt W (c • x) u v = c * formAt W x u v
      simp only [formAt_apply,hw _ _ _,Pi.smul_apply,Complex.real_smul,mul_assoc,
        ←Finset.mul_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] }

lemma tri_at (hw : Canonical W) (x u v : HSpace n) :
    tri hw x u v = (W x ![u,v]).im := formAt_apply W x u v

lemma skew (hw : Canonical W) (x u v : HSpace n) : tri hw x u v = -tri hw x v u := by
  have r : W x ![u,v] = -W x ![v,u] := by
    rw [hw,hw]
    simp only [←Finset.sum_neg_distrib,←mul_neg,neg_sub]
  rw [tri_at,tri_at,r,Complex.neg_im]

def beta (hw : Canonical W) : VolumePatch.Field (HSpace n) :=
  fun x => (tri hw x).flip.comp (ProjectiveFrame.turn n x)

lemma gram_smooth (hw : Canonical W) {m : ℕ} (C : Patch (R m) (HSpace n) X)
    (i j : Fin m) : ContDiff ℝ ∞ (fun y => gram (beta hw) C y i j) := by
  have d (k : Fin m) : ContDiff ℝ ∞ (fun y => coord C y k) :=
    (C.dp.fderiv_right (by simp)).clm_apply contDiff_const
  have s := ((ProjectiveFrame.turn n).contDiff.comp C.dp).clm_apply (d i)
  exact (((tri hw).contDiff.comp C.dp).clm_apply (d j)).clm_apply s

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}

abbrev ComplexMat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
def matrix (z : HSpace n) : ComplexMat n := Matrix.of (fun i j => z (i,j))
lemma entry (z : HSpace n) (i j) : matrix z i j = z (i,j) := rfl

def Tang (P U : ComplexMat n) := P * U + U * P = U

lemma triple {P U V B : ComplexMat n} (idp : P * P = P)
    (u : Tang P U) (v : Tang P V) (b : Tang P B) :
    (U * (V * B)).trace = 0 := by
  have u' : P * U = U - U * P := eq_sub_of_add_eq u
  have v' : P * V = V - V * P := eq_sub_of_add_eq v
  have b' : P * B = B - B * P := eq_sub_of_add_eq b
  have t : P * (U * (V * B)) = U * (V * B) - U * (V * B) * P := by
    rw [← mul_assoc,u',sub_mul,mul_assoc U P,← mul_assoc P V,v',sub_mul,
      mul_assoc V P,b',mul_sub V B,mul_sub U,mul_sub U]
    simp only [mul_assoc]
    abel
  let C := U * (V * B)
  change C.trace = 0
  change P * C = C - C * P at t
  have z : P * (C * P) = 0 := by
    rw [← mul_assoc,t,sub_mul,mul_assoc C P P,idp,sub_self]
  have q : (C * P).trace = 0 := by
    rw [← idp,← mul_assoc,Matrix.trace_mul_comm,z,Matrix.trace_zero]
  have e : P * C + C * P = C := eq_sub_iff_add_eq.mp t
  rw [← e,Matrix.trace_add,Matrix.trace_mul_comm,q,add_zero]


lemma triple_plot (h : HolLiftInto X U g) (ht : t ∈ U) (u v w : HChartSpace d) :
    let P := plot g t
    let a := fderiv ℝ (plot g) t
    (matrix (a u) * (matrix (a v) * matrix (a w))).trace = 0 := by
  intro P a
  have r : matrix P * matrix P = matrix P := by
    ext i j
    rw [Matrix.mul_apply]
    exact ProjectiveFrame.project_pair (h.2.2 t ht).1 i j
  have b (z) : Tang (matrix P) (matrix (a z)) := by
    unfold Tang
    ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    have q := ProjectiveFrame.tangent h ht z i j
    refine Eq.trans (congrArg (fun x => (∑ k, matrix P i k * matrix (a z) k j) + x)
      (Finset.sum_congr rfl fun k _ => mul_comm (matrix (a z) i k) (matrix P k j))) q
  exact triple r (b _) (b _) (b _)

lemma commutator_trace (hw : Canonical W) (x u v : HSpace n) :
    W x ![u,v] = (matrix x * (matrix u * matrix v)).trace -
      (matrix x * (matrix v * matrix u)).trace := by
  rw [hw,← Matrix.trace_sub,← mul_sub]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,entry,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]

lemma triple_zero (hw : Canonical W) (h : HolLiftInto X U g) (ht : t ∈ U)
    (u v w : HChartSpace d) :
    let a := fderiv ℝ (plot g) t
    tri hw (a u) (a v) (a w) = 0 := by
  intro a
  rw [tri_at,commutator_trace hw,triple_plot h ht u v w,triple_plot h ht u w v,
    sub_zero,Complex.zero_im]

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}

variable {m : ℕ}

def pulled (hw : Canonical W) (C : Patch (R m) (HSpace n) X) (u v y : R m) :=
  tri hw (C.P y) (fderiv ℝ C.P y u) (fderiv ℝ C.P y v)

lemma post_linear {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (h : HasFDerivAt f L x) (u : F →L[ℝ] G) :
    HasFDerivAt (fun y => u (f y)) (u.comp L) x :=
  (u.hasFDerivAt).comp x h

lemma d_pulled (hw : Canonical W) (C : Patch (R m) (HSpace n) X)
    (u v w : R m) :
    let p := fderiv ℝ C.P 0
    let H := fderiv ℝ (fderiv ℝ C.P) 0
    fderiv ℝ (pulled hw C u v) 0 w =
      tri hw (C.P 0) (p u) (H w v) + tri hw (C.P 0) (H w u) (p v) +
        tri hw (p w) (p u) (p v) := by
  intro p H
  let T (z : R m) := tri hw (C.P z)
  let b (a y : R m) := fderiv ℝ C.P y a
  have dt : HasFDerivAt T ((tri hw).comp p) 0 := by
    exact post_linear (G:=HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ)
      (C.dp.differentiable (by simp) 0).hasFDerivAt (tri hw)
  have st := dt.differentiableAt
  have db : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.dp.fderiv_right (by simp)
  have sb (a) : ContDiff ℝ ∞ (b a) := db.clm_apply contDiff_const
  have rb (a) : fderiv ℝ (b a) 0 w = H w a := by
    unfold b
    rw [fderiv_clm_apply (db.differentiable (by simp) 0) (differentiableAt_const a)]
    simp [H]
  have Dt : fderiv ℝ T 0 w = tri hw (p w) := by rw [dt.fderiv]; rfl
  change fderiv ℝ (fun y => T y (b u y) (b v y)) 0 w = _
  rw [fderiv_clm_apply (st.clm_apply ((sb u).differentiable (by simp) _))
    ((sb v).differentiable (by simp) _),fderiv_clm_apply st
      ((sb u).differentiable (by simp) _)]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,rb,Dt]
  rw [←add_assoc]

lemma closed_pulled (hw : Canonical W) (C : Patch (R m) (HSpace n) X)
    (tangent : ∀ u v w : R m, tri hw (fderiv ℝ C.P 0 u) (fderiv ℝ C.P 0 v)
      (fderiv ℝ C.P 0 w) = 0) (x y j : R m) :
    fderiv ℝ (pulled hw C j y) 0 x - fderiv ℝ (pulled hw C j x) 0 y =
      fderiv ℝ (pulled hw C x y) 0 j := by
  have symm (v w : R m) := C.dp.contDiffAt.isSymmSndFDerivAt (x:=0) (by simp;decide) v w
  simp only [d_pulled,tangent,add_zero]
  rw [symm x y,symm x j,symm y j,skew hw _ (fderiv ℝ (fderiv ℝ C.P) 0 j y) _]
  abel

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}

lemma axes_ne (i j : Fin d) : i.castAdd d ≠ Fin.natAdd d j := by
  intro he
  have q := congrArg Fin.val he
  simp only [Fin.val_castAdd,Fin.val_natAdd] at q
  omega

lemma coord_split (y : R (d+d)) (i : Fin d) :
    realFrame d y i = (y (i.castAdd d) : ℂ) + Complex.I * (y (Fin.natAdd d i) : ℂ) := rfl

lemma axis_left (i : Fin d) :
    realFrame d (e (i.castAdd d)) = CoordinateTrace.v i := by
  funext j
  rw [coord_split]
  simp only [e,CoordinateTrace.v,Pi.single_apply,Ne.symm (axes_ne i j),Fin.castAdd_inj]
  by_cases h : j = i <;> simp [h]

lemma axis_right (i : Fin d) :
    realFrame d (e (Fin.natAdd d i)) = Complex.I • CoordinateTrace.v i := by
  funext j
  rw [coord_split]
  simp only [e,CoordinateTrace.v,Pi.single_apply,Pi.smul_apply,smul_eq_mul,axes_ne,
    Fin.natAdd_inj]
  by_cases h : j = i <;> simp [h]

lemma as_basis (i : Fin (d+d)) :
    realFrame d (e i) = CoordinateTrace.basis (finSumFinEquiv.symm i) := by
  cases i using Fin.addCases with
  | left i =>
    rw [axis_left,show finSumFinEquiv.symm (i.castAdd d) = (Sum.inl i : Fin d ⊕ Fin d)
      from finSumFinEquiv.symm_apply_apply (Sum.inl i : Fin d ⊕ Fin d)]
    rfl
  | right i =>
    rw [axis_right,show finSumFinEquiv.symm (Fin.natAdd d i) = (Sum.inr i : Fin d ⊕ Fin d)
      from finSumFinEquiv.symm_apply_apply (Sum.inr i : Fin d ⊕ Fin d)]
    rfl

def Along (C : Patch (R (d+d)) (HSpace n) X) (g : HChartSpace d → (Fin (n+1) → ℂ))
    (t : HChartSpace d) (y : R (d+d)) : Prop :=
  C.P y = plot g (recenter t y) ∧ ∀ v,
    fderiv ℝ C.P y v = fderiv ℝ (plot g) (recenter t y) (realFrame d v)

variable {C : Patch (R (d+d)) (HSpace n) X}

lemma along_near (h : HolLiftInto X U g) (ht : t ∈ U) (z : 0 ∈ C.U)
    (eq : EqOn C.P (parametrization g t) C.U) :
    ∀ᶠ y in 𝓝 0, recenter t y ∈ U ∧ Along C g t y := by
  have n : ∀ᶠ y in 𝓝 (0:R (d+d)), recenter t y ∈ U :=
    (recenter_smooth t).continuous.continuousAt.preimage_mem_nhds
      (h.1.mem_nhds (by rwa [recenter_zero]))
  filter_upwards [C.op.mem_nhds z,n] with y hy ry
  refine ⟨ry,eq hy,fun v => ?_⟩
  have a : C.P =ᶠ[𝓝 y] parametrization g t := by
    filter_upwards [C.op.mem_nhds hy] with x hx using eq hx
  have D := ((realFrame d).hasFDerivAt (x:=y)).const_add t
  rw [a.fderiv_eq,parametrization,
    fderiv_comp _ ((plot_smooth h _ ry).differentiableAt (by simp))
      ((recenter_smooth t).differentiable (by simp) y)]
  have dR : fderiv ℝ (recenter t) y = (realFrame d).toContinuousLinearMap := D.fderiv
  rw [dR]
  rfl

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}
variable {C : Patch (R (d+d)) (HSpace n) X}

lemma gram_left (hw : Canonical W) (h : HolLiftInto X U g) (ht : t ∈ U) (z : 0 ∈ C.U)
    (eq : EqOn C.P (parametrization g t) C.U) (i : Fin d) (j : Fin (d+d)) :
    (fun y => gram (beta hw) C y (i.castAdd d) j) =ᶠ[𝓝 0]
      pulled hw C (e j) (e (Fin.natAdd d i)) := by
  filter_upwards [along_near h ht z eq] with y hy
  have turn (v) : ProjectiveFrame.turn n (plot g (recenter t y))
      (fderiv ℝ (plot g) (recenter t y) v) =
      fderiv ℝ (plot g) (recenter t y) (Complex.I • v) := ProjectiveFrame.turned h hy.1 v
  unfold pulled
  change tri hw (C.P y) (fderiv ℝ C.P y (e j))
    (ProjectiveFrame.turn n (C.P y) (fderiv ℝ C.P y _)) = _
  rw [hy.2.1,hy.2.2 (e (i.castAdd d)),hy.2.2 (e (Fin.natAdd d i)),axis_left,axis_right,turn]

lemma gram_right (hw : Canonical W) (h : HolLiftInto X U g) (ht : t ∈ U) (z : 0 ∈ C.U)
    (eq : EqOn C.P (parametrization g t) C.U) (i : Fin d) (j : Fin (d+d)) :
    (fun y => gram (beta hw) C y (Fin.natAdd d i) j) =ᶠ[𝓝 0]
      -pulled hw C (e j) (e (i.castAdd d)) := by
  simp only [Pi.neg_def]
  filter_upwards [along_near h ht z eq] with y hy
  have turn (v) : ProjectiveFrame.turn n (plot g (recenter t y))
      (fderiv ℝ (plot g) (recenter t y) v) =
      fderiv ℝ (plot g) (recenter t y) (Complex.I • v) := ProjectiveFrame.turned h hy.1 v
  unfold pulled
  change tri hw (C.P y) (fderiv ℝ C.P y (e j))
    (ProjectiveFrame.turn n (C.P y) (fderiv ℝ C.P y _)) = _
  rw [hy.2.1,hy.2.2 (e (i.castAdd d)),hy.2.2 (e (Fin.natAdd d i)),axis_left,axis_right,turn,smul_smul,
    Complex.I_mul_I,neg_one_smul,map_neg,map_neg]

lemma gram_diag (hw : Canonical W) (h : HolLiftInto X U g) (ht : t ∈ U) (z : 0 ∈ C.U)
    (eq : EqOn C.P (parametrization g t) C.U) (i : Fin d) :
    (fun y => gram (beta hw) C y (Fin.natAdd d i) (Fin.natAdd d i)) =ᶠ[𝓝 0]
      pulled hw C (e (i.castAdd d)) (e (Fin.natAdd d i)) := by
  filter_upwards [gram_right hw h ht z eq i (Fin.natAdd d i)] with y hy
  rw [hy,Pi.neg_apply]
  exact (skew hw _ _ _).symm

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}
variable {C : Patch (R (d+d)) (HSpace n) X}

lemma trace_jet (hw : Canonical W) (h : HolLiftInto X U g) (ht : t ∈ U) (z : 0 ∈ C.U)
    (eq : EqOn C.P (parametrization g t) C.U) :
    TraceJet (gram (beta hw) C) := by
  have dp := (along_near h ht z eq).self_of_nhds.2.2
  rw [recenter_zero] at dp
  have tan : ∀ u v w, tri hw (fderiv ℝ C.P 0 u) (fderiv ℝ C.P 0 v) (fderiv ℝ C.P 0 w) = 0 := by
    intro u v w
    rw [dp,dp,dp]
    exact triple_zero hw h ht _ _ _
  intro j
  rw [Fin.sum_univ_add,←Finset.sum_add_distrib]
  conv_rhs => rw [Fin.sum_univ_add,←Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(gram_left hw h ht z eq i j).fderiv_eq,(gram_right hw h ht z eq i j).fderiv_eq,
    (gram_left hw h ht z eq i (i.castAdd d)).fderiv_eq,
    (gram_diag hw h ht z eq i).fderiv_eq,fderiv_neg,_root_.neg_apply,←sub_eq_add_neg,
    closed_pulled hw C tan,two_mul]

lemma gram_unit (hw : Canonical W) (h : HolLiftInto X U g) (ht : t ∈ U) (z : 0 ∈ C.U)
    (eq : EqOn C.P (parametrization g t) C.U)
    (normal : CoordinateTrace.normal W (plot g t) (fderiv ℝ (plot g) t)) :
    gram (beta hw) C 0 = 1 := by
  obtain ⟨p,dp⟩ := (along_near h ht z eq).self_of_nhds.2
  rw [recenter_zero] at p dp
  let L := fderiv ℝ (plot g) t
  have rot : CoordinateTrace.rotates (plot g t) L := fun v => ProjectiveFrame.turned h ht v
  ext i j
  let s : Fin (d+d) ≃ (Fin d ⊕ Fin d) := finSumFinEquiv.symm
  have a : gram (beta hw) C 0 i j = (CoordinateTrace.metric W (plot g t) L (s j) (s i)).re := by
    change tri hw (C.P 0) (fderiv ℝ C.P 0 (e j))
      (ProjectiveFrame.turn n (C.P 0) (fderiv ℝ C.P 0 (e i))) = _
    rw [tri_at,p,dp,dp,as_basis,as_basis]
    simp [CoordinateTrace.metric,CoordinateTrace.read,Complex.mul_re,s,L]
  rw [a,CoordinateTrace.standard rot normal,Matrix.one_apply,Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij,Ne.symm hij]

end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}
lemma make_box (hx : SmoothProj n d X) (hw : Canonical W) (h : HolLiftInto X U g)
    (ht : t ∈ U) (inj : Injective (fderiv ℝ (plot g) t))
    (normal : CoordinateTrace.normal W (plot g t) (fderiv ℝ (plot g) t)) :
    ∃ B : Box X (beta hw) (d+d), Centered B ∧ EqOn B.c.P (parametrization g t) B.c.U := by
  obtain ⟨C,z,_,hc⟩ := chart_patch hx h ht inj (W:=Set.univ) univ_mem
  have eq : EqOn C.P (parametrization g t) C.U := fun _ hy => hc _ hy
  obtain ⟨B,c,p,u⟩ := normalize C z (gram_smooth hw C)
    (gram_unit hw h ht z eq normal) (trace_jet hw h ht z eq)
  exact ⟨B,c,by rw [p]; exact eq.mono u⟩

theorem weak_projective : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n d X hx hd W hw F hF E R
  have cov : Covers X (beta (W:=W) hw) (d+d) := by
    intro x mx
    obtain ⟨U,g,h,t,ht,e,inj,norm⟩ := ProjectiveFrame.normalized n d X hx hd W hw x mx
    subst x
    obtain ⟨B,_,eq⟩ := make_box hx hw h ht inj norm
    have z := (B.c.inside _ B.z).2
    rw [eq B.z] at z
    change plot g (recenter t 0) ∈ B.c.V at z
    rw [recenter_zero] at z
    exact ⟨B,z⟩
  obtain ⟨u,c,sol⟩ := solve_boxes (FiberPiece.projective_compact hx.1) hx.2.1 cov hF
  refine ⟨u,c,?_⟩
  intro U g h t ht p L v w e f inj normal q D
  obtain ⟨B,⟨r,a,z⟩,eq⟩ := make_box hx hw h ht inj normal
  obtain ⟨m,tst⟩ := sol.alias B eq
  refine ⟨B.c.U,fun i j y => B.A y i j,source B F c,B.c.op,B.z,m,B.dA,
    source_smooth B hF c,?_,z,?_,tst⟩
  · intro i j
    change B.A 0 i j = _
    rw [a,Matrix.one_apply]
  · change B.ρ 0 * (c - F (B.c.P 0)) = c - F (parametrization g t 0)
    rw [eq B.z,r,one_mul]

end
end VolumePatch

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact VolumePatch.weak_projective
