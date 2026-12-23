import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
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
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.TestFunction

section

/-!
# A smooth potential for the projected second order operator

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I construct the volume and solve the equation modulo the kernel
under precisely the integral symmetry condition in the target.
The chosen projection can vary off the projective set. The
principal derivative calculation only tests horizontal fields
whose value and first tangential jet vanish at the point.

The proof combines a normalized coordinate volume, scalar compactness
estimates, a finite dimensional obstruction to inversion and local
regularity for the weak system. Local regularity is proved by
freezing the principal matrix at a chart center, controlling the
small leading error and converting the lower order terms into
successive regularity gains. Smooth local representatives are
assembled by a finite covering. All these arguments are given below
in the proof, including construction of the measure. The remaining
input to the final inversion is the symmetry expressly stipulated
in this subproblem.

The elliptic method has classical background in L. C. Evans,
Partial Differential Equations, Chapters 5 and 6. I adapt my
previous proofs of the analytic system on the period branch and
include their arguments locally to work over this reduction.

The chart and compactness arguments draw on @AnilAlapati,
@matthewalbert-tech, @tharunekam and @Baseball6438.

https://github.com/William7743/open-math-agents/commit/ab34d9e17413a5c0e999c6c5bcced810cfd2ffb2
https://github.com/William7743/open-math-agents/commit/780febf4dd980dafb19a6c370ffbe9265477aabc
https://github.com/William7743/open-math-agents/commit/5ec0ae26f8ef839a5e3c20c452282dc723fb8102
https://github.com/William7743/open-math-agents/commit/c246fdc413f47ce82df71f24ae31c1a35192424e
https://github.com/William7743/open-math-agents/commit/ccb2c8fab9fc59e7a87cc9614303baefc342f964
https://github.com/William7743/open-math-agents/commit/7acfb9e32d5a0aa4698399c8419d6d9207be8c79
https://github.com/William7743/open-math-agents/commit/7f303c959f94c00d54339c57ead8bba4d59697b5
https://github.com/William7743/open-math-agents/commit/50c49852b87f0715d6b995ad7ae0c959a1421e3a
-/

end

section

open OMA.S_wp_hodge_conjecture Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace TraceTool
def normalizedFrame : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    ∀ W : AmbientForm (HSpace n) 2, (∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))) →
    ∀ x ∈ X, ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
        let D := fderiv ℝ (fun s => projPt (g s)) t
        let e := fun i : Fin d => D (Pi.single i (1 : ℂ))
        let f := fun i : Fin d => D (Complex.I • (Pi.single i (1 : ℂ) : HChartSpace d))
        projPt (g t) = x ∧ Injective D ∧
        (∀ i j, W x ![e i,e j] = 0 ∧ W x ![f i,f j] = 0 ∧
          W x ![e i,f j] = if i = j then Complex.I else 0)
lemma turn {n : ℕ} (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (u v : HSpace n) :
    A ![v,-u] = A ![u,v] := by
  have e := A.map_smul_univ ![(1:ℝ),-1] ![v,u]
  have t : (fun i => ![(1:ℝ),-1] i • ![v,u] i) = ![v,-u] := by
    funext i
    fin_cases i <;> simp
  have s : A ![v,u] = -A ![u,v] := by
    have a : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
      ext i
      fin_cases i <;> simp
    rw [a]
    exact A.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
  rw [← t,e,s,Fin.prod_univ_two]
  simp

lemma post_linear {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (h : HasFDerivAt f L x) (u : F →L[ℝ] G) :
    HasFDerivAt (fun y => u (f y)) (u.comp L) x :=
  (u.hasFDerivAt).comp x h


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma three (B : AmbientForm E 2) (x u v w : E) :
    extDeriv B x ![u,v,w] = fderiv ℝ B x u ![v,w] + fderiv ℝ B x v ![w,u] +
      fderiv ℝ B x w ![u,v] := by
  have a : (0:Fin 3).removeNth ![u,v,w] = ![v,w] := by funext i; fin_cases i <;> rfl
  have b : (1:Fin 3).removeNth ![u,v,w] = ![u,w] := by funext i; fin_cases i <;> rfl
  have c : (2:Fin 3).removeNth ![u,v,w] = ![u,v] := by funext i; fin_cases i <;> rfl
  have e : fderiv ℝ B x v ![w,u] = -fderiv ℝ B x v ![u,w] := by
    have h : ![w,u] = ![u,w] ∘ Equiv.swap (0:Fin 2) 1 := by
      funext i
      fin_cases i <;> simp
    rw [h]
    exact (fderiv ℝ B x v).toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_three,a,b,c,e]
  simp

end TraceTool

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

theorem normalized : TraceTool.normalizedFrame := by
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
  · simp only [basis,Sum.elim_inr,rotated_again r,TraceTool.turn,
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
        rotated_again r,TraceTool.turn]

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

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace CoordinateTrace
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

open scoped Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma multiply_smooth {b : E → ℝ} {f : E → F} (hb : ContDiff ℝ ∞ b)
    (hf : ∀ x ∈ tsupport b, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (fun x => b x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ tsupport b
  · exact hb.contDiffAt.smul (hf x h)
  · have e : (fun y => b y • f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [show b y = 0 from hy]
    exact contDiffAt_const.congr_of_eventuallyEq e

theorem extend_local {S : Set (HSpace n)} (cp : IsCompact S) (T : HSpace n → F → Prop)
    (loc : ∀ x ∈ S, ∃ (U : Set (HSpace n)) (f : HSpace n → F), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ContDiffAt ℝ ∞ f y) ∧ (∀ y ∈ S ∩ U, ∀ c, T y c → c = f y)) :
    ∃ f : HSpace n → F, ContDiff ℝ ∞ f ∧ ∀ y ∈ S, ∀ c, T y c → c = f y := by
  classical
  choose U f ho hm hs he using fun x : ↥S => loc x x.property
  have cover : S ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  obtain ⟨s,h⟩ := cp.elim_finite_subcover U ho cover
  have ev : S ⊆ ⋃ i : ↥s, U i.val := by
    intro x hx
    obtain ⟨i,hi,q⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,q⟩
  obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,HSpace n) cp.isClosed (fun i : ↥s => U i.val) (fun i => ho _) ev
  refine ⟨fun y => ∑ i : ↥s, P i y • f i.val y,?_,?_⟩
  · exact ContDiff.sum fun i _ => multiply_smooth (contMDiff_iff_contDiff.mp (P i).contMDiff)
      (fun y hy => hs _ y (hP i hy))
  intro y hy c hc
  have z : ∑ i : ↥s, P i y = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one hy
  calc
    c = ∑ i : ↥s, P i y • c := by rw [←Finset.sum_smul,z,one_smul]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      by_cases h₀ : P i y = 0
      · rw [h₀,zero_smul,zero_smul]
      · rw [he i.val y ⟨hy,hP i (subset_tsupport _ h₀)⟩ c hc]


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

end

section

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
variable {b : Field Z} {C : Box S b m} {y : R m}
variable {μ : Measure Z} {f g v : Z → ℝ}
variable {φ ψ : R m → ℝ}
def D (i : Fin m) (φ : R m → ℝ) (y : R m) := fderiv ℝ φ y (e i)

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

end

section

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


end
end VolumePatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : F →L[ℝ] F →L[ℝ] ℝ} {D : E →L[ℝ] F}

def readDual (b : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F) :
    F →L[ℝ] E →L[ℝ] ℝ := (b.comp D).flip

def gram (b : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (readDual b D).comp D

def ortho (b : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F) : F →L[ℝ] F :=
  D.comp ((gram b D).inverse.comp (readDual b D))

lemma invertible (pos : ∀ v, b v v = 0 → v = 0) (inj : Injective D) :
    (gram b D).IsInvertible := by
  let L := (gram b D).toLinearMap
  have h : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    apply inj
    rw [map_zero]
    exact pos _ (show L u u = 0 by rw [hu];rfl)
  have dim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    let r : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← r.finrank_eq,Module.finrank_linearMap_self]
  have q : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (LinearMap.ker_eq_bot.mp h)
  let r := LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp h,q⟩
  exact ⟨r.toContinuousLinearEquiv,rfl⟩

lemma fixed (g : (gram b D).IsInvertible) (u : E) : ortho b D (D u) = D u :=
  congrArg D (g.inverse_apply_eq.mpr rfl)

lemma projects (g : (gram b D).IsInvertible) (u : E) (v : F) :
    b (D u) (ortho b D v) = b (D u) v := by
  have q := (g.inverse_apply_eq (y:= readDual b D v)).mp rfl
  exact (DFunLike.congr_fun q u).symm

lemma symmetric (g : (gram b D).IsInvertible) (sym : ∀ u v, b u v = b v u)
    (u v : F) : b (ortho b D u) v = b u (ortho b D v) := by
  let Q := (gram b D).inverse.comp (readDual b D)
  change b (D (Q u)) v = b u (D (Q v))
  rw [←projects g (Q u) v,sym]
  exact (projects g (Q v) u).trans (sym _ _)

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : F →L[ℝ] F →L[ℝ] ℝ} {D : E →L[ℝ] F}

lemma post {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → F}
    (s : ContDiff ℝ ∞ g) (u : F →L[ℝ] G) : ContDiff ℝ ∞ (fun y => u (g y)) :=
  u.contDiff.comp s

lemma inverse_sm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → E →L[ℝ] F} (s : ContDiff ℝ ∞ f) {x : G} (i : (f x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y => (f y).inverse) x := by
  letI := FiniteDimensional.complete ℝ E
  exact i.contDiffAt_map_inverse.comp x s.contDiffAt

lemma smooth (pos : ∀ v, b v v = 0 → v = 0) {D : F → E →L[ℝ] F}
    (s : ContDiff ℝ ∞ D) {x : F} (inj : Injective (D x)) :
    ContDiffAt ℝ ∞ (fun y => ortho b (D y)) x := by
  let r := (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv
  have sp : ContDiff ℝ ∞ (fun y => b.comp (D y)) := contDiff_const.clm_comp s
  have sr : ContDiff ℝ ∞ (fun y => readDual b (D y)) :=
    post (G:=F →L[ℝ] E →L[ℝ] ℝ) sp r.toContinuousLinearMap
  have sg : ContDiff ℝ ∞ (fun y => gram b (D y)) := sr.clm_comp s
  have si : ContDiffAt ℝ ∞ (fun y => (gram b (D y)).inverse) x :=
    inverse_sm sg (invertible pos inj)
  exact s.contDiffAt.clm_comp (si.clm_comp sr.contDiffAt)

variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}


def dot (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun u := LinearMap.toContinuousLinearMap {
      toFun v := ∑ i, (u i * star (v i)).re
      map_add' v w := by simp [mul_add,Finset.sum_add_distrib]
      map_smul' c v := by
        simp [Complex.real_smul,mul_left_comm _ (c:ℂ) _,Finset.mul_sum] }
    map_add' u v := by
      ext w
      change (∑ i, ((u+v) i * star (w i)).re) = (∑ i, (u i * star (w i)).re) +
        ∑ i, (v i * star (w i)).re
      simp [add_mul,Finset.sum_add_distrib]
    map_smul' c u := by
      ext v
      change (∑ i, ((c • u) i * star (v i)).re) = c * ∑ i, (u i * star (v i)).re
      simp [Complex.real_smul,mul_assoc,Finset.mul_sum] }

lemma dot_def (u v : HSpace n) : dot n u v = ∑ i, (u i * star (v i)).re := rfl

lemma dot_sym (u v : HSpace n) : dot n u v = dot n v u := by
  rw [dot_def,dot_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re,mul_comm]

lemma dot_eq (v : HSpace n) : dot n v v = ∑ i, Complex.normSq (v i) := by
  rw [dot_def]
  exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_conj]

lemma positive (v : HSpace n) (h : dot n v v = 0) : v = 0 := by
  rw [dot_eq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  exact funext fun i => Complex.normSq_eq_zero.mp (h i (Finset.mem_univ _))

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

def At (X : Set (HSpace n)) (d : ℕ) (x : HSpace n) (T : HSpace n →L[ℝ] HSpace n) :=
  (∀ u v, dot n (T u) v = dot n u (T v)) ∧
    ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
      let D := fderiv ℝ (plot g) t
      plot g t = x ∧ Injective D ∧ (∀ u, T (D u) = D u) ∧ ∀ v, ∃ u, T v = D u

def Tangent (X : Set (HSpace n)) (d : ℕ) (x u : HSpace n) : Prop :=
  ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
    plot g t = x ∧ ∃ v, fderiv ℝ (plot g) t v = u

lemma within (C : Chart X d) (hit : x ∈ C.V) {v} (m : Tangent X d x v) :
    localD C x (fderiv ℝ C.Q x v) = v := by
  obtain ⟨U,g,h,t,ht,rfl,w,rfl⟩ := m
  exact through C h ht hit w

lemma chart_regular (C : Chart X d) (h : C.Q x ∈ C.U) : Injective (localD C x) := by
  rw [localD,(C.agrees h).fderiv_eq]
  exact C.reg _ h

lemma point (C : Chart X d) (m : x ∈ X ∩ C.V) :
    At X d x (ortho (dot n) (localD C x)) := by
  obtain ⟨h,r⟩ := C.right x m
  have a := chart_regular C h
  have e : localD C x = fderiv ℝ (plot C.g) (C.Q x) := (C.agrees h).fderiv_eq
  have g := invertible positive a
  refine ⟨symmetric g dot_sym,C.U,C.g,C.hol,C.Q x,h,?_⟩
  dsimp only
  rw [←e]
  exact ⟨(C.rep _ h).symm.trans r,a,fixed g,fun v =>
    ⟨(gram (dot n) (localD C x)).inverse (readDual (dot n) (localD C x) v),rfl⟩⟩

variable {T : HSpace n →L[ℝ] HSpace n}

lemma At.inside (e : At X d x T) (v) : Tangent X d x (T v) := by
  obtain ⟨_,U,g,h,t,ht,p,_,_,c⟩ := e
  obtain ⟨a,r⟩ := c v
  exact ⟨U,g,h,t,ht,p,a,r.symm⟩

lemma At.holds (hx : SmoothProj n d X) (e : At X d x T) {v} (m : Tangent X d x v) :
    T v = v := by
  obtain ⟨_,U,g,h,t,ht,rfl,inj,f,_⟩ := e
  obtain ⟨C,c⟩ := charts hx _ (h.2.2 t ht).2
  let D := fderiv ℝ (plot g) t
  let K := (fderiv ℝ C.Q (plot g t)).comp D
  have ki : Injective K := by
    intro u v a
    apply inj
    exact (through C h ht c u).symm.trans ((congrArg (localD C (plot g t)) a).trans (through C h ht c v))
  have ks := LinearMap.surjective_of_injective (f:=K.toLinearMap) ki
  obtain ⟨u,hu⟩ := ks (fderiv ℝ C.Q (plot g t) v)
  have ve : D u = v := (through C h ht c u).symm.trans
    ((congrArg (localD C (plot g t)) hu).trans (within C c m))
  rw [←ve]
  exact f u

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

lemma At.unique {P T : HSpace n →L[ℝ] HSpace n} (hx : SmoothProj n d X)
    (p : At X d x P) (a : At X d x T) : P = T := by
  ext u : 1
  apply sub_eq_zero.mp
  apply positive
  have e (v) : dot n (P u - T u) v = dot n u (P v) - dot n u (T v) := by
    rw [map_sub,_root_.sub_apply,p.1,a.1]
  rw [map_sub,e,e,p.holds hx (p.inside u),a.holds hx (p.inside u),
    p.holds hx (a.inside u),a.holds hx (a.inside u),sub_self,sub_self,sub_self]

def family (X : Set (HSpace n)) (d : ℕ)
    (P : HSpace n → HSpace n →L[ℝ] HSpace n) :=
  ContDiff ℝ ∞ P ∧ ∀ x ∈ X, At X d x (P x)

theorem projection (hx : SmoothProj n d X) :
    ∃ P : HSpace n → HSpace n →L[ℝ] HSpace n, family X d P := by
  have loc : ∀ x ∈ X, ∃ (V : Set (HSpace n)) (p : HSpace n → HSpace n →L[ℝ] HSpace n),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, ContDiffAt ℝ ∞ p y) ∧
      ∀ y ∈ X ∩ V, ∀ c, At X d y c → c = p y := by
    intro x xm
    obtain ⟨C,c⟩ := charts hx x xm
    have sm : ContDiff ℝ ∞ (localD C) := (C.sm.fderiv_right (by simp)).comp C.sq
    refine ⟨C.V ∩ C.Q ⁻¹' C.U,fun y => ortho (dot n) (localD C y),
      C.op.inter (C.hol.1.preimage C.sq.continuous),⟨c,(C.right _ ⟨xm,c⟩).1⟩,?_,?_⟩
    · exact fun _ h => smooth positive sm (chart_regular C h.2)
    · exact fun _ h _ a => a.unique hx (point C ⟨h.1,h.2.1⟩)
  obtain ⟨P,hp,e⟩ := extend_local (FiberPiece.projective_compact hx.1) (At X d) loc
  refine ⟨P,hp,fun x mx => ?_⟩
  obtain ⟨C,c⟩ := charts hx x mx
  have a := point C (x:=x) ⟨mx,c⟩
  rw [←e x mx _ a]
  exact a

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

open VolumePatch

lemma dot_trace (U V : HSpace n) (v : ProjectiveFrame.SelfAdj V) :
    dot n U V = (matrix U * matrix V).trace.re := by
  unfold ProjectiveFrame.SelfAdj at v
  rw [dot_def,Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,entry,v,Complex.re_sum]

lemma turn_matrix {U V : HSpace n} (u : ProjectiveFrame.SelfAdj U)
    (v : ProjectiveFrame.SelfAdj V) :
    matrix (ProjectiveFrame.turn n U V) = Complex.I •
      (matrix V * matrix U - matrix U * matrix V) := by
  unfold ProjectiveFrame.SelfAdj at u v
  ext i j
  rw [entry,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  change ProjectiveFrame.turnAux U V (i,j) = _
  simp only [ProjectiveFrame.turnAux,ProjectiveFrame.right,entry,star_sum,star_mul,
    u,v,smul_eq_mul]
  congr 2
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma normal_turn (h : HolLiftInto X U g) (ht : t ∈ U) (u v w : HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    dot n (ProjectiveFrame.turn n (D u) (D v)) (D w) = 0 := by
  intro D
  have herm (z : HChartSpace d) : ProjectiveFrame.SelfAdj (D z) :=
    ProjectiveFrame.diff_self (ProjectiveFrame.smooth_at h ht) z
  rw [dot_trace _ _ (herm w),turn_matrix (herm u) (herm v),
    Matrix.smul_mul,sub_mul,Matrix.trace_smul,Matrix.trace_sub,
    mul_assoc,mul_assoc,triple_plot h ht v u w,triple_plot h ht u v w,sub_zero,smul_zero,
    Complex.zero_re]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

lemma triple_tangent {P : HSpace n →L[ℝ] HSpace n} (hx : SmoothProj n d X)
    (p : At X d x P) {u v w : HSpace n} (a : Tangent X d x u)
    (b : Tangent X d x v) (c : Tangent X d x w) :
    dot n (ProjectiveFrame.turn n u v) w = 0 := by
  obtain ⟨U,g,h,t,ht,_,_,_,q⟩ := p.2
  obtain ⟨u',eu⟩ := q u
  obtain ⟨v',ev⟩ := q v
  obtain ⟨w',ew⟩ := q w
  rw [←p.holds hx a,←p.holds hx b,←p.holds hx c,eu,ev,ew]
  exact normal_turn h ht _ _ _

lemma parallel {P : HSpace n →L[ℝ] HSpace n} (hx : SmoothProj n d X)
    (p : At X d x P) {u v : HSpace n} (a : Tangent X d x u) (b : Tangent X d x v) :
    P (ProjectiveFrame.turn n u v) = 0 := by
  apply positive
  rw [p.1]
  exact triple_tangent hx p a b (p.inside _)

theorem field_exists :
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∃ P J : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) ∧
      ContDiff ℝ ∞ J ∧
      ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
        let x := projPt (g t)
        let D := fderiv ℝ (fun s => projPt (g s)) t
        (∀ u, J x (D u) = D (Complex.I • u)) ∧
        ∀ u v, P x (fderiv ℝ J x (D u) (D v)) = 0 := by
  intro n d X hx _ E h
  obtain ⟨P,p⟩ := projection hx
  refine ⟨P,ProjectiveFrame.turn n,p,(ProjectiveFrame.turn n).contDiff,?_⟩
  intro U g k t ht x D
  have mem (u : HChartSpace d) : Tangent X d x (D u) := ⟨U,g,k,t,ht,rfl,u,rfl⟩
  refine ⟨fun u => ProjectiveFrame.turned k ht u,?_⟩
  intro u v
  rw [ContinuousLinearMap.fderiv]
  exact parallel hx (p.2 _ (k.2.2 t ht).2) (mem u) (mem v)

end
end OrthFrame

end

end

section

section

open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap
open scoped ContDiff
namespace RealTrace
noncomputable section
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def matrix (n : ℕ) : HSpace n →ₗ[ℝ] Mat n where
  toFun z := Matrix.of fun i j => z (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mat (x : HSpace n) (i j : Fin (n+1)) : matrix n x i j = x (i,j) := rfl

def third (x u : HSpace n) : HSpace n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun v := (matrix n x * (matrix n u * matrix n v)).trace
    map_add' := by intros; rw [map_add,mul_add,mul_add,Matrix.trace_add]
    map_smul' := by
      intros
      rw [map_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul]
      rfl }

lemma third_apply (x u v : HSpace n) :
    third x u v = (matrix n x * (matrix n u * matrix n v)).trace := rfl

def second (x : HSpace n) : HSpace n →L[ℝ] HSpace n [⋀^Fin 1]→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun u := ofSubsingleton ℝ (HSpace n) ℂ 0 (third x u)
    map_add' := by
      intro u v
      apply ContinuousAlternatingMap.ext
      intro w
      change third x (u+v) (w 0) = third x u (w 0) + third x v (w 0)
      rw [third_apply,third_apply,third_apply,map_add,add_mul,mul_add,Matrix.trace_add]
    map_smul' := by
      intro r u
      apply ContinuousAlternatingMap.ext
      intro w
      change third x (r • u) (w 0) = r • third x u (w 0)
      rw [third_apply,third_apply,map_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul] }

def twoForm (x : HSpace n) := alternatizeUncurryFin (second x)

lemma twoForm_at (x : HSpace n) (v : Fin 2 → HSpace n) :
    twoForm x v = (matrix n x * (matrix n (v 0) * matrix n (v 1))).trace -
      (matrix n x * (matrix n (v 1) * matrix n (v 0))).trace := by
  rw [twoForm,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg]
  rfl

def linearTwo (n : ℕ) : HSpace n →L[ℝ] HSpace n [⋀^Fin 2]→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := twoForm
    map_add' := by
      intro x y
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ContinuousAlternatingMap.add_apply,twoForm_at,map_add,add_mul,Matrix.trace_add]
      abel
    map_smul' := by
      intro r u
      apply ContinuousAlternatingMap.ext
      intro v
      change twoForm (r • u) v = r • twoForm u v
      rw [twoForm_at,twoForm_at,map_smul,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.trace_smul,Matrix.trace_smul,smul_sub] }

lemma smooth_two : ContDiff ℝ ∞ (@twoForm n) := (linearTwo n).contDiff

lemma d_two (x u : HSpace n) : fderiv ℝ twoForm x u = twoForm u := by
  change fderiv ℝ (linearTwo n) x u = linearTwo n u
  rw [ContinuousLinearMap.fderiv]

lemma formula (x u v : HSpace n) :
    twoForm x ![u,v] = ∑ i, ∑ j, ∑ k, x (i,j) *
      (u (j,k) * v (k,i) - v (j,k) * u (k,i)) := by
  rw [twoForm_at,← Matrix.trace_sub,← mul_sub]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,mat,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_sub]
  rfl


end
end RealTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

lemma zero_sandwich {P U : ComplexMat n} (e : P * P = P) (h : Tang P U) :
    P * U * P = 0 := by
  have a : P * (P*U + U*P) = P*U := congrArg (P * ·) h
  rw [mul_add,←mul_assoc,e,←mul_assoc,add_eq_left] at a
  exact a

lemma trace_pair {P U V : ComplexMat n} (e : P * P = P)
    (u : Tang P U) (v : Tang P V) :
    (P * (U * (Complex.I • (V * P - P * V)))).trace -
      (P * ((Complex.I • (V * P - P * V)) * U)).trace = Complex.I * (U * V).trace := by
  have a := zero_sandwich e u
  have b := zero_sandwich e v
  have r : (P * (U * (V * P - P * V))).trace = (P * U * V).trace := by
    rw [mul_sub,mul_sub,←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,a,zero_mul,sub_zero,
      Matrix.trace_mul_comm,←mul_assoc,←mul_assoc,e]
  have s : P * ((V * P - P * V) * U) = -(P * V * U) := by
    rw [sub_mul,mul_sub,←mul_assoc,←mul_assoc,b,zero_mul,zero_sub,←mul_assoc,←mul_assoc,e]
  have t : (P * V * U).trace = (U * P * V).trace := by
    rw [Matrix.trace_mul_comm,←mul_assoc]
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,r,s,Matrix.trace_neg,t,smul_neg,sub_neg_eq_add,
    ←smul_add,←Matrix.trace_add,←add_mul,show P*U + U*P = U from u,smul_eq_mul]

lemma canonical : Canonical (@RealTrace.twoForm n) := RealTrace.formula

abbrev metric (n : ℕ) := beta (canonical (n:=n))

lemma tangent_matrix (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    Tang (matrix (plot g t)) (matrix (fderiv ℝ (plot g) t v)) := by
  unfold Tang
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  have q := ProjectiveFrame.tangent h ht v i j
  simp only [entry]
  simp only [LocalPotential.plot,ProjectiveFrame.plot] at *
  exact Eq.trans (congrArg (fun x => (∑ k, projPt (g t) (i,k) *
      fderiv ℝ (plot g) t v (k,j)) + x)
    (Finset.sum_congr rfl fun k _ => mul_comm _ _)) q

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

lemma metric_on (h : HolLiftInto X U g) (ht : t ∈ U) (v w : HChartSpace d) :
    let p := plot g t
    let D := fderiv ℝ (plot g) t
    metric n p (D v) (D w) = dot n (D v) (D w) := by
  intro p D
  have e : matrix p * matrix p = matrix p := by
    ext i j
    rw [Matrix.mul_apply]
    exact ProjectiveFrame.project_pair (h.2.2 t ht).1 i j
  have a : ProjectiveFrame.SelfAdj p := ProjectiveFrame.projector (g t)
  have b : ProjectiveFrame.SelfAdj (D v) := ProjectiveFrame.diff_self (ProjectiveFrame.smooth_at h ht) v
  change tri canonical p (D w) (ProjectiveFrame.turn n p (D v)) = _
  rw [tri_at,commutator_trace canonical,turn_matrix a b,trace_pair e (tangent_matrix h ht w)
    (tangent_matrix h ht v),dot_sym,dot_trace _ _ b]
  simp [D]

lemma metric_tangent (hx : SmoothProj n d X) (mx : x ∈ X)
    {u v : HSpace n} (a : Tangent X d x u) (b : Tangent X d x v) :
    metric n x u v = dot n u v := by
  obtain ⟨C,hit⟩ := charts hx _ mx
  have m := C.right x ⟨mx,hit⟩
  have w (u v) := metric_on C.hol m.1 u v
  rw [←(C.agrees m.1).fderiv_eq,←C.rep _ m.1,m.2] at w
  exact (show metric n x u v = _ from by
    have mm := w (fderiv ℝ C.Q x u) (fderiv ℝ C.Q x v)
    have ea := within C hit a
    have eb := within C hit b
    unfold CoordinateTrace.localD at ea eb
    dsimp only at mm
    rwa [ea,eb] at mm)

lemma covered (hx : SmoothProj n d X) (hd : 1 ≤ d) : Covers X (metric n) (d+d) := by
  intro x mx
  obtain ⟨U,g,h,t,ht,e,inj,norm⟩ :=
    ProjectiveFrame.normalized n d X hx hd RealTrace.twoForm canonical x mx
  subst x
  obtain ⟨B,_,eq⟩ := make_box hx canonical h ht inj norm
  have z := (B.c.inside _ B.z).2
  rw [eq B.z] at z
  change plot g (recenter t 0) ∈ B.c.V at z
  rw [recenter_zero] at z
  exact ⟨B,z⟩

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

lemma tangent_map (hx : SmoothProj n d X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → HSpace n} {x : E} (s : DifferentiableAt ℝ f x)
    (m : ∀ᶠ y in 𝓝 x, f y ∈ X) (v : E) :
    Tangent X d (f x) (fderiv ℝ f x v) := by
  obtain ⟨C,c⟩ := charts hx _ m.self_of_nhds
  have eq : C.P ∘ (C.Q ∘ f) =ᶠ[𝓝 x] f := by
    filter_upwards [m,s.continuousAt.preimage_mem_nhds (C.op.mem_nhds c)] with y hy hv
    exact (C.right _ ⟨hy,hv⟩).2
  obtain ⟨h,r⟩ := C.right _ ⟨m.self_of_nhds,c⟩
  refine ⟨C.U,C.g,C.hol,C.Q (f x),h,(C.rep _ h).symm.trans r,
    fderiv ℝ C.Q (f x) (fderiv ℝ f x v),?_⟩
  have d := (C.sq.differentiable (by simp) _).hasFDerivAt.comp x s.hasFDerivAt
  have p := (C.sm.differentiable (by simp) _).hasFDerivAt.comp x d
  rw [←(C.agrees h).fderiv_eq]
  exact DFunLike.congr_fun ((p.congr_of_eventuallyEq eq.symm).unique s.hasFDerivAt) v

lemma tangent_frame (hx : SmoothProj n d X) (hz : z ∈ A.U) (v : R m) :
    Tangent X d (A.P z) (fderiv ℝ A.P z v) := by
  apply tangent_map hx (A.dp.differentiable (by simp) _)
  filter_upwards [A.op.mem_nhds hz] with y hy using (A.inside _ hy).1

lemma tangent_inverse (hz : z ∈ A.U) {v} (m : Tangent X d (A.P z) v) :
    fderiv ℝ A.P z (fderiv ℝ A.Q (A.P z) v) = v := by
  obtain ⟨U,g,h,t,ht,eq,u,rfl⟩ := m
  have s := plot_smooth h t ht
  have hit : plot g t ∈ A.V := eq.symm ▸ (A.inside _ hz).2
  have f : A.P ∘ (A.Q ∘ plot g) =ᶠ[𝓝 t] plot g := by
    filter_upwards [h.1.mem_nhds ht,s.continuousAt.preimage_mem_nhds (A.ov.mem_nhds hit)]
      with y hy hv
    exact (A.right _ ⟨(h.2.2 _ hy).2,hv⟩).2
  have a := s.differentiableAt (by simp)
  have b := (A.dq.differentiable (by simp) _).hasFDerivAt.comp t a.hasFDerivAt
  have c := (A.dp.differentiable (by simp) _).hasFDerivAt.comp t b
  have l : fderiv ℝ A.P (A.Q (plot g t)) (fderiv ℝ A.Q (plot g t)
      (fderiv ℝ (plot g) t u)) = fderiv ℝ (plot g) t u :=
    DFunLike.congr_fun ((c.congr_of_eventuallyEq f.symm).unique a.hasFDerivAt) u
  rwa [eq,A.left _ hz] at l

lemma frame_left (hz : z ∈ A.U) (v : R m) :
    fderiv ℝ A.Q (A.P z) (fderiv ℝ A.P z v) = v := by
  have q : A.Q ∘ A.P =ᶠ[𝓝 z] id := by
    filter_upwards [A.op.mem_nhds hz] with y hy using A.left _ hy
  have r := (A.dq.differentiable (by simp) _).hasFDerivAt.comp z
    (A.dp.differentiable (by simp) _).hasFDerivAt
  exact DFunLike.congr_fun ((r.congr_of_eventuallyEq q.symm).unique (hasFDerivAt_id _)) v

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

abbrev IJ (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Idx (n : ℕ) := IJ n ⊕ IJ n

def axis : Idx n → HSpace n := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)

lemma axis_r (i : IJ n) (v : HSpace n) : dot n (axis (.inl i)) v = (v i).re := by
  rw [dot_def,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [axis]
  · intro j _ h
    simp [axis,Pi.single_apply,h]

lemma axis_i (i : IJ n) (v : HSpace n) : dot n (axis (.inr i)) v = (v i).im := by
  rw [dot_def,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [axis]
  · intro j _ h
    simp [axis,Pi.single_apply,h]

lemma resolve (v : HSpace n) : ∑ i : Idx n, dot n (axis i) v • axis i = v := by
  rw [Fintype.sum_sum_type]
  simp only [axis_r,axis_i]
  funext i
  simp [axis,Finset.sum_apply,Pi.single_apply,Complex.real_smul,mul_ite,Complex.re_add_im]

lemma resolve_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HSpace n →L[ℝ] F) (v : HSpace n) :
    ∑ i : Idx n, dot n (axis i) v • L (axis i) = L v := by
  conv_rhs => rw [←resolve v,map_sum]
  simp only [map_smul]

lemma resolve_dot (u v : HSpace n) :
    ∑ i : Idx n, dot n (axis i) u * dot n (axis i) v = dot n u v := by
  have a := resolve_at (dot n v) u
  have r (i : Idx n) := dot_sym v (axis i)
  simpa only [r,dot_sym v u,smul_eq_mul] using a

def div (P : HSpace n → HSpace n →L[ℝ] HSpace n) (Y : HSpace n → HSpace n)
    (x : HSpace n) : ℝ := ∑ i : Idx n, dot n (axis i) (fderiv ℝ Y x (P x (axis i)))

lemma div_sm {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Y : HSpace n → HSpace n}
    (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (div P Y) :=
  ContDiff.sum fun i _ => (dot n (axis i)).contDiff.comp
    ((s.fderiv_right (by simp)).clm_apply (p.clm_apply contDiff_const))

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

def decoder (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : Patch (R m) (HSpace n) X) (z : R m) : HSpace n →L[ℝ] R m :=
  (fderiv ℝ A.Q (A.P z)).comp (P (A.P z))

lemma decode (p : family X d P) (hz : z ∈ A.U) (v : HSpace n) :
    fderiv ℝ A.P z (decoder P A z v) = P (A.P z) v :=
  tangent_inverse hz ((p.2 _ (A.inside _ hz).1).inside v)

lemma decode_left (hx : SmoothProj n d X) (p : family X d P) (hz : z ∈ A.U) (v : R m) :
    decoder P A z (fderiv ℝ A.P z v) = v := by
  rw [decoder,ContinuousLinearMap.comp_apply,(p.2 _ (A.inside _ hz).1).holds hx
    (tangent_frame hx hz v),frame_left hz]

lemma decode_expand (p : family X d P) (hz : z ∈ A.U) (v : HSpace n) :
    P (A.P z) v = ∑ i, decoder P A z v i • coord A z i := by
  conv_lhs => rw [←decode p hz,←decompose (decoder P A z v),map_sum]
  simp only [map_smul,coord]

lemma div_local (p : family X d P) (hz : z ∈ A.U) (Y : HSpace n → HSpace n) :
    div P Y (A.P z) =
      ∑ i, decoder P A z (fderiv ℝ Y (A.P z) (coord A z i)) i := by
  let L := fderiv ℝ Y (A.P z)
  let K := decoder P A z
  have r (i : Fin m) : K (L (coord A z i)) i =
      ∑ j : Idx n, dot n (axis j) (L (coord A z i)) * K (axis j) i := by
    rw [←resolve_at K]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change ∑ j, dot n (axis j) (L (P (A.P z) (axis j))) = ∑ i, K (L (coord A z i)) i
  simp_rw [r,decode_expand p hz,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {G : R m → Mat m} {ρ : R m → ℝ} {z : R m}

lemma density_formula (dg : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) z)
    (dr : DifferentiableAt ℝ ρ z) (p : ρ z ≠ 0) (eq : ∀ᶠ y in 𝓝 z, (ρ y)^2 = (G y).det)
    (v : R m) (A : Mat m)
    (h : ∀ i j, fderiv ℝ (fun y => G y i j) z v = (Aᵀ * G z + G z * A) i j) :
    fderiv ℝ ρ z v = ρ z * A.trace := by
  let N := (G z)⁻¹
  let H := fun y => N * G y
  let R₀ := fun y => (ρ z)⁻¹ * ρ y
  have nz : IsUnit (G z).det := isUnit_iff_ne_zero.mpr
    (by rw [←eq.self_of_nhds];exact pow_ne_zero _ p)
  have hg : H z = 1 := Matrix.nonsing_inv_mul _ nz
  have ag : G z * N = 1 := Matrix.mul_nonsing_inv _ nz
  have b (i j : Fin m) (k : Fin m) (_ : k ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => N i k * G y k j) z :=
    (differentiableAt_const _).mul (dg k j)
  have d (i j : Fin m) : DifferentiableAt ℝ (fun y => H y i j) z := by
    simp only [H,Matrix.mul_apply]
    exact DifferentiableAt.fun_sum (b i j)
  have r : DifferentiableAt ℝ R₀ z := (differentiableAt_const _).mul dr
  have er : R₀ z = 1 := inv_mul_cancel₀ p
  have rel : ∀ᶠ y in 𝓝 z, (R₀ y)^2 = (H y).det := by
    filter_upwards [eq] with y hy
    dsimp only [H,N,R₀]
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,mul_pow,inv_pow,eq.self_of_nhds,hy]
  have j (i) : fderiv ℝ (fun y => H y i i) z v = (N * (Aᵀ * G z + G z * A)) i i := by
    change fderiv ℝ (fun y => ∑ k, N i k * G y k i) z v = _
    rw [fderiv_fun_sum (b i i),_root_.sum_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dprod (differentiableAt_const _) (dg k i),h]
    simp
  have deriv : fderiv ℝ R₀ z v = (ρ z)⁻¹ * fderiv ℝ ρ z v := by
    unfold R₀
    rw [dprod (differentiableAt_const _) dr]
    simp
  have w := rho_first d r hg er rel v
  rw [deriv] at w
  simp_rw [j] at w
  change 2 * _ = (N * (Aᵀ * G z + G z * A)).trace at w
  rw [mul_add,←mul_assoc N Aᵀ,←mul_assoc N (G z),show N * G z = 1 from hg,one_mul,
    Matrix.trace_add,Matrix.trace_mul_comm _ (G z),←mul_assoc (G z) N,ag,one_mul,Matrix.trace_transpose] at w
  have a : (ρ z)⁻¹ * fderiv ℝ ρ z v = A.trace := by linarith
  rw [←a,←mul_assoc,mul_inv_cancel₀ p,one_mul]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

def realGram (A : Patch (R m) (HSpace n) X) (y : R m) : Mat m :=
  Matrix.of fun i j => dot n (coord A y i) (coord A y j)

lemma correct_gram (hx : SmoothProj n d X) (hz : z ∈ A.U) :
    VolumePatch.gram (metric n) A z = realGram A z := by
  ext i j
  rw [VolumePatch.gram,realGram,Matrix.of_apply,Matrix.of_apply]
  have h := metric_tangent hx (A.inside z hz).1
    (tangent_frame hx (A:=A) hz (e i)) (tangent_frame hx (A:=A) hz (e j))
  unfold coord
  exact h

lemma velocity_sm (A : Patch (R m) (HSpace n) X) (i : Fin m) :
    ContDiff ℝ ∞ (fun y => coord A y i) := (A.dp.fderiv_right (by simp)).clm_apply contDiff_const

lemma realGram_sm (A : Patch (R m) (HSpace n) X) (i j : Fin m) :
    ContDiff ℝ ∞ (fun y => realGram A y i j) :=
  ((dot n).contDiff.comp (velocity_sm A i)).clm_apply (velocity_sm A j)

def accel (A : Patch (R m) (HSpace n) X) (z v : R m) :=
  fderiv ℝ (fderiv ℝ A.P) z v

def conn (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : Patch (R m) (HSpace n) X) (z v : R m) : Mat m :=
  Matrix.of fun i j => decoder P A z (accel A z v (e j)) i

lemma gram_step (A : Patch (R m) (HSpace n) X) (z v : R m) (i j : Fin m) :
    fderiv ℝ (fun y => realGram A y i j) z v =
      dot n (accel A z v (e i)) (coord A z j) +
      dot n (coord A z i) (accel A z v (e j)) := by
  have h (k) := (velocity_sm A k).differentiable (by simp) z
  have p (k) : fderiv ℝ (fun y => coord A y k) z v = accel A z v (e k) := by
    have q := (A.dp.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
    unfold coord
    rw [fderiv_clm_apply q (differentiableAt_const _)]
    simp [accel]
  have m : HasFDerivAt (fun y => dot n (coord A y i))
      ((dot n).comp (fderiv ℝ (fun y => coord A y i) z)) z :=
    VolumePatch.post_linear (G:= HSpace n →L[ℝ] ℝ) (h i).hasFDerivAt (dot n)
  change fderiv ℝ (fun y => dot n (coord A y i) (coord A y j)) z v = _
  rw [fderiv_clm_apply m.differentiableAt (h j),m.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,p,add_comm]

lemma gram_conn (hx : SmoothProj n d X) (p : family X d P) (hz : z ∈ A.U)
    (v : R m) (i j : Fin m) :
    fderiv ℝ (fun y => realGram A y i j) z v =
      ((conn P A z v)ᵀ * realGram A z + realGram A z * conn P A z v) i j := by
  have q := p.2 _ (A.inside _ hz).1
  have u (k) : P (A.P z) (coord A z k) = coord A z k := q.holds hx (tangent_frame hx hz _)
  rw [gram_step,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  congr 1
  · rw [←u j,←q.1,decode_expand p hz,map_sum,_root_.sum_apply]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,conn,realGram,
      Matrix.transpose_apply,Matrix.of_apply]
  · rw [←u i,q.1,decode_expand p hz,map_sum]
    simp only [map_smul,smul_eq_mul,conn,realGram,Matrix.of_apply,mul_comm]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

def liftVec (A : Patch (R m) (HSpace n) X) (Y : HSpace n → HSpace n) (y : R m) :=
  fderiv ℝ A.Q (A.P y) (Y (A.P y))

lemma liftVec_sm (A : Patch (R m) (HSpace n) X) (s : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (liftVec A Y) :=
  ((A.dq.fderiv_right (by simp)).comp A.dp).clm_apply (s.comp A.dp)

lemma lift_derivative (s : ContDiff ℝ ∞ Y) (t : ∀ x ∈ X, Tangent X d x (Y x))
    (hz : z ∈ A.U) (v : R m) :
    fderiv ℝ Y (A.P z) (fderiv ℝ A.P z v) =
      fderiv ℝ A.P z (fderiv ℝ (liftVec A Y) z v) +
        fderiv ℝ (fderiv ℝ A.P) z (liftVec A Y z) v := by
  have ev : Y ∘ A.P =ᶠ[𝓝 z] fun y => fderiv ℝ A.P y (liftVec A Y y) := by
    filter_upwards [A.op.mem_nhds hz] with y hy
    exact (tangent_inverse hy (t _ (A.inside _ hy).1)).symm
  have q := DFunLike.congr_fun (ev.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_comp _ (s.differentiable (by simp) _) (A.dp.differentiable (by simp) _),
    fderiv_clm_apply ((A.dp.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _)
      ((liftVec_sm A s).differentiable (by simp) _)] at q
  rw [A.dp.contDiffAt.isSymmSndFDerivAt (x:=z) (by simp;decide) (liftVec A Y z) v]
  exact q

lemma component_d (s : ContDiff ℝ ∞ Y) (A : Patch (R m) (HSpace n) X)
    (z v : R m) (i : Fin m) :
    fderiv ℝ (fun y => liftVec A Y y i) z v = fderiv ℝ (liftVec A Y) z v i := by
  let L : R m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change fderiv ℝ (L ∘ liftVec A Y) z v = _
  rw [fderiv_comp _ (L.differentiable _) ((liftVec_sm A s).differentiable (by simp) _),
    ContinuousLinearMap.fderiv]
  rfl

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

lemma density_change (hx : SmoothProj n d X) (p : family X d P)
    {C : Box X (metric n) m} (hz : z ∈ C.c.U) (v : R m) :
    fderiv ℝ C.ρ z v = C.ρ z * (conn P C.c z v).trace := by
  have r : ∀ᶠ y in 𝓝 z, (C.ρ y)^2 = (realGram C.c y).det := by
    filter_upwards [C.c.op.mem_nhds hz] with y hy
    rw [C.dens _ hy,correct_gram hx hy]
  exact density_formula (G:=realGram C.c)
    (fun i j => (realGram_sm C.c i j).differentiable (by simp) z)
    (C.dρ.differentiable (by simp) z) (Box.pos (C:=C) hz).ne' r v _
    (gram_conn hx p hz v)

lemma local_div (hx : SmoothProj n d X) (p : family X d P)
    (s : ContDiff ℝ ∞ Y) (t : ∀ x ∈ X, Tangent X d x (Y x)) (hz : z ∈ A.U) :
    div P Y (A.P z) =
      (∑ i, fderiv ℝ (fun y => liftVec A Y y i) z (e i)) +
        (conn P A z (liftVec A Y z)).trace := by
  rw [div_local p hz Y,Matrix.trace,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component_d s,coord,lift_derivative s t hz,map_add,decode_left hx p hz,Pi.add_apply]
  rfl

lemma coordinate_div (hx : SmoothProj n d X) (p : family X d P)
    (s : ContDiff ℝ ∞ Y) (t : ∀ x ∈ X, Tangent X d x (Y x))
    {C : Box X (metric n) m} (hz : z ∈ C.c.U) :
    C.ρ z * div P Y (C.c.P z) =
      ∑ i, fderiv ℝ (fun y => C.ρ y * liftVec C.c Y y i) z (e i) := by
  let V := liftVec C.c Y
  have a (i) : DifferentiableAt ℝ (fun y => liftVec C.c Y y i) z :=
    (contDiff_pi.mp (liftVec_sm C.c s) i).differentiable (by simp) _
  have b : fderiv ℝ C.ρ z (V z) = ∑ i, V z i * fderiv ℝ C.ρ z (e i) := by
    conv_lhs => rw [←decompose (V z),map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [local_div hx p s t hz,mul_add,←density_change hx p hz,b,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (dprod (C.dρ.differentiable (by simp) z)
    (a i) (e i)).symm

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

lemma compact_flux (C : Box X (metric n) m) (hx : IsCompact X)
    (s : ContDiff ℝ ∞ Y) (loc : tsupport Y ⊆ C.c.V) (i : Fin m) :
    ∃ f : R m → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ C.c.U ∧
      EqOn f (fun y => C.ρ y * liftVec C.c Y y i) C.c.U := by
  let F (y : R m) := C.ρ y * liftVec C.c Y y i
  let f := C.c.U.indicator F
  let K := C.c.Q '' (X ∩ tsupport Y)
  have k : IsCompact K := (hx.inter_right (isClosed_tsupport _)).image C.c.dq.continuous
  have m : K ⊆ C.c.U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (C.c.right x ⟨hx.1,loc hx.2⟩).1
  have q : tsupport f ⊆ K := by
    refine closure_minimal ?_ k.isClosed
    intro y hy
    by_cases h : y ∈ C.c.U
    · refine ⟨C.c.P y,⟨(C.c.inside _ h).1,subset_tsupport _ ?_⟩,C.c.left _ h⟩
      intro z
      apply hy
      rw [show f y = _ from indicator_of_mem h F]
      simp [F,liftVec,z]
    · exact False.elim (hy (indicator_of_notMem h _))
  refine ⟨f,?_,k.of_isClosed_subset (isClosed_tsupport _) q,q.trans m,
    fun _ h => indicator_of_mem h _⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases h : y ∈ C.c.U
  · have a : f =ᶠ[𝓝 y] F := by
      filter_upwards [C.c.op.mem_nhds h] with w hw using indicator_of_mem hw _
    exact (C.dρ.mul (contDiff_pi.mp (liftVec_sm C.c s) i)).contDiffAt.congr_of_eventuallyEq a
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun l => h (m (q l))))

lemma deriv_integral {f : R m → ℝ} {O : Set (R m)} (df : ContDiff ℝ ∞ f)
    (k : HasCompactSupport f) (a : tsupport f ⊆ O) (v : R m) :
    (∫ y in O, fderiv ℝ f y v) = 0 := by
  have d : ContDiff ℝ ∞ (fun _ : R m => (1:ℝ)) := contDiff_const
  have c := ((d.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))).continuous
  have t : (∫ y, (1 : ℝ) * fderiv ℝ f y v) =
      - ∫ y, fderiv ℝ (fun _ : R m => (1:ℝ)) y v * f y :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((c.mul df.continuous).integrable_of_hasCompactSupport k.mul_left)
      ((continuous_const.mul (((df.fderiv_right (m:=∞) (by simp)).clm_apply
        (contDiff_const (c:=v))).continuous)).integrable_of_hasCompactSupport
          (k.fderiv_apply ℝ _).mul_left)
      ((continuous_const.mul df.continuous).integrable_of_hasCompactSupport k.mul_left)
      (fun _ _ => differentiableAt_const _) (fun _ _ => df.differentiable (by simp) _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa using t
  · intro y hy
    have z : f =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp (fun j => hy (a j))
    rw [z.fderiv_eq]
    simp

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

variable [IsFiniteMeasure μ]

lemma local_integral (hx : SmoothProj n d X) (p : family X d P)
    (H : Atlas X (metric n) m μ)
    (s : ContDiff ℝ ∞ Y) (t : ∀ x ∈ X, Tangent X d x (Y x))
    (C : Box X (metric n) m) (loc : tsupport Y ⊆ C.c.V) :
    (∫ x, div P Y x ∂μ) = 0 := by
  have z (x) (_ : x ∈ X) (h : x ∉ C.c.V) : div P Y x = 0 := by
    have e : Y =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp (fun i => h (loc i))
    unfold div
    simp [e.fderiv_eq (𝕜:=ℝ)]
  rw [H.focus C (H.full.integrable (div_sm p.1 s).continuous) z]
  choose f df k r a using compact_flux C H.full.compact s loc
  let q (i : Fin m) (y : R m) := fderiv ℝ (f i) y (e i)
  have iq (i) : Integrable (q i) :=
    (((df i).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      ((k i).fderiv_apply ℝ (e i))
  have eq : EqOn (fun y => C.ρ y * div P Y (C.c.P y))
      (fun y => ∑ i, q i y) C.c.U := by
    intro y hy
    change C.ρ y * div P Y (C.c.P y) = ∑ i, q i y
    rw [coordinate_div hx p s t hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    have b : f i =ᶠ[𝓝 y] fun w => C.ρ w * liftVec C.c Y w i := by
      filter_upwards [C.c.op.mem_nhds hy] with w hw using a i hw
    exact (DFunLike.congr_fun (b.fderiv_eq (𝕜:=ℝ)) (e i)).symm
  rw [setIntegral_congr_fun C.c.op.measurableSet eq,integral_finsetSum _
    (fun i _ => (iq i).integrableOn)]
  exact Finset.sum_eq_zero fun i _ => deriv_integral (df i) (k i) (r i) (e i)

lemma div_congr (p : family X d P) {Z : HSpace n → HSpace n}
    (s : ContDiff ℝ ∞ Y) (r : ContDiff ℝ ∞ Z) (eq : EqOn Y Z X) (mx : x ∈ X) :
    div P Y x = div P Z x := by
  have a (v : HSpace n) : fderiv ℝ Y x (P x v) = fderiv ℝ Z x (P x v) := by
    obtain ⟨U,g,h,t,ht,pt,u,e⟩ := (p.2 x mx).inside v
    have b : Y ∘ plot g =ᶠ[𝓝 t] Z ∘ plot g := by
      filter_upwards [h.1.mem_nhds ht] with y hy using eq (h.2.2 y hy).2
    have l := DFunLike.congr_fun (b.fderiv_eq (𝕜:=ℝ)) u
    have q := (plot_smooth h t ht).differentiableAt (by simp)
    rw [fderiv_comp _ (s.differentiable (by simp) _) q,
      fderiv_comp _ (r.differentiable (by simp) _) q,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pt,e] at l
    exact l
  unfold div
  simp_rw [a]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {m : ℕ} {A : Patch (R m) (HSpace n) X} {z : R m}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n}
  {Y : HSpace n → HSpace n} {μ : Measure (HSpace n)}

lemma div_sum {ι : Type} [Fintype ι] {Y : ι → HSpace n → HSpace n}
    (s : ∀ i, ContDiff ℝ ∞ (Y i)) (x : HSpace n) :
    div P (fun x => ∑ i, Y i x) x = ∑ i, div P (Y i) x := by
  unfold div
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (i : ι) (j : Idx n) =>
    dot n (axis j) (fderiv ℝ (Y i) x (P x (axis j))))]
  simp only [fderiv_fun_sum (u:=Finset.univ) (A:=Y)
    (fun i _ => (s i).differentiable (by simp) x),_root_.sum_apply,map_sum]

open scoped Manifold

theorem divergence [IsFiniteMeasure μ] (hx : SmoothProj n d X) (p : family X d P)
    (H : Atlas X (metric n) m μ)
    (s : ContDiff ℝ ∞ Y) (t : ∀ x ∈ X, Tangent X d x (Y x)) :
    (∫ x, div P Y x ∂μ) = 0 := by
  classical
  let U := fun C : Box X (metric n) m => C.c.V
  have cov : X ⊆ ⋃ i, U i := fun x xm => mem_iUnion.mpr (H.cov x xm)
  obtain ⟨a,r⟩ := H.full.compact.elim_finite_subcover U (fun C => C.c.ov) cov
  have ev : X ⊆ ⋃ i : ↥a, U i.val := by
    intro x hx
    obtain ⟨i,hi,q⟩ := mem_iUnion₂.mp (r hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,q⟩
  obtain ⟨w,loc⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,HSpace n) H.full.compact.isClosed (fun i : ↥a => U i.val) (fun i => i.val.c.ov) ev
  let F (i : ↥a) (x : HSpace n) := w i x • Y x
  have df (i : ↥a) : ContDiff ℝ ∞ (F i) :=
    (contMDiff_iff_contDiff.mp (w i).contMDiff).smul s
  have ft (i : ↥a) (x) (xm : x ∈ X) : Tangent X d x (F i x) := by
    have b := p.2 _ xm
    have q : P x (F i x) = F i x := by
      unfold F
      rw [map_smul,b.holds hx (t x xm)]
    exact q ▸ b.inside (F i x)
  have fl (i : ↥a) : tsupport (F i) ⊆ i.val.c.V := by
    apply Subset.trans _ (loc i)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x e
    apply subset_tsupport
    intro h
    exact e (show F i x = 0 by unfold F;rw [h,zero_smul])
  have eq : EqOn Y (fun x => ∑ i, F i x) X := by
    intro y hy
    have one : ∑ i : ↥a, w i y = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one hy
    simp only [F,←Finset.sum_smul,one,one_smul]
  have sm : ContDiff ℝ ∞ (fun x => ∑ i, F i x) := ContDiff.sum fun i _ => df i
  have ae : div P Y =ᵐ[μ] fun x => ∑ i, div P (F i) x := by
    filter_upwards [H.full.carried] with x hx'
    exact (div_congr p s sm eq hx').trans (div_sum df x)
  rw [integral_congr_ae ae,integral_finsetSum _ (fun i _ =>
    H.full.integrable (div_sm p.1 (df i)).continuous)]
  exact Finset.sum_eq_zero fun i _ => local_integral hx p H (df i) (ft i) i.val (fl i)

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open scoped Matrix

def quarter (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun x := LinearMap.toContinuousLinearMap {
      toFun v := fun ij => Complex.I * (ProjectiveFrame.right x v ij.1 ij.2 -
        ProjectiveFrame.right v x ij.1 ij.2)
      map_add' u v := by
        funext ij
        simp only [ProjectiveFrame.right,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' c u := by
        funext ij
        simp only [ProjectiveFrame.right,Pi.smul_apply,Complex.real_smul,mul_assoc,RingHom.id_apply]
        simp_rw [mul_left_comm _ (c:ℂ) _,←Finset.mul_sum]
        ring }
    map_add' x y := by
      ext v ij
      change Complex.I * (ProjectiveFrame.right (x+y) v ij.1 ij.2 -
        ProjectiveFrame.right v (x+y) ij.1 ij.2) = Complex.I * (ProjectiveFrame.right x v ij.1 ij.2 -
        ProjectiveFrame.right v x ij.1 ij.2) + Complex.I * (ProjectiveFrame.right y v ij.1 ij.2 -
        ProjectiveFrame.right v y ij.1 ij.2)
      simp only [ProjectiveFrame.right,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
      ring
    map_smul' c x := by
      ext v ij
      change Complex.I * (ProjectiveFrame.right (c • x) v ij.1 ij.2 -
        ProjectiveFrame.right v (c • x) ij.1 ij.2) = c • (Complex.I * (ProjectiveFrame.right x v ij.1 ij.2 -
        ProjectiveFrame.right v x ij.1 ij.2))
      simp only [ProjectiveFrame.right,Pi.smul_apply,Complex.real_smul,mul_assoc]
      simp_rw [mul_left_comm _ (c:ℂ) _,←Finset.mul_sum]
      ring }

lemma quarter_matrix (x v : HSpace n) :
    matrix (quarter n x v) = Complex.I • (matrix v * matrix x - matrix x * matrix v) := by
  ext i j
  rw [entry,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  change Complex.I * (ProjectiveFrame.right x v i j - ProjectiveFrame.right v x i j) = _
  simp only [ProjectiveFrame.right,entry,smul_eq_mul]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma quarter_eq (a : ProjectiveFrame.SelfAdj x) (b : ProjectiveFrame.SelfAdj u) :
    quarter n x u = ProjectiveFrame.turn n x u := by
  have q := (quarter_matrix x u).trans (turn_matrix a b).symm
  funext ij
  exact congrArg (fun A : ComplexMat n => A ij.1 ij.2) q

lemma trace_real (u v : HSpace n) :
    dot n u v = (matrix u * (matrix v)ᴴ).trace.re := by
  rw [dot_def,Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,entry,Matrix.conjTranspose_apply,
    Complex.re_sum]

lemma quarter_skew (a : ProjectiveFrame.SelfAdj x) (u v : HSpace n) :
    dot n (quarter n x u) v = -dot n u (quarter n x v) := by
  have hx : (matrix x)ᴴ = matrix x := by
    ext i j
    exact a j i
  rw [trace_real,trace_real,quarter_matrix,quarter_matrix,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hx,
    Complex.star_def,Complex.conj_I,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_smul,sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub]
  rw [mul_assoc,mul_assoc,Matrix.trace_mul_comm (matrix x),mul_assoc,neg_smul,Complex.neg_re,neg_neg]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma At.selfadj {Q : HSpace n →L[ℝ] HSpace n} (a : At X d x Q) :
    ProjectiveFrame.SelfAdj x := by
  obtain ⟨U,g,h,t,ht,rfl,_⟩ := a.2
  exact ProjectiveFrame.projector (g t)

lemma Tangent.herm (h : Tangent X d x u) : ProjectiveFrame.SelfAdj u := by
  obtain ⟨U,g,h,t,ht,rfl,v,rfl⟩ := h
  exact ProjectiveFrame.diff_self (ProjectiveFrame.smooth_at h ht) v

lemma quarter_rot (h : HolLiftInto X U g) (ht : t ∈ U) (u : HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    quarter n (plot g t) (D u) = D (Complex.I • u) := by
  intro D
  have a : ProjectiveFrame.SelfAdj (plot g t) := ProjectiveFrame.projector (g t)
  have b : ProjectiveFrame.SelfAdj (D u) := ProjectiveFrame.diff_self
    (ProjectiveFrame.smooth_at h ht) u
  rw [quarter_eq a b]
  exact ProjectiveFrame.turned h ht u

lemma Tangent.rot (a : Tangent X d x u) : Tangent X d x (quarter n x u) := by
  obtain ⟨U,g,h,t,ht,rfl,v,rfl⟩ := a
  exact ⟨U,g,h,t,ht,rfl,Complex.I • v,(quarter_rot h ht v).symm⟩

lemma commute (hx : SmoothProj n d X) {Q : HSpace n →L[ℝ] HSpace n}
    (a : At X d x Q) (v : HSpace n) :
    Q (quarter n x v) = quarter n x (Q v) := by
  have t (w : HSpace n) : dot n (Q (quarter n x v)) w = dot n (quarter n x (Q v)) w := by
    rw [a.1,quarter_skew a.selfadj,←a.holds hx (a.inside w).rot,←a.1,
      ←quarter_skew a.selfadj,←a.1,a.holds hx (a.inside v).rot]
  apply sub_eq_zero.mp
  apply positive
  rw [map_sub (dot n),_root_.sub_apply,t,sub_self]

lemma quarter_parallel (hx : SmoothProj n d X) {Q : HSpace n →L[ℝ] HSpace n}
    (a : At X d x Q) (h : Tangent X d x u) (k : Tangent X d x v) :
    Q (fderiv ℝ (quarter n) x u v) = 0 := by
  rw [ContinuousLinearMap.fderiv,quarter_eq h.herm k.herm]
  exact parallel hx a h k

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

def Res (f : HSpace n → ℝ) : Prop :=
  ∀ v, ∑ i : Idx n, dot n (axis i) v * f (axis i) = f v

lemma expands (L : HSpace n →L[ℝ] ℝ) : Res L := fun v => resolve_at L v

variable {Q : HSpace n →L[ℝ] HSpace n} {A : HSpace n → HSpace n → ℝ}

lemma pass (p : At X d x Q) (l : ∀ v, Res (fun u => A u v)) (r : ∀ u, Res (A u)) :
    ∑ i : Idx n, A (axis i) (Q (axis i)) =
      ∑ i : Idx n, A (Q (axis i)) (axis i) := by
  simp_rw [fun i : Idx n => (r (axis i) (Q (axis i))).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := l (axis i) (Q (axis i))
  dsimp only at eq
  rw [←eq]
  exact Finset.sum_congr rfl fun j _ => by rw [←p.1,dot_sym (Q _)]

lemma pass_skew (p : ProjectiveFrame.SelfAdj x)
    (l : ∀ v, Res (fun u => A u v)) (r : ∀ u, Res (A u)) :
    ∑ i : Idx n, A (axis i) (quarter n x (axis i)) =
      - ∑ i : Idx n, A (quarter n x (axis i)) (axis i) := by
  simp_rw [fun i : Idx n => (r (axis i) (quarter n x (axis i))).symm]
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := l (axis i) (quarter n x (axis i))
  dsimp only at eq
  rw [←eq,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_sym (axis i),quarter_skew p,dot_sym (axis j) (quarter n x (axis i)),neg_mul]

lemma transfer (p : At X d x Q) {f g : HSpace n → ℝ}
    (a : Res f) (b : Res g) (h : ∀ u, g (Q u) = g u) :
    ∑ i : Idx n, f (axis i) * g (axis i) =
      ∑ i : Idx n, f (Q (axis i)) * g (axis i) := by
  let L (u v : HSpace n) := f u * g v
  have l (v : HSpace n) : Res (fun u => L u v) := by
    intro u
    simp only [L,←mul_assoc,←Finset.sum_mul,a u]
  have r (u : HSpace n) : Res (L u) := by
    intro v
    simp only [L,mul_left_comm _ (f u) _,←Finset.mul_sum,b v]
  exact (show (∑ i : Idx n, f (axis i) * g (axis i)) =
    ∑ i : Idx n, L (axis i) (Q (axis i)) from
      Finset.sum_congr rfl fun i _ => by simp [L,h]).trans
    (pass p l r)

def vector (f : Idx n → ℝ) : HSpace n := ∑ i, f i • axis i

lemma in_range (p : At X d x Q) {f : HSpace n → ℝ} (a : Res f) (h : ∀ u, f (Q u) = f u) :
    Q (vector (fun i => f (axis i))) = vector (fun i => f (axis i)) := by
  let y := vector (fun i => f (axis i))
  have e (v : HSpace n) : dot n y v = f v := by
    simp only [y,vector,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]
    simp_rw [fun i : Idx n => mul_comm (f (axis i))]
    exact a v
  change Q y = y
  apply sub_eq_zero.mp
  apply positive
  rw [map_sub (dot n),_root_.sub_apply,p.1,e,e,h,sub_self]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

structure Respect (X : Set (HSpace n)) (P J : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop where
  sm : ContDiff ℝ ∞ J
  comm : ∀ x ∈ X, ∀ u, P x (J x u) = J x (P x u)
  flat : ∀ x ∈ X, ∀ u v, P x (fderiv ℝ J x (P x u) (P x v)) = 0

def plain (n : ℕ) : HSpace n → HSpace n →L[ℝ] HSpace n :=
  fun _ => ContinuousLinearMap.id ℝ (HSpace n)

lemma plain_ok (X : Set (HSpace n)) (P : HSpace n → HSpace n →L[ℝ] HSpace n) :
    Respect X P (plain n) := by
  refine ⟨contDiff_const,fun _ _ _ => rfl,?_⟩
  intro x _ u v
  have e : fderiv ℝ (plain n) x = 0 := (hasFDerivAt_const (ContinuousLinearMap.id ℝ (HSpace n)) x).fderiv
  rw [e]
  exact map_zero (P x)

lemma quarter_ok (hx : SmoothProj n d X) (p : family X d P) :
    Respect X P (quarter n) :=
  ⟨(quarter n).contDiff,fun _ h => commute hx (p.2 _ h),
   fun _ h _ _ => quarter_parallel hx (p.2 _ h) ((p.2 _ h).inside _) ((p.2 _ h).inside _)⟩

lemma tr_perp (hx : SmoothProj n d X) {Q L : HSpace n →L[ℝ] HSpace n}
    (p : At X d x Q) (z : ∀ v, Q (L (Q v)) = 0) :
    ∑ i : Idx n, dot n (axis i) (L (Q (axis i))) = 0 := by
  let A (u v : HSpace n) := dot n u (L (Q v))
  have l (v) : Res (fun u => A u v) := expands ((dot n).flip (L (Q v)))
  have r (u) : Res (A u) := expands ((dot n u).comp (L.comp Q))
  have t := pass p l r
  simp only [A,p.holds hx (p.inside _)] at t
  rw [t]
  exact Finset.sum_eq_zero fun i _ => by rw [p.1,z,map_zero]

lemma div_basic (hx : SmoothProj n d X) (p : family X d P)
    (j : Respect X P J) (mx : x ∈ X) {Y : HSpace n → HSpace n}
    (s : ContDiff ℝ ∞ Y) (h : P x (Y x) = Y x) :
    div P (fun y => J y (Y y)) x =
      ∑ i : Idx n, dot n (axis i) (J x (fderiv ℝ Y x (P x (axis i)))) := by
  let L := (fderiv ℝ J x).flip (Y x)
  have l (v) : P x (L (P x v)) = 0 := by
    change P x (fderiv ℝ J x (P x v) (Y x)) = 0
    rw [←h]
    exact j.flat x mx _ _
  have a := tr_perp hx (p.2 _ mx) l
  unfold div
  rw [fderiv_clm_apply (j.sm.differentiable (by simp) _) (s.differentiable (by simp) _)]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,map_add,Finset.sum_add_distrib]
  exact add_eq_left.mpr a

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

def sharp (F : HSpace n → HSpace n → ℝ) (x : HSpace n) :=
  vector (fun i => F x (axis i))

variable {F : HSpace n → HSpace n → ℝ}

lemma sharp_sm (s : ∀ v, ContDiff ℝ ∞ (fun y => F y v)) :
    ContDiff ℝ ∞ (sharp F) :=
  ContDiff.sum fun i _ => (s (axis i)).smul contDiff_const

lemma sharp_d (s : ∀ v, ContDiff ℝ ∞ (fun y => F y v)) (x u : HSpace n) :
    fderiv ℝ (sharp F) x u =
      ∑ i : Idx n, fderiv ℝ (fun y => F y (axis i)) x u • axis i := by
  let f (i : Idx n) (x : HSpace n) := F x (axis i) • axis i
  have q (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (f i) x :=
    ((s _).differentiable (by simp) _).smul (differentiableAt_const _)
  change fderiv ℝ (fun y => ∑ i, f i y) x u = _
  rw [fderiv_fun_sum q,_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact DFunLike.congr_fun (((s (axis i)).differentiable (by simp) x).hasFDerivAt.smul_const
    (axis i)).fderiv u

lemma div_sharp (hx : SmoothProj n d X) (p : family X d P) (j : Respect X P J)
    (s : ∀ v, ContDiff ℝ ∞ (fun y => F y v)) (mx : x ∈ X)
    (a : Res (F x)) (h : ∀ v, F x (P x v) = F x v) :
    div P (fun y => J y (sharp F y)) x =
      ∑ i : Idx n, fderiv ℝ (fun y => F y (axis i)) x (J x (P x (axis i))) := by
  have z : P x (sharp F x) = sharp F x := in_range (p.2 _ mx) a h
  rw [div_basic hx p j mx (sharp_sm s) z]
  simp only [sharp_d s,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q := resolve_at ((fderiv ℝ (fun y => F y (axis i)) x).comp (P x)) (J x (axis i))
  simp only [ContinuousLinearMap.comp_apply,smul_eq_mul,j.comm _ mx] at q
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans q

lemma integrated {μ : Measure (HSpace n)} [IsFiniteMeasure μ] (hx : SmoothProj n d X) (p : family X d P)
    {m : ℕ} (H : Atlas X (metric n) m μ) (j : Respect X P J)
    (s : ∀ v, ContDiff ℝ ∞ (fun y => F y v))
    (a : ∀ x ∈ X, Res (F x)) (h : ∀ x ∈ X, ∀ v, F x (P x v) = F x v) :
    (∫ x, ∑ i : Idx n, fderiv ℝ (fun y => F y (axis i)) x (J x (P x (axis i))) ∂μ) = 0 := by
  let Y (x : HSpace n) := J x (sharp F x)
  have my (x) (mx : x ∈ X) : Tangent X d x (Y x) := by
    have q : P x (Y x) = Y x := by
      unfold Y
      rw [j.comm x mx,show P x (sharp F x) = sharp F x from in_range (p.2 _ mx) (a x mx) (h x mx)]
    exact q ▸ (p.2 _ mx).inside (Y x)
  refine Eq.trans (integral_congr_ae ?_) (divergence hx p H (j.sm.clm_apply (sharp_sm s)) my)
  filter_upwards [H.full.carried] with x mx using (div_sharp hx p j s mx (a x mx) (h x mx)).symm

end
end OrthFrame

end

end

section

open OMA.S_wp_hodge_conjecture Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace HodgeOperator
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ X) ∧
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) ∧
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) ∧
      ∀ T : (E → V) → (E → V), (∀ f, S f → S (T f)) →
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) →
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) →
      (∀ f, W f → W (T f)) →
      (∀ f g, W f → W g → (∫ x, b (T f) g x ∂μ) = ∫ x, b (T g) f x ∂μ) →
      ∀ A, S A → ∃ U H, W U ∧ W H ∧ (∀ x ∈ X, M A x = H x + T U x) ∧
        (∀ x ∈ X, T H x = 0)
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    let m := fun {k} (f : AmbientForm E k) x => (f x).compContinuousLinearMap (P x)
    let c := fun {k} (f : AmbientForm E (k+1)) =>
      m (fun x => ∑ i, (fderiv ℝ f x (P x (e i))).curryLeft (P x (e i)))
    let T := fun f : E → V => m (extDeriv (c f)) + c (m (extDeriv f))
    (∀ f, S f → S (T f)) ∧
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) ∧
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) ∧
      (∀ f, W f → W (T f)) ∧
    (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let x := projPt (g t)
      let D := fderiv ℝ (fun u => projPt (g u)) t
      ∀ v, P x (D v) = D v)
end HodgeOperator
section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace SmoothInverse

/-- A finite volume with normalized smooth charts and a divergence formula. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    IsCompact X ∧ ∃ μ : Measure E, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ X) ∧
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) ∧
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) ∧
    (∀ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ let R := Fin m → ℝ
      ∃ U : Set R, ∃ V : Set E, ∃ g : R → E, ∃ r : E → R, ∃ w : R → ℝ,
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ g 0 = x ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      ContDiff ℝ ∞ w ∧ (∀ y ∈ U, 0 < w y ∧ g y ∈ X ∩ V ∧ r (g y) = y ∧
        ∀ u, P (g y) (fderiv ℝ g y u) = fderiv ℝ g y u) ∧
      (∀ y ∈ X ∩ V, r y ∈ U ∧ g (r y) = y) ∧
      μ.restrict V = ((volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))).map g ∧
      let D := fun i => fderiv ℝ r x (P x (e i))
      ∀ i j, (∑ k, D k i * D k j) = if i = j then 1 else 0)

/-- Control by finitely many scalar moments and the first derivatives. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), IsCompact X →
    let E := HSpace n
    ∀ P : E → E →L[ℝ] E, ContDiff ℝ ∞ P →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
    (∀ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ let R := Fin m → ℝ
      ∃ U : Set R, ∃ V : Set E, ∃ g : R → E, ∃ r : E → R, ∃ w : R → ℝ,
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ g 0 = x ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      ContDiff ℝ ∞ w ∧ (∀ y ∈ U, 0 < w y ∧ g y ∈ X ∩ V ∧ r (g y) = y ∧
        ∀ u, P (g y) (fderiv ℝ g y u) = fderiv ℝ g y u) ∧
      (∀ y ∈ X ∩ V, r y ∈ U ∧ g (r y) = y) ∧
      μ.restrict V = ((volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))).map g ∧
      let D := fun i => fderiv ℝ r x (P x (e i))
      ∀ i j, (∑ k, D k i * D k j) = if i = j then 1 else 0) →
    (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      ∀ f, ContDiff ℝ ∞ f → p f = 0 →
      (∫ x, (f x)^2 ∂μ) ≤ ε * ∫ x, ∑ i, (fderiv ℝ f x (P x (e i)))^2 ∂μ)

/-- A finite family of constraints for the graph norm estimate. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 1 ≤ d →
    let E := HSpace n
    let h := fun u v : E => ∑ i, (u i * star (v i)).re
    ∀ P : E → E →L[ℝ] E, (ContDiff ℝ ∞ P ∧
      (∀ x ∈ X, (∀ u v, h (P x u) v = h u (P x v)) ∧
        ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
          let D := fderiv ℝ (fun s => projPt (g s)) t
          projPt (g t) = x ∧ Injective D ∧ (∀ u, P x (D u) = D u) ∧
            ∀ v, ∃ u, P x v = D u)) →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
      (∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U) →
      (∀ a : E → E → ℝ, (∀ v, ContDiff ℝ ∞ (fun x => a x v)) →
        (∀ x ∈ X, ∀ v, a x (P x v) = a x v) →
        (∀ x ∈ X, ∀ v, ∑ i, h (e i) v * a x (e i) = a x v) →
        (∫ x, ∑ i, fderiv ℝ (fun y => a y (e i)) x (P x (e i)) ∂μ) = 0) →
    (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ),
      ∀ f, ContDiff ℝ ∞ f → p f = 0 →
      (∫ x, (f x)^2 ∂μ) ≤ ε * ∫ x, ∑ i, (fderiv ℝ f x (P x (e i)))^2 ∂μ) →
      ∀ T : (E → V) → (E → V), (∀ f, S f → S (T f)) →
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) →
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) →
    ∃ m : ℕ, ∃ p : (E → V) →ₗ[ℝ] (Fin m → ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ f, W f → p f = 0 → (∫ x, b f f x ∂μ) ≤ C^2 * ∫ x, b (T f) (T f) x ∂μ

/-- Regularity for the weak transpose tested on projected forms. -/
def H4 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), IsCompact X →
    let E := HSpace n
    ∀ P : E → E →L[ℝ] E, ContDiff ℝ ∞ P →
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → E := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    let V := E [⋀^Fin 2]→L[ℝ] ℂ
    let S := fun f : E → V => ContDiff ℝ ∞ f
    let W := fun f => S f ∧ ∀ x ∈ X, (f x).compContinuousLinearMap (P x) = f x
    let M := fun (f : E → V) x => (f x).compContinuousLinearMap (P x)
    let b := fun (f g : E → V) x => ∑ i, ∑ j, (f x ![e i,e j] * star (g x ![e i,e j])).re
    let L := fun (f : E → V) x => ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (P y (e i))) x (P x (e i))
    ∀ μ : Measure E, IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ X) →
    (∀ x ∈ X, (∀ v, P x (P x v) = P x v) ∧
      ∀ u v, (∑ i, (P x u i * star (v i)).re) = ∑ i, (u i * star (P x v i)).re) →
    (∀ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ let R := Fin m → ℝ
      ∃ U : Set R, ∃ V : Set E, ∃ g : R → E, ∃ r : E → R, ∃ w : R → ℝ,
      IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ g 0 = x ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ r ∧
      ContDiff ℝ ∞ w ∧ (∀ y ∈ U, 0 < w y ∧ g y ∈ X ∩ V ∧ r (g y) = y ∧
        ∀ u, P (g y) (fderiv ℝ g y u) = fderiv ℝ g y u) ∧
      (∀ y ∈ X ∩ V, r y ∈ U ∧ g (r y) = y) ∧
      μ.restrict V = ((volume.restrict U).withDensity (fun y => ENNReal.ofReal (w y))).map g ∧
      let D := fun i => fderiv ℝ r x (P x (e i))
      ∀ i j, (∑ k, D k i * D k j) = if i = j then 1 else 0) →
      ∀ T : (E → V) → (E → V), (∀ f, S f → S (T f)) →
      (∀ f g, S f → S g → ∀ c : ℝ, T (f+c • g) = T f+c • T g) →
      (∀ f, S f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
        T f x = M (L f) x) →
    (∀ f, W f → W (T f)) →
    ∀ l : (E → V) →ₗ[ℝ] ℝ, (∃ C : ℝ, ∀ f, W f → (l f)^2 ≤ C * ∫ x, b f f x ∂μ) →
    ∀ a, W a → (∀ f, W f → l (T f) = ∫ x, b a f x ∂μ) →
    ∃ g, W g ∧ ∀ f, W f → l f = ∫ x, b g f x ∂μ

lemma swap2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : B ![v,u] = -B ![u,v] := by
  have a : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [a]
  exact B.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)


lemma frame_test (n : ℕ) :
    let I := Fin (n+1) × Fin (n+1)
    let e : I ⊕ I → HSpace n := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)
    ∀ B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ, (∀ i j, B ![e i,e j] = 0) → B = 0 := by
  intro I e B h
  have lin (L : HSpace n →L[ℝ] ℂ) (z : ∀ i, L (e i) = 0) (v : HSpace n) : L v = 0 := by
    have sum : ∑ i : I, ((v i).re • e (.inl i) + (v i).im • e (.inr i)) = v := by
      funext j
      simp [e,Finset.sum_apply,Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib,Complex.re_add_im]
    rw [←sum,map_sum]
    simp only [map_add,map_smul,z,smul_zero,add_zero,Finset.sum_const_zero]
  have first (w) (z : ∀ i, B ![e i,w] = 0) (v) : B ![v,w] = 0 :=
    lin ((ContinuousAlternatingMap.apply ℝ _ ℂ ![w]).comp B.curryLeft) z v
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext j; fin_cases j <;> rfl]
  apply first
  intro i
  rw [swap2,first _ (fun j => h j i),neg_zero]

end SmoothInverse

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace SmoothInverse


lemma slot_real (x y : ℂ) : ⟪x,y⟫_ℝ = (x * star y).re := by
  rw [real_inner_comm]
  rfl

set_option maxHeartbeats 900000 in
lemma l2_embed {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [Fintype I]
    (e : I → E) (total : ∀ B : E [⋀^Fin 2]→L[ℝ] ℂ, (∀ i j, B ![e i,e j] = 0) → B = 0)
    {X : Set E} (cp : IsCompact X) {μ : Measure E} [IsFiniteMeasure μ] (car : ∀ᵐ x ∂μ, x ∈ X)
    (pos : ∀ U, IsOpen U → (X ∩ U).Nonempty → 0 < μ.real U)
    (W : Submodule ℝ (AmbientForm E 2)) (sm : ∀ a ∈ W, Continuous a) :
    ∃ A : W →ₗ[ℝ] PiLp 2 (fun _ : I × I => Lp ℂ 2 μ), (∀ a b : W,
      ⟪A a,A b⟫_ℝ = ∫ x, ∑ i, ∑ j, (a.val x ![e i,e j] * star (b.val x ![e i,e j])).re ∂μ) ∧
      ∀ a : W, A a = 0 → ∀ x ∈ X, a.val x = 0 := by
  let slot (a : W) (k : I × I) (x : E) := a.val x ![e k.1,e k.2]
  have cont (a : W) (k) : Continuous (slot a k) :=
    (ContinuousAlternatingMap.apply ℝ _ ℂ ![e k.1,e k.2]).continuous.comp (sm _ a.property)
  have mem (a : W) (k) : MemLp (slot a k) 2 μ := by
    obtain ⟨C,m⟩ := cp.exists_bound_of_continuousOn (cont a k).continuousOn
    exact MemLp.of_bound (cont a k).aestronglyMeasurable C (car.mono m)
  let A : W →ₗ[ℝ] PiLp 2 (fun _ : I × I => Lp ℂ 2 μ) :=
    { toFun := fun a => WithLp.toLp 2 (fun k => (mem a k).toLp _)
      map_add' := fun a b => PiLp.ext fun k => MemLp.toLp_add (mem a k) (mem b k)
      map_smul' := fun c a => PiLp.ext fun k => MemLp.toLp_const_smul c (mem a k) }
  refine ⟨A,?_,?_⟩
  · intro a b
    have ci (k) : Integrable (fun x => ⟪slot a k x,slot b k x⟫_ℝ) μ := by
      have t : Continuous (fun x => ⟪slot a k x,slot b k x⟫_ℝ) := (cont a k).inner (cont b k)
      obtain ⟨C,m⟩ := cp.exists_bound_of_continuousOn t.continuousOn
      exact (MemLp.of_bound (p:=2) t.aestronglyMeasurable C (car.mono m)).integrable (by norm_num)
    have eq (x) : (∑ i, ∑ j, (a.val x ![e i,e j] * star (b.val x ![e i,e j])).re) =
        ∑ k, ⟪slot a k x,slot b k x⟫_ℝ := by
      simp only [Fintype.sum_prod_type,slot_real]
      rfl
    simp_rw [eq]
    rw [PiLp.inner_apply,integral_finsetSum _ (fun k _ => ci k)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(mem a k).coeFn_toLp,(mem b k).coeFn_toLp] with x ha hb
    exact congrArg₂ (fun u v : ℂ => ⟪u,v⟫_ℝ) ha hb
  · intro a eq x mx
    apply total
    intro i j
    let k := (i,j)
    have s : (mem a k).toLp _ = 0 :=
      congrArg (fun v : PiLp 2 (fun _ : I × I => Lp ℂ 2 μ) => v k) eq
    have z := (mem a k).coeFn_toLp
    rw [s] at z
    have ne : μ {y | slot a k y ≠ 0} = 0 := ae_iff.mp (z.symm.trans (Lp.coeFn_zero ℂ 2 μ))
    by_contra m
    exact (pos _ (isOpen_ne_fun (cont a k) (continuous_const (y:=(0:ℂ)))) ⟨x,mx,m⟩).ne'
      ((measureReal_eq_zero_iff).mpr ne)

end SmoothInverse

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace SmoothInverse


section
variable {M H F : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup F] [Module ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma split_closure (B : M →ₗ[ℝ] H) (p : M →ₗ[ℝ] F) {r : H}
    (hr : r ∈ B.range.topologicalClosure) :
    ∃ w ∈ (p.ker.map B).topologicalClosure, ∃ y : M, w + B y = r := by
  obtain ⟨j,hj⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.surjective_rangeRestrict)
  have eq (x : p.range) : p (j x) = x := congrArg Subtype.val (DFunLike.congr_fun hj x)
  let V := (p.ker.map B).topologicalClosure
  let Z := (B.comp j).range
  have cov : B.range ≤ V ⊔ Z := by
    rintro _ ⟨v,rfl⟩
    let y := j (p.rangeRestrict v)
    have hy : p (v - y) = 0 := by
      dsimp [y]
      rw [map_sub,eq]
      exact sub_self _
    exact Submodule.mem_sup.mpr ⟨B (v-y),Submodule.le_topologicalClosure _
      (Submodule.mem_map.mpr ⟨v-y,hy,rfl⟩),B y,⟨p.rangeRestrict v,rfl⟩,by rw [map_sub,sub_add_cancel]⟩
  have c : IsClosed (V : Set H) := Submodule.isClosed_topologicalClosure _
  have z := B.range.topologicalClosure_minimal cov (Submodule.isClosed_sup_finiteDimensional _ _ c) hr
  obtain ⟨v,hv,_,⟨x,rfl⟩,e⟩ := Submodule.mem_sup.mp z
  exact ⟨v,hv,j x,e⟩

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

lemma solve_weak (A B : M →ₗ[ℝ] H) (p : M →ₗ[ℝ] F)
    (symm : ∀ v w, ⟪B v,A w⟫_ℝ = ⟪B w,A v⟫_ℝ)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ v, p v = 0 → ‖A v‖ ≤ C * ‖B v‖)
    {r : H} (hr : r ∈ B.range.topologicalClosure) :
    ∃ u : H, ∀ x : M, ⟪u,B x⟫_ℝ = ⟪r,A x⟫_ℝ := by
  obtain ⟨w,hw,y,rfl⟩ := split_closure B p hr
  have est (x : M) : |⟪w,A x⟫_ℝ| ≤ (C * ‖w‖) * ‖B x‖ := by
    let D := {z : H | |⟪z,A x⟫_ℝ| ≤ (C * ‖z‖) * ‖B x‖}
    have cd : IsClosed D := isClosed_le (continuous_id.inner continuous_const).abs
      ((continuous_const.mul continuous_id.norm).mul continuous_const)
    have inc : ↑(p.ker.map B) ⊆ D := by
      rintro _ ⟨v,hv,rfl⟩
      change |⟪B v,A x⟫_ℝ| ≤ _
      rw [symm]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (bound v hv) (norm_nonneg _)).trans_eq (mul_comm _ _))
    exact closure_minimal inc cd hw
  obtain ⟨u,hu⟩ := dual_graph B ((innerₗ H w).comp A) (mul_nonneg hc (norm_nonneg w)) est
  refine ⟨u + A y,fun x => ?_⟩
  rw [inner_add_left,inner_add_left,hu,real_inner_comm (B x),symm x y]
  rfl


lemma fredholm (A : M →ₗ[ℝ] H) (T : M →ₗ[ℝ] M) (p : M →ₗ[ℝ] F)
    (symm : ∀ v w, ⟪A (T v),A w⟫_ℝ = ⟪A (T w),A v⟫_ℝ)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ v, p v = 0 → ‖A v‖ ≤ C * ‖A (T v)‖)
    (regular : ∀ (u : H) (f : M), (∀ x, ⟪u,A (T x)⟫_ℝ = ⟪A f,A x⟫_ℝ) →
      ∃ g : M, ∀ x, ⟪u,A x⟫_ℝ = ⟪A g,A x⟫_ℝ)
    (f : M) : ∃ g h : M, A f = A h + A (T g) ∧ A (T h) = 0 := by
  let B := A.comp T
  let Z := B.range.topologicalClosure
  let : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let r := Z.starProjection (A f)
  let s := A f - r
  have pr : r ∈ Z := Z.starProjection_apply_mem _
  have ps : s ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have zero (x : M) : ⟪s,A (T x)⟫_ℝ = 0 :=
    (Z.mem_orthogonal' s).mp ps (B x) (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _))
  obtain ⟨h,hh⟩ := regular s 0 (fun x => by rw [zero,map_zero,inner_zero_left])
  have zh : A (T h) = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [symm,real_inner_comm (A h),← hh,zero]
  obtain ⟨u,hu⟩ := solve_weak A B p symm hc bound pr
  have eq (x : M) : ⟪u,A (T x)⟫_ℝ = ⟪A (f-h),A x⟫_ℝ := by
    rw [show A (T x) = B x from rfl,hu,map_sub,inner_sub_left,← hh,show s = A f - r from rfl,
      inner_sub_left,sub_sub_cancel]
  obtain ⟨g,hg⟩ := regular u (f-h) eq
  refine ⟨g,h,?_,zh⟩
  have e (x : M) : ⟪A (f-h-T g),A x⟫_ℝ = 0 := by
    rw [map_sub,inner_sub_left,symm,real_inner_comm (A g),←hg,eq,sub_self]
  have eq' := (inner_self_eq_zero (𝕜 := ℝ)).mp (e (f-h-T g))
  rw [map_sub,map_sub,sub_eq_zero] at eq'
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp eq'


end

end SmoothInverse

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace SmoothInverse


lemma from_moments {D H F : Type} [AddCommGroup D] [Module ℝ D] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W : Submodule ℝ D) (A : W →ₗ[ℝ] H) (b : D → D → ℝ)
    (pair : ∀ v w : W, ⟪A v,A w⟫_ℝ = b v.val w.val)
    (T : D → D) (lin : ∀ f ∈ W, ∀ g ∈ W, ∀ c : ℝ, T (f+c • g) = T f+c • T g)
    (pres : ∀ f ∈ W, T f ∈ W)
    (sym : ∀ f g, f ∈ W → g ∈ W → b (T f) g = b (T g) f)
    (p : D →ₗ[ℝ] F) {C : ℝ} (hc : 0 ≤ C)
    (est : ∀ f ∈ W, p f = 0 → b f f ≤ C^2 * b (T f) (T f))
    (reg : ∀ l : D →ₗ[ℝ] ℝ, (∃ K : ℝ, ∀ f ∈ W, (l f)^2 ≤ K * b f f) →
      ∀ a ∈ W, (∀ f ∈ W, l (T f) = b a f) → ∃ g ∈ W, ∀ f ∈ W, l f = b g f)
    (f : W) : ∃ g h : W, A (f - (h + ⟨T g.val,pres _ g.property⟩)) = 0 ∧
      A ⟨T h.val,pres _ h.property⟩ = 0 := by
  have z : T 0 = 0 := by
    have r := lin 0 W.zero_mem 0 W.zero_mem 1
    simpa using r.symm
  let B : W →ₗ[ℝ] W :=
    { toFun := fun a => ⟨T a.val,pres _ a.property⟩
      map_add' := fun a b => Subtype.ext (by
        change T (a.val + b.val) = T a.val + T b.val
        simpa using lin _ a.property _ b.property 1)
      map_smul' := fun c a => Subtype.ext (by
        change T (c • a.val) = c • T a.val
        simpa [z] using lin 0 W.zero_mem _ a.property c) }
  have self (v w : W) : ⟪A (B v),A w⟫_ℝ = ⟪A (B w),A v⟫_ℝ := by
    rw [pair,pair]
    exact sym v.val w.val v.property w.property
  have bd (v : W) (m : (p.comp W.subtype) v = 0) : ‖A v‖ ≤ C * ‖A (B v)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),mul_pow,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,pair,pair]
    exact est v.val v.property m
  have smooth (u : H) (v : W) (e : ∀ x, ⟪u,A (B x)⟫_ℝ = ⟪A v,A x⟫_ℝ) :
      ∃ g : W, ∀ x, ⟪u,A x⟫_ℝ = ⟪A g,A x⟫_ℝ := by
    obtain ⟨l,h⟩ := ((innerₗ H u).comp A).exists_extend
    have eq (x : W) : l x.val = ⟪u,A x⟫_ℝ := DFunLike.congr_fun h x
    have norm (a) (ha : a ∈ W) : (l a)^2 ≤ ‖u‖^2 * b a a := by
      let w : W := ⟨a,ha⟩
      change (l w.val)^2 ≤ ‖u‖^2 * b w.val w.val
      rw [eq,←pair,real_inner_self_eq_norm_sq,←mul_pow,←sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm _ _)
    obtain ⟨g,mg,q⟩ := reg l ⟨_,norm⟩ v.val v.property (fun a ha =>
      (eq (B ⟨a,ha⟩)).trans ((e ⟨a,ha⟩).trans (pair _ _)))
    exact ⟨⟨g,mg⟩,fun x => (eq x).symm.trans ((q x.val x.property).trans (pair ⟨g,mg⟩ x).symm)⟩
  obtain ⟨g,h,dec,ker⟩ := fredholm A B (p.comp W.subtype) self hc bd smooth f
  exact ⟨g,h,by rw [map_sub,map_add]; exact sub_eq_zero.mpr dec,ker⟩

end SmoothInverse

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix InnerProductSpace
namespace SmoothInverse


open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → HodgeOperator.H1 := by
  intro charts scalar energy weak n d X hx hd E h P p I e V S W M b L
  obtain ⟨cp,μ,fin,car,pos,div,cover⟩ := charts n d X hx hd P p
  let : IsFiniteMeasure μ := fin
  have idem (x) (mx : x ∈ X) (v) : P x (P x v) = P x v := by
    obtain ⟨U,g,_,t,_,_,_,a,r⟩ := (p.2 _ mx).2
    obtain ⟨w,l⟩ := r v
    rw [l]
    exact a w
  refine ⟨μ,fin,car,pos,div,?_⟩
  intro T sm lin sym hor adj F s
  have control := scalar n X cp P p.1 μ fin car cover
  obtain ⟨m,q,C,hc,bound⟩ := energy n d X hx hd P p μ fin car pos div control T sm lin sym
  have reg := weak n X cp P p.1 μ fin car
    (fun x mx => ⟨idem x mx,(p.2 x mx).1⟩) cover T sm lin sym hor
  let D : Submodule ℝ (AmbientForm (HSpace n) 2) :=
    { carrier := {f | W f}
      zero_mem' := ⟨contDiff_const,fun x _ => by
        apply ContinuousAlternatingMap.ext
        intro t
        rfl⟩
      add_mem' := by
        intro a b ha hb
        refine ⟨ha.1.add hb.1,fun x mx => ?_⟩
        apply ContinuousAlternatingMap.ext
        intro t
        exact congrArg₂ (· + ·) (congrArg (fun v => v t) (ha.2 x mx))
          (congrArg (fun v => v t) (hb.2 x mx))
      smul_mem' := by
        intro c a ha
        refine ⟨ha.1.const_smul c,fun x mx => ?_⟩
        apply ContinuousAlternatingMap.ext
        intro t
        exact congrArg (fun v => c • v t) (ha.2 x mx) }
  obtain ⟨A,pair,test⟩ := l2_embed e (frame_test n) cp car pos D (fun _ hf => hf.1.continuous)
  have proj : W (M F) := ⟨restrict_sm p.1 s,fun x mx => repeat_projection (idem x mx) _⟩
  obtain ⟨g,k,dec,ker⟩ := from_moments D A (fun f g => ∫ x, b f g x ∂μ) pair T
    (fun f hf g hg => lin f g hf.1 hg.1) hor adj q hc bound reg ⟨M F,proj⟩
  refine ⟨g.val,k.val,g.property,k.property,?_,test _ ker⟩
  intro x mx
  exact sub_eq_zero.mp (test _ dec x mx)

end SmoothInverse

end

end

section

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}


lemma decoder_unit {m : ℕ} {A : Patch (R m) (HSpace n) X}
    (hx : SmoothProj n d X) (p : family X d P) (hz : 0 ∈ A.U)
    (b : VolumePatch.gram (metric n) A 0 = 1) (i : Fin m) (v : HSpace n) :
    decoder P A 0 v i = dot n v (coord A 0 i) := by
  rw [correct_gram hx hz] at b
  have e (j) : dot n (coord A 0 j) (coord A 0 i) = if j = i then 1 else 0 := by
    change realGram A 0 j i = _
    rw [b,Matrix.one_apply]
  have a := p.2 _ (A.inside _ hz).1
  have f : P (A.P 0) (coord A 0 i) = coord A 0 i :=
    a.holds hx (tangent_frame hx hz _)
  have t : dot n (P (A.P 0) v) (coord A 0 i) = dot n v (coord A 0 i) := by rw [a.1,f]
  rw [←t,decode_expand p hz]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,
    smul_eq_mul,e]
  simp

lemma decoder_covariance {m : ℕ} {A : Patch (R m) (HSpace n) X}
    (hx : SmoothProj n d X) (p : family X d P) (hz : 0 ∈ A.U)
    (b : VolumePatch.gram (metric n) A 0 = 1) (i j : Fin m) :
    (∑ k : Idx n, decoder P A 0 (axis k) i * decoder P A 0 (axis k) j) =
      if i = j then 1 else 0 := by
  simp_rw [decoder_unit hx p hz b]
  rw [resolve_dot]
  change realGram A 0 i j = _
  rw [←correct_gram hx hz,b,Matrix.one_apply]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory SliceAtlas LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}


theorem volume_charts : SmoothInverse.H1 := by
  intro n d X hx hd E h P p I e
  change family X d P at p
  have cp := FiberPiece.projective_compact hx.1
  obtain ⟨μ,fin,H⟩ := VolumePatch.construct cp (covered hx hd)
  refine ⟨cp,μ,fin,H.full.carried,fun _ => H.full.positive,?_,?_⟩
  · intro a s fix exp
    exact integrated hx p H (plain_ok X P) s exp fix
  intro x mx
  obtain ⟨U,g,b,t,ht,eq,inj,norm⟩ :=
    ProjectiveFrame.normalized n d X hx hd RealTrace.twoForm canonical x mx
  subst x
  obtain ⟨B,_,ag⟩ := make_box hx canonical b ht inj norm
  have center : B.c.P 0 = projPt (g t) := by
    rw [ag B.z]
    change plot g (recenter t 0) = _
    rw [recenter_zero]
    rfl
  refine ⟨d+d,by omega,B.c.U,B.c.V,B.c.P,B.c.Q,B.ρ,B.c.op,B.c.ov,B.z,center,
    B.c.dp,B.c.dq,B.dρ,?_,B.c.right,H.vol B,?_⟩
  · intro y hy
    exact ⟨B.pos hy,B.c.inside y hy,B.c.left y hy,fun u =>
      (p.2 _ (B.c.inside _ hy).1).holds hx (tangent_frame hx hy u)⟩
  · intro D i j
    have a := decoder_covariance hx p B.z (gram_unit canonical b ht B.z ag norm) i j
    unfold decoder at a
    simp only [ContinuousLinearMap.comp_apply,center] at a
    exact a

end
end OrthFrame

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

lemma Res.lin {f : HSpace n → ℝ} (h : Res f) :
    ∃ L : HSpace n →L[ℝ] ℝ, ∀ v, L v = f v := by
  refine ⟨∑ i : Idx n, f (axis i) • dot n (axis i),fun v => ?_⟩
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (h v)

lemma Res.comp {f : HSpace n → ℝ} (h : Res f) (L : HSpace n →L[ℝ] HSpace n) :
    Res (fun u => f (L u)) := by
  obtain ⟨M,hM⟩ := h.lin
  simp_rw [←hM]
  exact expands (M.comp L)

lemma Res.minus {f : HSpace n → ℝ} (h : Res f) : Res (fun u => - f u) := by
  intro u
  simp only [mul_neg,Finset.sum_neg_distrib,h u]

lemma Res.scale {f : HSpace n → ℝ} (h : Res f) (a : ℝ) : Res (fun u => f u * a) := by
  intro u
  simp only [←mul_assoc,←Finset.sum_mul,h u]

lemma swap2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : B ![v,u] = -B ![u,v] := by
  have a : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp <;> rfl
  rw [a]
  exact B.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)

lemma swap3 (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (u v w : HSpace n) :
    C ![v,u,w] = -C ![u,v,w] := by
  have a : ![v,u,w] = ![u,v,w] ∘ Equiv.swap (0:Fin 3) 1 := by
    funext i
    fin_cases i <;> simp <;> rfl
  rw [a]
  exact C.toAlternatingMap.map_swap _ (by decide : (0:Fin 3) ≠ 1)

lemma roll (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (u v w : HSpace n) :
    C ![v,w,u] = C ![u,v,w] := by
  have a : ![v,w,u] = ![v,u,w] ∘ Equiv.swap (1:Fin 3) 2 := by
    funext i
    fin_cases i <;> simp <;> rfl
  rw [a,show C _ = -C ![v,u,w] from
    C.toAlternatingMap.map_swap _ (by decide : (1:Fin 3) ≠ 2),swap3,neg_neg]

variable (r : ℂ →L[ℝ] ℝ)

lemma res2 (B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (v : HSpace n) :
    Res (fun u => r (B ![u,v])) := by
  let L := (r.comp (ContinuousAlternatingMap.apply ℝ _ ℂ ![v])).comp B.curryLeft
  have h : (fun u => r (B ![u,v])) = L := by
    funext u
    change _ = r (B (Fin.cons u ![v]))
    rfl
  rw [h]
  exact expands L

lemma res3 (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (v w : HSpace n) :
    Res (fun u => r (C ![u,v,w])) := by
  let L := (r.comp (ContinuousAlternatingMap.apply ℝ _ ℂ ![v,w])).comp C.curryLeft
  have h : (fun u => r (C ![u,v,w])) = L := by
    funext u
    change _ = r (C (Fin.cons u ![v,w]))
    rfl
  rw [h]
  exact expands L

lemma res2r (B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (v : HSpace n) :
    Res (fun u => r (B ![v,u])) := by
  simp_rw [fun u => swap2 B u v,map_neg]
  exact (res2 r B v).minus

lemma res3m (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (v w : HSpace n) :
    Res (fun u => r (C ![v,u,w])) := by
  simp_rw [fun u => swap3 C u v w,map_neg]
  exact (res3 r C v w).minus

lemma res3r (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (v w : HSpace n) :
    Res (fun u => r (C ![v,w,u])) := by
  simp_rw [fun u => roll C u v w]
  exact res3 r C v w

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

def LiftClosed (X : Set (HSpace n)) (d : ℕ) {q : ℕ} (A : AmbientForm (HSpace n) q) :=
  ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
    let x := plot g t
    let D := fderiv ℝ (plot g) t
    ∀ v : Fin (q+1) → HChartSpace d, extDeriv A x (fun i => D (v i)) = 0

def OnTangent (X : Set (HSpace n)) (d : ℕ) {q : ℕ} (A : AmbientForm (HSpace n) q) :=
  ∀ x ∈ X, ∀ v : Fin (q+1) → HSpace n,
    (∀ i, Tangent X d x (v i)) → extDeriv A x v = 0

lemma LiftClosed.on_tangent {q : ℕ} {A : AmbientForm (HSpace n) q}
    (c : LiftClosed X d A) (hx : SmoothProj n d X) (p : family X d P) :
    OnTangent X d A := by
  intro x mx v a
  have y := p.2 _ mx
  obtain ⟨U,g,h,t,ht,pt,_,_,r⟩ := y.2
  choose w e using fun i => r (v i)
  have b := c U g h t ht w
  have eq : (fun i => fderiv ℝ (plot g) t (w i)) = v :=
    funext fun i => (e i).symm.trans (y.holds hx (a i))
  rwa [pt,eq] at b

structure Harm (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (B : AmbientForm (HSpace n) 2) : Prop where
  sm : ContDiff ℝ ∞ B
  hor : ∀ x ∈ X, ∀ u v, B x ![P x u,P x v] = B x ![u,v]
  cod : ∀ x ∈ X, ∀ v,
    ∑ i : Idx n, fderiv ℝ B x (P x (axis i)) ![P x (axis i),P x v] = 0
  cl : OnTangent X d B

structure ClosedThree (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) : Prop where
  sm : ContDiff ℝ ∞ C
  hor : ∀ x ∈ X, ∀ u v w, C x ![P x u,P x v,P x w] = C x ![u,v,w]
  cl : OnTangent X d C

lemma idem (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X) (y) :
    P x (P x y) = P x y := (p.2 _ mx).holds hx ((p.2 _ mx).inside y)

lemma first_zero (B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (v) : B ![0,v] = 0 := by
  have e : ![(0:HSpace n),v] = update ![v,v] 0 0 := by funext i; fin_cases i <;> simp
  rw [e,map_update_zero]

lemma Harm.normal (a : Harm X d P B) (mx : x ∈ X) (v) (z : P x u = 0) :
    B x ![u,v] = 0 ∧ B x ![v,u] = 0 := by
  have h : B x ![u,v] = 0 := by rw [←a.hor x mx,z,first_zero]
  exact ⟨h,by rw [swap2,h,neg_zero]⟩

lemma Harm.cyclic (a : Harm X d P B) (mx : x ∈ X)
    (i : Tangent X d x u) (j : Tangent X d x v) (k : Tangent X d x w) :
    fderiv ℝ B x u ![v,w] + fderiv ℝ B x v ![w,u] + fderiv ℝ B x w ![u,v] = 0 := by
  rw [←TraceTool.three]
  apply a.cl x mx
  intro m
  fin_cases m
  · exact i
  · exact j
  · exact k

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

variable {q : ℕ} {A : AmbientForm (HSpace n) q}

def restrictForm (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) q) (x : HSpace n) :=
  (A x).compContinuousLinearMap (P x)

lemma restricted_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (restrictForm P A) := by
  apply from_evaluations
  intro v
  exact OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.eval_smooth
    (v:=fun x i => P x (v i)) s (fun i => p.clm_apply contDiff_const)

lemma deriv_sm (s : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (extDeriv A) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ (HSpace n) ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma same_ext (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ A)
    (h : HolLiftInto X U g) (ht : t ∈ U) (v : Fin (q+1) → HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    extDeriv (restrictForm P A) (plot g t) (fun i => D (v i)) =
      extDeriv A (plot g t) (fun i => D (v i)) := by
  intro D
  let back := fun B : AmbientForm (HSpace n) q => fun y =>
    (B (plot g y)).compContinuousLinearMap (fderiv ℝ (plot g) y)
  have ev : back (restrictForm P A) =ᶠ[𝓝 t] back A := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    apply ContinuousAlternatingMap.ext
    intro f
    change A (plot g y) (fun i => P (plot g y) (fderiv ℝ (plot g) y (f i))) =
      A (plot g y) (fun i => fderiv ℝ (plot g) y (f i))
    congr 1
    funext i
    exact (p.2 _ (h.2.2 y hy).2).holds hx ⟨U,g,h,y,hy,rfl,f i,rfl⟩
  have e : extDeriv (back (restrictForm P A)) t = extDeriv (back A) t := by
    unfold extDeriv
    rw [ev.fderiv_eq]
  have a {B : AmbientForm (HSpace n) q} (b : ContDiff ℝ ∞ B) :
      extDeriv (back B) t = (extDeriv B (plot g t)).compContinuousLinearMap D :=
    extDeriv_pullback (b.differentiable (by simp) _) (plot_smooth h t ht) (by simp;decide)
  rw [a (restricted_sm p.1 s),a s] at e
  exact congrArg (fun F => F v) e

lemma closed_project (hx : SmoothProj n d X) (p : family X d P)
    (s : ContDiff ℝ ∞ A) :
    OnTangent X d (restrictForm P (extDeriv A)) := by
  apply LiftClosed.on_tangent _ hx p
  intro U g h t ht x D v
  refine (same_ext hx p (deriv_sm s) h ht v).trans ?_
  rw [extDeriv_extDeriv (contDiff_infty.mp s 2) (by simp),Pi.zero_apply]
  rfl

lemma restrict3 (C : AmbientForm (HSpace n) 3) (x u v w : HSpace n) :
    restrictForm P C x ![u,v,w] = C x ![P x u,P x v,P x w] := by
  rw [restrictForm,compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

end
end OrthFrame




open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

variable {r : ℂ →L[ℝ] ℝ}

lemma d_post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x : E} (s : DifferentiableAt ℝ g x) (v : E) (r : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (fun y => r (g y)) x v = r (fderiv ℝ g x v) :=
  DFunLike.congr_fun (TraceTool.post_linear s.hasFDerivAt r).fderiv v

lemma d_calm {m : ℕ} {A : AmbientForm (HSpace n) m} (s : ContDiff ℝ ∞ A)
    (x v : HSpace n) (t : Fin m → HSpace n) (r : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (fun y => r (A y t)) x v = r (fderiv ℝ A x v t) := by
  let L := r.comp (ContinuousAlternatingMap.apply ℝ _ ℂ t)
  exact DFunLike.congr_fun (TraceTool.post_linear
    (s.differentiable (by simp) x).hasFDerivAt L).fderiv v

lemma sm_calm {m : ℕ} {A : AmbientForm (HSpace n) m} (s : ContDiff ℝ ∞ A)
    (t : Fin m → HSpace n) (r : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun y => r (A y t)) :=
  r.contDiff.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ t).contDiff.comp s)


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

variable {μ : Measure (HSpace n)} [IsFiniteMeasure μ] {m : ℕ}

def Vanish (μ : Measure (HSpace n)) (f : HSpace n → ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = 0

lemma Vanish.sum {ι : Type} [Fintype ι] (f : ι → HSpace n → ℝ)
    (a : ∀ i, Vanish μ (f i)) : Vanish μ (fun x => ∑ i, f i x) := by
  have h (i : ι) (_ : i ∈ Finset.univ) := (a i).1
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ h]
  exact Finset.sum_eq_zero fun i _ => (a i).2


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma project_pairs {Q : HSpace n →L[ℝ] HSpace n} (p : At X d x Q)
    (f g : HSpace n → HSpace n → ℝ) (fl : ∀ v, Res fun u => f u v)
    (fr : ∀ u, Res (f u)) (gl : ∀ v, Res fun u => g u v)
    (gr : ∀ u, Res (g u)) (hl : ∀ u v, g (Q u) v = g u v) (hr : ∀ u v, g u (Q v) = g u v) :
    ∑ j : Idx n, ∑ k : Idx n, f (axis j) (axis k) * g (axis j) (axis k) =
      ∑ j : Idx n, ∑ k : Idx n, f (Q (axis j)) (Q (axis k)) * g (axis j) (axis k) := by
  trans ∑ j : Idx n, ∑ k : Idx n, f (axis j) (Q (axis k)) * g (axis j) (axis k)
  · exact Finset.sum_congr rfl fun _ _ => transfer p (fr _) (gr _) (hr _)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => transfer p (fl _) (gl _) (fun u => hl u _)


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma rotate_three {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma zero_pointwise {μ : Measure (HSpace n)} [IsFiniteMeasure μ] (h : WeakGraph.Full μ X)
    {f : HSpace n → ℝ} (c : Continuous f) (p : 0 ≤ f) (e : Vanish μ f) (mx : x ∈ X) :
    f x = 0 := by
  have b : μ {y | f y ≠ 0} = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg p e.1).mp e.2)
  by_contra m
  exact (h.positive (isOpen_ne_fun c (continuous_const (y:=(0:ℝ)))) ⟨x,mx,m⟩).ne'
    ((measureReal_eq_zero_iff).mpr b)

lemma Res.kill {f : HSpace n → ℝ} (a : Res f) (b : ∀ i, f (axis i) = 0) (v : HSpace n) :
    f v = 0 := by
  rw [←a v]
  simp only [b,mul_zero,Finset.sum_const_zero]


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {A : AmbientForm (HSpace n) (q+1)} {F : AmbientForm (HSpace n) 1}

def contract (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) : AmbientForm (HSpace n) q :=
  fun y => ∑ i : Idx n, (fderiv ℝ A y (P y (axis i))).curryLeft (P y (axis i))

def co (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) : AmbientForm (HSpace n) q :=
  restrictForm P (contract P A)

lemma contract_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (contract P A) := by
  apply ContDiff.sum
  intro i _
  let l := (curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ) (n:=q)).toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fun y => P y (axis i)) := p.clm_apply contDiff_const
  exact (l.contDiff.comp ((s.fderiv_right (by simp)).clm_apply d)).clm_apply d

lemma co_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (co P A) := restricted_sm p (contract_sm p s)

lemma co_eq (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) (x : HSpace n) (t : Fin q → HSpace n) :
    co P A x t = ∑ i : Idx n, fderiv ℝ A x (P x (axis i))
      (Matrix.vecCons (P x (axis i)) (P x ∘ t)) := by
  rw [co,restrictForm,compContinuousLinearMap_apply,contract,ContinuousAlternatingMap.sum_apply]
  rfl

lemma co_two (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (B : AmbientForm (HSpace n) 2) (x v : HSpace n) :
    co P B x ![v] = ∑ i : Idx n,
      fderiv ℝ B x (P x (axis i)) ![P x (axis i),P x v] := by
  rw [co_eq,show P x ∘ ![v] = ![P x v] from by funext i; fin_cases i; rfl]

lemma co_three (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) (x v w : HSpace n) :
    co P C x ![v,w] = ∑ i : Idx n,
      fderiv ℝ C x (P x (axis i)) ![P x (axis i),P x v,P x w] := by
  rw [co_eq,show P x ∘ ![v,w] = ![P x v,P x w] from by funext i; fin_cases i <;> rfl]

lemma restrict2 (B : AmbientForm (HSpace n) 2) (x u v : HSpace n) :
    restrictForm P B x ![u,v] = B x ![P x u,P x v] := by
  rw [restrictForm,compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

lemma co_one_hor (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (B : AmbientForm (HSpace n) 2) (v) :
    co P B x ![P x v] = co P B x ![v] := by rw [co_two,co_two,idem hx p mx]

lemma co_two_hor (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (C : AmbientForm (HSpace n) 3) (u v) :
    co P C x ![P x u,P x v] = co P C x ![u,v] := by rw [co_three,co_three,idem hx p mx,idem hx p mx]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def Hor (X : Set (HSpace n)) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) q) : Prop :=
  ∀ x ∈ X, ∀ t, A x (P x ∘ t) = A x t

lemma restrict_hor (hx : SmoothProj n d X) (p : family X d P)
    (A : AmbientForm (HSpace n) q) : Hor X P (restrictForm P A) := by
  intro y my t
  simp only [restrictForm,compContinuousLinearMap_apply]
  congr 1
  exact funext fun i => idem hx p my (t i)

lemma co_hor (hx : SmoothProj n d X) (p : family X d P)
    (A : AmbientForm (HSpace n) (q+1)) : Hor X P (co P A) :=
  restrict_hor hx p _

lemma hor2 {B : AmbientForm (HSpace n) 2}
    (h : ∀ x ∈ X, ∀ v w, B x ![P x v,P x w] = B x ![v,w]) : Hor X P B := by
  intro y my t
  have b : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
  rw [b]
  exact (restrict2 (P:=P) B y _ _).trans (h y my _ _)

lemma hor3 {C : AmbientForm (HSpace n) 3}
    (h : ∀ x ∈ X, ∀ u v w, C x ![P x u,P x v,P x w] = C x ![u,v,w]) : Hor X P C := by
  intro y my t
  have b : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
  rw [b]
  exact (restrict3 (P:=P) C y _ _ _).trans (h y my _ _ _)

lemma Hor.one (h : Hor X P F) (mx : x ∈ X) (w) : F x ![P x w] = F x ![w] := by
  have a := h x mx ![w]
  rwa [show P x ∘ ![w] = ![P x w] from by funext i; fin_cases i; rfl] at a

lemma Hor.two (h : Hor X P B) (mx : x ∈ X) (v w) :
    B x ![P x v,P x w] = B x ![v,w] := (restrict2 B x _ _).symm.trans (h x mx _)

lemma Hor.three (h : Hor X P C) (mx : x ∈ X) (u v w) :
    C x ![P x u,P x v,P x w] = C x ![u,v,w] := (restrict3 C x _ _ _).symm.trans (h x mx _)

lemma Hor.left (h : Hor X P B) (hx : SmoothProj n d X) (p : family X d P)
    (mx : x ∈ X) (v w) : B x ![P x v,w] = B x ![v,w] := by
  rw [←h.two mx (P x v),idem hx p mx,h.two mx]

lemma Hor.right (h : Hor X P B) (hx : SmoothProj n d X) (p : family X d P)
    (mx : x ∈ X) (v w) : B x ![v,P x w] = B x ![v,w] := by
  rw [←h.two mx v (P x w),idem hx p mx,h.two mx]

lemma Hor.head {A : AmbientForm (HSpace n) (q+1)} (h : Hor X P A)
    (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X) (v) (t : Fin q → HSpace n) :
    A x (Matrix.vecCons (P x v) t) = A x (Matrix.vecCons v t) := by
  rw [←h _ mx,←h x mx (Matrix.vecCons v t)]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact idem hx p mx v
  | succ i => rfl

lemma res_head (r : ℂ →L[ℝ] ℝ) (A : HSpace n [⋀^Fin (q+1)]→L[ℝ] ℂ)
    (t : Fin q → HSpace n) : Res (fun u => r (A (Matrix.vecCons u t))) :=
  expands (r.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ t).comp A.curryLeft))

lemma res_d (r : ℂ →L[ℝ] ℝ) (A : AmbientForm (HSpace n) q)
    (x : HSpace n) (t : Fin q → HSpace n) :
    Res (fun u => r (fderiv ℝ A x u t)) :=
  expands (r.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ t).comp (fderiv ℝ A x)))

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

lemma Vanish.congr {f g : HSpace n → ℝ} (h : Vanish μ f) (e : f =ᵐ[μ] g) :
    Vanish μ g := ⟨h.1.congr e,(integral_congr_ae e).symm.trans h.2⟩

lemma Vanish.plus {f g : HSpace n → ℝ} (h : Vanish μ f) (k : Vanish μ g) :
    Vanish μ (fun x => f x + g x) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2,add_zero]⟩

lemma Vanish.scale {f : HSpace n → ℝ} (h : Vanish μ f) (c : ℝ) :
    Vanish μ (fun x => c * f x) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2,mul_zero]⟩

variable {A : AmbientForm (HSpace n) (q+1)} {G : AmbientForm (HSpace n) q}
  (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)

include hx p in
lemma contract_fixed (mx : x ∈ X) (A : AmbientForm (HSpace n) (q+1))
    (t : Fin q → HSpace n) :
    (∑ i : Idx n, r (fderiv ℝ A x (P x (axis i)) (Matrix.vecCons (axis i) t))) =
      r (contract P A x t) := by
  let U (a b : HSpace n) := r (fderiv ℝ A x (P x a) (Matrix.vecCons b t))
  have l (v) : Res (fun u => U u v) := (res_d r A x _).comp (P x)
  have h (u) : Res (U u) := res_head r _ _
  have e := (pass (p.2 _ mx) l h).symm
  simp only [U,idem hx p mx] at e
  rw [e,contract,ContinuousAlternatingMap.sum_apply,_root_.map_sum] <;> rfl


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def pair₁ (r : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 1) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, r (A x ![axis i]) * r (B x ![axis i])

def pair₂ (r : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 2) (x : HSpace n) : ℝ :=
  ∑ j : Idx n, ∑ k : Idx n, r (A x ![axis j,axis k]) * r (B x ![axis j,axis k])

def pair₃ (r : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 3) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, ∑ j : Idx n, ∑ k : Idx n,
    r (A x ![axis i,axis j,axis k]) * r (B x ![axis i,axis j,axis k])

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)

lemma res1 (A : HSpace n [⋀^Fin 1]→L[ℝ] ℂ) : Res (fun v => r (A ![v])) :=
  res_head r A ![]

include hx p mx in
lemma pair₁_project (A : AmbientForm (HSpace n) 1) (h : Hor X P F) :
    pair₁ r A F x = pair₁ r (restrictForm P A) F x := by
  unfold pair₁
  rw [transfer (p.2 _ mx) (res1 r (A x)) (res1 r (F x)) (fun v => congrArg r (h.one mx v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restrictForm,compContinuousLinearMap_apply,show P x ∘ ![axis i] = ![P x (axis i)]
    from by funext j; fin_cases j; rfl]

include hx p mx in
lemma pair₂_project (A : AmbientForm (HSpace n) 2) (h : Hor X P B) :
    pair₂ r A B x = pair₂ r (restrictForm P A) B x := by
  simp only [pair₂,restrict2]
  exact project_pairs (p.2 _ mx) (fun u v => r (A x ![u,v])) (fun u v => r (B x ![u,v]))
    (res2 r (A x)) (res2r r (A x)) (res2 r (B x)) (res2r r (B x))
    (fun u v => congrArg r (h.left hx p mx u v)) (fun u v => congrArg r (h.right hx p mx u v))

include hx p mx in
lemma pair₃_project (A : AmbientForm (HSpace n) 3) (h : Hor X P C) :
    pair₃ r A C x = pair₃ r (restrictForm P A) C x := by
  simp only [pair₃,restrict3]
  have e (u v w) : C x ![u,P x v,w] = C x ![u,v,w] := by
    rw [←h.three mx u (P x v),idem hx p mx,h.three mx]
  have f (u v w) : C x ![u,v,P x w] = C x ![u,v,w] := by
    rw [←h.three mx u v (P x w),idem hx p mx,h.three mx]
  trans ∑ i : Idx n, ∑ j : Idx n, ∑ k : Idx n,
    r (A x ![axis i,P x (axis j),P x (axis k)]) * r (C x ![axis i,axis j,axis k])
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact project_pairs (p.2 _ mx) (fun v w => r (A x ![axis i,v,w]))
      (fun v w => r (C x ![axis i,v,w]))
      (res3m r (A x) _) (res3r r (A x) _) (res3m r (C x) _) (res3r r (C x) _)
      (fun u v => congrArg r (e _ u v)) (fun u v => congrArg r (f _ u v))
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    transfer (p.2 _ mx) (res3 r (A x) _ _) (res3 r (C x) _ _)
      (fun v => congrArg r (h.head hx p mx v ![axis j,axis k]))

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def high (P : HSpace n → HSpace n →L[ℝ] HSpace n) (A : AmbientForm (HSpace n) 2) :=
  restrictForm P (extDeriv A)

def hodge (P : HSpace n → HSpace n →L[ℝ] HSpace n) (A : AmbientForm (HSpace n) 2) :=
  restrictForm P (extDeriv (co P A)) + co P (high P A)

lemma high_sm {A : AmbientForm (HSpace n) 2} (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (high P A) := restricted_sm p (deriv_sm s)

lemma hodge_sm {A : AmbientForm (HSpace n) 2} (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (hodge P A) :=
  (restricted_sm p (deriv_sm (co_sm p s))).add (co_sm p (high_sm p s))

lemma hodge_hor (hx : SmoothProj n d X) (p : family X d P)
    (A : AmbientForm (HSpace n) 2) : Hor X P (hodge P A) := by
  intro y my t
  unfold hodge
  simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,restrict_hor hx p _ y my,co_hor hx p _ y my]

lemma hor_from_eq {A : AmbientForm (HSpace n) q}
    (a : ∀ x ∈ X, (A x).compContinuousLinearMap (P x) = A x) : Hor X P A :=
  fun x mx t => congrArg (fun M => M t) (a x mx)

lemma hor_to_eq {A : AmbientForm (HSpace n) q} (a : Hor X P A) (x) (mx : x ∈ X) :
    (A x).compContinuousLinearMap (P x) = A x := ContinuousAlternatingMap.ext (a x mx)

def bil (A B : AmbientForm (HSpace n) 2) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, ∑ j : Idx n, (A x ![axis i,axis j] * star (B x ![axis i,axis j])).re

variable (r : ℂ →L[ℝ] ℝ) (A D : AmbientForm (HSpace n) 2) (x : HSpace n)

lemma bil_pair : bil A D x = pair₂ Complex.reCLM A D x + pair₂ Complex.imCLM A D x := by
  simp only [bil,pair₂,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp [Complex.star_def,Complex.mul_re,sub_eq_add_neg]


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

open scoped InnerProductSpace

lemma all_slots {v : HSpace n [⋀^Fin 2]→L[ℝ] ℂ}
    (e : ∀ i j, v ![axis i,axis j] = 0) : v = 0 := by
  have z (r : ℂ →L[ℝ] ℝ) (u w) : r (v ![u,w]) = 0 := by
    apply (res2 r v w).kill
    intro i
    apply (res2r r v (axis i)).kill
    intro j
    rw [e,_root_.map_zero]
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext j; fin_cases j <;> rfl]
  exact Complex.ext (z Complex.reCLM _ _) (z Complex.imCLM _ _)

lemma restrict_affine (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A D : AmbientForm (HSpace n) q) (c : ℝ) :
    restrictForm P (A + c • D) = restrictForm P A + c • restrictForm P D := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

lemma exterior_two (F : AmbientForm (HSpace n) 1) (x u v : HSpace n) :
    extDeriv F x ![u,v] = fderiv ℝ F x u ![v] - fderiv ℝ F x v ![u] := by
  have e₀ : (0:Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have e₁ : (1:Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_two,e₀,e₁]
  simp [sub_eq_add_neg]


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

lemma tangent_same {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : HSpace n → F} (s : ContDiff ℝ ∞ f) (r : ContDiff ℝ ∞ h)
    (eq : EqOn f h X) (m : Tangent X d x v) :
    fderiv ℝ f x v = fderiv ℝ h x v := by
  obtain ⟨U,g,b,t,ht,rfl,w,rfl⟩ := m
  have a : f ∘ plot g =ᶠ[𝓝 t] h ∘ plot g := by
    filter_upwards [b.1.mem_nhds ht] with y hy using eq (b.2.2 _ hy).2
  have q := DFunLike.congr_fun (a.fderiv_eq (𝕜:=ℝ)) w
  have k := (plot_smooth b _ ht).differentiableAt (by simp)
  rw [fderiv_comp _ (s.differentiable (by simp) _) k,
    fderiv_comp _ (r.differentiable (by simp) _) k] at q
  exact q


end
end OrthFrame

end

section

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

lemma lift_deriv_proj (hx : SmoothProj n d X) (p : family X d P) (h : HolLiftInto X U g)
    (ht : t ∈ U) (a b : HChartSpace d) :
    let y := plot g t
    let L := fderiv ℝ (plot g)
    fderiv ℝ P y (L t a) (L t b) + P y (fderiv ℝ L t a b) =
      fderiv ℝ L t a b := by
  intro y L
  have e : (fun z => P (plot g z) (L z b)) =ᶠ[𝓝 t] (fun z => L z b) := by
    filter_upwards [h.1.mem_nhds ht] with z hz
    exact (p.2 _ (h.2.2 z hz).2).holds hx ⟨U,g,h,z,hz,rfl,b,rfl⟩
  have d := plot_smooth h _ ht
  have ds : DifferentiableAt ℝ L t := (d.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have z := DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) a
  have k : DifferentiableAt ℝ (P ∘ plot g) t :=
    (p.1.differentiable (by simp) _).comp _ (d.differentiableAt (by simp))
  change fderiv ℝ (fun z => (P ∘ plot g) z (L z b)) t a =
    fderiv ℝ (fun z => L z b) t a at z
  rw [fderiv_clm_apply k (ds.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply ds (differentiableAt_const _),
    fderiv_comp _ (p.1.differentiable (by simp) _) (d.differentiableAt (by simp))] at z
  simp only [fderiv_fun_const,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,comp_apply,Pi.zero_apply,_root_.zero_apply,_root_.map_zero,zero_add] at z
  rw [add_comm]
  exact z

lemma proj_symm (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (u v : HSpace n) :
    fderiv ℝ P x (P x u) (P x v) = fderiv ℝ P x (P x v) (P x u) := by
  obtain ⟨U,g,h,t,ht,rfl,_,_,e⟩ := (p.2 x mx).2
  obtain ⟨a,m⟩ := e u
  obtain ⟨b,k⟩ := e v
  rw [m,k]
  have l := lift_deriv_proj hx p h ht a b
  have r := lift_deriv_proj hx p h ht b a
  dsimp only at l r
  rw [(plot_smooth h t ht).isSymmSndFDerivAt (by simp;decide) b a] at r
  exact add_right_cancel (l.trans r.symm)

lemma proj_delta (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (u v : HSpace n) :
    P x (fderiv ℝ P x (P x u) v) + fderiv ℝ P x (P x u) (P x v) =
      fderiv ℝ P x (P x u) v := by
  let f := fun y => P y (P y v)
  let j := fun y => P y v
  have dj : ContDiff ℝ ∞ j := p.1.clm_apply contDiff_const
  have e : EqOn f j X := fun y hy => idem hx p hy v
  have a := tangent_same (p.1.clm_apply dj) dj e ((p.2 _ mx).inside u)
  rw [fderiv_clm_apply (p.1.differentiable (by simp) _) (dj.differentiable (by simp) _)] at a
  unfold j at a
  rw [fderiv_clm_apply (p.1.differentiable (by simp) _) (differentiableAt_const _)] at a
  simp only [fderiv_fun_const,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Pi.zero_apply,_root_.zero_apply,_root_.map_zero,zero_add] at a
  exact a

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def along (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2)
    (v y : HSpace n) := fderiv ℝ B y (P y v)

def jet (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2)
    (x u v : HSpace n) := fderiv ℝ (along P B v) x (P x u)

lemma along_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B) (v) :
    ContDiff ℝ ∞ (along P B v) :=
  (s.fderiv_right (by simp)).clm_apply (p.clm_apply contDiff_const)

variable (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ B)
  (mx : x ∈ X) (z : ∀ v, fderiv ℝ B x (P x v) = 0)

include hx p s mx z in
lemma jet_eq (u v) :
    jet P B x u v =
      fderiv ℝ B x (fderiv ℝ P x (P x u) (P x v)) +
      fderiv ℝ (fderiv ℝ B) x (P x u) (P x v) := by
  unfold jet along
  rw [fderiv_clm_apply ((s.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _)
    ((p.1.differentiable (by simp) _).clm_apply (differentiableAt_const _)),
    fderiv_clm_apply (p.1.differentiable (by simp) _) (differentiableAt_const _)]
  simp only [fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,_root_.map_zero,zero_add]
  have b := congrArg (fderiv ℝ B x) (proj_delta hx p mx u v)
  rw [map_add,z,zero_add] at b
  rw [b]

include hx p s mx z in
lemma jet_symm (u v) : jet P B x u v = jet P B x v u := by
  rw [jet_eq hx p s mx z,jet_eq hx p s mx z,proj_symm hx p mx u v,
    s.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp;decide) (P x u) (P x v)]

include hx p s mx z in
lemma jet_right (u v) : jet P B x u (P x v) = jet P B x u v := by
  rw [jet_eq hx p s mx z,jet_eq hx p s mx z,idem hx p mx]

include hx p mx in
lemma jet_left (B : AmbientForm (HSpace n) 2) (u v) :
    jet P B x (P x u) v = jet P B x u v := by rw [jet,jet,idem hx p mx]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

lemma freeze_pair (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B)
    (z : B x = 0) (u v w : HSpace n) :
    fderiv ℝ (fun y => B y ![P y v,P y w]) x u = fderiv ℝ B x u ![P x v,P x w] := by
  let E := HSpace n
  let F := E [⋀^Fin 1]→L[ℝ] ℂ
  let N := (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ)
    (0:Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K := (curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=1)).toContinuousLinearMap
  let L := ((ContinuousLinearMap.compL ℝ E F (E →L[ℝ] ℂ)) N).comp K
  have useL (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (p q : HSpace n) :
      L A p q = A ![p,q] := by
    change A (Fin.cons p (fun _ : Fin 1 => q)) = _
    congr 1
    funext i; fin_cases i <;> rfl
  have eq : (fun y => B y ![P y v,P y w]) = fun y => (L ∘ B) y (P y v) (P y w) :=
    funext fun y => (useL _ _ _).symm
  have lin : HasFDerivAt (⇑L ∘ B) (L.comp (fderiv ℝ B x)) x :=
    TraceTool.post_linear (G:= HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ)
      (s.differentiable (by simp) x).hasFDerivAt L
  have m := lin.differentiableAt
  have dp := p.differentiable (by simp) x
  have k := dp.clm_apply (differentiableAt_const v)
  rw [eq,fderiv_clm_apply (m.clm_apply k) (dp.clm_apply (differentiableAt_const w)),
    fderiv_clm_apply m k,lin.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    comp_apply,z,_root_.map_zero,_root_.zero_apply,zero_add,useL]

lemma fixed_calm {A : AmbientForm (HSpace n) q} (s : ContDiff ℝ ∞ A)
    (x v : HSpace n) (t : Fin q → HSpace n) :
    fderiv ℝ (fun y => A y t) x v = fderiv ℝ A x v t :=
  DFunLike.congr_fun (TraceTool.post_linear
    (s.differentiable (by simp) x).hasFDerivAt (ContinuousAlternatingMap.apply ℝ _ ℂ t)).fderiv v

lemma pair_smooth (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B) (v w) :
    ContDiff ℝ ∞ (fun y => B y ![P y v,P y w]) := by
  apply OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.eval_smooth
    (v:=fun y => ![P y v,P y w]) s
  intro j
  fin_cases j <;> exact p.clm_apply contDiff_const

variable (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ B)
  (mx : x ∈ X) (z : ∀ v, fderiv ℝ B x (P x v) = 0)

include p s z in
lemma co_d (u v : HSpace n) :
    fderiv ℝ (co P B) x (P x u) ![v] = ∑ i : Idx n, jet P B x u (axis i) ![P x (axis i),P x v] := by
  rw [← fixed_calm (co_sm p.1 s)]
  let f (i : Idx n) (y : HSpace n) := along P B (axis i) y ![P y (axis i),P y v]
  have e : (fun y => co P B y ![v]) = fun y => ∑ i, f i y :=
    funext fun y => co_two P B y v
  have d (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (f i) x :=
    (pair_smooth p.1 (along_sm p.1 s (axis i)) _ v).differentiable (by simp) _
  rw [e,fderiv_fun_sum d,_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    freeze_pair p.1 (along_sm p.1 s (axis i)) (z (axis i)) (P x u) (axis i) v

include p s z in
lemma high_d (a u v w : HSpace n) :
    fderiv ℝ (high P B) x (P x a) ![u,v,w] =
      jet P B x a u ![P x v,P x w] + jet P B x a v ![P x w,P x u] +
      jet P B x a w ![P x u,P x v] := by
  rw [← fixed_calm (high_sm p.1 s)]
  let f := fun u v w (y : HSpace n) => along P B u y ![P y v,P y w]
  have e : (fun y => high P B y ![u,v,w]) = (f u v w + f v w u) + f w u v := by
    funext y
    rw [high,restrict3,TraceTool.three]
    rfl
  have d (u v w) : DifferentiableAt ℝ (f u v w) x :=
    (pair_smooth p.1 (along_sm p.1 s u) _ _).differentiable (by simp) _
  have g (u v w) : fderiv ℝ (f u v w) x (P x a) = jet P B x a u ![P x v,P x w] :=
    freeze_pair p.1 (along_sm p.1 s u) (z u) _ v w
  rw [e,fderiv_add ((d _ _ _).add (d _ _ _)) (d _ _ _),fderiv_add (d _ _ _) (d _ _ _)]
  simp only [_root_.add_apply,g]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def lap (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2) :
    AmbientForm (HSpace n) 2 :=
  fun x => ∑ i : Idx n, jet P B x (axis i) (axis i)

variable (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ B)
  (mx : x ∈ X) (z : ∀ v, fderiv ℝ B x (P x v) = 0)

include hx p s mx z in
lemma symbol_pair (u v : HSpace n) :
    hodge P B x ![u,v] = lap P B x ![P x u,P x v] := by
  change restrictForm P (extDeriv (co P B)) x ![u,v] +
    co P (high P B) x ![u,v] = _
  rw [restrict2,exterior_two,co_d p s z,co_d p s z,co_three,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib,lap,ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [high_d p s z]
  simp only [idem hx p mx,jet_right hx p s mx z]
  rw [jet_symm hx p s mx z u (axis i),jet_symm hx p s mx z v (axis i),
    swap2 (jet P B x (axis i) u) (P x (axis i)) (P x v)]
  abel

include hx p s mx z in
theorem scalar_symbol : hodge P B x = restrictForm P (lap P B) x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [show v = ![v 0,v 1] from by funext i; fin_cases i <;> rfl,
    restrict2,symbol_pair hx p s mx z]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

lemma form_affine {A D : AmbientForm (HSpace n) q} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ D)
    (c : ℝ) : extDeriv (A + c • D) = extDeriv A + c • extDeriv D := by
  funext x
  rw [extDeriv_add (s.differentiable (by simp) x) ((t.differentiable (by simp) x).const_smul c),
    extDeriv_smul]
  rfl

lemma co_affine (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    {A D : AmbientForm (HSpace n) (q+1)} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ D)
    (c : ℝ) : co P (A + c • D) = co P A + c • co P D := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [co_eq,Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,co_eq,co_eq,
    fderiv_add (s.differentiable (by simp) x) ((t.differentiable (by simp) x).const_smul c),
    fderiv_const_smul (t.differentiable (by simp) x)]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,Finset.sum_add_distrib,Finset.smul_sum]

theorem hodge_affine (p : ContDiff ℝ ∞ P) {A : AmbientForm (HSpace n) 2}
    (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ B) (c : ℝ) :
    hodge P (A + c • B) = hodge P A + c • hodge P B := by
  unfold hodge high
  rw [co_affine P s t,form_affine (co_sm p s) (co_sm p t),restrict_affine,form_affine s t,
    restrict_affine,co_affine P (restricted_sm p (deriv_sm s)) (restricted_sm p (deriv_sm t)),
    smul_add,add_add_add_comm]

set_option maxHeartbeats 700000 in
theorem principal : HodgeOperator.H3 := by
  intro n d X hx hd E h P p I e V S W M L m c T
  change family X d P at p
  refine ⟨fun _ s => hodge_sm p.1 s,fun _ _ s r => hodge_affine p.1 s r,?_,?_,?_⟩
  · intro f s x mx _ z
    exact scalar_symbol hx p s mx z
  · intro f s
    exact ⟨hodge_sm p.1 s.1,hor_to_eq (hodge_hor hx p f)⟩
  · intro U g a t ht x D v
    exact (p.2 x (a.2.2 t ht).2).holds hx ⟨U,g,a,t,ht,rfl,v,rfl⟩

end
end OrthFrame

end

end

section

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}

abbrev Domain (m : ℕ) := Fin m → ℝ
abbrev Probe (E : Type) := (E → ℝ) →ₗ[ℝ] ℝ
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

def separates (q : Fin m × ℝ) (x y : Domain m) : Prop :=
  (x q.1 < q.2 ∧ q.2 < y q.1) ∨ (y q.1 < q.2 ∧ q.2 < x q.1)

lemma cuts (cp : IsCompact K) (hr : 0 < r) :
    ∃ s : Finset (Fin m × ℝ), ∀ x ∈ K, ∀ y ∈ K, r ≤ dist x y →
      ∃ q ∈ s, separates q x y := by
  let V (q : Fin m × ℝ) := {z : Domain m × Domain m | separates q z.1 z.2}
  have op (q) : IsOpen (V q) := by
    have a := (continuous_apply (A:=fun _ : Fin m => ℝ) q.1).comp
      (continuous_fst (Y:=Domain m))
    have b := (continuous_apply (A:=fun _ : Fin m => ℝ) q.1).comp
      (continuous_snd (X:=Domain m))
    exact ((isOpen_lt a continuous_const).inter (isOpen_lt continuous_const b)).union
      ((isOpen_lt b continuous_const).inter (isOpen_lt continuous_const a))
  let B := (K ×ˢ K) ∩ {z : Domain m × Domain m | r ≤ dist z.1 z.2}
  have c : IsCompact B := (cp.prod cp).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have sub : B ⊆ ⋃ i, V i := by
    rintro ⟨x,y⟩ ⟨_,d⟩
    have ne : x ≠ y := dist_pos.mp (hr.trans_le d)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply mem_iUnion.mpr
    rcases lt_or_gt_of_ne hi with h|h
    · obtain ⟨t,h₁,h₂⟩ := exists_between h
      exact ⟨(i,t),Or.inl ⟨h₁,h₂⟩⟩
    · obtain ⟨t,h₁,h₂⟩ := exists_between h
      exact ⟨(i,t),Or.inr ⟨h₁,h₂⟩⟩
  obtain ⟨s,h⟩ := c.elim_finite_subcover V op sub
  refine ⟨s,fun x hx y hy d => ?_⟩
  obtain ⟨i,hi,eq⟩ := mem_iUnion₂.mp (h (show (x,y) ∈ B from ⟨⟨hx,hy⟩,d⟩))
  exact ⟨i,hi,eq⟩

lemma integral_halves (cp : IsCompact K) (q : Fin m × ℝ) (df : Continuous f) :
    (∫ x in K, f x) = (∫ x in K ∩ {x | x q.1 ≤ q.2}, f x) +
      ∫ x in K ∩ {x | q.2 ≤ x q.1}, f x := by
  let A := K ∩ {x | x q.1 ≤ q.2}
  let B := K ∩ {x | q.2 ≤ x q.1}
  have c : IsCompact A := cp.inter_right (isClosed_le (continuous_apply _) continuous_const)
  have d : IsCompact B := cp.inter_right (isClosed_le continuous_const (continuous_apply _))
  have h : AEDisjoint volume A B :=
    measure_mono_null (fun x hx => le_antisymm hx.1.2 hx.2.2)
      (Measure.pi_hyperplane (fun _ : Fin m => (volume : Measure ℝ)) q.1 q.2)
  have e : A ∪ B = K := by
    ext x
    simp only [A,B,mem_union,mem_inter_iff,mem_ofPred_eq,←and_or_left,le_total,and_true]
  exact (congrArg (fun s => ∫ x in s, f x) e.symm).trans (setIntegral_union₀ h
    d.measurableSet.nullMeasurableSet (df.continuousOn.integrableOn_compact c)
    (df.continuousOn.integrableOn_compact d))

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

lemma continuous_probe (cp : IsCompact K) :
    ∃ p : Probe (Domain m), ∀ f, Continuous f → p f = ∫ x in K, f x := by
  let W : Submodule ℝ (Domain m → ℝ) :=
    { carrier := {g | Continuous g}
      zero_mem' := continuous_const
      add_mem' := fun {a b} ha hb => Continuous.add ha hb
      smul_mem' := fun c a ha => continuous_const.smul (show Continuous a from ha) }
  have i (a : W) : IntegrableOn a.val K :=
    (show Continuous a.val from a.property).continuousOn.integrableOn_compact cp
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∫ x in K, a.val x
      map_add' := fun a b => integral_add (i a) (i b)
      map_smul' := fun c a => integral_smul c a.val }
  obtain ⟨p,h⟩ := L.exists_extend
  exact ⟨p,fun f hf => DFunLike.congr_fun h ⟨f,hf⟩⟩

lemma variance (cp : IsCompact K) (df : Continuous f)
    (h : (∫ x in K, f x) = 0) (c : ℝ) :
    (∫ x in K, (f x)^2) ≤ ∫ x in K, (f x - c)^2 := by
  have a : IntegrableOn (fun x => (f x)^2) K := (df.pow 2).continuousOn.integrableOn_compact cp (μ:=volume)
  have b := (df.continuousOn.integrableOn_compact cp (μ:=volume)).const_mul (2*c)
  have d : IntegrableOn (fun _ => c^2) K := integrableOn_const cp.measure_lt_top.ne
  simp_rw [show ∀ x, (f x - c)^2 = (f x)^2 - 2*c*f x + c^2 by intro x;ring]
  have t : IntegrableOn (fun x => (f x)^2 - 2*c*f x) K := a.sub b
  rw [integral_add t d,integral_sub a b,integral_const_mul,h,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

def factor (m : ℕ) : ℝ := 4 * (2:ℝ)^Module.finrank ℝ (Domain m)

lemma local_zero (cp : IsCompact K) (cv : Convex ℝ K) (hr : 0 < r)
    (small : ∀ x ∈ K, ∀ y ∈ K, dist x y < r)
    (df : ContDiff ℝ ∞ f) (h : (∫ x in K, f x) = 0) :
    (∫ x in K, (f x)^2) ≤ (factor m * r^2) * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  by_cases p : volume K = 0
  · simp [Measure.restrict_eq_zero.mpr p]
  let g := fun z => r^2 * ‖fderiv ℝ f z‖^2
  have cg : Continuous g := continuous_const.mul
    ((df.continuous_fderiv (by simp)).norm.pow 2)
  have t (x) (hx : x ∈ K) (y) (hy : y ∈ K) (z) (_ : z ∈ K) :
      (fderiv ℝ f z (WeakGraph.speed x y))^2 ≤ g z := by
    have l : ‖WeakGraph.speed x y‖ ≤ r := by
      rw [show WeakGraph.speed x y = (1/2:ℝ) • (y-x) from by
        rw [WeakGraph.speed,neg_smul,smul_sub,sub_eq_add_neg,add_comm],norm_smul,
          Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← dist_eq_norm]
      linarith [small y hy x hx]
    have e := ((fderiv ℝ f z).le_opNorm (WeakGraph.speed x y)).trans
      (mul_le_mul_of_nonneg_left l (norm_nonneg _))
    rw [Real.norm_eq_abs,mul_comm] at e
    unfold g
    rw [← mul_pow,← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mpr e
  obtain ⟨c,e⟩ := WeakGraph.convex_gap cp cv p df cg
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) t
  unfold g at e
  rw [integral_const_mul,←mul_assoc] at e
  exact (variance cp df.continuous h c).trans e

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

lemma small_cells (s : Finset (Fin m × ℝ)) (hr : 0 < r) (cp : IsCompact K)
    (cv : Convex ℝ K) (sep : ∀ x ∈ K, ∀ y ∈ K, r ≤ dist x y → ∃ q ∈ s, separates q x y) :
    ∃ t : Finset (Probe (Domain m)), ∀ f, ContDiff ℝ ∞ f → (∀ l ∈ t, l f = 0) →
      (∫ x in K, (f x)^2) ≤ (factor m * r^2) * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨p,hp⟩ := continuous_probe cp
    refine ⟨{p},fun f df z => local_zero cp cv hr ?_ df ((hp _ df.continuous).symm.trans
      (z p (Finset.mem_singleton_self _)))⟩
    intro x hx y hy
    by_contra! h
    obtain ⟨a,ha,_⟩ := sep x hx y hy h
    exact Finset.notMem_empty a ha
  | @insert q s _ ih =>
    let A := K ∩ {x | x q.1 ≤ q.2}
    let B := K ∩ {x | q.2 ≤ x q.1}
    have a : IsCompact A := cp.inter_right (isClosed_le (continuous_apply _) continuous_const)
    have b : IsCompact B := cp.inter_right (isClosed_le continuous_const (continuous_apply _))
    have l : IsLinearMap ℝ (fun x : Domain m => x q.1) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    have t (x) (hx : x ∈ K) (y) (hy : y ∈ K) (d : r ≤ dist x y) (no : ¬ separates q x y) :
        ∃ i ∈ s, separates i x y := by
      obtain ⟨i,hi,h⟩ := sep x hx y hy d
      rcases Finset.mem_insert.mp hi with rfl|r
      · exact (no h).elim
      · exact ⟨i,r,h⟩
    obtain ⟨u,hu⟩ := ih a (cv.inter (convex_halfSpace_le l _)) (by
      intro x hx y hy d
      apply t x hx.1 y hy.1 d
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact (not_lt.mpr hy.2) h
      · exact (not_lt.mpr hx.2) h)
    obtain ⟨v,hv⟩ := ih b (cv.inter (convex_halfSpace_ge l _)) (by
      intro x hx y hy d
      apply t x hx.1 y hy.1 d
      rintro (⟨h,_⟩|⟨h,_⟩)
      · exact (not_lt.mpr hx.2) h
      · exact (not_lt.mpr hy.2) h)
    refine ⟨u ∪ v,fun f df z => ?_⟩
    rw [integral_halves (f:=fun x => (f x)^2) cp q (df.continuous.pow 2),
      integral_halves (f:=fun x => ‖fderiv ℝ f x‖^2) cp q ((df.continuous_fderiv (by simp)).norm.pow 2),mul_add]
    exact add_le_add (hu _ df (fun l hl => z l (Finset.mem_union_left _ hl)))
      (hv _ df (fun l hl => z l (Finset.mem_union_right _ hl)))

theorem scalar_cells (cp : IsCompact K) (cv : Convex ℝ K) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset (Probe (Domain m)), ∀ f, ContDiff ℝ ∞ f → (∀ l ∈ t, l f = 0) →
      (∫ x in K, (f x)^2) ≤ ε * ∫ x in K, ‖fderiv ℝ f x‖^2 := by
  have hp : 0 < factor m := by unfold factor; positivity
  let r := Real.sqrt (ε / factor m)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos he hp)
  obtain ⟨s,h⟩ := cuts cp hr
  have e : factor m * r^2 = ε := by
    rw [show r^2 = ε / factor m from Real.sq_sqrt (div_pos he hp).le,mul_div_cancel₀ _ hp.ne']
  simpa only [e] using small_cells s hr cp cv h

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

lemma quadratic_ratio {E Y : Type} [TopologicalSpace E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {X : Set E} (cp : IsCompact X)
    {F G : E → Y → ℝ} (df : Continuous (uncurry F)) (dg : Continuous (uncurry G))
    (pos : ∀ x ∈ X, ∀ y ≠ 0, 0 < G x y)
    (fm : ∀ x c y, F x (c • y) = (c:ℝ)^2 * F x y)
    (gm : ∀ x c y, G x (c • y) = (c:ℝ)^2 * G x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ X, ∀ y, F x y ≤ C * G x y := by
  let S := Metric.sphere (0:Y) 1
  have nz (y : Y) (hy : y ∈ S) : y ≠ 0 := by
    intro h
    simpa [S,h] using hy
  have d : ContinuousOn (fun z : E × Y => F z.1 z.2 / G z.1 z.2) (X ×ˢ S) :=
    df.continuousOn.div dg.continuousOn (fun z hz => (pos z.1 hz.1 _ (nz _ hz.2)).ne')
  obtain ⟨C,b⟩ := (cp.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn d
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx y => ?_⟩
  by_cases z : y = 0
  · have a := fm x 0 y
    have q := gm x 0 y
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at a q
    rw [z,a,q,mul_zero]
  let c := ‖y‖⁻¹
  have c₀ : 0 < c := inv_pos.mpr (norm_pos_iff.mpr z)
  have m : c • y ∈ S := by
    rw [show S = Metric.sphere (0:Y) 1 from rfl,Metric.mem_sphere,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos c₀]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)
  have e := b (x,c • y) ⟨hx,m⟩
  rw [Real.norm_eq_abs] at e
  have k := (div_le_iff₀ (pos x hx _ (nz _ m))).mp ((le_abs_self _).trans
    (e.trans (le_max_left C 1)))
  rw [fm,gm,mul_left_comm (max C 1)] at k
  exact le_of_mul_le_mul_left k (sq_pos_of_pos c₀)

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}

def grad (e : I → E) (P : E → E →L[ℝ] E) (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, (fderiv ℝ u x (P x (e i)))^2

lemma grad_nonneg (e : I → E) (P : E → E →L[ℝ] E) (u : E → ℝ) (x) : 0 ≤ grad e P u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma grad_cont (e : I → E) (p : ContDiff ℝ ∞ P) (d : ContDiff ℝ ∞ u) :
    Continuous (grad e P u) :=
  continuous_finsetSum _ fun _ _ => ((d.continuous_fderiv (by simp)).clm_apply
    (p.continuous.clm_apply continuous_const)).pow 2

lemma local_control (cp : IsCompact K) (dg : ContDiff ℝ ∞ g) (dw : Continuous w)
    (pw : ∀ y ∈ K, 0 < w y)
    (tot : ∀ L : E →L[ℝ] ℝ, (∀ i, L (e i) = 0) → L = 0)
    (fix : ∀ y ∈ K, ∀ v, P (g y) (fderiv ℝ g y v) = fderiv ℝ g y v) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ContDiff ℝ ∞ u → ∀ y ∈ K,
      ‖fderiv ℝ (u ∘ g) y‖^2 ≤ C * (w y * grad e P u (g y)) := by
  let F (x : Domain m) (L : E →L[ℝ] ℝ) := ‖L.comp (fderiv ℝ g x)‖^2
  let G (x : Domain m) (L : E →L[ℝ] ℝ) := w x * ∑ i, (L (e i))^2
  have df : Continuous (uncurry F) :=
    (continuous_snd.clm_comp ((dg.continuous_fderiv (by simp)).comp continuous_fst)).norm.pow 2
  have dG : Continuous (uncurry G) := (dw.comp continuous_fst).mul
    (continuous_finsetSum _ fun _ _ => (continuous_snd.clm_apply continuous_const).pow 2)
  have pos (x) (hx : x ∈ K) (L) (hL : L ≠ 0) : 0 < G x L := by
    apply mul_pos (pw x hx)
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    apply hL
    exact tot _ (fun i => sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp h.symm i (Finset.mem_univ i)))
  have fm (x) (c : ℝ) (L) : F x (c • L) = c^2 * F x L := by
    unfold F
    rw [show (c • L).comp (fderiv ℝ g x) = c • L.comp (fderiv ℝ g x) by rfl,
      norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have gm (x) (c : ℝ) (L) : G x (c • L) = c^2 * G x L := by
    simp only [G,_root_.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
    ring
  obtain ⟨C,hc,h⟩ := quadratic_ratio (F:=F) (G:=G) cp df dG pos fm gm
  refine ⟨C,hc,fun u du y hy => ?_⟩
  let L := (fderiv ℝ u (g y)).comp (P (g y))
  have eq : fderiv ℝ (u ∘ g) y = L.comp (fderiv ℝ g y) := by
    rw [fderiv_comp y (du.differentiable (by simp) _) (dg.differentiable (by simp) _)]
    ext v
    simp only [L,ContinuousLinearMap.comp_apply,fix y hy]
  rw [eq]
  exact h _ hy L

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

structure Chart (μ : Measure E) (X : Set E) (P : E → E →L[ℝ] E) (m : ℕ) where
  U : Set (Domain m)
  V : Set E
  g : Domain m → E
  r : E → Domain m
  w : Domain m → ℝ
  op : IsOpen U
  ov : IsOpen V
  z : 0 ∈ U
  dg : ContDiff ℝ ∞ g
  dr : ContDiff ℝ ∞ r
  dw : ContDiff ℝ ∞ w
  pos : ∀ y ∈ U, 0 < w y
  inside : ∀ y ∈ U, g y ∈ X ∩ V
  left : ∀ y ∈ U, r (g y) = y
  fix : ∀ y ∈ U, ∀ v, P (g y) (fderiv ℝ g y v) = fderiv ℝ g y v
  right : ∀ x ∈ X ∩ V, r x ∈ U ∧ g (r x) = x
  vol : μ.restrict V = ((volume.restrict U).withDensity
    (fun y => ENNReal.ofReal (w y))).map g

namespace Chart
variable (C : Chart μ X P m)

def window (C : Chart μ X P m) (K : Set (Domain m)) := C.V ∩ C.r ⁻¹' K

lemma window_meas (a : MeasurableSet K) : MeasurableSet (C.window K) :=
  C.ov.measurableSet.inter (C.dr.continuous.measurable a)

lemma change (a : MeasurableSet K) (s : K ⊆ C.U) (hu : Integrable u μ) :
    (∫ x in C.window K, u x ∂μ) = ∫ y in K, C.w y * u (C.g y) := by
  let T := C.window K
  have ht : MeasurableSet T := C.window_meas a
  have mp := C.dg.continuous.measurable
  have eq : C.g ⁻¹' T ∩ C.U = K := by
    ext y
    constructor
    · rintro ⟨⟨_,hy⟩,h⟩
      exact C.left y h ▸ (show C.r (C.g y) ∈ K from hy)
    · intro hy
      exact ⟨⟨(C.inside y (s hy)).2,show C.r (C.g y) ∈ K by rw [C.left y (s hy)]; exact hy⟩,s hy⟩
  have map := congrArg (fun ν : Measure E => ν.restrict T) C.vol
  rw [Measure.restrict_restrict ht,inter_eq_self_of_subset_left (show T ⊆ C.V from inter_subset_left),
    Measure.restrict_map mp ht,restrict_withDensity (mp ht),Measure.restrict_restrict (mp ht),eq] at map
  have mf : Integrable u (μ.restrict T) := hu.integrableOn
  change (∫ x in T, u x ∂μ) = _
  rw [map] at mf ⊢
  rw [integral_map C.dg.continuous.aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (C.dw.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun a (fun y hy => ?_)
  rw [ENNReal.toReal_ofReal (C.pos y (s hy)).le,smul_eq_mul]

end Chart

lemma int_of_compact [IsFiniteMeasure μ] (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (d : Continuous u) : Integrable u μ := by
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn d.continuousOn
  exact (MemLp.of_bound (p:=2) d.aestronglyMeasurable C (car.mono b)).integrable (by norm_num)

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

variable [IsFiniteMeasure μ]

def TestCover (μ : Measure E) (e : I → E) (P : E → E →L[ℝ] E) (B : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : Finset (Probe E), ∀ u : E → ℝ, ContDiff ℝ ∞ u →
    (∀ l ∈ t, l u = 0) → (∫ x in B, (u x)^2 ∂μ) ≤ ε * ∫ x, grad e P u x ∂μ

lemma Chart.control (C : Chart μ X P m) (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (dp : ContDiff ℝ ∞ P) (tot : ∀ L : E →L[ℝ] ℝ, (∀ i, L (e i) = 0) → L = 0)
    (ck : IsCompact K) (cv : Convex ℝ K) (s : K ⊆ C.U) :
    TestCover μ e P (C.window K) := by
  classical
  obtain ⟨a,ha,b⟩ := local_control ck C.dg C.dw.continuous (fun y h => C.pos y (s h)) tot
    (P:=P) (fun y h => C.fix y (s h))
  obtain ⟨w,d⟩ := ck.exists_bound_of_continuousOn C.dw.continuous.continuousOn
  let R := max w 1
  have pR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε he
  let δ := ε / (R * a)
  have pd : 0 < δ := div_pos he (mul_pos pR ha)
  obtain ⟨t,h⟩ := scalar_cells ck cv pd
  let pull : (E → ℝ) →ₗ[ℝ] (Domain m → ℝ) :=
    { toFun := fun f => f ∘ C.g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨t.image (fun l => l.comp pull),fun u du z => ?_⟩
  have small := h (u ∘ C.g) (du.comp C.dg) (fun l hl => z _
    (Finset.mem_image_of_mem (fun l => l.comp pull) hl))
  have b₁ : (∫ x in C.window K, (u x)^2 ∂μ) ≤ R * ∫ y in K, ((u ∘ C.g) y)^2 := by
    have c : Continuous (fun y => ((u ∘ C.g) y)^2) := (du.continuous.comp C.dg.continuous).pow 2
    rw [C.change ck.measurableSet s (int_of_compact cp car (u:=fun x => (u x)^2)
      (du.continuous.pow 2)),←integral_const_mul]
    refine setIntegral_mono_on ((C.dw.continuous.mul c).continuousOn.integrableOn_compact ck)
      ((continuous_const.mul c).continuousOn.integrableOn_compact ck) ck.measurableSet ?_
    intro y hy
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans ((d _ hy).trans (le_max_left w 1))))
      (sq_nonneg _)
  have b₂ : (∫ y in K, ‖fderiv ℝ (u ∘ C.g) y‖^2) ≤ a * ∫ x, grad e P u x ∂μ := by
    have ds := grad_cont e dp du
    have int := int_of_compact cp car ds
    have k := setIntegral_le_integral (s:=C.window K) int (Eventually.of_forall (grad_nonneg e P u))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k ha.le)
    rw [C.change ck.measurableSet s int,←integral_const_mul]
    exact setIntegral_mono_on ((((du.comp C.dg).continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact ck)
      ((continuous_const.mul (C.dw.continuous.mul (ds.comp C.dg.continuous))).continuousOn.integrableOn_compact ck)
      ck.measurableSet (b _ du)
  refine b₁.trans (le_trans (mul_le_mul_of_nonneg_left (small.trans
    (mul_le_mul_of_nonneg_left b₂ pd.le)) pR.le) ?_)
  have eq : R * (δ * a) = ε := by
    rw [←mul_assoc,mul_comm R, mul_assoc,show δ = ε / (R*a) from rfl,
      div_mul_cancel₀ _ (mul_pos pR ha).ne']
  rw [←mul_assoc δ,←mul_assoc R,eq]

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

lemma pack {D : Type} [AddCommGroup D] [Module ℝ D] (s : Finset (D →ₗ[ℝ] ℝ)) :
    ∃ q : D →ₗ[ℝ] (Fin s.card → ℝ), ∀ u, q u = 0 → ∀ l ∈ s, l u = 0 := by
  let j : ↥s ≃ Fin s.card := s.equivFin
  refine ⟨LinearMap.pi (fun i => (j.symm i).val),fun u eq l hl => ?_⟩
  have k : (j.symm (j ⟨l,hl⟩)).val u = 0 := congrFun eq (j ⟨l,hl⟩)
  simpa only [Equiv.symm_apply_apply] using k

variable [IsFiniteMeasure μ]

theorem global_control (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (loc : ∀ x ∈ X, ∃ T : Set E, MeasurableSet T ∧ x ∈ interior T ∧ TestCover μ e P T)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ), ∀ u : E → ℝ, ContDiff ℝ ∞ u → p u = 0 →
      (∫ x, (u x)^2 ∂μ) ≤ ε * ∫ x, grad e P u x ∂μ := by
  classical
  choose T mt mi good using fun x : ↥X => loc x.val x.property
  have cov : X ⊆ ⋃ i, interior (T i) := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mi _⟩
  obtain ⟨s,h⟩ := cp.elim_finite_subcover _ (fun i => isOpen_interior) cov
  let δ := ε / (s.card + 1 : ℝ)
  have pd : 0 < δ := by unfold δ; positivity
  choose L bound using fun i => good i δ pd
  obtain ⟨p,van⟩ := pack (s.biUnion L)
  refine ⟨_,p,fun u du z => ?_⟩
  let f (x) := (u x)^2
  have mf : Integrable f μ := int_of_compact cp car (du.continuous.pow 2)
  let q (i) := (T i).indicator f
  have iq (i) (_ : i ∈ s) : Integrable (q i) μ := mf.indicator (mt i)
  have le : f ≤ᵐ[μ] fun x => ∑ i ∈ s, q i x := by
    filter_upwards [car] with x hx
    obtain ⟨i,hi,t⟩ := mem_iUnion₂.mp (h hx)
    have a (j : ↥X) (_ : j ∈ s) : 0 ≤ q j x := by
      by_cases m : x ∈ T j
      · simpa only [q,indicator_of_mem m,f] using sq_nonneg (u x)
      · simp [q,m]
    have r := Finset.single_le_sum a hi
    rw [show q i x = f x from indicator_of_mem (interior_subset t) _] at r
    exact r
  let G := ∫ x, grad e P u x ∂μ
  have b : (∑ i ∈ s, ∫ x, q i x ∂μ) ≤ ∑ _ ∈ s, δ * G := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [show q i = (T i).indicator f from rfl,integral_indicator (mt i)]
    exact bound i u du (fun l hl => van _ z _ (Finset.mem_biUnion.mpr ⟨i,hi,hl⟩))
  refine (integral_mono_ae mf (integrable_finsetSum _ iq) le).trans ?_
  rw [integral_finsetSum _ iq]
  refine b.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  have e' : (s.card:ℝ) * δ ≤ ε := by
    rw [show δ = ε / (s.card + 1 : ℝ) from rfl,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact mul_le_mul_of_nonneg_right e' (integral_nonneg (grad_nonneg e P u))

end
end ScalarMoments

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}

open OMA.S_wp_hodge_conjecture

theorem on_variety : SmoothInverse.H2 := by
  intro n X cp E P dp I e μ fin car loc ε he
  have tot (L : HSpace n →L[ℝ] ℝ) (z : ∀ i, L (e i) = 0) : L = 0 := by
    ext v
    have sum : ∑ i : I, ((v i).re • e (.inl i) + (v i).im • e (.inr i)) = v := by
      unfold e
      change ∑ i : Fin (n+1) × Fin (n+1), ((v i).re • (Pi.single i 1 : HSpace n) + (v i).im • (Pi.single i Complex.I : HSpace n)) = v
      funext j
      simp [Finset.sum_apply,Pi.add_apply,Pi.single_apply,Complex.real_smul,Finset.sum_add_distrib,Complex.re_add_im]
    rw [←sum,map_sum]
    simp only [map_add,map_smul,z,smul_zero,add_zero,Finset.sum_const_zero]
    rfl
  refine global_control (e:=e) (P:=P) cp car ?_ he
  intro x mx
  obtain ⟨m,_,U,V,g,r,w,op,ov,mz,eq,dg,dr,dw,b,k,vol,_⟩ := loc x mx
  let C : Chart μ X P m :=
    ⟨U,V,g,r,w,op,ov,mz,dg,dr,dw,fun y h => (b y h).1,fun y h => (b y h).2.1,
      fun y h => (b y h).2.2.1,fun y h => (b y h).2.2.2,k,vol⟩
  obtain ⟨a,pa,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds mz)
  let B := Metric.closedBall (0 : Domain m) a
  have ck : IsCompact B := isCompact_closedBall _ _
  refine ⟨C.window B,C.window_meas ck.measurableSet,?_,
    C.control cp car dp tot ck (convex_closedBall _ _) s⟩
  have xv : x ∈ V := eq ▸ (C.inside _ C.z).2
  have er : r x = 0 := by rw [←eq]; exact C.left _ C.z
  exact mem_interior_iff_mem_nhds.mpr (inter_mem (ov.mem_nhds xv)
    (dr.continuous.continuousAt.preimage_mem_nhds (er ▸ Metric.closedBall_mem_nhds _ pa)))

end
end ScalarMoments

end

end

section

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}

def pairing (b : J → V →L[ℝ] ℝ) (u v : V) := ∑ j, b j u * b j v
def size (b : J → V →L[ℝ] ℝ) (u : V) := pairing b u u

def Total (b : J → V →L[ℝ] ℝ) : Prop := ∀ v, (∀ j, b j v = 0) → v = 0

lemma Total.fd (h : Total b) : FiniteDimensional ℝ V := by
  let A := LinearMap.pi (fun j => (b j).toLinearMap)
  refine FiniteDimensional.of_injective A (LinearMap.ker_eq_bot.mp ?_)
  exact LinearMap.ker_eq_bot'.mpr (fun v hv => h v (fun j => congrFun hv j))

lemma size_eq (b : J → V →L[ℝ] ℝ) (v : V) : size b v = ∑ j, (b j v)^2 := by
  simp only [size,pairing,sq]

lemma nn (b : J → V →L[ℝ] ℝ) (v) : 0 ≤ size b v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma Total.zero (h : Total b) (v : V) (z : size b v = 0) : v = 0 := by
  rw [size_eq] at z
  exact h v (fun j => sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z j (Finset.mem_univ _)))

lemma size_smul (b : J → V →L[ℝ] ℝ) (c : ℝ) (v) : size b (c • v) = c^2 * size b v := by
  simp only [size_eq,map_smul,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma cont_pair (b : J → V →L[ℝ] ℝ) {Z : Type} [TopologicalSpace Z] {f g : Z → V}
    (df : Continuous f) (dg : Continuous g) : Continuous fun x => pairing b (f x) (g x) :=
  continuous_finsetSum _ fun j _ => ((b j).continuous.comp df).mul ((b j).continuous.comp dg)

lemma cont_size (b : J → V →L[ℝ] ℝ) {Z : Type} [TopologicalSpace Z] {f : Z → V}
    (df : Continuous f) : Continuous fun x => size b (f x) := cont_pair b df df

lemma young (b : J → V →L[ℝ] ℝ) (u v : V) (c : ℝ) :
    2 * c * pairing b u v ≤ size b u + c^2 * size b v := by
  unfold size pairing
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (b i u - c * b i v)]

lemma subtract (b : J → V →L[ℝ] ℝ) (u v w : V) :
    pairing b (u-v) w = pairing b u w - pairing b v w := by
  simp only [pairing,map_sub,sub_mul,Finset.sum_sub_distrib]

def D (P : E → E →L[ℝ] E) (f : E → V) (v : E) (x : E) := fderiv ℝ f x (P x v)
def lap (e : I → E) (P : E → E →L[ℝ] E) (f : E → V) (x : E) :=
  ∑ i, D P (D P f (e i)) (e i) x

def grad (b : J → V →L[ℝ] ℝ) (e : I → E) (P : E → E →L[ℝ] E)
    (f : E → V) (x : E) := ∑ i, size b (D P f (e i) x)

lemma d_smooth (p : ContDiff ℝ ∞ P) (a : ContDiff ℝ ∞ f) (v) : ContDiff ℝ ∞ (D P f v) :=
  (a.fderiv_right (by simp)).clm_apply (p.clm_apply contDiff_const)

lemma lap_smooth (e : I → E) (p : ContDiff ℝ ∞ P) (a : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lap e P f) := ContDiff.sum fun i _ => d_smooth p (d_smooth p a _) _

lemma grad_cont (b : J → V →L[ℝ] ℝ) (e : I → E) (p : ContDiff ℝ ∞ P)
    (a : ContDiff ℝ ∞ f) : Continuous (grad b e P f) :=
  continuous_finsetSum _ fun _ _ => cont_size b (d_smooth p a _).continuous

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}

def SmoothLinear (T : (E → V) → (E → V)) : Prop :=
  ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ c : ℝ, T (f+c • g) = T f + c • T g

lemma SmoothLinear.zero (lin : SmoothLinear T) : T 0 = 0 := by
  have e := lin 0 0 contDiff_const contDiff_const 1
  simpa using e.symm

lemma SmoothLinear.smul (lin : SmoothLinear T) (a : ContDiff ℝ ∞ f) (c : ℝ) :
    T (c • f) = c • T f := by simpa [lin.zero] using lin 0 _ contDiff_const a c

lemma SmoothLinear.sub (lin : SmoothLinear T) (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) :
    T (f-g) = T f - T g := by simpa [sub_eq_add_neg] using lin _ _ a d (-1)

lemma d_lin (P : E → E →L[ℝ] E) (v : E) (f g : E → V)
    (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) (c : ℝ) :
    D P (f + c • g) v = D P f v + c • D P g v := by
  funext x
  unfold D
  rw [fderiv_add (a.differentiable (by simp) _) ((d.differentiable (by simp) _).const_smul c),
    fderiv_const_smul (d.differentiable (by simp) _)]
  rfl

lemma lap_lin (e : I → E) (p : ContDiff ℝ ∞ P) : SmoothLinear (lap (V:=V) e P) := by
  intro f g a d c
  funext x
  simp only [lap,d_lin P _ _ _ a d c,d_lin P _ _ _ (d_smooth p a _) (d_smooth p d _) c,
    Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,Finset.smul_sum]

abbrev Jet (E V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := V × (E →L[ℝ] V)

def affine (z : Jet E V) (x : E) := z.1 + z.2 x
def shift (x : E) (z : Jet E V) : Jet E V := (z.1 - z.2 x,z.2)

lemma affine_smooth (z : Jet E V) : ContDiff ℝ ∞ (affine z) :=
  contDiff_const.add z.2.contDiff

lemma response (lin : SmoothLinear T) :
    ∃ A : Jet E V →ₗ[ℝ] (E → V), ∀ z, A z = T (affine z) := by
  refine ⟨{ toFun := fun z => T (affine z)
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro a b
    have e : affine (a+b) = affine a + affine b := by
      funext x
      simp only [affine,Prod.fst_add,Prod.snd_add,_root_.add_apply,Pi.add_apply]
      abel
    rw [e]
    simpa using lin _ _ (affine_smooth a) (affine_smooth b) 1
  · intro c a
    have e : affine (c • a) = c • affine a := by
      funext x
      simp only [affine,Prod.smul_fst,Prod.smul_snd,_root_.smul_apply,Pi.smul_apply,smul_add]
    rw [e,lin.smul (affine_smooth a)]
    rfl

lemma joint {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : Y →ₗ[ℝ] (E → V)) (s : ∀ v, Continuous (A v)) :
    Continuous fun p : E × Y => A p.2 p.1 := by
  let b := Module.finBasis ℝ Y
  have e (p : E × Y) : A p.2 p.1 = ∑ i, b.coord i p.2 • A (b i) p.1 := by
    conv_lhs => rw [←b.sum_repr p.2,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,Module.Basis.coord_apply]
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp continuous_snd).smul
      ((s (b i)).comp continuous_fst)

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}

def Senses (e : I → E) : Prop :=
  ∀ (L : E →L[ℝ] ℝ), (∀ i, L (e i) = 0) → L = 0

def jetSize (b : J → V →L[ℝ] ℝ) (e : I → E) (y : Jet E V) :=
  size b y.1 + ∑ i, size b (y.2 (e i))

lemma jet_pos (s : Senses e) (h : Total b) {y : Jet E V} (m : y ≠ 0) : 0 < jetSize b e y := by
  have a := nn b y.1
  have c : 0 ≤ ∑ i, size b (y.2 (e i)) := Finset.sum_nonneg fun _ _ => nn _ _
  by_contra! z
  unfold jetSize at z
  have h₁ := h.zero y.1 (by linarith only [a,c,z])
  have h₂ : ∀ i, y.2 (e i) = 0 := by
    have k : ∑ i, size b (y.2 (e i)) = 0 := by linarith only [a,c,z]
    exact fun i => h.zero _ ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => nn _ _)).mp k i (Finset.mem_univ _))
  apply m
  refine Prod.ext h₁ (ContinuousLinearMap.ext (fun v => h _ (fun j => ?_)))
  have eq := s ((b j).comp y.2) (fun i => by rw [ContinuousLinearMap.comp_apply,h₂,map_zero])
  exact DFunLike.congr_fun eq v

def First (X : Set E) (P : E → E →L[ℝ] E) (T : (E → V) → (E → V)) : Prop :=
  ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) → T f x = 0

lemma First.val (j : First X P T) (lin : SmoothLinear T) (a : ContDiff ℝ ∞ f)
    {x : E} (mx : x ∈ X) (idem : ∀ v, P x (P x v) = P x v) :
    T f x = T (affine (shift x (f x, (fderiv ℝ f x).comp (P x)))) x := by
  let M := (fderiv ℝ f x).comp (P x)
  let z := shift x (f x,M)
  have v : (f - affine z) x = 0 := by
    change f x - (f x - M x + M x) = 0
    rw [sub_add_cancel,sub_self]
  have d (u : E) : fderiv ℝ (f - affine z) x (P x u) = 0 := by
    have r : HasFDerivAt (affine z) M x := M.hasFDerivAt.const_add z.1
    rw [fderiv_sub (a.differentiable (by simp) _) r.differentiableAt,r.fderiv,_root_.sub_apply]
    simp only [M,ContinuousLinearMap.comp_apply,idem,sub_self]
  have eq := j (f - affine z) (a.sub (affine_smooth z)) x mx v d
  rw [lin.sub a (affine_smooth _),Pi.sub_apply,sub_eq_zero] at eq
  exact eq

theorem first_bound [FiniteDimensional ℝ E] (cp : IsCompact X)
    (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v) (s : Senses e) (h : Total b)
    (lin : SmoothLinear T) (sm : ∀ f, ContDiff ℝ ∞ f → Continuous (T f)) (j : First X P T) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X,
      size b (T f x) ≤ C * (size b (f x) + grad b e P f x) := by
  let : FiniteDimensional ℝ V := h.fd
  obtain ⟨A,hA⟩ := response lin
  let F (x : E) (z : Jet E V) := size b (A (shift x z) x)
  let G (_ : E) (z : Jet E V) := jetSize b e z
  have a : Continuous (uncurry F) := by
    have c := joint A (fun y => by rw [hA]; exact sm _ (affine_smooth _))
    have d : Continuous (fun t : E × Jet E V => shift t.1 t.2) := by
      unfold shift
      exact (continuous_snd.fst.sub (continuous_snd.snd.clm_apply continuous_fst)).prodMk
        continuous_snd.snd
    exact cont_size b (c.comp (continuous_fst.prodMk d))
  have d : Continuous (uncurry G) :=
    (cont_size b continuous_snd.fst).add (continuous_finsetSum _ fun _ _ =>
      cont_size b (continuous_snd.snd.clm_apply continuous_const))
  have fm (x) (c : ℝ) (z) : F x (c • z) = c^2 * F x z := by
    have eq : shift x (c • z) = c • shift x z := by
      simp only [shift,Prod.smul_fst,Prod.smul_snd,_root_.smul_apply,smul_sub,Prod.smul_mk]
    unfold F
    rw [eq,map_smul,Pi.smul_apply,size_smul]
  have gm (x) (c : ℝ) (z) : G x (c • z) = c^2 * G x z := by
    simp only [G,jetSize,Prod.smul_fst,Prod.smul_snd,_root_.smul_apply,
      size_smul,mul_add,Finset.mul_sum]
  obtain ⟨C,hc,m⟩ := ScalarMoments.quadratic_ratio (F:=F) (G:=G) cp a d
    (fun _ _ _ n => jet_pos s h n) fm gm
  refine ⟨C,hc,fun f df x hx => ?_⟩
  rw [j.val lin df hx (idem _ hx),←hA]
  exact m x hx (f x,(fderiv ℝ f x).comp (P x))

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E]

def Integrates (μ : Measure E) (X : Set E) (P : E → E →L[ℝ] E) (e : I → E) :=
  ∀ A : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ A → (∀ x ∈ X, ∀ v, A x (P x v) = A x v) →
    (∫ x, ∑ i, D P (fun y => A y (e i)) (e i) x ∂μ) = 0

lemma scalar_green (p : ContDiff ℝ ∞ P) (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v)
    (div : Integrates μ X P e) {u : E → ℝ} (d : ContDiff ℝ ∞ u) :
    (∫ x, ScalarMoments.grad e P u x + lap e P u x * u x ∂μ) = 0 := by
  let A (x) := u x • (fderiv ℝ u x).comp (P x)
  have c : ContDiff ℝ ∞ A := d.smul ((d.fderiv_right (by simp)).clm_comp p)
  have r (x) (mx : x ∈ X) (v) : A x (P x v) = A x v := by
    simp only [A,_root_.smul_apply,ContinuousLinearMap.comp_apply,idem x mx]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (div A c r)
  dsimp only [ScalarMoments.grad,lap]
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let v := e i
  have t : (fun y => A y (e i)) = u * D P u v := rfl
  rw [t]
  change (D P u v x)^2 + D P (D P u v) v x * u x = fderiv ℝ (u * D P u v) x (P x v)
  rw [fderiv_mul (d.differentiable (by simp) _) ((d_smooth p d _).differentiable (by simp) _)]
  change _ = u x * D P (D P u v) v x + D P u v x * D P u v x
  ring

lemma D_comp (P : E → E →L[ℝ] E) (r : V →L[ℝ] ℝ) (a : ContDiff ℝ ∞ f) (v) :
    D P (r ∘ f) v = r ∘ D P f v := by
  funext x
  unfold D
  rw [fderiv_comp x (r.differentiable _) (a.differentiable (by simp) _),r.fderiv]
  rfl

lemma lap_comp (e : I → E) (p : ContDiff ℝ ∞ P) (r : V →L[ℝ] ℝ) (a : ContDiff ℝ ∞ f) (x) :
    lap e P (r ∘ f) x = r (lap e P f x) := by
  simp only [lap,D_comp P r a,D_comp P r (d_smooth p a _),comp_apply,map_sum]

lemma grad_sum (e : I → E) (P : E → E →L[ℝ] E) (b : J → V →L[ℝ] ℝ)
    (a : ContDiff ℝ ∞ f) (x) :
    grad b e P f x = ∑ j, ScalarMoments.grad e P (b j ∘ f) x := by
  have t (i j) : b j (D P f (e i) x) = fderiv ℝ (b j ∘ f) x (P x (e i)) :=
    congrFun (D_comp P (b j) a (e i)).symm x
  simp only [grad,size_eq,t,ScalarMoments.grad]
  rw [Finset.sum_comm]

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E]

lemma green (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (p : ContDiff ℝ ∞ P) (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v)
    (div : Integrates μ X P e) (b : J → V →L[ℝ] ℝ) (a : ContDiff ℝ ∞ f) :
    (∫ x, grad b e P f x + pairing b (lap e P f x) (f x) ∂μ) = 0 := by
  let u (j) := b j ∘ f
  have d (j) : ContDiff ℝ ∞ (u j) := (b j).contDiff.comp a
  have g (j) (_ : j ∈ Finset.univ) : Integrable (fun x => ScalarMoments.grad e P (u j) x +
      lap e P (u j) x * u j x) μ :=
    ScalarMoments.int_of_compact cp car ((ScalarMoments.grad_cont e p (d j)).add
      ((lap_smooth e p (d j)).continuous.mul (d j).continuous))
  have r (x) : grad b e P f x + pairing b (lap e P f x) (f x) =
      ∑ j, (ScalarMoments.grad e P (u j) x + lap e P (u j) x * u j x) := by
    rw [grad_sum e P b a]
    simp only [Finset.sum_add_distrib,u,lap_comp e p _ a,pairing,comp_apply]
  simp_rw [r]
  rw [integral_finsetSum _ g]
  exact Finset.sum_eq_zero fun j _ => scalar_green p idem div (d j)

def SmallMoments (μ : Measure E) (e : I → E) (P : E → E →L[ℝ] E) :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ),
    ∀ u, ContDiff ℝ ∞ u → p u = 0 →
    (∫ x, (u x)^2 ∂μ) ≤ ε * ∫ x, ScalarMoments.grad e P u x ∂μ

lemma lift_moments (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (p : ContDiff ℝ ∞ P) (small : SmallMoments μ e P)
    (b : J → V →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∃ q : (E → V) →ₗ[ℝ] (Fin m → ℝ), ∀ f, ContDiff ℝ ∞ f → q f = 0 →
      (∫ x, size b (f x) ∂μ) ≤ ε * ∫ x, grad b e P f x ∂μ := by
  classical
  obtain ⟨m,q,h⟩ := small ε he
  let read (j : J) : (E → V) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun f => b j ∘ f
      map_add' := fun f g => by funext x; simp
      map_smul' := fun c f => by funext x; simp }
  let A (z : J × Fin m) := (LinearMap.proj z.2).comp (q.comp (read z.1))
  obtain ⟨L,t⟩ := ScalarMoments.pack (Finset.univ.image A)
  refine ⟨_,L,fun f a z => ?_⟩
  let u (j) := b j ∘ f
  have d (j) : ContDiff ℝ ∞ (u j) := (b j).contDiff.comp a
  have nil (j) : q (u j) = 0 := funext fun i =>
    t f z _ (Finset.mem_image_of_mem A (Finset.mem_univ (j,i)))
  have i (j) (_ : j ∈ Finset.univ) : Integrable (fun x => (b j (f x))^2) μ :=
    ScalarMoments.int_of_compact cp car ((d j).continuous.pow 2)
  have l (j) (_ : j ∈ Finset.univ) : Integrable (ScalarMoments.grad e P (b j ∘ f)) μ :=
    ScalarMoments.int_of_compact cp car (ScalarMoments.grad_cont _ p (d j))
  simp_rw [size_eq,grad_sum e P b a]
  rw [integral_finsetSum _ i,integral_finsetSum _ l,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h _ (d j) (nil j)

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E]

lemma algebra (b : J → V →L[ℝ] ℝ) (u v w : V) {C a : ℝ} (hc : 0 < C)
    (r : size b (v-w) ≤ C * (size b u + a)) :
    a ≤ size b v + (2+C) * size b u + 2 * (a + pairing b w u) := by
  have z := young b (v-w) u C
  rw [subtract] at z
  have t : 2 * pairing b v u - 2 * pairing b w u ≤ (1+C) * size b u + a := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [z,r]
  linarith only [t,young b v u (-1)]

theorem graph_estimate (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (p : ContDiff ℝ ∞ P) (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v)
    (div : Integrates μ X P e) (small : SmallMoments μ e P) (s : Senses e) (h : Total b)
    (lin : SmoothLinear T) (sm : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f))
    (M : (E → V) → (E → V)) (ml : SmoothLinear M)
    (ms : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (M f))
    (sym : ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
      T f x = M (lap e P f) x) :
    ∃ m : ℕ, ∃ q : (E → V) →ₗ[ℝ] (Fin m → ℝ), ∀ f, ContDiff ℝ ∞ f → q f = 0 →
      (∀ x ∈ X, pairing b (M (lap e P f) x) (f x) = pairing b (lap e P f x) (f x)) →
      (∫ x, size b (f x) ∂μ) ≤ ∫ x, size b (T f x) ∂μ := by
  let R (f : E → V) := T f - M (lap e P f)
  have rl : SmoothLinear R := by
    intro f g a d c
    unfold R
    rw [lin _ _ a d,lap_lin e p _ _ a d c,ml _ _ (lap_smooth e p a) (lap_smooth e p d),smul_sub]
    abel
  have rc (f) (a : ContDiff ℝ ∞ f) : Continuous (R f) :=
    (sm _ a).continuous.sub (ms _ (lap_smooth e p a)).continuous
  have rj : First X P R := fun f a x m z d => sub_eq_zero.mpr (sym _ a x m z d)
  obtain ⟨C,hc,hR⟩ := first_bound cp idem s h rl rc rj
  have l : 0 < 3 + C := by linarith
  obtain ⟨m,q,bd⟩ := lift_moments cp car p small b (inv_pos.mpr l)
  refine ⟨m,q,fun f df z match₀ => ?_⟩
  let a := grad b e P f
  let t (x : E) := pairing b (lap e P f x) (f x)
  let w (x : E) := size b (f x)
  let k (x : E) := size b (T f x)
  have ia : Integrable a μ := ScalarMoments.int_of_compact cp car (grad_cont b e p df)
  have it : Integrable t μ := ScalarMoments.int_of_compact cp car
    (cont_pair b (lap_smooth e p df).continuous df.continuous)
  have iw : Integrable w μ := ScalarMoments.int_of_compact cp car (cont_size b df.continuous)
  have ik : Integrable k μ := ScalarMoments.int_of_compact cp car (cont_size b (sm f df).continuous)
  have j : Integrable (fun x => a x + t x) μ := ia.add it
  have u : Integrable (fun x => k x + (2+C)*w x) μ := ik.add (iw.const_mul _)
  have y : (∫ x, a x ∂μ) ≤ ∫ x, (k x + (2+C)*w x) + 2 * (a x + t x) ∂μ := by
    apply integral_mono_ae ia (u.add (j.const_mul 2))
    filter_upwards [car] with x hx
    have g := algebra b (f x) (T f x) (M (lap e P f) x) hc (hR _ df x hx)
    rw [match₀ x hx] at g
    exact g
  have eq : (∫ x, a x + t x ∂μ) = 0 := green cp car p idem div b df
  rw [integral_add u (j.const_mul 2),integral_add ik (iw.const_mul _),integral_const_mul,
    integral_const_mul,eq,mul_zero,add_zero] at y
  have t' : (3+C) * (∫ x, w x ∂μ) ≤ (∫ x, a x ∂μ) :=
    (le_inv_mul_iff₀ l).mp (bd _ df z)
  change (∫ x, w x ∂μ) ≤ (∫ x, k x ∂μ)
  linarith only [y,t']

end
end JetEstimate

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


abbrev Frame₂ (n : ℕ) := Bool × Idx n × Idx n
abbrev Alt₂ (n : ℕ) := HSpace n [⋀^Fin 2]→L[ℝ] ℂ
def read₂ (k : Frame₂ n) : Alt₂ n →L[ℝ] ℝ :=
  (if k.1 then Complex.reCLM else Complex.imCLM).comp
    (ContinuousAlternatingMap.apply ℝ _ ℂ ![axis k.2.1,axis k.2.2])

lemma total_read : JetEstimate.Total (read₂ (n:=n)) := by
  intro v h
  exact all_slots (fun i j => Complex.ext (h (true,i,j)) (h (false,i,j)))

lemma total_axis : JetEstimate.Senses (axis (n:=n)) :=
  fun L h => ContinuousLinearMap.ext fun v => (expands L).kill h v

lemma pairing_read (A D : AmbientForm (HSpace n) 2) (x) :
    JetEstimate.pairing read₂ (A x) (D x) = bil A D x := by
  rw [bil_pair,JetEstimate.pairing,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  rfl

lemma restrict_pair (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (f : AmbientForm (HSpace n) 2) (a : Hor X P B) :
    JetEstimate.pairing read₂ (restrictForm P f x) (B x) =
      JetEstimate.pairing read₂ (f x) (B x) := by
  rw [pairing_read,pairing_read,bil_pair,bil_pair,pair₂_project _ hx p mx f a,
    pair₂_project Complex.imCLM hx p mx f a]

lemma size_read (A : AmbientForm (HSpace n) 2) (x) :
    JetEstimate.size read₂ (A x) = bil A A x := pairing_read A A x

set_option maxHeartbeats 1500000 in
theorem constrained : SmoothInverse.H3 := by
  intro n d X hx hd E h P p I e V S W M b L μ fin car pos div small T sm lin sym
  change family X d P at p
  have s : JetEstimate.Integrates μ X P axis :=
    fun a da ha => div (fun x => a x) (fun v => da.clm_apply contDiff_const) ha
      (fun x _ => expands (a x))
  obtain ⟨m,q,bound⟩ := JetEstimate.graph_estimate
    (FiberPiece.projective_compact hx.1) car p.1 (fun _ mx => idem hx p mx)
    s small total_axis total_read (T:=T) lin sm M
    (fun f g _ _ => restrict_affine P f g) (fun _ a => restricted_sm p.1 a) sym
  refine ⟨m,q,1,zero_le_one,fun f hf z => ?_⟩
  rw [one_pow,one_mul]
  have t := bound f hf.1 z (fun x mx => restrict_pair hx p mx _ (hor_from_eq hf.2))
  have z' (a : AmbientForm (HSpace n) 2) :
      (∫ x, JetEstimate.size read₂ (a x) ∂μ) = ∫ x, b a a x ∂μ :=
    integral_congr_ae (Eventually.of_forall (size_read a))
  exact (z' f).symm.le.trans (t.trans_eq (z' (T f)))

end
end OrthFrame

end

end

section

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  {ι : Type} [Fintype ι]

abbrev T (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : TopologicalSpace.Opens E), ℝ)

def D (v : E) : T E →ₗ[ℝ] T E :=
  (TestFunction.lineDerivCLM ℝ v : T E →L[ℝ] T E).toLinearMap

lemma D_apply (v : E) (f : T E) (x : E) : D v f x = fderiv ℝ f x v := by
  change (TestFunction.fderivCLM ℝ ⊤ ⊤ f) x v = _
  rw [TestFunction.fderivCLM_apply_of_le _ le_top]

lemma smooth (f : T E) : ContDiff ℝ ∞ f := f.contDiff

lemma diff (f : T E) : Differentiable ℝ f := (smooth f).differentiable (by simp)

lemma DD_apply (u v : E) (f : T E) (x : E) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [D_apply, show ⇑(D v f) = fun y => fderiv ℝ f y v from funext (D_apply _ _)]
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma commute (u v : E) (f : T E) : D u (D v f) = D v (D u f) := by
  apply TestFunction.ext
  intro x
  rw [DD_apply,DD_apply]
  exact (smooth f).contDiffAt.isSymmSndFDerivAt (by simp; decide) u v

def Q (e : ι → E) : T E →ₗ[ℝ] T E :=
  LinearMap.id - ∑ i, (D (e i)).comp (D (e i))

lemma Q_apply (e : ι → E) (f : T E) :
    Q e f = f - ∑ i, D (e i) (D (e i) f) := by
  simp [Q, LinearMap.sum_apply]

lemma Q_commute (e : ι → E) (v : E) (f : T E) : Q e (D v f) = D v (Q e f) := by
  rw [Q_apply,Q_apply,map_sub,map_sum]
  exact congrArg (f := fun z => D v f - z) (Finset.sum_congr rfl (fun i _ => by
    rw [commute (e i) v,commute (e i) v]))
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma test_mem (f : T E) : MemLp f 2 (volume : Measure E) :=
  (smooth f).continuous.memLp_of_hasCompactSupport f.hasCompactSupport

def embed : T E →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun f := (test_mem f).toLp f
  map_add' f g := (test_mem f).toLp_add (test_mem g)
  map_smul' c f := (test_mem f).toLp_const_smul c

lemma inner_test (f g : T E) :
    ⟪embed f,embed g⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(embed f) =ᵐ[volume] f := (test_mem f).coeFn_toLp
  have hg : ⇑(embed g) =ᵐ[volume] g := (test_mem g).coeFn_toLp
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma prod_int (f g : T E) : Integrable (fun x => f x * g x) (volume : Measure E) :=
  ((smooth f).continuous.mul (smooth g).continuous).integrable_of_hasCompactSupport
    (f.hasCompactSupport.mul_right)

lemma ibp (v : E) (f g : T E) :
    ⟪embed f,embed (D v g)⟫_ℝ = -⟪embed (D v f),embed g⟫_ℝ := by
  rw [inner_test,inner_test]
  have a := prod_int (D v f) g
  have b := prod_int f (D v g)
  simp only [D_apply] at a b ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable a b (prod_int f g)
    (fun x _ => diff f x) (fun x _ => diff g x)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma energy (e : ι → E) (f g : T E) :
    ⟪embed f,embed (Q e g)⟫_ℝ =
      ⟪embed f,embed g⟫_ℝ + ∑ i, ⟪embed (D (e i) f),embed (D (e i) g)⟫_ℝ := by
  rw [Q_apply,map_sub,map_sum,inner_sub_right,inner_sum]
  simp only [ibp,Finset.sum_neg_distrib,sub_neg_eq_add]

def energySq (e : ι → E) (f : T E) :=
  ‖embed f‖^2 + ∑ i, ‖embed (D (e i) f)‖^2

lemma diagonal (e : ι → E) (f : T E) :
    ⟪embed f,embed (Q e f)⟫_ℝ = energySq e f := by
  simp only [energy, energySq,real_inner_self_eq_norm_sq]

lemma twice (e : ι → E) (f : T E) :
    ‖embed (Q e f)‖^2 = energySq e f + ∑ i, energySq e (D (e i) f) := by
  rw [←real_inner_self_eq_norm_sq,energy,real_inner_comm (embed f),diagonal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Q_commute,real_inner_comm,diagonal]

lemma in_energy (e : ι → E) (f : T E) :
    ‖embed f‖^2 ≤ energySq e f := le_add_of_nonneg_right (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _))

lemma energy_nonneg (e : ι → E) (f : T E) : 0 ≤ energySq e f :=
  (sq_nonneg _).trans (in_energy e f)

lemma grad_in_energy (e : ι → E) (i : ι) (f : T E) :
    ‖embed (D (e i) f)‖^2 ≤ energySq e f := by
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact Finset.single_le_sum (f := fun j => ‖embed (D (e j) f)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_le (e : ι → E) (f : T E) :
    energySq e f ≤ ‖embed (Q e f)‖^2 := by
  rw [twice]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => energy_nonneg _ _))

lemma grad_energy_le (e : ι → E) (i : ι) (f : T E) :
    energySq e (D (e i) f) ≤ ‖embed (Q e f)‖^2 := by
  rw [twice]
  refine le_add_of_nonneg_of_le (energy_nonneg e f) ?_
  exact Finset.single_le_sum (f := fun j => energySq e (D (e j) f))
    (fun _ _ => energy_nonneg _ _) (Finset.mem_univ i)

lemma base_le (e : ι → E) (f : T E) : ‖embed f‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((in_energy e f).trans (energy_le e f)) (norm_nonneg _)

lemma grad_le (e : ι → E) (i : ι) (f : T E) :
    ‖embed (D (e i) f)‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((grad_in_energy e i f).trans (energy_le e f)) (norm_nonneg _)

lemma hess_le (e : ι → E) (i j : ι) (f : T E) :
    ‖embed (D (e i) (D (e j) f))‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((grad_in_energy e i _).trans (grad_energy_le e j f)) (norm_nonneg _)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

def shift (a : E) : T E →ₗ[ℝ] T E where
  toFun f := ⟨fun x => f (x+a), (smooth f).comp (contDiff_id.add contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a), Set.subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma shift_apply (a : E) (f : T E) (x : E) : shift a f x = f (x+a) := rfl

lemma shift_shift (a b : E) (f : T E) : shift a (shift b f) = shift (a+b) f := by
  exact TestFunction.ext (fun x => by simp [add_assoc])

@[simp] lemma shift_zero (f : T E) : shift (0 : E) f = f := by
  exact TestFunction.ext (fun x => by simp)

lemma D_shift (v a : E) (f : T E) : D v (shift a f) = shift a (D v f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply,shift_apply,D_apply]
  have h := (diff f (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  change (fderiv ℝ (f ∘ fun y => id y+a) x) v = _
  rw [h.fderiv]
  rfl

lemma Q_shift (e : ι → E) (a : E) (f : T E) : Q e (shift a f) = shift a (Q e f) := by
  simp only [Q_apply,D_shift,map_sub,map_sum]

def err (v : E) (t : ℝ) : T E →ₗ[ℝ] T E :=
  (t^2)⁻¹ • (shift (t • v) + shift ((-t) • v) - (2 : ℝ) • LinearMap.id) -
    (D v).comp (D v)

lemma err_apply (v : E) (t : ℝ) (f : T E) :
    err v t f = (t^2)⁻¹ • (shift (t • v) f + shift ((-t) • v) f - (2 : ℝ) • f) -
      D v (D v f) := rfl

lemma D_err (u v : E) (t : ℝ) (f : T E) : D u (err v t f) = err v t (D u f) := by
  simp only [err_apply,map_sub,map_add,map_smul,D_shift]
  rw [commute u v,commute u v]

lemma line (f : T E) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f (x + s • v)) s := by
  rw [D_apply]
  have h : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa using (((hasDerivAt_id' s).smul_const v).const_add x)
  exact (diff f _).hasFDerivAt.comp_hasDerivAt s h

lemma mean_diff (f : T E) (x v : E) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, |s| ≤ t ∧ err v t f x = D v (D v f) (x + s • v) - D v (D v f) x := by
  let F := fun s : ℝ => f (x + s • v)
  let G := fun s : ℝ => D v f (x + s • v)
  let H := fun s : ℝ => D v (D v f) (x + s • v)
  have d₁ : ∀ s, HasDerivAt F (G s) s := line f x v
  have d₂ : ∀ s, HasDerivAt G (H s) s := line (D v f) x v
  have d₃ : ∀ s, HasDerivAt (fun r => F (r+t) - F r) (G (s+t) - G s) s := by
    intro s
    have h := (d₁ (s+t)).comp s ((hasDerivAt_id' s).add_const t)
    rw [mul_one] at h
    exact h.sub (d₁ s)
  obtain ⟨c,hc,dc⟩ := exists_hasDerivAt_eq_slope _ _ (neg_lt_zero.mpr ht)
    (continuous_iff_continuousAt.mpr (fun x => (d₃ x).continuousAt)).continuousOn
    (fun x _ => d₃ x)
  obtain ⟨s,hs,ds⟩ := exists_hasDerivAt_eq_slope G H (show c < c+t by linarith)
    (continuous_iff_continuousAt.mpr (fun x => (d₂ x).continuousAt)).continuousOn
    (fun x _ => d₂ x)
  refine ⟨s,abs_le.mpr ⟨by linarith [hs.1,hc.1],by linarith [hs.2,hc.2]⟩,?_⟩
  change (t^2)⁻¹ * (F t + F (-t) - 2 * f x) - D v (D v f) x = H s - _
  have h0 : F 0 = f x := by simp [F]
  simp only [zero_add,neg_add_cancel,sub_neg_eq_add,h0] at dc
  rw [ds,dc,show c+t-c=t by ring]
  field_simp
  ring
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma shift_norm (a : E) (f : T E) : ‖embed (shift a f)‖ = ‖embed f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,inner_test,inner_test]
  exact integral_add_right_eq_self (fun x => f x * f x) a

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

open Metric

lemma err_tendsto (v : E) (f : T E) (x : E) :
    Tendsto (fun t : ℝ => err v t f x) (𝓝[>] 0) (𝓝 0) := by
  have h := (line (D v (D v f)) x v 0).continuousAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,q⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht ht'
  change 0 < t at ht
  obtain ⟨s,hs,eq⟩ := mean_diff f x v ht
  rw [Real.dist_eq,sub_zero,abs_of_pos ht] at ht'
  have z := q (show dist s 0 < δ by rw [Real.dist_eq,sub_zero]; exact hs.trans_lt ht')
  simpa [eq,Real.dist_eq] using z

lemma small_shift_support (F : T E) (v : E) :
    ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ s : ℝ, |s| ≤ 1 → F (x + s • v) = 0 := by
  obtain ⟨r,hr⟩ := F.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨closedBall 0 (r + ‖v‖), isCompact_closedBall _ _, ?_⟩
  intro x hx s hs
  by_contra hn
  have q := hr (subset_tsupport _ (show x+s • v ∈ support F from hn))
  rw [mem_closedBall,dist_zero_right] at q
  apply hx
  rw [mem_closedBall,dist_zero_right]
  calc
    ‖x‖ = ‖(x + s • v) - s • v‖ := by simp
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add q (by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs))

lemma err_dominated (v : E) (f : T E) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ x, ‖err v t f x * err v t f x‖ ≤ g x := by
  let F := D v (D v f)
  obtain ⟨K,hK,h⟩ := small_shift_support F v
  obtain ⟨M,hM⟩ := (smooth F).continuous.bounded_above_of_compact_support F.hasCompactSupport
  refine ⟨K.indicator (fun _ => (M+M)^2),
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne),?_⟩
  intro t ht h₁ x
  obtain ⟨s,hs,z⟩ := mean_diff f x v ht
  change err v t f x = F (x+s • v) - F x at z
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,norm_mul,z,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) _
  · have q : F x = 0 := by simpa using h x hx 0 (by simp)
    simp [z,q,h x hx s (hs.trans h₁),indicator_of_notMem hx]

lemma error_norm (v : E) (f : T E) :
    Tendsto (fun t : ℝ => ‖embed (err v t f)‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := err_dominated v f
  have ht : Tendsto (fun t : ℝ => ∫ x, err v t f x * err v t f x)
      (𝓝[>] 0) (𝓝 (∫ _x : E, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) g
    · exact Eventually.of_forall (fun t => (prod_int _ _).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
      exact Eventually.of_forall (h t ht (le_of_lt ht'))
    · exact hg
    · exact Eventually.of_forall (fun x => by
        simpa using (err_tendsto v f x).mul (err_tendsto v f x))
  simp only [integral_zero, ← inner_test, real_inner_self_eq_norm_sq] at ht
  simpa using ht.sqrt

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

/-- Translation invariance and convergence of symmetric differences. -/
structure Regular (p : Seminorm ℝ (T E)) : Prop where
  isometry : ∀ a f, p (shift a f) = p f
  limit : ∀ v f, Tendsto (fun t : ℝ => p (err v t f)) (𝓝[>] 0) (𝓝 0)

lemma sup_trick {E' : Type} [Nonempty E'] (F : E' → ℝ) (_b : BddAbove (range F))
    {a r : ℝ} (hr : 0 ≤ r) (h : ∀ x, F x ≤ r * (sSup (range F) - F x) + a) :
    sSup (range F) ≤ a := by
  have hp : 0 < r + 1 := by linarith
  have h₀ : sSup (range F) ≤ (r * sSup (range F) + a)/(r+1) := by
    apply csSup_le (range_nonempty F)
    rintro _ ⟨x,rfl⟩
    apply (le_div_iff₀ hp).2
    linarith [h x]
  linarith [(le_div_iff₀ hp).1 h₀]

lemma test_sup {p : Seminorm ℝ (T E)} (hp : Regular p)
    (L : T E →ₗ[ℝ] ℝ) (bound : ∀ f, |L f| ≤ p f)
    (e : ι → E) (ann : ∀ f, L (Q e f) = 0)
    (f : T E) {t : ℝ} (ht : 0 < t) :
    L f ≤ ∑ i, p (err (e i) t f) := by
  let F := fun x => L (shift x f)
  let s := sSup (range F)
  have b : BddAbove (range F) := by
    refine ⟨p f, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (le_abs_self _).trans ((bound _).trans_eq (hp.isometry x f))
  have up : ∀ x, F x ≤ s := fun x => le_csSup b (mem_range_self x)
  have h0 : L f ≤ s := by simpa [F] using up 0
  refine h0.trans (sup_trick F b (r := (Fintype.card ι : ℝ) * ((t^2)⁻¹ * 2)) (by positivity) ?_)
  intro x
  have hQ := ann (shift x f)
  rw [Q_shift,Q_apply,map_sub,map_sum,map_sub,map_sum,sub_eq_zero] at hQ
  have hs (i : ι) : L (shift x (D (e i) (D (e i) f))) ≤
      (t^2)⁻¹ * 2 * (s - F x) + p (err (e i) t f) := by
    have hd := (abs_le.mp (bound (shift x (err (e i) t f)))).1
    rw [hp.isometry] at hd
    have de : L (shift x (err (e i) t f)) =
        (t^2)⁻¹ * (F (x+t • e i) + F (x+(-t) • e i) - 2 * F x) -
          L (shift x (D (e i) (D (e i) f))) := by
      simp only [err_apply,map_sub,map_smul,map_add,shift_shift,smul_eq_mul,F]
    rw [de] at hd
    have ha := mul_le_mul_of_nonneg_left
      (add_le_add (up (x+t • e i)) (up (x+(-t) • e i))) (show 0 ≤ (t^2)⁻¹ by positivity)
    dsimp only [F] at ha hd ⊢
    linarith only [ha,hd]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [← hQ,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_assoc] at he
  exact he

lemma homogeneous {p : Seminorm ℝ (T E)} (hp : Regular p)
    (L : T E →ₗ[ℝ] ℝ) (bound : ∀ f, |L f| ≤ p f)
    (e : ι → E) (ann : ∀ f, L (Q e f) = 0) (f : T E) :
    L f = 0 := by
  have h (g : T E) : L g ≤ 0 := by
    have z : Tendsto (fun t : ℝ => ∑ i, p (err (e i) t g)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ (fun i _ => hp.limit (e i) g)
    exact ge_of_tendsto z (Eventually.mono self_mem_nhdsWithin (fun _ ht =>
      test_sup hp L bound e ann g ht))
  have z := h (-f)
  rw [map_neg] at z
  exact le_antisymm (h f) (neg_nonpos.mp z)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

lemma Regular.add {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q) :
    Regular (p + q) where
  isometry a f := by simp only [Seminorm.add_apply,hp.isometry,hq.isometry]
  limit v f := by simpa only [add_zero,Seminorm.add_apply] using (hp.limit v f).add (hq.limit v f)

lemma dense_estimate {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q)
    (L : T E →ₗ[ℝ] ℝ) (hl : ∀ f, |L f| ≤ p f)
    (e : ι → E) (im : ∀ f, |L (Q e f)| ≤ q (Q e f)) (g : T E) : |L g| ≤ q g := by
  let S := LinearMap.range (Q e)
  have h : ∀ x : S, (L.domRestrict S) x ≤ q x := by
    rintro ⟨y,⟨f,rfl⟩⟩
    exact (le_abs_self _).trans (im f)
  obtain ⟨G,hG,hb⟩ := Module.Dual.exists_extension_of_le_seminorm_real S (L.domRestrict S) h
  have h₁ (f : T E) : |(L-G) f| ≤ (p+q) f :=
    (abs_sub _ _).trans (add_le_add (hl f) (hb f))
  have h₂ (f : T E) : (L-G) (Q e f) = 0 := by
    change L (Q e f) - G (Q e f) = 0
    exact sub_eq_zero.mpr (hG ⟨Q e f,LinearMap.mem_range_self _ _⟩).symm
  have z := homogeneous (hp.add hq) (L-G) h₁ e h₂ g
  rw [LinearMap.sub_apply,sub_eq_zero] at z
  exact z.symm ▸ hb g

lemma eval_sum (s : Finset ι) (p : ι → Seminorm ℝ (T E)) (f : T E) :
    (∑ i ∈ s, p i) f = ∑ i ∈ s, p i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def weight (e : ι → E) (ε : ℝ) (f : T E) : ℝ :=
  ‖embed f‖ + ε * ∑ i, ‖embed (D (e i) f)‖

def lp : Seminorm ℝ (T E) := (normSeminorm ℝ _).comp embed

def wnorm (e : ι → E) (ε C : ℝ) : Seminorm ℝ (T E) :=
  C.toNNReal • (lp + ε.toNNReal • ∑ i, lp.comp (D (e i)))

lemma wnorm_apply (e : ι → E) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (f : T E) :
    wnorm e ε C f = C * weight e ε f := by
  simp only [wnorm,Seminorm.smul_apply,Seminorm.add_apply,eval_sum,Seminorm.comp_apply,
    NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hε,Real.coe_toNNReal _ hC]
  rfl

lemma weight_reg (e : ι → E) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    Regular (wnorm e ε C) where
  isometry a f := by simp only [wnorm_apply e hε hC,weight,D_shift,shift_norm]
  limit v f := by
    have h : Tendsto (fun t : ℝ => ∑ i, ‖embed (err v t (D (e i) f))‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => error_norm v (D (e i) f))
    simp only [wnorm_apply e hε hC,weight,D_err]
    simpa using ((error_norm v f).add (h.const_mul ε)).const_mul C

lemma lift_estimate (e : ι → E) (L : T E →ₗ[ℝ] ℝ)
    {ε C M : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (old : ∀ f, |L f| ≤ M * weight e ε f)
    (im : ∀ f, |L (Q e f)| ≤ C * weight e ε (Q e f)) (g : T E) :
    |L g| ≤ C * weight e ε g := by
  simp_rw [← wnorm_apply e hε hC] at im ⊢
  simp_rw [← wnorm_apply e hε hM] at old
  exact dense_estimate (weight_reg e hε hM) (weight_reg e hε hC) L old e im g

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def prod (a : T E) : T E →ₗ[ℝ] T E where
  toFun f := ⟨fun x => a x * f x,(smooth a).mul (smooth f),
    f.hasCompactSupport.mul_left,Set.subset_univ _⟩
  map_add' f g := TestFunction.ext (fun x => mul_add (a x) (f x) (g x))
  map_smul' c f := TestFunction.ext (fun x => mul_left_comm (a x) c (f x))

@[simp] lemma prod_apply (a f : T E) (x : E) : prod a f x = a x * f x := rfl

lemma leibniz (a f : T E) (v : E) :
    D v (prod a f) = prod (D v a) f + prod a (D v f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply]
  change fderiv ℝ (⇑a * ⇑f) x v = D v a x * f x + a x * D v f x
  rw [D_apply,D_apply,fderiv_mul (diff a x) (diff f x)]
  simp [mul_comm,add_comm]

lemma weight_nonneg (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (f : T E) : 0 ≤ weight e ε f :=
  add_nonneg (norm_nonneg _) (mul_nonneg hε (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma weight_base (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (f : T E) : ‖embed f‖ ≤ weight e ε f :=
  le_add_of_nonneg_right (mul_nonneg hε (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma weight_grad (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) (f : T E) :
    ε * ‖embed (D (e i) f)‖ ≤ weight e ε f := by
  refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul_of_nonneg_left ?_ hε)
  exact Finset.single_le_sum (f := fun j => ‖embed (D (e j) f)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma prod_le (a : T E) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x, ‖a x‖ ≤ B) (f : T E) :
    ‖embed (prod a f)‖ ≤ B * ‖embed f‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow, ←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_test,
    inner_test,←integral_const_mul]
  apply integral_mono (prod_int _ _) ((prod_int f f).const_mul _)
  intro x
  simp only [prod_apply]
  have h : (a x)^2 ≤ B^2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (ha x) 2
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))]

lemma prod_weight (e : ι → E) (a : T E) {B K ε : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (ha : ∀ x, ‖a x‖ ≤ B) (hd : ∀ i x, ‖D (e i) a x‖ ≤ K) (f : T E) :
    weight e ε (prod a f) ≤ B * weight e ε f +
      ε * (Fintype.card ι : ℝ) * K * ‖embed f‖ := by
  have h (i : ι) : ‖embed (D (e i) (prod a f))‖ ≤ K * ‖embed f‖ + B * ‖embed (D (e i) f)‖ := by
    rw [leibniz,map_add]
    exact (norm_add_le _ _).trans (add_le_add (prod_le _ hK (hd i) f) (prod_le _ hB ha _))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at z
  unfold weight
  exact (add_le_add (prod_le _ hB ha f) (mul_le_mul_of_nonneg_left z hε)).trans_eq (by ring)

lemma hess_weight (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i j : ι) (f : T E) :
    weight e ε (D (e i) (D (e j) f)) ≤ weight e ε (Q e f) := by
  refine add_le_add (hess_le e i j f) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) ?_) hε)
  intro k _
  rw [commute (e k) (e i),commute (e k) (e j),←Q_commute]
  exact hess_le _ _ _ _

lemma basic_weight (e : ι → E) (i : ι) (f : T E) :
    weight e 1 (D (e i) f) ≤ (1 + (Fintype.card ι : ℝ)) * ‖embed (Q e f)‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hess_le e j i f)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [weight,one_mul,add_mul,one_mul]
  exact add_le_add (grad_le _ _ _) h

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def perturb (e : ι → E) (a : ι → ι → T E) : T E →ₗ[ℝ] T E :=
  ∑ i, ∑ j, (D (e i)).comp ((prod (a i j)).comp (D (e j)))

def P (e : ι → E) (a : ι → ι → T E) : T E →ₗ[ℝ] T E :=
  Q e + perturb e a

lemma perturb_apply (e : ι → E) (a : ι → ι → T E) (f : T E) :
    perturb e a f = ∑ i, ∑ j, D (e i) (prod (a i j) (D (e j) f)) := by
  simp only [perturb,LinearMap.sum_apply,LinearMap.comp_apply]

lemma uniform_const {R : ι → ℝ → Prop} (ex : ∀ i, ∃ c : ℝ, R i c)
    (mono : ∀ i c d, R i c → c ≤ d → R i d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, R i C := by
  choose c hc using ex
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun i => mono i _ _ (hc i)
    ((hb (mem_range_self i)).trans (le_max_right _ _))⟩

lemma deriv_bounds (e : ι → E) (a : ι → ι → T E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j k x, ‖D (e k) (a i j) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := uniform_const (ι := ι × ι × ι)
    (R := fun p c => ∀ x, ‖D (e p.2.2) (a p.1 p.2.1) x‖ ≤ c)
    (fun p => (smooth _).continuous.bounded_above_of_compact_support
      (D (e p.2.2) (a p.1 p.2.1)).hasCompactSupport)
    (fun _ _ _ h hd x => (h x).trans hd)
  exact ⟨K,hK,fun i j k x => h (i,j,k) x⟩

def controls (e : ι → E) (L : T E →ₗ[ℝ] ℝ) (ε M : ℝ) : Prop :=
  ∀ i f, |L (D (e i) f)| ≤ M * weight e ε f

lemma contribution (e : ι → E) (a : ι → ι → T E) (L : T E →ₗ[ℝ] ℝ)
    {B K ε M : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (ha : ∀ i j x, ‖a i j x‖ ≤ B) (hd : ∀ i j k x, ‖D (e k) (a i j) x‖ ≤ K)
    (he : ε * (Fintype.card ι : ℝ) * K ≤ B)
    (small : (Fintype.card ι : ℝ) ^ 2 * (2 * B) ≤ 1/2)
    (old : controls e L ε M) (k : ι) (f : T E) :
    |L (perturb e a (D (e k) f))| ≤ M/2 * weight e ε (Q e f) := by
  let W := weight e ε (Q e f)
  have hW := weight_nonneg e hε (Q e f)
  have hb (i j : ι) : weight e ε (prod (a i j) (D (e j) (D (e k) f))) ≤ 2 * B * W := by
    have z := hess_weight e hε j k f
    have z' := (weight_base e hε _).trans z
    refine (prod_weight e (a i j) hB hK hε (ha i j) (hd i j) _).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left z hB)
      (mul_le_mul he z' (norm_nonneg _) hB)).trans_eq (by dsimp [W];ring)
  rw [perturb_apply,map_sum]
  have row (i : ι) : |L (∑ j, D (e i) (prod (a i j) (D (e j) (D (e k) f))))| ≤
      ∑ _j : ι, M * (2 * B * W) := by
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    exact fun j _ => (old i _).trans (mul_le_mul_of_nonneg_left (hb i j) hM)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => row i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [W]
  nlinarith only [mul_le_mul_of_nonneg_right small (mul_nonneg hM hW)]

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def LBound (L : T E →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f, |L f| ≤ A * ‖embed f‖

def weakBound (e : ι → E) (L : T E →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f, |L f| ≤ A * weight e 1 f

lemma absorb (e : ι → E) (L : T E →ₗ[ℝ] ℝ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hl : LBound L)
    (step : ∀ M, 0 ≤ M → controls e L ε M → controls e L ε (C+M/2)) :
    controls e L ε (2*C) := by
  let S := {M : ℝ | 0 ≤ M ∧ controls e L ε M}
  obtain ⟨A,hA,h⟩ := hl
  have ha : A/ε ∈ S := by
    refine ⟨by positivity,fun i f => (h _).trans ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_assoc,mul_comm _ ε]
    exact mul_le_mul_of_nonneg_left (weight_grad e hε.le i f) hA
  have ne : S.Nonempty := ⟨_,ha⟩
  have low : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hM : 0 ≤ sInf S := le_csInf ne (fun _ h => h.1)
  have best : controls e L ε (sInf S) := by
    intro i f
    rcases (weight_nonneg e hε.le f).eq_or_lt with he | hw
    · simpa [←he] using ha.2 i f
    · apply (div_le_iff₀ hw).mp
      exact le_csInf ne (fun _ h => (div_le_iff₀ hw).mpr (h.2 i f))
  have z : sInf S ≤ C+sInf S/2 := csInf_le low ⟨by positivity,step _ hM best⟩
  exact fun i f => (best i f).trans
    (mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg e hε.le f))

lemma improve (e : ι → E) (a : ι → ι → T E) (L : T E →ₗ[ℝ] ℝ)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (rhs : ∀ f, |L (P e a f)| ≤ A * weight e 1 f)
    {M : ℝ} (hM : 0 ≤ M) (old : controls e L ε M)
    (est : ∀ i f, |L (perturb e a (D (e i) f))| ≤ M/2 * weight e ε (Q e f)) :
    controls e L ε (A*(1+Fintype.card ι)+M/2) := by
  intro i f
  refine lift_estimate e (L.comp (D (e i))) hε (by positivity) hM (old i) ?_ f
  intro g
  rw [LinearMap.comp_apply,←Q_commute]
  have z : Q e (D (e i) g) = P e a (D (e i) g) - perturb e a (D (e i) g) :=
    (add_sub_cancel_right _ _).symm
  rw [z,map_sub,add_mul]
  refine (abs_sub _ _).trans (add_le_add ((rhs _).trans ?_) (est i g))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((basic_weight e i g).trans
    (mul_le_mul_of_nonneg_left (weight_base e hε _) (by positivity))) hA

theorem gain (e : ι → E) (a : ι → ι → T E)
    {B : ℝ} (hB : 0 < B) (ha : ∀ i j x, ‖a i j x‖ ≤ B)
    (small : (Fintype.card ι : ℝ) ^ 2 * (2 * B) ≤ 1/2)
    (L : T E →ₗ[ℝ] ℝ) (hl : LBound L) (hr : weakBound e (L.comp (P e a))) (i : ι) :
    LBound (L.comp (D (e i))) := by
  obtain ⟨A,hA,rhs⟩ := hr
  obtain ⟨K,hK,hd⟩ := deriv_bounds e a
  let C := A*(1+(Fintype.card ι : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, controls e L ε (2*C) := by
    have ht : Tendsto (fun ε : ℝ => ε * (Fintype.card ι : ℝ) * K) (𝓝[>] 0) (𝓝 0) := by
      have p : Continuous (fun ε : ℝ => ε * (Fintype.card ι : ℝ) * K) := by fun_prop
      simpa using (p.continuousAt.tendsto (x := 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hB)] with ε hε h
    exact absorb e L hε hC hl (fun M hM old =>
      improve e a L hA (le_of_lt hε) rhs hM old
        (contribution e a L hB.le hK (le_of_lt hε) hM ha hd h.le small old))
  refine ⟨2*C,by positivity,fun f => ?_⟩
  have t : Tendsto (fun ε : ℝ => 2*C * weight e ε f) (𝓝[>] 0) (𝓝 (2*C * ‖embed f‖)) := by
    have h : Continuous (fun ε : ℝ => 2*C * weight e ε f) := by unfold weight; fun_prop
    simpa [weight] using (h.continuousAt.tendsto (x := 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto t (ev.mono (fun _ h => h i f))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

abbrev DualTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := T E →ₗ[ℝ] ℝ

inductive Step (e : ι → E) (S : DualTest E → Prop) : DualTest E → Prop
| zero : Step e S 0
| atom {L} : S L → Step e S L
| grad (i : ι) {L} : S L → Step e S (L.comp (D (e i)))
| add {L G} : Step e S L → Step e S G → Step e S (L + G)
| sub {L G} : Step e S L → Step e S G → Step e S (L - G)

def Multipliers (S : DualTest E → Prop) : Prop :=
  ∀ L, S L → ∀ b : T E, S (L.comp (prod b))

def System (e : ι → E) (a : ι → ι → T E) (S : DualTest E → Prop) : Prop :=
  ∀ L, S L → Step e S (L.comp (P e a))

variable {e : ι → E} {a : ι → ι → T E} {S : DualTest E → Prop}

lemma Step.sum {J : Type} (s : Finset J) {L : J → DualTest E}
    (h : ∀ j, Step e S (L j)) : Step e S (∑ j ∈ s, L j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Step.zero (e := e) (S := S))
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (h j).add ih

lemma mult_step (mul : Multipliers S) : Multipliers (Step e S) := by
  intro L h b
  induction h with
  | zero => exact Step.zero
  | atom h => exact Step.atom (mul _ h b)
  | grad i h =>
    rename_i L
    have hz : (L.comp (D (e i))).comp (prod b) =
        L.comp (prod (D (e i) b)) + (L.comp (prod b)).comp (D (e i)) := by
      ext f
      simp only [LinearMap.comp_apply,leibniz,map_add,LinearMap.add_apply]
    rw [hz]
    exact (Step.atom (mul _ h _)).add (Step.grad i (mul _ h _))
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

lemma commute_P (v : E) (e : ι → E) (a : ι → ι → T E) (f : T E) :
    D v (P e a f) = P e a (D v f) + perturb e (fun i j => D v (a i j)) f := by
  simp only [P, LinearMap.add_apply, perturb_apply,map_add,map_sum,← Q_commute]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [commute v (e i),leibniz,map_add,commute v (e j),add_comm]

lemma pert_step (mul : Multipliers S) (b : ι → ι → T E) (L : DualTest E) (h : S L) :
    Step e (Step e S) (L.comp (perturb e b)) := by
  have z : L.comp (perturb e b) =
      ∑ i, ∑ j, (((L.comp (D (e i))).comp (prod (b i j))).comp (D (e j))) := by
    ext f
    simp only [LinearMap.comp_apply,perturb_apply,map_sum,LinearMap.sum_apply]
  rw [z]
  exact Step.sum _ (fun i => Step.sum _ (fun j =>
    Step.grad j (mult_step mul _ (Step.grad i h) (b i j))))

lemma system_step (mul : Multipliers S) (sys : System e a S) : System e a (Step e S) := by
  intro L h
  induction h with
  | zero => exact Step.zero
  | atom h => exact Step.atom (sys _ h)
  | grad i h =>
    rename_i L
    have z : (L.comp (D (e i))).comp (P e a) =
        (L.comp (P e a)).comp (D (e i)) +
          L.comp (perturb e (fun j k => D (e i) (a j k))) := by
      ext f
      simp only [LinearMap.comp_apply,commute_P,map_add,LinearMap.add_apply]
    rw [z]
    exact (Step.grad i (sys _ h)).add (pert_step mul _ _ h)
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {e : ι → E} {a : ι → ι → T E} {S : DualTest E → Prop}

def boundedBy (w : T E → ℝ) (L : DualTest E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f, |L f| ≤ C * w f

lemma boundedBy.zero (w : T E → ℝ) : boundedBy w 0 :=
  ⟨0,le_rfl,by simp⟩

lemma boundedBy.add {w : T E → ℝ} {L G : DualTest E}
    (h : boundedBy w L) (j : boundedBy w G) : boundedBy w (L+G) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨K,hK,v⟩ := j
  exact ⟨C+K,add_nonneg hC hK,fun f =>
    (abs_add_le _ _).trans ((add_le_add (u f) (v f)).trans_eq (add_mul _ _ _).symm)⟩

lemma boundedBy.sub {w : T E → ℝ} {L G : DualTest E}
    (h : boundedBy w L) (j : boundedBy w G) : boundedBy w (L-G) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨K,hK,v⟩ := j
  exact ⟨C+K,add_nonneg hC hK,fun f =>
    (abs_sub _ _).trans ((add_le_add (u f) (v f)).trans_eq (add_mul _ _ _).symm)⟩

lemma step_weak (hl : ∀ L, S L → LBound L) (G : DualTest E) (h : Step e S G) :
    weakBound e G := by
  change boundedBy (weight e 1) G
  induction h with
  | zero => exact boundedBy.zero _
  | atom h =>
    obtain ⟨C,hC,g⟩ := hl _ h
    exact ⟨C,hC,fun f => (g _).trans
      (mul_le_mul_of_nonneg_left (weight_base e zero_le_one f) hC)⟩
  | grad i h =>
    obtain ⟨C,hC,g⟩ := hl _ h
    exact ⟨C,hC,fun f => (g _).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using weight_grad e zero_le_one i f) hC)⟩
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

def Small (a : ι → ι → T E) : Prop :=
  ∃ B : ℝ, 0 < B ∧ (∀ i j x, ‖a i j x‖ ≤ B) ∧ (Fintype.card ι : ℝ)^2 * (2*B) ≤ 1/2

lemma step_bound (ha : Small a) (sys : System e a S)
    (hl : ∀ L, S L → LBound L) (G : DualTest E) (h : Step e S G) : LBound G := by
  change boundedBy (fun f => ‖embed f‖) G
  induction h with
  | zero => exact boundedBy.zero _
  | atom h => exact hl _ h
  | grad i h =>
    obtain ⟨B,hB,hb,small⟩ := ha
    exact gain e a hB hb small _ (hl _ h) (step_weak hl _ (sys _ h)) i
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

lemma step_Q (e : ι → E) {L : DualTest E} (h : S L) :
    Step e (Step e S) (L.comp (Q e)) := by
  have z : L.comp (Q e) = L - ∑ i, (L.comp (D (e i))).comp (D (e i)) := by
    ext f
    simp only [LinearMap.comp_apply,Q_apply,LinearMap.sub_apply,LinearMap.sum_apply,map_sum,map_sub]
  rw [z]
  exact (Step.atom (Step.atom h)).sub (Step.sum _ (fun i => Step.grad i (Step.grad i h)))

def Elliptic (e : ι → E) (a : ι → ι → T E) (L : DualTest E) : Prop :=
  Small a ∧ ∃ S, Multipliers S ∧ System e a S ∧ (∀ G, S G → LBound G) ∧ S L

lemma Elliptic.bound {L : DualTest E} (h : Elliptic e a L) : LBound L := by
  obtain ⟨_,_,_,_,hl,h⟩ := h
  exact hl _ h

lemma Elliptic.derive {L : DualTest E} (h : Elliptic e a L) (i : ι) :
    Elliptic e a (L.comp (D (e i))) := by
  obtain ⟨ha,S,m,s,hb,u⟩ := h
  exact ⟨ha,Step e S,mult_step m,system_step m s,step_bound ha s hb,Step.grad i u⟩

lemma Elliptic.iterate {L : DualTest E} (h : Elliptic e a L) :
    Elliptic e a (L.comp (Q e)) := by
  obtain ⟨ha,S,m,s,hb,u⟩ := h
  have t := system_step m s
  exact ⟨ha,Step e (Step e S),mult_step (mult_step m),system_step (mult_step m) t,
    step_bound ha t (step_bound ha s hb),step_Q e u⟩

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma approx_dual (A : V →ₗ[ℝ] H) (L : V →ₗ[ℝ] ℝ)
    {C : ℝ} (h : ∀ f, |L f| ≤ C * ‖A f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V, ∀ f, |L f - ⟪A u,A f⟫_ℝ| ≤ ε * ‖A f‖ := by
  let J := fun f => 2 * L f - ‖A f‖^2
  have hb : BddAbove (range J) := by
    refine ⟨C^2,?_⟩
    rintro _ ⟨f,rfl⟩
    change 2 * L f - ‖A f‖^2 ≤ C^2
    nlinarith [(le_abs_self _).trans (h f),sq_nonneg (C - ‖A f‖)]
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (range_nonempty J)
    (sub_lt_self (sSup (range J)) (sq_pos_of_pos hε))
  refine ⟨u,fun f => ?_⟩
  by_cases hz : A f = 0
  · have p : |L f| ≤ 0 := by simpa [hz] using h f
    simpa [hz] using p
  let r := L f - ⟪A u,A f⟫_ℝ
  let t := r / ‖A f‖^2
  have ht : t * ‖A f‖^2 = r := div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hs : J (u + t • f) ≤ sSup (range J) := le_csSup hb (mem_range_self (u+t • f))
  dsimp only [J] at hu hs
  rw [map_add,map_smul,smul_eq_mul,map_add,map_smul,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  have p : 2 * t * r - t^2 * ‖A f‖^2 ≤ ε^2 := by
    dsimp only [r]
    linarith only [hu,hs]
  have p' : t * r ≤ ε^2 := by linarith only [p,congrArg (fun a => t*a) ht]
  apply le_of_sq_le_sq _ (mul_nonneg hε.le (norm_nonneg _))
  rw [sq_abs,mul_pow]
  change r^2 ≤ _
  calc
    r^2 = t * r * ‖A f‖^2 := by rw [mul_right_comm,ht,sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right p' (sq_nonneg _)

lemma Regular.compQ {p : Seminorm ℝ (T E)} (hp : Regular p) (e : ι → E) :
    Regular (p.comp (Q e)) where
  isometry a f := by simp only [Seminorm.comp_apply,Q_shift,hp.isometry]
  limit v f := by
    have c (t : ℝ) : Q e (err v t f) = err v t (Q e f) := by
      simp only [err_apply,map_sub,map_add,map_smul,Q_shift,Q_commute]
    simp only [Seminorm.comp_apply,c]
    exact hp.limit v _

def powers (e : ι → E) : ℕ → T E →ₗ[ℝ] T E
  | 0 => LinearMap.id
  | m+1 => (Q e).comp (powers e m)

lemma powers_last (e : ι → E) (m : ℕ) (f : T E) : powers e m (Q e f) = powers e (m+1) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Q e (powers e m (Q e f)) = Q e (powers e (m+1) f)
    rw [ih]

lemma dense_powers {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q)
    (e : ι → E) (m : ℕ) (L : DualTest E) (hl : ∀ f, |L f| ≤ p f)
    (im : ∀ f, |L (powers e m f)| ≤ q (powers e m f)) (g : T E) : |L g| ≤ q g := by
  induction m generalizing p q L g with
  | zero => exact im g
  | succ m ih =>
    exact dense_estimate hp hq L hl e (fun f =>
      ih (hp.compQ e) (hq.compQ e) (L.comp (Q e)) (fun a => hl _) im f) g

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {e : ι → E} {a : ι → ι → T E} {L : DualTest E} {m : ℕ} {ε : ℝ} {u : T E}

lemma Elliptic.power (h : Elliptic e a L) (k : ℕ) : Elliptic e a (L.comp (powers e k)) := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih => exact ih h.iterate

lemma symmetry (e : ι → E) (f g : T E) :
    ⟪embed (Q e f), embed g⟫_ℝ = ⟪embed f,embed (Q e g)⟫_ℝ := by
  rw [real_inner_comm,energy,energy,real_inner_comm (embed f) (embed g)]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)

def against (u : T E) : DualTest E where
  toFun f := ⟪embed u,embed f⟫_ℝ
  map_add' f g := by rw [map_add,inner_add_right]
  map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl

def Approximates (L : DualTest E) (u : T E) (ε : ℝ) : Prop :=
  ∀ f, |L f - ⟪embed u,embed f⟫_ℝ| ≤ ε * ‖embed f‖

lemma approx_extend (h : LBound L) (e : ι → E) (m : ℕ) (hε : 0 ≤ ε)
    (im : ∀ f, |L (powers e m f) - ⟪embed u,embed (powers e m f)⟫_ℝ| ≤
      ε * ‖embed (powers e m f)‖) : Approximates L u ε := by
  obtain ⟨C,hC,hb⟩ := h
  let p := wnorm e 0 (C+‖embed u‖)
  let q := wnorm e 0 ε
  have p0 (f : T E) : p f = (C+‖embed u‖)*‖embed f‖ := by
    simp [p,wnorm_apply e le_rfl (add_nonneg hC (norm_nonneg _)),weight]
  have q0 (f : T E) : q f = ε * ‖embed f‖ := by
    simp [q,wnorm_apply e le_rfl hε,weight]
  have old (f : T E) : |(L-against u) f| ≤ p f := by
    rw [p0,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hb f) (abs_real_inner_le_norm (embed u) (embed f)))
  have patch (f : T E) : |(L-against u) (powers e m f)| ≤ q (powers e m f) := by
    rw [q0]
    exact im f
  intro f
  rw [←q0]
  exact dense_powers (weight_reg e le_rfl (add_nonneg hC (norm_nonneg _)))
    (weight_reg e le_rfl hε) e m (L-against u) old patch f

lemma approx_exists (h : LBound L) (e : ι → E) (m : ℕ) (hε : 0 < ε) :
    ∃ f, Approximates L (powers e m f) ε := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨u,hu⟩ := approx_dual (embed.comp (powers e m)) (L.comp (powers e m))
    (C := C) (fun f => hb _) hε
  exact ⟨u,approx_extend ⟨C,hC,hb⟩ e m hε.le hu⟩

lemma approx_lower (h : LBound L) (e : ι → E) (hε : 0 ≤ ε)
    (high : Approximates (L.comp (Q e)) (Q e u) ε) : Approximates L u ε := by
  apply approx_extend h e 1 hε
  intro f
  change |L (Q e f) - ⟪embed u,embed (Q e f)⟫_ℝ| ≤ ε * ‖embed (Q e f)‖
  rw [← symmetry]
  exact (high f).trans (mul_le_mul_of_nonneg_left (base_le e f) hε)

lemma approx_all (h : Elliptic e a L) (m : ℕ) (hε : 0 < ε) :
    ∃ f, ∀ k ≤ m, Approximates (L.comp (powers e k)) (powers e k f) ε := by
  obtain ⟨u,hu⟩ := approx_exists (h.power m).bound e m hε
  refine ⟨u,?_⟩
  intro k hk
  induction m, hk using Nat.le_induction with
  | base => exact hu
  | succ m _ ih =>
    apply ih
    apply approx_lower (h.power m).bound e hε.le
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,powers_last]
    exact hu f

lemma approx_dist {v : T E} {δ : ℝ} (hu : Approximates L u ε) (hv : Approximates L v δ) (hp : 0 ≤ ε+δ) :
    ‖embed (u-v)‖ ≤ ε+δ := by
  have h := (abs_sub _ _).trans (add_le_add (hv (u-v)) (hu (u-v)))
  rw [sub_sub_sub_cancel_left,←inner_sub_left,←map_sub,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),←add_mul,add_comm δ] at h
  rcases (norm_nonneg (embed (u-v))).eq_or_lt with p | p
  · exact p ▸ hp
  · rw [sq] at h
    exact le_of_mul_le_mul_right h p

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma D_power (v : E) (e : ι → E) (k : ℕ) (f : T E) :
    D v (powers e k f) = powers e k (D v f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D v (Q e (powers e k f)) = Q e (powers e k (D v f))
    rw [←Q_commute,ih]

lemma int_test (f : T E) : Integrable f :=
  (smooth f).continuous.integrable_of_hasCompactSupport f.hasCompactSupport

def squares (e : ι → E) : List ι → T E → T E
  | [], f => prod f f
  | i::l, f => squares e l f + squares e l (D (e i) f)

lemma square_integral (e : ι → E) (l : List ι) (f : T E) :
    ∫ x, squares e l f x ≤ 2^l.length * ‖embed (powers e l.length f)‖^2 := by
  induction l generalizing f with
  | nil =>
    change ∫ x, f x * f x ≤ (2:ℝ)^0 * ‖embed f‖^2
    rw [←inner_test,real_inner_self_eq_norm_sq,pow_zero,one_mul]
  | cons i l ih =>
    simp only [squares, List.length_cons,add_apply]
    rw [integral_add (int_test _) (int_test _)]
    have a := ih f
    have b := ih (D (e i) f)
    rw [←D_power] at b
    have h₁ := a.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (base_le e (powers e l.length f)) 2) (by positivity))
    have h₂ := b.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (grad_le e i (powers e l.length f)) 2) (by positivity))
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [pow_succ,powers,LinearMap.comp_apply]
    ring

lemma line_sobolev (f g : T ℝ) (h : ∀ s, HasDerivAt f (g s) s) (t : ℝ) :
    f t * f t ≤ ∫ s, f s * f s + g s * g s := by
  let F := prod f f
  have k : ContDiff ℝ 1 F := (smooth F).of_le (by decide)
  have d : deriv F = fun s => g s * f s + f s * g s :=
    funext (fun s => ((h s).mul (h s)).deriv)
  have p := HasCompactSupport.integral_Ioi_deriv_eq k F.hasCompactSupport t
  rw [d,← neg_eq_iff_eq_neg,←integral_neg] at p
  have m := (prod_int f f).add (prod_int g g)
  calc
    f t * f t = ∫ s in Ioi t, -(g s * f s + f s * g s) := p.symm
    _ ≤ ∫ s in Ioi t, f s * f s + g s * g s := by
      apply integral_mono ((prod_int g f).add (prod_int f g)).neg.integrableOn m.integrableOn
      intro x
      change -(g x * f x + f x * g x) ≤ f x * f x + g x * g x
      nlinarith [sq_nonneg (f x + g x)]
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun x => by
        change 0 ≤ f x * f x + g x * g x
        nlinarith [sq_nonneg (f x),sq_nonneg (g x)])) m

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

abbrev Rn (n : ℕ) := Fin n → ℝ
def axis {n : ℕ} (i : Fin n) : Rn n := Pi.single i (1 : ℝ)
def order : (n : ℕ) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (order n).map Fin.succ

lemma length_order (n : ℕ) : (order n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [order,ih]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def pull (A : F →L[ℝ] E) (hi : Injective A) (b : E) (f : T E) : T F :=
  ⟨fun x => f (A x + b),(smooth f).comp (A.contDiff.add contDiff_const),
    (shift b f).hasCompactSupport.comp_isClosedEmbedding
      (LinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.mpr (show Injective A.toLinearMap from hi))),
    Set.subset_univ _⟩

lemma pull_D (A : F →L[ℝ] E) (hi : Injective A) (b : E) (v : F) (f : T E) :
    D v (pull A hi b f) = pull A hi b (D (A v) f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply]
  have h := (diff f (A x + b)).hasFDerivAt.comp x (A.hasFDerivAt.add_const b)
  change fderiv ℝ (f ∘ fun y => A y + b) x v = D (A v) f (A x+b)
  rw [h.fderiv,D_apply]
  rfl

variable {n : ℕ}

def pack (n : ℕ) : (ℝ × Rn n) ≃L[ℝ] Rn (n+1) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearEquiv

def headLin (n : ℕ) : ℝ →L[ℝ] Rn (n+1) :=
  (pack n).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ (Rn n))
def tailLin (n : ℕ) : Rn n →L[ℝ] Rn (n+1) :=
  (pack n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Rn n))

lemma head_inj (n : ℕ) : Injective (headLin n) :=
  fun _ _ h => congrArg Prod.fst ((pack n).injective h)

lemma tail_inj (n : ℕ) : Injective (tailLin n) :=
  fun _ _ h => congrArg Prod.snd ((pack n).injective h)

lemma pack_eq (t : ℝ) (x : Rn n) : headLin n t + tailLin n x = pack n (t,x) := by
  change pack n (t,0) + pack n (0,x) = _
  rw [←map_add]
  simp

lemma head_one (n : ℕ) : headLin n 1 = axis 0 := by
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (1:ℝ) (0 : Rn n) = _
  funext i
  cases i using Fin.cases with
  | zero => simp [axis]
  | succ i => simp [axis]

lemma tail_axis (i : Fin n) : tailLin n (axis i) = axis i.succ := by
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (0:ℝ) (axis i) = _
  funext j
  cases j using Fin.cases with
  | zero => simp [axis]
  | succ j => simp [axis,Pi.single_apply]

def row (t : ℝ) (f : T (Rn (n+1))) : T (Rn n) :=
  pull _ (tail_inj n) (headLin n t) f

def col (x : Rn n) (f : T (Rn (n+1))) : T ℝ :=
  pull _ (head_inj n) (tailLin n x) f

lemma row_val (t : ℝ) (f : T (Rn (n+1))) (x : Rn n) : row t f x = f (pack n (t,x)) := by
  change f (tailLin n x + headLin n t) = _
  rw [add_comm (tailLin n x),pack_eq]

lemma col_val (x : Rn n) (f : T (Rn (n+1))) (t : ℝ) : col x f t = f (pack n (t,x)) := by
  change f (headLin n t + tailLin n x) = _
  rw [pack_eq]

lemma row_squares (t : ℝ) (f : T (Rn (n+1))) (l : List (Fin n)) (x : Rn n) :
    squares axis l (row t f) x = squares axis (l.map Fin.succ) f (pack n (t,x)) := by
  induction l generalizing f with
  | nil => simp [squares,row_val]
  | cons i l ih =>
    have h : D (axis i) (row t f) = row t (D (axis i.succ) f) := by
      simp only [row,pull_D,tail_axis]
    simp only [squares,List.map_cons,add_apply,h,ih]

lemma col_deriv (x : Rn n) (f : T (Rn (n+1))) (s : ℝ) :
    HasDerivAt (col x f) (col x (D (axis 0) f) s) s := by
  have h : D 1 (col x f) = col x (D (axis 0) f) := by
    simp only [col,pull_D,head_one]
  rw [←h,D_apply]
  exact (diff _ _).hasFDerivAt.hasDerivAt

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

lemma pack_pres (n : ℕ) : MeasurePreserving (pack n)
    ((volume : Measure ℝ).prod (volume : Measure (Rn n))) volume := by
  have q : ⇑(pack n) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
    funext x
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    rfl
  rw [q]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

lemma columns (f : T (Rn (n+1))) (x : Rn n) (t : ℝ) :
    f (pack n (t,x)) * f (pack n (t,x)) ≤
      ∫ s, f (pack n (s,x))*f (pack n (s,x)) +
        D (axis 0) f (pack n (s,x)) * D (axis 0) f (pack n (s,x)) := by
  simpa only [col_val] using line_sobolev _ _ (col_deriv x f) t

lemma sobolev_square (f : T (Rn n)) (x : Rn n) :
    f x * f x ≤ ∫ y, squares axis (order n) f y := by
  induction n with
  | zero =>
    rw [volume_pi,Measure.pi_of_empty _ x,integral_dirac]
    exact le_rfl
  | succ n ih =>
    obtain ⟨⟨t,z⟩,rfl⟩ := (pack n).surjective x
    let S := squares axis (order (n+1)) f
    have h := int_test S
    have k := ((pack_pres n).integrable_comp h.aestronglyMeasurable).mpr h
    have p := (pack_pres n).integral_comp (pack n).toHomeomorph.measurableEmbedding S
    change f (pack n (t,z))*f (pack n (t,z)) ≤ ∫ y, S y
    rw [←p]
    refine (columns f z t).trans ?_
    rw [integral_prod (fun p => S (pack n p)) k]
    have a := prod_int (col z f) (col z f)
    have b := prod_int (col z (D (axis 0) f)) (col z (D (axis 0) f))
    simp only [col_val] at a b
    apply integral_mono (a.add b) k.integral_prod_left
    intro s
    have c := add_le_add (ih (row s f) z) (ih (row s (D (axis 0) f)) z)
    rw [←integral_add (int_test _) (int_test _)] at c
    simp only [row_val,row_squares] at c
    exact c

theorem sup_bound (f : T (Rn n)) (x : Rn n) :
    ‖f x‖ ≤ (2:ℝ)^n * ‖embed (powers axis n f)‖ := by
  have h := (sobolev_square f x).trans (square_integral axis (order n) f)
  rw [length_order,←sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _))

end
end LocalResolvent

end

end

section

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

def Good (u : ℕ → T (Rn n)) : Prop :=
  ∀ k : ℕ, CauchySeq (fun j => embed (powers axis k (u j)))

def eps (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

lemma eps_pos (j : ℕ) : 0 < eps j := by unfold eps;positivity

lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximate {a : Fin n → Fin n → T (Rn n)} {L : DualTest (Rn n)}
    (h : Elliptic axis a L) :
    ∃ u : ℕ → T (Rn n), Good u ∧ ∀ j, Approximates L (u j) (eps j) := by
  choose u hu using fun m => approx_all h m (eps_pos m)
  refine ⟨u,?_,fun j => hu j 0 (Nat.zero_le _)⟩
  intro k
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eps_lim.eventually
    (gt_mem_nhds (half_pos hε)))
  refine ⟨max k N,?_⟩
  intro i hi j hj
  have pi := hu i k ((le_max_left _ _).trans hi)
  have pj := hu j k ((le_max_left _ _).trans hj)
  rw [dist_eq_norm,←map_sub]
  exact (approx_dist pi pj (add_nonneg (eps_pos i).le (eps_pos j).le)).trans_lt
    (by linarith [hN i ((le_max_right _ _).trans hi),hN j ((le_max_right _ _).trans hj)])

variable {u : ℕ → T (Rn n)}

lemma Good.derive (h : Good u) (i : Fin n) : Good (fun j => D (axis i) (u j)) := by
  intro k
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h (k+1)) ε hε
  refine ⟨N,fun r hr s hs => ?_⟩
  have p := hN r hr s hs
  rw [dist_eq_norm,←map_sub,←map_sub,powers,LinearMap.comp_apply] at p
  rw [dist_eq_norm,←map_sub,←map_sub,←map_sub,←D_power]
  exact (grad_le _ _ _).trans_lt p

lemma Good.uniform (h : Good u) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r ≥ N, ∀ s ≥ N, ∀ x, dist (u r x) (u s x) < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h n) (ε/2^n) (by positivity)
  refine ⟨N,fun r hr s hs x => ?_⟩
  have p := hN r hr s hs
  rw [dist_eq_norm,←map_sub,←map_sub] at p
  rw [dist_eq_norm]
  exact (sup_bound (u r - u s) x).trans_lt
    (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp p)

lemma Good.converges (h : Good u) :
    ∃ f : Rn n → ℝ, TendstoUniformly (fun j => ⇑(u j)) f atTop := by
  have hc (x : Rn n) : CauchySeq (fun j => u j x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h.uniform ε hε
    exact ⟨N,fun r hr s hs => hN r hr s hs x⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨f, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := h.uniform (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with r hr
  intro x
  have z := (hf x).dist (tendsto_const_nhds (x := u r x))
  exact lt_of_le_of_lt (le_of_tendsto z
    ((eventually_ge_atTop N).mono (fun s hs => (hN s hs r hr x).le))) (half_lt_self hε)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ} {u : ℕ → T (Rn n)} {f : Rn n → ℝ}

def rebuild (n : ℕ) : Rn n →L[ℝ] (Rn n →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun v := ∑ i, v i • (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ)
    map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c v := by simp [Finset.smul_sum,smul_smul] }

lemma basis_directions (v : Rn n) : ∑ i, v i • axis i = v := by
  funext j
  simp [Finset.sum_apply,axis,Pi.single_apply]

lemma rebuild_D (w : T (Rn n)) (x : Rn n) :
    rebuild n (fun i => D (axis i) w x) = fderiv ℝ w x := by
  ext v
  change (∑ i, D (axis i) w x • (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ)) v = _
  have q := congrArg (fderiv ℝ w x) (basis_directions v)
  rw [map_sum] at q
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,D_apply,smul_eq_mul]
  simpa only [map_smul,smul_eq_mul,mul_comm] using q

lemma vector_uniform {g : Fin n → Rn n → ℝ}
    (h : ∀ i, TendstoUniformly (fun j => ⇑(D (axis i) (u j))) (g i) atTop) :
    TendstoUniformly (fun j x i => D (axis i) (u j) x) (fun x i => g i x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have p : ∀ᶠ j in atTop, ∀ i : Fin n, ∀ x, dist (g i x) (D (axis i) (u j) x) < ε :=
    eventually_all.mpr (fun i => Metric.tendstoUniformly_iff.mp (h i) ε hε)
  exact p.mono (fun j hj x => (dist_pi_lt_iff hε).mpr (fun i => hj i x))

lemma Good.smooth_limit (h : Good u) (hf : TendstoUniformly (fun j => ⇑(u j)) f atTop) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro m
  induction m generalizing u f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hf.continuous (Eventually.of_forall (fun j => (smooth (u j)).continuous)).frequently
  | succ m ih =>
    choose g hg using fun i => (h.derive i).converges
    have a := (rebuild n).uniformContinuous.comp_tendstoUniformly (vector_uniform hg)
    let G := fun x => rebuild n (fun i => g i x)
    have b : TendstoUniformly (fun j => fderiv ℝ (u j)) G atTop := by
      simpa only [Function.comp_def,rebuild_D,G] using a
    have p : ∀ x, HasFDerivAt f (G x) x :=
      hasFDerivAt_of_tendstoUniformly b (fun j x => (diff (u j) x).hasFDerivAt)
        hf.tendsto_at
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (p x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ f = G from funext fun x => (p x).fderiv]
    exact (rebuild n).contDiff.comp (contDiff_pi.mpr (fun i => ih (h.derive i) (hg i)))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

lemma against_limit {u : ℕ → T (Rn n)} {f : Rn n → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : TendstoUniformly (fun j => ⇑(u j)) f atTop)
    (g : T (Rn n)) :
    Tendsto (fun j => ⟪embed (u j),embed g⟫_ℝ) atTop (𝓝 (∫ x, f x * g x)) := by
  simp_rw [inner_test]
  have a : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul (smooth g).continuous).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f x * g x‖ + ‖g x‖)
  · exact Eventually.of_forall fun _ => (prod_int _ _).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp p 1 zero_lt_one] with j hj
    exact Eventually.of_forall (fun x => by
      have z := hj x
      rw [dist_eq_norm] at z
      refine (norm_le_norm_add_norm_sub (f x * g x) (u j x * g x)).trans
        (add_le_add le_rfl ?_)
      rw [←sub_mul,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) z.le)
  · exact a.norm.add (int_test g).norm
  · exact Eventually.of_forall fun x => (p.tendsto_at x).mul_const (g x)

/-- Smoothness of a weak scalar component in a system with a common divergence principal part. -/
theorem smooth_density {a : Fin n → Fin n → T (Rn n)} {L : DualTest (Rn n)}
    (h : Elliptic axis a L) :
    ∃ f : Rn n → ℝ, ContDiff ℝ ∞ f ∧ ∀ g : T (Rn n), L g = ∫ x, f x * g x := by
  obtain ⟨u,hu,hap⟩ := approximate h
  obtain ⟨f,hf⟩ := hu.converges
  have df := hu.smooth_limit hf
  refine ⟨f,df,fun g => ?_⟩
  have t := ((tendsto_const_nhds (x := L g)).sub (against_limit df hf g)).abs
  have p := eps_lim.mul_const ‖embed g‖
  have q := le_of_tendsto_of_tendsto t p (Eventually.of_forall (fun j => hap j g))
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at q
  exact q

end
end LocalResolvent

end

section

section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def mass (u : E → ℝ) (h : MemLp u 2 (volume : Measure E)) : DualTest E where
  toFun f := ⟪h.toLp u,embed f⟫_ℝ
  map_add' f g := by rw [map_add,inner_add_right]
  map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl

lemma mass_apply {u : E → ℝ} (h : MemLp u 2 (volume : Measure E)) (f : T E) :
    mass u h f = ∫ x, u x * f x := by
  change ⟪h.toLp u,embed f⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(embed f) =ᵐ[volume] f := (test_mem f).coeFn_toLp
  filter_upwards [hf,h.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma mass_bound {u : E → ℝ} (h : MemLp u 2 (volume : Measure E)) :
    LBound (mass u h) :=
  ⟨‖h.toLp u‖,norm_nonneg _,fun f => abs_real_inner_le_norm _ (embed f)⟩

lemma against_bound (b : T E) : LBound (against b) :=
  ⟨‖embed b‖,norm_nonneg _,fun f => abs_real_inner_le_norm (embed b) (embed f)⟩

lemma product_assoc (a b c : T E) : prod a (prod b c) = prod (prod a b) c := by
  exact TestFunction.ext (fun x => (mul_assoc (a x) (b x) (c x)).symm)

lemma mult_against (b d : T E) : (against b).comp (prod d) = against (prod b d) := by
  ext f
  change ⟪embed b,embed (prod d f)⟫_ℝ = ⟪embed (prod b d),embed f⟫_ℝ
  simp only [inner_test,prod_apply,mul_assoc]

lemma transpose_P (e : ι → E) (a : ι → ι → T E) (b : T E) :
    (against b).comp (P e a) = against (P e (fun i j => a j i) b) := by
  ext f
  change ⟪embed b,embed (P e a f)⟫_ℝ =
    ⟪embed (P e (fun i j => a j i) b),embed f⟫_ℝ
  simp only [P,LinearMap.add_apply,perturb_apply,map_add,inner_add_left,inner_add_right,
    symmetry e b f,map_sum,inner_sum,sum_inner]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ibp, ←neg_inj, neg_neg, real_inner_comm (embed f) _, ibp,neg_neg]
  simp only [inner_test,prod_apply,mul_comm,mul_left_comm,mul_assoc]

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def Localized (S : DualTest E → Prop) (V : Set E)
    (L : DualTest E) : Prop :=
  (∃ b : T E, L = against b) ∨
  ∃ G, S G ∧ ∃ b : T E, tsupport ⇑b ⊆ V ∧ L = G.comp (prod b)

lemma D_sub (b : T E) (v : E) : tsupport ⇑(D v b) ⊆ tsupport ⇑b := by
  rw [show ⇑(D v b) = fun y => fderiv ℝ b y v from funext (D_apply _ _)]
  exact tsupport_fderiv_apply_subset ℝ v

lemma prod_sub (b d : T E) : tsupport ⇑(prod b d) ⊆ tsupport ⇑b :=
  tsupport_mul_subset_left (f := ⇑b) (g := ⇑d)

lemma localization_mult (S : DualTest E → Prop) (V : Set E) :
    Multipliers (Localized S V) := by
  intro L h d
  rcases h with ⟨b,rfl⟩ | ⟨G,hG,b,s,rfl⟩
  · exact Or.inl ⟨_,mult_against b d⟩
  · refine Or.inr ⟨G,hG,prod b d,(prod_sub _ _).trans s,?_⟩
    ext f
    exact congrArg G (product_assoc _ _ _)

lemma local_bound (S : DualTest E → Prop) (V : Set E) (h : ∀ L, S L → LBound L)
    (L : DualTest E) (hL : Localized S V L) : LBound L := by
  rcases hL with ⟨b,rfl⟩ | ⟨G,hG,b,s,rfl⟩
  · exact against_bound b
  obtain ⟨A,hA,bA⟩ := h _ hG
  obtain ⟨B,bB⟩ := (smooth b).continuous.bounded_above_of_compact_support b.hasCompactSupport
  have hB := (norm_nonneg _).trans (bB 0)
  refine ⟨A*B,mul_nonneg hA hB,fun f => ?_⟩
  rw [mul_assoc]
  exact (bA (prod b f)).trans (mul_le_mul_of_nonneg_left (prod_le b hB bB f) hA)

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

def bracket (L : DualTest E) (b : T E) :
    (T E →ₗ[ℝ] T E) →ₗ[ℝ] DualTest E where
  toFun H := L.comp (H.comp (prod b)) - (L.comp (prod b)).comp H
  map_add' H J := by
    ext f
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add]; abel
  map_smul' c H := by
    ext f
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,
      RingHom.id_apply,smul_sub]

lemma bracket_apply (L : DualTest E) (b : T E) (H : T E →ₗ[ℝ] T E) (f : T E) :
    bracket L b H f = L (H (prod b f)) - L (prod b (H f)) := rfl

lemma prod_swap (b f : T E) : prod b f = prod f b :=
  TestFunction.ext (fun _ => mul_comm _ _)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma bracket_term (e : ι → E) {S : DualTest E → Prop} {L : DualTest E} (h : S L)
    {b : T E} {V : Set E} (s : tsupport ⇑b ⊆ V) (i j : ι) (M : T E →ₗ[ℝ] T E)
    (p : ∀ u v, M (prod u v) = prod (M u) v)
    (d : ∀ u : T E, tsupport ⇑(M u) ⊆ tsupport ⇑u) :
    Step e (Localized S V) (bracket L b ((D (e i)).comp (M.comp (D (e j))))) := by
  have r (u v) : M (prod u v) = prod u (M v) := by
    rw [prod_swap u v,p,prod_swap (M v) u]
  let a := M (D (e j) b)
  let c := M (D (e i) b)
  have ca : tsupport ⇑a ⊆ V := (d _).trans ((D_sub _ _).trans s)
  have cc : tsupport ⇑c ⊆ V := (d _).trans ((D_sub _ _).trans s)
  have eq : bracket L b ((D (e i)).comp (M.comp (D (e j)))) =
      L.comp (prod (D (e i) a)) + (L.comp (prod a)).comp (D (e i)) +
        (L.comp (prod c)).comp (D (e j)) := by
    ext f
    simp only [bracket_apply,LinearMap.comp_apply,LinearMap.add_apply]
    rw [leibniz,map_add,p,r b,map_add,leibniz,leibniz,←r (D (e i) b),p]
    simp only [a,c,map_add]; abel
  rw [eq]
  exact ((Step.atom (S := Localized S V)
    (Or.inr ⟨L,h,_,(D_sub _ _).trans ca,rfl⟩)).add
      (Step.grad i (Or.inr ⟨L,h,_,ca,rfl⟩))).add (Step.grad j (Or.inr ⟨L,h,_,cc,rfl⟩))

lemma bracket_step (e : ι → E) (a : ι → ι → T E) {S : DualTest E → Prop}
    {L : DualTest E} (h : S L) {b : T E} {V : Set E} (s : tsupport ⇑b ⊆ V) :
    Step e (Localized S V) (bracket L b (P e a)) := by
  have z : bracket L b LinearMap.id = 0 := by ext f; exact sub_self _
  simp only [P,Q,perturb,map_add,map_sub,map_sum,z]
  refine (Step.zero.sub (Step.sum _ (fun i => ?_))).add
    (Step.sum _ (fun i => Step.sum _ (fun j => ?_)))
  · exact bracket_term e h s i i LinearMap.id (by intros;rfl) (fun _ => Subset.rfl)
  · exact bracket_term e h s i j (prod (a i j)) (product_assoc _) (fun u => by
      rw [prod_swap]; exact prod_sub _ _)

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma local_elliptic (e : ι → E) {a : ι → ι → T E} {S : DualTest E → Prop}
    {L : DualTest E} {V : Set E} (ha : Small a) (hl : ∀ G, S G → LBound G)
    (p : ∀ G, S G → ∀ b : T E, tsupport ⇑b ⊆ V →
      Step e (Localized S V) ((G.comp (P e a)).comp (prod b)))
    (h : S L) {b : T E} (s : tsupport ⇑b ⊆ V) :
    Elliptic e a (L.comp (prod b)) := by
  refine ⟨ha,Localized S V,localization_mult _ _,?_,local_bound _ _ hl,Or.inr ⟨L,h,b,s,rfl⟩⟩
  intro G hG
  rcases hG with ⟨c,rfl⟩ | ⟨G,hG,c,sc,rfl⟩
  · exact Step.atom (Or.inl ⟨_,transpose_P _ _ _⟩)
  have eq : (G.comp (prod c)).comp (P e a) =
      (G.comp (P e a)).comp (prod c) - bracket G c (P e a) := by
    ext f
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,bracket_apply,sub_sub_cancel]
  rw [eq]
  exact (p G hG c sc).sub (bracket_step e a hG sc)

lemma cutoff {V : Set E} (s : V ∈ 𝓝 0) :
    ∃ b : T E, tsupport ⇑b ⊆ V ∧ (∀ x, ‖b x‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝 (0:E), b x = 1 := by
  obtain ⟨f,hf,cf,df,_,f0⟩ := exists_contDiff_tsupport_subset (n:=⊤) s
  let b := fun x => Real.smoothTransition (2 * f x)
  have db : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul df)
  have sb : tsupport b ⊆ tsupport f := by
    refine closure_mono (fun x hx => ?_)
    by_contra h
    exact hx (by simp [b,notMem_support.mp h,Real.smoothTransition.zero])
  have cb : HasCompactSupport b := cf.of_isClosed_subset (isClosed_tsupport _) sb
  refine ⟨⟨b,db,cb,Set.subset_univ _⟩,sb.trans hf,fun x => ?_,?_⟩
  · change ‖Real.smoothTransition (2 * f x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have ev : ∀ᶠ x in 𝓝 (0:E), 1 < 2 * f x :=
      (isOpen_lt continuous_const (continuous_const.mul df.continuous)).eventually_mem (by
        change 1 < 2 * f 0
        rw [f0]; norm_num)
    exact ev.mono fun x h => Real.smoothTransition.one_of_one_le h.le

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [DecidableEq ι]

lemma freeze (A : ι → ι → E → ℝ) (dA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA : ∀ i j, A i j 0 = if i = j then 1 else 0) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∃ (a : ι → ι → T E) (V : Set E), Small a ∧ V ∈ 𝓝 0 ∧ V ⊆ O ∧
      ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x := by
  let n : ℝ := Fintype.card ι
  let B : ℝ := 1 / (4*(n^2+1))
  have pos : 0 < B := by unfold B; positivity
  have bd : n^2 * (2*B) ≤ 1/2 := by
    unfold B
    field_simp
    nlinarith
  let r := fun (i j : ι) x => (if i = j then 1 else 0) - A i j x
  have dr (i j) : ContDiff ℝ ∞ (r i j) := contDiff_const.sub (dA _ _)
  have near : ∀ᶠ x in 𝓝 (0:E), ∀ i j, ‖r i j x‖ < B := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine (isOpen_lt (dr i j).continuous.norm continuous_const).mem_nhds ?_
    change ‖r i j 0‖ < B
    simpa [r,hA] using pos
  obtain ⟨b,s,h,ev⟩ := cutoff near
  let a : ι → ι → T E := fun j i =>
    ⟨⇑b * r i j,(smooth b).mul (dr i j),b.hasCompactSupport.mul_right,Set.subset_univ _⟩
  refine ⟨a,O ∩ {x | b x = 1},⟨B,pos,?_,bd⟩,inter_mem hO ev,inter_subset_left,?_⟩
  · intro i j x
    change ‖b x * r j i x‖ ≤ B
    by_cases hx : b x = 0
    · rw [hx,zero_mul,norm_zero]; exact pos.le
    have hb : ‖r j i x‖ < B := s (subset_tsupport _ hx) j i
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h x)).trans hb.le
  · intro i j x hx
    change b x * r i j x = r i j x
    rw [show b x = 1 from hx.2,one_mul]

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable [DecidableEq ι]

def flux (e : ι → E) (a : ι → ι → T E) (f : T E) (i j : ι) : T E :=
  (if i = j then D (e i) f else 0) - prod (a j i) (D (e i) f)

lemma flux_sum (e : ι → E) (a : ι → ι → T E) (f : T E) :
    f - P e a f = ∑ i, ∑ j, D (e j) (flux e a f i j) := by
  simp only [flux,map_sub,apply_ite,map_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,P,LinearMap.add_apply,Q_apply,perturb_apply]
  rw [Finset.sum_comm (f := fun i j => D (e j) (prod (a j i) (D (e i) f)))]
  abel

lemma operator (e : ι → E) (A : ι → ι → E → ℝ) (a : ι → ι → T E)
    {V : Set E} (ha : ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x)
    (f : T E) (hs : tsupport ⇑f ⊆ V) (x : E) :
    let d := fun (i : ι) (g : E → ℝ) (y : E) => fderiv ℝ g y (e i)
    (f - P e a f) x = ∑ i, ∑ j, d j (A i j * d i f) x := by
  intro d
  let ev : T E →+ ℝ := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  change ev (f - P e a f) = _
  rw [flux_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : ⇑(flux e a f i j) = A i j * d i f := by
    funext y
    have dd : d i f y = D (e i) f y := (D_apply _ _ _).symm
    rw [Pi.mul_apply,dd]
    change (if i = j then D (e i) f else (0:T E)) y - a j i y * D (e i) f y = _
    by_cases h : y ∈ V
    · rw [ha _ _ _ h]
      by_cases ne : i = j
      · rw [if_pos ne,if_pos ne]; ring
      · rw [if_neg ne,if_neg ne]
        change (0:ℝ) - _ = _
        ring
    · have z : D (e i) f y = 0 := notMem_support.mp fun hn =>
        h (hs (D_sub _ _ (subset_tsupport _ hn)))
      by_cases ne : i = j
      · rw [if_pos ne,z]; ring
      · rw [if_neg ne,z]
        change (0:ℝ) - _ = _
        ring
  change D (e j) (flux e a f i j) x = _
  rw [D_apply,eq]

end
end LocalResolvent

end

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section

variable {n : ℕ} {S : DualTest (Rn n) → Prop} {V : Set (Rn n)}
  {a : Fin n → Fin n → T (Rn n)}

lemma system_step {L K : DualTest (Rn n)} {H : Fin n → DualTest (Rn n)}
    (l : S L) (k : S K) (h : ∀ i, S (H i)) {G : Rn n → ℝ} (dG : ContDiff ℝ ∞ G)
    (eq : ∀ f : T (Rn n), tsupport ⇑f ⊆ V →
      L (f - P axis a f) + K f + ∑ i, H i (D (axis i) f) = ∫ x, G x * f x)
    (b : T (Rn n)) (s : tsupport ⇑b ⊆ V) :
    Step axis (Localized S V) ((L.comp (P axis a)).comp (prod b)) := by
  let c : T (Rn n) := ⟨G * ⇑b,dG.mul (smooth b),b.hasCompactSupport.mul_left,Set.subset_univ _⟩
  let R (i : Fin n) := (H i).comp (prod (D (axis i) b)) +
    ((H i).comp (prod b)).comp (D (axis i))
  have z : (L.comp (P axis a)).comp (prod b) = L.comp (prod b) + K.comp (prod b) +
      (∑ i, R i) - against c := by
    ext f
    have t := eq (prod b f) ((prod_sub _ _).trans s)
    have a' : against c f = ∫ x, G x * prod b f x := by
      change ⟪embed c,embed f⟫_ℝ = _
      rw [inner_test]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc (G x) (b x) (f x))
    rw [map_sub] at t
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,
      a',←t]
    have e (i : Fin n) : R i f = H i (D (axis i) (prod b f)) := by
      rw [leibniz,map_add]
      rfl
    simp_rw [e]
    abel
  rw [z]
  have m (i) : Step axis (Localized S V) (R i) :=
    (Step.atom (Or.inr ⟨_,h i,_,(D_sub _ _).trans s,rfl⟩)).add
      (Step.grad i (Or.inr ⟨_,h i,b,s,rfl⟩))
  exact (((Step.atom (Or.inr ⟨_,l,b,s,rfl⟩)).add (Step.atom (Or.inr ⟨_,k,b,s,rfl⟩))).add
    (Step.sum _ m)).sub (Step.atom (Or.inl ⟨c,rfl⟩))

theorem local_system (ha : Small a) (hl : ∀ G, S G → LBound G)
    (p : ∀ L, S L → ∃ K, S K ∧ ∃ H : Fin n → DualTest (Rn n), (∀ i, S (H i)) ∧
      ∃ G : Rn n → ℝ, ContDiff ℝ ∞ G ∧ ∀ f : T (Rn n), tsupport ⇑f ⊆ V →
      L (f - P axis a f) + K f + ∑ i, H i (D (axis i) f) = ∫ x, G x * f x)
    {b : T (Rn n)} (s : tsupport ⇑b ⊆ V) (L) (h : S L) :
    ∃ g : Rn n → ℝ, ContDiff ℝ ∞ g ∧ ∀ f : T (Rn n), L (prod b f) = ∫ x, g x * f x := by
  apply smooth_density (L:=L.comp (prod b)) (a:=a)
  refine local_elliptic axis ha hl ?_ h s
  intro M m u du
  obtain ⟨K,k,H,d,G,dG,e⟩ := p M m
  exact system_step m k d dG e u du

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def scaled (φ : E → ℝ) (a : E → V) (x : E) := φ x • a x

lemma scale_sm (d : ContDiff ℝ ∞ φ) (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (scaled φ a) := d.smul s

lemma deriv_scaled (p : E → E →L[ℝ] E) (d : ContDiff ℝ ∞ φ) (s : ContDiff ℝ ∞ a) (v : E) :
    JetEstimate.D p (scaled φ a) v =
      scaled φ (JetEstimate.D p a v) + scaled (JetEstimate.D p φ v) a := by
  funext x
  have h := ((d.differentiable (by simp) x).hasFDerivAt.smul
    (s.differentiable (by simp) x).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h (p x v)

lemma flat_scale (dp : ContDiff ℝ ∞ p) (d : ContDiff ℝ ∞ φ)
    (s : ContDiff ℝ ∞ a) (z : φ x = 0) (dz : fderiv ℝ φ x = 0) (e : I → E) :
    (∀ v, fderiv ℝ (scaled φ a) x (p x v) = 0) ∧
    lap e p (scaled φ a) x = lap e p φ x • a x := by
  have k (v) : JetEstimate.D p φ v x = 0 := by rw [JetEstimate.D,dz];rfl
  constructor
  · intro v
    change JetEstimate.D p (scaled φ a) v x = 0
    rw [deriv_scaled p d s]
    simp only [Pi.add_apply,scaled,z,k,zero_smul,add_zero]
  · unfold lap
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv_scaled p d s]
    have ad {u v : E → V} (du : ContDiff ℝ ∞ u) (dv : ContDiff ℝ ∞ v) :
        JetEstimate.D p (u + v) (e i) = JetEstimate.D p u (e i) + JetEstimate.D p v (e i) := by
      simpa only [one_smul] using d_lin p (e i) _ _ du dv 1
    rw [ad (scale_sm d (d_smooth dp s _)) (scale_sm (d_smooth dp d _) s),
      deriv_scaled p d (d_smooth dp s _),deriv_scaled p (d_smooth dp d _) s]
    simp only [Pi.add_apply,scaled,z,k,zero_smul,zero_add]

def rem (f : T (Rn n)) (y z : Rn n) :=
  f z - fderiv ℝ f y z - (f y - fderiv ℝ f y y)

lemma rem_sm (f : T (Rn n)) (y : Rn n) : ContDiff ℝ ∞ (rem f y) :=
  ((smooth f).sub (fderiv ℝ f y).contDiff).sub contDiff_const

lemma rem_diff (f : T (Rn n)) (y : Rn n) :
    fderiv ℝ (rem f y) = fun z => fderiv ℝ f z - fderiv ℝ f y := by
  funext z
  exact ((((diff f z).hasFDerivAt.sub (fderiv ℝ f y).hasFDerivAt).sub_const _).fderiv)

lemma rem_diff2 (f : T (Rn n)) (y : Rn n) :
    fderiv ℝ (fderiv ℝ (rem f y)) y = fderiv ℝ (fderiv ℝ f) y := by
  rw [rem_diff]
  exact ((((smooth f).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
    y).hasFDerivAt.sub_const _).fderiv

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

lemma pull_zero (f : T (Rn n)) (dr : ContDiff ℝ ∞ r) (x : E) :
    fderiv ℝ (rem f (r x) ∘ r) x = 0 := by
  rw [fderiv_comp x ((rem_sm _ _).differentiable (by simp) _) (dr.differentiable (by simp) _)]
  simp only [rem_diff,sub_self]
  rfl

lemma pull_jet (dp : ContDiff ℝ ∞ p) (dr : ContDiff ℝ ∞ r)
    (f : T (Rn n)) (x v : E) :
    let q := rem f (r x) ∘ r
    let y := JetEstimate.D p r v x
    JetEstimate.D p (JetEstimate.D p q v) v x = fderiv ℝ (fderiv ℝ f) (r x) y y := by
  intro q y
  let h := rem f (r x)
  have sh := rem_sm f (r x)
  have dh : fderiv ℝ (rem f (r x)) (r x) = 0 := by simp only [rem_diff,sub_self]
  have cl : JetEstimate.D p q v = fun z => fderiv ℝ h (r z) (JetEstimate.D p r v z) := by
    funext z
    change fderiv ℝ (h ∘ r) z (p z v) = _
    rw [fderiv_comp z (sh.differentiable (by simp) _) (dr.differentiable (by simp) _)]
    rfl
  have a := (sh.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (r x)
  have c := dr.differentiable (by simp) x
  rw [cl]
  change fderiv ℝ (fun z => ((fderiv ℝ h) ∘ r) z (JetEstimate.D p r v z)) x (p x v) = _
  rw [fderiv_clm_apply (a.comp x c) ((d_smooth dp dr _).differentiable (by simp) x),
    fderiv_comp x a c]
  simp only [_root_.add_apply,comp_apply,dh,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,zero_add]
  change fderiv ℝ (fderiv ℝ (rem f (r x))) (r x) y y = _
  rw [rem_diff2]

lemma two_sum (f : T (Rn n)) (y v : Rn n) :
    fderiv ℝ (fderiv ℝ f) y v v =
      ∑ i, ∑ j, (v i * v j) * LocalResolvent.D (axis j) (LocalResolvent.D (axis i) f) y := by
  let A := fderiv ℝ (fderiv ℝ f) y
  have s (x) : A x v = ∑ i, v i * A x (axis i) := by
    conv_lhs => rw [←basis_directions v,map_sum]
    simp only [map_smul,smul_eq_mul]
  change A v v = _
  rw [s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t : A v (axis i) = ∑ j, v j * A (axis j) (axis i) := by
    conv_lhs => rw [←basis_directions v,map_sum]
    simp only [map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [t,Finset.mul_sum]
  simp only [DD_apply,mul_assoc,A]

def matrix (p : E → E →L[ℝ] E) (e : I → E) (r : E → Rn n) (i j : Fin n) (x : E) :=
  ∑ k, JetEstimate.D p r (e k) x i * JetEstimate.D p r (e k) x j

lemma lap_rem (dp : ContDiff ℝ ∞ p) (dr : ContDiff ℝ ∞ r)
    (e : I → E) (f : T (Rn n)) (x : E) :
    lap e p (rem f (r x) ∘ r) x =
      ∑ i, ∑ j, matrix p e r i j x *
        LocalResolvent.D (axis j) (LocalResolvent.D (axis i) f) (r x) := by
  unfold lap
  simp_rw [pull_jet dp dr f x,two_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [matrix,Finset.sum_mul]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def Section (X : Set E) (Q : E → V →ₗ[ℝ] V) (a : E → V) :=
  ContDiff ℝ ∞ a ∧ ∀ x ∈ X, Q x (a x) = a x

lemma Section.scale (s : Section X Q a) (d : ContDiff ℝ ∞ φ) : Section X Q (scaled φ a) :=
  ⟨scale_sm d s.1,fun x mx => by rw [scaled,map_smul,s.2 x mx]⟩

lemma Section.sub {c : E → V} (s : Section X Q a) (t : Section X Q c) : Section X Q (a-c) :=
  ⟨s.1.sub t.1,fun x mx => by rw [Pi.sub_apply,map_sub,s.2 x mx,t.2 x mx]⟩

lemma Section.add {c : E → V} (s : Section X Q a) (t : Section X Q c) : Section X Q (a+c) :=
  ⟨s.1.add t.1,fun x mx => by rw [Pi.add_apply,map_add,s.2 x mx,t.2 x mx]⟩

lemma Section.sum {α : Type} {z : α → E → V} (t : Finset α)
    (s : ∀ i, Section X Q (z i)) : Section X Q (∑ i ∈ t, z i) := by
  refine ⟨?_,fun x mx => ?_⟩
  · simp only [← show (fun x => ∑ i ∈ t, z i x) = ∑ i ∈ t, z i from
      funext fun x => (Finset.sum_apply x t z).symm]
    exact ContDiff.sum fun i _ => (s i).1
  · simp only [Finset.sum_apply,map_sum,fun i => (s i).2 x mx]

structure Acts (X : Set E) (Q : E → V →ₗ[ℝ] V) (p : E → E →L[ℝ] E) (e : I → E)
    (L : (E → V) → (E → V)) : Prop where
  dp : ContDiff ℝ ∞ p
  lin : SmoothLinear L
  pres : ∀ a, Section X Q a → Section X Q (L a)
  jet : ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (p x v) = 0) →
    L f x = Q x (lap e p f x)

variable {A : Acts X Q p e L}

lemma scale_add {c : E → V} (lin : SmoothLinear L) (d : ContDiff ℝ ∞ a)
    (u : ContDiff ℝ ∞ c) : L (a+c) = L a + L c := by
  simpa using lin _ _ d u 1

lemma smooth_sum {α : Type} {z : α → E → V} (t : Finset α)
    (s : ∀ i, ContDiff ℝ ∞ (z i)) : ContDiff ℝ ∞ (∑ i ∈ t, z i) := by
  rw [show (∑ i ∈ t, z i) = fun x => ∑ i ∈ t, z i x from funext fun x => Finset.sum_apply x t z]
  exact ContDiff.sum fun i _ => s i

lemma sum_lin {α : Type} {z : α → E → V} (lin : SmoothLinear L) (t : Finset α)
    (s : ∀ i, ContDiff ℝ ∞ (z i)) : L (∑ i ∈ t, z i) = ∑ i ∈ t, L (z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lin.zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,scale_add lin (s _) (smooth_sum t s),ih]

lemma Acts.flat (A : Acts X Q p e L) (s : Section X Q a) (mx : x ∈ X)
    (d : ContDiff ℝ ∞ φ) (h : φ x = 0) (k : fderiv ℝ φ x = 0) :
    L (scaled φ a) x = lap e p φ x • a x := by
  obtain ⟨z,l⟩ := flat_scale A.dp d s.1 h k e
  rw [A.jet _ (scale_sm d s.1) _ mx (by rw [scaled,h,zero_smul]) z,l,map_smul,s.2 x mx]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def part (i : Fin n) := LocalResolvent.D (axis i)
def coord (r : E → Rn n) (i : Fin n) (x : E) := r x i

lemma dcoord (dr : ContDiff ℝ ∞ r) (i : Fin n) : ContDiff ℝ ∞ (coord r i) :=
  (contDiff_apply ℝ ℝ i).comp dr

lemma eval_deriv (f : T (Rn n)) (y v : Rn n) :
    fderiv ℝ f y v = ∑ i, part i f y * v i := by
  conv_lhs => rw [←basis_directions v,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,part,D_apply,smul_eq_mul,mul_comm]

lemma expand (r : E → Rn n) (a : E → V) (f : T (Rn n)) (y : Rn n) :
    scaled (⇑f ∘ r) a =
      scaled (rem f y ∘ r) a + (f y - fderiv ℝ f y y) • a +
        ∑ i, part i f y • scaled (coord r i) a := by
  funext x
  simp only [scaled,comp_apply,rem,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,coord,
    smul_smul,←Finset.sum_smul,←eval_deriv]
  simp only [sub_smul]
  abel

def comm (L : (E → V) → E → V) (r : E → Rn n) (a : E → V) (i : Fin n) :=
  L (scaled (coord r i) a) - scaled (coord r i) (L a)

def second (A : Fin n → Fin n → ℝ) (f : T (Rn n)) (y : Rn n) :=
  ∑ i, ∑ j, A i j * part j (part i f) y

lemma Acts.apply_product (H : Acts X Q p e L) (s : Section X Q a) (dr : ContDiff ℝ ∞ r)
    (f : T (Rn n)) (mx : x ∈ X) :
    L (scaled (⇑f ∘ r) a) x =
      second (fun i j => matrix p e r i j x) f (r x) • a x +
        f (r x) • L a x + ∑ i, part i f (r x) • comm L r a i x := by
  let y := r x
  let z := rem f y ∘ r
  let c := f y - fderiv ℝ f y y
  have dz : ContDiff ℝ ∞ z := (rem_sm _ _).comp dr
  have w := H.flat s mx dz (show z x = 0 from sub_self _) (pull_zero f dr x)
  have dp (i : Fin n) := scale_sm (dcoord dr i) s.1
  have dc (i : Fin n) : ContDiff ℝ ∞ (part i f y • scaled (coord r i) a) :=
    (dp i).const_smul _
  rw [expand _ _ _ y]
  change L (scaled z a + c • a + ∑ i, part i f y • scaled (coord r i) a) x = _
  rw [scale_add (a:=scaled z a + c • a) H.lin ((scale_sm dz s.1).add (s.1.const_smul c)) (smooth_sum _ dc),
    scale_add (c:=c • a) H.lin (scale_sm dz s.1) (s.1.const_smul c),H.lin.smul s.1,sum_lin H.lin _ dc]
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,H.lin.smul (dp _),w]
  have l : lap e p z x = second (fun i j => matrix p e r i j x) f (r x) :=
    lap_rem H.dp dr e f x
  rw [l]
  simp only [c,y,eval_deriv,comm,Pi.sub_apply,scaled,coord,smul_sub,sub_smul,smul_smul,
    Finset.sum_smul,Finset.sum_sub_distrib]
  abel

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

variable {B : Fin n → Fin n → Rn n → ℝ} {O : Set (Rn n)}
  {F : Fin n → Fin n → T (Rn n)}

def drift (B : Fin n → Fin n → Rn n → ℝ) (i : Fin n) (y : Rn n) :=
  ∑ j, fderiv ℝ (B i j) y (axis j)

lemma drift_sm (d : ∀ i j, ContDiff ℝ ∞ (B i j)) (i) : ContDiff ℝ ∞ (drift B i) :=
  ContDiff.sum fun _ _ => ((d _ _).fderiv_right (by simp)).clm_apply contDiff_const

lemma matrix_sm (dp : ContDiff ℝ ∞ p) (e : I → E) (dr : ContDiff ℝ ∞ r) (i j : Fin n) :
    ContDiff ℝ ∞ (matrix p e r i j) :=
  ContDiff.sum fun _ _ => (dcoord (d_smooth dp dr _) i).mul (dcoord (d_smooth dp dr _) j)

lemma div_split (d : ∀ i j, ContDiff ℝ ∞ (B i j))
    (ha : ∀ i j y, y ∈ O → F j i y = (if i = j then 1 else 0) - B i j y)
    (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) (y : Rn n) :
    (f - LocalResolvent.P axis F f) y = second (fun i j => B i j y) f y +
      ∑ i, part i f y * drift B i y := by
  rw [operator axis B F ha f sf y]
  unfold second drift
  simp only [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have r : (fun z => fderiv ℝ f z (axis i)) = ⇑(part i f) := (funext (D_apply _ _)).symm
  rw [r,fderiv_mul ((d i j).differentiable (by simp) _) (diff (part i f) _)]
  change B i j y * fderiv ℝ (part i f) y (axis j) + _ = _
  exact congrArg (fun v => B i j y * v + part i f y * fderiv ℝ (B i j) y (axis j))
    (D_apply (axis j) (part i f) y).symm

def err (L : (E → V) → (E → V)) (r : E → Rn n) (B : Fin n → Fin n → Rn n → ℝ)
    (a : E → V) (i : Fin n) :=
  comm L r a i - scaled (drift B i ∘ r) a

lemma Acts.err_mem (H : Acts X Q p e L) (s : Section X Q a) (dr : ContDiff ℝ ∞ r)
    (d : ∀ i j, ContDiff ℝ ∞ (B i j)) (i : Fin n) :
    Section X Q (err L r B a i) :=
  ((H.pres _ (s.scale (dcoord dr i))).sub ((H.pres _ s).scale (dcoord dr i))).sub
    (s.scale ((drift_sm d i).comp dr))

lemma Acts.div_product (H : Acts X Q p e L) (s : Section X Q a) (dr : ContDiff ℝ ∞ r)
    (d : ∀ i j, ContDiff ℝ ∞ (B i j))
    (ha : ∀ i j y, y ∈ O → F j i y = (if i = j then 1 else 0) - B i j y)
    (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) (mx : x ∈ X)
    (val : ∀ i j, matrix p e r i j x = B i j (r x)) :
    L (scaled (⇑f ∘ r) a) x = (f - LocalResolvent.P axis F f) (r x) • a x +
      f (r x) • L a x + ∑ i, part i f (r x) • err L r B a i x := by
  rw [H.apply_product s dr f mx,div_split d ha f sf]
  simp only [val,err,Pi.sub_apply,scaled,comp_apply,add_smul,Finset.sum_smul,
    smul_sub,smul_smul,Finset.sum_sub_distrib]
  abel

end
end SystemRegularity

end

end

section

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

structure Weak (μ : Measure E) (X : Set E) (Q : E → V →ₗ[ℝ] V) (p : E → E →L[ℝ] E)
    (e : I → E) (L : (E → V) → (E → V)) (b : J → V →L[ℝ] ℝ)
    (l : (E → V) →ₗ[ℝ] ℝ) (u : E → V) : Prop extends Acts X Q p e L where
  cp : IsCompact X
  car : ∀ᵐ x ∂μ, x ∈ X
  bound : ∃ C : ℝ, ∀ f, Section X Q f → (l f)^2 ≤ C * ∫ x, size b (f x) ∂μ
  src : Section X Q u
  test : ∀ f, Section X Q f → l (L f) = ∫ x, pairing b (u x) (f x) ∂μ

lemma Weak.equal (H : Weak μ X Q p e L b l u) {c : E → V}
    (s : Section X Q a) (t : Section X Q c) (h : EqOn a c X) : l a = l c := by
  obtain ⟨C,est⟩ := H.bound
  have z : (∫ x, size b ((a-c) x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [H.car] with x hx
    simp only [Pi.sub_apply,h hx,sub_self,size_eq,map_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,Pi.zero_apply]
  have f := est _ (s.sub t)
  rw [z,mul_zero,map_sub] at f
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm f (sq_nonneg _)))

lemma focus (U : ScalarMoments.Chart μ X p n) (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    {g : E → ℝ} (dg : Continuous g) (h : ∀ x ∈ X, x ∉ U.V → g x = 0) :
    (∫ x, g x ∂μ) = ∫ y in U.U, U.w y * g (U.g y) := by
  rw [←U.change U.op.measurableSet Subset.rfl (ScalarMoments.int_of_compact cp car dg),
    ←integral_indicator (U.window_meas U.op.measurableSet)]
  apply integral_congr_ae
  filter_upwards [car] with x hx
  by_cases m : x ∈ U.V
  · exact (indicator_of_mem (show x ∈ U.window U.U from ⟨m,(U.right _ ⟨hx,m⟩).1⟩) g).symm
  · rw [indicator_of_notMem (show x ∉ U.window U.U from fun z => m z.1),h x hx m]

structure Shield (U : ScalarMoments.Chart μ X p n) where
  χ : E → ℝ
  smooth : ContDiff ℝ ∞ χ
  sub : tsupport χ ⊆ U.V
  one : ∀ᶠ z in 𝓝 (U.g 0), χ z = 1

def localize (U : ScalarMoments.Chart μ X p n) (B : Shield U)
    (a : E → V) (f : T (Rn n)) :=
  scaled (fun x => B.χ x * f (U.r x)) a

lemma localize_mem (B : Shield U) (s : Section X Q a) (f : T (Rn n)) :
    Section X Q (localize U B a f) :=
  s.scale (B.smooth.mul ((smooth f).comp U.dr))

def component (l : (E → V) →ₗ[ℝ] ℝ) (B : Shield U) (a : E → V) : DualTest (Rn n) where
  toFun f := l (localize U B a f)
  map_add' f g := by
    rw [←map_add]
    congr 1
    funext x
    change (B.χ x * (f (U.r x) + g (U.r x))) • a x = _
    rw [mul_add,add_smul]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply,←map_smul]
    congr 1
    funext x
    change (B.χ x * (c * f (U.r x))) • a x = c • (B.χ x * f (U.r x)) • a x
    rw [mul_left_comm,smul_smul]

lemma local_zero (B : Shield U) (a : E → V) (f : T (Rn n)) (h : x ∉ U.V) :
    localize U B a f x = 0 := by
  have z : B.χ x = 0 := notMem_support.mp (fun t => h (B.sub (subset_tsupport _ t)))
  simp only [localize,scaled,z,zero_mul,zero_smul]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

lemma Weak.component_bound (H : Weak μ X Q p e L b l u) (B : Shield U)
    (s : Section X Q a) : LBound (component l B a) := by
  obtain ⟨C,est⟩ := H.bound
  let d := fun x => U.w (U.r x) * B.χ x ^ 2 * size b (a x)
  have dd : Continuous d :=
    ((U.dw.continuous.comp U.dr.continuous).mul (B.smooth.continuous.pow 2)).mul
      (cont_size b s.1.continuous)
  obtain ⟨A,hA⟩ := H.cp.exists_bound_of_continuousOn dd.continuousOn
  refine ⟨Real.sqrt (|C| * |A|),Real.sqrt_nonneg _,fun f => ?_⟩
  have loc := localize_mem B s f
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  refine (est _ loc).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
    (integral_nonneg (fun x => nn _ _))).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  rw [focus U H.cp H.car (cont_size b loc.1.continuous) (by
    intro x _ h
    simp [local_zero B a f h,size_eq]),←real_inner_self_eq_norm_sq,inner_test,
    ←integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=U.U) ((prod_int f f).const_mul |A|)
    (Eventually.of_forall fun y => mul_nonneg (abs_nonneg _) (mul_self_nonneg _)))
  refine integral_mono_of_nonneg ?_ ((prod_int f f).const_mul |A|).integrableOn ?_
  · filter_upwards [ae_restrict_mem U.op.measurableSet] with y hy
    exact mul_nonneg (U.pos _ hy).le (nn b (localize U B a f (U.g y)))
  · filter_upwards [ae_restrict_mem U.op.measurableSet] with y hy
    have k : d (U.g y) ≤ |A| := (le_abs_self _).trans (by
      rw [←Real.norm_eq_abs]
      exact (hA _ (U.inside y hy).1).trans (le_abs_self _))
    simp only [d,U.left y hy] at k
    simp only [localize,scaled,size_smul,U.left y hy]
    convert mul_le_mul_of_nonneg_right k (mul_self_nonneg (f y)) using 1
    ring

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma Acts.support_zero (H : Acts X Q p e L) (d : ContDiff ℝ ∞ a) (m : x ∈ X)
    (h : a =ᶠ[𝓝 x] 0) : L a x = 0 := by
  have z {f : E → V} (k : f =ᶠ[𝓝 x] 0) : fderiv ℝ f x = 0 := by
    rw [k.fderiv_eq]
    exact fderiv_const_apply (𝕜:=ℝ) (0:V)
  rw [H.jet a d x m h.eq_of_nhds (fun v => by rw [z h]; rfl)]
  have r (i : I) : JetEstimate.D p a (e i) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with y hy
    rw [JetEstimate.D,hy]
    change fderiv ℝ (fun _ : E => (0:V)) y _ = 0
    rw [fderiv_const_apply]
    rfl
  have w : lap e p a x = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [JetEstimate.D,z (r i)]; rfl
  rw [w,map_zero]

lemma Acts.eqAt (H : Acts X Q p e L) {c : E → V} (d : ContDiff ℝ ∞ a)
    (u : ContDiff ℝ ∞ c) (m : x ∈ X) (h : a =ᶠ[𝓝 x] c) : L a x = L c x := by
  have y := H.support_zero (a:=a-c) (d.sub u) m (by
    filter_upwards [h] with y hy
    rw [Pi.sub_apply,hy,sub_self]; rfl)
  rw [H.lin.sub d u,Pi.sub_apply] at y
  exact sub_eq_zero.mp y

lemma shield_exists (U : ScalarMoments.Chart μ X p n) : Nonempty (Shield U) := by
  obtain ⟨f,hf,_,df,_,f0⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (U.ov.mem_nhds (U.inside _ U.z).2)
  let b := fun x => Real.smoothTransition (2 * f x)
  have db : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul df)
  have sb : tsupport b ⊆ tsupport f := by
    refine closure_mono (fun x hx => ?_)
    by_contra h
    exact hx (by simp [b,notMem_support.mp h,Real.smoothTransition.zero])
  refine ⟨b,db,sb.trans hf,?_⟩
  have ev : ∀ᶠ x in 𝓝 (U.g 0), 1 < 2 * f x :=
    (isOpen_lt continuous_const (continuous_const.mul df.continuous)).eventually_mem (by
      change 1 < 2 * f (U.g 0)
      rw [f0]; norm_num)
  exact ev.mono fun x h => Real.smoothTransition.one_of_one_le h.le

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

def symbol (U : ScalarMoments.Chart μ X p n) (e : I → E) (i j : Fin n) :=
  matrix p e U.r i j ∘ U.g

def Ready (U : ScalarMoments.Chart μ X p n) (e : I → E) :=
  ∀ i j, symbol U e i j 0 = if i = j then 1 else 0

lemma symbol_sm (dp : ContDiff ℝ ∞ p) (U : ScalarMoments.Chart μ X p n)
    (e : I → E) (i j) : ContDiff ℝ ∞ (symbol U e i j) :=
  (matrix_sm dp e U.dr i j).comp U.dg

structure Frozen (B : Shield U) (e : I → E) (F : Fin n → Fin n → T (Rn n))
    (O : Set (Rn n)) : Prop where
  sm : Small F
  nh : O ∈ 𝓝 0
  sub : O ⊆ U.U
  onO : ∀ y ∈ O, ∀ᶠ z in 𝓝 (U.g y), B.χ z = 1
  val : ∀ i j y, y ∈ O → F j i y = (if i = j then 1 else 0) - symbol U e i j y

lemma ready_freeze (dp : ContDiff ℝ ∞ p) (rdy : Ready U e) (B : Shield U) :
    ∃ F O, Frozen B e F O := by
  let W := {y | ∀ᶠ z in 𝓝 (U.g y), B.χ z = 1}
  have nh : W ∈ 𝓝 (0 : Rn n) :=
    (U.dg.continuous.tendsto 0).eventually (eventually_eventually_nhds.mpr B.one)
  obtain ⟨F,O,sm,no,sub,v⟩ := freeze _ (symbol_sm dp U e) rdy
    (inter_mem (U.op.mem_nhds U.z) nh)
  exact ⟨F,O,sm,no,fun _ h => (sub h).1,fun _ h => (sub h).2,v⟩

lemma Frozen.replace (h : Frozen B e F O) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O)
    (a : E → V) (mx : x ∈ X) :
    localize U B a f =ᶠ[𝓝 x] B.χ x • scaled (⇑f ∘ U.r) a := by
  by_cases v : x ∈ U.V
  · by_cases r : U.r x ∈ O
    · have z := h.onO _ r
      rw [(U.right _ ⟨mx,v⟩).2] at z
      filter_upwards [z] with y hy
      simp only [localize,scaled,Pi.smul_apply,comp_apply,hy,z.self_of_nhds,one_mul,one_smul]
    · have z := notMem_tsupport_iff_eventuallyEq.mp (mt (@sf (U.r x)) r)
      filter_upwards [(U.dr.continuous.tendsto x).eventually z] with y hy
      simp only [localize,scaled,Pi.smul_apply,comp_apply,hy,Pi.zero_apply,mul_zero,zero_smul,smul_zero]
  · have z := notMem_tsupport_iff_eventuallyEq.mp (mt (@B.sub x) v)
    filter_upwards [z] with y hy
    simp only [localize,scaled,Pi.smul_apply,hy,z.eq_of_nhds,Pi.zero_apply,zero_mul,zero_smul]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma Acts.split (H : Acts X Q p e L) (h : Frozen B e F O)
    (s : Section X Q a) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) :
    EqOn (L (localize U B a f))
      (localize U B a (f - LocalResolvent.P axis F f) + localize U B (L a) f +
       ∑ i, localize U B (err L U.r (symbol U e) a i) (part i f)) X := by
  intro x mx
  have da : ContDiff ℝ ∞ (scaled (⇑f ∘ U.r) a) := scale_sm ((smooth f).comp U.dr) s.1
  rw [H.eqAt (localize_mem B s f).1 (contDiff_const.smul da) mx (h.replace f sf a mx)]
  change L (B.χ x • scaled (⇑f ∘ U.r) a) x = _
  rw [H.lin.smul da,Pi.smul_apply,Pi.add_apply,Pi.add_apply,Finset.sum_apply]
  by_cases v : x ∈ U.V
  · have val (i j) : matrix p e U.r i j x = symbol U e i j (U.r x) := by
      rw [symbol,comp_apply,(U.right x ⟨mx,v⟩).2]
    rw [H.div_product s U.dr (symbol_sm H.dp U e) h.val f sf mx val]
    simp only [localize,scaled,smul_add,Finset.smul_sum,smul_smul]
  · have z : B.χ x = 0 := notMem_support.mp (fun t => v (B.sub (subset_tsupport _ t)))
    simp [localize,scaled,z]

lemma Weak.component_split (H : Weak μ X Q p e L b l u) (h : Frozen B e F O)
    (s : Section X Q a) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) :
    component l B a (f - LocalResolvent.P axis F f) + component l B (L a) f +
    ∑ i, component l B (err L U.r (symbol U e) a i) (part i f) =
    ∫ x, pairing b (u x) (localize U B a f x) ∂μ := by
  have d := H.toActs.split h s f sf
  have m := H.equal (H.pres _ (localize_mem B s f)) (((localize_mem B s _).add
    (localize_mem B (H.pres _ s) _)).add (Section.sum _ (fun i =>
      localize_mem B (H.toActs.err_mem s U.dr (symbol_sm H.dp U e) i) (part i f)))) d
  rw [map_add,map_add,map_sum,H.test _ (localize_mem B s f)] at m
  exact m.symm

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma pair_scale (b : J → V →L[ℝ] ℝ) (c : ℝ) (u v : V) :
    pairing b u (c • v) = c * pairing b u v := by
  simp only [pairing,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pair_sym (b : J → V →L[ℝ] ℝ) (u v : V) :
    pairing b u v = pairing b v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

def density (b : J → V →L[ℝ] ℝ) (B : Shield U) (u a : E → V) (y : Rn n) :=
  U.w y * B.χ (U.g y) * pairing b (u (U.g y)) (a (U.g y))

lemma density_sm (b : J → V →L[ℝ] ℝ) (B : Shield U) (du : ContDiff ℝ ∞ u)
    (da : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (density b B u a) := by
  refine (U.dw.mul (B.smooth.comp U.dg)).mul (ContDiff.sum fun j _ => ?_)
  exact ((b j).contDiff.comp (du.comp U.dg)).mul ((b j).contDiff.comp (da.comp U.dg))

lemma Weak.rhs (H : Weak μ X Q p e L b l u) (s : Section X Q a)
    (B : Shield U) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ U.U) :
    (∫ x, pairing b (u x) (localize U B a f x) ∂μ) = ∫ y, density b B u a y * f y := by
  rw [focus U H.cp H.car (cont_pair b H.src.1.continuous (localize_mem B s f).1.continuous)
    (by intro x _ v; simp [local_zero B a f v,pairing]),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U.U) (f:=fun y => density b B u a y * f y)
      (by intro y hy; rw [notMem_support.mp (fun t : y ∈ support ⇑f => hy (sf (subset_tsupport _ t))),mul_zero])]
  refine setIntegral_congr_fun U.op.measurableSet (fun y hy => ?_)
  simp only [localize,scaled,U.left y hy,density,pair_scale]
  ring

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma Weak.represent (H : Weak μ X Q p e L b l u) (h : Frozen B e F O)
    {d : T (Rn n)} (sd : tsupport ⇑d ⊆ O) (s : Section X Q a) :
    ∃ g : Rn n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ f : T (Rn n), l (localize U B a (prod d f)) = ∫ y, g y * f y := by
  let S := fun K : DualTest (Rn n) => ∃ c, Section X Q c ∧ K = component l B c
  have hl : ∀ G, S G → LBound G := by
    rintro G ⟨c,t,rfl⟩
    exact H.component_bound B t
  refine local_system h.sm hl ?_ sd _ (show S (component l B a) from ⟨a,s,rfl⟩)
  rintro M ⟨c,t,rfl⟩
  refine ⟨_,⟨L c,H.pres _ t,rfl⟩,fun i => component l B (err L U.r (symbol U e) c i),
    fun i => ⟨_,H.toActs.err_mem t U.dr (symbol_sm H.dp U e) i,rfl⟩,
    _,density_sm b B H.src.1 t.1,fun f sf => ?_⟩
  exact (H.component_split h t f sf).trans (H.rhs t B f (sf.trans h.sub))

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def form (b : J → V →L[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ∑ j, (b j).toLinearMap.smulRight (b j).toLinearMap

lemma apply_form (b : J → V →L[ℝ] ℝ) (v w : V) :
    form b v w = pairing b v w := by
  simp only [form,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,smul_eq_mul,pairing]

lemma duals (h : Total b) : ∃ w : J → V,
    (∀ j v, pairing b (w j) v = b j v) ∧ ∀ v, ∑ j, b j v • w j = v := by
  let := h.fd
  have inj : Injective (form b) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv => h.zero _ ?_))
    change pairing b v v = 0
    rw [←apply_form,hv]
    rfl
  have dim : Module.finrank ℝ V = Module.finrank ℝ (V →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap_self]
  have su : Surjective (form b) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    inj
  choose w hw using fun j => su (b j).toLinearMap
  refine ⟨w,fun j v => ?_,fun v => inj ?_⟩
  · rw [←apply_form,hw]
    rfl
  rw [map_sum]
  ext y
  simp only [LinearMap.sum_apply,map_smul,hw,LinearMap.smul_apply,smul_eq_mul,apply_form]
  rfl

structure Projection (X : Set E) (Q : E → V →ₗ[ℝ] V) (b : J → V →L[ℝ] ℝ) : Prop where
  mem : ∀ v, Section X Q (fun x => Q x v)
  adj : ∀ x ∈ X, ∀ v w, Q x w = w → pairing b (Q x v) w = pairing b v w

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

def multiplier (B : Shield U) (d : T (Rn n)) (x : E) :=
  B.χ x * d (U.r x) ^ 2 * U.w (U.r x)

lemma mult_sm (B : Shield U) (d : T (Rn n)) : ContDiff ℝ ∞ (multiplier B d) :=
  (B.smooth.mul (((smooth d).comp U.dr).pow 2)).mul (U.dw.comp U.dr)

def sample (U : ScalarMoments.Chart μ X p n) (d : T (Rn n)) (c : V →L[ℝ] ℝ)
    {a : E → V} (da : ContDiff ℝ ∞ a) : T (Rn n) :=
  ⟨⇑d * fun y => U.w y * c (a (U.g y)),
    (smooth d).mul (U.dw.mul (c.contDiff.comp (da.comp U.dg))),
    d.hasCompactSupport.mul_right, Set.subset_univ _⟩

lemma reassemble (m : Section X Q a) (B : Shield U) (d : T (Rn n))
    (w : J → V) (hw : ∀ v, ∑ j, b j v • w j = v) :
    EqOn (scaled (multiplier B d) a)
      (∑ j, localize U B (fun x => Q x (w j)) (prod d (sample U d (b j) m.1))) X := by
  intro x mx
  rw [Finset.sum_apply]
  by_cases v : x ∈ U.V
  · have z := congrArg (fun t => multiplier B d x • Q x t) (hw (a x)).symm
    simp only [m.2 x mx,map_sum,map_smul,Finset.smul_sum] at z
    refine z.trans (Finset.sum_congr rfl (fun j _ => ?_))
    simp only [localize,scaled,prod_apply,smul_smul,multiplier]
    change _ = (B.χ x * (d (U.r x) * (d (U.r x) * (U.w (U.r x) *
      b j (a (U.g (U.r x))))))) • Q x (w j)
    rw [(U.right _ ⟨mx,v⟩).2]
    congr 1
    ring
  · have z : B.χ x = 0 := notMem_support.mp (fun t => v (B.sub (subset_tsupport _ t)))
    simp [localize,scaled,multiplier,z]

def liftCoef (Q : E → V →ₗ[ℝ] V) (B : Shield U) (d : T (Rn n)) (w : V)
    (g : Rn n → ℝ) :=
  scaled (fun x => B.χ x * d (U.r x) * g (U.r x)) (fun x => Q x w)

lemma lift_mem (m : Projection X Q b) (B : Shield U) (d : T (Rn n)) (w : V)
    {g : Rn n → ℝ} (dg : ContDiff ℝ ∞ g) : Section X Q (liftCoef Q B d w g) :=
  (m.mem w).scale ((B.smooth.mul ((smooth d).comp U.dr)).mul (dg.comp U.dr))

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma pair_left (b : J → V →L[ℝ] ℝ) (c : ℝ) (u v : V) :
    pairing b (c • u) v = c * pairing b u v := by
  rw [pair_sym,pair_scale,pair_sym b v u]

lemma Weak.sample_integral (H : Weak μ X Q p e L b l u)
    (m : Projection X Q b) (h : Frozen B e F O)
    {d : T (Rn n)} (sd : tsupport ⇑d ⊆ O) {j : J} {w : V}
    (hw : ∀ v, pairing b w v = b j v) {g : Rn n → ℝ}
    (dg : ContDiff ℝ ∞ g) (s : Section X Q a) :
    (∫ x, pairing b (liftCoef Q B d w g x) (a x) ∂μ) =
      ∫ y, g y * sample U d (b j) s.1 y := by
  have z : ∀ y ∉ O, d y = 0 := fun y hy =>
    notMem_support.mp (fun t => hy (sd (subset_tsupport _ t)))
  have c := cont_pair b (lift_mem m B d w dg).1.continuous s.1.continuous
  rw [focus U H.cp H.car c (by
    intro x _ nx
    have q : B.χ x = 0 := notMem_support.mp (fun t => nx (B.sub (subset_tsupport _ t)))
    simp [liftCoef,scaled,q,pairing]),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U.U)
      (f:=fun y => g y * sample U d (b j) s.1 y) (by
        intro y hy
        change g y * (d y * _) = _
        rw [z y (fun t => hy (h.sub t)),zero_mul,mul_zero])]
  refine setIntegral_congr_fun U.op.measurableSet (fun y hy => ?_)
  have mx := (U.inside _ hy).1
  simp only [liftCoef,scaled,U.left _ hy,pair_left,m.adj _ mx _ _ (s.2 _ mx),hw]
  change _ = g y * (d y * (U.w y * b j (a (U.g y))))
  by_cases t : y ∈ O
  · rw [(h.onO _ t).self_of_nhds]
    ring
  · simp [z y t]

lemma sum_integral (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X) (b : J → V →L[ℝ] ℝ)
    {α : Type} (t : Finset α) {g : α → E → V} (dg : ∀ i, Section X Q (g i))
    (s : Section X Q a) :
    (∫ x, pairing b ((∑ i ∈ t, g i) x) (a x) ∂μ) =
      ∑ i ∈ t, ∫ x, pairing b (g i x) (a x) ∂μ := by
  rw [←integral_finsetSum _ (fun i _ => ScalarMoments.int_of_compact cp car
    (cont_pair b (dg i).1.continuous s.1.continuous))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Finset.sum_apply,←apply_form,map_sum,LinearMap.sum_apply]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

structure Rep (μ : Measure E) (X : Set E) (Q : E → V →ₗ[ℝ] V)
    (b : J → V →L[ℝ] ℝ) (l : (E → V) →ₗ[ℝ] ℝ)
    (φ : E → ℝ) (a : E → V) : Prop where
  sm : ContDiff ℝ ∞ φ
  mem : Section X Q a
  eq : ∀ f, Section X Q f → l (scaled φ f) = ∫ x, pairing b (a x) (f x) ∂μ

lemma Weak.local_rep (H : Weak μ X Q p e L b l u)
    (m : Projection X Q b) (tot : Total b) (rdy : Ready U e) :
    ∃ φ a, Rep μ X Q b l φ a ∧ φ (U.g 0) ≠ 0 := by
  obtain ⟨B⟩ := shield_exists U
  obtain ⟨F,O,h⟩ := ready_freeze H.dp rdy B
  obtain ⟨d,sd,_,d0⟩ := cutoff h.nh
  obtain ⟨w,hw,recov⟩ := duals tot
  choose g dg rg using fun j => H.represent h sd (m.mem (w j))
  have mm (j) := lift_mem m B d (w j) (dg j)
  refine ⟨multiplier B d,_,⟨mult_sm B d,Section.sum Finset.univ mm,?_⟩,?_⟩
  · intro f s
    have eq := reassemble s B d w recov
    have t := H.equal (s.scale (mult_sm B d))
      (Section.sum Finset.univ (fun j => localize_mem B (m.mem (w j))
        (prod d (sample U d (b j) s.1)))) eq
    rw [t,map_sum,sum_integral H.cp H.car b _ mm s]
    exact Finset.sum_congr rfl fun j _ =>
      (rg j _).trans (H.sample_integral m h sd (hw j) (dg j) s).symm
  · rw [multiplier,B.one.self_of_nhds,U.left _ U.z,d0.self_of_nhds,one_pow,one_mul,one_mul]
    exact (U.pos _ U.z).ne'

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

lemma smooth_recip (cp : IsCompact X) (d : ContDiff ℝ ∞ φ) (nn : ∀ x, 0 ≤ φ x)
    (pos : ∀ x ∈ X, 0 < φ x) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x ∈ X, ψ x * φ x = 1 := by
  rcases X.eq_empty_or_nonempty with z | ne
  · exact ⟨fun _ => 1,contDiff_const,by simp [z]⟩
  obtain ⟨y,hy,ms⟩ := cp.exists_isMinOn ne d.continuous.continuousOn
  let f := fun x => φ x + Real.smoothTransition (φ y - φ x)
  have df : ContDiff ℝ ∞ f := d.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub d))
  have nz (x) : f x ≠ 0 := by
    apply ne_of_gt
    rcases (nn x).eq_or_lt with m | m
    · exact add_pos_of_nonneg_of_pos (nn x)
        (Real.smoothTransition.pos_of_pos (sub_pos.mpr (m ▸ pos _ hy)))
    · exact add_pos_of_pos_of_nonneg m (Real.smoothTransition.nonneg _)
  refine ⟨_,df.inv nz,fun x hx => ?_⟩
  change (φ x + Real.smoothTransition (φ y - φ x))⁻¹ * φ x = 1
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (ms hx)),add_zero,
    inv_mul_cancel₀ (pos _ hx).ne']

lemma Rep.scale (h : Rep μ X Q b l φ a) {ψ : E → ℝ} (d : ContDiff ℝ ∞ ψ) :
    Rep μ X Q b l (φ * ψ) (scaled ψ a) := by
  refine ⟨h.sm.mul d,h.mem.scale d,fun f s => ?_⟩
  have z : scaled (φ*ψ) f = scaled φ (scaled ψ f) := by
    funext x
    rw [scaled,Pi.mul_apply,mul_smul]
    rfl
  rw [z,h.eq _ (s.scale d)]
  simp only [scaled,pair_scale,pair_left]

lemma Rep.sum (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    {α : Type} (t : Finset α) {r : α → E → ℝ} {g : α → E → V}
    (h : ∀ i, Rep μ X Q b l (r i) (g i)) :
    Rep μ X Q b l (∑ i ∈ t, r i) (∑ i ∈ t, g i) := by
  refine ⟨smooth_sum t (fun i => (h i).sm), Section.sum t (fun i => (h i).mem),fun f s => ?_⟩
  have z : scaled (∑ i ∈ t, r i) f = ∑ i ∈ t, scaled (r i) f := by
    funext x
    simp only [scaled,Finset.sum_apply,Finset.sum_smul]
  rw [z,map_sum,sum_integral cp car b t (fun i => (h i).mem) s]
  exact Finset.sum_congr rfl fun i _ => (h i).eq f s

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

lemma Weak.combine (H : Weak μ X Q p e L b l u)
    (h : ∀ x ∈ X, ∃ φ a, Rep μ X Q b l φ a ∧ φ x ≠ 0) :
    ∃ g, Section X Q g ∧ ∀ f, Section X Q f → l f = ∫ x, pairing b (g x) (f x) ∂μ := by
  choose r g m v using fun x : X => h x x.2
  have cov : X ⊆ ⋃ i, {z | r i z ≠ 0} := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,v _⟩
  obtain ⟨t,ct⟩ := H.cp.elim_finite_subcover _ (fun i =>
    isOpen_ne_fun (m i).sm.continuous continuous_const) cov
  let k := ∑ i ∈ t, r i * r i
  have eq (x : E) : k x = ∑ i ∈ t, r i x * r i x := by simp only [k,Finset.sum_apply,Pi.mul_apply]
  have nn (x) : 0 ≤ k x := by
    rw [eq]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have pos (x) (hx : x ∈ X) : 0 < k x := by
    obtain ⟨i,hi,ne⟩ := mem_iUnion₂.mp (ct hx)
    rw [eq]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,hi,mul_self_pos.mpr ne⟩
  have res := Rep.sum H.cp H.car t (fun i => (m i).scale (m i).sm)
  obtain ⟨ψ,dψ,hψ⟩ := smooth_recip H.cp res.sm nn pos
  have R := res.scale dψ
  refine ⟨_,R.mem,fun f s => ?_⟩
  rw [←R.eq f s]
  apply H.equal s (s.scale R.sm)
  intro x mx
  change f x = (k x * ψ x) • f x
  rw [mul_comm,hψ _ mx,one_smul]

theorem Weak.solve (H : Weak μ X Q p e L b l u) (tot : Total b)
    (m : Projection X Q b)
    (ch : ∀ x ∈ X, ∃ n : ℕ, ∃ U : ScalarMoments.Chart μ X p n, U.g 0 = x ∧ Ready U e) :
    ∃ g, Section X Q g ∧ ∀ f, Section X Q f → l f = ∫ x, pairing b (g x) (f x) ∂μ := by
  refine H.combine (fun x mx => ?_)
  obtain ⟨n,U,rfl,rdy⟩ := ch _ mx
  exact H.local_rep m tot rdy

end
end SystemRegularity

end
open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

variable {Q : HSpace n →L[ℝ] HSpace n} {A : HSpace n → HSpace n → ℝ}

lemma symPass (p : ∀ u v, dot n (Q u) v = dot n u (Q v)) (l : ∀ v, Res (fun u => A u v)) (r : ∀ u, Res (A u)) :
    ∑ i : Idx n, A (axis i) (Q (axis i)) =
      ∑ i : Idx n, A (Q (axis i)) (axis i) := by
  simp_rw [fun i : Idx n => (r (axis i) (Q (axis i))).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := l (axis i) (Q (axis i))
  dsimp only at eq
  rw [←eq]
  exact Finset.sum_congr rfl fun j _ => by rw [←p,dot_sym (Q _)]

lemma symTransfer (p : ∀ u v, dot n (Q u) v = dot n u (Q v)) {f g : HSpace n → ℝ}
    (a : Res f) (b : Res g) (h : ∀ u, g (Q u) = g u) :
    ∑ i : Idx n, f (axis i) * g (axis i) =
      ∑ i : Idx n, f (Q (axis i)) * g (axis i) := by
  let L (u v : HSpace n) := f u * g v
  have l (v : HSpace n) : Res (fun u => L u v) := by
    intro u
    simp only [L,←mul_assoc,←Finset.sum_mul,a u]
  have r (u : HSpace n) : Res (L u) := by
    intro v
    simp only [L,mul_left_comm _ (f u) _,←Finset.mul_sum,b v]
  exact (show (∑ i : Idx n, f (axis i) * g (axis i)) =
    ∑ i : Idx n, L (axis i) (Q (axis i)) from
      Finset.sum_congr rfl fun i _ => by simp [L,h]).trans
    (symPass p l r)

lemma symPairs {Q : HSpace n →L[ℝ] HSpace n} (p : ∀ u v, dot n (Q u) v = dot n u (Q v))
    (f g : HSpace n → HSpace n → ℝ) (fl : ∀ v, Res fun u => f u v)
    (fr : ∀ u, Res (f u)) (gl : ∀ v, Res fun u => g u v)
    (gr : ∀ u, Res (g u)) (hl : ∀ u v, g (Q u) v = g u v) (hr : ∀ u v, g u (Q v) = g u v) :
    ∑ j : Idx n, ∑ k : Idx n, f (axis j) (axis k) * g (axis j) (axis k) =
      ∑ j : Idx n, ∑ k : Idx n, f (Q (axis j)) (Q (axis k)) * g (axis j) (axis k) := by
  trans ∑ j : Idx n, ∑ k : Idx n, f (axis j) (Q (axis k)) * g (axis j) (axis k)
  · exact Finset.sum_congr rfl fun _ _ => symTransfer p (fr _) (gr _) (hr _)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => symTransfer p (fl _) (gl _) (fun u => hl u _)


def project₂ (P : HSpace n → HSpace n →L[ℝ] HSpace n) (x : HSpace n) :
    Alt₂ n →ₗ[ℝ] Alt₂ n where
  toFun v := v.compContinuousLinearMap (P x)
  map_add' f g := by ext; rfl
  map_smul' c f := by ext; rfl

lemma project₂_idem (id : ∀ v, P x (P x v) = P x v) (v : Alt₂ n) :
    project₂ P x (project₂ P x v) = project₂ P x v := by
  apply ContinuousAlternatingMap.ext
  intro t
  change v (P x ∘ P x ∘ t) = v (P x ∘ t)
  congr 1
  exact funext fun _ => id _

lemma project₂_test (id : ∀ v, P x (P x v) = P x v)
    (p : ∀ u v, dot n (P x u) v = dot n u (P x v))
    (r : ℂ →L[ℝ] ℝ) (D : AmbientForm (HSpace n) 2) (z : project₂ P x (B x) = B x) :
    pair₂ r D B x = pair₂ r (restrictForm P D) B x := by
  have fix (u v) : B x ![P x u,P x v] = B x ![u,v] :=
    (restrict2 (P:=P) B x u v).symm.trans (congrArg (fun t : Alt₂ n => t ![u,v]) z)
  simp only [pair₂,restrict2]
  refine symPairs p (fun u v => r (D x ![u,v])) (fun u v => r (B x ![u,v]))
    (res2 r (D x)) (res2r r (D x)) (res2 r (B x)) (res2r r (B x)) ?_ ?_
  · intro u v
    rw [←fix (P x u) v,id,fix]
  · intro u v
    rw [←fix u (P x v),id,fix]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


lemma projected (dp : ContDiff ℝ ∞ P) (ok : ∀ x ∈ X, (∀ v, P x (P x v) = P x v) ∧
    ∀ u v, dot n (P x u) v = dot n u (P x v)) :
    SystemRegularity.Projection X (project₂ P) read₂ := by
  constructor
  · intro v
    refine ⟨restricted_sm (A:=fun _ => v) dp contDiff_const,fun x mx => ?_⟩
    exact project₂_idem (ok _ mx).1 v
  intro x mx v w z
  change JetEstimate.pairing read₂ (restrictForm P (fun _ => v) x) ((fun _ => w) x) =
    JetEstimate.pairing read₂ ((fun _ => v) x) ((fun _ => w) x)
  have eq (r) := project₂_test (B:=fun _ => w) (ok x mx).1 (ok x mx).2 r (fun _ => v) z
  refine (pairing_read (restrictForm P (fun _ => v)) (fun _ => w) x).trans
    (Eq.trans ?_ (pairing_read (fun _ => v) (fun _ => w) x).symm)
  rw [bil_pair,bil_pair,eq,eq Complex.imCLM]

set_option maxHeartbeats 1100000 in
theorem weak_solution : SmoothInverse.H4 := by
  intro n X cp E P dp I e V S W M b L μ fin car ok chart T smooth lin jet keep l bound u su test
  have hpair (f g : E → V) :
      (∫ x, JetEstimate.pairing read₂ (f x) (g x) ∂μ) = ∫ x, b f g x ∂μ :=
    integral_congr_ae (Eventually.of_forall (pairing_read f g))
  have H : SystemRegularity.Weak μ X (project₂ P) P axis T read₂ l u := by
    refine ⟨⟨dp,lin,keep,jet⟩,cp,car,?_,su,fun f s => (test f s).trans (hpair _ _).symm⟩
    obtain ⟨C,h⟩ := bound
    exact ⟨C,fun f s => (h f s).trans_eq (congrArg (C * ·) (hpair _ _).symm)⟩
  have charts : ∀ x ∈ X, ∃ m : ℕ, ∃ U : ScalarMoments.Chart μ X P m,
      U.g 0 = x ∧ SystemRegularity.Ready U axis := by
    intro x mx
    obtain ⟨m,_,U,W,g,r,w,o,v,z,g0,dg,dr,dw,inside,right,vol,gram⟩ := chart x mx
    let C : ScalarMoments.Chart μ X P m := ⟨U,W,g,r,w,o,v,z,dg,dr,dw,
      fun y hy => (inside y hy).1,fun y hy => (inside y hy).2.1,fun y hy => (inside y hy).2.2.1,
      fun y hy => (inside y hy).2.2.2,right,vol⟩
    refine ⟨m,C,g0,fun i j => ?_⟩
    change SystemRegularity.matrix P axis r i j (g 0) = _
    rw [g0]
    exact gram i j
  obtain ⟨g,s,h⟩ := H.solve total_read (projected dp ok) charts
  exact ⟨g,s,fun f t => (h f t).trans (hpair _ _)⟩

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix

namespace HodgeOperator

theorem potential : H1 := SmoothInverse.main OrthFrame.volume_charts
  ScalarMoments.on_variety OrthFrame.constrained OrthFrame.weak_solution

set_option maxHeartbeats 900000 in
theorem projected_potential : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n d X hx hd E h P p I e V S W b m c T
  obtain ⟨μ,fin,car,pos,div,inv⟩ := potential n d X hx hd P p
  obtain ⟨sm,lin,jet,hor,_⟩ := OrthFrame.principal n d X hx hd P p
  refine ⟨μ,fin,car,pos,div,fun sym A a => ?_⟩
  obtain ⟨U,H,s,t,z,k⟩ := inv T sm lin jet hor sym A a.1
  exact ⟨U,H,s,t,fun x mx => (a.2 x mx).symm.trans (z x mx),k⟩

end HodgeOperator

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  exact HodgeOperator.projected_potential
