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
# Preserving the pure weight of a coexact correction

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H4 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

For a harmonic two-form H write D for H(Ju,v) + H(u,Jv) in
the tangent slots. The twisted cyclic identity from my earlier
calculation shows that D is closed on all test plots. I check
horizontality and exterior differentiation for an actual ambient
extension. Thus the trace of any horizontal three-form is
orthogonal to both H and D, including the tests obtained by
complex scalar multiplication.

For a real functional r on the complex numbers let s be r after
multiplication by the given weight a. Consider the defect
r(F(Ju,v)) - s(F(u,v)). Pair the defects of two fields by summing
over the real matrix frame. Skewness of J and its square on
tangent vectors express this pairing as four ordinary pairings
against H and D. Their integrals vanish when F is the supplied
trace. In this application that defect is also the negative of
the defect of H. Positivity and full support force the defect
of H to vanish in every slot. Using the two coordinate functionals
gives the asserted eigenvalue for every holomorphic test plot.

This uses no closedness assumption on the original pure field.
I include the chart, integration, twisted identity and Green
calculations from the period proofs on this branch.

The chart and compactness arguments draw on @AnilAlapati,
@matthewalbert-tech, @tharunekam and @Baseball6438.

https://github.com/William7743/open-math-agents/commit/ab34d9e17413a5c0e999c6c5bcced810cfd2ffb2
https://github.com/William7743/open-math-agents/commit/d1a24a81b07f251ede1d2eb185bfae728ac09856
https://github.com/William7743/open-math-agents/commit/7e6eb5fb82f890e8520084ea0e6bc9132cd07a06
https://github.com/William7743/open-math-agents/commit/50c49852b87f0715d6b995ad7ae0c959a1421e3a
https://github.com/William7743/open-math-agents/commit/c246fdc413f47ce82df71f24ae31c1a35192424e
https://github.com/William7743/open-math-agents/commit/72010c11110c6982b846c8637536a172fa85702c
https://github.com/William7743/open-math-agents/commit/b1ab4df58c35741a134fbc530e49292d4773a0e9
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

section
open OMA.S_wp_hodge_conjecture Set Function OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma rotate_smooth [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E} {B : AmbientForm E 2}
    (s : ContDiff ℝ ∞ J) (a : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => (B x).compContinuousLinearMap (J x)) := by
  apply from_evaluations
  intro v
  exact eval_smooth (v:=fun x i => J x (v i)) a (fun _ => s.clm_apply contDiff_const)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : AmbientForm E 2} {J : E → E →L[ℝ] E}

lemma differentiate_rotate (s : ContDiff ℝ ∞ J) (a : ContDiff ℝ ∞ B) (x u v w : E) :
    let R := fun y => (B y).compContinuousLinearMap (J y)
    fderiv ℝ R x u ![v,w] = B x ![J x v,fderiv ℝ J x u w] +
      B x ![fderiv ℝ J x u v,J x w] + fderiv ℝ B x u ![J x v,J x w] := by
  intro R
  let F := E [⋀^Fin 1]→L[ℝ] ℂ
  let N := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ)
    (0:Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=1)).toContinuousLinearMap
  let L := ((ContinuousLinearMap.compL ℝ E F (E →L[ℝ] ℂ)) N).comp K
  have useL (A : E [⋀^Fin 2]→L[ℝ] ℂ) (p q : E) : L A p q = A ![p,q] := by
    change A (Fin.cons p (fun _ : Fin 1 => q)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  let Y := ContinuousAlternatingMap.apply ℝ E ℂ ![v,w]
  have eq : Y ∘ R = fun y => (L ∘ B) y (J y v) (J y w) := by
    funext y
    change _ = L (B y) (J y v) (J y w)
    rw [useL]
    change B y (J y ∘ ![v,w]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have dR : DifferentiableAt ℝ R x := (rotate_smooth s a).differentiable (by simp) _
  have t : fderiv ℝ R x u ![v,w] = fderiv ℝ (Y ∘ R) x u := by
    rw [fderiv_comp _ (Y.differentiable _) dR,ContinuousLinearMap.fderiv]
    rfl
  have dJ := s.differentiable (by simp) x
  have de (b : E) : fderiv ℝ (fun y => J y b) x u = fderiv ℝ J x u b := by
    rw [fderiv_clm_apply dJ (differentiableAt_const b)]
    simp
  have lin : HasFDerivAt (⇑L ∘ B) (L.comp (fderiv ℝ B x)) x :=
    TraceTool.post_linear (G:= E →L[ℝ] E →L[ℝ] ℂ) (a.differentiable (by simp) x).hasFDerivAt L
  have m := lin.differentiableAt
  have k (b : E) : DifferentiableAt ℝ (fun y => J y b) x :=
    dJ.clm_apply (differentiableAt_const _)
  rw [t,eq,fderiv_clm_apply (m.clm_apply (k v)) (k w),fderiv_clm_apply m (k v),
    lin.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    de,comp_apply,useL,add_assoc]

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

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

def alter (J : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2) :
    AmbientForm (HSpace n) 2 := fun x => (B x).compContinuousLinearMap (J x)

def cross (B : AmbientForm (HSpace n) 2) :=
  alter (plain n + ⇑(quarter n)) B - alter (quarter n) B

lemma cross_sm (s : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (cross B) :=
  by
  have j : ContDiff ℝ ∞ (plain n) := contDiff_const
  have k : ContDiff ℝ ∞ ⇑(quarter n) := (quarter n).contDiff
  exact (rotate_smooth (j.add k) s).sub (rotate_smooth k s)

lemma Respect.plus {K : HSpace n → HSpace n →L[ℝ] HSpace n}
    (j : Respect X P J) (k : Respect X P K) : Respect X P (J+K) := by
  refine ⟨j.sm.add k.sm,?_,?_⟩
  · intro x m u
    simp only [Pi.add_apply,_root_.add_apply,map_add,j.comm x m,k.comm x m]
  · intro x m u v
    rw [fderiv_add (j.sm.differentiable (by simp) x) (k.sm.differentiable (by simp) x)]
    simp only [_root_.add_apply,map_add,j.flat x m,k.flat x m,add_zero]

lemma expand_two (L : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (u v a b) :
    L ![u+a,v+b] = L ![u,v] + L ![a,v] + L ![u,b] + L ![a,b] := by
  have add (x y z) : L ![x+y,z] = L ![x,z] + L ![y,z] := by
    change L.curryLeft (x+y) ![z] = L.curryLeft x ![z] + L.curryLeft y ![z]
    rw [map_add,ContinuousAlternatingMap.add_apply]
  rw [swap2,add,swap2 L (u+a),swap2 L (u+a),add,add]
  abel

variable (hx : SmoothProj n d X) (p : family X d P) (a : Harm X d P B)
  (mx : x ∈ X) (i : Tangent X d x u) (j : Tangent X d x v) (k : Tangent X d x w)


include hx p a mx i j k in
lemma alter_d (r : Respect X P J) :
    fderiv ℝ (alter J B) x u ![v,w] = fderiv ℝ B x u ![J x v,J x w] := by
  have z (t) (m : Tangent X d x t) : P x (fderiv ℝ J x u t) = 0 := by
    have r' := r.flat x mx u t
    rwa [(p.2 _ mx).holds hx i,(p.2 _ mx).holds hx m] at r'
  rw [show fderiv ℝ (alter J B) x u ![v,w] = _ from differentiate_rotate r.sm a.sm x u v w,
    (a.normal mx _ (z w k)).2,(a.normal mx _ (z v j)).1,add_zero,zero_add]

include hx p a mx i j k in
lemma cross_d :
    fderiv ℝ (cross B) x u ![v,w] = fderiv ℝ B x u ![v,w] +
      fderiv ℝ B x u ![quarter n x v,w] + fderiv ℝ B x u ![v,quarter n x w] := by
  have q := quarter_ok hx p
  have b := (plain_ok X P).plus q
  have b₁ : ContDiff ℝ ∞ (alter (plain n + ⇑(quarter n)) B) := rotate_smooth b.sm a.sm
  have b₂ : ContDiff ℝ ∞ (alter (quarter n) B) := rotate_smooth q.sm a.sm
  rw [cross,fderiv_sub (b₁.differentiable (by simp) x) (b₂.differentiable (by simp) x),
    _root_.sub_apply,ContinuousAlternatingMap.sub_apply,alter_d hx p a mx i j k b,
    alter_d hx p a mx i j k q]
  simp only [Pi.add_apply,_root_.add_apply,plain,ContinuousLinearMap.id_apply,expand_two,
    add_sub_cancel_right]

include hx p a mx i j k in
lemma cross_cyclic :
    extDeriv (cross B) x ![u,v,w] = -(fderiv ℝ B x (quarter n x u) ![v,w] +
      fderiv ℝ B x (quarter n x v) ![w,u] + fderiv ℝ B x (quarter n x w) ![u,v]) := by
  rw [TraceTool.three,cross_d hx p a mx i j k,cross_d hx p a mx j k i,cross_d hx p a mx k i j]
  linear_combination (a.cyclic mx i j k) + (a.cyclic mx i.rot j k) +
    (a.cyclic mx i j.rot k) + (a.cyclic mx i j k.rot)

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

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

def Source (X : Set (HSpace n)) (d : ℕ) (B : AmbientForm (HSpace n) 2)
    (C : AmbientForm (HSpace n) 3) :=
  ∀ x ∈ X, ∀ u v w, Tangent X d x u → Tangent X d x v → Tangent X d x w →
    C x ![u,v,w] = -(fderiv ℝ B x (quarter n x u) ![v,w] +
      fderiv ℝ B x (quarter n x v) ![w,u] + fderiv ℝ B x (quarter n x w) ![u,v])

theorem projected_cross (hx : SmoothProj n d X) (p : family X d P)
    (a : Harm X d P B) : ∃ C, ClosedThree X d P C ∧ Source X d B C := by
  let G := extDeriv (cross B)
  have s := cross_sm a.sm
  refine ⟨restrictForm P G,⟨restricted_sm p.1 (deriv_sm s),?_,closed_project hx p s⟩,?_⟩
  · intro x mx u v w
    simp only [restrict3,idem hx p mx]
  · intro x mx u v w i j k
    rw [restrict3,(p.2 _ mx).holds hx i,(p.2 _ mx).holds hx j,(p.2 _ mx).holds hx k]
    exact cross_cyclic hx p a mx i j k

lemma four (C : AmbientForm (HSpace n) 3) (x a b u v : HSpace n) :
    extDeriv C x ![a,b,u,v] =
      fderiv ℝ C x a ![b,u,v] - fderiv ℝ C x b ![a,u,v] +
      fderiv ℝ C x u ![a,b,v] - fderiv ℝ C x v ![a,b,u] := by
  have e0 : (0:Fin 4).removeNth ![a,b,u,v] = ![b,u,v] := by funext i; fin_cases i <;> rfl
  have e1 : (1:Fin 4).removeNth ![a,b,u,v] = ![a,u,v] := by funext i; fin_cases i <;> rfl
  have e2 : (2:Fin 4).removeNth ![a,b,u,v] = ![a,b,v] := by funext i; fin_cases i <;> rfl
  have e3 : (3:Fin 4).removeNth ![a,b,u,v] = ![a,b,u] := by funext i; fin_cases i <;> rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_four,e0,e1,e2,e3]
  simp [sub_eq_add_neg]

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

lemma project_derivative (hx : SmoothProj n d X) (p : family X d P)
    (mx : x ∈ X) (m : Tangent X d x u) (v) :
    P x (fderiv ℝ P x u (P x v)) = 0 := by
  let f := fun y => P y (P y v)
  let g := fun y => P y v
  have dg : ContDiff ℝ ∞ g := p.1.clm_apply contDiff_const
  have e : EqOn f g X := fun y hy => idem hx p hy v
  have q := tangent_same (p.1.clm_apply dg) dg e m
  rw [fderiv_clm_apply (p.1.differentiable (by simp) _) (dg.differentiable (by simp) _)] at q
  change P x (fderiv ℝ g x u) + fderiv ℝ P x u (P x v) = fderiv ℝ g x u at q
  have t := congrArg (P x) q
  rw [map_add,idem hx p mx,add_eq_left] at t
  exact t

lemma ClosedThree.first (hx : SmoothProj n d X) (p : family X d P) (c : ClosedThree X d P C)
    (mx : x ∈ X) (u v w) : C x ![P x u,v,w] = C x ![u,v,w] := by
  rw [←c.hor x mx (P x u),idem hx p mx,c.hor x mx]

lemma ClosedThree.middle (hx : SmoothProj n d X) (p : family X d P) (c : ClosedThree X d P C)
    (mx : x ∈ X) (u v w) : C x ![u,P x v,w] = C x ![u,v,w] := by
  rw [←c.hor x mx u (P x v),idem hx p mx,c.hor x mx]

lemma ClosedThree.last (hx : SmoothProj n d X) (p : family X d P) (c : ClosedThree X d P C)
    (mx : x ∈ X) (u v w) : C x ![u,v,P x w] = C x ![u,v,w] := by
  rw [←c.hor x mx u v (P x w),idem hx p mx,c.hor x mx]

lemma Harm.first (hx : SmoothProj n d X) (p : family X d P) (a : Harm X d P B)
    (mx : x ∈ X) (u v) : B x ![P x u,v] = B x ![u,v] := by
  rw [←a.hor x mx (P x u),idem hx p mx,a.hor x mx]

lemma Harm.last (hx : SmoothProj n d X) (p : family X d P) (a : Harm X d P B)
    (mx : x ∈ X) (u v) : B x ![u,P x v] = B x ![u,v] := by
  rw [←a.hor x mx u (P x v),idem hx p mx,a.hor x mx]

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

lemma flow_deriv (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ C)
    (x u v w : HSpace n) :
    fderiv ℝ (fun y => C y ![P y v,quarter n y v,w]) x u =
      C x ![P x v,quarter n u v,w] +
      C x ![fderiv ℝ P x u v,quarter n x v,w] +
      fderiv ℝ C x u ![P x v,quarter n x v,w] := by
  let E := HSpace n
  let F := E [⋀^Fin 1]→L[ℝ] ℂ
  let N := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ)
    (0:Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=1)).toContinuousLinearMap
  let D := ((ContinuousLinearMap.compL ℝ E F (E →L[ℝ] ℂ)) N).comp K
  let M := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=2)).toContinuousLinearMap
  let L := D.comp (M.flip w)
  have useL (A : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (p q : HSpace n) :
      L A p q = A ![p,q,w] := by
    change A (Fin.cons w (Fin.cons p (fun _ : Fin 1 => q))) = _
    rw [roll A w p q]
    congr 1
    funext i
    fin_cases i <;> rfl
  let G (y) := quarter n y v
  have eq : (fun y => C y ![P y v,quarter n y v,w]) =
      fun y => (L ∘ C) y (P y v) (G y) := by
    funext y
    exact (useL _ _ _).symm
  have lin : HasFDerivAt (⇑L ∘ C) (L.comp (fderiv ℝ C x)) x :=
    TraceTool.post_linear (G:= HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ)
      (s.differentiable (by simp) x).hasFDerivAt L
  have m := lin.differentiableAt
  have dq : HasFDerivAt G ((quarter n).flip v) x := ((quarter n).flip v).hasFDerivAt
  have dp := p.differentiable (by simp) x
  have k := dp.clm_apply (differentiableAt_const v)
  have de : fderiv ℝ (fun y => P y v) x u = fderiv ℝ P x u v := by
    rw [fderiv_clm_apply dp (differentiableAt_const v)]
    simp
  rw [eq,fderiv_clm_apply (m.clm_apply k) dq.differentiableAt,fderiv_clm_apply m k,
    lin.fderiv,dq.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    de,comp_apply,useL,add_assoc,G]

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

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

lemma Res.zero {f : HSpace n → ℝ} (s : Res f) : f 0 = 0 := by
  obtain ⟨L,h⟩ := s.lin
  rw [←h,_root_.map_zero]

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P) (c : ClosedThree X d P C)
  (mx : x ∈ X) (i : Tangent X d x u)

include hx p c mx i in
lemma flatK (w : HSpace n) :
    (∑ j : Idx n, r (C x ![P x (axis j),quarter n u (axis j),w])) = 0 := by
  let A (s t : HSpace n) := r (C x ![s,quarter n u t,w])
  have l (t) : Res (fun s => A s t) := res3 r _ _ _
  have b (s) : Res (A s) := (res3m r (C x) s w).comp (quarter n u)
  change (∑ j : Idx n, A (P x (axis j)) (axis j)) = _
  rw [←pass (p.2 _ mx) l b]
  apply Finset.sum_eq_zero
  intro j _
  have s := (p.2 _ mx).inside (axis j)
  have z : P x (quarter n u (P x (axis j))) = 0 := by
    rw [quarter_eq i.herm s.herm]
    exact parallel hx (p.2 _ mx) i s
  dsimp only [A]
  rw [←c.middle hx p mx,z]
  exact (res3m r (C x) (axis j) w).zero

include hx p c mx i in
lemma flatP (w : HSpace n) :
    (∑ j : Idx n, r (C x ![fderiv ℝ P x u (axis j),quarter n x (axis j),w])) = 0 := by
  let A (s t : HSpace n) := r (C x ![fderiv ℝ P x u s,quarter n x t,w])
  have l (t) : Res (fun s => A s t) := (res3 r (C x) _ w).comp (fderiv ℝ P x u)
  have b (s) : Res (A s) := (res3m r (C x) _ w).comp (quarter n x)
  have e (s t : HSpace n) : A s t = A s (P x t) := by
    dsimp only [A]
    rw [←commute hx (p.2 _ mx),c.middle hx p mx]
  calc
    _ = ∑ j : Idx n, A (axis j) (P x (axis j)) := Finset.sum_congr rfl fun _ _ => e _ _
    _ = ∑ j : Idx n, A (P x (axis j)) (axis j) := pass (p.2 _ mx) l b
    _ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [A]
      rw [←c.first hx p mx,project_derivative hx p mx i]
      exact (res3 r (C x) _ w).zero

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

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
open ContinuousAlternatingMap

def lambda (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) (r : ℂ →L[ℝ] ℝ) (w x : HSpace n) : ℝ :=
  ∑ j : Idx n, r (C x ![P x (axis j),quarter n x (axis j),w])

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P) (c : ClosedThree X d P C)
  (mx : x ∈ X) (i : Tangent X d x u)


lemma summand_sm (p : ContDiff ℝ ∞ P) (c : ContDiff ℝ ∞ C) (v w : HSpace n) :
    ContDiff ℝ ∞ (fun y => C y ![P y v,quarter n y v,w]) := by
  apply OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.eval_smooth (v:=fun y => ![P y v,quarter n y v,w]) c
  intro j
  fin_cases j
  · exact p.clm_apply contDiff_const
  · exact ((quarter n).flip v).contDiff
  · exact contDiff_const

lemma lambda_sm (p : ContDiff ℝ ∞ P) (c : ContDiff ℝ ∞ C) (w : HSpace n) :
    ContDiff ℝ ∞ (lambda P C r w) :=
  ContDiff.sum fun j _ => r.contDiff.comp (summand_sm p c (axis j) w)

include hx p c mx i in
lemma lambda_d (w : HSpace n) :
    fderiv ℝ (lambda P C r w) x u =
      ∑ j : Idx n, r (fderiv ℝ C x u ![P x (axis j),quarter n x (P x (axis j)),w]) := by
  let g (j : Idx n) (y : HSpace n) := C y ![P y (axis j),quarter n y (axis j),w]
  have d (j) : DifferentiableAt ℝ (g j) x :=
    (summand_sm p.1 c.sm (axis j) w).differentiable (by simp) x
  have dd (j) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (fun y => r (g j y)) x :=
    (r.differentiable _).comp _ (d j)
  change fderiv ℝ (fun y => ∑ j, r (g j y)) x u = _
  rw [fderiv_fun_sum dd,_root_.sum_apply]
  simp_rw [fun j => d_post (d j) u r]
  simp only [g,flow_deriv p.1 c.sm,map_add,Finset.sum_add_distrib,flatK r hx p c mx i,
    flatP r hx p c mx i,add_zero,zero_add]
  let A (s t : HSpace n) := r (fderiv ℝ C x u ![P x s,quarter n x t,w])
  have l (t) : Res (fun s => A s t) := (res3 r _ _ w).comp (P x)
  have b (s) : Res (A s) := (res3m r _ _ w).comp (quarter n x)
  have eq := (pass (p.2 _ mx) l b).symm
  simp only [A,idem hx p mx] at eq
  exact eq

lemma lambda_linear (p : ContDiff ℝ ∞ P) (c : ContDiff ℝ ∞ C) (x u : HSpace n) :
    Res (fun w => fderiv ℝ (lambda P C r w) x u) := by
  intro v
  have e : (fun y => ∑ j : Idx n, dot n (axis j) v * lambda P C r (axis j) y) =
      lambda P C r v := by
    funext y
    simp only [lambda,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => res3r r (C y) _ _ v
  dsimp only
  conv_rhs => rw [←e]
  have d (j : Idx n) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => dot n (axis j) v * lambda P C r (axis j) y) x :=
    (differentiableAt_const _).mul ((lambda_sm r p c _).differentiable (by simp) _)
  rw [fderiv_fun_sum d,_root_.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [dprod (differentiableAt_const _) ((lambda_sm r p c _).differentiable (by simp) _)]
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

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

variable (r : ℂ →L[ℝ] ℝ)

lemma res_d3 (C : AmbientForm (HSpace n) 3) (x u v w : HSpace n) :
    Res (fun y => r (fderiv ℝ C x y ![u,v,w])) :=
  expands (r.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ ![u,v,w]).comp
    (fderiv ℝ C x)))

lemma res_d2 (B : AmbientForm (HSpace n) 2) (x u v : HSpace n) :
    Res (fun y => r (fderiv ℝ B x y ![u,v])) :=
  expands (r.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ ![u,v]).comp
    (fderiv ℝ B x)))

def traceC (P : HSpace n → HSpace n →L[ℝ] HSpace n) (C : AmbientForm (HSpace n) 3)
    (r : ℂ →L[ℝ] ℝ) (x v w : HSpace n) :=
  ∑ i : Idx n, r (fderiv ℝ C x (quarter n x (P x (axis i))) ![axis i,v,w])

variable (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)

include hx p mx in
lemma projected_trace (C : AmbientForm (HSpace n) 3) (v w : HSpace n) :
    traceC P C r x v w =
      ∑ i : Idx n, r (fderiv ℝ C x (quarter n x (P x (axis i))) ![P x (axis i),v,w]) := by
  let A (a b : HSpace n) := r (fderiv ℝ C x (quarter n x (P x a)) ![b,v,w])
  have l (b) : Res (fun a => A a b) := ((res_d3 r C x b v w).comp (quarter n x)).comp (P x)
  have s (a) : Res (A a) := res3 r _ v w
  have h := (pass (p.2 _ mx) l s).symm
  simp only [A,idem hx p mx] at h
  exact h

include hx p mx in
lemma other_trace (C : AmbientForm (HSpace n) 3) (v w : HSpace n) :
    (∑ i : Idx n, r (fderiv ℝ C x (P x (axis i)) ![quarter n x (P x (axis i)),v,w])) =
      -traceC P C r x v w := by
  let A (a b : HSpace n) := r (fderiv ℝ C x (P x a) ![P x b,v,w])
  have l (b) : Res (fun a => A a b) := (res_d3 r C x _ v w).comp (P x)
  have s (a) : Res (A a) := (res3 r _ v w).comp (P x)
  have h := pass_skew (p.2 _ mx).selfadj l s
  simp only [A,commute hx (p.2 _ mx)] at h
  rw [projected_trace r hx p mx]
  exact h

lemma trace_left (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) (x w : HSpace n) : Res (fun v => traceC P C r x v w) := by
  intro v
  simp only [traceC,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => res3m r _ _ _ _

lemma trace_right (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) (x v : HSpace n) : Res (traceC P C r x v) := by
  intro w
  simp only [traceC,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => res3r r _ _ _ _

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

lemma commutator (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
    (c : ClosedThree X d P C) (mx : x ∈ X)
    (j : Tangent X d x v) (k : Tangent X d x w) :
    2 * traceC P C r x v w =
      fderiv ℝ (lambda P C r w) x v - fderiv ℝ (lambda P C r v) x w := by
  have h (i : Idx n) :
      r (fderiv ℝ C x (P x (axis i)) ![quarter n x (P x (axis i)),v,w]) -
      r (fderiv ℝ C x (quarter n x (P x (axis i))) ![P x (axis i),v,w]) +
      r (fderiv ℝ C x v ![P x (axis i),quarter n x (P x (axis i)),w]) -
      r (fderiv ℝ C x w ![P x (axis i),quarter n x (P x (axis i)),v]) = 0 := by
    rw [←map_sub,←map_add,←map_sub,←four,c.cl x mx,map_zero]
    intro l
    fin_cases l
    · exact (p.2 _ mx).inside _
    · exact ((p.2 _ mx).inside _).rot
    · exact j
    · exact k
  have e := Finset.sum_eq_zero (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,other_trace r hx p mx,
    ←projected_trace r hx p mx,←lambda_d r hx p c mx j,←lambda_d r hx p c mx k] at e
  linarith

lemma codivergence (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
    (a : Harm X d P B) (mx : x ∈ X) (w : HSpace n) :
    (∑ i : Idx n, r (fderiv ℝ B x (P x (axis i)) ![axis i,P x w])) = 0 := by
  let A (u v : HSpace n) := r (fderiv ℝ B x (P x u) ![v,P x w])
  have l (v) : Res (fun u => A u v) := (res_d2 r B x _ _).comp (P x)
  have b (u) : Res (A u) := res2 r _ _
  have eq := (pass (p.2 _ mx) l b).symm
  simp only [A,idem hx p mx] at eq
  rw [eq,←map_sum,a.cod x mx,map_zero]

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

variable {μ : Measure (HSpace n)} [IsFiniteMeasure μ] {m : ℕ}

def Vanish (μ : Measure (HSpace n)) (f : HSpace n → ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = 0

lemma Vanish.sum {ι : Type} [Fintype ι] (f : ι → HSpace n → ℝ)
    (a : ∀ i, Vanish μ (f i)) : Vanish μ (fun x => ∑ i, f i x) := by
  have h (i : ι) (_ : i ∈ Finset.univ) := (a i).1
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ h]
  exact Finset.sum_eq_zero fun i _ => (a i).2

lemma vanishing {F : HSpace n → HSpace n → ℝ} (hx : SmoothProj n d X) (p : family X d P)
    (H : Atlas X (metric n) m μ) (j : Respect X P J)
    (s : ∀ v, ContDiff ℝ ∞ (fun y => F y v))
    (a : ∀ x ∈ X, Res (F x)) (h : ∀ x ∈ X, ∀ v, F x (P x v) = F x v) :
    Vanish μ (fun x => ∑ i : Idx n, fderiv ℝ (fun y => F y (axis i)) x (J x (P x (axis i)))) := by
  refine ⟨H.full.integrable ?_,integrated hx p H j s a h⟩
  apply continuous_finsetSum
  intro i _
  exact ((s (axis i)).continuous_fderiv (by simp)).clm_apply
    (j.sm.continuous.clm_apply (p.1.continuous.clm_apply continuous_const))

def firstFlux (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2)
    (C : AmbientForm (HSpace n) 3) (r : ℂ →L[ℝ] ℝ) (x : HSpace n) : ℝ :=
  ∑ j : Idx n, ∑ k : Idx n, ∑ i : Idx n, fderiv ℝ (fun y =>
    r (C y ![axis i,axis j,axis k]) * r (B y ![axis j,axis k])) x (quarter n x (P x (axis i)))

def secondFlux (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2)
    (C : AmbientForm (HSpace n) 3) (r : ℂ →L[ℝ] ℝ) (x : HSpace n) : ℝ :=
  ∑ k : Idx n, ∑ j : Idx n, fderiv ℝ (fun y =>
    r (B y ![axis j,axis k]) * lambda P C r (axis k) y) x (P x (axis j))

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
  (a : Harm X d P B) (c : ClosedThree X d P C) (mx : x ∈ X)

variable (H : Atlas X (metric n) m μ)

include hx p a c H in
lemma first_zero_flux : Vanish μ (firstFlux P B C r) := by
  unfold firstFlux
  refine Vanish.sum (fun j x => ∑ k : Idx n, ∑ i : Idx n, fderiv ℝ (fun y =>
    r (C y ![axis i,axis j,axis k]) * r (B y ![axis j,axis k])) x (quarter n x (P x (axis i)))) ?_
  intro j
  refine Vanish.sum (fun k x => ∑ i : Idx n, fderiv ℝ (fun y =>
    r (C y ![axis i,axis j,axis k]) * r (B y ![axis j,axis k])) x (quarter n x (P x (axis i)))) ?_
  intro k
  apply vanishing (F:=fun y v => r (C y ![v,axis j,axis k]) * r (B y ![axis j,axis k]))
    hx p H (quarter_ok hx p)
  · exact fun _ => (sm_calm c.sm _ r).mul (sm_calm a.sm _ r)
  · exact fun y _ => (res3 r (C y) _ _).scale _
  · intro y my v
    rw [c.first hx p my]

include hx p a c H in
lemma second_zero_flux : Vanish μ (secondFlux P B C r) := by
  unfold secondFlux
  refine Vanish.sum (fun k x => ∑ j : Idx n, fderiv ℝ (fun y =>
    r (B y ![axis j,axis k]) * lambda P C r (axis k) y) x (P x (axis j))) ?_
  intro k
  apply vanishing (F:=fun y v => r (B y ![v,axis k]) * lambda P C r (axis k) y)
    hx p H (plain_ok X P)
  · exact fun _ => (sm_calm a.sm _ r).mul (lambda_sm r p.1 c.sm _)
  · exact fun y _ => (res2 r (B y) _).scale _
  · intro y my v
    rw [a.first hx p my]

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

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
  (a : Harm X d P B) (c : ClosedThree X d P C) (mx : x ∈ X)

lemma lambda_res (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) (x : HSpace n) :
    Res (fun w => lambda P C r w x) := by
  intro v
  simp only [lambda,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => res3r r _ _ _ _

include hx p c mx in
lemma lambda_hor (w) : lambda P C r (P x w) x = lambda P C r w x := by
  simp only [lambda,c.last hx p mx]

include hx p a c mx in
lemma discarded :
    ∑ k : Idx n, ∑ j : Idx n,
      lambda P C r (axis k) x * r (fderiv ℝ B x (P x (axis j)) ![axis j,axis k]) = 0 := by
  trans ∑ k : Idx n, ∑ j : Idx n,
      lambda P C r (axis k) x * r (fderiv ℝ B x (P x (axis j)) ![axis j,P x (axis k)])
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_comm (lambda P C r _ x)]
    exact transfer (p.2 _ mx) (res2r r (fderiv ℝ B x (P x (axis j))) (axis j))
      (lambda_res r P C x) (lambda_hor r hx p c mx)
  simp only [← Finset.mul_sum,codivergence r hx p a mx,mul_zero,Finset.sum_const_zero]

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

lemma skew_trace {ι : Type} [Fintype ι] (T U V : ι → ι → ℝ)
    (sk : ∀ i j, V j i = -V i j) (e : ∀ i j, 2 * T i j = U i j - U j i) :
    ∑ i, ∑ j, T i j * V i j = ∑ i, ∑ j, U i j * V i j := by
  have flip : ∑ i, ∑ j, U j i * V i j = -∑ i, ∑ j, U i j * V i j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [sk i j,mul_neg]
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  simp only [Finset.mul_sum,← mul_assoc,e,sub_mul,Finset.sum_sub_distrib,flip]
  simp only [two_mul,add_mul,sub_neg_eq_add,Finset.sum_add_distrib]

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
  (a : Harm X d P B) (c : ClosedThree X d P C) (mx : x ∈ X)

include hx p a c mx in
lemma contract_lambda :
    ∑ j : Idx n, ∑ k : Idx n, r (B x ![axis j,axis k]) * traceC P C r x (axis j) (axis k) =
    ∑ k : Idx n, ∑ j : Idx n, r (B x ![axis j,axis k]) *
      fderiv ℝ (lambda P C r (axis k)) x (P x (axis j)) := by
  let b (u v : HSpace n) := r (B x ![u,v])
  let t := traceC P C r x
  let D (u v : HSpace n) := fderiv ℝ (lambda P C r v) x u
  let e (i : Idx n) := P x (axis i)
  have h := project_pairs (p.2 _ mx) t b (trace_left r P C x) (trace_right r P C x)
    (res2 r (B x)) (res2r r (B x))
    (fun u v => congrArg r (a.first hx p mx u v)) (fun u v => congrArg r (a.last hx p mx u v))
  have k := skew_trace (fun i j => t (e i) (e j)) (fun i j => D (e i) (e j))
    (fun i j => b (axis i) (axis j))
    (fun i j => by unfold b; rw [swap2 (B x) (axis i) (axis j),map_neg])
    (fun _ _ => commutator r hx p c mx ((p.2 _ mx).inside _) ((p.2 _ mx).inside _))
  conv_rhs => rw [Finset.sum_comm]
  simp only [mul_comm (r (B x _))]
  refine h.trans (k.trans ?_)
  refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
  exact transfer (p.2 _ mx) (lambda_linear r p.1 c.sm x (e i)) (res2r r (B x) (axis i))
    (fun v => congrArg r (a.last hx p mx (axis i) v))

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

lemma rotate_three {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma alt_three {ι : Type} [Fintype ι] (f g : ι → ι → ι → ℝ)
    (sym : ∀ i j k, g j k i = g i j k)
    (a : ∀ i j k, g i j k = -(f i j k + f j k i + f k i j)) :
    (∑ i, ∑ j, ∑ k, g i j k ^ 2) = -3 * (∑ i, ∑ j, ∑ k, f i j k * g i j k) := by
  let t := fun i j k => f i j k * g i j k
  have h (i j k) : g i j k ^ 2 = -(t i j k + t j k i + t k i j) := by
    unfold t
    rw [sym j k i,sym i j k,a]
    ring
  have e := rotate_three t
  have b := rotate_three (fun i j k => t j k i)
  simp only [h,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [b,e]
  change -( (∑ i, ∑ j, ∑ k, t i j k) + _ + _) = -3 * (∑ i, ∑ j, ∑ k, t i j k)
  ring

def massThree (C : AmbientForm (HSpace n) 3) (r : ℂ →L[ℝ] ℝ) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, ∑ j : Idx n, ∑ k : Idx n, (r (C x ![axis i,axis j,axis k])) ^ 2

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
  (a : Harm X d P B) (c : ClosedThree X d P C) (mx : x ∈ X)

include hx p c mx in
lemma mass_eq (src : Source X d B C) :
    massThree C r x = -3 * (∑ j : Idx n, ∑ k : Idx n, ∑ i : Idx n,
      r (C x ![axis i,axis j,axis k]) *
      r (fderiv ℝ B x (quarter n x (P x (axis i))) ![axis j,axis k])) := by
  let e (i : Idx n) := P x (axis i)
  let z (i : Idx n) := fderiv ℝ B x (quarter n x (e i))
  let f (i j k : Idx n) := r (z i ![e j,e k])
  let g (i j k : Idx n) := r (C x ![axis i,axis j,axis k])
  have sym (i j k) : g j k i = g i j k := congrArg r (roll (C x) _ _ _)
  have b (i j k) : g i j k = -(f i j k + f j k i + f k i j) := by
    have h := congrArg r (src x mx (e i) (e j) (e k) ((p.2 _ mx).inside _)
      ((p.2 _ mx).inside _) ((p.2 _ mx).inside _))
    simp only [e,c.hor x mx,map_add,map_neg] at h
    exact h
  refine (alt_three f g sym b).trans ?_
  congr 1
  rw [←rotate_three (fun j k i : Idx n => r (C x ![axis i,axis j,axis k]) *
    r (fderiv ℝ B x (quarter n x (P x (axis i))) ![axis j,axis k]))]
  refine Finset.sum_congr rfl fun i _ => Eq.symm ?_
  simp only [mul_comm (r (C x _))]
  exact project_pairs (p.2 _ mx) (fun u v => r (z i ![u,v]))
    (fun u v => r (C x ![axis i,u,v])) (res2 r (z i)) (res2r r (z i))
    (res3m r (C x) (axis i)) (res3r r (C x) (axis i))
    (fun u v => congrArg r (c.middle hx p mx (axis i) u v))
    (fun u v => congrArg r (c.last hx p mx (axis i) u v))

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

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
  (a : Harm X d P B) (c : ClosedThree X d P C) (mx : x ∈ X)

include hx p a c mx in
lemma lambda_second :
    secondFlux P B C r x =
      ∑ j : Idx n, ∑ k : Idx n, r (B x ![axis j,axis k]) * traceC P C r x (axis j) (axis k) := by
  rw [contract_lambda r hx p a c mx]
  unfold secondFlux
  simp only [dprod ((sm_calm a.sm _ r).differentiable (by simp) _)
    ((lambda_sm r p.1 c.sm _).differentiable (by simp) _),d_calm a.sm,
    Finset.sum_add_distrib, discarded r hx p a c mx,add_zero]

include hx p a c mx in
lemma mass_flux (src : Source X d B C) :
    massThree C r x = -3 * (firstFlux P B C r x - secondFlux P B C r x) := by
  rw [mass_eq r hx p c mx src,lambda_second r hx p a c mx]
  unfold firstFlux traceC
  simp only [dprod ((sm_calm c.sm _ r).differentiable (by simp) _)
    ((sm_calm a.sm _ r).differentiable (by simp) _),d_calm c.sm,d_calm a.sm,
    Finset.sum_add_distrib,Finset.mul_sum,add_sub_cancel_right]

include hx p a c in
lemma integrated_mass {μ : Measure (HSpace n)} [IsFiniteMeasure μ] {m : ℕ}
    (H : Atlas X (metric n) m μ) (src : Source X d B C) :
    Vanish μ (massThree C r) := by
  have s := first_zero_flux r hx p a c H
  have t := second_zero_flux r hx p a c H
  have e : massThree C r =ᵐ[μ] (fun x => -3 * (firstFlux P B C r x - secondFlux P B C r x)) := by
    filter_upwards [H.full.carried] with x mx using mass_flux r hx p a c mx src
  refine ⟨((s.1.sub t.1).const_mul (-3)).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_const_mul,integral_sub s.1 t.1,s.2,t.2,sub_zero,mul_zero]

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

lemma zero_pointwise {μ : Measure (HSpace n)} [IsFiniteMeasure μ] (h : WeakGraph.Full μ X)
    {f : HSpace n → ℝ} (c : Continuous f) (p : 0 ≤ f) (e : Vanish μ f) (mx : x ∈ X) :
    f x = 0 := by
  have b : μ {y | f y ≠ 0} = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg p e.1).mp e.2)
  by_contra m
  exact (h.positive (isOpen_ne_fun c (continuous_const (y:=(0:ℝ)))) ⟨x,mx,m⟩).ne'
    ((measureReal_eq_zero_iff).mpr b)

lemma mass_cont (s : ContDiff ℝ ∞ C) (r : ℂ →L[ℝ] ℝ) :
    Continuous (massThree C r) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (sm_calm s _ r).continuous.pow 2

lemma all_axes (r : ℂ →L[ℝ] ℝ) (e : massThree C r x = 0) (i j k : Idx n) :
    r (C x ![axis i,axis j,axis k]) = 0 := by
  unfold massThree at e
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))).mp e i (Finset.mem_univ i)
  have b := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp a j (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp b k (Finset.mem_univ k))

lemma Res.kill {f : HSpace n → ℝ} (a : Res f) (b : ∀ i, f (axis i) = 0) (v : HSpace n) :
    f v = 0 := by
  rw [←a v]
  simp only [b,mul_zero,Finset.sum_const_zero]

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)
  (a : Harm X d P B) (c : ClosedThree X d P C) (mx : x ∈ X)

include hx p a c mx in
lemma kill_source (hd : 1 ≤ d) (src : Source X d B C) (u v w : HSpace n) :
    C x ![u,v,w] = 0 := by
  obtain ⟨μ,fin,H⟩ := VolumePatch.construct (FiberPiece.projective_compact hx.1) (covered hx hd)
  have h (r : ℂ →L[ℝ] ℝ) : r (C x ![u,v,w]) = 0 := by
    have z : 0 ≤ massThree C r := fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e := zero_pointwise H.full (mass_cont c.sm r) z (integrated_mass r hx p a c H src) mx
    exact (res3 r (C x) v w).kill (fun i => (res3m r (C x) (axis i) w).kill
      (fun j => (res3r r (C x) (axis i) (axis j)).kill (all_axes r e i j) w) v) u
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

end
end OrthFrame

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

include hx p in
lemma green_index [IsFiniteMeasure μ] (H : Atlas X (metric n) m μ)
    (s : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ G) (a : Hor X P A)
    (t : Fin q → HSpace n) :
    Vanish μ (fun x =>
      (∑ i : Idx n, r (fderiv ℝ G x (axis i) t) * r (A x (Matrix.vecCons (axis i) t))) +
      r (contract P A x t) * r (G x t)) := by
  let F := fun y v => r (A y (Matrix.vecCons v t)) * r (G y t)
  have u := vanishing (F:=F) hx p H (plain_ok X P)
    (fun v => (sm_calm s _ r).mul (sm_calm b _ r))
    (fun y _ => (res_head r (A y) t).scale _)
    (fun y my v => by unfold F; rw [a.head hx p my])
  apply u.congr
  filter_upwards [H.full.carried] with x mx
  change (∑ i : Idx n, fderiv ℝ (fun y => F y (axis i)) x (P x (axis i))) = _
  simp only [F,dprod ((sm_calm s _ r).differentiable (by simp) _)
    ((sm_calm b _ r).differentiable (by simp) _),d_calm s,d_calm b,Finset.sum_add_distrib,
    mul_comm (r (A x _)),mul_comm (r (G x _)),← Finset.sum_mul,contract_fixed r hx p mx]
  exact congrArg (· + r (contract P A x t) * r (G x t))
    (transfer (p.2 _ mx) (res_d r G x t) (res_head r (A x) t)
      (fun v => congrArg r (a.head hx p mx v t))).symm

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

lemma exterior_two (F : AmbientForm (HSpace n) 1) (x u v : HSpace n) :
    extDeriv F x ![u,v] = fderiv ℝ F x u ![v] - fderiv ℝ F x v ![u] := by
  have e₀ : (0:Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have e₁ : (1:Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_two,e₀,e₁]
  simp [sub_eq_add_neg]

variable (r : ℂ →L[ℝ] ℝ)

lemma pair₂_ext (F : AmbientForm (HSpace n) 1) (B : AmbientForm (HSpace n) 2) (x : HSpace n) :
    pair₂ r (extDeriv F) B x = 2 *
      ∑ j : Idx n, ∑ i : Idx n, r (fderiv ℝ F x (axis i) ![axis j]) * r (B x ![axis i,axis j]) := by
  let f (i j : Idx n) := r (fderiv ℝ F x (axis i) ![axis j]) * r (B x ![axis i,axis j])
  have h (i j : Idx n) : r (extDeriv F x ![axis i,axis j]) * r (B x ![axis i,axis j]) =
      f i j + f j i := by
    unfold f
    rw [exterior_two,map_sub,swap2 (B x) (axis i) (axis j),map_neg]
    ring
  simp only [pair₂,h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=f)]
  exact (two_mul _).symm

lemma pair₃_ext (B : AmbientForm (HSpace n) 2) (C : AmbientForm (HSpace n) 3) (x : HSpace n) :
    pair₃ r (extDeriv B) C x = 3 *
      ∑ j : Idx n, ∑ k : Idx n, ∑ i : Idx n,
        r (fderiv ℝ B x (axis i) ![axis j,axis k]) * r (C x ![axis i,axis j,axis k]) := by
  let f (i j k : Idx n) :=
    r (fderiv ℝ B x (axis i) ![axis j,axis k]) * r (C x ![axis i,axis j,axis k])
  have h (i j k : Idx n) :
      r (extDeriv B x ![axis i,axis j,axis k]) * r (C x ![axis i,axis j,axis k]) =
      f i j k + f j k i + f k i j := by
    unfold f
    rw [TraceTool.three,map_add,map_add,roll (C x) (axis j) (axis k) (axis i),
      roll (C x) (axis i) (axis j) (axis k),add_mul,add_mul]
  have e := rotate_three f
  have b := rotate_three (fun i j k => f j k i)
  simp only [pair₃,h,Finset.sum_add_distrib]
  change _ = 3 * ∑ j, ∑ k, ∑ i, f i j k
  rw [b,e]
  ring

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)

variable [IsFiniteMeasure μ] (H : Atlas X (metric n) m μ)

include H hx p in
theorem green_two (s : ContDiff ℝ ∞ B) (b : ContDiff ℝ ∞ F)
    (a : Hor X P B) (g : Hor X P F) :
    Vanish μ (fun y => pair₂ r (extDeriv F) B y + 2 * pair₁ r (co P B) F y) := by
  let f (j : Idx n) (y : HSpace n) :=
    (∑ i : Idx n, r (fderiv ℝ F y (axis i) ![axis j]) * r (B y ![axis i,axis j])) +
    r (contract P B y ![axis j]) * r (F y ![axis j])
  have z : Vanish μ (fun y => ∑ j, f j y) :=
    Vanish.sum f (fun j => green_index r hx p H s b a ![axis j])
  apply (z.scale 2).congr
  filter_upwards [H.full.carried] with y my
  rw [pair₂_ext,co,←pair₁_project r hx p my _ g]
  simp only [f,Finset.sum_add_distrib,mul_add,pair₁]

include H hx p in
theorem green_three (s : ContDiff ℝ ∞ C) (b : ContDiff ℝ ∞ B)
    (a : Hor X P C) (g : Hor X P B) :
    Vanish μ (fun y => pair₃ r (extDeriv B) C y + 3 * pair₂ r (co P C) B y) := by
  let f (j k : Idx n) (y : HSpace n) :=
    (∑ i : Idx n, r (fderiv ℝ B y (axis i) ![axis j,axis k]) *
      r (C y ![axis i,axis j,axis k])) +
    r (contract P C y ![axis j,axis k]) * r (B y ![axis j,axis k])
  have z : Vanish μ (fun y => ∑ j, ∑ k, f j k y) :=
    Vanish.sum (fun j y => ∑ k, f j k y)
      (fun j => Vanish.sum (f j) (fun k => green_index r hx p H s b a ![axis j,axis k]))
  apply (z.scale 3).congr
  filter_upwards [H.full.carried] with y my
  rw [pair₃_ext,co,←pair₂_project r hx p my _ g]
  simp only [f,Finset.sum_add_distrib,mul_add,pair₂]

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)


include hx p in
lemma co_exact_orth [IsFiniteMeasure μ] (H : Atlas X (metric n) m μ)
    (s : ContDiff ℝ ∞ C) (a : Hor X P C) (f : ContDiff ℝ ∞ F) :
    Vanish μ (fun y => pair₂ r (extDeriv F) (co P C) y) := by
  let B := restrictForm P (extDeriv F)
  have d : OnTangent X d B := closed_project hx p f
  have z := green_three r hx p H s (restricted_sm p.1 (deriv_sm f)) a (restrict_hor hx p _)
  apply (z.scale (1/3)).congr
  filter_upwards [H.full.carried] with y my
  have e : pair₃ r (extDeriv B) C y = 0 := by
    rw [pair₃_project r hx p my _ a]
    have eq (v) : restrictForm P (extDeriv B) y v = 0 :=
      d y my (P y ∘ v) (fun i => (p.2 _ my).inside _)
    simp only [pair₃,eq,_root_.map_zero,zero_mul,Finset.sum_const_zero]
  change 1/3 * (pair₃ r (extDeriv B) C y + 3 * pair₂ r (co P C) B y) = _
  rw [e,zero_add,←mul_assoc,show (1:ℝ)/3 * 3 = 1 from by norm_num,one_mul,
    pair₂_project r hx p my (extDeriv F) (co_hor hx p C)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end OrthFrame

end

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


def spin (B : AmbientForm (HSpace n) 2) := cross B + (-1:ℂ) • B

lemma spin_at (B : AmbientForm (HSpace n) 2) (x v w : HSpace n) :
    spin B x ![v,w] = B x ![quarter n x v,w] + B x ![v,quarter n x w] := by
  simp only [spin,cross,alter,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply,OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.compose_two,
    _root_.add_apply,plain,ContinuousLinearMap.id_apply,expand_two,smul_eq_mul]
  ring

lemma spin_sm (s : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (spin B) :=
  (cross_sm s).add (s.const_smul (-1:ℂ))

lemma spin_hor (hx : SmoothProj n d X) (p : family X d P) (b : Hor X P B) :
    Hor X P (spin B) := by
  apply hor2
  intro x mx u v
  rw [spin_at,spin_at,←commute hx (p.2 x mx),←commute hx (p.2 x mx),b.two mx,b.two mx]

lemma spin_closed (hx : SmoothProj n d X) (p : family X d P) (hd : 1 ≤ d)
    (b : Harm X d P B) : OnTangent X d (spin B) := by
  intro x mx v hv
  obtain ⟨C,c,src⟩ := projected_cross hx p b
  have eq : extDeriv (cross B) x v = 0 := by
    have k := src x mx _ _ _ (hv 0) (hv 1) (hv 2)
    have e := cross_cyclic hx p b mx (hv 0) (hv 1) (hv 2)
    exact (congrArg (extDeriv (cross B) x)
      (show v = ![v 0,v 1,v 2] from by funext i; fin_cases i <;> rfl)).trans
        (e.trans (k.symm.trans (kill_source hx p b c mx hd src _ _ _)))
  have h : ContDiff ℝ ∞ ((-1:ℂ) • B) := b.sm.const_smul (-1:ℂ)
  rw [spin,extDeriv_add ((cross_sm b.sm).differentiable (by simp) x)
      (h.differentiable (by simp) x),
    ContinuousAlternatingMap.add_apply,OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1.scale_diff,
    ContinuousAlternatingMap.smul_apply,eq,b.cl x mx v hv,smul_zero,zero_add]

lemma quarter_twice (w : Tangent X d x u) :
    quarter n x (quarter n x u) = -u := by
  obtain ⟨U,g,h,t,ht,rfl,v,rfl⟩ := w
  rw [quarter_rot h ht,quarter_rot h ht,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

lemma twice_first (hx : SmoothProj n d X) (p : family X d P) (b : Hor X P B)
    (mx : x ∈ X) (v w) : B x ![quarter n x (quarter n x v),w] = - B x ![v,w] := by
  rw [←b.left hx p mx,commute hx (p.2 x mx),commute hx (p.2 x mx),
    quarter_twice ((p.2 x mx).inside v)]
  change (B x).curryLeft (-P x v) ![w] = _
  rw [map_neg,ContinuousAlternatingMap.neg_apply]
  exact congrArg Neg.neg (b.left hx p mx v w)

variable {A : AmbientForm (HSpace n) 2}
  (r s : ℂ →L[ℝ] ℝ)

lemma orth [IsFiniteMeasure μ] (hx : SmoothProj n d X) (p : family X d P)
    (H : Atlas X (metric n) m μ) (k : ContDiff ℝ ∞ C) (a : Hor X P C)
    (t : ContDiff ℝ ∞ B) (b : Hor X P B) (dB : OnTangent X d B) :
    Vanish μ (pair₂ r (co P C) B) := by
  have z := green_three r hx p H k t a b
  apply (z.scale (1/3)).congr
  filter_upwards [H.full.carried] with y my
  have e : pair₃ r (extDeriv B) C y = 0 := by
    rw [pair₃_project r hx p my _ a]
    have eq (v) : restrictForm P (extDeriv B) y v = 0 :=
      dB y my (P y ∘ v) (fun i => (p.2 _ my).inside _)
    simp only [pair₃,eq,_root_.map_zero,zero_mul,Finset.sum_const_zero]
  rw [e,zero_add,←mul_assoc,show (1:ℝ)/3 * 3 = 1 from by norm_num,one_mul]

def mixed (A B : AmbientForm (HSpace n) 2) (x : HSpace n) : ℝ :=
  ∑ j : Idx n, ∑ i : Idx n, r (A x ![axis i,axis j]) * s (B x ![axis i,axis j])

lemma orth_mixed [IsFiniteMeasure μ] (hx : SmoothProj n d X) (p : family X d P)
    (H : Atlas X (metric n) m μ) (k : ContDiff ℝ ∞ C) (a : Hor X P C)
    (t : ContDiff ℝ ∞ B) (b : Hor X P B) (dB : OnTangent X d B) (z : ℂ)
    (hs : ∀ y, s y = r (z*y)) :
    Vanish μ (mixed r s (co P C) B) := by
  have q : Hor X P (z • B) := by
    apply hor2
    intro x mx u v
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,b.two mx]
  have f : OnTangent X d (z • B) := by
    intro x mx v hv
    rw [OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1.scale_diff,ContinuousAlternatingMap.smul_apply,dB x mx v hv,smul_zero]
  apply (orth r hx p H k a (t.const_smul z) q f).congr
  filter_upwards with y
  unfold pair₂ mixed
  rw [Finset.sum_comm]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,hs]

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


variable (r s : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 2)

lemma Res.times {f : HSpace n → ℝ} (q : Res f) (c : ℝ) : Res (fun u => c * f u) := by
  simp_rw [mul_comm c]
  exact q.scale c

lemma skew_row (a : ProjectiveFrame.SelfAdj x) (v : HSpace n) :
    ∑ i : Idx n, r (A x ![axis i,v]) * s (B x ![quarter n x (axis i),v]) =
    - ∑ i : Idx n, r (A x ![quarter n x (axis i),v]) * s (B x ![axis i,v]) :=
  pass_skew (A:=fun u w => r (A x ![u,v]) * s (B x ![w,v])) a
    (fun _ => (res2 r (A x) v).scale _) (fun _ => (res2 s (B x) v).times _)

lemma square_row (hx : SmoothProj n d X) (p : family X d P) (b : Hor X P B) (mx : x ∈ X)
    (v : HSpace n) :
    ∑ i : Idx n, r (A x ![quarter n x (axis i),v]) * r (B x ![quarter n x (axis i),v]) =
    ∑ i : Idx n, r (A x ![axis i,v]) * r (B x ![axis i,v]) := by
  have k := pass_skew
    (A:=fun u w => r (A x ![u,v]) * r (B x ![quarter n x w,v])) (p.2 x mx).selfadj
    (fun _ => (res2 r (A x) v).scale _)
    (fun _ => ((res2 r (B x) v).comp (quarter n x)).times _)
  simp only [twice_first hx p b mx,map_neg,mul_neg,Finset.sum_neg_distrib,neg_inj] at k
  exact k.symm

def turnPair (x : HSpace n) : ℝ :=
  ∑ j : Idx n, ∑ i : Idx n,
    r (A x ![axis i,axis j]) * s (B x ![quarter n x (axis i),axis j])

lemma mixed_spin (x : HSpace n) :
    mixed r s A (spin B) x = 2 * turnPair r s A B x := by
  have e (i j : Idx n) :
      r (A x ![axis i,axis j]) * s (B x ![axis i,quarter n x (axis j)]) =
      r (A x ![axis j,axis i]) * s (B x ![quarter n x (axis j),axis i]) := by
    rw [swap2 (A x) (axis i),swap2 (B x) (axis i),map_neg,map_neg,neg_mul_neg]
  simp only [mixed,spin_at,map_add,mul_add,Finset.sum_add_distrib]
  simp_rw [e]
  exact (congrArg (fun t => turnPair r s A B x + t)
    (Finset.sum_comm (f:=fun j i : Idx n =>
      r (A x ![axis j,axis i]) * s (B x ![quarter n x (axis j),axis i])))).trans
    (two_mul _).symm

def defect (x u v : HSpace n) : ℝ :=
  r (A x ![quarter n x u,v]) - s (A x ![u,v])

def defectPair (x : HSpace n) : ℝ :=
  ∑ j : Idx n, ∑ i : Idx n, defect r s A x (axis i) (axis j) * defect r s B x (axis i) (axis j)

lemma expand_defect (hx : SmoothProj n d X) (p : family X d P) (b : Hor X P B) (mx : x ∈ X) :
    defectPair r s A B x =
      mixed r r A B x + mixed s s A B x +
        (1/2) * mixed r s A (spin B) x + (-1/2) * mixed s r A (spin B) x := by
  rw [mixed_spin,mixed_spin]
  have e (i j : Idx n) :
      defect r s A x (axis i) (axis j) * defect r s B x (axis i) (axis j) =
      (r (A x ![quarter n x (axis i),axis j]) * r (B x ![quarter n x (axis i),axis j]) +
        s (A x ![axis i,axis j]) * s (B x ![axis i,axis j])) -
        r (A x ![quarter n x (axis i),axis j]) * s (B x ![axis i,axis j]) -
        s (A x ![axis i,axis j]) * r (B x ![quarter n x (axis i),axis j]) := by
    unfold defect
    ring
  simp only [defectPair,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    square_row r A B hx p b mx]
  have a := (p.2 x mx).selfadj
  simp_rw [←neg_eq_iff_eq_neg.mpr (skew_row r s A B a _)]
  simp only [Finset.sum_neg_distrib,turnPair,mixed]
  ring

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


variable (r s : ℂ →L[ℝ] ℝ)

lemma independent_spin [IsFiniteMeasure μ] (hx : SmoothProj n d X) (p : family X d P)
    (hd : 1 ≤ d) (H : Atlas X (metric n) m μ)
    (k : ContDiff ℝ ∞ C) (a : Hor X P C) (b : Harm X d P B)
    (z : ℂ) (hs : ∀ y, s y = r (z*y)) (hr : ∀ y, r y = s (-z*y)) :
    Vanish μ (defectPair r s (co P C) B) := by
  have t := hor2 b.hor
  have d₁ := spin_sm b.sm
  have d₂ := spin_hor hx p t
  have d₃ := spin_closed hx p hd b
  have e := orth_mixed r r hx p H k a b.sm t b.cl 1 (fun y => by rw [one_mul])
  have f := orth_mixed s s hx p H k a b.sm t b.cl 1 (fun y => by rw [one_mul])
  have g := orth_mixed r s hx p H k a d₁ d₂ d₃ z hs
  have i := orth_mixed s r hx p H k a d₁ d₂ d₃ (-z) hr
  apply (((e.plus f).plus (g.scale (1/2))).plus (i.scale (-1/2))).congr
  filter_upwards [H.full.carried] with x mx
  exact (expand_defect r s (co P C) B hx p t mx).symm

lemma defect_cont (t : ContDiff ℝ ∞ B) (u v : HSpace n) :
    Continuous (fun x => defect r s B x u v) := by
  let g (y : HSpace n) := ![quarter n y u,v]
  have h : ∀ i, ContDiff ℝ ∞ (fun x => g x i) := by
    intro i
    fin_cases i
    · exact (quarter n).contDiff.clm_apply contDiff_const
    · exact contDiff_const
  have b := OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.eval_smooth (v:=g) t h
  exact (r.continuous.comp b.continuous).sub (sm_calm t ![u,v] s).continuous

lemma defect_zero (q : defectPair r s B B x = 0) (u v : HSpace n) :
    defect r s B x u v = 0 := by
  have a (i j : Idx n) : defect r s B x (axis i) (axis j) = 0 := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))).mp q j (Finset.mem_univ j)
    have t := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => mul_self_nonneg _)).mp e i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((pow_two _).trans t)
  have left : Res (fun w => defect r s B x w v) := by
    intro w
    simp only [defect,mul_sub,Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) ((res2 r (B x) v).comp (quarter n x) w) (res2 s (B x) v w)
  apply left.kill
  intro i
  have right : Res (fun w => defect r s B x (axis i) w) := by
    intro w
    simp only [defect,mul_sub,Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (res2r r (B x) (quarter n x (axis i)) w) (res2r s (B x) (axis i) w)
  exact right.kill (a i) v

lemma recover (hx : SmoothProj n d X) (p : family X d P)
    (hd : 1 ≤ d) (k : ContDiff ℝ ∞ C) (a : Hor X P C) (b : Harm X d P B)
    (z : ℂ) (hs : ∀ y, s y = r (z*y)) (hr : ∀ y, r y = s (-z*y))
    (e : ∀ y ∈ X, ∀ u v, defect r s (co P C) y u v = - defect r s B y u v)
    (mx : x ∈ X) (u v) : defect r s B x u v = 0 := by
  obtain ⟨μ,fin,H⟩ := VolumePatch.construct (FiberPiece.projective_compact hx.1) (covered hx hd)
  have h : Vanish μ (defectPair r s B B) := by
    apply ((independent_spin r s hx p hd H k a b z hs hr).scale (-1)).congr
    filter_upwards [H.full.carried] with y my
    simp only [defectPair,e y my,neg_mul,Finset.sum_neg_distrib,one_mul,neg_neg]
  have c : Continuous (defectPair r s B B) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      (defect_cont r s b.sm _ _).mul (defect_cont r s b.sm _ _)
  exact defect_zero r s (zero_pointwise H.full c
    (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) h mx) u v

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

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


lemma eigen_recover (hx : SmoothProj n d X) (p : family X d P) (hd : 1 ≤ d)
    {A : AmbientForm (HSpace n) 2} (k : ContDiff ℝ ∞ C) (a : Hor X P C)
    (b : Harm X d P B) {z : ℂ} (q : z*z = -1)
    (e : ∀ y ∈ X, ∀ u v, co P C y ![u,v] = A y ![u,v] - B y ![u,v])
    (w : ∀ y ∈ X, ∀ u v, A y ![quarter n y u,v] = z * A y ![u,v])
    (mx : x ∈ X) (u v) : B x ![quarter n x u,v] = z * B x ![u,v] := by
  have g (r : ℂ →L[ℝ] ℝ) : r (B x ![quarter n x u,v]) = r (z * B x ![u,v]) := by
    let s := r.comp (z • ContinuousLinearMap.id ℝ ℂ)
    have hs (y : ℂ) : s y = r (z*y) := rfl
    have hr (y : ℂ) : r y = s (-z*y) := by
      rw [hs,←mul_assoc,mul_neg,q,neg_neg,one_mul]
    apply sub_eq_zero.mp
    refine recover r s hx p hd k a b z hs hr ?_ mx u v
    intro y my i j
    simp only [defect,e y my,map_sub,w y my,hs,mul_sub]
    abel
  exact Complex.ext (g Complex.reCLM) (g Complex.imCLM)

set_option maxHeartbeats 650000 in
theorem harmonic_pure : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro n d X hx hd E h P p I e B A C z s _ k b c r l g a f U t i u hu x D v w
  change family X d P at p
  have harm : Harm X d P B := ⟨s,b,r,LiftClosed.on_tangent l hx p⟩
  have eq (y) (my : y ∈ X) (u v) : co P C y ![u,v] = A y ![u,v] - B y ![u,v] := by
    rw [co_three]
    exact (g y my u v).symm
  have hor : Hor X P A := by
    apply hor2
    intro y my u v
    have a := eq y my (P y u) (P y v)
    rw [co_two_hor hx p my,b y my,eq y my] at a
    exact (sub_left_inj.mp a).symm
  have ev (y) (my : y ∈ X) (u v : HSpace n) :
      A y ![quarter n y u,v] = z * A y ![u,v] := by
    obtain ⟨V,j,m,k,hk,pt,_,_,span⟩ := (p.2 y my).2
    obtain ⟨i,hi⟩ := span u
    obtain ⟨l,hl⟩ := span v
    rw [←hor.two my,←hor.two my u v,commute hx (p.2 y my),hi,hl,←pt,quarter_rot m hk]
    exact f V j m k hk i l
  have q : z*z = -1 := by
    rcases a with rfl|rfl
    · exact Complex.I_mul_I
    · rw [neg_mul_neg,Complex.I_mul_I]
  have m : x ∈ X := (i.2.2 u hu).2
  have t₀ : quarter n x (D v) = D (Complex.I • v) := quarter_rot i hu v
  rw [←t₀]
  exact eigen_recover hx p hd k (hor3 c) harm q eq ev m (D v) (D w)

end
end OrthFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  exact OrthFrame.harmonic_pure
