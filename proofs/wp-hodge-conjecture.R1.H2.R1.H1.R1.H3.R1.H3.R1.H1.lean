import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
# Recovering the coclosed two-form from a complementary test

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I construct the two-form point by point, without assuming an
inverse Lefschetz operator. Write Q for the tangent projection
and V for the d-th exterior power of the induced canonical form.
I check V on a normalized real frame of complex pairs. Its value
is i^d d!, hence it spans the horizontal top degree.

For any two vectors u,v, wedge their metric covectors in that
order against the input, restrict to the tangent plane and divide
by V. The resulting coefficients define a smooth horizontal
two-form B. In Lean the quotient is computed on a nonvanishing
tuple in a neighborhood. Uniqueness on the variety allows the
local expressions to be patched as ambient smooth forms.

To recover the input from B I alternate insertion on a horizontal
j-form over the ambient matrix axes. The operator that inserts
after exterior multiplication is tr(Q)-j. On V it gives zero, so
tr(Q) = 2d. Two applications in degrees 2d-1 and 2d-2 recover
twice the input by ordered contraction. The factor for the desired
two-form is consequently -d(d-1), using the contraction identity
proved in the companion file.

The projected rotation preserves V and the metric. It therefore
transfers the character to B. Differentiating at zero angle, for
weight w = (a-b)i the sum of the two infinitesimal rotations is
wB. The individual rotations agree since w is nonzero and each
squares to -1. Each acts by w/2, which must equal i or -i unless
B vanishes. The sign is uniform over all plots.

Finally closedness passes through equality after pullback. The
derivative of the ordered contraction is -2 times the contraction
of the trace. Exterior multiplication by one more covector then
forces the required trace to vanish on tangent vectors. These
steps include nonimmersive plots.

This file reuses my frame, exterior power, pointwise metric and
projection calculations linked below. For the classical geometric
background see Voisin, Hodge structures and the topology of
algebraic varieties, section 2.

https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf

The chart and compactness arguments draw on @AnilAlapati,
@matthewalbert-tech, @tharunekam and @Baseball6438.

https://github.com/William7743/open-math-agents/commit/32c01ff6fcd1e05d1fc2d82ae214041af5069628
https://github.com/William7743/open-math-agents/commit/d08a1169aa64daf561efd92f92e30224e97edc2b
https://github.com/William7743/open-math-agents/commit/a955b5f9c6c991844e6831299f0aea66cb42a5cf
https://github.com/William7743/open-math-agents/commit/b1ab4df58c35741a134fbc530e49292d4773a0e9
https://github.com/William7743/open-math-agents/commit/0fb484b6fe23fc06f700a778f14012c780901606
https://github.com/William7743/open-math-agents/commit/c246fdc413f47ce82df71f24ae31c1a35192424e
https://github.com/William7743/open-math-agents/commit/9dda5da048d31864ef1a99853418eb0d9a3b25e3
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
end TraceTool
namespace DualTool
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {q : ℕ}

-- Evaluation on a finite basis, as in my earlier proof of the transpose estimate.
theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd



open ContinuousAlternatingMap
variable {n : ℕ} {P : HSpace n → HSpace n →L[ℝ] HSpace n}
theorem restrict_sm (p : ContDiff ℝ ∞ P) {A : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x => (A x).compContinuousLinearMap (P x)) := by
  apply from_evaluations
  intro v
  exact eval_smooth (v:=fun x i => P x (v i)) a (fun i => p.clm_apply contDiff_const)

lemma compose_two (Q : HSpace n →L[ℝ] HSpace n)
    (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (u v) :
    A.compContinuousLinearMap Q ![u,v] = A ![Q u,Q v] := by
  rw [compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

end DualTool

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

end

section

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace VolumePatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d}
  {W : AmbientForm (HSpace n) 2}

def Canonical (W : AmbientForm (HSpace n) 2) : Prop :=
  ∀ x u v, W x ![u,v] = ∑ i, ∑ j, ∑ k,
    x (i,j) * (u (j,k)*v (k,i) - v (j,k)*u (k,i))

end
end VolumePatch
end
section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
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

end
end OrthFrame
end
section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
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

end
end OrthFrame
end
section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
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

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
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

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def alt (a : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) : ℂ :=
  ∑ i, (-1:ℤ)^i.val • a (v i) (i.removeNth v)

/-
The following two-deletion argument adapts
Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
to arbitrary functions on tuples.
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license. Authors: Yury Kudryashov
-/
open Fin in
lemma two_alt (a : E → E → (Fin q → E) → ℂ) (v : Fin (q+2) → E) :
    alt (fun x => alt (a x)) v =
      ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
        (a (v i.castSucc) (v j.succ) (j.removeNth (i.castSucc.removeNth v)) -
         a (v j.succ) (v i.castSucc) (j.removeNth (i.castSucc.removeNth v))) := by
  simp only [alt,Int.reduceNeg,Finset.smul_sum,sum_sum_eq_sum_triangle_add,val_castSucc,val_succ]
  refine Fintype.sum_congr _ _ fun i => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ici] at hj
  have h₁ : i.castSucc.removeNth v j = v j.succ := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_le_castSucc, hj]
  have h₂ : j.succ.removeNth v i = v i.castSucc := by
    simp [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt, hj]
  simp only [pow_add,mul_smul,pow_one,neg_one_smul,smul_neg,smul_sub,← sub_eq_add_neg,
    smul_comm ((-1:ℤ)^j.val),h₁,h₂]
  congr 4
  rw [removeNth_removeNth_eq_swap]
  simp [Fin.predAbove,hj,Fin.succAbove]

lemma flip (a : E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (a x)) = -alt (fun y => alt (fun x => a x y)) := by
  funext v
  rw [Pi.neg_apply,two_alt,two_alt]
  simp only [← Finset.sum_neg_distrib,← smul_neg,neg_sub]

lemma alt_neg (a : E → (Fin q → E) → ℂ) :
    alt (fun x => -a x) = -alt a := by
  funext v
  simp [alt,Finset.sum_neg_distrib]

lemma alt_mul (z : ℂ) (a : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) :
    alt (fun x y => z * a x y) v = z * alt a v := by
  simp only [alt,Finset.mul_sum,mul_smul_comm]

def times (a : E → E → ℂ) (b : (Fin q → E) → ℂ) (v : Fin (q+2) → E) :=
  ∑ i : Fin (q+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
    (a (v i.castSucc) (v j.succ) * b (j.removeNth (i.castSucc.removeNth v)))

lemma doubled (a : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (b : (Fin q → E) → ℂ) (v : Fin (q+2) → E) :
    alt (fun x => alt (fun y t => a x y * b t)) v = 2 * times a b v := by
  rw [two_alt,times,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ha (v i.castSucc) (v j.succ),mul_smul_comm,neg_mul,sub_neg_eq_add,two_mul]

end
end PairedWedge

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

lemma slide (f : E → E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (fun y => alt (f x y))) =
    alt (fun z => alt (fun x => alt (fun y => f x y z))) := by
  simp_rw [fun x => flip (f x)]
  rw [alt_neg,flip (fun x z => alt (fun y => f x y z)),neg_neg]

lemma interchange (f : E → E → E → E → (Fin q → E) → ℂ) :
    alt (fun x => alt (fun y => alt (fun z => alt (f x y z)))) =
    alt (fun z => alt (fun w => alt (fun x => alt (fun y => f x y z w)))) := by
  rw [slide (fun x y z => alt (f x y z))]
  exact congrArg alt (funext fun z => slide (fun x y w => f x y z w))

lemma four (a b : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (hb : ∀ x y, b y x = -b x y) (p : (Fin q → E) → ℂ) (v : Fin (q+4) → E) :
    alt (fun x => alt (fun y => alt (fun z => alt
      (fun w t => a x y * (b z w * p t))))) v = 2 * (2 * times a (times b p) v) := by
  have first (x y : E) :
      alt (fun z => alt (fun w t => a x y * (b z w * p t))) =
      fun r => 2 * (a x y * times b p r) := by
    funext r
    have l (z : E) :
        alt (fun w t => a x y * (b z w * p t)) =
        fun s => a x y * alt (fun w t => b z w * p t) s :=
      funext (alt_mul _ _)
    simp_rw [l]
    rw [alt_mul,doubled b hb,mul_left_comm]
  simp_rw [first]
  have i (x : E) :
      alt (fun y t => 2 * (a x y * times b p t)) =
      fun s => 2 * alt (fun y t => a x y * times b p t) s :=
    funext (alt_mul _ _)
  simp_rw [i]
  rw [alt_mul,doubled a ha]

lemma commute (a b : E → E → ℂ) (ha : ∀ x y, a y x = -a x y)
    (hb : ∀ x y, b y x = -b x y) (p : (Fin q → E) → ℂ) :
    times a (times b p) = times b (times a p) := by
  funext v
  have hz : (2:ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hz
  apply mul_left_cancel₀ hz
  rw [← four a b ha hb,← four b a hb ha,
    interchange (fun x y z w t => a x y * (b z w * p t))]
  simp_rw [fun (x y z w : E) t => mul_left_comm (a x y) (b z w) (p t)]

end
end PairedWedge

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℂ

def linear : Alt E 1 →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E (Alt E 0) ℂ
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    ∘L (ContinuousAlternatingMap.curryLeftLI (n:=0) (𝕜:=ℝ) (E:=E) (F:=ℂ)).toContinuousLinearMap

lemma linear_apply (a : Alt E 1) (v : E) : linear a v = a ![v] := by
  change a (Fin.cons v (0 : Fin 0 → E)) = _
  congr 1
  ext i
  fin_cases i
  rfl

def times : Alt E q →L[ℝ] ℂ →L[ℝ] Alt E q :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip


def doubleInsertion (a : Alt E 2) (b : Alt E q) : E →L[ℝ] E →L[ℝ] Alt E q :=
  (ContinuousLinearMap.compL ℝ E ℂ (Alt E q) (times b)) ∘L
    (linear ∘L a.curryLeft)

lemma doubleInsertion_apply (a : Alt E 2) (b : Alt E q) (u v : E) :
    doubleInsertion a b u v = a ![u,v] • b := by
  change times b (linear (a.curryLeft u) v) = _
  rw [linear_apply]
  have ev : a.curryLeft u ![v] = a ![u,v] := by
    change a (Fin.cons u ![v]) = _
    congr 1
  rw [ev]
  rfl

lemma exchange (a : Alt E 2) (u v : E) : a ![v,u] = -a ![u,v] := by
  have e : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact a.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)



def mul₂ (a : Alt E 2) (b : Alt E q) :=
  (2:ℂ)⁻¹ • alternatizeUncurryFin
    (alternatizeUncurryFinCLM ℝ E ℂ ∘L doubleInsertion a b)

lemma mul₂_apply (a : Alt E 2) (b : Alt E q) (v : Fin (q+2) → E) :
    mul₂ a b v = PairedWedge.times (fun u w => a ![u,w]) b v := by
  rw [mul₂,ContinuousAlternatingMap.smul_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,PairedWedge.times,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [doubleInsertion_apply,doubleInsertion_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply,exchange _ (v i.castSucc) (v j.succ),
    smul_comm (2:ℂ)⁻¹]
  congr 1
  simp only [smul_eq_mul]
  ring

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

open PairedWedge

lemma alt_add (A B : E → (Fin q → E) → ℂ) :
    alt (fun x y => A x y + B x y) = alt A + alt B := by
  funext v
  simp only [alt,smul_add,Finset.sum_add_distrib,Pi.add_apply]

def tri (f : E → E → E → (Fin q → E) → ℂ) :=
  alt fun x => alt fun y => alt (f x y)

lemma tri_add (a b : E → E → E → (Fin q → E) → ℂ) :
    tri (fun x y z t => a x y z t + b x y z t) = tri a + tri b := by
  funext v
  simp only [tri,Pi.add_apply,alt,smul_add,Finset.sum_add_distrib]

lemma tri_cyclic (f : E → E → E → (Fin q → E) → ℂ)
    (z : ∀ x y w t, f x y w t + f y w x t + f w x y t = 0) :
    tri f = 0 := by
  have k : (fun x y w t => f x y w t + f y w x t + f w x y t) =
      (0 : E → E → E → (Fin q → E) → ℂ) := by
    funext x y w t
    exact z x y w t
  have u := congrArg tri k
  rw [tri_add (fun x y w t => f x y w t + f y w x t) (fun x y w => f w x y),
    tri_add f (fun x y w => f y w x), show tri (fun x y w => f y w x) = tri f from
      (slide f).symm, show tri (fun x y w => f w x y) = tri f from
      slide (fun x y w => f w x y)] at u
  have h0 : tri (0 : E → E → E → (Fin q → E) → ℂ) = 0 := by
    funext v
    simp [tri,alt]
  rw [h0] at u
  funext v
  have ev := congrFun u v
  simp only [Pi.add_apply,Pi.zero_apply] at ev ⊢
  linear_combination ev / 3

lemma tri_flat (a : E → E → ℂ) (b : E → (Fin q → E) → ℂ) (h : alt b = 0) :
    tri (fun x y z t => a y z * b x t) = 0 := by
  have k : tri (fun x y z t => a y z * b x t) =
      tri (fun y z x t => a y z * b x t) :=
    (slide (fun y z x t => a y z * b x t)).symm
  rw [k]
  funext v
  have g (y z : E) : alt (fun x t => a y z * b x t) = 0 := by
    funext t
    rw [alt_mul,h,Pi.zero_apply,mul_zero]
  simp only [tri,g]
  simp [alt]

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

lemma finite_forms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) [FiniteDimensional ℝ E] : FiniteDimensional ℝ ((E [⋀^Fin j]→L[ℝ] ℂ)) := by
  let N := Fin (Module.finrank ℝ E)
  let b : Module.Basis N ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin j → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  exact FiniteDimensional.of_injective L inj


variable [FiniteDimensional ℝ E] {A : AmbientForm E 2} {B : AmbientForm E q}

def productL : Alt E 2 →L[ℝ] Alt E q →L[ℝ] Alt E (q+2) :=
  let := finite_forms (E:=E) 2
  let := finite_forms (E:=E) q
  LinearMap.toContinuousLinearMap {
    toFun a := LinearMap.toContinuousLinearMap {
      toFun := mul₂ a
      map_add' b c := by
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [mul₂_apply,ContinuousAlternatingMap.add_apply,PairedWedge.times,
          mul_add,smul_add,Finset.sum_add_distrib]
      map_smul' r b := by
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [RingHom.id_apply,mul₂_apply,ContinuousAlternatingMap.smul_apply,
          PairedWedge.times,Finset.smul_sum,mul_smul_comm,smul_comm r] }
    map_add' a c := by
      apply ContinuousLinearMap.ext
      intro b
      apply ContinuousAlternatingMap.ext
      intro v
      change mul₂ (a+c) b v = mul₂ a b v + mul₂ c b v
      simp only [mul₂_apply,ContinuousAlternatingMap.add_apply,PairedWedge.times,
        add_mul,smul_add,Finset.sum_add_distrib]
    map_smul' r a := by
      apply ContinuousLinearMap.ext
      intro b
      apply ContinuousAlternatingMap.ext
      intro v
      change mul₂ (r • a) b v = r • mul₂ a b v
      simp only [mul₂_apply,ContinuousAlternatingMap.smul_apply,PairedWedge.times,
        Finset.smul_sum,smul_mul_assoc,smul_comm r] }

def lift₂ (A : AmbientForm E 2) (B : AmbientForm E q) : AmbientForm E (q+2) :=
  fun x => mul₂ (A x) (B x)

lemma clm_smooth {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {f : F → U} {g : F → V}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => T (f x) (g x)) :=
  (T.contDiff.comp df).clm_apply dg

lemma clm_derivative {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {f : F → U} {g : F → V}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (x u : F) :
    fderiv ℝ (fun y => T (f y) (g y)) x u =
    T (fderiv ℝ f x u) (g x) + T (f x) (fderiv ℝ g x u) := by
  have h := ((T.hasFDerivAt.comp x (df.differentiable (by simp) x).hasFDerivAt).clm_apply
    (dg.differentiable (by simp) x).hasFDerivAt)
  have e := DFunLike.congr_fun h.fderiv u
  rw [add_comm]
  exact e

lemma lift_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (lift₂ A B) :=
  clm_smooth productL sa sb

lemma lift_deriv (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x u : E) :
    fderiv ℝ (lift₂ A B) x u =
      mul₂ (fderiv ℝ A x u) (B x) + mul₂ (A x) (fderiv ℝ B x u) :=
  clm_derivative productL sa sb x u

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

open PairedWedge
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

def pull (D : F → E) (A : Alt E q) (v : Fin q → F) := A (fun i => D (v i))

lemma pull_deriv (D : F → E) (A : AmbientForm E q) (x : E) :
    pull D (extDeriv A x) = alt (fun u => pull D (fderiv ℝ A x (D u))) := by
  funext v
  rw [pull,extDeriv,alternatizeUncurryFin_apply,alt]
  exact Finset.sum_congr rfl fun i _ => rfl

lemma pull_mul (D : F → E) (A : Alt E 2) (B : Alt E q) (v : Fin (q+2) → F) :
    2 * pull D (mul₂ A B) v =
    alt (fun u => alt (fun w t => A ![D u,D w] * pull D B t)) v := by
  rw [doubled _ (fun u v => exchange A (D u) (D v)),pull,mul₂_apply]
  rfl

lemma left_flat (D : F → E) {A : AmbientForm E 2}
    (h : ∀ v : Fin 3 → F, extDeriv A x (fun i => D (v i)) = 0) (B : Alt E q) :
    alt (fun u => pull D (mul₂ (fderiv ℝ A x (D u)) B)) = 0 := by
  let g (u v w : F) (t : Fin q → F) := fderiv ℝ A x (D u) ![D v,D w] * pull D B t
  have z : tri g = 0 := by
    apply tri_cyclic
    intro u v w t
    have m := h ![u,v,w]
    rw [show (fun i => D (![u,v,w] i)) = ![D u,D v,D w] from by
      funext i; fin_cases i <;> rfl,three] at m
    simp only [g,← add_mul,m,zero_mul]
  funext v
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [Pi.zero_apply,mul_zero,←alt_mul]
  simp_rw [pull_mul]
  exact congrFun z v

lemma right_flat (D : F → E) (A : Alt E 2) {B : AmbientForm E q}
    (h : ∀ v : Fin (q+1) → F, extDeriv B x (fun i => D (v i)) = 0) :
    alt (fun u => pull D (mul₂ A (fderiv ℝ B x (D u)))) = 0 := by
  funext v
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [Pi.zero_apply,mul_zero,←alt_mul]
  simp_rw [pull_mul]
  exact congrFun (tri_flat (fun y z => A ![D y,D z])
    (fun u => pull D (fderiv ℝ B x (D u))) (by rw [←pull_deriv]; exact funext h)) v

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

open PairedWedge

lemma closed_mul [FiniteDimensional ℝ E] (D : F → E) {A : AmbientForm E 2}
    {B : AmbientForm E q} (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B)
    (ha : ∀ v : Fin 3 → F, extDeriv A x (fun i => D (v i)) = 0)
    (hb : ∀ v : Fin (q+1) → F, extDeriv B x (fun i => D (v i)) = 0)
    (v : Fin (q+2+1) → F) : extDeriv (lift₂ A B) x (fun i => D (v i)) = 0 := by
  change pull D (extDeriv (lift₂ A B) x) v = 0
  rw [pull_deriv]
  simp_rw [lift_deriv sa sb]
  have eq := alt_add (fun u => pull D (mul₂ (fderiv ℝ A x (D u)) (B x)))
    (fun u => pull D (mul₂ (A x) (fderiv ℝ B x (D u))))
  rw [left_flat D ha,right_flat D _ hb,add_zero] at eq
  exact congrFun eq v

def power (W H : AmbientForm E 2) : ∀ m : ℕ, AmbientForm E (2*(m+1)) :=
  Nat.rec (motive:=fun m => AmbientForm E (2*(m+1))) H (fun _ A => lift₂ W A)

lemma power_succ (W H : AmbientForm E 2) (m : ℕ) :
    power W H (m+1) = lift₂ W (power W H m) := rfl

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}
open PairedWedge


lemma head_rule (a : E → (Fin (q+1) → E) → ℂ) (u : E) (v : Fin (q+1) → E) :
    alt a (Matrix.vecCons u v) = a u v - alt (fun y t => a y (Matrix.vecCons u t)) v := by
  rw [alt,Fin.sum_univ_succ]
  have h₀ : (0:Fin (q+2)).removeNth (Matrix.vecCons u v) = v := by
    funext i
    simp [Fin.removeNth_apply,Matrix.vecCons]
  have h₁ (i : Fin (q+1)) : i.succ.removeNth (Matrix.vecCons u v) = Matrix.vecCons u (i.removeNth v) :=
    Fin.cons_comp_succ_succAbove u v i
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,h₀,Fin.val_succ,Matrix.cons_val_succ,
    h₁,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,alt]

def create (L : E →L[ℝ] ℂ) (B : Alt E q) : Alt E (q+1) :=
  alternatizeUncurryFin ((times B).comp L)

lemma create_at (L : E →L[ℝ] ℂ) (B : Alt E q) (v : Fin (q+1) → E) :
    create L B v = alt (fun x t => L x * B t) v := by
  rw [create,alternatizeUncurryFin_apply,alt]
  rfl

lemma anticomm (L : E →L[ℝ] ℂ) (B : Alt E (q+1)) (u : E) :
    (create L B).curryLeft u = L u • B - create L (B.curryLeft u) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [curryLeft_apply_apply,create_at,head_rule,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply,create_at]
  rfl

lemma create_flip (L K : E →L[ℝ] ℂ) (B : Alt E q) :
    create L (create K B) = - create K (create L B) := by
  have e (f g : E →L[ℝ] ℂ) :
      ⇑(create f (create g B)) = alt (fun u => alt (fun v t => f u * (g v * B t))) := by
    funext v
    rw [create_at]
    refine congrFun (congrArg alt ?_) _
    funext u t
    rw [create_at,alt_mul]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.neg_apply,e,e,PairedWedge.flip (fun u w t => L u * (K w * B t))]
  simp only [Pi.neg_apply,mul_left_comm (L _) (K _)]

lemma create_add (L : E →L[ℝ] ℂ) (A B : Alt E q) :
    create L (A+B) = create L A + create L B := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply,create_at,alt,mul_add,smul_add,
    Finset.sum_add_distrib]

lemma create_sub (L : E →L[ℝ] ℂ) (A B : Alt E q) :
    create L (A-B) = create L A - create L B := by
  ext v
  simp only [ContinuousAlternatingMap.sub_apply,create_at,alt,mul_sub,smul_sub,
    Finset.sum_sub_distrib]

lemma create_scale (L : E →L[ℝ] ℂ) (c : ℂ) (B : Alt E q) :
    create L (c • B) = c • create L B := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,create_at,alt,Finset.mul_sum,
    mul_smul_comm,mul_left_comm c]

lemma ins_scale (c : ℂ) (B : Alt E (q+1)) (u : E) :
    (c • B : Alt E (q+1)).curryLeft u = c • B.curryLeft u := by
  rfl

lemma create_sum {I : Type} [Fintype I] (L : E →L[ℝ] ℂ) (B : I → Alt E q) :
    create L (∑ i, B i) = ∑ i, create L (B i) := by
  ext v
  simp only [ContinuousAlternatingMap.sum_apply,create_at,alt,Finset.mul_sum,Finset.smul_sum]
  rw [Finset.sum_comm]

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}
open PairedWedge


def line (W : Alt E 2) (u : E) := linear (W.curryLeft u)

lemma line_at (W : Alt E 2) (u v : E) : line W u v = W ![u,v] := by
  rw [line,linear_apply]
  rfl

lemma twice (W : Alt E 2) (B : Alt E q) (v : Fin (q+2) → E) :
    alt (fun x => alt (fun y t => W ![x,y] * B t)) v = 2 * mul₂ W B v := by
  rw [mul₂_apply,doubled _ (exchange W)]

lemma difference (a b : E → (Fin q → E) → ℂ) (v : Fin (q+1) → E) :
    alt (fun x t => a x t - b x t) v = alt a v - alt b v := by
  simp only [alt,smul_sub,Finset.sum_sub_distrib]

lemma ins_mul (W : Alt E 2) (B : Alt E (q+1)) (u : E) :
    (mul₂ W B).curryLeft u = create (line W u) B + mul₂ W (B.curryLeft u) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have f (x : E) (t : Fin (q+1) → E) :
      alt (fun y r => W ![x,y] * B r) (Matrix.vecCons u t) =
      - (W ![u,x] * B t) - alt (fun y r => W ![x,y] * B.curryLeft u r) t := by
    rw [head_rule,exchange _ u,neg_mul]
    rfl
  have e : alt (fun x t => - (W ![u,x] * B t)) v =
      -create (line W u) B v := by
    simp only [create_at,line_at,alt,smul_neg,Finset.sum_neg_distrib]
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [curryLeft_apply_apply,←twice,head_rule,ContinuousAlternatingMap.add_apply]
  simp_rw [f]
  rw [difference,e,twice]
  have k : alt (fun y t => W ![u,y] * B t) v = create (line W u) B v := by
    simp_rw [create_at,line_at]
  rw [k]
  ring

lemma create_past (W : Alt E 2) (L : E →L[ℝ] ℂ) (B : Alt E q) :
    mul₂ W (create L B) = create L (mul₂ W B) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have a (x y : E) :
      alt (fun z t => W ![x,y] * (L z * B t)) =
        fun p => W ![x,y] * create L B p := by
    funext p
    rw [alt_mul,create_at]
  have b (z : E) :
      alt (fun x => alt (fun y t => W ![x,y] * (L z * B t))) =
        fun t => 2 * (L z * mul₂ W B t) := by
    funext p
    have k (x : E) :
        alt (fun y t => W ![x,y] * (L z * B t)) =
          fun t => L z * alt (fun y h => W ![x,y] * B h) t := by
      funext r
      simp_rw [mul_left_comm (W ![x,_]) (L z)]
      rw [alt_mul]
    simp_rw [k]
    rw [alt_mul,twice,mul_left_comm]
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  have e := congrFun (slide (fun x y z t => W ![x,y] * (L z * B t))) v
  simp_rw [a,b] at e
  rw [twice,alt_mul] at e
  rw [create_at L (mul₂ W B)]
  exact e

lemma mul_scale (W : Alt E 2) (c : ℂ) (B : Alt E q) :
    mul₂ W (c • B) = c • mul₂ W B := by
  ext v
  simp only [mul₂_apply,PairedWedge.times,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_smul_comm,mul_left_comm c]

def unit0 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Alt E 0 :=
  constOfIsEmptyLIE ℝ E ℂ (Fin 0) 1

lemma times_unit (W : Alt E 2) : mul₂ W (unit0 E) = W := by
  ext v
  rw [show v = ![v 0,v 1] from by funext i; fin_cases i <;> rfl,mul₂_apply]
  simp [PairedWedge.times,unit0]

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Function Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators Matrix
namespace Raising
noncomputable section
variable {n d q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}
open PairedWedge


def unitPower (W : Alt E 2) : ∀ r : ℕ, Alt E (2*r) :=
  Nat.rec (motive:=fun r => Alt E (2*r)) (unit0 E) (fun _ A => mul₂ W A)

lemma unitPower_succ (W : Alt E 2) (r : ℕ) :
    unitPower W (r+1) = mul₂ W (unitPower W r) := rfl

lemma create_unit (W : Alt E 2) (u : E) :
    create (line W u) (unit0 E) = W.curryLeft u := by
  ext v
  rw [show v = ![v 0] from by funext i; fin_cases i; rfl,create_at]
  simp [alt,unit0,line_at]

lemma power_ins (W : Alt E 2) (u : E) (r : ℕ) :
    (unitPower W (r+1)).curryLeft u = ((r:ℂ)+1) • create (line W u) (unitPower W r) := by
  induction r with
  | zero =>
    change (mul₂ W (unit0 E)).curryLeft u = (((0:ℕ):ℂ) + 1) • create (line W u) (unit0 E)
    rw [times_unit,create_unit,Nat.cast_zero,zero_add (1:ℂ),one_smul]
  | succ r ih =>
    rw [unitPower_succ W (r+1),ins_mul,ih,mul_scale,create_past,←unitPower_succ]
    ext t
    simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,Nat.cast_succ]
    ring

lemma double_ins (W : Alt E 2) (u v : E) (r : ℕ) :
    ((unitPower W (r+2)).curryLeft u).curryLeft v =
    ((r:ℂ)+2) • (W ![u,v] • unitPower W (r+1) -
      ((r:ℂ)+1) • create (line W u) (create (line W v) (unitPower W r))) := by
  rw [power_ins W u (r+1),ins_scale,anticomm,line_at,power_ins,create_scale,
    Nat.cast_succ,add_assoc,one_add_one_eq_two]

lemma commute_two (A W : Alt E 2) (B : Alt E q) :
    mul₂ W (mul₂ A B) = mul₂ A (mul₂ W B) := by
  ext v
  rw [mul₂_apply,mul₂_apply]
  have eq (F : Alt E 2) :
      ⇑(mul₂ F B) = PairedWedge.times (fun u w => F ![u,w]) B := funext (mul₂_apply _ _)
  rw [eq,eq,PairedWedge.commute _ _ (exchange W) (exchange A)]

lemma create_tensor (p : Alt E q) (φ ψ : E →L[ℝ] ℂ) (w : Fin (q+2) → E) :
    create φ (create ψ p) w = alt (fun u => alt (fun v t => φ u * (ψ v * p t))) w := by
  rw [create_at]
  refine congrFun (congrArg alt ?_) _
  funext u t
  rw [create_at,alt_mul]

lemma lift_power (W B : AmbientForm E 2) (x : E) (r : ℕ) :
    power W B r x = mul₂ (B x) (unitPower (W x) r) := by
  induction r with
  | zero => exact (times_unit (B x)).symm
  | succ r ih =>
    change mul₂ (W x) (power W B r x) = _
    rw [ih,commute_two,unitPower_succ]

lemma pullback_mul (W : Alt E 2) (B : Alt E q) (D : F →L[ℝ] E) :
    (mul₂ W B).compContinuousLinearMap D =
      mul₂ (W.compContinuousLinearMap D) (B.compContinuousLinearMap D) := by
  ext v
  rw [compContinuousLinearMap_apply,mul₂_apply,mul₂_apply]
  have k (i j : F) : (W.compContinuousLinearMap D) ![i,j] = W ![D i,D j] := by
    rw [compContinuousLinearMap_apply]
    congr 1
    funext z; fin_cases z <;> rfl
  simp only [PairedWedge.times,k]
  simp only [compContinuousLinearMap_apply]
  rfl

lemma pullback_power (W : Alt E 2) (D : F →L[ℝ] E) (r : ℕ) :
    (unitPower W r).compContinuousLinearMap D = unitPower (W.compContinuousLinearMap D) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [unitPower_succ,unitPower_succ,pullback_mul,ih]

lemma unitPower_sm [FiniteDimensional ℝ E] {W : AmbientForm E 2}
    (s : ContDiff ℝ ∞ W) (r : ℕ) : ContDiff ℝ ∞ (fun x => unitPower (W x) r) := by
  induction r with
  | zero => exact contDiff_const
  | succ r ih => exact lift_sm s ih

end
end Raising

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}

lemma idem (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X) (y) :
    P x (P x y) = P x y := (p.2 _ mx).holds hx ((p.2 _ mx).inside y)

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

lemma quarter_twice (w : Tangent X d x u) :
    quarter n x (quarter n x u) = -u := by
  obtain ⟨U,g,h,t,ht,rfl,v,rfl⟩ := w
  rw [quarter_rot h ht,quarter_rot h ht,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]


lemma dot_value (i : ProjectiveFrame.SelfAdj u) (j : ProjectiveFrame.SelfAdj v) :
    (dot n u v : ℂ) = (matrix u * matrix v).trace := by
  rw [dot_trace _ _ j]
  apply Complex.conj_eq_iff_re.mp
  have h : (matrix u)ᴴ = matrix u := by ext a b; exact i b a
  have k : (matrix v)ᴴ = matrix v := by ext a b; exact j b a
  rw [←Complex.star_def,←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,h,k,Matrix.trace_mul_comm]

lemma form_dot (hw : Canonical W) (i : Tangent X d x u) (j : Tangent X d x v) :
    W x ![u,v] = Complex.I * (dot n (quarter n x u) v : ℂ) := by
  rw [commutator_trace hw,dot_value i.rot.herm j.herm,quarter_matrix,Matrix.smul_mul,
    Matrix.trace_smul,sub_mul,Matrix.trace_sub,smul_eq_mul,←mul_assoc Complex.I,Complex.I_mul_I,neg_one_mul,
    mul_assoc,mul_assoc,Matrix.trace_mul_comm (matrix u),mul_assoc,neg_sub]

def ground (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (W : AmbientForm (HSpace n) 2) (x : HSpace n) : Alt (HSpace n) 2 :=
  (W x).compContinuousLinearMap (P x)

lemma ground_at (hw : Canonical W) (p : At X d x (P x)) (u v) :
    ground P W x ![u,v] = Complex.I * (dot n (P x v) (quarter n x (P x u)) : ℂ) := by
  rw [ground,DualTool.compose_two,form_dot hw (p.inside u) (p.inside v),dot_sym]

lemma first_dot (hx : SmoothProj n d X) (hw : Canonical W) (p : At X d x (P x)) (u v) :
    ground P W x ![u,v] = Complex.I * (dot n v (quarter n x (P x u)) : ℂ) := by
  rw [ground_at hw p,p.1,p.holds hx (p.inside u).rot]

lemma last_dot (hx : SmoothProj n d X) (hw : Canonical W) (p : At X d x (P x)) (u v) :
    ground P W x ![u,v] = -Complex.I * (dot n u (quarter n x (P x v)) : ℂ) := by
  rw [exchange _ v,first_dot hx hw p,neg_mul]

lemma ground_sm (p : family X d P) (s : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (ground P W) := DualTool.restrict_sm p.1 s

def Flat (X : Set (HSpace n)) (d : ℕ) (A : AmbientForm (HSpace n) q) :=
  ∀ x ∈ X, ∀ u, Tangent X d x u → ∀ v, (∀ i, Tangent X d x (v i)) → fderiv ℝ A x u v = 0

lemma ground_flat (hx : SmoothProj n d X) (p : family X d P)
    (hw : Canonical W) (s : ContDiff ℝ ∞ W) : Flat X d (ground P W) := by
  intro x mx u i v j
  let a := p.2 x mx
  let Y (y : HSpace n) := P y (v 0)
  let R (y : HSpace n) := quarter n y (Y y)
  let L := (Complex.I • Complex.ofRealCLM).comp (dot n (v 1))
  let G := ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ v
  have sy : ContDiff ℝ ∞ Y := p.1.clm_apply contDiff_const
  have sr : ContDiff ℝ ∞ R := (quarter n).contDiff.clm_apply sy
  have sg := ground_sm p s
  have e : EqOn (G ∘ ground P W) (L ∘ R) X := by
    intro y my
    change ground P W y v = _
    conv_lhs => rw [show v = ![v 0,v 1] from by funext z; fin_cases z <;> rfl]
    exact first_dot hx hw (p.2 y my) _ _
  have m := tangent_same (G.contDiff.comp sg) (L.contDiff.comp sr) e i
  rw [fderiv_comp _ (G.differentiable _) (sg.differentiable (by simp) _),
    fderiv_comp _ (L.differentiable _) (sr.differentiable (by simp) _),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv] at m
  refine m.trans ?_
  change L (fderiv ℝ R x u) = 0
  have z : P x (fderiv ℝ Y x u) = 0 := by
    have b := project_derivative hx p mx i (v 0)
    rw [a.holds hx (j 0)] at b
    unfold Y
    rw [fderiv_clm_apply (p.1.differentiable (by simp) x) (differentiableAt_const _)]
    simpa using b
  have k : P x (fderiv ℝ R x u) = 0 := by
    unfold R
    rw [fderiv_clm_apply ((quarter n).differentiable x) (sy.differentiable (by simp) x)]
    change P x (quarter n x (fderiv ℝ Y x u) + fderiv ℝ (quarter n) x u (Y x)) = _
    rw [map_add,commute hx a,z,_root_.map_zero,quarter_parallel hx a i (a.inside _),zero_add]
  have l : dot n (v 1) (fderiv ℝ R x u) = 0 := by
    rw [←a.holds hx (j 1),a.1,k,_root_.map_zero]
  rw [show L (fderiv ℝ R x u) = (Complex.I • Complex.ofRealCLM) (dot n (v 1) (fderiv ℝ R x u))
    from rfl,l,_root_.map_zero]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


abbrev Form (n q : ℕ) := Alt (HSpace n) q
abbrev Field (n q : ℕ) := AmbientForm (HSpace n) q

def takeFirst (u : HSpace n) : Form n (q+1) →L[ℝ] Form n q :=
  (curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ)).toContinuousLinearMap.flip u

section
variable {I V F G : Type} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def totalL (u : I → V →L[ℝ] F →L[ℝ] G) := ∑ i, u i
lemma totalL_at (u : I → V →L[ℝ] F →L[ℝ] G) (v : V) (w : F) :
    totalL u v w = ∑ i, u i v w := by
  simp only [totalL,_root_.sum_apply]
end

def traceStep {k : ℕ} (T : Form n k →L[ℝ] Form n (q+k) →L[ℝ] Form n q) :
    Form n (k+1) →L[ℝ] Form n (q+k+1) →L[ℝ] Form n q :=
  totalL fun i : Idx n =>
      ((ContinuousLinearMap.compL ℝ (Form n (q+k+1)) (Form n (q+k)) (Form n q)).flip
        (takeFirst (axis i))).comp (T.comp (takeFirst (axis i)))
def traceL (n q : ℕ) : ∀ k : ℕ,
    Form n k →L[ℝ] Form n (q+k) →L[ℝ] Form n q
  | 0 => (ContinuousLinearMap.lsmul ℝ ℂ).comp
      (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ ![])
  | k+1 => traceStep (traceL n q k)

def cap (q : ℕ) {k : ℕ} (A : Form n k) (V : Form n (q+k)) : Form n q :=
  traceL n q k A V

lemma cap_zero (A : Form n 0) (V : Form n q) : cap q A V = A ![] • V := by
  rw [cap,traceL]
  rfl

lemma cap_next {k : ℕ} (A : Form n (k+1)) (V : Form n (q+(k+1))) :
    cap q A V = ∑ i : Idx n, cap q (A.curryLeft (axis i)) (V.curryLeft (axis i)) := by
  simp only [cap,traceL,traceStep,totalL_at]
  rfl

lemma cap_sum {k : ℕ} {I : Type} [Fintype I] (A : I → Form n k) (V : Form n (q+k)) :
    cap q (∑ i, A i) V = ∑ i, cap q (A i) V := by
  simp only [cap,_root_.map_sum,_root_.sum_apply]

lemma cap_mul_l {k : ℕ} (c : ℂ) (A : Form n k) (V : Form n (q+k)) :
    cap q (c • A) V = c • cap q A V := by
  induction k with
  | zero =>
    rw [cap_zero,cap_zero,ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_smul]
  | succ k ih =>
    rw [cap_next,cap_next,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ins_scale,ih]

lemma cap_mul_r {k : ℕ} (c : ℂ) (A : Form n k) (V : Form n (q+k)) :
    cap q A (c • V) = c • cap q A V := by
  induction k with
  | zero => rw [cap_zero,cap_zero,smul_comm]
  | succ k ih =>
    rw [cap_next,cap_next,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ins_scale,ih]

lemma cap_sub {k : ℕ} (A : Form n k) (V B : Form n (q+k)) :
    cap q A (V-B) = cap q A V - cap q A B := map_sub (traceL n q k A) _ _

lemma cap_sm {k : ℕ} {A : Field n k} {V : Field n (q+k)}
    (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x => cap q (A x) (V x)) := clm_smooth (traceL n q k) s t

lemma cap_d {k : ℕ} {A : Field n k} {V : Field n (q+k)}
    (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ V) (x u : HSpace n) :
    fderiv ℝ (fun y => cap q (A y) (V y)) x u =
      cap q (fderiv ℝ A x u) (V x) + cap q (A x) (fderiv ℝ V x u) :=
  clm_derivative (traceL n q k) s t x u

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def into (Q : HSpace n →L[ℝ] HSpace n) : Form n q →L[ℝ] Form n q :=
  compContinuousLinearMapCLM Q

lemma into_at (Q : HSpace n →L[ℝ] HSpace n) (A : Form n q) (v) :
    into Q A v = A (Q ∘ v) := rfl

lemma into_smul (c : ℂ) (Q : HSpace n →L[ℝ] HSpace n) (A : Form n q) :
    into Q (c • A) = c • into Q A := rfl

lemma into_head (Q : HSpace n →L[ℝ] HSpace n) (A : Form n (q+1)) (u) :
    (into Q A).curryLeft u = into Q (A.curryLeft (Q u)) :=
  curryLeft_compContinuousLinearMap _ _ _

lemma move_frame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : At X d x Q) (L : HSpace n →L[ℝ] HSpace n →L[ℝ] V) :
    ∑ i : Idx n, L (axis i) (Q (axis i)) = ∑ i : Idx n, L (Q (axis i)) (axis i) := by
  simp_rw [fun i : Idx n => (resolve_at (L (axis i)) (Q (axis i))).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := resolve_at (L.flip (axis i)) (Q (axis i))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←p.1,dot_sym]
  rfl

lemma cap_into {k : ℕ} (p : At X d x Q) (A : Form n k) (V : Form n (q+k)) :
    cap q A (into Q V) = into Q (cap q (into Q A) V) := by
  induction k with
  | zero =>
    rw [cap_zero,cap_zero,into_smul,into_at,show Q ∘ ![] = ![] from Subsingleton.elim _ _]
  | succ k ih =>
    let L : HSpace n →L[ℝ] HSpace n →L[ℝ] Form n q :=
      ((ContinuousLinearMap.compL ℝ (HSpace n) (Form n (q+k)) (Form n q)).flip V.curryLeft).comp
        ((traceL n q k).comp ((into Q).comp A.curryLeft))
    rw [cap_next,cap_next]
    simp_rw [into_head,ih]
    rw [←_root_.map_sum]
    exact congrArg (into Q) (move_frame p L)

lemma into_idem (hx : SmoothProj n d X) (p : At X d x Q) (A : Form n q) :
    into Q (into Q A) = into Q A := by
  ext v
  rw [into_at,into_at,into_at]
  congr 1
  funext i
  exact p.holds hx (p.inside _)

lemma cap_eq {k : ℕ} (hx : SmoothProj n d X) (p : At X d x Q)
    (A : Form n k) (V : Form n (q+k)) (e : into Q V = V) :
    cap q (into Q A) V = cap q A V := by
  conv_lhs => rhs; rw [←e]
  rw [cap_into p,into_idem hx p,←cap_into p,e]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma into_mul (Q : HSpace n →L[ℝ] HSpace n) (B : Form n 2) (A : Form n q) :
    into Q (mul₂ B A) = mul₂ (into Q B) (into Q A) := pullback_mul _ _ _

def topPower (P : HSpace n → HSpace n →L[ℝ] HSpace n) (W : Field n 2)
    (d : ℕ) (x : HSpace n) : Form n (2*d) := unitPower (ground P W x) d

lemma top_sm (p : family X d P) (s : ContDiff ℝ ∞ W) (m : ℕ) :
    ContDiff ℝ ∞ (topPower P W m) :=
  unitPower_sm (ground_sm p s) m

lemma top_hor (hx : SmoothProj n d X) (p : At X d x (P x)) (W : Field n 2) (m : ℕ) :
    into (P x) (topPower P W m x) = topPower P W m x := by
  change (unitPower (into (P x) (W x)) m).compContinuousLinearMap (P x) = _
  rw [pullback_power,show (into (P x) (W x)).compContinuousLinearMap (P x) =
    into (P x) (W x) from into_idem hx p _]
  rfl

lemma flat_at {A : Field n q} (f : Flat X d A) (p : At X d x Q)
    (mx : x ∈ X) (i : Tangent X d x u) : into Q (fderiv ℝ A x u) = 0 := by
  ext v
  exact f x mx u i (Q ∘ v) (fun _ => p.inside _)

lemma top_flat (hx : SmoothProj n d X) (p : family X d P)
    (hw : Canonical W) (s : ContDiff ℝ ∞ W) (m : ℕ) (mx : x ∈ X) (i : Tangent X d x u) :
    into (P x) (fderiv ℝ (topPower P W m) x u) = 0 := by
  induction m with
  | zero =>
    change into (P x) (fderiv ℝ (fun _ : HSpace n => unit0 (HSpace n)) x u) = 0
    simp
  | succ m ih =>
    change into (P x) (fderiv ℝ (lift₂ (ground P W) (topPower P W m)) x u) = 0
    rw [lift_deriv (ground_sm p s) (top_sm p s m),_root_.map_add,into_mul,into_mul,
      flat_at (ground_flat hx p hw s) (p.2 x mx) mx i,ih]
    ext v
    simp [ContinuousAlternatingMap.add_apply,mul₂_apply,PairedWedge.times]

lemma derivative_under {k : ℕ} {A : Field n k} {V : Field n (q+k)}
    (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ V) (p : At X d x Q)
    (h : into Q (A x) = A x) (f : into Q (fderiv ℝ V x u) = 0) :
    into Q (fderiv ℝ (fun y => cap q (A y) (V y)) x u) =
    into Q (cap q (fderiv ℝ A x u) (V x)) := by
  have e := cap_into (q:=q) p (A x) (fderiv ℝ V x u)
  rw [h,f,cap, _root_.map_zero] at e
  rw [cap_d s t,_root_.map_add,←e,add_zero]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def dual (u : HSpace n) : HSpace n →L[ℝ] ℂ := Complex.ofRealCLM.comp (dot n u)
lemma dual_at (u v : HSpace n) : dual u v = (dot n v u : ℂ) := by
  rw [dot_sym]
  rfl

lemma head_swap (B : Form n (q+2)) (u v : HSpace n) :
    (B.curryLeft u).curryLeft v = -(B.curryLeft v).curryLeft u := by
  have h := curryLeft_same B (u+v)
  rw [_root_.map_add B.curryLeft,curryLeft_add,_root_.add_apply,_root_.map_add,_root_.map_add,
    curryLeft_same,curryLeft_same,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma trace_negative {k : ℕ} (A : Form n k) (V : Form n (q+k)) :
    cap q (-A) V = -cap q A V := by
  rw [cap,cap,_root_.map_neg,_root_.neg_apply]

lemma cap_resolve {k : ℕ} (A : Form n (k+1)) (V : Form n (q+k)) (u : HSpace n) :
    ∑ i : Idx n, cap q (A.curryLeft (axis i)) (dual u (axis i) • V) =
      cap q (A.curryLeft u) V := by
  have e : ∑ i : Idx n, dual u (axis i) • A.curryLeft (axis i) = A.curryLeft u := by
    simp_rw [dual_at,Complex.coe_smul]
    exact resolve_at A.curryLeft u
  simp_rw [cap_mul_r,←cap_mul_l]
  rw [←cap_sum,e]

lemma cap1 (A : Form n 1) (V : Form n (q+1)) (u : HSpace n) :
    cap (q+1) A (create (dual u) V) =
      cap (q+1) (A.curryLeft u) V - create (dual u) (cap q A V) := by
  rw [cap_next]
  simp_rw [anticomm,cap_sub]
  rw [Finset.sum_sub_distrib,cap_resolve,cap_next (q:=q),create_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [cap_zero,cap_zero,create_scale]

lemma cap2 (A : Form n 2) (V : Form n (q+2)) (u : HSpace n) :
    cap (q+1) A (create (dual u) V) =
      (2:ℂ) • cap (q+1) (A.curryLeft u) V + create (dual u) (cap q A V) := by
  rw [cap_next]
  simp_rw [anticomm,cap_sub]
  rw [Finset.sum_sub_distrib,cap_resolve]
  simp_rw [cap1,fun i => head_swap A (axis i) u,trace_negative]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←create_sum,←cap_next,←cap_next]
  ext v
  simp only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

lemma cap3 (A : Form n 3) (V : Form n (q+3)) (u : HSpace n) :
    cap (q+1) A (create (dual u) V) =
      (3:ℂ) • cap (q+1) (A.curryLeft u) V - create (dual u) (cap q A V) := by
  rw [cap_next]
  simp_rw [anticomm,cap_sub]
  rw [Finset.sum_sub_distrib,cap_resolve]
  simp_rw [cap2,fun i => head_swap A (axis i) u,trace_negative,smul_neg]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.smul_sum,←create_sum,
    ←cap_next,←cap_next]
  ext v
  simp only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma into_create (Q : HSpace n →L[ℝ] HSpace n) (f : HSpace n →L[ℝ] ℂ) (A : Form n q) :
    into Q (create f A) = create (f.comp Q) (into Q A) := by
  ext v
  rw [into_at,create_at,create_at]
  rfl

lemma dual_proj (p : At X d x Q) (u : HSpace n) :
    (dual u).comp Q = dual (Q u) := by
  ext v : 1
  rw [ContinuousLinearMap.comp_apply,dual_at,dual_at,p.1]

lemma chart_dim (d : ℕ) : Module.finrank ℝ (HChartSpace d) = 2*d := by
  simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]

lemma above_rank (p : At X d x Q) (A : Form n q) (h : 2*d < q) :
    into Q A = 0 := by
  obtain ⟨U,g,a,t,ht,_,_,_,r⟩ := p.2
  let D := fderiv ℝ (plot g) t
  ext v
  choose w e using fun i => r (v i)
  rw [into_at,show Q ∘ v = D ∘ w from funext e]
  refine (A.compContinuousLinearMap D).toAlternatingMap.map_linearDependent w ?_
  intro b
  have c := b.fintype_card_le_finrank
  rw [Fintype.card_fin,chart_dim] at c
  exact h.not_ge c

lemma top_create {V : Form n q} (p : At X d x Q) (m : q = 2*d)
    (h : into Q V = V) (u : HSpace n) :
    create (dual (Q u)) V = 0 := by
  have e := above_rank p (create (dual u) V) (by omega)
  rwa [into_create,dual_proj p,h] at e

lemma ext_frame (hx : SmoothProj n d X) (p : At X d x Q) (A : Field n q) :
    into Q (extDeriv A x) =
      ∑ i : Idx n, create (dual (Q (axis i))) (into Q (fderiv ℝ A x (Q (axis i)))) := by
  ext v
  simp only [into_at,extDeriv,alternatizeUncurryFin_apply,ContinuousAlternatingMap.sum_apply,
    create_at,PairedWedge.alt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := ((ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ (Q ∘ i.removeNth v)).comp
    (fderiv ℝ A x)).comp Q
  have t := resolve_at L (Q (v i))
  have k (j : Idx n) : dual (Q (axis j)) (v i) = (dot n (axis j) (Q (v i)) : ℂ) := by
    rw [←dual_proj p,ContinuousLinearMap.comp_apply,dual_at,dot_sym]
  simp_rw [k,←smul_eq_mul,Complex.coe_smul]
  rw [←Finset.smul_sum]
  congr 1
  have a : L (Q (v i)) = fderiv ℝ A x (Q (v i)) (Q ∘ i.removeNth v) := by
    simp only [L,ContinuousLinearMap.comp_apply,p.holds hx (p.inside _)]
    rfl
  exact (t.trans a).symm

lemma cap_hor {k : ℕ} (hx : SmoothProj n d X) (p : At X d x Q)
    (A : Form n k) {V : Form n (q+k)} (h : into Q V = V) :
    into Q (cap q A V) = cap q A V := by
  have e := cap_into (q:=q) p A V
  rw [h,cap_eq hx p A V h] at e
  exact e.symm

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def contractAt {k : ℕ} (Q : HSpace n →L[ℝ] HSpace n)
    (G : HSpace n →L[ℝ] Form n (k+1)) : Form n k :=
  ∑ i : Idx n, (G (Q (axis i))).curryLeft (Q (axis i))

lemma cap_projected_d {k : ℕ} (hx : SmoothProj n d X) (p : At X d x Q)
    {A : Field n k} {V : Field n (q+k)} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ V)
    (h : into Q (A x) = A x) (e : into Q (V x) = V x)
    (f : ∀ u, Tangent X d x u → into Q (fderiv ℝ V x u) = 0) :
    into Q (extDeriv (fun y => cap q (A y) (V y)) x) =
      ∑ i : Idx n, create (dual (Q (axis i))) (cap q (fderiv ℝ A x (Q (axis i))) (V x)) := by
  rw [ext_frame hx p]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_under s t p h (f _ (p.inside _)),cap_hor hx p _ e]

lemma cap2_d (hx : SmoothProj n d X) (p : At X d x Q) (m : q+2 = 2*d)
    {A : Field n 2} {V : Field n (q+2)} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ V)
    (h : into Q (A x) = A x) (e : into Q (V x) = V x)
    (f : ∀ u, Tangent X d x u → into Q (fderiv ℝ V x u) = 0) :
    into Q (extDeriv (fun y => cap q (A y) (V y)) x) =
      (-2:ℂ) • cap (q+1) (contractAt Q (fderiv ℝ A x)) (V x) := by
  rw [cap_projected_d hx p s t h e f,contractAt,cap_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l := cap2 (fderiv ℝ A x (Q (axis i))) (V x) (Q (axis i))
  rw [top_create p m e,cap,_root_.map_zero] at l
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right l.symm

lemma cap3_d (hx : SmoothProj n d X) (p : At X d x Q) (m : q+3 = 2*d)
    {A : Field n 3} {V : Field n (q+3)} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ V)
    (h : into Q (A x) = A x) (e : into Q (V x) = V x)
    (f : ∀ u, Tangent X d x u → into Q (fderiv ℝ V x u) = 0) :
    into Q (extDeriv (fun y => cap q (A y) (V y)) x) =
      (3:ℂ) • cap (q+1) (contractAt Q (fderiv ℝ A x)) (V x) := by
  rw [cap_projected_d hx p s t h e f,contractAt,cap_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l := cap3 (fderiv ℝ A x (Q (axis i))) (V x) (Q (axis i))
  rw [top_create p m e,cap,_root_.map_zero] at l
  exact (sub_eq_zero.mp l.symm).symm

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def Anti (Q : HSpace n →L[ℝ] HSpace n) (x : HSpace n) (A : Form n 2) :=
  ∀ u v, A ![quarter n x (Q u),quarter n x (Q v)] = - A ![u,v]

lemma into_two (Q : HSpace n →L[ℝ] HSpace n) (A : Form n 2) (u v) :
    into Q A ![u,v] = A ![Q u,Q v] := DualTool.compose_two _ _ _ _

lemma anti_hor (hx : SmoothProj n d X) (p : At X d x Q) {A : Form n 2}
    (a : Anti Q x A) : into Q A = A := by
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext i; fin_cases i <;> rfl,into_two]
  have e := a (Q (t 0)) (Q (t 1))
  rw [p.holds hx (p.inside _),p.holds hx (p.inside _),a,neg_inj] at e
  exact e.symm

lemma anti_diag (hx : SmoothProj n d X) (p : At X d x Q) {A : Form n 2}
    (a : Anti Q x A) (v) : A ![v,quarter n x (Q v)] = 0 := by
  let t := quarter n x (Q v)
  have e := a v t
  have h : Q t = t := p.holds hx (p.inside v).rot
  rw [h,show quarter n x t = -Q v from quarter_twice (p.inside v)] at e
  have k : A ![t,-Q v] = A ![Q v,t] := by
    rw [exchange A (-Q v)]
    change -A.curryLeft (-Q v) ![t] = _
    rw [_root_.map_neg,ContinuousAlternatingMap.neg_apply,neg_neg]
    rfl
  have l : A ![Q v,t] = A ![v,t] := by
    conv_lhs => rhs; rw [show ![Q v,t] = ![Q v,Q t] from by rw [h]]
    rw [←into_two,anti_hor hx p a]
  change A ![t,-Q v] = _ at e
  rw [k,l] at e
  have z : (2:ℂ) * A ![v,t] = 0 := by rw [two_mul,←sub_neg_eq_add,←e,sub_self]
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

lemma resolve_left (B : Form n 2) (w v) :
    ∑ i : Idx n, (dot n (axis i) w : ℂ) * B ![axis i,v] = B ![w,v] := by
  have a := resolve_at (line B v) w
  simp only [Complex.real_smul,line_at] at a
  simp_rw [fun x => exchange B x v] at a
  simpa only [mul_neg,Finset.sum_neg_distrib,neg_inj] using a

lemma resolve_last (B : Form n 2) (w v) :
    ∑ i : Idx n, (dot n (axis i) w : ℂ) * B ![v,axis i] = B ![v,w] := by
  simpa only [Complex.real_smul,line_at] using resolve_at (line B v) w

lemma trace_free (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {A : Form n 2} (a : Anti (P x) x A) (v) :
    ∑ i : Idx n, A ![v,axis i] * ground P W x ![v,axis i] = 0 := by
  simp_rw [first_dot hx hw p,mul_comm (A ![v,_]),mul_assoc]
  rw [←Finset.mul_sum,resolve_last,anti_diag hx p a,mul_zero]

lemma paired_covectors (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {A : Form n 2} (a : Anti (P x) x A) (u v) :
    ∑ i : Idx n, ∑ j : Idx n, A ![axis i,axis j] *
        (ground P W x ![axis i,u] * ground P W x ![axis j,v]) = A ![u,v] := by
  let U := quarter n x (P x u)
  let V := quarter n x (P x v)
  have e (i j : Idx n) :
      A ![axis i,axis j] * (ground P W x ![axis i,u] * ground P W x ![axis j,v]) =
      - ((dot n (axis i) U : ℂ) * ((dot n (axis j) V : ℂ) * A ![axis i,axis j])) := by
    rw [last_dot hx hw p,last_dot hx hw p]
    unfold U V
    rw [mul_mul_mul_comm (-Complex.I),neg_mul_neg,Complex.I_mul_I]
    ring
  simp only [e,Finset.sum_neg_distrib,←Finset.mul_sum,resolve_last,resolve_left]
  rw [show A ![U,V] = -A ![u,v] from a u v,neg_neg]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


open PairedWedge

lemma alt_weighted {I : Type} [Fintype I] (c : I → ℂ)
    (f : I → HSpace n → (Fin q → HSpace n) → ℂ) (w : Fin (q+1) → HSpace n) :
    ∑ i, c i * alt (f i) w = alt (fun u t => ∑ i, c i * f i u t) w := by
  simp only [alt,Finset.mul_sum,Finset.smul_sum,mul_smul_comm]
  rw [Finset.sum_comm]

lemma alt_weighted2 {I : Type} [Fintype I] (c : I → ℂ)
    (f : I → HSpace n → HSpace n → (Fin q → HSpace n) → ℂ)
    (w : Fin (q+2) → HSpace n) :
    ∑ i, c i * alt (fun u => alt (f i u)) w =
      alt (fun u => alt (fun v t => ∑ i, c i * f i u v t)) w := by
  rw [alt_weighted]
  exact congrFun (congrArg alt (funext fun u => funext fun t =>
    alt_weighted c (fun i => f i u) t)) w

lemma double_create_sum (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {A : Form n 2} (a : Anti (P x) x A) (B : Form n q) (w : Fin (q+2) → HSpace n) :
    ∑ i : Idx n, ∑ j : Idx n, A ![axis i,axis j] *
      create (line (ground P W x) (axis i)) (create (line (ground P W x) (axis j)) B) w =
      2 * mul₂ A B w := by
  let M := ground P W x
  let c (k : Idx n × Idx n) := A ![axis k.1,axis k.2]
  let f (k : Idx n × Idx n) (u v : HSpace n) (t : Fin q → HSpace n) :=
    M ![axis k.1,u] * (M ![axis k.2,v] * B t)
  have e (u v : HSpace n) (t : Fin q → HSpace n) :
      ∑ k, c k * f k u v t = A ![u,v] * B t := by
    rw [Fintype.sum_prod_type,←paired_covectors hx p hw a u v,Finset.sum_mul]
    simp only [Finset.sum_mul,c,f,M,mul_assoc]
  have s := alt_weighted2 c f w
  simp_rw [e] at s
  rw [Fintype.sum_prod_type,twice] at s
  simp only [create_tensor,line_at]
  exact s

lemma cap2_at (A : Form n 2) (V : Form n (q+2)) (w : Fin q → HSpace n) :
    cap q A V w = ∑ i : Idx n, ∑ j : Idx n, A ![axis i,axis j] *
      ((V.curryLeft (axis i)).curryLeft (axis j)) w := by
  rw [cap_next]
  simp_rw [cap_next,cap_zero,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rfl

def factor (r : ℕ) : ℂ := -2 * (r+2 : ℂ) * (r+1 : ℂ)

lemma factor_ne (r : ℕ) : factor r ≠ 0 := by
  have b : (r:ℂ)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r+1)
  have c : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  exact mul_ne_zero (mul_ne_zero (by norm_num) b) c

lemma star_formula (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {A : Form n 2} (a : Anti (P x) x A) (r : ℕ) :
    cap (2*(r+1)) A (topPower P W (r+2) x) =
      factor r • mul₂ A (topPower P W r x) := by
  ext w
  rw [cap2_at,ContinuousAlternatingMap.smul_apply]
  let M := ground P W x
  let V := unitPower M r
  let D (i j : Idx n) := create (line M (axis i)) (create (line M (axis j)) V)
  have l (i j : Idx n) :
      A ![axis i,axis j] *
        (((topPower P W (r+2) x).curryLeft (axis i)).curryLeft (axis j)) w =
      (A ![axis i,axis j] * M ![axis i,axis j]) * (((r:ℂ)+2) * unitPower M (r+1) w) -
        (((r:ℂ)+2)*((r:ℂ)+1)) * (A ![axis i,axis j] * D i j w) := by
    rw [topPower,double_ins]
    simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,smul_eq_mul,
      D,V,M]
    ring
  have t (i : Idx n) : ∑ j : Idx n, A ![axis i,axis j] * M ![axis i,axis j] = 0 :=
    trace_free hx p hw a (axis i)
  have k : ∑ i, ∑ j, A ![axis i,axis j] * D i j w = 2 * mul₂ A V w :=
    double_create_sum hx p hw a V w
  simp only [l,Finset.sum_sub_distrib,←Finset.sum_mul,t,zero_mul,Finset.sum_const_zero,
    ←Finset.mul_sum,k,smul_eq_mul,factor]
  change _ = _ * mul₂ A V w
  ring

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma star_power (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {A : Field n 2} (a : Anti (P x) x (A x)) (r : ℕ) :
    cap (2*(r+1)) (A x) (topPower P W (r+2) x) =
      factor r • into (P x) (power W A r x) := by
  rw [star_formula hx p hw a,lift_power,into_mul,anti_hor hx p a]
  have z : into (P x) (unitPower (W x) r) = topPower P W r x := pullback_power _ _ _
  rw [z]

lemma anti_from_charts (p : At X d x Q) {A : Field n 2} (h : into Q (A x) = A x)
    (a : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
      let y := plot g t
      let D := fderiv ℝ (plot g) t
      ∀ u v, A y ![D (Complex.I • u),D (Complex.I • v)] = -A y ![D u,D v]) :
    Anti Q x (A x) := by
  intro u v
  have b : A x ![Q u,Q v] = A x ![u,v] := by rw [←into_two,h]
  obtain ⟨U,g,k,t,ht,pt,_,_,w⟩ := p.2
  obtain ⟨i,e⟩ := w u
  obtain ⟨j,f⟩ := w v
  rw [←b,e,f,←pt,quarter_rot k ht,quarter_rot k ht]
  exact a U g k t ht i j

lemma top_d2 (hx : SmoothProj n (r+2) X) (p : family X (r+2) P)
    (hw : Canonical W) (s : ContDiff ℝ ∞ W) {A : Field n 2} (b : ContDiff ℝ ∞ A)
    (mx : x ∈ X) (h : into (P x) (A x) = A x) :
    into (P x) (extDeriv (fun y => cap (2*(r+1)) (A y) (topPower P W (r+2) y)) x) =
      (-2:ℂ) • cap (2*(r+1)+1) (contractAt (P x) (fderiv ℝ A x)) (topPower P W (r+2) x) :=
  cap2_d (q:=2*(r+1)) hx (p.2 x mx) rfl b (top_sm p s (r+2)) h
    (top_hor hx (p.2 x mx) W (r+2)) (fun _ t => top_flat hx p hw s _ mx t)

lemma top_d3 (hx : SmoothProj n (r+2) X) (p : family X (r+2) P)
    (hw : Canonical W) (s : ContDiff ℝ ∞ W) {A : Field n 3} (b : ContDiff ℝ ∞ A)
    (mx : x ∈ X) (h : into (P x) (A x) = A x) :
    into (P x) (extDeriv (fun y => cap (2*r+1) (A y) (topPower P W (r+2) y)) x) =
      (3:ℂ) • cap (2*(r+1)) (contractAt (P x) (fderiv ℝ A x)) (topPower P W (r+2) x) :=
  cap3_d (q:=2*r+1) hx (p.2 x mx) rfl b (top_sm p s (r+2)) h
    (top_hor hx (p.2 x mx) W (r+2)) (fun _ t => top_flat hx p hw s _ mx t)

end
end OrthFrame

end

section

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def row (i : Fin (2*d)) : Fin d := ⟨i.val/2,by omega⟩

def frame (e f : Fin d → E) (i : Fin (2*d)) : E :=
  if i.val % 2 = 0 then e (row i) else f (row i)

def start (i : Fin (d+1)) : Fin (2*d+1) := ⟨2*i.val,by omega⟩

lemma start_inj : Injective (@start d) := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [start] at this
  omega

lemma start_left (e f : Fin (d+1) → E) (i : Fin (d+1)) :
    frame e f (start i).castSucc = e i := by
  have h : row (d:=d+1) (start i).castSucc = i := by
    ext
    simp [start,row]
  rw [frame,if_pos (show (start i).castSucc.val % 2 = 0 by simp [start]),h]

lemma start_right (e f : Fin (d+1) → E) (i : Fin (d+1)) :
    frame e f (start i).succ = f i := by
  have h : row (d:=d+1) (start i).succ = i := by
    ext
    simp only [row,start,Fin.val_succ]
    omega
  simp only [frame,h,if_neg (show (start i).succ.val % 2 ≠ 0 by
    simp only [start,Fin.val_succ]
    omega)]

lemma skip (i : Fin (d+1)) (j : Fin d) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  by_cases h : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.val_castSucc,if_pos h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),Fin.val_succ,if_neg h]

lemma remove_pair (e f : Fin (d+1) → E) (i : Fin (d+1)) :
    (start i).removeNth ((start i).castSucc.removeNth (frame e f)) =
      frame (e ∘ i.succAbove) (f ∘ i.succAbove) := by
  funext j
  let k := (start i).castSucc.succAbove ((start i).succAbove j)
  have kv : k.val = if j.val < 2*i.val then j.val else j.val+2 := by
    simp only [k,skip,start,Fin.val_castSucc]
    split_ifs <;> omega
  have same : k.val % 2 = j.val % 2 := by
    rw [kv]
    split <;> omega
  have kr : row (d:=d+1) k = i.succAbove (row j) := by
    ext
    rw [skip]
    by_cases g : (row j).val < i.val
    · rw [if_pos g]
      simp only [row] at g ⊢
      split at kv <;> omega
    · rw [if_neg g]
      simp only [row] at g ⊢
      split at kv <;> omega
  change frame e f k = _
  rw [frame,frame,same,kr]
  rfl

end
end PairedWedge

end

section

open OMA.S_wp_hodge_conjecture Set Function
open scoped Topology ContDiff BigOperators
namespace PairedWedge
noncomputable section
variable {n q d : ℕ} {E : Type}

def Standard (W : E → E → ℂ) (e f : Fin d → E) :=
  ∀ i j, W (e i) (e j) = 0 ∧ W (f i) (f j) = 0 ∧
    W (e i) (f j) = if i = j then Complex.I else 0

lemma different {W : E → E → ℂ} {e f : Fin d → E}
    (hw : ∀ x y, W y x = -W x y) (h : Standard W e f)
    (i j : Fin (2*d)) (hne : row i ≠ row j) :
    W (frame e f i) (frame e f j) = 0 := by
  rw [frame,frame]
  split <;> split
  · exact (h _ _).1
  · rw [(h _ _).2.2,if_neg hne]
  · rw [hw (e _) (f _),(h _ _).2.2,if_neg (Ne.symm hne),neg_zero]
  · exact (h _ _).2.1

lemma only_pairs {W : E → E → ℂ} {e f : Fin (d+1) → E}
    (hw : ∀ x y, W y x = -W x y) (h : Standard W e f)
    {i j : Fin (2*d+1)} (hij : i ≤ j)
    (hne : W (frame e f i.castSucc) (frame e f j.succ) ≠ 0) :
    i ∈ range start ∧ j = i := by
  have hr : row (d:=d+1) i.castSucc = row (d:=d+1) j.succ :=
    Classical.byContradiction fun nr => hne (different hw h i.castSucc j.succ nr)
  have hq := congrArg Fin.val hr
  simp only [row,Fin.val_succ,Fin.val_castSucc] at hq
  refine ⟨⟨⟨i.val/2,by omega⟩,?_⟩,by omega⟩
  ext
  simp only [start]
  omega

lemma paired {W : E → E → ℂ} {e f : Fin (d+1) → E}
    (hw : ∀ x y, W y x = -W x y) (h : Standard W e f)
    (p : (Fin (2*d) → E) → ℂ) :
    times W p (frame e f) = Complex.I *
      ∑ i : Fin (d+1), p (frame (e ∘ i.succAbove) (f ∘ i.succAbove)) := by
  rw [times,Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective start start_inj
  · intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have z : W (frame e f i.castSucc) (frame e f j.succ) = 0 := by
      by_contra nz
      exact hi (only_pairs hw h (Finset.mem_Ici.mp hj) nz).1
    rw [z,zero_mul,smul_zero]
  · intro i
    rw [Finset.sum_eq_single_of_mem (start i) (Finset.mem_Ici.mpr le_rfl)]
    · rw [remove_pair,start_left,start_right,(h i i).2.2,if_pos rfl,← two_mul,
        pow_mul,neg_one_sq,one_pow,one_smul]
    · intro j hj ne
      have z : W (frame e f (start i).castSucc) (frame e f j.succ) = 0 := by
        by_contra nz
        exact ne (only_pairs hw h (Finset.mem_Ici.mp hj) nz).2
      rw [z,zero_mul,smul_zero]

end
end PairedWedge

end
open PairedWedge
namespace PairedWedge
variable {d : ℕ} {E : Type}
lemma Standard.remove {W : E → E → ℂ} {e f : Fin (d+1) → E}
    (h : Standard W e f) (i : Fin (d+1)) :
    Standard W (e ∘ i.succAbove) (f ∘ i.succAbove) := by
  intro j k
  refine ⟨(h _ _).1,(h _ _).2.1,?_⟩
  simp only [Function.comp_apply,(h _ _).2.2,Fin.succAbove_right_injective.eq_iff]


end PairedWedge
open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


open PairedWedge

lemma frame_eval (M : Form n 2) {e f : Fin d → HSpace n}
    (h : Standard (fun u v => M ![u,v]) e f) :
    unitPower M d (frame e f) = Complex.I^d * d.factorial := by
  induction d with
  | zero =>
    change (unit0 (HSpace n)) _ = _
    simp [unit0]
  | succ d ih =>
    rw [unitPower_succ,mul₂_apply,paired (exchange M) h]
    have a (i : Fin (d+1)) : unitPower M d (frame (e ∘ i.succAbove) (f ∘ i.succAbove)) =
        Complex.I^d * d.factorial := ih (h.remove i)
    simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.factorial_succ,Nat.cast_mul,pow_succ]
    ring

lemma top_nonzero (hx : SmoothProj n d X) (p : family X d P) (hd : 1 ≤ d)
    (hw : Canonical W) (mx : x ∈ X) : topPower P W d x ≠ 0 := by
  obtain ⟨U,g,h,t,ht,pt,_,k⟩ := ProjectiveFrame.normalized n d X hx hd W hw x mx
  let D := fderiv ℝ (plot g) t
  let e (i : Fin d) := D (Pi.single i (1:ℂ))
  let f (i : Fin d) := D (Complex.I • (Pi.single i (1:ℂ) : HChartSpace d))
  have a (v) : P x (D v) = D v := (p.2 x mx).holds hx ⟨U,g,h,t,ht,pt,v,rfl⟩
  have st : Standard (fun u v => ground P W x ![u,v]) e f := by
    intro i j
    simp only [ground,DualTool.compose_two,e,f,a]
    have b := k i j
    exact b
  have ev : topPower P W d x (frame e f) = Complex.I^d * d.factorial := frame_eval _ st
  intro z
  rw [z] at ev
  change (0:ℂ) = _ at ev
  exact (mul_ne_zero (pow_ne_zero d Complex.I_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))) ev.symm

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma basis_value {D : HChartSpace d →L[ℝ] HSpace n} {A : Form n q}
    (b : Module.Basis (Fin q) ℝ (HChartSpace d)) (h : A (D ∘ b) = 0) :
    A.compContinuousLinearMap D = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro i hi
  let σ : Equiv.Perm (Fin q) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
  let L := (A.compContinuousLinearMap D).toAlternatingMap
  have e : L b = 0 := h
  change L (b ∘ σ) = 0
  rw [L.map_perm,e,smul_zero]

lemma into_top_zero {D : HChartSpace d →L[ℝ] HSpace n} {A : Form n q}
    (sp : ∀ v, ∃ u, Q v = D u) (a : into Q A = A)
    (b : Module.Basis (Fin q) ℝ (HChartSpace d)) (h : A (D ∘ b) = 0) :
    A = 0 := by
  ext v
  choose w e using fun i => sp (v i)
  have z := basis_value (D:=D) b h
  rw [←a,into_at,show Q ∘ v = D ∘ w from funext e]
  exact congrArg (fun B => B w) z

lemma top_multiple (p : At X d x Q) (m : q = 2*d) {V A : Form n q}
    (h : into Q V = V) (z : V ≠ 0) (a : into Q A = A) :
    ∃ c : ℂ, A = c • V := by
  obtain ⟨U,g,l,t,ht,_,_,_,sp⟩ := p.2
  let D := fderiv ℝ (plot g) t
  let b := Module.finBasisOfFinrankEq ℝ (HChartSpace d) ((chart_dim d).trans m.symm)
  have y : V (D ∘ b) ≠ 0 := fun y => z (into_top_zero sp h b y)
  let c := A (D ∘ b) / V (D ∘ b)
  refine ⟨c,sub_eq_zero.mp (into_top_zero (A:=A-c • V) sp ?_ b ?_)⟩
  · rw [_root_.map_sub,into_smul,a,h]
  · rw [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,show c * V (D ∘ b) = _ from div_mul_cancel₀ _ y,sub_self]

lemma mul_unique {V : Form n q} (z : V ≠ 0) {a b : ℂ} (e : a • V = b • V) :
    a = b := by
  obtain ⟨v,h⟩ : ∃ v, V v ≠ 0 := by
    by_contra! l
    exact z (ContinuousAlternatingMap.ext fun v => l v)
  exact mul_right_cancel₀ h (congrArg (fun A => A v) e)

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def minor (u v : HSpace n) : Form n 2 := create (dual u) (create (dual v) (unit0 _))

lemma minor_at (u v i j : HSpace n) :
    minor i j ![u,v] = dual u i * dual v j - dual u j * dual v i := by
  have s (a b : HSpace n) : dual a b = dual b a := by rw [dual_at,dual_at,dot_sym]
  rw [minor,create_at,head_rule]
  simp [PairedWedge.alt,create_at,unit0]
  rw [s i u,s j v,s i v,s j u,mul_comm (dual v i)]

def reader (w : Fin (q+2) → HSpace n) (B : Form n q) : Form n 2 :=
  ∑ i : Fin (q+1), ∑ j ≥ i, ((-1:ℤ)^(i.val+j.val)) •
    (B (j.removeNth (i.castSucc.removeNth w)) • minor (w i.castSucc) (w j.succ))

lemma reader_at (w : Fin (q+2) → HSpace n) (B : Form n q) (u v) :
    reader w B ![u,v] = create (dual u) (create (dual v) B) w := by
  rw [create_tensor,PairedWedge.two_alt]
  simp only [reader,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,minor_at]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  congr 1
  simp only [smul_eq_mul]
  ring

def createL (L : HSpace n →L[ℝ] ℂ) : Form n q →L[ℝ] Form n (q+1) :=
  (alternatizeUncurryFinCLM ℝ (HSpace n) ℂ).comp
    (((ContinuousLinearMap.compL ℝ (HSpace n) ℂ (Form n q)).flip L).comp Raising.times)

lemma reader_sm (w : Fin (q+2) → HSpace n) {B : Field n q} (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => reader w (B x)) := by
  apply DualTool.from_evaluations
  intro u
  rw [show u = ![u 0,u 1] from by funext i; fin_cases i <;> rfl]
  simp_rw [reader_at]
  exact (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ w).contDiff.comp
    ((createL (q:=q+1) (dual (u 0))).contDiff.comp
    ((createL (q:=q) (dual (u 1))).contDiff.comp s))

def sample (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : Field n q)
    (w : Fin (q+2) → HSpace n) (x : HSpace n) :=
  into (P x) (reader w (into (P x) (B x)))

lemma sample_sm (p : family X d P) {B : Field n q} (s : ContDiff ℝ ∞ B)
    (w : Fin (q+2) → HSpace n) :
    ContDiff ℝ ∞ (sample P B w) :=
  DualTool.restrict_sm p.1 (reader_sm w (DualTool.restrict_sm p.1 s))

lemma sample_at (p : At X d x (P x)) (B : Field n q) (w : Fin (q+2) → HSpace n) (u v) :
    sample P B w x ![u,v] = into (P x) (create (dual u) (create (dual v) (B x))) w := by
  rw [sample,into_two,reader_at,into_create,into_create,dual_proj p,dual_proj p]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def Reads (Q : HSpace n →L[ℝ] HSpace n) (A : Form n q) (V : Form n (q+2))
    (B : Form n 2) :=
  ∀ u v : HSpace n, into Q (create (dual u) (create (dual v) A)) = B ![u,v] • V

lemma read_local (hx : SmoothProj n d X) (p : At X d x (P x)) (m : q+2 = 2*d)
    {V : Form n (q+2)} (h : into (P x) V = V) {t : Fin (q+2) → HSpace n} (z : V t ≠ 0)
    (A : Field n q) :
    Reads (P x) (A x) V ((V t)⁻¹ • sample P A t x) := by
  intro u v
  obtain ⟨c,e⟩ := top_multiple p m h (show V ≠ 0 from fun y => z (by rw [y]; rfl))
    (into_idem hx p (create (dual u) (create (dual v) (A x))))
  rw [ContinuousAlternatingMap.smul_apply,sample_at p,e,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ z,mul_one]

lemma read_unique {V : Form n (q+2)} (z : V ≠ 0)
    {A : Form n q} {B C : Form n 2} (b : Reads Q A V B) (c : Reads Q A V C) :
    B = C := by
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext i; fin_cases i <;> rfl]
  exact mul_unique z ((b _ _).symm.trans (c _ _))

lemma read_global (hx : SmoothProj n d X) (p : family X d P) (m : q+2 = 2*d)
    {V : Field n (q+2)} (s : ContDiff ℝ ∞ V) (h : ∀ y ∈ X, into (P y) (V y) = V y)
    (z : ∀ y ∈ X, V y ≠ 0) {A : Field n q} (a : ContDiff ℝ ∞ A) :
    ∃ B : Field n 2, ContDiff ℝ ∞ B ∧ ∀ y ∈ X, Reads (P y) (A y) (V y) (B y) := by
  have k (y) (my : y ∈ X) : ∃ w, V y w ≠ 0 := by
    by_contra! b
    exact z y my (ContinuousAlternatingMap.ext b)
  obtain ⟨B,b,e⟩ := CoordinateTrace.extend_local (FiberPiece.projective_compact hx.1)
    (fun y => Reads (P y) (A y) (V y)) (by
      intro x mx
      obtain ⟨w,hw⟩ := k x mx
      have j : ContDiff ℝ ∞ (fun y => V y w) :=
        (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ w).contDiff.comp s
      refine ⟨{y | V y w ≠ 0},fun y => (V y w)⁻¹ • sample P A w y,
        isOpen_ne_fun j.continuous continuous_const,hw,?_,?_⟩
      · intro y hy
        exact (j.contDiffAt.inv hy).smul (sample_sm p a w).contDiffAt
      intro y hy c hc
      exact read_unique (z y hy.1) hc (read_local hx (p.2 y hy.1) m (h y hy.1) hy.2 A))
  refine ⟨B,b,?_⟩
  intro y my
  obtain ⟨w,hw⟩ := k y my
  have t := read_local hx (p.2 y my) m (h y my) hw A
  rw [e y my _ t] at t
  exact t

lemma reads_hor (hx : SmoothProj n d X) (p : At X d x Q)
    {V : Form n (q+2)} (z : V ≠ 0) {A : Form n q} {B : Form n 2}
    (b : Reads Q A V B) (u v) : B ![Q u,Q v] = B ![u,v] := by
  have j (v) := p.holds hx (p.inside v)
  apply mul_unique z
  rw [← b,← b]
  simp only [into_create,dual_proj p,j]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma euler_map (hx : SmoothProj n d X) (p : At X d x Q) {A : Form n (q+1)}
    (a : into Q A = A) :
    ∑ i : Idx n, (Raising.times (A.curryLeft (axis i))).comp (dual (Q (axis i))) =
      A.curryLeft := by
  ext u : 1
  rw [_root_.sum_apply]
  have h : A.curryLeft (Q u) = A.curryLeft u := by
    rw [← a,into_head,into_head,p.holds hx (p.inside _)]
  refine Eq.trans ?_ ((resolve_at A.curryLeft (Q u)).trans h)
  refine Finset.sum_congr rfl fun i _ => ?_
  change dual (Q (axis i)) u • A.curryLeft (axis i) = _
  rw [dual_at,← p.1,dot_sym,Complex.coe_smul]

lemma euler_create (hx : SmoothProj n d X) (p : At X d x Q) {A : Form n (q+1)}
    (a : into Q A = A) :
    ∑ i : Idx n, create (dual (Q (axis i))) (A.curryLeft (axis i)) =
      ((q+1:ℕ) : ℂ) • A := by
  have e := congrArg (alternatizeUncurryFinCLM ℝ (HSpace n) ℂ) (euler_map hx p a)
  rw [_root_.map_sum] at e
  refine e.trans ?_
  change alternatizeUncurryFin A.curryLeft = _
  rw [alternatizeUncurryFin_curryLeft]
  ext u
  rw [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,Nat.cast_smul_eq_nsmul]

def rankSum (Q : HSpace n →L[ℝ] HSpace n) :=
  ∑ i : Idx n, dual (Q (axis i)) (axis i)

lemma euler_sum (hx : SmoothProj n d X) (p : At X d x Q) {A : Form n (q+1)}
    (a : into Q A = A) :
    ∑ i : Idx n, (create (dual (Q (axis i))) A).curryLeft (axis i) =
      (rankSum Q - ((q+1:ℕ) : ℂ)) • A := by
  simp_rw [anticomm]
  rw [Finset.sum_sub_distrib,←Finset.sum_smul,euler_create hx p a]
  ext u
  simp only [rankSum,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,sub_mul]

lemma exact_rank (hx : SmoothProj n d X) (p : At X d x Q) {V : Form n (q+1)}
    (m : q+1 = 2*d) (h : into Q V = V) (z : V ≠ 0) :
    rankSum Q = ((q+1:ℕ) : ℂ) := by
  have e := euler_sum hx p h
  have k (i : Idx n) : (create (dual (Q (axis i))) V).curryLeft (axis i) = 0 := by
    rw [top_create p m h]
    rfl
  simp only [k,Finset.sum_const_zero] at e
  exact sub_eq_zero.mp (mul_unique z (e.symm.trans (zero_smul ℂ V).symm))

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma read_reconstruct (hx : SmoothProj n d X) (p : At X d x Q) (m : q+3 = 2*d)
    {V : Form n (q+3)} (h : into Q V = V) (z : V ≠ 0) {A : Form n (q+1)} {B : Form n 2}
    (b : Reads Q A V B) :
    cap (q+1) B V = (2:ℂ) • into Q A := by
  let L (i : Idx n) := dual (Q (axis i))
  let T (i : Idx n) := create (L i) (into Q A)
  have j (i) : into Q (T i) = T i := by
    rw [show T i = into Q (create (dual (axis i)) A) by
      rw [into_create,dual_proj p]]
    exact into_idem hx p _
  have k (i) : ∑ u : Idx n, (create (L u) (T i)).curryLeft (axis u) = T i := by
    have e := euler_sum hx p (j i)
    rw [exact_rank hx p m h z,show ((q+3:ℕ) : ℂ) - ((q+2:ℕ) : ℂ) = 1 by push_cast; ring,
      one_smul] at e
    exact e
  have c (i j : Idx n) : B ![axis i,axis j] • V = create (L i) (T j) := by
    rw [←b,into_create,into_create,dual_proj p,dual_proj p]
  have eq : cap (q+1) B V =
      ∑ i : Idx n, ∑ j : Idx n, takeFirst (axis j)
        ((create (L i) (T j)).curryLeft (axis i)) := by
    ext w
    simp only [cap2_at,ContinuousAlternatingMap.sum_apply,← c,ins_scale]
    rfl
  rw [eq,Finset.sum_comm]
  simp_rw [← _root_.map_sum,k]
  have e := euler_sum hx p (into_idem hx p A)
  rw [exact_rank hx p m h z,show ((q+3:ℕ) : ℂ) - ((q+1:ℕ) : ℂ) = 2 by push_cast; ring] at e
  exact e

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def spin (Q : HSpace n →L[ℝ] HSpace n) (x : HSpace n) (z : ℂ) :=
  z.re • Q + z.im • ((quarter n x).comp Q)

lemma spin_at (Q : HSpace n →L[ℝ] HSpace n) (x : HSpace n) (z : ℂ) (v : HSpace n) :
    spin Q x z v = z.re • Q v + z.im • quarter n x (Q v) := rfl

lemma spin_dot (hx : SmoothProj n d X) (p : At X d x Q) {z : ℂ} (a : ‖z‖ = 1)
    (u v : HSpace n) :
    dot n (spin Q x z u) (spin Q x z v) = dot n u (Q v) := by
  have c : z.re*z.re + z.im*z.im = 1 := by
    change Complex.normSq z = 1
    rw [Complex.normSq_eq_norm_sq,a,one_pow]
  have j : dot n (Q u) (Q v) = dot n u (Q v) := by rw [p.1,p.holds hx (p.inside v)]
  simp only [spin_at,_root_.map_add,_root_.map_smul,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,quarter_skew p.selfadj,quarter_twice (p.inside v),_root_.map_neg,neg_neg,j]
  linear_combination dot n u (Q v) * c

lemma spin_fixed (hx : SmoothProj n d X) (p : At X d x Q) (z : ℂ) (v : HSpace n) :
    Q (spin Q x z v) = spin Q x z v := by
  simp only [spin_at,_root_.map_add,_root_.map_smul,p.holds hx (p.inside v),
    p.holds hx (p.inside v).rot]

lemma spin_quarter (hx : SmoothProj n d X) (p : At X d x Q) (z : ℂ) (v : HSpace n) :
    spin Q x z (quarter n x v) = quarter n x (spin Q x z v) := by
  simp only [spin_at,_root_.map_add,_root_.map_smul,commute hx p]

lemma spin_dual (hx : SmoothProj n d X) (p : At X d x Q) {z : ℂ} (a : ‖z‖ = 1)
    (u : HSpace n) :
    (dual (spin Q x z u)).comp (spin Q x z) = dual (Q u) := by
  ext v : 1
  rw [ContinuousLinearMap.comp_apply,dual_at,dual_at,spin_dot hx p a]

lemma spin_ground (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {z : ℂ} (a : ‖z‖ = 1) :
    into (spin (P x) x z) (ground P W x) = ground P W x := by
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext i; fin_cases i <;> rfl,into_two,
    ground_at hw p,spin_fixed hx p,spin_fixed hx p,← spin_quarter hx p,spin_dot hx p a,
    commute hx p,first_dot hx hw p]

lemma spin_top (hx : SmoothProj n d X) (p : At X d x (P x)) (hw : Canonical W)
    {z : ℂ} (a : ‖z‖ = 1) (k : ℕ) :
    into (spin (P x) x z) (topPower P W k x) = topPower P W k x :=
  (pullback_power _ _ _).trans (congrArg (fun f => unitPower f k) (spin_ground hx p hw a))

lemma spin_chart (h : HolLiftInto X U g) (ht : t ∈ U)
    (k : ∀ u, Q (fderiv ℝ (plot g) t u) = fderiv ℝ (plot g) t u) (z : ℂ) (u) :
    spin Q (plot g t) z (fderiv ℝ (plot g) t u) = fderiv ℝ (plot g) t (z • u) := by
  have e : z • u = z.re • u + z.im • (Complex.I • u) := by
    conv_lhs => rw [←Complex.re_add_im z]
    have m (c : ℝ) (v : HChartSpace d) : (c : ℂ) • v = c • v := by
      rw [show (c : ℂ) = c • (1:ℂ) by simp,smul_assoc,one_smul]
    rw [add_smul,mul_smul,m,m]
  rw [spin_at,k,quarter_rot h ht,e,_root_.map_add,_root_.map_smul _ z.re,_root_.map_smul _ z.im]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def Rotates (X : Set (HSpace n)) (d a b : ℕ) (A : Field n q) :=
  ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
    ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin q → HChartSpace d,
      let D := fderiv ℝ (plot g) t
      A (plot g t) (fun i => D (z • v i)) = (z^a*(star z)^b) * A (plot g t) (fun i => D (v i))

lemma spin_pull (hx : SmoothProj n d X) (p : At X d x Q)
    {a b : ℕ} {A : Field n q} (e : Rotates X d a b A) {z : ℂ} (k : ‖z‖ = 1) :
    into (spin Q x z) (A x) = (z^a*(star z)^b) • into Q (A x) := by
  obtain ⟨U,g,h,t,ht,pt,_,f,b₁⟩ := p.2
  apply ContinuousAlternatingMap.ext
  intro w
  choose v hv using fun i => b₁ (w i)
  have j (i) : spin Q x z (w i) = fderiv ℝ (plot g) t (z • v i) := by
    rw [←spin_chart h ht f z (v i),←hv,pt,spin_at,spin_at,p.holds hx (p.inside _)]
  rw [into_at,ContinuousAlternatingMap.smul_apply,smul_eq_mul,into_at]
  simp only [comp_def,j,hv]
  rw [←pt]
  exact e U g h t ht z k v

lemma restrict_spin (hx : SmoothProj n d X) (p : At X d x Q) (z : ℂ) (A : Form n q) :
    into (spin Q x z) (into Q A) = into (spin Q x z) A := by
  ext v
  simp only [into_at,comp_def,spin_fixed hx p]

lemma spin_reads (hx : SmoothProj n (r+2) X) (p : At X (r+2) x (P x)) (hw : Canonical W)
    {a b : ℕ} {A : Field n (2*(r+1))} (e : Rotates X (r+2) a b A)
    (k : topPower P W (r+2) x ≠ 0) {B : Form n 2}
    (l : Reads (P x) (A x) (topPower P W (r+2) x) B)
    {z : ℂ} (nz : ‖z‖ = 1) (u v) :
    B ![spin (P x) x z u,spin (P x) x z v] = (z^a*(star z)^b) * B ![u,v] := by
  have t := congrArg (into (spin (P x) x z)) (l (spin (P x) x z u) (spin (P x) x z v))
  rw [restrict_spin hx p,into_create,into_create,spin_dual hx p nz,spin_dual hx p nz,
    spin_pull hx p e nz,create_scale,create_scale,into_smul] at t
  erw [spin_top hx p hw nz (r+2)] at t
  have y := l u v
  rw [into_create,into_create,dual_proj p,dual_proj p] at y
  rw [y,smul_smul] at t
  exact mul_unique k t.symm

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def turn (s : ℝ) : ℂ := Complex.exp ((s : ℂ)*Complex.I)
lemma turn_zero : turn 0 = 1 := by simp [turn]
lemma turn_norm (s : ℝ) : ‖turn s‖ = 1 := Complex.norm_exp_ofReal_mul_I s
lemma turn_deriv : HasDerivAt turn Complex.I 0 := by
  have e := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).cexp
  simpa [turn] using! e

lemma turn_star : HasDerivAt (fun s => star (turn s)) (-Complex.I) 0 := by
  have e := (hasDerivAt_const (0:ℝ) Complex.conjCLE.toContinuousLinearMap).clm_apply turn_deriv
  simpa [Complex.star_def] using e

def weight (a b : ℕ) : ℂ := (a-b:ℂ) * Complex.I

lemma weight_ne {a b : ℕ} (h : a ≠ b) : weight a b ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero

lemma char_deriv (a b : ℕ) :
    HasDerivAt (fun s => turn s ^ a * (star (turn s)) ^ b) (weight a b) 0 := by
  have e := (turn_deriv.pow a).mul (turn_star.pow b)
  simp only [Pi.pow_apply,turn_zero,star_one,one_pow,mul_one,one_mul] at e
  rw [show weight a b = a * Complex.I + b * -Complex.I by unfold weight; ring]
  exact e

lemma weight_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b : ℕ} (B : F →L[ℝ] F →L[ℝ] ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ u v, B (z • u) (z • v) = (z^a * (star z)^b) * B u v)
    (u v) :
    B (Complex.I • u) v + B u (Complex.I • v) = weight a b * B u v := by
  have e := ((hasDerivAt_const (0:ℝ) B).clm_apply (turn_deriv.smul_const u)).clm_apply
    (turn_deriv.smul_const v)
  simp only [turn_zero,one_smul,_root_.zero_apply,zero_add] at e
  exact e.unique (((char_deriv a b).mul_const (B u v)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => h _ (turn_norm s) u v))

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


def orientation (a b : ℕ) := if weight a b / 2 = -Complex.I then -Complex.I else Complex.I
lemma orientation_ok (a b : ℕ) :
    orientation a b = Complex.I ∨ orientation a b = -Complex.I := by
  unfold orientation
  split <;> simp

lemma weight_sign {a b : ℕ} {t : ℂ}
    (h : (weight a b / 2) * ((weight a b / 2) * t) = -t) :
    weight a b / 2 * t = orientation a b * t := by
  unfold orientation
  split
  · rename_i k
    rw [k]
  rename_i k
  refine mul_left_cancel₀ (sub_ne_zero.mpr k) ?_
  linear_combination h - t * Complex.I_sq

lemma weight_left {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {a b : ℕ} (ne : a ≠ b) (B : F →L[ℝ] F →L[ℝ] ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ u v, B (z • u) (z • v) = (z^a * (star z)^b) * B u v)
    (u v) :
    B (Complex.I • u) v = orientation a b * B u v := by
  have c (t : F) : Complex.I • (Complex.I • t) = -t := by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  have e (w y) : B (Complex.I • w) y = weight a b / 2 * B w y := by
    have l := weight_sum B h (Complex.I • w) y
    have r := weight_sum B h w (Complex.I • y)
    rw [c,_root_.map_neg,_root_.neg_apply] at l
    rw [c,_root_.map_neg,add_comm] at r
    have k := mul_left_cancel₀ (weight_ne ne) (l.symm.trans r)
    have j := weight_sum B h w y
    rw [← k] at j
    linear_combination j / 2
  rw [e]
  apply weight_sign
  rw [←e,←e,c,_root_.map_neg,_root_.neg_apply]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma fix_plot (hx : SmoothProj n d X) (p : family X d P) (h : HolLiftInto X U g) (ht : t ∈ U)
    (u) : P (plot g t) (fderiv ℝ (plot g) t u) = fderiv ℝ (plot g) t u :=
  (p.2 _ (h.2.2 t ht).2).holds hx ⟨U,g,h,t,ht,rfl,u,rfl⟩

lemma single_spin (hx : SmoothProj n (r+2) X) (p : family X (r+2) P)
    (hw : Canonical W) {a b : ℕ} (ne : a ≠ b) {A : Field n (2*(r+1))}
    (e : Rotates X (r+2) a b A) {B : Field n 2}
    (l : ∀ y ∈ X, Reads (P y) (A y) (topPower P W (r+2) y) (B y))
    (c : ℂ) {U : Set (HChartSpace (r+2))} {g : HChartSpace (r+2) → (Fin (n+1) → ℂ)}
    {t : HChartSpace (r+2)} (h : HolLiftInto X U g) (ht : t ∈ U) (u v) :
    let D := fderiv ℝ (plot g) t
    let M := (c • B) (plot g t)
    M ![D (Complex.I • u),D v] = orientation a b * M ![D u,D v] := by
  intro D M
  let y := plot g t
  let L := (Raising.linear.comp ((B y).compContinuousLinearMap D).curryLeft)
  have ev (u v) : L u v = B y ![D u,D v] := by
    change line ((B y).compContinuousLinearMap D) u v = _
    rw [line_at,compContinuousLinearMap_apply,show D ∘ ![u,v] = ![D u,D v] by funext i; fin_cases i <;> rfl]
  have k : y ∈ X := (h.2.2 t ht).2
  have rot (z : ℂ) (nz : ‖z‖ = 1) (u v) : L (z • u) (z • v) = (z^a*(star z)^b) * L u v := by
    have m := spin_reads hx (p.2 y k) hw e (top_nonzero hx p (by omega) hw k) (l y k) nz (D u) (D v)
    rw [ev,ev]
    unfold y D at m
    rw [spin_chart h ht (fix_plot hx p h ht),spin_chart h ht (fix_plot hx p h ht)] at m
    exact m
  have j := weight_left ne L rot u v
  rw [ev,ev] at j
  change (c • B y) ![D (Complex.I • u),D v] = _ * (c • B y) ![D u,D v]
  rw [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,j,
    smul_eq_mul,smul_eq_mul,mul_left_comm]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma same_exterior (hx : SmoothProj n d X) (p : family X d P) {A B : Field n q}
    (s : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B)
    (eq : ∀ y ∈ X, into (P y) (A y) = into (P y) (B y))
    (h : HolLiftInto X U g) (ht : t ∈ U) (v : Fin (q+1) → HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    extDeriv A (plot g t) (fun i => D (v i)) = extDeriv B (plot g t) (fun i => D (v i)) := by
  intro D
  let back := fun C : Field n q => fun y =>
    (C (plot g y)).compContinuousLinearMap (fderiv ℝ (plot g) y)
  have ev : back A =ᶠ[𝓝 t] back B := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    apply ContinuousAlternatingMap.ext
    intro f
    let L := fderiv ℝ (plot g) y
    have k : P (plot g y) ∘ (L ∘ f) = L ∘ f :=
      funext fun i => (p.2 _ (h.2.2 y hy).2).holds hx ⟨U,g,h,y,hy,rfl,f i,rfl⟩
    have j := congrArg (fun u => u (L ∘ f)) (eq (plot g y) (h.2.2 y hy).2)
    simp only [into_at,k] at j
    exact j
  have e : extDeriv (back A) t = extDeriv (back B) t := by
    unfold extDeriv
    rw [ev.fderiv_eq]
  have a {C : Field n q} (c : ContDiff ℝ ∞ C) :
      extDeriv (back C) t = (extDeriv C (plot g t)).compContinuousLinearMap D :=
    extDeriv_pullback (c.differentiable (by simp) _) (plot_smooth h t ht) (by simp;decide)
  rw [a s,a b] at e
  exact congrArg (fun F => F v) e

lemma closed_transfer (hx : SmoothProj n d X) (p : family X d P) {A B : Field n (2*q)}
    (s : ContDiff ℝ ∞ A) (b : OffDiagonalTest X d q B) (c : ℂ)
    (eq : ∀ y ∈ X, into (P y) (A y) = c • into (P y) (B y))
    (mx : x ∈ X) : into (P x) (extDeriv A x) = 0 := by
  obtain ⟨sm,_,_,_,_,h⟩ := b
  have t : ContDiff ℝ ∞ B := contDiff_infty.mpr sm
  have m : ∀ y ∈ X, into (P y) (A y) = into (P y) ((c • B) y) := eq
  obtain ⟨U,g,k,u,hu,pt,_,_,sp⟩ := (p.2 x mx).2
  apply ContinuousAlternatingMap.ext
  intro v
  choose w e using fun i => sp (v i)
  rw [into_at,show P x ∘ v = _ from funext e]
  change extDeriv A x (fun i => fderiv ℝ (plot g) u (w i)) = 0
  rw [← pt,same_exterior (B:=c • B) hx p s (t.const_smul c) m k hu,
    OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1.scale_diff,ContinuousAlternatingMap.smul_apply]
  erw [(h U g k u hu).1 w,smul_zero]

lemma cap_one_zero {q : ℕ} (p : At X d x Q)
    (m : q+1 = 2*d) {V : Form n (q+1)} (hv : into Q V = V)
    (z : V ≠ 0) {C : Form n 1} (k : cap q C V = 0) (v) :
    C ![Q v] = 0 := by
  have e := cap1 C V (Q v)
  rw [top_create p m hv,k,cap_zero] at e
  have l : create (dual (Q v)) (0 : Form n q) = 0 := by
    exact (createL (q:=q) (dual (Q v))).map_zero
  rw [l,sub_zero,cap,_root_.map_zero] at e
  exact mul_unique z (e.symm.trans (zero_smul ℂ V).symm)

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


lemma coclosed (hx : SmoothProj n (r+2) X) (p : family X (r+2) P) (hw : Canonical W)
    (s : ContDiff ℝ ∞ W) {A : Field n 2} (a : ContDiff ℝ ∞ A)
    {η : Field n (2*(r+1))} (e : OffDiagonalTest X (r+2) (r+1) η)
    (j : ∀ y ∈ X, cap (2*(r+1)) (A y) (topPower P W (r+2) y) =
      factor r • into (P y) (η y))
    (mx : x ∈ X) (h : into (P x) (A x) = A x) (v) :
    ∑ i : Idx n, fderiv ℝ A x (P x (axis i)) ![P x (axis i),P x v] = 0 := by
  let L := fun y => cap (2*(r+1)) (A y) (topPower P W (r+2) y)
  have sm : ContDiff ℝ ∞ L := cap_sm (q:=2*(r+1)) a (top_sm p s (r+2))
  have k : into (P x) (extDeriv L x) = 0 := by
    refine closed_transfer hx p sm e (factor r) ?_ mx
    intro y my
    exact (cap_hor (q:=2*(r+1)) hx (p.2 y my) (A y) (top_hor hx (p.2 y my) W (r+2))).trans (j y my)
  have f := top_d2 hx p hw s a mx h
  let C := contractAt (P x) (fderiv ℝ A x)
  have z : cap (2*(r+1)+1) C (topPower P W (r+2) x) = 0 := by
    have l : (-2:ℂ) • cap (2*(r+1)+1) C (topPower P W (r+2) x) = 0 := f.symm.trans k
    have t := congrArg (fun b => (-2:ℂ)⁻¹ • b) l
    simp only [inv_smul_smul₀ (show (-2:ℂ) ≠ 0 by norm_num)] at t
    refine t.trans ?_
    ext u
    exact mul_zero _
  have g₀ := cap_one_zero (q:=2*(r+1)+1) (p.2 x mx) rfl (top_hor hx (p.2 x mx) W (r+2))
    (top_nonzero hx p (by omega) hw mx) z v
  unfold C contractAt at g₀
  rw [ContinuousAlternatingMap.sum_apply] at g₀
  exact g₀

lemma read_fac (hx : SmoothProj n (r+2) X) (p : family X (r+2) P) (hw : Canonical W)
    {A : Field n 2} {η : Field n (2*(r+1))} (mx : x ∈ X)
    (b : Reads (P x) (η x) (topPower P W (r+2) x) (A x)) :
    cap (2*(r+1)) (((factor r / 2) • A) x) (topPower P W (r+2) x) =
      factor r • into (P x) (η x) := by
  have t := read_reconstruct (q:=2*r+1) hx (p.2 x mx) rfl
    (top_hor hx (p.2 x mx) W (r+2)) (top_nonzero hx p (by omega) hw mx) b
  rw [Pi.smul_apply,cap_mul_l]
  erw [t,smul_smul,div_mul_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num)]

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
open VolumePatch Raising ContinuousAlternatingMap
variable {n d r q : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}
  {P : HSpace n → HSpace n →L[ℝ] HSpace n} {Q : HSpace n →L[ℝ] HSpace n}
  {W : AmbientForm (HSpace n) 2} {u v w : HSpace n}


set_option maxHeartbeats 900000 in
theorem inverse_seed : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro n r X hx _ d E I e W hw s G η test _
  change Canonical W at hw
  obtain ⟨P,p⟩ := projection hx
  have h := test
  obtain ⟨sm,a,b,_,ne,t⟩ := h
  have m : ContDiff ℝ ∞ η := contDiff_infty.mpr sm
  have z : ∀ y ∈ X, topPower P W (r+2) y ≠ 0 :=
    fun y my => top_nonzero hx p (by omega) hw my
  have k : Rotates X (r+2) a b η := fun U g h u hu => (t U g h u hu).2
  obtain ⟨B,f,l⟩ := read_global (q:=2*(r+1)) hx p rfl (top_sm p s (r+2))
    (fun y my => top_hor hx (p.2 y my) W (r+2)) z m
  let c := factor r / 2
  let A := c • B
  have sa : ContDiff ℝ ∞ A := f.const_smul c
  have hor (y) (my : y ∈ X) : into (P y) (A y) = A y := by
    apply ContinuousAlternatingMap.ext
    intro w
    rw [show w = ![w 0,w 1] from by funext i; fin_cases i <;> rfl,into_two]
    simp only [A,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
      reads_hor hx (p.2 y my) (z y my) (l y my)]
  have recov (y) (my : y ∈ X) : cap (2*(r+1)) (A y) (topPower P W (r+2) y) =
      factor r • into (P y) (η y) := read_fac hx p hw my (l y my)
  have rot := fun U g h t ht => single_spin hx p hw ne k l c (U:=U) (g:=g) (t:=t) h ht
  have sign := orientation_ok a b
  refine ⟨P,p,fun U g h t ht => fix_plot hx p h ht,power W A,orientation a b,?_,?_,sa,?_,?_,
    sign,rot⟩
  · intro i hi q x v
    exact mul₂_apply _ _ _
  · intro x mx v
    have ant : Anti (P x) x (A x) := by
      refine anti_from_charts (A:=A) (p.2 x mx) (hor x mx) ?_
      intro U g hg t ht y D
      exact OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1.anti D (A y) (rot U g hg t ht) sign
    have eq := (recov x mx).symm.trans (star_power (A:=A) hx (p.2 x mx) hw ant r)
    have a₀ := congrArg (fun u => (factor r)⁻¹ • u) eq
    simp only [inv_smul_smul₀ (factor_ne r)] at a₀
    exact congrArg (fun u => u v) a₀
  · intro x mx u v
    exact (into_two _ _ _ _).symm.trans (congrArg (fun L => L ![u,v]) (hor x mx))
  · intro x mx
    exact coclosed hx p hw s sa test recov mx (hor x mx)

end
end OrthFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  exact OrthFrame.inverse_seed
