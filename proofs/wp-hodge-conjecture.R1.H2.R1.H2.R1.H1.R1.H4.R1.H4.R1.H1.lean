import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Equicontinuity

section

/-!
# Forward local regularization of continuous two-forms

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H1 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The later reductions here are mine.

In the chosen coordinates write B for the restricted field multiplied
by a cutoff. Average its translates with a smooth radial probability
density. The correction integrates a one-form obtained by inserting
the displacement into the two extreme components. The circle identity
and differentiation under the integral show that the average minus B
minus the exterior derivative of the correction has mixed type.
For smooth representatives in the closure of I the required closedness
of the extreme coefficients follows by testing against compactly
supported scalar functions and integrating by parts.

The output is the sum of the original field multiplied by 1 minus χ,
the average pulled back and multiplied by χ, and the wedge of dχ with
the pulled back correction. The last term gives the product rule.
The derivative of every chart transition is complex linear, so the
mixed remainder has the required type along every lift. The correction
vanishes on mixed fields, which also proves preservation of I.

The averaging term is smooth for every continuous field. Its profile
is continuous in operator norm by an integral estimate on a compact
set. A second cutoff protects the previously regular region. For
small shifts the remainder there depends only on this truncated input.
The Arzelà-Ascoli argument in the parent reduction supplies compactness.
This proves the forward step. A transpose density theorem is a separate
hypothesis in the reduction.

The integration and chart arguments reuse my earlier proofs in this
batch, including the normalized lift calculation which uses projective
coordinates from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/commit/1c227905b31b994b459e57bd2926cc120bb770fc
https://github.com/William7743/open-math-agents/commit/c560f3ef0e3e42d70d379ba27fe42f69682aa00b
https://github.com/William7743/open-math-agents/commit/397fcb52cb6dac138165d2805ff303d4ee38e45f
For the compact test function criterion and integration by parts see
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean
-/

end

section

section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section

lemma integrable_compact {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : K → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {E F G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  {μ : Measure K} [IsFiniteMeasure μ] {f : E × G → F} {p : K → G}

def firstD (f : E × G → F) (x : E × G) :=
  fderiv ℝ (fun y => f (y,x.2)) x.1

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma smooth_firstD (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstD f) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (x : E × G) (y : E) => f (y,x.2))) := by
    exact df.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact h.fderiv contDiff_fst (by simp)

omit [CompleteSpace F] in
lemma param_d (df : ContDiff ℝ ∞ f) (cp : Continuous p) (μ : Measure K)
    [IsFiniteMeasure μ] (x : E) :
    HasFDerivAt (fun y => ∫ t, f (y,p t) ∂μ) (∫ t, firstD f (x,p t) ∂μ) x := by
  let A := fun y t => f (y,p t)
  let B := fun y t => firstD f (y,p t)
  have d := smooth_firstD df
  have cc (y : E) : Continuous (A y) := df.continuous.comp (continuous_const.prodMk cp)
  have cb (y : E) : Continuous (B y) := d.continuous.comp (continuous_const.prodMk cp)
  have cpct := (isCompact_closedBall x 1).prod (isCompact_univ (X:=K))
  have bnd : Continuous (fun r : E × K => B r.1 r.2) :=
    d.continuous.comp (continuous_fst.prodMk (cp.comp continuous_snd))
  obtain ⟨M,hM⟩ := cpct.exists_bound_of_continuousOn bnd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=A) (F':=B) (bound:=fun _ => M)
    (closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun y => (integrable_compact (cc y)).aestronglyMeasurable)
    (integrable_compact (cc x)) (integrable_compact (cb x)).aestronglyMeasurable
    (Eventually.of_forall fun t y hy => hM (y,t) ⟨hy,mem_univ _⟩)
    (integrable_const _) ?_
  refine Eventually.of_forall fun t y _ => ?_
  have h : ContDiff ℝ ∞ (fun z : E => f (z,p t)) := df.comp (contDiff_id.prodMk contDiff_const)
  exact (h.differentiable (by simp) y).hasFDerivAt

lemma param_smooth (df : ContDiff ℝ ∞ f) (cp : Continuous p) (μ : Measure K)
    [IsFiniteMeasure μ] : ContDiff ℝ ∞ (fun y => ∫ t, f (y,p t) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (param_d df cp μ x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (param_d df cp μ x).differentiableAt,by simp,?_⟩
    have e : fderiv ℝ (fun y => ∫ t, f (y,p t) ∂μ) =
        fun x => ∫ t, firstD f (x,p t) ∂μ := funext fun x => (param_d df cp μ x).fderiv
    rw [e]
    exact ih (smooth_firstD df)


def measureSeg (a b : ℝ) : Measure (Icc a b) := (volume : Measure ℝ).comap Subtype.val

variable {a b : ℝ}

local instance segFinite : IsFiniteMeasure (measureSeg a b) := by
  constructor
  unfold measureSeg
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  apply lt_of_le_of_lt _ ((isCompact_Icc (a:=a) (b:=b)).measure_lt_top (μ:=volume))
  apply measure_mono
  rintro _ ⟨v,_,rfl⟩
  exact v.property

omit [CompleteSpace F] in
lemma int_as (le : a ≤ b) (g : ℝ → F) :
    (∫ t in a..b, g t) = ∫ t : Icc a b, g t.val ∂measureSeg a b := by
  rw [intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc]
  exact (integral_subtype_comap measurableSet_Icc g).symm

lemma smooth_int {g : E → ℝ → F} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, g x t) := by
  simp_rw [int_as le]
  exact param_smooth sm (continuous_subtype_val (p:=fun x => x ∈ Icc a b)) (measureSeg a b)

lemma int_deriv {g : E → ℝ → F} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b)
    (x v : E) :
    fderiv ℝ (fun y => ∫ t in a..b, g y t) x v =
      ∫ t in a..b, fderiv ℝ (fun y => g y t) x v := by
  simp_rw [int_as le]
  let r := Function.uncurry g
  have h := (param_d sm (continuous_subtype_val (p:=fun z => z ∈ Icc a b)) (measureSeg a b) x).fderiv
  have ev := congrArg (fun D : E →L[ℝ] F => D v) h
  let L := ContinuousLinearMap.apply ℝ F v
  have hi : Integrable (fun t : Icc a b => firstD r (x,t.val)) (measureSeg a b) :=
    integrable_compact ((smooth_firstD sm).continuous.comp
      (continuous_const.prodMk continuous_subtype_val))
  exact ev.trans (L.integral_comp_comm hi).symm

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [FiniteDimensional ℂ A]

/-- Twice the antiholomorphic derivative in the indicated direction. -/
def anti (f : A → ℂ) (x v : A) : ℂ :=
  fderiv ℝ f x v + Complex.I * fderiv ℝ f x (Complex.I • v)

omit [FiniteDimensional ℂ A] in
lemma anti_smooth {f : A → ℂ} (s : ContDiff ℝ ∞ f) (v : A) :
    ContDiff ℝ ∞ (fun x => anti f x v) :=
  ((s.fderiv_right (by simp)).clm_apply contDiff_const).add
    (contDiff_const.mul ((s.fderiv_right (by simp)).clm_apply contDiff_const))

lemma anti_int {g : A → ℝ → ℂ} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b)
    (x v : A) :
    anti (fun y => ∫ t in a..b, g y t) x v =
      ∫ t in a..b, anti (fun y => g y t) x v := by
  have cont (w : A) : Continuous (fun t => fderiv ℝ (fun y => g y t) x w) :=
    ((smooth_firstD sm).continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  unfold anti
  rw [int_deriv sm le,int_deriv sm le,← intervalIntegral.integral_const_mul]
  symm
  apply intervalIntegral.integral_add
  · exact (cont _).intervalIntegrable ..
  · exact (continuous_const.mul (cont _)).intervalIntegrable ..

end
end ScalarDisk

end

section

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {g : A → ℂ}

def turn (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma halfturn : turn (2 * Real.pi) = turn 0 := by
  simp [turn,Complex.exp_two_pi_mul_I]

lemma norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma smooth_turn : ContDiff ℝ ∞ turn := by
  unfold turn
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma deriv_turn (t : ℝ) : HasDerivAt turn (Complex.I * turn t) t := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt
  rw [mul_comm Complex.I (turn t)]
  unfold turn
  simpa only [one_mul] using! (h.mul_const Complex.I).cexp

lemma antic (D : A →L[ℝ] ℂ) (w : ℂ) (v : A) :
    star w * (D v + Complex.I * D (Complex.I • v)) =
      D (w • v) + Complex.I * D (Complex.I • (w • v)) := by
  have e (z : ℂ) : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  rw [← mul_smul,e w,e (Complex.I*w)]
  simp only [map_add,D.map_smul,Complex.I_mul_re,Complex.I_mul_im,Complex.real_smul,Complex.ofReal_neg,
    Complex.star_def]
  have z : starRingEnd ℂ w = (w.re:ℂ) - w.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [z]
  linear_combination -((w.im:ℂ) * D (Complex.I • v)) * Complex.I_sq

def radial (x v : A) (r t : ℝ) := x + r • (turn t • v)

lemma smooth_radial (x v : A) : ContDiff ℝ ∞ (uncurry (radial x v)) :=
  contDiff_const.add (contDiff_fst.smul ((smooth_turn.comp contDiff_snd).smul contDiff_const))

lemma ray_d (x v : A) (r t : ℝ) :
    HasDerivAt (fun a => radial x v a t) (turn t • v) r := by
  simpa [radial] using (((hasDerivAt_id' r).smul_const (turn t • v)).const_add x)

lemma circle_d (x v : A) (r t : ℝ) :
    HasDerivAt (radial x v r) (r • (Complex.I • (turn t • v))) t := by
  unfold radial
  simpa only [mul_smul] using! (((deriv_turn t).smul_const v).const_smul r).const_add x

abbrev tau : ℝ := 2 * Real.pi

lemma tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

lemma circle_cont (x v : A) (r : ℝ) : Continuous (radial x v r) :=
  continuous_const.add (continuous_const.smul (smooth_turn.continuous.smul continuous_const))

lemma circle_zero (s : ContDiff ℝ ∞ g) (x v : A) (r : ℝ) (p : r ≠ 0) :
    (∫ t in 0..tau, fderiv ℝ g (radial x v r t) (Complex.I • (turn t • v))) = 0 := by
  let h t := fderiv ℝ g (radial x v r t) (Complex.I • (turn t • v))
  have hc : Continuous h :=
    ((s.continuous_fderiv (by simp)).comp (circle_cont x v r)).clm_apply
      (continuous_const.smul (smooth_turn.continuous.smul continuous_const))
  have d (t : ℝ) : HasDerivAt (g ∘ radial x v r) (r • h t) t := by
    have d := (s.differentiable (by simp) (radial x v r t)).hasFDerivAt.comp_hasDerivAt t
      (circle_d x v r t)
    rw [map_smul] at d
    exact d
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=tau)
    (f':=fun t => r • h t) (fun t _ => d t)
    ((show Continuous (fun t => r • h t) from (continuous_const (y:=r)).smul hc).intervalIntegrable ..)
  rw [intervalIntegral.integral_smul] at z
  have e : radial x v r tau = radial x v r 0 := by
    unfold radial tau
    rw [halfturn]
  rw [comp_apply,comp_apply,e,sub_self] at z
  exact (smul_eq_zero.mp z).resolve_left p

lemma circle_anti (s : ContDiff ℝ ∞ g) (x v : A) (r : ℝ) (p : r ≠ 0) :
    (∫ t in 0..tau, star (turn t) * anti g (radial x v r t) v) =
    ∫ t in 0..tau, fderiv ℝ g (radial x v r t) (turn t • v) := by
  have h := (s.continuous_fderiv (by simp)).comp (circle_cont x v r)
  have k : Continuous (fun t => turn t • v) :=
    smooth_turn.continuous.smul continuous_const
  simp_rw [anti,antic]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,circle_zero s x v r p,
    mul_zero,add_zero]
  · exact (h.clm_apply k).intervalIntegrable ..
  · exact (continuous_const.mul (h.clm_apply (continuous_const.smul k))).intervalIntegrable ..

lemma mean_d (s : ContDiff ℝ ∞ g) (x v : A) (r : ℝ) (p : r ≠ 0) :
    HasDerivAt (fun a => ∫ t in 0..tau, g (radial x v a t))
      (∫ t in 0..tau, star (turn t) * anti g (radial x v r t) v) r := by
  let k := fun (a t : ℝ) => g (radial x v a t)
  have sk : ContDiff ℝ ∞ (uncurry k) := s.comp (smooth_radial x v)
  have h := (((smooth_int sk tau_pos.le).differentiable (by simp) r).hasFDerivAt).hasDerivAt
  rw [circle_anti s x v r p]
  convert! h using 1
  rw [int_deriv sk tau_pos.le]
  apply intervalIntegral.integral_congr
  intro t _
  have z : HasDerivAt (fun a => k a t) (fderiv ℝ g (radial x v r t) (turn t • v)) r :=
    (s.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (ray_d x v r t)
  exact z.unique z.differentiableAt.hasFDerivAt.hasDerivAt

lemma anti_formula (s : ContDiff ℝ ∞ g) (x v : A) {R : ℝ} (p : 0 ≤ R)
    (zero : ∀ t, g (radial x v R t) = 0) :
    (∫ r in 0..R, ∫ t in 0..tau, star (turn t) * anti g (radial x v r t) v) =
      -(tau:ℂ) * g x := by
  let k (a t : ℝ) := g (radial x v a t)
  have sk : ContDiff ℝ ∞ (uncurry k) := s.comp (smooth_radial x v)
  let d (r t : ℝ) := star (turn t) * anti g (radial x v r t) v
  have sd : ContDiff ℝ ∞ (uncurry d) := (Complex.conjCLE.contDiff.comp
    (smooth_turn.comp contDiff_snd)).mul ((anti_smooth s v).comp (smooth_radial x v))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p
    (smooth_int sk tau_pos.le).continuous.continuousOn (fun r hr => mean_d s x v r hr.1.ne')
    ((smooth_int sd tau_pos.le).continuous.intervalIntegrable ..)
  rw [e]
  simp only [k,zero,intervalIntegral.integral_zero]
  simp only [radial,zero_smul,add_zero,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul,neg_mul,zero_sub]

end
end ScalarDisk

end

section

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {g : A → ℂ} {R : ℝ}

lemma dconst (c : ℂ) {x} (d : DifferentiableAt ℝ g x) (v : A) :
    anti (fun y => c * g y) x v = c * anti g x v := by
  have dt : HasFDerivAt (fun y => c * g y) (c • fderiv ℝ g x) x :=
    d.hasFDerivAt.const_smul c
  rw [anti,dt.fderiv,anti]
  simp only [smul_apply,smul_eq_mul]
  ring

lemma dshift (a x : A) (d : DifferentiableAt ℝ g (x+a)) (v : A) :
    anti (fun y => g (y+a)) x v = anti g (x+a) v := by
  have dt : HasFDerivAt (fun y => g (y+a)) (fderiv ℝ g (x+a)) x :=
    d.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  rw [anti,dt.fderiv,anti]

def kernel (g : A → ℂ) (v x : A) (r t : ℝ) : ℂ :=
  star (turn t) * g (radial x v r t)

def shell (g : A → ℂ) (v x : A) (r : ℝ) :=
  ∫ t in 0..tau, kernel g v x r t

def transform (R : ℝ) (g : A → ℂ) (v x : A) :=
  (-(tau:ℂ))⁻¹ * ∫ r in 0..R, shell g v x r

lemma kernel_smooth (s : ContDiff ℝ ∞ g) (v : A) :
    ContDiff ℝ ∞ (uncurry (fun p : A × ℝ => kernel g v p.1 p.2)) := by
  exact (Complex.conjCLE.contDiff.comp (smooth_turn.comp contDiff_snd)).mul
    (s.comp (contDiff_fst.fst.add
      (contDiff_fst.snd.smul ((smooth_turn.comp contDiff_snd).smul contDiff_const))))

variable [FiniteDimensional ℂ A]

lemma shell_smooth (s : ContDiff ℝ ∞ g) (v : A) :
    ContDiff ℝ ∞ (uncurry (shell g v)) :=
  smooth_int (kernel_smooth s v) tau_pos.le

lemma transform_smooth (s : ContDiff ℝ ∞ g) (v : A) (le : 0 ≤ R) :
    ContDiff ℝ ∞ (transform R g v) :=
  contDiff_const.mul (smooth_int (shell_smooth s v) le)

lemma shell_d (s : ContDiff ℝ ∞ g) (v x u : A) (r : ℝ) :
    anti (fun a => shell g v a r) x u =
    ∫ t in 0..tau, star (turn t) * anti g (radial x v r t) u := by
  have sm : ContDiff ℝ ∞ (uncurry (fun a : A => kernel g v a r)) :=
    (kernel_smooth s v).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  unfold shell
  rw [anti_int sm tau_pos.le]
  apply intervalIntegral.integral_congr
  intro t _
  let w := r • (turn t • v)
  have d := s.differentiable (by simp)
  change anti (fun a => star (turn t) * g (a+w)) x u = _
  have ds : DifferentiableAt ℝ (fun a => g (a + w)) x := (d _).comp x (differentiableAt_id.add_const w)
  rw [dconst _ ds,dshift w x (d _) u]
  rfl

lemma transform_d (s : ContDiff ℝ ∞ g) (v x u : A) (le : 0 ≤ R) :
    anti (transform R g v) x u =
    (-(tau:ℂ))⁻¹ * ∫ r in 0..R, ∫ t in 0..tau, star (turn t) * anti g (radial x v r t) u := by
  unfold transform
  rw [dconst _ ((smooth_int (shell_smooth s v) le).differentiable (by simp) x),
    anti_int (shell_smooth s v) le]
  simp_rw [shell_d s]

theorem transform_self (s : ContDiff ℝ ∞ g) (v x : A) (le : 0 ≤ R)
    (zero : ∀ t, g (radial x v R t) = 0) :
    anti (transform R g v) x v = g x := by
  have nz : -(tau:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr tau_pos.ne')
  rw [transform_d s v x v le,anti_formula s x v le zero,inv_mul_cancel_left₀ nz]

theorem transform_preserves (s : ContDiff ℝ ∞ g) (v x u : A) (le : 0 ≤ R)
    (vanish : ∀ r t, anti g (radial x v r t) u = 0) :
    anti (transform R g v) x u = 0 := by
  rw [transform_d s v x u le]
  simp only [vanish,mul_zero,intervalIntegral.integral_zero]

end
end ScalarDisk

end

section

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {f g : A → ℂ}

lemma anti_add (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (x v : A) :
    anti (fun y => f y + g y) x v = anti f x v + anti g x v := by
  have h := ((sf.differentiable (by simp) x).hasFDerivAt.add
    (sg.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold anti
  change fderiv ℝ (fun y => f y + g y) x = _ at h
  rw [h]
  simp only [add_apply]
  ring

lemma anti_sub (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (x v : A) :
    anti (fun y => f y - g y) x v = anti f x v - anti g x v := by
  have h := ((sf.differentiable (by simp) x).hasFDerivAt.sub
    (sg.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold anti
  change fderiv ℝ (fun y => f y - g y) x = _ at h
  rw [h]
  simp only [sub_apply]
  ring

end
end ScalarDisk

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q : ℕ}
variable {E D B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

-- Evaluation induction reused from the earlier simplex Stokes verification.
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

def back (f : E → D) (a : AmbientForm D q) : AmbientForm E q :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma back_apply (f : E → D) (a : AmbientForm D q) (x : E) (v : Fin q → E) :
    back f a x v = a (f x) (fun i => fderiv ℝ f x (v i)) := rfl

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (back f a) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)

theorem back_comp {f : E → D} {g : D → B} (a : AmbientForm B q) {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    back (g ∘ f) a x = back f (back g a) x := by
  unfold back
  rw [fderiv_comp x dg df]
  rfl

theorem back_eq {f g : E → D} (a : AmbientForm D q) {x : E} (h : f =ᶠ[𝓝 x] g) :
    back f a x = back g a x := by
  simp only [back,h.self_of_nhds,h.fderiv_eq]


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GraphTransfer
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : AmbientForm E 1} {A : AmbientForm E 2} {x : E}

def one (P : AmbientForm E 1) (x : E) : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (P x)

theorem one_apply (P : AmbientForm E 1) (x : E) (v : Fin 1 → E) :
    P x v = one P x (v 0) := by
  have e := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).apply_symm_apply (P x)
  exact (congrArg (fun L : (E [⋀^Fin 1]→L[ℝ] ℂ) => L v) e).symm

theorem one_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (one P) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.contDiff.comp s

def D (P : AmbientForm E 1) (x u v : E) :=
  fderiv ℝ (fun y => one P y v) x u

lemma curl (s : ContDiff ℝ ∞ P) (x u v : E) :
    extDeriv P x ![u,v] = D P x u v - D P x v u := by
  rw [extDeriv_apply (s.differentiable (by simp) x),Fin.sum_univ_two]
  have e (i : Fin 2) (y : E) : P y (i.removeNth ![u,v]) = one P y (i.removeNth ![u,v] 0) :=
    one_apply P _ _
  simp only [e]
  have h0 : (0 : Fin 2).removeNth ![u,v] 0 = v := by simp
  have h1 : (1 : Fin 2).removeNth ![u,v] 0 = u := by rfl
  simp [h0,h1,D,sub_eq_add_neg]

/-- Twice the antiholomorphic part of the one-form. -/
def apart (P : AmbientForm E 1) (v : E) (x : E) :=
  one P x v + Complex.I * one P x (Complex.I • v)

theorem apart_sm (s : ContDiff ℝ ∞ P) (v : E) : ContDiff ℝ ∞ (apart P v) :=
  ((one_sm s).clm_apply contDiff_const).add
    (contDiff_const.mul ((one_sm s).clm_apply contDiff_const))

lemma apart_anti (s : ContDiff ℝ ∞ P) (x v u : E) :
    anti (apart P v) x u =
      D P x u v + Complex.I * D P x (Complex.I • u) v +
      Complex.I * (D P x u (Complex.I • v) + Complex.I * D P x (Complex.I • u) (Complex.I • v)) := by
  have e (w : E) : ContDiff ℝ ∞ (fun y => one P y w) := (one_sm s).clm_apply contDiff_const
  unfold apart
  rw [anti_add (e _) (contDiff_const.mul (e _)),
    dconst _ ((e _).differentiable (by simp) x)]
  rfl

def invariant (A : AmbientForm E 2) (x : E) :=
  ∀ v : Fin 2 → E, A x (fun i => Complex.I • v i) = A x v

lemma invariant_eval (inv : invariant A x) (u v : E) :
    A x ![Complex.I • u,Complex.I • v] = A x ![u,v] := by
  have e : ![Complex.I • u,Complex.I • v] =
      (fun i => Complex.I • (![u,v] : Fin 2 → E) i) := by
    funext i
    fin_cases i <;> rfl
  rw [e,inv]

lemma invariant_cross (inv : invariant A x) (u v : E) :
    A x ![Complex.I • u,v] = - A x ![u,Complex.I • v] := by
  have h := invariant_eval inv u (Complex.I • v)
  rw [← mul_smul,← pow_two,Complex.I_sq,neg_one_smul] at h
  have m : A x ![Complex.I • u,-v] = - A x ![Complex.I • u,v] := by
    let L := (A x).curryLeft (Complex.I • u)
    let M := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm L
    have m (w : E) : A x ![Complex.I • u,w] = M w := by
      have e : ![Complex.I • u,w] = Fin.cons (Complex.I • u) ![w] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact one_apply (fun _ : E => L) x ![w]
    rw [m,m,map_neg]
  rw [m] at h
  rw [← h,neg_neg]

lemma apart_comm (s : ContDiff ℝ ∞ P) (inv : invariant (extDeriv P) x) (u v : E) :
    anti (apart P v) x u = anti (apart P u) x v := by
  have hi := invariant_eval inv u v
  have hc := invariant_cross inv u v
  rw [curl s,curl s] at hi hc
  rw [apart_anti s,apart_anti s]
  linear_combination -hi + Complex.I * hc +
    (D P x (Complex.I • u) (Complex.I • v) - D P x (Complex.I • v) (Complex.I • u)) * Complex.I_sq

end ScalarDisk
end

end

section

open OMA.S_wp_hodge_conjecture GraphTransfer MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℕ} {P Q : AmbientForm E q} {f : E → ℂ} {x : E}

/-- Scalar functions regarded as degree-zero forms. -/
def asZero (f : E → ℂ) : AmbientForm E 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)

lemma asZero_sm (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (asZero f) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp s

lemma asZero_d (f : E → ℂ) (x v : E) :
    extDeriv (asZero f) x ![v] = fderiv ℝ f x v := by
  unfold asZero
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma ext_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (extDeriv P) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ E ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma ext_sub (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) (x : E) :
    extDeriv (P-Q) x = extDeriv P x - extDeriv Q x := by
  rw [sub_eq_add_neg,extDeriv_add (sp.differentiable (by simp) x)
    ((sq.differentiable (by simp) x).neg),← neg_one_smul ℝ Q,extDeriv_smul,neg_one_smul,sub_eq_add_neg]

end ScalarDisk
end

end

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
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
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

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace ComplexDirection

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1

variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

def normalized (i : Fin (n+1)) (v : Fin (n+1) → ℂ) := (v i)⁻¹ • v

lemma normalize_nonzero (hi : z i ≠ 0) : normalized i z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt (normalized i z) = projPt z :=
  projPt_smul z (inv_ne_zero hi)

lemma diagonal_ne (hi : z i ≠ 0) : projPt z (i,i) ≠ 0 :=
  div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi))
    (normSum_ne_zero' (fun e => hi (congrFun e i)))

lemma same_coord (hi : z i ≠ 0) (e : projPt z = projPt w) : w i ≠ 0 := by
  intro h
  have u := diagonal_ne hi
  rw [e] at u
  exact u (by simp [projPt,h])

lemma normalized_val (hi : z i ≠ 0) (j : Fin (n+1)) :
    normalized i z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [normalized,Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    normalized i z = normalized i w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  have coord (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => y i) z :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => star (y i)) z :=
    Complex.conjCLE.differentiableAt.comp z (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum (𝕜:=ℝ)
    (u:=Finset.univ) (A:=fun i (y : Fin (n+1) → ℂ) => y i * star (y i))
    (fun i _ => (coord i).mul (bar i))).inv (normSum_ne_zero' nz))

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ (normalized i ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ (normalized i ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ (normalized i ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt (normalized i (g p))) h)

lemma diff_lift {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {A : HChartSpace d → Fin (n+1) → ℂ} {B : D → Fin (n+1) → ℂ}
    {f : D → HChartSpace d} {x : D} (cf : ContinuousAt f x)
    (da : DifferentiableAt ℂ A (f x)) (db : DifferentiableAt ℂ B x)
    (inj : Function.Injective (fderiv ℂ A (f x))) (eq : A ∘ f =ᶠ[𝓝 x] B) :
    DifferentiableAt ℂ f x := by
  let L := fderiv ℂ A (f x)
  obtain ⟨s,e⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have l : Function.LeftInverse s.toContinuousLinearMap L := fun u =>
    congrArg (fun T : HChartSpace d →ₗ[ℂ] HChartSpace d => T u) e
  exact (HasFDerivAt.of_comp_of_leftInverse cf da.hasFDerivAt db.hasFDerivAt eq l).differentiableAt

end ComplexDirection
end

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace ComplexDirection
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

/-- The coordinate change from any holomorphic plot to a chart has
complex-linear differential, even when the plot has deficient rank. -/
theorem transition (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) : DifferentiableAt ℂ (C.Q ∘ plot g) x := by
  have cp := (plot_smooth h _ hx).continuousAt
  have ct := C.sq.continuous.continuousAt.comp (x:=x) cp
  have ev : ∀ᶠ u in 𝓝 x, u ∈ V ∧ plot g u ∈ X ∩ C.V := by
    filter_upwards [h.1.mem_nhds hx,cp.preimage_mem_nhds (C.op.mem_nhds hit)] with u hu hv
    exact ⟨hu,(h.2.2 _ hu).2,hv⟩
  have eq : ∀ᶠ u in 𝓝 x, projPt (g u) = projPt (C.g ((C.Q ∘ plot g) u)) := by
    filter_upwards [ev] with u hu
    obtain ⟨m,k⟩ := C.right _ hu.2
    change plot g u = plot C.g (C.Q (plot g u))
    rw [← C.rep _ m,k]
  have m := (C.right _ ev.self_of_nhds.2).1
  have dg := (h.2.1 x hx).differentiableAt (h.1.mem_nhds hx)
  have dh := (C.hol.2.1 _ m).differentiableAt (C.hol.1.mem_nhds m)
  obtain ⟨i,hi⟩ : ∃ i, g x i ≠ 0 := by
    by_contra! z
    exact (h.2.2 _ hx).1 (funext z)
  have hj := same_coord hi eq.self_of_nhds
  refine diff_lift ct (norm_diff dh hj) (norm_diff dg hi) (norm_immersion dh hj (C.reg _ m)) ?_
  filter_upwards [eq,(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with u e a
  exact (normalized_eq a e).symm

def rotation (C : Chart X d) (y : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (fderiv ℝ C.P (C.Q y)).comp (Complex.I • fderiv ℝ C.Q y)

theorem rotation_sm (C : Chart X d) : ContDiff ℝ ∞ (rotation C) :=
  by
    have dq : ContDiff ℝ ∞ (fderiv ℝ C.Q) := C.sq.fderiv_right (by simp)
    have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
    exact (dp.comp C.sq).clm_comp ((contDiff_const (c:=Complex.I)).smul dq)

theorem rotates (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (u : HChartSpace d) :
    rotation C (plot g x) (fderiv ℝ (plot g) x u) =
      fderiv ℝ (plot g) x (Complex.I • u) := by
  let f := C.Q ∘ plot g
  have df : DifferentiableAt ℂ f x := transition C h hx hit
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have germ : C.P ∘ f =ᶠ[𝓝 x] plot g := by
    filter_upwards [h.1.mem_nhds hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy a
    exact (C.right _ ⟨(h.2.2 _ hy).2,a⟩).2
  have ch := (df.hasFDerivAt.restrictScalars ℝ).fderiv
  have p : fderiv ℝ (plot g) x =
      (fderiv ℝ C.P (f x)).comp ((fderiv ℂ f x).restrictScalars ℝ) :=
    ((C.sm.differentiable (by simp) (f x)).hasFDerivAt.comp x
      (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq germ.symm |>.fderiv
  have q : fderiv ℝ C.Q (plot g x) (fderiv ℝ (plot g) x u) = fderiv ℂ f x u := by
    have q0 := fderiv_comp x (C.sq.differentiable (by simp) (plot g x)) dp
    exact DFunLike.congr_fun (q0.symm.trans ch) u
  unfold rotation
  rw [ContinuousLinearMap.comp_apply,smul_apply,q]
  conv_rhs => rw [p,ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ C.P (f x) (fderiv ℂ f x (Complex.I • u))
  rw [(fderiv ℂ f x).map_smul]
  rfl

end ComplexDirection
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace ComplexDirection
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

/-- A smooth ambient operator inducing complex multiplication by i on all plots. -/
def acts (X : Set (HSpace n)) (d : ℕ) (J : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop :=
  ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
    J (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x (Complex.I • v)

theorem direction (hx : SmoothProj n d X) :
    ∃ J : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ J ∧ acts X d J := by
  let A := HSpace n
  let F := A →L[ℝ] A
  let t := fun y : A => {L : F |
    ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, plot g x = y →
      ∀ v, L (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x (Complex.I • v)}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y
    intro L a M b r s _ _ e V g h x m q v
    simp only [add_apply,smul_apply,a V g h x m q v,b V g h x m q v,← add_smul,e,one_smul]
  have loc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ J : A → F,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ J U ∧ ∀ y ∈ U, J y ∈ t y := by
    intro x
    by_cases mem : x ∈ X
    · obtain ⟨C,a⟩ := charts hx _ mem
      refine ⟨C.V,C.op.mem_nhds a,rotation C,(rotation_sm C).contDiffOn.contMDiffOn,?_⟩
      rintro _ y V g h p m rfl v
      exact rotates C h m y v
    · exact ⟨Xᶜ,(projective_compact hx.1).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0,contMDiffOn_const,fun y hy V g h x m e _ => (hy (e ▸ (h.2.2 x m).2)).elim⟩
  obtain ⟨J,dJ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) cv loc
  exact ⟨J,J.contMDiff.contDiff,fun V g h x m v => dJ _ V g h x m rfl v⟩
end ComplexDirection
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 2]→L[ℝ] ℂ

def pull (U : E →L[ℝ] E) : Two E →L[ℂ] Two E where
  toFun b := b.compContinuousLinearMap U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin 2) (F:=ℂ) U).continuous

def extreme (c : ℂ) (U : E →L[ℝ] E) : Two E →L[ℂ] Two E :=
  (4:ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (Two E) +
    c • (pull (ContinuousLinearMap.id ℝ E + U) - ContinuousLinearMap.id ℂ (Two E) - pull U)
    + (c * c) • pull U)

lemma add_pair (b : Two E) (a₁ a₂ b₁ b₂ : E) :
    b ![a₁+a₂,b₁+b₂] =
      b ![a₁,b₁] + b ![a₁,b₂] + b ![a₂,b₁] + b ![a₂,b₂] := by
  let m := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := m.comp b.curryLeft
  have e (u v : E) : b ![u,v] = f u v := by
    change b ![u,v] = b (Fin.cons u (fun _ => v))
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [e,map_add,add_apply]
  abel

lemma eval_extreme (c : ℂ) (U : E →L[ℝ] E) (b : Two E) (v w : E) :
    extreme c U b ![v,w] = (4:ℂ)⁻¹ *
      (b ![v,w] + c * b ![U v,w] + c * (b ![v,U w] + c * b ![U v,U w])) := by
  have e (L : E →L[ℝ] E) : pull L b ![v,w] = b ![L v,L w] := by
    change b (L ∘ ![v,w]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [extreme,add_apply,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply,smul_eq_mul,e,add_pair]
  ring

lemma finite_two [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Two E) := by
  let N := Fin (Module.finrank ℝ E)
  let b : Module.Basis N ℝ E := Module.finBasis ℝ E
  let L : Two E →ₗ[ℝ] ((Fin 2 → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  exact FiniteDimensional.of_injective L inj

lemma from_columns {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] {g : A → F →L[ℂ] F}
    (h : ∀ w, ContDiff ℝ ∞ (fun y => g y w)) : ContDiff ℝ ∞ g := by
  let N := Fin (Module.finrank ℝ F)
  let b : Module.Basis N ℝ F := Module.finBasis ℝ F
  let L : (F →L[ℂ] F) →ₗ[ℝ] (N → F) :=
    LinearMap.pi fun i => ((ContinuousLinearMap.apply ℂ F (b i)).restrictScalars ℝ).toLinearMap
  have inj : Injective L := by
    intro f r e
    have m : (f.restrictScalars ℝ).toLinearMap = (r.restrictScalars ℝ).toLinearMap :=
      b.ext (fun i => congrFun e i)
    exact ContinuousLinearMap.ext (fun w => DFunLike.congr_fun m w)
  obtain ⟨M,m⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have d : ContDiff ℝ ∞ (fun y => L (g y)) := contDiff_pi.mpr fun i => h (b i)
  have e : g = M.toContinuousLinearMap ∘ (fun y => L (g y)) := by
    funext x
    exact (DFunLike.congr_fun m (g x)).symm
  rw [e]
  exact M.toContinuousLinearMap.contDiff.comp d

lemma pull_sm [FiniteDimensional ℝ E] {U : A → E →L[ℝ] E} (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun y => pull (U y)) := by
  letI : FiniteDimensional ℝ (Two E) := finite_two
  apply from_columns
  intro b
  apply from_evaluations
  intro v
  exact eval_smooth (η:=fun _ : A => b) (v:=fun x => U x ∘ v)
    contDiff_const (fun i => h.clm_apply contDiff_const)

lemma extreme_sm [FiniteDimensional ℝ E] {U : A → E →L[ℝ] E}
    (h : ContDiff ℝ ∞ U) (c : ℂ) : ContDiff ℝ ∞ (fun y => extreme c (U y)) := by
  letI : FiniteDimensional ℝ (Two E) := finite_two
  apply from_columns
  intro b
  apply from_evaluations
  intro v
  have eq : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [eq]
  simp only [eval_extreme]
  have ev (f g : A → E) (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun y => b ![f y,g y]) := by
    apply eval_smooth (η:=fun _ => b) (v:=fun y => ![f y,g y]) contDiff_const
    intro i
    fin_cases i
    · exact a
    · exact d
  have u (w : E) : ContDiff ℝ ∞ (fun y => U y w) := h.clm_apply contDiff_const
  exact contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
    (ev _ _ (u _) contDiff_const))).add (contDiff_const.mul
    ((ev _ _ contDiff_const (u _)).add (contDiff_const.mul (ev _ _ (u _) (u _))))))
end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def bil (b : Two E) : E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E)
    (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.curryLeft

lemma bil_eq (b : Two E) (v w : E) : bil b v w = b ![v,w] := by
  change b (Fin.cons v (fun _ => w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pair_eq (b : Two E) (D : A →L[ℝ] E) (v w : A) :
    b.compContinuousLinearMap D ![v,w] = b ![D v,D w] := by
  change b (D ∘ ![v,w]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

def fixed (b : Two A) : Prop :=
  ∀ v w : A, b ![Complex.I • v,Complex.I • w] = b ![v,w]

lemma neg_i (v : A) : Complex.I • Complex.I • v = -v := by
  rw [← mul_smul,← pow_two,Complex.I_sq,neg_one_smul]

lemma cross {b : Two A} (h : fixed b) (v w : A) :
    b ![Complex.I • v,w] = - b ![v,Complex.I • w] := by
  have a := h v (Complex.I • w)
  rw [neg_i,← bil_eq,map_neg,bil_eq] at a
  rw [← a,neg_neg]

theorem test_iff (b : Two E) (D : A →L[ℝ] E) :
    (∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → A,
      b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) ↔
      fixed (b.compContinuousLinearMap D) := by
  let T := b.compContinuousLinearMap D
  have e (z : ℂ) (v : A) : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  constructor
  · intro h u w
    have a := h Complex.I Complex.norm_I ![u,w]
    rw [Complex.star_def,Complex.conj_I,mul_neg,← pow_two,Complex.I_sq,neg_neg,one_mul] at a
    have q : ![Complex.I • u,Complex.I • w] =
        fun j => Complex.I • (![u,w] : Fin 2 → A) j := by
      funext j
      fin_cases j <;> rfl
    rw [q]
    exact a
  intro h a _ v
  change T (fun i => a • v i) = (a * star a) * T v
  have r (v : Fin 2 → A) : T v = bil T (v 0) (v 1) := by
    rw [bil_eq]
    congr 1
    funext i
    fin_cases i <;> rfl
  have m := h (v 0) (v 1)
  have n := cross h (v 0) (v 1)
  rw [← bil_eq,← bil_eq] at m n
  change bil T (Complex.I • v 0) (Complex.I • v 1) = bil T (v 0) (v 1) at m
  change bil T (Complex.I • v 0) (v 1) = - bil T (v 0) (Complex.I • v 1) at n
  rw [r,r,e a (v 0),e a (v 1)]
  simp only [map_add,map_smul,add_apply,smul_apply,m,n,Complex.real_smul]
  have z : a * star a = (a.re:ℂ)^2 + (a.im:ℂ)^2 := by
    apply Complex.ext <;> simp [Complex.star_def,pow_two] <;> ring
  rw [z]
  ring

def component (c : ℂ) (b : Two A) (v w : A) :=
  b ![v,w] + c * b ![Complex.I • v,w] +
    c * (b ![v,Complex.I • w] + c * b ![Complex.I • v,Complex.I • w])

lemma pull_formula (U : E →L[ℝ] E) (D : A →L[ℝ] E)
    (a : ∀ v, U (D v) = D (Complex.I • v))
    (c : ℂ) (b : Two E) (u v : A) :
    (extreme c U b).compContinuousLinearMap D ![u,v] =
      (4:ℂ)⁻¹ * component c (b.compContinuousLinearMap D) u v := by
  simp only [pair_eq,component,eval_extreme,a]

lemma component_same (c : ℂ) (q : c^2 = -1) (b f : Two A) (h : fixed (b-f)) (v w : A) :
    component c b v w = component c f v w := by
  have a := h v w
  have d := cross h v w
  simp only [ContinuousAlternatingMap.sub_apply] at a d
  unfold component
  linear_combination c*d - a + (b ![Complex.I • v,Complex.I • w] - f ![Complex.I • v,Complex.I • w])*q

lemma component_ii (c : ℂ) (q : c^2 = -1) (b : Two A) (v w : A) :
    component c b (Complex.I • v) (Complex.I • w) = - component c b v w := by
  simp only [component,neg_i,← bil_eq,map_neg,neg_apply]
  linear_combination (bil b v w + bil b (Complex.I • v) (Complex.I • w)) * q

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
namespace ComplexDirection
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

def direct (C : Chart X d) (y : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (fderiv ℝ C.P (C.Q y)).comp (fderiv ℝ C.Q y)

lemma direct_sm (C : Chart X d) : ContDiff ℝ ∞ (direct C) := by
  have dq : ContDiff ℝ ∞ (fderiv ℝ C.Q) := C.sq.fderiv_right (by simp)
  have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
  exact (dp.comp C.sq).clm_comp dq

theorem direct_id (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (u : HChartSpace d) :
    direct C (plot g x) (fderiv ℝ (plot g) x u) = fderiv ℝ (plot g) x u := by
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have germ : C.P ∘ (C.Q ∘ plot g) =ᶠ[𝓝 x] plot g := by
    filter_upwards [h.1.mem_nhds hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy a
    exact (C.right _ ⟨(h.2.2 _ hy).2,a⟩).2
  have dq := C.sq.differentiable (by simp) (plot g x)
  have eq := germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sm.differentiable (by simp) _) (dq.comp x dp),fderiv_comp x dq dp] at eq
  exact DFunLike.congr_fun eq u

theorem express (C : Chart X d) {y : HSpace n} (m : y ∈ X) (hit : y ∈ C.V) (u : HSpace n) :
    ∃ t ∈ C.U, plot C.g t = y ∧ ∃ v : HChartSpace d,
      direct C y u = fderiv ℝ (plot C.g) t v := by
  obtain ⟨h,r⟩ := C.right y ⟨m,hit⟩
  refine ⟨C.Q y,h,(C.rep _ h).symm.trans r,fderiv ℝ C.Q y u,?_⟩
  have germ : C.P =ᶠ[𝓝 (C.Q y)] plot C.g := by
    filter_upwards [C.hol.1.mem_nhds h] with z hz
    exact C.rep _ hz
  unfold direct
  rw [germ.fderiv_eq]
  rfl

def tangent (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop :=
  (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
    P (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x v) ∧
  (∀ y ∈ X, ∀ C : Chart X d, y ∈ C.V → ∀ w, direct C y (P y w) = P y w)

theorem projection (hx : SmoothProj n d X) :
    ∃ P : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ P ∧ tangent X d P := by
  let A := HSpace n
  let F := A →L[ℝ] A
  let t := fun y : A => {L : F |
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, plot g x = y →
      ∀ v, L (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x v) ∧
    (y ∈ X → ∀ C : Chart X d, y ∈ C.V → ∀ w, direct C y (L w) = L w)}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y L a M b r s _ _ e
    constructor
    · intro V g h x m q v
      simp only [add_apply,smul_apply,a.1 V g h x m q v,b.1 V g h x m q v,← add_smul,e,one_smul]
    · intro m C hy w
      simp only [add_apply,smul_apply,map_add,map_smul,a.2 m C hy w,b.2 m C hy w]
  have loc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ J : A → F,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ J U ∧ ∀ y ∈ U, J y ∈ t y := by
    intro x
    by_cases mem : x ∈ X
    · obtain ⟨C,a⟩ := charts hx _ mem
      refine ⟨C.V,C.op.mem_nhds a,direct C,(direct_sm C).contDiffOn.contMDiffOn,?_⟩
      intro y hy
      constructor
      · rintro V g h p m rfl v
        exact direct_id C h m hy v
      · intro m B h w
        obtain ⟨z,hz,e,v,eq⟩ := express C m hy w
        rw [eq,← e]
        exact direct_id B C.hol hz (e.symm ▸ h) v
    · refine ⟨Xᶜ,(projective_compact hx.1).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      refine ⟨?_,fun m => (hy m).elim⟩
      rintro V g h p m rfl _
      exact (hy (h.2.2 p m).2).elim
  obtain ⟨P,e⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) cv loc
  exact ⟨P,P.contMDiff.contDiff,fun V g h x m v => (e _).1 V g h x m rfl v,
    fun y => (e y).2⟩

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ScalarDisk GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : A} {P Q : AmbientForm A 1} {c : ℂ}

lemma linear_d (s : ContDiff ℝ ∞ P)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, one Q y v =
        (2:ℂ)⁻¹ * (one P y v + c * one P y (Complex.I • v))) (u v : A) :
    D Q x u v = (2:ℂ)⁻¹ * (D P x u v + c * D P x u (Complex.I • v)) := by
  have e (w : A) : ContDiff ℝ ∞ (fun y => one P y w) :=
    (one_sm s).clm_apply contDiff_const
  have p (w : A) := ((e w).differentiable (by simp) x).hasFDerivAt
  have q := ((p v).add ((p (Complex.I • v)).const_smul c)).const_smul ((2:ℂ)⁻¹)
  have g := q.congr_of_eventuallyEq (f₁:=fun y => one Q y v) (h.mono fun y hy => hy v)
  unfold D
  rw [g.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]

lemma linear_di (s : ContDiff ℝ ∞ P) (u v : A) : D P x u (-v) = - D P x u v := by
  have a : (fun y => one P y (-v)) = -(fun y => one P y v) := by
    funext y
    exact map_neg _ _
  unfold D
  rw [a,fderiv_neg]
  rfl

theorem projected_curl (s : ContDiff ℝ ∞ P) (t : ContDiff ℝ ∞ Q)
    (q : c^2 = -1)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, one Q y v =
        (2:ℂ)⁻¹ * (one P y v + c * one P y (Complex.I • v))) (u v : A) :
    extDeriv Q x ![u,v] - extDeriv Q x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (extDeriv P x) u v := by
  simp only [component,curl s,curl t,linear_d s h,neg_i,linear_di s]
  linear_combination
    -((2:ℂ)⁻¹ * (D P x (Complex.I • u) (Complex.I • v) -
      D P x (Complex.I • v) (Complex.I • u))) * q

def part (c : ℂ) (J : E → E →L[ℝ] E) (P : AmbientForm E 1) : AmbientForm E 1 :=
  fun y => (2:ℂ)⁻¹ • (P y + c • (P y).compContinuousLinearMap (J y))

lemma part_apply (c : ℂ) (J : E → E →L[ℝ] E) (P : AmbientForm E 1) (y v : E) :
    part c J P y ![v] = (2:ℂ)⁻¹ * (P y ![v] + c * P y ![J y v]) := by
  have e : J y ∘ ![v] = ![J y v] := by funext i; fin_cases i; rfl
  simp only [part,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,smul_eq_mul,e]

lemma part_sm [FiniteDimensional ℝ E] (c : ℂ) {J : E → E →L[ℝ] E}
    (j : ContDiff ℝ ∞ J) {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (part c J P) := by
  apply from_evaluations
  intro v
  have e : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [e]
  simp only [part_apply]
  exact contDiff_const.mul ((eval_smooth (v:=fun _ => ![v 0]) s (fun _ => contDiff_const)).add
    (contDiff_const.mul (eval_smooth (v:=fun y => ![J y (v 0)]) s (by
      intro i
      fin_cases i
      exact j.clm_apply contDiff_const))))

lemma one_back (f : A → E) (P : AmbientForm E 1) (x v : A) :
    one (back f P) x v = P (f x) ![fderiv ℝ f x v] := by
  have e : (fun i => fderiv ℝ f x ((![v] : Fin 1 → A) i)) = ![fderiv ℝ f x v] := by
    funext i
    fin_cases i
    rfl
  have a := one_apply (back f P) x ![v]
  rw [back_apply,e] at a
  exact a.symm

lemma chart_curl [FiniteDimensional ℂ A] [FiniteDimensional ℝ E]
    {J : E → E →L[ℝ] E} (j : ContDiff ℝ ∞ J)
    {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P)
    {f : A → E} (d : ContDiff ℝ ∞ f) (q : c^2 = -1)
    (r : ∀ᶠ y in 𝓝 x, ∀ v, J (f y) (fderiv ℝ f y v) =
         fderiv ℝ f y (Complex.I • v)) (u v : A) :
    back f (extDeriv (part c J P)) x ![u,v] -
    back f (extDeriv (part c J P)) x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (back f (extDeriv P) x) u v := by
  have ext (B : AmbientForm E 1) (sm : ContDiff ℝ ∞ B) :
      extDeriv (back f B) x = back f (extDeriv B) x :=
    extDeriv_pullback (sm.differentiable (by simp) _) (contDiff_infty.mp d 2).contDiffAt (by simp)
  rw [← ext _ (part_sm c j s),← ext _ s]
  refine projected_curl (back_smooth d s) (back_smooth d (part_sm c j s)) q ?_ u v
  filter_upwards [r] with y hy
  intro w
  rw [one_back,one_back,one_back,part_apply,hy]
end
end ComplexDirection

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open GraphTransfer ScalarDisk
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

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T] {m : ℕ}

lemma real_det (t : ℂ) (ht : ‖t‖ = 1) :
    LinearMap.det ((t • (LinearMap.id : T →ₗ[ℂ] T)).restrictScalars ℝ) = 1 := by
  rw [LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id,mul_one,
    map_pow,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,ht,one_pow,one_pow]

end
end DensityPair

end

end

section

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {g : A → ℂ}

/-- Normalized average over all complex rotations of a translation. -/
def rotateMean (g : A → ℂ) (h x : A) : ℂ :=
  (tau:ℂ)⁻¹ * ∫ t in 0..tau, g (radial x h 1 t)

lemma disk_identity (s : ContDiff ℝ ∞ g) (x h : A) :
    anti (transform 1 g h) x h = g x - rotateMean g h x := by
  let k (a t : ℝ) := g (radial x h a t)
  have sk : ContDiff ℝ ∞ (uncurry k) := s.comp (smooth_radial x h)
  let d (r t : ℝ) := star (turn t) * anti g (radial x h r t) h
  have sd : ContDiff ℝ ∞ (uncurry d) := (Complex.conjCLE.contDiff.comp
    (smooth_turn.comp contDiff_snd)).mul ((anti_smooth s h).comp (smooth_radial x h))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (smooth_int sk tau_pos.le).continuous.continuousOn (fun r hr => mean_d s x h r hr.1.ne')
    ((smooth_int sd tau_pos.le).continuous.intervalIntegrable ..)
  have z : (∫ t in (0:ℝ)..tau, g (radial x h 0 t)) = (tau:ℂ) * g x := by
    simp only [radial,zero_smul,add_zero,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  rw [transform_d s h x h zero_le_one,e,z,rotateMean,inv_neg,mul_sub,neg_mul,
      neg_mul,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr tau_pos.ne'),one_mul]
  ring

/-- Closedness of the coefficient family in the purely antiholomorphic directions. -/
def antiClosed (B : A → A → A → ℂ) (x : A) : Prop :=
  ∀ h u v : A, anti (B u v) x h = anti (B h v) x u - anti (B h u) x v

theorem disk_homotopy {B : A → A → A → ℂ} (s : ∀ u v, ContDiff ℝ ∞ (B u v))
    (x h : A) (c : ∀ r ∈ Icc (0:ℝ) 1, ∀ t : ℝ, antiClosed B (radial x h r t)) (u v : A) :
    B u v x - rotateMean (B u v) h x =
      anti (transform 1 (B h v) h) x u - anti (transform 1 (B h u) h) x v := by
  let d (w y : A) (r t : ℝ) := star (turn t) * anti (B h w) (radial x h r t) y
  have sd (w y : A) : ContDiff ℝ ∞ (uncurry (d w y)) :=
    (Complex.conjCLE.contDiff.comp (smooth_turn.comp contDiff_snd)).mul
      ((anti_smooth (s _ _) y).comp (smooth_radial x h))
  have it (w y : A) : IntervalIntegrable (fun r => ∫ t in 0..tau, d w y r t) volume 0 1 :=
    (smooth_int (sd w y) tau_pos.le).continuous.intervalIntegrable ..
  have jt (w y : A) (r : ℝ) : IntervalIntegrable (d w y r) volume 0 tau :=
    ((sd w y).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  rw [← disk_identity (s _ _),transform_d (s _ _) _ _ _ zero_le_one,
      transform_d (s h v) _ _ _ zero_le_one,transform_d (s h u) _ _ _ zero_le_one,
      ← mul_sub,← intervalIntegral.integral_sub (it v u) (it u v)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [← intervalIntegral.integral_sub (jt v u r) (jt u v r)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [c r (by simpa only [uIcc_of_le zero_le_one] using hr) t h u v,mul_sub]
end
end ScalarDisk

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GraphTransfer
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : AmbientForm E 2} {x : E}

def coeff (B : AmbientForm E 2) (u v : E) (x : E) := B x ![u,v]

lemma coeff_sm (s : ContDiff ℝ ∞ B) (u v : E) : ContDiff ℝ ∞ (coeff B u v) :=
  (ContinuousAlternatingMap.apply ℝ E ℂ ![u,v]).contDiff.comp s

/-- Four times the (0,2) coefficient. No division enters the differential. -/
def four (B : AmbientForm E 2) (u v x : E) :=
  coeff B u v x + Complex.I * coeff B (Complex.I • u) v x +
    Complex.I * (coeff B u (Complex.I • v) x + Complex.I * coeff B (Complex.I • u) (Complex.I • v) x)

lemma four_sm (s : ContDiff ℝ ∞ B) (u v : E) : ContDiff ℝ ∞ (four B u v) :=
  ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _))).add
    (contDiff_const.mul ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _))))

lemma da_pair {f g : E → ℂ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (x h : E) :
    anti (fun y => f y + Complex.I * g y) x h =
      anti f x h + Complex.I * anti g x h := by
  rw [anti_add sf (contDiff_const.mul sg),dconst _ (sg.differentiable (by simp) x)]

lemma four_d (s : ContDiff ℝ ∞ B) (u v x h : E) :
    anti (four B u v) x h =
      anti (coeff B u v) x h + Complex.I * anti (coeff B (Complex.I • u) v) x h +
        Complex.I * (anti (coeff B u (Complex.I • v)) x h +
        Complex.I * anti (coeff B (Complex.I • u) (Complex.I • v)) x h) := by
  unfold four
  rw [da_pair ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _)))
              ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _))),
      da_pair (coeff_sm s _ _) (coeff_sm s _ _),da_pair (coeff_sm s _ _) (coeff_sm s _ _)]

theorem three (s : ContDiff ℝ ∞ B) (z : extDeriv B x = 0) (h u v : E) :
    fderiv ℝ (coeff B u v) x h - fderiv ℝ (coeff B h v) x u +
      fderiv ℝ (coeff B h u) x v = 0 := by
  have e : extDeriv B x ![h,u,v] = 0 := by rw [z]; rfl
  have e0 : (0 : Fin 3).removeNth ![h,u,v] = ![u,v] := by funext i; fin_cases i <;> rfl
  have e1 : (1 : Fin 3).removeNth ![h,u,v] = ![h,v] := by funext i; fin_cases i <;> rfl
  have e2 : (2 : Fin 3).removeNth ![h,u,v] = ![h,u] := by funext i; fin_cases i <;> rfl
  rw [extDeriv_apply (s.differentiable (by simp) x),Fin.sum_univ_three] at e
  simpa [e0,e1,e2,coeff,sub_eq_add_neg] using! e

set_option maxHeartbeats 1200000 in
theorem closed_four (s : ContDiff ℝ ∞ B) (z : extDeriv B x = 0) :
    antiClosed (four B) x := by
  intro h u v
  rw [four_d s,four_d s,four_d s]
  simp only [anti]
  linear_combination
    three s z h u v +
    Complex.I * three s z (Complex.I • h) u v +
    Complex.I * three s z h (Complex.I • u) v +
    Complex.I * three s z h u (Complex.I • v) +
    Complex.I^2 * three s z (Complex.I • h) (Complex.I • u) v +
    Complex.I^2 * three s z (Complex.I • h) u (Complex.I • v) +
    Complex.I^2 * three s z h (Complex.I • u) (Complex.I • v) +
    Complex.I^3 * three s z (Complex.I • h) (Complex.I • u) (Complex.I • v)

lemma exact_four {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P) (u v x : E) :
    four (extDeriv P) u v x = anti (apart P v) x u - anti (apart P u) x v := by
  simp only [four,coeff,curl s,apart_anti s]
  ring

end ScalarDisk
end

end

section

open MeasureTheory Function Set Filter ScalarDisk
open scoped ContDiff Topology
noncomputable section
namespace WeakClosed

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A]
  [Measure.IsAddHaarMeasure (volume : Measure A)]
  {f : A → ℂ} {g : A → ℝ}

lemma compact_test (h : Continuous g) (k : HasCompactSupport g) (s : Continuous f) :
    Integrable (fun x => g x • f x) :=
  (h.smul s).integrable_of_hasCompactSupport (k.smul_right (f':=f))

lemma deriv_c {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {u : A → N} (p : ContDiff ℝ ∞ u) (v : A) :
    Continuous (fun x => fderiv ℝ u x v) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ u) := p.fderiv_right (by simp)
  exact h.continuous.clm_apply continuous_const

lemma ibp (s : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (v : A) :
    (∫ x, g x • fderiv ℝ f x v) = - ∫ x, fderiv ℝ g x v • f x := by
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact compact_test (deriv_c h v) (k.fderiv_apply ℝ v) s.continuous
  · exact compact_test h.continuous k (deriv_c s v)
  · exact compact_test h.continuous k s.continuous
  · exact fun x _ => h.differentiable (by simp) x
  · exact fun x _ => s.differentiable (by simp) x

def trace (g : A → ℝ) (v : A) (f : A → ℂ) : ℂ :=
  -(∫ x, fderiv ℝ g x v • f x) - Complex.I * ∫ x, fderiv ℝ g x (Complex.I • v) • f x

lemma trace_eq (s : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (v : A) :
    trace g v f = ∫ x, g x • anti f x v := by
  have i (u : A) : Integrable (fun x => g x • fderiv ℝ f x u) :=
    compact_test h.continuous k (deriv_c s u)
  have r (a : ℝ) (z : ℂ) : a • (Complex.I * z) = Complex.I * (a • z) := by
    rw [Complex.real_smul,Complex.real_smul,mul_left_comm]
  simp only [anti,smul_add,r]
  rw [integral_add (i v) ((i (Complex.I • v)).const_mul Complex.I),integral_const_mul,
    ibp s h k,ibp s h k,mul_neg,trace,sub_eq_add_neg]

lemma trace_on {U : Set A} {a b : A → ℂ} (e : EqOn a b U)
    (supp : tsupport g ⊆ U) (v : A) : trace g v a = trace g v b := by
  have eq (w : A) : (fun x => fderiv ℝ g x w • a x) = fun x => fderiv ℝ g x w • b x := by
    funext x
    by_cases m : x ∈ U
    · rw [e m]
    have z : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ (fun u => m (supp u))
    rw [z]
    simp
  rw [trace,trace,eq v,eq (Complex.I • v)]

end WeakClosed
end

end

section

open MeasureTheory Function Set Filter ScalarDisk
open scoped ContDiff Topology
noncomputable section
namespace WeakClosed

variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  [TopologicalSpace W] {U : Set A} {g : A → ℝ} {F : W → A → ℂ}

lemma integral_test (p : ContinuousOn (uncurry F) (univ ×ˢ U))
    (h : Continuous g) (k : HasCompactSupport g) (o : IsOpen U) (s : tsupport g ⊆ U) :
    Continuous (fun w => ∫ x, g x • F w x) := by
  let a := fun (w : W) x => g x • F w x
  have q : Continuous (uncurry a) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t.2 ∈ tsupport g
    · exact (h.comp continuous_snd).continuousAt.smul (p.continuousAt
        ((isOpen_univ.prod o).mem_nhds ⟨mem_univ _,s ht⟩))
    · have z : uncurry a =ᶠ[𝓝 t] (fun _ => (0:ℂ)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport g).isOpen_compl.mem_nhds ht)] with u hu
        change g u.2 • F u.1 u.2 = 0
        rw [image_eq_zero_of_notMem_tsupport hu,zero_smul]
      exact continuousAt_const.congr z.symm
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f:=a) (k:=tsupport g) k q.continuousOn
    (by intro w x _ hx; simp only [a,image_eq_zero_of_notMem_tsupport hx,zero_smul])

lemma trace_cont (p : ContinuousOn (uncurry F) (univ ×ˢ U))
    (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (o : IsOpen U) (s : tsupport g ⊆ U)
    (v : A) : Continuous (fun w => trace g v (F w)) := by
  have h' (u : A) := integral_test p (deriv_c h u) (k.fderiv_apply ℝ u) o
    ((tsupport_fderiv_apply_subset ℝ u).trans s)
  exact (h' v).neg.sub (continuous_const.mul (h' (Complex.I • v)))

def diff (a : A → A → A → ℂ) (u v w x : A) :=
  anti (a v w) x u - (anti (a u w) x v - anti (a u v) x w)

def value (g : A → ℝ) (a : A → A → A → ℂ) (u v w : A) :=
  trace g u (a v w) - (trace g v (a u w) - trace g w (a u v))

lemma value_eq {a : A → A → A → ℂ} (d : ∀ u v, ContDiff ℝ ∞ (a u v))
    (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (u v w : A) :
    value g a u v w = ∫ x, g x • diff a u v w x := by
  have i (r s t : A) := compact_test h.continuous k (anti_smooth (d r s) t).continuous
  simp only [value,diff,smul_sub,trace_eq (d _ _) h k]
  have t : Integrable (fun x => g x • anti (a u w) x v - g x • anti (a u v) x w) :=
    (i u w v).sub (i u v w)
  rw [integral_sub (i v w u) t,
    integral_sub (i u w v) (i u v w)]

lemma value_zero {a b : A → A → A → ℂ} (d : ∀ u v, ContDiff ℝ ∞ (a u v))
    (e : ∀ u v, EqOn (b u v) (a u v) U) (c : ∀ x ∈ U, antiClosed a x)
    (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ U)
    (u v w : A) : value g b u v w = 0 := by
  have m : value g b u v w = value g a u v w := by
    unfold value
    rw [trace_on (e v w) s,trace_on (e u w) s,trace_on (e u v) s]
  rw [m,value_eq d h k]
  have z : (fun x => g x • diff a u v w x) = fun _ => (0:ℂ) := by
    funext x
    by_cases hx : x ∈ tsupport g
    · rw [diff,c x (s hx) u v w,sub_self,smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  rw [z,integral_zero]

end WeakClosed
end

end

section

open MeasureTheory Function Set Filter ScalarDisk
open scoped ContDiff Topology
noncomputable section
namespace WeakClosed
variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  [TopologicalSpace W] {U : Set A}

lemma passes_to_closure (o : IsOpen U) (F : W → A → A → A → ℂ)
    (p : ∀ u v, ContinuousOn (uncurry fun z => F z u v) (univ ×ˢ U))
    (S : Set W)
    (a : ∀ z ∈ S, ∃ f : A → A → A → ℂ, (∀ u v, ContDiff ℝ ∞ (f u v)) ∧
      (∀ u v, EqOn (F z u v) (f u v) U) ∧ (∀ x ∈ U, antiClosed f x))
    (z : W) (hz : z ∈ closure S)
    (b : A → A → A → ℂ) (d : ∀ u v, ContDiff ℝ ∞ (b u v))
    (e : ∀ u v, EqOn (F z u v) (b u v) U) : ∀ x ∈ U, antiClosed b x := by
  intro x hx u v w
  have df : Continuous (diff b u v w) :=
    (anti_smooth (d v w) u).continuous.sub
      ((anti_smooth (d u w) v).continuous.sub (anti_smooth (d u v) w).continuous)
  have h : ∀ᵐ y ∂(volume : Measure A), y ∈ U → diff b u v w y = 0 := by
    apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero (df.locallyIntegrable.locallyIntegrableOn U)
    intro g sg kg tg
    rw [← value_eq d sg kg]
    have ca : Continuous (fun y => value g (F y) u v w) :=
      (trace_cont (p v w) sg kg o tg u).sub
        ((trace_cont (p u w) sg kg o tg v).sub (trace_cont (p u v) sg kg o tg w))
    have s : S ⊆ {y | value g (F y) u v w = 0} := by
      intro y m
      obtain ⟨f,sf,ef,cf⟩ := a y m
      exact value_zero sf ef cf sg kg tg _ _ _
    have q : value g (F z) u v w = 0 :=
      closure_minimal s (isClosed_eq ca continuous_const) hz
    unfold value at q ⊢
    rw [trace_on (e v w) tg,trace_on (e u w) tg,trace_on (e u v) tg] at q
    exact q
  have m : diff b u v w =ᵐ[volume.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' o.measurableSet).mpr h
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq m o df.continuousOn continuousOn_const hx)

end WeakClosed
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential GraphTransfer ScalarDisk
open scoped Topology ContDiff BigOperators
namespace WeakClosed
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

def post (R : ℂ →L[ℝ] ℂ) : (E [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin m) R

lemma change_at (R : ℂ →L[ℝ] ℂ) (a : E [⋀^Fin m]→L[ℝ] ℂ) (v : Fin m → E) :
    post R a v = R (a v) := rfl

lemma d_change (R : ℂ →L[ℝ] ℂ) (a : AmbientForm E m) (d : ContDiff ℝ ∞ a) (x : E) :
    extDeriv (post R ∘ a) x = post R (extDeriv a x) := by
  have e : ContDiff ℝ ∞ (post R ∘ a) := (post R).contDiff.comp d
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv_apply (e.differentiable (by simp) _),change_at,
    extDeriv_apply (d.differentiable (by simp) _),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  have s : Differentiable ℝ (fun y => a y (i.removeNth v)) := (ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).differentiable.comp
    (d.differentiable (by simp))
  change fderiv ℝ (R ∘ (fun y => a y (i.removeNth v))) x (v i) = _
  rw [fderiv_comp x R.differentiableAt (s x),ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]

theorem closed_change (R : ℂ →L[ℝ] ℂ) (a : AmbientForm T 2) (d : ContDiff ℝ ∞ a)
    (x : T) (h : extDeriv a x = 0) : antiClosed (four (post R ∘ a)) x :=
  closed_four ((post R).contDiff.comp d) (by rw [d_change R a d,h,map_zero])

lemma paired {a b : Two T} (h : fixed (a-b)) (R : ℂ →L[ℝ] ℂ) :
    fixed (post R a - post R b) := by
  intro v w
  have e := h v w
  simp only [ContinuousAlternatingMap.sub_apply,change_at,← map_sub]
  exact congrArg R e

theorem same_four {a b : AmbientForm T 2} {x : T} (h : fixed (a x - b x)) (R : ℂ →L[ℝ] ℂ)
    (v w : T) : four (post R ∘ a) v w x = four (post R ∘ b) v w x :=
  component_same _ Complex.I_sq _ _ (paired h R) v w

end
end WeakClosed

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential GraphTransfer ScalarDisk
open scoped Topology ContDiff BigOperators
namespace WeakClosed
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
  {C : Chart X d}
abbrev Field {n : ℕ} (X : Set (HSpace n)) := C(↥X,Two (HSpace n))

open Classical in
def extend (w : Field X) : AmbientForm (HSpace n) 2 :=
  fun y => if h : y ∈ X then w ⟨y,h⟩ else 0

lemma at_mem (w : Field X) {y : HSpace n} (m : y ∈ X) :
    extend w y = w ⟨y,m⟩ := by simp [extend,m]

def raw (C : Chart X d) (w : Field X) := back C.P (extend w)

lemma raw_cont (C : Chart X d) :
    ContinuousOn (uncurry (raw C)) (univ ×ˢ C.U) := by
  let s := (univ : Set (Field X)) ×ˢ C.U
  have cp : Continuous (fun a : ↥s => C.P a.1.2) :=
    C.sm.continuous.comp (continuous_snd.comp continuous_subtype_val)
  let z : ↥s → ↥X := fun a => ⟨C.P a.1.2,(C.map_mem a.2.2).1⟩
  have cz : Continuous z := cp.subtype_mk _
  have cw : Continuous (fun a : ↥s => a.1.1 (z a)) :=
    continuous_eval.comp ((continuous_fst.comp continuous_subtype_val).prodMk cz)
  have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
  have cd : Continuous (fun a : ↥s => fderiv ℝ C.P a.1.2) :=
    dp.continuous.comp (continuous_snd.comp continuous_subtype_val)
  have r : Continuous (fun a : ↥s =>
      (a.1.1 (z a)).compContinuousLinearMap (fderiv ℝ C.P a.1.2)) :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp cd).clm_apply cw
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply r.congr
  intro a
  change _ = (extend a.1.1 (C.P a.1.2)).compContinuousLinearMap _
  rw [at_mem _ (C.map_mem a.2.2).1]

lemma raw_four (C : Chart X d) (R : ℂ →L[ℝ] ℂ) (v w : HChartSpace d) :
    ContinuousOn (uncurry fun z => four (post R ∘ raw C z) v w) (univ ×ˢ C.U) := by
  have h (u t : HChartSpace d) :
      ContinuousOn (uncurry fun z => coeff (post R ∘ raw C z) u t) (univ ×ˢ C.U) :=
    ((ContinuousAlternatingMap.apply ℝ (HChartSpace d) ℂ ![u,t]).continuous.comp
      (post R).continuous).comp_continuousOn (raw_cont C)
  exact ((h v w).add (continuousOn_const.mul (h (Complex.I • v) w))).add
    (continuousOn_const.mul ((h v (Complex.I • w)).add
      (continuousOn_const.mul (h (Complex.I • v) (Complex.I • w)))))

def mixed (w : Field X) (d : ℕ) : Prop :=
  ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, fixed (back (plot g) (extend w) x)

lemma correct_chart (C : Chart X d) (w : Field X)
    (a : AmbientForm (HSpace n) 2)
    (h : ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V,
      fixed (back (plot g) (extend w) x - back (plot g) a x))
    (R : ℂ →L[ℝ] ℂ) (v t : HChartSpace d) :
    EqOn (four (post R ∘ raw C w) v t) (four (post R ∘ back C.P a) v t) C.U := by
  intro x m
  apply same_four
  unfold raw
  rw [back_eq _ (C.agrees m),back_eq a (C.agrees m)]
  exact h _ _ C.hol _ m

end
end WeakClosed

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential GraphTransfer ScalarDisk
open scoped Topology ContDiff BigOperators
namespace WeakClosed
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {I : Submodule ℂ (Field X)}

def correction (X : Set (HSpace n)) [CompactSpace ↥X] (d : ℕ)
    (J : Submodule ℂ (Field X)) : Prop :=
  ∀ w : Field X, w ∈ J ↔ ∃ a : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ a ∧
    ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V,
      fixed (back (plot g) (extend w) x - back (plot g) (extDeriv a) x)

lemma correction_iff (d : ℕ)
    (hi : ∀ w : Field X, w ∈ I ↔ ∃ B : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ B ∧
      ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        let b := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv B (f u)
        ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace d,
          b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) :
    correction X d I := by
  intro w
  rw [hi]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  apply forall_congr'
  intro V
  apply forall_congr'
  intro g
  apply forall_congr'
  intro h
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have m : plot g u ∈ X := (h.2.2 u hu).2
  unfold back
  rw [at_mem w m]
  exact test_iff (w ⟨plot g u,m⟩ - extDeriv B (plot g u)) (fderiv ℝ (plot g) u)

lemma chart_closed {a : AmbientForm (HSpace n) 2} (da : ContDiff ℝ ∞ a)
    (ca : ∀ y ∈ X, extDeriv a y = 0) (C : Chart X d) (R : ℂ →L[ℝ] ℂ) :
    ∀ x ∈ C.U, antiClosed (four (post R ∘ back C.P a)) x := by
  intro x hx
  apply closed_change R _ (back_smooth C.sm da)
  have h : extDeriv (back C.P a) x = back C.P (extDeriv a) x :=
    extDeriv_pullback (da.differentiable (by simp) _) (contDiff_infty.mp C.sm 2).contDiffAt (by simp)
  rw [h,back,ca _ (C.map_mem hx).1]
  rfl

theorem closed_limit (h : correction X d I) {a : AmbientForm (HSpace n) 2}
    (da : ContDiff ℝ ∞ a)
    (m : (⟨a ∘ Subtype.val, da.continuous.comp continuous_subtype_val⟩ : Field X)
      ∈ I.topologicalClosure) (C : Chart X d) (R : ℂ →L[ℝ] ℂ) :
    ∀ x ∈ C.U, antiClosed (four (post R ∘ back C.P a)) x := by
  let w : Field X := ⟨a ∘ Subtype.val, da.continuous.comp continuous_subtype_val⟩
  let F := fun z : Field X => four (post R ∘ raw C z)
  refine passes_to_closure C.hol.1 F (raw_four C R) (I : Set (Field X)) ?_ w m _
    (four_sm ((post R).contDiff.comp (back_smooth C.sm da))) ?_
  · intro u hu
    obtain ⟨p,sp,eq⟩ := (h u).mp hu
    refine ⟨four (post R ∘ back C.P (extDeriv p)),
      four_sm ((post R).contDiff.comp (back_smooth C.sm (ext_sm sp))),
      correct_chart C u _ eq R, chart_closed (ext_sm sp) ?_ C R⟩
    intro y _
    rw [extDeriv_extDeriv (contDiff_infty.mp sp 2) (by simp),Pi.zero_apply]
  · intro u v x hx
    have e : raw C w x = back C.P a x := by
      unfold raw back
      rw [at_mem _ (C.map_mem hx).1]
      rfl
    change four (post R ∘ raw C w) u v x = _
    simp only [four,coeff,Function.comp_apply,e]

end
end WeakClosed

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

abbrev OneF (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  A [⋀^Fin 1]→L[ℝ] ℂ

def ins (h : A) : Two A →L[ℂ] OneF A where
  toFun b := b.curryLeft h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=A) (F:=ℂ)
    (n:=1)).toContinuousLinearMap.continuous.clm_apply continuous_const

lemma ins_val (b : Two A) (h u : A) : ins h b ![u] = b ![h,u] := rfl

def ii (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] : A →L[ℝ] A :=
  (Complex.I • ContinuousLinearMap.id ℂ A).restrictScalars ℝ

def hom (h : A) (z : ℂ) : Two A →L[ℂ] OneF A :=
  (2:ℂ) • ((star z) • ((ins h).comp (extreme Complex.I (ii A))) +
    z • ((ins h).comp (extreme (-Complex.I) (ii A))))

lemma hom_val (b : Two A) (h u : A) (z : ℂ) :
    hom h z b ![u] = (star z * component Complex.I b h u +
        z * component (-Complex.I) b h u)/2 := by
  have a (u : A) : ii A u = Complex.I • u := rfl
  simp only [hom,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,ins_val,eval_extreme,a,component]
  ring

lemma h_zero (b : Two A) (f : fixed b) (h : A) (z : ℂ) : hom h z b = 0 := by
  have e (c : ℂ) (q : c^2 = -1) (u : A) : component c b h u = 0 := by
    have r : fixed (b-0) := by rwa [sub_zero]
    rw [component_same c q b 0 r]
    simp [component]
  apply ContinuousAlternatingMap.ext
  intro v
  have r : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [r,hom_val,e _ Complex.I_sq,e _ (show (-Complex.I)^2 = -1 by simp [Complex.I_sq])]
  simp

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

lemma columns {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℝ G] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] {g : D → F →L[ℂ] G}
    (h : ∀ w, ContDiff ℝ ∞ (fun y => g y w)) : ContDiff ℝ ∞ g := by
  let N := Fin (Module.finrank ℝ F)
  let b : Module.Basis N ℝ F := Module.finBasis ℝ F
  let L : (F →L[ℂ] G) →ₗ[ℝ] (N → G) :=
    LinearMap.pi fun i => ((ContinuousLinearMap.apply ℂ G (b i)).restrictScalars ℝ).toLinearMap
  have inj : Injective L := by
    intro f r e
    have m : (f.restrictScalars ℝ).toLinearMap = (r.restrictScalars ℝ).toLinearMap :=
      b.ext (fun i => congrFun e i)
    exact ContinuousLinearMap.ext (fun w => DFunLike.congr_fun m w)
  obtain ⟨M,m⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have d : ContDiff ℝ ∞ (fun y => L (g y)) := contDiff_pi.mpr fun i => h (b i)
  have e : g = M.toContinuousLinearMap ∘ (fun y => L (g y)) := by
    funext x
    exact (DFunLike.congr_fun m (g x)).symm
  rw [e]
  exact M.toContinuousLinearMap.contDiff.comp d

lemma hom_sm [FiniteDimensional ℂ A] :
    ContDiff ℝ ∞ (fun p : A × ℂ => hom p.1 p.2) := by
  let : FiniteDimensional ℝ (Two A) := finite_two
  let : FiniteDimensional ℝ (OneF A) := finite_forms 1
  apply columns
  intro b
  have e (c : ℂ) : ContDiff ℝ ∞ (fun p : A × ℂ =>
      ins p.1 (extreme c (ii A) b)) :=
    (extreme c (ii A) b).curryLeft.contDiff.comp contDiff_fst
  exact (((Complex.conjCLE.contDiff.comp contDiff_snd).smul (e Complex.I)).add
      (contDiff_snd.smul (e (-Complex.I)))).const_smul (2:ℂ)

def test (v : A) : OneF A →L[ℝ] ℂ :=
  ContinuousAlternatingMap.apply ℝ A ℂ ![v] +
    Complex.I • ContinuousAlternatingMap.apply ℝ A ℂ ![Complex.I • v]

lemma test_val (v : A) (a : OneF A) :
    test v a = a ![v] + Complex.I * a ![Complex.I • v] := rfl

lemma test_eq (a : AmbientForm A 1) (v x : A) : test v (a x) = apart a v x := by
  rw [test_val,one_apply,one_apply,apart]
  rfl

lemma test_hom (b : Two A) (h v : A) (z : ℂ) :
    test v (hom h z b) = star z * component Complex.I b h v := by
  rw [test_val,hom_val,hom_val]
  simp only [component,neg_i,← bil_eq,map_neg]
  linear_combination -((star z-z) * bil b h v + (star z+z) *
    (Complex.I * bil b (Complex.I • h) v)) / 2 * Complex.I_sq

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

def conjugate : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

lemma conjugate_apply (x : ℂ) : conjugate x = star x := rfl

def kind (R : ℂ →L[ℝ] ℂ) := R = ContinuousLinearMap.id ℝ ℂ ∨ R = conjugate

lemma conjugate_comp (b : Two A) (h u : A) (c : ℂ) :
    component c (post conjugate b) h u = star (component (star c) b h u) := by
  simp only [component,change_at,conjugate_apply,star_add,star_mul,star_star]
  ring

lemma real_hom (R : ℂ →L[ℝ] ℂ) (hr : kind R) (h : A) (z : ℂ) (b : Two A) :
    post R (hom h z b) = hom h z (post R b) := by
  rcases hr with rfl | rfl
  · rfl
  apply ContinuousAlternatingMap.ext
  intro v
  have r : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [r,change_at,conjugate_apply,hom_val,hom_val,conjugate_comp,conjugate_comp]
  simp [Complex.star_def]
  ring

lemma criterion (b : Two A) (h : ∀ R, kind R → ∀ u v,
    component Complex.I (post R b) u v = 0) : fixed b := by
  intro u v
  have a : component Complex.I b u v = 0 := h _ (Or.inl rfl) u v
  have w := h _ (Or.inr rfl) u v
  rw [conjugate_comp,star_eq_zero,Complex.star_def,Complex.conj_I] at w
  unfold component at a w
  linear_combination -a/2 - w/2 + b ![Complex.I • u,Complex.I • v] * Complex.I_sq

def sample (u v : A) : Two A →L[ℝ] ℂ :=
  let e := fun x y => ContinuousAlternatingMap.apply ℝ A ℂ ![x,y]
  e u v + Complex.I • e (Complex.I • u) v +
    Complex.I • (e u (Complex.I • v) + Complex.I • e (Complex.I • u) (Complex.I • v))

lemma sample_val (u v : A) (b : Two A) :
    sample u v b = component Complex.I b u v := rfl

lemma real_test (R : ℂ →L[ℝ] ℂ) (hr : kind R) (h v : A) (z : ℂ) (b : Two A) :
    test v (post R (hom h z b)) = star z * sample h v (post R b) := by
  rw [real_hom R hr,test_hom,sample_val]

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]

def around (B : AmbientForm A 2) (h x : A) : Two A :=
  tau⁻¹ • ∫ t in 0..tau, B (radial x h 1 t)

def radialForm (B : AmbientForm A 2) (h x : A) (r t : ℝ) : OneF A :=
  hom h (turn t) (B (radial x h r t))

def primitive (B : AmbientForm A 2) (h x : A) : OneF A :=
  tau⁻¹ • ∫ r in (0:ℝ)..1, ∫ t in 0..tau, radialForm B h x r t

variable {B : AmbientForm A 2}

lemma joint_mean (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : A × A => around B p.2 p.1) := by
  have r : ContDiff ℝ ∞ (uncurry (fun (p : A × A) t => B (radial p.1 p.2 1 t))) :=
    s.comp (contDiff_fst.fst.add (contDiff_const.smul
      ((smooth_turn.comp contDiff_snd).smul contDiff_fst.snd)))
  exact (smooth_int r tau_pos.le).const_smul tau⁻¹

lemma kernel_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x h : V → A} {r t : V → ℝ} (s : ContDiff ℝ ∞ B)
    (sx : ContDiff ℝ ∞ x) (sh : ContDiff ℝ ∞ h)
    (sr : ContDiff ℝ ∞ r) (st : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun y => radialForm B (h y) (x y) (r y) (t y)) := by
  have d : ContDiff ℝ ∞ (fun y => B (radial (x y) (h y) (r y) (t y))) :=
    s.comp (sx.add (sr.smul ((smooth_turn.comp st).smul sh)))
  have a (c : ℂ) : ContDiff ℝ ∞ (fun y => extreme c (ii A)
      (B (radial (x y) (h y) (r y) (t y)))) :=
    ((extreme c (ii A)).restrictScalars ℝ).contDiff.comp d
  let L := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=A) (F:=ℂ)
    (n:=1)).toContinuousLinearMap
  have b (c : ℂ) := (L.contDiff.comp (a c)).clm_apply sh
  have u := smooth_turn.comp st
  exact (((Complex.conjCLE.contDiff.comp u).smul (b Complex.I)).add
      (u.smul (b (-Complex.I)))).const_smul (2:ℂ)

lemma joint_kernel (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (uncurry (fun p : (A × A) × ℝ => radialForm B p.1.2 p.1.1 p.2)) := by
  let V := ((A × A) × ℝ) × ℝ
  exact kernel_family (x:=fun p : V => p.1.1.1) (h:=fun p => p.1.1.2)
    (r:=fun p => p.1.2) (t:=Prod.snd) s contDiff_fst.fst.fst contDiff_fst.fst.snd
      contDiff_fst.snd contDiff_snd

lemma joint_primitive (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : A × A => primitive B p.2 p.1) := by
  have r : ContDiff ℝ ∞ (uncurry (fun (p : A × A) r =>
      ∫ t in 0..tau, radialForm B p.2 p.1 r t)) := smooth_int (joint_kernel s) tau_pos.le
  exact (smooth_int r zero_le_one).const_smul tau⁻¹

lemma at_mean (s : ContDiff ℝ ∞ B) (R : ℂ →L[ℝ] ℂ) (h u v x : A) :
    sample u v (post R (around B h x)) =
      rotateMean (four (post R ∘ B) u v) h x := by
  let L := (sample u v).comp (post R)
  have C : Continuous (fun t => B (radial x h 1 t)) := s.continuous.comp (circle_cont x h 1)
  change L (tau⁻¹ • ∫ t in 0..tau, B (radial x h 1 t)) = _
  rw [map_smul,← L.intervalIntegral_comp_comm (C.intervalIntegrable ..),Complex.real_smul,
    Complex.ofReal_inv]
  rfl

lemma at_primitive (s : ContDiff ℝ ∞ B) (R : ℂ →L[ℝ] ℂ) (hr : kind R) (h v : A) :
    apart (post R ∘ primitive B h) v = - transform 1 (four (post R ∘ B) h v) h := by
  ext1 x
  let L := (test v).comp (post R)
  have dc : ContDiff ℝ ∞ (uncurry (radialForm B h x)) :=
    kernel_family (x:=fun _ : ℝ × ℝ => x) (h:=fun _ => h) (r:=Prod.fst) (t:=Prod.snd)
      s contDiff_const contDiff_const contDiff_fst contDiff_snd
  have inn (r : ℝ) : IntervalIntegrable (radialForm B h x r) volume 0 tau :=
    (dc.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  have out : IntervalIntegrable (fun r => ∫ t in 0..tau, radialForm B h x r t) volume 0 1 :=
    (smooth_int dc tau_pos.le).continuous.intervalIntegrable ..
  rw [← test_eq]
  change L (tau⁻¹ • ∫ r in (0:ℝ)..1, ∫ t in 0..tau, radialForm B h x r t) = _
  rw [map_smul,← L.intervalIntegral_comp_comm out,Complex.real_smul,Complex.ofReal_inv,
    Pi.neg_apply,transform,inv_neg,neg_mul,neg_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change L (∫ t in 0..tau, radialForm B h x r t) = ∫ t in 0..tau, kernel (four (post R ∘ B) h v) h x r t
  rw [← L.intervalIntegral_comp_comm (inn r)]
  apply intervalIntegral.integral_congr
  intro t _
  exact real_test R hr h v (turn t) _

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
   {B : AmbientForm A 2}

lemma opposite {f : A → ℂ} (s : ContDiff ℝ ∞ f) (x v : A) :
    anti (-f) x v = - anti f x v := by
  have e : -f = fun y => (-1:ℂ) * f y := by funext y; simp
  rw [e,dconst _ (s.differentiable (by simp) _),neg_one_mul]

def valid (B : AmbientForm A 2) (x : A) : Prop :=
  ∀ R, kind R → antiClosed (four (post R ∘ B)) x

lemma primitive_sm (s : ContDiff ℝ ∞ B) (h : A) : ContDiff ℝ ∞ (primitive B h) := by
  have p : ContDiff ℝ ∞ (fun x : A => (x,h)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def] using (joint_primitive s).comp p

lemma curl_test (s : ContDiff ℝ ∞ B) (x h : A)
    (v : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, valid B (radial x h r t)) :
    fixed (around B h x - B x - extDeriv (primitive B h) x) := by
  apply criterion
  intro R hr u w
  rw [← sample_val,map_sub,map_sub,map_sub,map_sub,at_mean s,
      ← d_change R (primitive B h) (primitive_sm s h)]
  change rotateMean (four (post R ∘ B) u w) h x -
    four (post R ∘ B) u w x -
    four (extDeriv (post R ∘ primitive B h)) u w x = 0
  have f := four_sm ((post R).contDiff.comp s)
  have d (a : A) := transform_smooth (f h a) h zero_le_one
  have z := disk_homotopy f x h (fun r m t => v r m t R hr) u w
  rw [exact_four ((post R).contDiff.comp (primitive_sm s h)),
    at_primitive s R hr,at_primitive s R hr,opposite (d w),opposite (d u)]
  linear_combination -z

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A G K : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {p : K → G} {m : ℕ}

lemma d_int {f : A × G → A [⋀^Fin m]→L[ℝ] ℂ} (s : ContDiff ℝ ∞ f)
    (c : Continuous p) (μ : Measure K) [IsFiniteMeasure μ] (x : A) :
    extDeriv (fun y => ∫ u, f (y,p u) ∂μ) x =
      ∫ u, extDeriv (fun y => f (y,p u)) x ∂μ := by
  let D := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=m) ℝ A ℂ
  have t : Integrable (fun u => firstD f (x,p u)) μ :=
    integrable_compact ((smooth_firstD s).continuous.comp (continuous_const.prodMk c))
  change D (fderiv ℝ (fun y => ∫ u, f (y,p u) ∂μ) x) =
    ∫ u, D (firstD f (x,p u)) ∂μ
  rw [(param_d s c μ x).fderiv,D.integral_comp_comm t]

lemma fixed_int {f : K → Two A} (s : Continuous f) (v : ∀ u, fixed (f u))
    (μ : Measure K) [IsFiniteMeasure μ] : fixed (∫ u, f u ∂μ) := by
  intro a b
  let E := ContinuousAlternatingMap.apply ℝ A ℂ (ι:=Fin 2)
  have i : Integrable f μ := integrable_compact s
  change E ![Complex.I • a,Complex.I • b] (∫ u, f u ∂μ) = E ![a,b] (∫ u, f u ∂μ)
  rw [← (E _).integral_comp_comm i,← (E _).integral_comp_comm i]
  exact integral_congr_ae (Eventually.of_forall fun u => v u a b)

lemma under_d {f : A × G → A [⋀^Fin m]→L[ℝ] ℂ} (s : ContDiff ℝ ∞ f)
    (c : Continuous p) (x : A) :
    Continuous (fun u => extDeriv (fun y => f (y,p u)) x) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=m) ℝ A ℂ).continuous.comp
    ((smooth_firstD s).continuous.comp (continuous_const.prodMk c))

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A K : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {μ : Measure K} [IsProbabilityMeasure μ] {p : K → A}
    {B : AmbientForm A 2}

def smoothPart (μ : Measure K) (p : K → A) (B : AmbientForm A 2) (x : A) : Two A :=
  ∫ u, around B (p u) x ∂μ

def lower (μ : Measure K) (p : K → A) (B : AmbientForm A 2) (x : A) : OneF A :=
  ∫ u, primitive B (p u) x ∂μ

lemma smooth_lower (s : ContDiff ℝ ∞ B) (c : Continuous p) (μ : Measure K)
    [IsFiniteMeasure μ] : ContDiff ℝ ∞ (lower μ p B) :=
  param_smooth (joint_primitive s) c μ

lemma integrate_fixed (U : A × A → Two A) (V : A × A → OneF A)
    (s : ContDiff ℝ ∞ U) (r : ContDiff ℝ ∞ V)
    (c : Continuous p) (μ : Measure K) [IsProbabilityMeasure μ] (x : A) (b : Two A)
    (z : ∀ u, fixed (U (x,p u) - b - extDeriv (fun y => V (y,p u)) x)) :
    fixed ((∫ u, U (x,p u) ∂μ) - b - extDeriv (fun y => ∫ u, V (y,p u) ∂μ) x) := by
  let a := fun u => U (x,p u)
  let d := fun u => extDeriv (fun y => V (y,p u)) x
  have ca : Continuous a := s.continuous.comp (continuous_const.prodMk c)
  have cd : Continuous d := under_d r c x
  have cc : Continuous (fun u => a u - b) := ca.sub continuous_const
  have t := fixed_int (cc.sub cd) z μ
  rw [d_int r c μ x]
  change fixed (∫ u, (a u - b) - d u ∂μ) at t
  rw [integral_sub (integrable_compact cc) (integrable_compact cd),
    integral_sub (integrable_compact ca) (integrable_const _),integral_const,
    probReal_univ,one_smul] at t
  exact t

theorem integral_correction (s : ContDiff ℝ ∞ B) (c : Continuous p) (μ : Measure K)
    [IsProbabilityMeasure μ] (x : A)
    (v : ∀ u, ∀ r ∈ Icc (0:ℝ) 1, ∀ t, valid B (radial x (p u) r t)) :
    fixed (smoothPart μ p B x - B x - extDeriv (lower μ p B) x) := by
  have e := integrate_fixed _ _ (joint_mean s) (joint_primitive s) c μ x (B x)
    (fun u => curl_test s x _ (v u))
  exact e
end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Function Set Filter Metric
open scoped ContDiff BigOperators Topology ENNReal
namespace LocalMean
noncomputable section

structure Weight (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [MeasureSpace A] (ε : ℝ) where
  f : A → ℝ
  sm : ContDiff ℝ ∞ f
  nn : ∀ x, 0 ≤ f x
  sub : ∀ x, ε < ‖x‖ → f x = 0
  rad : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (z • x) = f x
  mass : (∫ x, f x) = 1

theorem exists_weight (d : ℕ) {ε : ℝ} (e : 0 < ε) :
    Nonempty (Weight (HChartSpace d) ε) := by
  let a := fun x : HChartSpace d => ∑ i, Complex.normSq (x i)
  have sa : ContDiff ℝ ∞ a := by
    apply ContDiff.sum
    intro i _
    have c := contDiff_apply (n:=∞) ℝ ℂ i
    have r := Complex.reCLM.contDiff.comp c
    have t := Complex.imCLM.contDiff.comp c
    exact (r.mul r).add (t.mul t)
  let b := fun x => Real.smoothTransition (1 - a x / ε^2)
  have sb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (sa.div_const _))
  have out (x) (h : ε < ‖x‖) : b x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos,le_div_iff₀ (pow_pos e _),one_mul]
    by_contra! r
    apply not_le.mpr h
    rw [pi_norm_le_iff_of_nonneg e.le]
    intro i
    have p : Complex.normSq (x i) ≤ a x := Finset.single_le_sum
      (f:=fun j => Complex.normSq (x j)) (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at p
    nlinarith [norm_nonneg (x i)]
  have kb : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    intro x m
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => m (out x h)
  let M := ∫ x, b x
  have nn (x) : 0 ≤ b x := Real.smoothTransition.nonneg _
  have pm : 0 < M := sb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    kb nn (x:=0) (by simp [b,a])
  refine ⟨fun x => M⁻¹ * b x,contDiff_const.mul sb,
    fun x => mul_nonneg (inv_nonneg.mpr pm.le) (nn x),?_,?_,?_⟩
  · intro x h
    rw [out x h,mul_zero]
  · intro z hz x
    have h : a (z • x) = a x := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply,smul_eq_mul,Complex.normSq_eq_norm_sq,norm_mul,hz]
    simp only [b,h]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ pm.ne'

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Function Set Filter Metric
open scoped ContDiff BigOperators Topology ENNReal
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
    {ε : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev BallK (A : Type) [NormedAddCommGroup A] (ε : ℝ) :=
  ↥(closedBall (0:A) ε)

def Weight.measure (w : Weight A ε) : Measure (BallK A ε) :=
  (volume : Measure A).comap (Subtype.val : BallK A ε → A) |>.withDensity
    (fun h => ENNReal.ofReal (w.f h.val))

lemma Weight.formula (w : Weight A ε) (f : A → F) :
    (∫ h : BallK A ε, f h.val ∂w.measure) = ∫ h, w.f h • f h := by
  have m : Measurable (fun h : BallK A ε => ENNReal.ofReal (w.f h.val)) :=
    (w.sm.continuous.comp continuous_subtype_val).measurable.ennreal_ofReal
  rw [Weight.measure,integral_withDensity_eq_integral_toReal_smul m
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (w.nn _)]
  rw [integral_subtype_comap measurableSet_closedBall (fun z => w.f z • f z)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  rw [w.sub x hx,zero_smul]

instance (w : Weight A ε) : IsProbabilityMeasure w.measure := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have e := w.formula (fun _ => (1:ℝ))
  simpa [integral_const,Measure.real,smul_eq_mul,w.mass] using e

lemma rotate_integral (t : ℂ) (ht : ‖t‖ = 1) (g : A → F) (c : Continuous g) :
    (∫ x, g (t • x)) = ∫ x, g x := by
  let L := (t • (LinearMap.id : A →ₗ[ℂ] A)).restrictScalars ℝ
  have d : LinearMap.det L = 1 := DensityPair.real_det t ht
  have m : Measure.map L (volume : Measure A) = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (f:=L) (by rw [d];exact one_ne_zero),d]
    simp
  have a := integral_map (L.continuous_of_finiteDimensional.measurable.aemeasurable
    (μ:=(volume : Measure A))) (f:=g) c.aestronglyMeasurable
  rw [m] at a
  exact a.symm

lemma Weight.rotation (w : Weight A ε) (t : ℂ) (ht : ‖t‖ = 1) (g : A → F) (c : Continuous g) :
    (∫ x : BallK A ε, g (t • x.val) ∂w.measure) = ∫ x, w.f x • g x := by
  rw [w.formula (fun x => g (t • x))]
  have r := rotate_integral t ht (fun x => w.f x • g x) (w.sm.continuous.smul c)
  simp only [w.rad t ht] at r
  exact r

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
    {ε : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local instance finiteOfHlTrial {l r : ℝ} : IsFiniteMeasure (measureSeg l r) := ScalarDisk.segFinite

def convolve (w : Weight A ε) (g : A → F) (x : A) : F :=
  ∫ y, w.f (y-x) • g y

lemma convolve_eq (w : Weight A ε) (g : A → F) (x : A) :
    convolve w g x = ∫ h, w.f h • g (x+h) := by
  unfold convolve
  have r := integral_add_left_eq_self (μ:=(volume : Measure A)) (fun y => w.f (y-x) • g y) x
  simpa only [add_sub_cancel_left] using r.symm

lemma circle_mean (w : Weight A ε) (g : A → F) (sg : Continuous g) (x : A) :
    (∫ h : BallK A ε, (tau⁻¹ • ∫ t in 0..tau, g (radial x h.val 1 t)) ∂w.measure) =
      convolve w g x := by
  let f := fun (h : BallK A ε) (t : Icc (0:ℝ) tau) => g (radial x h.val 1 t.val)
  have c : Continuous (uncurry f) :=
    sg.comp (continuous_const.add (continuous_const.smul
      ((smooth_turn.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst))))
  let ν := measureSeg 0 tau
  have s : Integrable (uncurry f) (w.measure.prod (measureSeg 0 tau)) := integrable_compact c
  have e (t : Icc (0:ℝ) tau) : (∫ h, f h t ∂w.measure) = convolve w g x := by
    rw [convolve_eq]
    simp only [f,radial,one_smul]
    exact w.rotation (turn t.val) (norm_turn _) (fun h => g (x+h))
      (sg.comp (continuous_const.add continuous_id))
  simp_rw [int_as tau_pos.le]
  rw [integral_smul]
  change tau⁻¹ • (∫ h, ∫ t, f h t ∂measureSeg 0 tau ∂w.measure) = _
  rw [integral_integral_swap s]
  simp_rw [e]
  rw [← int_as tau_pos.le (fun _ => convolve w g x),intervalIntegral.integral_const,
    sub_zero,inv_smul_smul₀ tau_pos.ne']

lemma mean_is_convolution (w : Weight A ε) (g : AmbientForm A 2) (sg : Continuous g) :
    smoothPart w.measure Subtype.val g = convolve w g :=
  funext (circle_mean w g sg)

theorem constant_correction (w : Weight A ε) (g : AmbientForm A 2) (sg : ContDiff ℝ ∞ g)
    (x : A) (v : ∀ y ∈ closedBall x ε, valid g y) :
    fixed (convolve w g x - g x - extDeriv (lower w.measure Subtype.val g) x) := by
  rw [← mean_is_convolution _ _ sg.continuous]
  apply integral_correction sg continuous_subtype_val
  intro u r mr t
  apply v
  rw [mem_closedBall,radial,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,
    norm_turn,one_mul,Real.norm_eq_abs,abs_of_nonneg mr.1]
  have he : ‖u.val‖ ≤ ε := by simpa only [mem_closedBall,dist_zero_right] using u.property
  exact (mul_le_of_le_one_left (norm_nonneg _) mr.2).trans he

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
    {ε : ℝ}
local instance finiteOfHmTrial {l r : ℝ} : IsFiniteMeasure (measureSeg l r) := ScalarDisk.segFinite

abbrev Tube (A : Type) [NormedAddCommGroup A] (ε : ℝ) :=
  BallK A ε × (Icc (0:ℝ) 1 × Icc (0:ℝ) tau)

def tube (w : Weight A ε) : Measure (Tube A ε) :=
  w.measure.prod ((measureSeg 0 1).prod (measureSeg 0 tau))

instance (w : Weight A ε) : IsFiniteMeasure (tube w) := by
  unfold tube
  infer_instance

def shift (u : Tube A ε) : A := u.2.1.val • turn u.2.2.val • u.1.val

lemma shift_cont : Continuous (shift : Tube A ε → A) :=
  (continuous_subtype_val.comp continuous_snd.fst).smul
    ((smooth_turn.continuous.comp (continuous_subtype_val.comp continuous_snd.snd)).smul
      (continuous_subtype_val.comp continuous_fst))

lemma shift_bound (u : Tube A ε) : ‖shift u‖ ≤ ε := by
  rw [shift,norm_smul,norm_smul,norm_turn,one_mul,Real.norm_eq_abs,abs_of_nonneg u.2.1.property.1]
  have he : ‖u.1.val‖ ≤ ε := by simpa only [mem_closedBall,dist_zero_right] using u.1.property
  exact (mul_le_of_le_one_left (norm_nonneg _) u.2.1.property.2).trans he

def symbol (u : Tube A ε) : Two A →L[ℂ] OneF A :=
  tau⁻¹ • hom u.1.val (turn u.2.2.val)

lemma symbol_cont : Continuous (symbol : Tube A ε → Two A →L[ℂ] OneF A) :=
  ((hom_sm (A:=A)).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (smooth_turn.continuous.comp (continuous_subtype_val.comp continuous_snd.snd)))).const_smul tau⁻¹

def transport (w : Weight A ε) (B : AmbientForm A 2) (x : A) : OneF A :=
  ∫ u, symbol u (B (x+shift u)) ∂tube w

lemma transport_eq (w : Weight A ε) (B : AmbientForm A 2) (s : Continuous B) :
    transport w B = lower w.measure Subtype.val B := by
  funext x
  let f := fun u : Tube A ε => symbol u (B (x+shift u))
  have c : Continuous f := symbol_cont.clm_apply (s.comp (continuous_const.add shift_cont))
  change (∫ u, f u ∂tube w) = _
  rw [tube,integral_prod _ (integrable_compact c),lower]
  apply integral_congr_ae
  filter_upwards with h
  have d : Continuous (fun q => f (h,q)) := c.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (integrable_compact d),primitive]
  simp only [int_as zero_le_one,int_as tau_pos.le]
  change (∫ r : Icc (0:ℝ) 1, ∫ t : Icc (0:ℝ) tau, tau⁻¹ •
    radialForm B h.val x r.val t.val ∂measureSeg 0 tau ∂measureSeg 0 1) = _
  simp_rw [integral_smul]

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

abbrev AltF (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E [⋀^Fin m]→L[ℝ] ℂ

def lift (m : ℕ) (q : E → A) (y : E) : AltF A m →L[ℂ] AltF E m where
  toFun b := b.compContinuousLinearMap (fderiv ℝ q y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin m)
    (F:=ℂ) (fderiv ℝ q y)).continuous

lemma lift_sm [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    {q : E → A} (s : ContDiff ℝ ∞ q) (m : ℕ) : ContDiff ℝ ∞ (lift m q) := by
  let : FiniteDimensional ℝ (AltF A m) := finite_forms m
  let : FiniteDimensional ℝ (AltF E m) := finite_forms m
  apply columns
  intro b
  exact back_smooth s (a:=fun _ => b) contDiff_const

open ContinuousAlternatingMap in
def wedge (L : E →L[ℝ] ℝ) : OneF E →L[ℂ] Two E where
  toFun b := alternatizeUncurryFin (L.smulRight b)
  map_add' a b := by
    rw [← alternatizeUncurryFin_add]
    congr 1
    exact ContinuousLinearMap.ext fun v => smul_add (L v) a b
  map_smul' c b := by
    change _ = c • _
    rw [← alternatizeUncurryFin_smul]
    congr 1
    exact ContinuousLinearMap.ext fun v => smul_comm (L v) c b
  cont := (alternatizeUncurryFinCLM (n:=1) ℝ E ℂ).continuous.comp
    (ContinuousLinearMap.smulRightL ℝ E (OneF E) L).continuous

lemma wedge_sm [FiniteDimensional ℝ E] {χ : E → ℝ} (s : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun y => wedge (fderiv ℝ χ y)) := by
  let : FiniteDimensional ℝ (OneF E) := finite_forms 1
  let : FiniteDimensional ℝ (Two E) := finite_forms 2
  apply columns
  intro b
  have h : (fun y => wedge (fderiv ℝ χ y) b) =
      extDeriv (fun y => χ y • b) := by
    funext y
    exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv_smul_const (s.differentiable (by simp) y) b).symm
  rw [h]
  exact ext_sm (s.smul contDiff_const)

lemma wedge_zero (b : OneF E) : wedge 0 b = 0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFin ((0 : E →L[ℝ] ℝ).smulRight b) = _
  rw [show (0 : E →L[ℝ] ℝ).smulRight b = 0 from
    ContinuousLinearMap.ext fun x => zero_smul ℝ b]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ E ℂ)

lemma product_rule {χ : E → ℝ} {B : AmbientForm E 1}
    (s : ContDiff ℝ ∞ χ) (r : ContDiff ℝ ∞ B) (y : E) :
    extDeriv (fun x => χ x • B x) y =
      χ y • extDeriv B y + wedge (fderiv ℝ χ y) (B y) := by
  rw [extDeriv, fderiv_fun_smul (s.differentiable (by simp) y)
    (r.differentiable (by simp) y),ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  rfl

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}

structure Window (C : Chart X d) (ε : ℝ) where
  pos : 0 < ε
  χ : HSpace n → ℝ
  sm : ContDiff ℝ ∞ χ
  sub : tsupport χ ⊆ C.V
  cut : HChartSpace d → ℝ
  sc : ContDiff ℝ ∞ cut
  inside : tsupport cut ⊆ C.U
  cp : HasCompactSupport cut
  fill : ∀ y ∈ X ∩ tsupport χ, ∀ x ∈ closedBall (C.Q y) ε, cut =ᶠ[𝓝 x] fun _ => 1

def restrictX (X : Set (HSpace n)) (a : AmbientForm (HSpace n) 2)
    (h : ContDiff ℝ ∞ a) : WeakClosed.Field X :=
  ⟨a ∘ Subtype.val,h.continuous.comp continuous_subtype_val⟩

variable (W : Window C ε)

def guard (w : WeakClosed.Field X) (x : HChartSpace d) : Two (HChartSpace d) :=
  W.cut x • raw C w x

lemma guard_cont : Continuous (uncurry (guard W)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t.2 ∈ tsupport W.cut
  · exact (W.sc.continuous.comp continuous_snd).continuousAt.smul
      ((raw_cont C).continuousAt
        ((isOpen_univ.prod C.hol.1).mem_nhds ⟨mem_univ _,W.inside ht⟩))
  · have z : uncurry (guard W) =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport W.cut).isOpen_compl.mem_nhds ht)] with u hu
      change W.cut u.2 • raw C u.1 u.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hu]
      exact zero_smul ℝ (raw C u.1 u.2)
    exact continuousAt_const.congr z.symm

lemma guard_one (w : WeakClosed.Field X) : Continuous (guard W w) :=
  (guard_cont W).comp (continuous_const.prodMk continuous_id)

lemma guard_eq {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    guard W (restrictX X a s) = fun x => W.cut x • back C.P a x := by
  funext x
  unfold guard
  by_cases h : x ∈ tsupport W.cut
  · unfold raw back
    rw [at_mem _ (C.map_mem (W.inside h)).1]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport h]
    exact (zero_smul ℝ (raw C (restrictX X a s) x)).trans (zero_smul ℝ (back C.P a x)).symm

lemma guard_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (guard W (restrictX X a s)) := by
  rw [guard_eq W s]
  exact W.sc.smul (back_smooth C.sm s)

omit [CompactSpace ↥X] in
lemma inside_ball {y : HSpace n} (m : y ∈ X ∩ tsupport W.χ)
    {x} (h : x ∈ closedBall (C.Q y) ε) : x ∈ C.U := by
  apply W.inside
  apply subset_tsupport W.cut
  exact show W.cut x ≠ 0 by rw [(W.fill y m x h).self_of_nhds]; exact one_ne_zero

lemma guard_near {y : HSpace n} (m : y ∈ X ∩ tsupport W.χ)
    {x} (h : x ∈ closedBall (C.Q y) ε)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    guard W (restrictX X a s) =ᶠ[𝓝 x] back C.P a := by
  rw [guard_eq W s]
  filter_upwards [W.fill y m x h] with u hu
  rw [hu,one_smul]

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {W A K F G : Type} [TopologicalSpace W] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma joint_integral {f : W → K → F} (c : Continuous (uncurry f)) (μ : Measure K)
    [IsFiniteMeasure μ] : Continuous (fun y => ∫ t, f y t ∂μ) := by
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f:=f) (k:=univ) isCompact_univ c.continuousOn
    (by intro _ _ _ he; exact (he (mem_univ _)).elim)

lemma on_compact [MeasureSpace A] [BorelSpace A]
    [IsFiniteMeasureOnCompacts (volume : Measure A)] [FiniteDimensional ℝ A] [CompleteSpace F]
    {T : Set A} (k : IsCompact T) {f : A × G → F} (s : ContDiff ℝ ∞ f)
    {a : A → G} (c : Continuous a)
    (z : ∀ x y, y ∉ T → f (x,a y) = 0) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (x,a y)) := by
  let μ := (volume : Measure A).comap (Subtype.val : ↥T → A)
  letI : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe k.measurableSet).comap_apply]
    apply lt_of_le_of_lt _ (k.measure_lt_top (μ:=volume))
    apply measure_mono
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp k
  have e : (fun x => ∫ y, f (x,a y)) =
      (fun x => ∫ y : ↥T, f (x,a y.val) ∂μ) := by
    funext x
    unfold μ
    rw [integral_subtype_comap k.measurableSet (fun y => f (x,a y))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (z x)).symm
  rw [e]
  exact param_smooth s (c.comp continuous_subtype_val) μ

lemma kernel_smooth [MeasureSpace A] [BorelSpace A]
    [IsFiniteMeasureOnCompacts (volume : Measure A)] [FiniteDimensional ℝ A] [CompleteSpace F]
    {g : A → F} (c : Continuous g) (k : HasCompactSupport g)
    {f : A → ℝ} (s : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (y-x) • g y) := by
  let h := fun q : A × (A × F) => f (q.2.1-q.1) • q.2.2
  have dh : ContDiff ℝ ∞ h :=
    (s.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_fst)).smul
      (contDiff_snd.comp contDiff_snd)
  refine on_compact (T:=tsupport g) k dh (continuous_id.prodMk c) ?_
  intro x y hy
  change f (y-x) • g y = 0
  rw [image_eq_zero_of_notMem_tsupport hy,smul_zero]

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section


variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def integrated (μ : Measure K) [IsFiniteMeasure μ] (L : K → E →L[ℂ] F)
    (c : Continuous (fun p : E × K => L p.2 p.1)) : E →L[ℂ] F where
  toFun w := ∫ u, L u w ∂μ
  map_add' w v := by
    simp_rw [map_add]
    have a (x : E) : Continuous (fun u => L u x) :=
      c.comp (continuous_const.prodMk continuous_id)
    exact integral_add (integrable_compact (a w)) (integrable_compact (a v))
  map_smul' z w := by
    simp_rw [map_smul]
    exact integral_smul z _
  cont := joint_integral (f:=fun w u => L u w) c μ

variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}

variable (W : Window C ε)
def readAt (x : HChartSpace d) : WeakClosed.Field X →L[ℂ] Two (HChartSpace d) where
  toFun w := guard W w x
  map_add' w v := by
    by_cases m : x ∈ tsupport W.cut
    · have h := (C.map_mem (W.inside m)).1
      have e : raw C (w+v) x = raw C w x + raw C v x := by
        unfold raw back
        rw [at_mem (w+v) h,at_mem w h,at_mem v h]
        rfl
      unfold guard
      rw [e]
      exact smul_add (W.cut x) (raw C w x) (raw C v x)
    · simp only [guard,image_eq_zero_of_notMem_tsupport m]
      exact (zero_smul ℝ (raw C (w+v) x)).trans ((zero_add _).symm.trans
        (congrArg₂ (· + ·) (zero_smul ℝ (raw C w x)).symm (zero_smul ℝ (raw C v x)).symm))
  map_smul' z w := by
    by_cases m : x ∈ tsupport W.cut
    · have h := (C.map_mem (W.inside m)).1
      change W.cut x • raw C (z • w) x = z • W.cut x • raw C w x
      rw [smul_comm z]
      congr 1
      unfold raw back
      rw [at_mem _ h,at_mem w h]
      rfl
    · change W.cut x • raw C (z • w) x = z • W.cut x • raw C w x
      rw [image_eq_zero_of_notMem_tsupport m]
      exact (zero_smul ℝ (raw C (z • w) x)).trans
        ((smul_zero z).symm.trans (congrArg (z • ·) (zero_smul ℝ (raw C w x)).symm))
  cont := (guard_cont W).comp (continuous_id.prodMk continuous_const)


end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}

variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

lemma reading {Y : Type} [TopologicalSpace Y] {x : Y → HChartSpace d}
    {v : Y → WeakClosed.Field X} (cx : Continuous x) (cv : Continuous v) :
    Continuous (fun z => readAt W (x z) (v z)) := by
  change Continuous (fun z => guard W (v z) (x z))
  exact (guard_cont W).comp (cv.prodMk cx)

lemma symbol_read {Y : Type} [TopologicalSpace Y] {x : Y → HChartSpace d}
    {v : Y → WeakClosed.Field X} {t : Y → Tube (HChartSpace d) ε}
    (cx : Continuous x) (cv : Continuous v) (ct : Continuous t) :
    Continuous (fun z => symbol (t z) (readAt W (x z+shift (t z)) (v z))) := by
  exact (symbol_cont.comp ct).clm_apply (reading W (cx.add (shift_cont.comp ct)) cv)

def avg (x : HChartSpace d) : WeakClosed.Field X →L[ℂ] Two (HChartSpace d) := by
  let L : BallK (HChartSpace d) ε → WeakClosed.Field X →L[ℂ] Two (HChartSpace d) :=
    fun h => readAt W (x+h.val)
  have c : Continuous (fun p : WeakClosed.Field X × BallK (HChartSpace d) ε => L p.2 p.1) := by
    exact reading W (x:=fun p : WeakClosed.Field X × BallK (HChartSpace d) ε => x+p.2.val)
      (v:=Prod.fst) (continuous_const.add (continuous_subtype_val.comp continuous_snd)) continuous_fst
  exact integrated (E:=WeakClosed.Field X) (F:=Two (HChartSpace d))
    (K:=BallK (HChartSpace d) ε) ρ.measure L c

def move (x : HChartSpace d) : WeakClosed.Field X →L[ℂ] OneF (HChartSpace d) := by
  let L : Tube (HChartSpace d) ε → WeakClosed.Field X →L[ℂ] OneF (HChartSpace d) :=
    fun h => (symbol h).comp (readAt W (x+shift h))
  have c : Continuous (fun p : WeakClosed.Field X × Tube (HChartSpace d) ε => L p.2 p.1) := by
    exact symbol_read W (Y:=WeakClosed.Field X × Tube (HChartSpace d) ε)
      (x:=fun _ => x) (t:=Prod.snd) (v:=Prod.fst)
      continuous_const continuous_fst continuous_snd
  exact integrated (E:=WeakClosed.Field X) (F:=OneF (HChartSpace d))
    (K:=Tube (HChartSpace d) ε) (tube ρ) L c

lemma avg_eq (w : WeakClosed.Field X) (x : HChartSpace d) :
    avg W ρ x w = convolve ρ (guard W w) x := by
  rw [convolve_eq]
  exact ρ.formula (fun h => guard W w (x+h))

lemma move_eq (w : WeakClosed.Field X) :
    (fun x => move W ρ x w) = lower ρ.measure Subtype.val (guard W w) :=
  by
    rw [← transport_eq ρ _ (guard_one W w)]
    rfl

lemma avg_cont : Continuous (fun r : WeakClosed.Field X × HChartSpace d => avg W ρ r.2 r.1) := by
  refine joint_integral
    (f:=fun (r : WeakClosed.Field X × HChartSpace d) (h : BallK (HChartSpace d) ε) =>
      guard W r.1 (r.2+h.val)) ?_ ρ.measure
  exact reading W ((continuous_snd.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
    (continuous_fst.comp continuous_fst)

lemma move_cont : Continuous (fun r : WeakClosed.Field X × HChartSpace d => move W ρ r.2 r.1) := by
  refine joint_integral
    (f:=fun (r : WeakClosed.Field X × HChartSpace d) (h : Tube (HChartSpace d) ε) =>
      symbol h (guard W r.1 (r.2+shift h))) ?_ (tube ρ)
  exact symbol_read W (continuous_snd.comp continuous_fst)
    (continuous_fst.comp continuous_fst) continuous_snd

lemma avg_sm (w : WeakClosed.Field X) :
    ContDiff ℝ ∞ (fun x => avg W ρ x w) := by
  simp_rw [avg_eq]
  exact kernel_smooth (guard_one W w) (W.cp.smul_right (f':=raw C w)) ρ.sm

lemma move_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => move W ρ x (restrictX X a s)) := by
  rw [move_eq]
  exact smooth_lower (guard_sm W s) continuous_subtype_val ρ.measure

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

def bright (y : HSpace n) : Two (HChartSpace d) →L[ℂ] Two (HSpace n) :=
  W.χ y • lift 2 C.Q y

def rim (y : HSpace n) : OneF (HChartSpace d) →L[ℂ] Two (HSpace n) :=
  (wedge (fderiv ℝ W.χ y)).comp (lift 1 C.Q y)

lemma bright_sm : ContDiff ℝ ∞ (bright W) :=
  by
    let : FiniteDimensional ℝ (Two (HChartSpace d)) := finite_forms 2
    let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
    apply columns
    intro b
    change ContDiff ℝ ∞ (fun y => W.χ y • lift 2 C.Q y b)
    exact W.sm.smul (back_smooth C.sq (a:=fun _ => b) contDiff_const)

lemma rim_sm : ContDiff ℝ ∞ (rim W) := by
  let : FiniteDimensional ℝ (OneF (HChartSpace d)) := finite_forms 1
  let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
  apply columns
  intro b
  change ContDiff ℝ ∞ (fun y => wedge (fderiv ℝ W.χ y) (lift 1 C.Q y b))
  exact LocalSmoothing.field_app (B:=fun y => wedge (fderiv ℝ W.χ y))
    (g:=fun y => lift 1 C.Q y b) (wedge_sm W.sm) (back_smooth C.sq (a:=fun _ => b) contDiff_const)

def gather (L : ↥X → WeakClosed.Field X →L[ℂ] Two (HSpace n))
    (h : Continuous (fun p : WeakClosed.Field X × ↥X => L p.2 p.1)) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X where
  toFun w := ⟨fun y => L y w,h.comp (continuous_const.prodMk continuous_id)⟩
  map_add' w v := ContinuousMap.ext fun y => map_add (L y) w v
  map_smul' z w := ContinuousMap.ext fun y => map_smul (L y) z w
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h

def combine {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (q : HSpace n → HChartSpace d) (cq : Continuous q)
    (L : HSpace n → F →L[ℂ] Two (HSpace n)) (s : Continuous L)
    (B : HChartSpace d → WeakClosed.Field X →L[ℂ] F)
    (c : Continuous (fun p : WeakClosed.Field X × HChartSpace d => B p.2 p.1)) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X := by
  let M : ↥X → WeakClosed.Field X →L[ℂ] Two (HSpace n) :=
    fun y => (L y.val).comp (B (q y.val))
  have ct : Continuous (fun p : WeakClosed.Field X × ↥X => M p.2 p.1) := by
    have a : Continuous (fun p : WeakClosed.Field X × ↥X => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have b : Continuous (fun p : WeakClosed.Field X × ↥X => B (q p.2.val) p.1) :=
      c.comp (continuous_fst.prodMk (cq.comp a))
    exact (s.comp a).clm_apply b
  exact gather M ct

def smoothing : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  combine C.Q C.sq.continuous (bright W) (bright_sm W).continuous (avg W ρ) (avg_cont W ρ)

def edge : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  combine C.Q C.sq.continuous (rim W) (rim_sm W).continuous (move W ρ) (move_cont W ρ)

def multiply (χ : HSpace n → ℝ) (s : Continuous χ) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  gather (fun y => χ y • ContinuousMap.evalCLM ℂ y)
    (((s.comp continuous_subtype_val).comp continuous_snd).smul continuous_eval)

def remainder : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  (ContinuousLinearMap.id ℂ _ - multiply W.χ W.sm.continuous) + edge W ρ

def patch : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  smoothing W ρ + remainder W ρ

lemma patch_apply (w : WeakClosed.Field X) (y : ↥X) :
    patch W ρ w y = bright W y (avg W ρ (C.Q y) w) +
      ((w y - W.χ y • w y) + rim W y (move W ρ (C.Q y) w)) := rfl

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

lemma valid_germ {f g : AmbientForm A 2} {x : A}
    (s : f =ᶠ[𝓝 x] g) (h : valid g x) : valid f x := by
  intro R hr a b c
  have e (u v : A) : four (post R ∘ f) u v =ᶠ[𝓝 x] four (post R ∘ g) u v := by
    filter_upwards [s] with y hy
    simp only [four,coeff,Function.comp_apply,hy]
  unfold anti
  rw [(e b c).fderiv_eq,(e a c).fderiv_eq,(e a b).fderiv_eq]
  exact h R hr a b c

lemma fixed_smul {b : Two A} (h : fixed b) (t : ℝ) : fixed (t • b) := by
  intro v w
  exact congrArg (t • ·) (h v w)

lemma fixed_add {b c : Two A} (h : fixed b) (k : fixed c) : fixed (b+c) := by
  intro v w
  exact congrArg₂ (· + ·) (h v w) (k v w)

lemma fixed_sub {b c : Two A} (h : fixed b) (k : fixed c) : fixed (b-c) := by
  intro v w
  exact congrArg₂ (· - ·) (h v w) (k v w)

lemma fixed_null : fixed (0 : Two A) := fun _ _ => rfl

variable {n d : ℕ} {X : Set (HSpace n)}
    {C : Chart X d} {ε : ℝ}

variable {V : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HChartSpace d}

lemma from_chart (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) {b : Two (HChartSpace d)} (hb : fixed b) :
    fixed (lift 2 (plot g) x (lift 2 C.Q (plot g x) b)) := by
  let f := C.Q ∘ plot g
  have df : DifferentiableAt ℂ f x := transition C h hx hit
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have e (v : HChartSpace d) :
      fderiv ℝ C.Q (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℂ f x v := by
    have q := fderiv_comp x (C.sq.differentiable (by simp) _) dp
    exact DFunLike.congr_fun (q.symm.trans (df.hasFDerivAt.restrictScalars ℝ).fderiv) v
  intro v w
  change (b.compContinuousLinearMap (fderiv ℝ C.Q (plot g x))).compContinuousLinearMap
    (fderiv ℝ (plot g) x) _ = (b.compContinuousLinearMap (fderiv ℝ C.Q (plot g x))).compContinuousLinearMap
    (fderiv ℝ (plot g) x) _
  simp only [pair_eq,e,map_smul]
  exact hb _ _

lemma cancel_chart (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (a : AmbientForm (HSpace n) 2) :
    lift 2 (plot g) x (lift 2 C.Q (plot g x) (back C.P a (C.Q (plot g x)))) =
      back (plot g) a x := by
  have m : plot g x ∈ X := (h.2.2 x hx).2
  apply ContinuousAlternatingMap.ext
  intro v
  change a (C.P (C.Q (plot g x))) (fun i => direct C (plot g x)
    (fderiv ℝ (plot g) x (v i))) = a (plot g x) (fun i => fderiv ℝ (plot g) x (v i))
  rw [(C.right _ ⟨m,hit⟩).2]
  simp_rw [direct_id C h hx hit]

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

variable {I : Submodule ℂ (WeakClosed.Field X)}

lemma guarded_valid (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure)
    {y : HSpace n} (hy : y ∈ X ∩ tsupport W.χ)
    {x : HChartSpace d} (hx : x ∈ closedBall (C.Q y) ε) :
    valid (guard W (restrictX X a s)) x := by
  refine valid_germ (guard_near W hy hx s) ?_
  intro R _
  rcases h with h|h
  · exact chart_closed s h C R x (inside_ball W hy hx)
  · exact closed_limit hi s h C R x (inside_ball W hy hx)

omit [CompactSpace ↥X] in
lemma guarded_mixed {w : WeakClosed.Field X} (h : mixed w d) (x : HChartSpace d) :
    fixed (guard W w x) := by
  by_cases m : x ∈ tsupport W.cut
  · apply fixed_smul
    unfold raw
    rw [back_eq _ (C.agrees (W.inside m))]
    exact h _ _ C.hol _ (W.inside m)
  · have e : guard W w x = 0 := by
      rw [guard,image_eq_zero_of_notMem_tsupport m]
      exact zero_smul ℝ (raw C w x)
    rw [e]
    exact fixed_null

lemma mixed_part {w : WeakClosed.Field X} (h : mixed w d) (x : HChartSpace d) :
    transport ρ (guard W w) x = 0 := by
  rw [transport]
  have e : (fun u : Tube (HChartSpace d) ε => symbol u (guard W w (x+shift u))) = 0 := by
    funext u
    change tau⁻¹ • hom u.1.val (turn u.2.2.val) (guard W w (x+shift u)) =
      (0 : OneF (HChartSpace d))
    rw [h_zero _ (guarded_mixed W h _)]
    apply ContinuousAlternatingMap.ext
    intro v
    change tau⁻¹ • (0 : ℂ) = 0
    simp
  rw [e]; exact integral_zero (Tube (HChartSpace d) ε) (OneF (HChartSpace d))

lemma mixed_mem (hi : correction X d I) {w : WeakClosed.Field X}
    (h : mixed w d) : w ∈ I := by
  refine (hi w).mpr ⟨0,contDiff_const,?_⟩
  intro V g liftg u hu
  have e : extDeriv (0 : AmbientForm (HSpace n) 1) = 0 := by
    funext y
    rw [extDeriv, fderiv_zero, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ (HSpace n) ℂ)
  rw [e,show back (plot g) (0 : AmbientForm (HSpace n) 2) u = 0 from rfl,sub_zero]
  exact h V g liftg u hu

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


def primitiveField (w : WeakClosed.Field X) : AmbientForm (HSpace n) 1 :=
  fun y => W.χ y • back C.Q (fun x => move W ρ x w) y

lemma primitiveField_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (primitiveField W ρ (restrictX X a s)) :=
  W.sm.smul (back_smooth C.sq (move_sm W ρ s))

lemma d_primitiveField (w : WeakClosed.Field X)
    (s : ContDiff ℝ ∞ (fun x => move W ρ x w)) (y : HSpace n) :
    extDeriv (primitiveField W ρ w) y =
      W.χ y • lift 2 C.Q y (extDeriv (fun x => move W ρ x w) (C.Q y))
      + rim W y (move W ρ (C.Q y) w) := by
  unfold primitiveField
  rw [product_rule W.sm (back_smooth C.sq s)]
  have q : extDeriv (back C.Q (fun x => move W ρ x w)) y =
      back C.Q (extDeriv (fun x => move W ρ x w)) y :=
    extDeriv_pullback (s.differentiable (by simp) _) (contDiff_infty.mp C.sq 2).contDiffAt (by simp)
  rw [q]
  rfl

lemma algebra_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (a b c f : E) :
    t • a + ((b-t • b)+c)-b-(t • f+c) = t • (a-b-f) := by
  rw [smul_sub, smul_sub]
  abel

lemma subtract_rule (w : WeakClosed.Field X)
    (s : ContDiff ℝ ∞ (fun x => move W ρ x w)) (y : ↥X) :
    (patch W ρ w - w) y - extDeriv (primitiveField W ρ w) y =
      W.χ y • (lift 2 C.Q y (avg W ρ (C.Q y) w) - w y -
        lift 2 C.Q y (extDeriv (fun x => move W ρ x w) (C.Q y))) := by
  rw [ContinuousMap.sub_apply,patch_apply,d_primitiveField W ρ w s]
  exact algebra_rule (W.χ y) (lift 2 C.Q y (avg W ρ (C.Q y) w)) (w y)
    (rim W y (move W ρ (C.Q y) w)) (lift 2 C.Q y (extDeriv (fun x => move W ρ x w) (C.Q y)))

variable {I : Submodule ℂ (WeakClosed.Field X)}
lemma chart_correction (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure)
    {y : HSpace n} (hy : y ∈ X ∩ tsupport W.χ) :
    let w := restrictX X a s
    fixed (avg W ρ (C.Q y) w - back C.P a (C.Q y) -
      extDeriv (fun x => move W ρ x w) (C.Q y)) := by
  dsimp only
  rw [avg_eq,move_eq]
  have r := constant_correction ρ _ (guard_sm W s) (C.Q y)
    (fun x m => guarded_valid W hi s h hy m)
  have e := (guard_near W hy (mem_closedBall_self W.pos.le) s).self_of_nhds
  rw [e] at r
  exact r

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


lemma avg_fixed {w : WeakClosed.Field X} (h : mixed w d) (x : HChartSpace d) :
    fixed (avg W ρ x w) := by
  let f := fun t : BallK (HChartSpace d) ε => guard W w (x+t.val)
  have c : Continuous f := (guard_one W w).comp (continuous_const.add continuous_subtype_val)
  have e : avg W ρ x w = ∫ t, f t ∂ρ.measure := by
    rw [avg_eq,convolve_eq]
    exact (ρ.formula (fun z => guard W w (x+z))).symm
  rw [e]
  exact fixed_int c (fun t => guarded_mixed W h _) ρ.measure

lemma lift_smul {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → A) (x : E) (r : ℝ) (b : Two A) :
    lift 2 f x (r • b) = r • lift 2 f x b := rfl

lemma plot_at {V : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    (h : HolLiftInto X V g) {x : HChartSpace d} (hx : x ∈ V) (w : WeakClosed.Field X) :
    back (plot g) (extend w) x = lift 2 (plot g) x (w ⟨plot g x,(h.2.2 x hx).2⟩) := by
  unfold back
  rw [at_mem _ (show plot g x ∈ X from (h.2.2 x hx).2)]
  rfl

lemma patch_mixed {w : WeakClosed.Field X} (h : mixed w d) : mixed (patch W ρ w) d := by
  intro V g hg x hx
  let y : ↥X := ⟨plot g x,(hg.2.2 x hx).2⟩
  have a := h _ _ hg x hx
  rw [plot_at hg hx] at a
  have zero : move W ρ (C.Q y) w = 0 := by
    have e := congrFun (move_eq W ρ w) (C.Q y)
    rw [← transport_eq ρ _ (guard_one W w)] at e
    exact e.trans (mixed_part W ρ h _)
  rw [plot_at hg hx]
  change fixed (lift 2 (plot g) x (patch W ρ w y))
  rw [patch_apply,zero,map_zero,add_zero,map_add,map_sub,lift_smul]
  refine fixed_add ?_ (fixed_sub a (fixed_smul a _))
  change fixed (lift 2 (plot g) x (W.χ y • lift 2 C.Q y (avg W ρ (C.Q y) w)))
  rw [lift_smul]
  by_cases t : y.val ∈ tsupport W.χ
  · exact fixed_smul (from_chart C hg hx (W.sub t) (avg_fixed W ρ h _)) _
  · rw [image_eq_zero_of_notMem_tsupport t]
    intro v u
    change (0:ℝ) • (_ : ℂ) = (0:ℝ) • (_ : ℂ)
    simp

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

variable {I : Submodule ℂ (WeakClosed.Field X)}

theorem difference (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure) :
    let w := restrictX X a s
    patch W ρ w - w ∈ I := by
  let w := restrictX X a s
  change patch W ρ w - w ∈ I
  refine (hi _).mpr ⟨primitiveField W ρ w,primitiveField_sm W ρ s,?_⟩
  intro V g hg x hx
  let y : ↥X := ⟨plot g x,(hg.2.2 x hx).2⟩
  rw [plot_at hg hx]
  change fixed (lift 2 (plot g) x ((patch W ρ w - w) y -
    extDeriv (primitiveField W ρ w) y))
  rw [subtract_rule W ρ w (move_sm W ρ s),lift_smul]
  by_cases t : y.val ∈ tsupport W.χ
  · apply fixed_smul
    have r := from_chart C hg hx (W.sub t)
      (chart_correction W ρ hi s h (y:=plot g x) ⟨y.2,t⟩)
    simp only [map_sub] at r ⊢
    rw [cancel_chart C hg hx (W.sub t)] at r
    exact r
  · rw [image_eq_zero_of_notMem_tsupport t]
    intro v u
    change (0:ℝ) • (_ : ℂ) = (0:ℝ) • (_ : ℂ)
    simp

theorem correct (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure) :
    let w := restrictX X a s
    w - patch W ρ w ∈ I := by
  simpa only [neg_sub] using I.neg_mem (difference W ρ hi s h)

theorem preserves (hi : correction X d I)
    {w : WeakClosed.Field X} (h : w ∈ I) : patch W ρ w ∈ I := by
  obtain ⟨a,sa,m⟩ := (hi w).mp h
  let b := restrictX X (extDeriv a) (ext_sm sa)
  have r : mixed (w-b) d := by
    intro V g hg x hx
    rw [plot_at hg hx]
    have q := m _ _ hg x hx
    rw [plot_at hg hx] at q
    exact q
  have br : b ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem h (mixed_mem hi r)
  have q : patch W ρ b - b ∈ I := by
    apply difference W ρ hi (ext_sm sa)
    left
    intro y _
    rw [extDeriv_extDeriv (contDiff_infty.mp sa 2) (by simp),Pi.zero_apply]
  have p : patch W ρ b ∈ I := by
    simpa only [sub_add_cancel] using I.add_mem q br
  have e := mixed_mem hi (patch_mixed W ρ r)
  rw [map_sub] at e
  simpa only [sub_add_cancel] using I.add_mem e p

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def core (f : E → ℝ) : Set E := interior {x | f x = 1}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma flat_one {f : E → ℝ} {x : E} (h : x ∈ core f) :
    f =ᶠ[𝓝 x] fun _ => 1 := mem_interior_iff_mem_nhds.mp h

omit [FiniteDimensional ℝ E] in
lemma flat_d {f : E → ℝ} {x : E} (h : x ∈ core f) :
    fderiv ℝ f x = 0 := by
  rw [(flat_one h).fderiv_eq, fderiv_fun_const,Pi.zero_apply]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma in_supp {f : E → ℝ} {x : E} (h : x ∈ core f) : x ∈ tsupport f :=
  subset_tsupport f (show f x ≠ 0 from (flat_one h).self_of_nhds.trans_ne one_ne_zero)

lemma cutoff {K U : Set E} (k : IsCompact K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ K ⊆ core f := by
  obtain ⟨T,t,kt,ct⟩ := exists_isOpen_superset_and_isCompact_closure k
  obtain ⟨V,v,kv,uv⟩ := k.exists_isOpen_closure_subset
    ((o.inter t).mem_nhdsSet.mpr (subset_inter m kt))
  obtain ⟨B,b,kb,bv⟩ := k.exists_isOpen_closure_subset (v.mem_nhdsSet.mpr kv)
  obtain ⟨f,s,_,e,a⟩ := exists_contMDiff_support_eq_eq_one_iff (n:=⊤)
    𝓘(ℝ,E) v isClosed_closure bv
  have p : tsupport f = closure V := congrArg closure e
  refine ⟨f,s.contDiff,?_,p.subset.trans (uv.trans inter_subset_left),?_⟩
  · change IsCompact (tsupport f)
    rw [p]
    exact ct.of_isClosed_subset isClosed_closure
      ((uv.trans inter_subset_right).trans subset_closure)
  · apply kb.trans
    exact interior_maximal (fun x hx => (a x).mp (subset_closure hx)) b

lemma cutoffX {X : Set E} [CompactSpace ↥X] {K U : Set ↥X}
    (k : IsClosed K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Subtype.val ⁻¹' tsupport f ⊆ U ∧ K ⊆ Subtype.val ⁻¹' core f := by
  obtain ⟨A,oA,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨f,s,c,t,d⟩ := cutoff (k.isCompact.image continuous_subtype_val)
    oA (image_subset_iff.mpr m)
  exact ⟨f,s,c,preimage_mono t,image_subset_iff.mp d⟩

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {A K U O B : Set Y}

lemma radii (ha : IsClosed A) (hk : IsClosed K) (ho : IsOpen O)
    (hb : IsOpen B) (ak : A ⊆ B) (ko : K ⊆ O) (bu : B ⊆ U) :
    ∃ (V : Set Y) (δ : ℝ), IsOpen V ∧ A ∪ K ⊆ V ∧ 0 < δ ∧
      (∀ y ∈ V, ∀ z, dist z y < δ → y ∈ O ∨ z ∈ B) ∧
      (∀ y ∈ V, ∀ z, dist z y < δ → z ∈ O ∨ z ∈ U) := by
  have k := (ha.union hk).isCompact
  have e : A ∪ K ⊆ O ∪ B := union_subset (ak.trans subset_union_right) (ko.trans subset_union_left)
  obtain ⟨V,v,inside,a⟩ := k.exists_isOpen_closure_subset ((ho.union hb).mem_nhdsSet.mpr e)
  have c : IsCompact (closure V \ O) :=
    (isClosed_closure.inter ho.isClosed_compl).isCompact
  have p : closure V \ O ⊆ B := fun _ h => (a h.1).resolve_left h.2
  obtain ⟨r,pr,b⟩ := c.exists_thickening_subset_open hb p
  obtain ⟨s,ps,q⟩ := isClosed_closure.isCompact.exists_thickening_subset_open (ho.union hb) a
  refine ⟨V,min r s,v,inside,lt_min pr ps,?_,?_⟩
  · intro y hy z hz
    by_cases h : y ∈ O
    · exact Or.inl h
    exact Or.inr (b (mem_thickening_iff.mpr ⟨y,⟨subset_closure hy,h⟩,(lt_min_iff.mp hz).1⟩))
  · intro y hy z hz
    exact (q (mem_thickening_iff.mpr ⟨y,subset_closure hy,(lt_min_iff.mp hz).2⟩)).imp_right
      (fun h => bu h)

omit [CompactSpace Y] in
lemma small_nbhd {y : Y} (o : IsOpen O) (hy : y ∈ O) :
    ∃ K : Set Y, IsClosed K ∧ y ∈ interior K ∧ K ⊆ O := by
  obtain ⟨r,h,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hy)
  exact ⟨closedBall y r,isClosed_closedBall,mem_interior_iff_mem_nhds.mpr
    (closedBall_mem_nhds y h),sub⟩

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}


def Speed (W : Window C ε) (δ : ℝ) : Prop :=
  ∀ y ∈ X ∩ tsupport W.χ, ∀ u ∈ closedBall (C.Q y) ε, dist (C.P u) y < δ

theorem choose_window {χ : HSpace n → ℝ} (s : ContDiff ℝ ∞ χ)
    (h : tsupport χ ⊆ C.V) {J : Set (HChartSpace d)}
    (o : IsOpen J) (inU : J ⊆ C.U) (t : tsupport χ ⊆ C.Q ⁻¹' J)
    {δ : ℝ} (pδ : 0 < δ) :
    ∃ (ε : ℝ) (W : Window C ε), W.χ = χ ∧ tsupport W.cut ⊆ J ∧ Speed W δ := by
  let K := C.Q '' (X ∩ tsupport χ)
  have cx : IsCompact X := isCompact_iff_compactSpace.mpr inferInstance
  have ck : IsCompact K := (cx.inter_right (isClosed_tsupport χ)).image C.sq.continuous
  have sub : K ⊆ J := image_subset_iff.mpr (fun _ m => t m.2)
  obtain ⟨f,sm,cs,sj,one⟩ := cutoff ck o sub
  obtain ⟨a,pa,sa⟩ := ck.exists_thickening_subset_open (s:=K)
    (show IsOpen (core f) from isOpen_interior) one
  have com : IsCompact (tsupport f) := cs
  have u := com.uniformContinuousOn_of_continuous C.sm.continuous.continuousOn
  obtain ⟨b,pb,r⟩ := Metric.uniformContinuousOn_iff.mp u δ pδ
  let ε := (min a b) / 2
  have pe : 0 < ε := half_pos (lt_min pa pb)
  have e : ε < min a b := half_lt_self (lt_min pa pb)
  have inc (y) (m : y ∈ X ∩ tsupport χ) (x) (p : x ∈ closedBall (C.Q y) ε) :
      x ∈ core f :=
    sa (mem_thickening_iff.mpr ⟨C.Q y,mem_image_of_mem _ m,
      lt_of_le_of_lt (mem_closedBall.mp p) (lt_min_iff.mp e).1⟩)
  let W : Window C ε := ⟨pe,χ,s,h,f,sm,sj.trans inU,cs,
    fun y m x p => flat_one (inc y m x p)⟩
  refine ⟨ε,W,rfl,sj,?_⟩
  intro y m x hx
  have a1 : x ∈ tsupport f := in_supp (inc y m x hx)
  have b1 : C.Q y ∈ tsupport f := in_supp (one (mem_image_of_mem _ m))
  have q := r x a1 _ b1 (lt_of_le_of_lt (mem_closedBall.mp hx) (lt_min_iff.mp e).2)
  rw [(C.right y ⟨m.1,h m.2⟩).2] at q
  exact q

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}


structure Control (W : Window C ε) (U V : Set ↥X) where
  η : HSpace n → ℝ
  sm : ContDiff ℝ ∞ η
  sub : Subtype.val ⁻¹' tsupport η ⊆ U
  δ : ℝ
  pos : 0 < δ
  bound : Speed W δ
  forward : ∀ y ∈ V, ∀ z : ↥X, dist z y < δ → y.val ∈ core W.χ ∨ η z.val = 1
  backward : ∀ y ∈ V, ∀ z : ↥X, dist z y < δ → z.val ∈ core W.χ ∨ z ∈ U

theorem arrange (x : ↥X) (C : Chart X d) (m : x.val ∈ C.V)
    {J : Set (HChartSpace d)} (o : IsOpen J) (sub : J ⊆ C.U) (hit : C.Q x ∈ J) :
    ∃ K : Set ↥X, IsClosed K ∧ x ∈ interior K ∧
      ∀ A U : Set ↥X, IsClosed A → IsOpen U → A ⊆ U →
      ∃ (V : Set ↥X) (ε : ℝ) (W : Window C ε), IsOpen V ∧ A ∪ K ⊆ V ∧
        tsupport W.cut ⊆ J ∧ Nonempty (Control W U V) := by
  have p : ({x.val} : Set (HSpace n)) ⊆ C.V ∩ C.Q ⁻¹' J := singleton_subset_iff.mpr ⟨m,hit⟩
  obtain ⟨χ,s,_,t,c⟩ := cutoff isCompact_singleton (C.op.inter (o.preimage C.sq.continuous)) p
  let O := (Subtype.val : ↥X → HSpace n) ⁻¹' core χ
  have oo : IsOpen O := isOpen_interior.preimage continuous_subtype_val
  have xo : x ∈ O := c (mem_singleton _)
  obtain ⟨K,k,b,r⟩ := small_nbhd oo xo
  refine ⟨K,k,b,?_⟩
  intro A U a u e
  obtain ⟨η,sm,_,su,inB⟩ := cutoffX a u e
  let B := (Subtype.val : ↥X → HSpace n) ⁻¹' core η
  have ob : IsOpen B := isOpen_interior.preimage continuous_subtype_val
  have bu : B ⊆ U := fun _ h => su (in_supp h)
  obtain ⟨V,δ,v,ak,d0,f,g⟩ := radii a k oo ob inB r bu
  obtain ⟨ε,W,eq,hj,hb⟩ := choose_window (C:=C) s (t.trans inter_subset_left) o sub
    (t.trans inter_subset_right) d0
  refine ⟨V,ε,W,v,ak,hj,⟨η,sm,su,δ,d0,hb,?_,?_⟩⟩
  · intro y hy z hz
    rw [eq]
    exact (f y hy z hz).imp_right (fun m => (flat_one m).self_of_nhds)
  · intro y hy z hz
    rw [eq]
    exact g y hy z hz

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


omit [CompactSpace ↥X] in
lemma smul_zero_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) : a • (0 : Two E) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a • (0:ℂ) = 0
  simp

lemma remainder_apply (w : WeakClosed.Field X) (y : ↥X) :
    remainder W ρ w y = (w y - W.χ y • w y) + rim W y (move W ρ (C.Q y) w) := rfl

omit [CompactSpace ↥X] in
lemma rim_null {y : HSpace n} (z : fderiv ℝ W.χ y = 0) (b : OneF (HChartSpace d)) :
    rim W y b = 0 := by
  change wedge (fderiv ℝ W.χ y) (lift 1 C.Q y b) = 0
  rw [z,wedge_zero]

lemma core_null (w : WeakClosed.Field X) {y : ↥X} (m : y.val ∈ core W.χ) :
    remainder W ρ w y = 0 := by
  rw [remainder_apply,rim_null W (flat_d m),(flat_one m).self_of_nhds,one_smul,sub_self,add_zero]

lemma relocate {w : WeakClosed.Field X} {δ : ℝ} (speed : Speed W δ)
    {y : ↥X} (m : y.val ∈ tsupport W.χ)
    (z : ∀ t : ↥X, dist t y < δ → w t = 0) :
    move W ρ (C.Q y) w = 0 := by
  let f := fun u : Tube (HChartSpace d) ε =>
    symbol u (guard W w (C.Q y+shift u))
  have e : f = 0 := by
    funext u
    let x := C.Q y+shift u
    have dx : x ∈ closedBall (C.Q y) ε := by
      rw [mem_closedBall,dist_eq_norm,show x-C.Q y = shift u from add_sub_cancel_left _ _]
      exact shift_bound u
    have xu := inside_ball W ⟨y.2,m⟩ dx
    let v : ↥X := ⟨C.P x,(C.map_mem xu).1⟩
    have wv : w v = 0 := z v (speed _ ⟨y.2,m⟩ _ dx)
    have q : raw C w x = 0 := by
      unfold raw back
      rw [at_mem _ v.2,wv]
      rfl
    change symbol u (W.cut x • raw C w x) = 0
    rw [q,smul_zero_two,map_zero]
  have a : move W ρ (C.Q y) w = ∫ u, f u ∂tube ρ := rfl
  rw [a,e]
  exact integral_zero (Tube (HChartSpace d) ε) (OneF (HChartSpace d))

lemma small_range {w : WeakClosed.Field X} {δ : ℝ} (p : 0 < δ) (speed : Speed W δ)
    {y : ↥X} (z : ∀ t : ↥X, dist t y < δ → w t = 0) :
    remainder W ρ w y = 0 := by
  have wy := z y (by simpa using p)
  rw [remainder_apply,wy,smul_zero_two,sub_self,zero_add]
  by_cases m : y.val ∈ tsupport W.χ
  · rw [relocate W ρ speed m z,map_zero]
  exact rim_null W (fderiv_of_notMem_tsupport ℝ m) _

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

variable {U V : Set ↥X} (H : Control W U V)

def Control.mask {W : Window C ε} (H : Control W U V) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  multiply H.η H.sm.continuous

theorem forward_range (w : WeakClosed.Field X) (y : ↥X) (hy : y ∈ V) :
    remainder W ρ w y = remainder W ρ (H.mask w) y := by
  have e : remainder W ρ (w-H.mask w) y = 0 := by
    by_cases m : y.val ∈ core W.χ
    · exact core_null W ρ _ m
    refine small_range W ρ H.pos H.bound ?_
    intro z hz
    have one := (H.forward _ hy _ hz).resolve_left m
    change w z - H.η z • w z = 0
    rw [one,one_smul,sub_self]
  rw [map_sub,ContinuousMap.sub_apply,sub_eq_zero] at e
  exact e

include H in
theorem backward_range {w : WeakClosed.Field X} (h : ∀ y, y ∉ V → w y = 0) :
    ∀ y, y ∉ U → remainder W ρ w y = 0 := by
  intro y hy
  by_cases m : y.val ∈ core W.χ
  · exact core_null W ρ w m
  refine small_range W ρ H.pos H.bound ?_
  intro z hz
  apply h
  intro a
  exact hy ((H.backward z a y ((dist_comm y z).symm ▸ hz)).resolve_left m)

lemma smooth_output (w : WeakClosed.Field X) :
    ∃ a : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ a ∧ ∀ y : ↥X, smoothing W ρ w y = a y := by
  refine ⟨fun y => bright W y (avg W ρ (C.Q y) w),?_,fun _ => rfl⟩
  exact LocalSmoothing.field_app (bright_sm W) ((avg_sm W ρ w).comp C.sq)

lemma regular_remainder {w : WeakClosed.Field X} (s : ∃ a : AmbientForm (HSpace n) 2,
    ContDiff ℝ ∞ a ∧ ∀ y : ↥X, w y = a y) :
    ∃ b : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ b ∧ ∀ y : ↥X, remainder W ρ w y = b y := by
  obtain ⟨a,sa,e⟩ := s
  have q : w = restrictX X a sa := ContinuousMap.ext e
  subst w
  let f := fun y => move W ρ (C.Q y) (restrictX X a sa)
  have df : ContDiff ℝ ∞ f := (move_sm W ρ sa).comp C.sq
  refine ⟨fun y => (a y - W.χ y • a y) + rim W y (f y),?_,fun _ => rfl⟩
  exact (sa.sub (W.sm.smul sa)).add (LocalSmoothing.field_app (rim_sm W) df)

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {Y E F : Type} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def profile (T : E →L[ℂ] C(Y,F)) (y : Y) : E →L[ℂ] F :=
  (ContinuousMap.evalCLM ℂ y).comp T

def equi (T : E →L[ℂ] C(Y,F)) (U : Set Y) : Prop :=
  EquicontinuousOn (fun w : {w : E // ‖w‖ ≤ 1} => fun y => T w y) U

omit [CompactSpace Y] in
lemma cont_profile {T : E →L[ℂ] C(Y,F)} {U : Set Y} (u : IsOpen U)
    (h : equi T U) {x : Y} (m : x ∈ U) : ContinuousAt (profile T) x := by
  have eq : EquicontinuousAt (fun w : {w : E // ‖w‖ ≤ 1} => fun y => T w y) x := by
    intro R hR
    have e := h x m R hR
    rw [u.nhdsWithin_eq m] at e
    exact e
  apply Metric.tendsto_nhds.mpr
  intro δ p
  filter_upwards [Metric.equicontinuousAt_iff_right.mp eq (δ/2) (half_pos p)] with y hy
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos p).le ?_)
    (half_lt_self p)
  intro w hw
  have r : dist (T w x) (T w y) < δ / 2 := hy ⟨w,hw.le⟩
  rw [dist_eq_norm] at r
  exact r.le

omit [CompactSpace Y] in
lemma equi_profile {T : E →L[ℂ] C(Y,F)} (h : Continuous (profile T)) : equi T univ := by
  rw [equi,equicontinuousOn_univ]
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro δ p
  filter_upwards [Metric.tendsto_nhds.mp (h.continuousAt (x:=x)) δ p] with y hy
  intro w
  rw [dist_comm,dist_eq_norm] at hy
  rw [dist_eq_norm]
  have r := (profile T x - profile T y).le_opNorm w.val
  exact lt_of_le_of_lt (r.trans (mul_le_of_le_one_right (norm_nonneg _) w.2)) hy

lemma equi_image {T : E →L[ℂ] C(Y,F)} {S : Set C(Y,F)} (k : IsCompact S)
    (m : ∀ w, ‖w‖ ≤ 1 → T w ∈ S) : equi T univ := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp k
  let f : Y → C(↥S,F) := fun x => ⟨fun z => z.val x,
    continuous_eval.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have c : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  rw [equi,equicontinuousOn_univ]
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro δ p
  filter_upwards [Metric.tendsto_nhds.mp (c.continuousAt (x:=x)) δ p] with y hy
  intro w
  rw [dist_comm] at hy
  exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f:=f x) (g:=f y) ⟨T w,m _ w.2⟩) hy

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section


variable {K Y E F : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K]
    [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma kernel_cont (μ : Measure K) [IsFiniteMeasure μ] (B : E →L[ℂ] C(K,F))
    (L : Y → E →L[ℂ] F) (g : Y → C(K,ℝ)) (c : Continuous g)
    (r : ∀ y w, L y w = ∫ t, g y t • B w t ∂μ) :
    Continuous L := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := fun y => ‖g y - g x‖ * ‖B‖ * μ.real univ
  have ca : Continuous a :=
    ((c.sub continuous_const).norm.mul continuous_const).mul continuous_const
  have m : a x = 0 := by simp [a]
  apply Metric.tendsto_nhds.mpr
  intro δ p
  filter_upwards [ca.continuousAt.eventually (gt_mem_nhds (m.trans_lt p))] with y hy
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm ?_ ?_) hy
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) measureReal_nonneg
  intro w hw
  have h (z : Y) : Continuous (fun t => g z t • B w t) :=
    (g z).continuous.smul (B w).continuous
  rw [ContinuousLinearMap.sub_apply, r y, r x,
    ← integral_sub (integrable_compact (h y)) (integrable_compact (h x))]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with t
  rw [← sub_smul,norm_smul]
  have v : ‖B w t‖ ≤ ‖B‖ :=
    (ContinuousMap.norm_coe_le_norm (B w) t).trans (by simpa [hw] using B.le_opNorm w)
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm (g y-g x) t) v (norm_nonneg _) (norm_nonneg _)

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


def on_set (T : Set (HChartSpace d)) [CompactSpace ↥T] :
    WeakClosed.Field X →L[ℂ] C(↥T,Two (HChartSpace d)) where
  toFun w := ⟨fun t => guard W w t.val, (guard_one W w).comp continuous_subtype_val⟩
  map_add' w v := ContinuousMap.ext fun t => map_add (readAt W t.val) w v
  map_smul' z w := ContinuousMap.ext fun t => map_smul (readAt W t.val) z w
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (guard_cont W).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma cont_avg : Continuous (avg W ρ) := by
  let T := tsupport W.cut
  have k : IsCompact T := W.cp
  let : CompactSpace ↥T := isCompact_iff_compactSpace.mp k
  let μ := (volume : Measure (HChartSpace d)).comap (Subtype.val : ↥T → HChartSpace d)
  let : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe k.measurableSet).comap_apply]
    apply lt_of_le_of_lt _ (k.measure_lt_top (μ:=volume))
    apply measure_mono
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  let g : HChartSpace d → C(↥T,ℝ) := fun y =>
    ⟨fun t => ρ.f (t.val-y),ρ.sm.continuous.comp (continuous_subtype_val.sub continuous_const)⟩
  have c : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ρ.sm.continuous.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)
  refine kernel_cont (K:=↥T) (E:=WeakClosed.Field X) (F:=Two (HChartSpace d))
    (Y:=HChartSpace d) μ (on_set W T) (avg W ρ) g c ?_
  intro y w
  let f := fun t => ρ.f (t-y) • guard W w t
  rw [avg_eq,convolve]
  change (∫ t, f t) = ∫ t : ↥T, f t.val ∂μ
  unfold μ
  rw [integral_subtype_comap k.measurableSet f]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t m
  have z : guard W w t = 0 := by
    rw [guard,image_eq_zero_of_notMem_tsupport (show t ∉ tsupport W.cut from m)]
    exact zero_smul ℝ (raw C w t)
  unfold f
  rw [z]
  apply ContinuousAlternatingMap.ext
  intro v
  change ρ.f (t-y) • (0:ℂ) = 0
  simp

lemma cont_smoothing : Continuous (profile (E:=WeakClosed.Field X) (Y:=↥X) (F:=Two (HSpace n)) (smoothing W ρ)) := by
  let D : ↥X → WeakClosed.Field X →L[ℂ] Two (HSpace n) :=
    fun y => (bright W y).comp (avg W ρ (C.Q y))
  have c : Continuous D :=
    ((bright_sm W).continuous.comp continuous_subtype_val).clm_comp
      ((cont_avg W ρ).comp (C.sq.continuous.comp continuous_subtype_val))
  have e : profile (E:=WeakClosed.Field X) (Y:=↥X) (F:=Two (HSpace n)) (smoothing W ρ) = D :=
    funext fun _ => ContinuousLinearMap.ext fun _ => rfl
  rw [e]
  exact c

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}


abbrev Op {n : ℕ} (X : Set (HSpace n)) [CompactSpace ↥X] :=
  WeakClosed.Field X →L[ℂ] WeakClosed.Field X

abbrev prof (T : Op X) :=
  profile (Y:=↥X) (E:=WeakClosed.Field X) (F:=Two (HSpace n)) T

abbrev regular (U : Set ↥X) (T : Op X) :=
  (∀ w, ∃ a : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ a ∧ ∀ y ∈ U, T w y = a y) ∧
    equi (Y:=↥X) (E:=WeakClosed.Field X) (F:=Two (HSpace n)) T U

variable {U V : Set ↥X} {W : Window C ε} (H : Control W U V)

lemma mask_cont {T : Op X} (o : IsOpen U) (h : regular U T) :
    Continuous (prof (H.mask.comp T)) := by
  let G : ↥X → WeakClosed.Field X →L[ℂ] Two (HSpace n) := fun x =>
    (H.η x : ℂ) • prof T x
  have e : prof (H.mask.comp T) = G := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    apply ContinuousAlternatingMap.ext
    intro v
    change H.η y • T w y v = (H.η y : ℂ) * T w y v
    rw [Complex.real_smul]
  rw [e]
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases a : x.val ∈ tsupport H.η
  · have s : ContinuousAt (prof T) x :=
      cont_profile (Y:=↥X) (E:=WeakClosed.Field X) (F:=Two (HSpace n)) o h.2 (H.sub a)
    have r : Continuous (fun y : ↥X => (H.η y : ℂ)) :=
      Complex.continuous_ofReal.comp (H.sm.continuous.comp continuous_subtype_val)
    exact r.continuousAt.smul s
  · have z : G =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport H.η).isOpen_compl.mem_nhds a)] with y hy
      unfold G
      rw [image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,zero_smul]
    exact continuousAt_const.congr z.symm

lemma mask_sm {T : Op X} (h : regular U T) (w : WeakClosed.Field X) :
    ∃ a : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ a ∧
      ∀ y : ↥X, H.mask (T w) y = a y := by
  obtain ⟨a,sa,e⟩ := h.1 w
  refine ⟨fun y => H.η y • a y,H.sm.smul sa,?_⟩
  intro y
  change H.η y • T w y = H.η y • a y
  by_cases b : y.val ∈ tsupport H.η
  · rw [e y (H.sub b)]
  rw [image_eq_zero_of_notMem_tsupport b]
  exact (zero_smul ℝ (T w y)).trans (zero_smul ℝ (a y)).symm

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}


lemma cont_after (P T : Op X) (h : Continuous (prof T)) : Continuous (prof (P.comp T)) := by
  let : ProperSpace (Two (HSpace n)) := LocalSmoothing.proper_two
  have eq := equi_profile (Y:=↥X) (E:=WeakClosed.Field X) (F:=Two (HSpace n)) h
  have a : ∃ K : Set (WeakClosed.Field X), IsCompact K ∧
      ∀ w : WeakClosed.Field X, ‖w‖ ≤ 1 → T w ∈ K := by
    apply LocalSmoothing.ascoli (E:=WeakClosed.Field X) (X:=↥X) (F:=Two (HSpace n)) T
    exact eq
  obtain ⟨K,k,m⟩ := a
  have hk := k.image P.continuous
  have e := equi_image (Y:=↥X) (E:=WeakClosed.Field X) (F:=Two (HSpace n))
    (T:=P.comp T) hk (fun w hw => ⟨T w, m w hw, rfl⟩)
  exact continuous_iff_continuousAt.mpr (fun x =>
    cont_profile isOpen_univ e (mem_univ x))

lemma cont_before (P T : Op X) (h : Continuous (prof T)) : Continuous (prof (T.comp P)) := by
  let L := (ContinuousLinearMap.compL ℂ (WeakClosed.Field X) (WeakClosed.Field X)
    (Two (HSpace n))).flip P
  have r : Continuous (fun y => L (prof T y)) := L.continuous.comp h
  exact r

lemma reg_transfer {V : Set ↥X} (P T : Op X)
    (s : ∀ w, ∃ a : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ a ∧ ∀ y : ↥X, T w y = a y)
    (c : Continuous (prof T)) (h : ∀ w y, y ∈ V → P w y = T w y) : regular V P := by
  constructor
  · intro w
    obtain ⟨a,sa,e⟩ := s w
    exact ⟨a,sa,fun y m => (h w y m).trans (e y)⟩
  have eq := equi_profile (Y:=↥X) (E:=WeakClosed.Field X) (F:=Two (HSpace n)) c
  intro x hx R hr
  filter_upwards [(eq x (mem_univ _) R hr).filter_mono
    (show 𝓝[V] x ≤ 𝓝[univ] x from nhdsWithin_mono x (subset_univ _)),self_mem_nhdsWithin]
    with y hy my
  intro w
  change (P w x,P w y) ∈ R
  rw [h _ x hx,h _ y my]
  exact hy w

variable {U V : Set ↥X} (W : Window C ε) (ρ : Weight (HChartSpace d) ε) (H : Control W U V)

include H in
theorem forward (o : IsOpen U) (T : Op X) (h : regular U T) :
    regular V ((patch W ρ).comp T) := by
  let M := H.mask.comp T
  let S := (smoothing W ρ).comp T
  let R := (remainder W ρ).comp M
  have cS : Continuous (prof S) := cont_before T _ (cont_smoothing W ρ)
  have cR : Continuous (prof R) := cont_after _ M (mask_cont H o h)
  refine reg_transfer _ (S+R) ?_ ?_ ?_
  · intro w
    obtain ⟨a,sa,e⟩ := smooth_output W ρ (T w)
    obtain ⟨b,sb,f⟩ := regular_remainder W ρ (mask_sm H h w)
    refine ⟨a+b,sa.add sb,fun y => ?_⟩
    exact congrArg₂ (· + ·) (e y) (f y)
  · exact cS.add cR
  · intro w y hy
    exact congrArg (smoothing W ρ (T w) y + ·) (forward_range W ρ H (T w) y hy)

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

theorem forward_patch : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro n k X hx A B F inst E I hi D x
  obtain ⟨C,m⟩ := charts hx x.val x.property
  obtain ⟨K,c,i,q⟩ := arrange x C m C.hol.1 (Subset.refl C.U) (C.right _ ⟨x.2,m⟩).1
  refine ⟨K,c,i,?_⟩
  intro A' U a u e
  obtain ⟨V,ε,W,o,b,_,⟨H⟩⟩ := q A' U a u e
  obtain ⟨ρ⟩ := exists_weight (k+1) W.pos
  have h : correction X (k+1) I := correction_iff (k+1) hi
  refine ⟨patch W ρ,V,o,b,fun w m => preserves W ρ h m,?_,?_⟩
  · intro θ s w t
    exact correct W ρ h s t
  · exact forward W ρ H u

end
end LocalPatch

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  exact LocalPatch.forward_patch
