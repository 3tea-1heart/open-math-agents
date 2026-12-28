import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Finsupp.Supported

-- Step wp-hodge-conjecture.R2.H1.R1.H1.R2.H2
-- Credit: @chrisneeley
-- Adapted from proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean

section

/-!
# Local complex-linear primitives and their exact chain readings

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H2 by @William7743.
The statement is by @Hennyrick, the first reduction by @AnilAlapati,
the next by @jimmyvosika, and the immediate reduction by @William7743.

This is the local analysis and good cover step of the divisor case.
No assertion about other steps or the general Hodge conjecture is
intended. This formalizes classical local results in the given model.

* ScalarDisk proves the local scalar Dolbeault lemma with real derivatives.
  The integral kernel is evaluated in polar coordinates, using the
  fundamental theorem on the angular derivative and then radially. The
  coordinate cutoff acts in only one variable. Induction therefore
  preserves the equations already solved.
* GraphTransfer proves the real Poincare lemma by integration of the
  pullback along a contraction. The (1,1) identity implies that the
  antiholomorphic part of this primitive satisfies the scalar
  compatibility equations. Subtracting an exact form corrects its type.
* Smooth extensions in both directions let us evaluate the primitives
  on ambient chains. Holomorphy of the inverse along arbitrary plots
  follows separately on the homogeneous cone. We use the type and
  closedness assumptions only in tangent directions.
* Local convexity of the pulled-back squared distances gives a finite
  cover adapted to the primitives. Two overlapping primitives differ
  by the differential of a function holomorphic along all plots.
  Stokes in dimensions one and two yields exactly the required readings.
  The contraction of an edge uses two triangles and a constant 2-simplex
  since the platform uses unnormalized chains.

The complex regularity, charts, squared distance, homotopy and simplex
Stokes pieces are adapted from my earlier formalizations in this problem.
In particular see the twisted sections step H3 in this batch, the
squared-distance cover proof R2.H1.R2.H2.R1.H2 and the Stokes credits
in the source below. The analytic argument does not assume a local
Dolbeault, Poincare or Stokes theorem as an extra hypothesis.
-/

end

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

variable {d : ℕ} {c : ℂ} {a x : HChartSpace d} {r : ℝ}
  {i j : Fin d} {g : HChartSpace d → ℂ}

def basis (i : Fin d) : HChartSpace d := Pi.single i 1
@[simp] lemma basis_self (i : Fin d) : basis i i = 1 := by simp [basis]
lemma basis_ne (h : i ≠ j) : basis i j = 0 := by simp [basis,Pi.single_eq_of_ne (Ne.symm h)]

def trim (j : Fin d) (b : ContDiffBump c) (g : HChartSpace d → ℂ) (x : HChartSpace d) : ℂ :=
  (b (x j) : ℂ) * g x

lemma trim_smooth (j : Fin d) (b : ContDiffBump c) (s : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (trim j b g) := by
  exact (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_apply ℝ ℂ j))).mul s

lemma trim_other (b : ContDiffBump c) (n : i ≠ j) (s : ContDiff ℝ ∞ g) (x : HChartSpace d) :
    anti (trim j b g) x (basis i) = (b (x j) : ℂ) * anti g x (basis i) := by
  let h := fun z : ℂ => ((b z : ℝ) : ℂ)
  let D := fderiv ℝ h (x j)
  have hd : HasFDerivAt h D (x j) :=
    ((Complex.ofRealCLM.contDiff.comp (b.contDiff (n:=⊤))).differentiable
      (by simp) (x j)).hasFDerivAt
  have dt := (hd.comp x (hasFDerivAt_apply (𝕜:=ℝ) j x)).mul
    ((s.differentiable (by simp) x).hasFDerivAt)
  have e : fderiv ℝ (trim j b g) x =
      h (x j) • fderiv ℝ g x + g x • (D.comp (ContinuousLinearMap.proj j)) := dt.fderiv
  rw [anti,e,anti]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Pi.smul_apply,basis_ne n,
    map_zero,mul_zero,add_zero,smul_eq_mul,h]
  ring

lemma radial_coord_self (x : HChartSpace d) (j : Fin d) (s t : ℝ) :
    radial x (basis j) s t j = x j + s • turn t := by
  simp [radial]

lemma radial_coord_other (x : HChartSpace d) (n : i ≠ j) (s t : ℝ) :
    radial x (basis j) s t i = x i := by
  simp [radial,basis_ne (Ne.symm n)]

lemma coord_lt (hx : x ∈ ball a (r/4)) (i : Fin d) :
    dist (x i) (a i) < r/4 := (dist_le_pi_dist x a i).trans_lt hx

lemma trim_vanish (b : ContDiffBump (a j)) (bo : b.rOut = r/2) (s : 0 < r)
    (hx : x ∈ ball a (r/4)) (g : HChartSpace d → ℂ) (t : ℝ) :
    trim j b g (radial x (basis j) (2*r) t) = 0 := by
  have z : b (radial x (basis j) (2*r) t j) = 0 := by
    apply b.zero_of_le_dist
    rw [bo,radial_coord_self]
    have p := dist_triangle (x j) (a j) (x j + (2*r) • turn t)
    rw [dist_self_add_right,norm_smul,norm_turn,mul_one,Real.norm_of_nonneg
      (show 0 ≤ 2*r by positivity), dist_comm (a j)] at p
    linarith [coord_lt hx j]
  simp only [trim,z,Complex.ofReal_zero,zero_mul]

lemma radial_mem (s : 0 < r) (hx : x ∈ ball a (r/4)) (j : Fin d) (u t : ℝ)
    (hy : dist (radial x (basis j) u t j) (a j) < r/2) : radial x (basis j) u t ∈ ball a r := by
  rw [mem_ball,dist_pi_lt_iff s]
  intro i
  by_cases eq : i = j
  · subst i
    linarith
  · rw [radial_coord_other x eq]
    linarith [coord_lt hx i]

theorem solve_coord {S : Finset (Fin d)} (hj : j ∉ S) (s : ContDiff ℝ ∞ g)
    (flat : ∀ᶠ y in 𝓝 a, ∀ i ∈ S, anti g y (basis i) = 0) :
    ∃ h : HChartSpace d → ℂ, ContDiff ℝ ∞ h ∧ ∀ᶠ x in 𝓝 a,
      anti h x (basis j) = g x ∧ ∀ i ∈ S, anti h x (basis i) = 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp flat
  let b : ContDiffBump (a j) := ⟨r/4,r/2,by positivity,by linarith⟩
  have bs := trim_smooth j b s
  have hp : 0 ≤ 2*r := by positivity
  refine ⟨transform (2*r) (trim j b g) (basis j),transform_smooth bs _ hp,?_⟩
  filter_upwards [ball_mem_nhds a (show 0 < r/4 by positivity)] with x hx
  constructor
  · rw [transform_self bs _ _ hp (trim_vanish b rfl hr hx g)]
    have hx1 : b (x j) = 1 := b.one_of_mem_closedBall (coord_lt hx j).le
    simp [trim,hx1]
  · intro i hi
    apply transform_preserves bs _ _ _ hp
    have ne : i ≠ j := by rintro rfl; exact hj hi
    intro u t
    rw [trim_other b ne s]
    by_cases ht : dist (radial x (basis j) u t j) (a j) < r/2
    · rw [hb (radial_mem hr hx _ _ _ ht) i hi,mul_zero]
    · rw [b.zero_of_le_dist (le_of_not_gt ht),Complex.ofReal_zero,zero_mul]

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

lemma anti_d (sf : ContDiff ℝ ∞ f) (x v w : A) :
    fderiv ℝ (fun y => anti f y v) x w =
      fderiv ℝ (fderiv ℝ f) x w v +
        Complex.I * fderiv ℝ (fderiv ℝ f) x w (Complex.I • v) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have sd : ContDiff ℝ ∞ (fderiv ℝ f) := sf.fderiv_right (by simp)
  have d := (sd.differentiable (by simp) x).hasFDerivAt
  have ev (v : A) : HasFDerivAt (fun y => fderiv ℝ f y v) (H.flip v) x :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x d
  have dd := (ev v).add ((ev (Complex.I • v)).const_smul Complex.I)
  change fderiv ℝ (fun y => fderiv ℝ f y v + Complex.I • fderiv ℝ f y (Complex.I • v)) x w = _
  change fderiv ℝ ((fun y => fderiv ℝ f y v) + Complex.I • (fun y => fderiv ℝ f y (Complex.I • v))) x w = _
  rw [dd.fderiv]
  rfl

lemma anti_comm (sf : ContDiff ℝ ∞ f) (x v w : A) :
    anti (fun y => anti f y v) x w = anti (fun y => anti f y w) x v := by
  have hs : IsSymmSndFDerivAt ℝ f x := (contDiff_infty.mp sf 2).contDiffAt.isSymmSndFDerivAt (by simp)
  rw [anti,anti_d sf,anti_d sf,anti,anti_d sf,anti_d sf,
    hs w v,hs w (Complex.I • v),hs (Complex.I • w) v,hs (Complex.I • w) (Complex.I • v)]
  ring

variable {d : ℕ} {a : HChartSpace d} {b : Fin d → HChartSpace d → ℂ}

/-- Local scalar solvability with twice the antiholomorphic derivative,
first for an arbitrary finite set of the coordinate directions. -/
theorem solve_fin (sb : ∀ i, ContDiff ℝ ∞ (b i))
    (closed : ∀ᶠ x in 𝓝 a, ∀ i j, anti (b i) x (basis j) = anti (b j) x (basis i))
    (S : Finset (Fin d)) :
    ∃ f : HChartSpace d → ℂ, ContDiff ℝ ∞ f ∧
      ∀ᶠ x in 𝓝 a, ∀ i ∈ S, anti f x (basis i) = b i x := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,contDiff_const,Eventually.of_forall fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert j S hj ih =>
    obtain ⟨f,sf,p⟩ := ih
    let g := fun x => b j x - anti f x (basis j)
    have sg : ContDiff ℝ ∞ g := (sb j).sub (anti_smooth sf _)
    have flat : ∀ᶠ y in 𝓝 a, ∀ i ∈ S, anti g y (basis i) = 0 := by
      filter_upwards [closed,eventually_eventually_nhds.mpr p] with y hy py
      intro i hi
      have q : (fun x => anti f x (basis i)) =ᶠ[𝓝 y] b i := py.mono fun _ h => h i hi
      have e : anti (fun x => anti f x (basis i)) y (basis j) = anti (b i) y (basis j) := by
        rw [anti,anti,q.fderiv_eq]
      dsimp only [g]
      rw [anti_sub (sb j) (anti_smooth sf _),anti_comm sf,e,hy i j,sub_self]
    obtain ⟨h,sh,q⟩ := solve_coord hj sg flat
    refine ⟨fun x => f x + h x,sf.add sh,?_⟩
    filter_upwards [p,q] with x px qx
    intro i hi
    rw [anti_add sf sh]
    rcases Finset.mem_insert.mp hi with rfl | h'
    · rw [qx.1]
      dsimp [g]
      ring
    · rw [px i h',qx.2 i h',add_zero]

theorem solve (sb : ∀ i, ContDiff ℝ ∞ (b i))
    (closed : ∀ᶠ x in 𝓝 a, ∀ i j, anti (b i) x (basis j) = anti (b j) x (basis i)) :
    ∃ f : HChartSpace d → ℂ, ContDiff ℝ ∞ f ∧
      ∀ᶠ x in 𝓝 a, ∀ i, anti f x (basis i) = b i x := by
  obtain ⟨f,sf,p⟩ := solve_fin sb closed Finset.univ
  exact ⟨f,sf,p.mono fun x h i => h i (Finset.mem_univ _)⟩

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

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology
noncomputable section
namespace GraphTransfer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def inc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] ℝ × E :=
  ContinuousLinearMap.inr ℝ ℝ E

def slice (B : AmbientForm (ℝ × E) q) (t : ℝ) : AmbientForm E q :=
  fun x => (B (t,x)).compContinuousLinearMap (inc E)

def insertTime (B : AmbientForm (ℝ × E) (q+1)) (t : ℝ) : AmbientForm E q :=
  fun x => ((B (t,x)).curryLeft (1,0)).compContinuousLinearMap (inc E)

lemma insertTime_smooth {B : AmbientForm (ℝ × E) (q+1)} (h : ContDiff ℝ ∞ B) (t : ℝ) :
    ContDiff ℝ ∞ (insertTime B t) := by
  let L := (curryLeftLI (𝕜:=ℝ) (E:=ℝ × E) (F:=ℂ) (n:=q)).toContinuousLinearMap
  have c := h.comp (contDiff_const (c:=t) |>.prodMk (contDiff_id (E:=E)))
  exact (compContinuousLinearMapCLM (inc E)).contDiff.comp
    ((L.contDiff.comp c).clm_apply (contDiff_const (c:=(1,0))))

lemma slice_smooth {B : AmbientForm (ℝ × E) q} (h : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun z : ℝ × E => slice B z.1 z.2) := by
  let L : ((ℝ × E) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℂ) :=
    compContinuousLinearMapCLM (inc E)
  exact L.contDiff.comp h

def timed (v : Fin q → E) : Fin (q+1) → ℝ × E :=
  Fin.cons (1,0) (fun i => (0,v i))

omit [NormedSpace ℝ E] in
lemma timed_zero (v : Fin q → E) : (0 : Fin (q+1)).removeNth (timed v) =
    fun i => (0,v i) := by
  funext i
  simp [Fin.removeNth,timed]

omit [NormedSpace ℝ E] in
lemma timed_remove (v : Fin (q+1) → E) (i : Fin (q+1)) :
    i.succ.removeNth (timed v) = timed (i.removeNth v) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth,timed]
  | succ j =>
    simp only [Fin.removeNth,timed,Fin.cons_succ,Fin.succ_succAbove_succ]

variable {t : ℝ} {x : E}

lemma dcoord {B : AmbientForm (ℝ × E) q} (h : DifferentiableAt ℝ B (t,x))
    (v : Fin q → E) :
    fderiv ℝ (fun z => B z (fun i => (0,v i))) (t,x) (1,0) =
      fderiv ℝ (fun s => slice B s x v) t 1 := by
  let f := fun z => B z (fun i => (0,v i))
  have df : DifferentiableAt ℝ f (t,x) :=
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (fun i => (0,v i))).differentiableAt).comp (t,x) h
  let c := fun s : ℝ => (s,x)
  have dc : HasFDerivAt c (ContinuousLinearMap.inl ℝ ℝ E) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact (DFunLike.congr_fun (df.hasFDerivAt.comp t dc).fderiv 1).symm

lemma insert_coord {B : AmbientForm (ℝ × E) (q+1)} (h : DifferentiableAt ℝ B (t,x))
    (v : Fin q → E) (w : E) :
    fderiv ℝ (fun z => B z (timed v)) (t,x) (0,w) =
      fderiv ℝ (fun y => insertTime B t y v) x w := by
  let f := fun z => B z (timed v)
  have df : DifferentiableAt ℝ f (t,x) :=
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (timed v)).differentiableAt).comp (t,x) h
  let c := fun y : E => (t,y)
  have dc : HasFDerivAt c (inc E) x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (DFunLike.congr_fun (df.hasFDerivAt.comp x dc).fderiv w).symm

theorem cartan_on_vectors {B : AmbientForm (ℝ × E) (q+1)}
    (h : ContDiff ℝ ∞ B) (t : ℝ) (x : E) (v : Fin (q+1) → E)
    (closed : extDeriv B (t,x) (timed v) = 0) :
    fderiv ℝ (fun s => slice B s x v) t 1 = extDeriv (insertTime B t) x v := by
  have db := h.differentiable (by simp) (t,x)
  rw [extDeriv_apply db,Fin.sum_univ_succ,timed_zero] at closed
  have ez : timed v 0 = (1,0) := rfl
  have es (i : Fin (q+1)) : timed v i.succ = (0,v i) := by simp [timed]
  simp only [ez,Fin.val_zero,pow_zero,one_smul,dcoord db,es,timed_remove,
    insert_coord db,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib] at closed
  rw [extDeriv_apply ((insertTime_smooth h t).differentiable (by simp) x)]
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact closed)

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter ContinuousAlternatingMap ScalarDisk
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

abbrev Alt (q : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin q]→L[ℝ] ℂ

variable {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem alt_finite (q : ℕ) : FiniteDimensional ℝ (Alt q E) := by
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
  exact FiniteDimensional.of_injective L inj



def intForm (B : AmbientForm (ℝ × E) (q+1)) : AmbientForm E q :=
  fun x => ∫ t in (0:ℝ)..1, insertTime B t x

variable {B : AmbientForm (ℝ × E) (q+1)}

omit [FiniteDimensional ℝ E] in
lemma insert_smooth (h : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : E × ℝ => insertTime B p.2 p.1) := by
  let L := (curryLeftLI (𝕜:=ℝ) (E:=ℝ × E) (F:=ℂ) (n:=q)).toContinuousLinearMap
  exact (compContinuousLinearMapCLM (inc E)).contDiff.comp
    ((L.contDiff.comp (h.comp (contDiff_snd.prodMk contDiff_fst))).clm_apply
      (contDiff_const (c:=(1,0))))

lemma intForm_smooth (h : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (intForm B) := by
  let : FiniteDimensional ℝ (Alt q E) := alt_finite q
  exact smooth_int (g:=fun x t => insertTime B t x) (insert_smooth h) zero_le_one

lemma intForm_ext (h : ContDiff ℝ ∞ B) (x : E) (v : Fin (q+1) → E) :
    extDeriv (intForm B) x v = ∫ t in (0:ℝ)..1, extDeriv (insertTime B t) x v := by
  let : FiniteDimensional ℝ (Alt q E) := alt_finite q
  let : IsFiniteMeasure (measureSeg 0 1) := segFinite
  let f := fun p : E × ℝ => insertTime B p.2 p.1
  have df := insert_smooth h
  have cp : Continuous (fun t : Icc (0:ℝ) 1 => t.val) := continuous_subtype_val
  have c : Continuous (fun t : Icc (0:ℝ) 1 => firstD f (x,t.val)) :=
    (smooth_firstD df).continuous.comp (continuous_const.prodMk cp)
  let L : (E →L[ℝ] Alt q E) →L[ℝ] ℂ :=
    (ContinuousAlternatingMap.apply ℝ E ℂ v).comp (alternatizeUncurryFinCLM ℝ E ℂ)
  have d : fderiv ℝ (intForm B) x =
      ∫ t : Icc (0:ℝ) 1, firstD f (x,t.val) ∂measureSeg 0 1 := by
    unfold intForm
    simp_rw [int_as zero_le_one]
    exact (param_d df cp (measureSeg 0 1) x).fderiv
  rw [int_as zero_le_one]
  change L (fderiv ℝ (intForm B) x) =
    ∫ t : Icc (0:ℝ) 1, L (firstD f (x,t.val)) ∂measureSeg 0 1
  rw [d, L.integral_comp_comm (integrable_compact c)]

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter ContinuousAlternatingMap ScalarDisk
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer
variable {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {B : AmbientForm (ℝ × E) (q+1)}

theorem intForm_diff (h : ContDiff ℝ ∞ B) (x : E)
    (closed : ∀ t ∈ Icc (0:ℝ) 1, extDeriv B (t,x) = 0) :
    extDeriv (intForm B) x = slice B 1 x - slice B 0 x := by
  ext v
  rw [intForm_ext h,ContinuousAlternatingMap.sub_apply]
  let g := fun t : ℝ => slice B t x v
  have sg : ContDiff ℝ ∞ g := (ContinuousAlternatingMap.apply ℝ E ℂ v).contDiff.comp
    ((slice_smooth h).comp (contDiff_id.prodMk contDiff_const))
  have d := sg.differentiable (by simp)
  have ce : Continuous (deriv g) := (contDiff_infty.mp sg 1).continuous_deriv (by simp)
  have ie := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (f:=g)
    (f':=deriv g) (fun t _ => (d t).hasDerivAt) (ce.intervalIntegrable _ _)
  refine Eq.trans ?_ ie
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change extDeriv (insertTime B t) x v = deriv g t
  rw [← cartan_on_vectors h t x v (by rw [closed _ ht]; rfl)]
  exact (d t).hasFDerivAt.hasDerivAt.deriv.symm

def homotopy (a : E) (z : ℝ × E) := a + z.1 • (z.2 - a)

omit [FiniteDimensional ℝ E] in
lemma homotopy_smooth (a : E) : ContDiff ℝ ∞ (homotopy a) :=
  contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))

omit [FiniteDimensional ℝ E] in
lemma homotopy_space (a x v : E) (t : ℝ) :
    fderiv ℝ (homotopy a) (t,x) (inc E v) = t • v := by
  let j := fun y : E => (t,y)
  have dj : HasFDerivAt j (inc E) x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have e := ((homotopy_smooth a).differentiable (by simp) (t,x)).hasFDerivAt.comp x dj
  have d : HasFDerivAt (homotopy a ∘ j) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const a).const_smul t).const_add a
  exact DFunLike.congr_fun (e.unique d) v

omit [FiniteDimensional ℝ E] in
lemma slice_hom (a x : E) (A : AmbientForm E (q+1)) :
    slice (back (homotopy a) A) 1 x - slice (back (homotopy a) A) 0 x = A x := by
  ext v
  have e (t : ℝ) : slice (back (homotopy a) A) t x v =
      A (a + t • (x-a)) (fun i => t • v i) := by
    change A (a + t • (x-a)) (fun i => fderiv ℝ (homotopy a) (t,x) (inc E (v i))) = _
    simp only [homotopy_space]
  have z : A a (fun _ => 0) = 0 := (A a).map_coord_zero 0 rfl
  rw [ContinuousAlternatingMap.sub_apply,e,e]
  simp [z,add_sub_cancel]

omit [FiniteDimensional ℝ E] in
theorem back_ext {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : E → D}
    {A : AmbientForm D q} (df : ContDiff ℝ ∞ f) (sa : ContDiff ℝ ∞ A) (x : E) :
    extDeriv (back f A) x = back f (extDeriv A) x :=
  extDeriv_pullback (sa.differentiable (by simp) _) (contDiff_infty.mp df 2).contDiffAt (by simp)

theorem convex_primitive {A : AmbientForm E (q+1)} (sa : ContDiff ℝ ∞ A)
    {s : Set E} (cv : Convex ℝ s) (ne : s.Nonempty)
    (cl : ∀ x ∈ s, extDeriv A x = 0) :
    ∃ C : AmbientForm E q, ContDiff ℝ ∞ C ∧ ∀ x ∈ s, extDeriv C x = A x := by
  obtain ⟨a,ha⟩ := ne
  have dh := homotopy_smooth a
  have sb := back_smooth dh sa
  refine ⟨intForm (back (homotopy a) A),intForm_smooth sb,?_⟩
  intro x hx
  have c : ∀ t ∈ Icc (0:ℝ) 1, extDeriv (back (homotopy a) A) (t,x) = 0 := by
    intro t ht
    have hh : homotopy a (t,x) ∈ s := cv.add_smul_sub_mem ha hx ht
    rw [back_ext dh sa,back,cl _ hh]
    rfl
  exact (intForm_diff sb x c).trans (slice_hom a x A)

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
  exact (congrArg (fun L : Alt 1 E => L v) e).symm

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

lemma scalar_primitive [FiniteDimensional ℝ E] {P : AmbientForm E 1} (sp : ContDiff ℝ ∞ P)
    {s : Set E} (cv : Convex ℝ s) (ne : s.Nonempty)
    (cl : ∀ x ∈ s, extDeriv P x = 0) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ ∀ x ∈ s, extDeriv (asZero f) x = P x := by
  obtain ⟨F,sF,dF⟩ := convex_primitive sp cv ne cl
  let L := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)
  let f := fun x => L.symm (F x)
  have e : asZero f = F := funext fun x => L.apply_symm_apply (F x)
  exact ⟨f,L.symm.toContinuousLinearEquiv.contDiff.comp sF,by rw [e]; exact dF⟩

variable {d : ℕ} {a : HChartSpace d}
  {A : AmbientForm (HChartSpace d) 2} {W : AmbientForm (HChartSpace d) 1}

lemma apart_eq (W : AmbientForm (HChartSpace d) 1) (v x : HChartSpace d) :
    apart W v x = W x ![v] + Complex.I * W x ![Complex.I • v] := by
  rw [one_apply,one_apply]
  rfl

lemma apart_zero (x : HChartSpace d) (h : ∀ i, apart W (basis i) x = 0)
    (v : HChartSpace d) : apart W v x = 0 := by
  have e : ∑ i, v i • basis i = v := by
    ext i
    simp [Finset.sum_apply,basis,Pi.single_apply]
  have z (i : Fin d) : apart W (v i • basis i) x = 0 :=
    (antic (one W x) (v i) (basis i)).symm.trans
      (show star (v i) * apart W (basis i) x = 0 by rw [h i,mul_zero])
  conv_lhs => rw [← e]
  have E := Finset.sum_eq_zero (s:=Finset.univ)
    (f:=fun i => apart W (v i • basis i) x) (fun i _ => z i)
  simp only [apart,Finset.sum_add_distrib,← Finset.mul_sum] at E
  simpa only [apart,Finset.smul_sum,map_sum,Finset.mul_sum] using E

def complexOne (W : AmbientForm (HChartSpace d) 1) (x : HChartSpace d) :=
  ∀ v : HChartSpace d, W x ![Complex.I • v] = Complex.I * W x ![v]

theorem complexOne_of_zero (h : ∀ i, apart W (basis i) a = 0) : complexOne W a := by
  intro v
  have hv := apart_zero a h v
  rw [apart_eq] at hv
  linear_combination -Complex.I * hv + W a ![Complex.I • v] * Complex.I_sq

lemma apart_sub (W : AmbientForm (HChartSpace d) 1) (f : HChartSpace d → ℂ)
    (x v : HChartSpace d) :
    apart (W - extDeriv (asZero f)) v x = apart W v x - anti f x v := by
  rw [apart_eq,apart_eq,Pi.sub_apply,ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.sub_apply,asZero_d,asZero_d,anti]
  ring

/-- Closed forms of type (1,1) admit a local complex-linear primitive. -/
theorem local_primitive (s : ContDiff ℝ ∞ A)
    (h : ∀ᶠ x in 𝓝 a, extDeriv A x = 0 ∧ invariant A x) :
    ∃ P : AmbientForm (HChartSpace d) 1, ContDiff ℝ ∞ P ∧
      ∀ᶠ x in 𝓝 a, extDeriv P x = A x ∧ complexOne P x := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨W,sw,ew⟩ := convex_primitive s (convex_ball a r)
    ⟨a,mem_ball_self hr⟩ (fun x hx => (hb hx).1)
  have es : ∀ᶠ x in 𝓝 a, extDeriv W x = A x := by
    filter_upwards [ball_mem_nhds a hr] with x hx
    exact ew _ hx
  let b := fun i : Fin d => apart W (basis i)
  have sb (i : Fin d) : ContDiff ℝ ∞ (b i) := apart_sm sw (basis i)
  have cl : ∀ᶠ x in 𝓝 a, ∀ i j, anti (b i) x (basis j) = anti (b j) x (basis i) := by
    filter_upwards [es,h] with x ex hx
    intro i j
    apply apart_comm sw
    unfold invariant
    rw [ex]
    exact hx.2
  obtain ⟨f,sf,p⟩ := solve sb cl
  have s0 := asZero_sm sf
  have sd := ext_sm s0
  refine ⟨W - extDeriv (asZero f),sw.sub sd,?_⟩
  filter_upwards [es,p] with x ex px
  constructor
  · rw [ext_sub sw sd,extDeriv_extDeriv (contDiff_infty.mp s0 2) (by simp),Pi.zero_apply,
      sub_zero,ex]
  · apply complexOne_of_zero
    intro i
    rw [apart_sub,px i]
    exact sub_self _

end ScalarDisk
end

end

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
namespace HodgeHelpers
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators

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

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

end HodgeHelpers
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




open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
namespace FlagCech
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ A] in
lemma retract_of_inj (g : A →L[ℂ] E) (hg : Injective g) :
    ∃ r : E →L[ℂ] A, ∀ a, r (g a) = a := by
  obtain ⟨r,e⟩ := g.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact ⟨r.toContinuousLinearMap,fun a => LinearMap.congr_fun e a⟩


end
end FlagCech



open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
namespace FlagCech
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

def jet (p : A → E) (x : A) : (ℂ × A) →L[ℂ] E :=
  ((ContinuousLinearMap.fst ℂ ℂ A).smulRight (p x)) +
   (fderiv ℂ p x).comp (ContinuousLinearMap.snd ℂ ℂ A)

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ E] in
lemma jet_apply (p : A → E) (x : A) (a : ℂ) (v : A) :
    jet p x (a,v) = a • p x + fderiv ℂ p x v := rfl

lemma smooth_jet {S : Set A} (op : IsOpen S) {p : A → E}
    (dp : DifferentiableOn ℂ p S) : ContDiffOn ℂ 1 (jet p) S := by
  let m := ContinuousLinearMap.smulRightL ℂ (ℂ × A) E (ContinuousLinearMap.fst ℂ ℂ A)
  suffices df : DifferentiableOn ℂ (jet p) S from (ComplexLocal.smooth op df).of_le (by simp)
  intro x hx
  have dx := (dp x hx).differentiableAt (op.mem_nhds hx)
  have dj := (ComplexLocal.fderiv_holomorphic op dp x hx).differentiableAt (op.mem_nhds hx)
  exact ((m.differentiableAt.comp x dx).add (dj.clm_comp
    (differentiableAt_const _))).differentiableWithinAt

def cone (p : A → E) (w : ℂ × A) := w.1 • p w.2

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ E] in
lemma cone_deriv {p : A → E} {x : A} (d : DifferentiableAt ℂ p x) :
    HasFDerivAt (cone p) (jet p x) (1,x) := by
  have t := (hasFDerivAt_fst (𝕜 := ℂ) (p := ((1:ℂ),x))).smul
    (d.hasFDerivAt.comp (f := Prod.snd) ((1:ℂ),x) hasFDerivAt_snd)
  change HasFDerivAt (cone p) ((1:ℂ) • (fderiv ℂ p x).comp (ContinuousLinearMap.snd ℂ ℂ A) +
    (ContinuousLinearMap.fst ℂ ℂ A).smulRight (p x)) (1,x) at t
  rw [one_smul,add_comm] at t
  exact t

lemma diff_proj {z : Vec n} (h : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  suffices hh : ContDiffAt ℝ 1 projPt z from hh.differentiableAt one_ne_zero
  have coord := contDiffAt_pi.mp (show ContDiffAt ℝ 1 id z from contDiffAt_id)
  have bar (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun v : Vec n => star (v i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i (u : Vec n) => u i * star (u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' h))

omit [FiniteDimensional ℂ A] in
lemma jet_inj {p : A → Vec n} {x : A} (d : DifferentiableAt ℂ p x)
    (nz : p x ≠ 0) (reg : Injective (fderiv ℝ (fun v => projPt (p v)) x)) :
    Injective (jet p x) := by
  have dz : DifferentiableAt ℝ projPt (cone p (1,x)) := by
    simpa [cone] using diff_proj nz
  have dp : DifferentiableAt ℝ (fun v => projPt (p v)) x :=
    (diff_proj nz).comp x (d.restrictScalars ℝ)
  have t := dz.hasFDerivAt.comp ((1:ℂ),x) ((cone_deriv d).restrictScalars ℝ)
  have u := dp.hasFDerivAt.comp (f := Prod.snd) ((1:ℂ),x) hasFDerivAt_snd
  have same : (projPt ∘ cone p) =ᶠ[𝓝 ((1:ℂ),x)]
      ((fun v => projPt (p v)) ∘ Prod.snd) := by
    filter_upwards [continuousAt_fst.eventually_ne (show ((1:ℂ),x).1 ≠ 0 from one_ne_zero)]
      with w hw
    exact projPt_smul (p w.2) hw
  have e := t.unique (u.congr_of_eventuallyEq same)
  apply (LinearMap.ker_eq_bot (f := (jet p x).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ ha
  change jet p x (a,v) = 0 at ha
  have ev := congrArg (fun T : (ℂ × A) →L[ℝ] HSpace n => T (a,v)) e
  change fderiv ℝ projPt (cone p (1,x)) (jet p x (a,v)) =
    fderiv ℝ (fun t => projPt (p t)) x v at ev
  rw [ha,map_zero] at ev
  have hv : v = 0 := reg (ev.symm.trans (map_zero _).symm)
  subst v
  rw [jet_apply,map_zero,add_zero] at ha
  have az := (smul_eq_zero.mp ha).resolve_right nz
  subst a
  rfl

lemma diff_of_immersion {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {g : A → E} {c : B → A} {x : B} {j : A →L[ℂ] E}
    (sm : ContDiffAt ℂ 1 g (c x)) (dt : HasFDerivAt g j (c x))
    (inj : Injective j) (ct : ContinuousAt c x)
    (comp : DifferentiableAt ℂ (g ∘ c) x) : DifferentiableAt ℂ c x := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  obtain ⟨R,hR⟩ := retract_of_inj j inj
  have d : HasFDerivAt (R ∘ g) (↑(ContinuousLinearEquiv.refl ℂ A) : A →L[ℂ] A) (c x) := by
    have e : R.comp j = (ContinuousLinearEquiv.refl ℂ A).toContinuousLinearMap :=
      ContinuousLinearMap.ext hR
    rw [← e]
    exact R.hasFDerivAt.comp _ dt
  have strict := (R.contDiff.contDiffAt.comp _ sm).hasStrictFDerivAt' d one_ne_zero
  have h := strict.to_localInverse.hasFDerivAt.differentiableAt.comp x
    (R.differentiableAt.comp x comp)
  apply h.congr_of_eventuallyEq
  exact (ct.eventually strict.eventually_left_inverse).mono fun _ h => h.symm

end
end FlagCech




open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
namespace FlagCech
noncomputable section

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {n d h : ℕ}

lemma scalar_of_proj {z w : Vec n} (zn : z ≠ 0) (wn : w ≠ 0)
    (hh : projPt z = projPt w) {b : Fin (n+1)} (bn : w b ≠ 0) :
    z b / w b ≠ 0 ∧ (z b / w b) • w = z := by
  obtain ⟨a,an,e⟩ := (HodgeHelpers.projPt_eq_iff zn wn).mp hh
  rw [e b,mul_div_cancel_right₀ _ bn]
  exact ⟨an,(funext e).symm⟩

lemma exists_coord {z : Vec n} (zn : z ≠ 0) : ∃ b, z b ≠ 0 := by
  by_contra! h
  exact zn (funext h)

/-- The continuous inverse chart is holomorphic along every holomorphic
lift. The proof takes a local left inverse on the affine cone. -/
lemma diff_chart_inverse [FiniteDimensional ℂ A] {p : A → Vec n} {c : B → A} {x : B}
    (dp : ContDiffAt ℂ 1 p (c x)) (inj : Injective (jet p (c x))) (ct : ContinuousAt c x)
    {z : B → Vec n} (dz : DifferentiableAt ℂ z x)
    (he : ∀ᶠ y in 𝓝 x, z y ≠ 0 ∧ p (c y) ≠ 0 ∧ projPt (z y) = projPt (p (c y))) :
    DifferentiableAt ℂ c x := by
  obtain ⟨b,bn⟩ := exists_coord he.self_of_nhds.2.1
  let a (y : B) := z y b / p (c y) b
  have pc := continuousAt_pi.mp (dp.continuousAt.comp ct) b
  have ca : ContinuousAt a x := (continuousAt_pi.mp dz.continuousAt b).div pc bn
  have ev : ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ a y • p (c y) = z y := by
    filter_upwards [he,pc.eventually_ne bn] with y ⟨h,w,r⟩ h'
    exact scalar_of_proj h w r h'
  let C (y : B) := ((a x)⁻¹ * a y, c y)
  have ex : C x = (1,c x) := by simp [C,ev.self_of_nhds.1]
  have comp : DifferentiableAt ℂ (cone p ∘ C) x := by
    have da : DifferentiableAt ℂ (fun y => (a x)⁻¹ • z y) x := dz.const_smul ((a x)⁻¹)
    apply da.congr_of_eventuallyEq
    filter_upwards [ev] with y hy
    change ((a x)⁻¹ * a y) • p (c y) = (a x)⁻¹ • z y
    rw [mul_smul,hy.2]
  have dC : DifferentiableAt ℂ C x := by
    apply diff_of_immersion (c := C) (j := jet p (c x)) _ _ inj
      ((continuousAt_const.mul ca).prodMk ct) comp
    · rw [ex]
      exact contDiffAt_fst.smul (dp.comp (f := Prod.snd) ((1:ℂ),c x) contDiffAt_snd)
    · rw [ex]
      exact cone_deriv (dp.differentiableAt one_ne_zero)
  exact dC.snd


end
end FlagCech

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
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
open FlagCech
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}

def plot (g : HChartSpace d → Vec n) (x : HChartSpace d) := projPt (g x)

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
  g : HChartSpace d → Vec n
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
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
open FlagCech GraphTransfer ScalarDisk
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n}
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

lemma inj {u : HChartSpace d} (hu : u ∈ C.U) : Injective (fderiv ℝ C.P u) := by
  rw [(C.agrees hu).fderiv_eq]
  exact C.reg _ hu

/-- The smooth ambient inverse is holomorphic on all holomorphic plots. -/
lemma inverse_hol {u} (h : HolLiftInto X U g) (hu : u ∈ U) (hit : plot g u ∈ C.V) :
    DifferentiableAt ℂ (C.Q ∘ plot g) u := by
  have ct := (plot_smooth h u hu).continuousAt
  have ctq : ContinuousAt (C.Q ∘ plot g) u := C.sq.continuous.continuousAt.comp ct
  have m := (C.right _ ⟨(h.2.2 _ hu).2,hit⟩).1
  have dp := ((ComplexLocal.smooth C.hol.1 C.hol.2.1).contDiffAt
    (C.hol.1.mem_nhds m)).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have inj := jet_inj (dp.differentiableAt one_ne_zero) (C.hol.2.2 _ m).1 (C.reg _ m)
  refine diff_chart_inverse dp inj ctq ((h.2.1 u hu).differentiableAt (h.1.mem_nhds hu)) ?_
  filter_upwards [h.1.mem_nhds hu,ct.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy ey
  obtain ⟨m,r⟩ := C.right (plot g y) ⟨(h.2.2 _ hy).2,ey⟩
  exact ⟨(h.2.2 _ hy).1,(C.hol.2.2 _ m).1,r.symm.trans (C.rep _ m)⟩

lemma trans_hol (B : Chart X d) {u} (hu : u ∈ C.U) (hit : C.P u ∈ B.V) :
    DifferentiableAt ℂ (B.Q ∘ C.P) u := by
  rw [C.rep u hu] at hit
  apply (B.inverse_hol C.hol hu hit).congr_of_eventuallyEq
  exact (C.agrees hu).fun_comp _

end Chart

/-- Only tangent vectors are tested in the hypotheses. -/
def GoodTwo (X : Set (HSpace n)) (d : ℕ) (θ : AmbientForm (HSpace n) 2) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j θ) ∧
    ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ u ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f u
      (∀ v : Fin 3 → HChartSpace d, extDeriv θ (f u) (fun i => D (v i)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 2 → HChartSpace d,
        θ (f u) (fun i => D (z • v i)) = (z * star z) * θ (f u) (fun i => D (v i))

lemma compatible (t : GoodTwo X d θ) (C : Chart X d) (u) (hu : u ∈ C.U) :
    extDeriv (back C.P θ) u = 0 ∧ invariant (back C.P θ) u := by
  obtain ⟨cl,inv⟩ := t.2 _ _ C.hol u hu
  have st : ContDiff ℝ ∞ θ := contDiff_infty.mpr t.1
  constructor
  · rw [back_ext C.sm st,back_eq _ (C.agrees hu)]
    ext v
    exact cl v
  · intro v
    rw [back_eq _ (C.agrees hu)]
    have h := inv Complex.I Complex.norm_I v
    rw [Complex.star_def,Complex.conj_I,mul_neg,← pow_two,Complex.I_sq,neg_neg,one_mul] at h
    exact h

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open GraphTransfer ScalarDisk
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}

/-- A local primitive in an adapted chart. Its ambient representative has
global smoothness and its derivative agrees with the prescribed form on
tangent vectors. -/
structure Data (X : Set (HSpace n)) (d : ℕ) (θ : AmbientForm (HSpace n) 2) where
  C : Chart X d
  D : Set (HChartSpace d)
  op : IsOpen D
  sub : D ⊆ C.U
  β : AmbientForm (HChartSpace d) 1
  sm : ContDiff ℝ ∞ β
  eq : ∀ u ∈ D, extDeriv β u = back C.P θ u
  lin : ∀ u ∈ D, complexOne β u

namespace Data
variable (A : Data X d θ)

def region := A.C.V ∩ A.C.Q ⁻¹' A.D
def form := back A.C.Q A.β
def domain (W : Set (HSpace n)) := A.D ∩ A.C.P ⁻¹' W

lemma open_region : IsOpen A.region := A.C.op.inter (A.op.preimage A.C.sq.continuous)

lemma smooth : ContDiff ℝ ∞ A.form := back_smooth A.C.sq A.sm

lemma in_patch {u} (h : u ∈ A.D) : A.C.P u ∈ X ∩ A.region := by
  obtain ⟨hx,hv⟩ := A.C.map_mem (A.sub h)
  exact ⟨hx,hv,show A.C.Q (A.C.P u) ∈ A.D by rwa [A.C.left _ (A.sub h)]⟩

lemma recover {y} (h : y ∈ X ∩ A.region) : A.C.Q y ∈ A.D ∧ A.C.P (A.C.Q y) = y :=
  ⟨h.2.2,(A.C.right y ⟨h.1,h.2.1⟩).2⟩

lemma recover_near {E : Type} [TopologicalSpace E] {p : E → HSpace n} {x}
    (h : ∀ᶠ y in 𝓝 x, p y ∈ X ∩ A.region) :
    A.C.P ∘ (A.C.Q ∘ p) =ᶠ[𝓝 x] p := h.mono fun _ m => (A.recover m).2

lemma tangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → HSpace n} (sp : ContDiff ℝ ∞ p) {x}
    (h : ∀ᶠ y in 𝓝 x, p y ∈ X ∩ A.region) :
    back p (extDeriv A.form) x = back p θ x := by
  have q := A.C.sq.comp sp
  have d := sp.differentiable (by simp) x
  rw [form,funext (back_ext A.C.sq A.sm),← back_comp _ d (A.C.sq.differentiable (by simp) _)]
  have eq := A.eq _ (A.recover h.self_of_nhds).1
  calc
    _ = back (A.C.Q ∘ p) (back A.C.P θ) x := by
      change (extDeriv A.β (A.C.Q (p x))).compContinuousLinearMap _ = _
      rw [eq]
      rfl
    _ = back (A.C.P ∘ (A.C.Q ∘ p)) θ x :=
      (back_comp θ (q.differentiable (by simp) x) (A.C.sm.differentiable (by simp) _)).symm
    _ = back p θ x := back_eq θ (A.recover_near h)

lemma in_chart (B : Chart X d) {u} (hu : u ∈ B.U) (hit : B.P u ∈ A.region) :
    complexOne (back B.P A.form) u := by
  have hv := B.trans_hol A.C hu hit.1
  unfold complexOne
  rw [form,← show back (A.C.Q ∘ B.P) A.β u = back B.P (back A.C.Q A.β) u from
    back_comp _ (B.sm.differentiable (by simp) u) (A.C.sq.differentiable (by simp) _)]
  intro v
  let F := A.C.Q ∘ B.P
  have mk (w : HChartSpace d) :
      back F A.β u ![w] = A.β (F u) ![fderiv ℂ F u w] := by
    have dv : DifferentiableAt ℂ F u := hv
    rw [back_apply,dv.fderiv_restrictScalars (𝕜:=ℝ)]
    congr 1
    funext i
    fin_cases i
    rfl
  change back F A.β u ![Complex.I • v] = Complex.I * back F A.β u ![v]
  rw [mk,mk,map_smul]
  exact A.lin _ hit.2 _
end Data

lemma complex_at {f : HChartSpace d → ℂ} (s : ContDiff ℝ ∞ f) {x}
    (h : ∀ v, fderiv ℝ f x (Complex.I • v) = Complex.I * fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let D := fderiv ℝ f x
  have hm (z : ℂ) (v : HChartSpace d) : D (z • v) = z • D v := by
    rw [← Complex.re_add_im z,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
      map_add,D.map_smul,D.map_smul,show D (Complex.I • v) = Complex.I • D v from h v,
      add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  let L : HChartSpace d →L[ℂ] ℂ := {
    toFun := D
    map_add' := D.map_add
    map_smul' := hm
    cont := D.continuous }
  have dz : HasFDerivAt f L x :=
    hasFDerivAt_of_restrictScalars ℝ ((s.differentiable (by simp) x).hasFDerivAt) rfl
  exact dz.differentiableAt

lemma primitive_hol {f : HChartSpace d → ℂ} (sf : ContDiff ℝ ∞ f) {x}
    {P : AmbientForm (HChartSpace d) 1}
    (h : extDeriv (asZero f) x = P x) (m : complexOne P x) :
    DifferentiableAt ℂ f x := by
  apply complex_at sf
  intro v
  rw [← asZero_d,← asZero_d,h,m v]

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open GraphTransfer ScalarDisk
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {W : Set (HSpace n)}

lemma pull_sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
    (p : E → F) (α β : AmbientForm F q) :
    back p (α - β) = back p α - back p β := by
  ext x v
  rfl

lemma pull_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : E → F) (f : F → ℂ) :
    asZero (f ∘ p) = back p (asZero f) := by
  ext x v
  rfl

namespace Data
variable (A B : Data X d θ)

lemma region_test (w : X ∩ W ⊆ A.region) {y} (hy : y ∈ X ∩ W) :
    A.C.Q y ∈ A.domain W := by
  obtain ⟨hd,eq⟩ := A.recover ⟨hy.1,w hy⟩
  exact ⟨hd,show A.C.P (A.C.Q y) ∈ W by rw [eq];exact hy.2⟩

lemma back_closed (op : IsOpen W) (b : X ∩ W ⊆ B.region)
    (x) (h : x ∈ A.domain W) :
    extDeriv (back A.C.P B.form) x = back A.C.P θ x := by
  rw [back_ext A.C.sm B.smooth]
  apply B.tangent A.C.sm
  filter_upwards [A.op.mem_nhds h.1,A.C.sm.continuous.continuousAt.preimage_mem_nhds
    (op.mem_nhds (show A.C.P x ∈ W from h.2))] with u hu ew
  have m := (A.in_patch hu).1
  exact ⟨m,b ⟨m,ew⟩⟩

lemma diff_lin (a : X ∩ W ⊆ A.region) (b : X ∩ W ⊆ B.region)
    (x) (h : x ∈ A.domain W) :
    complexOne (back A.C.P B.form - back A.C.P A.form) x := by
  have m : A.C.P x ∈ X ∩ W := ⟨(A.in_patch h.1).1,h.2⟩
  intro v
  rw [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.sub_apply,
    B.in_chart A.C (A.sub h.1) (b m) v,A.in_chart A.C (A.sub h.1) (a m) v,mul_sub]

/-- The same scalar function works for the real derivative on the overlap
and for all complex plot tests. -/
def Transition (W : Set (HSpace n)) (F : HSpace n → ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧
  (∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g →
    ∀ x ∈ U, plot g x ∈ W → DifferentiableAt ℂ (F ∘ plot g) x) ∧
  ∀ p : Param 1 → HSpace n, ContDiff ℝ ∞ p → ∀ x,
    (∀ᶠ y in 𝓝 x, p y ∈ X ∩ W) →
      back p (extDeriv (asZero F)) x = back p (B.form - A.form) x

theorem transition (op : IsOpen W) (a : X ∩ W ⊆ A.region)
    (b : X ∩ W ⊆ B.region) (cv : (X ∩ W).Nonempty → Convex ℝ (A.domain W)) :
    ∃ F, A.Transition B W F := by
  by_cases h : (X ∩ W).Nonempty
  case neg =>
    refine ⟨fun _ => 0,contDiff_const,?_,?_⟩
    · intro U g hg x hx hxw
      exact differentiableAt_const _
    · intro p sp x e
      exact (h ⟨_,e.self_of_nhds⟩).elim
  obtain ⟨z,hz⟩ := h
  have sd := (back_smooth A.C.sm B.smooth).sub (back_smooth A.C.sm A.smooth)
  let D := back A.C.P B.form - back A.C.P A.form
  have cl (x) (hx : x ∈ A.domain W) : extDeriv D x = 0 := by
    unfold D
    rw [ext_sub (back_smooth A.C.sm B.smooth) (back_smooth A.C.sm A.smooth),
      A.back_closed B op b x hx,A.back_closed A op a x hx,sub_self]
  obtain ⟨f,sf,hf⟩ := scalar_primitive (P:=D) sd (cv ⟨z,hz⟩)
    ⟨_,A.region_test a hz⟩ cl
  refine ⟨f ∘ A.C.Q,sf.comp A.C.sq,?_,?_⟩
  · intro U g hg x hx ew
    have m : plot g x ∈ X ∩ W := ⟨(hg.2.2 _ hx).2,ew⟩
    have u := A.region_test a m
    have s := primitive_hol sf (hf _ u) (A.diff_lin B a b _ u)
    change DifferentiableAt ℂ (f ∘ (A.C.Q ∘ plot g)) x
    exact s.comp x (A.C.inverse_hol hg hx (a m).1)
  · intro p sp x e
    have m := A.region_test a e.self_of_nhds
    have r := A.recover_near (p:=p) (e.mono fun _ u => ⟨u.1,a u⟩)
    have dp := sp.differentiable (by simp) x
    have dq := A.C.sq.differentiable (by simp) (p x)
    rw [pull_zero,funext (back_ext A.C.sq (asZero_sm sf)),← back_comp _ dp dq]
    have ef : extDeriv (asZero f) ((A.C.Q ∘ p) x) = back A.C.P (B.form - A.form) ((A.C.Q ∘ p) x) := by
      rw [pull_sub]
      exact hf _ m
    calc
      _ = back (A.C.Q ∘ p) (back A.C.P (B.form - A.form)) x := by
        change (extDeriv (asZero f) ((A.C.Q ∘ p) x)).compContinuousLinearMap _ = _
        rw [ef]
        rfl
      _ = back (A.C.P ∘ (A.C.Q ∘ p)) (B.form - A.form) x :=
        (back_comp _ (dq.comp x dp) (A.C.sm.differentiable (by simp) _)).symm
      _ = back p (B.form - A.form) x := back_eq _ r

end Data

end
end LocalPotential

end

section

/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

namespace W863BernsteinNatural


open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
end W863BernsteinNatural

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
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

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

end
end SimplexStokes
end VerifiedStokes


open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n N q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set (HSpace n)} {c : Chain q (HSpace n)}

lemma germ_in {s : Simplex q (HSpace n)} (hi : ∀ t, s t ∈ K)
    {g : Param q → HSpace n} (eg : ∀ t, g (affine t) = s t)
    {y : Param q} (hy : y ∈ interior (Domain q)) : ∀ᶠ w in 𝓝 y, g w ∈ K := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  have e := eg (bary w hw)
  rw [affine_bary] at e
  rw [e]
  exact hi _

theorem period_tangent {a b : AmbientForm (HSpace n) q}
    (hu : ChainIn K c) (hs : IsSmoothChain c)
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g a x = back g b x) :
    period a c = period b c := by
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s sm
  have ne := Finsupp.mem_support_iff.mp sm
  obtain ⟨g,d,e⟩ := hs s ne
  have dg := contDiff_infty.mpr d
  dsimp only
  rw [period_formula _ _ g dg e,period_formula _ _ g dg e]
  congr 1
  apply integral_congr_ae
  filter_upwards [inside_ae (n:=q)] with y hy
  exact DFunLike.congr_fun (h g dg y (germ_in (hu s ne) e hy)) basisVec


end GraphTransfer
end

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open GraphTransfer ScalarDisk
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
namespace LocalPotential
noncomputable section

variable {n d k : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {W : Set (HSpace n)} {E : Type} [TopologicalSpace E]

def pt : BarySimplex 0 := _root_.stdSimplex.vertex 0

lemma zero_unique (t : BarySimplex 0) : pt = t := by
  apply Subtype.ext
  funext i
  have h := t.property.2
  rw [Fin.sum_univ_one] at h
  fin_cases i
  simpa [pt] using h.symm

lemma first_face (s : Simplex 1 E) : simplexFace s 0 pt = s (_root_.stdSimplex.vertex 1) := by
  change s (_root_.stdSimplex.map (0 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma second_face (s : Simplex 1 E) : simplexFace s 1 pt = s (_root_.stdSimplex.vertex 0) := by
  change s (_root_.stdSimplex.map (1 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma period_point (f : HSpace n → ℂ) (s : Simplex 0 (HSpace n)) :
    simplexPeriod (asZero f) s = f (s pt) := by
  have h : Domain 0 = Set.univ := by
    ext t
    simp [Domain,OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [period_formula _ _ (fun _ => s pt) contDiff_const
    (fun t => congrArg s (zero_unique t)),h,setIntegral_univ,
    Measure.volume_pi_eq_dirac (0:Param 0),integral_dirac]
  rfl

lemma period_exact {f : HSpace n → ℂ} (sf : ContDiff ℝ ∞ f)
    {s : Simplex 1 (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv (asZero f)) s =
      f (s (_root_.stdSimplex.vertex 1)) - f (s (_root_.stdSimplex.vertex 0)) := by
  rw [← stokes_simplex (contDiff_infty.mp (asZero_sm sf) 1) hs,Fin.sum_univ_two]
  simp [period_point,first_face,second_face,sub_eq_add_neg]

lemma on_smooth {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {K : Set (HSpace n)} (e : ∀ t, s t ∈ K)
    {α β : AmbientForm (HSpace n) q}
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g α x = back g β x) :
    simplexPeriod α s = simplexPeriod β s := by
  classical
  have sm : IsSmoothChain (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ hs
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have hu : ChainIn K (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ e
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have calc' := period_tangent hu sm h
  rw [← periods_eq,← periods_eq] at calc'
  simpa [periods,Finsupp.linearCombination_single] using calc'

lemma period_sub {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {P Q : AmbientForm (HSpace n) q} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    simplexPeriod (P - Q) s = simplexPeriod P s - simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  have it {A : AmbientForm (HSpace n) q} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain q) := by
    have c := (ContinuousAlternatingMap.apply ℝ (Param q) ℂ basisVec).continuous.comp
      (back_smooth dg sa).continuous
    exact c.continuousOn.integrableOn_compact (VerifiedStokes.W863SimplexSlice.compact_domain q)
  rw [period_formula _ _ _ dg eg,period_formula _ _ _ dg eg,period_formula _ _ _ dg eg]
  exact integral_sub (it sp) (it sq)

namespace Data
variable (A B : Data X d θ)

lemma cap_eq (a : X ∩ W ⊆ A.region) (b : Chain 2 (HSpace n))
    (hb : ChainIn (X ∩ W) b) (sb : IsSmoothChain b) :
    periods A.form (boundary 1 b) = period θ b := by
  rw [stokes_chain (contDiff_infty.mp A.smooth 1) sb,periods_eq]
  apply period_tangent hb sb
  intro p sp x ex
  exact A.tangent sp (ex.mono fun _ u => ⟨u.1,a u⟩)

lemma endpoint {f : HSpace n → ℂ} (m : A.Transition B W f)
    (s : Simplex 1 (HSpace n)) (hs : IsSmoothSimplex s) (h : ∀ t, s t ∈ X ∩ W) :
    periods B.form (Finsupp.single s 1) - periods A.form (Finsupp.single s 1) =
    f (s (_root_.stdSimplex.vertex 1)) - f (s (_root_.stdSimplex.vertex 0)) := by
  simp only [periods,Finsupp.linearCombination_single,one_smul]
  rw [← period_sub hs B.smooth A.smooth,← on_smooth hs h m.2.2,period_exact m.1 hs]

end Data

end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {ι : Type} [Fintype ι]

def sq (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

def dot (x y : ι → ℂ) : ℝ :=
  ∑ i, ((x i).re * (y i).re + (x i).im * (y i).im)

lemma sq_nonneg' (x : ι → ℂ) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_le (x : ι → ℂ) : ‖x‖^2 ≤ sq x := by
  have hn : 0 ≤ Real.sqrt (sq x) := Real.sqrt_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (sq x) := by
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f:=fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt (sq_nonneg' x),norm_nonneg x]

lemma abs_dot_le (x y : ι → ℂ) :
    |dot x y| ≤ (2 * (Fintype.card ι:ℝ)) * ‖x‖ * ‖y‖ := by
  have coord {x y : ℂ} : |x.re*y.re+x.im*y.im| ≤ 2 * ‖x‖ * ‖y‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (Complex.abs_re_le_norm x) (Complex.abs_re_le_norm y)
      (abs_nonneg _) (norm_nonneg _)
    have g := mul_le_mul (Complex.abs_im_le_norm x) (Complex.abs_im_le_norm y)
      (abs_nonneg _) (norm_nonneg _)
    linarith
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, 2 * ‖x‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun i _ => coord.trans ?_
      gcongr
      · exact norm_le_pi_norm _ _
      · exact norm_le_pi_norm _ _
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

lemma expand (x y p : ι → ℂ) :
    sq (y-p) = sq (x-p)+2*dot (x-p) (y-x)+sq (y-x) := by
  unfold sq dot
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

lemma dot_add (x y z : ι → ℂ) : dot x (y+z) = dot x y + dot x z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Complex.add_re,Complex.add_im]
  ring

lemma dot_smul (x y : ι → ℂ) (t : ℝ) : dot x (t • y) = t * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

lemma dot_zero (x : ι → ℂ) : dot x 0 = 0 := by simp [dot]

lemma dot_sub (x y z : ι → ℂ) : dot x (y-z) = dot x y - dot x z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← dot_add,sub_add_cancel]

lemma open_sq (p : ι → ℂ) (r : ℝ) : IsOpen {y | sq (y-p) < r} := by
  apply isOpen_lt _ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).sub continuous_const).norm.pow _)

end ProjectorCover
end








open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {p : E}

lemma taylor_bound (cv : Convex ℝ s) (df : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℝ f) s)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ (K:ℝ)*‖y-x‖^2 := by
  rw [_root_.sq,← mul_assoc]
  have sub := cv.segment_subset hx hy
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => df z (sub hz)) ?_ (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  intro z hz
  have e := lip.dist_le_mul z (sub hz) x hx
  rw [dist_eq_norm,dist_eq_norm] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  have hs : segment ℝ x y ⊆ closedBall x ‖y-x‖ :=
    (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall,dist_eq_norm])
  simpa only [mem_closedBall,dist_eq_norm] using hs hz

lemma local_estimates [FiniteDimensional ℝ E] (df : ContDiffAt ℝ 2 f p)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ (C : ℝ) (K : ℝ≥0) (r : ℝ), 0 < C ∧ 0 < r ∧
      (∀ x ∈ ball p r, DifferentiableAt ℝ f x) ∧
      LipschitzOnWith K (fderiv ℝ f) (ball p r) ∧
      ∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖y-x‖ ≤ C * ‖f y-f x‖ := by
  let D := fderiv ℝ f p
  obtain ⟨A,hA,bound⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have pa : 0 < (A:ℝ) := by exact_mod_cast hA
  obtain ⟨K,T,nb,lip⟩ := (df.fderiv_right (m:=1) le_rfl).exists_lipschitzOnWith
  have pos : 0 < 1/(2*(A:ℝ)) := by positivity
  have regular : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x :=
    (df.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have close : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ f x-D‖ < 1/(2*(A:ℝ)) := by
    have h := (df.continuousAt_fderiv (by norm_num)).tendsto
    simpa only [mem_ball,dist_eq_norm,D] using h.eventually (ball_mem_nhds _ pos)
  obtain ⟨r,pr,s⟩ := Metric.mem_nhds_iff.mp (inter_mem nb (regular.and close))
  have ok (x : E) (hx : x ∈ ball p r) : DifferentiableAt ℝ f x := (s hx).2.1
  refine ⟨2*(A:ℝ),K,r,by positivity,pr,ok,lip.mono (fun _ h => (s h).1),?_⟩
  intro x hx y hy
  have a := (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le'
    ok (φ:=D) (C:=1/(2*(A:ℝ))) (fun _ hz => (s hz).2.2.le) hx hy
  have v := bound.le_mul_dist y x
  change dist y x ≤ (A:ℝ) * dist (D y) (D x) at v
  rw [dist_eq_norm,dist_eq_norm,← map_sub] at v
  have b : ‖D (y-x)‖ ≤ ‖f y-f x‖ + 1/(2*(A:ℝ))*‖y-x‖ := by
    have h := norm_sub_le (f y-f x) (f y-f x-D (y-x))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add le_rfl a)
  have e := v.trans (mul_le_mul_of_nonneg_left b pa.le)
  rw [mul_add,← mul_assoc,show (A:ℝ)*(1/(2*(A:ℝ))) = 1/2 by field_simp] at e
  linarith

end ProjectorCover
end




open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f : E → ι → ℂ} {s : Set E} {p : E} {C R : ℝ} {K : ℝ≥0}

/-- A supporting linear functional for the squared distance in chart coordinates. -/
lemma tangent_lower (cv : Convex ℝ s) (df : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (lip : LipschitzOnWith K (fderiv ℝ f) s) (_pos : 0 < C)
    (inv : ∀ x ∈ s, ∀ y ∈ s, ‖y-x‖ ≤ C * ‖f y-f x‖)
    (pr : 0 < R) (small : (2 * (2*(Fintype.card ι:ℝ)) * K * C^2) * R < 1)
    (q : ι → ℂ) (x : E) (hx : x ∈ s) (near : ‖f x-q‖ ≤ R)
    (y : E) (hy : y ∈ s) :
    sq (f x-q)+2*dot (f x-q) (fderiv ℝ f x (y-x)) ≤ sq (f y-q) := by
  let e := f y-f x-fderiv ℝ f x (y-x)
  have h1 : ‖e‖ ≤ K*(C * ‖f y-f x‖)^2 := by
    refine (taylor_bound cv df lip x hx y hy).trans ?_
    gcongr
    exact inv x hx y hy
  have h2 : 2*|dot (f x-q) e| ≤ sq (f y-f x) := by
    calc
      _ ≤ 2 * ((2*(Fintype.card ι:ℝ)) * R * (K*(C * ‖f y-f x‖)^2)) := by
        refine (mul_le_mul_of_nonneg_left (abs_dot_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
        gcongr
      _ = ((2 * (2*(Fintype.card ι:ℝ)) * K * C^2) * R) * ‖f y-f x‖^2 := by ring
      _ ≤ 1 * ‖f y-f x‖^2 := mul_le_mul_of_nonneg_right small.le (sq_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact norm_sq_le _
  have h3 := neg_le_abs (dot (f x-q) e)
  have d : dot (f x-q) e =
      dot (f x-q) (f y-f x) - dot (f x-q) (fderiv ℝ f x (y-x)) := dot_sub _ _ _
  rw [expand (f x) (f y) q]
  linarith

lemma pulled_convex (cv : Convex ℝ s) (df : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (lip : LipschitzOnWith K (fderiv ℝ f) s) (pos : 0 < C)
    (inv : ∀ x ∈ s, ∀ y ∈ s, ‖y-x‖ ≤ C * ‖f y-f x‖)
    (pr : 0 < R) (small : (2 * (2*(Fintype.card ι:ℝ)) * K * C^2) * R < 1)
    (q : ι → ℂ) (near : ∀ x ∈ s, ‖f x-q‖ ≤ R) (ρ : ℝ) :
    Convex ℝ {x ∈ s | sq (f x-q) < ρ} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb sum
  let z := a • x + b • y
  have hz : z ∈ s := cv hx.1 hy.1 ha.le hb.le sum
  have h := tangent_lower cv df lip pos inv pr small q z hz (near z hz)
  have l := mul_lt_mul_of_pos_left ((h x hx.1).trans_lt hx.2) ha
  have r := mul_lt_mul_of_pos_left ((h y hy.1).trans_lt hy.2) hb
  have w : a • (x-z) + b • (y-z) = (0:E) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul]
    exact sub_self _
  have drop := congrArg (fun g => dot (f z-q) (fderiv ℝ f z g)) w
  simp only [map_add,map_smul,map_zero,dot_add,dot_smul,dot_zero] at drop
  refine ⟨hz,?_⟩
  change sq (f z-q) < ρ
  have e := congrArg (fun t => t * sq (f z-q)) sum
  have d := congrArg (fun t => t * ρ) sum
  linarith
/-- One convex coordinate domain suffices for all nearby centers, with
no restriction on the squared radius until we select the cover. -/
lemma uniform_convex [FiniteDimensional ℝ E]
    (df : ContDiffAt ℝ 2 f p) (inj : Function.Injective (fderiv ℝ f p))
    {T : Set E} (nb : T ∈ 𝓝 p) :
    ∃ s : Set E, IsOpen s ∧ p ∈ s ∧ s ⊆ T ∧ Convex ℝ s ∧
      ∃ R > (0:ℝ), ∀ q ∈ ball (f p) R, ∀ ρ : ℝ,
        Convex ℝ {x ∈ s | sq (f x-q) < ρ} := by
  obtain ⟨C,K,r,pos,pr,der,lip,inv⟩ := local_estimates df inj
  obtain ⟨R,hR,small⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1)
    (2 * (2*(Fintype.card ι:ℝ)) * K * C^2)
  have hc := df.continuousAt
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem nb (inter_mem (ball_mem_nhds p pr) (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hR)))))
  have b : ball p s ⊆ ball p r := fun _ h => (sub h).2.1
  refine ⟨ball p s,isOpen_ball,mem_ball_self ps,fun _ h => (sub h).1,convex_ball _ _,R/2,half_pos hR,?_⟩
  intro q hq ρ
  refine pulled_convex (convex_ball _ _) (fun x h => der x (b h)) (lip.mono b) pos
    (fun x h y h' => inv x (b h) y (b h')) hR small q ?_ ρ
  intro x h
  rw [← dist_eq_norm]
  have u : dist (f x) (f p) < R/2 := (sub h).2.2
  have v : dist q (f p) < R/2 := hq
  linarith [dist_triangle_right (f x) q (f p)]

end ProjectorCover
end



open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ProjectorCover


variable {n : ℕ} {X : Set (HSpace n)}

lemma small {x y : HSpace n} {ε : ℝ} (pe : 0 < ε) (h : sq (y - x) < ε^2) :
    dist y x < ε := by
  rw [dist_eq_norm]
  nlinarith [norm_sq_le (y-x),norm_nonneg (y-x)]

lemma finite_cover (compact : IsCompact X) (ε : ℝ) (pe : 0 < ε) :
    ∃ (r : ℕ) (c : Fin r → X), X ⊆ ⋃ i, {y | sq (y - (c i).val) < ε^2} := by
  classical
  let U : X → Set (HSpace n) := fun x => {y | sq (y - x.val) < ε^2}
  have cover : X ⊆ ⋃ x, U x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change sq (x-x) < ε^2
    simpa [sq] using pow_pos pe 2
  obtain ⟨s,h⟩ := compact.elim_finite_subcover U (fun _ => open_sq _ _) cover
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => (e i).val,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (h hy)
  obtain ⟨i,hi⟩ := e.surjective (⟨x,hx⟩ : s)
  apply mem_iUnion.mpr
  refine ⟨i,?_⟩
  change y ∈ U (e i).val
  rw [hi]
  exact hxy

end ProjectorCover
end

end

section

open Set Filter Function Metric
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
open GraphTransfer ScalarDisk ProjectorCover
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}

/-- The primitive and a radius of convexity are chosen at the same point. -/
theorem around (hX : SmoothProj n d X) (hθ : GoodTwo X d θ) (x : HSpace n) (m : x ∈ X) :
    ∃ (A : Data X d θ) (B : Set (HSpace n)), IsOpen B ∧ x ∈ B ∧ B ⊆ A.region ∧
      ∀ c ∈ B, ∀ r : ℝ, Convex ℝ (A.domain {y | ProjectorCover.sq (y-c) < r}) := by
  obtain ⟨C,xv⟩ := charts hX x m
  obtain ⟨hu,px⟩ := C.right _ ⟨m,xv⟩
  have sm := back_smooth C.sm (contDiff_infty.mpr hθ.1)
  have h : ∀ᶠ y in 𝓝 (C.Q x), extDeriv (back C.P θ) y = 0 ∧ invariant (back C.P θ) y := by
    filter_upwards [C.hol.1.mem_nhds hu] with y hy
    exact compatible hθ C _ hy
  obtain ⟨β,sβ,hβ⟩ := local_primitive sm h
  obtain ⟨D,op,hd,sub,_,R,hr,cv⟩ :=
    uniform_convex (contDiff_infty.mp C.sm 2).contDiffAt (C.inj hu)
      (inter_mem (C.hol.1.mem_nhds hu) hβ)
  let A : Data X d θ :=
    ⟨C,D,op,fun _ hd' => (sub hd').1,β,sβ,fun _ hd' => (sub hd').2.1,fun _ hd' => (sub hd').2.2⟩
  refine ⟨A,A.region ∩ ball x R,A.open_region.inter isOpen_ball,⟨⟨xv,hd⟩,mem_ball_self hr⟩,
    inter_subset_left,?_⟩
  rw [px] at cv
  exact fun c hc r => cv c hc.2 r

def Aligned {r : ℕ} (U : Fin r → Set (HSpace n)) (A : Fin r → Data X d θ) :=
  (∀ i, X ∩ U i ⊆ (A i).region) ∧ (∀ i, Convex ℝ ((A i).domain (U i))) ∧
  ∀ i j, (X ∩ (U i ∩ U j)).Nonempty → Convex ℝ ((A i).domain (U i ∩ U j))

lemma domain_inter (A : Data X d θ) (U V : Set (HSpace n)) :
    A.domain (U ∩ V) = A.domain U ∩ A.domain V := by
  ext x
  simp [Data.domain]
  tauto

theorem finite (hX : SmoothProj n d X) (hθ : GoodTwo X d θ) :
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)) (A : Fin r → Data X d θ),
      (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧ Aligned U A := by
  have compact := projective_compact hX.1
  choose A B op inside sub cv using fun x : X => around hX hθ _ x.property
  obtain ⟨a,ha,leb⟩ := lebesgue_number_lemma_of_metric compact op
    (fun x hx => mem_iUnion.mpr ⟨(⟨x,hx⟩ : X),inside _⟩)
  let ε := a/3
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨r,c,cov⟩ := finite_cover compact ε pe
  let U := fun i => {y | ProjectorCover.sq (y - (c i).val) < ε^2}
  choose L hL using fun i => leb _ (c i).property
  have tight (i : Fin r) {y} (h : y ∈ U i) : dist y (c i).val < ε := small pe h
  have cv1 (i) : Convex ℝ ((A (L i)).domain (U i)) :=
    cv (L i) _ (hL i (mem_ball_self ha)) _
  refine ⟨r,U,fun i => A (L i),fun _ => open_sq _ _,cov,?_,cv1,?_⟩
  · intro i y hy
    exact sub _ (hL i ((tight i hy.2).trans (show ε < a by unfold ε;linarith)))
  · rintro i j ⟨x,hx,h1,h2⟩
    have cc : (c j).val ∈ B (L i) := by
      apply hL
      rw [mem_ball]
      have e := dist_triangle_left (c j).val (c i).val x
      linarith [tight i h1,tight j h2,show 2*ε < a by unfold ε;linarith]
    rw [domain_inter]
    exact (cv1 i).inter (cv _ _ cc _)

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863BernsteinNatural
namespace LocalPotential
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {K : Set E}

def units (s : Simplex k E) : Chain k E := Finsupp.single s 1

def allowed (k : ℕ) (K : Set E) : Submodule ℚ (Chain k E) :=
  Finsupp.supported ℚ ℚ {s | IsSmoothSimplex s ∧ ∀ t, s t ∈ K}

lemma allowed_iff (b : Chain k E) : b ∈ allowed k K ↔ IsSmoothChain b ∧ ChainIn K b := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h => ⟨fun _ e => (h (Finsupp.mem_support_iff.mpr e)).1,
                    fun _ e => (h (Finsupp.mem_support_iff.mpr e)).2⟩,
    fun h _ e => ⟨h.1 _ (Finsupp.mem_support_iff.mp e),h.2 _ (Finsupp.mem_support_iff.mp e)⟩⟩

lemma unit_mem {s : Simplex k E} (h : IsSmoothSimplex s) (e : ∀ x, s x ∈ K) :
    units s ∈ allowed k K := by
  classical
  rw [allowed,Finsupp.mem_supported]
  intro t ht
  by_cases eq : t = s
  · subst t
    exact ⟨h,e⟩
  · exact (Finsupp.mem_support_iff.mp ht (Finsupp.single_eq_of_ne eq)).elim

lemma w1 (t : BarySimplex 1) : t.val 1 ∈ Icc (0:ℝ) 1 := by
  have h := t.property.2
  rw [Fin.sum_univ_two] at h
  exact ⟨t.property.1 _,by linarith [t.property.1 0]⟩

def edge (f : ℝ → E) (c : Continuous f) : Simplex 1 E :=
  ⟨fun t => f (t.val 1),c.comp ((continuous_apply _).comp continuous_subtype_val)⟩

lemma edge_smooth {f : ℝ → E} (s : ContDiff ℝ ∞ f) : IsSmoothSimplex (edge f s.continuous) :=
  ⟨fun p => f (p 0),contDiff_infty.mp (s.comp (contDiff_apply ℝ ℝ (0:Fin 1))),fun _ => rfl⟩

omit [NormedSpace ℝ E] in
lemma edge_src (f : ℝ → E) (c : Continuous f) : edge f c (_root_.stdSimplex.vertex 0) = f 0 := by
  simp [edge]

omit [NormedSpace ℝ E] in
lemma edge_tgt (f : ℝ → E) (c : Continuous f) : edge f c (_root_.stdSimplex.vertex 1) = f 1 := by
  simp [edge]

def upper (F : ℝ × ℝ → E) (h : ContDiff ℝ ∞ F) : Simplex 2 E :=
  ⟨fun t => F (t.val 2,t.val 1+t.val 2),h.continuous.comp (by
    have c (i : Fin 3) : Continuous (fun x : BarySimplex 2 => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (c 2).prodMk ((c 1).add (c 2)))⟩

lemma upper_mem {F : ℝ × ℝ → E} (h : ContDiff ℝ ∞ F)
    (m : ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, F (t,r) ∈ K) :
    units (upper F h) ∈ allowed 2 K := by
  apply unit_mem
  · exact ⟨fun p => F (p 1,p 0+p 1),contDiff_infty.mp
      (h.comp ((contDiff_apply ℝ ℝ (1:Fin 2)).prodMk
        ((contDiff_apply ℝ ℝ (0:Fin 2)).add (contDiff_apply ℝ ℝ (1:Fin 2))))),fun _ => rfl⟩
  · intro u
    have z := u.property.2
    rw [Fin.sum_univ_three] at z
    have a := u.property.1 0
    have b := u.property.1 1
    have c := u.property.1 2
    exact m _ ⟨c,by linarith⟩ _ ⟨add_nonneg b c,by linarith⟩

lemma sides {F : ℝ × ℝ → E} (h : ContDiff ℝ ∞ F) :
    simplexFace (upper F h) 0 =
      edge (fun t => F (t,1)) (h.continuous.comp (continuous_id.prodMk continuous_const)) ∧
    simplexFace (upper F h) 1 =
      edge (fun t => F (t,t)) (h.continuous.comp (continuous_id.prodMk continuous_id)) ∧
    simplexFace (upper F h) 2 =
      edge (fun t => F (0,t)) (h.continuous.comp (continuous_const.prodMk continuous_id)) := by
  refine ⟨?_,?_,?_⟩ <;> apply ContinuousMap.ext <;> intro u
  all_goals
    have a := u.property.2
    rw [Fin.sum_univ_two] at a
    simp [simplexFace,upper,edge,map_coord,Fin.sum_univ_two,Fin.succAbove,a]

lemma boundary_upper {F : ℝ × ℝ → E} (h : ContDiff ℝ ∞ F) :
    boundary 1 (units (upper F h)) =
      units (edge (fun t => F (t,1)) (h.continuous.comp (continuous_id.prodMk continuous_const))) -
      units (edge (fun t => F (t,t)) (h.continuous.comp (continuous_id.prodMk continuous_id))) +
      units (edge (fun t => F (0,t)) (h.continuous.comp (continuous_const.prodMk continuous_id))) := by
  rw [units,boundary,Finsupp.linearCombination_single,one_smul,Fin.sum_univ_three,
    (sides h).1,(sides h).2.1,(sides h).2.2]
  simp [units,sub_eq_add_neg]

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open VerifiedStokes.W863SimplexInterior
namespace LocalPotential
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {H : E × ℝ → E}

/-- A smooth contraction whose value at time zero is constant on K. -/
structure Contraction (K : Set E) where
  H : E × ℝ → E
  sm : ContDiff ℝ ∞ H
  mem : ∀ x ∈ K, ∀ r ∈ Icc (0:ℝ) 1, H (x,r) ∈ K
  x : E
  mx : x ∈ K
  z : ∀ y ∈ K, H (y,0) = x
  e : ∀ y ∈ K, H (y,1) = y

namespace Contraction
variable (C : Contraction K)

def seg (y : E) : Simplex 1 E :=
  edge (fun t => C.H (y,t)) (C.sm.continuous.comp (continuous_const.prodMk continuous_id))

def join : Chain 0 E →ₗ[ℚ] Chain 1 E :=
  Finsupp.linearCombination ℚ (fun v => units (C.seg (v pt)))

lemma join_d (s : Simplex 1 E) :
    C.join (boundary 0 (units s)) =
      units (C.seg (s (_root_.stdSimplex.vertex 1))) -
      units (C.seg (s (_root_.stdSimplex.vertex 0))) := by
  rw [units,boundary,Finsupp.linearCombination_single,one_smul,Fin.sum_univ_two,
    map_add,join,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
    first_face,second_face]
  simp [sub_eq_add_neg]

lemma edge_as {s : Simplex 1 E} (h : IsSmoothSimplex s) (m : ∀ t, s t ∈ K) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ (∀ u : BarySimplex 1, g (u.val 1) = s u) ∧
    ∀ t ∈ Icc (0:ℝ) 1, g t ∈ K := by
  obtain ⟨e,d,he⟩ := h
  let g (t : ℝ) := e (fun _ => t)
  have sg : ContDiff ℝ ∞ g := (contDiff_infty.mpr d).comp
    (contDiff_pi.mpr fun _ => contDiff_id)
  have eq (t : BarySimplex 1) : g (t.val 1) = s t := by
    have r : (fun _ : Fin 1 => t.val 1) = fun i : Fin 1 => t.val i.succ := by
      funext i
      fin_cases i
      rfl
    exact (congrArg e r).trans (he _)
  refine ⟨g,sg,eq,?_⟩
  intro r hr
  let u : Param 1 := fun _ => r
  have mu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex 1 := ⟨fun _ => hr.1,by simpa [u] using hr.2⟩
  have eq' : (bary u mu).val 1 = r := congrFun (affine_bary u mu) 0
  exact ((congrArg g eq').symm.trans (eq _)).symm ▸ m (bary u mu)

/-- Use both oriented triangles and the constant 2-simplex. The constant
edge does not vanish in the unnormalized chain complex. -/
lemma fill_edge {s : Simplex 1 E} (h : IsSmoothSimplex s) (m : ∀ t, s t ∈ K) :
    ∃ b ∈ allowed 2 K, boundary 1 b = units s - C.join (boundary 0 (units s)) := by
  obtain ⟨g,sg,eq,mg⟩ := edge_as h m
  have z : g 0 = s (_root_.stdSimplex.vertex 0) := by
    simpa using eq (_root_.stdSimplex.vertex 0)
  have o : g 1 = s (_root_.stdSimplex.vertex 1) := by
    simpa using eq (_root_.stdSimplex.vertex 1)
  let F := fun t : ℝ × ℝ => C.H (g t.1,t.2)
  let G := fun t : ℝ × ℝ => C.H (g t.2,t.1)
  let Z := fun _ : ℝ × ℝ => C.x
  have f : ContDiff ℝ ∞ F := C.sm.comp ((sg.comp contDiff_fst).prodMk contDiff_snd)
  have w : ContDiff ℝ ∞ G := C.sm.comp ((sg.comp contDiff_snd).prodMk contDiff_fst)
  have c : ContDiff ℝ ∞ Z := contDiff_const
  have mf := upper_mem f (K:=K) (fun t ht r hr => C.mem _ (mg t ht) r hr)
  have mw := upper_mem w (K:=K) (fun t ht r hr => C.mem _ (mg r hr) t ht)
  have mc := upper_mem c (K:=K) (fun _ _ _ _ => C.mx)
  refine ⟨_,(allowed 2 K).add_mem ((allowed 2 K).sub_mem mf mw) mc,?_⟩
  rw [map_add,map_sub,boundary_upper f,boundary_upper w,boundary_upper c,C.join_d]
  have a : edge (fun t => F (t,1)) (f.continuous.comp
      (continuous_id.prodMk continuous_const)) = s := by
    apply ContinuousMap.ext
    intro t
    change C.H (g (t.val 1),1) = s t
    rw [eq,C.e _ (m _)]
  have b : edge (fun t => F (0,t)) (f.continuous.comp
      (continuous_const.prodMk continuous_id)) = C.seg (s (_root_.stdSimplex.vertex 0)) := by
    apply ContinuousMap.ext
    intro t
    change C.H (g 0,t.val 1) = C.H (_,t.val 1)
    rw [z]
  have d : edge (fun t => G (t,1)) (w.continuous.comp
      (continuous_id.prodMk continuous_const)) = C.seg (s (_root_.stdSimplex.vertex 1)) := by
    apply ContinuousMap.ext
    intro t
    change C.H (g 1,t.val 1) = C.H (_,t.val 1)
    rw [o]
  have e : edge (fun t => G (0,t)) (w.continuous.comp
      (continuous_const.prodMk continuous_id)) = edge (fun _ => C.x) continuous_const := by
    apply ContinuousMap.ext
    intro t
    exact C.z _ (mg _ (w1 t))
  rw [a,b,d,e]
  dsimp only [F,G,Z]
  abel

include C in
theorem fill (v : Chain 1 E) (hv : ChainIn K v) (sv : IsSmoothChain v) (zv : IsCycle v) :
    ∃ b, ChainIn K b ∧ IsSmoothChain b ∧ boundary 1 b = v := by
  let L := (LinearMap.id : Chain 1 E →ₗ[ℚ] Chain 1 E) - C.join.comp (boundary 0)
  let T := (allowed 2 K).map (boundary 1)
  have mem : L v ∈ T := by
    have e : v = ∑ s ∈ v.support, v s • units s := by
      simp only [units,Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single v).symm
    rw [e,map_sum]
    apply T.sum_mem
    intro s hs
    rw [map_smul]
    apply T.smul_mem
    have n := Finsupp.mem_support_iff.mp hs
    obtain ⟨b,hb,db⟩ := C.fill_edge (sv _ n) (hv _ n)
    exact ⟨b,hb,db⟩
  have d : boundary 0 v = 0 := zv
  have eq : L v = v := by simp [L,d]
  rw [eq] at mem
  obtain ⟨b,hb,db⟩ := mem
  have r := (allowed_iff _).mp hb
  exact ⟨b,r.2,r.1,db⟩

end Contraction
end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2
open HodgeHelpers
open GraphTransfer ScalarDisk
open VerifiedStokes.SimplexStokes
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {W : Set (HSpace n)}

namespace Data
variable (A : Data X d θ)

def line (x : HSpace n) (z : HSpace n × ℝ) :=
  A.C.P (A.C.Q x + z.2 • (A.C.Q z.1 - A.C.Q x))

lemma line_smooth (x : HSpace n) : ContDiff ℝ ∞ (A.line x) :=
  A.C.sm.comp (contDiff_const.add
    (contDiff_snd.smul ((A.C.sq.comp contDiff_fst).sub contDiff_const)))

def contract (a : X ∩ W ⊆ A.region) (cv : Convex ℝ (A.domain W))
    (x) (hx : x ∈ X ∩ W) : Contraction (X ∩ W) where
  H := A.line x
  sm := A.line_smooth x
  mem := by
    intro y hy r hr
    have e := cv.add_smul_sub_mem (A.region_test a hx) (A.region_test a hy) hr
    exact ⟨(A.in_patch e.1).1,e.2⟩
  x := x
  mx := hx
  z := by
    intro y hy
    simpa only [line,zero_smul,add_zero] using (A.recover ⟨hx.1,a hx⟩).2
  e := by
    intro y hy
    simpa [line] using (A.recover ⟨hy.1,a hy⟩).2

theorem bounds (a : X ∩ W ⊆ A.region) (cv : Convex ℝ (A.domain W))
    (v : Chain 1 (HSpace n)) (hv : ChainIn (X ∩ W) v) (sv : IsSmoothChain v) (zv : IsCycle v) :
    ∃ b, ChainIn (X ∩ W) b ∧ IsSmoothChain b ∧ boundary 1 b = v := by
  by_cases hm : (X ∩ W).Nonempty
  · obtain ⟨x,hx⟩ := hm
    exact (A.contract a cv x hx).fill v hv sv zv
  · have e : v = 0 := by
      ext s
      by_contra h
      exact hm ⟨_,hv s h (_root_.stdSimplex.vertex 0)⟩
    refine ⟨0,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,?_⟩
    rw [map_zero,e]

theorem arc (a : X ∩ W ⊆ A.region) (cv : Convex ℝ (A.domain W))
    (x) (hx : x ∈ X ∩ W) (y) (hy : y ∈ X ∩ W) :
    ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧ (∀ t, s t ∈ X ∩ W) ∧
      s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y := by
  let C := A.contract a cv x hx
  have f : ContDiff ℝ ∞ (fun r : ℝ => C.H (y,r)) := C.sm.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨C.seg y,edge_smooth f,fun t => C.mem y hy _ (w1 t),
    (edge_src _ _).trans (C.z y hy),(edge_tgt _ _).trans (C.e y hy)⟩
end Data

/-- Construct all objects of the registered local primitives step.
The rational chain convention keeps constant simplices throughout. -/
theorem solve : OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2.H2 := by
  intro n k X hX θ hθ
  obtain ⟨r,U,A,op,cov,inside,cv,pairs⟩ := finite hX (θ:=θ) hθ
  have tf (i j) : ∃ f, (A i).Transition (A j) (U i ∩ U j) f :=
    (A i).transition (A j) ((op i).inter (op j))
      (fun _ h => inside i ⟨h.1,h.2.1⟩) (fun _ h => inside j ⟨h.1,h.2.2⟩) (pairs i j)
  choose f pf using tf
  refine ⟨r,U,fun i => periods (A i).form,f,op,cov,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (A i).bounds (inside i) (cv i)
  · intro i j l x hx y hy
    let W := (U i ∩ U j) ∩ (U i ∩ U l)
    have eq : X ∩ U i ∩ U j ∩ U l = X ∩ W := by
      ext t
      simp only [W,mem_inter_iff]
      tauto
    rw [eq] at hx hy ⊢
    have c : Convex ℝ ((A i).domain W) := by
      unfold W
      rw [domain_inter]
      exact (pairs i j ⟨x,hx.1,hx.2.1⟩).inter (pairs i l ⟨x,hx.1,hx.2.2⟩)
    exact (A i).arc (fun _ h => inside i ⟨h.1,h.2.1.1⟩) c x hx y hy
  · exact fun i => (A i).cap_eq (inside i)
  · exact fun i j => (pf i j).1.continuous.continuousOn
  · intro i j V g hg x hx hit
    exact (pf i j).2.1 _ _ hg _ hx hit
  · intro i j s hs he
    apply (A i).endpoint (A j) (pf i j) s hs
    intro t
    exact ⟨(he t).1.1,(he t).1.2,(he t).2⟩

end
end LocalPotential

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H1_R2.H2 := by
  exact LocalPotential.solve
