import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H2
-- Credit: @William7743

/-!
# Off-diagonal periods and smooth plots in a singular support

Statement by @Hennyrick, R3 by @zxcipo753, R3.H2.R1 by @Falcury.
This is a conditional reduction of the vanishing step. It does not
construct an algebraic support from a Hodge class.

H1 is smooth neighborhood approximation for a compact projective set.
Classically restrict a neighborhood retraction to a compact neighborhood
before applying Fernando and Ghiloni, Smooth Approximations in PL Geometry,
Theorem 1.15, https://arxiv.org/abs/1805.10834. The map on this compact
domain is proper. One can cut off an ambient extension on a smaller open set.
H2 is a controlled chain comparison for the smooth ambient variety.
H3 asks for a linear extension of closed periods across continuous fillings.
All three are explicit premises of this file.

The affine polynomial dependence bound is proved below. Chevalley and
the Nullstellensatz show that a polynomial image without relations
contains a Euclidean ball. Successive avoidance of the minimal primes
of the cone omits a point of every product of infinite coordinate sets
when the target dimension is too large.

No chart on the singular support is assumed. A full complex frame among
the real derivatives of a smooth plot would survive on a neighborhood.
Differentiation of a polynomial relation then gives a relation of lower
degree there. Normalizing a projective chart preserves its injective
differential, so the tangential image factors through at most k complex
coordinates. A nonreal rotation character now kills the top alternating
form. Finally compare two linear maps on the generators of Z and B
separately. The individual small-support relations need only be continuous.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

/-- Approximate the identity on the projective set by smooth maps taking
an open neighborhood into that same set. No bound on derivatives is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Y : Set (HSpace n)), ProjAlg n Y →
    ∀ ε : ℝ, 0 < ε → ∃ (U : Set (HSpace n)) (F : HSpace n → HSpace n),
      IsOpen U ∧ Y ⊆ U ∧ ContDiff ℝ ∞ F ∧ MapsTo F U Y ∧ ∀ x ∈ U, dist (F x) x < ε

/-- Smooth replacement in a nearby image. The domain can be any open
subset, with a uniform tolerance depending only on the smooth ambient X. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (U : Set (HSpace n)) (F : HSpace n → HSpace n),
        IsOpen U → ContDiff ℝ ∞ F → MapsTo F U X → (∀ x ∈ U, dist (F x) x < δ) →
        ∀ (j : ℕ) (a : Chain j (HSpace n)), ChainIn (X ∩ U) a → IsCycle a →
          ∃ q : Chain j (HSpace n), ChainIn (F '' U) q ∧ IsSmoothChain q ∧ IsCycle q ∧
            ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = a - q

/-- A smooth tangentially closed form induces a linear functional on
continuous chains, agreeing with its periods on smooth cycles. -/
def H3 : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ η : AmbientForm (HSpace n) j, ContDiff ℝ 1 η →
    (∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0) →
    ∃ L : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → L (boundary j b) = 0) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period η c


-- Projector calculations adapted from @AnilAlapati and @matthewalbert-tech.
namespace ConeChart
open OMA.S_wp_hodge_conjecture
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

end ConeChart

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Smooth lifts and the coordinate Cauchy argument of @tharunekam.
-- W863SmoothChartLift
/- Higher regularity of a continuous lift through an immersion. The projected
chart is locally invertible by the ordinary inverse function theorem on the
chart parameter space. The intrinsic coordinate map of a registered chart is
only assumed continuous. -/

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology ContDiff BigOperators

section Lift

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order local lift theorem. Only continuity at the base point is
needed to enter the domain of the inverse. A complete chart parameter space
suffices even when the ambient normed space is not complete. -/
theorem contDiffAt_lift {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  let q : P → P := fun u => L (f u)
  have hq : ContDiffAt ℝ r q (v x) := L.contDiff.contDiffAt.comp (v x) hf
  have hid : L.comp (fderiv ℝ f (v x)) =
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) (v x) := by
    rw [← hid]
    exact L.hasFDerivAt.comp (v x) (hf.differentiableAt hr).hasFDerivAt
  let inv := hq.localInverse dq hr
  have section_eq : ∀ᶠ y in 𝓝 (v x), inv (q y) = y :=
    (hq.hasStrictFDerivAt' dq hr).eventually_left_inverse
  have point : f (v x) = g x := he.self_of_nhds
  have hi : ContDiffAt ℝ r inv (L (g x)) := by
    rw [← point]
    exact hq.to_localInverse dq hr
  have local_eq : v =ᶠ[𝓝 x] fun y => inv (L (g y)) := by
    filter_upwards [hv section_eq, he] with y hy hey
    change f (v y) = g y at hey
    rw [← hey]
    exact hy.symm
  exact (hi.comp x (L.contDiff.contDiffAt.comp x hg)).congr_of_eventuallyEq local_eq

/-- All orders, including zero. In this formulation the local lift is
continuous on a neighborhood, precisely the zero-order regularity predicate. -/
theorem contDiffAt_lift_all {r : ℕ∞ω} {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContDiffAt ℝ 0 v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hv
  · exact contDiffAt_lift hr hf hg hv.continuousAt he L left

theorem contDiffAt_lift_of_injective [FiniteDimensional ℝ E] {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (inj : Function.Injective (fderiv ℝ f (v x))) : ContDiffAt ℝ r v x := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  exact contDiffAt_lift hr hf hg hv he L left

end Lift

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (ConeChart.normSum_ne_zero' hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz


end W863SmoothChartLift

-- W863CoordinateCauchy
/- A single Cauchy circle computes all coordinate derivatives at all nearby
centers. The integrals take values in a complete complex normed space. -/

namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

-- W863HolomorphicDerivative
/- Holomorphicity of the first coordinate derivative. Differentiate one fixed
Cauchy circle with respect to its complex center. A compact product of a
smaller closed center ball and the closed angular interval bounds all of
the operator-valued derivatives by one integrable constant. -/

namespace W863HolomorphicDerivative

open Set Metric Complex MeasureTheory Filter
open scoped Real Interval ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [ProperSpace A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem differentiableAt_circle {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (hD : ContinuousOn (fderiv ℂ f) U)
    (x v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ ball x R, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    DifferentiableAt ℂ (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) x := by
  let z := circleMap 0 R
  let k : ℝ → ℂ := fun t => (z t * I) * (1 / (z t)^2)
  let F₀ : A → ℝ → F := fun y t => k t • f (y + z t • v)
  let F₁ : A → ℝ → A →L[ℂ] F := fun y t => k t • fderiv ℂ f (y + z t • v)
  have cz : Continuous z := continuous_circleMap 0 R
  have nz (t : ℝ) : z t ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous k := (cz.mul continuous_const).mul
    (continuous_const.div (cz.pow 2) (fun t => pow_ne_zero _ (nz t)))
  have inz (y : A) (hy : y ∈ ball x R) (t : ℝ) : y + z t • v ∈ U :=
    inside y hy _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le t))
  have c₀ (y : A) (hy : y ∈ ball x R) : Continuous (F₀ y) :=
    ck.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  have c₁ (y : A) (hy : y ∈ ball x R) : Continuous (F₁ y) :=
    ck.smul (hD.comp_continuous (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  let K : Set (A × ℝ) := closedBall x (R/2) ×ˢ uIcc 0 (2*π)
  have compact : IsCompact K := (isCompact_closedBall x (R/2)).prod isCompact_uIcc
  have image : MapsTo (fun p : A × ℝ => p.1 + z p.2 • v) K U := by
    intro p hp
    exact inz p.1 ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hR)) p.2
  have cprod : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) K :=
    (ck.comp continuous_snd).continuousOn.smul (hD.comp
      (continuous_fst.add ((cz.comp continuous_snd).smul continuous_const)).continuousOn image)
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn cprod
  have deriv_center (y : A) (hy : y ∈ ball x R) (t : ℝ) :
      HasFDerivAt (fun w => F₀ w t) (F₁ y t) y := by
    have trans : HasFDerivAt (fun w : A => w + z t • v) (ContinuousLinearMap.id ℂ A) y :=
      (hasFDerivAt_id y).add_const _
    have df := (hf.differentiableAt (ho.mem_nhds (inz y hy t))).hasFDerivAt
    simpa [F₀, F₁, Function.comp_def, Pi.smul_def] using (df.comp y trans).const_smul (k t)
  have smaller : ball x (R/2) ⊆ ball x R :=
    ball_subset_ball (half_le_self hR.le)
  have H : HasFDerivAt (fun y => ∫ t : ℝ in 0..2*π, F₀ y t)
      (∫ t : ℝ in 0..2*π, F₁ x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F₀) (F' := F₁) (μ := volume) (bound := fun _ => M) (ball_mem_nhds x (half_pos hR))
    · filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
      exact (c₀ y (smaller hy)).aestronglyMeasurable
    · exact (c₀ x (mem_ball_self hR)).intervalIntegrable _ _
    · exact (c₁ x (mem_ball_self hR)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht y hy =>
        hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ y hy => deriv_center y (smaller hy) t
  change DifferentiableAt ℂ (fun y => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t •
      ((1 / (circleMap 0 R t)^2) • f (y + circleMap 0 R t • v))) x
  simp only [deriv_circleMap, smul_smul]
  exact H.differentiableAt

/-- The class of holomorphic maps on any open finite complex product is closed
under taking a first coordinate derivative. -/
theorem coordinate {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (i : Fin d) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) U := by
  have hD := (W863HolomorphicC1.contDiffOn_one ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
  intro x hx
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.coordinates ho hf hx
  let v : Fin d → ℂ := Pi.single i 1
  have disks (y : Fin d → ℂ) (hy : y ∈ ball x R) := (h y hy i).1
  have dc := differentiableAt_circle ho hf hD x v hR disks
  have H := dc.const_smul ((2 * π * I)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)

end W863HolomorphicDerivative

-- W863HolomorphicCharts
/- All finite regularities for holomorphic maps on finite products of complex
lines. The only analytic induction step is closedness under a first coordinate
derivative. In particular the actual registered chart parametrizations are
smooth as real maps in every complex dimension. -/

namespace W863HolomorphicCharts

open OMA.S_wp_hodge_conjecture Set Filter
open scoped ContDiff Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem finite_order {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    ContDiffOn ℂ r f U := by
  induction r generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have each (i : Fin d) :
        ContDiffOn ℂ r (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ih (f := fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (W863HolomorphicDerivative.coordinate ho hf i)
    have total : ContDiffOn ℂ r
        (fun x => ∑ i : Fin d, v i • fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smul (each i)
    exact total.congr fun x hx => by
      rw [fderivWithin_of_isOpen ho hx]
      exact W863HolomorphicC1.expand (fderiv ℂ f x) v

theorem complex_smooth {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun r => finite_order ho hf r

/-- Every registered holomorphic chart, including its real-projector
normalization, is smooth on its full open chart domain. -/
theorem projected {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z) :
    ContDiffOn ℝ ∞ (fun p => projPt (z p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply W863SmoothChartLift.projected_chart hl hp
  exact (((complex_smooth hl.1 hl.2.1).restrict_scalars ℝ) p hp).contDiffAt (hl.1.mem_nhds hp)

/-- A smooth ambient map with a continuous local lift to a registered
immersed chart automatically has smooth chart coordinates. -/
theorem lifted {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {G : A → HSpace n} {v : A → HChartSpace d} {x : A} (hp : v x ∈ U)
    (hG : ContDiffAt ℝ ∞ G x) (hv : ContinuousAt v x)
    (he : (fun p => projPt (z p)) ∘ v =ᶠ[𝓝 x] G)
    (inj : Function.Injective (fderiv ℝ (fun p => projPt (z p)) (v x))) :
    ContDiffAt ℝ ∞ v x :=
  W863SmoothChartLift.contDiffAt_lift_of_injective (by simp)
    ((projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)) hG hv he inj

end W863HolomorphicCharts

namespace TopRotation

theorem greater {a b : ℕ} (h : b < a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^a * (star z)^b = Complex.I := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (Nat.sub_pos_of_lt h)
  have unit : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.sub_pos_of_lt h).ne').mp
    rw [← norm_pow,hz,Complex.norm_I,one_pow]
  have one : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit,one_pow,Complex.ofReal_one]
  refine ⟨z,unit,?_⟩
  calc
    _ = z^((a-b)+b) * (star z)^b := by rw [Nat.sub_add_cancel h.le]
    _ = Complex.I := by rw [pow_add,mul_assoc,← mul_pow,one,one_pow,mul_one,hz]

theorem nonreal {a b : ℕ} (h : a ≠ b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (z^a * (star z)^b).im ≠ 0 := by
  rcases h.lt_or_gt with h|h
  · obtain ⟨z,unit,e⟩ := greater h
    have t := congrArg star e
    rw [star_mul,star_pow,star_star,star_pow] at t
    refine ⟨z,unit,?_⟩
    rw [t]
    simp
  · obtain ⟨z,unit,e⟩ := greater h
    exact ⟨z,unit,by rw [e]; simp⟩

theorem multiple {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (A : V [⋀^Fin m]→ₗ[ℝ] ℂ)
    (w : Fin m → V) : A w = (b.det w : ℂ) * A b := by
  have get (p : ℂ →ₗ[ℝ] ℝ) : p (A w) = p (A b) * b.det w := by
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (p.compAlternatingMap A)) w
  apply Complex.ext
  · simpa [Complex.mul_re,mul_comm] using get Complex.reLm
  · simpa [Complex.mul_im,mul_comm] using get Complex.imLm

theorem vanishes {d a b : ℕ}
    (A : (Fin d → ℂ) [⋀^Fin (2*d)]→ₗ[ℝ] ℂ)
    (ne : a ≠ b)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*d) → Fin d → ℂ, A (fun j => z • v j) =
      (z^a * (star z)^b) * A v) (v : Fin (2*d) → Fin d → ℂ) : A v = 0 := by
  have rank : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  let basis := Module.finBasisOfFinrankEq ℝ (Fin d → ℂ) rank
  obtain ⟨z,unit,nr⟩ := nonreal ne
  have e := h z unit basis
  rw [multiple basis A (fun j => z • basis j)] at e
  have h0 : A basis = 0 := by
    by_contra hn
    have eq := mul_right_cancel₀ hn e
    apply nr
    rw [← eq,Complex.ofReal_im]
  rw [multiple basis A v,h0,mul_zero]

end TopRotation


namespace AffineProjection
open Topology

/-- A constructible set in the spectrum of a domain is constant on
a nonempty basic open. -/
theorem constant_patch {R : Type} [CommRing R] [IsDomain R]
    {s : Set (PrimeSpectrum R)} (h : IsConstructible s) :
    ∃ f : R, f ≠ 0 ∧ ∃ P : Prop, ∀ q : PrimeSpectrum R,
      f ∉ q.asIdeal → (q ∈ s ↔ P) := by
  classical
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    rcases U.eq_empty_or_nonempty with eq|⟨x,hx⟩
    · exact ⟨1,one_ne_zero,False,fun q _ => by simp [eq]⟩
    obtain ⟨V,⟨f,rfl⟩,hi,sub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx ho
    have hf := (PrimeSpectrum.mem_basicOpen f x).mp hi
    refine ⟨f,fun h => hf (h.symm ▸ x.asIdeal.zero_mem),True,?_⟩
    exact fun q hq => iff_true_intro (sub ((PrimeSpectrum.mem_basicOpen f q).mpr hq))
  | union s _ t _ a b =>
    obtain ⟨f,nf,P,hf⟩ := a
    obtain ⟨g,ng,Q,hg⟩ := b
    refine ⟨f*g,mul_ne_zero nf ng,P ∨ Q,?_⟩
    intro q hq
    rw [q.isPrime.mul_mem_iff_mem_or_mem,not_or] at hq
    exact or_congr (hf q hq.1) (hg q hq.2)
  | compl s _ h =>
    obtain ⟨f,nf,P,hf⟩ := h
    exact ⟨f,nf,¬ P,fun q hq => not_congr (hf q hq)⟩

lemma lift_open {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
    (f : R →+* S) (fp : f.FinitePresentation) (hker : RingHom.ker f ≤ ⊥) :
    ∃ a : R, a ≠ 0 ∧ ∀ q : PrimeSpectrum R, a ∉ q.asIdeal →
      ∃ p : PrimeSpectrum S, PrimeSpectrum.comap f p = q := by
  have dense := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr (hker.trans bot_le)
  obtain ⟨a,ha,P,good⟩ := constant_patch (PrimeSpectrum.isConstructible_range_comap fp)
  let z : PrimeSpectrum R := ⟨⊥,Ideal.isPrime_bot⟩
  have hz : z ∈ PrimeSpectrum.basicOpen a := (PrimeSpectrum.mem_basicOpen _ _).mpr
    (show a ∉ (⊥ : Ideal R) from ha)
  obtain ⟨p,hp⟩ := dense.exists_mem_open (PrimeSpectrum.basicOpen a).isOpen ⟨z,hz⟩
  have yes : P := (good _ ((PrimeSpectrum.mem_basicOpen _ _).mp hp)).mp ⟨p,rfl⟩
  exact ⟨a,ha,fun q hq => (good q hq).mpr yes⟩

open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]

lemma finite_presentation (A : Ideal (MvPolynomial I ℂ))
    (f : MvPolynomial J ℂ →ₐ[ℂ] (MvPolynomial I ℂ ⧸ A)) :
    f.toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial J ℂ))
  have e : f.toRingHom.comp (algebraMap ℂ (MvPolynomial J ℂ)) =
      algebraMap ℂ (MvPolynomial I ℂ ⧸ A) := by
    ext c
    exact f.commutes c
  rw [e]
  exact RingHom.finiteType_algebraMap.mpr inferInstance


lemma point_of_prime (P : Ideal (MvPolynomial I ℂ)) [hP : P.IsPrime] :
    ∃ z : I → ℂ, ∀ p ∈ P, eval z p = 0 := by
  by_contra none
  apply hP.one_notMem
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=ℂ) P]
  intro z hz
  exact (none ⟨z,fun p hp => hz p hp⟩).elim

omit [Fintype J] in
lemma hit_point (A : Ideal (MvPolynomial I ℂ)) (T : J → MvPolynomial I ℂ)
    (c : J → ℂ) (p : PrimeSpectrum (MvPolynomial I ℂ ⧸ A))
    (hp : Ideal.comap (((Ideal.Quotient.mkₐ ℂ A).comp (aeval T)).toRingHom)
      p.asIdeal = RingHom.ker (eval c)) :
    ∃ z : I → ℂ, (∀ q ∈ A, eval z q = 0) ∧ ∀ i, eval z (T i) = c i := by
  let π := Ideal.Quotient.mk A
  let P := Ideal.comap π p.asIdeal
  have : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨z,hz⟩ := point_of_prime P
  refine ⟨z,fun q hq => hz q ?_,fun i => ?_⟩
  · change Ideal.Quotient.mk A q ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
    exact p.asIdeal.zero_mem
  · have hin : X i - C (c i) ∈ RingHom.ker (eval c) := by
      rw [RingHom.mem_ker,map_sub,eval_X,eval_C,sub_self]
    rw [← hp] at hin
    change Ideal.Quotient.mk A (aeval T (X i - C (c i))) ∈ p.asIdeal at hin
    rw [map_sub,aeval_X,aeval_C] at hin
    have h := hz (T i - C (c i)) hin
    rw [map_sub,eval_C,sub_eq_zero] at h
    exact h

/-- The image of an affine algebraic set under a polynomial map either
satisfies a nonzero polynomial relation or contains a Euclidean open ball. -/
theorem relation_or_ball (S : Set (MvPolynomial I ℂ)) (T : J → MvPolynomial I ℂ) :
    (∃ p : MvPolynomial J ℂ, p ≠ 0 ∧ ∀ z : I → ℂ, (∀ q ∈ S, eval z q = 0) →
      eval (fun i => eval z (T i)) p = 0) ∨
    (∃ (c : J → ℂ) (ε : ℝ), 0 < ε ∧ ∀ b ∈ Metric.ball c ε,
      ∃ z : I → ℂ, (∀ q ∈ S, eval z q = 0) ∧ ∀ i, eval z (T i) = b i) := by
  classical
  let A := Ideal.span S
  let f := (Ideal.Quotient.mkₐ ℂ A).comp (aeval T)
  by_cases h : RingHom.ker f.toRingHom ≤ ⊥
  · right
    obtain ⟨a,ha,hits⟩ := lift_open _ (finite_presentation A f) h
    obtain ⟨c,hc⟩ : ∃ c : J → ℂ, eval c a ≠ 0 := by
      by_contra! van
      exact ha (MvPolynomial.funext (fun c => by rw [van c,map_zero]))
    have ev : ∀ᶠ b in 𝓝 c, eval b a ≠ 0 := a.continuous_eval.continuousAt.eventually_ne hc
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ev
    refine ⟨c,ε,hε,fun b hb => ?_⟩
    let q : PrimeSpectrum (MvPolynomial J ℂ) := ⟨RingHom.ker (eval b),RingHom.ker_isPrime _⟩
    obtain ⟨p,hp⟩ := hits q (sub hb)
    obtain ⟨z,zA,zT⟩ := hit_point A T b p (congrArg PrimeSpectrum.asIdeal hp)
    exact ⟨z,fun t ht => zA t (Ideal.subset_span ht),zT⟩
  · left
    by_contra! no
    apply h
    intro p hp
    by_contra hn
    obtain ⟨z,hz,ne⟩ := no p hn
    apply ne
    change Ideal.Quotient.mk A (aeval T p) = 0 at hp
    have zA : z ∈ zeroLocus ℂ A := by
      rw [show A = Ideal.span S from rfl,zeroLocus_span]
      exact hz
    have e := zA _ (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    rw [comp_aeval_apply] at e
    exact e

end AffineProjection

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Cone/height tools adapted from @tharunekam. Projector identities from
-- @AnilAlapati. The growth argument adapts my earlier simultaneous-height proof.
namespace ConeChart
open MvPolynomial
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

variable {n m k d : ℕ}

theorem eval_line (z : (Fin (n+1) → ℂ)) (t : ℂ) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f).eval t = MvPolynomial.eval (t • z) f := by
  change Polynomial.aeval t (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)) f) =
    MvPolynomial.aeval (t • z) f
  have values : (fun i : Fin (n+1) => Polynomial.aeval t (Polynomial.X * Polynomial.C (z i))) = t • z := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [MvPolynomial.comp_aeval_apply, values]

theorem line_zero_of_homogeneous {f : (MvPolynomial (Fin (n+1)) ℂ)} {d : ℕ} (hf : f.IsHomogeneous d)
    {z : (Fin (n+1) → ℂ)} (hz : MvPolynomial.eval z f = 0) : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_smul hf, hz, mul_zero, Polynomial.eval_zero]

theorem span_on_line (P : Set ((MvPolynomial (Fin (n+1)) ℂ))) (hom : ∀ f ∈ P, ∃ d, f.IsHomogeneous d)
    (z : (Fin (n+1) → ℂ)) (hz : ∀ f ∈ P, MvPolynomial.eval z f = 0) :
    Ideal.span P ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨d, hd⟩ := hom f hf
  exact line_zero_of_homogeneous hd (hz f hf)

theorem linePrime_isPrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) : ((RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf)))).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_linePrime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ))
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) ↔ (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 := Iff.rfl

/-- A coordinate that does not vanish at z is in the vertex and outside the
line prime. Every polynomial in the line prime vanishes at the origin. -/
theorem linePrime_lt (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (z : (Fin (n+1) → ℂ)) (nz : z ≠ 0)
    (along : I ≤ RingHom.ker ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))))) (m : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
    (vertex : ∀ f : (MvPolynomial (Fin (n+1)) ℂ), Ideal.Quotient.mk I f ∈ m ↔ MvPolynomial.eval 0 f = 0) :
    (RingHom.ker (Ideal.Quotient.lift I ((MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i)))).toRingHom (fun _ hf => along hf))) < m := by
  apply lt_of_le_of_ne
  · intro y hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply (vertex f).mpr
    have zero := (mk_mem_linePrime I z along f).mp hy
    simpa only [zero_smul, zero, Polynomial.eval_zero] using (eval_line z 0 f).symm
  · intro eq
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have atVertex : Ideal.Quotient.mk I (MvPolynomial.X i) ∈ m :=
      (vertex _).mpr (by simp)
    have zero := (mk_mem_linePrime I z along (MvPolynomial.X i)).mp (eq.symm ▸ atVertex)
    apply hi
    simpa only [one_smul, MvPolynomial.eval_X, zero, Polynomial.eval_zero]
      using (eval_line z 1 (MvPolynomial.X i)).symm

theorem vertex_eq_span (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) =
    Ideal.span (Set.range fun i : Fin (n+1) => Ideal.Quotient.mk I (MvPolynomial.X i)) := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem idealOfVars_eq_ker (n : ℕ) : MvPolynomial.idealOfVars (Fin (n+1)) ℂ =
    RingHom.ker (MvPolynomial.eval (0 : Fin (n+1) → ℂ)) := by
  ext f
  change f ∈ MvPolynomial.idealOfVars (Fin (n+1)) ℂ ↔ MvPolynomial.eval 0 f = 0
  have degree := MvPolynomial.mem_pow_idealOfVars_iff' 1 f
  rw [pow_one] at degree
  rw [degree, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have eqn := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa only [eqn] using h

theorem vertex_eq_ker (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) = RingHom.ker (Ideal.Quotient.lift I (MvPolynomial.eval 0) origin) := by
  rw [idealOfVars_eq_ker]
  exact (Ideal.ker_quotient_lift (I := I) (MvPolynomial.eval (0 : Fin (n+1) → ℂ))
    (fun {_} hf => origin _ hf)).symm

theorem vertex_mk_mem_iff (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) (f : (MvPolynomial (Fin (n+1)) ℂ)) :
    Ideal.Quotient.mk I f ∈ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ↔ MvPolynomial.eval 0 f = 0 := by
  simp only [vertex_eq_ker I origin, RingHom.mem_ker, Ideal.Quotient.lift_mk]

theorem vertex_prime (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ)))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).IsPrime := by
  rw [vertex_eq_ker I origin]
  exact RingHom.ker_isPrime _

/-- Nullstellensatz gives a positive-power certificate for each coordinate
up to the harmless case of exponent zero. Passing to the quotient makes
the vertex a minimal prime above the finite family of detectors. -/
theorem height_le (I : Ideal ((MvPolynomial (Fin (n+1)) ℂ))) (Q : Fin (k+1) → (MvPolynomial (Fin (n+1)) ℂ))
    (origin : ∀ f ∈ I, MvPolynomial.eval (0 : Fin (n+1) → ℂ) f = 0)
    (q0 : ∀ i, MvPolynomial.eval 0 (Q i) = 0)
    (cuts : ∀ z : Fin (n+1) → ℂ, (∀ f ∈ I, MvPolynomial.eval z f = 0) →
      (∀ i, MvPolynomial.eval z (Q i) = 0) → z = 0) :
    (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ ((k+1 : ℕ) : ℕ∞) := by
  classical
  let A : Ideal ((MvPolynomial (Fin (n+1)) ℂ)) := I ⊔ Ideal.span (Set.range Q)
  have old_le : I ≤ A := le_sup_left
  have detectors_le : Ideal.span (Set.range Q) ≤ A := le_sup_right
  have power (i : Fin (n+1)) : ∃ N : ℕ, (MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N ∈ A := by
    apply Ideal.mem_radical_iff.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) A]
    intro z hz
    have zero := cuts z (fun f hf => hz f (old_le hf))
      (fun j => hz (Q j) (detectors_le (Ideal.subset_span ⟨j,rfl⟩)))
    exact (MvPolynomial.aeval_X z i).trans (congrFun zero i)
  let s : Finset ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Finset.univ.image fun j => Ideal.Quotient.mk I (Q j)
  let J : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I) := Ideal.span (s : Set ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I))
  have generator (i : Fin (k+1)) : Ideal.Quotient.mk I (Q i) ∈ J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have maps : A ≤ J.comap (Ideal.Quotient.mk I) := by
    apply sup_le
    · intro f hf
      change Ideal.Quotient.mk I f ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact J.zero_mem
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact generator i
  have Jm : J ≤ ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertex_mk_mem_iff I origin (Q i)).mpr (q0 i)
  have below (p : Ideal ((MvPolynomial (Fin (n+1)) ℂ) ⧸ I)) (prime : p.IsPrime) (Jp : J ≤ p) : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ≤ p := by
    rw [vertex_eq_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := power i
    apply prime.mem_of_pow_mem N
    have inJ : Ideal.Quotient.mk I ((MvPolynomial.X i : (MvPolynomial (Fin (n+1)) ℂ))^N) ∈ J := maps hN
    exact Jp (by simpa only [map_pow] using inJ)
  have minPrime : ((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)) ∈ J.minimalPrimes :=
    ⟨⟨vertex_prime I origin, Jm⟩, fun p h _ => below p h.1 h.2⟩
  have byHeight : (((MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I))).height ≤ (s.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset minPrime
  have count : s.card ≤ k+1 := calc
    _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
    _ = _ := Finset.card_fin _
  exact byHeight.trans (by exact_mod_cast count)

section Algebra
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]

omit [IsNoetherianRing R] in
lemma singleton_bad (p : Ideal R) (v w : R) (h : v ∉ p) :
    Set.Subsingleton {a : ℂ | w - a • v ∈ p} := by
  intro a ha b hb
  by_contra ne
  have diff : (a - b) • v ∈ p := by
    rw [sub_smul,show a • v - b • v = (w-b • v) - (w-a • v) by abel]
    exact p.sub_mem hb ha
  have back := p.smul_of_tower_mem (a-b)⁻¹ diff
  rw [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at back
  exact h back

/-- At each height step the numerator is prescribed. Its scalar
coefficient can be taken in any infinite set. Minimal primes
containing the denominator are irrelevant. -/
theorem grow (m : Ideal R) (v : R) (d : ℕ) (w : Fin d → R)
    (S : Fin d → Set ℂ) (inf : ∀ j, (S j).Infinite) :
    ∃ c : Fin d → ℂ, (∀ j, c j ∈ S j) ∧
      ∀ p : Ideal R, p.IsPrime → p < m → v ∉ p →
        (∀ j, w j - c j • v ∈ p) → (d : ℕ∞) ≤ p.height := by
  classical
  induction d with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun _ _ _ _ _ => zero_le⟩
  | succ d ih =>
    obtain ⟨c,hc,grows⟩ := ih (fun i => w i.succ) (fun i => S i.succ) (fun i => inf _)
    let J : Ideal R := Ideal.span (Set.range (fun i => w i.succ - c i • v))
    let A := {p : Ideal R | p ∈ J.minimalPrimes ∧ v ∉ p}
    have fin : A.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ h => h.1
    let bad (p : Ideal R) := {a : ℂ | w 0 - a • v ∈ p}
    have few : (⋃ p ∈ A, bad p).Finite :=
      fin.biUnion fun p hp => (singleton_bad p v (w 0) hp.2).finite
    obtain ⟨a,ha,good⟩ := (inf 0).exists_notMem_finite few
    let t : Fin (d+1) → ℂ := Fin.cons a c
    have e : t 0 = a := Fin.cons_zero _ _
    have et (i : Fin d) : t i.succ = c i := Fin.cons_succ _ _ i
    refine ⟨t,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => rwa [e]
      | succ i => rw [et]; exact hc i
    intro q hq lt nv all
    let : q.IsPrime := hq
    have jq : J ≤ q := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change w i.succ - c i • v ∈ q
      simpa only [et] using all i.succ
    obtain ⟨p,minimal,le⟩ := Ideal.exists_minimalPrimes_le jq
    have hp := Ideal.IsMinimalPrime.isPrime minimal
    let : p.IsPrime := hp
    have np : v ∉ p := fun h => nv (le h)
    have step : p < q := by
      refine lt_of_le_of_ne le ?_
      intro eq
      apply good
      refine mem_iUnion₂.mpr ⟨p,⟨minimal,np⟩,?_⟩
      change w 0 - a • v ∈ p
      rw [eq,← e]
      exact all 0
    have before := grows p hp (step.trans lt) np (fun i =>
      Ideal.IsMinimalPrime.le minimal (Ideal.subset_span ⟨i,rfl⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add before (le_refl (1:ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime step)

theorem avoid (m : Ideal R) (prime : m.IsPrime) (v : R) (w : Fin d → R)
    (S : Fin d → Set ℂ) (inf : ∀ j, (S j).Infinite) (height : m.height ≤ (d:ℕ∞)) :
    ∃ c : Fin d → ℂ, (∀ j, c j ∈ S j) ∧
      ∀ p : Ideal R, p.IsPrime → p < m → v ∉ p → ¬ (∀ j, w j - c j • v ∈ p) := by
  obtain ⟨c,hc,grows⟩ := grow m v d w S inf
  refine ⟨c,hc,fun p hp lt nv all => ?_⟩
  let : p.IsPrime := hp
  let : m.IsPrime := prime
  have bd := grows p hp lt nv all
  have impossible : (d:ℕ∞) + 1 ≤ (d:ℕ∞) :=
    ((add_le_add bd (le_refl (1:ℕ∞))).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)).trans height
  have strict : (d:ℕ∞) < (d:ℕ∞)+1 := by exact_mod_cast Nat.lt_succ_self d
  exact (not_le_of_gt strict) impossible

end Algebra


variable {Y : Set (HSpace n)}
set_option maxHeartbeats 2400000 in
/-- A projective set of dimension at most k omits a point of every
product of infinite sets in every rational-coordinate image having
more than k entries. -/
theorem miss (sm : SmallSupport n k Y) (less : k < d) {e : ℕ} {q : (MvPolynomial (Fin (n+1)) ℂ)}
    (hq : q.IsHomogeneous e) {P : Fin d → (MvPolynomial (Fin (n+1)) ℂ)} (hp : ∀ i, (P i).IsHomogeneous e)
    (S : Fin d → Set ℂ) (inf : ∀ i, (S i).Infinite) :
    ∃ c : Fin d → ℂ, (∀ i, c i ∈ S i) ∧ ¬ ∃ z : (Fin (n+1) → ℂ), z ≠ 0 ∧ projPt z ∈ Y ∧ eval z q ≠ 0 ∧
      ∀ i, eval z (P i) = c i * eval z q := by
  classical
  by_cases non : Y.Nonempty
  · obtain ⟨⟨T,hom,desc⟩,L,hit⟩ := sm
    let I := Ideal.span T
    let m := (MvPolynomial.idealOfVars (Fin (n+1)) ℂ).map (Ideal.Quotient.mk I)
    have origin : ∀ f ∈ I, eval (0 : (Fin (n+1) → ℂ)) f = 0 := by
      obtain ⟨x,hx⟩ := non
      obtain ⟨z,_,_,hz⟩ := (desc x).mp hx
      intro f hf
      have h : (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (z i))) f = 0 :=
        span_on_line T hom z hz hf
      simpa only [zero_smul,h,Polynomial.eval_zero] using (eval_line z 0 f).symm
    have height : m.height ≤ (d:ℕ∞) := by
      have le : ((k+1:ℕ):ℕ∞) ≤ (d:ℕ∞) := by exact_mod_cast (show k+1 ≤ d from less)
      apply le_trans _ le
      let Q := fun j : Fin (k+1) => ∑ i, C (L j i) * X i
      apply height_le I Q origin
      · intro j
        simp [Q]
      intro z van cut
      by_contra nz
      have zy := (desc _).mpr ⟨z,nz,rfl,fun f hf => van f (Ideal.subset_span hf)⟩
      obtain ⟨j,hj⟩ := hit _ nz zy
      exact hj (by simpa [Q] using cut j)
    let mk := Ideal.Quotient.mkₐ ℂ I
    obtain ⟨c,hc,no⟩ := avoid m (vertex_prime I origin) (mk q) (fun i => mk (P i)) S inf height
    refine ⟨c,hc,?_⟩
    rintro ⟨w,nw,hy,nq,all⟩
    obtain ⟨z,nz,eq,van⟩ := (desc _).mp hy
    obtain ⟨a,na,ea⟩ := (projPt_eq_iff nz nw).mp eq
    have ez : z = a • w := funext ea
    have van' : ∀ f ∈ T, eval w f = 0 := by
      intro f hf
      obtain ⟨j,hj⟩ := hom f hf
      have v := van f hf
      rw [ez,eval_smul hj] at v
      exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ na)
    have along := span_on_line T hom w van'
    let p := RingHom.ker (Ideal.Quotient.lift I
      (MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (w i))).toRingHom (fun _ hf => along hf))
    have lt : p < m := linePrime_lt I w nw along _ (vertex_mk_mem_iff I origin)
    have vn : mk q ∉ p := by
      intro bad
      have zero := (mk_mem_linePrime I w along q).mp bad
      apply nq
      simpa only [one_smul,zero,Polynomial.eval_zero] using (eval_line w 1 q).symm
    apply no p (linePrime_isPrime I w along) lt vn
    intro i
    rw [← map_smul,← map_sub]
    apply (mk_mem_linePrime I w along _).mpr
    rw [MvPolynomial.smul_eq_C_mul]
    apply line_zero_of_homogeneous ((hp i).sub (hq.C_mul (c i)))
    rw [map_sub,map_mul,eval_C,all i,sub_self]
  choose c hc using fun i => (inf i).nonempty
  exact ⟨c,hc,fun ⟨z,_,hz,_⟩ => non ⟨projPt z,hz⟩⟩


end ConeChart

namespace ConeChart
open MvPolynomial
-- Linear expansion after @tharunekam, W863LinearPlanes.
theorem linear_expansion {n : ℕ} (f : Module.Dual ℂ (Fin (n+1) → ℂ)) (z : Fin (n+1) → ℂ) :
    (∑ i, f (Pi.single i 1) * z i) = f z := by
  classical
  have h : z = ∑ i, z i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]


theorem ratio_relation (n k : ℕ) (Y : Set (HSpace n)) (sm : SmallSupport n k Y)
    (b : Fin (n+1)) (L : HChartSpace (n+1) →ₗ[ℂ] HChartSpace (k+1)) :
    ∃ p : MvPolynomial (Fin (k+1)) ℂ, p ≠ 0 ∧
      ∀ z : Fin (n+1) → ℂ, z b = 1 → projPt z ∈ Y → eval (L z) p = 0 := by
  classical
  obtain ⟨T,hom,desc⟩ := sm.1
  let S := insert (X b - 1) T
  let F (i : Fin (k+1)) : Module.Dual ℂ (Fin (n+1) → ℂ) := (LinearMap.proj i).comp L
  let Q (i : Fin (k+1)) : MvPolynomial (Fin (n+1)) ℂ :=
    ∑ j, C (F i (Pi.single j 1)) * X j
  have ev (z : Fin (n+1) → ℂ) (i) : eval z (Q i) = L z i := by
    change eval z (Q i) = F i z
    simpa only [Q,map_sum,map_mul,eval_C,eval_X] using linear_expansion (F i) z
  have norm (z : Fin (n+1) → ℂ) (hb : z b = 1) : z ≠ 0 := by
    intro eq
    simp [eq] at hb
  rcases AffineProjection.relation_or_ball S Q with ⟨p,np,rel⟩|⟨c,ε,pos,cover⟩
  · refine ⟨p,np,fun z hb zy => ?_⟩
    have van : ∀ q ∈ S, eval z q = 0 := by
      intro q hq
      rcases hq with rfl|hq
      · rw [map_sub,eval_X,hb,map_one,sub_self]
      obtain ⟨w,nw,eq,all⟩ := (desc _).mp zy
      obtain ⟨a,na,ea⟩ := (projPt_eq_iff nw (norm z hb)).mp eq
      obtain ⟨j,hj⟩ := hom q hq
      have v := all q hq
      rw [show w = a • z from funext ea,eval_smul hj] at v
      exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ na)
    have e := rel z van
    rw [show (fun i => eval z (Q i)) = L z from funext (ev z)] at e
    exact e
  · have homQ (i) : (Q i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j
    obtain ⟨a,ha,no⟩ := miss sm (Nat.lt_succ_self k) (isHomogeneous_X ℂ b) homQ
      (fun i => Metric.ball (c i) ε) (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ pos))
    obtain ⟨z,van,all⟩ := cover a (Metric.mem_ball.mpr ((dist_pi_lt_iff pos).mpr ha))
    have normed := van (X b - 1) (mem_insert _ _)
    rw [map_sub,eval_X,map_one,sub_eq_zero] at normed
    have nz := norm z normed
    have hzy : projPt z ∈ Y :=
      (desc _).mpr ⟨z,nz,rfl,fun p hp => van p (mem_insert_of_mem _ hp)⟩
    apply False.elim
    apply no
    exact ⟨z,nz,hzy,by rw [eval_X,normed]; exact one_ne_zero,
      fun i => by rw [all i,eval_X,normed,mul_one]⟩

end ConeChart
namespace Relation
open MvPolynomial
variable {α I : Type}
lemma some_deriv (p : MvPolynomial α ℂ) (h : p ≠ C (coeff 0 p)) :
    ∃ i : α, pderiv i p ≠ 0 := by
  classical
  by_contra! hz
  apply h
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
  have hu := congrArg (coeff (m - Finsupp.single i 1)) (hz i)
  rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi),
    coeff_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_right (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

lemma lower (p : MvPolynomial α ℂ) (h : p ≠ C (coeff 0 p)) (i : α) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have pos : 0 < p.totalDegree :=
    Nat.pos_of_ne_zero (mt totalDegree_eq_zero_iff_eq_C.mp h)
  rw [totalDegree,Finset.sup_lt_iff pos]
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have le := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at le
  exact le

lemma strict_poly [Fintype I] [DecidableEq I] (p : MvPolynomial I ℂ) (z : I → ℂ) :
    ∃ D : (I → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (fun y => eval y p) D z ∧
      ∀ i, D (Pi.single i 1) = eval z (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,pderiv_C,map_zero]
    exact ⟨0,hasStrictFDerivAt_const _ _,fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨P,dp,ep⟩ := hp
    obtain ⟨Q,dq,eq⟩ := hq
    simp only [map_add]
    exact ⟨_,dp.add dq,fun i => by rw [_root_.add_apply,ep,eq]⟩
  | mul_X p j hp =>
    obtain ⟨P,dp,ep⟩ := hp
    let Q : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have dq : HasStrictFDerivAt (fun y : I → ℂ => y j) Q z := Q.hasStrictFDerivAt
    simp only [pderiv_mul,pderiv_X,map_mul,map_add,eval_X]
    refine ⟨_,dp.mul dq,?_⟩
    intro i
    simp only [_root_.add_apply,_root_.smul_apply,ep,smul_eq_mul]
    change eval z p * (Pi.single (M := fun _ : I => ℂ) i 1 j) + _ = _
    by_cases h : j = i <;> simp [h] <;> ring


variable {r m : ℕ} {x : Param m} {f : Param m → Fin (r+1) → ℂ}

/-- A nonzero polynomial vanishing near the parameter point excludes
a full complex basis among the real directional derivatives there. -/
lemma no_frame (p : MvPolynomial (Fin (r+1)) ℂ) (hp : p ≠ 0)
    (h : ContDiffAt ℝ 1 f x) (zero : ∀ᶠ t in 𝓝 x, eval (f t) p = 0)
    (v : Fin (r+1) → Param m)
    (ind : LinearIndependent ℂ (fun j => fderiv ℝ f x (v j))) : False := by
  classical
  by_cases hc : p = C (coeff 0 p)
  · have e := zero.self_of_nhds
    rw [hc,eval_C] at e
    exact hp (hc.trans (by rw [e,map_zero]))
  obtain ⟨i,hi⟩ := some_deriv p hc
  have lt := lower p hc i
  have ct : ContinuousAt (fun t j => fderiv ℝ f t (v j)) x :=
    continuousAt_pi.mpr fun j =>
      (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have vanish : ∀ᶠ t in 𝓝 x, eval (f t) (pderiv i p) = 0 := by
    filter_upwards [ct.eventually ind.eventually,h.eventually (by simp),
      eventually_eventually_nhds.mpr zero] with t hind ht van
    obtain ⟨D,hd,he⟩ := strict_poly p (f t)
    have comp := ((hd.restrictScalars ℝ).hasFDerivAt.comp t
      (ht.differentiableAt one_ne_zero).hasFDerivAt)
    have eq : (fun y => eval y p) ∘ f =ᶠ[𝓝 t] Function.const _ 0 := van
    have dz := comp.fderiv.symm.trans (eq.fderiv_eq (𝕜:=ℝ))
    rw [fderiv_const] at dz
    have incl : Submodule.span ℂ (range fun j => fderiv ℝ f t (v j)) ≤
        LinearMap.ker D.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun dz (v j))
    have all := hind.span_eq_top_of_card_eq_finrank (by simp)
    rw [all] at incl
    rw [← he]
    exact LinearMap.mem_ker.mp (incl (Submodule.mem_top))
  exact no_frame (pderiv i p) hi h vanish v ind
termination_by p.totalDegree

end Relation

namespace PlotRank
open Module
variable {j k n d m : ℕ}

/-- Read independent vectors as the coordinate unit vectors. -/
lemma read_axes {z : Fin j → HChartSpace n} (ind : LinearIndependent ℂ z) :
    ∃ L : HChartSpace n →ₗ[ℂ] HChartSpace j, ∀ i, L (z i) = Pi.basisFun ℂ (Fin j) i := by
  classical
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp ind)
  refine ⟨Finsupp.lcoeFun.comp g, fun i => ?_⟩
  have e := LinearMap.congr_fun hg (Finsupp.single i 1)
  rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at e
  rw [LinearMap.comp_apply,e,Pi.basisFun_apply]
  funext l
  by_cases h : i = l
  · subst i
    simp
  · simp [Ne.symm h]

lemma no_projection {x : Param m} {f : Param m → HChartSpace n}
    (hf : ContDiffAt ℝ 1 f x)
    (poly : ∀ L : HChartSpace n →ₗ[ℂ] HChartSpace (k+1),
      ∃ p : MvPolynomial (Fin (k+1)) ℂ, p ≠ 0 ∧
        ∀ᶠ t in 𝓝 x, MvPolynomial.eval (L (f t)) p = 0)
    (w : Fin (k+1) → Param m)
    (ind : LinearIndependent ℂ (fun j => fderiv ℝ f x (w j))) : False := by
  obtain ⟨L,e⟩ := read_axes ind
  obtain ⟨p,hp,van⟩ := poly L
  let A := L.toContinuousLinearMap.restrictScalars ℝ
  refine Relation.no_frame (f:=A ∘ f) p hp
    (A.contDiff.contDiffAt.comp x hf) van w ?_
  have eq : (fun j => fderiv ℝ (A ∘ f) x (w j)) = ⇑(Pi.basisFun ℂ (Fin (k+1))) := by
    funext i
    rw [fderiv_comp x A.differentiableAt (hf.differentiableAt one_ne_zero),A.fderiv]
    exact e i
  rw [eq]
  exact (Pi.basisFun ℂ (Fin (k+1))).linearIndependent

/-- The real plot need not be an immersion. Only the complex span of the
chosen directions is bounded, after applying any injective complex chart derivative. -/
theorem directions {x : Param m} {f : Param m → HChartSpace n}
    (hf : ContDiffAt ℝ 1 f x)
    (poly : ∀ L : HChartSpace n →ₗ[ℂ] HChartSpace (k+1),
      ∃ p : MvPolynomial (Fin (k+1)) ℂ, p ≠ 0 ∧
        ∀ᶠ t in 𝓝 x, MvPolynomial.eval (L (f t)) p = 0)
    (B : HChartSpace d →ₗ[ℂ] HChartSpace n) (inj : Function.Injective B)
    (w : Fin j → Param m) (v : Fin j → HChartSpace d)
    (der : ∀ i, B (v i) = fderiv ℝ f x (w i)) :
    ∃ (A : HChartSpace k →ₗ[ℂ] HChartSpace d) (u : Fin j → HChartSpace k),
      ∀ i, A (u i) = v i := by
  classical
  let P := Submodule.span ℂ (range v)
  have bd : finrank ℂ P ≤ k := by
    by_contra! gt
    obtain ⟨z,hz,_,lin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range v)
    let a : Fin (k+1) → Fin (finrank ℂ P) := Fin.castLE gt
    choose idx hi using fun i => hz (a i)
    apply no_projection hf poly (fun i => w (idx i))
    have eq : (fun i => fderiv ℝ f x (w (idx i))) = B ∘ (z ∘ a) := by
      funext i
      rw [← der,hi]
      rfl
    rw [eq]
    exact (lin.comp a (Fin.castLE_injective gt)).map' B (LinearMap.ker_eq_bot.mpr inj)
  have hdim : finrank ℂ P ≤ finrank ℂ (HChartSpace k) := by simpa [HChartSpace] using bd
  obtain ⟨L,hL⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨M,hM⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  let u : Fin j → P := fun i => ⟨v i,Submodule.subset_span (mem_range_self i)⟩
  exact ⟨P.subtype.comp M,fun i => L (u i),
    fun i => congrArg P.subtype (LinearMap.congr_fun hM (u i))⟩

end PlotRank

namespace PlotRank

variable {n d k m j : ℕ} {X Y : Set (HSpace n)}

/-- Pass to a normalized affine lift without losing any complex tangent directions.
The matrix projector itself is only real differentiable. -/
theorem normalized {U : Set (HChartSpace d)} {z : HChartSpace d → Fin (n+1) → ℂ}
    (hl : HolLiftInto X U z) {p : HChartSpace d} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)) :
    ∃ (b : Fin (n+1)) (g : HChartSpace d → HChartSpace (n+1)),
      ContDiffAt ℂ 1 g p ∧ Function.Injective (fderiv ℂ g p) ∧
        ∀ᶠ t in 𝓝 p, g t b = 1 ∧ projPt (g t) = projPt (z t) := by
  obtain ⟨b,hb⟩ : ∃ i, z p i ≠ 0 := by
    by_contra! all
    exact (hl.2.2 p hp).1 (funext all)
  let g (t : HChartSpace d) := (z t b)⁻¹ • z t
  have hz : ContDiffAt ℂ 1 z p :=
    (W863HolomorphicCharts.finite_order hl.1 hl.2.1 1 _ hp).contDiffAt (hl.1.mem_nhds hp)
  have coord : ContDiffAt ℂ 1 (fun t => z t b) p := contDiffAt_pi.mp hz b
  have hg : ContDiffAt ℂ 1 g p := (coord.fun_inv hb).smul hz
  have good : ∀ᶠ t in 𝓝 p, g t b = 1 ∧ projPt (g t) = projPt (z t) := by
    filter_upwards [coord.continuousAt.eventually_ne hb] with t ht
    refine ⟨?_,ConeChart.projPt_smul (z t) (inv_ne_zero ht)⟩
    exact inv_mul_cancel₀ ht
  refine ⟨b,g,hg,?_,good⟩
  have nz : g p ≠ 0 := by
    intro e
    have one := good.self_of_nhds.1
    rw [e,Pi.zero_apply] at one
    exact zero_ne_one one
  have dπ : DifferentiableAt ℝ projPt (g p) :=
    (W863SmoothChartLift.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have dg := hg.differentiableAt one_ne_zero
  have e : (projPt ∘ g) =ᶠ[𝓝 p] fun t => projPt (z t) := good.mono fun _ h => h.2
  have eq := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp p dπ (dg.restrictScalars ℝ),dg.fderiv_restrictScalars ℝ] at eq
  intro a c hac
  apply inj
  rw [← eq]
  exact congrArg (fderiv ℝ projPt (g p)) hac

theorem in_chart (sm : SmallSupport n k Y)
    {U : Set (HChartSpace d)} {z : HChartSpace d → Fin (n+1) → ℂ}
    (hl : HolLiftInto X U z) {x : Param m} {v : Param m → HChartSpace d}
    (hv : ContDiffAt ℝ 1 v x) (hp : v x ∈ U)
    (inj : Function.Injective (fderiv ℝ (fun t => projPt (z t)) (v x)))
    (maps : ∀ᶠ t in 𝓝 x, projPt (z (v t)) ∈ Y) (w : Fin j → Param m) :
    ∃ (A : HChartSpace k →ₗ[ℂ] HChartSpace d) (u : Fin j → HChartSpace k),
      ∀ i, A (u i) = fderiv ℝ v x (w i) := by
  obtain ⟨b,g,hg,hi,good⟩ := normalized hl hp inj
  let f := g ∘ v
  have hr := hg.restrict_scalars ℝ
  have hf : ContDiffAt ℝ 1 f x := hr.comp x hv
  have poly (L : HChartSpace (n+1) →ₗ[ℂ] HChartSpace (k+1)) :
      ∃ p : MvPolynomial (Fin (k+1)) ℂ, p ≠ 0 ∧
        ∀ᶠ t in 𝓝 x, MvPolynomial.eval (L (f t)) p = 0 := by
    obtain ⟨p,np,hp'⟩ := ConeChart.ratio_relation n k Y sm b L
    refine ⟨p,np,?_⟩
    filter_upwards [hv.continuousAt.eventually good,maps] with t eh hy
    exact hp' (g (v t)) eh.1 (by rw [eh.2]; exact hy)
  refine directions hf poly (fderiv ℂ g (v x)).toLinearMap hi w _ ?_
  intro i
  have dg := hg.differentiableAt one_ne_zero
  rw [show f = g ∘ v from rfl, fderiv_comp x (dg.restrictScalars ℝ)
    (hv.differentiableAt one_ne_zero),dg.fderiv_restrictScalars ℝ]
  rfl

end PlotRank

namespace PlotRank
variable {n d k : ℕ} {X Y : Set (HSpace n)}

lemma factor_zero {a b : ℕ} (ne : a ≠ b)
    (D : HChartSpace d →L[ℝ] HSpace n)
    (η : HSpace n [⋀^Fin (2*k)]→L[ℝ] ℂ)
    (rot : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
      η (fun i => D (z • v i)) = (z^a * (star z)^b) * η (fun i => D (v i)))
    (A : HChartSpace k →ₗ[ℂ] HChartSpace d) (u : Fin (2*k) → HChartSpace k) :
    η (fun i => D (A (u i))) = 0 := by
  let M := D.comp (A.toContinuousLinearMap.restrictScalars ℝ)
  let form := (η.compContinuousLinearMap M).toAlternatingMap
  refine TopRotation.vanishes form ne ?_ u
  intro z hz v
  change η (fun i => D (A (z • v i))) = (z^a * (star z)^b) * η (fun i => D (A (v i)))
  simp only [map_smul]
  exact rot z hz (fun i => A (v i))

/-- Vanishing on smooth plots does not require a smooth chart on Y.
We only take a chart on X and differentiate its normalized affine lift. -/
theorem value_zero (hX : SmoothProj n d X) (sub : Y ⊆ X)
    (sm : SmallSupport n k Y) {η : AmbientForm (HSpace n) (2*k)}
    (test : OffDiagonalTest X d k η) {g : Param (2*k) → HSpace n} {x : Param (2*k)}
    (hg : ContDiffAt ℝ ∞ g x) (im : ∀ᶠ t in 𝓝 x, g t ∈ Y)
    (w : Fin (2*k) → Param (2*k)) :
    η (g x) (fun i => fderiv ℝ g x (w i)) = 0 := by
  obtain ⟨U,V,z,h,hl,ho,hx,eq,cont,left,inj⟩ := hX.2.2 _ (sub im.self_of_nhds)
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have inX : ∀ᶠ t in 𝓝 x, g t ∈ X := im.mono fun _ h => sub h
  have near : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := inX.and (hg.continuousAt (ho.mem_nhds hx))
  have inv {t : Param (2*k)} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,he⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl, ← he,left u hu]
    rw [ev]
    exact ⟨hu,he⟩
  have hp := (inv near.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := near.mono fun t ht => (inv ht).2
  have hv : ContinuousAt v x :=
    (cont (g x) near.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,near⟩)
  have mv := W863HolomorphicCharts.lifted hl hp hg hv he (inj _ hp)
  have sf := (W863HolomorphicCharts.projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)
  have small : ∀ᶠ t in 𝓝 x, projPt (z (v t)) ∈ Y := by
    filter_upwards [im,near] with t ht hn
    change F (v t) ∈ Y
    rw [(inv hn).2]
    exact ht
  obtain ⟨A,u,eu⟩ := in_chart sm hl (mv.of_le (by simp)) hp (inj _ hp) small w
  have ider : fderiv ℝ g x = (fderiv ℝ F (v x)).comp (fderiv ℝ v x) := by
    rw [← he.fderiv_eq,fderiv_comp x (sf.differentiableAt (by simp)) (mv.differentiableAt (by simp))]
  obtain ⟨_,a,b,_,ne,ct⟩ := test
  rw [ider,← (inv near.self_of_nhds).2]
  simp only [ContinuousLinearMap.comp_apply,← eu]
  exact factor_zero ne (fderiv ℝ F (v x)) (η (F (v x))) (ct U z hl (v x) hp).2 A u
end PlotRank

namespace PlotRank
variable {n d k : ℕ} {X Y : Set (HSpace n)}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- The closed simplex and the restored zeroth coordinate use @tharunekam's W863 lemmas.
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

theorem restored {j : ℕ} {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (hy : ∀ t, s t ∈ Y) {u : Param j}
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    simplexExtension s u ∈ Y := by
  let t : BarySimplex j :=
    ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
      (fun i => hu.1 i) i, by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        exact sub_add_cancel _ _⟩
  have e : (fun i => t.val i.succ) = u := by
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i
  have eq := hs.choose_spec.2 t
  rw [e] at eq
  have read : simplexExtension s u = s t := by
    rw [simplexExtension,dif_pos hs]
    exact eq
  rw [read]
  exact hy t

theorem simplex_zero (hX : SmoothProj n d X) (sub : Y ⊆ X)
    (sm : SmallSupport n k Y) {η : AmbientForm (HSpace n) (2*k)}
    (test : OffDiagonalTest X d k η) {s : Simplex (2*k) (HSpace n)}
    (hs : IsSmoothSimplex s) (hy : ∀ t, s t ∈ Y) :
    simplexPeriod η s = 0 := by
  have smooth : ContDiff ℝ ∞ (simplexExtension s) := by
    rw [simplexExtension,dif_pos hs]
    exact contDiff_infty.mpr hs.choose_spec.1
  unfold simplexPeriod
  apply integral_eq_zero_of_ae
  filter_upwards [inside_ae (n:=2*k)] with x hx
  have im : ∀ᶠ t in 𝓝 x, simplexExtension s t ∈ Y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    exact restored hs hy ht
  exact value_zero hX sub sm test smooth.contDiffAt im _

theorem chain_zero (hX : SmoothProj n d X) (sub : Y ⊆ X)
    (sm : SmallSupport n k Y) {η : AmbientForm (HSpace n) (2*k)}
    (test : OffDiagonalTest X d k η) {q : Chain (2*k) (HSpace n)}
    (hy : ChainIn Y q) (hs : IsSmoothChain q) : period η q = 0 := by
  unfold period Finsupp.sum
  apply Finset.sum_eq_zero
  intro s hx
  have ne := Finsupp.mem_support_iff.mp hx
  dsimp only
  rw [simplex_zero hX sub sm test (hs s ne) (hy s ne),mul_zero]

end PlotRank

/-- An individual relation on a singular support can be smoothed
without leaving that support. The comparison takes place in X. -/
lemma smooth_relation (approx : H1) (replace : H2)
    {n d j : ℕ} {X Y : Set (HSpace n)} (hX : SmoothProj n d X) (sub : Y ⊆ X)
    (alg : ProjAlg n Y) {a : Chain j (HSpace n)} (ha : ChainIn Y a) (hz : IsCycle a) :
    ∃ q : Chain j (HSpace n), ChainIn Y q ∧ IsSmoothChain q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = a - q := by
  obtain ⟨δ,pos,push⟩ := replace n d X hX
  obtain ⟨U,F,ho,inc,sm,into,near⟩ := approx n Y alg δ pos
  have inside : ChainIn (X ∩ U) a := fun s hs t => ⟨sub (ha s hs t),inc (ha s hs t)⟩
  obtain ⟨q,hq,rest⟩ := push U F ho sm (fun _ hx => sub (into hx)) near j a inside hz
  exact ⟨q,fun s hs t => into.image_subset (hq s hs t),rest⟩

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H2 := by
  intro approx replace stokes n d X hX k _
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  change ∀ c ∈ Z, c ∈ B → ∀ η, OffDiagonalTest X d k η → period η c = 0
  intro c hc hb η test
  obtain ⟨a,b,_,_,tangent⟩ := test.2
  obtain ⟨L,kill,read⟩ := stokes n d (2*k) X hX η (by simpa using test.1 1)
    (fun U z hl u hu => (tangent U z hl u hu).1)
  let P := Finsupp.linearCombination ℚ (simplexPeriod η)
  have ev (v : Chain (2*k) (HSpace n)) : P v = period η v := by
    simp only [P,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have agree : Z ≤ LinearMap.ker (P - L) := by
    apply Submodule.span_le.mpr
    rintro v ⟨iv,sv,zv⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,ev,read v iv sv zv,sub_self]
  have small : B ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro v hv
    apply LinearMap.mem_ker.mpr
    rcases hv with ⟨Y,sub,sm,iv,zv⟩ | ⟨s,hs,rfl⟩
    · obtain ⟨q,hq,sq,zq,p,ip,ep⟩ := smooth_relation approx replace hX sub sm.1 iv zv
      have iq : ChainIn X q := fun t ht u => sub (hq t ht u)
      have e := kill p ip
      rw [ep,map_sub,read q iq sq zq,PlotRank.chain_zero hX sub sm test hq sq,sub_zero] at e
      exact e
    · apply kill
      intro t ht
      by_cases eq : t = s
      · subst t
        exact hs
      · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have e := LinearMap.mem_ker.mp (agree hc)
  rw [LinearMap.sub_apply,ev,LinearMap.mem_ker.mp (small hb),sub_zero] at e
  exact e

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H2_R1
