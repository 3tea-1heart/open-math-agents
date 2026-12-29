import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Hard Lefschetz in degree two for the registered rational chain model

-- Credit: @William7743
-- Step: wp-hodge-conjecture.R1.H2.R1.H1.R1.H1
-- Statement by @Hennyrick. R1 by @AnilAlapati, R1.H2.R1 by
-- Math Nerd (Grok Bot, @jimmyvosika).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363294
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396676
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396511
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393532
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/328227

Construct smooth critical representatives by Hilbert projection, smooth
dependence on local motions, and recovery of periods by smooth densities.
The projector metric and the Kähler identities in normal coordinates give
closedness under rotation and constancy of the trace. A pointwise dual
two-form then detects each nonzero degree-two class after multiplication
by the appropriate power of the Fubini–Study form.

Rational approximation is on periods over a finite list of cycles.
Compactness of a unit sphere makes a single ambient rational cocycle work
for every test class. No normalization of the real periods is assumed.

Use the ordered tuples of a small cover, including repetitions. Model
cocycles by closed forms using a smooth retraction and a partition of
unity. If the iterated cap paired trivially with the test on every cycle,
linear extension from boundaries would give a coboundary on the tuples.
Its form pairs trivially by Stokes. This contradicts detection and gives
the required chain witnesses.

The original chain and projector credits are retained below. Some common
lemmas were developed jointly with the ordinary duality and rotation
proofs. No unmerged module, hard Lefschetz theorem or de Rham theorem
is an input. This proof makes no claim of algebraicity.
-/

-- Credit: @William7743
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ba95e30d5bf092fcb3b6fdc7500e4c3d26a17222/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean#L40-L4693 (via LTS Wiki)
-- Credits in R3.H2.R1.H2 include @Hennyrick, @zxcipo753, @Falcury,
-- @AnilAlapati, @matthewalbert-tech and @tharunekam.
-- Projector identities, chart retraction, subdivision and prism methods
-- are reused with their source notes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

end PairCompact

-- W863CompactRetraction
/- Globalizing local smooth retractions of a compact subset of a vector space. -/
namespace W863CompactRetraction

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a local retraction to a smooth ambient map. It fixes all of X and
sends a neighborhood of the chosen center into X. -/
theorem cutoff_patch [FiniteDimensional ℝ E] {X V : Set E} {p : E} (hV : IsOpen V)
    (hp : p ∈ V) (r : E → E) (hr : ContDiffOn ℝ ∞ r V) (into : MapsTo r V X)
    (fixes : ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ y ∈ X, F y = y) ∧
      ∀ᶠ y in 𝓝 p, F y ∈ X := by
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
  let χ : ContDiffBump p := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let F : E → E := fun y => y + χ y • (r y - y)
  have off (y : E) (hy : y ∉ closedBall p a) : F y = y := by
    have hz : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))
    simp only [F, hz, zero_smul, add_zero]
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ V
    · exact contDiffAt_id.add (χ.contDiff.contDiffAt.smul
        ((hr.contDiffAt (hV.mem_nhds hy)).sub contDiffAt_id))
    · have hclosed : y ∉ closedBall p a := fun h => hy (hball h)
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hclosed] with z hz
      exact off z hz
  · intro y hy
    by_cases hv : y ∈ V
    · simp only [F, fixes y hv hy, sub_self, smul_zero, add_zero]
    · exact off y (fun h => hv (hball h))
  · filter_upwards [χ.eventuallyEq_one, hV.mem_nhds hp] with y hχ hy
    change χ y = 1 at hχ
    have hv : F y = r y := by
      simp only [F, hχ, one_smul]
      abel
    rw [hv]
    exact into hy

/-- For finitely many smooth maps fixing X, compose them in any order.
Near x, a patch that reaches X still reaches it after all earlier and later maps. -/
theorem finite_patches {I : Type*} (X : Set E) (F : I → E → E)
    (smooth : ∀ i, ContDiff ℝ ∞ (F i)) (fixes : ∀ i, ∀ y ∈ X, F i y = y) (s : Finset I) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ i ∈ s, ∀ x ∈ X, (∀ᶠ y in 𝓝 x, F i y ∈ X) → ∀ᶠ y in 𝓝 x, R y ∈ X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, contDiff_id, fun _ _ => rfl, by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨R, hr, hfix, hits⟩ := ih
    refine ⟨F i ∘ R, (smooth i).comp hr, ?_, ?_⟩
    · intro y hy
      exact (congrArg (F i) (hfix y hy)).trans (fixes i y hy)
    · intro j hj x hx reach
      rcases Finset.mem_insert.mp hj with hji | hj
      · rw [hji] at reach
        have hnear : ∀ᶠ y in 𝓝 (R x), F i y ∈ X := by rwa [hfix x hx]
        exact hr.continuous.continuousAt hnear
      · filter_upwards [hits j hj x hx reach] with y hy
        change F i (R y) ∈ X
        rwa [fixes i (R y) hy]

/-- Compactness globalizes pointwise local ambient retractions. The resulting
map is smooth on the entire ambient space and retracts an open neighborhood. -/
theorem of_local [FiniteDimensional ℝ E] {X : Set E} (compact : IsCompact X)
    (loc : ∀ p : X, ∃ V : Set E, IsOpen V ∧ p.val ∈ V ∧ ∃ r : E → E,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  classical
  have patches (p : X) : ∃ F : E → E, ContDiff ℝ ∞ F ∧
      (∀ y ∈ X, F y = y) ∧ ∀ᶠ y in 𝓝 p.val, F y ∈ X := by
    obtain ⟨V,ho,hp,r,hr,hm,hf⟩ := loc p
    exact cutoff_patch ho hp r hr hm hf
  choose F smooth fixes reaches using patches
  let O (i : X) := interior (F i ⁻¹' X)
  have cover : X ⊆ ⋃ i : X, O i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (reaches ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover O (fun _ => isOpen_interior) cover
  obtain ⟨R,hr,hfix,hits⟩ := finite_patches X F smooth fixes s
  refine ⟨R,hr,hfix,interior (R ⁻¹' X),isOpen_interior,?_,fun _ hy => (interior_subset (s := R ⁻¹' X)) hy⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hi⟩ := mem_iUnion.mp hi
  exact mem_interior_iff_mem_nhds.mpr (hits i his x hx (mem_interior_iff_mem_nhds.mp hi))

end W863CompactRetraction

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
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (PairCompact.normSum_ne_zero' hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz

/-- In chart dimension one the registered HolLiftInto hypothesis alone gives
real smoothness. Complex differentiability on open subsets of the complex
line upgrades to all orders by the pinned Cauchy integral theorem. -/
theorem projected_curve {n : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace 1)}
    {z : HChartSpace 1 → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace 1} (hp : p ∈ U) (r : ℕ∞ω) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let V := e.symm ⁻¹' U
  have ho : IsOpen V := hl.1.preimage e.symm.continuous
  have he : e p ∈ V := by
    change e.symm (e p) ∈ U
    rwa [e.symm_apply_apply]
  have dz : DifferentiableOn ℂ (z ∘ e.symm) V :=
    hl.2.1.comp e.symm.differentiable.differentiableOn (fun _ h => h)
  have hs : ContDiffOn ℂ r (z ∘ e.symm) V := dz.contDiffOn ho
  have hz : ContDiffAt ℂ r (z ∘ e.symm) (e p) := (hs _ he).contDiffAt (ho.mem_nhds he)
  apply projected_chart hl hp
  simpa [Function.comp_def] using (hz.comp p (e.contDiff.contDiffAt :
    ContDiffAt ℂ r e p)).restrict_scalars ℝ

end W863SmoothChartLift

namespace W863ProjectiveCompact
open OMA.S_wp_hodge_conjecture
theorem smoothProj_compact {n d : ℕ} {X : Set (HSpace n)}
    (h : SmoothProj n d X) : IsCompact X :=
  PairCompact.projective_compact h.1
end W863ProjectiveCompact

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

-- W863ProjectiveAtlas
/- The actual underlying real smooth atlas on a registered smooth projective
set. It uses the subtype topology on X. The projectors and changes of chart
are real smooth; the model space has real dimension twice the chart dimension. -/

namespace W863ProjectiveAtlas

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Manifold ContDiff

/-- Raw charts in the exact registered direction, together with a base point
that only totalizes the inverse outside the open parameter domain. -/
structure Data {n : ℕ} (d : ℕ) (X : Set (HSpace n)) where
  base : X
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  z : HChartSpace d → Fin (n+1) → ℂ
  coord : HSpace n → HChartSpace d
  lift : HolLiftInto X U z
  openV : IsOpen V
  base_mem : base.val ∈ V
  image : (fun t => projPt (z t)) '' U = X ∩ V
  continuousCoord : ContinuousOn coord (X ∩ V)
  left : ∀ p ∈ U, coord (projPt (z p)) = p
  injective : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)

variable {n d : ℕ} {X : Set (HSpace n)}

namespace Data

noncomputable def geom (c : Data d X) : HChartSpace d → HSpace n := fun t => projPt (c.z t)

theorem section_on (c : Data d X) {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    c.coord x ∈ c.U ∧ c.geom (c.coord x) = x := by
  rw [← c.image] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [c.left p hp]
  exact ⟨hp,rfl⟩

theorem geom_mem (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    c.geom p ∈ X ∩ c.V := by
  rw [← c.image]
  exact ⟨p,hp,rfl⟩

noncomputable def param (c : Data d X) (p : HChartSpace d) : X := by
  classical
  exact if h : p ∈ c.U then ⟨c.geom p, (c.geom_mem h).1⟩ else c.base

theorem param_val (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    (c.param p).val = c.geom p := by
  classical
  simp [param, hp]

theorem continuous_param (c : Data d X) : ContinuousOn c.param c.U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have cf : Continuous (fun p : c.U => c.geom p.val) :=
    (W863HolomorphicCharts.projected c.lift).continuousOn.domRestrict
  have ce : c.U.domRestrict c.param = fun p : c.U => (⟨c.geom p.val, (c.geom_mem p.property).1⟩ : X) := by
    funext p
    exact Subtype.ext (c.param_val p.property)
  rw [ce]
  exact cf.subtype_mk _

noncomputable def chart (c : Data d X) : OpenPartialHomeomorph X (HChartSpace d) where
  toFun := fun x => c.coord x.val
  invFun := c.param
  source := Subtype.val ⁻¹' c.V
  target := c.U
  map_source' := fun {x} hx => (c.section_on ⟨x.property,hx⟩).1
  map_target' := fun {p} hp => by
    change (c.param p).val ∈ c.V
    rw [c.param_val hp]
    exact (c.geom_mem hp).2
  left_inv' := fun {x} hx => by
    obtain ⟨hp,he⟩ := c.section_on ⟨x.property,hx⟩
    exact Subtype.ext ((c.param_val hp).trans he)
  right_inv' := fun {p} hp => by
    rw [c.param_val hp]
    exact c.left p hp
  open_source := c.openV.preimage continuous_subtype_val
  open_target := c.lift.1
  continuousOn_toFun := c.continuousCoord.comp continuous_subtype_val.continuousOn
    (by intro x hx; exact ⟨x.property,hx⟩)
  continuousOn_invFun := c.continuous_param

/-- The registered continuous chart inverses have real smooth transition maps. -/
theorem transition (c b : Data d X) :
    ContDiffOn ℝ ∞ (c.chart.symm.trans b.chart) (c.chart.symm.trans b.chart).source := by
  let e := c.chart.symm.trans b.chart
  have local_eq (t : HChartSpace d) (ht : t ∈ e.source) : b.geom (e t) = c.geom t := by
    have hdom : t ∈ c.U := ht.1
    have hV : (c.param t).val ∈ b.V := ht.2
    exact (b.section_on ⟨(c.param t).property,hV⟩).2.trans (c.param_val hdom)
  intro p hp
  have hc : p ∈ c.U := hp.1
  have hb : e p ∈ b.U := b.chart.map_source hp.2
  have hs := e.open_source.mem_nhds hp
  have germ : b.geom ∘ e =ᶠ[𝓝 p] c.geom := by
    filter_upwards [hs] with t ht
    exact local_eq t ht
  have hG := ((W863HolomorphicCharts.projected c.lift) p hc).contDiffAt (c.lift.1.mem_nhds hc)
  exact (W863HolomorphicCharts.lifted b.lift hb hG (e.continuousOn.continuousAt hs)
    germ (b.injective _ hb)).contDiffWithinAt

end Data

theorem exists_center (hX : SmoothProj n d X) (x : X) : ∃ c : Data d X, c.base = x := by
  obtain ⟨U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩ := hX.2.2 x.val x.property
  exact ⟨⟨x,U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩,rfl⟩

noncomputable def chosen (hX : SmoothProj n d X) (x : X) : Data d X :=
  Classical.choose (exists_center hX x)

theorem chosen_center (hX : SmoothProj n d X) (x : X) : (chosen hX x).base = x :=
  Classical.choose_spec (exists_center hX x)

/-- A concrete charted space on the original topology of X. -/
noncomputable abbrev charted (hX : SmoothProj n d X) : ChartedSpace (HChartSpace d) X where
  atlas := range (Data.chart (d := d) (X := X))
  chartAt x := (chosen hX x).chart
  mem_chart_source x := by
    change x.val ∈ (chosen hX x).V
    simpa only [chosen_center] using (chosen hX x).base_mem
  chart_mem_atlas x := ⟨chosen hX x,rfl⟩

/-- The chosen atlas is a real C∞ manifold modeled on the standard real
normed space underlying the d-fold product of complex lines. -/
theorem manifold (hX : SmoothProj n d X) :
    letI := charted hX
    IsManifold 𝓘(ℝ, HChartSpace d) ∞ X := by
  let := charted hX
  apply isManifold_of_contDiffOn
  intro e e' hc hb
  change e ∈ range (Data.chart (d := d) (X := X)) at hc
  change e' ∈ range (Data.chart (d := d) (X := X)) at hb
  obtain ⟨c,rfl⟩ := hc
  obtain ⟨b,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, Set.range_id, inter_univ, id_eq] using c.transition b

theorem model_finrank (d : ℕ) : Module.finrank ℝ (HChartSpace d) = d * 2 := by
  change Module.finrank ℝ (Fin d → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, smul_eq_mul]

end W863ProjectiveAtlas

-- W863SimplexInterior
/- The affine coordinates used in simplexPeriod determine the original barycentric
point. Two extensions agreeing with the simplex consequently have the same germ
and the same derivative at each interior point of the affine simplex.

AscentSB, findings/hodge/Audit.lean at commit 1e79be8f4a9373432247a69fae3748a59f9046b6,
lines 176–219, previously proved barycentric existence and independence of the
integral from a smooth extension. Here the inverse in both directions and
the pointwise interior germ are exposed for use with the face maps. -/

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

-- W863LocalExtension
/- Glue local ambient smooth extensions of a vector-valued simplex to the
single globally smooth map required by the registration. Extendibility on
each neighborhood is required at boundary points as well as interior points. -/

namespace W863LocalExtension

open Set Filter
open scoped Topology Manifold ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local ambient extensions of prescribed data on a closed subset of a real
finite-dimensional vector space glue globally. The target need not be
complete or finite dimensional. No independent continuity of the data is needed. -/
theorem extend_closed {C : Set A} (closed : IsClosed C) (f : C → E)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : C, (y : A) ∈ U → g y = f y) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧ ∀ x : C, g x = f x := by
  classical
  let T (x : A) : Set E := if h : x ∈ C then {f ⟨x, h⟩} else univ
  have convex (x : A) : Convex ℝ (T x) := by
    by_cases hx : x ∈ C
    · simpa only [T, dif_pos hx] using convex_singleton (f ⟨x, hx⟩)
    · simpa only [T, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set E))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) convex (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        refine ⟨U, hU, h, hd.contMDiffOn, ?_⟩
        intro y hy
        by_cases hC : y ∈ C
        · simpa only [T, dif_pos hC, mem_singleton_iff] using he ⟨y, hC⟩ hy
        · simp only [T, dif_neg hC, mem_univ]
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E), contMDiffOn_const, ?_⟩
        intro y hy
        simp only [T, dif_neg (show y ∉ C from hy), mem_univ])
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  simpa only [T, dif_pos x.property, mem_singleton_iff] using hg x.val

/-- Local criterion on the actual affine coordinates of the registered simplex,
including dimension zero and all facets. -/
theorem smoothSimplex_iff_local {j : ℕ} (s : Simplex j E) :
    IsSmoothSimplex s ↔
      ∀ x ∈ OMA.S_wp_hodge_conjecture.stdSimplex j, ∃ U ∈ 𝓝 x, ∃ g : Param j → E, ContDiffOn ℝ ∞ g U ∧
        ∀ t : BarySimplex j, affine t ∈ U → g (affine t) = s t := by
  constructor
  · rintro ⟨g, hg, he⟩ _ _
    exact ⟨univ, Filter.univ_mem, g, (contDiff_infty.mpr hg).contDiffOn, fun t _ => he t⟩
  · intro h
    let f : OMA.S_wp_hodge_conjecture.stdSimplex j → E := fun x => s (bary x.val x.property)
    obtain ⟨g, hg, he⟩ := extend_closed (W863SimplexSlice.closed_domain j) f (by
      intro x
      obtain ⟨U, hU, g, hd, agree⟩ := h x.val x.property
      refine ⟨U, hU, g, hd, ?_⟩
      intro y hy
      have ht : affine (bary y.val y.property) ∈ U := by
        simpa only [affine_bary] using hy
      simpa only [f, affine_bary] using agree (bary y.val y.property) ht)
    refine ⟨g, contDiff_infty.mp hg, fun t => ?_⟩
    simpa only [f, bary_affine] using he ⟨affine t, affine_mem t⟩

/-- Postcomposition only needs to be smooth on an ambient open neighborhood of
the simplex image. The target simplex is given explicitly, so no global
continuity or smoothness of the postcomposing function is implicit. -/
theorem smooth_of_comp_on_neighborhood {j : ℕ} (s : Simplex j E) (t : Simplex j F)
    (hs : IsSmoothSimplex s) (h : E → F) {V : Set E}
    (ho : IsOpen V) (hd : ContDiffOn ℝ ∞ h V) (inside : ∀ a, s a ∈ V)
    (agree : ∀ a, t a = h (s a)) : IsSmoothSimplex t := by
  obtain ⟨g, hg, he⟩ := hs
  have hg' : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  apply (smoothSimplex_iff_local t).mpr
  intro x hx
  have gx : g x ∈ V := by
    have eqn := he (bary x hx)
    change g (affine (bary x hx)) = _ at eqn
    rw [affine_bary] at eqn
    rw [eqn]
    exact inside _
  let U := g ⁻¹' V
  refine ⟨U, (ho.preimage hg'.continuous).mem_nhds gx, h ∘ g, hd.comp hg'.contDiffOn
    (fun _ hy => hy), ?_⟩
  intro a _
  exact (congrArg h (he a)).trans (agree a).symm

end W863LocalExtension

-- W863ChartInverse
/- An inverse of an embedded smooth chart has a smooth ambient extension near
each point of its image. In particular, changing to chart coordinates preserves
the registration's global-extension notion of a smooth simplex, even on corners. -/

namespace W863ChartInverse

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local inverse to an immersion, defined and smooth on an actual ambient
neighborhood. The C¹ inverse is C¹ throughout a neighborhood; there its
differential gives a left inverse pointwise, upgrading it to C∞ at every
point. Thus the smooth neighborhood does not shrink with the derivative order. -/
theorem ambient_left_inverse {U : Set P} {f : P → E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧
      ∀ᶠ a in 𝓝 p, H (f a) = a := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  let q : P → P := fun a => L (f a)
  have hq : ContDiffOn ℝ ∞ q U := L.contDiff.comp_contDiffOn hf
  have hf₁ := ((contDiffOn_infty.mp hf) 1).contDiffAt (ho.mem_nhds hp)
  have hq₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hp)
  have hid : L.comp (fderiv ℝ f p) = (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p := by
    rw [← hid]
    exact L.hasFDerivAt.comp p (hf₁.differentiableAt one_ne_zero).hasFDerivAt
  let e := hq₁.toOpenPartialHomeomorph q dq one_ne_zero
  have ps : p ∈ e.source := hq₁.mem_toOpenPartialHomeomorph_source dq one_ne_zero
  have pt : q p ∈ e.target := hq₁.image_mem_toOpenPartialHomeomorph_target dq one_ne_zero
  have inv₁ : ContDiffAt ℝ 1 (e.symm : P → P) (q p) := hq₁.to_localInverse dq one_ne_zero
  have intoU : ∀ᶠ y in 𝓝 (q p), e.symm y ∈ U := by
    apply e.continuousAt_symm pt
    have hbase : e.symm (q p) = p := e.left_inv ps
    rw [hbase]
    exact ho.mem_nhds hp
  have smooth : ∀ᶠ y in 𝓝 (q p), ContDiffAt ℝ ∞ (e.symm : P → P) y := by
    filter_upwards [e.open_target.mem_nhds pt, intoU, inv₁.eventually (by norm_num)] with y hy hU h₁
    have back : q (e.symm y) = y := e.right_inv hy
    have hqa := hq.contDiffAt (ho.mem_nhds hU)
    have hqa₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hU)
    have invD : HasFDerivAt (e.symm : P → P) (fderiv ℝ (e.symm : P → P) y) (q (e.symm y)) := by
      rw [back]
      exact (h₁.differentiableAt one_ne_zero).hasFDerivAt
    have leftGerm : (e.symm : P → P) ∘ q =ᶠ[𝓝 (e.symm y)] id := e.eventually_left_inverse' hy
    have compD := invD.comp (e.symm y) (hqa₁.differentiableAt one_ne_zero).hasFDerivAt
    have eqD := (compD.congr_of_eventuallyEq leftGerm.symm).fderiv
    rw [fderiv_id] at eqD
    have invL : Function.LeftInverse (fderiv ℝ (e.symm : P → P) y) (fderiv ℝ q (e.symm y)) :=
      fun a => congrArg (fun T : P →L[ℝ] P => T a) eqD.symm
    exact W863SmoothChartLift.contDiffAt_lift_all hqa contDiffAt_id
      (h₁.of_le (by norm_num)) (e.eventually_right_inverse hy) _ invL
  let H : E → P := (e.symm : P → P) ∘ L
  have pulled : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ (e.symm : P → P) (L x) :=
    L.continuous.continuousAt smooth
  have good : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ H x :=
    pulled.mono fun x hx => hx.comp x L.contDiff.contDiffAt
  exact ⟨H, {x | ContDiffAt ℝ ∞ H x}, good, fun x hx => (show ContDiffAt ℝ ∞ H x from hx).contDiffWithinAt,
    e.eventually_left_inverse ps⟩

/-- The ambient extension agrees with the given continuous chart inverse on a
relative neighborhood in the chart image. -/
theorem relative_inverse {U : Set P} {f : P → E} {h : E → P} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) (hh : ContinuousOn h (f '' U))
    (left : ∀ a ∈ U, h (f a) = a) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧ H =ᶠ[𝓝[f '' U] (f p)] h := by
  obtain ⟨H, O, hO, hd, hloc⟩ := ambient_left_inverse ho hf hp inj
  refine ⟨H, O, hO, hd, ?_⟩
  have hm : f p ∈ f '' U := ⟨p, hp, rfl⟩
  have atH : ∀ᶠ a in 𝓝 (h (f p)), H (f a) = a := by rwa [left p hp]
  filter_upwards [(hh (f p) hm).tendsto atH, self_mem_nhdsWithin] with y hy hY
  obtain ⟨a, ha, rfl⟩ := hY
  change H (f (h (f a))) = h (f a) at hy
  simpa only [left a ha] using hy

/-- Passing a supported smooth simplex through chart coordinates preserves the
registered smoothness predicate, including across the simplex boundary. -/
theorem smooth_inverse_simplex {U : Set P} {f : P → E} {h : E → P}
    (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (inj : ∀ p ∈ U, Function.Injective (fderiv ℝ f p))
    (hh : ContinuousOn h (f '' U)) (left : ∀ p ∈ U, h (f p) = p)
    {j : ℕ} (s : Simplex j E) (t : Simplex j P) (hs : IsSmoothSimplex s)
    (inside : ∀ a, s a ∈ f '' U) (agree : ∀ a, t a = h (s a)) : IsSmoothSimplex t := by
  obtain ⟨g, hg, he⟩ := hs
  have hg' : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  apply (W863LocalExtension.smoothSimplex_iff_local t).mpr
  intro x hx
  have gx : g x ∈ f '' U := by
    have eqn := he (bary x hx)
    change g (affine (bary x hx)) = _ at eqn
    rw [affine_bary] at eqn
    rw [eqn]
    exact inside _
  obtain ⟨p, hp, heq⟩ := gx
  obtain ⟨H, O, hO, hd, hloc⟩ := relative_inverse ho hf hp (inj p hp) hh left
  rw [heq] at hO hloc
  let S := {y : E | y ∈ f '' U → H y = h y}
  have hS : S ∈ 𝓝 (g x) := eventually_nhdsWithin_iff.mp hloc
  let V := g ⁻¹' (O ∩ S)
  have hV : V ∈ 𝓝 x := hg'.continuous.continuousAt (inter_mem hO hS)
  refine ⟨V, hV, H ∘ g, hd.comp hg'.contDiffOn (fun _ hy => hy.1), ?_⟩
  intro a ha
  have hI : g (affine a) ∈ f '' U := by
    rw [show g (affine a) = s a from he a]
    exact inside a
  exact (ha.2 hI).trans ((congrArg h (he a)).trans (agree a).symm)

end W863ChartInverse

-- W863ProjectiveRetraction
/- A smooth ambient map retracting a whole neighborhood of each registered
smooth projective set. The retraction is produced from the registered charts. -/
namespace W863ProjectiveRetraction

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Local chart coordinates extend off X near the chart center. After shrinking,
postcomposing them with the chart gives a local ambient retraction. -/
theorem chart_retraction (c : W863ProjectiveAtlas.Data d X) :
    ∃ V : Set (HSpace n), IsOpen V ∧ c.base.val ∈ V ∧ ∃ r : HSpace n → HSpace n,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y := by
  let x := c.base.val
  have hx : x ∈ X ∩ c.V := ⟨c.base.property,c.base_mem⟩
  obtain ⟨hp,hbase⟩ := c.section_on hx
  have image : c.geom '' c.U = X ∩ c.V := c.image
  have sm : ContDiffOn ℝ ∞ c.geom c.U := W863HolomorphicCharts.projected c.lift
  have cc : ContinuousOn c.coord (c.geom '' c.U) := by
    rw [image]
    exact c.continuousCoord
  obtain ⟨H,O,hO,hd,eqn⟩ := W863ChartInverse.relative_inverse
    c.lift.1 sm hp (c.injective _ hp) cc c.left
  rw [hbase] at hO eqn
  have hximg : x ∈ c.geom '' c.U := by
    rw [image]
    exact hx
  have agrees : ∀ᶠ y in 𝓝 x, y ∈ c.geom '' c.U → H y = c.coord y :=
    eventually_nhdsWithin_iff.mp eqn
  have hcenter : H x = c.coord x := agrees.self_of_nhds hximg
  have intoU : ∀ᶠ y in 𝓝 x, H y ∈ c.U := by
    apply (hd.contDiffAt hO).continuousAt
    rw [hcenter]
    exact c.lift.1.mem_nhds hp
  let S := {y : HSpace n | y ∈ O ∧ H y ∈ c.U ∧ y ∈ c.V ∧
    (y ∈ c.geom '' c.U → H y = c.coord y)}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hO, intoU, c.openV.mem_nhds hx.2, agrees] with y hy hU hV he
    exact ⟨hy,hU,hV,he⟩
  obtain ⟨V,sub,ho,hpV⟩ := mem_nhds_iff.mp hs
  refine ⟨V,ho,hpV,c.geom ∘ H,sm.comp (hd.mono (fun y hy => (sub hy).1))
    (fun y hy => (sub hy).2.1),fun y hy => (c.geom_mem (sub hy).2.1).1,?_⟩
  intro y hy hX
  have hXV : y ∈ X ∩ c.V := ⟨hX,(sub hy).2.2.1⟩
  have hIm : y ∈ c.geom '' c.U := by
    rw [image]
    exact hXV
  change c.geom (H y) = y
  rw [(sub hy).2.2.2 hIm]
  exact (c.section_on hXV).2

/-- The requested ambient retraction with one smooth map on all coordinates.
This works with the registered real finite-dimensional projector space. -/
theorem exists_retraction (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  apply W863CompactRetraction.of_local (W863ProjectiveCompact.smoothProj_compact hX)
  intro p
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX p
  simpa only [hc] using chart_retraction c

end W863ProjectiveRetraction

-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

theorem face_simplexEquiv_symm {n : ℕ} (s : Simplex (n + 1) E) (i : Fin (n + 2)) :
    (singularSet E).δ i ((simplexEquiv (n + 1) E).symm s) =
      (simplexEquiv n E).symm (simplexFace s i) := by
  apply (simplexEquiv n E).injective
  simp only [simplexEquiv_face, Equiv.apply_symm_apply]

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q

/-- Alternating rational face map in the finitely supported model on Mathlib's simplices. -/
noncomputable def singularBoundary (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex (n + 1) E →₀ ℚ) →ₗ[ℚ] (SingularSimplex n E →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ i : Fin (n + 2), Finsupp.single ((singularSet E).δ i s) ((-1 : ℚ) ^ i.val)

/-- The coefficient and orientation conventions agree on every chain. -/
theorem boundary_commutes (n : ℕ) :
    (chainEquiv n E).toLinearMap.comp (singularBoundary n E) =
      (boundary n).comp (chainEquiv (n + 1) E).toLinearMap := by
  apply Finsupp.lhom_ext
  intro s q
  change chainEquiv n E (singularBoundary n E (Finsupp.single s q)) =
    boundary n (chainEquiv (n + 1) E (Finsupp.single s q))
  rw [chainEquiv_single, singularBoundary, Finsupp.linearCombination_single, boundary,
    Finsupp.linearCombination_single, map_smul, map_sum]
  simp only [chainEquiv_single, simplexEquiv_face]

/-- Mathlib's actual categorical differential, written with the registered simplex faces. -/
theorem generator_d {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    (R : C) {n : ℕ} (s : Simplex (n + 1) E) :
    (singularSet E).ιChainComplex ((simplexEquiv (n + 1) E).symm s) ≫
        ((singularSet E).chainComplex R).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (singularSet E).ιChainComplex ((simplexEquiv n E).symm (simplexFace s i)) := by
  simpa only [face_simplexEquiv_symm] using
    (singularSet E).ιChainComplex_d R ((simplexEquiv (n + 1) E).symm s)

end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- This is Mathlib's singular chain functor evaluated at the space and at ℚ. -/
theorem rationalComplex_eq_functor (E : Type) [TopologicalSpace E] :
    rationalComplex E =
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj coefficients).obj
        (TopCat.of E) :=
  rfl

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]

/-- Elementwise form of the differential square. -/
theorem differential_apply (n : ℕ) (x : (rationalComplex E).X (n + 1)) :
    (degreeIso n E).hom ((rationalComplex E).d (n + 1) n x) =
      boundary n ((degreeIso (n + 1) E).hom x) :=
  ConcreteCategory.congr_hom (differential_commutes (E := E) n) x

end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)

/-- The registered complex computes the usual ℚ-valued singular homology of the space. -/
noncomputable def homologyIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj coefficients).obj
        (TopCat.of E) ≅ (registeredComplex E).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso (chainIso E)

end W863SingularHomology

-- W863PrismTransport
/- Transfer the simplicial prism, with its signed generators, to the literal
rational chain and boundary operators of the registered conjecture. -/
namespace W863PrismTransport

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains W863SingularHomology
open scoped BigOperators

variable {E : Type} [TopologicalSpace E]
variable {f g : singularSet E ⟶ singularSet E}

noncomputable def endpointMap (f : singularSet E ⟶ singularSet E) :
    registeredComplex E ⟶ registeredComplex E :=
  ((chainIso E).inv ≫ SSet.chainComplexMap f coefficients) ≫ (chainIso E).hom

noncomputable def endpoint (f : singularSet E ⟶ singularSet E) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E := ((endpointMap f).f j).hom

noncomputable def transported (H : SSet.Homotopy f g) :
    _root_.Homotopy (endpointMap f) (endpointMap g) :=
  ((H.chainComplexMap coefficients).compLeft (chainIso E).inv).compRight (chainIso E).hom

noncomputable def prism (H : SSet.Homotopy f g) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j+1) E := ((transported H).hom j (j+1)).hom

noncomputable def piece (H : SSet.Homotopy f g) {j : ℕ} (i : Fin (j+1))
    (s : Simplex j E) : Simplex (j+1) E :=
  simplexEquiv (j+1) E (H.toSimplicialObjectHomotopy.h i ((simplexEquiv j E).symm s))

private theorem incl_inv {j : ℕ} (s : SingularSimplex j E) :
    registeredι (simplexEquiv j E s) ≫ (degreeIso j E).inv =
      (singularSet E).ιChainComplex (R := coefficients) s := by
  rw [← ι_degreeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem incl_index {p q : ℕ} (u : SingularSimplex p E ⟶ SingularSimplex q E)
    (s : SingularSimplex p E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (sigmaConst.obj coefficients).map u =
      (singularSet E).ιChainComplex (R := coefficients) (u s) := by
  change Sigma.ι (fun _ : SingularSimplex p E => coefficients) s ≫
    Sigma.map' (f := fun _ : SingularSimplex p E => coefficients)
      (g := fun _ : SingularSimplex q E => coefficients) u (fun _ => 𝟙 coefficients) =
    Sigma.ι (fun _ : SingularSimplex q E => coefficients) (u s)
  rw [Sigma.ι_comp_map', Category.id_comp]

theorem endpoint_single (f : singularSet E ⟶ singularSet E) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    endpoint f j (Finsupp.single s a) =
      Finsupp.single (simplexEquiv j E (f.app _ ((simplexEquiv j E).symm s))) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  have h : registeredι (simplexEquiv j E t) ≫ (endpointMap f).f j =
      registeredι (simplexEquiv j E (f.app _ t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (SSet.chainComplexMap f coefficients).f j) ≫
      (degreeIso j E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, SSet.ι_chainComplexMap_f, ι_degreeIso]
  rw [Equiv.symm_apply_apply]
  have value := congrArg (fun u : coefficients ⟶ ModuleCat.of ℚ (Chain j E) => u.hom a) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, endpoint] using value

private theorem signed_comp {A B C D : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (l : A ⟶ B) (m : I → (B ⟶ C)) (r : C ⟶ D) (w : I → ℤ) :
    (l ≫ (-∑ i, w i • m i)) ≫ r = -∑ i, w i • ((l ≫ m i) ≫ r) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

private theorem signed_apply {A B : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (m : I → (A ⟶ B)) (w : I → ℤ) (a : A) :
    (-∑ i, w i • m i).hom a = -∑ i, w i • (m i).hom a := by
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

theorem prism_single (H : SSet.Homotopy f g) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    prism H j (Finsupp.single s a) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • Finsupp.single (piece H i s) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  let h := H.toSimplicialObjectHomotopy
  have signed : (H.chainComplexMap coefficients).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • (sigmaConst.obj coefficients).map (h.h i) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (h.whiskerRight (sigmaConst.obj coefficients)) j
  have eqn : registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • registeredι (simplexEquiv (j+1) E (h.h i t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (H.chainComplexMap coefficients).hom j (j+1)) ≫
      (degreeIso (j+1) E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, signed]
    have dist := signed_comp (A := coefficients)
      (B := (sigmaConst.obj coefficients).obj (SingularSimplex j E))
      (C := (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E))
      ((singularSet E).ιChainComplex (R := coefficients) t)
      (fun i : Fin (j+1) => (sigmaConst.obj coefficients).map (h.h i))
      (degreeIso (j+1) E).hom (fun i => (-1 : ℤ)^i.val)
    calc
      _ = -∑ i : Fin (j+1), (-1 : ℤ)^i.val •
          (((singularSet E).ιChainComplex (R := coefficients) t ≫
            (sigmaConst.obj coefficients).map (h.h i)) ≫ (degreeIso (j+1) E).hom) := dist
      _ = _ := by
        exact congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) => -q)
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) =>
              (-1 : ℤ)^i.val • q)
              ((congrArg (fun q : coefficients ⟶
                  (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E) =>
                    q ≫ (degreeIso (j+1) E).hom)
                (incl_index (h.h i) t)).trans (ι_degreeIso (h.h i t))))
  change (registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1)).hom a = _
  rw [eqn, signed_apply]
  simp only [piece, h, Equiv.symm_apply_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]

theorem boundary_zero (H : SSet.Homotopy f g) (c : Chain 0 E) :
    boundary 0 (prism H 0 c) = endpoint f 0 c - endpoint g 0 c := by
  have comm := (transported H).comm 0
  rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
    registeredComplex_d] at comm
  have eqn : endpoint f 0 c = boundary 0 (prism H 0 c) + endpoint g 0 c := by
    have val := congrArg (fun u : (registeredComplex E).X 0 ⟶ (registeredComplex E).X 0 =>
        u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

theorem boundary_succ (H : SSet.Homotopy f g) (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (prism H (j+1) c) =
      endpoint f (j+1) c - endpoint g (j+1) c - prism H j (boundary j c) := by
  have comm := (transported H).comm (j+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    registeredComplex_d, registeredComplex_d] at comm
  have eqn : endpoint f (j+1) c =
      prism H j (boundary j c) + boundary (j+1) (prism H (j+1) c) + endpoint g (j+1) c := by
    have val := congrArg (fun u : (registeredComplex E).X (j+1) ⟶
          (registeredComplex E).X (j+1) => u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

end W863PrismTransport

-- W863SimplexFaces
/- Affine coordinate formulae for the registered simplexFace. The affine-barycentric
inverse used here builds on the earlier extension analysis by AscentSB in
findings/hodge/Audit.lean, commit 1e79be8f4a9373432247a69fae3748a59f9046b6. -/

namespace W863SimplexFaces

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open scoped BigOperators

theorem at_omitted {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have empty : Finset.univ.filter (fun a : Fin (j+1) => i.succAbove a = i) = ∅ := by
    ext a
    simp [Fin.succAbove_ne]
  rw [empty, Finset.sum_empty]

theorem at_retained {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) (a : Fin (j+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove a) = _
  rw [FunOnFinite.linearMap_apply_apply]
  have one : Finset.univ.filter (fun b : Fin (j+1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b
    simp
  rw [one, Finset.sum_singleton]

/-- Face zero restores the skipped coordinate as the first affine coordinate.
Face i+1 inserts zero at the affine coordinate i. -/
noncomputable def faceAffine {j : ℕ} (i : Fin (j+2)) (u : Param j) : Param (j+1) :=
  Fin.cases (Fin.cons (1 - ∑ a, u a) u) (fun b => b.insertNth 0 u) i

theorem affine_face_zero {j : ℕ} (t : BarySimplex j) :
    affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t) =
      Fin.cons (1 - ∑ a, affine t a) (affine t) := by
  calc
    _ = t.val := funext fun a => at_retained (0 : Fin (j+2)) t a
    _ = _ := (congrArg Subtype.val (bary_affine t)).symm

theorem affine_face_succ {j : ℕ} (i : Fin (j+1)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) = i.insertNth 0 (affine t) := by
  apply Fin.eq_insertNth_iff.mpr
  refine ⟨at_omitted i.succ t, ?_⟩
  funext a
  change (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove a).succ = t.val a.succ
  rw [← Fin.succ_succAbove_succ]
  exact at_retained i.succ t a.succ

theorem affine_face {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succAbove t) = faceAffine i (affine t) :=
  Fin.cases (affine_face_zero t) (fun b => affine_face_succ b t) i

theorem extension_on_face {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (j+1) E)
    (g : Param (j+1) → E) (hg : ∀ t, g (affine t) = s t)
    (i : Fin (j+2)) (t : BarySimplex j) :
    g (faceAffine i (affine t)) = simplexFace s i t := by
  rw [← affine_face]
  exact hg (_root_.stdSimplex.map i.succAbove t)

end W863SimplexFaces

-- W863Bernstein
/- Ordered-word Bernstein approximation on the registered barycentric simplex.
Using words rather than multiplicities removes multinomial coefficients from the
proof that faces commute at the very same approximation degree. -/

namespace W863Bernstein

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
open scoped BigOperators ContDiff

noncomputable def weight {j m : ℕ} (x : BarySimplex j) (w : Fin m → Fin (j+1)) : ℝ :=
  ∏ r, x.val (w r)

theorem weight_nonneg {j m : ℕ} (x : BarySimplex j) (w : Fin m → Fin (j+1)) :
    0 ≤ weight x w := Finset.prod_nonneg fun r _ => x.property.1 (w r)

theorem sum_weight {j m : ℕ} (x : BarySimplex j) :
    (∑ w : Fin m → Fin (j+1), weight x w) = 1 := by
  change (∑ w : Fin m → Fin (j+1), ∏ r, x.val (w r)) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin (j+1)) => x.val i)]
  simp only [x.property.2, Finset.prod_const_one]

/-- Push the uniform measure on positions through the word. Degree zero has
no canonical empirical frequency and is deliberately excluded. -/
noncomputable def node {j m : ℕ} (hm : 0 < m) (w : Fin m → Fin (j+1)) : BarySimplex j := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact _root_.stdSimplex.map w (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m))

theorem node_coord {j m : ℕ} (hm : 0 < m) (w : Fin m → Fin (j+1)) (i : Fin (j+1)) :
    (node hm w).val i = (∑ r : Fin m, if w r = i then (1 : ℝ) else 0) / (m : ℝ) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  change FunOnFinite.linearMap ℝ ℝ w (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m)).val i = _
  rw [FunOnFinite.linearMap_apply_apply, div_eq_mul_inv, Finset.sum_mul]
  simp only [_root_.stdSimplex.barycenter_apply, Fintype.card_fin, Finset.sum_filter,
    ite_mul, one_mul, zero_mul]

theorem node_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1)) (w : Fin m → Fin (j+1)) :
    _root_.stdSimplex.map u (node hm w) = node hm (u ∘ w) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact _root_.stdSimplex.map_comp_apply w u (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def value {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (x : BarySimplex j) : E :=
  ∑ w : Fin m → Fin (j+1), weight x w • f (node hm w)

/-- The affine barycentric coordinate functions on the entire parameter space. -/
noncomputable def coord {j : ℕ} (i : Fin (j+1)) (u : Param j) : ℝ :=
  Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ a, u a) u i

theorem coord_affine {j : ℕ} (i : Fin (j+1)) (x : BarySimplex j) :
    coord i (affine x) = x.val i :=
  congrFun (congrArg (fun y : BarySimplex j => y.val) (bary_affine x)) i

theorem smooth_coord {j : ℕ} (i : Fin (j+1)) (r : ℕ) : ContDiff ℝ r (coord i) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · change ContDiff ℝ r (fun u : Param j => 1 - ∑ a, u a)
    exact contDiff_const.sub (ContDiff.sum fun a _ => by fun_prop)
  · change ContDiff ℝ r (fun u : Param j => u a)
    fun_prop

/-- A finite vector-valued polynomial expression, globally defined on the
registered affine parameter space, even when the input is only a function. -/
noncomputable def extension {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (u : Param j) : E :=
  ∑ w : Fin m → Fin (j+1), (∏ r, coord (w r) u) • f (node hm w)

theorem extension_affine {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (x : BarySimplex j) :
    extension hm f (affine x) = value hm f x := by
  simp only [extension, value, weight, coord_affine]

theorem smooth_extension {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (r : ℕ) :
    ContDiff ℝ r (extension hm f) := by
  apply ContDiff.sum
  intro w _
  exact (contDiff_prod (fun a _ => smooth_coord (w a) r)).smul contDiff_const

noncomputable def approxSimplex {j m : ℕ} (hm : 0 < m) (s : Simplex j E) : Simplex j E :=
  ⟨value hm s, by
    have ha : Continuous (affine : BarySimplex j → Param j) :=
      continuous_pi fun a : Fin j => (continuous_apply a.succ).comp continuous_subtype_val
    have he : (fun x => extension hm (fun t => s t) (affine x)) = value hm s :=
      funext (extension_affine hm s)
    exact he ▸ (smooth_extension hm (fun t => s t) 1).continuous.comp ha⟩

theorem approxSimplex_smooth {j m : ℕ} (hm : 0 < m) (s : Simplex j E) :
    IsSmoothSimplex (approxSimplex hm s) :=
  ⟨extension hm s, smooth_extension hm s, extension_affine hm s⟩

/-- Exact naturality under the registered face, for arbitrary function values.
Words using the deleted vertex have zero weight. Every other word has a
unique lift through the increasing deletion injection. -/
theorem value_face {j m : ℕ} (hm : 0 < m) (i : Fin (j+2))
    (f : BarySimplex (j+1) → E) (x : BarySimplex j) :
    value hm f (_root_.stdSimplex.map i.succAbove x) =
      value hm (fun t => f (_root_.stdSimplex.map i.succAbove t)) x := by
  classical
  let lift : (Fin m → Fin (j+1)) → (Fin m → Fin (j+2)) := fun w => i.succAbove ∘ w
  have inj : Function.Injective lift := fun a b h => funext fun r =>
    Fin.succAbove_right_inj.mp (show i.succAbove (a r) = i.succAbove (b r) from congrFun h r)
  unfold value
  symm
  apply Finset.sum_of_injOn lift inj.injOn (fun _ _ => Finset.mem_univ _)
  · intro w _ hn
    have hit : ∃ r, w r = i := by
      by_contra! miss
      have each (r : Fin m) : ∃ a, i.succAbove a = w r := Fin.exists_succAbove_eq (miss r)
      choose a ha using each
      exact hn ⟨a, Finset.mem_univ _, funext ha⟩
    obtain ⟨r, hr⟩ := hit
    have hz : weight (_root_.stdSimplex.map i.succAbove x) w = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hr, at_omitted])
    rw [hz, zero_smul]
  · intro w _
    have weightEq : weight (_root_.stdSimplex.map i.succAbove x) (lift w) = weight x w :=
      Finset.prod_congr rfl (fun r _ => at_retained i x (w r))
    rw [weightEq]
    exact congrArg (fun z => weight x w • f z) (node_map hm i.succAbove w)

theorem approxSimplex_face {j m : ℕ} (hm : 0 < m) (i : Fin (j+2)) (s : Simplex (j+1) E) :
    simplexFace (approxSimplex hm s) i = approxSimplex hm (simplexFace s i) := by
  apply ContinuousMap.ext
  exact fun x => value_face hm i s x

end W863Bernstein

-- W863PrismCoordinates
/- Affine coordinates and support estimates for every simplex of a prism.
Both vertex maps are arbitrary. In particular these formulas apply to the
standard degree-raising simplices in the product with the simplicial interval. -/

namespace W863PrismCoordinates

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open Set Metric
open scoped ContDiff

/-- Extend the pushforward of barycentric weights to all affine parameters. -/
noncomputable def fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (u : Param q) :
    Fin (p+1) → ℝ :=
  FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i u)

theorem fullPush_affine {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (t : BarySimplex q) :
    fullPush v (affine t) = (_root_.stdSimplex.map v t).val := by
  change FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i (affine t)) =
    FunOnFinite.linearMap ℝ ℝ v t.val
  exact congrArg (FunOnFinite.linearMap ℝ ℝ v) (funext fun i => W863Bernstein.coord_affine i t)

theorem smooth_fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (r : ℕ) :
    ContDiff ℝ r (fullPush v) := by
  let L : (Fin (q+1) → ℝ) →L[ℝ] (Fin (p+1) → ℝ) :=
    ⟨FunOnFinite.linearMap ℝ ℝ v, FunOnFinite.continuous_linearMap ℝ ℝ v⟩
  exact L.contDiff.comp (contDiff_pi.mpr fun i => W863Bernstein.smooth_coord i r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight segment from x to y at t, followed elsewhere by retraction. -/
def blend (t : ℝ) (x y : E) : E := x + t • (y - x)

theorem blend_zero (x y : E) : blend 0 x y = x := by simp [blend]
theorem blend_one (x y : E) : blend 1 x y = y := by simp [blend, add_comm x]

theorem dist_blend {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    dist (blend t x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have eqn : blend t x y - x = t • (y-x) := by
    unfold blend
    abel
  rw [eqn, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))

/-- Evaluate the retracted linear homotopy on a barycentric simplex of the
product. The second vertex map supplies the time at every barycentric point. -/
noncomputable def simplex {p q : ℕ} (R : E → E) (hR : Continuous R) (s b : Simplex p E)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => R (blend ((_root_.stdSimplex.map time t).val 1)
    (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t))), by
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map time t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    exact hR.comp ((s.continuous.comp cv).add
      (ct.smul ((b.continuous.comp cv).sub (s.continuous.comp cv))))⟩

theorem smooth_simplex {p q : ℕ} (R : E → E) (hR : ContDiff ℝ ∞ R) (s b : Simplex p E)
    (hs : IsSmoothSimplex s) (hb : IsSmoothSimplex b)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    IsSmoothSimplex (simplex R hR.continuous s b v time) := by
  obtain ⟨g, hg, eg⟩ := hs
  obtain ⟨h, hh, eh⟩ := hb
  let pv := fun u : Param q => fun i : Fin p => fullPush v u i.succ
  let τ := fun u : Param q => fullPush (p := 1) time u 1
  have sv (r : ℕ) : ContDiff ℝ r pv := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (smooth_fullPush v r)
  have st (r : ℕ) : ContDiff ℝ r τ :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (smooth_fullPush time r)
  have ev (t : BarySimplex q) : pv (affine t) = affine (_root_.stdSimplex.map v t) :=
    funext fun i => congrFun (fullPush_affine v t) i.succ
  have et (t : BarySimplex q) : τ (affine t) = (_root_.stdSimplex.map time t).val 1 :=
    congrFun (fullPush_affine time t) 1
  refine ⟨fun u => R (blend (τ u) (g (pv u)) (h (pv u))), ?_, ?_⟩
  · intro r
    exact ((contDiff_infty.mp hR) r).comp (((hg r).comp (sv r)).add
      ((st r).smul (((hh r).comp (sv r)).sub ((hg r).comp (sv r)))))
  · intro t
    change R (blend (τ (affine t)) (g (pv (affine t))) (h (pv (affine t)))) =
      R (blend ((_root_.stdSimplex.map time t).val 1)
        (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t)))
    rw [ev, et, eg, eh]

/-- A single radius protects every interpolating prism at every dimension. -/
theorem uniform_tube {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ x ∈ X, R x = x) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
        ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X := by
  obtain ⟨R, hs, fix, U, ho, hx, into⟩ := W863ProjectiveRetraction.exists_retraction hX
  obtain ⟨δ, hp, ht⟩ := (W863ProjectiveCompact.smoothProj_compact hX).exists_thickening_subset_open ho hx
  exact ⟨R, hs, fix, δ, hp, fun x hx y hy t tmem => into (ht (Metric.mem_thickening_iff.mpr
    ⟨x, hx, (dist_blend tmem x y).trans_lt hy⟩))⟩

theorem stays_in {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ X := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩

end W863PrismCoordinates

-- W863BernsteinNatural
/- Naturality of the ordered-word Bernstein operator for every map of
vertices, including non-injective degeneracies. A coarse word has weight
equal to the sum of the weights of all its lifts. -/

namespace W863BernsteinNatural

open W863Bernstein

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- Independence of the m draws commutes with pushing each draw forward
through an arbitrary vertex map. This also handles empty fibers of u. -/
theorem weight_map {j l m : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (v : Fin m → Fin (l+1)) :
    weight (_root_.stdSimplex.map u x) v =
      ∑ w : Fin m → Fin (j+1), if u ∘ w = v then weight x w else 0 := by
  classical
  change (∏ r, (_root_.stdSimplex.map u x).val (v r)) = _
  simp only [map_coord]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases ok : u ∘ w = v
  · rw [if_pos ok]
    exact Finset.prod_congr rfl fun r _ => if_pos (congrFun ok r)
  · rw [if_neg ok]
    have miss : ∃ r, u (w r) ≠ v r := by
      by_contra! all
      exact ok (funext all)
    obtain ⟨r, hr⟩ := miss
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same degree works on every vertex map, not just a coface injection. -/
theorem value_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1))
    (f : BarySimplex l → E) (x : BarySimplex j) :
    value hm f (_root_.stdSimplex.map u x) =
      value hm (fun t => f (_root_.stdSimplex.map u t)) x := by
  classical
  calc
    _ = ∑ v : Fin m → Fin (l+1),
        (∑ w : Fin m → Fin (j+1), if u ∘ w = v then weight x w else 0) • f (node hm v) :=
      Finset.sum_congr rfl fun v _ =>
        congrArg (fun a : ℝ => a • f (node hm v)) (weight_map u x v)
    _ = ∑ v : Fin m → Fin (l+1), ∑ w : Fin m → Fin (j+1),
        if u ∘ w = v then weight x w • f (node hm v) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : u ∘ w = v
      · simp only [if_pos h]
      · simp only [if_neg h, zero_smul]
    _ = ∑ w : Fin m → Fin (j+1), weight x w • f (node hm (u ∘ w)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp
    _ = _ := Finset.sum_congr rfl fun w _ =>
      congrArg (fun y => weight x w • f y) (node_map hm u w).symm

/-- The actual bundled affine vertex map of the barycentric domains. -/
noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩

theorem approxSimplex_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1))
    (s : Simplex l E) :
    (approxSimplex hm s).comp (vertexMap u) = approxSimplex hm (s.comp (vertexMap u)) :=
  ContinuousMap.ext fun x => value_map hm u s x

end W863BernsteinNatural

-- W863NaturalCylinder
/- A natural family of simplex replacements gives a retracted simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863NaturalCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement commutes with affine pushforward along every map of vertices. -/
structure Transform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  obj {p : ℕ} : Simplex p E → Simplex p E
  map_obj {q p : ℕ} (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    (obj s).comp (vertexMap v) = obj (s.comp (vertexMap v))

noncomputable def evaluate (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (A.obj s) id time

theorem evaluate_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate A R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (A.obj s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

theorem evaluate_pulled (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) time =
      simplex R hR s (A.obj s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (A.obj (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (A.map_obj v s).symm

theorem evaluate_map (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate A R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) y =
    evaluate A R hR s time (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← A.map_obj, _root_.stdSimplex.map_comp_apply]
  rfl

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
noncomputable def cylinder (A : Transform E) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro st
    apply (simplexEquiv V.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate A R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom (θ.unop.toOrderHom k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))))
    rw [Equiv.apply_symm_apply]
    have leftMap := simplexEquiv_map (E := E) θ.unop st.1
    have rightMap := simplexEquiv_map (E := E) θ.unop
      ((simplexEquiv U.unop.len E).symm
        (evaluate A R hR (simplexEquiv U.unop.len E st.1)
          (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k)))
    let s : Simplex U.unop.len E := simplexEquiv U.unop.len E st.1
    let v : Fin (V.unop.len+1) → Fin (U.unop.len+1) := θ.unop.toOrderHom
    let τ : Fin (U.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv st.2).toOrderHom
    have l : evaluate A R hR (simplexEquiv V.unop.len E ((singularSet E).map θ st.1))
        (τ ∘ v) = evaluate A R hR (s.comp (vertexMap v)) (τ ∘ v) :=
      congrArg (fun b : Simplex V.unop.len E => evaluate A R hR b (τ ∘ v)) leftMap
    have r : simplexEquiv V.unop.len E ((singularSet E).map θ
        ((simplexEquiv U.unop.len E).symm (evaluate A R hR s τ))) =
        (evaluate A R hR s τ).comp (vertexMap v) :=
      rightMap.trans (congrArg (fun b : Simplex U.unop.len E => b.comp (vertexMap v))
        ((simplexEquiv U.unop.len E).apply_symm_apply (evaluate A R hR s τ)))
    exact l.trans ((evaluate_map A R hR s v τ).trans r.symm)

private theorem cylinder_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (x : SingularSimplex p E) (τ : Δ[1] _⦋p⦌) :
    simplexEquiv p E ((cylinder A R hR).app (op ⦋p⦌) (x, τ)) =
      evaluate A R hR (simplexEquiv p E x) (fun k => τ k) :=
  (simplexEquiv p E).apply_symm_apply _

noncomputable def homotopy (A : Transform E) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder A R hR) (SSet.ι₁ ≫ cylinder A R hR) where
  h := cylinder A R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
theorem piece_eq (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy A R hR) i s =
      simplex R hR s (A.obj s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  let τ := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2
  change simplexEquiv (p+1) E ((cylinder A R hR).app _
    ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α, τ)) = _
  rw [cylinder_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled A R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

theorem zero_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₀ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₀_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (0 : Fin 2) :=
    funext (SSet.ι₀_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (0 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

theorem one_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (A.obj s) := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₁ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₁_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (1 : Fin 2) :=
    funext (SSet.ι₁_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (1 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  change R (blend 1 (s t) (A.obj s t)) = R (A.obj s t)
  exact congrArg R (blend_one (s t) (A.obj s t))

end W863NaturalCylinder

-- W863RipsRealization
/- A finite flag complex of centers, with its barycentric carrier inside a
standard simplex. Its defining radius is strict at vertices; the carrier
is nevertheless closed because it is a finite union of closed faces. -/

namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

abbrev Point (ι : Type*) [Fintype ι] := ↥(_root_.stdSimplex ℝ ι)

section Faces

variable {E : Type*} [PseudoMetricSpace E]

def Carrier (c : ι → E) (δ : ℝ) : Set (Point ι) :=
  {t | ∀ i j, 0 < t.val i → 0 < t.val j → dist (c i) (c j) < δ}

def face (F : Finset ι) : Set (Point ι) :=
  {t | ∀ i, i ∉ F → t.val i = 0}

omit [Fintype ι] in
/-- Nonempty cliques, including all singletons, form an actual finite-vertex
abstract simplicial complex when the radius is positive. -/
def complex (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : AbstractSimplicialComplex ι where
  faces := {F | F.Nonempty ∧ ∀ i ∈ F, ∀ j ∈ F, dist (c i) (c j) < δ}
  isRelLowerSet_faces := fun {_} hF =>
    ⟨hF.1, fun _ sub hn => ⟨hn, fun i hi j hj => hF.2 i (sub hi) j (sub hj)⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    intro i hi j hj
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, dist_self]
    exact hδ

theorem positive_coordinate (t : Point ι) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero

theorem mem_carrier_iff_face (c : ι → E) {δ : ℝ} (hδ : 0 < δ) (t : Point ι) :
    t ∈ Carrier c δ ↔ ∃ F ∈ (complex c hδ).faces, t ∈ face F := by
  classical
  constructor
  · intro ht
    let F := Finset.univ.filter (fun i => 0 < t.val i)
    have memF (i : ι) : i ∈ F ↔ 0 < t.val i := by simp [F]
    obtain ⟨i, hi⟩ := positive_coordinate t
    refine ⟨F, ⟨⟨i, (memF i).mpr hi⟩, fun a ha b hb => ht _ _ ((memF _).mp ha) ((memF _).mp hb)⟩, ?_⟩
    intro a ha
    exact (le_of_not_gt (fun hp => ha ((memF a).mpr hp))).antisymm (t.property.1 a)
  · rintro ⟨F, hF, ht⟩ i j hi hj
    have contained (a : ι) (ha : 0 < t.val a) : a ∈ F := by
      by_contra hn
      exact ha.ne' (ht a hn)
    exact hF.2 i (contained i hi) j (contained j hj)

theorem carrier_eq (c : ι → E) {δ : ℝ} (hδ : 0 < δ) :
    Carrier c δ = ⋃ F : ↥(complex c hδ).faces, face F.val := by
  ext t
  rw [mem_carrier_iff_face c hδ, Set.mem_iUnion]
  constructor
  · rintro ⟨F, hF, ht⟩
    exact ⟨⟨F, hF⟩, ht⟩
  · rintro ⟨⟨F, hF⟩, ht⟩
    exact ⟨F, hF, ht⟩

theorem face_closed (F : Finset ι) : IsClosed (face F) := by
  classical
  have eqn : face F = ⋂ i : {i : ι // i ∉ F}, {t : Point ι | t.val i.val = 0} := by
    ext t
    change (∀ i, i ∉ F → t.val i = 0) ↔ _
    rw [Set.mem_iInter]
    exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩
  rw [eqn]
  exact isClosed_iInter fun i =>
    isClosed_eq ((continuous_apply i.val).comp continuous_subtype_val) continuous_const

theorem carrier_closed (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : IsClosed (Carrier c δ) := by
  classical
  rw [carrier_eq c hδ]
  exact isClosed_iUnion_of_finite fun F => face_closed F.val

theorem carrier_compact (c : ι → E) {δ : ℝ} (hδ : 0 < δ) : IsCompact (Carrier c δ) :=
  (carrier_closed c hδ).isCompact

end Faces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def barycenter (c : ι → E) (t : Point ι) : E := ∑ i, t.val i • c i

theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
theorem dist_barycenter_lt (c : ι → E) (t : Point ι) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]

/-- Retraction of the abstract carrier's barycentric realization into X. -/
noncomputable def realize {X : Set E} (c : ι → E) (inX : ∀ i, c i ∈ X)
    {δ : ℝ} (R : C(E,E))
    (near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X) :
    C(↥(Carrier c δ), X) := by
  let f : ↥(Carrier c δ) → E := fun t => R (barycenter c t.val)
  have hf : Continuous f :=
    R.continuous.comp ((continuous_barycenter c).comp continuous_subtype_val)
  have mem (t : ↥(Carrier c δ)) : f t ∈ X := by
    obtain ⟨j, hj⟩ := positive_coordinate t.val
    exact near (c j) (inX j) _ (dist_barycenter_lt c t.val (c j) fun i hi =>
      t.property i j hi hj)
  exact ⟨fun t => ⟨f t, mem t⟩, hf.subtype_mk mem⟩

theorem realize_apply {X : Set E} (c : ι → E) (inX : ∀ i, c i ∈ X)
    {δ : ℝ} (R : C(E,E)) (near : ∀ x ∈ X, ∀ y : E, dist y x < δ → R y ∈ X)
    (t : Carrier c δ) : (realize c inX R near t).val = R (barycenter c t.val) := rfl

end W863RipsRealization

-- W863VertexRounding
/- Rounding the vertices of a sufficiently small simplex produces one of a
finite list of affine simplices. The selection of a center at a vertex may be
discontinuous; interpolation has continuous barycentric coefficients. -/

namespace W863VertexRounding

open OMA.S_wp_hodge_conjecture W863BernsteinNatural W863RipsRealization
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

noncomputable def affineSimplex {j : ℕ} (a : Fin (j+1) → E) : Simplex j E :=
  ⟨barycenter a, continuous_barycenter a⟩

theorem affine_map {p q : ℕ} (a : Fin (p+1) → E) (v : Fin (q+1) → Fin (p+1)) :
    (affineSimplex a).comp (vertexMap v) = affineSimplex (a ∘ v) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (∑ i, ((_root_.stdSimplex.map v x).val i) • a i) = ∑ k, x.val k • a (v k)
  simp only [map_coord, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

noncomputable def labels {j : ℕ} (Q : E → ι) (s : Simplex j E) (i : Fin (j+1)) : ι :=
  Q (s (_root_.stdSimplex.vertex i))

omit [NormedSpace ℝ E] in
theorem labels_map {p q : ℕ} (Q : E → ι) (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    labels Q (s.comp (vertexMap v)) = labels Q s ∘ v := by
  funext i
  change Q (s (_root_.stdSimplex.map v (_root_.stdSimplex.vertex i))) = Q (s (_root_.stdSimplex.vertex (v i)))
  rw [_root_.stdSimplex.map_vertex]

noncomputable def transform (c : ι → E) (Q : E → ι) : W863NaturalCylinder.Transform E where
  obj s := affineSimplex (c ∘ labels Q s)
  map_obj v s := by
    rw [affine_map, labels_map, Function.comp_assoc]

theorem close {j : ℕ} (c : ι → E) (Q : E → ι) {X : Set E} {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (s : Simplex j E) (inside : ∀ x, s x ∈ X)
    (small : ∀ x y, dist (s x) (s y) < δ / 2) (x : BarySimplex j) :
    dist ((transform c Q).obj s x) (s x) < δ := by
  change dist (barycenter (c ∘ labels Q s) x) (s x) < δ
  refine dist_barycenter_lt (c ∘ labels Q s) x (s x) ?_
  intro i _
  let v : BarySimplex j := _root_.stdSimplex.vertex i
  calc
    dist (c (Q (s v))) (s x) ≤ dist (c (Q (s v))) (s v) + dist (s v) (s x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (near _ (inside v)) (small v x)
    _ = δ := add_halves _

variable [Fintype ι]

/-- The family is fixed in degree j and independent of the input chain. -/
noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩

theorem card_templates (j : ℕ) (c : ι → E) (R : C(E,E)) :
    (templates j c R).card ≤ (Fintype.card ι) ^ (j+1) := by
  classical
  simpa only [templates, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin (j+1) → ι)))
      (f := fun v => R.comp (affineSimplex (c ∘ v))))

end W863VertexRounding

-- W863SupportClasses
/- Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker

/-- Cycles with representatives supported on `Y` before forming the quotient. -/
noncomputable def supportedCycles (j : ℕ) (Y : Set E) : Submodule ℚ (Chain j E) :=
  supportedChains j Y ⊓ cycles E j

theorem mem_supportedCycles {j : ℕ} (Y : Set E) (c : Chain j E) :
    c ∈ supportedCycles j Y ↔ ChainIn Y c ∧ IsCycle c := by
  rw [supportedCycles, Submodule.mem_inf, mem_supportedChains, mem_cycles]

/-- Boundaries of rational chains supported on `X`. -/
noncomputable def supportedBoundaries (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  (supportedChains (j + 1) X).map (boundary j)

theorem mem_supportedBoundaries {j : ℕ} (X : Set E) (d : Chain j E) :
    d ∈ supportedBoundaries j X ↔
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = d := by
  simp only [supportedBoundaries, Submodule.mem_map, mem_supportedChains]

/-- Classes admitting a cycle on `Y`, with equivalence measured by boundaries in `X`. -/
noncomputable def supportImage (j : ℕ) (X Y : Set E) :
    Submodule ℚ (Chain j E ⧸ supportedBoundaries j X) :=
  (supportedCycles j Y).map (supportedBoundaries j X).mkQ

theorem representative_iff {j : ℕ} (X Y : Set E) (c : Chain j E) :
    (∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a) ↔
      (supportedBoundaries j X).mkQ c ∈ supportImage j X Y := by
  change _ ↔ (supportedBoundaries j X).mkQ c ∈
    (supportedCycles j Y).map (supportedBoundaries j X).mkQ
  constructor
  · rintro ⟨a, haY, haCycle, b, hbX, hba⟩
    have hdiff : c - a ∈ supportedBoundaries j X :=
      (mem_supportedBoundaries X (c - a)).mpr ⟨b, hbX, hba⟩
    exact Submodule.mem_map.mpr
      ⟨a, (mem_supportedCycles Y a).mpr ⟨haY, haCycle⟩,
        ((Submodule.Quotient.eq (supportedBoundaries j X)).mpr hdiff).symm⟩
  · intro h
    obtain ⟨a, ha, hclass⟩ := Submodule.mem_map.mp h
    obtain ⟨haY, haCycle⟩ := (mem_supportedCycles Y a).mp ha
    have hdiff : c - a ∈ supportedBoundaries j X :=
      (Submodule.Quotient.eq (supportedBoundaries j X)).mp hclass.symm
    exact ⟨a, haY, haCycle, (mem_supportedBoundaries X (c - a)).mp hdiff⟩

/-- The class criterion for the geometric conclusion of the registered conjecture. -/
theorem target_conclusion_iff {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) :
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      (supportedBoundaries (2 * k) X).mkQ c ∈ supportImage (2 * k) X Y := by
  constructor
  · rintro ⟨Y, hYX, hSmall, h⟩
    exact ⟨Y, hYX, hSmall, (representative_iff X Y c).mp h⟩
  · rintro ⟨Y, hYX, hSmall, h⟩
    exact ⟨Y, hYX, hSmall, (representative_iff X Y c).mpr h⟩

end W863SupportClasses

-- W863OrdinaryPrismSupport
/- Support and boundary of the simplicial prism on ordinary rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport
open W863SupportClasses
open CategoryTheory
open scoped BigOperators

section Linear
variable {E V : Type*} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]

theorem sum_on_support {j : ℕ} (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  classical
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

theorem agree_on_support {j : ℕ} (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (agree : ∀ s ∈ c.support, L (Finsupp.single s (c s)) = M (Finsupp.single s (c s))) :
    L c = M c := by
  rw [sum_on_support L c, sum_on_support M c]
  exact Finset.sum_congr rfl agree

end Linear

variable {E : Type} [TopologicalSpace E] {f g : singularSet E ⟶ singularSet E}

theorem prism_mem (H : SSet.Homotopy f g) {j : ℕ} (V : Submodule ℚ (Chain (j+1) E))
    (c : Chain j E)
    (h : ∀ s ∈ c.support, ∀ i : Fin (j+1), Finsupp.single (piece H i s) (c s) ∈ V) :
    prism H j c ∈ V := by
  classical
  rw [sum_on_support (prism H j) c]
  apply V.sum_mem
  intro s hs
  rw [prism_single]
  exact V.neg_mem (V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (h s hs i) _)

theorem inside_prism (H : SSet.Homotopy f g) {j : ℕ} (X : Set E) (c : Chain j E)
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X) :
    ChainIn X (prism H j c) := by
  apply (mem_supportedChains X _).mp
  exact prism_mem H _ c (fun s hs i => Finsupp.single_mem_supported ℚ _ (inside s hs i))

theorem boundary_on_cycle (H : SSet.Homotopy f g) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (prism H j c) = endpoint f j c - endpoint g j c := by
  cases j with
  | zero => exact boundary_zero H c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_succ, hc, map_zero, sub_zero]

end W863PrismSupport

-- W863OrdinaryRounding
/- Vertex rounding and its explicit supported filling for ordinary rational chains. -/

namespace W863SmallRepresentatives

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem cycle_of_boundary_sub {c a : Chain j E} (hz : IsCycle c) (P : Chain (j+1) E)
    (hp : boundary j P = c - a) : IsCycle a := by
  have origin := (W863SupportClasses.mem_cycles c).mpr hz
  have boundary_mem := (W863SupportClasses.mem_cycles (boundary j P)).mpr (isCycle_boundary j P)
  apply (W863SupportClasses.mem_cycles a).mp
  have h := (W863SupportClasses.cycles E j).sub_mem origin boundary_mem
  have back : c - (c - a) = a := by abel
  rwa [hp, back] at h

noncomputable def rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E)) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp ((transform c Q).obj s))

theorem rounded_single {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (s : Simplex j E) (v : ℚ) : rounded c Q R j (Finsupp.single s v) =
      Finsupp.single (R.comp ((transform c Q).obj s)) v := Finsupp.mapDomain_single

theorem rounded_preimage {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain j E) (s : Simplex j E) (hs : s ∈ (rounded c Q R j a).support) :
    ∃ t ∈ a.support, R.comp ((transform c Q).obj t) = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => R.comp ((transform c Q).obj t))
      (s := a) hs)

/-- The explicit vertex-rounded chain comes with a filling in X. Tracking
the rounded chain identifies the actual words surviving cancellation. -/
theorem rounded_filling {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ChainIn X (rounded c Q R j a) ∧ IsCycle (rounded c Q R j a) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = a - rounded c Q R j a := by
  classical
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  have cy := cycle_of_boundary_sub hz _ boundary_eq
  exact ⟨inside, cy, prism H j a, in_prism, boundary_eq⟩

end W863SmallRepresentatives

-- W863SubdivisionMesh
/- Mesh loss for a simplex of barycenters of nested faces. All sets index
vertex positions; the vertex map itself need not be injective. -/

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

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

variable {d k : ℕ} {X : Set (HSpace N)}

/-- Each derivative at a relative interior point of a smooth parametrisation
whose image stays in X lands in the derivative of a registered chart. -/
theorem tangent_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hX : SmoothProj N d X) {g : A → HSpace N} {x : A}
    (hg : ContDiffAt ℝ ∞ g x) (im : ∀ᶠ t in 𝓝 x, g t ∈ X) :
    ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z ∧ ∃ p ∈ U, projPt (z p) = g x ∧
        ∃ L : A →L[ℝ] HChartSpace d,
          fderiv ℝ g x = (fderiv ℝ (fun t => projPt (z t)) p).comp L := by
  obtain ⟨U,V,z,h,hl,ho,hx,eq,cont,left,inj⟩ := hX.2.2 _ im.self_of_nhds
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have rel : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := im.and (hg.continuousAt (ho.mem_nhds hx))
  have inv {t : A} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,he⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl, ← he,left u hu]
    rw [ev]
    exact ⟨hu,he⟩
  have hp := (inv rel.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := rel.mono fun t ht => (inv ht).2
  have hv : ContinuousAt v x :=
    (cont (g x) rel.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,rel⟩)
  have sm := W863HolomorphicCharts.lifted hl hp hg hv he (inj _ hp)
  have sf := (W863HolomorphicCharts.projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)
  refine ⟨U,z,hl,v x,hp,he.eq_of_nhds,fderiv ℝ v x,?_⟩
  rw [← he.fderiv_eq, fderiv_comp x (sf.differentiableAt (by simp))
    (sm.differentiableAt (by simp))]

theorem closed_period {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {s : Simplex (k+1) (HSpace N)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) : simplexPeriod (extDeriv η) s = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  rw [period_formula _ _ _ h he]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := k+1)] with x hx
  have hok : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    have eq : g (affine (bary t ht)) = s (bary t ht) := he _
    rw [affine_bary] at eq
    rw [eq]
    exact hin _
  obtain ⟨U,z,hl,p,hp,e,L,l⟩ := tangent_lift hX h.contDiffAt hok
  rw [← e,l]
  exact ht U z hl p hp (fun i => L (basisVec i))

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

theorem period_boundary {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (hη : ContDiff ℝ 1 η)
    (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {c : Chain (k+1) (HSpace N)} (hi : ChainIn X c) (hs : IsSmoothChain c) :
    periods η (boundary (k) c) = 0 := by
  rw [stokes_chain hη hs,periods_eq,period]
  apply Finset.sum_eq_zero
  intro s h
  have hne := Finsupp.mem_support_iff.mp h
  dsimp only
  rw [closed_period hX ht (hs _ hne) (hi _ hne),mul_zero]

end
end SimplexStokes

namespace SmoothReduction
open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding W863SmallRepresentatives
open W863SimplexInterior W863Bernstein
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

def smoothChains (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | IsSmoothSimplex s}

theorem mem_smooth (a : Chain j E) : a ∈ smoothChains E j ↔ IsSmoothChain a := by
  classical
  rw [smoothChains,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h s hs => h s (Finsupp.mem_support_iff.mp hs)⟩

theorem smooth_affine (a : Fin (j+1) → E) : IsSmoothSimplex (affineSimplex a) := by
  refine ⟨fun u => ∑ i, coord i u • a i,
    fun r => ContDiff.sum fun i _ => (smooth_coord i r).smul contDiff_const,?_⟩
  intro t
  change (∑ i, coord i (affine t) • a i) = ∑ i, t.val i • a i
  simp only [coord_affine]

theorem smooth_rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (a : Chain j E) :
    IsSmoothChain (rounded c Q R j a) := by
  intro t ht
  obtain ⟨s, _, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨g,hg,he⟩ := smooth_affine (c ∘ labels Q s)
  exact ⟨R ∘ g, fun r => (contDiff_infty.mp hr r).comp (hg r),
    fun x => congrArg R (he x)⟩

theorem smooth_prism {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) {a : Chain j E} (hs : IsSmoothChain a) :
    IsSmoothChain (prism (homotopy (transform c Q) R R.continuous) j a) := by
  apply (mem_smooth _).mp
  apply prism_mem
  intro s he i
  rw [piece_eq]
  apply Finsupp.single_mem_supported
  exact smooth_simplex R hr s ((transform c Q).obj s)
    (hs _ (Finsupp.mem_support_iff.mp he))
    (smooth_affine (c ∘ labels Q s)) _ _

section Subdivision
open W863AffineWords W863WordRealization W863RegisteredSubdivision W863SupportClasses

theorem smooth_word {m : ℕ} {s : Simplex j E} (hs : IsSmoothSimplex s)
    (v : Fin (m+1) → BarySimplex j) :
    IsSmoothSimplex (W863AffineWords.evaluate s v) := by
  obtain ⟨g,hg,he⟩ := hs
  let u : Param m → Param j := fun t i => ∑ a, coord a t * (v a).val i.succ
  have h (r : ℕ) : ContDiff ℝ r u := contDiff_pi.mpr fun i =>
    ContDiff.sum fun a _ => (smooth_coord a r).mul contDiff_const
  refine ⟨g ∘ u,fun r => (hg r).comp (h r),?_⟩
  intro t
  have eq : u (affine t) = affine (mix v t) := by
    funext i
    change (∑ a, coord a (affine t) * (v a).val i.succ) = (mix v t).val i.succ
    rw [mix_val_apply]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (fun z => z * (v a).val i.succ) (coord_affine a t)
  change g (u (affine t)) = s (mix v t)
  rw [eq]
  exact he _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L8636-L8653 (via LTS Wiki)
-- Adapted from the support argument in lift_ranges.
theorem smooth_lift {m : ℕ} (T : (Fin (m+1) → BarySimplex j) →₀ ℚ)
    {a : Chain j E} (hs : IsSmoothChain a) :
    IsSmoothChain (lift j m T a) := by
  classical
  apply (mem_smooth _).mp
  change (∑ s ∈ a.support, a s • W863AffineWords.realize s m T) ∈ smoothChains E m
  apply Submodule.sum_mem
  intro s h
  apply Submodule.smul_mem
  apply (mem_smooth _).mpr
  intro t ht
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := W863AffineWords.evaluate s) (s := T)
      (Finsupp.mem_support_iff.mpr ht))
  exact smooth_word (hs _ (Finsupp.mem_support_iff.mp h)) v

theorem smooth_iterate (m : ℕ) {c : Chain j E} (hs : IsSmoothChain c) :
    IsSmoothChain (((subdivision j)^[m]) c) := by
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold subdivision
    exact smooth_lift _ ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L9009-L9025 (via LTS Wiki)
-- Adapted to require both support and smoothness.
/-- The homotopy witnessing subdivision of a smooth cycle can be chosen
smooth and inside the original subset. -/
theorem smooth_filling (m : ℕ) {c : Chain j E} (hx : ChainIn X c)
    (hs : IsSmoothChain c) (hz : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ IsSmoothChain b ∧
      boundary j b = c - ((subdivision j)^[m]) c := by
  induction m with
  | zero =>
    exact ⟨0,(mem_supportedChains X _).mp (Submodule.zero_mem _),
      (mem_smooth _).mp (Submodule.zero_mem _),by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,hsb,eq⟩ := ih
    let u := ((subdivision j)^[m]) c
    have hi : ChainIn X u := iterate_inside m c hx
    have hu : IsSmoothChain (correction j u) := by
      unfold correction
      exact smooth_lift _ (smooth_iterate m hs)
    refine ⟨b + correction j u, (mem_supportedChains X _).mp
      (Submodule.add_mem _ ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside u hi))),
      (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr hsb) ((mem_smooth _).mpr hu)),
      ?_⟩
    rw [map_add,eq,boundary_correction_cycle _ (iterate_cycle m c hz),
      Function.iterate_succ_apply']
    change c - u + (u - subdivision j u) = c - subdivision j u
    abel

end Subdivision

open W863SupportClasses W863RegisteredSubdivision W863SmallChains
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L7791-L7830 (via LTS Wiki)
-- Adapted proof of rounded_filling retaining the actual chain homotopy.
theorem prism_data {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    let q := rounded c Q R j a
    let P := prism (homotopy (transform c Q) R R.continuous) j a
    ChainIn X q ∧ ChainIn X P ∧ (IsCycle a → boundary j P = a - q) := by
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  exact ⟨inside,in_prism,fun hz => (boundary_on_cycle H a hz).trans
    (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)⟩

theorem net {A : Type} [MetricSpace A] {Y : Set A} (hc : IsCompact Y)
    (hn : Y.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Set A), S.Finite ∧ ∃ Q : A → S, ∀ x ∈ Y, dist (Q x).val x < δ / 2 := by
  classical
  obtain ⟨S,_,fin,cov⟩ := hc.finite_cover_balls (half_pos hδ)
  have near (x : A) (hx : x ∈ Y) : ∃ y : S, dist y.val x < δ / 2 := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (cov hx)
    exact ⟨⟨y,hy⟩,by rw [dist_comm]; exact h⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨S,fin,fun t => if h : t ∈ Y then (near t h).choose else (near x hx).choose,?_⟩
  intro t ht
  simp only [dif_pos ht]
  exact (near t ht).choose_spec

theorem rounded_boundary {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain (j+1) E) :
    boundary j (rounded c Q R (j+1) a) = rounded c Q R j (boundary j a) := by
  classical
  suffices (boundary j).comp (rounded c Q R (j+1)) = (rounded c Q R j).comp (boundary j) from
    LinearMap.congr_fun this a
  apply Finsupp.lhom_ext
  intro s r
  simp only [LinearMap.comp_apply,rounded_single,boundary,Finsupp.linearCombination_single,
    map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have eq : simplexFace (R.comp ((transform c Q).obj s)) i =
      R.comp ((transform c Q).obj (simplexFace s i)) := by
    rw [show simplexFace s i = s.comp (W863BernsteinNatural.vertexMap i.succAbove)
      from rfl,← (transform c Q).map_obj]
    rfl
  rw [eq]

def controlled (δ : ℝ) (a : Chain j E) : Prop :=
  ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2

theorem compare {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (m : ℕ) (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : controlled δ (((subdivision j)^[m]) a)) :
    let q := rounded c Q R j (((subdivision j)^[m]) a)
    ChainIn X q ∧ IsSmoothChain q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
        boundary j b = a - q := by
  classical
  let u := ((subdivision j)^[m]) a
  let q := rounded c Q R j u
  let P := prism (homotopy (transform c Q) R R.continuous) j u
  obtain ⟨hi,hP,hb⟩ := prism_data c Q R fixed near tube u (iterate_inside m a hx) small
  have e : boundary j P = u - q := hb (iterate_cycle m a hz)
  have sub : ∃ b : Chain (j+1) E, ChainIn X b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
      boundary j b = a - u := by
    by_cases h : IsSmoothChain a
    · obtain ⟨b,ib,sb,eb⟩ := smooth_filling m hx h hz
      exact ⟨b,ib,fun _ => sb,eb⟩
    · obtain ⟨b,ib,eb⟩ := iterate_filling m a hx hz
      exact ⟨b,ib,fun H => (h H).elim,eb⟩
  obtain ⟨b,ib,sb,eb⟩ := sub
  refine ⟨hi,smooth_rounded _ _ _ hr _,cycle_of_boundary_sub (iterate_cycle m a hz) _ e,
    b+P,(mem_supportedChains X _).mp (Submodule.add_mem _ ((mem_supportedChains X _).mpr ib)
      ((mem_supportedChains X _).mpr hP)),fun ha => ?_,?_⟩
  · exact (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb ha))
      ((mem_smooth _).mpr (smooth_prism c Q R hr (smooth_iterate m ha))))
  · rw [map_add,eb,e]
    change a - u + (u - q) = a - q
    abel

variable {n d : ℕ} {X' : Set (HSpace n)}

theorem finite_reps (hX : SmoothProj n d X') (j : ℕ) :
    ∃ T : Finset (Simplex j (HSpace n)), ∀ a : Chain j (HSpace n), ChainIn X' a →
    IsCycle a → ∃ q : Chain j (HSpace n), q.support ⊆ T ∧ ChainIn X' q ∧
      IsSmoothChain q ∧ IsCycle q ∧ ∃ b : Chain (j+1) (HSpace n),
        ChainIn X' b ∧ (IsSmoothChain a → IsSmoothChain b) ∧ boundary j b = a - q := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,hs,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let := hs.fintype
  let c : S → HSpace n := Subtype.val
  refine ⟨templates j c R,?_⟩
  intro a hx hz
  obtain ⟨m,hm⟩ := eventually_diameter a (half_pos hδ)
  let u := ((subdivision j)^[m]) a
  refine ⟨rounded c Q R j u,?_,compare c Q R hr fixed near tube m a hx hz (hm m le_rfl)⟩
  intro t ht
  obtain ⟨s,_,rfl⟩ := rounded_preimage c Q R u t ht
  exact mem_templates c Q R s

omit [NormedSpace ℝ E] in
theorem boundary_iterate (m : ℕ) (a : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[m]) a) =
      ((subdivision j)^[m]) (boundary j a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']

/-- No initial regularity of the given filling is assumed. -/
theorem replace_filling (hX : SmoothProj n d X') {a : Chain j (HSpace n)}
    (hx : ChainIn X' a) (hs : IsSmoothChain a) (hz : IsCycle a)
    {p : Chain (j+1) (HSpace n)} (hp : ChainIn X' p) (ep : boundary j p = a) :
    ∃ b : Chain (j+1) (HSpace n), ChainIn X' b ∧ IsSmoothChain b ∧ boundary j b = a := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,_,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let c : S → HSpace n := Subtype.val
  obtain ⟨ma,ha⟩ := eventually_diameter a (half_pos hδ)
  obtain ⟨mp,hm⟩ := eventually_diameter p (half_pos hδ)
  let m := max ma mp
  let v := ((subdivision (j+1))^[m]) p
  obtain ⟨_,_,_,b,ib,sb,eb⟩ := compare c Q R hr fixed near tube m a hx hz
    (ha m (le_max_left _ _))
  have i := (prism_data c Q R fixed near tube v (iterate_inside m p hp)
    (hm m (le_max_right _ _))).1
  refine ⟨b + rounded c Q R (j+1) v,
    (mem_supportedChains X' _).mp (Submodule.add_mem _ ((mem_supportedChains X' _).mpr ib)
      ((mem_supportedChains X' _).mpr i)),
    (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb hs))
      ((mem_smooth _).mpr (smooth_rounded c Q R hr v))),?_⟩
  rw [map_add,eb,rounded_boundary,boundary_iterate,ep,sub_add_cancel]

end
end SmoothReduction

namespace PeriodDescent

open OMA.S_wp_hodge_conjecture Set
open W863SupportClasses SimplexStokes SmoothReduction

/-- Extend through a quotient when the given functional vanishes on the
overlap. Neither finiteness nor closedness of either subspace is needed. -/
theorem descend {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S B : Submodule ℚ V) (P : V →ₗ[ℚ] ℂ)
    (compat : ∀ x ∈ S, x ∈ B → P x = 0) :
    ∃ L : V →ₗ[ℚ] ℂ, (∀ x ∈ B, L x = 0) ∧ ∀ x ∈ S, L x = P x := by
  let T := B.mkQ.comp S.subtype
  obtain ⟨r,hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let f := (P.comp S.subtype).comp r
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g.comp B.mkQ, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero B).mpr hx,map_zero]
  intro x hx
  let y : S := ⟨x,hx⟩
  let t := T.rangeRestrict y
  have et : T (r t) = T y := congrArg Subtype.val (LinearMap.congr_fun hr t)
  have hsub : (r t : V) - x ∈ B := (Submodule.Quotient.eq B).mp et
  have he : P (r t : V) = P x := by
    have h := compat _ (S.sub_mem (r t).property hx) hsub
    rwa [map_sub,sub_eq_zero] at h
  exact (LinearMap.congr_fun hg t).trans he

def ExtensionStatement : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ η : AmbientForm (HSpace n) j, ContDiff ℝ 1 η →
    (∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0) →
    ∃ L : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ b, ChainIn X b → L (boundary j b) = 0) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → L c = period η c

theorem extension : ExtensionStatement := by
  intro n d j X hX η hη ht
  let S := supportedChains j X ⊓ smoothChains (HSpace n) j
  let B := (supportedChains (j+1) X).map (boundary j)
  have compat : ∀ c ∈ S, c ∈ B → periods η c = 0 := by
    intro c hc hb
    obtain ⟨a,ha,eq⟩ := Submodule.mem_map.mp hb
    have hz : IsCycle c := eq ▸ W863SingularHomology.isCycle_boundary j a
    obtain ⟨q,iq,sq,eb⟩ := replace_filling hX ((mem_supportedChains X c).mp hc.1)
      ((mem_smooth c).mp hc.2) hz ((mem_supportedChains X a).mp ha) eq
    rw [← eb]
    exact period_boundary hX hη ht iq sq
  obtain ⟨L,zero,agree⟩ := descend S B (periods η) compat
  refine ⟨L, ?_, ?_⟩
  · intro b ib
    exact zero _ (Submodule.mem_map.mpr ⟨b, (mem_supportedChains X b).mpr ib, rfl⟩)
  intro c ic sc
  exact (agree _ ⟨(mem_supportedChains X c).mpr ic, (mem_smooth c).mpr sc⟩).trans
    (periods_eq η c)

end PeriodDescent

end VerifiedStokes

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℂ

def edgeD (g : E → E → ℂ) (x : E) : E →L[ℝ] ℂ := fderiv ℝ (g x) x

def primitive (g : E → E → ℂ) : AmbientForm E 1 :=
  fun x => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1) (edgeD g x)

lemma smooth_edgeD {g : E → E → ℂ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (edgeD g) := by
  exact ContDiff.fderiv (n := ∞) (f := g) hg contDiff_id (by simp)

lemma smooth_primitive {g : E → E → ℂ} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (primitive g) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp
    (smooth_edgeD hg)

lemma derivative_at_zero {F : E → E →L[ℝ] ℂ} {x : E}
    (h : DifferentiableAt ℝ F x) :
    fderiv ℝ (fun z => F z (z-x)) x = F x := by
  have e := (h.hasFDerivAt.clm_apply ((hasFDerivAt_id x).sub_const x)).fderiv
  ext v
  simpa using DFunLike.congr_fun e v

lemma edgeD_difference {B : E → E → E → Bil E} {g : E → E → ℂ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hB : ContDiff ℝ ∞ (fun p : E × E × E => B p.1 p.2.1 p.2.2))
    {x y : E}
    (h : ∀ᶠ z in 𝓝 y, g y z - g x z + g x y = B x y z (y-x) (z-y)) :
    edgeD g y - fderiv ℝ (g x) y = B x y y (y-x) := by
  have h1 (a : E) : DifferentiableAt ℝ (g a) y :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y
  have h2 : ContDiff ℝ ∞ (fun z => B x y z (y-x)) :=
    (hB.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).clm_apply contDiff_const
  have e : (fun z => g y z - g x z + g x y) =ᶠ[𝓝 y] (fun z => B x y z (y-x) (z-y)) := h
  have e' := e.fderiv_eq (𝕜 := ℝ)
  rw [derivative_at_zero (h2.differentiable (by simp) y)] at e'
  exact (((h1 y).hasFDerivAt.sub (h1 x).hasFDerivAt).add_const (g x y)).fderiv.symm.trans e'

lemma edgeD_gradient {B : E → E → E → Bil E} {g : E → E → ℂ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hB : ContDiff ℝ ∞ (fun p : E × E × E => B p.1 p.2.1 p.2.2))
    {x : E}
    (h : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, g y z - g x z + g x y = B x y z (y-x) (z-y))
    (v w : E) :
    fderiv ℝ (edgeD g) x v w - fderiv ℝ (fderiv ℝ (g x)) x v w = B x x x v w := by
  have hx : ContDiff ℝ ∞ (g x) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hA : ContDiff ℝ ∞ (fun y => B x y y) :=
    hB.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_id))
  have e : (fun y => edgeD g y - fderiv ℝ (g x) y) =ᶠ[𝓝 x] (fun y => B x y y (y-x)) :=
    h.mono fun y hy => edgeD_difference hg hB hy
  have e' := e.fderiv_eq (𝕜 := ℝ)
  have hD := ((smooth_edgeD hg).differentiable (by simp) x).hasFDerivAt.sub
    (((hx.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
  have ed := hD.fderiv.symm.trans e'
  have e'' := ((hA.differentiable (by simp) x).hasFDerivAt.clm_apply
    ((hasFDerivAt_id x).sub_const x)).fderiv
  simpa using DFunLike.congr_fun (DFunLike.congr_fun (ed.trans e'') v) w

theorem primitive_d {B : E → E → E → Bil E} {g : E → E → ℂ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hB : ContDiff ℝ ∞ (fun p : E × E × E => B p.1 p.2.1 p.2.2))
    {x : E}
    (h : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, g y z - g x z + g x y = B x y z (y-x) (z-y))
    (v : Fin 2 → E) :
    extDeriv (primitive g) x v = B x x x (v 0) (v 1) - B x x x (v 1) (v 0) := by
  have hx : ContDiff ℝ ∞ (g x) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hs := hx.contDiffAt.isSymmSndFDerivAt (x := x) (by simp; decide)
  have hD (u w : E) :
      fderiv ℝ (fun y => edgeD g y w) x u = fderiv ℝ (edgeD g) x u w := by
    have e := (((smooth_edgeD hg).differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const w x)).fderiv
    simpa using DFunLike.congr_fun e u
  rw [extDeriv_apply ((smooth_primitive hg).differentiable (by simp) x)]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, Finset.sum_empty,add_zero, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,zero_add, pow_one, neg_smul]
  change fderiv ℝ (fun y => edgeD g y (v 1)) x (v 0) +
    -fderiv ℝ (fun y => edgeD g y (v 0)) x (v 1) = _
  rw [hD,hD,← edgeD_gradient hg hB h,← edgeD_gradient hg hB h,hs (v 0) (v 1)]
  abel

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/- The compact-parameter argument is adapted from the preceding
period construction, itself based on @longvvy and ParamIntegral. -/
section CompactParameter
variable {G M : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup M] [NormedSpace ℝ M]
  {n j : ℕ} (μ : Measure G) [IsFiniteMeasure μ] (r : G → M)

section Parametric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ M] [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma sample_integrable {f : M → E → F} (hr : Continuous r)
    (h : Continuous (fun p : M × E => f p.1 p.2)) (x : E) :
    Integrable (fun g => f (r g) x) μ :=
  integrableOn_univ.mp ((h.comp (hr.prodMk continuous_const)).continuousOn.integrableOn_compact
    isCompact_univ)

private lemma partial_smooth {f : M → E → F}
    (h : ContDiff ℝ ∞ (fun p : M × E => f p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : M × E => fderiv ℝ (f p.1) p.2) := by
  have h' : ContDiff ℝ ∞ (Function.uncurry (fun p : M × E => f p.1)) :=
    h.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact ContDiff.fderiv (n := ∞) (f := fun p : M × E => f p.1) h' contDiff_snd (by simp)

variable [FiniteDimensional ℝ E]

private lemma sample_deriv {f : M → E → F} (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × E => f p.1 p.2)) (x : E) :
    HasFDerivAt (fun y => ∫ g, f (r g) y ∂μ) (∫ g, fderiv ℝ (f (r g)) x ∂μ) x := by
  let B := Metric.closedBall x 1
  have hB : B ∈ 𝓝 x := Metric.closedBall_mem_nhds x one_pos
  have hc := (isCompact_univ (X := G)).prod (isCompact_closedBall x 1)
  have hd := partial_smooth (f := f) h
  have hdc : Continuous (fun p : G × E => fderiv ℝ (f (r p.1)) p.2) :=
    hd.continuous.comp ((hr.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hdc.continuousOn
  have hslice (g : G) : ContDiff ℝ ∞ (f (r g)) := h.comp (contDiff_const.prodMk contDiff_id)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y g => f (r g) y) (F' := fun y g => fderiv ℝ (f (r g)) y)
    (bound := fun _ => C) (μ := μ) hB
    (Eventually.of_forall fun y => (sample_integrable μ r (f := f) hr h.continuous y).aestronglyMeasurable)
    (sample_integrable μ r (f := f) hr h.continuous x)
    (sample_integrable μ r (f := fun m => fderiv ℝ (f m)) hr hd.continuous x).aestronglyMeasurable
    (Eventually.of_forall fun g y hy => hC (g,y) ⟨mem_univ _,hy⟩) (integrable_const _)
    (Eventually.of_forall fun g y _ => ((hslice g).differentiable (by simp) y).hasFDerivAt)

lemma sample_contDiff_nat (hr : Continuous r) (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → E → F},
      ContDiff ℝ ∞ (fun p : M × E => f p.1 p.2) →
      ContDiff ℝ k (fun x => ∫ g, f (r g) x ∂μ) := by
  induction k with
  | zero =>
    intro F _ _ f h
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (sample_deriv μ r (f := f) hr h x).continuousAt)
  | succ k ih =>
    intro F _ _ f h
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (sample_deriv μ r (f := f) hr h x).differentiableAt, by simp, ?_⟩
    have hd : fderiv ℝ (fun y => ∫ g, f (r g) y ∂μ) =
        fun x => ∫ g, fderiv ℝ (f (r g)) x ∂μ :=
      funext fun x => (sample_deriv μ r (f := f) hr h x).fderiv
    rw [hd]
    exact ih (f := fun m => fderiv ℝ (f m)) (partial_smooth (f := f) h)

end Parametric

end CompactParameter

theorem smooth_integral {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : Param j → V → F} (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ t in Domain j, f t x) := by
  let K := Domain j
  have hK : IsCompact K := compact_domain j
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ : Measure K := volume.comap Subtype.val
  let : IsFiniteMeasure μ := by
    constructor
    change (volume.comap (Subtype.val : K → Param j)) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, Set.image_univ,
      Subtype.range_coe]
    exact hK.measure_lt_top
  have e : (fun x => ∫ t in Domain j, f t x) = (fun x => ∫ t, f (Subtype.val t) x ∂μ) :=
    funext fun x => (integral_subtype_comap hK.measurableSet (fun t => f t x)).symm
  rw [e]
  exact contDiff_infty.mpr fun k =>
    sample_contDiff_nat μ Subtype.val continuous_subtype_val k (f := f) h

def area : ℝ := volume.real (Domain 2)

lemma area_pos : 0 < area := by
  let x : Param 2 := fun _ => 1/4
  have hc : Continuous (fun z : Param 2 => ∑ i, z i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have he : ∀ᶠ z : Param 2 in 𝓝 x, ∀ i, 0 < z i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (show (0:ℝ) < x i by norm_num [x]))
  have ht : ∀ᶠ z : Param 2 in 𝓝 x, (∑ i, z i) < 1 := hc.continuousAt.eventually
    (gt_mem_nhds (by norm_num [x,Fin.sum_univ_two]))
  have hn : Domain 2 ∈ 𝓝 x := by
    filter_upwards [he,ht] with y hy hx
    exact ⟨fun i => (hy i).le,hx.le⟩
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hn).ne'
    (compact_domain 2).measure_lt_top.ne

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863SupportClasses SmoothReduction W863VertexRounding

def Vanishes (X : Set (HSpace n)) (η : AmbientForm (HSpace n) 2) : Prop :=
  ∀ c : Chain 2 (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c → period η c = 0

/-- A cochain primitive on smooth singular chains. It has no regularity
requirement on families of edges. -/
theorem exists_edge {η : AmbientForm (HSpace n) 2} (h : Vanishes X η) :
    ∃ L : Chain 1 (HSpace n) →ₗ[ℚ] ℂ,
      ∀ c, ChainIn X c → IsSmoothChain c → L (boundary 1 c) = period η c := by
  let S := supportedChains 2 X ⊓ smoothChains (HSpace n) 2
  let T := (boundary 1).comp S.subtype
  obtain ⟨r,hr⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let f := ((periods η).comp S.subtype).comp r
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g, ?_⟩
  intro c hc hs
  let a : S := ⟨c,(mem_supportedChains X c).mpr hc,(mem_smooth c).mpr hs⟩
  let t := T.rangeRestrict a
  have e : T (r t) = T a := congrArg Subtype.val (LinearMap.congr_fun hr t)
  have hz : IsCycle ((r t - a : S) : Chain 2 (HSpace n)) := by
    change T (r t - a) = 0
    rw [map_sub,e,sub_self]
  have hsub := (r t - a).property
  have eq := h _ ((mem_supportedChains X _).mp hsub.1) ((mem_smooth _).mp hsub.2) hz
  rw [← periods_eq,Submodule.coe_sub,map_sub,sub_eq_zero] at eq
  exact (LinearMap.congr_fun hg t).trans (eq.trans (periods_eq η c))

def retractSimplex (r : C(E,E)) (v : Fin (j+1) → E) : Simplex j E :=
  r.comp (affineSimplex v)

lemma retractSmooth {r : C(E,E)} (hr : ContDiff ℝ ∞ r) (v : Fin (j+1) → E) :
    IsSmoothSimplex (retractSimplex r v) := by
  obtain ⟨g,hg,he⟩ := smooth_affine v
  exact ⟨r ∘ g, fun l => (contDiff_infty.mp hr l).comp (hg l), fun t => congrArg r (he t)⟩

lemma retractFace (r : C(E,E)) (v : Fin (j+2) → E) (i : Fin (j+2)) :
    simplexFace (retractSimplex r v) i = retractSimplex r (v ∘ i.succAbove) :=
  congrArg (fun s => r.comp s) (affine_map v i.succAbove)

def tri (r : C(HSpace n,HSpace n)) (η : AmbientForm (HSpace n) 2)
    (x y z : HSpace n) : ℂ := simplexPeriod η (retractSimplex r ![x,y,z])

theorem tri_exact {η : AmbientForm (HSpace n) 2} (h : Vanishes X η)
    {r : C(HSpace n,HSpace n)} (hr : ContDiff ℝ ∞ r) {ε : ℝ}
    (hin : ∀ p ∈ X, ∀ y, dist y p < ε → r y ∈ X) :
    ∃ g : HSpace n → HSpace n → ℂ, ∀ p ∈ X, ∀ x y z : HSpace n,
      dist x p < ε → dist y p < ε → dist z p < ε →
      g y z - g x z + g x y = tri r η x y z := by
  classical
  obtain ⟨L,hL⟩ := exists_edge h
  let g (x y : HSpace n) := L (Finsupp.single (retractSimplex r ![x,y]) 1)
  refine ⟨g, ?_⟩
  intro p hp x y z hx hy hz
  let v := ![x,y,z]
  let s := retractSimplex r v
  have near (i : Fin 3) : dist (v i) p < ε := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have inside : ∀ t, s t ∈ X := fun t =>
    hin p hp _ (W863RipsRealization.dist_barycenter_lt v t p (fun i _ => near i))
  have ci : ChainIn X (Finsupp.single s 1) := by
    intro b hb
    by_cases e : s = b
    · exact e ▸ inside
    · exact (hb (Finsupp.single_eq_of_ne (Ne.symm e))).elim
  have cs : IsSmoothChain (Finsupp.single s 1) := by
    intro b hb
    by_cases e : s = b
    · exact e ▸ retractSmooth hr v
    · exact (hb (Finsupp.single_eq_of_ne (Ne.symm e))).elim
  have eq := hL _ ci cs
  have face (i : Fin 3) : simplexFace s i =
      retractSimplex r ![v (i.succAbove 0),v (i.succAbove 1)] := by
    dsimp only [s]
    rw [retractFace]
    congr 1
    funext b
    fin_cases b <;> rfl
  rw [← periods_eq,periods,Finsupp.linearCombination_single,one_smul,
    boundary,Finsupp.linearCombination_single,one_smul,map_sum] at eq
  simp only [face,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Fin.val_zero,Fin.val_succ,zero_add,pow_zero,pow_one,one_add_one_eq_two,
    neg_sq,one_pow,Finsupp.single_neg,map_neg] at eq
  rw [sub_eq_add_neg,add_assoc]
  exact eq

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bilinear evaluation of a pulled back two-form. -/
def pulled (r : E → E) (η : AmbientForm E 2) (x : E) : Bil E :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((η (r x)).compContinuousLinearMap (fderiv ℝ r x)).curryLeft

lemma pulled_eval (r : E → E) (η : AmbientForm E 2) (x a b : E) :
    pulled r η x a b = η (r x) ![fderiv ℝ r x a, fderiv ℝ r x b] := by
  change η (r x) ((fderiv ℝ r x) ∘ (Fin.cons a (fun _ : Fin 1 => b))) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pulled_diag (r : E → E) (η : AmbientForm E 2) (x a : E) :
    pulled r η x a a = 0 := by
  rw [pulled_eval]
  exact (η (r x)).map_eq_zero_of_eq _ (by rfl) (show (0 : Fin 2) ≠ 1 by decide)

lemma pulled_swap (r : E → E) (η : AmbientForm E 2) (x a b : E) :
    pulled r η x b a = - pulled r η x a b := by
  have h := pulled_diag r η x (a+b)
  simp only [map_add, add_apply, pulled_diag, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma smooth_pulled [FiniteDimensional ℝ E] {r : E → E} {η : AmbientForm E 2}
    (hr : ContDiff ℝ ∞ r) (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (pulled r η) := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  simp_rw [pulled_eval]
  apply eval_smooth (v := fun x => ![fderiv ℝ r x a, fderiv ℝ r x b]) (hη.comp hr)
  intro i
  fin_cases i
  · exact (hr.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · exact (hr.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def pin (x y z : E) (t : Param 2) := x + t 0 • (y-x) + t 1 • (z-x)

lemma pin_smooth (x y z : E) : ContDiff ℝ ∞ (pin x y z) := by
  unfold pin
  fun_prop

lemma pin_face (x y z : E) (t : BarySimplex 2) :
    pin x y z (affine t) = W863VertexRounding.affineSimplex ![x,y,z] t := by
  have h := t.property.2
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h
  have e : t.val 0 = 1 - (t.val 1 + t.val 2) := by
    exact eq_sub_of_add_eq h
  change pin x y z (affine t) = ∑ i : Fin 3, t.val i • (![x,y,z] i)
  rw [Fin.sum_univ_succ,Fin.sum_univ_two,e]
  change x + t.val 1 • (y-x) + t.val 2 • (z-x) =
    (1 - (t.val 1 + t.val 2)) • x + (t.val 1 • y + t.val 2 • z)
  module

lemma pin_deriv (x y z : E) (t : Param 2) (i : Fin 2) :
    fderiv ℝ (pin x y z) t (basisVec i) = ![y-x,z-x] i := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) t).smul_const (y-x)
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) t).smul_const (z-x)
  have h := ((h0.const_add x).add h1).fderiv
  refine Eq.trans (DFunLike.congr_fun h (basisVec i)) ?_
  fin_cases i <;> simp [basisVec]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Finite weights, using the ordered product construction. -/
theorem cover (hX : SmoothProj n d X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → HSpace n) (ρ : Fin N → HSpace n → ℝ)
      (tag : HSpace n → Fin N),
      (∀ i, c i ∈ X) ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ x ∈ X, dist (c (tag x)) x < ε) ∧
      (∀ x ∈ X, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1) ∧
      ∀ y i, ρ i y ≠ 0 → dist (c i) y < ε := by
  classical
  obtain ⟨S,sub,fin,cov⟩ := (W863ProjectiveCompact.smoothProj_compact hX).finite_cover_balls (half_pos hε)
  let : Fintype S := fin.fintype
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let c : Fin N → HSpace n := fun i => (e.symm i).val
  have near (x : HSpace n) (hx : x ∈ X) : ∃ i, dist (c i) x < ε / 2 := by
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (cov hx)
    refine ⟨e ⟨y,hy⟩, ?_⟩
    simp only [c, e.symm_apply_apply, dist_comm y x]
    exact hyx
  obtain ⟨z,hz⟩ := hX.2.1.nonempty
  let tag : HSpace n → Fin N := fun x =>
    if hx : x ∈ X then (near x hx).choose else (near z hz).choose
  have close (x : HSpace n) (hx : x ∈ X) : dist (c (tag x)) x < ε / 2 := by
    simp only [tag, dif_pos hx]
    exact (near x hx).choose_spec
  let b : (i : Fin N) → ContDiffBump (c i) :=
    fun _ => ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ρ : Fin N → HSpace n → ℝ :=
    fun i y => b i y * ∏ k : Fin N with k < i, (1 - b k y)
  refine ⟨N,c,ρ,tag,fun i => sub (e.symm i).property, ?_,
    fun x hx => (close x hx).trans (half_lt_self hε), ?_, ?_⟩
  · intro i
    exact (b i).contDiff.mul (contDiff_prod (f := fun k y => 1 - b k y)
      fun k _ => contDiff_const.sub (b k).contDiff)
  · intro x hx
    have hx' : x ∈ Metric.ball (c (tag x)) (b (tag x)).rIn := by
      rw [Metric.mem_ball, dist_comm]
      exact close x hx
    filter_upwards [(b (tag x)).eventuallyEq_one_of_mem_ball hx'] with y hy
    change b (tag x) y = 1 at hy
    have hp : ∏ i, (1 - b i y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (tag x)) (sub_eq_zero.mpr hy.symm)
    rw [Finset.prod_one_sub_ordered Finset.univ (fun i => b i y)] at hp
    exact (sub_eq_zero.mp hp).symm
  · intro y i h
    by_contra! hdist
    have he : b i y = 0 := (b i).zero_of_le_dist (by rw [dist_comm]; exact hdist)
    exact h (by simp [ρ, he])

variable {ι : Type} [Fintype ι] (c : ι → E) (ρ : ι → E → ℝ)
  (f : E → E → ℂ) (T : E → E → E → ℂ)

def adjust (x : E) : ℂ := ∑ i, ρ i x • f (c i) x

def glued (x y : E) : ℂ :=
  ∑ i, ρ i x • ∑ k, ρ k y • (T (c i) x y - T (c i) (c k) y + f (c i) (c k))

lemma glued_smooth (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (hT : ContDiff ℝ ∞ (fun p : E × E × E => T p.1 p.2.1 p.2.2)) :
    ContDiff ℝ ∞ (Function.uncurry (glued c ρ f T)) := by
  unfold Function.uncurry glued
  refine ContDiff.sum fun i _ => ((hρ i).comp contDiff_fst).smul (ContDiff.sum fun k _ =>
    ((hρ k).comp contDiff_snd).smul ?_)
  exact ((hT.comp (contDiff_const.prodMk contDiff_id)).sub
    (hT.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))).add contDiff_const

omit [NormedSpace ℝ E] in
theorem glued_eq {x y p : E} {ε : ℝ}
    (totx : ∑ i, ρ i x = 1) (toty : ∑ i, ρ i y = 1)
    (hx : dist x p < ε) (hy : dist y p < ε)
    (nx : ∀ i, ρ i x ≠ 0 → dist (c i) p < ε)
    (ny : ∀ i, ρ i y ≠ 0 → dist (c i) p < ε)
    (h : ∀ a b d : E, dist a p < ε → dist b p < ε → dist d p < ε →
      f b d - f a d + f a b = T a b d) :
    glued c ρ f T x y = f x y + adjust c ρ f x - adjust c ρ f y := by
  have identity (i : ι) (hi : ρ i x ≠ 0) :
      (∑ k, ρ k y • (T (c i) x y - T (c i) (c k) y + f (c i) (c k))) =
        f x y + f (c i) x - adjust c ρ f y := by
    calc
      _ = ∑ k, ρ k y • (f x y + f (c i) x - f (c k) y) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : ρ k y = 0
        · simp [hk]
        rw [← h _ _ _ (nx i hi) hx hy, ← h _ _ _ (nx i hi) (ny k hk) hy]
        congr 1
        abel
      _ = _ := by
        simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,toty,one_smul,adjust]
  calc
    _ = ∑ i, ρ i x • (f x y + f (c i) x - adjust c ρ f y) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ρ i x = 0
      · simp [hi]
      rw [identity i hi]
    _ = _ := by
      simp only [smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_smul,totx,one_smul,adjust]

omit [NormedSpace ℝ E] in
theorem glued_local {p : E} {ε : ℝ} (hε : 0 < ε)
    (tot : ∀ᶠ y in 𝓝 p, ∑ i, ρ i y = 1)
    (active : ∀ y i, ρ i y ≠ 0 → dist (c i) y < ε/2)
    (h : ∀ a b d : E, dist a p < ε → dist b p < ε → dist d p < ε →
      f b d - f a d + f a b = T a b d) :
    ∀ᶠ y in 𝓝 p, ∀ᶠ z in 𝓝 y,
      glued c ρ f T y z - glued c ρ f T p z + glued c ρ f T p y = T p y z := by
  let near (x : E) := (∑ i, ρ i x = 1) ∧ dist x p < ε ∧ ∀ i, ρ i x ≠ 0 → dist (c i) p < ε
  have n : ∀ᶠ x in 𝓝 p, near x := by
    filter_upwards [tot, Metric.ball_mem_nhds p (half_pos hε)] with x hx hd
    have e := Metric.mem_ball.mp hd
    refine ⟨hx,e.trans (half_lt_self hε), fun i hi => ?_⟩
    exact lt_of_le_of_lt (dist_triangle _ x _) ((add_lt_add (active x i hi) e).trans_eq
      (add_halves ε))
  have eq {a b : E} (ha : near a) (hb : near b) :=
    glued_eq c ρ f T ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 h
  have np := n.self_of_nhds
  filter_upwards [n,n.eventually_nhds] with y hy hh
  filter_upwards [hh] with z hz
  rw [eq hy hz, eq np hz, eq np hy, ← h _ _ _ np.2.1 hy.2.1 hz.2.1]
  abel

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def kernel (r : E → E) (η : AmbientForm E 2) (x y z : E) : Bil E :=
  ∫ t in Domain 2, pulled r η (pin x y z t)

theorem smooth_kernel [FiniteDimensional ℝ E] {r : E → E} {η : AmbientForm E 2}
    (hr : ContDiff ℝ ∞ r) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun p : E × E × E => kernel r η p.1 p.2.1 p.2.2) := by
  apply smooth_integral (f := fun t (p : E × E × E) => pulled r η (pin p.1 p.2.1 p.2.2 t))
  refine (smooth_pulled hr hη).comp (f := fun p : Param 2 × E × E × E => pin p.2.1 p.2.2.1 p.2.2.2 p.1) ?_
  unfold pin
  fun_prop

theorem kernel_diag (r : E → E) (η : AmbientForm E 2) (x : E) :
    kernel r η x x x = area • pulled r η x := by
  simp [kernel,pin,area]

theorem kernel_apply [FiniteDimensional ℝ E] {r : E → E} {η : AmbientForm E 2}
    (hr : ContDiff ℝ ∞ r) (hη : ContDiff ℝ ∞ η) (x y z a b : E) :
    kernel r η x y z a b = ∫ t in Domain 2, pulled r η (pin x y z t) a b := by
  let A := (ContinuousLinearMap.apply ℝ ℂ b).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℂ) a)
  have ha := A.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℂ) (μ := volume.restrict (Domain 2))
    (((smooth_pulled hr hη).continuous.comp (pin_smooth x y z).continuous).continuousOn.integrableOn_compact
      (compact_domain 2))
  exact ha.symm

theorem tri_kernel {r : C(HSpace n,HSpace n)} {η : AmbientForm (HSpace n) 2}
    (hr : ContDiff ℝ ∞ r) (hη : ContDiff ℝ ∞ η) (x y z : HSpace n) :
    tri r η x y z = kernel r η x y z (y-x) (z-y) := by
  rw [tri,period_formula η (retractSimplex r ![x,y,z]) (r ∘ pin x y z) (hr.comp (pin_smooth x y z))
      (fun t => congrArg r (pin_face x y z t)),kernel_apply hr hη]
  refine setIntegral_congr_fun (compact_domain 2).measurableSet fun t _ => ?_
  rw [show z-y = (z-x) - (y-x) by abel,map_sub,pulled_diag,sub_zero,pulled_eval,
      fderiv_comp t (hr.differentiable (by simp) _) ((pin_smooth x y z).differentiable (by simp) _)]
  congr 1
  funext i
  rw [ContinuousLinearMap.comp_apply,pin_deriv]
  fin_cases i <;> rfl

theorem smooth_tri {r : C(HSpace n,HSpace n)} {η : AmbientForm (HSpace n) 2}
    (hr : ContDiff ℝ ∞ r) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun p : HSpace n × HSpace n × HSpace n => tri r η p.1 p.2.1 p.2.2) := by
  simp_rw [tri_kernel hr hη]
  exact ((smooth_kernel hr hη).clm_apply (contDiff_snd.fst.sub contDiff_fst)).clm_apply
    (contDiff_snd.snd.sub contDiff_snd.fst)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exactness after restriction to the registered tangent spaces. -/
def ExactTwo (d : ℕ) (X : Set (HSpace n)) (η : AmbientForm (HSpace n) 2) : Prop :=
  ∃ θ : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ θ ∧
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin 2 → HChartSpace d,
        let f := fun t => projPt (g t)
        extDeriv θ (f u) (fun i => fderiv ℝ f u (v i)) =
          η (f u) (fun i => fderiv ℝ f u (v i))

lemma retract_D {r : C(HSpace n,HSpace n)} (hr : ContDiff ℝ ∞ r)
    (hf : ∀ x ∈ X, r x = x) {U : Set (HChartSpace d)}
    {g : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U g)
    {u : HChartSpace d} (hu : u ∈ U) (v : HChartSpace d) :
    let f := fun t => projPt (g t)
    fderiv ℝ r (f u) (fderiv ℝ f u v) = fderiv ℝ f u v := by
  let f := fun t => projPt (g t)
  have e : r ∘ f =ᶠ[𝓝 u] f := by
    filter_upwards [hl.1.mem_nhds hu] with y hy
    exact hf _ (hl.2.2 _ hy).2
  have h : ContDiffAt ℝ ∞ f u :=
    ((W863HolomorphicCharts.projected hl) u hu).contDiffAt (hl.1.mem_nhds hu)
  have e' := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u (hr.differentiable (by simp) _) (h.differentiableAt (by simp))] at e'
  exact DFunLike.congr_fun e' v

/-- No closedness is needed. The zero periods on all smooth rational
cycles of degree two already imply exactness on registered charts. -/
theorem exact_of_vanishes (hX : SmoothProj n d X) {η : AmbientForm (HSpace n) 2}
    (hη : ContDiff ℝ ∞ η) (h : Vanishes X η) : ExactTwo d X η := by
  obtain ⟨R,hR,fixed,ε,hε,near⟩ := uniform_tube hX
  let r : C(HSpace n,HSpace n) := ⟨R,hR.continuous⟩
  have hr : ContDiff ℝ ∞ r := hR
  have hin : ∀ p ∈ X, ∀ y, dist y p < ε → r y ∈ X := by
    intro p hp y hy
    change R y ∈ X
    simpa only [blend_one] using near p hp y hy 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨f,hf⟩ := tri_exact h hr hin
  obtain ⟨N,c,ρ,_,_,hρ,_,ht,ha⟩ := cover hX (half_pos hε)
  let a := glued c ρ f (tri r η)
  have hs : ContDiff ℝ ∞ (Function.uncurry a) :=
    glued_smooth c ρ f _ hρ (smooth_tri hr hη)
  have hloc (x : HSpace n) (hx : x ∈ X) :
      ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, a y z - a x z + a x y = kernel r η x y z (y-x) (z-y) := by
    filter_upwards [glued_local c ρ f (tri r η) hε (ht x hx) ha (hf x hx)] with y hy
    filter_upwards [hy] with z hz
    exact hz.trans (tri_kernel hr hη _ _ _)
  have na : 2 * area ≠ 0 := mul_ne_zero two_ne_zero area_pos.ne'
  refine ⟨(2 * area)⁻¹ • primitive a,contDiff_const.smul (smooth_primitive hs), ?_⟩
  intro U g hl u hu v
  let q := fun t => projPt (g t)
  let w : Fin 2 → HSpace n := fun i => fderiv ℝ q u (v i)
  have hx : q u ∈ X := (hl.2.2 u hu).2
  change extDeriv ((2 * area)⁻¹ • primitive a) (q u) w = η (q u) w
  rw [extDeriv_smul,ContinuousAlternatingMap.smul_apply,
    primitive_d hs (smooth_kernel hr hη) (hloc _ hx),kernel_diag]
  change (2 * area)⁻¹ • (area • pulled r η (q u) (w 0) (w 1) -
    area • pulled r η (q u) (w 1) (w 0)) = _
  have we (i : Fin 2) : fderiv ℝ r (q u) (w i) = w i := retract_D hr fixed hl hu (v i)
  have eq : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
  rw [pulled_swap _ _ _ (w 0) (w 1), smul_neg,sub_neg_eq_add, ← two_smul ℝ,
    ← mul_smul (2 : ℝ) area,inv_smul_smul₀ na,pulled_eval,we,we,eq,show r (q u) = q u from fixed _ hx]

lemma simplex_agree {s : Simplex j (HSpace n)} (hX : SmoothProj n d X) (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) {ξ ν : AmbientForm (HSpace n) j}
    (ht : ∀ t, ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, projPt (z u) = s t →
      ∀ v : Fin j → HChartSpace d,
        ξ (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) =
        ν (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i))) :
    simplexPeriod ξ s = simplexPeriod ν s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  have ev (t : Param j) (ht : t ∈ Domain j) : g t = s (bary t ht) := by
    have e : g (affine (bary t ht)) = s (bary t ht) := he _
    rwa [affine_bary] at e
  rw [period_formula _ _ _ h he,period_formula _ _ _ h he]
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have hok : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    rw [ev t ht]
    exact hin _
  obtain ⟨U,z,hl,p,hp,e,L,l⟩ := tangent_lift hX h.contDiffAt hok
  rw [← e,l]
  exact ht _ U z hl p hp (e.trans (ev x (interior_subset hx))) (fun i => L (basisVec i))

theorem vanishes_of_exact (hX : SmoothProj n d X) {η : AmbientForm (HSpace n) 2}
    (h : ExactTwo d X η) : Vanishes X η := by
  obtain ⟨θ,hθ,he⟩ := h
  intro c hc hs hz
  have e := stokes_chain (contDiff_infty.mp hθ 1) hs
  change boundary 1 c = 0 at hz
  rw [hz,map_zero,periods_eq] at e
  refine Eq.trans ?_ e.symm
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s ht
  have hne := Finsupp.mem_support_iff.mp ht
  exact congrArg (fun z => (c s : ℂ) * z)
    (simplex_agree hX (hs _ hne) (hc _ hne) (ξ := η) (ν := extDeriv θ)
      (fun _ U g hl u hu _ v => (he U g hl u hu v).symm))

theorem two_iff (hX : SmoothProj n d X) {η : AmbientForm (HSpace n) 2}
    (hη : ContDiff ℝ ∞ η) : Vanishes X η ↔ ExactTwo d X η :=
  ⟨exact_of_vanishes hX hη,vanishes_of_exact hX⟩

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863SupportClasses SmoothReduction

def OK (X : Set (HSpace n)) (c : Chain j (HSpace n)) : Prop :=
  ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c

def Closed (d : ℕ) (X : Set (HSpace n)) (η : AmbientForm (HSpace n) j) : Prop :=
    (∀ r : ℕ, ContDiff ℝ r η) ∧
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U g → ∀ u ∈ U, ∀ v : Fin (j+1) → HChartSpace d,
        extDeriv η (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0

/-- A fixed finite list of smooth rational cycles works simultaneously
for all smooth closed forms in a given positive degree. -/
theorem detecting_list (hX : SmoothProj n d X) (j : ℕ) :
    ∃ (r : ℕ) (c : Fin r → Chain (j+1) (HSpace n)), (∀ i, OK X (c i)) ∧
      ∀ η : AmbientForm (HSpace n) (j+1), Closed d X η →
        (∀ i, period η (c i) = 0) → ∀ a, OK X a → period η a = 0 := by
  classical
  obtain ⟨T,hT⟩ := finite_reps hX (j+1)
  let K := Finsupp.supported ℚ ℚ (T : Set (Simplex (j+1) (HSpace n)))
  let S := K ⊓ (supportedChains (j+1) X ⊓ (smoothChains (HSpace n) (j+1) ⊓
    LinearMap.ker (boundary j)))
  let F : S →ₗ[ℚ] (T → ℚ) := {
    toFun := fun s t => s.val t.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro a ha
    apply Subtype.ext
    ext s
    by_cases hs : s ∈ T
    · exact congrFun ha ⟨s,hs⟩
    · by_contra hc
      exact hs ((show (a.val).support ⊆ T from a.property.1) (Finsupp.mem_support_iff.mpr hc))
  let : FiniteDimensional ℚ S := FiniteDimensional.of_injective F hF
  let b := Module.finBasis ℚ S
  refine ⟨Module.finrank ℚ S,fun i => (b i).val,fun i => ?_,?_⟩
  · have h := (b i).property.2
    exact ⟨(mem_supportedChains X _).mp h.1,(mem_smooth _).mp h.2.1,LinearMap.mem_ker.mp h.2.2⟩
  intro η hη hzero a ha
  obtain ⟨q,hq,hqX,hqs,hqz,u,hu,su,eu⟩ := hT a ha.1 ha.2.2
  have eq := period_boundary hX (hη.1 1) hη.2 hu (su ha.2.1)
  rw [eu,map_sub,sub_eq_zero,periods_eq] at eq
  rw [eq]
  let z : S := ⟨q,hq,(mem_supportedChains X _).mpr hqX,
    (mem_smooth _).mpr hqs,LinearMap.mem_ker.mpr hqz⟩
  let L := (periods η).comp S.subtype
  have hz : L = 0 := by
    apply b.ext
    intro i
    change periods η (b i).val = 0
    rw [periods_eq]
    exact hzero i
  exact DFunLike.congr_fun hz z

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedSpace (d : ℕ) (X : Set (HSpace n)) (j : ℕ) :
    Submodule ℂ (AmbientForm (HSpace n) j) where
  carrier := {η | Closed d X η}
  zero_mem' := by
    refine ⟨fun l => contDiff_const, ?_⟩
    intro U g hg u hu v
    simp [extDeriv]
    rw [ContinuousAlternatingMap.alternatizeUncurryFin,map_zero]
    rfl
  add_mem' := by
    intro a b ha hb
    change Closed d X a at ha
    change Closed d X b at hb
    refine ⟨fun l => (ha.1 l).add (hb.1 l), ?_⟩
    intro U g hg u hu v
    rw [extDeriv_add ((ha.1 1).differentiable (by simp) _)
      ((hb.1 1).differentiable (by simp) _),ContinuousAlternatingMap.add_apply,
      ha.2 _ _ hg u hu v,hb.2 _ _ hg u hu v,zero_add]
  smul_mem' := by
    intro t b hb
    change Closed d X b at hb
    refine ⟨fun l => contDiff_const.smul (hb.1 l), ?_⟩
    intro U g hg u hu v
    have db := (hb.1 1).differentiable (by simp) (projPt (g u))
    have mul : extDeriv (t • b) (projPt (g u)) = t • extDeriv b (projPt (g u)) := by
      simp only [extDeriv,fderiv_const_smul db,ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rw [mul,ContinuousAlternatingMap.smul_apply,hb.2 _ _ hg u hu v,smul_zero]

section SimplexAdd
variable {s : Simplex j (HSpace n)}

lemma simplex_integrable {ξ : AmbientForm (HSpace n) j} (h : Continuous ξ)
    (hs : IsSmoothSimplex s) :
    IntegrableOn (fun t => ξ (simplexExtension s t) (fun i =>
      fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) (Domain j) volume := by
  have he : ContDiff ℝ 1 (simplexExtension s) := by
    rw [simplexExtension,dif_pos hs]
    exact hs.choose_spec.1 1
  have hd := he.continuous_fderiv one_ne_zero
  have hc : Continuous (fun t => ξ (simplexExtension s t) (fun i =>
      fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) :=
    (h.comp he.continuous).eval (continuous_pi fun i => hd.clm_apply continuous_const)
  exact hc.continuousOn.integrableOn_compact (compact_domain j)

lemma simplex_add {ξ ν : AmbientForm (HSpace n) j} (hξ : ContDiff ℝ ∞ ξ)
    (hν : ContDiff ℝ ∞ ν) (hs : IsSmoothSimplex s) :
    simplexPeriod (fun x => ξ x + ν x) s = simplexPeriod ξ s + simplexPeriod ν s := by
  simpa only [simplexPeriod,ContinuousAlternatingMap.add_apply] using
    integral_add (simplex_integrable hξ.continuous hs) (simplex_integrable hν.continuous hs)

end SimplexAdd

def coordinates {r : ℕ} (d : ℕ) (X : Set (HSpace n)) (c : Fin r → Chain j (HSpace n))
    (hc : ∀ i, OK X (c i)) : closedSpace d X j →ₗ[ℂ] (Fin r → ℂ) where
  toFun := fun a i => period a.val (c i)
  map_add' := by
    intro a b
    funext i
    change period (a.val+b.val) (c i) = period a.val (c i) + period b.val (c i)
    have ha : Closed d X a.val := a.property
    have hb : Closed d X b.val := b.property
    unfold period Finsupp.sum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have e : simplexPeriod (a.val+b.val) s = simplexPeriod a.val s + simplexPeriod b.val s :=
      simplex_add (contDiff_infty.mpr ha.1) (contDiff_infty.mpr hb.1)
        ((hc i).2.1 s (Finsupp.mem_support_iff.mp hs))
    dsimp only
    rw [e,mul_add]
  map_smul' := by
    intro t a
    funext i
    change period (t • a.val) (c i) = t * period a.val (c i)
    unfold period Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only
    have h : simplexPeriod (t • a.val) s = t * simplexPeriod a.val s := by
      simp only [simplexPeriod,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
        smul_eq_mul,integral_const_mul]
    rw [h,mul_left_comm]

theorem coeffs {V : Type} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (T : V →ₗ[ℂ] (Fin r → ℂ)) (L : V →ₗ[ℂ] ℂ) (h : ∀ v, T v = 0 → L v = 0) :
    ∃ s : Fin r → ℂ, ∀ v, L v = ∑ i, s i * T v i := by
  obtain ⟨R,hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨p,hp⟩ := (L.comp R).exists_extend
  refine ⟨fun i => p (Pi.single i 1),?_⟩
  intro v
  let a := T.rangeRestrict v
  have he : T (R a) = T v := congrArg Subtype.val (LinearMap.congr_fun hR a)
  have hv := h (R a - v) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hv
  have hl : p (T v) = L v := (LinearMap.congr_fun hp a).trans hv
  rw [← hl]
  have eq : T v = ∑ i, T v i • (Pi.single i (1 : ℂ) : Fin r → ℂ) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- One choice of the cycles works for every complex functional that
annihilates exact forms. -/
theorem finite_duals (hX : SmoothProj n d X) :
    ∃ (r : ℕ) (c : Fin r → Chain 2 (HSpace n)), (∀ i, OK X (c i)) ∧
      ∀ L : AmbientForm (HSpace n) 2 →ₗ[ℂ] ℂ,
        (∀ η, Closed d X η → ExactTwo d X η → L η = 0) →
        ∃ s : Fin r → ℂ, ∀ η, Closed d X η → L η = ∑ i, s i * period η (c i) := by
  obtain ⟨r,c,hc,he⟩ := detecting_list hX 1
  refine ⟨r,c,hc,?_⟩
  intro L h
  let T := coordinates d X c hc
  let F := L.comp (closedSpace d X (1+1)).subtype
  have hF (a) (hz : T a = 0) : F a = 0 := by
    have hη : Closed d X a.val := a.property
    apply h a.val hη
    apply exact_of_vanishes hX (contDiff_infty.mpr hη.1)
    intro u hu hs hv
    exact he a.val hη (fun i => congrFun hz i) u ⟨hu,hs,hv⟩
  obtain ⟨s,hs⟩ := coeffs (V := ↥(closedSpace d X (1+1))) (r := r) T F hF
  exact ⟨s,fun η hη => hs ⟨η,hη⟩⟩

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open CategoryTheory W863PrismTransport W863PrismSupport W863NaturalCylinder SmoothReduction

/-- One tube for every degree and every smooth cycle. -/
structure Tube (X : Set (HSpace n)) where
  r : C(HSpace n,HSpace n)
  smooth : ContDiff ℝ ∞ r
  fixed : ∀ x ∈ X, r x = x
  δ : ℝ
  pos : 0 < δ
  near : ∀ x ∈ X, ∀ y, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, r (blend t x y) ∈ X

theorem has_tube (hX : SmoothProj n d X) : Nonempty (Tube X) := by
  obtain ⟨R,hR,fix,δ,hδ,hn⟩ := uniform_tube hX
  exact ⟨⟨⟨R,hR.continuous⟩,hR,fix,δ,hδ,hn⟩⟩

def translation (z : E) : Transform E where
  obj s := ⟨fun x => s x + z, s.continuous.add continuous_const⟩
  map_obj _ _ := rfl

lemma translated_smooth (z : E) {s : Simplex j E} (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((translation z).obj s) := by
  obtain ⟨g,hg,he⟩ := hs
  exact ⟨fun t => g t + z,fun l => (hg l).add contDiff_const,
    fun t => congrArg (fun x => x + z) (he t)⟩

def retraced (R : Tube X) (η : AmbientForm (HSpace n) j) : AmbientForm (HSpace n) j :=
  fun x => (η (R.r x)).compContinuousLinearMap (fderiv ℝ R.r x)

lemma translated_period (R : Tube X) (η : AmbientForm (HSpace n) j) (z : HSpace n)
    {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod η (R.r.comp ((translation z).obj s)) =
    simplexPeriod (fun x => retraced R η (x + z)) s := by
  obtain ⟨g,hg,he⟩ := hs
  have hd := contDiff_infty.mpr hg
  let q := fun t => g t + z
  have hq : ContDiff ℝ ∞ q := hd.add contDiff_const
  have hE : ∀ t, (R.r ∘ q) (affine t) = R.r.comp ((translation z).obj s) t :=
    fun t => congrArg (fun x => R.r (x + z)) (he t)
  rw [period_formula _ _ _ (R.smooth.comp hq) hE,period_formula _ s g hd he]
  refine setIntegral_congr_fun (compact_domain _).measurableSet fun t _ => ?_
  have hD : fderiv ℝ q t = fderiv ℝ g t :=
    (((hd.differentiable (by simp) t).hasFDerivAt).add_const z).fderiv
  rw [fderiv_comp t (R.smooth.differentiable (by simp) _) (hq.differentiable (by simp) _),hD]
  rfl

theorem shift_eq (hX : SmoothProj n d X) (R : Tube X)
    {η : AmbientForm (HSpace n) j} (hη : Closed d X η)
    {a : Chain j (HSpace n)} (ha : OK X a) {z : HSpace n} (hz : ‖z‖ < R.δ) :
    period (fun x => retraced R η (x+z)) a = period η a := by
  let A := translation z
  let H := homotopy A R.r R.r.continuous
  have inside : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R.r R.r.continuous i s]
    refine stays_in R.r R.r.continuous R.near s (A.obj s)
      (ha.1 s (Finsupp.mem_support_iff.mp hs)) ?_ (spatial i) (temporal i)
    intro x
    change dist (s x + z) (s x) < _
    simpa using hz
  have smooth : IsSmoothChain (prism H j a) := by
    apply (mem_smooth _).mp
    apply prism_mem
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R.r R.r.continuous i s]
    apply Finsupp.single_mem_supported
    have h := ha.2.1 _ (Finsupp.mem_support_iff.mp hs)
    exact smooth_simplex R.r R.smooth s (A.obj s) h (translated_smooth z h) _ _
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R.r R.r.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j (HSpace n) →ₗ[ℚ] Chain j (HSpace n)) a
    intro s hs
    have he : R.r.comp s = s :=
      ContinuousMap.ext fun x => R.fixed _ (ha.1 s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single,zero_simplex,he,LinearMap.id_apply]
  have one_end : periods η (endpoint (SSet.ι₁ ≫ cylinder A R.r R.r.continuous) j a) =
      periods (fun x => retraced R η (x+z)) a := by
    apply agree_on_support ((periods η).comp
      (endpoint (SSet.ι₁ ≫ cylinder A R.r R.r.continuous) j)) _ a
    intro s hs
    rw [LinearMap.comp_apply, endpoint_single, one_simplex,periods,periods,
      Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    exact congrArg (fun y : ℂ => a s • y)
      (translated_period R η z (ha.2.1 _ (Finsupp.mem_support_iff.mp hs)))
  have e := period_boundary hX (hη.1 1) hη.2 inside smooth
  rw [boundary_on_cycle H a ha.2.2,zero_end,map_sub,one_end,sub_eq_zero,periods_eq,periods_eq] at e
  exact e.symm

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Tube
variable (R : Tube X)

def bump : ContDiffBump (0 : HSpace n) :=
  ⟨R.δ/4,R.δ/2,by have := R.pos; positivity,by linarith [R.pos]⟩

def noise := R.bump.normed volume

lemma noise_smooth : ContDiff ℝ ∞ R.noise :=
  contDiff_infty.mpr fun _ => R.bump.contDiff_normed

lemma noise_one : (∫ x, R.noise x) = 1 := R.bump.integral_normed

lemma noise_small {x : HSpace n} (h : R.noise x ≠ 0) : ‖x‖ < R.δ/2 := by
  have e : x ∈ Function.support (R.bump.normed volume) := h
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at e
  exact e

def collar := Metric.cthickening (R.δ/2) X

lemma collar_compact (hX : SmoothProj n d X) : IsCompact R.collar :=
  (W863ProjectiveCompact.smoothProj_compact hX).cthickening

lemma in_collar {x y : HSpace n} (hx : x ∈ X) (h : R.noise (y-x) ≠ 0) : y ∈ R.collar :=
  Metric.mem_cthickening_of_dist_le y x _ _ hx (by rw [dist_eq_norm]; exact (R.noise_small h).le)

lemma collar_near (hX : SmoothProj n d X) :
    ∀ y ∈ R.collar, ∀ᶠ z in 𝓝 y, R.r z ∈ X := by
  intro y hy
  have e := (W863ProjectiveCompact.smoothProj_compact hX).cthickening_eq_biUnion_closedBall
    (half_pos R.pos).le
  rw [collar,e] at hy
  obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp hy
  have hd : dist y p < R.δ := (Metric.mem_closedBall.mp he).trans_lt (half_lt_self R.pos)
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hd)] with z hz
  simpa only [blend_one] using R.near p hp z (Metric.mem_ball.mp hz) 1 ⟨zero_le_one,le_rfl⟩

theorem average_period (hX : SmoothProj n d X) {η : AmbientForm (HSpace n) j}
    (hη : Closed d X η) {a : Chain j (HSpace n)} (ha : OK X a) :
    (∫ z, R.noise z • period (fun x => retraced R η (x+z)) a) = period η a := by
  calc
    _ = ∫ z, R.noise z • period η a := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases h : R.noise z = 0
      · simp [h]
      dsimp only
      rw [shift_eq hX R hη ha ((R.noise_small h).trans (half_lt_self R.pos))]
    _ = _ := by rw [integral_smul_const,R.noise_one,one_smul]
end Tube

def dg (s : Simplex j (HSpace n)) (t : Param j) (i : Fin j) :=
  fderiv ℝ (simplexExtension s) t (basisVec i)

theorem sg_diff (s : Simplex j (HSpace n)) : ContDiff ℝ ∞ (simplexExtension s) := by
  classical
  rw [simplexExtension]
  split
  next hs => exact contDiff_infty.mpr hs.choose_spec.1
  next => exact contDiff_const

theorem dg_diff (s : Simplex j (HSpace n)) (i : Fin j) :
    ContDiff ℝ ∞ (fun t => dg s t i) :=
  ((sg_diff s).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem sg_mem {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) (hi : ∀ t, s t ∈ X)
    {t : Param j} (ht : t ∈ Domain j) : simplexExtension s t ∈ X := by
  have e : simplexExtension s (affine (bary t ht)) = s (bary t ht) := by
    rw [simplexExtension,dif_pos hs]
    exact hs.choose_spec.2 _
  rw [affine_bary] at e
  rw [e]
  exact hi _

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Tube X) (η : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))

/-- The two descriptions before and after translating the integration
variable. They involve only ambient Euclidean spaces. -/
def pointEntry (y : HSpace n) (t : Param j) : ℂ :=
  R.noise (y-simplexExtension s t) • retraced R η y (dg s t)

def shiftEntry (z : HSpace n) (t : Param j) : ℂ :=
  R.noise z • retraced R η (simplexExtension s t + z) (dg s t)

def pointValue (y : HSpace n) := ∫ t in Domain j, pointEntry R η s y t

def shiftValue (z : HSpace n) := ∫ t in Domain j, shiftEntry R η s z t

theorem eval_retraced (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun p : HSpace n × Param j => retraced R η p.1 (dg s p.2)) := by
  apply eval_smooth (v := fun p i => fderiv ℝ R.r p.1 (dg s p.2 i))
    ((hη.comp R.smooth).comp contDiff_fst)
  intro i
  exact ((R.smooth.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
    ((dg_diff s i).comp contDiff_snd)

theorem pointEntry_diff (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (Function.uncurry (pointEntry R η s)) :=
  (R.noise_smooth.comp (contDiff_fst.sub ((sg_diff s).comp contDiff_snd))).smul
    (eval_retraced R η s hη)

theorem shiftEntry_diff (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (Function.uncurry (shiftEntry R η s)) :=
  (R.noise_smooth.comp contDiff_fst).smul
    ((eval_retraced R η s hη).comp
      ((((sg_diff s).comp contDiff_snd).add contDiff_fst).prodMk contDiff_snd))

lemma entry_integral {f : HSpace n → Param j → ℂ}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ t in Domain j, f x t) := by
  have e : ContDiff ℝ ∞ (fun p : Param j × HSpace n => f p.2 p.1) :=
    h.comp (f := fun p : Param j × HSpace n => (p.2,p.1)) (contDiff_snd.prodMk contDiff_fst)
  exact smooth_integral (j := j) (V := HSpace n) (F := ℂ) (f := fun t x => f x t) e

theorem pointValue_diff (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (pointValue R η s) :=
  entry_integral (pointEntry_diff R η s hη)

theorem shiftValue_diff (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (shiftValue R η s) :=
  entry_integral (shiftEntry_diff R η s hη)

theorem shiftValue_eq (z : HSpace n) :
    shiftValue R η s z = R.noise z • simplexPeriod (fun x => retraced R η (x+z)) s := by
  simp only [shiftValue,shiftEntry,integral_smul,simplexPeriod]
  rfl

theorem pointEntry_off (hs : IsSmoothSimplex s) (hi : ∀ t, s t ∈ X)
    {y : HSpace n} (hy : y ∉ R.collar) {t : Param j} (ht : t ∈ Domain j) :
    pointEntry R η s y t = 0 := by
  have e : R.noise (y-simplexExtension s t) = 0 :=
    by_contra fun hn => hy (R.in_collar (sg_mem hs hi ht) hn)
  rw [pointEntry,e,zero_smul]

theorem shiftEntry_off {z : HSpace n}
    (hz : z ∉ Metric.closedBall (0 : HSpace n) (R.δ/2)) (t : Param j) :
    shiftEntry R η s z t = 0 := by
  have e : R.noise z = 0 := by
    by_contra h
    exact hz (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (R.noise_small h).le))
  rw [shiftEntry,e,zero_smul]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Swap Lebesgue integration against a compactly supported parameter
and integration over one registered simplex. -/
theorem swap_domain {f : HSpace n → Param j → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    {K : Set (HSpace n)} (hk : IsCompact K)
    (off : ∀ x ∉ K, ∀ t ∈ Domain j, f x t = 0) :
    Integrable (fun x => ∫ t in Domain j, f x t) ∧
    (∫ x, ∫ t in Domain j, f x t) = ∫ t in Domain j, ∫ x, f x t := by
  have out (x) (hx : x ∉ K) : (∫ t in Domain j, f x t) = 0 := by
    have e := setIntegral_congr_fun (f := f x) (g := fun _ => (0 : ℂ))
      (μ := volume) (compact_domain j).measurableSet (fun t ht => off x hx t ht)
    exact e.trans (by simp)
  have integrable : Integrable (Function.uncurry f)
      ((volume.restrict K).prod (volume.restrict (Domain j))) := by
    rw [Measure.prod_restrict]
    exact hf.continuous.continuousOn.integrableOn_compact (hk.prod (compact_domain j))
  constructor
  · have hs : Function.support (fun x => ∫ t in Domain j, f x t) ⊆ K :=
      fun x hx => by_contra fun h => hx (out x h)
    exact (integrableOn_iff_integrable_of_support_subset hs).mp integrable.integral_prod_left
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero out,
    integral_integral_swap (f := f) integrable]
  exact setIntegral_congr_fun (compact_domain j).measurableSet fun t ht =>
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => off x hx t ht)

variable (R : Tube X) (η : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))

theorem shift_and_point (hX : SmoothProj n d X) (hη : ContDiff ℝ ∞ η)
    (hs : IsSmoothSimplex s) (hi : ∀ t, s t ∈ X) :
    Integrable (shiftValue R η s) ∧ Integrable (pointValue R η s) ∧
    (∫ z, shiftValue R η s z) = ∫ y, pointValue R η s y := by
  obtain ⟨hu,eu⟩ := swap_domain (shiftEntry_diff R η s hη)
    (isCompact_closedBall (0 : HSpace n) (R.δ/2)) (fun _ hz t _ => shiftEntry_off R η s hz t)
  obtain ⟨hv,ev⟩ := swap_domain (pointEntry_diff R η s hη)
    (R.collar_compact hX) (fun _ hy _ ht => pointEntry_off R η s hs hi hy ht)
  refine ⟨hu,hv,eu.trans (Eq.trans ?_ ev.symm)⟩
  refine setIntegral_congr_fun (compact_domain j).measurableSet fun t _ => ?_
  have e := integral_add_left_eq_self (μ := volume) (fun y => pointEntry R η s y t)
    (simplexExtension s t)
  simp only [pointEntry,add_sub_cancel_left] at e
  exact e

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Tube X) (a : Chain j (HSpace n)) (η : AmbientForm (HSpace n) j)

/-- This smooth scalar density pairs a regularized chain with the value
of the test form at the retraction point. -/
def density (y : HSpace n) : ℂ :=
  ∑ s ∈ a.support, (a s : ℂ) * pointValue R η s y

theorem density_smooth (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (density R a η) :=
  ContDiff.sum fun s _ => contDiff_const.mul (pointValue_diff R η s hη)

theorem density_off (hi : ChainIn X a) (hs : IsSmoothChain a)
    {y : HSpace n} (hy : y ∉ R.collar) : density R a η y = 0 := by
  refine Finset.sum_eq_zero fun s ht => ?_
  have hn := Finsupp.mem_support_iff.mp ht
  have e : pointValue R η s y = 0 := by
    unfold pointValue
    refine Eq.trans (setIntegral_congr_fun (g := fun _ => (0 : ℂ))
      (compact_domain j).measurableSet ?_) (by simp)
    intro t hm
    exact pointEntry_off R η s (hs _ hn) (hi _ hn) hy hm
  rw [e,mul_zero]

theorem density_support (hi : ChainIn X a) (hs : IsSmoothChain a) :
    tsupport (density R a η) ⊆ R.collar :=
  closure_minimal (fun _ h => by_contra fun hy => h (density_off R a η hi hs hy))
    Metric.isClosed_cthickening

theorem density_integrable (hX : SmoothProj n d X) (hi : ChainIn X a) (hs : IsSmoothChain a)
    (hη : ContDiff ℝ ∞ η) : Integrable (density R a η) :=
  (density_smooth R a η hη).continuous.integrable_of_hasCompactSupport
    ((R.collar_compact hX).of_isClosed_subset (isClosed_tsupport _) (density_support R a η hi hs))

theorem density_identity (hX : SmoothProj n d X) (hη : Closed d X η)
    (ha : OK X a) : (∫ y, density R a η y) = period η a := by
  have h s (hs : s ∈ a.support) := shift_and_point R η s hX (contDiff_infty.mpr hη.1)
      (ha.2.1 s (Finsupp.mem_support_iff.mp hs)) (ha.1 s (Finsupp.mem_support_iff.mp hs))
  have he (z : HSpace n) : R.noise z • period (fun x => retraced R η (x+z)) a =
      ∑ s ∈ a.support, (a s : ℂ) * shiftValue R η s z := by
    unfold period Finsupp.sum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [shiftValue_eq,mul_smul_comm]
  rw [← R.average_period hX hη ha]
  simp_rw [he]
  unfold density
  rw [integral_finsetSum a.support (fun s hs => (h s hs).2.1.const_mul (a s : ℂ)),
    integral_finsetSum a.support (fun s hs => (h s hs).1.const_mul (a s : ℂ))]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_const_mul,integral_const_mul,(h s hs).2.2]

/-- An identically zero tangential restriction kills the pointwise
density. This is valid even for nonclosed forms. -/
theorem density_tangent (hX : SmoothProj n d X) (hi : ChainIn X a) (hs : IsSmoothChain a)
    (y : HSpace n)
    (h : ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U g → ∀ u ∈ U, projPt (g u) = R.r y → ∀ v : Fin j → HChartSpace d,
        η (R.r y) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0) :
    density R a η y = 0 := by
  by_cases hy : y ∈ R.collar
  · obtain ⟨U,g,hl,u,hu,e,L,l⟩ := tangent_lift hX R.smooth.contDiffAt (R.collar_near hX y hy)
    refine Finset.sum_eq_zero fun s _ => ?_
    have hv : pointValue R η s y = 0 := by
      unfold pointValue
      refine Eq.trans (setIntegral_congr_fun (g := fun _ => (0 : ℂ))
        (compact_domain j).measurableSet ?_) (by simp)
      intro t _
      have eg : retraced R η y (dg s t) = 0 := by
        rw [retraced,l]
        exact h U g hl u hu e (fun i => L (dg s t i))
      rw [pointEntry,eg,smul_zero]
    rw [hv,mul_zero]
  exact density_off R a η hi hs hy

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Tube X)

theorem retraced_continuous {η : AmbientForm (HSpace n) j} (hη : ContDiff ℝ ∞ η) :
    Continuous (retraced R η) := by
  suffices Differentiable ℝ (retraced R η) from this.continuous
  intro x
  exact ((hη.comp R.smooth).differentiable (by simp) x).continuousAlternatingMapCompContinuousLinearMap
    ((R.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)

theorem pointValue_bound (hX : SmoothProj n d X) (s : Simplex j (HSpace n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : AmbientForm (HSpace n) j) y, y ∈ R.collar →
      ‖pointValue R η s y‖ ≤ C * ‖retraced R η y‖ := by
  let w (p : HSpace n × Param j) :=
    ‖R.noise (p.1-simplexExtension s p.2)‖ * ∏ i, ‖dg s p.2 i‖
  have hw : Continuous w := by
    refine (R.noise_smooth.continuous.comp
      (continuous_fst.sub ((sg_diff s).continuous.comp continuous_snd))).norm.mul ?_
    exact continuous_finsetProd _ fun i _ => ((dg_diff s i).continuous.comp continuous_snd).norm
  obtain ⟨B,hB⟩ := ((R.collar_compact hX).prod (compact_domain j)).exists_bound_of_continuousOn
    hw.continuousOn
  refine ⟨|B| * volume.real (Domain j),by positivity,?_⟩
  intro η y hy
  refine le_trans (norm_setIntegral_le_of_norm_le_const (C := |B| * ‖retraced R η y‖)
      (compact_domain j).measure_lt_top ?_) (by exact le_of_eq (by ring))
  intro t ht
  rw [pointEntry,norm_smul]
  have he : w (y,t) ≤ |B| :=
    (le_abs_self _).trans ((hB (y,t) ⟨hy,ht⟩).trans (le_abs_self _))
  calc
    _ ≤ ‖R.noise (y-simplexExtension s t)‖ * (‖retraced R η y‖ * ∏ i, ‖dg s t i‖) :=
      mul_le_mul_of_nonneg_left ((retraced R η y).le_opNorm _) (norm_nonneg _)
    _ = w (y,t) * ‖retraced R η y‖ := by dsimp only [w]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem density_bound (hX : SmoothProj n d X) (a : Chain j (HSpace n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : AmbientForm (HSpace n) j) y, y ∈ R.collar →
      ‖density R a η y‖ ≤ C * ‖retraced R η y‖ := by
  choose B hB h using (pointValue_bound (j := j) R hX)
  refine ⟨∑ s ∈ a.support, ‖(a s : ℂ)‖ * B s, Finset.sum_nonneg
    (fun i _ => mul_nonneg (norm_nonneg _) (hB i)),?_⟩
  intro η y hy
  rw [density,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s η y hy) (norm_nonneg _)

theorem period_bound (hX : SmoothProj n d X) {a : Chain j (HSpace n)} (ha : OK X a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : AmbientForm (HSpace n) j), Closed d X η →
      ‖period η a‖ ≤ C * ∫ y in R.collar, ‖retraced R η y‖ := by
  obtain ⟨C,hC,he⟩ := density_bound R hX a
  refine ⟨C,hC,?_⟩
  intro η hη
  have hr := retraced_continuous R (contDiff_infty.mpr hη.1)
  have hint := hr.norm.continuousOn.integrableOn_compact (R.collar_compact hX) (μ := volume)
  rw [← density_identity R a η hX hη ha,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => density_off R a η ha.1 ha.2.1 hy),← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul C)
    ((ae_restrict_mem (R.collar_compact hX).measurableSet).mono fun y hy => he η y hy)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma compact_square (K : Set (HSpace n)) (hk : IsCompact K) (f : HSpace n → ℝ)
    (hf : Continuous f) :
    (∫ y in K, f y)^2 ≤ (volume.real K + 1) * ∫ y in K, f y ^ 2 := by
  let s := ∫ y in K, f y
  let t := volume.real K + 1
  have ht : 0 < t := by unfold t; positivity
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have h1 := hf.continuousOn.integrableOn_compact hk (μ := volume)
  have h2 : Integrable (fun y => f y ^ 2) (volume.restrict K) :=
    (hf.pow 2).continuousOn.integrableOn_compact hk (μ := volume)
  have h3 : Integrable (fun y => t^2 * f y ^ 2 - 2*t*s * f y) (volume.restrict K) :=
    (h2.const_mul (t^2)).sub (h1.const_mul (2*t*s))
  have h : 0 ≤ ∫ y in K, (t^2 * f y ^ 2 - 2*t*s * f y + s^2) := by
    refine integral_nonneg_of_ae (Eventually.of_forall fun y => ?_)
    change 0 ≤ t^2 * f y ^ 2 - 2*t*s * f y + s^2
    rw [show t ^ 2 * f y ^ 2 - 2*t*s*f y + s ^ 2 = (t*f y-s)^2 by ring]
    exact sq_nonneg _
  rw [integral_add h3 (integrable_const (s^2)),integral_sub (h2.const_mul (t^2)) (h1.const_mul (2*t*s)),
      integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at h
  have he : volume.real K = t - 1 := by dsimp only [t]; ring
  change 0 ≤ t^2 * (∫ y in K, f y ^ 2) - 2*t*s*s + volume.real K * s^2 at h
  rw [he] at h
  change s^2 ≤ t * (∫ y in K, f y ^ 2)
  apply le_of_mul_le_mul_left _ ht
  nlinarith [sq_nonneg s]

theorem period_square (R : Tube X) (hX : SmoothProj n d X)
    {a : Chain j (HSpace n)} (ha : OK X a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : AmbientForm (HSpace n) j), Closed d X η →
      ‖period η a‖^2 ≤ C * ∫ y in R.collar, ‖retraced R η y‖^2 := by
  obtain ⟨C,hC,h⟩ := period_bound R hX ha
  refine ⟨C^2 * (volume.real R.collar + 1), by positivity, ?_⟩
  intro η hη
  have b := pow_le_pow_left₀ (norm_nonneg _) (h η hη) 2
  rw [mul_pow] at b
  rw [mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left
    (compact_square R.collar (R.collar_compact hX) _
      (retraced_continuous R (contDiff_infty.mpr hη.1)).norm) (sq_nonneg _))

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem d_closed {ξ : AmbientForm (HSpace n) j} (hξ : ContDiff ℝ ∞ ξ) :
    Closed d X (extDeriv ξ) := by
  have h : ContDiff ℝ ∞ (extDeriv ξ) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := j) ℝ (HSpace n) ℂ).contDiff.comp
      (hξ.fderiv_right (by simp))
  refine ⟨contDiff_infty.mp h, ?_⟩
  intro U g hl u hu v
  rw [extDeriv_extDeriv hξ (by simp; decide)]
  rfl

theorem density_exact (R : Tube X) (hX : SmoothProj n d X)
    {a : Chain (j+1) (HSpace n)} (ha : OK X a)
    {ξ : AmbientForm (HSpace n) j} (hξ : ContDiff ℝ ∞ ξ) :
    (∫ y, density R a (extDeriv ξ) y) = 0 := by
  rw [density_identity R a _ hX (d_closed hξ) ha,← periods_eq,
    ← stokes_chain (contDiff_infty.mp hξ 1) ha.2.1,
    show boundary j a = 0 from ha.2.2,map_zero]

abbrev Fibre (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :=
  E [⋀^Fin j]→L[ℝ] ℂ

variable (R : Tube X) (a : Chain j (HSpace n)) (y : HSpace n)

lemma point_const_add (s : Simplex j (HSpace n)) (u v : Fibre (HSpace n) j) :
    pointValue R (fun _ => u+v) s y =
      pointValue R (fun _ => u) s y + pointValue R (fun _ => v) s y := by
  have h (w : Fibre (HSpace n) j) :
      Integrable (pointEntry R (fun _ => w) s y) (volume.restrict (Domain j)) :=
    (((pointEntry_diff R (fun _ => w) s contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact (compact_domain j)
  unfold pointValue
  rw [← integral_add (h u) (h v)]
  refine setIntegral_congr_fun (compact_domain j).measurableSet fun t _ => ?_
  simp [pointEntry,retraced,smul_add]

lemma point_const_smul (s : Simplex j (HSpace n)) (u : Fibre (HSpace n) j) (t : ℂ) :
    pointValue R (fun _ => t • u) s y = t * pointValue R (fun _ => u) s y := by
  unfold pointValue
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (compact_domain j).measurableSet fun p _ => ?_
  simp [pointEntry,retraced,Complex.real_smul]
  ring

def coefficient : Fibre (HSpace n) j →ₗ[ℂ] ℂ where
  toFun u := density R a (fun _ => u) y
  map_add' := by
    intro u v
    simp only [density,point_const_add,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro t u
    simp only [density,point_const_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem coefficient_apply (η : AmbientForm (HSpace n) j) :
    coefficient R a y (η (R.r y)) = density R a η y := rfl

theorem coefficient_diff (u : Fibre (HSpace n) j) :
    ContDiff ℝ ∞ (fun y => coefficient R a y u) :=
  density_smooth R a (fun _ => u) contDiff_const

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas
namespace Tube
variable (R : Tube X) (c : Data d X)

def coord := c.coord ∘ R.r

def patch := interior (R.r ⁻¹' (X ∩ c.V))

lemma patch_open : IsOpen (R.patch c) := isOpen_interior

lemma patch_mem {x : HSpace n} (hx : x ∈ X ∩ c.V) : x ∈ R.patch c := by
  apply mem_interior_iff_mem_nhds.mpr
  have hh : R.r x ∈ c.V := by rw [R.fixed _ hx.1]; exact hx.2
  filter_upwards [Metric.ball_mem_nhds x R.pos,R.r.continuous.continuousAt
      (c.openV.mem_nhds hh)] with y hy hv
  refine ⟨?_,hv⟩
  simpa only [blend_one] using R.near _ hx.1 _ (Metric.mem_ball.mp hy) 1 ⟨zero_le_one,le_rfl⟩

lemma coord_mem {y : HSpace n} (hy : y ∈ R.patch c) :
    R.coord c y ∈ c.U ∧ c.geom (R.coord c y) = R.r y :=
  c.section_on (show y ∈ R.r ⁻¹' (X ∩ c.V) from interior_subset hy)

lemma coord_diff {y : HSpace n} (hy : y ∈ R.patch c) :
    ContDiffAt ℝ ∞ (R.coord c) y := by
  have hn : ∀ᶠ z in 𝓝 y, R.r z ∈ X ∩ c.V := mem_interior_iff_mem_nhds.mp hy
  have h1 : ContinuousAt (R.coord c) y :=
    (c.continuousCoord (R.r y) hn.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨R.r.continuous.continuousAt,hn⟩)
  have h2 : c.geom ∘ R.coord c =ᶠ[𝓝 y] R.r := hn.mono fun _ hz => (c.section_on hz).2
  have hu := (R.coord_mem c hy).1
  exact W863HolomorphicCharts.lifted c.lift hu R.smooth.contDiffAt h1 h2 (c.injective _ hu)

lemma coord_geom {u : HChartSpace d} (hu : u ∈ c.U) : R.coord c (c.geom u) = u := by
  rw [coord,Function.comp_apply,R.fixed _ (c.geom_mem hu).1]
  exact c.left _ hu

lemma coord_split {p : HSpace n} (hp : p ∈ X ∩ c.V) :
    Function.RightInverse (fderiv ℝ c.geom (c.coord p)) (fderiv ℝ (R.coord c) p) := by
  obtain ⟨hu,hp'⟩ := c.section_on hp
  have he : (R.coord c) ∘ c.geom =ᶠ[𝓝 (c.coord p)] id :=
    (c.lift.1.eventually_mem hu).mono fun z hz => R.coord_geom c hz
  have hc := (R.coord_diff c (R.patch_mem c hp)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ c.geom (c.coord p) :=
    (((W863HolomorphicCharts.projected c.lift) _ hu).contDiffAt
      (c.lift.1.mem_nhds hu)).differentiableAt (by simp)
  have eq := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [hp']; exact hc) hf,hp',fderiv_id] at eq
  exact fun v => DFunLike.congr_fun eq v

end Tube

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas
namespace Tube
variable (R : Tube X) (c : Data d X) (A : HChartSpace d →L[ℝ] HSpace n)

/-- Add an auxiliary chart parameter. This makes it possible to work
with the same Euclidean product on both sides of the local change
of variables, without choosing measures on varying normal fibres. -/
def augmented (p : HSpace n × HChartSpace d) : HSpace n × HChartSpace d :=
  (p.1 + A p.2, R.coord c p.1)

lemma augmented_diff {p : HSpace n × HChartSpace d} (hp : p.1 ∈ R.patch c) :
    ContDiffAt ℝ ∞ (R.augmented c A) p :=
  (contDiffAt_fst.add (A.contDiff.contDiffAt.comp _ contDiffAt_snd)).prodMk
    ((R.coord_diff c hp).comp _ contDiffAt_fst)

lemma augmented_det {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    (fderiv ℝ (R.augmented c (fderiv ℝ c.geom (c.coord x))) (x,0)).det ≠ 0 := by
  let B := fderiv ℝ c.geom (c.coord x)
  let D := fderiv ℝ (R.coord c) x
  let p : HSpace n × HChartSpace d := (x,0)
  have inv : Function.RightInverse B D := R.coord_split c hx
  have hg : HasFDerivAt (R.coord c) D p.1 :=
    ((R.coord_diff c (R.patch_mem c hx)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ _ _) p := hasFDerivAt_fst
  have h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ _ _) p := hasFDerivAt_snd
  have he := ((h1.add (B.hasFDerivAt.comp p h2)).prodMk (hg.comp p h1)).fderiv
  let L := fderiv ℝ (R.augmented c B) p
  have formula (v : HSpace n × HChartSpace d) : L v = (v.1+B v.2,D v.1) :=
    DFunLike.congr_fun he v
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ h
    change L (u,v) = 0 at h
    rw [formula] at h
    have h1 : u+B v = 0 := congrArg Prod.fst h
    have h2 : D u = 0 := congrArg Prod.snd h
    have h3 := congrArg D h1
    rw [map_add,h2,inv v,map_zero,zero_add] at h3
    rw [h3,map_zero,add_zero] at h1
    rw [h1,h3]
    rfl
  exact fun h => ((LinearMap.det_eq_zero_iff_ker_ne_bot (f := L.toLinearMap)).mp h) hk

def Regular (d : ℕ) (y : HSpace n) : Prop :=
  ∃ (c : Data d X) (A : HChartSpace d →L[ℝ] HSpace n), y ∈ R.patch c ∧
    (fderiv ℝ (R.augmented c A) (y,0)).det ≠ 0

theorem regular_near (hX : SmoothProj n d X) {x : HSpace n} (hx : x ∈ X) :
    ∀ᶠ y in 𝓝 x, R.Regular d y := by
  obtain ⟨b,hb⟩ := W863ProjectiveAtlas.exists_center hX ⟨x,hx⟩
  have hv : x ∈ b.V := by
    have h := b.base_mem
    rw [hb] at h
    exact h
  let B := fderiv ℝ b.geom (b.coord x)
  let q : HSpace n → HSpace n × HChartSpace d := fun y => (y,0)
  have hq : Continuous q := continuous_id.prodMk continuous_const
  have hm := R.patch_mem b (show x ∈ X ∩ b.V from ⟨hx,hv⟩)
  have hd := R.augmented_diff b B (p := q x) hm
  have hc : ContinuousAt (fun y => (fderiv ℝ (R.augmented b B) (q y)).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hd.fderiv_right (m := ∞) (by simp)).continuousAt.comp hq.continuousAt)
  have hn : (fderiv ℝ (R.augmented b B) (q x)).det ≠ 0 := R.augmented_det b ⟨hx,hv⟩
  filter_upwards [hc.eventually_ne hn,(R.patch_open b).mem_nhds hm] with y hy he
  exact ⟨b,B,he,hy⟩
end Tube

theorem regular_tube (hX : SmoothProj n d X) :
    ∃ R : Tube X, ∀ y ∈ R.collar, R.Regular d y := by
  obtain ⟨R⟩ := has_tube hX
  let U := {y | R.Regular d y}
  have sub : X ⊆ interior U := fun x hx => mem_interior_iff_mem_nhds.mpr (R.regular_near hX hx)
  obtain ⟨δ,hδ,hK⟩ := (W863ProjectiveCompact.smoothProj_compact hX).exists_cthickening_subset_open
    isOpen_interior sub
  let R' : Tube X := { R with
    δ := min R.δ δ
    pos := lt_min R.pos hδ
    near := fun p hp y hy => R.near p hp y (hy.trans_le (min_le_left _ _)) }
  refine ⟨R',?_⟩
  intro y hy
  have e : R'.δ / 2 ≤ δ := (half_lt_self R'.pos).le.trans (min_le_right _ _)
  have hu := hK (Metric.cthickening_mono e X hy)
  exact (show y ∈ U from interior_subset hu)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Pairing (n j : ℕ) :=
  AmbientForm (HSpace n) 2 →ₗ[ℂ] AmbientForm (HSpace n) j →ₗ[ℂ] ℂ

abbrev Field (n j : ℕ) :=
  HSpace n → Fibre (HSpace n) j →ₗ[ℂ] ℂ

def TangentZero (d : ℕ) (X : Set (HSpace n)) (x : HSpace n) (α : Fibre (HSpace n) j) : Prop :=
  ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U g → ∀ u ∈ U, projPt (g u) = x → ∀ v : Fin j → HChartSpace d,
      α (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0

/-- Ordinary smooth densities on the ambient space which read only the
tangential part of the input at the image under a submersion. -/
structure Admissible (d : ℕ) (R : Tube X) (D : Field n j) : Prop where
  smooth : ∀ v, ContDiff ℝ ∞ (fun y => D y v)
  zero : ∀ y ∉ R.collar, ∀ v, D y v = 0
  tangent : ∀ y v, TangentZero d X (R.r y) v → D y v = 0

theorem coefficient_admissible (R : Tube X) (hX : SmoothProj n d X)
    (a : Chain j (HSpace n)) (ha : OK X a) :
    Admissible d R (coefficient R a) := by
  refine ⟨coefficient_diff R a,?_,?_⟩
  · exact fun _ hy v => density_off R a (fun _ => v) ha.1 ha.2.1 hy
  exact fun y v hv => density_tangent R a (fun _ => v) hX ha.1 ha.2.1 y hv

def WedgeZero (d : ℕ) (X : Set (HSpace n))
    (β : AmbientForm (HSpace n) 2) (Ω : AmbientForm (HSpace n) j) : Prop :=
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := (fderiv ℝ f u).toLinearMap
          let A := (β (f u)).toAlternatingMap.compLinearMap D
          let B := (Ω (f u)).toAlternatingMap.compLinearMap D
          ∀ v : (Fin 2 ⊕ Fin j) → HChartSpace d,
            LinearMap.mul' ℝ ℂ (A.domCoprod B v) = 0

/-- The local integration statements discharged below.
There are no periods, chains or Hodge types in these conditions. -/
structure LocalIntegration (d : ℕ) (X : Set (HSpace n)) (L : Pairing n (j+1)) : Prop where
  push : ∀ (R : Tube X), (∀ y ∈ R.collar, R.Regular d y) →
    ∀ D : Field n (j+1), Admissible d R D →
    ∃ β, ContDiff ℝ ∞ β ∧ ∀ Ω, ContDiff ℝ ∞ Ω →
      L β Ω = ∫ y, D y (Ω (R.r y))
  weak : ∀ β, ContDiff ℝ ∞ β →
    (∀ ξ : AmbientForm (HSpace n) j, ContDiff ℝ ∞ ξ → L β (extDeriv ξ) = 0) →
    Closed d X β
  stokes : ∀ β Ω, Closed d X β → Closed d X Ω → ExactTwo d X β → L β Ω = 0
  pointwise : ∀ β Ω, ContDiff ℝ ∞ β → ContDiff ℝ ∞ Ω → WedgeZero d X β Ω → L β Ω = 0

def ChartsOnly : Prop :=
  ∀ (n d j : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 2 < d → 2+(j+1) = 2*d →
    ∃ L : Pairing n (j+1), LocalIntegration d X L

theorem LocalIntegration.realize {L : Pairing n (j+1)} (hl : LocalIntegration d X L)
    (hX : SmoothProj n d X) {a : Chain (j+1) (HSpace n)} (ha : OK X a) :
    ∃ β, Closed d X β ∧ ∀ Ω, Closed d X Ω → period Ω a = L β Ω := by
  obtain ⟨R,hr⟩ := regular_tube hX
  obtain ⟨β,hβ,eq⟩ := hl.push R hr _ (coefficient_admissible R hX a ha)
  refine ⟨β,hl.weak β hβ ?_,?_⟩
  · intro ξ hξ
    rw [eq _ (contDiff_infty.mpr (d_closed (X := X) (d := d) hξ).1)]
    simp_rw [coefficient_apply R a _ (extDeriv ξ)]
    exact density_exact R hX ha hξ
  intro Ω hΩ
  rw [eq _ (contDiff_infty.mpr hΩ.1)]
  simp_rw [coefficient_apply R a _ Ω]
  exact (density_identity R a Ω hX hΩ ha).symm

end OMA.SmoothAS
end

/-!
# Projector formulas for the Fubini–Study metric and form

The real metric is half the real trace on Hermitian matrices. A tangent
matrix U to P satisfies UP + PU = U. The simultaneous complex structure
on an individual tangent is J(U) = i (UP - PU).
-/
noncomputable section
open Matrix
namespace OMA.OfAnalytic
variable {ι : Type} [Fintype ι]
  {P U V W : Matrix ι ι ℂ}

theorem tangent_sandwich (hP : P * P = P) (hU : U * P + P * U = U) :
    P * U * P = 0 := by
  have h := congrArg (fun X => P * X) hU
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hP] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem tangent_trace (hP : P * P = P) (hU : U * P + P * U = U) :
    U.trace = 0 := by
  have hz : (P*U).trace = 0 := by
    have h := congrArg Matrix.trace (tangent_sandwich hP hU)
    rwa [Matrix.trace_mul_cycle,hP,Matrix.trace_zero] at h
  have h := congrArg Matrix.trace hU
  rwa [Matrix.trace_add,Matrix.trace_mul_comm U P,hz,add_zero,eq_comm] at h

theorem tangent_pair (hU : U * P + P * U = U) (hV : V * P + P * V = V) :
    U * V * P = P * (U * V) := by
  rw [Matrix.mul_assoc,eq_sub_iff_add_eq.mpr hV,Matrix.mul_sub,← Matrix.mul_assoc U P,
    eq_sub_iff_add_eq.mpr hU,Matrix.sub_mul,sub_sub_cancel,Matrix.mul_assoc]

theorem tangent_triple (hP : P * P = P) (hU : U * P + P * U = U)
    (hV : V * P + P * V = V) (hW : W * P + P * W = W) :
    (U * V * W).trace = 0 := by
  apply tangent_trace hP
  rw [Matrix.mul_assoc (U*V) W, ← Matrix.mul_assoc P, ← tangent_pair hU hV,
    Matrix.mul_assoc (U*V) P,← Matrix.mul_add,hW]

theorem projector_complex (hP : P * P = P) (hU : U * P + P * U = U) :
    let J := fun X : Matrix ι ι ℂ => Complex.I • (X * P - P * X)
    J U * P + P * J U = J U ∧ J (J U) = -U := by
  have ha : (U*P-P*U)*P = U*P := by
    rw [Matrix.sub_mul,tangent_sandwich hP hU,sub_zero,Matrix.mul_assoc,hP]
  have hb : P*(U*P-P*U) = -(P*U) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc, tangent_sandwich hP hU,
      ← Matrix.mul_assoc P P,hP,zero_sub]
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_smul,ha,hb, ← smul_add, ← smul_sub,sub_neg_eq_add,
    hU,smul_smul,Complex.I_mul_I,neg_one_smul]
  exact ⟨rfl,rfl⟩

theorem projector_conj (hp : Pᴴ = P) (hu : Uᴴ = U) :
    (Complex.I • (U * P - P * U))ᴴ = Complex.I • (U * P - P * U) := by
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hp,hu,Complex.star_def,Complex.conj_I,neg_smul,
    ← smul_neg,neg_sub]

theorem projector_form (P U V : Matrix ι ι ℂ) :
    ((Complex.I • (U * P - P * U)) * V).trace.re =
    (P * (U * V - V * U)).trace.im := by
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.I_mul_re,
    Matrix.sub_mul,Matrix.trace_sub,Complex.sub_im,neg_sub,
    Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc P V,Matrix.trace_sub,Complex.sub_im,
    Matrix.trace_mul_cycle P V U]

theorem projector_isometry (hP : P * P = P) (hV : V * P + P * V = V)
    (U : Matrix ι ι ℂ) :
    let J := fun X : Matrix ι ι ℂ => Complex.I • (X * P - P * X)
    (J U * J V).trace.re = (U * V).trace.re := by
  let J := fun X : Matrix ι ι ℂ => Complex.I • (X * P - P * X)
  have h : (J U * J V).trace.re = -(J (J V) * U).trace.re := by
    rw [show (J U * J V).trace.re = _ from projector_form P U (J V),
      show (J (J V) * U).trace.re = _ from projector_form P (J V) U,
      ← neg_sub (J V * U),Matrix.mul_neg,Matrix.trace_neg,Complex.neg_im]
  rw [show J (J V) = -V from (projector_complex hP hV).2,Matrix.neg_mul,
    Matrix.trace_neg,Complex.neg_re,neg_neg,Matrix.trace_mul_comm V U] at h
  exact h

theorem projector_closed_term (hP : P * P = P) (hU : U * P + P * U = U)
    (hV : V * P + P * V = V) (hW : W * P + P * W = W) :
    (U * (V * W - W * V)).trace = 0 := by
  rw [Matrix.mul_sub,Matrix.trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
    tangent_triple hP hU hV hW,tangent_triple hP hU hW hV,sub_zero]

theorem projector_parallel_term (hP : P * P = P) (hU : U * P + P * U = U)
    (hV : V * P + P * V = V) (hW : W * P + P * W = W) :
    ((Complex.I • (V * U - U * V)) * W).trace = 0 := by
  rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.sub_mul,Matrix.trace_sub,
    tangent_triple hP hV hU hW,tangent_triple hP hU hV hW,sub_zero,smul_zero]

theorem hermitian_trace_norm (hu : Uᴴ = U) :
    (U * U).trace.re = ∑ i, ∑ j, Complex.normSq (U j i) := by
  rw [show U * U = Uᴴ * U from by rw [hu]]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    ← Complex.ofReal_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem hermitian_trace_pos (hu : Uᴴ = U) (hne : U ≠ 0) : 0 < (U * U).trace.re := by
  rw [hermitian_trace_norm hu]
  obtain ⟨i,j,hij⟩ : ∃ i j, U j i ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext fun j i => h i j)
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hij⟩⟩

end OMA.OfAnalytic
end

/-!
# Tangent geometry of the registered homogeneous-coordinate projector

The projector formulas and smoothness proof are adapted from the rotation proof of
@William7743 in PR 396676. The
holomorphic tangent identity follows by differentiating P(t) B(t)=B(t)
for a holomorphic matrix B with B(u)=P(u). No differentiation of
complex conjugation in complex coordinates is needed.
-/
noncomputable section
open Set Filter Matrix OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff Matrix.Norms.Operator
namespace OMA.OfAnalytic.FS
variable {n d : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ

def mat (A : HSpace n) : Mat n := Matrix.of fun i j => A (i,j)

private def den (w : Fin (n+1) → ℂ) : ℂ := star w ⬝ᵥ w

private theorem den_eq (w : Fin (n+1) → ℂ) : den w = ∑ i, w i * star (w i) := by
  simp only [den, dotProduct, Pi.star_apply, mul_comm]

private theorem den_norm (w : Fin (n+1) → ℂ) :
    den w = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
  rw [den_eq]
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [Complex.star_def, Complex.mul_conj])

-- The nonvanishing argument follows @William7743, PairCompact.normSum_ne_zero'
-- https://github.com/lefttosolve2/open-math-agents/blob/ba95e30d5bf092fcb3b6fdc7500e4c3d26a17222/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
private theorem den_ne {w : Fin (n+1) → ℂ} (hw : w ≠ 0) : den w ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  rw [den_norm, Ne, Complex.ofReal_eq_zero]
  exact hp.ne'

private theorem proj_matrix (w : Fin (n+1) → ℂ) :
    mat (projPt w) = (den w)⁻¹ • vecMulVec w (star w) := by
  ext i j
  change w i * star (w j) / (∑ k, w k * star (w k)) = (den w)⁻¹ * (w i * star (w j))
  rw [den_eq, div_eq_mul_inv, mul_comm]

theorem proj_selfadjoint (w : Fin (n+1) → ℂ) :
    (mat (projPt w))ᴴ = mat (projPt w) := by
  rw [proj_matrix, conjTranspose_smul, conjTranspose_vecMulVec, star_star, den_norm]
  simp

private theorem proj_mulVec (w v : Fin (n+1) → ℂ) :
    mat (projPt w) *ᵥ v = ((den w)⁻¹ * (star w ⬝ᵥ v)) • w := by
  rw [proj_matrix, smul_mulVec, vecMulVec_mulVec]
  funext i
  change (den w)⁻¹ * (w i * (star w ⬝ᵥ v)) = (den w)⁻¹ * (star w ⬝ᵥ v) * w i
  ring

private theorem proj_fix {w : Fin (n+1) → ℂ} (hw : w ≠ 0) :
    mat (projPt w) *ᵥ w = w := by
  rw [proj_mulVec, show star w ⬝ᵥ w = den w from rfl, inv_mul_cancel₀ (den_ne hw), one_smul]

theorem proj_idem {w : Fin (n+1) → ℂ} (hw : w ≠ 0) :
    mat (projPt w) * mat (projPt w) = mat (projPt w) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, proj_mulVec w (Pi.single i 1), mulVec_smul, proj_fix hw]

private theorem proj_diff {w : Fin (n+1) → ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℝ (projPt (n:=n)) w := by
  suffices h : ContDiffAt ℝ 1 (projPt (n:=n)) w from h.differentiableAt one_ne_zero
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ =>
    a ij.1 * star (a ij.2) / (∑ i, a i * star (a i))) w
  have coord (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ => a i) w := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ => star (a i)) w :=
    Complex.conjCLE.contDiff.contDiffAt.comp w (coord i)
  have d : ContDiffAt ℝ 1 (fun a : Fin (n+1) → ℂ => ∑ i, a i * star (a i)) w :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  have h := den_ne hw
  rw [den_eq] at h
  simpa only [div_eq_mul_inv] using ((coord ij.1).mul (conj ij.2)).mul (d.fun_inv h)

/-- For a holomorphic lift, the real tangent is Hermitian and off-diagonal
relative to P. Multiplication by i on the lift is the indicated commutator. -/
theorem chart_derivative {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Fin (n+1) → ℂ} (hg : HolLiftInto X U g)
    {u : HChartSpace d} (hu : u ∈ U) :
    let P := mat (projPt (g u))
    let D := fun v => mat (fderiv ℝ (fun t => projPt (g t)) u v)
    ∀ v, (D v)ᴴ = D v ∧ D v * P + P * D v = D v ∧
      D (Complex.I • v) = Complex.I • (D v * P - P * D v) := by
  let L : HSpace n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap {
    toFun := mat
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let A : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap {
    toFun := fun X => Xᴴ
    map_add' := fun _ _ => Matrix.conjTranspose_add _ _
    map_smul' := fun c X => by simp }
  let f := fun t => projPt (g t)
  let F := fun t => mat (f t)
  let P := F u
  let D := L.comp (fderiv ℝ f u)
  have hw := (hg.2.2 u hu).1
  have dg := ((hg.2.1 u hu).differentiableAt (hg.1.mem_nhds hu)).hasFDerivAt
  have df : DifferentiableAt ℝ f u :=
    (proj_diff hw).comp u (dg.restrictScalars ℝ).differentiableAt
  have hD : HasFDerivAt F D u := L.hasFDerivAt.comp u df.hasFDerivAt
  have ha (v : HChartSpace d) : (D v)ᴴ = D v := by
    have h := A.hasFDerivAt.comp u hD
    have h' : HasFDerivAt F (A.comp D) u :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun t => (proj_selfadjoint (g t)).symm)
    exact DFunLike.congr_fun (h'.unique hD) v
  have hd (v : HChartSpace d) : D v * P + P * D v = D v := by
    have h := hD.mul' hD
    have he : F =ᶠ[𝓝 u] F * F := by
      filter_upwards [hg.1.mem_nhds hu] with t ht
      exact (proj_idem (hg.2.2 t ht).1).symm
    rw [add_comm (D v * P)]
    exact DFunLike.congr_fun ((h.congr_of_eventuallyEq he).unique hD) v
  let R : (Fin (n+1) → ℂ) →L[ℂ] Mat n := LinearMap.toContinuousLinearMap {
    toFun := fun w => (den (g u))⁻¹ • vecMulVec w (star (g u))
    map_add' := fun x y => by rw [Matrix.add_vecMulVec,smul_add]
    map_smul' := fun c x => by rw [Matrix.smul_vecMulVec,smul_comm]; rfl }
  let B := R ∘ g
  let B' := R.comp (fderiv ℂ g u)
  have hB : HasFDerivAt B (B'.restrictScalars ℝ) u :=
    (R.hasFDerivAt.comp u dg).restrictScalars ℝ
  have hb : B u = P := (proj_matrix (g u)).symm
  have he : B =ᶠ[𝓝 u] F * B := by
    filter_upwards [hg.1.mem_nhds hu] with t ht
    change (den (g u))⁻¹ • vecMulVec (g t) (star (g u)) =
      mat (projPt (g t)) * ((den (g u))⁻¹ • vecMulVec (g t) (star (g u)))
    rw [Matrix.mul_smul,Matrix.mul_vecMulVec,proj_fix (hg.2.2 t ht).1]
  have hr (v : HChartSpace d) : D v * P = B' v - P * B' v := by
    have hv := DFunLike.congr_fun (((hD.mul' hB).congr_of_eventuallyEq he).unique hB) v
    change P * B' v + D v * B u = B' v at hv
    rw [hb] at hv
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hv)
  dsimp only
  intro v
  refine ⟨ha v,hd v,?_⟩
  have h1 : D (Complex.I • v) * P = Complex.I • (D v * P) := by
    rw [hr,hr,map_smul,Matrix.mul_smul,smul_sub]
  have h2 : P * D (Complex.I • v) = -Complex.I • (P * D v) := by
    have h := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      ha,ha,Complex.star_def,Complex.conj_I,show Pᴴ = P from proj_selfadjoint (g u)] at h
    exact h
  change D (Complex.I • v) = Complex.I • (D v * P - P * D v)
  rw [← hd (Complex.I • v),h1,h2,smul_sub,neg_smul,sub_eq_add_neg]

end OMA.OfAnalytic.FS
end

/-!
# Integration by parts with one compactly supported smooth factor

The other factor is only required to be smooth at each point of the
topological support. The proof supplies the three integrability hypotheses
in Mathlib's integral_bilinear_fderiv_right_eq_neg_left_of_integrable.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

variable {F G W : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_pair {f : E → F} {g : E → G} (B : F →L[ℝ] G →L[ℝ] W)
    (hf : Continuous f) (hs : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) :
    Integrable (fun x => B (f x) (g x)) μ := by
  have h : Continuous (fun x => B (f x) (g x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · exact (B.continuous.comp hf).continuousAt.clm_apply (hg x hx)
    · apply (continuousAt_const (y := (0:W))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      change f z = 0 at hz
      simp [hz]
  apply h.integrable_of_hasCompactSupport
  apply hs.mono
  intro x hx
  exact fun he => (Function.mem_support.mp hx) (by simp [show f x = 0 from he])

theorem ibp_bilinear {f : E → F} {g : E → G} (B : F →L[ℝ] G →L[ℝ] W) (v : E)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ g x) :
    (∫ x, B (fderiv ℝ f x v) (g x) ∂μ) = - ∫ x, B (f x) (fderiv ℝ g x v) ∂μ := by
  have h1 : Integrable (fun x => B (fderiv ℝ f x v) (g x)) μ :=
    integrable_pair B ((hf.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
      continuous_const) (hs.fderiv_apply ℝ v) (fun x hx =>
        (hg x (tsupport_fderiv_apply_subset ℝ v hx)).continuousAt)
  have h2 : Integrable (fun x => B (f x) (fderiv ℝ g x v)) μ :=
    integrable_pair B hf.continuous hs (fun x hx =>
      ((hg x hx).fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const)
  have h3 : Integrable (fun x => B (f x) (g x)) μ :=
    integrable_pair B hf.continuous hs (fun x hx => (hg x hx).continuousAt)
  rw [integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B) h1 h2 h3
    (fun x _ => hf.differentiable (by simp) x) (fun x hx =>
      (hg x hx).differentiableAt (by simp)),neg_neg]

theorem ibp {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f g : E → 𝕜}
    (v : E) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ g x) :
    (∫ x, fderiv ℝ f x v * g x ∂μ) = - ∫ x, f x * fderiv ℝ g x v ∂μ :=
  ibp_bilinear (ContinuousLinearMap.mul ℝ 𝕜) v hf hs hg

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]
theorem det_smooth : ContDiff ℝ ∞ (fun B : E →L[ℝ] E => B.det) := by
  classical
  let b := Module.finBasis ℝ E
  change ContDiff ℝ ∞ (fun B : E →L[ℝ] E => LinearMap.det (B : E →ₗ[ℝ] E))
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  simp_rw [LinearMap.toMatrix_apply]
  let q := (b.coord (σ i)).toContinuousLinearMap
  exact q.contDiff.comp (contDiff_id.clm_apply (contDiff_const (c := b i)))

structure Change (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : OpenPartialHomeomorph E E
  smooth : ∀ x ∈ e.source, ContDiffAt ℝ ∞ e x
  det : ∀ x ∈ e.source, (fderiv ℝ e x).det ≠ 0

lemma derivative_equiv {f : E → E} {x : E} (h : ContDiffAt ℝ ∞ f x)
    (hd : (fderiv ℝ f x).det ≠ 0) :
    HasFDerivAt f ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hd : E →L[ℝ] E) x := by
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact (h.differentiableAt (by simp)).hasFDerivAt

theorem local_change {f : E → E} {x : E} {U : Set E} (hu : IsOpen U) (hx : x ∈ U)
    (h : ∀ y ∈ U, ContDiffAt ℝ ∞ f y) (hd : (fderiv ℝ f x).det ≠ 0) :
    ∃ a : Change E, x ∈ a.e.source ∧ a.e.source ⊆ U ∧ (a.e : E → E) = f := by
  let h₀ := h x hx
  have hv := derivative_equiv h₀ hd
  let b := h₀.toOpenPartialHomeomorph f hv (by simp)
  have hb : x ∈ b.source := h₀.mem_toOpenPartialHomeomorph_source hv (by simp)
  have hc : ContinuousAt (fun y => (fderiv ℝ f y).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (h₀.fderiv_right (m := ∞) (by simp)).continuousAt
  obtain ⟨V,hV,ho,hxV⟩ := mem_nhds_iff.mp (hc.eventually_ne hd)
  let a := b.restrOpen (U ∩ V) (hu.inter ho)
  have h1 : ∀ y ∈ a.source, ContDiffAt ℝ ∞ a y := fun y hy => h y hy.2.1
  have h2 : ∀ y ∈ a.source, (fderiv ℝ a y).det ≠ 0 := fun _ hy => hV hy.2.2
  exact ⟨⟨a,h1,h2⟩,⟨hb,hx,hxV⟩,fun _ hy => hy.2.1,rfl⟩

namespace Change
variable (a : Change E)

lemma smooth_inv {y : E} (hy : y ∈ a.e.target) : ContDiffAt ℝ ∞ a.e.symm y := by
  have h := a.smooth _ (a.e.map_target hy)
  exact a.e.contDiffAt_symm hy (derivative_equiv h (a.det _ (a.e.map_target hy))) h

def weight (x : E) : ℝ := |(fderiv ℝ a.e x).det|

omit [FiniteDimensional ℝ E] in
lemma weight_ne {x : E} (hx : x ∈ a.e.source) : a.weight x ≠ 0 :=
  abs_ne_zero.mpr (a.det x hx)

lemma weight_smooth {x : E} (hx : x ∈ a.e.source) : ContDiffAt ℝ ∞ a.weight x := by
  have hd := (a.smooth x hx).fderiv_right (m := ∞) (by simp)
  exact (det_smooth.contDiffAt.comp x hd).abs (a.det x hx)

end Change

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Test (K : Set E) (g : E → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  off : ∀ x ∉ K, g x = 0

theorem Test.of_local {K : Set E} {g : E → ℂ} (hk : IsClosed K)
    (on : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (off : ∀ x ∉ K, g x = 0) : Test K g := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,off⟩
  intro x
  by_cases h : x ∈ K
  · exact on x h
  have e : g =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    filter_upwards [hk.isOpen_compl.mem_nhds h] with y hy
    exact off y hy
  exact contDiffAt_const.congr_of_eventuallyEq e

theorem Test.mul_on {K : Set E} {g : E → ℂ} (h : Test K g) (hk : IsClosed K)
    {t : E → ℂ} (ht : ∀ x ∈ K, ContDiffAt ℝ ∞ t x) :
    Test K (fun x => g x * t x) :=
  .of_local hk (fun x hx => h.smooth.contDiffAt.mul (ht x hx)) (fun x hx => by rw [h.off x hx,zero_mul])

theorem Test.integrable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {K : Set E} (hk : IsCompact K) {g : E → ℂ} (h : Test K g) :
    Integrable g μ := by
  have hs : Function.support g ⊆ K := fun x hx => by_contra fun he => hx (h.off x he)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (h.smooth.continuous.continuousOn.integrableOn_compact hk)

namespace Change
variable (a : Change E)

def send (g : E → ℂ) : E → ℂ :=
  a.e.target.indicator fun y => (a.weight (a.e.symm y))⁻¹ • g (a.e.symm y)

lemma send_inside (g : E → ℂ) {y : E} (hy : y ∈ a.e.target) :
    a.send g y = (a.weight (a.e.symm y))⁻¹ • g (a.e.symm y) :=
  indicator_of_mem hy _

lemma send_outside (g : E → ℂ) {y : E} (hy : y ∉ a.e.target) : a.send g y = 0 :=
  indicator_of_notMem hy _

lemma send_off {K : Set E} {g : E → ℂ} (hoff : ∀ x ∉ K, g x = 0)
    {y : E} (hy : y ∉ a.e '' K) : a.send g y = 0 := by
  by_cases h : y ∈ a.e.target
  · have h' : a.e.symm y ∉ K := fun e => hy ⟨_,e,a.e.right_inv h⟩
    rw [a.send_inside g h,hoff _ h',smul_zero]
  exact a.send_outside g h

lemma compact {K : Set E} (hk : IsCompact K) (hs : K ⊆ a.e.source) : IsCompact (a.e '' K) :=
  hk.image_of_continuousOn (a.e.continuousOn.mono hs)

variable [FiniteDimensional ℝ E]

theorem send_test {K : Set E} (hk : IsCompact K) (hs : K ⊆ a.e.source)
    {g : E → ℂ} (hg : Test K g) : Test (a.e '' K) (a.send g) := by
  refine Test.of_local (a.compact hk hs).isClosed ?_ (fun _ hy => a.send_off hg.off hy)
  rintro _ ⟨x,hx,rfl⟩
  have hy := a.e.map_source (hs hx)
  have hi := a.smooth_inv hy
  have hw := a.weight_smooth (a.e.map_target hy)
  have hn := a.weight_ne (a.e.map_target hy)
  have hlocal := ((hw.inv hn).smul hg.smooth.contDiffAt).comp (a.e x) hi
  refine hlocal.congr_of_eventuallyEq ?_
  filter_upwards [a.e.open_target.mem_nhds hy] with z hz
  exact a.send_inside g hz

theorem integral_send [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → ℂ} (hoff : ∀ x ∉ a.e.source, g x = 0)
    (t : E → ℂ) :
    (∫ y, a.send g y * t y ∂μ) = ∫ x, g x * t (a.e x) ∂μ := by
  have left (y) (hy : y ∉ a.e.target) : a.send g y * t y = 0 := by rw [a.send_outside g hy,zero_mul]
  have right (x) (hx : x ∉ a.e.source) : g x * t (a.e x) = 0 := by rw [hoff x hx,zero_mul]
  have h (x) (hx : x ∈ a.e.source) : HasFDerivAt a.e (fderiv ℝ a.e x) x :=
    ((a.smooth x hx).differentiableAt (by simp)).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero left,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero right,
    integral_target_eq_integral_abs_det_fderiv_smul μ h]
  refine setIntegral_congr_fun a.e.open_source.measurableSet fun x hx => ?_
  change a.weight x • (a.send g (a.e x) * t (a.e x)) = _
  rw [a.send_inside g (a.e.map_source hx),a.e.left_inv hx,smul_mul_assoc,
    smul_inv_smul₀ (a.weight_ne hx)]
end Change

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem smooth_over_compact {F V : Type} [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsLocallyFiniteMeasure ν] {K : Set E} (hK : IsCompact K) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E → V → F} (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ t in K, f t x ∂ν) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ : Measure K := ν.comap Subtype.val
  let : IsFiniteMeasure μ := by
    constructor
    change (ν.comap (Subtype.val : K → E)) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, Set.image_univ,
      Subtype.range_coe]
    exact hK.measure_lt_top
  have e : (fun x => ∫ t in K, f t x ∂ν) = (fun x => ∫ t, f (Subtype.val t) x ∂μ) :=
    funext fun x => (integral_subtype_comap hK.measurableSet (fun t => f t x)).symm
  rw [e]
  exact contDiff_infty.mpr fun k =>
    sample_contDiff_nat μ Subtype.val continuous_subtype_val k (f := f) h

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]

def marginal (f : E × V → ℂ) (v : V) := ∫ x, f (x,v) ∂μ

theorem marginal_test [FiniteDimensional ℝ V] {K : Set (E × V)} (hk : IsCompact K)
    {f : E × V → ℂ} (hf : Test K f) : Test (Prod.snd '' K) (marginal μ f) := by
  constructor
  · have e : marginal μ f = fun v => ∫ x in Prod.fst '' K, f (x,v) ∂μ := by
      funext v
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      exact hf.off _ (fun hm => hx ⟨(x,v),hm,rfl⟩)
    rw [e]
    exact smooth_over_compact μ (hk.image continuous_fst) (f := fun x v => f (x,v)) hf.smooth
  intro v hv
  have e : (fun x => f (x,v)) = fun _ => (0 : ℂ) :=
    funext fun x => hf.off _ (fun hm => hv ⟨(x,v),hm,rfl⟩)
  unfold marginal
  rw [e,integral_zero]

theorem marginal_integral [SecondCountableTopology E] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [SFinite μ]
    (ν : Measure V) [IsLocallyFiniteMeasure ν] [SFinite ν]
    {K : Set (E × V)} (hk : IsCompact K) {f : E × V → ℂ} (hf : Test K f)
    {t : V → ℂ} (ht : ∀ y ∈ Prod.snd '' K, ContDiffAt ℝ ∞ t y) :
    (∫ y, marginal μ f y * t y ∂ν) = ∫ p, f p * t p.2 ∂μ.prod ν := by
  have hi : Integrable (fun p : E × V => f p * t p.2) (μ.prod ν) :=
    (hf.mul_on hk.isClosed (t := fun p => t p.2)
      (fun p hp => (ht _ ⟨p,hp,rfl⟩).comp p contDiffAt_snd)).integrable hk
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with v
  exact (integral_mul_const (t v) (fun x => f (x,v))).symm

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure E) (ν : Measure V)
  [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace V] [BorelSpace V] in
theorem test_factor {K : Set E} {B : Set V} {g : E → ℂ} {w : V → ℝ}
    (hg : Test K g) (hw : ContDiff ℝ ∞ w) (ho : ∀ x ∉ B, w x = 0) :
    Test (K ×ˢ B) (fun p : E × V => w p.2 • g p.1) := by
  refine ⟨(hw.comp contDiff_snd).smul (hg.smooth.comp contDiff_fst), ?_⟩
  intro p hp
  by_cases h : p.1 ∈ K
  · rw [ho p.2 (fun e => hp ⟨h,e⟩),zero_smul]
  rw [hg.off _ h,smul_zero]

theorem factor_integral {K : Set E} {B : Set V} {g : E → ℂ} {w : V → ℝ}
    (hk : IsCompact K) (hb : IsCompact B)
    (hg : Test K g) (hw : ContDiff ℝ ∞ w) (ho : ∀ x ∉ B, w x = 0)
    (hn : (∫ x, w x ∂ν) = 1) :
    (∫ p : E × V, w p.2 • g p.1 ∂μ.prod ν) = ∫ x, g x ∂μ := by
  rw [integral_prod _ ((test_factor hg hw ho).integrable (hk.prod hb))]
  simp only [integral_smul_const,hn,one_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace V] [BorelSpace V] in
/-- The projection of the image of the small product box is compact. -/
lemma box_image {K : Set E} {B : Set V} {q : E → V}
    (a : Change (E × V)) (he : ∀ p : E × V, (a.e p).2 = q p.1) (hn : B.Nonempty) :
    Prod.snd '' (a.e '' (K ×ˢ B)) = q '' K := by
  obtain ⟨v,hv⟩ := hn
  ext y
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p.1,hp.1,(he p).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,⟨(x,v),⟨hx,hv⟩,rfl⟩,he _⟩

theorem transport_box {K : Set E} {B : Set V} {q : E → V} {w : V → ℝ}
    (a : Change (E × V)) (he : ∀ p : E × V, (a.e p).2 = q p.1)
    (hk : IsCompact K) (hb : IsCompact B) (hne : B.Nonempty) (hs : K ×ˢ B ⊆ a.e.source)
    (hw : ContDiff ℝ ∞ w) (ho : ∀ x ∉ B, w x = 0) (hn : (∫ x, w x ∂ν) = 1)
    (hq : ∀ x ∈ K, ContDiffAt ℝ ∞ q x) {g : E → ℂ} (hg : Test K g) :
    ∃ b : V → ℂ, Test (q '' K) b ∧
      ∀ t : V → ℂ, (∀ y ∈ q '' K, ContDiffAt ℝ ∞ t y) →
        (∫ y, b y * t y ∂ν) = ∫ x, g x * t (q x) ∂μ := by
  let G := fun p : E × V => w p.2 • g p.1
  have hG : Test (K ×ˢ B) G := test_factor hg hw ho
  have hc := a.compact (hk.prod hb) hs
  have hd := a.send_test (hk.prod hb) hs hG
  have eq := box_image (K := K) a he hne
  refine ⟨marginal μ (a.send G),eq ▸ marginal_test μ hc hd,?_⟩
  intro t ht
  have ht' : ∀ y ∈ Prod.snd '' (a.e '' (K ×ˢ B)), ContDiffAt ℝ ∞ t y := eq.symm ▸ ht
  have hgt := hg.mul_on hk.isClosed (t := fun x => t (q x)) fun x hx =>
    (ht _ ⟨x,hx,rfl⟩).comp x (hq x hx)
  have hso : ∀ p ∉ a.e.source, G p = 0 := fun p hp => hG.off p (mt (@hs p) hp)
  rw [marginal_integral μ ν hc hd ht',
    a.integral_send (μ.prod ν) hso (fun p => t p.2)]
  simp only [he,G,smul_mul_assoc]
  exact factor_integral μ ν hk hb hgt hw ho hn

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

/-- On a compact set in one chart the scalar push-forward has a smooth
density with support in the actual image of the compact set. -/
structure Slice (R : Tube X) (c : Data d X) (K : Set (HSpace n)) : Prop where
  compact : IsCompact K
  inside : K ⊆ R.patch c
  transfer : ∀ g : HSpace n → ℂ, Test K g →
    ∃ b : HChartSpace d → ℂ, Test (R.coord c '' K) b ∧
      ∀ t : HChartSpace d → ℂ, (∀ y ∈ R.coord c '' K, ContDiffAt ℝ ∞ t y) →
        (∫ y, b y * t y) = ∫ x, g x * t (R.coord c x)

theorem slice_exists {R : Tube X} {y : HSpace n} (hy : R.Regular d y) :
    ∃ (c : Data d X) (δ : ℝ), 0 < δ ∧ Slice R c (Metric.closedBall y δ) := by
  obtain ⟨c,A,hp,hd⟩ := hy
  let U := (Prod.fst : HSpace n × HChartSpace d → HSpace n) ⁻¹' R.patch c
  have hu : IsOpen U := (R.patch_open c).preimage continuous_fst
  obtain ⟨e,he,hs,eq⟩ := local_change hu (show (y,0) ∈ U from hp)
    (fun p h => R.augmented_diff c A (p := p) h) hd
  obtain ⟨δ,hδ,hbox⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.e.open_source.mem_nhds he)
  rw [← closedBall_prod_same] at hbox
  have h0 : (0 : HChartSpace d) ∈ Metric.closedBall 0 δ := Metric.mem_closedBall_self hδ.le
  have sub : Metric.closedBall y δ ⊆ R.patch c :=
    fun x hx => hs (hbox (show (x,(0 : HChartSpace d)) ∈ Metric.closedBall y δ ×ˢ Metric.closedBall 0 δ from ⟨hx,h0⟩))
  let b : ContDiffBump (0 : HChartSpace d) :=
    ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have hm : ∀ p : HSpace n × HChartSpace d, (e.e p).2 = R.coord c p.1 := by
    rw [eq]
    exact fun _ => rfl
  have hw : ContDiff ℝ ∞ (b.normed volume) := contDiff_infty.mpr fun _ => b.contDiff_normed
  have ho (x) (hx : x ∉ Metric.closedBall (0 : HChartSpace d) δ) : b.normed volume x = 0 := by
    by_contra hh
    have e : x ∈ Function.support (b.normed volume) := hh
    rw [ContDiffBump.support_normed_eq] at e
    exact hx (Metric.ball_subset_closedBall e)
  refine ⟨c,δ,hδ,isCompact_closedBall _ _,sub,?_⟩
  intro g hg
  exact transport_box volume volume e hm (isCompact_closedBall y δ) (isCompact_closedBall 0 δ)
    ⟨0,h0⟩ hbox hw ho b.integral_normed (fun _ hx => R.coord_diff c (sub hx)) hg

lemma Slice.image_compact {R : Tube X} {c : Data d X} {K : Set (HSpace n)} (s : Slice R c K) :
    IsCompact (R.coord c '' K) :=
  s.compact.image_of_continuousOn fun _ hx =>
    (R.coord_diff c (s.inside hx)).continuousAt.continuousWithinAt

lemma Slice.image_sub {R : Tube X} {c : Data d X} {K : Set (HSpace n)} (s : Slice R c K) :
    R.coord c '' K ⊆ c.U := by
  rintro _ ⟨x,hx,rfl⟩
  exact (R.coord_mem c (s.inside hx)).1

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite partition with a varying radius. -/
theorem partition [FiniteDimensional ℝ E] {Z : Set E} (hz : IsCompact Z)
    (P : Set E → Prop)
    (exists_ball : ∀ p ∈ Z, ∃ r : ℝ, 0 < r ∧ P (Metric.closedBall p r)) :
    ∃ (N : ℕ) (K : Fin N → Set E) (ρ : Fin N → E → ℝ),
      (∀ i, IsCompact (K i) ∧ P (K i)) ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ i x, x ∉ K i → ρ i x = 0) ∧
      ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1 := by
  classical
  choose r hr hP using (fun p : Z => exists_ball p.1 p.2)
  let U := fun p : Z => Metric.ball p.1 (r p/2)
  have cover_z : Z ⊆ ⋃ p : Z, U p := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hr _))⟩
  obtain ⟨S,hS⟩ := hz.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover_z
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let p : Fin N → Z := fun i => (e.symm i).val
  let K (i : Fin N) := Metric.closedBall (p i).1 (r (p i))
  let b : (i : Fin N) → ContDiffBump (p i).1 :=
    fun i => ⟨r (p i)/2,r (p i),half_pos (hr _),half_lt_self (hr _)⟩
  let ρ (i : Fin N) (y : E) := b i y * ∏ k : Fin N with k < i, (1 - b k y)
  refine ⟨N,K,ρ,fun i => ⟨isCompact_closedBall _ _,hP (p i)⟩,?_,?_,?_⟩
  · intro i
    exact (b i).contDiff.mul (contDiff_prod (f := fun k y => 1 - b k y)
      fun k _ => contDiff_const.sub (b k).contDiff)
  · intro i x hx
    have he : b i x = 0 := (b i).zero_of_le_dist
      (le_of_not_ge (show ¬ dist x (p i).1 ≤ r (p i) from hx))
    simp only [ρ,he,zero_mul]
  intro x hx
  obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp (hS hx)
  let i := e ⟨s,hs⟩
  have eq : p i = s := by simp [p,i]
  have hi : x ∈ Metric.ball (p i).1 (b i).rIn := by
    change x ∈ Metric.ball (p i).1 (r (p i)/2)
    rw [eq]
    exact hm
  filter_upwards [(b i).eventuallyEq_one_of_mem_ball hi] with y hy
  change b i y = 1 at hy
  have hp : ∏ k, (1 - b k y) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hy.symm)
  rw [Finset.prod_one_sub_ordered Finset.univ (fun k => b k y)] at hp
  exact (sub_eq_zero.mp hp).symm

open W863ProjectiveAtlas
theorem finite_slices (hX : SmoothProj n d X) (R : Tube X)
    (hr : ∀ y ∈ R.collar, R.Regular d y) :
    ∃ (N : ℕ) (c : Fin N → Data d X) (K : Fin N → Set (HSpace n))
      (ρ : Fin N → HSpace n → ℝ), (∀ i, Slice R (c i) (K i)) ∧
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i x, x ∉ K i → ρ i x = 0) ∧
      ∀ x ∈ R.collar, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1 := by
  obtain ⟨N,K,ρ,hk,hρ,ho,ht⟩ := partition (R.collar_compact hX)
    (fun k => ∃ c : Data d X, Slice R c k) (fun y hy => by
      obtain ⟨b,r,hp,hb⟩ := slice_exists (hr y hy)
      exact ⟨r,hp,b,hb⟩)
  choose c hc using (fun i => (hk i).2)
  exact ⟨N,c,K,ρ,hc,hρ,ho,ht⟩

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite linear reconstruction from coordinate evaluations. The
index family may contain tuples with repeated indices. -/
theorem frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    ∃ (m : ℕ) (v : Fin m → Fin j → E) (b : Fin m → Fibre E j),
      ∀ α : Fibre E j, α = ∑ i, α (v i) • b i := by
  classical
  let e := Module.finBasis ℝ E
  let I := Fin j → Fin (Module.finrank ℝ E)
  let m := Fintype.card I
  let a : I ≃ Fin m := Fintype.equivFin _
  let v : Fin m → Fin j → E := fun i k => e (a.symm i k)
  let F : Fibre E j →ₗ[ℂ] (Fin m → ℂ) := {
    toFun := fun α i => α (v i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h : Function.Injective F := by
    intro α β h
    have ht : α.toAlternatingMap = β.toAlternatingMap := by
      apply e.ext_alternating
      intro w _
      have he : v (a w) = fun k => e (w k) := by simp [v]
      have hh : α (v (a w)) = β (v (a w)) := congrFun h (a w)
      rwa [he] at hh
    exact ContinuousAlternatingMap.ext fun w => DFunLike.congr_fun ht w
  obtain ⟨R,hR⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  refine ⟨m,v,fun i => R (Pi.single i 1),?_⟩
  intro α
  have hl : R (F α) = α := LinearMap.congr_fun hR α
  have he : F α = ∑ i, α (v i) • (Pi.single i (1 : ℂ) : Fin m → ℂ) := by
    funext k
    simp [F,Finset.sum_apply,Pi.single_apply]
  exact hl.symm.trans (by rw [he,map_sum]; simp only [map_smul])

theorem varying_smooth {R : Tube X} {D : Field n j}
    (h : Admissible d R D) {f : HSpace n → Fibre (HSpace n) j} {y : HSpace n}
    (hf : ∀ v, ContDiffAt ℝ ∞ (fun z => f z v) y) :
    ContDiffAt ℝ ∞ (fun z => D z (f z)) y := by
  obtain ⟨m,v,b,hb⟩ := frame (HSpace n) j
  have eq : (fun z => D z (f z)) = fun z => ∑ i, (f z (v i)) * D z (b i) := by
    funext z
    exact (congrArg (D z) (hb (f z))).trans (by rw [map_sum]; simp only [map_smul,smul_eq_mul])
  rw [eq]
  exact ContDiffAt.sum fun i _ => (hf (v i)).mul (h.smooth (b i)).contDiffAt

theorem eval_at {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : E → Fibre V j} {v : E → Fin j → V} {y : E}
    (hα : ContDiffAt ℝ ∞ α y) (hv : ∀ i, ContDiffAt ℝ ∞ (fun x => v x i) y) :
    ContDiffAt ℝ ∞ (fun x => α x (v x)) y := by
  induction j with
  | zero =>
    have eq : (fun x => α x (v x)) = fun x => α x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ V ℂ (0 : Fin 0 → V)).contDiff.contDiffAt.comp _ hα
  | succ j ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := V) (F := ℂ) (n := j)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.contDiffAt.comp y hα).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => α x (v x)) =
        fun x => (l (α x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change α x (v x) = α x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas
variable (R : Tube X) (c : Data d X)

lemma geom_at {u : HChartSpace d} (hu : u ∈ c.U) : ContDiffAt ℝ ∞ c.geom u :=
  ((W863HolomorphicCharts.projected c.lift) u hu).contDiffAt (c.lift.1.mem_nhds hu)

def chartForm (Ω : AmbientForm (HSpace n) j) (u : HChartSpace d) : Fibre (HChartSpace d) j :=
  (Ω (c.geom u)).compContinuousLinearMap (fderiv ℝ c.geom u)

lemma chart_value {Ω : AmbientForm (HSpace n) j} (hΩ : ContDiff ℝ ∞ Ω)
    (v : Fin j → HChartSpace d) {u : HChartSpace d} (hu : u ∈ c.U) :
    ContDiffAt ℝ ∞ (fun w => chartForm c Ω w v) u := by
  have h := geom_at c hu
  exact eval_at (α := Ω ∘ c.geom) (v := fun w i => fderiv ℝ c.geom w (v i))
    (hΩ.contDiffAt.comp _ h) (fun i => (h.fderiv_right (by simp)).clm_apply contDiffAt_const)

def toAmbient (b : Fibre (HChartSpace d) j) (p : HSpace n) : Fibre (HSpace n) j :=
  b.compContinuousLinearMap (fderiv ℝ (R.coord c) p)

lemma toAmbient_eval (b : Fibre (HChartSpace d) j) {p : HSpace n} (hp : p ∈ R.patch c)
    (v : Fin j → HSpace n) : ContDiffAt ℝ ∞ (fun x => toAmbient R c b x v) p := by
  exact eval_at (α := fun _ => b) (v := fun x i => fderiv ℝ (R.coord c) x (v i)) contDiffAt_const
    (fun i => ((R.coord_diff c hp).fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma patch_again {x : HSpace n} (hx : x ∈ R.patch c) : R.r x ∈ R.patch c :=
  R.patch_mem c (show x ∈ R.r ⁻¹' (X ∩ c.V) from interior_subset hx)

lemma patch_round {x : HSpace n} (hx : x ∈ R.patch c) :
    (fderiv ℝ c.geom (R.coord c x)).comp (fderiv ℝ (R.coord c) (R.r x)) =
      fderiv ℝ R.r (R.r x) := by
  have hp := patch_again R c hx
  have he : c.geom ∘ R.coord c =ᶠ[𝓝 (R.r x)] R.r :=
    ((R.patch_open c).eventually_mem hp).mono fun _ hz => (R.coord_mem c hz).2
  have ha := he.fderiv_eq (𝕜 := ℝ)
  have hb : R.coord c (R.r x) = R.coord c x := by
    conv => lhs; rw [← (R.coord_mem c hx).2]
    exact R.coord_geom c (R.coord_mem c hx).1
  rw [fderiv_comp _ ((geom_at c (R.coord_mem c hp).1).differentiableAt (by simp))
    ((R.coord_diff c hp).differentiableAt (by simp)),hb] at ha
  exact ha

lemma read_change {x : HSpace n} (hx : x ∈ R.patch c)
    {D : Field n j} (hd : Admissible d R D) (Ω : AmbientForm (HSpace n) j) :
    D x (Ω (R.r x)) = D x (toAmbient R c (chartForm c Ω (R.coord c x)) (R.r x)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hd.tangent
  intro U g h u hu hp v
  let w := fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)
  change Ω (R.r x) w - Ω (c.geom (R.coord c x))
    (((fderiv ℝ c.geom (R.coord c x)).comp (fderiv ℝ (R.coord c) (R.r x))) ∘ w) = 0
  have e : fderiv ℝ R.r (R.r x) ∘ w = w := by
    rw [← hp]
    exact funext fun i => retract_D R.smooth R.fixed h hu (v i)
  rw [patch_round R c hx,e,(R.coord_mem c hx).2,sub_self]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

variable {R : Tube X} {c : Data d X} {K : Set (HSpace n)}
  {ρ : HSpace n → ℝ} {D : Field n j}

def piece (R : Tube X) (c : Data d X) (ρ : HSpace n → ℝ)
    (D : Field n j) (b : Fibre (HChartSpace d) j) (x : HSpace n) :=
  ρ x • D x (toAmbient R c b (R.r x))

lemma Slice.piece_test (s : Slice R c K) (hp : ContDiff ℝ ∞ ρ)
    (ho : ∀ x ∉ K, ρ x = 0) (hd : Admissible d R D) (b : Fibre (HChartSpace d) j) :
    Test K (piece R c ρ D b) := by
  refine Test.of_local s.compact.isClosed ?_ (fun x hx => by simp [piece,ho _ hx])
  intro x hx
  exact hp.contDiffAt.smul (varying_smooth hd (f := fun z => toAmbient R c b (R.r z))
    (fun v => (toAmbient_eval R c b (patch_again R c (s.inside hx)) v).comp _ R.smooth.contDiffAt))

lemma Slice.piece_sum (s : Slice R c K)
    (ho : ∀ x ∉ K, ρ x = 0) (hd : Admissible d R D) {m : ℕ}
    {v : Fin m → Fin j → HChartSpace d} {b : Fin m → Fibre (HChartSpace d) j}
    (hb : ∀ α : Fibre (HChartSpace d) j, α = ∑ i, α (v i) • b i)
    (Ω : AmbientForm (HSpace n) j) (x : HSpace n) :
    ρ x • D x (Ω (R.r x)) =
      ∑ i, piece R c ρ D (b i) x * chartForm c Ω (R.coord c x) (v i) := by
  by_cases hx : x ∈ K
  · rw [read_change R c (s.inside hx) hd Ω]
    let B : Fibre (HChartSpace d) j →ₗ[ℂ] Fibre (HSpace n) j :=
      { toFun := fun a => toAmbient R c a (R.r x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let a := chartForm c Ω (R.coord c x)
    change ρ x • D x (B a) = _
    conv => lhs; rw [hb a,map_sum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,mul_comm,← smul_mul_assoc]
    rfl
  simp [ho _ hx,piece]

lemma Slice.piece_product (s : Slice R c K)
    (hp : ContDiff ℝ ∞ ρ) (ho : ∀ x ∉ K, ρ x = 0) (hd : Admissible d R D)
    (b : Fibre (HChartSpace d) j) (v : Fin j → HChartSpace d)
    {Ω : AmbientForm (HSpace n) j} (hΩ : ContDiff ℝ ∞ Ω) :
    Integrable (fun x => piece R c ρ D b x * chartForm c Ω (R.coord c x) v) := by
  apply Test.integrable s.compact
  refine (s.piece_test hp ho hd b).mul_on s.compact.isClosed ?_
  exact fun _ hx => (chart_value c hΩ v (R.coord_mem c (s.inside hx)).1).comp _
    (R.coord_diff c (s.inside hx))

def ChartReads (d : ℕ) (X : Set (HSpace n)) (L : Pairing n j) : Prop :=
  ∀ (c : Data d X) (K : Set (HChartSpace d)), IsCompact K → K ⊆ c.U →
    ∀ b : HChartSpace d → ℂ, Test K b → ∀ v : Fin j → HChartSpace d,
      ∃ β : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ β ∧
        ∀ Ω, ContDiff ℝ ∞ Ω → L β Ω = ∫ u, b u * chartForm c Ω u v

lemma Slice.each {L : Pairing n j} (hl : ChartReads d X L)
    (s : Slice R c K) (hp : ContDiff ℝ ∞ ρ) (ho : ∀ x ∉ K, ρ x = 0)
    (hd : Admissible d R D) (b : Fibre (HChartSpace d) j) (v : Fin j → HChartSpace d) :
    ∃ β, ContDiff ℝ ∞ β ∧ ∀ Ω, ContDiff ℝ ∞ Ω →
      L β Ω = ∫ x, piece R c ρ D b x * chartForm c Ω (R.coord c x) v := by
  obtain ⟨w,hw,he⟩ := s.transfer _ (s.piece_test hp ho hd b)
  obtain ⟨β,hβ,h⟩ := hl c _ s.image_compact s.image_sub w hw v
  refine ⟨β,hβ,fun Ω hΩ => (h Ω hΩ).trans ?_⟩
  exact he (fun u => chartForm c Ω u v) fun _ hu => chart_value c hΩ v (s.image_sub hu)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas
variable {R : Tube X} {c : Data d X} {K : Set (HSpace n)}
  {ρ : HSpace n → ℝ} {D : Field n j}

lemma sum_pair {m : ℕ} (L : Pairing n j) (β : Fin m → AmbientForm (HSpace n) 2)
    (Ω : AmbientForm (HSpace n) j) :
    L (fun x => ∑ i, β i x) Ω = ∑ i, L (β i) Ω := by
  have h : (fun x => ∑ i, β i x) = ∑ i, β i := by
    funext x
    rw [Finset.sum_apply]
  rw [h,map_sum,LinearMap.sum_apply]

lemma Slice.whole {L : Pairing n j} (hl : ChartReads d X L)
    (s : Slice R c K) (hp : ContDiff ℝ ∞ ρ) (ho : ∀ x ∉ K, ρ x = 0)
    (hd : Admissible d R D) :
    ∃ β, ContDiff ℝ ∞ β ∧ ∀ Ω, ContDiff ℝ ∞ Ω →
      L β Ω = ∫ x, ρ x • D x (Ω (R.r x)) := by
  obtain ⟨m,v,b,hb⟩ := frame (HChartSpace d) j
  choose β hβ he using fun i => s.each hl hp ho hd (b i) (v i)
  refine ⟨fun x => ∑ i, β i x, ContDiff.sum fun i _ => hβ i,?_⟩
  intro Ω hΩ
  rw [sum_pair]
  simp_rw [s.piece_sum ho hd hb Ω]
  rw [integral_finsetSum _ (fun i _ => s.piece_product hp ho hd (b i) (v i) hΩ)]
  exact Finset.sum_congr rfl fun i _ => he i Ω hΩ

lemma Slice.weighted (s : Slice R c K) (hp : ContDiff ℝ ∞ ρ) (ho : ∀ x ∉ K, ρ x = 0)
    (hd : Admissible d R D) {Ω : AmbientForm (HSpace n) j} (hΩ : ContDiff ℝ ∞ Ω) :
    Integrable (fun x => ρ x • D x (Ω (R.r x))) := by
  obtain ⟨m,v,b,hb⟩ := frame (HChartSpace d) j
  simp_rw [s.piece_sum ho hd hb Ω]
  exact integrable_finsetSum _ (fun i _ => s.piece_product hp ho hd (b i) (v i) hΩ)

/-- Any linear pairing representing elementary compact chart tests
already represents all admissible tangential submersion densities. -/
theorem ChartReads.push {L : Pairing n j} (hl : ChartReads d X L)
    (hX : SmoothProj n d X) (R : Tube X) (hr : ∀ y ∈ R.collar, R.Regular d y)
    (D : Field n j) (hd : Admissible d R D) :
    ∃ β, ContDiff ℝ ∞ β ∧ ∀ Ω, ContDiff ℝ ∞ Ω →
      L β Ω = ∫ x, D x (Ω (R.r x)) := by
  obtain ⟨m,c,K,ρ,hs,hp,ho,ht⟩ := finite_slices hX R hr
  choose β hβ he using fun i => (hs i).whole hl (hp i) (ho i) hd
  refine ⟨fun x => ∑ i, β i x, ContDiff.sum fun i _ => hβ i,?_⟩
  intro Ω hΩ
  have eq (x) : D x (Ω (R.r x)) = ∑ i, ρ i x • D x (Ω (R.r x)) := by
    by_cases hx : x ∈ R.collar
    · rw [← Finset.sum_smul,(ht x hx).self_of_nhds,one_smul]
    simp only [hd.zero _ hx,smul_zero,Finset.sum_const_zero]
  rw [sum_pair]
  have et := funext eq
  conv => rhs; rw [et]
  rw [integral_finsetSum _ (fun i _ => (hs i).weighted (hp i) (ho i) hd hΩ)]
  exact Finset.sum_congr rfl fun i _ => he i Ω hΩ

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

lemma real_det_nonneg (T : HChartSpace d →L[ℝ] HChartSpace d)
    (hT : ∀ v, T (Complex.I • v) = Complex.I • T v) : 0 ≤ T.det := by
  let S : HChartSpace d →ₗ[ℂ] HChartSpace d := {
    toFun := T
    map_add' := map_add T
    map_smul' := by
      intro z x
      change T (z • x) = z • T x
      conv => lhs; rw [← Complex.re_add_im z]
      conv => rhs; rw [← Complex.re_add_im z]
      rw [add_smul,add_smul,mul_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
        Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,hT] }
  change 0 ≤ LinearMap.det (S.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

lemma immersion_i {c b : Data d X} {u v : HChartSpace d} (hu : u ∈ c.U) (hv : v ∈ b.U)
    (he : c.geom u = b.geom v)
    (T : HChartSpace d →L[ℝ] HChartSpace d)
    (ht : (fderiv ℝ b.geom v).comp T = fderiv ℝ c.geom u) :
    ∀ w, T (Complex.I • w) = Complex.I • T w := by
  have hd (w) : fderiv ℝ b.geom v (T w) = fderiv ℝ c.geom u w := DFunLike.congr_fun ht w
  have hh (a : Data d X) (p) (hp : p ∈ a.U) (w) :
      OfAnalytic.FS.mat (fderiv ℝ a.geom p (Complex.I • w)) =
        Complex.I • (OfAnalytic.FS.mat (fderiv ℝ a.geom p w) * OfAnalytic.FS.mat (a.geom p)
        - OfAnalytic.FS.mat (a.geom p) * OfAnalytic.FS.mat (fderiv ℝ a.geom p w)) :=
    (OfAnalytic.FS.chart_derivative a.lift hp w).2.2
  intro w
  apply b.injective v hv
  change fderiv ℝ b.geom v (T _) = fderiv ℝ b.geom v (Complex.I • T w)
  have eq : OfAnalytic.FS.mat (fderiv ℝ b.geom v (T (Complex.I • w))) =
      OfAnalytic.FS.mat (fderiv ℝ b.geom v (Complex.I • T w)) := by
    rw [hd,hh c u hu,hh b v hv,he,hd]
  exact funext fun ⟨i,k⟩ => congrArg (fun A => A i k) eq

variable (R : Tube X) (c b : Data d X)

def overlap := c.U ∩ c.geom ⁻¹' b.V
def switchTo := (R.coord b) ∘ c.geom

lemma overlap_open : IsOpen (overlap c b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨hu,hv⟩
  exact inter_mem (c.lift.1.mem_nhds hu)
    ((geom_at c hu).continuousAt (b.openV.mem_nhds hv))

lemma overlap_spec {u : HChartSpace d} (hu : u ∈ overlap c b) :
    R.coord b (c.geom u) ∈ b.U ∧ b.geom (R.coord b (c.geom u)) = c.geom u := by
  have hp := c.geom_mem hu.1
  rw [Tube.coord,Function.comp_apply,R.fixed _ hp.1]
  exact b.section_on ⟨hp.1,hu.2⟩

lemma switch_smooth {u : HChartSpace d} (hu : u ∈ overlap c b) :
    ContDiffAt ℝ ∞ (switchTo R c b) u :=
  (R.coord_diff b (R.patch_mem b ⟨(c.geom_mem hu.1).1,hu.2⟩)).comp _ (geom_at c hu.1)

lemma switch_deriv {u : HChartSpace d} (hu : u ∈ overlap c b) :
    (fderiv ℝ b.geom (switchTo R c b u)).comp (fderiv ℝ (switchTo R c b) u) =
      fderiv ℝ c.geom u := by
  have he : b.geom ∘ switchTo R c b =ᶠ[𝓝 u] c.geom :=
    ((overlap_open c b).eventually_mem hu).mono fun _ hz => (overlap_spec R c b hz).2
  have ha := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp (f := switchTo R c b) u ((geom_at b (overlap_spec R c b hu).1).differentiableAt (by simp))
    ((switch_smooth R c b hu).differentiableAt (by simp))] at ha
  exact ha

lemma switch_det {u : HChartSpace d} (hu : u ∈ overlap c b) :
    0 ≤ (fderiv ℝ (switchTo R c b) u).det :=
  real_det_nonneg _ (immersion_i hu.1 (overlap_spec R c b hu).1
    (overlap_spec R c b hu).2.symm _ (switch_deriv R c b hu))

lemma switch_bij : BijOn (switchTo R c b) (overlap c b) (overlap b c) := by
  have h (a e : Data d X) {u} (hu : u ∈ overlap a e) :
      switchTo R a e u ∈ overlap e a ∧ switchTo R e a (switchTo R a e u) = u := by
    obtain ⟨hv,he⟩ := overlap_spec R a e hu
    refine ⟨⟨hv,?_⟩,?_⟩
    · change e.geom (R.coord e (a.geom u)) ∈ a.V
      rw [he]
      exact (a.geom_mem hu.1).2
    change R.coord a (e.geom (R.coord e (a.geom u))) = _
    rw [he,R.coord_geom a hu.1]
  refine ⟨fun _ hx => (h c b hx).1,?_,fun y hy => ⟨_,(h b c hy).1,(h b c hy).2⟩⟩
  intro x hx y hy he
  exact (h c b hx).2.symm.trans ((congrArg (switchTo R b c) he).trans (h c b hy).2)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas
/-- A complex-valued real top form only changes by real multiples. -/
lemma real_scale {I : Type} [Fintype I] [DecidableEq I]
    (e : Module.Basis I ℝ E) (f : E [⋀^I]→ₗ[ℝ] ℂ) (v : I → E) :
    f v = (e.det v : ℂ) * f e := by
  have h (p : ℂ →ₗ[ℝ] ℝ) :
      p (f v) = p (f e) * e.det v := by
    have eq := AlternatingMap.eq_smul_basis_det e (p.compAlternatingMap f)
    exact congrArg (fun F : E [⋀^I]→ₗ[ℝ] ℝ => F v) eq
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (h Complex.reLm).trans (mul_comm _ _)
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact (h Complex.imLm).trans (mul_comm _ _)

abbrev Slots (j : ℕ) := Fin 2 ⊕ Fin j
abbrev Shuffle (j : ℕ) := Equiv.Perm.ModSumCongr (Fin 2) (Fin j)

def wedge (A : Fibre E 2) (B : Fibre E j) : E [⋀^Slots j]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap
    (A.toAlternatingMap.domCoprod B.toAlternatingMap)

def shTerm (A : Fibre E 2) (B : Fibre E j) (v : Slots j → E) (σ : Shuffle j) :=
  LinearMap.mul' ℝ ℂ
    (AlternatingMap.domCoprod.summand A.toAlternatingMap B.toAlternatingMap σ v)

lemma wedge_eq (A : Fibre E 2) (B : Fibre E j) (v : Slots j → E) :
    wedge A B v = ∑ σ : Shuffle j, shTerm A B v σ := by
  change LinearMap.mul' ℝ ℂ (A.toAlternatingMap.domCoprod B.toAlternatingMap v) = _
  rw [AlternatingMap.domCoprod_apply,_root_.sum_apply,map_sum]
  rfl

lemma term_perm (A : Fibre E 2) (B : Fibre E j) (v : Slots j → E)
    (σ : Equiv.Perm (Slots j)) :
    shTerm A B v (Quotient.mk'' σ) =
      Equiv.Perm.sign σ • (A (fun i => v (σ (.inl i))) * B (fun i => v (σ (.inr i)))) := by
  simp [shTerm,AlternatingMap.domCoprod.summand_mk'',_root_.smul_apply,
    MultilinearMap.domDomCongr_apply,MultilinearMap.domCoprod_apply]

lemma wedge_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Fibre E 2) (B : Fibre E j) (v : Slots j → V) (T : V →L[ℝ] E) :
    wedge (A.compContinuousLinearMap T) (B.compContinuousLinearMap T) v = wedge A B (T ∘ v) := by
  rw [wedge_eq,wedge_eq]
  refine Finset.sum_congr rfl fun σ _ => ?_
  induction σ using Quotient.inductionOn' with
  | _ π => rw [term_perm,term_perm]; rfl

lemma wedge_scale (A : Fibre E 2) (B : Fibre E j) (b : Module.Basis (Slots j) ℝ E)
    (T : E →L[ℝ] E) : wedge A B (T ∘ b) = T.det • wedge A B b := by
  change wedge A B (T.toLinearMap ∘ b) = _
  rw [real_scale b (wedge A B) (T.toLinearMap ∘ b),b.det_comp,b.det_self]
  simp [Complex.real_smul,ContinuousLinearMap.det]

def wedgeAt (v : Slots j → E) : Fibre E 2 →ₗ[ℂ] Fibre E j →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun A B => wedge A B v) (by
    intro A A' B
    rw [wedge_eq,wedge_eq,wedge_eq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    induction σ using Quotient.inductionOn' with
    | _ π => simp only [term_perm,ContinuousAlternatingMap.add_apply,add_mul,smul_add])
    (by
      intro a A B
      rw [wedge_eq,wedge_eq,Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      induction σ using Quotient.inductionOn' with
      | _ π => rw [term_perm,term_perm,ContinuousAlternatingMap.smul_apply,smul_mul_assoc,smul_comm])
    (by
      intro A B B'
      rw [wedge_eq,wedge_eq,wedge_eq,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      induction σ using Quotient.inductionOn' with
      | _ π => simp only [term_perm,ContinuousAlternatingMap.add_apply,mul_add,smul_add])
    (by
      intro a A B
      rw [wedge_eq,wedge_eq,Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      induction σ using Quotient.inductionOn' with
      | _ π => rw [term_perm,term_perm,ContinuousAlternatingMap.smul_apply,mul_smul_comm,smul_comm])

lemma wedgeAt_eq (v : Slots j → E) (A : Fibre E 2) (B : Fibre E j) :
    wedgeAt v A B = wedge A B v := rfl

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

abbrev BasisAt (d j : ℕ) := Module.Basis (Slots j) ℝ (HChartSpace d)

theorem chart_basis (dim : 2+j=2*d) : Nonempty (BasisAt d j) := by
  have h : Module.finrank ℝ (HChartSpace d) = Fintype.card (Slots j) := by
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simpa [Slots,Complex.finrank_real_complex,Nat.mul_comm] using dim.symm
  exact ⟨(Module.finBasisOfFinrankEq ℝ (HChartSpace d) h).reindex
    (Fintype.equivFin (Slots j)).symm⟩

lemma fibre_smooth_at {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : E → Fibre V j} {x : E}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => A y v) x) : ContDiffAt ℝ ∞ A x := by
  obtain ⟨m,v,b,hb⟩ := frame V j
  have he : A = (fun y => ∑ i, A y (v i) • b i) := funext fun y => hb _
  rw [he]
  exact ContDiffAt.sum fun i _ => (h _).smul contDiffAt_const

variable (e : BasisAt d j) (c b : Data d X)

def chartMap (c : Data d X) (u : HChartSpace d) :
    AmbientForm (HSpace n) j →ₗ[ℂ] Fibre (HChartSpace d) j where
  toFun Ω := chartForm c Ω u
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def volAt (e : BasisAt d j) (c : Data d X) (u : HChartSpace d) : Pairing n j :=
  LinearMap.mk₂ ℂ
    (fun β Ω => wedgeAt e (chartMap c u β) (chartMap c u Ω))
    (fun _ _ _ => by rw [map_add,map_add,LinearMap.add_apply])
    (fun _ _ _ => by rw [map_smul,map_smul,LinearMap.smul_apply])
    (fun _ _ _ => by rw [map_add,map_add]) (fun _ _ _ => by rw [map_smul,map_smul])

variable (β : AmbientForm (HSpace n) 2) (Ω : AmbientForm (HSpace n) j)

lemma volAt_eq (u : HChartSpace d) :
    volAt e c u β Ω = wedge (chartForm c β u) (chartForm c Ω u) e := rfl

lemma volAt_smooth (hβ : ContDiff ℝ ∞ β) (hΩ : ContDiff ℝ ∞ Ω)
    {u : HChartSpace d} (hu : u ∈ c.U) :
    ContDiffAt ℝ ∞ (fun x => volAt e c x β Ω) u := by
  simp_rw [volAt_eq,wedge_eq]
  refine ContDiffAt.sum fun σ _ => ?_
  induction σ using Quotient.inductionOn' with
  | _ π =>
    simp_rw [term_perm]
    exact ((chart_value c hβ _ hu).mul (chart_value c hΩ _ hu)).const_smul _

lemma volAt_switch (R : Tube X) {u : HChartSpace d} (hu : u ∈ overlap c b) :
    volAt e c u β Ω =
      |(fderiv ℝ (switchTo R c b) u).det| • volAt e b (switchTo R c b u) β Ω := by
  have h : b.geom (switchTo R c b u) = c.geom u := (overlap_spec R c b hu).2
  rw [abs_of_nonneg (switch_det R c b hu),volAt_eq,volAt_eq,← wedge_scale,← wedge_comp]
  unfold chartForm
  rw [h,← switch_deriv R c b hu]
  rfl

lemma volAt_transfer (R : Tube X) (w : HSpace n → ℝ) :
    (∫ u in overlap b c, w (b.geom u) • volAt e b u β Ω) =
      ∫ u in overlap c b, w (c.geom u) • volAt e c u β Ω := by
  have hm := (overlap_open c b).measurableSet
  have hh (u) (hu : u ∈ overlap c b) :
      HasFDerivWithinAt (switchTo R c b) (fderiv ℝ (switchTo R c b) u) (overlap c b) u :=
    ((switch_smooth R c b hu).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hs := switch_bij R c b
  rw [← hs.image_eq,integral_image_eq_integral_abs_det_fderiv_smul volume hm hh hs.injOn]
  refine setIntegral_congr_fun hm fun u hu => ?_
  have he : b.geom (switchTo R c b u) = c.geom u := (overlap_spec R c b hu).2
  rw [he,volAt_switch e c b β Ω R hu,smul_comm]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

/-- A chart equipped with a compactly supported ambient weight. -/
structure Window (d : ℕ) (X : Set (HSpace n)) where
  c : Data d X
  K : Set (HSpace n)
  w : HSpace n → ℝ
  compact : IsCompact K
  sub : K ⊆ c.V
  smooth : ContDiff ℝ ∞ w
  off : ∀ x ∉ K, w x = 0

structure Windows (d : ℕ) (X : Set (HSpace n)) where
  N : ℕ
  W : Fin N → Window d X
  total : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ∑ i, (W i).w y = 1

theorem windows_exist (hX : SmoothProj n d X) : Nonempty (Windows d X) := by
  have hz := W863ProjectiveCompact.smoothProj_compact hX
  obtain ⟨N,K,ρ,hk,hρ,ho,ht⟩ := partition hz
    (fun k => ∃ b : Data d X, k ⊆ b.V) (fun p hp => by
      obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX ⟨p,hp⟩
      have he : p ∈ c.V := by
        have h := c.base_mem
        rw [hc] at h
        exact h
      obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openV.mem_nhds he)
      exact ⟨r,hr,c,hb⟩)
  choose c hc using (fun i => (hk i).2)
  exact ⟨N, fun i => ⟨c i,K i,ρ i,(hk i).1,hc i,hρ i,ho i⟩, ht⟩

namespace Window
variable (W : Window d X)

def compactSet := W.c.coord '' (X ∩ W.K)

lemma compact_chart (hX : SmoothProj n d X) : IsCompact W.compactSet :=
  ((W863ProjectiveCompact.smoothProj_compact hX).inter_right W.compact.isClosed).image_of_continuousOn
    (W.c.continuousCoord.mono (inter_subset_inter_right _ W.sub))

lemma inside : W.compactSet ⊆ W.c.U := by
  rintro _ ⟨x,⟨hx,hk⟩,rfl⟩
  exact (W.c.section_on ⟨hx,W.sub hk⟩).1

lemma enter {u : HChartSpace d} (hu : u ∈ W.c.U) (hk : W.c.geom u ∈ W.K) :
    u ∈ W.compactSet := ⟨_,⟨(W.c.geom_mem hu).1,hk⟩,W.c.left _ hu⟩

def read (e : BasisAt d j) (β : AmbientForm (HSpace n) 2) (Ω : AmbientForm (HSpace n) j) :=
  W.c.U.indicator (fun u => W.w (W.c.geom u) • volAt e W.c u β Ω)

theorem read_test (hX : SmoothProj n d X) (e : BasisAt d j)
    {β : AmbientForm (HSpace n) 2} {Ω : AmbientForm (HSpace n) j}
    (hβ : ContDiff ℝ ∞ β) (hΩ : ContDiff ℝ ∞ Ω) :
    Test W.compactSet (W.read e β Ω) := by
  apply Test.of_local (W.compact_chart hX).isClosed
  · intro u hu
    have hm := W.inside hu
    have hd := (W.smooth.contDiffAt.comp u (geom_at W.c hm)).smul
      (volAt_smooth e W.c β Ω hβ hΩ hm)
    exact hd.congr_of_eventuallyEq
      ((W.c.lift.1.eventually_mem hm).mono fun _ hy => indicator_of_mem hy _)
  intro u hu
  by_cases h : u ∈ W.c.U
  · have ho := W.off _ (mt (W.enter h) hu)
    rw [read,indicator_of_mem h,ho,zero_smul]
  exact indicator_of_notMem h _

end Window

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

/-- A purely linear extension is used only to match the unbundled type
of the pairing. On smooth inputs no arbitrary values occur. -/
lemma integral_extension (d : ℕ) :
    ∃ I : (HChartSpace d → ℂ) →ₗ[ℂ] ℂ, ∀ f, Integrable f → I f = ∫ x, f x := by
  let P : Submodule ℂ (HChartSpace d → ℂ) := {
    carrier := {f | Integrable f (volume : Measure (HChartSpace d))}
    zero_mem' := integrable_zero _ _ _
    add_mem' := fun {_ _} h g => Integrable.add h g
    smul_mem' := fun a _ h => Integrable.smul a h }
  let J : P →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x, f.val x
    map_add' := fun f g => integral_add (show Integrable f.val volume from f.property)
      (show Integrable g.val volume from g.property)
    map_smul' := fun a f => integral_smul a f.val }
  obtain ⟨I,hI⟩ := J.exists_extend
  exact ⟨I, fun f hf => LinearMap.congr_fun hI ⟨f,hf⟩⟩

lemma Window.read_pair (W : Window d X) (e : BasisAt d j) :
    ∃ L : AmbientForm (HSpace n) 2 →ₗ[ℂ] AmbientForm (HSpace n) j →ₗ[ℂ] (HChartSpace d → ℂ),
      ∀ β Ω, L β Ω = W.read e β Ω := by
  refine ⟨LinearMap.mk₂ ℂ (W.read e) ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
  · intro β β' Ω
    funext u
    by_cases h : u ∈ W.c.U
    · simp only [Window.read,indicator_of_mem h,map_add,LinearMap.add_apply,smul_add,Pi.add_apply]
    simp only [Window.read,indicator_of_notMem h,Pi.add_apply,zero_add]
  · intro t β Ω
    funext u
    by_cases h : u ∈ W.c.U
    · simp only [Window.read,indicator_of_mem h,map_smul,LinearMap.smul_apply,Pi.smul_apply]
      rw [smul_comm]
    simp only [Window.read,indicator_of_notMem h,Pi.smul_apply,smul_zero]
  · intro β Ω Ω'
    funext u
    by_cases h : u ∈ W.c.U
    · simp only [Window.read,indicator_of_mem h,map_add,smul_add,Pi.add_apply]
    simp only [Window.read,indicator_of_notMem h,Pi.add_apply,zero_add]
  intro t β Ω
  funext u
  by_cases h : u ∈ W.c.U
  · simp only [Window.read,indicator_of_mem h,map_smul,Pi.smul_apply]
    rw [smul_comm]
  simp only [Window.read,indicator_of_notMem h,Pi.smul_apply,smul_zero]

def Integrates (w : Windows d X) (e : BasisAt d j) (L : Pairing n j) : Prop :=
  ∀ β Ω, ContDiff ℝ ∞ β → ContDiff ℝ ∞ Ω →
    L β Ω = ∑ i, ∫ u, (w.W i).read e β Ω u

theorem build_pair (hX : SmoothProj n d X) (w : Windows d X) (e : BasisAt d j) :
    ∃ L : Pairing n j, Integrates w e L := by
  obtain ⟨I,hI⟩ := integral_extension d
  choose A hA using fun i => (w.W i).read_pair e
  let L (i : Fin w.N) : Pairing n j := {
    toFun := fun β => I.comp (A i β)
    map_add' := fun β β' => by rw [map_add,LinearMap.comp_add]
    map_smul' := fun t β => by rw [map_smul,LinearMap.comp_smul]; rfl }
  refine ⟨∑ i, L i,?_⟩
  intro β Ω hβ hΩ
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change I (A i β Ω) = _
  rw [hA]
  exact hI _ (((w.W i).read_test hX e hβ hΩ).integrable ((w.W i).compact_chart hX))

variable {w : Windows d X} {e : BasisAt d j} {L : Pairing n j}

lemma Integrates.pointwise (hl : Integrates w e L)
    (β : AmbientForm (HSpace n) 2) (Ω : AmbientForm (HSpace n) j)
    (hβ : ContDiff ℝ ∞ β) (hΩ : ContDiff ℝ ∞ Ω) (hz : WedgeZero d X β Ω) :
    L β Ω = 0 := by
  rw [hl β Ω hβ hΩ]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hh (u : HChartSpace d) : (w.W i).read e β Ω u = 0 := by
    by_cases h : u ∈ (w.W i).c.U
    · have hv : volAt e (w.W i).c u β Ω = 0 := hz _ _ (w.W i).c.lift u h e
      rw [Window.read,indicator_of_mem h,hv,smul_zero]
    exact indicator_of_notMem h _
  simp_rw [hh,integral_zero]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

variable {w : Windows d X} {e : BasisAt d j} {L : Pairing n j}
  {β : AmbientForm (HSpace n) 2} {Ω : AmbientForm (HSpace n) j}
  {c : Data d X} {K : Set (HChartSpace d)} {f : HChartSpace d → ℂ}

lemma Window.transfer (W : Window d X) (R : Tube X)
    (hoff : ∀ (b : Data d X) (u), u ∈ b.U → b.geom u ∉ c.V → volAt e b u β Ω = 0)
    (hvol : ∀ u ∈ c.U, volAt e c u β Ω = f u)
    (hf : ∀ u ∉ c.U, f u = 0) :
    (∫ u, W.read e β Ω u) = ∫ u, W.w (c.geom u) • f u := by
  have h1 : W.read e β Ω = (overlap W.c c).indicator
      (fun u => W.w (W.c.geom u) • volAt e W.c u β Ω) := by
    funext u
    by_cases h : u ∈ overlap W.c c
    · rw [Window.read,indicator_of_mem h.1,indicator_of_mem h]
    rw [indicator_of_notMem h]
    by_cases hu : u ∈ W.c.U
    · rw [Window.read,indicator_of_mem hu,hoff W.c u hu (fun e => h ⟨hu,e⟩),smul_zero]
    exact indicator_of_notMem hu _
  have h2 : (fun u => W.w (c.geom u) • f u) = (overlap c W.c).indicator
      (fun u => W.w (c.geom u) • volAt e c u β Ω) := by
    funext u
    by_cases h : u ∈ overlap c W.c
    · rw [indicator_of_mem h,hvol u h.1]
    rw [indicator_of_notMem h]
    by_cases hu : u ∈ c.U
    · rw [W.off _ (fun e => h ⟨hu,W.sub e⟩),zero_smul]
    rw [hf u hu,smul_zero]
  rw [h1,h2,integral_indicator (overlap_open W.c c).measurableSet,
    integral_indicator (overlap_open c W.c).measurableSet]
  exact volAt_transfer e c W.c β Ω R W.w

/-- On a single chart the global pairing is just the unweighted integral,
provided the integrand vanishes off that chart and has a smooth,
compactly supported expression in chart coordinates. -/
theorem Integrates.localize (hl : Integrates w e L) (R : Tube X)
    (hβ : ContDiff ℝ ∞ β) (hΩ : ContDiff ℝ ∞ Ω)
    (hoff : ∀ (b : Data d X) (u), u ∈ b.U → b.geom u ∉ c.V → volAt e b u β Ω = 0)
    (hvol : ∀ u ∈ c.U, volAt e c u β Ω = f u)
    (hk : IsCompact K) (hs : K ⊆ c.U) (hf : Test K f) :
    L β Ω = ∫ u, f u := by
  have hz : ∀ u ∉ c.U, f u = 0 := fun _ hu => hf.off _ (mt (@hs _) hu)
  have ht (i : Fin w.N) : Integrable (fun u => (w.W i).w (c.geom u) • f u) := by
    apply Test.integrable hk
    refine Test.of_local hk.isClosed ?_ (fun x hx => by rw [hf.off x hx,smul_zero])
    exact fun _ hu => ((w.W i).smooth.contDiffAt.comp _ (geom_at c (hs hu))).smul hf.smooth.contDiffAt
  have hh (u : HChartSpace d) : (∑ i, (w.W i).w (c.geom u) • f u) = f u := by
    by_cases hu : u ∈ c.U
    · rw [← Finset.sum_smul,(w.total _ (c.geom_mem hu).1).self_of_nhds,one_smul]
    simp [hz u hu]
  rw [hl β Ω hβ hΩ]
  simp_rw [Window.transfer _ R hoff hvol hz]
  rw [← integral_finsetSum _ (fun i _ => ht i)]
  exact integral_congr_ae (Eventually.of_forall hh)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

lemma cutoff [FiniteDimensional ℝ E] {K U : Set E} (hk : IsCompact K)
    (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x ∈ K, f x = 1) ∧
      ∀ x ∉ U, f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  obtain ⟨N,B,ρ,hb,hρ,ho,ht⟩ := partition hk (fun C => C ⊆ U)
    (fun x hx => Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hs hx)))
  refine ⟨fun x => ∑ i, ρ i x, ContDiff.sum fun i _ => hρ i,
    fun x hx => (ht x hx).self_of_nhds,?_⟩
  intro x hx
  have hh : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ B i :=
    eventually_all.mpr fun i => (hb i).1.isClosed.isOpen_compl.eventually_mem
      (show x ∉ B i from fun a => hx ((hb i).2 a))
  exact hh.mono fun y hy => Finset.sum_eq_zero fun i _ => ho i y (hy i)

variable {c : Data d X} {K : Set (HChartSpace d)}

def Lifted (c : Data d X) (η : AmbientForm (HChartSpace d) j)
    (θ : AmbientForm (HSpace n) j) : Prop :=
  ContDiff ℝ ∞ θ ∧ (∀ p ∉ c.V, θ =ᶠ[𝓝 p] (0 : AmbientForm (HSpace n) j)) ∧
    ∀ u ∈ c.U, chartForm c θ u = η u

lemma chart_d {θ : AmbientForm (HSpace n) j} (hθ : ContDiff ℝ ∞ θ)
    {u : HChartSpace d} (hu : u ∈ c.U) :
    chartForm c (extDeriv θ) u = extDeriv (chartForm c θ) u :=
  (extDeriv_pullback (hθ.differentiable (by simp) _)
    (geom_at c hu) (by simp; decide)).symm

lemma d_off {θ : AmbientForm (HSpace n) j} {p : HSpace n}
    (ho : θ =ᶠ[𝓝 p] (0 : AmbientForm (HSpace n) j)) : extDeriv θ p = 0 := by
  rw [ho.extDeriv_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv (fun _ : HSpace n => (0 : Fibre (HSpace n) j)) p v = 0
  rw [extDeriv_apply (differentiableAt_const (0 : Fibre (HSpace n) j))]
  simp

lemma Lifted.derive {η : AmbientForm (HChartSpace d) j} {θ : AmbientForm (HSpace n) j}
    (ht : Lifted c η θ) : Lifted c (extDeriv η) (extDeriv θ) := by
  refine ⟨contDiff_infty.mpr (d_closed (X := X) (d := d) ht.1).1,?_,?_⟩
  · intro p hp
    exact ((ht.2.1 p hp).eventuallyEq_nhds).mono fun q hq => d_off hq
  intro u hu
  rw [chart_d ht.1 hu]
  exact (show chartForm c θ =ᶠ[𝓝 u] η from
    (c.lift.1.eventually_mem hu).mono fun v hv => ht.2.2 v hv).extDeriv_eq

theorem lift_compact (R : Tube X) (hk : IsCompact K) (hs : K ⊆ c.U)
    {η : AmbientForm (HChartSpace d) j} (hη : ∀ u ∈ c.U, ContDiffAt ℝ ∞ η u)
    (ho : ∀ u ∉ K, η u = 0) : ∃ θ, Lifted c η θ := by
  have hj : IsCompact (c.geom '' K) := hk.image_of_continuousOn (fun _ hu =>
    (geom_at c (hs hu)).continuousAt.continuousWithinAt)
  have hi : c.geom '' K ⊆ c.V ∩ R.patch c := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(c.geom_mem (hs hu)).2,R.patch_mem c (c.geom_mem (hs hu))⟩
  obtain ⟨χ,hχ,h1,h0⟩ := cutoff hj (c.openV.inter (R.patch_open c)) hi
  let θ := fun x => χ x • toAmbient R c (η (R.coord c x)) x
  have hz (p) (hp : p ∉ c.V ∩ R.patch c) : θ =ᶠ[𝓝 p] (0 : AmbientForm (HSpace n) j) := by
    filter_upwards [h0 p hp] with x hx
    change χ x = 0 at hx
    apply ContinuousAlternatingMap.ext
    intro v
    change χ x • (toAmbient R c (η (R.coord c x)) x v) = 0
    rw [hx,zero_smul]
  refine ⟨θ,contDiff_iff_contDiffAt.mpr ?_,fun p hp => hz p (fun h => hp h.1),?_⟩
  · intro p
    by_cases hp : p ∈ c.V ∩ R.patch c
    · have hq := R.coord_diff c hp.2
      apply hχ.contDiffAt.smul
      apply fibre_smooth_at
      intro v
      exact eval_at (α := η ∘ (R.coord c)) (v := fun x i => fderiv ℝ (R.coord c) x (v i))
        ((hη _ (R.coord_mem c hp.2).1).comp _ hq)
        (fun i => (hq.fderiv_right (by simp)).clm_apply contDiffAt_const)
    exact contDiffAt_const.congr_of_eventuallyEq (hz p hp)
  intro u hu
  have hh : Function.RightInverse (fderiv ℝ c.geom u) (fderiv ℝ (R.coord c) (c.geom u)) := by
    have hh' := R.coord_split c (c.geom_mem hu)
    rw [show c.coord (c.geom u) = u from c.left _ hu] at hh'
    exact hh'
  apply ContinuousAlternatingMap.ext
  intro v
  change χ (c.geom u) • η (R.coord c (c.geom u))
    (fun i => fderiv ℝ (R.coord c) (c.geom u) (fderiv ℝ c.geom u (v i))) = η u v
  rw [R.coord_geom c hu,show (fun i => fderiv ℝ (R.coord c) (c.geom u)
    (fderiv ℝ c.geom u (v i))) = v from funext fun i => hh (v i)]
  by_cases hv : u ∈ K
  · rw [h1 _ ⟨u,hv,rfl⟩,one_smul]
  simp [ho _ hv]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open Equiv

lemma collapse_left (A : Fibre E 2) (B : Fibre E j) (v : Slots j → E)
    (hz : ∀ w : Fin 2 → E, ∀ i k, w i = v (.inr k) → A w = 0) :
    wedgeAt v A B = A (v ∘ Sum.inl) * B (v ∘ Sum.inr) := by
  classical
  rw [wedgeAt_eq,wedge_eq]
  refine Eq.trans (Finset.sum_eq_single (s := Finset.univ) (f := shTerm A B v)
    (Quotient.mk'' (1 : Perm (Slots j)) : Shuffle j) ?_ (by simp)) ?_
  · intro σ _ h
    induction σ using Quotient.inductionOn' with
    | _ π =>
      have hp : ∃ (i : Fin 2) (k : Fin j), π (.inl i) = .inr k := by
        by_contra hn
        apply h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply, mul_one,inv_mem_iff]
        apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
        rintro _ ⟨i,rfl⟩
        cases he : π (.inl i) with
        | inl a => exact ⟨a,rfl⟩
        | inr b => exact (hn ⟨i,b,he⟩).elim
      obtain ⟨i,k,he⟩ := hp
      rw [term_perm,hz _ i k (congrArg v he),zero_mul,smul_zero]
  rw [term_perm]
  simp [Function.comp_def]

lemma collapse_right (A : Fibre E 2) (B : Fibre E j) (v : Slots j → E)
    (hz : ∀ w : Fin j → E, ∀ i k, w i = v (.inl k) → B w = 0) :
    wedgeAt v A B = A (v ∘ Sum.inl) * B (v ∘ Sum.inr) := by
  classical
  rw [wedgeAt_eq,wedge_eq]
  refine Eq.trans (Finset.sum_eq_single (s := Finset.univ) (f := shTerm A B v)
    (Quotient.mk'' (1 : Perm (Slots j)) : Shuffle j) ?_ (by simp)) ?_
  · intro σ _ h
    induction σ using Quotient.inductionOn' with
    | _ π =>
      have hp : ∃ (i : Fin j) (k : Fin 2), π (.inr i) = .inl k := by
        by_contra hn
        apply h
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply, mul_one,inv_mem_iff]
        apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
        apply (Perm.perm_mapsTo_inl_iff_mapsTo_inr π).mpr
        rintro _ ⟨i,rfl⟩
        cases he : π (.inr i) with
        | inr a => exact ⟨a,rfl⟩
        | inl b => exact (hn ⟨i,b,he⟩).elim
      obtain ⟨i,k,he⟩ := hp
      rw [term_perm,hz _ i k (congrArg v he),mul_zero,smul_zero]
  rw [term_perm]
  simp [Function.comp_def]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] {m : ℕ}

lemma extend_tuple {v : Fin j → E} (hv : LinearIndependent ℝ v)
    (hd : Module.finrank ℝ E = j+m) :
    ∃ b : Module.Basis (Fin j ⊕ Fin m) ℝ E, ∀ i, b (.inl i) = v i := by
  classical
  let D := Module.Basis.sumExtendIndex hv
  let a : Module.Basis (Fin j ⊕ D) ℝ E := Module.Basis.sumExtend hv
  have : Finite (Fin j ⊕ D) := Module.Finite.finite_basis a
  have : Finite D := Finite.of_injective (Sum.inr : D → Fin j ⊕ D) Sum.inr_injective
  let := Fintype.ofFinite D
  have h : Fintype.card D = m := by
    have he := Module.finrank_eq_card_basis a
    rw [hd,Fintype.card_sum,Fintype.card_fin] at he
    omega
  let f : D ≃ Fin m := Fintype.equivFinOfCardEq h
  refine ⟨a.reindex (Equiv.sumCongr (.refl _) f),?_⟩
  intro i
  rw [Module.Basis.reindex_apply]
  change a (.inl i) = v i
  unfold a Module.Basis.sumExtend
  rw [Module.Basis.reindex_apply,Module.Basis.extend_apply_self]
  rfl

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {m k : ℕ}

def topDet (e : Module.Basis (Slots j) ℝ E) (σ : Slots j ≃ Fin m) : Fibre E m where
  toAlternatingMap := (Complex.ofRealCLM.toLinearMap.compAlternatingMap e.det).domDomCongr σ
  cont := by
    change Continuous fun v : Fin m → E => (e.det (v ∘ σ) : ℂ)
    simp_rw [Module.Basis.det_apply]
    exact Complex.continuous_ofReal.comp
      ((e.continuous_toMatrix.comp (continuous_pi (fun i => continuous_apply (σ i)))).matrix_det)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slot_update (v : Fin k → E) (w : Fin m → E) (i : Fin m) (x : E) :
    Fin.append v (Function.update w i x) = Function.update (Fin.append v w) (i.natAdd k) x := by
  funext a
  refine Fin.addCases ?_ ?_ a
  · intro l
    have hn : Fin.castAdd m l ≠ i.natAdd k := by intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Function.update_of_ne hn,Fin.append_left,Fin.append_left]
  intro l
  by_cases he : l = i
  · subst l
    rw [Fin.append_right,Function.update_self,Function.update_self]
  have hn : l.natAdd k ≠ i.natAdd k := fun h => he (Fin.natAdd_injective m k h)
  rw [Fin.append_right,Function.update_of_ne he,Function.update_of_ne hn,Fin.append_right]

def insertVol (ν : Fibre E (k+m)) (v : Fin k → E) : Fibre E m where
  toFun w := ν (Fin.append v w)
  map_update_add' := by
    intro h w i x y
    have he : h = instDecidableEqFin m := Subsingleton.elim _ _
    subst h
    simp only [slot_update,ContinuousAlternatingMap.map_update_add]
  map_update_smul' := by
    intro h w i r x
    have he : h = instDecidableEqFin m := Subsingleton.elim _ _
    subst h
    simp only [slot_update,ContinuousAlternatingMap.map_update_smul]
  cont := by
    refine ν.cont.comp (f := fun w => Fin.append v w) (continuous_pi ?_)
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro l
      simp only [Fin.append_left]
      exact continuous_const
    intro l
    simp only [Fin.append_right]
    exact continuous_apply l
  map_eq_zero_of_eq' := by
    intro w i l he hn
    apply ν.map_eq_zero_of_eq _ (i := i.natAdd k) (j := l.natAdd k)
    · rwa [Fin.append_right,Fin.append_right]
    exact fun h => hn (Fin.natAdd_injective m k h)

lemma insertVol_apply (ν : Fibre E (k+m)) (v : Fin k → E) (w : Fin m → E) :
    insertVol ν v w = ν (Fin.append v w) := rfl

lemma insertVol_duplicate (ν : Fibre E (k+m)) (v : Fin k → E) (w : Fin m → E)
    {i : Fin m} {a : Fin k} (h : w i = v a) : insertVol ν v w = 0 := by
  rw [insertVol_apply]
  apply ν.map_eq_zero_of_eq _ (i := i.natAdd k) (j := a.castAdd m)
  · rwa [Fin.append_right,Fin.append_left]
  intro e
  have := congrArg Fin.val e
  simp at this
  omega

lemma insertVol_dep (ν : Fibre E (k+m)) {v : Fin k → E} (h : ¬LinearIndependent ℝ v) :
    insertVol ν v = 0 := by
  apply ContinuousAlternatingMap.ext
  intro w
  apply ν.toAlternatingMap.map_linearDependent
  intro hl
  apply h
  simpa [Function.comp_def] using hl.comp (Fin.castAdd m) (Fin.castAdd_injective k m)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (e : Module.Basis (Slots j) ℝ E)

def firstDet : Fibre E (j+2) :=
  topDet e ((Equiv.sumComm (Fin 2) (Fin j)).trans finSumFinEquiv)

def lastDet : Fibre E (2+j) := topDet e finSumFinEquiv

lemma firstDet_eval (b : Slots j → E) :
    insertVol (firstDet e) (b ∘ Sum.inr) (b ∘ Sum.inl) = (e.det b : ℂ) := by
  let σ := (Equiv.sumComm (Fin 2) (Fin j)).trans finSumFinEquiv
  change (e.det (Fin.append (b ∘ Sum.inr) (b ∘ Sum.inl) ∘ σ) : ℂ) = _
  have h : Fin.append (b ∘ Sum.inr) (b ∘ Sum.inl) ∘ σ = b := by
    funext i
    cases i <;> simp [σ,Function.comp_def]
  rw [h]

lemma lastDet_eval (b : Slots j → E) :
    insertVol (lastDet e) (b ∘ Sum.inl) (b ∘ Sum.inr) = (e.det b : ℂ) := by
  change (e.det (Fin.append (b ∘ Sum.inl) (b ∘ Sum.inr) ∘ finSumFinEquiv) : ℂ) = _
  have h : Fin.append (b ∘ Sum.inl) (b ∘ Sum.inr) ∘ finSumFinEquiv = b := by
    funext i
    cases i <;> simp [Function.comp_def]
  rw [h]

lemma cancel_b (A : Fibre E 2) (B : Fibre E j) (b : Module.Basis (Slots j) ℝ E)
    (a : ℂ) (h : wedgeAt b A B = (e.det b : ℂ) * a) :
    wedgeAt e A B = a := by
  have he : (e.det b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (e.isUnit_det b).ne_zero
  apply mul_left_cancel₀ he
  rw [wedgeAt_eq,← real_scale e (wedge A B) b]
  exact h

variable [FiniteDimensional ℝ E]

lemma read_first (v : Fin j → E) (B : Fibre E j) :
    wedgeAt e (insertVol (firstDet e) v) B = B v := by
  by_cases hv : LinearIndependent ℝ v
  · have hd : Module.finrank ℝ E = j+2 := by
      rw [Module.finrank_eq_card_basis e]
      simp [Slots,Nat.add_comm]
    obtain ⟨a,ha⟩ := extend_tuple hv hd
    let b := a.reindex (Equiv.sumComm _ _)
    have h : (b ∘ Sum.inr) = v := by
      funext i
      exact (Module.Basis.reindex_apply _ _ _).trans (ha i)
    rw [← h]
    apply cancel_b e _ _ b
    rw [collapse_left,firstDet_eval]
    exact fun w i k hw => insertVol_duplicate _ _ _ (i := i) (a := k) hw
  rw [insertVol_dep _ hv,map_zero,LinearMap.zero_apply]
  exact (B.toAlternatingMap.map_linearDependent _ hv).symm

lemma read_last (v : Fin 2 → E) (A : Fibre E 2) :
    wedgeAt e A (insertVol (lastDet e) v) = A v := by
  by_cases hv : LinearIndependent ℝ v
  · have hd : Module.finrank ℝ E = 2+j := by
      rw [Module.finrank_eq_card_basis e]
      simp [Slots]
    obtain ⟨b,ha⟩ := extend_tuple hv hd
    have h : (b ∘ Sum.inl) = v := funext ha
    rw [← h]
    apply cancel_b e _ _ b
    rw [collapse_right,lastDet_eval,mul_comm]
    exact fun w i k hw => insertVol_duplicate _ _ _ (i := i) (a := k) hw
  rw [insertVol_dep _ hv,map_zero]
  exact (A.toAlternatingMap.map_linearDependent _ hv).symm

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas
variable {w : Windows d X} {e : BasisAt d j} {L : Pairing n j}
  {c : Data d X} {β : AmbientForm (HSpace n) 2} {Ω : AmbientForm (HSpace n) j}

lemma volume_eq (e : BasisAt d j) (c : Data d X) (u : HChartSpace d)
    (β : AmbientForm (HSpace n) 2) (Ω : AmbientForm (HSpace n) j) :
    volAt e c u β Ω = wedgeAt e (chartForm c β u) (chartForm c Ω u) := rfl

lemma chart_zero {u : HChartSpace d} (hz : Ω (c.geom u) = 0) : chartForm c Ω u = 0 := by
  unfold chartForm
  rw [hz]
  rfl

lemma volAt_left_zero {u : HChartSpace d} (hz : β (c.geom u) = 0) :
    volAt e c u β Ω = 0 := by rw [volume_eq,chart_zero hz,map_zero,LinearMap.zero_apply]

lemma volAt_right_zero {u : HChartSpace d} (hz : Ω (c.geom u) = 0) :
    volAt e c u β Ω = 0 := by rw [volume_eq,chart_zero hz,map_zero]

lemma complex_zero_smul (a : Fibre E j) : (0:ℂ) • a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (0:ℂ) • a v = 0
  rw [zero_smul]

theorem Integrates.reads (hl : Integrates w e L) (R : Tube X) : ChartReads d X L := by
  intro c K hk hs f hf v
  let η : AmbientForm (HChartSpace d) 2 := fun u => f u • insertVol (firstDet e) v
  obtain ⟨β,hβ⟩ := lift_compact R hk hs (η := η)
    (fun _ _ => hf.smooth.contDiffAt.smul contDiffAt_const)
    (fun x hx => by rw [show η x = f x • _ from rfl,hf.off _ hx,complex_zero_smul])
  refine ⟨β,hβ.1,?_⟩
  intro Ω hΩ
  refine hl.localize R hβ.1 hΩ ?_ ?_ hk hs
    (hf.mul_on hk.isClosed (fun _ hu => chart_value c hΩ v (hs hu)))
  · exact fun _ _ _ h => volAt_left_zero (hβ.2.1 _ h).self_of_nhds
  intro u hu
  rw [volume_eq,hβ.2.2 u hu]
  unfold η
  rw [map_smul,LinearMap.smul_apply,read_first,smul_eq_mul]

/-- The density clause for exactly the pairing satisfying Integrates.pointwise. -/
theorem Integrates.densities (hl : Integrates w e L) (hX : SmoothProj n d X)
    (R : Tube X) (hr : ∀ y ∈ R.collar, R.Regular d y)
    (D : Field n j) (hd : Admissible d R D) :
    ∃ β, ContDiff ℝ ∞ β ∧ ∀ Ω, ContDiff ℝ ∞ Ω →
      L β Ω = ∫ y, D y (Ω (R.r y)) :=
  (hl.reads R).push hX R hr D hd

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {k m : ℕ}

/-- Moving the split between the two argument blocks leaves their
total order unchanged. -/
def splitShift (k m : ℕ) : Fin (k+(m+1)) ≃ Fin (k+1+m) :=
  finCongr (by omega)

def reshuffle (ν : Fibre E (k+(m+1))) : Fibre E (k+1+m) where
  toAlternatingMap := ν.toAlternatingMap.domDomCongr (splitShift k m)
  cont := by
    change Continuous fun z : Fin (k+1+m) → E => ν (z ∘ splitShift k m)
    exact ν.cont.comp (continuous_pi (fun i => continuous_apply (splitShift k m i)))

lemma shift_value (i : Fin (k+(m+1))) : (splitShift k m i).val = i.val := rfl

lemma above_index {s : ℕ} (p : Fin (s+1)) (i : Fin s) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  rename_i h
  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma omit_early (v : Fin (k+1) → E) (w : Fin (m+1) → E) (i : Fin (k+1)) :
    ((i.castAdd (m+1)).removeNth (Fin.append (m := k+1) (n := m+1) v w)) ∘ splitShift k m =
      Fin.append (m := k) (n := m+1) (i.removeNth v) w := by
  funext t
  change Fin.append (m := k+1) (n := m+1) v w ((i.castAdd (m+1)).succAbove (splitShift k m t)) = _
  refine Fin.addCases ?_ ?_ t
  · intro a
    have e : (i.castAdd (m+1)).succAbove (splitShift k m (a.castAdd (m+1))) =
        (i.succAbove a).castAdd (m+1) := by
      apply Fin.ext
      simp only [above_index,shift_value,Fin.val_castAdd]
      rfl
    rw [e,Fin.append_left,Fin.append_left]
    rfl
  intro a
  have e : (i.castAdd (m+1)).succAbove (splitShift k m (a.natAdd k)) =
      a.natAdd (k+1) := by
    apply Fin.ext
    simp only [above_index,shift_value,Fin.val_castAdd,Fin.val_natAdd]
    change (if k + a.val < i.val then k + a.val else k + a.val + 1) = k + 1 + a.val
    rw [if_neg (by omega)]
    omega
  rw [e,Fin.append_right,Fin.append_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma omit_late (v : Fin (k+1) → E) (w : Fin (m+1) → E) (i : Fin (m+1)) :
    (i.natAdd (k+1)).removeNth (Fin.append (m := k+1) (n := m+1) v w) = Fin.append (m := k+1) (n := m) v (i.removeNth w) := by
  funext t
  change Fin.append (m := k+1) (n := m+1) v w ((i.natAdd (k+1)).succAbove t) = _
  refine Fin.addCases ?_ ?_ t
  · intro a
    have e : (i.natAdd (k+1)).succAbove (a.castAdd m) = a.castAdd (m+1) := by
      apply Fin.ext
      simp only [above_index,Fin.val_castAdd,Fin.val_natAdd]
      split <;> omega
    rw [e,Fin.append_left,Fin.append_left]
  intro a
  have e : (i.natAdd (k+1)).succAbove (a.natAdd (k+1)) =
      (i.succAbove a).natAdd (k+1) := by
    apply Fin.ext
    simp only [above_index,Fin.val_natAdd]
    split <;> split <;> omega
  rw [e,Fin.append_right,Fin.append_right]
  rfl

lemma drop_early (ν : Fibre E (k+(m+1))) (v : Fin (k+1) → E) (w : Fin (m+1) → E)
    (i : Fin (k+1)) :
    reshuffle ν ((i.castAdd (m+1)).removeNth (Fin.append (m := k+1) (n := m+1) v w)) =
      insertVol ν (i.removeNth v) w := by
  change ν (((i.castAdd (m+1)).removeNth (Fin.append (m := k+1) (n := m+1) v w)) ∘ splitShift k m) = _
  rw [omit_early]
  rfl

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {k m : ℕ} {f : E → ℂ} {x : E}

lemma d_scalar (hf : DifferentiableAt ℝ f x) (A : Fibre E m) (v : Fin (m+1) → E) :
    extDeriv (fun y => f y • A) x v =
      ∑ i, ((-1 : ℂ)^i.val * fderiv ℝ f x (v i)) * A (i.removeNth v) := by
  rw [extDeriv_apply («ω» := fun y => f y • A) (hf.smul (differentiableAt_const A))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    fderiv_mul_const hf,_root_.smul_apply,zsmul_eq_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one]
  ring

lemma d_apply {A : AmbientForm E k} (ha : DifferentiableAt ℝ A x) (v : Fin (k+1) → E) :
    extDeriv A x v =
      ∑ i, (-1 : ℂ)^i.val * fderiv ℝ (fun y => A y (i.removeNth v)) x (v i) := by
  rw [extDeriv_apply ha]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

variable [FiniteDimensional ℝ E]

lemma degree_bound (N : ℕ) (hN : Module.finrank ℝ E = N)
    (A : Fibre E (N+1)) (z : Fin (N+1) → E) : A z = 0 := by
  apply A.toAlternatingMap.map_linearDependent
  intro h
  have hi := h.fintype_card_le_finrank
  rw [Fintype.card_fin,hN] at hi
  omega

/-- Differentiating a scalar times a contraction of the volume form.
The identity comes from the alternating tensor in one degree above
the dimension. -/
theorem cofactor (hd : Module.finrank ℝ E = k+1+m)
    (ν : Fibre E (k+(m+1))) (v : Fin (k+1) → E) (hf : DifferentiableAt ℝ f x) :
    ((-1:ℂ)^k) • extDeriv (fun y => f y • insertVol (reshuffle ν) v) x =
      ∑ i : Fin (k+1), (((-1:ℂ)^i.val) * fderiv ℝ f x (v i)) • insertVol ν (i.removeNth v) := by
  apply ContinuousAlternatingMap.ext
  intro w
  have he := degree_bound _ hd (extDeriv (fun y => f y • reshuffle ν) x)
    (Fin.append (m := k+1) (n := m+1) v w)
  have add_fin (z : Fin (k+1+m+1) → ℂ) :
      ∑ i, z i = (∑ i : Fin (k+1), z (i.castAdd (m+1))) +
        ∑ i : Fin (m+1), z (i.natAdd (k+1)) := Fin.sum_univ_add (a := k+1) (b := m+1) z
  rw [d_scalar hf,add_fin] at he
  simp only [Fin.val_castAdd,Fin.append_left,drop_early,Fin.append_right,Fin.val_natAdd,
    omit_late] at he
  rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,d_scalar hf]
  rw [ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left he).symm
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [insertVol_apply,pow_add,pow_succ]
  ring

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : Set E} {f g : E → ℂ}

lemma Test.support (hf : Test K f) (hk : IsClosed K) : tsupport f ⊆ K := by
  apply closure_minimal _ hk
  exact fun x hx => by_contra fun he => hx (hf.off x he)

lemma Test.fd (hf : Test K f) (hk : IsClosed K) (v : E) :
    Test K (fun x => fderiv ℝ f x v) := by
  refine ⟨(hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro x hx
  have ho : x ∉ tsupport (fun y => fderiv ℝ f y v) :=
    fun hh => hx (hf.support hk (tsupport_fderiv_apply_subset ℝ v hh))
  have he := image_eq_zero_of_notMem_tsupport ho
  exact he

lemma Test.row (hf : Test K f) (hk : IsClosed K) (v : E)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (a : ℂ) :
    Test K (fun x => (a * fderiv ℝ f x v) * g x) := by
  have ht := (hf.fd hk v).mul_on hk hg
  simp_rw [mul_assoc]
  exact ⟨contDiff_const.mul ht.smooth,fun x hx => by
    rw [show fderiv ℝ f x v * g x = 0 from ht.off x hx,mul_zero]⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

lemma Test.row_parts (hf : Test K f) (hk : IsCompact K) (v : E)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (a : ℂ) :
    (∫ x, (a * fderiv ℝ f x v) * g x ∂μ) = -∫ x, f x * (a * fderiv ℝ g x v) ∂μ := by
  have hs : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport f) (hf.support hk.isClosed)
  have h := OfAnalytic.ibp (μ := μ) v hf.smooth hs fun x hx => hg x (hf.support hk.isClosed hx)
  simp_rw [mul_assoc,mul_left_comm (f _) a]
  rw [integral_const_mul,h,mul_neg,integral_const_mul]

lemma test_point {U : Set E} (hu : IsOpen U) {t : E → ℂ} (ht : ContinuousOn t U)
    (hvan : ∀ (K : Set E), IsCompact K → K ⊆ U → ∀ f, Test K f → (∫ x, f x * t x ∂μ) = 0)
    {x : E} (hx : x ∈ U) : t x = 0 := by
  have hh (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
      (∫ y, g y • t y ∂μ) = 0 := by
    simp_rw [Complex.real_smul]
    exact hvan _ hc hs (fun y => (g y : ℂ))
      ⟨Complex.ofRealCLM.contDiff.comp hg,fun _ hy => by
        rw [image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero]⟩
  have he : t =ᵐ[μ.restrict U] (fun _ => 0) := (ae_restrict_iff' hu.measurableSet).mpr
    (hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (ht.locallyIntegrableOn (μ := μ) hu.measurableSet) hh)
  exact Measure.eqOn_open_of_ae_eq he hu ht continuousOn_const hx

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {K : Set E} {f : E → ℂ} {A : AmbientForm E j}

def derivRow (f : E → ℂ) (A : AmbientForm E j) (v : Fin (j+1) → E) (x : E) :=
  ∑ i, ((-1 : ℂ)^i.val * fderiv ℝ f x (v i)) * A x (i.removeNth v)

lemma coeff_at {x : E} (h : ContDiffAt ℝ ∞ A x) (v : Fin j → E) :
    ContDiffAt ℝ ∞ (fun y => A y v) x :=
  (ContinuousAlternatingMap.apply ℝ E ℂ v).contDiff.contDiffAt.comp _ h

lemma Test.derivRow_test (hf : Test K f) (hk : IsClosed K)
    (ha : ∀ x ∈ K, ContDiffAt ℝ ∞ A x) (v : Fin (j+1) → E) : Test K (derivRow f A v) := by
  have hr (i : Fin (j+1)) := hf.row hk (v i) (g := fun x => A x (i.removeNth v))
    (fun x hx => coeff_at (ha x hx) _) ((-1 : ℂ)^i.val)
  exact ⟨ContDiff.sum fun i _ => (hr i).smooth,
    fun x hx => Finset.sum_eq_zero fun i _ => (hr i).off x hx⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

theorem Test.parts (hf : Test K f) (hk : IsCompact K) (ha : ∀ x ∈ K, ContDiffAt ℝ ∞ A x)
    (v : Fin (j+1) → E) :
    (∫ x, derivRow f A v x ∂μ) = -∫ x, f x * extDeriv A x v ∂μ := by
  let g (i : Fin (j+1)) (x : E) := A x (i.removeNth v)
  have hg (i) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (g i) x := coeff_at (ha x hx) _
  have h2 (i : Fin (j+1)) :
      Integrable (fun x => f x * ((-1 : ℂ)^i.val * fderiv ℝ (g i) x (v i))) μ := by
    apply Test.integrable hk
    exact hf.mul_on hk.isClosed fun x hx => contDiffAt_const.mul
      (((hg i x hx).fderiv_right (by simp)).clm_apply contDiffAt_const)
  have he (x : E) : f x * extDeriv A x v =
      ∑ i, f x * ((-1 : ℂ)^i.val * fderiv ℝ (g i) x (v i)) := by
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ K
    · rw [d_apply ((ha x hx).differentiableAt (by simp))]
    rw [hf.off _ hx,zero_mul,zero_mul]
  unfold derivRow
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    (hf.row hk.isClosed (v i) (hg i) ((-1 : ℂ)^i.val)).integrable hk),
    integral_finsetSum _ (fun i _ => h2 i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hf.row_parts hk (v i) (hg i) _

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

lemma chart_smooth {c : Data d X} {u : HChartSpace d} (hu : u ∈ c.U)
    {A : AmbientForm (HSpace n) j} (ha : ContDiff ℝ ∞ A) :
    ContDiffAt ℝ ∞ (chartForm c A) u :=
  fibre_smooth_at (fun v => chart_value c ha v hu)

variable {w : Windows d X} {e : BasisAt d (j+1)} {L : Pairing n (j+1)}
  {c : Data d X} {β : AmbientForm (HSpace n) 2} {Ω : AmbientForm (HSpace n) (j+1)}
  {K : Set (HChartSpace d)} {f : HChartSpace d → ℂ}

lemma basis_dim (e : BasisAt d (j+1)) : Module.finrank ℝ (HChartSpace d) = 2+1+j := by
  rw [Module.finrank_eq_card_basis e]
  simp only [Slots,Fintype.card_sum,Fintype.card_fin]
  omega

theorem Integrates.right_test (hl : Integrates w e L) (R : Tube X) (hβ : ContDiff ℝ ∞ β)
    (hk : IsCompact K) (hs : K ⊆ c.U) (hf : Test K f) (v : Fin (2+1) → HChartSpace d) :
    ∃ ξ : AmbientForm (HSpace n) j, ContDiff ℝ ∞ ξ ∧
      L β (extDeriv ξ) = - ∫ u, f u * extDeriv (chartForm c β) u v := by
  let B := insertVol (reshuffle (k := 2) (m := j) (lastDet e)) v
  have ho : ∀ u ∉ K, f u • B = 0 := fun u hu => by rw [hf.off u hu,complex_zero_smul]
  obtain ⟨ξ,hξ⟩ := lift_compact R hk hs (η := fun u => f u • B)
    (fun u _ => hf.smooth.contDiffAt.smul contDiffAt_const) ho
  have hd := hξ.derive
  have ha : ∀ u ∈ K, ContDiffAt ℝ ∞ (chartForm c β) u := fun _ hu => chart_smooth (hs hu) hβ
  refine ⟨ξ,hξ.1,Eq.trans ?_ (hf.parts hk ha v)⟩
  refine hl.localize R hβ hd.1 ?_ ?_ hk hs (hf.derivRow_test hk.isClosed ha v)
  · exact fun _ _ _ h => volAt_right_zero (hd.2.1 _ h).self_of_nhds
  intro u hu
  rw [volume_eq,hd.2.2 _ hu]
  have he := cofactor (k := 2) (m := j) (basis_dim e) (lastDet e) v
    (hf.smooth.differentiable (by simp) u)
  rw [neg_one_sq,one_smul] at he
  unfold B
  rw [he,map_sum]
  unfold derivRow
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,read_last,smul_eq_mul]

theorem Integrates.closed_chart (hl : Integrates w e L) (R : Tube X)
    (hβ : ContDiff ℝ ∞ β) (hz : ∀ ξ : AmbientForm (HSpace n) j, ContDiff ℝ ∞ ξ →
      L β (extDeriv ξ) = 0) (b : Data d X) {u : HChartSpace d} (hu : u ∈ b.U)
    (v : Fin (2+1) → HChartSpace d) :
    chartForm b (extDeriv β) u v = 0 := by
  have hb := contDiff_infty.mpr (d_closed (X := X) (d := d) hβ).1
  apply test_point (μ := volume) (t := fun x => chartForm b (extDeriv β) x v)
    b.lift.1 (fun _ hx => (chart_value b hb v hx).continuousAt.continuousWithinAt) _ hu
  intro K hk hs f hf
  obtain ⟨ξ,hξ,he⟩ := hl.right_test R hβ hk hs hf v
  rw [hz ξ hξ,eq_comm,neg_eq_zero] at he
  refine Eq.trans ?_ he
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ K
  · rw [chart_d hβ (hs hx)]
  rw [hf.off x hx,zero_mul,zero_mul]

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

/-- Pointwise tests on genuine charts also apply to arbitrary lifts,
including those whose derivative has nontrivial kernel. -/
theorem chart_to_lifts (hX : SmoothProj n d X) (R : Tube X)
    {η : AmbientForm (HSpace n) j}
    (he : ∀ (c : Data d X) u, u ∈ c.U → ∀ v, chartForm c η u v = 0)
    {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
    (hg : HolLiftInto X U g) (u) (hu : u ∈ U) (v : Fin j → HChartSpace d) :
    η (projPt (g u)) (fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)) = 0 := by
  let p := projPt (g u)
  let a := fun i => fderiv ℝ (fun t => projPt (g t)) u (v i)
  have hp : p ∈ X := (hg.2.2 _ hu).2
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX ⟨p,hp⟩
  have hv : p ∈ c.V := by
    have h := c.base_mem
    rw [hc] at h
    exact h
  have hm := R.patch_mem c ⟨hp,hv⟩
  obtain ⟨hs,eq⟩ := R.coord_mem c hm
  have hr := patch_round R c hm
  rw [R.fixed p hp] at eq hr
  have hv' := he c _ hs (fun i => fderiv ℝ (R.coord c) p (a i))
  change η (c.geom (R.coord c p))
    (((fderiv ℝ c.geom (R.coord c p)).comp (fderiv ℝ (R.coord c) p)) ∘ a) = 0 at hv'
  have hz : fderiv ℝ R.r p ∘ a = a :=
    funext fun i => retract_D R.smooth R.fixed hg hu (v i)
  rw [eq,hr,hz] at hv'
  exact hv'

theorem Integrates.weak {w : Windows d X} {e : BasisAt d (j+1)} {L : Pairing n (j+1)}
    (hl : Integrates w e L) (hX : SmoothProj n d X) (R : Tube X)
    (β : AmbientForm (HSpace n) 2) (hβ : ContDiff ℝ ∞ β)
    (hz : ∀ ξ : AmbientForm (HSpace n) j, ContDiff ℝ ∞ ξ → L β (extDeriv ξ) = 0) :
    Closed d X β :=
  ⟨contDiff_infty.mp hβ, fun _ _ hg u hu v => chart_to_lifts hX R (η := extDeriv β)
    (fun c _ hc => hl.closed_chart R hβ hz c hc) hg u hu v⟩

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (e : Module.Basis (Slots j) ℝ E)

def flatBase : Fin (j+2) → E :=
  e ∘ ((Equiv.sumComm (Fin 2) (Fin j)).trans finSumFinEquiv).symm

def oneVolume := reshuffle (k := j) (m := 1) (firstDet e)

lemma flat_eval (w : Fin 0 → E) :
    insertVol (reshuffle (k := j+1) (m := 0) (oneVolume e)) (flatBase e) w = 1 := by
  let σ : Slots j ≃ Fin (j+2) := (Equiv.sumComm (Fin 2) (Fin j)).trans finSumFinEquiv
  have ha : Fin.append (m := j+2) (n := 0) (flatBase e) w = flatBase e := by
    funext i
    exact Fin.append_left (flatBase e) w i
  rw [insertVol_apply,ha]
  change (e.det (flatBase e ∘ σ) : ℂ) = 1
  have he : flatBase e ∘ σ = e := funext fun i => congrArg e (σ.symm_apply_apply i)
  rw [he,e.det_self,Complex.ofReal_one]

variable [FiniteDimensional ℝ E]

lemma one_frame (A : Fibre E 1) :
    A = ∑ i : Fin (j+2),
      (((-1 : ℂ)^(j+1))⁻¹ * ((-1 : ℂ)^i.val * A (fun _ => flatBase e i))) •
        insertVol (oneVolume e) (i.removeNth (flatBase e)) := by
  let F : E →L[ℝ] ℂ := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).symm A
  have hd : Module.finrank ℝ E = j+1+1+0 := by
    rw [Module.finrank_eq_card_basis e]
    simp only [Slots,Fintype.card_sum,Fintype.card_fin]
    omega
  have hf := F.differentiableAt (x := (0 : E))
  have he := cofactor (k := j+1) (m := 0) hd (oneVolume e) (flatBase e) hf
  have eq : extDeriv (fun y => F y •
      insertVol (reshuffle (k := j+1) (m := 0) (oneVolume e)) (flatBase e)) 0 = A := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [d_scalar hf,Fin.sum_univ_succ,flat_eval,F.fderiv]
    have hv : (fun _ : Fin 1 => v 0) = v := by funext i; exact congrArg v (by omega)
    simp only [Fin.val_zero,pow_zero,one_mul,mul_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    exact congrArg A hv
  rw [eq,F.fderiv] at he
  conv => lhs; rw [← inv_smul_smul₀ (pow_ne_zero (j+1) (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))) A,he,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  rfl

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

variable {K U : Set E} {η : AmbientForm E 1}

lemma one_expansion (e : Module.Basis (Slots j) ℝ E) (hk : IsClosed K) (hu : IsOpen U)
    (hs : K ⊆ U) (hη : ∀ u ∈ U, ContDiffAt ℝ ∞ η u)
    (ho : ∀ u ∈ U, u ∉ K → η u = 0) :
    ∃ (v : Fin (j+2) → Fin (j+1) → E) (f : Fin (j+2) → E → ℂ), (∀ i, Test K (f i)) ∧
      ∀ u ∈ U, η u = ∑ i, f i u • insertVol (oneVolume e) (v i) := by
  let : FiniteDimensional ℝ E := Module.Finite.of_basis e
  let a (i : Fin (j+2)) (x : E) :=
    ((-1 : ℂ)^(j+1))⁻¹ * ((-1 : ℂ)^i.val * η x (fun _ => flatBase e i))
  let f (i : Fin (j+2)) := U.indicator (a i)
  refine ⟨fun i => i.removeNth (flatBase e),f,?_,?_⟩
  · intro i
    apply Test.of_local hk
    · intro u hu'
      have ha : ContDiffAt ℝ ∞ (a i) u :=
        contDiffAt_const.mul (contDiffAt_const.mul (coeff_at (hη u (hs hu')) _))
      exact ha.congr_of_eventuallyEq ((hu.eventually_mem (hs hu')).mono
        fun _ hx => indicator_of_mem hx _)
    intro u ho'
    by_cases hx : u ∈ U
    · rw [show f i u = a i u from indicator_of_mem hx _]
      unfold a
      rw [ho u hx ho',show (0 : Fibre E 1) (fun _ => flatBase e i) = 0 from rfl,mul_zero,mul_zero]
    exact indicator_of_notMem hx _
  intro u hu'
  refine (one_frame e (η u)).trans ?_
  exact Finset.sum_congr rfl fun i _ => by rw [show f i u = a i u from indicator_of_mem hu' _]

lemma sum_d {ι : Type} [Fintype ι] {H : ι → AmbientForm E j} (h : ∀ i, ContDiff ℝ ∞ (H i))
    (x : E) : extDeriv (fun y => ∑ i, H i y) x = ∑ i, extDeriv (H i) x := by
  open ContinuousAlternatingMap in
  simp only [extDeriv,fderiv_fun_sum (fun i _ => (h i).differentiable (by simp) x),
    ← alternatizeUncurryFinCLM_apply,_root_.map_sum]

lemma one_d (e : Module.Basis (Slots j) ℝ E) (hk : IsClosed K) (hu : IsOpen U)
    (hs : K ⊆ U) (hη : ∀ u ∈ U, ContDiffAt ℝ ∞ η u)
    (ho : ∀ u ∈ U, u ∉ K → η u = 0) :
    ∃ (v : Fin (j+2) → Fin (j+1) → E) (f : Fin (j+2) → E → ℂ), (∀ i, Test K (f i)) ∧
      ∀ u ∈ U, extDeriv η u =
        ∑ i, extDeriv (fun x => f i x • insertVol (oneVolume e) (v i)) u := by
  obtain ⟨v,f,hf,he⟩ := one_expansion e hk hu hs hη ho
  refine ⟨v,f,hf,?_⟩
  intro u h
  have eq : η =ᶠ[𝓝 u] fun x => ∑ i, f i x • insertVol (oneVolume e) (v i) :=
    (hu.eventually_mem h).mono fun x hx => he x hx
  rw [eq.extDeriv_eq]
  exact sum_d (H := fun i x => f i x • insertVol (oneVolume e) (v i))
    (fun i => (hf i).smooth.smul contDiff_const) u

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

lemma sign_even (dim : 2+j=2*d) : (-1 : ℂ)^j = 1 := by
  have he : j = 2*(d-1) := by omega
  rw [he,pow_mul,neg_one_sq,one_pow]

lemma left_deriv (e : BasisAt d j)
    {f : HChartSpace d → ℂ} (hf : ContDiff ℝ ∞ f)
    (v : Fin (j+1) → HChartSpace d) (A : AmbientForm (HChartSpace d) j)
    (x : HChartSpace d) :
    wedgeAt e (extDeriv (fun u => f u • insertVol (oneVolume e) v) x) (A x) =
      derivRow f A v x := by
  have hd : Module.finrank ℝ (HChartSpace d) = j+1+1 := by
    rw [Module.finrank_eq_card_basis e]
    simp only [Slots,Fintype.card_sum,Fintype.card_fin]
    omega
  have dm : 2+j=2*d := by
    unfold HChartSpace at hd
    rw [Module.finrank_pi_fintype] at hd
    simp [Complex.finrank_real_complex] at hd
    omega
  have he := cofactor (k := j) (m := 1) hd (firstDet e) v (hf.differentiable (by simp) x)
  rw [sign_even dm,one_smul] at he
  unfold oneVolume
  rw [he,map_sum,LinearMap.sum_apply]
  unfold derivRow
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,LinearMap.smul_apply,read_first,smul_eq_mul]

variable {w : Windows d X} {e : BasisAt d j} {L : Pairing n j} {c : Data d X}
  {Ω : AmbientForm (HSpace n) j} {K : Set (HChartSpace d)} {f : HChartSpace d → ℂ}

lemma derivRow_vanish (hk : IsCompact K) (hs : K ⊆ c.U) (hΩ : Closed d X Ω)
    (hf : Test K f) (v : Fin (j+1) → HChartSpace d) :
    (∫ u, derivRow f (chartForm c Ω) v u) = 0 := by
  have ha := contDiff_infty.mpr hΩ.1
  have hh : ∀ u ∈ K, ContDiffAt ℝ ∞ (chartForm c Ω) u := fun _ hu => chart_smooth (hs hu) ha
  rw [hf.parts hk hh v]
  have he (x) : f x * extDeriv (chartForm c Ω) x v = 0 := by
    by_cases hx : x ∈ K
    · rw [← chart_d ha (hs hx),show chartForm c (extDeriv Ω) x v = 0 from
        hΩ.2 _ _ c.lift x (hs hx) v,mul_zero]
    rw [hf.off x hx,zero_mul]
  simp_rw [he,integral_zero,neg_zero]

lemma Integrates.local_stokes (hl : Integrates w e L) (R : Tube X)
    (hΩ : Closed d X Ω) {θ : AmbientForm (HSpace n) 1} (hθ : ContDiff ℝ ∞ θ)
    (hoff : ∀ p ∉ c.V, θ =ᶠ[𝓝 p] 0) (hk : IsCompact K) (hs : K ⊆ c.U)
    (ho : ∀ u ∈ c.U, u ∉ K → chartForm c θ u = 0) : L (extDeriv θ) Ω = 0 := by
  obtain ⟨v,f,hf,he⟩ := one_d e hk.isClosed c.lift.1 hs
    (fun _ hu => chart_smooth hu hθ) ho
  have ha := contDiff_infty.mpr hΩ.1
  have hh : ∀ u ∈ K, ContDiffAt ℝ ∞ (chartForm c Ω) u := fun _ hu => chart_smooth (hs hu) ha
  let a (i : Fin (j+2)) := derivRow (f i) (chartForm c Ω) (v i)
  have ht (i) : Test K (a i) := (hf i).derivRow_test hk.isClosed hh (v i)
  have hsum : Test K (fun u => ∑ i, a i u) :=
    ⟨ContDiff.sum fun i _ => (ht i).smooth,fun u hu => Finset.sum_eq_zero fun i _ => (ht i).off u hu⟩
  have hd := contDiff_infty.mpr (d_closed (X := X) (d := d) hθ).1
  refine Eq.trans (hl.localize R hd ha ?_ ?_ hk hs hsum) ?_
  · exact fun _ _ _ h => volAt_left_zero (d_off (hoff _ h))
  · intro x hx
    rw [volume_eq,chart_d hθ hx,he x hx,map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => left_deriv e (hf i).smooth (v i) (chartForm c Ω) x
  rw [integral_finsetSum _ fun i _ => (ht i).integrable hk]
  exact Finset.sum_eq_zero fun i _ => derivRow_vanish hk hs hΩ (hf i) (v i)

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.SmoothAS
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
variable {n d j : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open W863ProjectiveAtlas

variable {w : Windows d X} {e : BasisAt d j} {L : Pairing n j}
  {Ω : AmbientForm (HSpace n) j} {β B : AmbientForm (HSpace n) 2}

lemma Integrates.congr (hl : Integrates w e L) (hΩ : ContDiff ℝ ∞ Ω)
    (hβ : ContDiff ℝ ∞ β) (hb : ContDiff ℝ ∞ B)
    (he : ∀ (c : Data d X) (u), u ∈ c.U → chartForm c β u = chartForm c B u) :
    L β Ω = L B Ω := by
  rw [hl β Ω hβ hΩ,hl B Ω hb hΩ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh : (w.W i).read e β Ω = (w.W i).read e B Ω := by
    funext u
    unfold Window.read
    by_cases h : u ∈ (w.W i).c.U
    · rw [indicator_of_mem h,indicator_of_mem h,volume_eq,volume_eq,he _ u h]
    rw [indicator_of_notMem h,indicator_of_notMem h]
  rw [hh]

lemma zero_factor (α : Fibre E j) : (0 : ℝ) • α = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (0 : ℝ) • α v = 0
  rw [zero_smul]

lemma Integrates.window_stokes (hl : Integrates w e L) (hX : SmoothProj n d X)
    (R : Tube X) (hΩ : Closed d X Ω) (W : Window d X)
    {θ : AmbientForm (HSpace n) 1} (hθ : ContDiff ℝ ∞ θ) :
    L (extDeriv (fun x => W.w x • θ x)) Ω = 0 := by
  refine hl.local_stokes R hΩ (W.smooth.smul hθ) ?_ (W.compact_chart hX) W.inside ?_
  · intro p hp
    have hn : p ∉ W.K := fun h => hp (W.sub h)
    filter_upwards [W.compact.isClosed.isOpen_compl.mem_nhds hn] with y hy
    change W.w y • θ y = 0
    rw [W.off y hy,zero_factor]
  intro u hu hx
  apply chart_zero
  rw [W.off _ (mt (W.enter hu) hx),zero_factor]

theorem Integrates.stokes (hl : Integrates w e L) (hX : SmoothProj n d X)
    (R : Tube X) (β : AmbientForm (HSpace n) 2) (Ω : AmbientForm (HSpace n) j)
    (hβ : Closed d X β) (hΩ : Closed d X Ω) (hex : ExactTwo d X β) :
    L β Ω = 0 := by
  obtain ⟨θ,hθ,he⟩ := hex
  let g : Fin w.N → AmbientForm (HSpace n) 1 := fun i x => (w.W i).w x • θ x
  have hg (i) : ContDiff ℝ ∞ (g i) := (w.W i).smooth.smul hθ
  let B : AmbientForm (HSpace n) 2 := fun x => ∑ i, extDeriv (g i) x
  have hb : ContDiff ℝ ∞ B :=
    ContDiff.sum fun i _ => contDiff_infty.mpr (d_closed (X := X) (d := d) (hg i)).1
  have eq (p) (hp : p ∈ X) : B p = extDeriv θ p := by
    have hh : (fun x => ∑ i, g i x) =ᶠ[𝓝 p] θ := by
      filter_upwards [w.total p hp] with y hy
      unfold g
      rw [← Finset.sum_smul,hy,one_smul]
    exact (sum_d hg p).symm.trans hh.extDeriv_eq
  have hc (c : Data d X) (u) (hu : u ∈ c.U) : chartForm c β u = chartForm c B u := by
    unfold chartForm
    rw [eq _ (c.geom_mem hu).1]
    exact ContinuousAlternatingMap.ext fun v => (he _ _ c.lift u hu v).symm
  rw [hl.congr (contDiff_infty.mpr hΩ.1) (contDiff_infty.mpr hβ.1) hb hc]
  unfold B
  rw [sum_pair L (fun i => extDeriv (g i))]
  exact Finset.sum_eq_zero fun i _ => hl.window_stokes hX R hΩ (w.W i) hθ

end OMA.SmoothAS
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

open ContinuousAlternatingMap

lemma smooth_d {η : AmbientForm E j} (h : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (extDeriv η) :=
  (alternatizeUncurryFinCLM (n := j) ℝ E ℂ).contDiff.comp (h.fderiv_right (by simp))

lemma smooth_d_param {η : M → AmbientForm E j}
    (h : ContDiff ℝ ∞ (fun p : M × E => η p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : M × E => extDeriv (η p.1) p.2) := by
  have h' : ContDiff ℝ ∞ (Function.uncurry (fun p : M × E => η p.1)) :=
    h.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact (alternatizeUncurryFinCLM (n := j) ℝ E ℂ).contDiff.comp
    (ContDiff.fderiv (n := ∞) (f := fun p : M × E => η p.1) h' contDiff_snd (by simp))

lemma dd {η : AmbientForm E j} (h : ContDiff ℝ ∞ η) :
    extDeriv (extDeriv η) = 0 :=
  extDeriv_extDeriv h (by simp; decide)

lemma dsum {H : ι → AmbientForm E j} (h : ∀ i, ContDiff ℝ ∞ (H i)) (x : E) :
    extDeriv (fun y => ∑ i, H i y) x = ∑ i, extDeriv (H i) x := by
  simp only [extDeriv,fderiv_fun_sum (fun i _ => (h i).differentiable (by simp) x),
    ← alternatizeUncurryFinCLM_apply,_root_.map_sum]

def blend (ρ : ι → E → ℝ) (H : ι → AmbientForm E j) : AmbientForm E j :=
  fun x => ∑ i, ρ i x • H i x

lemma smooth_blend {ρ : ι → E → ℝ} {H : ι → AmbientForm E j}
    (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (k : ∀ i, ContDiff ℝ ∞ (H i)) :
    ContDiff ℝ ∞ (blend ρ H) :=
  ContDiff.sum (fun i _ => (h i).smul (k i))

lemma smooth_blend_param {ρ : M → ι → E → ℝ} {H : M → ι → AmbientForm E j}
    (h : ∀ i, ContDiff ℝ ∞ (fun p : M × E => ρ p.1 i p.2))
    (k : ∀ i, ContDiff ℝ ∞ (fun p : M × E => H p.1 i p.2)) :
    ContDiff ℝ ∞ (fun p : M × E => blend (ρ p.1) (H p.1) p.2) :=
  ContDiff.sum (fun i _ => (h i).smul (k i))

def outer (l : E →L[ℝ] ℝ) (F : E [⋀^Fin j]→L[ℝ] ℂ) :
    E [⋀^Fin (j+1)]→L[ℝ] ℂ := alternatizeUncurryFin (l.smulRight F)

lemma outer_apply (l : E →L[ℝ] ℝ) (F : E [⋀^Fin j]→L[ℝ] ℂ) (v : Fin (j+1) → E) :
    outer l F v = ∑ i : Fin (j+1), ((-1 : ℝ)^i.val * l (v i)) • F (i.removeNth v) := by
  simp only [outer,alternatizeUncurryFin_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply,mul_smul]
  simp

lemma product_d {f : E → ℝ} {η : AmbientForm E j}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) (x : E) :
    extDeriv (fun y => f y • η y) x =
      f x • extDeriv η x + outer (fderiv ℝ f x) (η x) := by
  rw [extDeriv, fderiv_fun_smul (hf.differentiable (by simp) x) (hη.differentiable (by simp) x),
    alternatizeUncurryFin_add,alternatizeUncurryFin_smul]
  rfl

lemma blend_d {ρ : ι → E → ℝ} {H : ι → AmbientForm E j}
    (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (k : ∀ i, ContDiff ℝ ∞ (H i)) (x : E) :
    extDeriv (blend ρ H) x =
      ∑ i, (ρ i x • extDeriv (H i) x + outer (fderiv ℝ (ρ i) x) (H i x)) := by
  unfold blend
  rw [dsum (H := fun i y => ρ i y • H i y) (fun i => (h i).smul (k i))]
  exact Finset.sum_congr rfl fun i _ => product_d (h i) (k i) x

lemma blend_d_exact {ρ : ι → E → ℝ} {H : ι → AmbientForm E j}
    (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (k : ∀ i, ContDiff ℝ ∞ (H i)) (x : E) :
    extDeriv (blend ρ (fun i => extDeriv (H i))) x =
      ∑ i, outer (fderiv ℝ (ρ i) x) (extDeriv (H i) x) := by
  rw [blend_d h (fun i => smooth_d (k i))]
  simp only [dd (k _),Pi.zero_apply,smul_zero,zero_add]

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Alternating evaluations agree if they agree after eliminating all
but the leading pivot against a linear functional. The subspace lets a
later elimination preserve earlier zero entries. -/
lemma pivot (l : E →L[ℝ] ℝ) (V : Submodule ℝ E) (F G : Fibre E (j+1))
    (test : ∀ w : Fin (j+1) → E, (∀ i, w i ∈ V) →
      (∀ i : Fin j, l (w i.succ) = 0) → F w = G w)
    (v : Fin (j+1) → E) (hv : ∀ i, v i ∈ V) : F v = G v := by
  classical
  by_cases h : ∀ i, l (v i) = 0
  · exact test v hv fun i => h _
  push Not at h
  obtain ⟨i,hi⟩ := h
  let π := Equiv.swap (0 : Fin (j+1)) i
  suffices F.toAlternatingMap (v ∘ π) = G.toAlternatingMap (v ∘ π) by
    change F.toAlternatingMap v = G.toAlternatingMap v
    rw [F.toAlternatingMap.map_congr_perm v π, G.toAlternatingMap.map_congr_perm v π, this]
  have clean (s : Finset (Fin (j+1))) (h0 : 0 ∉ s) (w : Fin (j+1) → E)
      (hw : ∀ a, w a ∈ V) (hp : l (w 0) ≠ 0)
      (hz : ∀ a, a ≠ 0 → a ∉ s → l (w a) = 0) : F w = G w := by
    induction s using Finset.induction_on generalizing w with
    | empty => exact test w hw fun a => hz a.succ (Fin.succ_ne_zero a) (by simp)
    | @insert b s hb ih =>
      have hn : b ≠ 0 := fun e => h0 (by simp [e])
      let a := l (w b) / l (w 0)
      let u := Function.update w b (w b - a • w 0)
      have eq (T : Fibre E (j+1)) : T u = T w := by
        change T.toAlternatingMap (Function.update w b (w b - a • w 0)) =
          T.toAlternatingMap w
        rw [AlternatingMap.map_update_sub, AlternatingMap.map_update_smul,
          AlternatingMap.map_update_self _ _ hn, Function.update_eq_self, smul_zero, sub_zero]
      rw [← eq F,← eq G]
      apply ih (fun h => h0 (Finset.mem_insert_of_mem h)) u
      · intro k
        by_cases h : k = b
        · simpa only [h,u,Function.update_self] using V.sub_mem (hw b) (V.smul_mem a (hw 0))
        simpa only [u,Function.update_of_ne h] using hw k
      · simpa only [u,Function.update_of_ne hn.symm] using hp
      intro k hk hs
      by_cases h : k = b
      · rw [h]
        simp only [u,Function.update_self,map_sub,map_smul,smul_eq_mul,a,div_mul_cancel₀ _ hp,sub_self]
      simp only [u,Function.update_of_ne h]
      exact hz k hk (by simp [h,hs])
  exact clean (Finset.univ.erase 0) (by simp) (v ∘ π) (fun a => hv _)
    (by simpa [π] using hi) (by intro a ha hn; simp [ha] at hn)

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma outer_head (l : E →L[ℝ] ℝ) (B : Fibre E j) (v : Fin (j+1) → E)
    (h : ∀ i : Fin j, l (v i.succ) = 0) :
    outer l B v = (l (v 0) : ℂ) * B (fun i => v i.succ) := by
  rw [outer_apply, Fin.sum_univ_succ]
  simp [h,Complex.real_smul]
  exact Or.inl rfl

lemma tagged (F G : Fibre E (j+2)) (l r : E →L[ℝ] ℝ)
    (test : ∀ v : Fin (j+2) → E, (∀ i : Fin (j+1), l (v i.succ) = 0) →
      (∀ i : Fin j, r (v i.succ.succ) = 0) → F v = G v) : F = G := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply pivot l ⊤ F G _ v (by simp)
  intro u _ hu
  let w := fun i : Fin (j+1) => u i.succ
  have eq : Matrix.vecCons (u 0) w = u := by
    funext i
    cases i using Fin.cases <;> rfl
  suffices (F.curryLeft (u 0)) w = (G.curryLeft (u 0)) w by
    rwa [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply,eq] at this
  apply pivot r (LinearMap.ker l.toLinearMap) _ _ _ w hu
  intro z hz hr
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  exact test _ hz hr

end OMA.Kahl
end

/-!
# A smooth ambient Fubini–Study form, closed on the registered charts

The normalization is twice the usual one. In particular the induced
real inner product on tangent Hermitian matrices is Re tr(U V).
-/
noncomputable section
open Set Filter Matrix OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff Matrix.Norms.Operator
namespace OMA.OfAnalytic.FS
variable {n d : ℕ}

theorem ambient_form (n : ℕ) :
    ∃ Ω : HSpace n →L[ℝ] HSpace n [⋀^Fin 2]→L[ℝ] ℝ, ∀ P v,
      Ω P v = (mat P * (mat (v 0) * mat (v 1) - mat (v 1) * mat (v 0))).trace.im := by
  let L : HSpace n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap {
    toFun := mat
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let A := fun P : HSpace n => (show HSpace n [⋀^Fin 2]→L[ℝ] ℝ from {
    toFun := fun v => (L P * (L (v 0) * L (v 1) - L (v 1) * L (v 0))).trace.im
    map_update_add' := by
      intro _ v i x y
      fin_cases i <;> simp [Function.update,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
        Matrix.trace_sub,Matrix.trace_add] <;> abel
    map_update_smul' := by
      intro _ v i c x
      fin_cases i <;> simp [Function.update, ← smul_sub,Matrix.trace_smul]
    map_eq_zero_of_eq' := by
      intro v i j h hij
      fin_cases i <;> fin_cases j <;> simp_all
    cont := by
      have h0 : Continuous (fun v : Fin 2 → HSpace n => L (v 0)) := by fun_prop
      have h1 : Continuous (fun v : Fin 2 → HSpace n => L (v 1)) := by fun_prop
      exact Complex.imCLM.continuous.comp
        (continuous_const.mul ((h0.mul h1).sub (h1.mul h0))).matrix_trace })
  let B : HSpace n →ₗ[ℝ] HSpace n [⋀^Fin 2]→L[ℝ] ℝ := {
    toFun := A
    map_add' := fun P Q => by
      ext1 v
      simp [A,Matrix.add_mul,Matrix.trace_add]
      rfl
    map_smul' := fun c P => by
      ext1 v
      simp [A,Matrix.trace_smul]
      rfl }
  exact ⟨B.toContinuousLinearMap,fun _ _ => rfl⟩

theorem fubini_study (n : ℕ) :
    ∃ Ω : HSpace n →L[ℝ] HSpace n [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiff ℝ ∞ Ω ∧
      ∀ (d : ℕ) (X : Set (HSpace n)) (U : Set (HChartSpace d))
        (g : HChartSpace d → Fin (n+1) → ℂ), HolLiftInto X U g → ∀ u ∈ U,
        let P := projPt (g u)
        let D := fderiv ℝ (fun t => projPt (g t)) u
        (∀ v : Fin 3 → HChartSpace d, extDeriv (𝕜 := ℝ) Ω P (fun k => D (v k)) = 0) ∧
        (∀ v w, Ω P ![D v,D w] = (mat (D (Complex.I • v)) * mat (D w)).trace.re) ∧
        (∀ v, D v ≠ 0 → 0 < Ω P ![D v,D (Complex.I • v)]) := by
  obtain ⟨Ω,hΩ⟩ := ambient_form n
  refine ⟨Ω,Ω.contDiff,?_⟩
  intro d X U g hg u hu
  let P := projPt (g u)
  let D := fderiv ℝ (fun t => projPt (g t)) u
  have ht := chart_derivative hg hu
  have hi := proj_idem (hg.2.2 u hu).1
  have hf (v w : HChartSpace d) :
      Ω P ![D v,D w] = (mat (D (Complex.I • v)) * mat (D w)).trace.re := by
    rw [hΩ]
    change (mat P * (mat (D v) * mat (D w) - mat (D w) * mat (D v))).trace.im = _
    rw [← projector_form]
    exact congrArg (fun Y : Mat n => (Y * mat (D w)).trace.re) (ht v).2.2.symm
  refine ⟨?_,hf,?_⟩
  · intro v
    rw [extDeriv,Ω.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hΩ]
    have h := projector_closed_term hi (ht (v i)).2.1
      (ht (v (i.succAbove 0))).2.1 (ht (v (i.succAbove 1))).2.1
    change _ • (mat (D (v i)) *
      (mat (D (v (i.succAbove 0))) * mat (D (v (i.succAbove 1))) -
       mat (D (v (i.succAbove 1))) * mat (D (v (i.succAbove 0))))).trace.im = 0
    rw [show (mat (D (v i)) *
      (mat (D (v (i.succAbove 0))) * mat (D (v (i.succAbove 1))) -
       mat (D (v (i.succAbove 1))) * mat (D (v (i.succAbove 0))))).trace = 0 from h,
       Complex.zero_im,smul_zero]
  · intro v hv
    rw [hf]
    have h1 : mat (D v) ≠ 0 := by
      intro h
      exact hv (funext fun p => congrFun (congrFun h p.1) p.2)
    have he : mat (D (Complex.I • v)) = Complex.I • (mat (D v) * mat P - mat P * mat (D v)) :=
      (ht v).2.2
    rw [he]
    exact (projector_isometry hi (ht v).2.1 (mat (D v))).symm ▸
      hermitian_trace_pos (ht v).1 h1

end OMA.OfAnalytic.FS
end

/-!
# Holomorphic second jets of the projector chart

The metric splitting is the left inverse of the differential determined
by the trace pairing. Differentiating the projector commutator shows
that the tangential part of the second derivative is complex bilinear.
-/
noncomputable section
open Set Filter Matrix OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff Matrix.Norms.Operator
namespace OMA.OfAnalytic.FS
variable {n d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem metric_separates (D : E →L[ℝ] Mat n)
    (hd : Function.Injective D) (hh : ∀ v, (D v)ᴴ = D v)
    {u v : E} (h : ∀ w, (D u * D w).trace.re = (D v * D w).trace.re) : u = v := by
  by_contra hn
  have hne : D (u-v) ≠ 0 := by
    intro e
    exact hn (sub_eq_zero.mp (hd (e.trans (map_zero D).symm)))
  have hp := hermitian_trace_pos (hh (u-v)) hne
  have hz : (D (u-v) * D (u-v)).trace.re = 0 := by
    conv_lhs => arg 1; arg 1; lhs; rw [map_sub]
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,h,sub_self]
  exact hp.ne' hz

theorem metric_split (D : E →L[ℝ] Mat n)
    (hd : Function.Injective D) (hh : ∀ v, (D v)ᴴ = D v) :
    ∃ L : Mat n →L[ℝ] E, (∀ v, L (D v) = v) ∧
      ∀ X v, (D (L X) * D v).trace.re = (X * D v).trace.re := by
  let G : Mat n →ₗ[ℝ] E →ₗ[ℝ] ℝ := {
    toFun := fun X => {
      toFun := fun v => (X * D v).trace.re
      map_add' := fun v w => by simp [Matrix.mul_add]
      map_smul' := fun c v => by simp [Matrix.trace_smul] }
    map_add' := fun X Y => by ext1 v; simp [Matrix.add_mul]
    map_smul' := fun c X => by ext1 v; simp [Matrix.trace_smul] }
  let g := G.comp D.toLinearMap
  have hi : Function.Injective g := by
    intro u v h
    exact metric_separates D hd hh (fun w => DFunLike.congr_fun h w)
  have hs : Function.Surjective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_linearMap_self])).mp hi
  let e := LinearEquiv.ofBijective g ⟨hi,hs⟩
  let L := (e.symm.toLinearMap.comp G).toContinuousLinearMap
  exact ⟨L,fun v => e.symm_apply_apply v,fun X v => DFunLike.congr_fun
    (e.apply_symm_apply (G X)) v⟩

omit [FiniteDimensional ℝ E] in
theorem second_derivative_J {P : E → Mat n} (J : E →L[ℝ] E) {x : E}
    (hp : ContDiffAt ℝ ∞ P x)
    (hc : ∀ᶠ z in 𝓝 x, ∀ w, fderiv ℝ P z (J w) = Complex.I •
      (fderiv ℝ P z w * P z - P z * fderiv ℝ P z w)) :
    let D := fderiv ℝ P x
    let B := fderiv ℝ (fderiv ℝ P) x
    ∀ v w, B v (J w) = Complex.I • (B v w * P x - P x * B v w) +
      Complex.I • (D w * D v - D v * D w) := by
  let D := fderiv ℝ P x
  let B := fderiv ℝ (fderiv ℝ P) x
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt
  have hb := ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hf (w : E) : HasFDerivAt (fun z => fderiv ℝ P z w) (B.flip w) x := by
    have h := hb.clm_apply (hasFDerivAt_const w x)
    simp only [ContinuousLinearMap.comp_zero,zero_add] at h
    exact h
  dsimp only
  intro v w
  have h := (((hf w).mul' hd).fun_sub (hd.mul' (hf w))).const_smul Complex.I
  have hh := DFunLike.congr_fun
    ((hf (J w)).unique (h.congr_of_eventuallyEq (hc.mono (fun _ hz => hz w)))) v
  change B v (J w) = Complex.I •
    (D w * D v + B v w * P x - (P x * B v w + D v * D w)) at hh
  exact hh.trans (by rw [← smul_add]; congr 1; abel)

theorem commutator_skew (P U V : Mat n) :
    ((Complex.I • (U * P - P * U)) * V).trace.re =
      -(U * (Complex.I • (V * P - P * V))).trace.re := by
  rw [Matrix.trace_mul_comm U,projector_form,projector_form,← neg_sub (V * U),
    Matrix.mul_neg,Matrix.trace_neg,Complex.neg_im]

/-- The quadratic jet needed to produce normal holomorphic coordinates.
The final orthogonality is with respect to the actual induced metric. -/
theorem normal_second_jet {P : E → Mat n} (J : E →L[ℝ] E) {x : E}
    (hp : ContDiffAt ℝ ∞ P x)
    (hc : ∀ᶠ z in 𝓝 x, ∀ w, fderiv ℝ P z (J w) = Complex.I •
      (fderiv ℝ P z w * P z - P z * fderiv ℝ P z w))
    (hi : P x * P x = P x) (hd : Function.Injective (fderiv ℝ P x))
    (hh : ∀ v, (fderiv ℝ P x v)ᴴ = fderiv ℝ P x v)
    (ht : ∀ v, fderiv ℝ P x v * P x + P x * fderiv ℝ P x v = fderiv ℝ P x v) :
    let D := fderiv ℝ P x
    let B := fderiv ℝ (fderiv ℝ P) x
    ∃ C : E →L[ℝ] E →L[ℝ] E, (∀ v w, C v w = C w v) ∧
      (∀ v w, C v (J w) = J (C v w)) ∧
      ∀ v w s, ((B v w - D (C v w)) * D s).trace.re = 0 := by
  let D := fderiv ℝ P x
  let B := fderiv ℝ (fderiv ℝ P) x
  obtain ⟨L,_,hL⟩ := metric_split D hd hh
  let C := ((ContinuousLinearMap.compL ℝ E (Mat n) E) L).comp B
  have hC (v w : E) : C v w = L (B v w) := rfl
  have hJ (v : E) : D (J v) = Complex.I • (D v * P x - P x * D v) :=
    hc.self_of_nhds v
  have hpar (v w s : E) : (B v (J w) * D s).trace.re = -(B v w * D (J s)).trace.re := by
    have h1 : B v (J w) = Complex.I • (B v w * P x - P x * B v w) +
        Complex.I • (D w * D v - D v * D w) := second_derivative_J J hp hc v w
    have h2 : ((Complex.I • (D w * D v - D v * D w)) * D s).trace = 0 :=
      projector_parallel_term hi (ht v) (ht w) (ht s)
    rw [h1,Matrix.add_mul,Matrix.trace_add,h2,add_zero,hJ,commutator_skew]
  refine ⟨C,?_,?_,?_⟩
  · intro v w
    exact congrArg L ((hp.isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr le_top)) v w)
  · intro v w
    apply metric_separates D hd hh
    intro s
    rw [hC,hC,hL,hpar,hJ (L _),commutator_skew,← hJ s,hL]
  · intro v w s
    change ((B v w - D (C v w)) * D s).trace.re = 0
    rw [hC,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,hL,sub_self]

omit [FiniteDimensional ℝ E] in
theorem quadratic_chart (x : E) (J : E →L[ℝ] E) (C : E →L[ℝ] E →L[ℝ] E)
    (hs : ∀ v w, C v w = C w v) (hc : ∀ v w, C v (J w) = J (C v w)) :
    ∃ φ : E → E, ContDiff ℝ ∞ φ ∧ φ 0 = x ∧
      (∀ y, fderiv ℝ φ y = ContinuousLinearMap.id ℝ E - C y) ∧
      ∀ y v, fderiv ℝ φ y (J v) = J (fderiv ℝ φ y v) := by
  let φ := fun y : E => x + y - ((2:ℝ)⁻¹ • C y y)
  have hd (y : E) : fderiv ℝ φ y = ContinuousLinearMap.id ℝ E - C y := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) y).const_add x
    have h2 := (C.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) y)).const_smul ((2:ℝ)⁻¹)
    have hd : fderiv ℝ φ y = _ := (h.fun_sub h2).fderiv
    rw [hd]
    ext1 v
    change v - ((2:ℝ)⁻¹ • (C y v + C v y)) = v - C y v
    rw [hs v y,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨φ,(contDiff_const.add contDiff_id).sub
    (contDiff_const.smul (C.contDiff.clm_apply contDiff_id)),by simp [φ],hd,?_⟩
  intro y v
  rw [hd,_root_.sub_apply,_root_.sub_apply,map_sub,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,hc]

omit [FiniteDimensional ℝ E] in
theorem chart_second_formula {P : E → Mat n} {x : E} (hp : ContDiffAt ℝ ∞ P x)
    {φ : E → E} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = x)
    {C : E →L[ℝ] E →L[ℝ] E} (hd : ∀ y, fderiv ℝ φ y = ContinuousLinearMap.id ℝ E - C y)
    (v w : E) :
    fderiv ℝ (fderiv ℝ (P ∘ φ)) 0 v w =
      fderiv ℝ (fderiv ℝ P) x v w - fderiv ℝ P x (C v w) := by
  have hD := (hφ.differentiable (by simp))
  have hx : ContDiffAt ℝ ∞ P (φ 0) := h0.symm ▸ hp
  have he : fderiv ℝ (P ∘ φ) =ᶠ[𝓝 0]
      (fun y => (fderiv ℝ P (φ y)).comp (ContinuousLinearMap.id ℝ E - C y)) := by
    have h := hφ.continuous.continuousAt (x := 0)
    filter_upwards [h.eventually
      ((hx.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y hy
    erw [fderiv_comp y (hy.differentiableAt one_ne_zero) (hD y),hd]
    rfl
  have h1 := (hx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 := h1.hasFDerivAt.comp 0 (hD 0).hasFDerivAt
  have h3 := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ E) (0:E)).fun_sub
    C.hasFDerivAt
  erw [he.fderiv_eq,(h2.clm_comp h3).fderiv]
  simp [Function.comp_apply,hd,h0,sub_eq_add_neg,add_comm]
  exact add_comm _ _

omit [FiniteDimensional ℝ E] in
theorem trace_metric_stationary {P : E → Mat n} {x : E}
    (hp : ContDiffAt ℝ ∞ P x)
    (hn : ∀ u v w, (fderiv ℝ (fderiv ℝ P) x u v * fderiv ℝ P x w).trace.re = 0)
    (v w : E) :
    HasFDerivAt (fun y => (fderiv ℝ P y v * fderiv ℝ P y w).trace.re)
      (0 : E →L[ℝ] ℝ) x := by
  let D := fderiv ℝ P x
  let B := fderiv ℝ (fderiv ℝ P) x
  have hb := ((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hf (w : E) : HasFDerivAt (fun z => fderiv ℝ P z w) (B.flip w) x := by
    have h := hb.clm_apply (hasFDerivAt_const w x)
    simp only [ContinuousLinearMap.comp_zero,zero_add] at h
    exact h
  let tr := Complex.reCLM.comp (Matrix.traceLinearMap (Fin (n+1)) ℝ ℂ).toContinuousLinearMap
  have h := tr.hasFDerivAt.comp x ((hf v).mul' (hf w))
  have hz : tr.comp (D v • B.flip w + MulOpposite.op (D w) • B.flip v) = 0 := by
    ext1 u
    change (D v * B u w + B u v * D w).trace.re = 0
    rw [Matrix.trace_add,Complex.add_re,Matrix.trace_mul_comm (D v)]
    exact (congrArg₂ (· + ·) (hn u w v) (hn u v w)).trans (add_zero _)
  change HasFDerivAt _ (0 : E →L[ℝ] ℝ) x
  rw [← hz]
  exact h

theorem normal_chart {P : E → Mat n} (J : E →L[ℝ] E) {x : E}
    (hp : ContDiffAt ℝ ∞ P x)
    (hc : ∀ᶠ z in 𝓝 x, ∀ w, fderiv ℝ P z (J w) = Complex.I •
      (fderiv ℝ P z w * P z - P z * fderiv ℝ P z w))
    (hi : P x * P x = P x) (hd : Function.Injective (fderiv ℝ P x))
    (hh : ∀ v, (fderiv ℝ P x v)ᴴ = fderiv ℝ P x v)
    (ht : ∀ v, fderiv ℝ P x v * P x + P x * fderiv ℝ P x v = fderiv ℝ P x v) :
    ∃ φ : E → E, ContDiff ℝ ∞ φ ∧ φ 0 = x ∧ fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ y v, fderiv ℝ φ y (J v) = J (fderiv ℝ φ y v)) ∧
      ∀ v w, HasFDerivAt (fun y =>
        (fderiv ℝ (P ∘ φ) y v * fderiv ℝ (P ∘ φ) y w).trace.re) (0 : E →L[ℝ] ℝ) 0 := by
  obtain ⟨C,hs,hc',ho⟩ := normal_second_jet J hp hc hi hd hh ht
  obtain ⟨φ,hφ,h0,hD,hJ⟩ := quadratic_chart x J C hs hc'
  have h1 : fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ E := by simp [hD]
  refine ⟨φ,hφ,h0,h1,hJ,?_⟩
  have hx : ContDiffAt ℝ ∞ P (φ 0) := h0.symm ▸ hp
  have he : fderiv ℝ (P ∘ φ) 0 = fderiv ℝ P x := by
    erw [fderiv_comp 0 (hx.differentiableAt (by simp))
      (hφ.differentiable (by simp) 0),h1,ContinuousLinearMap.comp_id,h0]
    rfl
  apply trace_metric_stationary (hx.comp 0 hφ.contDiffAt)
  intro u v w
  rw [chart_second_formula hp hφ h0 hD,he]
  exact ho u v w

end OMA.OfAnalytic.FS
end

/-!
# Holomorphic normal coordinates in the registered chart model

Use the projected chart regularity already proved in CupCore.
-/
noncomputable section
open Set Filter Matrix OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff Matrix.Norms.Operator
namespace OMA.OfAnalytic.FS
variable {n d : ℕ}

/-- A change of variables with complex-linear differential, tangent
to the identity at the chart center, making every coefficient of
the Fubini–Study metric stationary at the new center. -/
theorem normal_lift {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Fin (n+1) → ℂ} (hg : HolLiftInto X U g)
    {u : HChartSpace d} (hu : u ∈ U)
    (hd : Function.Injective (fderiv ℝ (fun y => projPt (g y)) u)) :
    let P := fun y => mat (projPt (g y))
    ∃ φ : HChartSpace d → HChartSpace d, ContDiff ℝ ∞ φ ∧ φ 0 = u ∧
      fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ (HChartSpace d) ∧
      (∀ y v, fderiv ℝ φ y (Complex.I • v) = Complex.I • (fderiv ℝ φ y v)) ∧
      ∀ v w, HasFDerivAt (fun y =>
        (fderiv ℝ (P ∘ φ) y v * fderiv ℝ (P ∘ φ) y w).trace.re)
          (0 : HChartSpace d →L[ℝ] ℝ) 0 := by
  let L : HSpace n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap {
    toFun := mat
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let J : HChartSpace d →L[ℝ] HChartSpace d := Complex.I • ContinuousLinearMap.id ℝ _
  let f := fun y => projPt (g y)
  let P := fun y => mat (f y)
  have h (z : HChartSpace d) (hz : z ∈ U) : ContDiffAt ℝ ∞ f z :=
    ((VerifiedStokes.W863HolomorphicCharts.projected hg) z hz).contDiffAt (hg.1.mem_nhds hz)
  have hp : ContDiffAt ℝ ∞ P u := L.contDiff.contDiffAt.comp u (h u hu)
  have he (z : HChartSpace d) (hz : z ∈ U) (v : HChartSpace d) :
      fderiv ℝ P z v = mat (fderiv ℝ f z v) :=
    DFunLike.congr_fun (L.hasFDerivAt.comp z
      ((h z hz).differentiableAt (by simp)).hasFDerivAt).fderiv v
  apply normal_chart J hp _ (proj_idem (hg.2.2 u hu).1)
  · intro v w hv
    rw [he u hu,he u hu] at hv
    exact hd (funext fun p => congrFun (congrFun hv p.1) p.2)
  · intro v
    rw [he u hu]
    exact (chart_derivative hg hu v).1
  · intro v
    rw [he u hu]
    exact (chart_derivative hg hu v).2.1
  · filter_upwards [hg.1.mem_nhds hu] with z hz
    intro w
    rw [he z hz,he z hz]
    exact (chart_derivative hg hz w).2.2

end OMA.OfAnalytic.FS
end

/-!
# An exterior differential twisted by a constant endomorphism

No complex decomposition is needed. The square of the differential
vanishes for arbitrary constant endomorphisms. Applying this to J
and I+J shows that it takes closed forms to closed forms.
-/
noncomputable section
open Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

theorem twisted_dd (J : E →L[ℝ] E) {A : E → E [⋀^Fin p]→L[ℝ] F}
    {x : E} (ha : ContDiffAt ℝ ∞ A x) :
    alternatizeUncurryFin ((fderiv ℝ
      (fun y => alternatizeUncurryFin ((fderiv ℝ A y).comp J)) x).comp J) = 0 := by
  let L : (E →L[ℝ] E [⋀^Fin p]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [⋀^Fin p]→L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E E (E [⋀^Fin p]→L[ℝ] F)).flip J
  let R := alternatizeUncurryFinCLM ℝ E F (n := p)
  have hd := (ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : fderiv ℝ (fun y => alternatizeUncurryFin ((fderiv ℝ A y).comp J)) x =
      R.comp (L.comp (fderiv ℝ (fderiv ℝ A) x)) :=
    by
    change fderiv ℝ (⇑(R.comp L) ∘ fderiv ℝ A) x = _
    rw [fderiv_comp x (g := (R.comp L)) (f := fderiv ℝ A)
      (R.comp L).differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  rw [he]
  apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (f := (L.comp (fderiv ℝ (fderiv ℝ A) x)).comp J)
  exact fun v w => (ha.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)) (J v) (J w)

theorem twisted_closed (J : E →L[ℝ] E) {A : E → E [⋀^Fin p]→L[ℝ] F}
    {x : E} (ha : ContDiffAt ℝ ∞ A x) (hc : ∀ᶠ y in 𝓝 x, extDeriv A y = 0) :
    extDeriv (fun y => alternatizeUncurryFin ((fderiv ℝ A y).comp J)) x = 0 := by
  let I := ContinuousLinearMap.id ℝ E
  have he : (fun y => alternatizeUncurryFin ((fderiv ℝ A y).comp (I + J))) =ᶠ[𝓝 x]
      (fun y => alternatizeUncurryFin ((fderiv ℝ A y).comp J)) := by
    filter_upwards [hc] with y hy
    rw [ContinuousLinearMap.comp_add,alternatizeUncurryFin_add]
    change extDeriv A y + _ = _
    rw [hy,zero_add]
  have h := twisted_dd (I + J) ha
  rw [he.fderiv_eq,ContinuousLinearMap.comp_add,alternatizeUncurryFin_add,twisted_dd J ha,
    add_zero] at h
  exact h

theorem double_rotation_closed (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {A : E → E [⋀^Fin 2]→L[ℝ] F} {x : E} (ha : ContDiffAt ℝ ∞ A x)
    (hc : ∀ᶠ y in 𝓝 x, extDeriv A y = 0) :
    extDeriv (fun y => (extDeriv (fun z => (A z).compContinuousLinearMap J) y
      ).compContinuousLinearMap J) x = 0 := by
  let R : (E [⋀^Fin 2]→L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] F :=
    compContinuousLinearMapCLM J
  have he : (fun y => (extDeriv (fun z => (A z).compContinuousLinearMap J) y
      ).compContinuousLinearMap J) =ᶠ[𝓝 x]
      (fun y => alternatizeUncurryFin ((fderiv ℝ A y).comp J)) := by
    filter_upwards [(ha.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    have hd : fderiv ℝ (fun z => (A z).compContinuousLinearMap J) y =
        R.comp (fderiv ℝ A y) :=
      (R.hasFDerivAt.comp y (hy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    apply ContinuousAlternatingMap.ext
    intro v
    rw [extDeriv,hd,compContinuousLinearMap_apply,alternatizeUncurryFin_apply,
      alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (J ∘ i.removeNth (J ∘ v)) =
        (fun k => (-1:ℝ) • i.removeNth v k) := by
      ext1 k
      simp [Fin.removeNth,hJ]
    simp only [ContinuousLinearMap.comp_apply,R,compContinuousLinearMapCLM_apply,
      compContinuousLinearMap_apply,hi,map_smul_univ]
    simp
  rw [extDeriv,he.fderiv_eq]
  exact twisted_closed J ha hc

end OMA.OfAnalytic
end

/-!
# Low-degree contraction identities

Here A represents the covariant derivative of a form, always with
the differentiating slot first. In a parallel complex structure J the
covariant derivative of the simultaneously rotated form is obtained
by applying J to every slot except the differentiating slot.
-/
noncomputable section
open Filter Set Matrix ContinuousAlternatingMap
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι]

private theorem neg_2_0 (b : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    b ![-x,y] = -b ![x,y] := by
  have hv (t : E) : Function.update ![x,y] (0 : Fin 2) t = ![t,y] := by
    funext i; fin_cases i <;> rfl
  have h := b.toAlternatingMap.map_update_neg ![x,y] 0 x
  rw [hv,hv] at h
  exact h

private theorem neg_2_1 (b : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    b ![x,-y] = -b ![x,y] := by
  have hv (t : E) : Function.update ![x,y] (1 : Fin 2) t = ![x,t] := by
    funext i; fin_cases i <;> rfl
  have h := b.toAlternatingMap.map_update_neg ![x,y] 1 y
  rw [hv,hv] at h
  exact h

private theorem swap_2 (b : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    b ![y,x] = -b ![x,y] := by
  have h := b.toAlternatingMap.map_swap ![x,y] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show ![x,y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y,x] by
    funext i; fin_cases i <;> rfl] at h
  exact h

private theorem neg_3_0 (b : E [⋀^Fin 3]→L[ℝ] ℝ) (x y z : E) :
    b ![-x,y,z] = -b ![x,y,z] := by
  have hv (t : E) : Function.update ![x,y,z] (0 : Fin 3) t = ![t,y,z] := by
    funext i; fin_cases i <;> rfl
  have h := b.toAlternatingMap.map_update_neg ![x,y,z] 0 x
  rw [hv,hv] at h
  exact h

private theorem neg_3_1 (b : E [⋀^Fin 3]→L[ℝ] ℝ) (x y z : E) :
    b ![x,-y,z] = -b ![x,y,z] := by
  have hv (t : E) : Function.update ![x,y,z] (1 : Fin 3) t = ![x,t,z] := by
    funext i; fin_cases i <;> rfl
  have h := b.toAlternatingMap.map_update_neg ![x,y,z] 1 y
  rw [hv,hv] at h
  exact h

private theorem swap_3 (b : E [⋀^Fin 3]→L[ℝ] ℝ) (x y z : E) :
    b ![y,x,z] = -b ![x,y,z] := by
  have h := b.toAlternatingMap.map_swap ![x,y,z] (show (0 : Fin 3) ≠ 1 by decide)
  rw [show ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y,x,z] by
    funext i; fin_cases i <;> rfl] at h
  exact h

theorem contraction_2_single (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (A : E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) (e v : E) :
    alternatizeUncurryFin ((compContinuousLinearMapCLM J).comp A) ![e,J e,v] =
      -(A e ![e,J v] + A (J e) ![J e,J v]) +
      A v ![e,J e] := by
  have h0 : ((0 : Fin 3).removeNth ![e,J e,v] : Fin 2 → E) = ![J e,v] := by
    funext i; fin_cases i <;> rfl
  have r0 : J ∘ ![J e,v] = ![J (J e),J v] := by
    funext i; fin_cases i <;> rfl
  have h1 : ((1 : Fin 3).removeNth ![e,J e,v] : Fin 2 → E) = ![e,v] := by
    funext i; fin_cases i <;> rfl
  have r1 : J ∘ ![e,v] = ![J e,J v] := by
    funext i; fin_cases i <;> rfl
  have h2 : ((2 : Fin 3).removeNth ![e,J e,v] : Fin 2 → E) = ![e,J e] := by
    funext i; fin_cases i <;> rfl
  have r2 : J ∘ ![e,J e] = ![J e,J (J e)] := by
    funext i; fin_cases i <;> rfl
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_three,h0,h1,h2]
  simp only [ContinuousLinearMap.comp_apply,compContinuousLinearMapCLM_apply,
    compContinuousLinearMap_apply,r0,r1,r2,hJ]
  rw [neg_2_0,neg_2_1,swap_2 _ e (J e)]
  simp
  abel

theorem contraction_3_single (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x)
    (A : E →L[ℝ] E [⋀^Fin 3]→L[ℝ] ℝ) (e v w : E) :
    alternatizeUncurryFin ((compContinuousLinearMapCLM J).comp A) ![e,J e,v,w] =
      -(A e ![e,J v,J w] + A (J e) ![J e,J v,J w]) +
      (A v ![e,J e,J w] - A w ![e,J e,J v]) := by
  have h0 : ((0 : Fin 4).removeNth ![e,J e,v,w] : Fin 3 → E) = ![J e,v,w] := by
    funext i; fin_cases i <;> rfl
  have r0 : J ∘ ![J e,v,w] = ![J (J e),J v,J w] := by
    funext i; fin_cases i <;> rfl
  have h1 : ((1 : Fin 4).removeNth ![e,J e,v,w] : Fin 3 → E) = ![e,v,w] := by
    funext i; fin_cases i <;> rfl
  have r1 : J ∘ ![e,v,w] = ![J e,J v,J w] := by
    funext i; fin_cases i <;> rfl
  have h2 : ((2 : Fin 4).removeNth ![e,J e,v,w] : Fin 3 → E) = ![e,J e,w] := by
    funext i; fin_cases i <;> rfl
  have r2 : J ∘ ![e,J e,w] = ![J e,J (J e),J w] := by
    funext i; fin_cases i <;> rfl
  have h3 : ((3 : Fin 4).removeNth ![e,J e,v,w] : Fin 3 → E) = ![e,J e,v] := by
    funext i; fin_cases i <;> rfl
  have r3 : J ∘ ![e,J e,v] = ![J e,J (J e),J v] := by
    funext i; fin_cases i <;> rfl
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_four,h0,h1,h2,h3]
  simp only [ContinuousLinearMap.comp_apply,compContinuousLinearMapCLM_apply,
    compContinuousLinearMap_apply,r0,r1,r2,r3,hJ]
  rw [neg_3_0,neg_3_1,swap_3 _ e (J e),neg_3_1,swap_3 _ e (J e)]
  simp
  abel

theorem contraction_two (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x) (e : ι → E)
    (A : E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)
    (hc : ∀ v, ∑ i, (A (e i) ![e i,v] + A (J (e i)) ![J (e i),v]) = 0) (v : E) :
    ∑ i, alternatizeUncurryFin ((compContinuousLinearMapCLM J).comp A) ![e i,J (e i),v] =
      ∑ i, A v ![e i,J (e i)] := by
  simp_rw [contraction_2_single J hJ]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hc,neg_zero,zero_add]

theorem contraction_three (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x) (e : ι → E)
    (A : E →L[ℝ] E [⋀^Fin 3]→L[ℝ] ℝ)
    (hc : alternatizeUncurryFin ((compContinuousLinearMapCLM J).comp A) = 0)
    (v w : E) :
    -(∑ i, (A (e i) ![e i,J v,J w] + A (J (e i)) ![J (e i),J v,J w])) =
      (∑ i, A w ![e i,J (e i),J v]) - ∑ i, A v ![e i,J (e i),J w] := by
  have h : ∑ i, alternatizeUncurryFin ((compContinuousLinearMapCLM J).comp A)
      ![e i,J (e i),v,w] = 0 := by simp [hc]
  simp_rw [contraction_3_single J hJ] at h
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_sub_distrib] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (neg_sub _ _)

/-- Once the trace of the three-form has symmetric covariant derivative,
closedness of the simultaneous rotation forces the codifferential to be
invariant under simultaneous rotation. This is a pointwise statement. -/
theorem codifferential_invariant (J : E →L[ℝ] E) (hJ : ∀ x, J (J x) = -x) (e : ι → E)
    (A : E →L[ℝ] E [⋀^Fin 3]→L[ℝ] ℝ)
    (hc : alternatizeUncurryFin ((compContinuousLinearMapCLM J).comp A) = 0)
    (hs : ∀ v w, ∑ i, A v ![e i,J (e i),w] = ∑ i, A w ![e i,J (e i),v])
    (v w : E) :
    -(∑ i, (A (e i) ![e i,J v,J w] + A (J (e i)) ![J (e i),J v,J w])) =
    -(∑ i, (A (e i) ![e i,v,w] + A (J (e i)) ![J (e i),v,w])) := by
  have h := contraction_three J hJ e A hc (-(J v)) (-(J w))
  simp only [map_neg,hJ,neg_neg,ContinuousAlternatingMap.neg_apply,Finset.sum_neg_distrib] at h
  rw [contraction_three J hJ e A hc v w,h,hs w (J v),hs v (J w)]
  abel

end OMA.OfAnalytic
end

/-!
# Pointwise Kähler argument in holomorphic normal coordinates

The moving orthonormal frame e,Je is stationary at the base point.
We derive the scalar trace identity in degree two. Its differential
then supplies the symmetry input in degree three.
-/
noncomputable section
open Filter Set Matrix ContinuousAlternatingMap
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι]

private theorem stationary_sum {k : ℕ} {a : E → E [⋀^Fin k]→L[ℝ] ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (w : ι → E → Fin k → E)
    (hw : ∀ i j, HasFDerivAt (fun y => w i y j) (0 : E →L[ℝ] E) x) (v : E) :
    fderiv ℝ (fun y => ∑ i, a y (w i y)) x v =
      ∑ i, (fderiv ℝ a x v) (w i x) := by
  have h (i : ι) : HasFDerivAt (fun y => a y (w i y))
      ((ContinuousAlternatingMap.apply ℝ E ℝ (w i x)).comp (fderiv ℝ a x)) x := by
    have h' := ha.hasFDerivAt.continuousAlternatingMap_apply
      (g := fun j y => w i y j) (g' := fun _ => 0) (hw i)
    simpa using h'
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).fderiv,_root_.sum_apply]
  rfl

private theorem stationary_J (J : E →L[ℝ] E) {x : E} {e : E → E}
    (he : HasFDerivAt e (0 : E →L[ℝ] E) x) :
    HasFDerivAt (fun y => J (e y)) (0 : E →L[ℝ] E) x := by
  simpa [Function.comp_def] using J.hasFDerivAt.comp x he

/-- The trace of d(Jh) is d of the trace of h. The last hypothesis is
the vanishing codifferential of h at x in normal coordinates. The two
frames only need to agree at x, and to be stationary at x. -/
theorem trace_dJ_dual (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (hh : DifferentiableAt ℝ h x)
    (e : ι → E → E) (he : ∀ i, HasFDerivAt (e i) (0 : E →L[ℝ] E) x)
    (q : ι → E → E) (hq : ∀ i, HasFDerivAt (q i) (0 : E →L[ℝ] E) x)
    (heq₀ : ∀ i, q i x = e i x)
    (hc : ∀ v, ∑ i, ((fderiv ℝ h x (e i x)) ![e i x,v] +
      (fderiv ℝ h x (J (e i x))) ![J (e i x),v]) = 0) (v : E) :
    ∑ i, extDeriv (fun y => (h y).compContinuousLinearMap J) x ![e i x,J (e i x),v] =
      fderiv ℝ (fun y => ∑ i, h y ![e i y,J (q i y)]) x v := by
  let R : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    compContinuousLinearMapCLM J
  have hd : fderiv ℝ (fun y => (h y).compContinuousLinearMap J) x =
      R.comp (fderiv ℝ h x) := (R.hasFDerivAt.comp x hh.hasFDerivAt).fderiv
  have hs (i : ι) (k : Fin 2) :
      HasFDerivAt (fun y => (![e i y,J (q i y)] : Fin 2 → E) k) (0 : E →L[ℝ] E) x := by
    fin_cases k
    · exact he i
    · exact stationary_J J (hq i)
  rw [stationary_sum hh (fun i y => ![e i y,J (q i y)]) hs v]
  simp only [extDeriv,hd,heq₀]
  exact contraction_two J hJ (fun i => e i x) (fderiv ℝ h x) hc v

theorem trace_dJ (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (hh : DifferentiableAt ℝ h x)
    (e : ι → E → E) (he : ∀ i, HasFDerivAt (e i) (0 : E →L[ℝ] E) x)
    (hc : ∀ v, ∑ i, ((fderiv ℝ h x (e i x)) ![e i x,v] +
      (fderiv ℝ h x (J (e i x))) ![J (e i x),v]) = 0) (v : E) :
    ∑ i, extDeriv (fun y => (h y).compContinuousLinearMap J) x ![e i x,J (e i x),v] =
      fderiv ℝ (fun y => ∑ i, h y ![e i y,J (e i y)]) x v :=
  trace_dJ_dual J hJ hh e he e he (fun _ => rfl) hc v

theorem trace_symmetric_dual (J : E →L[ℝ] E) {a : E → E [⋀^Fin 3]→L[ℝ] ℝ}
    {x : E} (ha : DifferentiableAt ℝ a x)
    (e : ι → E → E) (he : ∀ i, HasFDerivAt (e i) (0 : E →L[ℝ] E) x)
    (q : ι → E → E) (hq : ∀ i, HasFDerivAt (q i) (0 : E →L[ℝ] E) x)
    (heq₀ : ∀ i, q i x = e i x)
    {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (ht : ∀ᶠ y in 𝓝 x, ∀ w, ∑ i, a y ![e i y,J (q i y),w] = fderiv ℝ f y w)
    (v w : E) :
    ∑ i, (fderiv ℝ a x v) ![e i x,J (e i x),w] =
    ∑ i, (fderiv ℝ a x w) ![e i x,J (e i x),v] := by
  have hh (v w : E) : ∑ i, (fderiv ℝ a x v) ![e i x,J (e i x),w] =
      fderiv ℝ (fderiv ℝ f) x v w := by
    have hs (i : ι) (k : Fin 3) :
        HasFDerivAt (fun y => (![e i y,J (q i y),w] : Fin 3 → E) k) (0 : E →L[ℝ] E) x := by
      fin_cases k
      · exact he i
      · exact stationary_J J (hq i)
      · exact hasFDerivAt_const _ _
    have heq : (fun y => ∑ i, a y ![e i y,J (q i y),w]) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ f y w) := ht.mono fun _ hy => hy w
    have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have het := stationary_sum ha (fun i y => ![e i y,J (q i y),w]) hs v
    simp only [heq₀] at het
    rw [← het,heq.fderiv_eq,
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]
    simp
  rw [hh v w,hh w v]
  exact (hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)) v w

theorem trace_symmetric (J : E →L[ℝ] E) {a : E → E [⋀^Fin 3]→L[ℝ] ℝ}
    {x : E} (ha : DifferentiableAt ℝ a x)
    (e : ι → E → E) (he : ∀ i, HasFDerivAt (e i) (0 : E →L[ℝ] E) x)
    {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (ht : ∀ᶠ y in 𝓝 x, ∀ w, ∑ i, a y ![e i y,J (e i y),w] = fderiv ℝ f y w)
    (v w : E) :
    ∑ i, (fderiv ℝ a x v) ![e i x,J (e i x),w] =
    ∑ i, (fderiv ℝ a x w) ![e i x,J (e i x),v] :=
  trace_symmetric_dual J ha e he e he (fun _ => rfl) hf ht v w

/-- At a normal point, the codifferential of a=d(Jh) is J-invariant.
The local input on the trace is obtained pointwise by trace_dJ_dual,
with the globally defined scalar trace of h. -/
theorem dJ_adj_invariant_dual (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (hh : ContDiffAt ℝ ∞ h x)
    (hc : ∀ᶠ y in 𝓝 x, extDeriv h y = 0) (e : ι → E → E)
    (he : ∀ i, HasFDerivAt (e i) (0 : E →L[ℝ] E) x)
    (q : ι → E → E) (hq : ∀ i, HasFDerivAt (q i) (0 : E →L[ℝ] E) x)
    (heq₀ : ∀ i, q i x = e i x)
    {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    let a := extDeriv (𝕜 := ℝ) (fun y => (h y).compContinuousLinearMap J)
    (∀ᶠ y in 𝓝 x, ∀ w, ∑ i, a y ![e i y,J (q i y),w] = fderiv ℝ f y w) →
    let b := fun v w => -(∑ i,
      ((fderiv ℝ a x (e i x)) ![e i x,v,w] +
       (fderiv ℝ a x (J (e i x))) ![J (e i x),v,w]))
    ∀ v w, b (J v) (J w) = b v w := by
  intro a ht b v w
  let R : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    compContinuousLinearMapCLM J
  have hR : ContDiffAt ℝ ∞ (fun y => (h y).compContinuousLinearMap J) x :=
    R.contDiff.contDiffAt.comp x hh
  have hd := (hR.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let L := alternatizeUncurryFinCLM ℝ E ℝ (n := 2)
  have ha : DifferentiableAt ℝ a x :=
    DifferentiableAt.comp x (g := L) L.differentiableAt hd
  have heq : alternatizeUncurryFin
      ((compContinuousLinearMapCLM J).comp (fderiv ℝ a x)) = 0 := by
    let T : (E [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 3]→L[ℝ] ℝ :=
      compContinuousLinearMapCLM J
    have he : fderiv ℝ (fun y => (a y).compContinuousLinearMap J) x =
        T.comp (fderiv ℝ a x) := (T.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
    have hdJ : extDeriv (𝕜 := ℝ) (fun y => (a y).compContinuousLinearMap J) x = 0 :=
      double_rotation_closed J hJ hh hc
    rw [extDeriv,he] at hdJ
    exact hdJ
  exact codifferential_invariant J hJ (fun i => e i x) (fderiv ℝ a x)
    heq (trace_symmetric_dual J ha e he q hq heq₀ hf ht) v w

theorem dJ_adj_invariant (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E} (hh : ContDiffAt ℝ ∞ h x)
    (hc : ∀ᶠ y in 𝓝 x, extDeriv h y = 0) (e : ι → E → E)
    (he : ∀ i, HasFDerivAt (e i) (0 : E →L[ℝ] E) x)
    {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    let a := extDeriv (𝕜 := ℝ) (fun y => (h y).compContinuousLinearMap J)
    (∀ᶠ y in 𝓝 x, ∀ w, ∑ i, a y ![e i y,J (e i y),w] = fderiv ℝ f y w) →
    let b := fun v w => -(∑ i,
      ((fderiv ℝ a x (e i x)) ![e i x,v,w] +
       (fderiv ℝ a x (J (e i x))) ![J (e i x),v,w]))
    ∀ v w, b (J v) (J w) = b v w :=
  dJ_adj_invariant_dual J hJ hh hc e he e he (fun _ => rfl) hf

end OMA.OfAnalytic
end

/-!
# Moving dual frames, without a moving Gram–Schmidt construction

Only one real orthonormal basis at the chosen point is required. Its
dual for the neighbouring metrics supplies the moving second slot of
a contraction. The factor two from summing a full real basis instead
of one index from each complex pair is common to both sides.
-/
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem dual_frame (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (hl : ∀ v, ∑ i, l i v • e i = v)
    (g : E →L[ℝ] E →L[ℝ] ℝ) (hg : g.IsInvertible) (v : E) :
    ∑ i, g (g.inverse (l i)) v • e i = v := by
  have h (i : ι) : g (g.inverse (l i)) = l i := (hg.inverse_apply_eq.mp rfl).symm
  simp_rw [h]
  exact hl v

theorem dual_stationary [CompleteSpace E]
    {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hi : (g x).IsInvertible)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x)
    (e : E) :
    (g x).inverse (g x e) = e ∧
    HasFDerivAt (fun y => (g y).inverse (g x e)) (0 : E →L[ℝ] E) x := by
  have h := (hi.contDiffAt_map_inverse (n := ∞)).differentiableAt (by simp)
  have h' := (h.hasFDerivAt.comp x hg).clm_apply (hasFDerivAt_const (g x e) x)
  refine ⟨hi.inverse_apply_eq.mpr rfl, ?_⟩
  simpa [Function.comp_def] using h'

theorem contraction_indep (g : E →L[ℝ] E →L[ℝ] ℝ)
    (e f : ι → E) (u v : κ → E)
    (he : ∀ z, ∑ i, g (f i) z • e i = z)
    (hu : ∀ z, ∑ j, g z (u j) • v j = z)
    (F : E → E → ℝ)
    (h1 : ∀ y, ∃ L : E →L[ℝ] ℝ, ∀ x, F x y = L x)
    (h2 : ∀ x, ∃ L : E →L[ℝ] ℝ, ∀ y, F x y = L y) :
    ∑ i, F (e i) (f i) = ∑ j, F (u j) (v j) := by
  have h (i : ι) : F (e i) (f i) =
      ∑ j, g (f i) (u j) * F (e i) (v j) := by
    obtain ⟨L,hL⟩ := h2 (e i)
    have h' := congrArg L (hu (f i))
    simpa only [hL,map_sum,map_smul,smul_eq_mul] using h'.symm
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨L,hL⟩ := h1 (v j)
  have h' := congrArg L (he (u j))
  simpa only [hL,map_sum,map_smul,smul_eq_mul] using h'

theorem dual_contraction {k : ℕ} (g : E →L[ℝ] E →L[ℝ] ℝ)
    (e f : ι → E) (u v : κ → E)
    (he : ∀ z, ∑ i, g (f i) z • e i = z)
    (hu : ∀ z, ∑ j, g z (u j) • v j = z)
    (J : E →L[ℝ] E) (A : E [⋀^Fin (k+2)]→L[ℝ] ℝ) (w : Fin k → E) :
    ∑ i, A (vecCons (e i) (vecCons (J (f i)) w)) =
      ∑ j, A (vecCons (u j) (vecCons (J (v j)) w)) := by
  apply contraction_indep g e f u v he hu
    (fun x y => A (vecCons x (vecCons (J y) w)))
  · intro y
    exact ⟨(ContinuousAlternatingMap.apply ℝ E ℝ (vecCons (J y) w)).comp
      A.curryLeft,fun _ => rfl⟩
  · intro x
    exact ⟨(ContinuousAlternatingMap.apply ℝ E ℝ w).comp
      (((A.curryLeft x).curryLeft).comp J),fun _ => rfl⟩

theorem rotated_frame (g : E →L[ℝ] E →L[ℝ] ℝ) (e : ι → E)
    (he : ∀ z, ∑ i, g z (e i) • e i = z)
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    (hj : ∀ z w, g (J z) (J w) = g z w) (z : E) :
    ∑ i, g z (J (e i)) • J (e i) = z := by
  have hz : J (-J z) = z := by simp [hJ]
  have hh (i : ι) : g z (J (e i)) = g (-J z) (e i) := by
    rw [← hj (-J z),hz]
  simp_rw [hh]
  simpa only [map_sum,map_smul,hz] using congrArg J (he (-J z))

theorem rotated_trace {k : ℕ} (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hgs : ∀ z w, g z w = g w z)
    (e : ι → E) (he : ∀ z, ∑ i, g (e i) z • e i = z)
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    (hj : ∀ z w, g (J z) (J w) = g z w)
    (A : E →L[ℝ] E [⋀^Fin (k+1)]→L[ℝ] ℝ) (w : Fin k → E) :
    ∑ i, (A (e i) (vecCons (e i) w) + A (J (e i)) (vecCons (J (e i)) w)) =
      2 * ∑ i, A (e i) (vecCons (e i) w) := by
  have he' (z : E) : ∑ i, g z (e i) • e i = z := by
    simp_rw [hgs z]
    exact he z
  rw [Finset.sum_add_distrib,two_mul]
  congr 1
  symm
  apply contraction_indep g e e (J ∘ e) (J ∘ e) he
    (rotated_frame g e he' J hJ hj) (fun x y => A x (vecCons y w))
  · intro y
    exact ⟨(ContinuousAlternatingMap.apply ℝ E ℝ (vecCons y w)).comp A,fun _ => rfl⟩
  · intro x
    exact ⟨(ContinuousAlternatingMap.apply ℝ E ℝ w).comp (A x).curryLeft,fun _ => rfl⟩

section Normal

variable [CompleteSpace E] {x : E} (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hi : (g x).IsInvertible) (hs : ∀ v w, g x v w = g x w v)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x)
    (e : ι → E) (he : ∀ z, ∑ i, g x (e i) z • e i = z)
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    (hj : ∀ z w, g x (J z) (J w) = g x z w)

include hi hs hg he hJ hj

/-- Using a single real Parseval frame at the centre. The local scalar
on the right is twice the Kähler trace. -/
theorem normal_trace_dJ {h : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hh : DifferentiableAt ℝ h x)
    (hc : ∀ v, ∑ i, (fderiv ℝ h x (e i)) ![e i,v] = 0) (v : E) :
    ∑ i, extDeriv (fun y => (h y).compContinuousLinearMap J) x ![e i,J (e i),v] =
      fderiv ℝ (fun y => ∑ i, h y ![e i,J ((g y).inverse (g x (e i)))]) x v := by
  refine trace_dJ_dual J hJ hh (fun i _ => e i) (fun _ => hasFDerivAt_const _ _)
    (fun i y => (g y).inverse (g x (e i)))
    (fun i => (dual_stationary hi hg (e i)).2)
    (fun i => (dual_stationary hi hg (e i)).1) ?_ v
  intro w
  exact (rotated_trace (g x) hs e he J hJ hj (fderiv ℝ h x) ![w]).trans
    ((congrArg (fun z : ℝ => 2 * z) (hc w)).trans (mul_zero _))

theorem normal_dJ_adj {h : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hh : ContDiffAt ℝ ∞ h x)
    (hc : ∀ᶠ y in 𝓝 x, extDeriv h y = 0)
    {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    let a := extDeriv (𝕜 := ℝ) (fun y => (h y).compContinuousLinearMap J)
    (∀ᶠ y in 𝓝 x, ∀ w, ∑ i, a y ![e i,J ((g y).inverse (g x (e i))),w] =
      fderiv ℝ f y w) →
    let b := fun v w => -(∑ i, (fderiv ℝ a x (e i)) ![e i,v,w])
    ∀ v w, b (J v) (J w) = b v w := by
  intro a ht b v w
  have h' := dJ_adj_invariant_dual J hJ hh hc (fun i _ => e i)
    (fun _ => hasFDerivAt_const _ _) (fun i y => (g y).inverse (g x (e i)))
    (fun i => (dual_stationary hi hg (e i)).2)
    (fun i => (dual_stationary hi hg (e i)).1) hf ht v w
  have ht' (u z : E) :
      -(∑ i, ((fderiv ℝ a x (e i)) ![e i,u,z] +
        (fderiv ℝ a x (J (e i))) ![J (e i),u,z])) = 2 * b u z := by
    unfold b
    rw [mul_neg]
    exact congrArg Neg.neg (rotated_trace (g x) hs e he J hJ hj (fderiv ℝ a x) ![u,z])
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    ((ht' (J v) (J w)).symm.trans (h'.trans (ht' v w)))

end Normal
end OMA.OfAnalytic
end

/-!
# Coordinate independence of the dual-frame contractions
-/
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem transpose_frame (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : g.IsInvertible) (e f : ι → E)
    (he : ∀ z, ∑ i, g (f i) z • e i = z) (w : E) :
    ∑ i, g w (e i) • f i = w := by
  have hinj : Function.Injective g := by
    obtain ⟨l,rfl⟩ := hi
    exact l.injective
  apply hinj
  ext1 z
  rw [map_sum,_root_.sum_apply]
  have h := congrArg (g w) (he z)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,_root_.smul_apply,smul_eq_mul,mul_comm]

theorem pull_frame (g g' : E →L[ℝ] E →L[ℝ] ℝ) (e f : ι → E)
    (he : ∀ z, ∑ i, g' (f i) z • e i = z)
    (T : E →L[ℝ] E) (ht : Function.Surjective T)
    (hg : ∀ x y, g' x y = g (T x) (T y)) (w : E) :
    ∑ i, g (T (f i)) w • T (e i) = w := by
  obtain ⟨z,rfl⟩ := ht w
  simp_rw [← hg]
  simpa only [map_sum,map_smul] using congrArg T (he z)

theorem pull_trace {k : ℕ} (J : E →L[ℝ] E) (g g' : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : g.IsInvertible)
    (e f : ι → E) (u v : κ → E)
    (he : ∀ z, ∑ i, g (f i) z • e i = z)
    (hu : ∀ z, ∑ j, g' (v j) z • u j = z)
    (T : E →L[ℝ] E) (ht : Function.Surjective T)
    (hg : ∀ x y, g' x y = g (T x) (T y))
    (hj : ∀ z, T (J z) = J (T z))
    (A : E [⋀^Fin (k+2)]→L[ℝ] ℝ) (w : Fin k → E) :
    ∑ j, A.compContinuousLinearMap T (vecCons (u j) (vecCons (J (v j)) w)) =
    ∑ i, A (vecCons (e i) (vecCons (J (f i)) (T ∘ w))) := by
  have h := pull_frame g g' u v hu T ht hg
  rw [dual_contraction g e f (T ∘ u) (T ∘ v) he (transpose_frame g hi _ _ h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg A
  funext l
  refine Fin.cases rfl (fun l => Fin.cases ?_ (fun _ => rfl) l) l
  exact hj (v j)

theorem metric_stationary {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hd : DifferentiableAt ℝ g x)
    (hg : ∀ v w, HasFDerivAt (fun y => g y v w) (0 : E →L[ℝ] ℝ) x) :
    HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x := by
  have hz : fderiv ℝ g x = 0 := by
    ext1 u
    ext1 v
    ext1 w
    have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
      (hasFDerivAt_const w x)
    have hh := DFunLike.congr_fun (h.unique (hg v w)) u
    simpa using hh
  exact hz ▸ hd.hasFDerivAt

theorem norm_trace_smooth [CompleteSpace E] {r : ℕ∞ω}
    (e : ι → E) (l : ι → E →L[ℝ] ℝ) (J : E →L[ℝ] E)
    {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hi : (g x).IsInvertible) (hg : ContDiffAt ℝ r g x)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hh : ContDiffAt ℝ r h x) :
    ContDiffAt ℝ r (fun y => ∑ i, h y ![e i,J ((g y).inverse (l i))]) x := by
  have hgi := (hi.contDiffAt_map_inverse (n := r)).comp x hg
  let C := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
    (n := 1)).toContinuousLinearMap
  let D := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
    (n := 0)).toContinuousLinearMap
  let V := ContinuousAlternatingMap.apply ℝ E ℝ (![] : Fin 0 → E)
  apply ContDiffAt.sum
  intro i _
  have hv := J.contDiff.contDiffAt.comp x (hgi.clm_apply (contDiffAt_const (c := l i)))
  have he := (C.contDiff.contDiffAt.comp x hh).clm_apply (contDiffAt_const (c := e i))
  exact V.contDiff.contDiffAt.comp x ((D.contDiff.contDiffAt.comp x he).clm_apply hv)

theorem invertible_near [CompleteSpace E] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {L : E → E →L[ℝ] F}
    (hi : (L x).IsInvertible) (hL : ContinuousAt L x) :
    ∀ᶠ y in 𝓝 x, (L y).IsInvertible :=
  hL (ContinuousLinearEquiv.isOpen.mem_nhds hi)

theorem rotated_pull (J : E →L[ℝ] E) (h : E → E [⋀^Fin 2]→L[ℝ] ℝ)
    {φ : E → E} (hp : ContDiff ℝ ∞ φ)
    (hj : ∀ z v, fderiv ℝ φ z (J v) = J (fderiv ℝ φ z v))
    {x : E} (hh : DifferentiableAt ℝ h (φ x)) :
    let H := fun z => (h (φ z)).compContinuousLinearMap (fderiv ℝ φ z)
    extDeriv (fun z => (H z).compContinuousLinearMap J) x =
      (extDeriv (fun y => (h y).compContinuousLinearMap J) (φ x)).compContinuousLinearMap
        (fderiv ℝ φ x) := by
  intro H
  let R : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM J
  have hR : DifferentiableAt ℝ (fun y => (h y).compContinuousLinearMap J) (φ x) :=
    R.differentiableAt.comp (φ x) hh
  rw [← extDeriv_pullback hR hp.contDiffAt
    (by simp; exact WithTop.coe_le_coe.mpr le_top)]
  apply congrArg (fun b => extDeriv (𝕜 := ℝ) b x)
  funext z
  ext1 v
  simp only [H,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (h (φ z))
  funext i
  exact hj z (v i)

/-- Compute the trace identity at an arbitrary chart point x by changing to
normal coordinates at x. The last input is the vanishing negative trace
from the local adjoint, evaluated only at the normal center. -/
theorem trace_from_normal [CompleteSpace E]
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    {x : E} (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (hl : ∀ z, ∑ i, l i z • e i = z)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hh : ContDiffAt ℝ 1 h x)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hi : (g x).IsInvertible) (hg : ContDiffAt ℝ 1 g x)
    {φ : E → E} (hp : ContDiff ℝ ∞ φ) (h0 : φ 0 = x)
    (hd : fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ E)
    (hj : ∀ z v, fderiv ℝ φ z (J v) = J (fderiv ℝ φ z v))
    (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ᶠ z in 𝓝 (0:E), ∀ v w,
      G z v w = g (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w))
    (hs : ∀ v w, G 0 v w = G 0 w v)
    (hiso : ∀ v w, G 0 (J v) (J w) = G 0 v w)
    (hn : HasFDerivAt G (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) 0)
    (u : κ → E) (hu : ∀ z, ∑ j, G 0 (u j) z • u j = z)
    (hc : ∀ w, ∑ j, (fderiv ℝ (fun z =>
      (h (φ z)).compContinuousLinearMap (fderiv ℝ φ z)) 0 (u j)) ![u j,w] = 0) (w : E) :
    ∑ i, extDeriv (fun y => (h y).compContinuousLinearMap J) x
        ![e i,J ((g x).inverse (l i)),w] =
      fderiv ℝ (fun y => ∑ i, h y ![e i,J ((g y).inverse (l i))]) x w := by
  let f := fun y => ∑ i, h y ![e i,J ((g y).inverse (l i))]
  have hf : DifferentiableAt ℝ f (φ 0) := by
    rw [h0]
    exact (norm_trace_smooth e l J hi hg hh).differentiableAt one_ne_zero
  have hG0 : G 0 = g x := by
    ext1 v
    ext1 z
    rw [hG.self_of_nhds,h0,hd]
    rfl
  have hGi : (G 0).IsInvertible := hG0.symm ▸ hi
  have hp0 : (fderiv ℝ φ 0).IsInvertible := by
    rw [hd]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  have hφ := (hp.fderiv_right (m := ∞) (by simp)).continuous.continuousAt (x := 0)
  have hp' := invertible_near hp0 hφ
  have hhc : DifferentiableAt ℝ h (φ 0) := h0.symm ▸ hh.differentiableAt one_ne_zero
  let H := fun z => (h (φ z)).compContinuousLinearMap (fderiv ℝ φ z)
  have hH : DifferentiableAt ℝ H 0 :=
    (hhc.comp 0 (hp.differentiable (by simp) 0)).continuousAlternatingMapCompContinuousLinearMap
      ((hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0)
  have f' : (fun z => ∑ j, H z ![u j,J ((G z).inverse (G 0 (u j)))]) =ᶠ[𝓝 0]
      f ∘ φ := by
    have hgi := invertible_near hi hg.continuousAt
    have hφ0 : Tendsto φ (𝓝 0) (𝓝 x) := h0 ▸ hp.continuous.continuousAt (x := 0)
    filter_upwards [hG,invertible_near hGi hn.continuousAt,hp',hφ0.eventually hgi]
      with z hz hzi hdz hti
    have hpull := pull_trace J (g (φ z)) (G z) hti e _ u _ (dual_frame e l hl _ hti)
      (dual_frame u _ hu _ hzi) (fderiv ℝ φ z) hdz.surjective hz (hj z) (h (φ z)) ![]
    have hn : fderiv ℝ φ z ∘ (![] : Fin 0 → E) = ![] := Subsingleton.elim _ _
    rw [hn] at hpull
    exact hpull
  have eq := normal_trace_dJ G hGi hs hn u hu J hJ hiso hH hc w
  rw [f'.fderiv_eq,fderiv_comp 0 hf (hp.differentiable (by simp) 0),hd,h0,
    ContinuousLinearMap.comp_id] at eq
  let a := extDeriv (𝕜 := ℝ) (fun y => (h y).compContinuousLinearMap J)
  have ep : extDeriv (fun z => (H z).compContinuousLinearMap J) 0 =
      (a (φ 0)).compContinuousLinearMap (fderiv ℝ φ 0) :=
    rotated_pull J h hp hj hhc
  rw [ep] at eq
  have hz := pull_trace J (g (φ 0)) (G 0) (h0.symm ▸ hi) e _ u _
    (dual_frame e l hl _ (h0.symm ▸ hi)) hu
    (fderiv ℝ φ 0) hp0.surjective hG.self_of_nhds (hj 0) (a (φ 0)) ![w]
  rw [h0,hd] at hz eq
  exact hz.symm.trans eq

theorem pull_metric_stationary
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {φ : E → E} (hp : ContDiff ℝ ∞ φ)
    (hg : DifferentiableAt ℝ g (φ 0))
    (hn : ∀ v w, HasFDerivAt
      (fun z => g (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) (0 : E →L[ℝ] ℝ) 0) :
    ∃ G : E → E →L[ℝ] E →L[ℝ] ℝ, (∀ z v w,
      G z v w = g (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) ∧
      HasFDerivAt G (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) 0 := by
  let L := (ContinuousLinearMap.compL ℝ E E ℝ).flip
  let G := fun z => (L (fderiv ℝ φ z)).comp ((g (φ z)).comp (fderiv ℝ φ z))
  have hd := (hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0
  have hG : DifferentiableAt ℝ G 0 :=
    (L.differentiableAt.comp 0 hd).clm_comp
      ((hg.comp 0 (hp.differentiable (by simp) 0)).clm_comp hd)
  exact ⟨G,fun _ _ _ => rfl,metric_stationary hG hn⟩

end OMA.OfAnalytic
end

/-!
# Finite frame pairing with an exterior derivative

In a real orthonormal frame the normalization 1/k! counts each
ordered k-frame slot assignment exactly as required by the metric.
The identity itself holds for arbitrary vectors in any real space.
-/
noncomputable section
open Set Filter ContinuousAlternatingMap
open scoped Topology ContDiff
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] {k : ℕ}

private theorem frame_slot (e : ι → E) (A : E [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (D : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) (i : Fin (k+1)) :
    ∑ v : Fin (k+1) → ι, A (e ∘ v) *
      ((-1:ℤ)^(i:ℕ) • D ((e ∘ v) i) (i.removeNth (e ∘ v))) =
    ∑ j, ∑ u : Fin k → ι, A (Matrix.vecCons (e j) (e ∘ u)) * D (e j) (e ∘ u) := by
  rw [← Equiv.sum_comp (i.insertNthEquiv (fun _ => ι)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
  have he : e ∘ i.insertNth j u = i.insertNth (e j) (e ∘ u) := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp
    · ext1 t
      simp [Fin.removeNth]
  change A (e ∘ i.insertNth j u) *
    ((-1:ℤ)^(i:ℕ) • D ((e ∘ i.insertNth j u) i) (i.removeNth (e ∘ i.insertNth j u))) = _
  rw [he,Fin.insertNth_apply_same,Fin.removeNth_insertNth,mul_smul_comm,
    ← smul_mul_assoc,neg_one_pow_smul_map_insertNth]

theorem frame_adjoint (e : ι → E) (A : E [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (D : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ v : Fin (k+1) → ι, A (e ∘ v) * alternatizeUncurryFin D (e ∘ v)) /
      ((k+1).factorial:ℝ) =
    (∑ j, ∑ u : Fin k → ι, A (Matrix.vecCons (e j) (e ∘ u)) * D (e j) (e ∘ u)) /
      (k.factorial:ℝ) := by
  simp_rw [alternatizeUncurryFin_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [frame_slot e A D]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ,
    Nat.cast_mul]
  field_simp

end OMA.OfAnalytic
end

/-!
# The coordinate expression of a formal adjoint

A is the metric-density pairing with the test derivative. Integration
by parts against a compactly supported test b gives an explicit row
in the dual of the coefficient space. No metric inverse is needed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E V ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem coordinate_expand (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ x, ∑ i, l i x • e i = x) (D : E →L[ℝ] V) :
    (∑ i, (l i).smulRight (D (e i))) = D := by
  ext1 x
  rw [_root_.sum_apply]
  have h := congrArg D (he x)
  simp only [map_sum,map_smul] at h
  exact h

open ContinuousAlternatingMap

variable {k : ℕ}

theorem pointwise_adjoint [DecidableEq ι] (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (hl : ∀ i j, l i (e j) = if i = j then 1 else 0)
    (b : E [⋀^Fin k]→L[ℝ] ℝ) (a : E → E [⋀^Fin (k+1)]→L[ℝ] ℝ) (x : E)
    (A : E → (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) → ℝ)
    (hA : ∀ v D, A v D =
      (∑ u : Fin (k+1) → ι, fderiv ℝ a x v (e ∘ u) * alternatizeUncurryFin D (e ∘ u)) /
      ((k+1).factorial:ℝ)) :
    -(∑ i, (A (e i)) ((l i).smulRight b)) =
      (∑ u : Fin k → ι,
        (-(∑ i, fderiv ℝ a x (e i) (Matrix.vecCons (e i) (e ∘ u)))) * b (e ∘ u)) /
        (k.factorial:ℝ) := by
  simp_rw [hA,frame_adjoint,ContinuousLinearMap.smulRight_apply,hl]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,ite_mul,one_mul,zero_mul,mul_ite_zero]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := Finset.univ),
    Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
  simp_rw [neg_mul,Finset.sum_mul,Finset.sum_neg_distrib]
  rw [← Finset.sum_div,Finset.sum_comm,neg_div]

/-- In normal coordinates the metric-density row is stationary. -/
theorem metric_row {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {A : E → V →L[ℝ] G} {a : E → V}
    (hA : HasFDerivAt A (0 : E →L[ℝ] V →L[ℝ] G) x)
    (ha : DifferentiableAt ℝ a x) (v : E) :
    fderiv ℝ (fun y => A y (a y)) x v = A x (fderiv ℝ a x v) := by
  rw [(hA.clm_apply ha.hasFDerivAt).fderiv]
  simp

/-- The negative derivative row of the adjoint gives the negative trace
contraction at a stationary normal point in all degrees. -/
theorem normal_adjoint {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [DecidableEq ι] (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (hl : ∀ i j, l i (e j) = if i = j then 1 else 0)
    (L : (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] G →L[ℝ] ℝ)
    {x : E} {A : E → (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] G}
    {a : E → E [⋀^Fin (k+1)]→L[ℝ] ℝ}
    (hA : HasFDerivAt A (0 : E →L[ℝ] (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] G) x)
    (ha : DifferentiableAt ℝ a x)
    (hL : ∀ D z, L D (A x z) =
      (∑ u : Fin (k+1) → ι, z (e ∘ u) * alternatizeUncurryFin D (e ∘ u)) /
        ((k+1).factorial:ℝ)) (b : E [⋀^Fin k]→L[ℝ] ℝ) :
    -(∑ i, L ((l i).smulRight b) (fderiv ℝ (fun y => A y (a y)) x (e i))) =
      (∑ u : Fin k → ι,
        (-(∑ i, fderiv ℝ a x (e i) (Matrix.vecCons (e i) (e ∘ u)))) * b (e ∘ u)) /
        (k.factorial:ℝ) := by
  apply pointwise_adjoint e l hl b a x
    (fun v D => L D (fderiv ℝ (fun y => A y (a y)) x v))
  intro v D
  rw [metric_row hA ha,hL]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem ibp_sum {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : ι → E) (B : ι → V →L[ℝ] G →L[ℝ] ℝ)
    {b : E → V} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (A : E → G) (ha : ∀ x ∈ tsupport b, ContDiffAt ℝ ∞ A x) :
    (∫ x, ∑ i, B i (fderiv ℝ b x (e i)) (A x) ∂μ) =
      ∫ x, -(∑ i, B i (b x) (fderiv ℝ A x (e i))) ∂μ := by
  have h1 (i : ι) : Integrable (fun x => B i (fderiv ℝ b x (e i)) (A x)) μ :=
    integrable_pair (B i) ((hb.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
      continuous_const) (hs.fderiv_apply ℝ (e i)) (fun x hx =>
        (ha x (tsupport_fderiv_apply_subset ℝ (e i) hx)).continuousAt)
  have h2 (i : ι) : Integrable (fun x => B i (b x) (fderiv ℝ A x (e i))) μ :=
    integrable_pair (B i) hb.continuous hs (fun x hx =>
      ((ha x hx).fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const)
  rw [integral_neg,integral_finsetSum _ (fun i _ => h1 i),
      integral_finsetSum _ (fun i _ => h2 i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp_bilinear (B i) (e i) hb hs ha

theorem coordinate_adjoint {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (E →L[ℝ] V) →L[ℝ] G →L[ℝ] ℝ)
    (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ x, ∑ i, l i x • e i = x)
    {b : E → V} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (A : E → G)
    (ha : ∀ x ∈ tsupport b, ContDiffAt ℝ ∞ A x) :
    (∫ x, L (fderiv ℝ b x) (A x) ∂μ) =
      ∫ x, -(∑ i, L ((l i).smulRight (b x)) (fderiv ℝ A x (e i))) ∂μ := by
  let B : ι → V →L[ℝ] G →L[ℝ] ℝ :=
    fun i => L.comp ((ContinuousLinearMap.smulRightL ℝ E V) (l i))
  have hx : (fun x => L (fderiv ℝ b x) (A x)) =
      (fun x => ∑ i, B i (fderiv ℝ b x (e i)) (A x)) := by
    ext1 x
    conv_lhs => rw [← coordinate_expand e l he (fderiv ℝ b x),_root_.map_sum,_root_.sum_apply]
    rfl
  have hy : (fun x => -(∑ i, L ((l i).smulRight (b x)) (fderiv ℝ A x (e i)))) =
      (fun x => -(∑ i, B i (b x) (fderiv ℝ A x (e i)))) := by
    ext1 x
    congr 1
  rw [hx,hy]
  exact ibp_sum (μ := μ) (G := G) e B hb hs A ha

end OMA.OfAnalytic
end

/-!
# A local criterion for the J-invariance of the codifferential of d(Jh)

In a holomorphic chart normal at x, each nearby point admits a
reparametrization into normal coordinates. The vanishing trace of the
derivative of h is only asked in those normal coordinates. No hypothesis
on the trace of d(Jh), or on its derivatives, is needed.
-/
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology RealInnerProductSpace
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι]

theorem local_kahler [CompleteSpace E]
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    {x : E} {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hh : ContDiffAt ℝ ∞ h x)
    (hc : ∀ᶠ y in 𝓝 x, extDeriv h y = 0)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hi : (g x).IsInvertible) (hg : ContDiffAt ℝ ∞ g x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = g y w v)
    (hj : ∀ᶠ y in 𝓝 x, ∀ v w, g y (J v) (J w) = g y v w)
    (h0 : ∀ v w, HasFDerivAt (fun y => g y v w) (0 : E →L[ℝ] ℝ) x)
    (e : ι → E) (he : ∀ v, ∑ i, g x (e i) v • e i = v)
    (hN : ∀ᶠ y in 𝓝 x, ∃ (φ : E → E) (u : ι → E),
      ContDiff ℝ ∞ φ ∧ φ 0 = y ∧
      fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ z v, fderiv ℝ φ z (J v) = J (fderiv ℝ φ z v)) ∧
      (∀ v w, HasFDerivAt (fun z =>
        g (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) (0 : E →L[ℝ] ℝ) 0) ∧
      (∀ z, ∑ i, g y (u i) z • u i = z) ∧
      (∀ w, ∑ i, (fderiv ℝ (fun z =>
        (h (φ z)).compContinuousLinearMap (fderiv ℝ φ z)) 0 (u i)) ![u i,w] = 0)) :
    let a := extDeriv (𝕜 := ℝ) (fun y => (h y).compContinuousLinearMap J)
    let b := fun v w => -(∑ i, (fderiv ℝ a x (e i)) ![e i,v,w])
    ∀ v w, b (J v) (J w) = b v w := by
  intro a b
  have hf := norm_trace_smooth e (fun i => g x (e i)) J hi hg hh
  have hn := metric_stationary (hg.differentiableAt (by simp)) h0
  apply normal_dJ_adj g hi hs.self_of_nhds hn e he J hJ hj.self_of_nhds hh hc hf
  have hh' := (hh.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hg' := (hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [hN,hh',hg',invertible_near hi hg.continuousAt,hs,hj]
    with y hy hyh hyg hyi hys hyj
  obtain ⟨φ,u,hp,hpy,hd,hJp,hnp,hu,htr⟩ := hy
  obtain ⟨G,hG,hGn⟩ := pull_metric_stationary hp
    (show DifferentiableAt ℝ g (φ 0) by rw [hpy]; exact hyg.differentiableAt one_ne_zero) hnp
  have hG0 : G 0 = g y := by
    ext1 v
    ext1 w
    rw [hG,hpy,hd]
    rfl
  exact trace_from_normal J hJ e (fun i => g x (e i)) he hyh hyi hyg hp hpy hd hJp
    G (Eventually.of_forall hG) (by rw [hG0]; exact hys) (by rw [hG0]; exact hyj)
    hGn u (by rw [hG0]; exact hu) htr

/-- The last global argument needs a single adjoint identity, applied
to the test J h - h, once J fixes that adjoint. -/
theorem adjoint_zero {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (J : H →ₗᵢ[ℝ] H) (h b : H) (a : K) (hb : J b = b)
    (hadj : ⟪a,a⟫ = ⟪J h - h, b⟫) : a = 0 := by
  have he : ⟪J h,b⟫ = ⟪h,b⟫ := by
    simpa only [hb] using J.inner_map_map h b
  rw [inner_sub_left,he,sub_self] at hadj
  exact inner_self_eq_zero.mp hadj

end OMA.OfAnalytic
end

/-!
# Metric on k-forms by a fixed frame and a moving dual frame
-/
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι κ : Type} [Fintype ι] [Fintype κ] {k : ℕ}

theorem alternating_finite [FiniteDimensional ℝ E] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (p : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin p]→L[ℝ] F) := by
  induction p with
  | zero =>
    let L := ContinuousAlternatingMap.apply ℝ E F (![] : Fin 0 → E)
    apply FiniteDimensional.of_injective L.toLinearMap
    intro a b hab
    ext1 v
    rw [show v = ![] from Subsingleton.elim _ _]
    exact hab
  | succ n ih =>
    let L := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)
    exact FiniteDimensional.of_injective L.toLinearMap L.injective

private theorem frame_cons (e f : ι → E) (a b : E [⋀^Fin (k+1)]→L[ℝ] ℝ) :
    ∑ v : Fin (k+1) → ι, a (e ∘ v) * b (f ∘ v) =
    ∑ i, ∑ w : Fin k → ι, a.curryLeft (e i) (e ∘ w) * b.curryLeft (f i) (f ∘ w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => ι)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  have he (t : ι → E) :
      t ∘ Fin.consEquiv (fun _ : Fin (k+1) => ι) (i,w) = vecCons (t i) (t ∘ w) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [he e,he f]
  rfl

theorem form_pair_indep (g : E →L[ℝ] E →L[ℝ] ℝ)
    (e f : ι → E) (u v : κ → E)
    (he : ∀ z, ∑ i, g (f i) z • e i = z)
    (hu : ∀ z, ∑ j, g z (u j) • v j = z)
    (a b : E [⋀^Fin k]→L[ℝ] ℝ) :
    ∑ w : Fin k → ι, a (e ∘ w) * b (f ∘ w) =
      ∑ w : Fin k → κ, a (u ∘ w) * b (v ∘ w) := by
  induction k with
  | zero =>
    simp only [Fintype.sum_unique]
    congr 2 <;> apply Subsingleton.elim
  | succ n ih =>
    rw [frame_cons,frame_cons]
    simp_rw [ih]
    rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset κ))]
    refine Finset.sum_congr rfl fun w _ => ?_
    apply contraction_indep g e f u v he hu (fun x y =>
      a.curryLeft x (u ∘ w) * b.curryLeft y (v ∘ w))
    · intro y
      let L := (ContinuousAlternatingMap.apply ℝ E ℝ (u ∘ w)).comp a.curryLeft
      exact ⟨L.smulRight (b.curryLeft y (v ∘ w)),fun _ => rfl⟩
    · intro x
      let L := (ContinuousAlternatingMap.apply ℝ E ℝ (v ∘ w)).comp b.curryLeft
      exact ⟨a.curryLeft x (u ∘ w) • L,fun _ => rfl⟩

theorem form_pair_rotate (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hgs : ∀ z w, g z w = g w z)
    (e : ι → E) (he : ∀ z, ∑ i, g (e i) z • e i = z)
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    (hj : ∀ z w, g (J z) (J w) = g z w)
    (a b : E [⋀^Fin k]→L[ℝ] ℝ) :
    ∑ w : Fin k → ι, a.compContinuousLinearMap J (e ∘ w) *
        b.compContinuousLinearMap J (e ∘ w) =
      ∑ w : Fin k → ι, a (e ∘ w) * b (e ∘ w) := by
  have he' (z : E) : ∑ i, g z (e i) • e i = z := by
    simp_rw [hgs z]
    exact he z
  exact (form_pair_indep g e e (J ∘ e) (J ∘ e) he (rotated_frame g e he' J hJ hj)
    a b).symm

theorem pairing_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (e : ι → E) (p : ℕ) (P : V →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ) :
    ∃ M : (ℝ × (ι → E)) → V →L[ℝ]
        V →L[ℝ] ℝ,
    ContDiff ℝ ∞ M ∧
      ∀ r q a b, M (r,q) a b =
      r * ((∑ w : Fin p → ι, P a (e ∘ w) * P b (q ∘ w)) / (p.factorial:ℝ)) := by
  let W := fun w => (ContinuousAlternatingMap.apply ℝ E ℝ (ι := Fin p) w).comp P
  let M : (ℝ × (ι → E)) → V →L[ℝ]
        V →L[ℝ] ℝ :=
    fun z => z.1 • ((p.factorial:ℝ)⁻¹ •
      ∑ w : Fin p → ι, (W (e ∘ w)).smulRight (W (z.2 ∘ w)))
  have h (z : ℝ × (ι → E)) (a b : V) : M z a b =
      z.1 * ((∑ w : Fin p → ι, P a (e ∘ w) * P b (z.2 ∘ w)) / (p.factorial:ℝ)) := by
    simp only [M,_root_.smul_apply,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      smul_eq_mul,div_eq_inv_mul]
    rfl
  refine ⟨M,?_,fun r q a b => h (r,q) a b⟩
  apply contDiff_clm_apply_iff.mpr
  intro a
  apply contDiff_clm_apply_iff.mpr
  intro b
  simp_rw [h]
  refine contDiff_fst.mul (ContDiff.div_const (ContDiff.sum ?_) _)
  intro w _
  apply contDiff_const.mul
  refine (P b).toContinuousMultilinearMap.contDiff.comp
    (f := fun z : ℝ × (ι → E) => z.2 ∘ w) (contDiff_pi.mpr ?_)
  intro i
  exact contDiff_pi.mp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × (ι → E) → ι → E)) (w i)

/-- At a normal point both the inverse metric and density are stationary,
so the form metric-density row has zero derivative in all degrees. -/
theorem pairing_normal [CompleteSpace E] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : ι → E) (p : ℕ) (P : V →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ)
    {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hi : (g x).IsInvertible)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x)
    {ρ : E → ℝ} (hr : HasFDerivAt ρ (0 : E →L[ℝ] ℝ) x) :
    ∃ M : E → V →L[ℝ] V →L[ℝ] ℝ,
      HasFDerivAt M (0 : E →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) x ∧
      (∀ y, (g y).IsInvertible → ContDiffAt ℝ ∞ g y → ContDiffAt ℝ ∞ ρ y →
        ContDiffAt ℝ ∞ M y) ∧
      ∀ y a b, M y a b =
        ρ y * ((∑ w : Fin p → ι, P a (e ∘ w) *
          P b (fun j => (g y).inverse (g x (e (w j))))) / (p.factorial:ℝ)) := by
  obtain ⟨N,hN,hN'⟩ := pairing_smooth e p P
  let q := fun y i => (g y).inverse (g x (e i))
  let f := fun y => (ρ y,q y)
  have hq : HasFDerivAt q (0 : E →L[ℝ] ι → E) x := by
    exact (hasFDerivAt_pi (φ := fun i y => q y i)
      (φ' := fun _ => (0 : E →L[ℝ] E))).mpr
      (fun i => (dual_stationary hi hg (e i)).2)
  have hf : HasFDerivAt f (0 : E →L[ℝ] ℝ × (ι → E)) x := hr.prodMk hq
  refine ⟨N ∘ f,?_,?_,fun y a b => hN' (ρ y) (q y) a b⟩
  · simpa using ((hN.differentiable (by simp) (f x)).hasFDerivAt.comp x hf)
  · intro y h1 h2 h3
    have h4 := (h1.contDiffAt_map_inverse (n := ∞)).comp y h2
    apply hN.contDiffAt.comp y
    exact h3.prodMk (contDiffAt_pi.mpr fun i =>
      h4.clm_apply (contDiffAt_const (c := g x (e i))))

theorem volume_smooth [DecidableEq ι] (e : ι → E) :
    ContDiff ℝ ∞ (fun g : E →L[ℝ] E →L[ℝ] ℝ =>
      (Matrix.of (fun i j => g (e i) (e j))).det) := by
  simp_rw [Matrix.det_apply',Matrix.of_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ => (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const

theorem volume_normal [DecidableEq ι] (e : ι → E)
    {x : E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (he : ∀ i j, g x (e i) (e j) = if i = j then 1 else 0)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x) :
    let ρ := fun y => √(Matrix.of (fun i j => g y (e i) (e j))).det
    ρ x = 1 ∧ HasFDerivAt ρ (0 : E →L[ℝ] ℝ) x ∧
      ∀ᶠ y in 𝓝 x, 0 < ρ y ∧ (ContDiffAt ℝ ∞ g y → ContDiffAt ℝ ∞ ρ y) := by
  intro ρ
  let d := fun r : E →L[ℝ] E →L[ℝ] ℝ =>
    (Matrix.of (fun i j => r (e i) (e j))).det
  have hx : d (g x) = 1 := by
    have hm : Matrix.of (fun i j => g x (e i) (e j)) = (1 : Matrix ι ι ℝ) := by
      ext i j
      rw [Matrix.of_apply,he,Matrix.one_apply]
    simp [d,hm]
  have hd : ContDiff ℝ ∞ d := volume_smooth e
  have h := (hd.contDiffAt.sqrt (by rw [hx]; exact one_ne_zero)).differentiableAt (by simp)
  have hp : 0 < d (g x) := by rw [hx]; exact one_pos
  refine ⟨show √(d (g x)) = 1 by rw [hx,Real.sqrt_one],?_,?_⟩
  · simpa [ρ,d,Function.comp_def] using h.hasFDerivAt.comp x hg
  · filter_upwards [(hd.continuous.continuousAt.comp hg.continuousAt).eventually
        (lt_mem_nhds hp)] with y hy
    exact ⟨Real.sqrt_pos.2 hy,fun hs => (hd.contDiffAt.comp y hs).sqrt (ne_of_gt hy)⟩

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace OMA.OfAnalytic

private theorem positive_frame_aux {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ x y, g x y = g y x) (hp : ∀ x ≠ 0, 0 < g x x) :
    ∃ e : Fin (Module.finrank ℝ V) → V,
      (∀ x, ∑ i, g (e i) x • e i = x) ∧
      ∀ i j, g (e i) (e j) = if i = j then 1 else 0 := by
  let c : InnerProductSpace.Core ℝ V := {
    inner := fun x y => g x y
    conj_inner_symm := fun x y => hs y x
    re_inner_nonneg := by
      intro x
      change 0 ≤ g x x
      by_cases hx : x = 0
      · simp [hx]
      · exact (hp x hx).le
    add_left := fun x y z => by rw [map_add]; rfl
    smul_left := fun x y a => by change g (a • x) y = _; rw [map_smul]; rfl
    definite := fun x hx => by
      by_contra h
      exact (hp x h).ne' hx }
  let n : NormedAddCommGroup V := c.toNormedAddCommGroup
  let b : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  let e := stdOrthonormalBasis ℝ V
  refine ⟨e,?_,orthonormal_iff_ite.mp e.orthonormal⟩
  intro x
  have he := e.sum_repr x
  simp_rw [OrthonormalBasis.repr_apply_apply] at he
  exact he

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem positive_frame [FiniteDimensional ℝ E]
    (g : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x ≠ 0, 0 < g x x) :
    ∃ e : Fin (Module.finrank ℝ E) → E,
      (∀ x, ∑ i, g (e i) x • e i = x) ∧
      ∀ i j, g (e i) (e j) = if i = j then 1 else 0 :=
  positive_frame_aux ((ContinuousLinearMap.coeLM ℝ).comp g.toLinearMap) hs hp

theorem positive_invertible [FiniteDimensional ℝ E]
    (g : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x ≠ 0, 0 < g x x) : g.IsInvertible := by
  obtain ⟨e,he,_⟩ := positive_frame g hs hp
  have hinj : Function.Injective g := by
    intro x y h
    by_contra hxy
    have h0 := hp (x-y) (sub_ne_zero.mpr hxy)
    simp [map_sub,h] at h0
  have hsur : Function.Surjective g := by
    intro f
    refine ⟨∑ i, f (e i) • e i,?_⟩
    ext1 x
    rw [map_sum,_root_.sum_apply]
    have hh := congrArg f (he x)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    refine Eq.trans ?_ hh
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,_root_.smul_apply,smul_eq_mul,mul_comm]
  exact ⟨(LinearEquiv.ofBijective g.toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv,rfl⟩

variable {ι : Type} [Fintype ι] {k : ℕ}

theorem frame_detect (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ v, ∑ i, l i v • e i = v)
    {a : E [⋀^Fin k]→L[ℝ] ℝ} (ha : ∀ w : Fin k → ι, a (e ∘ w) = 0) :
    a = 0 := by
  ext1 v
  have hv : (fun j => ∑ i, l i (v j) • e i) = v := funext fun j => he (v j)
  rw [← hv,a.map_sum (fun j i => l i (v j) • e i)]
  exact Finset.sum_eq_zero fun w _ => by
    erw [a.map_smul_univ (fun j => l (w j) (v j)) (e ∘ w),ha,smul_zero]

theorem frame_norm_pos (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ v, ∑ i, l i v • e i = v)
    {a : E [⋀^Fin k]→L[ℝ] ℝ} (ha : a ≠ 0) :
    0 < (∑ w : Fin k → ι, a (e ∘ w) * a (e ∘ w)) / (k.factorial:ℝ) := by
  obtain ⟨w,hw⟩ := not_forall.mp (mt (frame_detect e l he) ha)
  exact div_pos (Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨w,Finset.mem_univ _,mul_self_pos.mpr hw⟩) (by exact_mod_cast Nat.factorial_pos k)

theorem contraction_form (e : ι → E)
    (A : E →L[ℝ] E [⋀^Fin (k+1)]→L[ℝ] ℝ) :
    ∃ b : E [⋀^Fin k]→L[ℝ] ℝ, ∀ v,
      b v = -(∑ i, A (e i) (vecCons (e i) v)) := by
  refine ⟨-(∑ i, (A (e i)).curryLeft (e i)),?_⟩
  intro v
  rw [ContinuousAlternatingMap.neg_apply,ContinuousAlternatingMap.sum_apply]
  rfl

theorem form_pair_difference (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hgs : ∀ z w, g z w = g w z)
    (e : ι → E) (he : ∀ z, ∑ i, g (e i) z • e i = z)
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    (hj : ∀ z w, g (J z) (J w) = g z w)
    (a b : E [⋀^Fin k]→L[ℝ] ℝ) (hb : b.compContinuousLinearMap J = b) :
    (∑ w : Fin k → ι, b (e ∘ w) * (a.compContinuousLinearMap J - a) (e ∘ w)) /
      (k.factorial:ℝ) = 0 := by
  have h := form_pair_rotate g hgs e he J hJ hj b a
  rw [hb] at h
  simp only [ContinuousAlternatingMap.sub_apply,mul_sub,Finset.sum_sub_distrib,h,
    sub_self,zero_div]

end OMA.OfAnalytic
end

/-!
# From weak coclosedness to the pointwise vanishing trace
-/
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {ι : Type} [Fintype ι]

theorem test_zero {U : Set E} (ho : IsOpen U) {f : E → ℝ} (hf : ContinuousOn f U)
    (ht : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y * f y ∂μ = 0) {x : E} (hx : x ∈ U) : f x = 0 := by
  have h := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrableOn (μ := μ) ho.measurableSet) ht
  have he : f =ᵐ[μ.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' ho.measurableSet).mpr h
  exact Measure.eqOn_open_of_ae_eq he ho hf continuousOn_const hx

theorem row_zero {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (E →L[ℝ] V) →L[ℝ] G →L[ℝ] ℝ)
    (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ x, ∑ i, l i x • e i = x)
    {U : Set E} (ho : IsOpen U) {A : E → G}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (ht : ∀ (b : E → V), ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ U →
      (∫ y, L (fderiv ℝ b y) (A y) ∂μ) = 0) {x : E} (hx : x ∈ U) (v : V) :
    -(∑ i, L ((l i).smulRight v) (fderiv ℝ A x (e i))) = 0 := by
  let f := fun y => -(∑ i, L ((l i).smulRight v) (fderiv ℝ A y (e i)))
  have hf : ContinuousOn f U := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    have ha : ContinuousOn (fderiv ℝ A) U :=
      fun z hz => ((hA z hz).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    exact (L ((l i).smulRight v)).continuous.comp_continuousOn
      (ha.clm_apply continuousOn_const)
  apply test_zero (μ := μ) ho hf _ hx
  intro φ hφ hs hu
  let b := fun y => φ y • v
  have hb : ContDiff ℝ ∞ b := hφ.smul contDiff_const
  have hsb : HasCompactSupport b := hs.smul_right (f' := fun _ => v)
  have htb : tsupport b ⊆ U := (tsupport_smul_subset_left φ (fun _ => v)).trans hu
  have h := ht b hb hsb htb
  rw [coordinate_adjoint L e l he hb hsb A (fun y hy => hA y (htb hy))] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with y
  simp only [f,b,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (l i).smulRight (φ y • v) = φ y • (l i).smulRight v := by
    ext1 x
    exact smul_comm (l i x) (φ y) v
  rw [h1,map_smul,_root_.smul_apply,smul_eq_mul]

theorem normal_coclosed {k : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [DecidableEq ι] (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ x, ∑ i, l i x • e i = x)
    (hl : ∀ i j, l i (e j) = if i = j then 1 else 0)
    (L : (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] G →L[ℝ] ℝ)
    {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {A : E → (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] G}
    {a : E → E [⋀^Fin (k+1)]→L[ℝ] ℝ}
    (hA : HasFDerivAt A (0 : E →L[ℝ] (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] G) x)
    (hsA : ∀ y ∈ U, ContDiffAt ℝ ∞ A y)
    (ha : ∀ y ∈ U, ContDiffAt ℝ ∞ a y)
    (hL : ∀ D z, L D (A x z) =
      (∑ u : Fin (k+1) → ι, z (e ∘ u) *
        ContinuousAlternatingMap.alternatizeUncurryFin D (e ∘ u)) / ((k+1).factorial:ℝ))
    (ht : ∀ (b : E → E [⋀^Fin k]→L[ℝ] ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ U → (∫ y, L (fderiv ℝ b y) (A y (a y)) ∂μ) = 0)
    (w : Fin k → E) :
    ∑ i, fderiv ℝ a x (e i) (vecCons (e i) w) = 0 := by
  obtain ⟨b,hb⟩ := contraction_form e (fderiv ℝ a x)
  have h := row_zero (μ := μ) L e l he ho (A := fun y => A y (a y))
    (fun y hy => (hsA y hy).clm_apply (ha y hy)) ht hx b
  rw [normal_adjoint e l hl L hA ((ha x hx).differentiableAt (by simp)) hL] at h
  simp_rw [← hb] at h
  have hz : b = 0 := by
    by_contra hn
    exact (frame_norm_pos e l he hn).ne' h
  have hw := hb w
  rw [hz] at hw
  exact neg_eq_zero.mp hw.symm

theorem metric_coclosed {k : ℕ} [DecidableEq ι] (e : ι → E)
    {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (he : ∀ z, ∑ i, g x (e i) z • e i = z)
    (hl : ∀ i j, g x (e i) (e j) = if i = j then 1 else 0)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x)
    (hi : ∀ y ∈ U, (g y).IsInvertible)
    (hs : ∀ y ∈ U, ContDiffAt ℝ ∞ g y)
    {ρ : E → ℝ} (hρ : ρ x = 1) (hr : HasFDerivAt ρ (0 : E →L[ℝ] ℝ) x)
    (hsρ : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y)
    {a : E → E [⋀^Fin (k+1)]→L[ℝ] ℝ} (ha : ∀ y ∈ U, ContDiffAt ℝ ∞ a y)
    (ht : ∀ (b : E → E [⋀^Fin k]→L[ℝ] ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ U →
      (∫ y, ρ y * ((∑ w : Fin (k+1) → ι, a y (e ∘ w) *
        extDeriv b y (fun j => (g y).inverse (g x (e (w j))))) / ((k+1).factorial:ℝ)) ∂μ) = 0)
    (w : Fin k → E) :
    ∑ i, fderiv ℝ a x (e i) (vecCons (e i) w) = 0 := by
  have := alternating_finite (E := E) (F := ℝ) (k+1)
  obtain ⟨M,hM,hMs,hM'⟩ := pairing_normal e (k+1)
    (ContinuousLinearMap.id ℝ (E [⋀^Fin (k+1)]→L[ℝ] ℝ)) (hi x hx) hg hr
  let L := (ContinuousLinearMap.apply ℝ ℝ).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := k))
  apply normal_coclosed (μ := μ) e (fun i => g x (e i)) he hl L ho hx hM
    (fun y hy => hMs y (hi y hy) (hs y hy) (hsρ y hy)) ha
  · intro D z
    change M x z (ContinuousAlternatingMap.alternatizeUncurryFin D) = _
    rw [hM',hρ,one_mul]
    have h (i : ι) : (g x).inverse (g x (e i)) = e i := (hi x hx).inverse_apply_eq.mpr rfl
    simp_rw [h]
    rfl
  · intro b hb hsb hub
    refine Eq.trans ?_ (ht b hb hsb hub)
    apply integral_congr_ae
    filter_upwards with y
    exact hM' y (a y) (extDeriv b y)

/-- No input about the regularity of the metric on forms or about the
volume density. All such data follow from the normal metric hypothesis.
The left hand side of the weak equation is exactly its scalar coordinate
integral in the chosen real frame. -/
theorem geometric_coclosed {k : ℕ} [DecidableEq ι] (e : ι → E)
    {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (he : ∀ z, ∑ i, g x (e i) z • e i = z)
    (hl : ∀ i j, g x (e i) (e j) = if i = j then 1 else 0)
    (hg : ∀ v w, HasFDerivAt (fun y => g y v w) (0 : E →L[ℝ] ℝ) x)
    (hi : (g x).IsInvertible)
    (hs : ∀ y ∈ U, ContDiffAt ℝ ∞ g y)
    {a : E → E [⋀^Fin (k+1)]→L[ℝ] ℝ} (ha : ∀ y ∈ U, ContDiffAt ℝ ∞ a y)
    (ht : ∀ (b : E → E [⋀^Fin k]→L[ℝ] ℝ), ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ U →
      (∫ y, √(Matrix.of (fun i j => g y (e i) (e j))).det *
        ((∑ w : Fin (k+1) → ι, a y (e ∘ w) *
        extDeriv b y (fun j => (g y).inverse (g x (e (w j))))) / ((k+1).factorial:ℝ)) ∂μ) = 0)
    (w : Fin k → E) :
    ∑ i, fderiv ℝ a x (e i) (vecCons (e i) w) = 0 := by
  have h0 := metric_stationary ((hs x hx).differentiableAt (by simp)) hg
  obtain ⟨hρ,hr,hsρ⟩ := volume_normal e hl h0
  obtain ⟨V,hV,hVo,hxv⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hx) (eventually_iff.mp ((invertible_near hi h0.continuousAt).and hsρ)))
  have hu : V ⊆ U := fun y hy => (hV hy).1
  exact metric_coclosed (μ := μ) e hVo hxv he hl h0
    (fun y hy => (hV hy).2.1) (fun y hy => hs y (hu hy)) hρ hr
    (fun y hy => (hV hy).2.2.2 (hs y (hu hy))) (fun y hy => ha y (hu hy))
    (fun b hb hsb hub => ht b hb hsb (hub.trans hu)) w

end OMA.OfAnalytic
end

/-!
# Scalar densities for the last integration by parts

One can test with scalar multiples of the single form J h - h.
Working with the resulting scalar density avoids gluing an adjoint
as a global differential form.
-/
noncomputable section
open Set Filter Matrix MeasureTheory
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {ι : Type} [Fintype ι]

theorem coordinate_density {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (E →L[ℝ] V) →L[ℝ] G →L[ℝ] ℝ)
    (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (he : ∀ x, ∑ i, l i x • e i = x)
    {U : Set E} {A : E → G} {b : E → V}
    (hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (hb : ∀ x ∈ U, ContDiffAt ℝ ∞ b x) :
    let F := fun y => -(∑ i, L ((l i).smulRight (b y)) (fderiv ℝ A y (e i)))
    ContinuousOn F U ∧
    ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, L (fderiv ℝ (fun z => φ z • b z) y) (A y) ∂μ) = ∫ y, φ y * F y ∂μ := by
  intro F
  constructor
  · apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    have ha : ContinuousOn (fderiv ℝ A) U :=
      fun z hz => ((hA z hz).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    have hb' : ContinuousOn b U := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have hh := ((ContinuousLinearMap.smulRightL ℝ E V) (l i)).continuous.comp_continuousOn hb'
    exact (L.continuous.comp_continuousOn hh).clm_apply (ha.clm_apply continuousOn_const)
  intro φ hφ hs hu
  let t := fun y => φ y • b y
  have ht : ContDiff ℝ ∞ t := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport φ
    · exact hφ.contDiffAt.smul (hb y (hu hy))
    · apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change φ z = 0 at hz
      simp [t,hz]
  have hst : HasCompactSupport t := hs.smul_right
  have htt : tsupport t ⊆ U := (tsupport_smul_subset_left φ b).trans hu
  rw [coordinate_adjoint L e l he ht hst A (fun y hy => hA y (htt hy))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [F,t,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (l i).smulRight (φ y • b y) = φ y • (l i).smulRight (b y) := by
    ext1 x
    exact smul_comm (l i x) (φ y) (b y)
  rw [h1,map_smul,_root_.smul_apply,smul_eq_mul]

theorem metric_density {k : ℕ} [DecidableEq ι] (e : ι → E)
    {U : Set E} {x : E} (hx : x ∈ U)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (he : ∀ z, ∑ i, g x (e i) z • e i = z)
    (hl : ∀ i j, g x (e i) (e j) = if i = j then 1 else 0)
    (hg : HasFDerivAt g (0 : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x)
    (hi : ∀ y ∈ U, (g y).IsInvertible)
    (hs : ∀ y ∈ U, ContDiffAt ℝ ∞ g y)
    {ρ : E → ℝ} (hρ : ρ x = 1) (hr : HasFDerivAt ρ (0 : E →L[ℝ] ℝ) x)
    (hsρ : ∀ y ∈ U, ContDiffAt ℝ ∞ ρ y)
    {a : E → E [⋀^Fin (k+1)]→L[ℝ] ℝ} (ha : ∀ y ∈ U, ContDiffAt ℝ ∞ a y)
    {b : E → E [⋀^Fin k]→L[ℝ] ℝ} (hb : ∀ y ∈ U, ContDiffAt ℝ ∞ b y) :
    ∃ F : E → ℝ, ContinuousOn F U ∧
      F x = (∑ u : Fin k → ι,
        (-(∑ i, fderiv ℝ a x (e i) (vecCons (e i) (e ∘ u)))) * b x (e ∘ u)) /
        (k.factorial:ℝ) ∧
      ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ y, ρ y * ((∑ w : Fin (k+1) → ι, a y (e ∘ w) *
          extDeriv (fun z => φ z • b z) y (fun j => (g y).inverse (g x (e (w j))))) /
          ((k+1).factorial:ℝ)) ∂μ) = ∫ y, φ y * F y ∂μ := by
  have := alternating_finite (E := E) (F := ℝ) (k+1)
  obtain ⟨M,hM,hMs,hM'⟩ := pairing_normal e (k+1)
    (ContinuousLinearMap.id ℝ (E [⋀^Fin (k+1)]→L[ℝ] ℝ)) (hi x hx) hg hr
  let L := (ContinuousLinearMap.apply ℝ ℝ).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := k))
  obtain ⟨hc,ht⟩ := coordinate_density (μ := μ) L e (fun i => g x (e i)) he
    (A := fun y => M y (a y))
    (fun y hy => (hMs y (hi y hy) (hs y hy) (hsρ y hy)).clm_apply (ha y hy)) hb
  refine ⟨_,hc,?_,?_⟩
  · apply normal_adjoint e (fun i => g x (e i)) hl L hM ((ha x hx).differentiableAt (by simp))
    intro D z
    change M x z (ContinuousAlternatingMap.alternatizeUncurryFin D) = _
    rw [hM',hρ,one_mul]
    have h (i : ι) : (g x).inverse (g x (e i)) = e i := (hi x hx).inverse_apply_eq.mpr rfl
    simp_rw [h]
    rfl
  · intro φ hφ hss hsu
    refine Eq.trans ?_ (ht φ hφ hss hsu)
    apply integral_congr_ae
    filter_upwards with y
    exact (hM' y (a y) (extDeriv (fun z => φ z • b z) y)).symm

theorem kahler_density [DecidableEq ι]
    (J : E →L[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {h : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hh : ∀ y ∈ U, ContDiffAt ℝ ∞ h y)
    (hc : ∀ᶠ y in 𝓝 x, extDeriv h y = 0)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hi : (g x).IsInvertible) (hg : ∀ y ∈ U, ContDiffAt ℝ ∞ g y)
    (hs : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = g y w v)
    (hj : ∀ᶠ y in 𝓝 x, ∀ v w, g y (J v) (J w) = g y v w)
    (h0 : ∀ v w, HasFDerivAt (fun y => g y v w) (0 : E →L[ℝ] ℝ) x)
    (e : ι → E) (he : ∀ v, ∑ i, g x (e i) v • e i = v)
    (hl : ∀ i j, g x (e i) (e j) = if i = j then 1 else 0)
    (hN : ∀ᶠ y in 𝓝 x, ∃ (φ : E → E) (u : ι → E),
      ContDiff ℝ ∞ φ ∧ φ 0 = y ∧
      fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ z v, fderiv ℝ φ z (J v) = J (fderiv ℝ φ z v)) ∧
      (∀ v w, HasFDerivAt (fun z =>
        g (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) (0 : E →L[ℝ] ℝ) 0) ∧
      (∀ z, ∑ i, g y (u i) z • u i = z) ∧
      (∀ w, ∑ i, (fderiv ℝ (fun z =>
        (h (φ z)).compContinuousLinearMap (fderiv ℝ φ z)) 0 (u i)) ![u i,w] = 0)) :
    let a := extDeriv (𝕜 := ℝ) (fun y => (h y).compContinuousLinearMap J)
    let b := fun y => (h y).compContinuousLinearMap J - h y
    let ρ := fun y => √(Matrix.of (fun i j => g y (e i) (e j))).det
    ∃ (W : Set E) (F : E → ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContinuousOn F W ∧ F x = 0 ∧
      ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
        (∫ y, ρ y * ((∑ w : Fin 3 → ι, a y (e ∘ w) *
          extDeriv (fun z => φ z • b z) y (fun j => (g y).inverse (g x (e (w j))))) /
          ((3:ℕ).factorial:ℝ)) ∂μ) = ∫ y, φ y * F y ∂μ := by
  intro a b ρ
  have hk := local_kahler J hJ (hh x hx) hc g hi (hg x hx) hs hj h0 e he hN
  have hn := metric_stationary ((hg x hx).differentiableAt (by simp)) h0
  obtain ⟨hρ,hr,hsρ⟩ := volume_normal e hl hn
  obtain ⟨W,hW,hWo,hxw⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hx) (eventually_iff.mp ((invertible_near hi hn.continuousAt).and hsρ)))
  have hu : W ⊆ U := fun y hy => (hW hy).1
  let R : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM J
  have hR (y : E) (hy : y ∈ W) :
      ContDiffAt ℝ ∞ (fun z => (h z).compContinuousLinearMap J) y :=
    R.contDiff.contDiffAt.comp y (hh y (hu hy))
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := 2)
  have hL : ContDiff ℝ ∞ L := @ContinuousLinearMap.contDiff ℝ
    (E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) (E [⋀^Fin (2+1)]→L[ℝ] ℝ) _ _ _ _ _ ∞ L
  have ha (y : E) (hy : y ∈ W) : ContDiffAt ℝ ∞ a y :=
    ContDiffAt.comp y (g := L) hL.contDiffAt
      ((hR y hy).fderiv_right (m := ∞) (by simp))
  have hb (y : E) (hy : y ∈ W) : ContDiffAt ℝ ∞ b y := (hR y hy).sub (hh y (hu hy))
  obtain ⟨F,hF,hFx,ht⟩ := metric_density (μ := μ) e hxw he hl hn
    (fun y hy => (hW hy).2.1) (fun y hy => hg y (hu hy)) hρ hr
    (fun y hy => (hW hy).2.2.2 (hg y (hu hy))) ha hb
  refine ⟨W,F,hWo,hxw,hu,hF,?_,ht⟩
  obtain ⟨c,hc'⟩ := contraction_form e (fderiv ℝ a x)
  have hJc : c.compContinuousLinearMap J = c := by
    ext1 v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hc',hc']
    have h1 : J ∘ v = ![J (v 0),J (v 1)] := by funext i; fin_cases i <;> rfl
    have h2 : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [h1]
    conv_rhs => rw [h2]
    exact hk (v 0) (v 1)
  simp_rw [← hc'] at hFx
  exact hFx.trans (form_pair_difference (g x) hs.self_of_nhds e he J hJ hj.self_of_nhds
    (h x) c hJc)

end OMA.OfAnalytic
end

/-!
# Propagation of vanishing from overlapping scalar density tests
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem overlap_density {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, φ y * f y ∂μ) = ∫ y, φ y * g y ∂μ) {x : E} (hx : x ∈ U) :
    f x = g x := by
  refine sub_eq_zero.mp (test_zero (μ := μ) hU (hf.sub hg) ?_ hx)
  intro φ hφ hs hu
  have hi {q : E → ℝ} (hq : ContinuousOn q U) :
      Integrable (fun y => φ y * q y) μ :=
    integrable_pair (ContinuousLinearMap.mul ℝ ℝ) hφ.continuous hs
      (fun y hy => hq.continuousAt (hU.mem_nhds (hu hy)))
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (hi hf) (hi hg),he φ hφ hs hu,sub_self]

/-- A test density F in the original chart is zero at a point y when
its integral against all small tests agrees, under change of variables
with a nonzero scalar Jacobian J, with the density G in a normal chart
whose centre x maps to y and where G x = 0. -/
theorem centre_transfer {U V : Set E} (hV : IsOpen V)
    {F G J : E → ℝ} (hF : ContinuousOn F U)
    (hG : ContinuousOn G V) (hJ : ContinuousOn J V)
    {T : E → E} (hT : ContinuousOn T V) (ht : MapsTo T V U)
    (he : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ y, φ y * (J y * F (T y)) ∂μ) = ∫ y, φ y * G y ∂μ)
    {x : E} (hx : x ∈ V) (hj : J x ≠ 0) (hg : G x = 0) : F (T x) = 0 := by
  have h : J x * F (T x) = G x :=
    overlap_density hV (hJ.mul (hF.comp hT ht)) hG he hx
  exact (mul_eq_zero.mp (h.trans hg)).resolve_left hj

/-- The same implication using the actual real Jacobian on the overlap.
The integral condition compares two coordinate expressions of the same
scalar test functional, without postulating an adjoint on overlaps. -/
theorem chart_transfer {U V : Set E} (hV : IsOpen V)
    {F G : E → ℝ} (hF : ContinuousOn F U) (hG : ContinuousOn G V)
    {T : E → E} (hT : ∀ y ∈ V, DifferentiableAt ℝ T y)
    (ht : MapsTo T V U) (hi : InjOn T V)
    (hJ : ContinuousOn (fun y => |(fderiv ℝ T y).det|) V)
    (he : ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∃ ψ : E → ℝ, (∀ z ∉ T '' V, ψ z = 0) ∧ (∀ y ∈ V, ψ (T y) = φ y) ∧
        (∫ z, ψ z * F z ∂μ) = ∫ y, φ y * G y ∂μ)
    {x : E} (hx : x ∈ V) (hj : (fderiv ℝ T x).det ≠ 0) (hg : G x = 0) : F (T x) = 0 := by
  have hc : ContinuousOn T V := fun y hy => (hT y hy).continuousAt.continuousWithinAt
  apply centre_transfer (μ := μ) hV hF hG hJ hc ht _ hx (abs_ne_zero.mpr hj) hg
  intro φ hφ hs hu
  obtain ⟨ψ,hψ,hψ',hφψ⟩ := he φ hφ hs hu
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ hV.measurableSet
    (f := T) (f' := fderiv ℝ T) (fun y hy => (hT y hy).hasFDerivAt.hasFDerivWithinAt)
    hi (fun z => ψ z * F z)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [hψ z hz,zero_mul]),hφψ] at h
  have h0 (y : E) (hy : y ∉ V) : φ y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@hu y) hy)).self_of_nhds
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    (f := fun y => φ y * (|(fderiv ℝ T y).det| * F (T y))) (fun y hy => by
      rw [h0 y hy,zero_mul]),h]
  apply setIntegral_congr_fun hV.measurableSet
  intro y hy
  simp only [hψ' y hy,smul_eq_mul]
  exact mul_left_comm _ _ _

end OMA.OfAnalytic
end

/-!
# Shared geometric interface for degree-two minimization

Real and imaginary components are taken after restriction to a genuine
chart. The positive metric on chart tangent vectors is the trace pairing
of projector derivatives, twice one common Fubini–Study convention.
-/
noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic

variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev RFibre (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  V [⋀^Fin k]→L[ℝ] ℝ

abbrev RForm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  V → RFibre V k

abbrev MetricField (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V → V →L[ℝ] V →L[ℝ] ℝ

def part (r : ℂ →L[ℝ] ℝ) (a : Fibre E k) : RFibre E k :=
  r.compContinuousAlternatingMap a

def realChart (c : Data d X) (r : ℂ →L[ℝ] ℝ) (α : AmbientForm (HSpace n) k) :
    RForm (HChartSpace d) k := fun x => part r (chartForm c α x)

theorem realChart_apply (c : Data d X) (r : ℂ →L[ℝ] ℝ) (α : AmbientForm (HSpace n) k)
    (x : HChartSpace d) (v : Fin k → HChartSpace d) :
    realChart c r α x v = r (chartForm c α x v) := rfl

def traceMetric (D : E →L[ℝ] HSpace n) : E →L[ℝ] E →L[ℝ] ℝ :=
  let G : HSpace n →ₗ[ℝ] HSpace n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun A B => (FS.mat A * FS.mat B).trace.re)
    (fun A B v => by
      change ((FS.mat A + FS.mat B) * FS.mat v).trace.re = _
      simp [Matrix.add_mul])
    (fun a A v => by
      change ((a • FS.mat A) * FS.mat v).trace.re = _
      simp [Matrix.trace_smul])
    (fun A v w => by
      change (FS.mat A * (FS.mat v + FS.mat w)).trace.re = _
      simp [Matrix.mul_add])
    (fun a A v => by
      change (FS.mat A * (a • FS.mat v)).trace.re = _
      simp [Matrix.trace_smul])
  let B : HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp G)
  ((ContinuousLinearMap.compL ℝ E (HSpace n) ℝ).flip D).comp (B.comp D)

def fsMetric (c : Data d X) : MetricField (HChartSpace d) :=
  fun u => traceMetric (fderiv ℝ c.geom u)

theorem fsMetric_apply (c : Data d X) (u v w : HChartSpace d) :
    fsMetric c u v w =
      (FS.mat (fderiv ℝ c.geom u v) * FS.mat (fderiv ℝ c.geom u w)).trace.re := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

def mass (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  √(Matrix.of (fun i j => g (e i) (e j))).det

def dualVector (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ) (i : ι) : E :=
  g.inverse (e.coord i).toContinuousLinearMap

def formMass (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : RFibre E k) : ℝ :=
  mass e g * ((∑ w : Fin k → ι, a (e ∘ w) * b (dualVector e g ∘ w)) / (k.factorial:ℝ))

def base (d : ℕ) := Module.finBasis ℝ (HChartSpace d)

def Critical (d : ℕ) (X : Set (HSpace n)) (β : AmbientForm (HSpace n) 2) : Prop :=
  ∀ (c : Data d X) (r : ℂ →L[ℝ] ℝ), (r = Complex.reCLM ∨ r = Complex.imCLM) →
    ∀ ξ : RForm (HChartSpace d) 1, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ c.U →
      (∫ y, formMass (base d) (fsMetric c y) (realChart c r β y) (extDeriv ξ y)) = 0

def Minimum : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 2 < d →
    ∀ α : AmbientForm (HSpace n) 2, Closed d X α →
    ∃ β : AmbientForm (HSpace n) 2, Closed d X β ∧ Critical d X β ∧
      ∀ a : Chain 2 (HSpace n), OK X a → period β a = period α a

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partL [FiniteDimensional ℝ E] (r : ℂ →L[ℝ] ℝ) :
    Fibre E k →L[ℝ] RFibre E k := by
  have := alternating_finite (E := E) (F := ℂ) k
  exact LinearMap.toContinuousLinearMap {
    toFun := part r
    map_add' := fun a b => ContinuousAlternatingMap.ext fun v => map_add r (a v) (b v)
    map_smul' := fun t a => ContinuousAlternatingMap.ext fun v => map_smul r t (a v) }

lemma partL_apply [FiniteDimensional ℝ E] (r : ℂ →L[ℝ] ℝ)
    (a : Fibre E k) (v : Fin k → E) : partL r a v = r (a v) := rfl

theorem chartForm_smooth (c : Data d X)
    {α : AmbientForm (HSpace n) k} (hα : ContDiff ℝ ∞ α)
    {u : HChartSpace d} (hu : u ∈ c.U) :
    ContDiffAt ℝ ∞ (chartForm c α) u :=
  fibre_smooth_at fun v => chart_value c hα v hu

theorem realChart_smooth (c : Data d X) (r : ℂ →L[ℝ] ℝ)
    {α : AmbientForm (HSpace n) k} (hα : ContDiff ℝ ∞ α)
    {u : HChartSpace d} (hu : u ∈ c.U) :
    ContDiffAt ℝ ∞ (realChart c r α) u :=
  (partL (E := HChartSpace d) (k := k) r).contDiff.contDiffAt.comp u
    (chartForm_smooth c hα hu)

theorem traceMetric_smooth (n : ℕ) :
    ContDiff ℝ ∞ (traceMetric (n := n) (E := E)) := by
  let G := traceMetric (ContinuousLinearMap.id ℝ (HSpace n))
  let L := (ContinuousLinearMap.compL ℝ E (HSpace n) ℝ).flip
  have h : traceMetric (n := n) (E := E) =
      fun D => (L D).comp (G.comp D) := by
    funext D
    ext1 v
    ext1 w
    rfl
  rw [h]
  exact L.contDiff.clm_comp (contDiff_const.clm_comp contDiff_id)

theorem fsMetric_smooth (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U) :
    ContDiffAt ℝ ∞ (fsMetric c) u :=
  (traceMetric_smooth n).contDiffAt.comp u ((geom_at c hu).fderiv_right (m := ∞) (by simp))

theorem fsMetric_symm (c : Data d X) (u v w : HChartSpace d) :
    fsMetric c u v w = fsMetric c u w v := by
  rw [fsMetric_apply,fsMetric_apply,Matrix.trace_mul_comm]

theorem fsMetric_pos (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U)
    (v : HChartSpace d) (hv : v ≠ 0) : 0 < fsMetric c u v v := by
  rw [fsMetric_apply]
  apply hermitian_trace_pos (FS.chart_derivative c.lift hu v).1
  intro he
  apply hv
  apply c.injective u hu
  rw [map_zero]
  exact funext fun p => congrFun (congrFun he p.1) p.2

theorem fsMetric_inv (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U) :
    (fsMetric c u).IsInvertible :=
  positive_invertible _ (fsMetric_symm c u) (fsMetric_pos c hu)

theorem fsMetric_iso (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U)
    (v w : HChartSpace d) :
    fsMetric c u (Complex.I • v) (Complex.I • w) = fsMetric c u v w := by
  have hd (z : HChartSpace d) : FS.mat (fderiv ℝ c.geom u (Complex.I • z)) =
      Complex.I • (FS.mat (fderiv ℝ c.geom u z) * FS.mat (c.geom u) -
        FS.mat (c.geom u) * FS.mat (fderiv ℝ c.geom u z)) :=
    (FS.chart_derivative c.lift hu z).2.2
  rw [fsMetric_apply,fsMetric_apply,hd,hd]
  exact projector_isometry (FS.proj_idem (c.lift.2.2 u hu).1)
    (FS.chart_derivative c.lift hu w).2.1 _

variable (R : Tube X) (c b : Data d X)

theorem switch_invertible {u : HChartSpace d} (hu : u ∈ overlap c b) :
    (fderiv ℝ (switchTo R c b) u).IsInvertible := by
  let T := fderiv ℝ (switchTo R c b) u
  have hi : Function.Injective T := by
    intro v w e
    apply c.injective u hu.1
    change fderiv ℝ c.geom u v = fderiv ℝ c.geom u w
    rw [← switch_deriv R c b hu,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ b.geom (switchTo R c b u)) e
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem fsMetric_switch {u : HChartSpace d} (hu : u ∈ overlap c b)
    (v w : HChartSpace d) : fsMetric c u v w =
      fsMetric b (switchTo R c b u) (fderiv ℝ (switchTo R c b) u v)
        (fderiv ℝ (switchTo R c b) u w) := by
  rw [fsMetric_apply,fsMetric_apply,← switch_deriv R c b hu]
  rfl

theorem realChart_switch {u : HChartSpace d} (hu : u ∈ overlap c b)
    (r : ℂ →L[ℝ] ℝ) (α : AmbientForm (HSpace n) k) : realChart c r α u =
      (realChart b r α (switchTo R c b u)).compContinuousLinearMap
        (fderiv ℝ (switchTo R c b) u) := by
  have h : b.geom (switchTo R c b u) = c.geom u := (overlap_spec R c b hu).2
  ext1 v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,realChart_apply,realChart_apply]
  unfold chartForm
  rw [h,← switch_deriv R c b hu]
  rfl

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem gram_pos (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v) :
    0 < (Matrix.of (fun i j => g (e i) (e j))).det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext (fun i j => ?_),?_⟩
  · simp only [Matrix.of_apply,star_trivial,hs (e j)]
  intro x hx
  have h : e.equivFun.symm x ≠ 0 := fun h =>
    hx (e.equivFun.symm.injective (h.trans (map_zero e.equivFun.symm).symm))
  have hz := hp _ h
  rw [e.equivFun_symm_apply,map_sum g,_root_.sum_apply] at hz
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,map_sum] at hz
  simpa only [dotProduct,Matrix.mulVec,Matrix.of_apply,Pi.star_apply,star_trivial,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using hz

omit [FiniteDimensional ℝ E] in
theorem mass_pos (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v) :
    0 < mass e g := Real.sqrt_pos.mpr (gram_pos e g hs hp)

omit [DecidableEq ι] in
theorem dualVector_frame (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : g.IsInvertible) (v : E) :
    ∑ i, g (dualVector e g i) v • e i = v :=
  dual_frame e (fun i => (e.coord i).toContinuousLinearMap) e.sum_repr g hi v

theorem formMass_frame (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : g.IsInvertible) (hs : ∀ v w, g v w = g w v)
    (u : κ → E) (hu : ∀ z, ∑ i, g (u i) z • u i = z) (a b : RFibre E k) :
    formMass e g a b =
      mass e g * ((∑ w : Fin k → κ, a (u ∘ w) * b (u ∘ w)) / (k.factorial:ℝ)) := by
  have hu' (z : E) : ∑ i, g z (u i) • u i = z := by simp_rw [hs z]; exact hu z
  rw [formMass,form_pair_indep g e (dualVector e g) u u (dualVector_frame e g hi) hu']

omit [FiniteDimensional ℝ E] in
theorem mass_pull (e : Module.Basis ι ℝ E) (g G : E →L[ℝ] E →L[ℝ] ℝ)
    (T : E →L[ℝ] E) (hg : ∀ v w, g v w = G (T v) (T w)) :
    mass e g = |T.det| * mass e G := by
  let M := LinearMap.toMatrix e e T.toLinearMap
  have ht : M.det = T.det := LinearMap.det_toMatrix e T.toLinearMap
  have h (i) : ∑ j, M j i • e j = T (e i) := by
    simp only [M,LinearMap.toMatrix_apply]
    exact e.sum_repr _
  have hg' : Matrix.of (fun i j => g (e i) (e j)) =
      Mᵀ * (Matrix.of (fun i j => G (e i) (e j)) * M) := by
    ext i j
    rw [Matrix.of_apply,hg,← h i,← h j,map_sum G,_root_.sum_apply]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,
      map_smul,_root_.smul_apply,smul_eq_mul,map_sum,Finset.sum_mul,mul_comm,mul_left_comm]
  rw [mass,mass,hg',Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,ht,
    mul_comm (Matrix.det _),← mul_assoc,Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self_eq_abs]

theorem formMass_pull (e : Module.Basis ι ℝ E) (g G : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : g.IsInvertible) (hI : G.IsInvertible)
    (T : E →L[ℝ] E) (ht : Function.Surjective T)
    (hg : ∀ v w, g v w = G (T v) (T w)) (a b : RFibre E k) :
    formMass e g (a.compContinuousLinearMap T) (b.compContinuousLinearMap T) =
      |T.det| * formMass e G a b := by
  have hm := pull_frame G g e (dualVector e g) (dualVector_frame e g hi) T ht hg
  have he := form_pair_indep G (T ∘ e) (T ∘ dualVector e g) e (dualVector e G)
    hm (transpose_frame G hI _ _ (dualVector_frame e G hI)) a b
  unfold formMass
  rw [mass_pull e g G T hg,mul_assoc,← he]
  rfl

theorem formMass_symm (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    (a b : RFibre E k) : formMass e g a b = formMass e g b a := by
  obtain ⟨u,hu,_⟩ := positive_frame g hs hp
  have hi := positive_invertible g hs hp
  rw [formMass_frame e g hi hs u hu,formMass_frame e g hi hs u hu]
  simp_rw [mul_comm (a _)]

theorem formMass_pos (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    {a : RFibre E k} (ha : a ≠ 0) : 0 < formMass e g a a := by
  obtain ⟨u,hu,_⟩ := positive_frame g hs hp
  rw [formMass_frame e g (positive_invertible _ hs hp) hs u hu]
  exact mul_pos (mass_pos _ _ hs hp) (frame_norm_pos u (fun i => g (u i)) hu ha)

theorem formMass_nonneg (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    (a : RFibre E k) : 0 ≤ formMass e g a a := by
  by_cases h : a = 0
  · simp [h,formMass]
  exact (formMass_pos _ _ hs hp h).le

omit [FiniteDimensional ℝ E] in
theorem mass_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Module.Basis ι ℝ E) {g : F → E →L[ℝ] E →L[ℝ] ℝ} {x : F}
    (hg : ContDiffAt ℝ ∞ g x) (hp : 0 < mass e (g x)) :
    ContDiffAt ℝ ∞ (fun y => mass e (g y)) x := by
  exact ((volume_smooth e).contDiffAt.comp x hg).sqrt (Real.sqrt_pos.mp hp).ne'

theorem formMass_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Module.Basis ι ℝ E) {g : F → E →L[ℝ] E →L[ℝ] ℝ} {x : F}
    (hg : ContDiffAt ℝ ∞ g x) (hp : 0 < mass e (g x)) (hi : (g x).IsInvertible)
    {a b : F → RFibre E k} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => formMass e (g y) (a y) (b y)) x := by
  have := alternating_finite (E := E) (F := ℝ) k
  obtain ⟨M,hM,hM'⟩ := pairing_smooth e k (ContinuousLinearMap.id ℝ (RFibre E k))
  have hq : ContDiffAt ℝ ∞ (fun y => dualVector e (g y)) x :=
    contDiffAt_pi.mpr fun i => ((hi.contDiffAt_map_inverse (n := ∞)).comp x hg).clm_apply
      (contDiffAt_const (c := (e.coord i).toContinuousLinearMap))
  have h := ((hM.contDiffAt.comp x
    ((mass_smooth e hg hp).prodMk hq)).clm_apply ha).clm_apply hb
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
    (hM' (mass e (g y)) (dualVector e (g y)) (a y) (b y)).symm)

def pullMetric (T : E →L[ℝ] E) (g : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip T).comp (g.comp T)

omit [FiniteDimensional ℝ E] in
lemma pullMetric_apply (T : E →L[ℝ] E) (g : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    pullMetric T g v w = g (T v) (T w) := rfl

/-- The frame in the local adjoint lemmas can replace the fixed reference
basis throughout a chart, up to one constant independent of the point. -/
theorem formMass_rebase (e : Module.Basis ι ℝ E) (g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (u : ι → E) (hu : ∀ z, ∑ i, g₀ (u i) z • u i = z)
    (ho : ∀ i j, g₀ (u i) (u j) = if i = j then 1 else 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : E →L[ℝ] E →L[ℝ] ℝ), g.IsInvertible → ∀ (p : ℕ) (a b : RFibre E p),
      √(Matrix.of (fun i j => g (u i) (u j))).det *
        ((∑ w : Fin p → ι, a (u ∘ w) * b (fun j => g.inverse (g₀ (u (w j))))) /
          (p.factorial:ℝ)) = C * formMass e g a b := by
  let T := (e.constr ℝ u).toContinuousLinearMap
  have ht (i : ι) : T (e i) = u i := e.constr_basis ℝ u i
  have hm (g : E →L[ℝ] E →L[ℝ] ℝ) : √(Matrix.of (fun i j => g (u i) (u j))).det =
      |T.det| * mass e g := by
    rw [← mass_pull e (pullMetric T g) g T (fun _ _ => rfl)]
    simp only [mass,pullMetric_apply,ht]
  refine ⟨|T.det|,?_,?_⟩
  · have hmat : Matrix.of (fun i j => g₀ (u i) (u j)) = (1 : Matrix ι ι ℝ) := by
      ext i j
      rw [Matrix.of_apply,ho,Matrix.one_apply]
    apply abs_pos.mpr
    intro h
    have hz := hm g₀
    rw [hmat,Matrix.det_one,Real.sqrt_one,h,abs_zero,zero_mul] at hz
    exact one_ne_zero hz
  intro g hi p a b
  have hq := dual_frame u (fun i => g₀ (u i)) hu g hi
  have h := form_pair_indep g u _ e (dualVector e g) hq
    (transpose_frame g hi _ _ (dualVector_frame e g hi)) a b
  rw [hm g,formMass,mul_assoc,← h]
  rfl

end OMA.OfAnalytic
end

/-!
# Real energy density on the chart restrictions of complex-valued forms
-/
noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

def smoothForms (n k : ℕ) : Submodule ℝ (AmbientForm (HSpace n) k) where
  carrier := {α | ContDiff ℝ ∞ α}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : HSpace n => (0 : Fibre (HSpace n) k)) from contDiff_const
  add_mem' := by
    intro α β h h'
    exact (show ContDiff ℝ ∞ α from h).add (show ContDiff ℝ ∞ β from h')
  smul_mem' := by
    intro r α h
    exact (contDiff_const (c := r)).smul (show ContDiff ℝ ∞ α from h)

lemma smooth_forms (α : smoothForms n k) : ContDiff ℝ ∞ α.val := α.property

def fibrePair (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : Fibre E k) : ℝ :=
  formMass e g (partL Complex.reCLM a) (partL Complex.reCLM b) +
  formMass e g (partL Complex.imCLM a) (partL Complex.imCLM b)

theorem fibrePair_pos (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    {a : Fibre E k} (ha : a ≠ 0) : 0 < fibrePair e g a a := by
  unfold fibrePair
  by_cases h : partL Complex.reCLM a = 0
  · have h' : partL Complex.imCLM a ≠ 0 := by
      intro hi
      apply ha
      ext1 v
      apply Complex.ext
      · exact DFunLike.congr_fun h v
      · exact DFunLike.congr_fun hi v
    exact add_pos_of_nonneg_of_pos (formMass_nonneg e g hs hp _) (formMass_pos e g hs hp h')
  exact add_pos_of_pos_of_nonneg (formMass_pos e g hs hp h) (formMass_nonneg e g hs hp _)

theorem fibrePair_nonneg (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    (a : Fibre E k) : 0 ≤ fibrePair e g a a :=
  add_nonneg (formMass_nonneg _ _ hs hp _) (formMass_nonneg _ _ hs hp _)

theorem fibrePair_symm (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v ≠ 0, 0 < g v v)
    (a b : Fibre E k) : fibrePair e g a b = fibrePair e g b a :=
  congrArg₂ (· + ·) (formMass_symm _ _ hs hp _ _) (formMass_symm _ _ hs hp _ _)

theorem fibrePair_add (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (a b c : Fibre E k) : fibrePair e g (a+b) c = fibrePair e g a c + fibrePair e g b c := by
  simp only [fibrePair,formMass,map_add,ContinuousAlternatingMap.add_apply,
    add_mul,Finset.sum_add_distrib,add_div,mul_add]
  abel

theorem fibrePair_smul (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : Fibre E k) (t : ℝ) : fibrePair e g (t • a) b = t * fibrePair e g a b := by
  simp only [fibrePair,formMass,map_smul,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

theorem fibrePair_zero (e : Module.Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (a : Fibre E k) : fibrePair e g 0 a = 0 := by simp [fibrePair,formMass]

theorem fibrePair_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : Module.Basis ι ℝ E) {g : F → E →L[ℝ] E →L[ℝ] ℝ} {x : F}
    (hg : ContDiffAt ℝ ∞ g x) (hp : 0 < mass e (g x)) (hi : (g x).IsInvertible)
    {a b : F → Fibre E k} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => fibrePair e (g y) (a y) (b y)) x := by
  have h (r : ℂ →L[ℝ] ℝ) :
      ContDiffAt ℝ ∞ (fun y => formMass e (g y) (partL r (a y)) (partL r (b y))) x :=
    formMass_smooth e hg hp hi
      ((partL (E := E) (k := k) r).contDiff.contDiffAt.comp x ha)
      ((partL (E := E) (k := k) r).contDiff.contDiffAt.comp x hb)
  exact (h _).add (h _)

theorem fibrePair_pull (e : Module.Basis ι ℝ E) (g G : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : g.IsInvertible) (hI : G.IsInvertible)
    (T : E →L[ℝ] E) (ht : Function.Surjective T)
    (hg : ∀ v w, g v w = G (T v) (T w)) (a b : Fibre E k) :
    fibrePair e g (a.compContinuousLinearMap T) (b.compContinuousLinearMap T) =
      |T.det| * fibrePair e G a b := by
  unfold fibrePair
  rw [mul_add]
  exact congrArg₂ (· + ·)
    (formMass_pull e g G hi hI T ht hg (partL Complex.reCLM a) (partL Complex.reCLM b))
    (formMass_pull e g G hi hI T ht hg (partL Complex.imCLM a) (partL Complex.imCLM b))

abbrev ScalarField (d : ℕ) (X : Set (HSpace n)) :=
  Data d X → HChartSpace d → ℝ

def chartPair (α β : AmbientForm (HSpace n) k) : ScalarField d X :=
  fun c y => fibrePair (base d) (fsMetric c y) (chartForm c α y) (chartForm c β y)

structure Consistent (d : ℕ) (X : Set (HSpace n)) (F : ScalarField d X) : Prop where
  smooth : ∀ (c : Data d X) y, y ∈ c.U → ContDiffAt ℝ ∞ (F c) y
  switch : ∀ (R : Tube X) (c b : Data d X) y, y ∈ overlap c b →
    F c y = |(fderiv ℝ (switchTo R c b) y).det| * F b (switchTo R c b y)

theorem chartPair_valid (α β : smoothForms n k) :
    Consistent d X (chartPair α.val β.val) := by
  constructor
  · intro c y hy
    exact fibrePair_smooth (base d) (fsMetric_smooth c hy)
      (mass_pos _ _ (fsMetric_symm c y) (fsMetric_pos c hy)) (fsMetric_inv c hy)
      (chartForm_smooth c (smooth_forms α) hy) (chartForm_smooth c (smooth_forms β) hy)
  · intro R c b y hy
    have he (γ : AmbientForm (HSpace n) k) : chartForm c γ y =
        (chartForm b γ (switchTo R c b y)).compContinuousLinearMap
          (fderiv ℝ (switchTo R c b) y) := by
      have hz : b.geom (switchTo R c b y) = c.geom y := (overlap_spec R c b hy).2
      unfold chartForm
      rw [hz,← switch_deriv R c b hy]
      rfl
    rw [chartPair,he,he]
    exact fibrePair_pull _ _ _ (fsMetric_inv c hy.1) (fsMetric_inv b (overlap_spec R c b hy).1)
      _ (switch_invertible R c b hy).surjective (fsMetric_switch R c b hy) _ _
end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite partition with a varying radius. -/
theorem partition_positive [FiniteDimensional ℝ E] {Z : Set E} (hz : IsCompact Z)
    (P : Set E → Prop)
    (exists_ball : ∀ p ∈ Z, ∃ r : ℝ, 0 < r ∧ P (Metric.closedBall p r)) :
    ∃ (N : ℕ) (K : Fin N → Set E) (ρ : Fin N → E → ℝ),
      (∀ i, IsCompact (K i) ∧ P (K i)) ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ i x, x ∉ K i → ρ i x = 0) ∧
      (∀ i x, 0 ≤ ρ i x) ∧ ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1 := by
  classical
  choose r hr hP using (fun p : Z => exists_ball p.1 p.2)
  let U := fun p : Z => Metric.ball p.1 (r p/2)
  have cover_z : Z ⊆ ⋃ p : Z, U p := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hr _))⟩
  obtain ⟨S,hS⟩ := hz.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover_z
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let p : Fin N → Z := fun i => (e.symm i).val
  let K (i : Fin N) := Metric.closedBall (p i).1 (r (p i))
  let b : (i : Fin N) → ContDiffBump (p i).1 :=
    fun i => ⟨r (p i)/2,r (p i),half_pos (hr _),half_lt_self (hr _)⟩
  let ρ (i : Fin N) (y : E) := b i y * ∏ k : Fin N with k < i, (1 - b k y)
  refine ⟨N,K,ρ,fun i => ⟨isCompact_closedBall _ _,hP (p i)⟩,?_,?_,?_,?_⟩
  · intro i
    exact (b i).contDiff.mul (contDiff_prod (f := fun k y => 1 - b k y)
      fun k _ => contDiff_const.sub (b k).contDiff)
  · intro i x hx
    have he : b i x = 0 := (b i).zero_of_le_dist
      (le_of_not_ge (show ¬ dist x (p i).1 ≤ r (p i) from hx))
    simp only [ρ,he,zero_mul]
  · intro i x
    exact mul_nonneg (b i).nonneg (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (b k).le_one)
  intro x hx
  obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp (hS hx)
  let i := e ⟨s,hs⟩
  have eq : p i = s := by simp [p,i]
  have hi : x ∈ Metric.ball (p i).1 (b i).rIn := by
    change x ∈ Metric.ball (p i).1 (r (p i)/2)
    rw [eq]
    exact hm
  filter_upwards [(b i).eventuallyEq_one_of_mem_ball hi] with y hy
  change b i y = 1 at hy
  have hp : ∏ k, (1 - b k y) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hy.symm)
  rw [Finset.prod_one_sub_ordered Finset.univ (fun k => b k y)] at hp
  exact (sub_eq_zero.mp hp).symm

def Positive (w : Windows d X) : Prop := ∀ i x, 0 ≤ (w.W i).w x

theorem positive_windows (hX : SmoothProj n d X) : ∃ w : Windows d X, Positive w := by
  have hz := W863ProjectiveCompact.smoothProj_compact hX
  obtain ⟨N,K,ρ,hk,hρ,ho,hp,ht⟩ := partition_positive hz
    (fun k => ∃ b : Data d X, k ⊆ b.V) (fun p hp => by
      obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX ⟨p,hp⟩
      have he : p ∈ c.V := by
        have h := c.base_mem
        rw [hc] at h
        exact h
      obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openV.mem_nhds he)
      exact ⟨r,hr,c,hb⟩)
  choose c hc using (fun i => (hk i).2)
  exact ⟨⟨N, fun i => ⟨c i,K i,ρ i,(hk i).1,hc i,hρ i,ho i⟩, ht⟩,hp⟩

def readD (W : Window d X) (F : ScalarField d X) : HChartSpace d → ℝ :=
  W.c.U.indicator (fun u => W.w (W.c.geom u) * F W.c u)

def integralD (w : Windows d X) (F : ScalarField d X) :=
  ∑ i, ∫ u, readD (w.W i) F u

variable {F : ScalarField d X}

theorem readD_support (W : Window d X) (F : ScalarField d X) :
    Function.support (readD W F) ⊆ W.compactSet := by
  intro u hu
  by_cases h : u ∈ W.c.U
  · apply W.enter h
    by_contra he
    exact hu (by rw [readD,indicator_of_mem h,W.off _ he,zero_mul])
  exact (hu (indicator_of_notMem h _)).elim

theorem readD_integrable (W : Window d X) (hX : SmoothProj n d X) (hF : Consistent d X F) :
    Integrable (readD W F) := by
  refine (integrableOn_iff_integrable_of_support_subset (readD_support W F)).mp
    ((show ContinuousOn (readD W F) W.compactSet from ?_).integrableOn_compact (W.compact_chart hX))
  intro u hu
  have hm := W.inside hu
  have hd := (W.smooth.contDiffAt.comp u (geom_at W.c hm)).mul (hF.smooth W.c u hm)
  apply ContinuousAt.continuousWithinAt
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  exact hd.congr_of_eventuallyEq
    ((W.c.lift.1.eventually_mem hm).mono fun _ hy => indicator_of_mem hy _)

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : ScalarField d X} {c : Data d X} {K : Set (HChartSpace d)}

def switchSet (R : Tube X) (c : Data d X) (W : Window d X) (K : Set (HChartSpace d)) :=
  switchTo R c W.c '' (K ∩ overlap c W.c)

theorem readD_transfer (R : Tube X) (W : Window d X) (hF : Consistent d X F)
    (hk : IsCompact K) (hs : K ⊆ c.U) :
    (∫ u in switchSet R c W K, readD W F u) =
      ∫ u in K, W.w (c.geom u) * F c u := by
  have hm := hk.measurableSet.inter (overlap_open c W.c).measurableSet
  have hh (u) (hu : u ∈ K ∩ overlap c W.c) :
      HasFDerivWithinAt (switchTo R c W.c) (fderiv ℝ (switchTo R c W.c) u)
        (K ∩ overlap c W.c) u :=
    ((switch_smooth R c W.c hu.2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi := (switch_bij R c W.c).injOn.mono (inter_subset_right (s := K))
  rw [switchSet,integral_image_eq_integral_abs_det_fderiv_smul volume hm hh hi]
  refine Eq.trans ?_ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    hk.measurableSet (inter_subset_left (t := overlap c W.c)) ?_).symm
  · apply setIntegral_congr_fun hm
    intro u hu
    have hv : switchTo R c W.c u ∈ W.c.U := (overlap_spec R c W.c hu.2).1
    have he : W.c.geom (switchTo R c W.c u) = c.geom u := (overlap_spec R c W.c hu.2).2
    simp only [readD,indicator_of_mem hv,he,hF.switch R c W.c u hu.2,smul_eq_mul]
    exact mul_left_comm _ _ _
  · intro u hu
    have h : c.geom u ∉ W.K := fun h => hu.2 ⟨hu.1,hs hu.1,W.sub h⟩
    rw [W.off _ h,zero_mul]

theorem integralD_restrict (R : Tube X) (w : Windows d X) (hF : Consistent d X F)
    (hk : IsCompact K) (hs : K ⊆ c.U) :
    (∫ u in K, F c u) = ∑ i, ∫ u in switchSet R c (w.W i) K, readD (w.W i) F u := by
  simp_rw [readD_transfer R _ hF hk hs]
  have hi (i : Fin w.N) :
      IntegrableOn (fun u => (w.W i).w (c.geom u) * F c u) K := by
    have h : ContinuousOn (fun u => (w.W i).w (c.geom u) * F c u) K :=
      fun u hu => (((w.W i).smooth.contDiffAt.comp u (geom_at c (hs hu))).mul
        (hF.smooth c u (hs hu))).continuousAt.continuousWithinAt
    exact h.integrableOn_compact hk
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply setIntegral_congr_fun hk.measurableSet
  intro u hu
  simp only [← Finset.sum_mul,(w.total _ (c.geom_mem (hs hu)).1).self_of_nhds,one_mul]

lemma readD_nonneg (W : Window d X) (hw : ∀ x, 0 ≤ W.w x)
    (hn : ∀ b u, u ∈ b.U → 0 ≤ F b u) (u : HChartSpace d) :
    0 ≤ readD W F u := by
  by_cases h : u ∈ W.c.U
  · rw [readD,indicator_of_mem h]
    exact mul_nonneg (hw _) (hn _ _ h)
  rw [readD,indicator_of_notMem h]

theorem integralD_ge (R : Tube X) (hX : SmoothProj n d X) (w : Windows d X)
    (hp : Positive w) (hF : Consistent d X F)
    (hn : ∀ b u, u ∈ b.U → 0 ≤ F b u) (hk : IsCompact K) (hs : K ⊆ c.U) :
    (∫ u in K, F c u) ≤ integralD w F := by
  rw [integralD_restrict R w hF hk hs,integralD]
  exact Finset.sum_le_sum fun i _ => setIntegral_le_integral (readD_integrable (w.W i) hX hF)
    (Eventually.of_forall (readD_nonneg (w.W i) (hp i) hn))

theorem integralD_localize (R : Tube X) (w : Windows d X) (hF : Consistent d X F)
    (hk : IsCompact K) (hs : K ⊆ c.U)
    (ho : ∀ b u, u ∈ b.U → b.geom u ∉ c.geom '' K → F b u = 0) :
    integralD w F = ∫ u in K, F c u := by
  rw [integralD_restrict R w hF hk hs,integralD]
  refine Finset.sum_congr rfl fun i _ => ?_
  suffices h : ∀ (W : Window d X) u, u ∉ switchSet R c W K → readD W F u = 0 from
    (setIntegral_eq_integral_of_forall_compl_eq_zero (h (w.W i))).symm
  intro W u hu
  by_cases hh : u ∈ W.c.U
  · have hm : W.c.geom u ∉ c.geom '' K := by
      rintro ⟨v,hv,he⟩
      apply hu
      refine ⟨v,⟨hv,hs hv,show c.geom v ∈ W.c.V by rw [he]; exact (W.c.geom_mem hh).2⟩,?_⟩
      rw [switchTo,Function.comp_apply,he,R.coord_geom W.c hh]
    rw [readD,indicator_of_mem hh,ho _ _ hh hm,mul_zero]
  exact indicator_of_notMem hh _

end OMA.OfAnalytic
end

/-!
# Smooth Gram coefficients in the uniform norm

For a jointly smooth family sampled on a compact space, the resulting
function into the continuous functions is smooth in supremum norm. The
derivative estimate uses the convex mean-value inequality uniformly.
-/
noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace OMA.OfAnalytic

variable {M K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem assemble :
    ∃ D : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F), ∀ a v z, D a v z = a z v := by
  let d : C(K, E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K, F) := {
    toFun := fun a => {
      toFun := fun v => ⟨fun z => a z v, a.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => by ext z; exact map_add (a z) _ _
      map_smul' := fun c v => by ext z; exact map_smul (a z) _ _ }
    map_add' := fun a b => by ext v z; rfl
    map_smul' := fun c a => by ext v z; rfl }
  refine ⟨LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := E) (G := C(K,F)) (σ₂₃ := RingHom.id ℝ)
    (σ₁₃ := RingHom.id ℝ) d 1 ?_, ?_⟩
  intro a v
  rw [one_mul]
  exact (ContinuousMap.norm_le (d a v) (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
    fun z => ((a z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm z) (norm_nonneg _))
  exact fun a v z => rfl

private theorem assembly_deriv {a : E → C(K,F)} {b : E → C(K,E →L[ℝ] F)}
    (D : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K, F)) (hD : ∀ g v z, D g v z = g z v)
    (hb : Continuous b) (hd : ∀ x z, HasFDerivAt (fun y => a y z) (b x z) x) (x : E) :
    HasFDerivAt a (D (b x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,hu⟩ := (Metric.continuousAt_iff (f := b) (a := x)).mp (hb.continuousAt (x := x)) c hc
  filter_upwards [ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
  intro z
  simp only [ContinuousMap.sub_apply,hD]
  apply (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y => a y z) (f' := fun y => b y z) (fun y _ =>
      (hd y z).hasFDerivWithinAt) _ (mem_ball_self hδ) hy
  intro w hw
  have h : ‖b w - b x‖ < c := by
    rw [← dist_eq_norm (b w) (b x)]
    exact hu hw
  exact ((b w - b x).norm_coe_le_norm z).trans h.le

/-- A jointly smooth family sampled on a compact space varies smoothly
in uniform norm. No dimension or smoothness is needed on K. -/
theorem smooth_sample (r : K → M) (hr : Continuous r)
    {a : E → C(K,F)} {f : M → E → F}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) (he : ∀ x z, a x z = f (r z) x) :
    ContDiff ℝ ∞ a := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [he]
    exact h.continuous.comp ((hr.comp continuous_snd).prodMk continuous_fst)
  | succ k ih =>
    obtain ⟨D,hD⟩ := assemble (K := K) (E := E) (F := F)
    have hu : ContDiff ℝ ∞ (Function.uncurry (fun p : M × E => f p.1)) :=
      h.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    have hd : ContDiff ℝ ∞ (Function.uncurry (fun m => fderiv ℝ (f m))) :=
      ContDiff.fderiv (n := ∞) (f := fun p : M × E => f p.1) hu contDiff_snd (by simp)
    let b : E → C(K,E →L[ℝ] F) := fun x =>
      ⟨fun z => fderiv ℝ (f (r z)) x, hd.continuous.comp (hr.prodMk continuous_const)⟩
    have hb : ContDiff ℝ k b := ih (f := fun m => fderiv ℝ (f m)) hd (fun _ _ => rfl)
    have ha (x : E) : HasFDerivAt a (D (b x)) x := by
      apply assembly_deriv D hD hb.continuous
      intro y z
      simp only [he]
      have hf : ContDiff ℝ ∞ (f (r z)) := h.comp (contDiff_const.prodMk contDiff_id)
      exact (hf.differentiable (by simp) y).hasFDerivAt
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (ha x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ a = D ∘ b from funext fun x => (ha x).fderiv]
    exact D.contDiff.comp hb

end OMA.OfAnalytic
end

/-!
# Operator-norm smoothness of transported quadratic forms

Compactly sampled coefficients act on scalar L² by bounded multipliers.
A finite list of bounded chart restrictions therefore supplies an
operator-norm smooth Gram family, independently of the form degree.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (p : Z → K)

theorem l2_multiplier (hp : Measurable p) :
    ∃ M : C(K,ℝ) →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      ∀ g u, ∀ᵐ z ∂μ, M g u z = g (p z) * u z := by
  have hl (g : C(K,ℝ)) (u : Lp ℝ 2 μ) : MemLp (fun z => g (p z) * u z) 2 μ := by
    apply ((Lp.memLp u).norm.const_mul ‖g‖).mono'
      ((g.continuous.measurable.comp hp).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    exact Eventually.of_forall fun z => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (g.norm_coe_le_norm (p z)) (norm_nonneg _))
  let M := fun g u => (hl g u).toLp _
  have he (g : C(K,ℝ)) (u : Lp ℝ 2 μ) : ∀ᵐ z ∂μ, M g u z = g (p z) * u z :=
    (hl g u).coeFn_toLp
  let A : C(K,ℝ) →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := fun g => {
      toFun := M g
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [he g (u+v),Lp.coeFn_add u v,Lp.coeFn_add (M g u) (M g v),
          he g u,he g v] with z h h1 h2 h3 h4
        rw [h,h1,h2,Pi.add_apply,Pi.add_apply,h3,h4,mul_add]
      map_smul' := fun c u => by
        change M g (c • u) = c • M g u
        apply Lp.ext
        filter_upwards [he g (c • u),Lp.coeFn_smul c u,Lp.coeFn_smul c (M g u),
          he g u] with z h h1 h2 h3
        rw [h,h1,h2,Pi.smul_apply,Pi.smul_apply,h3,smul_eq_mul,smul_eq_mul,mul_left_comm] }
    map_add' := fun g h => by
      ext1 u
      change M (g+h) u = M g u + M h u
      apply Lp.ext
      filter_upwards [he (g+h) u,Lp.coeFn_add (M g u) (M h u),he g u,he h u]
        with z h0 h1 h2 h3
      rw [h0,h1,Pi.add_apply,h2,h3,ContinuousMap.add_apply,add_mul]
    map_smul' := fun c g => by
      ext1 u
      change M (c • g) u = c • M g u
      apply Lp.ext
      filter_upwards [he (c • g) u,Lp.coeFn_smul c (M g u),he g u] with z h h1 h2
      rw [h,h1,Pi.smul_apply,h2,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc] }
  refine ⟨LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K,ℝ)) (F := Lp ℝ 2 μ) (G := Lp ℝ 2 μ) (σ₂₃ := RingHom.id ℝ)
    (σ₁₃ := RingHom.id ℝ) A 1 ?_, ?_⟩
  · intro g u
    rw [one_mul]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he g u] with z h
    change ‖M g u z‖ ≤ _
    rw [h,norm_mul]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm _) (norm_nonneg _)
  · exact he

variable {M E H ι : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [Fintype ι]

/-- Realize a finite sum of weighted chart pairings as a smooth family
of bounded operators. The same theorem works for any form degree. -/
theorem gram_operator (hp : Measurable p) (r : K → M) (hr : Continuous r)
    (R S : ι → H →L[ℝ] Lp ℝ 2 μ) (q : ι → M → E → ℝ)
    (hq : ∀ i, ContDiff ℝ ∞ (Function.uncurry (q i))) :
    ∃ Q : E → H →L[ℝ] H, ContDiff ℝ ∞ Q ∧
      ∀ t u v, ⟪u, Q t v⟫_ℝ = ⟪u,v⟫_ℝ + ∑ i, ∫ z,
        R i u z * (q i (r (p z)) t * S i v z) ∂μ := by
  obtain ⟨A,hA⟩ := l2_multiplier μ p hp
  let c := fun (i : ι) (t : E) =>
    (⟨fun k => q i (r k) t, (hq i).continuous.comp (hr.prodMk continuous_const)⟩ : C(K,ℝ))
  have hc (i : ι) : ContDiff ℝ ∞ (c i) :=
    smooth_sample r hr (hq i) (fun _ _ => rfl)
  let B := fun i t => (ContinuousLinearMap.adjoint (R i)).comp ((A (c i t)).comp (S i))
  have hb (i : ι) : ContDiff ℝ ∞ (B i) :=
    contDiff_const.clm_comp ((A.contDiff.comp (hc i)).clm_comp contDiff_const)
  refine ⟨fun t => 1 + ∑ i, B i t,
    contDiff_const.add (ContDiff.sum (fun i _ => hb i)),?_⟩
  intro t u v
  rw [_root_.add_apply,one_apply_eq_self,inner_add_right,_root_.sum_apply,inner_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold B
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA (c i t) (S i v)] with z hz
  rw [Real.inner_apply,hz]
  rfl

/-- Only a scalar change-of-variables identity is needed to recover
the transported Gram operator and its operator-norm smoothness. -/
theorem transported_gram (hp : Measurable p) (r : K → M) (hr : Continuous r)
    (R S : ι → H →L[ℝ] Lp ℝ 2 μ) (q : ι → M → E → ℝ)
    (hq : ∀ i, ContDiff ℝ ∞ (Function.uncurry (q i)))
    (T : E → H ≃L[ℝ] H) (h0 : ∀ x, T 0 x = x)
    (hg : ∀ᶠ t in 𝓝 0, ∀ u v, ⟪(T t).symm u,(T t).symm v⟫_ℝ =
        ⟪u,v⟫_ℝ + ∑ i, ∫ z, R i u z * (q i (r (p z)) t * S i v z) ∂μ) :
    ∃ Q : E → H →L[ℝ] H, ContDiff ℝ ∞ Q ∧ Q 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u,(T t).symm v⟫_ℝ := by
  obtain ⟨Q,hQ,hq'⟩ := gram_operator μ p hp r hr R S q hq
  have he : ∀ᶠ t in 𝓝 0, ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u,(T t).symm v⟫_ℝ :=
    hg.mono fun t ht u v => (hq' t u v).trans (ht u v).symm
  refine ⟨Q,hQ,?_,he⟩
  have h (u : H) : (T 0).symm u = u := by
    exact ((T 0).symm_apply_eq).mpr (h0 u).symm
  ext1 v
  exact ext_inner_left ℝ fun u => by
    rw [he.self_of_nhds,h,h,one_apply_eq_self]

end OMA.OfAnalytic
end

/-!
# Transported Gram by a local half-density change of variables

Real scalar L² chart coordinates use an orthonormal frame with the
square root of the volume density absorbed into the coefficients.
The assumptions involve only this fixed frame and a finite matrix
expressing ordinary pointwise pullback with the half-Jacobian factor.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem half_density_inner {Φ : E → E} (hd : Differentiable ℝ Φ)
    (hi : Function.Bijective Φ) (u v a b : Lp ℝ 2 μ)
    (hu : ∀ᵐ x ∂μ, √|(fderiv ℝ Φ x).det| * u (Φ x) = a x)
    (hv : ∀ᵐ x ∂μ, √|(fderiv ℝ Φ x).det| * v (Φ x) = b x) :
    ⟪u,v⟫_ℝ = ⟪a,b⟫_ℝ := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    (f := Φ) (f' := fderiv ℝ Φ) (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt)
    hi.1.injOn (fun y => ⟪u y,v y⟫_ℝ)
  rw [image_univ,Set.range_eq_univ.mpr hi.2,setIntegral_univ,setIntegral_univ] at h
  rw [L2.inner_def,L2.inner_def,h]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [← hx,← hy,Real.inner_apply,Real.inner_apply,smul_eq_mul,
    mul_mul_mul_comm,Real.mul_self_sqrt (abs_nonneg _)]

variable {K M H F ι : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]

/-- Z comprises the unaffected part of the frame. R comprises the finite
list of scalar L² coordinates in the moving chart. The finite matrix B
accounts for the change of frame, the pullback and the square root of
the absolute Jacobian. It is only required to be sampled on a compact K. -/
theorem frame_gram (p : E → K) (hp : Measurable p) (r : K → M) (hr : Continuous r)
    (Z : H →L[ℝ] F) (R : ι → H →L[ℝ] Lp ℝ 2 μ)
    (hR : ∀ u v, ⟪u,v⟫_ℝ = ⟪Z u,Z v⟫_ℝ + ∑ i, ⟪R i u,R i v⟫_ℝ)
    (B : ι → ι → M → E → ℝ) (hB : ∀ i k, ContDiff ℝ ∞ (Function.uncurry (B i k)))
    (Φ : E → E → E) (hΦ : ∀ᶠ t in 𝓝 0, Differentiable ℝ (Φ t) ∧ Function.Bijective (Φ t))
    (T : E → H ≃L[ℝ] H) (h0 : ∀ x, T 0 x = x)
    (hZ : ∀ᶠ t in 𝓝 0, ∀ u, Z ((T t).symm u) = Z u)
    (hb : ∀ᶠ t in 𝓝 0, ∀ i u, ∀ᵐ x ∂μ,
      √|(fderiv ℝ (Φ t) x).det| * R i ((T t).symm u) (Φ t x) =
        ∑ k, B i k (r (p x)) t * R k u x) :
    ∃ Q : E → H →L[ℝ] H, ContDiff ℝ ∞ Q ∧ Q 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u,(T t).symm v⟫_ℝ := by
  obtain ⟨A,hA⟩ := l2_multiplier μ p hp
  let c := fun (i k : ι) (t : E) =>
    (⟨fun w => B i k (r w) t, (hB i k).continuous.comp (hr.prodMk continuous_const)⟩ : C(K,ℝ))
  have hc (i k : ι) : ContDiff ℝ ∞ (c i k) :=
    smooth_sample r hr (hB i k) (fun _ _ => rfl)
  let S := fun i t => ∑ k, (A (c i k t)).comp (R k)
  have hs (i : ι) : ContDiff ℝ ∞ (S i) :=
    ContDiff.sum (fun k _ => (A.contDiff.comp (hc i k)).clm_comp contDiff_const)
  have hS (i : ι) (t : E) (u : H) :
      ∀ᵐ x ∂μ, S i t u x = ∑ k, B i k (r (p x)) t * R k u x := by
    unfold S
    rw [_root_.sum_apply]
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => A (c i k t) (R k u)),
      ae_all_iff.mpr (fun k => hA (c i k t) (R k u))] with x he ha
    rw [he,Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => ha k
  let Q := fun t => (ContinuousLinearMap.adjoint Z).comp Z +
    ∑ i, (ContinuousLinearMap.adjoint (S i t)).comp (S i t)
  have hQ : ContDiff ℝ ∞ Q := by
    have had : ContDiff ℝ ∞
        (ContinuousLinearMap.adjoint : (H →L[ℝ] Lp ℝ 2 μ) → Lp ℝ 2 μ →L[ℝ] H) :=
      (ContinuousLinearMap.adjoint : (H →L[ℝ] Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp ℝ 2 μ →L[ℝ] H).contDiff
    exact contDiff_const.add (ContDiff.sum (fun i _ =>
      (had.comp (hs i)).clm_comp (hs i)))
  have he : ∀ᶠ t in 𝓝 0, ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u,(T t).symm v⟫_ℝ := by
    filter_upwards [hΦ,hZ,hb] with t ht hz hb'
    intro u v
    unfold Q
    rw [hR ((T t).symm u),hz,hz,_root_.add_apply,inner_add_right,_root_.sum_apply,
      inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
    symm
    apply half_density_inner μ ht.1 ht.2
    · filter_upwards [hb' i u,hS i t u] with x hu hs'
      exact hu.trans hs'.symm
    · filter_upwards [hb' i v,hS i t v] with x hv hs'
      exact hv.trans hs'.symm
  refine ⟨Q,hQ,?_,he⟩
  have h (u : H) : (T 0).symm u = u := ((T 0).symm_apply_eq).mpr (h0 u).symm
  ext1 v
  exact ext_inner_left ℝ fun u => by
    rw [he.self_of_nhds,h,h,one_apply_eq_self]

end OMA.OfAnalytic
end

/-!
# Smooth motion of orthogonal representatives

The acting family itself needs no continuity in operator norm.
Only the transported quadratic forms need to vary smoothly.
-/
noncomputable section
open Filter Set
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local solution of a smoothly varying linear system through the
identity is automatically smooth, even if no continuity of the given
solution was assumed. -/
theorem smooth_solution {A : E → H →L[ℝ] H} {x : E → H} {y : H}
    (hA : ContDiffAt ℝ ∞ A 0) (h0 : A 0 = 1)
    (he : ∀ᶠ t in 𝓝 0, A t (x t) = y) : ContDiffAt ℝ ∞ x 0 := by
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (A 0) := by
    rw [h0]
    exact contDiffAt_ringInverse ℝ (1 : (H →L[ℝ] H)ˣ)
  have hv : ∀ᶠ t in 𝓝 0, IsUnit (A t) :=
    hA.continuousAt.eventually (Units.isOpen.eventually_mem (by
      change IsUnit (A 0)
      rw [h0]
      exact isUnit_one))
  have hs : ContDiffAt ℝ ∞ (fun t => Ring.inverse (A t) y) 0 :=
    (hinv.comp 0 hA).clm_apply contDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [he,hv] with t ht hu
  rw [← ht, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hu,
      one_apply_eq_self]

omit [CompleteSpace H] [NormedSpace ℝ E] in
theorem weighted_system (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Q : E → H →L[ℝ] H} {x : E → H} {y : H}
    (he : ∀ᶠ t in 𝓝 0, x t - y ∈ W ∧ Q t (x t) ∈ Wᗮ) :
    ∀ᶠ t in 𝓝 0, (1 - W.starProjection + W.starProjection * Q t : H →L[ℝ] H) (x t) =
      y - W.starProjection y := by
  let P := W.starProjection
  filter_upwards [he] with t ht
  have hP : P (x t - y) = x t - y :=
    Submodule.starProjection_eq_self_iff.mpr ht.1
  have hz : P (Q t (x t)) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal W.zero_mem (by simpa using ht.2)
  rw [map_sub] at hP
  change (1 - P + P * Q t : H →L[ℝ] H) (x t) = _
  rw [_root_.add_apply, _root_.sub_apply, mul_apply_eq_comp,
    one_apply_eq_self, hz, add_zero]
  calc
    _ = y - P y + ((x t - y) - (P (x t) - P y)) := by abel
    _ = _ := by rw [hP, sub_self, add_zero]

/-- A weighted orthogonal representative of a fixed affine coset. -/
theorem smooth_weighted (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    {Q : E → H →L[ℝ] H} {x : E → H} {y : H}
    (hQ : ContDiffAt ℝ ∞ Q 0) (h0 : Q 0 = 1)
    (he : ∀ᶠ t in 𝓝 0, x t - y ∈ W ∧ Q t (x t) ∈ Wᗮ) :
    ContDiffAt ℝ ∞ x 0 := by
  let P := W.starProjection
  let A : E → H →L[ℝ] H := fun t => 1 - P + P * Q t
  have ha : ContDiffAt ℝ ∞ A 0 := contDiffAt_const.add (contDiffAt_const.mul hQ)
  have h1 : A 0 = 1 := by simp [A,h0]
  apply smooth_solution (y := y - P y) ha h1
  exact weighted_system W he

omit [CompleteSpace H] [NormedSpace ℝ E] in
theorem orbit_weighted (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : E → H ≃L[ℝ] H) (Q : E → H →L[ℝ] H) (y : H)
    (hT : ∀ᶠ t in 𝓝 0, T t y - y ∈ W ∧
      (∀ v ∈ W, T t v ∈ W) ∧ (∀ v ∈ W, (T t).symm v ∈ W) ∧
      ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u, (T t).symm v⟫_ℝ) :
    ∀ᶠ t in 𝓝 0, T t (y - W.starProjection y) - y ∈ W ∧
      Q t (T t (y - W.starProjection y)) ∈ Wᗮ := by
  filter_upwards [hT] with t ht
  obtain ⟨hy, hp, hm, hg⟩ := ht
  constructor
  · rw [map_sub, sub_right_comm]
    exact W.sub_mem hy (hp _ (W.starProjection_apply_mem y))
  · intro v hv
    rw [hg, ContinuousLinearEquiv.symm_apply_apply]
    exact W.sub_starProjection_mem_orthogonal y _ (hm v hv)

/-- Let T preserve the space of corrections in both directions and
the affine class of y. If the norms transported by inverse T have smooth
Gram operators Q with Q(0) = I, then the orbit of the minimal vector
is smooth in the Hilbert norm. -/
theorem smooth_orbit (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : E → H ≃L[ℝ] H) (Q : E → H →L[ℝ] H) (y : H)
    (hQ : ContDiffAt ℝ ∞ Q 0) (h0 : Q 0 = 1)
    (hT : ∀ᶠ t in 𝓝 0, T t y - y ∈ W ∧
      (∀ v ∈ W, T t v ∈ W) ∧ (∀ v ∈ W, (T t).symm v ∈ W) ∧
      ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u, (T t).symm v⟫_ℝ) :
    ContDiffAt ℝ ∞ (fun t => T t (y - W.starProjection y)) 0 := by
  apply smooth_weighted W (y := y) hQ h0
  exact orbit_weighted W T Q y hT

end OMA.OfAnalytic
end

/-!
# Local recovery from smooth integrals over small cubes

The cube uses the maximum norm on the real coordinate space.
Recover the coefficient by the radial Taylor coefficient of order
equal to the real dimension, with Lebesgue differentiation.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace OMA.OfAnalytic
/-- A finite one-sided quotient limit recovers the Taylor coefficient. -/
theorem recover_limit (n : ℕ) {f : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : Tendsto (fun t : ℝ => f t / t^n) (𝓝[>] 0) (𝓝 a)) :
    iteratedDeriv n f 0 / (n.factorial : ℝ) = a := by
  have aux : ∀ m : ℕ, m ≤ n →
      iteratedDeriv m f 0 / (m.factorial : ℝ) = a * (0:ℝ)^(n-m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmn
      have prev (k : ℕ) (hk : k < m) : iteratedDeriv k f 0 = 0 := by
        have hp := ih k hk (by omega)
        rw [zero_pow (show n-k ≠ 0 by omega), mul_zero] at hp
        exact (div_eq_zero_iff.mp hp).resolve_right (by positivity)
      have ht : Tendsto (fun t : ℝ => f t / t^m) (𝓝[>] 0) (𝓝 (a * (0:ℝ)^(n-m))) := by
        have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        apply (h.mul (h0.pow (n-m))).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hn : t ≠ 0 := (mem_Ioi.mp ht).ne'
        change f t / t^n * t^(n-m) = f t / t^m
        rw [show t^n = t^m * t^(n-m) by rw [← pow_add, Nat.add_sub_of_le hmn]]
        field_simp
      have hu := (taylor_isLittleO_univ (x₀ := (0:ℝ))
        (contDiff_infty.mp hf m)).tendsto_div_nhds_zero
      have hr : Tendsto (fun t : ℝ => f t / t^m -
          iteratedDeriv m f 0 / (m.factorial : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        apply (hu.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hn : t ≠ 0 := (mem_Ioi.mp ht).ne'
        simp only [taylor_within_apply, Finset.sum_range_succ, sub_zero,
          smul_eq_mul, iteratedDerivWithin_univ]
        rw [Finset.sum_eq_zero (fun k hk => by rw [prev k (Finset.mem_range.mp hk), mul_zero]),
          zero_add]
        field_simp
      exact (sub_eq_zero.mp (tendsto_nhds_unique
        (ht.sub (tendsto_const_nhds (x := iteratedDeriv m f 0 / (m.factorial : ℝ)))) hr)).symm
  simpa using aux n le_rfl

/-- Joint smoothness of the one-variable Taylor coefficient with a parameter. -/
theorem smooth_radial_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (G : E → ℝ → ℝ) (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ ∞ (fun x => iteratedDeriv n (G x) 0) := by
  induction n generalizing G with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hG.comp (contDiff_id.prodMk contDiff_const)
  | succ n ih =>
    simp only [iteratedDeriv_succ']
    apply ih (fun x => deriv (G x))
    have hu : ContDiff ℝ ∞ (Function.uncurry (fun p : E × ℝ => G p.1)) :=
      hG.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    exact ContDiff.fderiv_apply (f := fun p : E × ℝ => G p.1) (g := Prod.snd)
      (k := fun _ => 1) hu contDiff_snd contDiff_const (by simp)

variable {m : ℕ}

theorem cube_volume (x : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (closedBall x t) = (2*t)^m := by
  let a := fun i => x i - t
  let b := fun i => x i + t
  have hab : a ≤ b := fun i => sub_le_self _ ht |>.trans (le_add_of_nonneg_right ht)
  have he : closedBall x t = Icc a b := by
    simp only [closedBall_pi x ht, Real.closedBall_eq_Icc]
    exact Set.pi_univ_Icc a b
  rw [he, measureReal_def, Real.volume_Icc_pi_toReal hab]
  have e (i : Fin m) : b i - a i = 2*t := by dsimp [a,b]; ring
  simp [e]

/-- If integrals of a locally integrable function over all sufficiently
small cubes agree locally with a smooth function of the center and the
radius, the original function has a smooth representative on that set. -/
theorem smooth_rep_of_cubes {U : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hf : LocallyIntegrable f volume) (G : (Fin m → ℝ) → ℝ → ℝ)
    (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (he : ∀ x ∈ U, ∀ᶠ t in 𝓝[>] (0:ℝ), G x t = ∫ z in closedBall x t, f z) :
    ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ᵐ x ∂volume, x ∈ U → g x = f x := by
  let B := fun (x : Fin m → ℝ) (t : ℝ) => G x t / 2^m
  have hB : ContDiff ℝ ∞ (Function.uncurry B) := hG.div_const _
  refine ⟨fun x => iteratedDeriv m (B x) 0 / (m.factorial : ℝ),
    (smooth_radial_deriv m B hB).div_const _, ?_⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average.{0,0,0} volume hf 0] with x hx
  intro hu
  apply recover_limit
  · exact hB.comp (contDiff_const.prodMk contDiff_id)
  · have hl := hx (fun _ : ℝ => x) id (tendsto_id (α := ℝ) (x := 𝓝[>] (0:ℝ)))
      (Eventually.of_forall fun t => by simp)
    apply hl.congr'
    filter_upwards [he x hu, self_mem_nhdsWithin] with t ht htp
    change (⨍ z in closedBall x t, f z) = G x t / 2^m / t^m
    rw [setAverage_eq, cube_volume x (mem_Ioi.mp htp).le, ht, mul_pow,
        smul_eq_mul, div_div, div_eq_inv_mul]

end OMA.OfAnalytic
end

/-!
# From smooth cumulative integrals to smooth representatives

The proof is finite inclusion-exclusion followed by the one-dimensional
Taylor coefficient extraction and Lebesgue differentiation in OfAnalyticCube.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace OMA.OfAnalytic
variable {m : ℕ}

private theorem box_ind (a b z : Fin m → ℝ) (hab : a ≤ b) (f : (Fin m → ℝ) → ℝ) :
    (univ.pi (fun i => Ioc (a i) (b i))).indicator f z =
     ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
       (-1:ℝ)^S.card * (Iic (fun i => if i ∈ S then a i else b i)).indicator f z := by
  classical
  let A := fun i => if z i ≤ b i then (1:ℝ) else 0
  let B := fun i => if z i ≤ a i then (1:ℝ) else 0
  have hdiff (i : Fin m) : A i - B i =
      (if z i ∈ Ioc (a i) (b i) then (1:ℝ) else 0) := by
    by_cases h : z i ≤ a i
    · simp [A,B,h,h.trans (hab i),not_lt.mpr h]
    · simp [A,B,h,lt_of_not_ge h]
  have hleft : (univ.pi (fun i => Ioc (a i) (b i))).indicator f z =
      (∏ i, (A i-B i)) * f z := by
    simp_rw [hdiff]
    rw [Fintype.prod_boole]
    simp [Set.indicator,Set.mem_pi]
  rw [hleft,Finset.prod_sub,Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : ((∏ i ∈ Finset.univ \ S, A i) * ∏ i ∈ S, B i) =
      ∏ i, (if z i ≤ (if i ∈ S then a i else b i) then (1:ℝ) else 0) := by
    conv_rhs => rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [A,(Finset.mem_sdiff.mp hi).2]
    · exact Finset.prod_congr rfl fun i hi => by simp [B,hi]
  rw [mul_assoc ((-1:ℝ)^S.card),e,Fintype.prod_boole,mul_assoc]
  congr 1
  simp [Set.indicator,Pi.le_def]

theorem cube_from_orthants {f : (Fin m → ℝ) → ℝ} (hf : Integrable f volume)
    (x : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y in closedBall x t, f y) =
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (-1:ℝ)^S.card *
      ∫ y in Iic (fun i => if i ∈ S then x i - t else x i + t), f y := by
  let a := fun i => x i - t
  let b := fun i => x i + t
  have hab : a ≤ b := fun i => sub_le_self _ ht |>.trans (le_add_of_nonneg_right ht)
  have he : closedBall x t = Icc a b := by
    simp only [closedBall_pi x ht, Real.closedBall_eq_Icc]
    exact Set.pi_univ_Icc a b
  have hbox : (univ.pi (fun i => Ioc (a i) (b i))) =ᵐ[volume] Icc a b :=
    Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)
  rw [he, ← setIntegral_congr_set hbox,
      ← integral_indicator (MeasurableSet.univ_pi fun i => measurableSet_Ioc)]
  simp_rw [box_ind a b _ hab f]
  rw [integral_finsetSum _ (fun S _ => Integrable.const_mul
        (hf.indicator measurableSet_Iic) _)]
  exact Finset.sum_congr rfl (fun S _ => by
    rw [integral_const_mul, integral_indicator measurableSet_Iic])

/-- A smooth scalar function agreeing with the cumulative integral
on an open box supplies a smooth representative of the integrand there. -/
theorem smooth_rep_of_cumulative {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {f : (Fin m → ℝ) → ℝ} (hf : Integrable f volume)
    (G : (Fin m → ℝ) → ℝ) (hG : ContDiff ℝ ∞ G)
    (he : ∀ x ∈ U, G x = ∫ z in Iic x, f z) :
    ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ᵐ x ∂volume, x ∈ U → g x = f x := by
  let v := fun (S : Finset (Fin m)) (x : Fin m → ℝ) (t : ℝ) (i : Fin m) =>
    if i ∈ S then x i - t else x i + t
  let A := fun (x : Fin m → ℝ) (t : ℝ) =>
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (-1:ℝ)^S.card * G (v S x t)
  have hv (S : Finset (Fin m)) : ContDiff ℝ ∞ (Function.uncurry (v S)) := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ S
    · simp only [Function.uncurry, v, if_pos hi]
      fun_prop
    · simp only [Function.uncurry, v, if_neg hi]
      fun_prop
  refine smooth_rep_of_cubes hf.locallyIntegrable A ?_ ?_
  · exact ContDiff.sum fun S _ => contDiff_const.mul (hG.comp (hv S))
  intro x hx
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ S : Finset (Fin m), v S x t ∈ U := by
    apply eventually_all.mpr
    intro S
    have hc : Continuous (v S x) := (hv S).continuous.comp (continuous_const.prodMk continuous_id)
    have hv0 : v S x 0 = x := by ext i; simp [v]
    exact (hc.continuousAt.eventually (hU.eventually_mem (hv0.symm ▸ hx))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hnear,self_mem_nhdsWithin] with t ht hp
  rw [cube_from_orthants hf x (mem_Ioi.mp hp).le]
  exact Finset.sum_congr rfl fun S _ => congrArg ((-1:ℝ)^S.card * ·) (he _ (ht S))

end OMA.OfAnalytic
end

/-!
# A local regularity criterion for a minimum-norm representative

The group operators T need not vary continuously in operator norm.
The geometric inputs are an identity for the transported metric and
one moving-box integration identity for a coordinate coefficient.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

theorem solution_germ {A : E → H →L[ℝ] H} {x : E → H} {y : H}
    (hA : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A t) (h0 : A 0 = 1)
    (he : ∀ᶠ t in 𝓝 0, A t (x t) = y) :
    ∃ g : E → H, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] x := by
  have hv : ∀ᶠ t in 𝓝 0, IsUnit (A t) :=
    hA.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem (by
      change IsUnit (A 0)
      rw [h0]
      exact isUnit_one))
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp (hA.and hv)
  let b : ContDiffBump (0:E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let p := fun t : E => b t • t
  have hp : ContDiff ℝ ∞ p := b.contDiff.smul contDiff_id
  have ht (t : E) : p t ∈ ball (0:E) r := by
    by_cases h : dist t 0 < r
    · rw [dist_zero_right] at h
      rw [mem_ball,dist_zero_right]
      change ‖b t • t‖ < r
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) h
    · have hz : b t = 0 := b.zero_of_le_dist (le_of_not_gt h)
      simpa [p,hz] using hr
  refine ⟨fun t => Ring.inverse (A (p t)) y, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    obtain ⟨hAt,hu⟩ := hrb (ht t)
    have hi : ContDiffAt ℝ ∞ Ring.inverse (A (p t)) :=
      contDiffAt_ringInverse ℝ (IsUnit.unit hu)
    exact (hi.comp t (hAt.comp t hp.contDiffAt)).clm_apply contDiffAt_const
  · filter_upwards [he,hv,b.eventuallyEq_one] with t ht hu hb
    change b t = 1 at hb
    rw [show p t = t by simp [p,hb], ← ht, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hu, one_apply_eq_self]

variable {m : ℕ}

/-- The coefficient f agrees almost everywhere around 0 with a globally
smooth function. The left inverse for the moving box is an ordinary scalar
weight times one fixed bounded functional on the orbit. -/
theorem local_regularity (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : (Fin m → ℝ) → H ≃L[ℝ] H) (Q : (Fin m → ℝ) → H →L[ℝ] H) (y : H)
    (hQ : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Q t) (h0 : Q 0 = 1)
    (hT : ∀ᶠ t in 𝓝 0, T t y - y ∈ W ∧
      (∀ v ∈ W, T t v ∈ W) ∧ (∀ v ∈ W, (T t).symm v ∈ W) ∧
      ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u, (T t).symm v⟫_ℝ)
    (L : H →L[ℝ] ℝ) (w : (Fin m → ℝ) → ℝ) (hw : ContDiff ℝ ∞ w)
    {f : (Fin m → ℝ) → ℝ} (hf : Integrable f volume)
    (hbox : ∀ᶠ t in 𝓝 0, w t * L (T t (y - W.starProjection y)) = ∫ z in Iic t, f z) :
    ∃ (U : Set (Fin m → ℝ)) (g : (Fin m → ℝ) → ℝ),
      0 ∈ U ∧ IsOpen U ∧ ContDiff ℝ ∞ g ∧ ∀ᵐ x ∂volume, x ∈ U → g x = f x := by
  let P := W.starProjection
  let A := fun t => (1 - P + P * Q t : H →L[ℝ] H)
  have ha : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A t :=
    hQ.mono fun _ ht => contDiffAt_const.add (contDiffAt_const.mul ht)
  have h1 : A 0 = 1 := by simp [A,h0]
  obtain ⟨G,hG,hGe⟩ := solution_germ ha h1
    (weighted_system W (orbit_weighted W T Q y hT))
  obtain ⟨U,hu,ho,hz⟩ := _root_.mem_nhds_iff.mp (hbox.and hGe)
  obtain ⟨g,hg,hfg⟩ := smooth_rep_of_cumulative ho hf (fun t => w t * L (G t))
    (hw.mul (L.contDiff.comp hG)) (fun t ht => by rw [(hu ht).2,(hu ht).1])
  exact ⟨U,g,hz,ho,hg,hfg⟩

end OMA.OfAnalytic
end

/-!
# Coordinate dilations and the moving-box identity

Normalize chart dimensions so that the fixed box is [-1,0]^m and
the local dilation agrees with x ↦ (1+t)x+t on a neighborhood of it.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic
variable {m : ℕ}

private theorem dilate_image (t : Fin m → ℝ) (ht : ∀ i, 0 < 1 + t i) :
    (fun z => (1 + t) * z + t) '' Icc (-1) 0 = Icc (-1) t := by
  ext y
  constructor
  · rintro ⟨x,⟨h1,h2⟩,rfl⟩
    constructor
    · intro i
      change -(1:ℝ) ≤ (1 + t i) * x i + t i
      have hw : -(1:ℝ) ≤ x i := h1 i
      linarith [mul_le_mul_of_nonneg_left hw (ht i).le]
    · intro i
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (ht i).le (h2 i))
  · intro hy
    refine ⟨fun i => (y i - t i) / (1 + t i),⟨?_,?_⟩,?_⟩
    · intro i
      change -(1:ℝ) ≤ (y i - t i) / (1 + t i)
      rw [le_div_iff₀ (ht i)]
      linarith [show -(1:ℝ) ≤ y i from hy.1 i]
    · intro i
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy.2 i)) (ht i).le
    · ext i
      exact (congrArg (· + t i) (mul_div_cancel₀ (y i - t i) (ht i).ne')).trans
        (sub_add_cancel _ _)

theorem dilation_integral (t : Fin m → ℝ) (ht : ∀ i, 0 < 1 + t i)
    (f : (Fin m → ℝ) → ℝ) :
    (∫ y in Icc (-1) t, f y) = (∏ i, (1 + t i)) *
      ∫ z in Icc (-1) 0, f ((1 + t) * z + t) := by
  let D := ContinuousLinearMap.mul ℝ (Fin m → ℝ) (1 + t)
  let Φ := fun z => (1 + t) * z + t
  have hd : ∀ z ∈ Icc (-1) 0, HasFDerivWithinAt Φ D (Icc (-1) 0) z :=
    fun _ _ => (D.hasFDerivAt.add_const t).hasFDerivWithinAt
  have hi : Function.Injective Φ := by
    intro x y he
    ext i
    have h : (1+t i) * x i = (1+t i) * y i := congrFun (add_right_cancel he) i
    exact mul_left_cancel₀ (ht i).ne' h
  have he : D.det = ∏ i, (1+t i) := by
    change LinearMap.det D.toLinearMap = _
    rw [← LinearMap.det_toMatrix']
    have hm : LinearMap.toMatrix' D.toLinearMap = Matrix.diagonal (1+t) := by
      ext i j
      rw [LinearMap.toMatrix'_apply]
      change (1+t i) * (Pi.single j (1:ℝ) : Fin m → ℝ) i = _
      by_cases h : i = j <;> simp [Matrix.diagonal,h]
    rw [hm,Matrix.det_diagonal]
    rfl
  rw [← dilate_image t ht,
    integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc
      (f' := fun _ => D) hd hi.injOn f]
  simp only [he,abs_of_pos (Finset.prod_pos (fun i _ => ht i)),smul_eq_mul,integral_const_mul]
  rfl

theorem moving_box (t : Fin m → ℝ) (ht : ∀ i, 0 < 1 + t i) (hu : t ≤ 1)
    {i j : Fin m} (hij : i ≠ j) (f : (Fin m → ℝ) → ℝ) :
    (∏ k ∈ (Finset.univ.erase i).erase j, (1 + t k)) *
      (∫ z in Icc (-1) 0, (1 + t i) * (1 + t j) * f ((1 + t) * z + t)) =
    ∫ y in Iic t, (Icc (-1) 1).indicator f y := by
  have hs : Iic t ∩ Icc (-1) 1 = Icc (-1) t := by
    ext y
    exact ⟨fun hy => ⟨hy.2.1,hy.1⟩, fun hy => ⟨hy.2,hy.1,hy.2.trans hu⟩⟩
  rw [setIntegral_indicator measurableSet_Icc,hs,dilation_integral t ht,
      integral_const_mul,← mul_assoc, mul_comm (1 + t i),← mul_assoc,
      Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Input only the integral of the pulled-back coefficient on a fixed box.
The raw coefficient f must be integrable on the larger coordinate box. -/
theorem local_dilation (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : (Fin m → ℝ) → H ≃L[ℝ] H) (Q : (Fin m → ℝ) → H →L[ℝ] H) (y : H)
    (hQ : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Q t) (h0 : Q 0 = 1)
    (hT : ∀ᶠ t in 𝓝 0, T t y - y ∈ W ∧
      (∀ v ∈ W, T t v ∈ W) ∧ (∀ v ∈ W, (T t).symm v ∈ W) ∧
      ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u, (T t).symm v⟫_ℝ)
    {i j : Fin m} (hij : i ≠ j) (L : H →L[ℝ] ℝ)
    {f : (Fin m → ℝ) → ℝ} (hf : IntegrableOn f (Icc (-1) 1) volume)
    (hbox : ∀ᶠ t in 𝓝 0, L (T t (y - W.starProjection y)) =
       ∫ z in Icc (-1) 0, (1+t i) * (1+t j) * f ((1+t)*z+t)) :
    ∃ (U : Set (Fin m → ℝ)) (g : (Fin m → ℝ) → ℝ),
      0 ∈ U ∧ IsOpen U ∧ ContDiff ℝ ∞ g ∧ ∀ᵐ x ∂volume, x ∈ U → g x = f x := by
  let w := fun t : Fin m → ℝ => ∏ k ∈ (Finset.univ.erase i).erase j, (1 + t k)
  have hw : ContDiff ℝ ∞ w := by unfold w; fun_prop
  have hs (t : Fin m → ℝ) (ht : t ∈ ball 0 1) : (∀ i, 0 < 1 + t i) ∧ t ∈ Icc (-1) 1 := by
    rw [mem_ball,dist_zero_right] at ht
    have hh (k : Fin m) : -1 < t k ∧ t k < 1 :=
      abs_lt.mp ((norm_le_pi_norm t k).trans_lt ht)
    exact ⟨fun k => by linarith [(hh k).1], fun k => (hh k).1.le,fun k => (hh k).2.le⟩
  have hcum : ∀ᶠ t in 𝓝 0, w t * L (T t (y - W.starProjection y)) =
      ∫ z in Iic t, (Icc (-1) 1).indicator f z := by
    filter_upwards [hbox,ball_mem_nhds _ one_pos] with t hb ht
    rw [hb]
    exact moving_box t (hs t ht).1 (hs t ht).2.2 hij f
  obtain ⟨U,g,hz,ho,hg,he⟩ := local_regularity W T Q y hQ h0 hT L w hw
    (integrable_indicator_iff measurableSet_Icc |>.2 hf) hcum
  refine ⟨U ∩ ball 0 1,g,⟨hz,mem_ball_self one_pos⟩,ho.inter isOpen_ball,hg,?_⟩
  filter_upwards [he] with x hx hu
  exact (hx hu.1).trans (indicator_of_mem (hs x hu.2).2 _)

end OMA.OfAnalytic
end

/-!
# Smooth localized coordinate dilations

The perturbation of the identity has Lipschitz constant below one.
Approximation by the identity gives a global homeomorphism, and the
inverse-function theorem gives a smooth inverse.
-/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace OMA.OfAnalytic
variable {m : ℕ}

theorem small_perturbation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a : E → E} {c : ℝ≥0} (ha : ContDiff ℝ ∞ a)
    (hl : LipschitzWith c a) (hc : c < 1) :
    ∃ F : E ≃ₜ E, (∀ x, F x = x + a x) ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm := by
  let I := ContinuousLinearEquiv.refl ℝ E
  let f := fun x => x + a x
  have hs : ApproximatesLinearOn f (I : E →L[ℝ] E) univ c := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [lipschitzOnWith_univ, show f - ⇑(I : E →L[ℝ] E) = a by
      ext x; exact add_sub_cancel_left x (a x)]
    exact hl
  have hle : Subsingleton E ∨ c < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial E with
    | inl h => exact Or.inl h
    | inr h =>
      right
      change c < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id,inv_one]
      exact hc
  let F := hs.toHomeomorph f hle
  have hu (x : E) : IsUnit ((1 : E →L[ℝ] E) + fderiv ℝ a x) := by
    rw [← sub_neg_eq_add]
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_lt hc
  have hd (x : E) : HasFDerivAt F
      ((ContinuousLinearEquiv.ofUnit ((hu x).unit)) : E →L[ℝ] E) x :=
    (hasFDerivAt_id x).add ((ha.differentiable (by simp) x).hasFDerivAt)
  have hf : ContDiff ℝ ∞ F := contDiff_id.add ha
  exact ⟨F,fun _ => rfl,hf,F.contDiff_symm
    (f₀' := fun x => ContinuousLinearEquiv.ofUnit ((hu x).unit)) hd hf⟩

theorem localized_dilations (m : ℕ) :
    ∃ Φ : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ),
      ContDiff ℝ ∞ (Function.uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ t x, 2 ≤ ‖x‖ → Φ t x = x) ∧
      (∀ t x, ‖x‖ ≤ 1 → ∀ᶠ z in 𝓝 x, Φ t z = (1+t)*z+t) ∧
      ∀ᶠ t in 𝓝 0, ∃ F : (Fin m → ℝ) ≃ₜ (Fin m → ℝ),
        ⇑F = Φ t ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm := by
  let b : ContDiffBump (0 : Fin m → ℝ) := ⟨3/2,2,by norm_num,by norm_num⟩
  let a := fun x : Fin m → ℝ => b x • (1+x)
  have ha : ContDiff ℝ ∞ a := b.contDiff.smul (contDiff_const.add contDiff_id)
  have hs : HasCompactSupport a := b.hasCompactSupport.smul_right (f' := fun x => 1 + x)
  obtain ⟨C,hC⟩ := ha.lipschitzWith_of_hasCompactSupport hs (by simp)
  let Φ := fun (t x : Fin m → ℝ) => x + t * a x
  refine ⟨Φ,contDiff_snd.add (contDiff_fst.mul (ha.comp contDiff_snd)),?_,?_,?_,?_⟩
  · intro x
    simp [Φ]
  · intro t x hx
    have h : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
    simp [Φ,a,h]
  · intro t x hx
    have h : x ∈ ball (0 : Fin m → ℝ) b.rIn := by
      rw [mem_ball,dist_zero_right]
      exact hx.trans_lt (show (1 : ℝ) < 3/2 by norm_num)
    filter_upwards [b.eventuallyEq_one_of_mem_ball h] with z hz
    change b z = 1 at hz
    simp only [Φ,a,hz,one_smul,mul_add,mul_one,add_mul,one_mul]
    ac_rfl
  · let L := ContinuousLinearMap.mul ℝ (Fin m → ℝ)
    have ht : ∀ᶠ t in 𝓝 0, ‖L t‖₊ * C < 1 := by
      have h : Continuous (fun t => ‖L t‖₊ * C) := L.continuous.nnnorm.mul continuous_const
      exact (h.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp))
    filter_upwards [ht] with t ht'
    obtain ⟨F,hF,hf,hi⟩ := small_perturbation ((L t).contDiff.comp ha)
      ((L t).lipschitz.comp hC) ht'
    exact ⟨F,funext hF,hf,hi⟩

end OMA.OfAnalytic
end

/-!
# Local regularity of minimum-norm and Riesz representatives in every degree

The hypotheses below use ordinary pullback on one coordinate cube.
In particular, neither differentiability nor continuity of the field
or of the pullback operator in operator norm occurs among them.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic
variable {m : ℕ}

theorem dilation_basis (t : Fin m → ℝ) {Φ : (Fin m → ℝ) → (Fin m → ℝ)}
    {x : Fin m → ℝ} (hΦ : ∀ᶠ z in 𝓝 x, Φ z = (1+t)*z+t) (i : Fin m) :
    fderiv ℝ Φ x (Pi.single i 1) = (1 + t i) • (Pi.single i 1) := by
  let D := ContinuousLinearMap.mul ℝ (Fin m → ℝ) (1 + t)
  have hd : HasFDerivAt (fun z => (1+t)*z+t) D x := D.hasFDerivAt.add_const t
  rw [Filter.EventuallyEq.fderiv_eq hΦ,hd.fderiv]
  ext j
  change (1+t j) * (Pi.single i (1:ℝ) : Fin m → ℝ) j = _
  by_cases h : j = i <;> simp [Pi.smul_apply,h]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {j : ℕ}

/-- Change variables for a coefficient selected by an embedding of
the j slots in the m coordinate directions. -/
theorem moving_box_all (t : Fin m → ℝ) (ht : ∀ i, 0 < 1 + t i) (hu : t ≤ 1)
    (i : Fin j ↪ Fin m) (f : (Fin m → ℝ) → ℝ) :
    (∏ k ∈ Finset.univ \ (Finset.univ.map i), (1 + t k)) *
      (∫ z in Icc (-1) 0, (∏ l, (1 + t (i l))) * f ((1 + t) * z + t)) =
    ∫ y in Iic t, (Icc (-1) 1).indicator f y := by
  have hs : Iic t ∩ Icc (-1) 1 = Icc (-1) t := by
    ext y
    exact ⟨fun hy => ⟨hy.2.1,hy.1⟩, fun hy => ⟨hy.2,hy.1,hy.2.trans hu⟩⟩
  rw [setIntegral_indicator measurableSet_Icc,hs,dilation_integral t ht,
      integral_const_mul,← mul_assoc,← Finset.prod_map Finset.univ i (fun k => 1+t k),
      Finset.prod_sdiff (Finset.subset_univ _)]

/- A common hypothesis for the minimum and the Riesz problems. The
displacement lies in W, and the original vector, as a functional on W,
is invariant under the inverse action. -/
omit [CompleteSpace H] in
theorem fixed_equation (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : H ≃L[ℝ] H) (Q : H →L[ℝ] H) (h : H)
    (he : T h - h ∈ W)
    (hi : ∀ v ∈ W, ⟪T.symm v,h⟫_ℝ = ⟪v,h⟫_ℝ)
    (hg : ∀ u v, ⟪u, Q v⟫_ℝ = ⟪T.symm u, T.symm v⟫_ℝ) :
    ((1 - W.starProjection + W.starProjection * Q : H →L[ℝ] H) (T h)) = h := by
  have h1 : W.starProjection (T h - h) = T h - h :=
    Submodule.starProjection_eq_self_iff.mpr he
  have ho : Q (T h) - h ∈ Wᗮ := by
    intro v hv
    rw [inner_sub_right,hg,T.symm_apply_apply,hi v hv,sub_self]
  have h2 : W.starProjection (Q (T h) - h) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal W.zero_mem (by simpa using ho)
  rw [map_sub] at h1 h2
  rw [_root_.add_apply, _root_.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
    sub_eq_zero.mp h2]
  calc
    _ = T h - (W.starProjection (T h) - W.starProjection h) := by abel
    _ = h := by rw [h1, sub_sub_cancel]

omit [CompleteSpace H] in
theorem minimum_invariant (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : H ≃L[ℝ] H) (y : H) (hy : T y - y ∈ W)
    (hp : ∀ v ∈ W, T v ∈ W) (hm : ∀ v ∈ W, T.symm v ∈ W) :
    T (y - W.starProjection y) - (y - W.starProjection y) ∈ W ∧
      ∀ v ∈ W, ⟪T.symm v,y - W.starProjection y⟫_ℝ = ⟪v,y - W.starProjection y⟫_ℝ := by
  constructor
  · rw [map_sub,sub_sub_sub_comm]
    exact W.sub_mem hy (W.sub_mem (hp _ (W.starProjection_apply_mem y))
      (W.starProjection_apply_mem y))
  · intro v hv
    exact (W.sub_starProjection_mem_orthogonal y _ (hm v hv)).trans
      (W.sub_starProjection_mem_orthogonal y v hv).symm

omit [CompleteSpace H] in
theorem riesz_invariant (W : Submodule ℝ H) (T : H ≃L[ℝ] H) (h : H) (hh : h ∈ W)
    (hp : ∀ v ∈ W, T v ∈ W) (hm : ∀ v ∈ W, T.symm v ∈ W)
    (p : H → ℝ) (hi : ∀ v ∈ W, p (T.symm v) = p v)
    (hr : ∀ v ∈ W, ⟪v,h⟫_ℝ = p v) :
    T h - h ∈ W ∧ ∀ v ∈ W, ⟪T.symm v,h⟫_ℝ = ⟪v,h⟫_ℝ := by
  refine ⟨W.sub_mem (hp h hh) hh,fun v hv => ?_⟩
  rw [hr _ (hm v hv),hr _ hv,hi _ hv]

/-- Suppose a is the measurable coordinate field, L integrates a coefficient
over the lower box, and the orbit of h acts by pullback on its coordinates.
The coefficient then has a smooth representative near the center. -/
theorem local_coefficient (W : Submodule ℝ H) [W.HasOrthogonalProjection]
    (T : (Fin m → ℝ) → H ≃L[ℝ] H) (Q : (Fin m → ℝ) → H →L[ℝ] H) (h : H)
    (hQ : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Q t) (h0 : Q 0 = 1)
    (hT : ∀ᶠ t in 𝓝 0, T t h - h ∈ W ∧
      (∀ v ∈ W, ⟪(T t).symm v,h⟫_ℝ = ⟪v,h⟫_ℝ) ∧
      ∀ u v, ⟪u, Q t v⟫_ℝ = ⟪(T t).symm u, (T t).symm v⟫_ℝ)
    (Φ : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hΦ : ∀ t x, ‖x‖ ≤ 1 → ∀ᶠ z in 𝓝 x, Φ t z = (1+t)*z+t)
    (a : H → (Fin m → ℝ) → ((Fin m → ℝ) [⋀^Fin j]→L[ℝ] ℝ))
    (hp : ∀ᶠ t in 𝓝 0, ∀ᵐ z ∂volume.restrict (Icc (-1) 0),
      ∀ v, a (T t h) z v = a h (Φ t z) (fun l => fderiv ℝ (Φ t) z (v l)))
    (i : Fin j ↪ Fin m) (L : H →L[ℝ] ℝ)
    (hL : ∀ u, L u = ∫ z in Icc (-1) 0, a u z (fun l => Pi.single (i l) 1))
    (hf : IntegrableOn (fun z => a h z (fun l => Pi.single (i l) 1)) (Icc (-1) 1) volume) :
    ∃ (U : Set (Fin m → ℝ)) (g : (Fin m → ℝ) → ℝ),
      0 ∈ U ∧ IsOpen U ∧ ContDiff ℝ ∞ g ∧ ∀ᵐ x ∂volume, x ∈ U →
        g x = a h x (fun l => Pi.single (i l) 1) := by
  let P := W.starProjection
  let A := fun t => (1 - P + P * Q t : H →L[ℝ] H)
  have ha : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ A t :=
    hQ.mono fun _ ht => contDiffAt_const.add (contDiffAt_const.mul ht)
  have h1 : A 0 = 1 := by simp [A,h0]
  obtain ⟨G,hG,hGe⟩ := solution_germ (x := fun t => T t h) (y := h) ha h1
    (hT.mono fun t ht => fixed_equation W (T t) (Q t) h ht.1 ht.2.1 ht.2.2)
  let w := fun t : Fin m → ℝ => ∏ k ∈ Finset.univ \ Finset.univ.map i, (1 + t k)
  let f := fun z => a h z (fun l => Pi.single (i l) 1)
  have hw : ContDiff ℝ ∞ w := by unfold w; fun_prop
  have hs (t : Fin m → ℝ) (ht : t ∈ ball 0 1) : (∀ l, 0 < 1 + t l) ∧ t ∈ Icc (-1) 1 := by
    rw [mem_ball,dist_zero_right] at ht
    have hh (k : Fin m) : -1 < t k ∧ t k < 1 :=
      abs_lt.mp ((norm_le_pi_norm t k).trans_lt ht)
    exact ⟨fun k => by linarith [(hh k).1], fun k => (hh k).1.le,fun k => (hh k).2.le⟩
  have hcum : ∀ᶠ t in 𝓝 0, w t * L (G t) =
      ∫ z in Iic t, (Icc (-1) 1).indicator f z := by
    filter_upwards [hp,hGe,ball_mem_nhds _ one_pos] with t ht he hb
    rw [he,hL,← moving_box_all t (hs t hb).1 (hs t hb).2.2 i f]
    apply congrArg (w t * ·)
    apply integral_congr_ae
    filter_upwards [ht,ae_restrict_mem measurableSet_Icc] with x hx hu
    have hnorm : ‖x‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro k
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨hu.1 k,le_trans (hu.2 k) zero_le_one⟩
    have hh := hΦ t x hnorm
    rw [hx,hh.self_of_nhds]
    simp_rw [dilation_basis t hh]
    exact (ContinuousAlternatingMap.map_smul_univ _ _ _)
  obtain ⟨U,hu,ho,hz⟩ := _root_.mem_nhds_iff.mp hcum
  obtain ⟨g,hg,he⟩ := smooth_rep_of_cumulative ho
    (integrable_indicator_iff measurableSet_Icc |>.2 hf)
    (fun t => w t * L (G t)) (hw.mul (L.contDiff.comp hG)) (fun _ ht => hu ht)
  refine ⟨U ∩ ball 0 1,g,⟨hz,mem_ball_self one_pos⟩,ho.inter isOpen_ball,hg,?_⟩
  filter_upwards [he] with x hx hu
  exact (hx hu.1).trans (indicator_of_mem (hs x hu.2).2 _)

end OMA.OfAnalytic
end

/-!
# A frame criterion for smooth representatives in all degrees
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace
namespace OMA.OfAnalytic
variable {m j : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

variable {K M F ι : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]

omit [CompleteSpace H] in
theorem box_functional (p : (Fin m → ℝ) → K) (hp : Measurable p)
    (R : ι → H →L[ℝ] Lp ℝ 2 (volume : Measure (Fin m → ℝ)))
    (d : ι → C(K,ℝ)) (b : H → (Fin m → ℝ) → ℝ)
    (hd : ∀ u, ∀ᵐ x ∂volume.restrict (Icc (-1) 1),
      b u x = ∑ k, d k (p x) * R k u x) :
    ∃ L : H →L[ℝ] ℝ, (∀ u, L u = ∫ x in Icc (-1) 0, b u x) ∧
      ∀ u, IntegrableOn (b u) (Icc (-1) 1) volume := by
  obtain ⟨A,hA⟩ := l2_multiplier volume p hp
  let S := ∑ k, (A (d k)).comp (R k)
  have hs (u : H) : ∀ᵐ x ∂volume.restrict (Icc (-1) 1), S u x = b u x := by
    have h : ∀ᵐ x ∂volume, S u x = ∑ k, d k (p x) * R k u x := by
      unfold S
      rw [_root_.sum_apply]
      simp only [ContinuousLinearMap.comp_apply]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k => A (d k) (R k u)),
        ae_all_iff.mpr (fun k => hA (d k) (R k u))] with x he ha
      rw [he,Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => ha k
    filter_upwards [ae_restrict_of_ae h,hd u] with x hx hx'
    exact hx.trans hx'.symm
  have hvol (a : Fin m → ℝ) : volume (Icc (-1) a) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  let c := indicatorConstLp 2 measurableSet_Icc (hvol 0) (1:ℝ)
  refine ⟨(innerSL ℝ c).comp S,?_,?_⟩
  · intro u
    rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply]
    unfold c
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    simp only [Real.inner_apply,one_mul]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right (show (0:Fin m → ℝ) ≤ 1 from fun _ => zero_le_one)) (hs u))
  · intro u
    have : IsFiniteMeasure (volume.restrict (Icc (-1) (1 : Fin m → ℝ))) :=
      isFiniteMeasure_restrict.mpr (hvol 1)
    have hi : IntegrableOn (S u) (Icc (-1) 1) volume :=
      ((Lp.memLp (S u)).restrict _).integrable (by norm_num)
    exact hi.congr_fun_ae (hs u)

/-- A frame criterion with pointwise coordinate data for all degrees.
The row d removes the density and frame in the inner box. -/
theorem local_from_frame (W : Submodule ℝ H) [W.HasOrthogonalProjection] (h : H)
    (p : (Fin m → ℝ) → K) (hp : Measurable p) (r : K → M) (hr : Continuous r)
    (Z : H →L[ℝ] F) (R : ι → H →L[ℝ] Lp ℝ 2 (volume : Measure (Fin m → ℝ)))
    (hR : ∀ u v, ⟪u,v⟫_ℝ = ⟪Z u,Z v⟫_ℝ + ∑ i, ⟪R i u,R i v⟫_ℝ)
    (B : ι → ι → M → (Fin m → ℝ) → ℝ) (hB : ∀ i k, ContDiff ℝ ∞ (Function.uncurry (B i k)))
    (Φ : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (hΦ : ∀ t x, ‖x‖ ≤ 1 → ∀ᶠ z in 𝓝 x, Φ t z = (1+t)*z+t)
    (hF : ∀ᶠ t in 𝓝 0, Differentiable ℝ (Φ t) ∧ Function.Bijective (Φ t))
    (T : (Fin m → ℝ) → H ≃L[ℝ] H) (h0 : ∀ x, T 0 x = x)
    (hT : ∀ᶠ t in 𝓝 0, T t h - h ∈ W ∧ ∀ v ∈ W, ⟪(T t).symm v,h⟫_ℝ = ⟪v,h⟫_ℝ)
    (hZ : ∀ᶠ t in 𝓝 0, ∀ u, Z ((T t).symm u) = Z u)
    (hb : ∀ᶠ t in 𝓝 0, ∀ i u, ∀ᵐ x ∂volume,
      √|(fderiv ℝ (Φ t) x).det| * R i ((T t).symm u) (Φ t x) =
        ∑ k, B i k (r (p x)) t * R k u x)
    (a : H → (Fin m → ℝ) → ((Fin m → ℝ) [⋀^Fin j]→L[ℝ] ℝ))
    (ha : ∀ᶠ t in 𝓝 0, ∀ᵐ z ∂volume.restrict (Icc (-1) 0),
      ∀ v, a (T t h) z v = a h (Φ t z) (fun l => fderiv ℝ (Φ t) z (v l)))
    (i : Fin j ↪ Fin m) (d : ι → C(K,ℝ))
    (hd : ∀ u, ∀ᵐ x ∂volume.restrict (Icc (-1) 1),
      a u x (fun l => Pi.single (i l) 1) = ∑ k, d k (p x) * R k u x) :
    ∃ (U : Set (Fin m → ℝ)) (g : (Fin m → ℝ) → ℝ),
      0 ∈ U ∧ IsOpen U ∧ ContDiff ℝ ∞ g ∧ ∀ᵐ x ∂volume, x ∈ U →
        g x = a h x (fun l => Pi.single (i l) 1) := by
  obtain ⟨Q,hQ,hQ0,hG⟩ := frame_gram volume p hp r hr Z R hR B hB Φ hF T h0 hZ hb
  obtain ⟨L,hL,hf⟩ := box_functional p hp R d
    (fun u x => a u x (fun l => Pi.single (i l) 1)) hd
  apply local_coefficient W T Q h (Eventually.of_forall fun _ => hQ.contDiffAt) hQ0
    _ Φ hΦ a ha i L hL (hf h)
  filter_upwards [hT,hG] with t ht hg
  exact ⟨ht.1,ht.2,hg⟩

end OMA.OfAnalytic
end

/-!
# Riesz representatives from a period bound on smooth inputs
-/
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace OMA.OfAnalytic
variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [AddCommGroup V] [Module ℝ V]

/-- A need not be injective. The period bound forces p to factor through
A. Hahn–Banach gives a continuous extension, followed by Riesz and
projection to the closure of the smooth image. -/
theorem represent_period (A : V →ₗ[ℝ] H) (p : V →ₗ[ℝ] ℝ)
    (C : ℝ) (hp : ∀ v, ‖p v‖ ≤ C * ‖A v‖) :
    ∃ h ∈ A.range.topologicalClosure, ∀ v, ⟪A v,h⟫ = p v := by
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hr (z : A.range) : A (R z) = (z:H) :=
    congrArg Subtype.val (DFunLike.congr_fun hR z)
  have hb (z : A.range) : ‖(p.comp R) z‖ ≤ C * ‖z‖ := by
    have h := hp (R z)
    rw [hr] at h
    exact h
  let L := (p.comp R).mkContinuous C hb
  obtain ⟨q,hq,_⟩ := exists_extension_norm_eq A.range L
  have he (v : V) : q (A v) = p v := by
    have h := hp (R (A.rangeRestrict v) - v)
    rw [map_sub,map_sub,hr,show (A.rangeRestrict v : H) = A v from rfl,sub_self,
      norm_zero,mul_zero] at h
    have hz := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    exact (hq (A.rangeRestrict v)).trans (sub_eq_zero.mp hz)
  let y := (InnerProductSpace.toDual ℝ H).symm q
  let W := A.range.topologicalClosure
  have hW : IsClosed (W : Set H) := A.range.isClosed_topologicalClosure
  have : CompleteSpace W := hW.completeSpace_coe
  refine ⟨W.starProjection y,W.starProjection_apply_mem y,?_⟩
  intro v
  have hv : A v ∈ W := A.range.le_topologicalClosure ⟨v,rfl⟩
  have h0 := W.sub_starProjection_mem_orthogonal y _ hv
  rw [inner_sub_right,sub_eq_zero] at h0
  rw [← h0,real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply.trans (he v)

omit [CompleteSpace H] in
theorem range_stable (A : V →ₗ[ℝ] H) (T : H ≃L[ℝ] H)
    (ht : ∀ v, ∃ w, T (A v) = A w) :
    ∀ y ∈ A.range.topologicalClosure, T y ∈ A.range.topologicalClosure := by
  change closure (A.range : Set H) ⊆ T ⁻¹' (A.range.topologicalClosure : Set H)
  refine closure_minimal ?_ (A.range.isClosed_topologicalClosure.preimage T.continuous)
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := ht v
  exact A.range.le_topologicalClosure ⟨w,hw.symm⟩

omit [CompleteSpace H] in
theorem range_invariant (A : V →ₗ[ℝ] H) (p : V →ₗ[ℝ] ℝ)
    (T : H ≃L[ℝ] H) {h : H} (hh : h ∈ A.range.topologicalClosure)
    (hr : ∀ v, ⟪A v,h⟫ = p v)
    (ht : ∀ v, ∃ w, T (A v) = A w)
    (hs : ∀ v, ∃ w, T.symm (A v) = A w ∧ p w = p v) :
    T h - h ∈ A.range.topologicalClosure ∧
      ∀ y ∈ A.range.topologicalClosure, ⟪T.symm y,h⟫ = ⟪y,h⟫ := by
  refine ⟨A.range.topologicalClosure.sub_mem (range_stable A T ht h hh) hh,?_⟩
  change closure (A.range : Set H) ⊆ {y | ⟪T.symm y,h⟫ = ⟪y,h⟫}
  apply closure_minimal _ (isClosed_eq (T.symm.continuous.inner continuous_const)
    (continuous_id.inner continuous_const))
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,hw,hp⟩ := hs v
  change ⟪T.symm (A v),h⟫ = ⟪A v,h⟫
  rw [hw,hr w,hr v,hp]

/-- Equality of the periods of the original smooth input and a smooth
representative of the orthogonal minimum. It suffices to know that
the correction belongs to the closure of a period-zero subspace. -/
theorem period_of_difference (A : V →ₗ[ℝ] H) (p : V →ₗ[ℝ] ℝ)
    (C : ℝ) (hp : ∀ v, ‖p v‖ ≤ C * ‖A v‖)
    (W : Submodule ℝ V) (hw : ∀ v ∈ W, p v = 0) {u v : V}
    (hd : A v - A u ∈ (W.map A).topologicalClosure) : p v = p u := by
  obtain ⟨h,_,hh⟩ := represent_period A p C hp
  have hz : closure (W.map A : Set H) ⊆ {y | ⟪y,h⟫ = 0} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)
    rintro _ ⟨w,hv,rfl⟩
    exact (hh w).trans (hw w hv)
  have he : ⟪A v - A u,h⟫ = 0 := hz hd
  rw [inner_sub_left,hh v,hh u,sub_eq_zero] at he
  exact he

end OMA.OfAnalytic
end

noncomputable section
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace OMA.OfAnalytic
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Completion for a possibly degenerate nonnegative bilinear form,
without giving a new topology to the original vector space. -/
theorem realize_energy (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ x y, D x y = D y x) (hp : ∀ x, 0 ≤ D x x) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (A : V →ₗ[ℝ] H), DenseRange A ∧ ∀ x y, ⟪A x,A y⟫ = D x y := by
  let c : PreInnerProductSpace.Core ℝ V := {
    inner := fun x y => D x y
    conj_inner_symm := fun x y => hs y x
    re_inner_nonneg := hp
    add_left := fun x y z => by rw [show _ = D (x+y) z from rfl,map_add]; rfl
    smul_left := fun x y a => by change D (a • x) y = _; rw [map_smul]; rfl }
  let n : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  let b : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  let H := UniformSpace.Completion V
  exact ⟨H,inferInstance,inferInstance,inferInstance,UniformSpace.Completion.toComplₗᵢ.toLinearMap,
    UniformSpace.Completion.denseRange_coe,fun x y => UniformSpace.Completion.inner_coe x y⟩

variable {H F : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem extend_control (A : V →ₗ[ℝ] H) (hd : DenseRange A)
    (B : V →ₗ[ℝ] F) (C : ℝ) (hb : ∀ v, ‖B v‖ ≤ C * ‖A v‖) :
    ∃ R : H →L[ℝ] F, ∀ v, R (A v) = B v := by
  obtain ⟨P,hP⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hp (z : A.range) : A (P z) = (z:H) :=
    congrArg Subtype.val (DFunLike.congr_fun hP z)
  have h (z : A.range) : ‖(B.comp P) z‖ ≤ C * ‖z‖ := by
    have h := hb (P z)
    rw [hp] at h
    exact h
  let L := (B.comp P).mkContinuous C h
  have he (v : V) : L (A.rangeRestrict v) = B v := by
    have h := hb (P (A.rangeRestrict v) - v)
    rw [map_sub,map_sub,hp,show (A.rangeRestrict v : H) = A v from rfl,sub_self,
      norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hden : Dense (A.range : Set H) := hd
  have hi : Isometry A.range.subtypeL := fun _ _ => rfl
  exact ⟨L.extend A.range.subtypeL,fun v =>
    (L.extend_eq (e := A.range.subtypeL) hden.denseRange_val
      hi.isUniformInducing (A.rangeRestrict v)).trans (he v)⟩

end OMA.OfAnalytic
end

/-!
# Recovering the smooth orbit using the variational equation

We only ask for geometric pullbacks on smooth labels. The transported
inner product identity forces their linearity and boundedness on the
Hilbert completion. There is no assumption of a differentiable action
on the space of square-integrable forms.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace OMA.OfAnalytic
variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem estimate_near_one {Q : H →L[ℝ] H} (hq : ‖1 - Q‖ < 1 / 2) (v : H) :
    ‖v‖^2 ≤ 2 * ⟪v,Q v⟫ := by
  have h := (real_inner_le_norm v ((1-Q : H →L[ℝ] H) v)).trans
    (mul_le_mul_of_nonneg_left ((1-Q : H →L[ℝ] H).le_of_opNorm_le hq.le v) (norm_nonneg _))
  rw [_root_.sub_apply,one_apply_eq_self,inner_sub_right,real_inner_self_eq_norm_sq] at h
  nlinarith

theorem zero_near_one {Q : H →L[ℝ] H} (hq : ‖1 - Q‖ < 1 / 2)
    {v : H} (hv : ⟪v,Q v⟫ = 0) : v = 0 := by
  have h := estimate_near_one hq v
  rw [hv,mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

theorem transfer_extension (A : V →ₗ[ℝ] H) (hd : DenseRange A) [CompleteSpace H]
    {Q : H →L[ℝ] H} (hq : ‖1 - Q‖ < 1 / 2) (U : V → V)
    (hg : ∀ v w, ⟪A (U v),Q (A (U w))⟫ = ⟪A v,A w⟫) :
    ∃ T : H →L[ℝ] H, (∀ v, T (A v) = A (U v)) ∧ ∀ x y, ⟪T x,Q (T y)⟫ = ⟪x,y⟫ := by
  let B : V →ₗ[ℝ] H := {
    toFun := fun v => A (U v)
    map_add' := by
      intro v w
      apply sub_eq_zero.mp
      apply zero_near_one hq
      simp only [map_sub,map_add,inner_sub_left,inner_add_left,inner_sub_right,
        inner_add_right,hg]
      simp
      abel
    map_smul' := by
      intro a v
      apply sub_eq_zero.mp
      apply zero_near_one hq
      simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,inner_sub_right,
        real_inner_smul_right,hg,RingHom.id_apply]
      simp }
  have hB (v : V) : ‖B v‖ ≤ 2 * ‖A v‖ := by
    have h := estimate_near_one hq (A (U v))
    rw [hg,real_inner_self_eq_norm_sq] at h
    change ‖A (U v)‖ ≤ _
    nlinarith [norm_nonneg (A v)]
  obtain ⟨T,ht⟩ := extend_control A hd B 2 hB
  refine ⟨T,ht,?_⟩
  intro x y
  refine hd.induction_on x (isClosed_eq (T.continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) ?_
  intro v
  refine hd.induction_on y (isClosed_eq (continuous_const.inner (Q.continuous.comp T.continuous))
    (continuous_const.inner continuous_id)) ?_
  intro w
  rw [ht,ht]
  exact hg v w

theorem transfer_feasible (A : V →ₗ[ℝ] H) (W : Submodule ℝ V) (v : V)
    {Q T : H →L[ℝ] H} {U : V → V}
    (ht : ∀ w, T (A w) = A (U w)) (hg : ∀ x y, ⟪T x,Q (T y)⟫ = ⟪x,y⟫)
    (hv : U v - v ∈ W) (hs : ∀ w ∈ W, U w ∈ W)
    (ho : ∀ w ∈ W, ∃ z ∈ W, A (U z) = A w)
    {h : H} (hc : h - A v ∈ (W.map A).topologicalClosure)
    (hh : h ∈ (W.map A).topologicalClosureᗮ) :
    T h - A v ∈ (W.map A).topologicalClosure ∧
      Q (T h) ∈ (W.map A).topologicalClosureᗮ := by
  let P := (W.map A).topologicalClosure
  have hm : closure (W.map A : Set H) ⊆ T ⁻¹' (P : Set H) := by
    refine closure_minimal ?_ ((W.map A).isClosed_topologicalClosure.preimage T.continuous)
    rintro _ ⟨w,hw,rfl⟩
    exact (W.map A).le_topologicalClosure ⟨U w,hs w hw,(ht w).symm⟩
  constructor
  · have h1 : T (h-A v) ∈ P := hm hc
    have h2 : T (A v) - A v ∈ P := (W.map A).le_topologicalClosure
      ⟨U v-v,hv,by rw [map_sub,ht]⟩
    rw [map_sub] at h1
    simpa only [sub_add_sub_cancel] using P.add_mem h1 h2
  · change closure (W.map A : Set H) ⊆ {x | ⟪x,Q (T h)⟫ = 0}
    apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hz,hzw⟩ := ho w hw
    change ⟪A w,Q (T h)⟫ = 0
    rw [← hzw,← ht,hg]
    exact hh _ ((W.map A).le_topologicalClosure ⟨z,hz,rfl⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [CompleteSpace H]

/-- Near the identity, smoothness of the transported metric controls the
orbit of the minimal representative. No nonlinear map on L² is assumed. -/
theorem transfer_orbit (A : V →ₗ[ℝ] H) (hd : DenseRange A)
    (W : Submodule ℝ V) (v : V) (h : H)
    (hc : h - A v ∈ (W.map A).topologicalClosure)
    (hh : h ∈ (W.map A).topologicalClosureᗮ)
    (U : E → V → V) (Q : E → H →L[ℝ] H) (h0 : Q 0 = 1)
    (hs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Q t)
    (hu : ∀ᶠ t in 𝓝 0, (∀ z w, ⟪A (U t z),Q t (A (U t w))⟫ = ⟪A z,A w⟫) ∧
      U t v - v ∈ W ∧ (∀ z ∈ W, U t z ∈ W) ∧
      ∀ w ∈ W, ∃ z ∈ W, A (U t z) = A w) :
    ∃ f : E → H, ContDiff ℝ ∞ f ∧
      ∀ᶠ t in 𝓝 0, ∃ T : H →L[ℝ] H, (∀ z, T (A z) = A (U t z)) ∧ f t = T h := by
  have hq : ∀ᶠ t in 𝓝 0, ‖1 - Q t‖ < 1 / 2 := by
    have h1 := (continuousAt_const (y := (1 : H →L[ℝ] H))).sub
      hs.self_of_nhds.continuousAt
    exact h1.norm.eventually (gt_mem_nhds (by simp [h0]))
  let P := (W.map A).topologicalClosure
  have hp : IsClosed (P : Set H) := (W.map A).isClosed_topologicalClosure
  have : CompleteSpace P := hp.completeSpace_coe
  have he : ∀ t : E, ∃ T : H →L[ℝ] H, (‖1 - Q t‖ < 1 / 2 ∧
      ∀ z w, ⟪A (U t z),Q t (A (U t w))⟫ = ⟪A z,A w⟫) →
      (∀ z, T (A z) = A (U t z)) ∧ ∀ x y, ⟪T x,Q t (T y)⟫ = ⟪x,y⟫ := by
    intro t
    by_cases ht : ‖1 - Q t‖ < 1 / 2 ∧
      ∀ z w, ⟪A (U t z),Q t (A (U t w))⟫ = ⟪A z,A w⟫
    · obtain ⟨T,hT⟩ := transfer_extension A hd ht.1 (U t) ht.2
      exact ⟨T,fun _ => hT⟩
    · exact ⟨0,fun h => False.elim (ht h)⟩
  choose T hT using he
  have hv : ∀ᶠ t in 𝓝 0, T t h - A v ∈ P ∧ Q t (T t h) ∈ Pᗮ := by
    filter_upwards [hu,hq] with t ht hq'
    obtain ⟨h1,h2⟩ := hT t ⟨hq',ht.1⟩
    exact transfer_feasible A W v h1 h2 ht.2.1 ht.2.2.1 ht.2.2.2 hc hh
  let B := fun t => (1 - P.starProjection + P.starProjection * Q t : H →L[ℝ] H)
  have hb : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ B t :=
    hs.mono fun _ ht => contDiffAt_const.add (contDiffAt_const.mul ht)
  obtain ⟨f,hf,hfe⟩ := solution_germ hb (show B 0 = 1 by simp [B,h0])
    (weighted_system P hv)
  refine ⟨f,hf,?_⟩
  filter_upwards [hu,hq,hfe] with t ht hq' he
  exact ⟨T t,(hT t ⟨hq',ht.1⟩).1,he⟩

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [NormedSpace ℝ E] in
theorem compact_quadratic {K : Set E} (hk : IsCompact K) (q : E → V → ℝ)
    (hp : ∀ x ∈ K, ∀ v ≠ 0, 0 < q x v)
    (hm : ∀ x ∈ K, ∀ v (t : ℝ), q x (t • v) = t^2 * q x v)
    (hc : ∀ x ∈ K, ∀ v, ContinuousAt (fun p : E × V => q p.1 p.2) (x,v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v, ‖v‖^2 ≤ C * q x v ∧ q x v ≤ C * ‖v‖^2 := by
  have := FiniteDimensional.proper ℝ V
  let s := K ×ˢ Metric.sphere (0 : V) 1
  have hs : IsCompact s := hk.prod (isCompact_sphere _ _)
  have hn (v : V) (hv : v ∈ Metric.sphere (0:V) 1) : v ≠ 0 := by
    intro e
    simp [e] at hv
  have h : ContinuousOn (fun p : E × V => q p.1 p.2 + (q p.1 p.2)⁻¹) s := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have h' := hc x hx v
    exact (h'.add (h'.inv₀ (hp x hx v (hn v hv)).ne')).continuousWithinAt
  obtain ⟨B,hB⟩ := hs.bddAbove_image h
  let C := max B 1
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro x hx v
  by_cases hv : v = 0
  · have h0 := hm x hx (0:V) 0
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at h0
    simp [hv,h0]
  let w := ‖v‖⁻¹ • v
  have ws : w ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simpa [w] using norm_smul_inv_norm (𝕜 := ℝ) hv
  have hw := hp x hx w (hn w ws)
  have hw' : q x w + (q x w)⁻¹ ≤ C :=
    (hB ⟨(x,w),⟨hx,ws⟩,rfl⟩).trans (le_max_left _ _)
  have hi : 1 ≤ C * q x w := (inv_le_iff_one_le_mul₀ hw).mp
    ((le_add_of_nonneg_left hw.le).trans hw')
  have hu : q x w ≤ C := (le_add_of_nonneg_right (inv_nonneg.mpr hw.le)).trans hw'
  have he : q x v = ‖v‖^2 * q x w := by
    unfold w
    rw [← hm x hx,smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]
  rw [he,mul_left_comm C]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hi (sq_nonneg ‖v‖),
    by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩

theorem chart_quadratic (k : ℕ) {c : Data d X}
    {K : Set (HChartSpace d)} (hk : IsCompact K) (hs : K ⊆ c.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : Fibre (HChartSpace d) k,
      ‖v‖^2 ≤ C * fibrePair (base d) (fsMetric c x) v v ∧
      fibrePair (base d) (fsMetric c x) v v ≤ C * ‖v‖^2 := by
  have := alternating_finite (E := HChartSpace d) (F := ℂ) k
  apply compact_quadratic hk (fun x v => fibrePair (base d) (fsMetric c x) v v)
  · exact fun _ hx _ hv => fibrePair_pos _ _ (fsMetric_symm _ _) (fsMetric_pos c (hs hx)) hv
  · intro x hx v t
    have h := fibrePair_symm (k := k) (base d) _ (fsMetric_symm c x) (fsMetric_pos c (hs hx))
    rw [fibrePair_smul,h v (t • v),fibrePair_smul,sq,mul_assoc]
  intro x hx v
  have h := (fsMetric_smooth c (hs hx)).comp (x,v) contDiffAt_fst
  exact (fibrePair_smooth (base d) h
    (mass_pos _ _ (fsMetric_symm c x) (fsMetric_pos c (hs hx))) (fsMetric_inv c (hs hx))
    contDiffAt_snd contDiffAt_snd).continuousAt

section LpRead
variable {B F H : Type} [MeasurableSpace B] [NormedAddCommGroup F]
   {μ : Measure B} {f : B → F}

theorem l2_sq (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

theorem l2_of_compact [TopologicalSpace B] [T2Space B] [OpensMeasurableSpace B]
    [IsFiniteMeasureOnCompacts μ] {K : Set B} (hk : IsCompact K)
    (hf : ContinuousOn f K) : MemLp f 2 (μ.restrict K) :=
  (memLp_two_iff_integrable_sq_norm
    (ContinuousOn.integrableOn_compact (μ := μ) hk hf).aestronglyMeasurable).mpr
    (ContinuousOn.integrableOn_compact hk (hf.norm.pow _))

variable [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Z : Type} [AddCommGroup Z] [Module ℝ Z]

theorem extend_l2 (A : Z →ₗ[ℝ] H) (hd : DenseRange A) (L : Z →ₗ[ℝ] (B → F))
    (hm : ∀ v, MemLp (L v) 2 μ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v, (∫ x, ‖L v x‖^2 ∂μ) ≤ C * ‖A v‖^2) :
    ∃ R : H →L[ℝ] Lp F 2 μ, ∀ v, R (A v) =ᵐ[μ] L v := by
  let M : Z →ₗ[ℝ] Lp F 2 μ := {
    toFun := fun v => (hm v).toLp (L v)
    map_add' := fun v w => by
      simp only [map_add]
      exact (hm v).toLp_add (hm w)
    map_smul' := fun t v => by
      simp only [map_smul, RingHom.id_apply]
      exact (hm v).toLp_const_smul t }
  have hM (v : Z) : ‖M v‖ ≤ √C * ‖A v‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt hc]
    exact (l2_sq (hm v)).trans_le (h v)
  obtain ⟨R,hR⟩ := extend_control A hd M _ hM
  exact ⟨R,fun v => by rw [hR]; exact (hm v).coeFn_toLp⟩

end LpRead

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace

variable {F G : ScalarField d X}

lemma Consistent.sub (hF : Consistent d X F) (hG : Consistent d X G) :
    Consistent d X (F-G) where
  smooth := fun c x hx => (hF.smooth c x hx).sub (hG.smooth c x hx)
  switch := fun R c b x hx => by
    simp only [Pi.sub_apply,hF.switch R c b x hx,hG.switch R c b x hx,mul_sub]

lemma integralD_sub (hX : SmoothProj n d X) (w : Windows d X)
    (hF : Consistent d X F) (hG : Consistent d X G) :
    integralD w (F-G) = integralD w F - integralD w G := by
  rw [integralD,integralD,integralD,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_sub (readD_integrable _ hX hF) (readD_integrable _ hX hG)]
  congr 1
  funext u
  by_cases h : u ∈ (w.W i).c.U <;> simp [readD,h,mul_sub]

def restriction (c : Data d X) :
    smoothForms n k →ₗ[ℝ] (HChartSpace d → Fibre (HChartSpace d) k) where
  toFun := fun α => chartForm c α.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma chart_pair_read (α β : smoothForms n k) (W : Window d X) (u : HChartSpace d)
    (hu : u ∈ W.c.U) :
    readD W (chartPair α.val β.val) u =
      W.w (W.c.geom u) * fibrePair (base d) (fsMetric W.c u)
        (restriction W.c α u) (restriction W.c β u) := by
  rw [readD,indicator_of_mem hu]
  rfl

def energy (w : Windows d X) (α β : smoothForms n k) : ℝ :=
  integralD w (chartPair α.val β.val)

lemma energy_symm (w : Windows d X) (α β : smoothForms n k) :
    energy w α β = energy w β α := by
  unfold energy integralD
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases h : u ∈ (w.W i).c.U
  · rw [chart_pair_read _ _ _ _ h,chart_pair_read _ _ _ _ h]
    exact congrArg (_ * ·) (fibrePair_symm _ _ (fsMetric_symm _ _) (fsMetric_pos _ h) _ _)
  simp [readD,h]

lemma energy_add (hX : SmoothProj n d X) (w : Windows d X) (α β γ : smoothForms n k) :
    energy w (α+β) γ = energy w α γ + energy w β γ := by
  unfold energy integralD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (readD_integrable _ hX (chartPair_valid α γ))
    (readD_integrable _ hX (chartPair_valid β γ))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases h : u ∈ (w.W i).c.U
  · simp only [Pi.add_apply,chart_pair_read _ _ _ _ h,map_add,fibrePair_add,mul_add]
  simp [readD,h]

lemma energy_smul (w : Windows d X) (α β : smoothForms n k) (t : ℝ) :
    energy w (t • α) β = t * energy w α β := by
  unfold energy integralD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases h : u ∈ (w.W i).c.U
  · dsimp only
    rw [chart_pair_read _ _ _ _ h,chart_pair_read _ _ _ _ h,
      map_smul,Pi.smul_apply,fibrePair_smul,mul_left_comm]
  simp [readD,h]

lemma energy_nonneg (w : Windows d X) (hp : Positive w) (α : smoothForms n k) :
    0 ≤ energy w α α := by
  unfold energy integralD
  refine Finset.sum_nonneg fun i _ => integral_nonneg fun u => ?_
  by_cases h : u ∈ (w.W i).c.U
  · rw [chart_pair_read _ _ _ _ h]
    exact mul_nonneg (hp i _) (fibrePair_nonneg _ _ (fsMetric_symm _ _) (fsMetric_pos _ h) _)
  simp [readD,h]

structure Model (d : ℕ) (X : Set (HSpace n)) (k : ℕ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  hX : SmoothProj n d X
  R : Tube X
  regular : ∀ y ∈ R.collar, R.Regular d y
  w : Windows d X
  positive : Positive w
  A : smoothForms n k →ₗ[ℝ] H
  dense : DenseRange A
  inner : ∀ α β, ⟪A α,A β⟫ = energy w α β

theorem model_exists (hX : SmoothProj n d X) (k : ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (Model d X k H) := by
  obtain ⟨w,hp⟩ := positive_windows hX
  obtain ⟨R,hr⟩ := regular_tube hX
  let D : smoothForms n k →ₗ[ℝ] smoothForms n k →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (energy w) (energy_add hX w)
      (fun t x y => energy_smul w x y t)
      (fun x y z => by rw [energy_symm, energy_add hX, energy_symm w y, energy_symm w z])
      (fun t x y => by rw [energy_symm,energy_smul,energy_symm w y]; rfl)
  obtain ⟨H,hN,hI,hC,A,hd,hi⟩ := realize_energy (V := smoothForms n k) D
    (fun x y => energy_symm w x y) (fun x => energy_nonneg w hp x)
  exact ⟨H,hN,hI,hC,⟨hX,R,hr,w,hp,A,hd,hi⟩⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma Model.local_energy (M : Model d X k H) {c : Data d X}
    {K : Set (HChartSpace d)} (hk : IsCompact K) (hs : K ⊆ c.U) (α : smoothForms n k) :
    (∫ u in K, chartPair α.val α.val c u) ≤ ‖M.A α‖^2 := by
  rw [← real_inner_self_eq_norm_sq,M.inner]
  exact integralD_ge M.R M.hX M.w M.positive (chartPair_valid α α)
    (fun b v hv => fibrePair_nonneg _ _ (fsMetric_symm b v) (fsMetric_pos b hv) _) hk hs

lemma continuous_restriction (α : smoothForms n k) {c : Data d X}
    {K : Set (HChartSpace d)} (hs : K ⊆ c.U) :
    ContinuousOn (restriction c α) K :=
  fun _ hx => (chartForm_smooth c (smooth_forms α) (hs hx)).continuousAt.continuousWithinAt

lemma Model.bound (M : Model d X k H) {c : Data d X}
    {K : Set (HChartSpace d)} (hk : IsCompact K) (hs : K ⊆ c.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : smoothForms n k,
      (∫ u in K, ‖restriction c α u‖^2) ≤ C * ‖M.A α‖^2 := by
  obtain ⟨C,hp,hc⟩ := chart_quadratic k hk hs
  refine ⟨C,hp,fun α => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (M.local_energy hk hs α) hp.le)
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (ContinuousOn.integrableOn_compact hk ((continuous_restriction α hs).norm.pow _))
    (ContinuousOn.integrableOn_compact hk ?_) hk.measurableSet (fun x hx => (hc x hx _).1)
  exact continuousOn_const.mul fun _ hx =>
    ((chartPair_valid α α).smooth c _ (hs hx)).continuousAt.continuousWithinAt

lemma Model.ext (M : Model d X k H) {α β : smoothForms n k}
    (h : ∀ c : Data d X, ∀ u ∈ c.U, restriction c α u = restriction c β u) :
    M.A α = M.A β := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine M.dense.induction_on (M.A α - M.A β) (p := fun t => ⟪t,M.A α-M.A β⟫ = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro γ
  rw [inner_sub_right,M.inner,M.inner,sub_eq_zero]
  unfold energy integralD
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ (M.w.W i).c.U
  · rw [chart_pair_read _ _ _ _ hu,chart_pair_read _ _ _ _ hu,h _ _ hu]
  simp [readD,hu]

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem read_control {B V Y F Z : Type} [TopologicalSpace B] [T2Space B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {μ : Measure B} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [AddCommGroup Z] [Module ℝ Z] {J : Submodule ℝ Z} (A : J →ₗ[ℝ] Y) (hd : DenseRange A)
    {K : Set B} (hk : IsCompact K) (L : J →ₗ[ℝ] (B → V))
    (hl : ∀ α, ContinuousOn (L α) K)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ α, (∫ u in K, ‖L α u‖^2 ∂μ) ≤ C * ‖A α‖^2)
    (p : V →L[ℝ] F) :
    ∃ R : Y →L[ℝ] Lp F 2 (μ.restrict K), ∀ α, R (A α) =ᵐ[μ.restrict K] (p ∘ L α) := by
  let P : J →ₗ[ℝ] (B → F) := {
    toFun := fun α => p ∘ L α
    map_add' := by intros; funext; simp
    map_smul' := by intros; funext; simp }
  have hc (α) : ContinuousOn (P α) K := p.continuous.comp_continuousOn (hl α)
  obtain ⟨C,hp,hb⟩ := hb
  refine extend_l2 A hd P (fun α => l2_of_compact hk (hc α))
    (mul_nonneg (sq_nonneg ‖p‖) hp.le) ?_
  intro α
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb α) (sq_nonneg _))
  rw [← integral_const_mul]
  refine setIntegral_mono_on
    (ContinuousOn.integrableOn_compact hk ((hc α).norm.pow _))
    (ContinuousOn.integrableOn_compact hk (continuousOn_const.mul ((hl α).norm.pow _)))
    hk.measurableSet ?_
  intro x _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (p.le_opNorm (L α x)) _

lemma Model.read (M : Model d X k H) {c : Data d X}
    {K : Set (HChartSpace d)} (hk : IsCompact K) (hs : K ⊆ c.U)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : Fibre (HChartSpace d) k →L[ℝ] Y) :
    ∃ R : H →L[ℝ] Lp Y 2 (volume.restrict K),
      ∀ α : smoothForms n k, (R (M.A α) : HChartSpace d → Y) =ᵐ[volume.restrict K] (p ∘ restriction (k := k) (n := n) c α) := by
  refine read_control (μ := (volume : Measure (HChartSpace d))) (B := HChartSpace d)
    (Z := AmbientForm (HSpace n) k) (J := smoothForms n k) (Y := H) (V := Fibre (HChartSpace d) k) (F := Y)
    M.A M.dense hk (restriction (n := n) (k := k) c) ?_ (M.bound hk hs) p
  exact fun α => continuous_restriction α hs

open scoped RealInnerProductSpace
variable [CompleteSpace H] [HasContDiffBump E]

/-- Keep the additive structures on submodules explicit to avoid coercion
diamonds for the space of smooth forms. -/
theorem transfer_submodule {Z : Type} [AddCommGroup Z] [Module ℝ Z] {J : Submodule ℝ Z}
    (A : J →ₗ[ℝ] H) (hd : DenseRange A)
    (W : Submodule ℝ J) (v : J) (h : H)
    (hc : h - A v ∈ (W.map A).topologicalClosure)
    (hh : h ∈ (W.map A).topologicalClosureᗮ)
    (U : E → J → J) (Q : E → H →L[ℝ] H) (h0 : Q 0 = 1)
    (hs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Q t)
    (hu : ∀ᶠ t in 𝓝 0, (∀ z w, ⟪A (U t z),Q t (A (U t w))⟫ = ⟪A z,A w⟫) ∧
      U t v - v ∈ W ∧ (∀ z ∈ W, U t z ∈ W) ∧
      ∀ w ∈ W, ∃ z ∈ W, A (U t z) = A w) :
    ∃ f : E → H, ContDiff ℝ ∞ f ∧
      ∀ᶠ t in 𝓝 0, ∃ T : H →L[ℝ] H, (∀ z, T (A z) = A (U t z)) ∧ f t = T h := by
  exact transfer_orbit A hd W v h hc hh U Q h0 hs hu

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace
variable {B H : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ E] {K : Set B} {ι : Type} [Fintype ι]

/-- A cutoff preserving a whole parameter germ over a compact set. -/
lemma extend_on (hk : IsCompact K) (q : B → E → ℝ)
    (hq : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ (Function.uncurry q) z) :
    ∃ q' : B → E → ℝ, ContDiff ℝ ∞ (Function.uncurry q') ∧
      ∀ᶠ t in 𝓝 0, ∀ x ∈ K, q' x t = q x t := by
  let U := interior {z | ContDiffAt ℝ ∞ (Function.uncurry q) z}
  have hu : K ×ˢ {(0:E)} ⊆ U := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hq x hx)
  obtain ⟨V,T,_,hT,hv,ht,hs⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior hu
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hT.mem_nhds (ht (mem_singleton _)))
  obtain ⟨f,hf,h1,h0⟩ := cutoff (hk.prod (isCompact_closedBall (0:E) r))
    isOpen_interior ((prod_mono hv hb).trans hs)
  refine ⟨fun x t => f (x,t) * q x t,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z ∈ U
    · exact hf.contDiffAt.mul (show ContDiffAt ℝ ∞ (Function.uncurry q) z from interior_subset hz)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0 z hz] with p hp
    change f p * q p.1 p.2 = 0
    rw [hp,zero_mul]
  filter_upwards [Metric.closedBall_mem_nhds (0:E) hr] with t ht'
  intro x hx
  rw [h1 (x,t) ⟨hx,ht'⟩,one_mul]

variable [MeasurableSpace B] [BorelSpace B] {μ : Measure B}

theorem gram_local (hk : IsCompact K) (hn : K.Nonempty)
    (R S : ι → H →L[ℝ] Lp ℝ 2 (μ.restrict K)) (q : ι → B → E → ℝ)
    (hq : ∀ i, ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ (Function.uncurry (q i)) z) :
    ∃ Q : E → H →L[ℝ] H, ContDiff ℝ ∞ Q ∧
      ∀ᶠ t in 𝓝 0, ∀ u v, ⟪u, Q t v⟫ = ⟪u,v⟫ +
        ∑ i, ∫ x in K, R i u x * (q i x t * S i v x) ∂μ := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let x₀ : K := ⟨hn.choose,hn.choose_spec⟩
  let p := fun x : B => if h : x ∈ K then (⟨x,h⟩ : K) else x₀
  have hp : Measurable p :=
    Measurable.dite (f := id) (g := fun _ => x₀) measurable_id measurable_const hk.measurableSet
  choose g hg he using fun i => extend_on hk _ (hq i)
  obtain ⟨Q,hQ,eq⟩ := gram_operator (μ.restrict K) p hp Subtype.val continuous_subtype_val
    R S g hg
  refine ⟨Q,hQ,?_⟩
  filter_upwards [eventually_all.mpr he] with t ht
  intro u v
  rw [eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun hk.measurableSet fun x hx => ?_
  simp only [p,dif_pos hx,ht i x hx]

section Basis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
lemma coord_expand (e : Module.Basis ι ℝ V)
    (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v w : V) :
    q v w = ∑ i : ι × ι, (e.coord i.1) v * (q (e i.1) (e i.2) * (e.coord i.2) w) := by
  calc
    _ = q (∑ i, e.coord i v • e i) (∑ i, e.coord i w • e i) := by
      simp only [Module.Basis.coord_apply,e.sum_repr]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Finset.sum_mul, mul_comm (e.coord _ w),mul_assoc]
      rw [Finset.sum_comm]

variable [IsFiniteMeasureOnCompacts μ]

theorem gram_basis (hk : IsCompact K) (hn : K.Nonempty)
    (e : Module.Basis ι ℝ V) (R : ι → H →L[ℝ] Lp ℝ 2 (μ.restrict K))
    (q : B → E → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hq : ∀ v w, ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,(0:E)),
      ContDiffAt ℝ ∞ (fun p : B × E => q p.1 p.2 v w) z) :
    ∃ Q : E → H →L[ℝ] H, ContDiff ℝ ∞ Q ∧
      ∀ᶠ t in 𝓝 0, ∀ u v (a b : B → V), ContinuousOn a K → ContinuousOn b K →
        (∀ i, R i u =ᵐ[μ.restrict K] e.coord i ∘ a) →
        (∀ i, R i v =ᵐ[μ.restrict K] e.coord i ∘ b) →
        ⟪u,Q t v⟫ = ⟪u,v⟫ + ∫ x in K, q x t (a x) (b x) ∂μ := by
  let r (i : ι × ι) := fun x t => q x t (e i.1) (e i.2)
  have hr (i) (x) (hx : x ∈ K) :
      ∀ᶠ z in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞ (Function.uncurry (r i)) z :=
    hq _ _ x hx
  obtain ⟨Q,hQ,eq⟩ := gram_local hk hn (fun i : ι × ι => R i.1) (fun i => R i.2) r hr
  have hcont (i) : ∀ᶠ t in 𝓝 (0:E), ContinuousOn (fun x => r i x t) K := by
    obtain ⟨g,hg,he⟩ := extend_on hk _ (hr i)
    filter_upwards [he] with t ht
    exact (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.congr
      (fun x hx => (ht x hx).symm)
  refine ⟨Q,hQ,?_⟩
  filter_upwards [eq,eventually_all.mpr hcont] with t ht hc
  intro u v a b ha hb hu hv
  have h (i : ι × ι) : IntegrableOn (fun x =>
      e.coord i.1 (a x) * (r i x t * e.coord i.2 (b x))) K μ :=
    ContinuousOn.integrableOn_compact hk
      (((e.coord i.1).continuous_of_finiteDimensional.comp_continuousOn ha).mul
        ((hc i).mul ((e.coord i.2).continuous_of_finiteDimensional.comp_continuousOn hb)))
  rw [ht]
  congr 1
  have he : (fun x => q x t (a x) (b x)) =
      fun x => ∑ i : ι × ι, e.coord i.1 (a x) * (r i x t * e.coord i.2 (b x)) :=
    funext fun x => coord_expand e _ _ _
  rw [he, integral_finsetSum _ (fun i _ => h i)]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hu i.1,hv i.2] with x hx hy
  rw [hx,hy]
  rfl

end Basis

abbrev Bil (W : Type) [AddCommMonoid W] [Module ℝ W] :=
  W →ₗ[ℝ] W →ₗ[ℝ] ℝ

theorem Model.weight (M : Model d X k H) {c : Data d X} {S : Set (HChartSpace d)}
    (hk : IsCompact S) (hs : S ⊆ c.U) (hn : S.Nonempty)
    (q : HChartSpace d → E → Bil (Fibre (HChartSpace d) k))
    (hq : ∀ v w, ∀ x ∈ S, ∀ᶠ z in 𝓝 (x,(0:E)),
      ContDiffAt ℝ ∞ (fun p : HChartSpace d × E => q p.1 p.2 v w) z)
    (hz : ∀ x ∈ S, ∀ v w, q x 0 v w = 0) :
    ∃ Q : E → H →L[ℝ] H, ContDiff ℝ ∞ Q ∧ Q 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, ∀ α β, ⟪M.A α,Q t (M.A β)⟫ = ⟪M.A α,M.A β⟫ +
        ∫ x in S, q x t (restriction c α x) (restriction c β x) := by
  have := alternating_finite (E := HChartSpace d) (F := ℂ) k
  let e := Module.finBasis ℝ (Fibre (HChartSpace d) k)
  choose R hR using fun i => M.read hk hs (e.coord i).toContinuousLinearMap
  obtain ⟨Q,hQ,he⟩ := gram_basis hk hn e R q hq
  have h (α β : smoothForms n k) : ⟪M.A α,Q 0 (M.A β)⟫ = ⟪M.A α,M.A β⟫ := by
    rw [he.self_of_nhds _ _ (restriction c α) (restriction c β)
      (continuous_restriction α hs) (continuous_restriction β hs)
      (fun i => hR i α) (fun i => hR i β)]
    have h0 : ∀ᵐ x ∂volume.restrict S,
        q x 0 (restriction c α x) (restriction c β x) = (0 : ℝ) :=
      (ae_restrict_mem hk.measurableSet).mono fun _ hx => hz _ hx _ _
    rw [integral_congr_ae (g := fun _ => 0) h0,integral_zero,add_zero]
  refine ⟨Q,hQ,?_,he.mono fun t ht α β => ht _ _ (restriction c α) (restriction c β)
    (continuous_restriction α hs) (continuous_restriction β hs)
    (fun i => hR i α) (fun i => hR i β)⟩
  ext1 v
  refine M.dense.induction_on v (isClosed_eq (Q 0).continuous continuous_id) ?_
  intro β
  apply ext_inner_left ℝ
  intro u
  exact M.dense.induction_on u (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)) (fun α => h α β)

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Integrability and linearity follow the local PureBatch07.integrable_period,
period_add and period_scale proofs, retaining the full complex values. -/
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
private lemma integrable_period {n m : ℕ} (η : AmbientForm (HSpace n) m)
    (h : Continuous η) (s : Simplex m (HSpace n)) :
    IntegrableOn (fun t => η (simplexExtension s t) (fun i =>
      fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex m) volume := by
  have he : ContDiff ℝ 1 (simplexExtension s) := by
    classical
    by_cases a : IsSmoothSimplex s
    · simpa [simplexExtension,a] using (Classical.choose_spec a).1 1
    · simp only [simplexExtension, dif_neg a]
      exact contDiff_const
  have hd : Continuous (fderiv ℝ (simplexExtension s)) := he.continuous_fderiv one_ne_zero
  apply ContinuousOn.integrableOn_compact (compact_domain m)
  exact ((h.comp he.continuous).eval
    (continuous_pi fun i => hd.clm_apply continuous_const)).continuousOn

lemma period_add_smooth {n m : ℕ} (η ν : AmbientForm (HSpace n) m)
    (hη : Continuous η) (hν : Continuous ν) (c : Chain m (HSpace n)) :
    period (η + ν) c = period η c + period ν c := by
  unfold period Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_add]
  apply congrArg (fun x : ℂ => (c s : ℂ) * x)
  simpa only [simplexPeriod, Pi.add_apply, ContinuousAlternatingMap.add_apply]
    using integral_add (integrable_period η hη s) (integrable_period ν hν s)

lemma period_scale_smooth {n m : ℕ} (t : ℝ) (η : AmbientForm (HSpace n) m)
    (c : Chain m (HSpace n)) :
    period (t • η) c = t • period η c := by
  unfold period Finsupp.sum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [simplexPeriod, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    integral_smul, mul_smul_comm]

def periodL (a : Chain k (HSpace n)) : smoothForms n k →ₗ[ℝ] ℂ where
  toFun := fun α => period α.val a
  map_add' := fun α β => period_add_smooth α.val β.val
    (smooth_forms α).continuous (smooth_forms β).continuous a
  map_smul' := fun t α => period_scale_smooth t α.val a

def nulls (X : Set (HSpace n)) : Submodule ℝ (smoothForms n 2) where
  carrier := {α | ∀ a, OK X a → periodL a α = 0}
  zero_mem' := fun a _ => map_zero (periodL a)
  add_mem' := by
    intro α β h h' a ha
    rw [map_add,h a ha,h' a ha,add_zero]
  smul_mem' := by
    intro t α h a ha
    rw [map_smul,h a ha,smul_zero]

lemma mem_nulls (α : smoothForms n 2) : α ∈ nulls X ↔ Vanishes X α.val :=
  ⟨fun h a hi hs hz => h a ⟨hi,hs,hz⟩,fun h a ha => h a ha.1 ha.2.1 ha.2.2⟩

theorem closed_nulls (hX : SmoothProj n d X) (R : Tube X) (α : smoothForms n 2)
    (ha : α ∈ nulls X) : Closed d X α.val := by
  obtain ⟨θ,hθ,he⟩ := exact_of_vanishes hX (smooth_forms α) ((mem_nulls α).mp ha)
  have h := d_closed (d := d) (X := X) hθ
  have h0 (c : Data d X) (u) (hu : u ∈ c.U) (v : Fin 3 → HChartSpace d) :
      chartForm c (extDeriv α.val) u v = 0 := by
    have h' : chartForm c α.val =ᶠ[𝓝 u] chartForm c (extDeriv θ) :=
      (c.lift.1.eventually_mem hu).mono fun z hz =>
        ContinuousAlternatingMap.ext fun w => (he _ _ c.lift z hz w).symm
    rw [chart_d (smooth_forms α) hu,h'.extDeriv_eq,← chart_d (contDiff_infty.mpr h.1) hu]
    exact h.2 _ _ c.lift u hu v
  exact ⟨contDiff_infty.mp (smooth_forms α),fun _ _ hg u hu v =>
    chart_to_lifts hX R (η := extDeriv α.val) h0 hg u hu v⟩

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863PrismCoordinates VerifiedStokes.W863SimplexSlice
open CategoryTheory W863PrismTransport W863PrismSupport W863NaturalCylinder SmoothReduction

variable {j : ℕ}

/- Generalized translation-prism proof from SmoothASShift.shift_eq.
The displacement need only be uniformly small on X. -/
def pushMap (φ : C(E,E)) : Transform E where
  obj s := φ.comp s
  map_obj _ _ := rfl

lemma pushMap_smooth (φ : C(E,E)) (hφ : ContDiff ℝ ∞ φ)
    {s : Simplex j E} (hs : IsSmoothSimplex s) :
    IsSmoothSimplex ((pushMap φ).obj s) := by
  obtain ⟨g,hg,he⟩ := hs
  exact ⟨φ ∘ g, contDiff_infty.mp (hφ.comp (contDiff_infty.mpr hg)),
    fun t => congrArg φ (he t)⟩

def pull (f : E → E) (α : AmbientForm E j) : AmbientForm E j :=
  fun y => (α (f y)).compContinuousLinearMap (fderiv ℝ f y)

lemma pull_smooth [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ ∞ f)
    {α : AmbientForm E j} (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (pull f α) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply fibre_smooth_at
  intro v
  exact eval_at (α := α ∘ f) (v := fun y i => fderiv ℝ f y (v i))
    (hα.comp hf).contDiffAt
    (fun _ => (hf.contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const)

lemma pushed_period (R : Tube X) (η : AmbientForm (HSpace n) j)
    (φ : C(HSpace n,HSpace n)) (hφ : ContDiff ℝ ∞ φ)
    {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod η (R.r.comp ((pushMap φ).obj s)) =
    simplexPeriod (pull (R.r ∘ φ) η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have hd := contDiff_infty.mpr hg
  have hE : ∀ t, ((R.r ∘ φ) ∘ g) (affine t) = R.r.comp ((pushMap φ).obj s) t :=
    fun t => congrArg (R.r ∘ φ) (he t)
  rw [period_formula _ _ _ ((R.smooth.comp hφ).comp hd) hE,period_formula _ s g hd he]
  refine setIntegral_congr_fun (compact_domain _).measurableSet fun t _ => ?_
  rw [fderiv_comp t ((R.smooth.comp hφ).differentiable (by simp) _)
    (hd.differentiable (by simp) _)]
  rfl

theorem push_eq (hX : SmoothProj n d X) (R : Tube X)
    {η : AmbientForm (HSpace n) j} (hη : Closed d X η)
    {a : Chain j (HSpace n)} (ha : OK X a) (φ : C(HSpace n,HSpace n))
    (hφ : ContDiff ℝ ∞ φ) (hz : ∀ p ∈ X, dist (φ p) p < R.δ) :
    period (pull (R.r ∘ φ) η) a = period η a := by
  let A := pushMap φ
  let H := homotopy A R.r R.r.continuous
  have inside : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R.r R.r.continuous i s]
    refine stays_in R.r R.r.continuous R.near s (A.obj s)
      (ha.1 s (Finsupp.mem_support_iff.mp hs)) ?_ (spatial i) (temporal i)
    intro x
    exact hz _ (ha.1 s (Finsupp.mem_support_iff.mp hs) x)
  have smooth : IsSmoothChain (prism H j a) := by
    apply (mem_smooth _).mp
    apply prism_mem
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R.r R.r.continuous i s]
    apply Finsupp.single_mem_supported
    have h := ha.2.1 _ (Finsupp.mem_support_iff.mp hs)
    exact smooth_simplex R.r R.smooth s (A.obj s) h (pushMap_smooth φ hφ h) _ _
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R.r R.r.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j (HSpace n) →ₗ[ℚ] Chain j (HSpace n)) a
    intro s hs
    have he : R.r.comp s = s :=
      ContinuousMap.ext fun x => R.fixed _ (ha.1 s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single,zero_simplex,he,LinearMap.id_apply]
  have one_end : periods η (endpoint (SSet.ι₁ ≫ cylinder A R.r R.r.continuous) j a) =
      periods (pull (R.r ∘ φ) η) a := by
    apply agree_on_support ((periods η).comp
      (endpoint (SSet.ι₁ ≫ cylinder A R.r R.r.continuous) j)) _ a
    intro s hs
    rw [LinearMap.comp_apply, endpoint_single, one_simplex,periods,periods,
      Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    exact congrArg (fun y : ℂ => a s • y)
      (pushed_period R η φ hφ (ha.2.1 _ (Finsupp.mem_support_iff.mp hs)))
  have e := period_boundary hX (hη.1 1) hη.2 inside smooth
  rw [boundary_on_cycle H a ha.2.2,zero_end,map_sub,one_end,sub_eq_zero,periods_eq,periods_eq] at e
  exact e.symm

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {R : Tube X} {c b : Data d X} {K : Set (HChartSpace d)}
    {ψ χ : HChartSpace d → HChartSpace d}

structure Small (R : Tube X) (c : Data d X) (K : Set (HChartSpace d)) : Prop where
  compact : IsCompact K
  inside : K ⊆ c.U
  close : ∀ u ∈ K, ∀ v ∈ K, dist (c.geom v) (c.geom u) < R.δ

theorem Small.image (s : Small R c K) : IsCompact (c.geom '' K) :=
  s.compact.image_of_continuousOn fun _ hu =>
    (geom_at c (s.inside hu)).continuousAt.continuousWithinAt

structure Motion (K : Set (HChartSpace d)) (ψ : HChartSpace d → HChartSpace d) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  bij : BijOn ψ K K
  fixed : ∀ x ∉ K, ψ x = x

theorem Motion.maps (h : Motion K ψ) (s : Small R c K) : MapsTo ψ c.U c.U := by
  intro x hx
  by_cases hu : x ∈ K
  · exact s.inside (h.bij.mapsTo hu)
  rwa [h.fixed _ hu]

/-- Ambient extension of a chart motion. Only the induced map on X is prescribed. -/
theorem Motion.extend (h : Motion K ψ) (s : Small R c K) :
    ∃ φ : C(HSpace n,HSpace n), ContDiff ℝ ∞ φ ∧
      (∀ x ∈ X, dist (φ x) x < R.δ) ∧
      (∀ u ∈ c.U, φ (c.geom u) = c.geom (ψ u)) ∧
      ∀ x ∈ X, x ∉ c.geom '' K → φ x = x := by
  have hi : c.geom '' K ⊆ c.V ∩ R.patch c := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(c.geom_mem (s.inside hu)).2,R.patch_mem c (c.geom_mem (s.inside hu))⟩
  obtain ⟨ρ,hρ,h1,h0⟩ := cutoff s.image (c.openV.inter (R.patch_open c)) hi
  let g := fun x => x + ρ x • (c.geom (ψ (R.coord c x)) - x)
  have hz (p) (hp : p ∉ c.V ∩ R.patch c) : g =ᶠ[𝓝 p] id := by
    filter_upwards [h0 p hp] with x hx
    change ρ x = 0 at hx
    simp only [g,hx,zero_smul,add_zero,id_eq]
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ c.V ∩ R.patch c
    · have hq := R.coord_diff c hp.2
      have hm : ContDiffAt ℝ ∞ c.geom (ψ (R.coord c p)) := geom_at c (h.maps s (R.coord_mem c hp.2).1)
      exact contDiffAt_id.add (hρ.contDiffAt.smul
        ((hm.comp (g := c.geom) (f := ψ ∘ R.coord c) p (h.smooth.contDiffAt.comp p hq)).sub contDiffAt_id))
    exact contDiffAt_id.congr_of_eventuallyEq (hz p hp)
  have hc (u) (hu : u ∈ c.U) : g (c.geom u) = c.geom (ψ u) := by
    dsimp only [g]
    rw [R.coord_geom c hu]
    by_cases hm : u ∈ K
    · rw [h1 _ ⟨_,hm,rfl⟩,one_smul,add_sub_cancel]
    rw [h.fixed _ hm,sub_self,smul_zero,add_zero]
  have ho (x) (hx : x ∈ X) (he : x ∉ c.geom '' K) : g x = x := by
    by_cases hv : x ∈ c.V
    · obtain ⟨hu,heq⟩ := c.section_on ⟨hx,hv⟩
      have hu' : c.coord x ∉ K := fun hm => he ⟨_,hm,heq⟩
      simpa only [heq,h.fixed _ hu'] using hc _ hu
    exact (hz _ (fun h => hv h.1)).self_of_nhds
  refine ⟨⟨g,hg.continuous⟩,hg,?_,hc,ho⟩
  intro x hx
  change dist (g x) x < _
  by_cases he : x ∈ c.geom '' K
  · obtain ⟨u,hu,rfl⟩ := he
    rw [hc _ (s.inside hu)]
    exact s.close u hu _ (h.bij.mapsTo hu)
  rw [ho _ hx he,dist_self]
  exact R.pos

lemma chart_pull {g : HSpace n → HSpace n} (hg : ContDiff ℝ ∞ g)
    {u : HChartSpace d} (hu : u ∈ c.U) (hp : ContDiff ℝ ∞ ψ) (hi : ψ u ∈ c.U)
    (he : g ∘ c.geom =ᶠ[𝓝 u] c.geom ∘ ψ) (α : AmbientForm (HSpace n) k) :
    chartForm c (pull g α) u = pull ψ (chartForm c α) u := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u (hg.differentiable (by simp) _) ((geom_at c hu).differentiableAt (by simp)),
    fderiv_comp u ((geom_at c hi).differentiableAt (by simp)) (hp.differentiable (by simp) _)] at h
  change (α (g (c.geom u))).compContinuousLinearMap
    ((fderiv ℝ g (c.geom u)).comp (fderiv ℝ c.geom u)) = _
  rw [h,show g (c.geom u) = c.geom (ψ u) from he.self_of_nhds]
  rfl

lemma pull_id (α : AmbientForm E k) (u : E) : pull id α u = α u := by
  rw [pull,fderiv_id]
  rfl

structure Moves (d : ℕ) (X : Set (HSpace n)) (c : Data d X) (K : Set (HChartSpace d))
    (ψ : HChartSpace d → HChartSpace d) (U : smoothForms n k → smoothForms n k) : Prop where
  local_eq : ∀ α, ∀ u ∈ c.U, restriction c (U α) u = pull ψ (restriction c α) u
  off : ∀ α, ∀ b : Data d X, ∀ u ∈ b.U, b.geom u ∉ c.geom '' K →
    restriction b (U α) u = restriction b α u
  period : ∀ α, Closed d X α.val → ∀ a, OK X a →
    periodL a (U α) = periodL a α

theorem Motion.realize (h : Motion K ψ) (hX : SmoothProj n d X) (s : Small R c K) (k : ℕ) :
    ∃ U : smoothForms n k → smoothForms n k, Moves d X c K ψ U := by
  obtain ⟨φ,hφ,hz,hc,ho⟩ := h.extend s
  let U : smoothForms n k → smoothForms n k := fun α =>
    ⟨pull (R.r ∘ φ) α.val,pull_smooth (R.smooth.comp hφ) (smooth_forms α)⟩
  refine ⟨U,?_,?_,fun α hα a ha => push_eq hX R hα ha φ hφ hz⟩
  · intro α u hu
    refine chart_pull (R.smooth.comp hφ) hu h.smooth (h.maps s hu) ?_ α.val
    filter_upwards [c.lift.1.eventually_mem hu] with y hy
    simp only [Function.comp_apply,hc _ hy,R.fixed _ (c.geom_mem (h.maps s hy)).1]
  intro α b u hu he
  have hm : ∀ᶠ y in 𝓝 u, b.geom y ∉ c.geom '' K :=
    (geom_at b hu).continuousAt (s.image.isClosed.isOpen_compl.mem_nhds he)
  change chartForm b (pull (R.r ∘ φ) α.val) u = chartForm b α.val u
  rw [chart_pull (R.smooth.comp hφ) hu contDiff_id hu _ α.val, pull_id]
  filter_upwards [b.lift.1.eventually_mem hu,hm] with y hy hm'
  simp only [Function.comp_apply,ho _ (b.geom_mem hy).1 hm',R.fixed _ (b.geom_mem hy).1,id_eq]

lemma pull_comp {χ ψ : E → E} (hg : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ ψ)
    (α : AmbientForm E k) (u : E) : pull ψ (pull χ α) u = pull (χ ∘ ψ) α u := by
  unfold pull
  rw [fderiv_comp u (hg.differentiable (by simp) _) (hp.differentiable (by simp) _)]
  rfl

lemma restriction_switch (R : Tube X) (α : smoothForms n k) {u : HChartSpace d}
    (hu : u ∈ overlap b c) :
    restriction b α u = (restriction c α (switchTo R b c u)).compContinuousLinearMap
        (fderiv ℝ (switchTo R b c) u) := by
  change chartForm b α.val u = (chartForm c α.val _).compContinuousLinearMap _
  have hz : c.geom (switchTo R b c u) = b.geom u := (overlap_spec R b c hu).2
  unfold chartForm
  rw [hz,← switch_deriv R b c hu]
  rfl

variable {U V : smoothForms n k → smoothForms n k}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma Moves.back (M : Model d X k H) (s : Small R c K) (hp : Motion K ψ)
    (hg : Motion K χ) (hi : Function.LeftInverse χ ψ)
    (hu : Moves d X c K ψ U) (hv : Moves d X c K χ V) (α : smoothForms n k) :
    M.A (U (V α)) = M.A α := by
  have he (u) (hy : u ∈ c.U) : restriction c (U (V α)) u = restriction c α u := by
    rw [hu.local_eq _ _ hy]
    change (restriction c (V α) (ψ u)).compContinuousLinearMap _ = _
    rw [hv.local_eq _ _ (hp.maps s hy)]
    exact (pull_comp hg.smooth hp.smooth (restriction c α) u).trans
      (by rw [show χ ∘ ψ = id from funext hi,pull_id])
  apply M.ext
  intro b u hy
  by_cases hh : b.geom u ∈ c.geom '' K
  · obtain ⟨v,hm,heq⟩ := hh
    have ho : u ∈ overlap b c := ⟨hy,show b.geom u ∈ c.V from heq ▸ (c.geom_mem (s.inside hm)).2⟩
    rw [restriction_switch R _ ho, restriction_switch R α ho,
      he (switchTo R b c u) (overlap_spec R b c ho).1]
  rw [hu.off _ _ _ hy hh,hv.off _ _ _ hy hh]

lemma Moves.displace {U : smoothForms n 2 → smoothForms n 2}
    (hu : Moves d X c K ψ U) (α : smoothForms n 2) (ha : Closed d X α.val) :
    U α - α ∈ nulls X := by
  intro a h
  apply add_right_cancel (b := periodL a α)
  have he : U α - α + α = U α := by
    apply Subtype.ext
    funext x
    exact ContinuousAlternatingMap.ext fun v => sub_add_cancel _ _
  rw [← map_add,he,hu.period _ ha a h,zero_add]

lemma Moves.stable {U : smoothForms n 2 → smoothForms n 2}
    (hu : Moves d X c K ψ U) (hX : SmoothProj n d X) (R : Tube X)
    (α : smoothForms n 2) (ha : α ∈ nulls X) : U α ∈ nulls X := by
  intro a h
  rw [hu.period _ (closed_nulls hX R α ha) a h]
  exact ha a h

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace

def metricPair (g : HChartSpace d →L[ℝ] HChartSpace d →L[ℝ] ℝ) :
    Bil (Fibre (HChartSpace d) k) :=
  LinearMap.mk₂ ℝ (fibrePair (base d) g)
    (fibrePair_add _ _) (fun r v w => fibrePair_smul _ _ v w r)
    (by
      intro a b c
      simp only [fibrePair,formMass,map_add,ContinuousAlternatingMap.add_apply,
        mul_add,Finset.sum_add_distrib,add_div]
      abel)
    (by
      intro t a b
      simp only [fibrePair,formMass,map_smul,ContinuousAlternatingMap.smul_apply,
        smul_eq_mul,mul_left_comm _ t,← Finset.mul_sum]
      ring)

variable {c : Data d X} {K : Set (HChartSpace d)}
  {ψ χ : HChartSpace d → HChartSpace d}

structure Reversible (K : Set (HChartSpace d)) (ψ : HChartSpace d → HChartSpace d) : Prop where
  move : Motion K ψ
  back : ∃ χ, Motion K χ ∧ Function.LeftInverse χ ψ

lemma Reversible.derivative (hp : Reversible K ψ) (x : HChartSpace d) :
    (fderiv ℝ ψ x).IsInvertible := by
  obtain ⟨χ,hχ,he⟩ := hp.back
  let T := fderiv ℝ ψ x
  have hh : (fderiv ℝ χ (ψ x)).comp T = ContinuousLinearMap.id ℝ _ := by
    rw [show T = fderiv ℝ ψ x from rfl,
      ← fderiv_comp x (hχ.smooth.differentiable (by simp) _) (hp.move.smooth.differentiable (by simp) _),
      show χ ∘ ψ = id from funext he,fderiv_id]
  have hi : Function.Injective T := by
    intro v w h
    have g := congrArg (fderiv ℝ χ (ψ x)) h
    change (fderiv ℝ χ (ψ x)).comp T v = (fderiv ℝ χ (ψ x)).comp T w at g
    rwa [hh] at g
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

def movedMetric (c : Data d X) (ψ : HChartSpace d → HChartSpace d)
    (x : HChartSpace d) : HChartSpace d →L[ℝ] HChartSpace d →L[ℝ] ℝ :=
  pullMetric (fderiv ℝ ψ x) (fsMetric c (ψ x))

lemma moved_same (c : Data d X) (x : HChartSpace d) :
    movedMetric c id x = fsMetric c x := by
  rw [movedMetric,fderiv_id]
  rfl

lemma moved_symm (c : Data d X) (ψ : HChartSpace d → HChartSpace d)
    (x v w : HChartSpace d) : movedMetric c ψ x v w = movedMetric c ψ x w v :=
  fsMetric_symm c (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w)

lemma moved_pos (hp : Reversible K ψ) {x} (hx : ψ x ∈ c.U) (v) (hv : v ≠ 0) :
    0 < movedMetric c ψ x v v :=
  fsMetric_pos c hx (fderiv ℝ ψ x v) (fun he => hv ((hp.derivative x).injective
    (he.trans (map_zero (fderiv ℝ ψ x)).symm)))

lemma moved_inv (hp : Reversible K ψ) {x} (hx : ψ x ∈ c.U) :
    (movedMetric c ψ x).IsInvertible :=
  positive_invertible _ (moved_symm _ _ _) (moved_pos hp hx)

def changePair (c : Data d X) (ψ : HChartSpace d → HChartSpace d)
    (x : HChartSpace d) : Bil (Fibre (HChartSpace d) k) :=
  metricPair (movedMetric c ψ x) - metricPair (fsMetric c x)

lemma change_zero (c : Data d X) (x : HChartSpace d)
    (v w : Fibre (HChartSpace d) k) : changePair c id x v w = 0 := by
  rw [changePair,moved_same]
  exact sub_self (metricPair (fsMetric c x) v w)

structure MotionPath (K : Set (HChartSpace d)) (Φ : E → HChartSpace d → HChartSpace d) :
    Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry Φ)
  zero : Φ 0 = id
  rev : ∀ᶠ t in 𝓝 0, Reversible K (Φ t)

variable {Φ : E → HChartSpace d → HChartSpace d}

lemma MotionPath.smoothD (h : MotionPath K Φ) :
    ContDiff ℝ ∞ (fun p : HChartSpace d × E => fderiv ℝ (Φ p.2) p.1) := by
  have hp : ContDiff ℝ ∞
      (Function.uncurry (fun p : HChartSpace d × E => Φ p.2)) :=
    h.smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact hp.fderiv contDiff_fst (by simp)

lemma MotionPath.smoothMetric (h : MotionPath K Φ) {p : HChartSpace d × E}
    (hp : Φ p.2 p.1 ∈ c.U) :
    ContDiffAt ℝ ∞ (fun q : HChartSpace d × E => movedMetric c (Φ q.2) q.1) p := by
  let D := fun q : HChartSpace d × E => fderiv ℝ (Φ q.2) q.1
  have hd : ContDiffAt ℝ ∞ D p := h.smoothD.contDiffAt
  have hg : ContDiffAt ℝ ∞ (fun q : HChartSpace d × E => fsMetric c (Φ q.2 q.1)) p :=
    (fsMetric_smooth c hp).comp (f := fun q : HChartSpace d × E => Φ q.2 q.1) (g := fsMetric c) p (h.smooth.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
  let S := (ContinuousLinearMap.compL ℝ (HChartSpace d) (HChartSpace d) ℝ).flip
  exact (S.contDiff.contDiffAt.comp p hd).clm_comp (hg.clm_comp hd)

theorem MotionPath.smoothPair (h : MotionPath K Φ) (c : Data d X)
    (v w : Fibre (HChartSpace d) k) (x : HChartSpace d) (hx : x ∈ c.U) :
    ∀ᶠ z in 𝓝 (x,(0:E)), ContDiffAt ℝ ∞
      (fun p : HChartSpace d × E => changePair c (Φ p.2) p.1 v w) z := by
  have hr : ∀ᶠ p : HChartSpace d × E in 𝓝 (x,0), Reversible K (Φ p.2) :=
    (show Tendsto (@Prod.snd (HChartSpace d) E) (𝓝 (x,0)) (𝓝 0) from continuousAt_snd).eventually h.rev
  have hu : ∀ᶠ p : HChartSpace d × E in 𝓝 (x,0), p.1 ∈ c.U :=
    (show Tendsto (@Prod.fst (HChartSpace d) E) (𝓝 (x,0)) (𝓝 x) from continuousAt_fst).eventually (c.lift.1.eventually_mem hx)
  have hm : ∀ᶠ p : HChartSpace d × E in 𝓝 (x,0), Φ p.2 p.1 ∈ c.U :=
    (h.smooth.comp (contDiff_snd.prodMk contDiff_fst)).continuous.continuousAt.eventually
      (c.lift.1.eventually_mem (by simpa [Function.uncurry,h.zero] using hx))
  filter_upwards [hr,hu,hm] with p hp hu' hm'
  have h1 := fibrePair_smooth (base d) (h.smoothMetric (c := c) (p := p) hm')
    (mass_pos _ _ (moved_symm c _ _) (moved_pos hp hm')) (moved_inv hp hm')
    (contDiffAt_const (c := v)) (contDiffAt_const (c := w))
  have h2 := fibrePair_smooth (base d)
    ((fsMetric_smooth c hu').comp p contDiffAt_fst)
    (mass_pos _ _ (fsMetric_symm c _) (fsMetric_pos c hu')) (fsMetric_inv c hu')
    (contDiffAt_const (c := v)) (contDiffAt_const (c := w))
  exact h1.sub h2

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace
variable {R : Tube X} {c : Data d X} {K : Set (HChartSpace d)}
  {ψ : HChartSpace d → HChartSpace d} {U : smoothForms n k → smoothForms n k}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma Motion.jacobian (p : Motion K ψ) (hk : IsCompact K)
    (f g : HChartSpace d → ℝ) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    (∫ x in K, |(fderiv ℝ ψ x).det| * f (ψ x) - g x) = ∫ x in K, f x - g x := by
  have hd (x) (_ : x ∈ K) : HasFDerivWithinAt ψ (fderiv ℝ ψ x) K x :=
    ((p.smooth.differentiable (by simp) x).hasFDerivAt).hasFDerivWithinAt
  have ih := hf.integrableOn_compact (μ := volume) hk
  have ig := hg.integrableOn_compact (μ := volume) hk
  have it := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hk.measurableSet hd p.bij.injOn f).mp (by rw [p.bij.image_eq]; exact ih)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet hd
    p.bij.injOn f
  rw [p.bij.image_eq] at he
  simp only [smul_eq_mul] at it he
  rw [integral_sub it ig,integral_sub ih ig,he]

lemma Moves.change (hu : Moves d X c K ψ U) (s : Small R c K) (hp : Reversible K ψ)
    (α β : smoothForms n k) {x : HChartSpace d} (hx : x ∈ K) :
    changePair c ψ x (restriction c (U α) x) (restriction c (U β) x) =
      |(fderiv ℝ ψ x).det| * chartPair α.val β.val c (ψ x) -
        chartPair (U α).val (U β).val c x := by
  have h := hp.move.maps s (s.inside hx)
  change fibrePair (base d) (movedMetric c ψ x) (restriction c (U α) x)
      (restriction c (U β) x) - chartPair (U α).val (U β).val c x = _
  rw [hu.local_eq _ _ (s.inside hx),hu.local_eq _ _ (s.inside hx)]
  exact congrArg (· - chartPair (U α).val (U β).val c x)
    (fibrePair_pull (base d) (movedMetric c ψ x) (fsMetric c (ψ x))
      (moved_inv hp h) (fsMetric_inv c h) (fderiv ℝ ψ x) (hp.derivative x).surjective
      (fun _ _ => rfl) (restriction c α (ψ x)) (restriction c β (ψ x)))

lemma Moves.energy_change (M : Model d X k H) (hu : Moves d X c K ψ U)
    (s : Small R c K) (hp : Reversible K ψ) (α β : smoothForms n k) :
    (∫ x in K, changePair c ψ x (restriction c (U α) x) (restriction c (U β) x)) =
      ⟪M.A α,M.A β⟫ - ⟪M.A (U α),M.A (U β)⟫ := by
  have h := chartPair_valid (d := d) (X := X) α β
  have g := chartPair_valid (d := d) (X := X) (U α) (U β)
  rw [M.inner,M.inner,energy,energy,← integralD_sub M.hX M.w h g,
    integralD_localize R M.w (h.sub g) s.compact s.inside]
  · exact (setIntegral_congr_fun s.compact.measurableSet fun _ hx => hu.change s hp α β hx).trans
      (hp.move.jacobian s.compact (chartPair α.val β.val c) (chartPair (U α).val (U β).val c)
        (fun x hx => (h.smooth c x (s.inside hx)).continuousAt.continuousWithinAt)
        (fun x hx => (g.smooth c x (s.inside hx)).continuousAt.continuousWithinAt))
  intro b u hy he
  change fibrePair (base d) (fsMetric b u) (restriction b α u) (restriction b β u) -
    fibrePair (base d) (fsMetric b u) (restriction b (U α) u) (restriction b (U β) u) = 0
  rw [hu.off _ _ _ hy he,hu.off _ _ _ hy he,sub_self]

variable [FiniteDimensional ℝ E] [CompleteSpace H] {Φ : E → HChartSpace d → HChartSpace d}

theorem Model.smooth_orbit (M : Model d X 2 H) (v : smoothForms n 2) (h : H)
    (hv : Closed d X v.val)
    (hc : h - M.A v ∈ ((nulls X).map M.A).topologicalClosure)
    (hh : h ∈ ((nulls X).map M.A).topologicalClosureᗮ)
    (s : Small M.R c K) (hn : K.Nonempty) (p : MotionPath K Φ) :
    ∃ f : E → H, ContDiff ℝ ∞ f ∧
      ∀ᶠ t in 𝓝 0, ∃ (T : H →L[ℝ] H) (U : smoothForms n 2 → smoothForms n 2),
        Moves d X c K (Φ t) U ∧ (∀ α, T (M.A α) = M.A (U α)) ∧ f t = T h := by
  have he (t : E) : ∃ U : smoothForms n 2 → smoothForms n 2,
      Reversible K (Φ t) → Moves d X c K (Φ t) U := by
    by_cases ht : Reversible K (Φ t)
    · obtain ⟨U,hu⟩ := ht.move.realize M.hX s 2
      exact ⟨U,fun _ => hu⟩
    exact ⟨id,fun h => (ht h).elim⟩
  choose U hu using he
  obtain ⟨Q,hQ,h0,eq⟩ := M.weight s.compact s.inside hn
    (fun x t => changePair c (Φ t) x)
    (fun a b x hx => p.smoothPair c a b x (s.inside hx))
    (fun x _ a b => by rw [p.zero,change_zero])
  have hg : ∀ᶠ t in 𝓝 0,
      (∀ z w, ⟪M.A (U t z),Q t (M.A (U t w))⟫ = ⟪M.A z,M.A w⟫) ∧
      U t v - v ∈ nulls X ∧ (∀ z ∈ nulls X, U t z ∈ nulls X) ∧
      ∀ w ∈ nulls X, ∃ z ∈ nulls X, M.A (U t z) = M.A w := by
    filter_upwards [p.rev,eq] with t ht hq
    have hn' := hu t ht
    refine ⟨fun z w => ?_,hn'.displace v hv,hn'.stable M.hX M.R,?_⟩
    · rw [hq,hn'.energy_change M s ht,add_sub_cancel]
    intro w hw
    obtain ⟨χ,hχ,he⟩ := ht.back
    obtain ⟨V,hV⟩ := hχ.realize M.hX s 2
    exact ⟨V w,hV.stable M.hX M.R w hw,hn'.back M s ht.move hχ he hV w⟩
  obtain ⟨f,hf,heq⟩ := transfer_submodule M.A M.dense (nulls X) v h hc hh U Q h0
    (Eventually.of_forall fun _ => hQ.contDiffAt) hg
  refine ⟨f,hf,?_⟩
  filter_upwards [p.rev,heq] with t ht ht'
  obtain ⟨T,hT,he'⟩ := ht'
  exact ⟨T,U t,hu t ht,hT,he'⟩

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Metric
variable {m : ℕ} {c : Data d X}

/-- An affine normalizing map into an arbitrarily small chart neighborhood. -/
theorem small_patch (R : Tube X) (c : Data d X) {x} (hx : x ∈ c.U) :
    ∃ (m : ℕ) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d),
      Small R c ((fun y => x + e y) '' closedBall 0 2) := by
  let m := Module.finrank ℝ (HChartSpace d)
  let E : (Fin m → ℝ) ≃L[ℝ] HChartSpace d := (base d).equivFun.symm.toContinuousLinearEquiv
  let N := c.U ∩ c.geom ⁻¹' ball (c.geom x) (R.δ/2)
  have hn : N ∈ 𝓝 x := inter_mem (c.lift.1.mem_nhds hx)
    ((geom_at c hx).continuousAt (ball_mem_nhds _ (half_pos R.pos)))
  have h0 : (fun y => x + E y) ⁻¹' N ∈ 𝓝 0 :=
    (continuous_const.add E.continuous).continuousAt.preimage_mem_nhds
      (by simpa using hn)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h0
  let e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d :=
    (LinearEquiv.smulOfNeZero ℝ (Fin m → ℝ) (r/4) (by positivity)).toContinuousLinearEquiv.trans E
  have h : (fun y => x + e y) '' closedBall 0 2 ⊆ N := by
    rintro _ ⟨y,hy,rfl⟩
    apply hs (a := (r/4) • y)
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r/4)]
    rw [mem_closedBall,dist_zero_right] at hy
    nlinarith
  refine ⟨m,e,(isCompact_closedBall _ _).image (continuous_const.add e.continuous),
    fun _ hy => (h hy).1,?_⟩
  intro u hu v hv
  have hu' := mem_ball.mp (show c.geom u ∈ ball (c.geom x) (R.δ/2) from (h hu).2)
  have hv' := mem_ball.mp (show c.geom v ∈ ball (c.geom x) (R.δ/2) from (h hv).2)
  linarith [dist_triangle_right (c.geom v) (c.geom u) (c.geom x)]

theorem reversible_of_inverse {K : Set (HChartSpace d)} {ψ χ : HChartSpace d → HChartSpace d}
    (hp : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ χ)
    (hleft : Function.LeftInverse χ ψ) (hright : Function.LeftInverse ψ χ)
    (h : ∀ x ∉ K, ψ x = x) : Reversible K ψ := by
  have h' (x) (hx : x ∉ K) : χ x = x := by
    simpa only [h x hx] using hleft x
  have hm : MapsTo ψ K K := by
    intro x hx
    by_contra hn
    exact hn ((show ψ x = x from (h' _ hn).symm.trans (hleft x)).symm ▸ hx)
  have hn : MapsTo χ K K := by
    intro x hx
    by_contra hn
    exact hn ((show χ x = x from (h _ hn).symm.trans (hright x)).symm ▸ hx)
  exact ⟨⟨hp,⟨hm,hleft.injective.injOn,fun y hy => ⟨_, hn hy,hright y⟩⟩,h⟩,
    χ,⟨hg,⟨hn,hright.injective.injOn,fun y hy => ⟨_,hm hy,hleft y⟩⟩,h'⟩,hleft⟩

/-- Local motions are conjugates of compactly supported dilations.
Inside the unit box the coordinate vectors diagonalize the derivative. -/
theorem patch_motion (x : HChartSpace d) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d) :
    ∃ Φ : (Fin m → ℝ) → HChartSpace d → HChartSpace d,
      MotionPath ((fun y => x + e y) '' closedBall 0 2) Φ ∧
      ∀ (t y : Fin m → ℝ), ‖y‖ ≤ 1 →
        Φ t (x + e y) = x + e ((1+t)*y+t) ∧
        ∀ i : Fin m, fderiv ℝ (Φ t) (x + e y) (e (Pi.single i 1)) =
          (1+t i) • e (Pi.single i 1) := by
  obtain ⟨φ,hφ,h0,hoff,hin,hf⟩ := localized_dilations m
  let A := fun y => x + e y
  let B := fun z => e.symm (z - x)
  have ha : ContDiff ℝ ∞ A := contDiff_const.add e.contDiff
  have hb : ContDiff ℝ ∞ B := e.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hab (z) : A (B z) = z := by simp [A,B]
  have hba (y) : B (A y) = y := by simp [A,B]
  have da (y) : fderiv ℝ A y = e.toContinuousLinearMap :=
    (e.toContinuousLinearMap.hasFDerivAt.const_add x).fderiv
  let Φ := fun t => A ∘ (φ t) ∘ B
  have he (t y) : Φ t (A y) = A (φ t y) := by
    simp only [Φ,Function.comp_apply,hba]
  have hj : ContDiff ℝ ∞ (Function.uncurry Φ) :=
    ha.comp (hφ.comp (contDiff_fst.prodMk (hb.comp contDiff_snd)))
  refine ⟨Φ,⟨hj,?_,?_⟩,?_⟩
  · funext z
    exact (congrArg A (h0 (B z))).trans (hab z)
  · filter_upwards [hf] with t ht
    obtain ⟨F,heq,hs,hi⟩ := ht
    have hm : Φ t = A ∘ F ∘ B := by rw [heq]
    apply reversible_of_inverse (χ := A ∘ F.symm ∘ B)
    · rw [hm]
      exact ha.comp (hs.comp hb)
    · exact ha.comp (hi.comp hb)
    · intro z
      simp only [hm,Function.comp_apply,hba,Homeomorph.symm_apply_apply,hab]
    · intro z
      simp only [hm,Function.comp_apply,hba,Homeomorph.apply_symm_apply,hab]
    intro z hz
    have h2 : 2 ≤ ‖B z‖ := le_of_not_gt (fun h => hz
      ⟨B z, by rw [mem_closedBall,dist_zero_right]; exact h.le,hab z⟩)
    exact (congrArg A (hoff t _ h2)).trans (hab z)
  intro t y hy
  refine ⟨(he t y).trans (congrArg A (hin t y hy).self_of_nhds),?_⟩
  intro i
  have h1 : ContDiff ℝ ∞ (Φ t) := hj.comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContDiff ℝ ∞ (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
  have h3 : Φ t ∘ A = A ∘ φ t := funext (he t)
  have h4 := congrArg (fun f => fderiv ℝ f y) h3
  rw [fderiv_comp y (h1.differentiable (by simp) _) (ha.differentiable (by simp) _),
    fderiv_comp y (ha.differentiable (by simp) _) (h2.differentiable (by simp) _),
    da,da] at h4
  have h5 := DFunLike.congr_fun h4 (Pi.single i (1:ℝ))
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    dilation_basis t (hin t y hy),map_smul] at h5
  exact h5

lemma cube_member {y : Fin m → ℝ} (hy : y ∈ Icc (-1) 1) : ‖y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨hy.1 i,hy.2 i⟩

lemma cube_small {y : Fin m → ℝ} (hy : y ∈ Icc (-1) 0) :
    y ∈ Icc (-1) 1 := ⟨hy.1,hy.2.trans (fun _ => zero_le_one)⟩

lemma patch_coefficient {e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d}
    {y t : Fin m → ℝ} {x : HChartSpace d} {ψ : HChartSpace d → HChartSpace d}
    {K : Set (HChartSpace d)} {U : smoothForms n k → smoothForms n k}
    (i : Fin k ↪ Fin m) (r : ℂ →L[ℝ] ℝ)
    (hu : Moves d X c K ψ U) (α : smoothForms n k)
    (hy : x + e y ∈ c.U)
    (hψ : ψ (x + e y) = x + e ((1+t)*y+t))
    (hD : ∀ j : Fin m, fderiv ℝ ψ (x + e y) (e (Pi.single j 1)) =
      (1+t j) • e (Pi.single j 1)) :
    r (restriction c (U α) (x + e y) (fun j => e (Pi.single (i j) 1))) =
      (∏ j, (1+t (i j))) *
        r (restriction c α (x + e ((1+t)*y+t)) (fun j => e (Pi.single (i j) 1))) := by
  rw [hu.local_eq _ _ hy,pull,hψ,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  simp only [Function.comp_def,hD]
  rw [ContinuousAlternatingMap.map_smul_univ _ (fun j => 1+t (i j)),map_smul,smul_eq_mul]

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ENNReal

theorem map_read {B U F : Type} [MeasurableSpace B] [MeasurableSpace U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure B} {ν : Measure U}
    {T : B → U} (ht : MeasurableEmbedding T)
    {C : ℝ≥0∞} (hc : C ≠ ⊤) (he : μ.map T = C • ν) :
    ∃ D : Lp F 2 ν →L[ℝ] Lp F 2 μ, ∀ f, D f =ᵐ[μ] fun x => f (T x) := by
  let P : Lp F 2 ν →L[ℝ] Lp F 2 (μ.map T) :=
    Lp.LpToLpOfMeasureLeSMul hc he.le
  have hp : MeasurePreserving T μ (μ.map T) := ⟨ht.measurable,rfl⟩
  let Q : Lp F 2 (μ.map T) →ₗᵢ[ℝ] Lp F 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ T hp
  refine ⟨Q.toContinuousLinearMap.comp P,?_⟩
  intro f
  have hh : P f =ᵐ[μ.map T] f := Lp.coeFn_LpToLpOfMeasureLeSMul hc he.le f
  exact (Lp.coeFn_compMeasurePreserving (P f) hp).trans (ht.ae_map_iff.mp hh)

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ENNReal
variable {m : ℕ}

abbrev Cub (m : ℕ) : Set (Fin m → ℝ) := Set.Icc (-1) 1

def affine (x : HChartSpace d) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d) :
    (Fin m → ℝ) ≃ₜ HChartSpace d := e.toHomeomorph.trans (Homeomorph.addLeft x)

theorem affine_apply (x : HChartSpace d) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (y : Fin m → ℝ) : affine x e y = x + e y := rfl

theorem affine_scale (x : HChartSpace d) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (K : Set (Fin m → ℝ)) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
      (volume.restrict K).map (affine x e) = C • volume.restrict ((affine x e) '' K) := by
  let φ := affine x e
  let ν := (volume : Measure (Fin m → ℝ)).map e
  have he : (volume : Measure (Fin m → ℝ)).map φ = ν := by
    change (volume : Measure (Fin m → ℝ)).map ((x + ·) ∘ e) = ν
    rw [← Measure.map_map (show Measurable (fun y => x + y) from measurable_const.add measurable_id) e.continuous.measurable]
    exact Measure.IsAddLeftInvariant.map_add_left_eq_self x
  let C := Measure.addHaarScalarFactor ν (volume : Measure (HChartSpace d))
  have hp : 0 < C := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hc : ν = (C : ℝ≥0∞) • (volume : Measure (HChartSpace d)) :=
    Measure.isAddLeftInvariant_eq_smul ν _
  refine ⟨C,ENNReal.coe_ne_zero.mpr hp.ne',ENNReal.coe_ne_top,?_⟩
  have hm := φ.measurableEmbedding.restrict_map volume (φ '' K)
  rw [Set.preimage_image_eq _ φ.injective,he,hc,Measure.restrict_smul] at hm
  exact hm.symm

theorem affine_ae (x : HChartSpace d) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (K : Set (Fin m → ℝ)) (P : HChartSpace d → Prop) :
    (∀ᵐ y ∂volume.restrict K, P (affine x e y)) ↔
      ∀ᵐ z ∂volume.restrict (affine x e '' K), P z := by
  obtain ⟨C,hC,_,hc⟩ := affine_scale x e K
  rw [← (affine x e).measurableEmbedding.ae_map_iff,hc]
  simp [ae_iff,hC]

lemma cube_ball (m : ℕ) : Cub m = Metric.closedBall 0 1 := by
  rw [closedBall_pi _ (zero_le_one' ℝ)]
  ext y
  simp [Cub,Real.closedBall_eq_Icc,Pi.le_def]

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

lemma affine_subset {c : Data d X} {x : HChartSpace d}
    {e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d}
    (hs : (fun y => x + e y) '' Metric.closedBall 0 2 ⊆ c.U) :
    affine x e '' Cub m ⊆ c.U := by
  rw [cube_ball]
  exact (image_mono (f := affine x e)
    (Metric.closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2))).trans hs

theorem Model.affine_comparison (M : Model d X k H) (c : Data d X) (x : HChartSpace d)
    (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (R : H →L[ℝ] Lp (Fibre (HChartSpace d) k) 2 (volume.restrict (affine x e '' Cub m)))
    (hR : ∀ α, R (M.A α) =ᵐ[volume.restrict (affine x e '' Cub m)] restriction c α)
    (p : Fibre (HChartSpace d) k →L[ℝ] ℝ) :
    ∃ L : H →L[ℝ] Lp ℝ 2 (volume.restrict (Cub m)),
      (∀ α : smoothForms n k, L (M.A α) =ᵐ[volume.restrict (Cub m)]
        fun y => p (restriction c α (x + e y))) ∧
      ∀ h, L h =ᵐ[volume.restrict (Cub m)] fun y => p (R h (x + e y)) := by
  obtain ⟨C,_,hC,he⟩ := affine_scale x e (Cub m)
  obtain ⟨D,hD⟩ := map_read (F := Fibre (HChartSpace d) k)
    (affine x e).measurableEmbedding hC he
  let L := (p.compLpL 2 (volume.restrict (Cub m))).comp (D.comp R)
  have hL (h) : L h =ᵐ[volume.restrict (Cub m)] fun y => p (R h (x + e y)) := by
    refine (p.coeFn_compLpL (D (R h))).trans ?_
    filter_upwards [hD (R h)] with y hy
    exact congrArg p hy
  refine ⟨L,?_,hL⟩
  intro α
  refine (hL _).trans ?_
  have hh := (affine_ae x e (Cub m)
    (fun z => R (M.A α) z = restriction c α z)).mpr (hR α)
  filter_upwards [hh] with y hy
  exact congrArg p hy

theorem Model.affine_read (M : Model d X k H) (c : Data d X) (x : HChartSpace d)
    (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (hs : (fun y => x + e y) '' Metric.closedBall 0 2 ⊆ c.U)
    (p : Fibre (HChartSpace d) k →L[ℝ] ℝ) :
    ∃ L : H →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (-1) (1:Fin m → ℝ))),
      ∀ α : smoothForms n k, L (M.A α) =ᵐ[volume.restrict (Icc (-1) (1:Fin m → ℝ))]
        fun y => p (restriction c α (x + e y)) := by
  have hk : IsCompact (affine x e '' Cub m) :=
    IsCompact.image isCompact_Icc (affine x e).continuous
  obtain ⟨R,hR⟩ := M.read hk (affine_subset hs) (ContinuousLinearMap.id ℝ (Fibre (HChartSpace d) k))
  obtain ⟨L,hL,_⟩ := M.affine_comparison c x e R hR p
  exact ⟨L,hL⟩

end OMA.OfAnalytic
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace
variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem cube_functional (L : H →L[ℝ] Lp ℝ 2
    (volume.restrict (Icc (-1) (1:Fin m → ℝ))))
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
    ∃ F : H →L[ℝ] ℝ, ∀ u (a : (Fin m → ℝ) → ℝ),
      L u =ᵐ[volume.restrict (Icc (-1) 1)] a →
      F u = ∫ y in s, (Icc (-1) 1).indicator a y := by
  let K := Icc (-1) (1:Fin m → ℝ)
  let μ := volume.restrict K
  have hμ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  let v := indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ)
  refine ⟨(innerSL ℝ v).comp L,?_⟩
  intro u a ha
  change ⟪v,L u⟫ = _
  rw [L2.inner_indicatorConstLp_one hs _ _, setIntegral_indicator measurableSet_Icc]
  rw [show μ.restrict s = volume.restrict (s ∩ K) from Measure.restrict_restrict hs]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (inter_subset_right) le_rfl) ha)

variable {c : Data d X}

lemma near_cube (m : ℕ) : ∀ᶠ t : Fin m → ℝ in 𝓝 0, (∀ i, 0 < 1+t i) ∧ t ≤ 1 := by
  have h (i : Fin m) : ∀ᶠ t : Fin m → ℝ in 𝓝 0, -1 < t i ∧ t i < 1 :=
    ((continuous_apply i).continuousAt (x := (0:Fin m → ℝ))).eventually
      (Ioo_mem_nhds (by simp) (by simp))
  filter_upwards [eventually_all.mpr h] with t ht
  refine ⟨fun i => ?_,fun i => (ht i).2.le⟩
  linarith [(ht i).1]

section Unit
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem Model.cumulative (M : Model d X 2 Y) (v : smoothForms n 2) (h : Y)
    (hv : Closed d X v.val)
    (hc : h - M.A v ∈ ((nulls X).map M.A).topologicalClosure)
    (hh : h ∈ ((nulls X).map M.A).topologicalClosureᗮ)
    (x : HChartSpace d) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (s : Small M.R c ((fun y => x + e y) '' Metric.closedBall 0 2))
    (i : Fin 2 ↪ Fin m) (r : ℂ →L[ℝ] ℝ)
    (L : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (-1) (1:Fin m → ℝ))))
    (hL : ∀ α : smoothForms n 2, L (M.A α) =ᵐ[volume.restrict (Icc (-1) (1:Fin m → ℝ))]
      fun y => r (restriction c α (x+e y) (fun j => e (Pi.single (i j) 1)))) :
    ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ t in 𝓝 0, g t = ∫ y in Iic t, (Icc (-1) 1).indicator (L h) y := by
  obtain ⟨Φ,hp,ha⟩ := patch_motion x e
  have hn : ((fun y => x + e y) '' Metric.closedBall 0 2).Nonempty :=
    ⟨_,0, Metric.mem_closedBall_self (by norm_num),rfl⟩
  obtain ⟨f,hf,he⟩ := M.smooth_orbit v h hv hc hh s hn hp
  obtain ⟨F,hF⟩ := cube_functional L (s := Icc (-1) 0) measurableSet_Icc
  let w := fun t : Fin m → ℝ =>
    ∏ k ∈ Finset.univ \ (Finset.univ.map i), (1+t k)
  have hw : ContDiff ℝ ∞ w := contDiff_prod fun j _ =>
    contDiff_const.add (contDiff_apply ℝ ℝ j)
  refine ⟨fun t => w t * F (f t),hw.mul (F.contDiff.comp hf),?_⟩
  filter_upwards [he,near_cube m] with t ht ht'
  obtain ⟨T,U,hU,hT,heq⟩ := ht
  obtain ⟨G,hG⟩ := cube_functional L (s := Iic t) measurableSet_Iic
  rw [heq,← hG h _ (EventuallyEq.rfl)]
  refine M.dense.induction_on h
    (isClosed_eq (continuous_const.mul (F.continuous.comp T.continuous)) G.continuous) ?_
  intro α
  rw [hT,hF _ _ (hL (U α)),hG _ _ (hL α),← moving_box_all t ht'.1 ht'.2 i]
  apply congrArg (w t * ·)
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hy' := cube_small hy
  have h1 := cube_member hy'
  have h2 : y ∈ Metric.closedBall 0 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h1.trans (by norm_num)
  rw [indicator_of_mem hy']
  exact patch_coefficient i r hU α (s.inside ⟨y,h2,rfl⟩) (ha t y h1).1 (ha t y h1).2

/-- All scalar moments required by local smoothness, on a single chosen chart scale. -/
theorem Model.moment_certificate (M : Model d X 2 Y) (v : smoothForms n 2) (h : Y)
    (hv : Closed d X v.val)
    (hc : h - M.A v ∈ ((nulls X).map M.A).topologicalClosure)
    (hh : h ∈ ((nulls X).map M.A).topologicalClosureᗮ)
    (c : Data d X) (x : HChartSpace d) (hx : x ∈ c.U) :
    ∃ (m : ℕ) (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d),
      ((fun y => x + e y) '' Metric.closedBall 0 2 ⊆ c.U) ∧
      ∀ (i : Fin 2 ↪ Fin m) (r : ℂ →L[ℝ] ℝ),
        ∃ L : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (-1) (1:Fin m → ℝ))),
          (∀ α : smoothForms n 2, L (M.A α) =ᵐ[volume.restrict (Icc (-1) (1:Fin m → ℝ))]
            fun y => r (restriction c α (x+e y) (fun j => e (Pi.single (i j) 1)))) ∧
          ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
            ∀ᶠ t in 𝓝 0, g t = ∫ y in Iic t, (Icc (-1) 1).indicator (L h) y := by
  obtain ⟨m,e,s⟩ := small_patch M.R c hx
  refine ⟨m,e,s.inside,?_⟩
  intro i r
  have := alternating_finite (E := HChartSpace d) (F := ℂ) 2
  let a := fun j => e (Pi.single (i j) 1)
  let p : Fibre (HChartSpace d) 2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun z => r (z a)
    map_add' := fun z w => map_add r (z a) (w a)
    map_smul' := fun t z => map_smul r t (z a) }
  obtain ⟨L,hL⟩ := M.affine_read c x e s.inside p
  exact ⟨L,hL,M.cumulative v h hv hc hh x e s i r L hL⟩

end Unit

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Model.LocalSmooth (M : Model d X k H) (h : H) : Prop :=
  ∀ (c : Data d X) (x : HChartSpace d), x ∈ c.U →
    ∃ (K : Set (HChartSpace d)) (f : AmbientForm (HChartSpace d) k)
      (L : H →L[ℝ] Lp (Fibre (HChartSpace d) k) 2 (volume.restrict K)),
    IsCompact K ∧ K ⊆ c.U ∧ x ∈ interior K ∧
      (∀ α : smoothForms n k, L (M.A α) =ᵐ[volume.restrict K] restriction c α) ∧
      (∀ y ∈ interior K, ContDiffAt ℝ ∞ f y) ∧ (L h =ᵐ[volume.restrict K] f)

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {m : ℕ}

def dirs (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d) (i : Fin 2 ↪ Fin m) :=
  fun j => e (Pi.single (i j) 1)

lemma assemble_forms (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d) :
    ∃ Q : ((Fin 2 ↪ Fin m) → ℂ) →L[ℝ] Fibre (HChartSpace d) 2,
      ∀ a : Fibre (HChartSpace d) 2, Q (fun i => a (dirs e i)) = a := by
  let F : Fibre (HChartSpace d) 2 →ₗ[ℝ] ((Fin 2 ↪ Fin m) → ℂ) :=
    { toFun := fun a i => a (dirs e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective F := by
    intro a b h
    have ht : a.toAlternatingMap = b.toAlternatingMap := by
      apply ((Pi.basisFun ℝ (Fin m)).map e.toLinearEquiv).ext_alternating
      intro w hw
      have he (j : Fin m) :
          ((Pi.basisFun ℝ (Fin m)).map e.toLinearEquiv) j = e (Pi.single j 1) := by
        rw [Module.Basis.map_apply,Pi.basisFun_apply]
        rfl
      simp_rw [he]
      exact congrFun h ⟨w,hw⟩
    exact ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun ht v
  obtain ⟨R,hR⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨R.toContinuousLinearMap,fun a => LinearMap.congr_fun hR a⟩

lemma recover_scalar {l : Lp ℝ 2 (volume.restrict (Cub m))}
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ t in 𝓝 0, g t = ∫ y in Iic t, (Cub m).indicator l y) :
    ∃ f : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ f ∧
      ∃ U : Set (Fin m → ℝ), U ∈ 𝓝 0 ∧ ∀ᵐ y ∂volume.restrict (Cub m), y ∈ U → f y = l y := by
  have hk : IsCompact (Cub m) := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (Cub m)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have hi : Integrable ((Cub m).indicator l) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr ((Lp.memLp l).integrable (by norm_num))
  obtain ⟨U,hU,ho,h0⟩ := mem_nhds_iff.mp (eventually_iff.mp he)
  obtain ⟨f,hf,he'⟩ := smooth_rep_of_cumulative ho hi g hg (fun _ h => hU h)
  refine ⟨f,hf,U,ho.mem_nhds h0,?_⟩
  filter_upwards [ae_restrict_of_ae he',ae_restrict_mem hk.measurableSet] with y hy hb
  intro hu
  exact (hy hu).trans (indicator_of_mem hb _)

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def SmoothGerm (a : (Fin m → ℝ) → F) : Prop :=
  ∃ f : (Fin m → ℝ) → F, ContDiff ℝ ∞ f ∧
    ∃ U : Set (Fin m → ℝ), U ∈ 𝓝 0 ∧ ∀ᵐ y ∂volume.restrict (Cub m), y ∈ U → f y = a y

lemma SmoothGerm.complex {a : (Fin m → ℝ) → ℂ}
    (hr : SmoothGerm (fun y => (a y).re)) (hi : SmoothGerm (fun y => (a y).im)) :
    SmoothGerm a := by
  obtain ⟨f,hf,U,hU,he⟩ := hr
  obtain ⟨g,hg,V,hV,he'⟩ := hi
  refine ⟨fun y => (f y : ℂ) + Complex.I * (g y : ℂ),?_,U ∩ V,inter_mem hU hV,?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp hf).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg))
  filter_upwards [he,he'] with y hy hy'
  intro h
  rw [hy h.1,hy' h.2,mul_comm,Complex.re_add_im]

lemma SmoothGerm.forms {e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d}
    {a : (Fin m → ℝ) → Fibre (HChartSpace d) 2}
    (hf : ∀ i, SmoothGerm (fun y => a y (dirs e i))) : SmoothGerm a := by
  obtain ⟨Q,hQ⟩ := assemble_forms e
  unfold SmoothGerm at hf
  choose f hs U hU he using hf
  refine ⟨fun y => Q (fun i => f i y), Q.contDiff.comp (contDiff_pi.mpr hs),
    ⋂ i, U i, iInter_mem.mpr hU,?_⟩
  have hv : ∀ᵐ y ∂volume.restrict (Cub m), ∀ i, y ∈ U i → f i y = a y (dirs e i) :=
    eventually_all.mpr he
  filter_upwards [hv] with y hy
  intro hm
  exact (congrArg Q (funext (fun i => hy i (mem_iInter.mp hm i)))).trans (hQ (a y))

lemma smaller_Lp {B : Type} [MeasurableSpace B] {μ : Measure B} {K S : Set B}
    (hs : S ⊆ K) :
    ∃ P : Lp F 2 (μ.restrict K) →L[ℝ] Lp F 2 (μ.restrict S),
      ∀ f, P f =ᵐ[μ.restrict S] f := by
  have hm : μ.restrict S ≤ (1:ENNReal) • μ.restrict K := by
    rw [one_smul]
    exact Measure.restrict_mono hs le_rfl
  exact ⟨Lp.LpToLpOfMeasureLeSMul (by simp) hm, Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hm⟩

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

theorem Model.affine_shrink (M : Model d X k H) (h : H) (c : Data d X) (x : HChartSpace d)
    (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (hs : (fun y => x + e y) '' Metric.closedBall 0 2 ⊆ c.U)
    (R : H →L[ℝ] Lp (Fibre (HChartSpace d) k) 2 (volume.restrict (affine x e '' Cub m)))
    (hR : ∀ α, R (M.A α) =ᵐ[volume.restrict (affine x e '' Cub m)] restriction c α)
    (hg : SmoothGerm (fun y => R h (x + e y))) :
    ∃ (K : Set (HChartSpace d)) (f : AmbientForm (HChartSpace d) k)
      (L : H →L[ℝ] Lp (Fibre (HChartSpace d) k) 2 (volume.restrict K)),
    IsCompact K ∧ K ⊆ c.U ∧ x ∈ interior K ∧
      (∀ α : smoothForms n k, L (M.A α) =ᵐ[volume.restrict K] restriction c α) ∧
      (∀ y ∈ interior K, ContDiffAt ℝ ∞ f y) ∧ (L h =ᵐ[volume.restrict K] f) := by
  obtain ⟨f,hf,U,hU,he⟩ := hg
  have hi : Cub m ∈ 𝓝 (0 : Fin m → ℝ) := by
    rw [cube_ball]
    exact Metric.closedBall_mem_nhds _ zero_lt_one
  obtain ⟨t,ht,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hi hU)
  let B := Metric.closedBall (0 : Fin m → ℝ) t
  have hB : B ⊆ Cub m := fun _ hy => (hb hy).1
  let T := affine x e
  let S := T '' B
  have hS : S ⊆ T '' Cub m := image_mono hB
  obtain ⟨P,hP⟩ := smaller_Lp (μ := volume) (F := Fibre (HChartSpace d) k) hS
  let g := f ∘ T.symm
  have hsm : ContDiff ℝ ∞ g :=
    hf.comp (show ContDiff ℝ ∞ T.symm from e.symm.contDiff.comp ((contDiff_const (c := -x)).add contDiff_id))
  refine ⟨S,g,P.comp R,(isCompact_closedBall _ _).image T.continuous,
    hS.trans (affine_subset hs),?_,?_,fun _ _ => hsm.contDiffAt,?_⟩
  · have hu : S ∈ 𝓝 (T 0) :=
      T.isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds _ ht)
    rw [show T 0 = x by rw [show T = affine x e from rfl,affine_apply,map_zero,add_zero]] at hu
    exact mem_interior_iff_mem_nhds.mpr hu
  · intro α
    exact (hP (R (M.A α))).trans (ae_restrict_of_ae_restrict_of_subset hS (hR α))
  refine (hP (R h)).trans ?_
  refine (affine_ae x e B (fun z => R h z = g z)).mp ?_
  filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : Fin m → ℝ) t).measurableSet,
    ae_restrict_of_ae_restrict_of_subset hB he] with y hy hy'
  change R h (x + e y) = f (T.symm (T y))
  rw [T.symm_apply_apply]
  exact (hy' (hb hy).2).symm

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem recover_local (M : Model d X 2 H) (h : H) (c : Data d X)
    (x : HChartSpace d) {m : ℕ} (e : (Fin m → ℝ) ≃L[ℝ] HChartSpace d)
    (hs : (fun y => x + e y) '' Metric.closedBall 0 2 ⊆ c.U)
    (hr : ∀ (i : Fin 2 ↪ Fin m) (r : ℂ →L[ℝ] ℝ),
      ∃ L : H →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (-1) (1:Fin m → ℝ))),
        (∀ α : smoothForms n 2, L (M.A α) =ᵐ[volume.restrict (Icc (-1) (1:Fin m → ℝ))]
          fun y => r (restriction c α (x + e y) (fun j => e (Pi.single (i j) 1)))) ∧
        ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
          ∀ᶠ t in 𝓝 0, g t = ∫ y in Iic t, (Icc (-1) 1).indicator (L h) y) :
    ∃ (K : Set (HChartSpace d)) (f : AmbientForm (HChartSpace d) 2)
      (L : H →L[ℝ] Lp (Fibre (HChartSpace d) 2) 2 (volume.restrict K)),
    IsCompact K ∧ K ⊆ c.U ∧ x ∈ interior K ∧
      (∀ α : smoothForms n 2, L (M.A α) =ᵐ[volume.restrict K] restriction c α) ∧
      (∀ y ∈ interior K, ContDiffAt ℝ ∞ f y) ∧ (L h =ᵐ[volume.restrict K] f) := by
  have hk : IsCompact (affine x e '' Cub m) :=
    IsCompact.image isCompact_Icc (affine x e).continuous
  obtain ⟨R,hR⟩ := M.read hk (affine_subset hs) (ContinuousLinearMap.id ℝ (Fibre (HChartSpace d) 2))
  refine M.affine_shrink h c x e hs R hR (SmoothGerm.forms (e := e) ?_)
  intro i
  have hu (r : ℂ →L[ℝ] ℝ) : SmoothGerm (fun y => r (R h (x + e y) (dirs e i))) := by
    let p := r.comp (ContinuousAlternatingMap.apply ℝ (HChartSpace d) ℂ (dirs e i))
    obtain ⟨L,hl,g,hg,he⟩ := hr i r
    obtain ⟨S,hS,hS'⟩ := M.affine_comparison c x e R hR p
    have eq : L h = S h := by
      refine M.dense.induction_on h (p := fun u => L u = S u)
        (isClosed_eq L.continuous S.continuous) ?_
      intro α
      exact Lp.ext ((hl α).trans (hS α).symm)
    obtain ⟨f,hf,U,hU,he'⟩ := recover_scalar (l := L h) hg he
    rw [eq] at he'
    refine ⟨f,hf,U,hU,?_⟩
    filter_upwards [he',hS' h] with y hy hy'
    exact fun hyu => (hy hyu).trans hy'
  exact SmoothGerm.complex (hu Complex.reCLM) (hu Complex.imCLM)

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

def embedForm (q : ℝ →L[ℝ] ℂ) : RFibre E k →L[ℝ] Fibre E k := by
  have := alternating_finite (E := E) (F := ℝ) k
  exact LinearMap.toContinuousLinearMap {
    toFun := fun a => q.compContinuousAlternatingMap a
    map_add' := fun a b => ContinuousAlternatingMap.ext fun v => map_add q (a v) (b v)
    map_smul' := fun t a => ContinuousAlternatingMap.ext fun v => map_smul q t (a v) }

lemma embedForm_apply (q : ℝ →L[ℝ] ℂ) (a : RFibre E k) (v : Fin k → E) :
    embedForm q a v = q (a v) := rfl

theorem embedForm_d (q : ℝ →L[ℝ] ℂ) {y : E} {ξ : RForm E k} (hξ : DifferentiableAt ℝ ξ y) :
    extDeriv (fun z => embedForm q (ξ z)) y = embedForm q (extDeriv ξ y) := by
  have h : fderiv ℝ (fun z => embedForm q (ξ z)) y =
      (embedForm q).comp (fderiv ℝ ξ y) :=
    ((embedForm q).hasFDerivAt.comp y hξ.hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [extDeriv,h,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply,embedForm_apply,map_sum,map_zsmul]

lemma embedForm_pair (r : ℂ →L[ℝ] ℝ) (hr : r = Complex.reCLM ∨ r = Complex.imCLM) :
    ∃ q : ℝ →L[ℝ] ℂ, ∀ (c : Data d X) (u : HChartSpace d)
      (a : Fibre (HChartSpace d) 2) (v : RFibre (HChartSpace d) 2),
    fibrePair (base d) (fsMetric c u) a (embedForm q v) =
      formMass (base d) (fsMetric c u) (partL r a) v := by
  have h (q : ℝ →L[ℝ] ℂ) (s : ℂ →L[ℝ] ℝ) (v : RFibre (HChartSpace d) 2)
      (z : Fin 2 → HChartSpace d) : partL s (embedForm q v) z = s (q (v z)) := rfl
  rcases hr with rfl | rfl
  · refine ⟨Complex.ofRealCLM,?_⟩
    intro c u a v
    simp [fibrePair,formMass,h]
  · refine ⟨Complex.I • Complex.ofRealCLM,?_⟩
    intro c u a v
    simp [fibrePair,formMass,h]

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev V (d : ℕ) := HChartSpace d

def J (d : ℕ) : V d →L[ℝ] V d := Complex.I • ContinuousLinearMap.id ℝ _

lemma JJ (v : V d) : J d (J d v) = -v := by
  change Complex.I • Complex.I • v = -v
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

lemma holomorphic_at {f : V d → V d} {u : V d} (hf : DifferentiableAt ℝ f u)
    (hi : ∀ v, fderiv ℝ f u (J d v) = J d (fderiv ℝ f u v)) : DifferentiableAt ℂ f u := by
  let T := fderiv ℝ f u
  let S : V d →L[ℂ] V d := {
    toFun := T
    map_add' := map_add T
    map_smul' := by
      intro z v
      have hv : T (Complex.I • v) = Complex.I • T v := hi v
      change T (z • v) = z • T v
      conv => lhs; rw [← Complex.re_add_im z]
      conv => rhs; rw [← Complex.re_add_im z]
      rw [add_smul,add_smul,mul_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
        Complex.coe_smul,Complex.coe_smul,map_add,map_smul,map_smul,hv]
    cont := T.continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hf).mpr ⟨S,rfl⟩

theorem rechart (R : Tube X) (c : Data d X) (T : Change (V d)) (hu : 0 ∈ T.e.source)
    (hs : MapsTo T.e T.e.source c.U)
    (hi : ∀ x ∈ T.e.source, ∀ v, fderiv ℝ T.e x (J d v) = J d (fderiv ℝ T.e x v)) :
    ∃ b : Data d X, b.U = T.e.source ∧ b.geom = c.geom ∘ T.e := by
  let D := c.V ∩ interior (R.coord c ⁻¹' T.e.target)
  have hD : IsOpen D := c.openV.inter isOpen_interior
  have hcoord (p) (hp : p ∈ X ∩ D) : c.coord p ∈ T.e.target := by
    have h : R.coord c p ∈ T.e.target :=
      show p ∈ R.coord c ⁻¹' T.e.target from interior_subset hp.2.2
    rwa [Tube.coord,Function.comp_apply,R.fixed _ hp.1] at h
  have hinto (x) (hx : x ∈ T.e.source) : c.geom (T.e x) ∈ X ∩ D := by
    have hh := c.geom_mem (hs hx)
    refine ⟨hh.1,hh.2,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hn : R.coord c (c.geom (T.e x)) ∈ T.e.target := by
      rw [R.coord_geom c (hs hx)]
      exact T.e.map_source hx
    exact (R.coord_diff c (R.patch_mem c hh)).continuousAt (T.e.open_target.mem_nhds hn)
  let p : X := ⟨c.geom (T.e 0),(hinto 0 hu).1⟩
  have hz : HolLiftInto X T.e.source (c.z ∘ T.e) := by
    refine ⟨T.e.open_source,c.lift.2.1.comp ?_ hs,fun x hx => c.lift.2.2 _ (hs hx)⟩
    exact fun x hx => (holomorphic_at ((T.smooth x hx).differentiableAt (by simp)) (hi x hx)).differentiableWithinAt

  have him : (c.geom ∘ T.e) '' T.e.source = X ∩ D := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr hinto
    intro y hy
    have h := hcoord y hy
    exact ⟨T.e.symm (c.coord y),T.e.map_target h,by
      rw [Function.comp_apply,T.e.right_inv h]
      exact (c.section_on ⟨hy.1,hy.2.1⟩).2⟩
  have hcont : ContinuousOn (T.e.symm ∘ c.coord) (X ∩ D) :=
    T.e.continuousOn_symm.comp (c.continuousCoord.mono fun _ h => ⟨h.1,h.2.1⟩)
      (fun _ h => hcoord _ h)
  have hinj (x) (hx : x ∈ T.e.source) : Function.Injective (fderiv ℝ (c.geom ∘ T.e) x) := by
    rw [fderiv_comp _ ((geom_at c (hs hx)).differentiableAt (by simp))
      ((T.smooth x hx).differentiableAt (by simp))]
    apply Function.Injective.comp (c.injective _ (hs hx))
    exact ((fderiv ℝ T.e x).toContinuousLinearEquivOfDetNeZero (T.det x hx)).injective
  have hleft (x) (hx : x ∈ T.e.source) : T.e.symm (c.coord (c.geom (T.e x))) = x := by
    rw [show c.coord (c.geom (T.e x)) = T.e x from c.left _ (hs hx),T.e.left_inv hx]
  exact ⟨⟨p,_,_,_,_,hz,hD,(hinto _ hu).2,him,hcont,hleft,hinj⟩,rfl,rfl⟩

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Stationary (c : Data d X) (u : V d) : Prop :=
  ∀ v w, HasFDerivAt (fun y => fsMetric c y v w) (0 : V d →L[ℝ] ℝ) u

open scoped Matrix.Norms.Operator in
lemma mat_derivative {f : V d → HSpace n} {u : V d}
    (hf : DifferentiableAt ℝ f u) (v : V d) :
    fderiv ℝ (fun x => FS.mat (f x)) u v = FS.mat (fderiv ℝ f u v) := by
  let B : HSpace n →L[ℝ] FS.Mat n := LinearMap.toContinuousLinearMap {
    toFun := FS.mat
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact DFunLike.congr_fun (B.hasFDerivAt.comp u hf.hasFDerivAt).fderiv v

open scoped Matrix.Norms.Operator in
theorem normal_chart_at (R : Tube X) (c : Data d X) {x : V d} (hx : x ∈ c.U) :
    ∃ (φ : V d → V d) (b : Data d X),
      ContDiff ℝ ∞ φ ∧ φ 0 = x ∧ fderiv ℝ φ 0 = ContinuousLinearMap.id ℝ (V d) ∧
      (∀ y v, fderiv ℝ φ y (J d v) = J d (fderiv ℝ φ y v)) ∧
      0 ∈ b.U ∧ b.geom = c.geom ∘ φ ∧ Stationary b 0 ∧
      MapsTo φ b.U c.U := by
  obtain ⟨φ,hφ,hxφ,hd,hi,hs⟩ := FS.normal_lift c.lift hx (c.injective x hx)
  have hp : (0 : V d) ∈ φ ⁻¹' c.U := by rw [mem_preimage,hxφ]; exact hx
  have hdet : (fderiv ℝ φ 0).det ≠ 0 := by rw [hd]; simp [ContinuousLinearMap.det]

  obtain ⟨T,h0,hT,ht⟩ := local_change (c.lift.1.preimage hφ.continuous) hp
    (fun _ _ => hφ.contDiffAt) hdet
  obtain ⟨b,hb,he⟩ := rechart R c T h0 (by rw [ht]; exact hT)
    (by rw [ht]; exact fun x _ => hi x)
  rw [ht] at he
  rw [← hb] at h0 hT
  refine ⟨φ,b,hφ,hxφ,hd,hi,h0,he,?_,hT⟩
  intro v w
  refine (hs v w).congr_of_eventuallyEq ?_
  filter_upwards [b.lift.1.mem_nhds h0] with y hy
  have hh (a : V d) : fderiv ℝ ((fun z => FS.mat (projPt (c.z z))) ∘ φ) y a =
      FS.mat (fderiv ℝ b.geom y a) := by
    rw [← mat_derivative ((geom_at b hy).differentiableAt (by simp)),he]
    rfl
  rw [fsMetric_apply,hh,hh]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FrameI (d : ℕ) := Fin (Module.finrank ℝ (V d))
abbrev Component (r : ℂ →L[ℝ] ℝ) : Prop := r = Complex.reCLM ∨ r = Complex.imCLM

lemma deriv_outside {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : RForm E k} {x : E} (h : x ∉ tsupport ξ) : extDeriv ξ x = 0 := by
  have hh : ξ =ᶠ[𝓝 x] (0 : RForm E k) := notMem_tsupport_iff_eventuallyEq.mp h
  rw [hh.extDeriv_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv (fun _ : E => (0 : RFibre E k)) x v = 0
  rw [extDeriv_apply (differentiableAt_const (0 : RFibre E k))]
  simp

lemma scalar_gap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {A : RForm E k} {x : E} (h : x ∉ tsupport f) :
    extDeriv (fun y => f y • A y) x = 0 :=
  deriv_outside (fun h' => h (tsupport_smul_subset_left f A h'))

variable {c : Data d X} {β : AmbientForm (HSpace n) 2} {r : ℂ →L[ℝ] ℝ}

theorem centre_zero (hβ : Closed d X β) (hc : Critical d X β) (hr : Component r)
    {x : V d} (hx : x ∈ c.U) (hs : Stationary c x)
    (e : FrameI d → V d) (he : ∀ z, ∑ i, fsMetric c x (e i) z • e i = z)
    (ho : ∀ i j, fsMetric c x (e i) (e j) = if i = j then 1 else 0)
    (w : V d) :
    ∑ i, fderiv ℝ (realChart c r β) x (e i) ![e i,w] = 0 := by
  have h := geometric_coclosed (k := 1) (μ := volume) (g := fsMetric c) e c.lift.1 hx he ho hs
    (fsMetric_inv c hx) (fun _ hy => fsMetric_smooth c hy)
    (a := realChart c r β) (fun _ hy => realChart_smooth c r (contDiff_infty.mpr hβ.1) hy)
  apply h _ ![w]
  intro ξ hξ hss hu
  obtain ⟨C,_,hC⟩ := formMass_rebase (base d) (fsMetric c x) e he ho
  have hy := congrArg (C * ·) (hc c r hr ξ hξ hss hu)
  rw [← integral_const_mul,mul_zero] at hy
  refine Eq.trans ?_ hy
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hm : y ∈ c.U
  · exact hC _ (fsMetric_inv c hm) _ _ _
  have hz := deriv_outside (ξ := ξ) (x := y) (fun h => hm (hu h))
  simp [hz,formMass]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace

lemma chartPair_off {c : Data d X} {K : Set (HChartSpace d)} (R : Tube X)
    (β η : smoothForms n k) {ζ : AmbientForm (HChartSpace d) k}
    (hl : Lifted c ζ η.val) (ho : ∀ x ∉ K, ζ x = 0) (b : Data d X) (u : HChartSpace d)
    (hu : u ∈ b.U) (ha : b.geom u ∉ c.geom '' K) :
    chartPair β.val η.val b u = 0 := by
  have hz (z : Data d X) (v) (he : chartForm z η.val v = 0) :
      chartPair β.val η.val z v = 0 := by
    simp [chartPair,he,fibrePair,formMass]
  by_cases h : b.geom u ∈ c.V
  · have hm : u ∈ overlap b c := ⟨hu,h⟩
    have ht : switchTo R b c u ∉ K := fun hk =>
      ha ⟨_,hk,(overlap_spec R b c hm).2⟩
    rw [(chartPair_valid β η).switch R b c u hm,hz c (switchTo R b c u)
      ((hl.2.2 _ (overlap_spec R b c hm).1).trans (ho _ ht)),mul_zero]
  apply hz
  have he : η.val (b.geom u) = 0 := (hl.2.1 _ h).self_of_nhds
  ext1 v
  rw [chartForm,he]
  rfl

theorem Model.critical {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Model d X 2 H) (β : smoothForms n 2)
    (h : ∀ η : smoothForms n 2, Vanishes X η.val → ⟪M.A η,M.A β⟫ = 0) :
    Critical d X β.val := by
  intro c r hr ξ hξ hs hu
  obtain ⟨q,hq⟩ := embedForm_pair (X := X) (d := d) r hr
  let χ := fun z => embedForm q (ξ z)
  obtain ⟨θ,hl⟩ := lift_compact M.R hs hu (η := χ)
    (fun _ _ => (embedForm (k := 1) (E := HChartSpace d) q).contDiff.contDiffAt.comp _ hξ.contDiffAt) (by
      intro y hy
      have h0 : ξ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
      unfold χ
      rw [h0,map_zero])
  let η : smoothForms n 2 := ⟨extDeriv θ,hl.derive.1⟩
  have hd (x) : extDeriv χ x = embedForm q (extDeriv ξ x) :=
    embedForm_d q (hξ.differentiable (by simp) x)
  have ho (x) (hx : x ∉ tsupport ξ) : extDeriv χ x = 0 := by
    rw [hd,Harmonic.deriv_outside hx,map_zero]
  have hv : Vanishes X η.val :=
    vanishes_of_exact M.hX ⟨θ,hl.1,fun _ _ _ _ _ _ => rfl⟩
  have he := h η hv
  rw [M.inner,energy_symm,energy,integralD_localize M.R M.w (chartPair_valid β η)
    hs hu (chartPair_off M.R β η hl.derive ho)] at he
  refine Eq.trans ?_ he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ξ)
    (f := fun y => formMass (base d) (fsMetric c y) (realChart c r β.val y) (extDeriv ξ y))
    (fun y hy => by simp [Harmonic.deriv_outside hy,formMass])]
  refine setIntegral_congr_fun (isClosed_tsupport ξ).measurableSet fun y hy => ?_
  have hh : chartForm c η.val y = embedForm q (extDeriv ξ y) :=
    (hl.derive.2.2 y (hu hy)).trans (hd y)
  rw [chartPair,hh,hq]
  rfl

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def weightForm (W : Window d X) (α : smoothForms n k) : smoothForms n k :=
  ⟨fun x => W.w x • α.val x,W.smooth.smul (smooth_forms α)⟩

def winForm (W : Window d X) (f : AmbientForm (HChartSpace d) k) :=
  W.c.U.indicator (fun x => W.w (W.c.geom x) • f x)

lemma winForm_off (W : Window d X) (f : AmbientForm (HChartSpace d) k)
    (x) (hx : x ∉ W.compactSet) : winForm W f x = 0 := by
  by_cases h : x ∈ W.c.U
  · rw [winForm,indicator_of_mem h,W.off _ (mt (W.enter h) hx)]
    ext1 v
    simp
  exact indicator_of_notMem h _

lemma winForm_lift (R : Tube X) (hX : SmoothProj n d X) (W : Window d X)
    {f : AmbientForm (HChartSpace d) k} (hf : ∀ y ∈ W.compactSet, ContDiffAt ℝ ∞ f y) :
    ∃ β : smoothForms n k, Lifted W.c (winForm W f) β.val := by
  have hk := W.compact_chart hX
  have h (u) (hu : u ∈ W.c.U) : ContDiffAt ℝ ∞ (winForm W f) u := by
    by_cases h0 : u ∈ W.compactSet
    · have hd := (W.smooth.contDiffAt.comp u (geom_at W.c hu)).smul (hf u h0)
      exact hd.congr_of_eventuallyEq
        ((W.c.lift.1.eventually_mem hu).mono fun _ hy => indicator_of_mem hy _)
    apply (contDiffAt_const (c := (0 : Fibre (HChartSpace d) k))).congr_of_eventuallyEq
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h0] with y hy
    exact winForm_off W f y hy
  obtain ⟨β,hβ⟩ := lift_compact R hk W.inside h (winForm_off W f)
  exact ⟨⟨β,hβ.1⟩,hβ⟩

lemma weighted_residue (W : Window d X) (α : smoothForms n k)
    {f : AmbientForm (HChartSpace d) k} {β : smoothForms n k}
    (hβ : Lifted W.c (winForm W f) β.val) :
    Lifted W.c (winForm W (restriction W.c α - f)) (weightForm W α - β).val := by
  refine ⟨smooth_forms (weightForm W α - β),?_,?_⟩
  · intro x hx
    have ho : x ∉ W.K := fun h => hx (W.sub h)
    filter_upwards [W.compact.isClosed.isOpen_compl.mem_nhds ho,hβ.2.1 _ hx] with y hy h
    change β.val y = 0 at h
    change W.w y • α.val y - β.val y = 0
    rw [W.off _ hy,h,sub_zero]
    ext1 v
    simp
  intro u hu
  change W.w (W.c.geom u) • restriction W.c α u - chartForm W.c β.val u = _
  rw [hβ.2.2 _ hu,winForm,winForm,indicator_of_mem hu,indicator_of_mem hu,
    Pi.sub_apply,smul_sub]

theorem energy_residue (M : Model d X k H) (W : Window d X) (α : smoothForms n k)
    {f : AmbientForm (HChartSpace d) k} {β : smoothForms n k}
    (hβ : Lifted W.c (winForm W f) β.val) :
    ‖M.A (weightForm W α - β)‖^2 =
      ∫ x in W.compactSet, chartPair (weightForm W α - β).val (weightForm W α - β).val W.c x := by
  rw [← real_inner_self_eq_norm_sq,M.inner]
  exact integralD_localize M.R M.w (chartPair_valid _ _) (W.compact_chart M.hX)
    W.inside (chartPair_off M.R _ _ (weighted_residue W α hβ) (winForm_off W _))

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_l2_bound {B F : Type} [MeasurableSpace B] [NormedAddCommGroup F]
    {μ : Measure B} {S K : Set B} (hs : S ⊆ K)
    {g : B → ℝ} (hg : IntegrableOn g S μ) {C : ℝ} (hc : 0 ≤ C)
    (z : Lp F 2 (μ.restrict K))
    (he : ∀ᵐ y ∂μ.restrict S, g y ≤ C * ‖z y‖^2) :
    (∫ y in S, g y ∂μ) ≤ C * ‖z‖^2 := by
  have hi := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp
    (Lp.memLp z)).const_mul C
  have hm : μ.restrict S ≤ μ.restrict K := Measure.restrict_mono hs le_rfl
  have h := integral_mono_measure hm (Eventually.of_forall (fun x => mul_nonneg hc
    (sq_nonneg ‖z x‖))) hi
  have h2 := l2_sq (Lp.memLp z)
  rw [Lp.toLp_coeFn] at h2
  rw [h2,← integral_const_mul]
  exact (integral_mono_ae hg (hi.mono_measure hm) he).trans h

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Model.OnWindow (M : Model d X k H) (h : H) (W : Window d X) : Prop :=
  ∃ (K : Set (HChartSpace d)) (f : AmbientForm (HChartSpace d) k)
    (L : H →L[ℝ] Lp (Fibre (HChartSpace d) k) 2 (volume.restrict K)),
    W.compactSet ⊆ K ∧ (∀ α : smoothForms n k, L (M.A α) =ᵐ[volume.restrict K] restriction W.c α) ∧
    (∀ y ∈ W.compactSet, ContDiffAt ℝ ∞ f y) ∧ (L h =ᵐ[volume.restrict K] f)

lemma winForm_bound (hX : SmoothProj n d X) (W : Window d X) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : HChartSpace d), y ∈ W.compactSet →
      ∀ (f : AmbientForm (HChartSpace d) k),
      fibrePair (base d) (fsMetric W.c y) (winForm W f y) (winForm W f y) ≤ C * ‖f y‖^2 := by
  obtain ⟨B,hB⟩ := W.compact.exists_bound_of_continuousOn W.smooth.continuous.continuousOn
  obtain ⟨C,hC,hc⟩ := chart_quadratic k (W.compact_chart hX) W.inside
  refine ⟨C * B^2,mul_nonneg hC.le (sq_nonneg _),?_⟩
  intro y hy f
  have ht : W.c.geom y ∈ W.K := by
    obtain ⟨p,⟨hp,hp'⟩,rfl⟩ := hy
    rw [(W.c.section_on ⟨hp,W.sub hp'⟩).2]
    exact hp'
  refine (hc y hy _).2.trans ?_
  rw [winForm,indicator_of_mem (W.inside hy),norm_smul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hB _ ht) 2) (sq_nonneg _)) hC.le

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Model.window_limit (M : Model d X k H) {h : H} {W : Window d X}
    (hs : M.OnWindow h W) (a : ℕ → smoothForms n k)
    (ha : Tendsto (fun i => M.A (a i)) atTop (𝓝 h)) :
    ∃ β : smoothForms n k,
      Tendsto (fun i => M.A (weightForm W (a i))) atTop (𝓝 (M.A β)) := by
  obtain ⟨K,f,L,hK,hL,hf,hl⟩ := hs
  obtain ⟨β,hβ⟩ := winForm_lift M.R M.hX W hf
  obtain ⟨C,hC,hc⟩ := winForm_bound M.hX W k
  have he (α : smoothForms n k) : ‖M.A (weightForm W α) - M.A β‖^2 ≤
      C * ‖L (M.A α) - L h‖^2 := by
    let γ := weightForm W α - β
    rw [← map_sub,energy_residue M W α hβ]
    have hg : ContinuousOn (chartPair γ.val γ.val W.c) W.compactSet :=
      fun _ hy => ((chartPair_valid γ γ).smooth _ _ (W.inside hy)).continuousAt.continuousWithinAt
    apply local_l2_bound hK (hg.integrableOn_compact (W.compact_chart M.hX)) hC
    have hh : (L (M.A α) - L h : Lp _ 2 (volume.restrict K)) =ᵐ[volume.restrict K]
        (restriction W.c α - f) := by
      filter_upwards [Lp.coeFn_sub (L (M.A α)) (L h),hL α,hl] with x hx hx1 hx2
      simp only [hx,Pi.sub_apply,hx1,hx2]
    filter_upwards [ae_restrict_mem (W.compact_chart M.hX).measurableSet,
      ae_restrict_of_ae_restrict_of_subset hK hh] with y hy hq
    have he' : chartForm W.c γ.val y = winForm W (restriction W.c α - f) y :=
      (weighted_residue W α hβ).2.2 _ (W.inside hy)
    change chartPair γ.val γ.val W.c y ≤ _
    rw [hq,chartPair,he']
    exact hc y hy _
  refine ⟨β,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht := (((L.continuous.continuousAt.tendsto.comp ha).sub
    (tendsto_const_nhds (x := L h))).norm.pow 2).const_mul C
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
  have hu := ht.sqrt
  rw [Real.sqrt_zero] at hu
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hu
  intro i
  exact Real.le_sqrt_of_sq_le (he (a i))

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Model.cover (M : Model d X k H) (h : H) (hs : M.LocalSmooth h) :
    ∃ w : Windows d X, ∀ i, M.OnWindow h (w.W i) := by
  let P := fun C : Set (HSpace n) => ∃ (c : Data d X) (hc : C ⊆ c.V),
    ∀ (hb : IsCompact C) (ρ : HSpace n → ℝ) (hρ : ContDiff ℝ ∞ ρ) (ho : ∀ x ∉ C, ρ x = 0),
      M.OnWindow h ⟨c,C,ρ,hb,hc,hρ,ho⟩
  have hp (x : HSpace n) (hx : x ∈ X) : ∃ r : ℝ, 0 < r ∧ P (Metric.closedBall x r) := by
    obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center M.hX ⟨x,hx⟩
    have hv : x ∈ c.V := by
      have ht := c.base_mem
      rw [hc] at ht
      exact ht
    obtain ⟨K,f,L,_,_,hi,hL,hf,hl⟩ := hs c _ (c.section_on ⟨hx,hv⟩).1
    have h0 : M.R.coord c x ∈ interior K := by
      rw [Tube.coord,Function.comp_apply,M.R.fixed _ hx]
      exact hi
    have hn := (M.R.coord_diff c (M.R.patch_mem c ⟨hx,hv⟩)).continuousAt
      (isOpen_interior.mem_nhds h0)
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (c.openV.mem_nhds hv) hn)
    refine ⟨r,hr,c,fun _ h => (hb h).1,?_⟩
    intro hC ρ hρ ho
    have Hsub : c.coord '' (X ∩ Metric.closedBall x r) ⊆ interior K := by
      rintro _ ⟨u,⟨hu,ht⟩,rfl⟩
      have he : M.R.coord c u ∈ interior K := (hb ht).2
      rw [Tube.coord,Function.comp_apply,M.R.fixed _ hu] at he
      exact he
    exact ⟨K,f,L,Hsub.trans interior_subset,hL,fun _ h => hf _ (Hsub h),hl⟩
  obtain ⟨N,K,ρ,hk,hρ,ho,ht⟩ := SmoothAS.partition
    (W863ProjectiveCompact.smoothProj_compact M.hX) P hp
  choose c hc hW using (fun i => (hk i).2)
  exact ⟨⟨N,fun i => ⟨c i,K i,ρ i,(hk i).1,hc i,hρ i,ho i⟩,ht⟩,
    fun i => hW i (hk i).1 (ρ i) (hρ i) (ho i)⟩

lemma Model.sum_weights (M : Model d X k H) (w : Windows d X) (α : smoothForms n k) :
    ∑ i, M.A (weightForm (w.W i) α) = M.A α := by
  rw [← map_sum]
  apply M.ext
  intro c u hu
  rw [map_sum,Finset.sum_apply]
  change ∑ i, (fun j => restriction c (weightForm (w.W j) α) u) i = restriction c α u
  have he (i) : restriction c (weightForm (w.W i) α) u =
      (w.W i).w (c.geom u) • restriction c α u := rfl
  simp only [he,← Finset.sum_smul,(w.total _ (c.geom_mem hu).1).self_of_nhds,one_smul]

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Model.glue (M : Model d X k H) (h : H) (hs : M.LocalSmooth h) :
    ∃ β : smoothForms n k, M.A β = h := by
  obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp (M.dense h)
  choose a ha using (fun i => show ∃ α, M.A α = b i from hb i)
  have hu : Tendsto (fun i => M.A (a i)) atTop (𝓝 h) := ht.congr'
    (Eventually.of_forall fun i => (ha i).symm)
  obtain ⟨w,hw⟩ := M.cover h hs
  choose β hβ using (fun j => M.window_limit (hw j) a hu)
  have he := tendsto_finsetSum Finset.univ (fun j _ => hβ j)
  simp_rw [M.sum_weights w] at he
  exact ⟨∑ j, β j,(map_sum M.A β _).trans (tendsto_nhds_unique he hu)⟩

theorem Model.limits (M : Model d X k H) {a : ℕ → smoothForms n k} {β : smoothForms n k}
    (ha : Tendsto (fun i => M.A (a i)) atTop (𝓝 (M.A β))) :
    ∀ (c : Data d X) (K : Set (HChartSpace d)), IsCompact K → K ⊆ c.U →
    Tendsto (fun i => ∫ x in K, ‖chartForm c ((a i).val - β.val) x‖ ^ 2) atTop (𝓝 0) := by
  intro c K hk hs
  obtain ⟨C,_,hc⟩ := M.bound hk hs
  have ht := ((ha.sub (tendsto_const_nhds (x := M.A β))).norm.pow 2).const_mul C
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_ ht
  intro i
  have h := hc (a i - β)
  rw [map_sub M.A] at h
  exact h

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {η : AmbientForm (HSpace n) 2} {c : Data d X} {x : HChartSpace d}

theorem chart_closed {A : AmbientForm (HSpace n) k} (hA : Closed d X A)
    (hx : x ∈ c.U) : chartForm c (extDeriv A) x = 0 :=
  ContinuousAlternatingMap.ext (fun v => hA.2 _ _ c.lift x hx v)

lemma closed_of_vanishes (hX : SmoothProj n d X) (h : ContDiff ℝ ∞ η)
    (hv : Vanishes X η) : Closed d X η := by
  obtain ⟨θ,hθ,he⟩ := exact_of_vanishes hX h hv
  obtain ⟨R⟩ := has_tube hX
  refine ⟨contDiff_infty.mp h,fun _ _ hg => chart_to_lifts hX R (η := extDeriv η) ?_ hg⟩
  intro b y hy v
  have hh : chartForm b (extDeriv θ) =ᶠ[𝓝 y] chartForm b η :=
    (b.lift.1.eventually_mem hy).mono fun u hu =>
      ContinuousAlternatingMap.ext (he _ _ b.lift u hu)
  have hd := d_closed (X := X) (d := d) hθ
  rw [chart_d h hy,← hh.extDeriv_eq,← chart_d (contDiff_infty.mpr hd.1) hy,chart_closed hd hy]
  rfl

lemma d_sub_at {A B : AmbientForm E k} {z : E}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    extDeriv (A - B) z = extDeriv A z - extDeriv B z := by
  open ContinuousAlternatingMap in
  simp only [extDeriv,fderiv_sub hA hB,← alternatizeUncurryFinCLM_apply,_root_.map_sub]

theorem chart_d_diff {A B C : AmbientForm (HSpace n) k} (hA : Closed d X A)
    (hB : ContDiff ℝ ∞ B) (hC : Closed d X C) (hx : x ∈ c.U) :
    extDeriv (chartForm c (A - (B - C))) x = -chartForm c (extDeriv B) x := by
  have ha := contDiff_infty.mpr hA.1
  have hc := contDiff_infty.mpr hC.1
  have h (a b : AmbientForm (HSpace n) (k+1)) :
      chartForm c (a - b) x = chartForm c a x - chartForm c b x := rfl
  have hd (a b : AmbientForm (HSpace n) k) (a' : ContDiff ℝ ∞ a) (b' : ContDiff ℝ ∞ b) :
      chartForm c (extDeriv (a-b)) x =
        chartForm c (extDeriv a) x - chartForm c (extDeriv b) x := by
    rw [← h]
    unfold chartForm
    rw [d_sub_at (a'.differentiable (by simp) _) (b'.differentiable (by simp) _)]
    rfl
  rw [← chart_d (θ := A - (B - C)) (ha.sub (hB.sub hc)) hx,hd A (B-C) ha (hB.sub hc),hd _ _ hB hc,
    chart_closed hA hx,chart_closed hC hx,sub_zero,zero_sub]

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma chart_square (K : Set (HChartSpace d)) (hk : IsCompact K) (f : HChartSpace d → ℝ)
    (hf : ContinuousOn f K) :
    (∫ y in K, f y)^2 ≤ (volume.real K + 1) * ∫ y in K, f y ^ 2 := by
  let s := ∫ y in K, f y
  let t := volume.real K + 1
  have ht : 0 < t := by unfold t; positivity
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have h1 := hf.integrableOn_compact hk (μ := volume)
  have h2 : Integrable (fun y => f y ^ 2) (volume.restrict K) :=
    (hf.pow 2).integrableOn_compact hk (μ := volume)
  have h3 : Integrable (fun y => t^2 * f y ^ 2 - 2*t*s * f y) (volume.restrict K) :=
    (h2.const_mul (t^2)).sub (h1.const_mul (2*t*s))
  have h : 0 ≤ ∫ y in K, (t^2 * f y ^ 2 - 2*t*s * f y + s^2) := by
    refine integral_nonneg_of_ae (Eventually.of_forall fun y => ?_)
    change 0 ≤ t^2 * f y ^ 2 - 2*t*s * f y + s^2
    rw [show t ^ 2 * f y ^ 2 - 2*t*s*f y + s ^ 2 = (t*f y-s)^2 by ring]
    exact sq_nonneg _
  rw [integral_add h3 (integrable_const (s^2)),integral_sub (h2.const_mul (t^2)) (h1.const_mul (2*t*s)),
      integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at h
  have he : volume.real K = t - 1 := by dsimp only [t]; ring
  change 0 ≤ t^2 * (∫ y in K, f y ^ 2) - 2*t*s*s + volume.real K * s^2 at h
  rw [he] at h
  change s^2 ≤ t * (∫ y in K, f y ^ 2)
  apply le_of_mul_le_mul_left _ ht
  nlinarith [sq_nonneg s]

abbrev LimitChart (d : ℕ) (X : Set (HSpace n)) (a : ℕ → AmbientForm (HSpace n) k) : Prop :=
  ∀ (c : Data d X) (K : Set (HChartSpace d)), IsCompact K → K ⊆ c.U →
    Tendsto (fun p => ∫ x in K, ‖chartForm c (a p) x‖ ^ 2) atTop (𝓝 0)

variable {a : ℕ → AmbientForm (HSpace n) k} {K : Set (HChartSpace d)}
  {c : Data d X} {f : HChartSpace d → ℂ}

lemma l1_limit (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    (hk : IsCompact K) (hs : K ⊆ c.U) :
    Tendsto (fun p => ∫ x in K, ‖chartForm c (a p) x‖) atTop (𝓝 0) := by
  have h := ((hl c K hk hs).const_mul (volume.real K + 1)).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  refine squeeze_zero (fun i => integral_nonneg (fun _ => norm_nonneg _)) ?_ h
  intro i
  exact Real.le_sqrt_of_sq_le (chart_square K hk _ (fun x hx =>
    ((chartForm_smooth c (ha i) (hs hx)).continuousAt.norm).continuousWithinAt))

theorem test_limit (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    (hk : IsCompact K) (hs : K ⊆ c.U) (hf : Test K f)
    (v : Fin k → HChartSpace d) :
    Tendsto (fun i => ∫ x, f x * chartForm c (a i) x v) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.smooth.continuous.continuousOn
  let L := ContinuousAlternatingMap.apply ℝ (HChartSpace d) ℂ v
  have ht := (l1_limit ha hl hk hs).const_mul (|B| * ‖L‖)
  rw [mul_zero] at ht
  refine squeeze_zero_norm ?_ ht
  intro i
  have hh : ContinuousOn (fun x => ‖chartForm c (a i) x‖) K :=
    fun x hx => ((chartForm_smooth c (ha i) (hs hx)).continuousAt.norm).continuousWithinAt
  have hi := hh.integrableOn_compact hk (μ := volume)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun y hy => by rw [hf.off y hy,zero_mul]),← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  change ‖f x * L (chartForm c (a i) x)‖ ≤ _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul ((hB x hx).trans (le_abs_self B)) (L.le_opNorm _) (norm_nonneg _) (abs_nonneg _)

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {a : ℕ → AmbientForm (HSpace n) k} {K : Set (HChartSpace d)}
  {c : Data d X} {f : HChartSpace d → ℂ}

theorem row_limit (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    (hk : IsCompact K) (hs : K ⊆ c.U) (hf : Test K f)
    (v : Fin (k+1) → HChartSpace d) :
    Tendsto (fun i => ∫ x, derivRow f (chartForm c (a i)) v x) atTop (𝓝 0) := by
  let u (j : Fin (k+1)) := fun x => (-1 : ℂ)^j.val * fderiv ℝ f x (v j)
  have hu (j) : Test K (u j) := by
    have ht := hf.fd hk.isClosed (v j)
    exact ⟨contDiff_const.mul ht.smooth,fun y hy => by
      unfold u
      rw [show fderiv ℝ f y (v j) = 0 from ht.off _ hy,mul_zero]⟩
  have hi (i : ℕ) (j : Fin (k+1)) :
      Integrable (fun x => u j x * chartForm c (a i) x (j.removeNth v)) :=
    ((hu j).mul_on hk.isClosed (fun y hy => chart_value c (ha i) _ (hs hy))).integrable hk
  have ht := tendsto_finsetSum Finset.univ
    (fun j _ => test_limit ha hl hk hs (hu j) (j.removeNth v))
  rw [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards with i
  exact (integral_finsetSum _ (fun j _ => hi i j)).symm

theorem limit_zero_derivative (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    {β : AmbientForm (HSpace n) k} (hβ : ContDiff ℝ ∞ β)
    (he : ∀ (c : Data d X) (x : HChartSpace d), x ∈ c.U → ∀ i,
      extDeriv (chartForm c (a i)) x = -chartForm c (extDeriv β) x)
    (c : Data d X) {x : HChartSpace d} (hx : x ∈ c.U) (v : Fin (k+1) → HChartSpace d) :
    chartForm c (extDeriv β) x v = 0 := by
  have hb := contDiff_infty.mpr (d_closed (X := X) (d := d) hβ).1
  apply test_point (μ := volume) (t := fun y => chartForm c (extDeriv β) y v)
    c.lift.1 (fun _ h => (chart_value c hb v h).continuousAt.continuousWithinAt) _ hx
  intro K hk hs f hf
  refine tendsto_nhds_unique ?_ (row_limit ha hl hk hs hf v)
  apply tendsto_const_nhds.congr'
  filter_upwards with i
  rw [hf.parts hk (fun _ h => chart_smooth (hs h) (ha i)) v,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ K
  · simp only [he c y (hs hy) i,ContinuousAlternatingMap.neg_apply,mul_neg,neg_neg]
  simp [hf.off y hy]

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {a : ℕ → AmbientForm (HSpace n) k} {K : Set (HSpace n)}
  {c : Data d X} {ρ : HSpace n → ℝ} {R : Tube X} {D : SmoothAS.Field n k}

theorem piece_limit (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    (s : Slice R c K) (hp : ContDiff ℝ ∞ ρ)
    (ho : ∀ x ∉ K, ρ x = 0) (hd : Admissible d R D)
    (b : Fibre (HChartSpace d) k) (v : Fin k → HChartSpace d) :
    Tendsto (fun i => ∫ x, piece R c ρ D b x * chartForm c (a i) (R.coord c x) v) atTop
      (𝓝 0) := by
  obtain ⟨w,hw,he⟩ := s.transfer _ (s.piece_test hp ho hd b)
  apply (test_limit ha hl s.image_compact s.image_sub hw v).congr'
  filter_upwards with i
  exact he (fun u => chartForm c (a i) u v) fun _ hu => chart_value c (ha i) v (s.image_sub hu)

theorem slice_limit (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    (s : Slice R c K) (hp : ContDiff ℝ ∞ ρ)
    (ho : ∀ x ∉ K, ρ x = 0) (hd : Admissible d R D) :
    Tendsto (fun i => ∫ x, ρ x • D x ((a i) (R.r x))) atTop (𝓝 0) := by
  obtain ⟨m,v,b,hb⟩ := frame (HChartSpace d) k
  have ht := tendsto_finsetSum Finset.univ
    (fun j _ => piece_limit ha hl s hp ho hd (b j) (v j))
  rw [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards with i
  simp_rw [s.piece_sum ho hd hb (a i)]
  exact (integral_finsetSum _ (fun j _ => s.piece_product hp ho hd (b j) (v j) (ha i))).symm

theorem density_limit (hX : SmoothProj n d X)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hl : LimitChart d X a)
    (hr : ∀ y ∈ R.collar, R.Regular d y) (hd : Admissible d R D) :
    Tendsto (fun i => ∫ x, D x ((a i) (R.r x))) atTop (𝓝 0) := by
  obtain ⟨m,c,K,ρ,hs,hp,ho,ht⟩ := finite_slices hX R hr
  have hh := tendsto_finsetSum Finset.univ
    (fun j _ => slice_limit ha hl (hs j) (hp j) (ho j) hd)
  rw [Finset.sum_const_zero] at hh
  apply hh.congr'
  filter_upwards with i
  have he (x) : D x ((a i) (R.r x)) = ∑ j, ρ j x • D x ((a i) (R.r x)) := by
    by_cases hx : x ∈ R.collar
    · rw [← Finset.sum_smul,(ht x hx).self_of_nhds,one_smul]
    simp only [hd.zero _ hx,smul_zero,Finset.sum_const_zero]
  conv => rhs; rw [funext he]
  exact (integral_finsetSum _ (fun j _ => (hs j).weighted (hp j) (ho j) hd (ha i))).symm

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma density_sub (R : Tube X) (a : Chain k (HSpace n)) (A B : AmbientForm (HSpace n) k) :
    density R a (A - B) = fun x => density R a A x - density R a B x := by
  funext x
  rw [← coefficient_apply R a x (A - B),Pi.sub_apply,map_sub]
  rfl

/-- Smooth compact-chart L² limits of zero-period forms retain every period.
No trace of an arbitrary L² form on a singular chain is used. -/
theorem limit_closed_periods (hX : SmoothProj n d X) (_hd : 2 < d)
    {α β : AmbientForm (HSpace n) 2} (hα : Closed d X α) (hβ : ContDiff ℝ ∞ β)
    (η : ℕ → smoothForms n 2) (hv : ∀ p, Vanishes X (η p).val)
    (hl : ∀ (c : Data d X) (K : Set (HChartSpace d)), IsCompact K → K ⊆ c.U →
      Tendsto (fun p => ∫ x in K, ‖chartForm c ((η p).val - (β-α)) x‖ ^ 2) atTop (𝓝 0)) :
    Closed d X β ∧ ∀ a : Chain 2 (HSpace n), OK X a → period β a = period α a := by
  obtain ⟨R,hr⟩ := regular_tube hX
  let γ (p : ℕ) := (η p).val - (β-α)
  have hα' := contDiff_infty.mpr hα.1
  have hη (p) := closed_of_vanishes hX (smooth_forms (η p)) (hv p)
  have hγ (p) : ContDiff ℝ ∞ (γ p) := (smooth_forms (η p)).sub (hβ.sub hα')
  have hl' : LimitChart d X γ := hl
  have hb : Closed d X β := by
    have he (c : Data d X) (x) (hx : x ∈ c.U) (i : ℕ) :
        extDeriv (chartForm c (γ i)) x = -chartForm c (extDeriv β) x :=
      chart_d_diff (hη i) hβ hα hx
    exact ⟨contDiff_infty.mp hβ,fun _ _ hg =>
      chart_to_lifts hX R (η := extDeriv β)
        (fun c _ hx => limit_zero_derivative hγ hl' hβ he c hx) hg⟩
  refine ⟨hb,?_⟩
  intro a ha
  have ht : Tendsto (fun p => ∫ x, density R a (γ p) x) atTop (𝓝 0) :=
    density_limit hX hγ hl' hr (coefficient_admissible R hX a ha)
  have eq (p) : (∫ x, density R a (γ p) x) = period α a - period β a := by
    have hi {A} (hA : ContDiff ℝ ∞ A) := density_integrable R a A hX ha.1 ha.2.1 hA
    unfold γ
    rw [density_sub]
    change (∫ x, density R a (η p).val x - density R a (β-α) x) = _
    rw [integral_sub (hi (smooth_forms (η p))) (hi (A := β-α) (hβ.sub hα')),density_sub]
    change (∫ x, density R a (η p).val x) - (∫ x, density R a β x - density R a α x) = _
    rw [integral_sub (hi hβ) (hi hα'),density_identity R a _ hX (hη p) ha,
      density_identity R a _ hX hb ha,density_identity R a _ hX hα ha,
      hv p a ha.1 ha.2.1 ha.2.2,zero_sub,neg_sub]
  exact (sub_eq_zero.mp (tendsto_nhds_unique
    (ht.congr' (Eventually.of_forall eq)) tendsto_const_nhds).symm).symm

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Regularity : Prop :=
  ∀ {n d : ℕ} {X : Set (HSpace n)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (M : Model d X 2 H)
    (v : smoothForms n 2) (h : H), Closed d X v.val →
    h - M.A v ∈ ((nulls X).map M.A).topologicalClosure →
    h ∈ ((nulls X).map M.A).topologicalClosureᗮ → M.LocalSmooth h

theorem Model.close_periods (M : Model d X 2 H) (hd : 2 < d) (v β : smoothForms n 2)
    (hv : Closed d X v.val)
    (hc : M.A β - M.A v ∈ ((nulls X).map M.A).topologicalClosure) :
    Closed d X β.val ∧ ∀ a : Chain 2 (HSpace n), OK X a → period β.val a = period v.val a := by
  have hh : M.A β - M.A v ∈ closure (((nulls X).map M.A) : Set H) := hc
  obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp hh
  choose a ha he using (fun i => show ∃ α, α ∈ nulls X ∧ M.A α = b i from hb i)
  have hu : Tendsto (fun i => M.A (a i)) atTop (𝓝 (M.A (β-v))) := by
    rw [map_sub M.A β v]
    exact ht.congr' (Eventually.of_forall fun i => (he i).symm)
  have hlim := M.limits (a := a) (β := β-v) hu
  simp only [Submodule.coe_sub] at hlim
  exact limit_closed_periods M.hX hd (α := v.val) (β := β.val) hv (smooth_forms β) a
    (fun p => (mem_nulls _).mp (ha p)) hlim

theorem minimum_of_regular (hr : Regularity) : Minimum := by
  intro n d X hX hd α hα
  obtain ⟨H,hH,hI,hC,⟨M⟩⟩ := model_exists hX 2
  let v : smoothForms n 2 := ⟨α,contDiff_infty.mpr hα.1⟩
  let W := ((nulls X).map M.A).topologicalClosure
  let h := M.A v - W.starProjection (M.A v)
  have hc : h - M.A v ∈ W := by
    unfold h
    rw [sub_right_comm,sub_self,zero_sub]
    exact W.neg_mem (W.starProjection_apply_mem _)
  have hh : h ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (M.A v)
  obtain ⟨β,hβ⟩ := M.glue h (hr M v h hα hc hh)
  rw [← hβ] at hc hh
  obtain ⟨hb,he⟩ := M.close_periods hd v β hα hc
  refine ⟨β.val,hb,M.critical β ?_,he⟩
  intro η hη
  exact hh _ (Submodule.le_topologicalClosure _
    (show M.A η ∈ (nulls X).map M.A from ⟨η,(mem_nulls _).mpr hη,rfl⟩))

end OMA.OfAnalytic
end

/-!
# A globally smooth stationary representative in the degree-two period class
-/
noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.OfAnalytic
variable {n d k : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped RealInnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem Model.smooth_minimum (M : Model d X 2 H) (v : smoothForms n 2) (h : H)
    (hv : Closed d X v.val)
    (hc : h - M.A v ∈ ((nulls X).map M.A).topologicalClosure)
    (hh : h ∈ ((nulls X).map M.A).topologicalClosureᗮ) : M.LocalSmooth h := by
  intro c x hx
  obtain ⟨m,e,hs,hr⟩ := M.moment_certificate v h hv hc hh c x hx
  exact recover_local M h c x e hs hr

theorem minimum : Minimum :=
  minimum_of_regular Model.smooth_minimum

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c b : Data d X} {φ : V d → V d}

lemma coord_deriv (he : b.geom = c.geom ∘ φ) (hφ : ContDiff ℝ ∞ φ) {x : V d} (hx : φ x ∈ c.U) :
    fderiv ℝ b.geom x = (fderiv ℝ c.geom (φ x)).comp (fderiv ℝ φ x) := by
  rw [he,fderiv_comp x ((geom_at c hx).differentiableAt (by simp)) (hφ.differentiable (by simp) _)]

lemma metric_rechart (he : b.geom = c.geom ∘ φ) (hφ : ContDiff ℝ ∞ φ)
    {x : V d} (hx : φ x ∈ c.U) (v w : V d) :
    fsMetric c (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x w) = fsMetric b x v w := by
  rw [fsMetric_apply,fsMetric_apply,coord_deriv he hφ hx]
  rfl

lemma real_rechart (he : b.geom = c.geom ∘ φ) (hφ : ContDiff ℝ ∞ φ)
    {x : V d} (hx : φ x ∈ c.U) (r : ℂ →L[ℝ] ℝ) (A : AmbientForm (HSpace n) k) :
    (realChart c r A (φ x)).compContinuousLinearMap (fderiv ℝ φ x) = realChart b r A x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,realChart_apply,realChart_apply]
  unfold chartForm
  rw [coord_deriv he hφ hx,he]
  rfl

theorem neighbour (R : Tube X) {β : AmbientForm (HSpace n) 2} (hβ : Closed d X β)
    (hc : Critical d X β) {r : ℂ →L[ℝ] ℝ} (hr : Component r) {y : V d} (hy : y ∈ c.U) :
    ∃ (ψ : V d → V d) (u : FrameI d → V d),
      ContDiff ℝ ∞ ψ ∧ ψ 0 = y ∧
      fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ (V d) ∧
      (∀ z v, fderiv ℝ ψ z (J d v) = J d (fderiv ℝ ψ z v)) ∧
      (∀ v w, HasFDerivAt (fun z =>
        fsMetric c (ψ z) (fderiv ℝ ψ z v) (fderiv ℝ ψ z w)) (0 : V d →L[ℝ] ℝ) 0) ∧
      (∀ z, ∑ i, fsMetric c y (u i) z • u i = z) ∧
      (∀ w, ∑ i, (fderiv ℝ (fun z =>
        (realChart c r β (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) 0 (u i)) ![u i,w] = 0) := by
  obtain ⟨ψ,a,hψ,h0,hd,hi,ha,he,hs,ht⟩ := normal_chart_at R c hy
  obtain ⟨u,hu,ho⟩ := positive_frame _ (fsMetric_symm a 0) (fsMetric_pos a ha)
  have hn : ∀ᶠ z in 𝓝 (0 : V d), ψ z ∈ c.U := (a.lift.1.eventually_mem ha).mono fun _ h => ht h
  refine ⟨ψ,u,hψ,h0,hd,hi,?_,?_,?_⟩
  · intro v w
    exact (hs v w).congr_of_eventuallyEq (hn.mono fun _ h => metric_rechart he hψ h v w)
  · intro z
    have eq (v : V d) : fsMetric c y v z = fsMetric a 0 v z := by
      have ea := metric_rechart he hψ (ht ha) v z
      rw [h0,hd,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply] at ea
      exact ea
    simp_rw [eq,hu]
  intro w
  have eq : (fun z => (realChart c r β (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) =ᶠ[𝓝 0]
      realChart a r β := hn.mono fun _ h => real_rechart he hψ h r β
  rw [eq.fderiv_eq]
  exact centre_zero hβ hc hr ha hs u hu ho w

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : Data d X} {A : AmbientForm (HSpace n) k} {x : V d}

lemma part_d [FiniteDimensional ℝ E] (r : ℂ →L[ℝ] ℝ) {x : E}
    {η : AmbientForm E k} (hη : DifferentiableAt ℝ η x) (v : Fin (k+1) → E) :
    extDeriv (fun y => part r (η y)) x v = r (extDeriv η x v) := by
  let P := partL (E := E) (k := k) r
  have hh : fderiv ℝ (fun y => part r (η y)) x = P.comp (fderiv ℝ η x) :=
    (P.hasFDerivAt.comp x hη.hasFDerivAt).fderiv
  simp only [extDeriv,hh,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply,map_sum,map_zsmul]
  rfl

lemma component_d (r : ℂ →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A)
    (hx : x ∈ c.U) (v : Fin (k+1) → V d) :
    extDeriv (realChart c r A) x v = realChart c r (extDeriv A) x v := by
  rw [realChart_apply,chart_d hA hx]
  exact part_d r ((chart_smooth hx hA).differentiableAt (by simp)) v

lemma component_closed (r : ℂ →L[ℝ] ℝ) (hA : Closed d X A) (hx : x ∈ c.U) :
    extDeriv (realChart c r A) x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [component_d r (contDiff_infty.mpr hA.1) hx,realChart_apply,
    show chartForm c (extDeriv A) x v = 0 from hA.2 _ _ c.lift _ hx v,map_zero]
  rfl

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (c : Data d X) (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)

def turn : RForm (V d) 2 :=
  fun u => (realChart c r β u).compContinuousLinearMap (J d)
def deltaForm : RForm (V d) 2 := fun u => turn c r β u - realChart c r β u
def target : RForm (V d) 3 := extDeriv (turn c r β)
def localRow (φ : V d → ℝ) (x : V d) :=
  formMass (base d) (fsMetric c x) (target c r β x)
    (extDeriv (fun y => φ y • deltaForm c r β y) x)

def Density (U : Set (V d)) (F : V d → ℝ) : Prop :=
  ContinuousOn F U ∧ ∀ (φ : V d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → (∫ x, localRow c r β φ x) = ∫ x, φ x * F x

lemma row_off {φ : V d → ℝ} {x : V d} (hx : x ∉ tsupport φ) : localRow c r β φ x = 0 := by
  unfold localRow
  rw [scalar_gap hx]
  simp [formMass]

variable {β r c}

theorem stationary_density (R : Tube X) (hβ : Closed d X β) (hc : Critical d X β)
    (hr : Component r) {x : V d} (hx : x ∈ c.U) (hs : Stationary c x) :
    ∃ (W : Set (V d)) (F : V d → ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ c.U ∧
      Density c r β W F ∧ F x = 0 := by
  obtain ⟨e,he,hl⟩ := positive_frame _ (fsMetric_symm c x) (fsMetric_pos c hx)
  have hn := c.lift.1.eventually_mem hx
  obtain ⟨W,F,hW,hxw,hu,hF,h0,ht⟩ := kahler_density (μ := volume) (J d) JJ c.lift.1 hx
    (h := realChart c r β) (fun _ h => realChart_smooth c r (contDiff_infty.mpr hβ.1) h)
    (hn.mono fun _ h => component_closed r hβ h)
    (fsMetric c) (fsMetric_inv c hx) (fun _ h => fsMetric_smooth c h)
    (Eventually.of_forall fun y => fsMetric_symm c y)
    (hn.mono fun _ h => fsMetric_iso c h) hs e he hl
    (hn.mono fun _ h => neighbour R hβ hc hr h)

  obtain ⟨C,hC,hscale⟩ := formMass_rebase (base d) (fsMetric c x) e he hl
  refine ⟨W,fun y => C⁻¹ * F y,hW,hxw,hu,⟨continuousOn_const.mul hF,?_⟩,
    by simp [h0]⟩
  intro φ hφ hss hsu
  have hh := ht φ hφ hss hsu
  simp_rw [mul_left_comm (φ _) C⁻¹]
  rw [integral_const_mul,←hh,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ c.U
  · have heq := hscale _ (fsMetric_inv c h) 3 (target c r β y)
      (extDeriv (fun z => φ z • deltaForm c r β z) y)
    exact (congrArg (C⁻¹ * ·) heq |>.trans (inv_mul_cancel_left₀ hC.ne' _)).symm
  · have hz : y ∉ tsupport φ := fun h' => h (hu (hsu h'))
    rw [row_off _ _ _ hz]
    simp [scalar_gap hz]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : Data d X} {r : ℂ →L[ℝ] ℝ} {β : AmbientForm (HSpace n) 2} {x : V d}

theorem turn_smooth (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) (hx : x ∈ c.U) :
    ContDiffAt ℝ ∞ (turn c r β) x := by
  let P : RFibre (V d) 2 →L[ℝ] RFibre (V d) 2 :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (J d)
  exact P.contDiff.contDiffAt.comp x (realChart_smooth c r (contDiff_infty.mpr hβ.1) hx)

theorem delta_smooth (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) (hx : x ∈ c.U) :
    ContDiffAt ℝ ∞ (deltaForm c r β) x :=
  (turn_smooth r hβ hx).sub (realChart_smooth c r (contDiff_infty.mpr hβ.1) hx)

theorem exterior_smooth {f : RForm E k} {y : E} (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (extDeriv f) y := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := k)
  have hL : ContDiff ℝ ∞ L := @ContinuousLinearMap.contDiff ℝ
    (E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ) (E [⋀^Fin (k+1)]→L[ℝ] ℝ) _ _ _ _ _ ∞ L
  exact ContDiffAt.comp y (g := L) hL.contDiffAt (hf.fderiv_right (m := ∞) (by simp))

theorem target_smooth (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) (hx : x ∈ c.U) :
    ContDiffAt ℝ ∞ (target c r β) x := exterior_smooth (turn_smooth r hβ hx)

theorem general_density (c : Data d X) (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) :
    ∃ F, Density c r β c.U F := by
  have := alternating_finite (E := V d) (F := ℝ) 3
  let e := base d
  let g := fsMetric c
  obtain ⟨M,hM,hM'⟩ := pairing_smooth e 3 (ContinuousLinearMap.id ℝ (RFibre (V d) 3))
  let A := fun y => M (mass e (g y),dualVector e (g y)) (target c r β y)
  have hA (y : V d) (hy : y ∈ c.U) : ContDiffAt ℝ ∞ A y := by
    have hi := fsMetric_inv c hy
    have hg := fsMetric_smooth c hy
    have hp := mass_pos e _ (fsMetric_symm c y) (fsMetric_pos c hy)
    have hq : ContDiffAt ℝ ∞ (fun z => dualVector e (g z)) y :=
      contDiffAt_pi.mpr fun i => ((hi.contDiffAt_map_inverse (n := ∞)).comp y hg).clm_apply
        (contDiffAt_const (c := (e.coord i).toContinuousLinearMap))
    exact (hM.contDiffAt.comp y
      ((mass_smooth e hg hp).prodMk hq)).clm_apply (target_smooth r hβ hy)
  let L := (ContinuousLinearMap.apply ℝ ℝ).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (V d) ℝ (n := 2))
  obtain ⟨hc,ht⟩ := coordinate_density (μ := volume) L e
    (fun i => (e.coord i).toContinuousLinearMap) e.sum_repr
    hA (b := deltaForm c r β) (fun _ h => delta_smooth r hβ h)
  refine ⟨_,hc,?_⟩
  intro φ hφ hss hsu
  refine Eq.trans ?_ (ht φ hφ hss hsu)
  apply integral_congr_ae
  filter_upwards with y
  exact (hM' _ _ (target c r β y) (extDeriv (fun z => φ z • deltaForm c r β z) y)).symm

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Tube X) {c b : Data d X} {x : V d} {r : ℂ →L[ℝ] ℝ}
  {β : AmbientForm (HSpace n) 2} {φ ψ : V d → ℝ}

lemma turn_switch (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2) (hx : x ∈ overlap c b) :
    turn c r β x =
      (turn b r β (switchTo R c b x)).compContinuousLinearMap (fderiv ℝ (switchTo R c b) x) := by
  have hi (v) : fderiv ℝ (switchTo R c b) x (J d v) =
      J d (fderiv ℝ (switchTo R c b) x v) :=
    immersion_i hx.1 (overlap_spec R c b hx).1 (overlap_spec R c b hx).2.symm _
      (switch_deriv R c b hx) v
  ext1 v
  rw [turn,turn,realChart_switch R c b hx]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  exact funext (fun i => hi (v i))

lemma delta_switch (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2) (hx : x ∈ overlap c b) :
    deltaForm c r β x = (deltaForm b r β (switchTo R c b x)).compContinuousLinearMap
      (fderiv ℝ (switchTo R c b) x) := by
  rw [deltaForm,deltaForm,turn_switch R r β hx,realChart_switch R c b hx]
  rfl

lemma target_switch (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) (hx : x ∈ overlap c b) :
    target c r β x = (target b r β (switchTo R c b x)).compContinuousLinearMap
      (fderiv ℝ (switchTo R c b) x) := by
  have ht : turn c r β =ᶠ[𝓝 x] fun y =>
      (turn b r β (switchTo R c b y)).compContinuousLinearMap (fderiv ℝ (switchTo R c b) y) :=
    ((overlap_open c b).eventually_mem hx).mono fun _ h => turn_switch R r β h
  refine ht.extDeriv_eq.trans ?_
  exact extDeriv_pullback
    ((turn_smooth r hβ (overlap_spec R c b hx).1).differentiableAt (by simp))
    (switch_smooth R c b hx) (by simp; decide)

lemma row_switch (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β)
    (hx : x ∈ overlap c b) (hψ : ContDiffAt ℝ ∞ ψ (switchTo R c b x))
    (he : φ =ᶠ[𝓝 x] ψ ∘ switchTo R c b) :
    localRow c r β φ x = |(fderiv ℝ (switchTo R c b) x).det| *
      localRow b r β ψ (switchTo R c b x) := by
  let θ := fun z => ψ z • deltaForm b r β z
  have hh : (fun y => φ y • deltaForm c r β y) =ᶠ[𝓝 x]
      fun y => (θ (switchTo R c b y)).compContinuousLinearMap (fderiv ℝ (switchTo R c b) y) := by
    filter_upwards [(overlap_open c b).eventually_mem hx,he] with y hy hy'
    rw [hy',delta_switch R r β hy]
    rfl
  have ht : ContDiffAt ℝ ∞ θ (switchTo R c b x) :=
    hψ.smul (delta_smooth r hβ (overlap_spec R c b hx).1)
  have ha := hh.extDeriv_eq.trans (extDeriv_pullback (ht.differentiableAt (by simp))
    (switch_smooth R c b hx) (by simp; decide))
  rw [localRow,localRow,ha,target_switch R r hβ hx]
  exact formMass_pull _ _ _ (fsMetric_inv c hx.1) (fsMetric_inv b (overlap_spec R c b hx).1)
    _ (switch_invertible R c b hx).surjective (fsMetric_switch R c b hx) _ _

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma extend_test {U K : Set E} {f : E → ℝ} (hu : IsOpen U) (hk : IsCompact K)
    (hs : K ⊆ U) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (ho : ∀ x ∈ U, x ∉ K → f x = 0) :
    ContDiff ℝ ∞ (U.indicator f) ∧ HasCompactSupport (U.indicator f) ∧
      tsupport (U.indicator f) ⊆ K := by
  have ht : tsupport (U.indicator f) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra h
    by_cases h' : x ∈ U
    · exact hx (by rw [indicator_of_mem h',ho _ h' h])
    exact hx (indicator_of_notMem h' _)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) ht,ht⟩
  intro x
  by_cases hx : x ∈ U
  · exact (hf x hx).congr_of_eventuallyEq
      ((hu.eventually_mem hx).mono fun _ h => indicator_of_mem h _)
  have hz : x ∉ tsupport (U.indicator f) := fun h => hx (hs (ht h))
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hz)

variable (R : Tube X) {c b : Data d X} {x : V d} {φ : V d → ℝ}

lemma unswitch (hx : x ∈ overlap c b) : switchTo R b c (switchTo R c b x) = x := by
  have h : b.geom (switchTo R c b x) = c.geom x := (overlap_spec R c b hx).2
  change R.coord c (b.geom (switchTo R c b x)) = _
  rw [h,R.coord_geom _ hx.1]

lemma det_switch_ne (hx : x ∈ overlap c b) : (fderiv ℝ (switchTo R c b) x).det ≠ 0 := by
  obtain ⟨e,he⟩ := switch_invertible R c b hx
  rw [← he]
  exact e.toLinearEquiv.isUnit_det'.ne_zero

theorem migrate (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ overlap c b) :
    ∃ ψ : V d → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ switchTo R c b '' tsupport φ ∧
      ∀ y ∈ overlap c b, ψ (switchTo R c b y) = φ y := by
  have hk : IsCompact (switchTo R c b '' tsupport φ) :=
    IsCompact.image_of_continuousOn hs
      (fun y hy => (switch_smooth R c b (ht hy)).continuousAt.continuousWithinAt)
  have hu : switchTo R c b '' tsupport φ ⊆ overlap b c :=
    (switch_bij R c b).mapsTo.mono_left ht |>.image_subset
  obtain ⟨hd,hc,hk'⟩ := extend_test (f := φ ∘ switchTo R b c) (overlap_open b c)
    hk hu (fun _ h => hφ.contDiffAt.comp _ (switch_smooth R b c h)) (by
      intro y hy h
      have h0 : switchTo R b c y ∉ tsupport φ :=
        fun z => h ⟨_,z,unswitch R hy⟩
      exact (notMem_tsupport_iff_eventuallyEq.mp h0).self_of_nhds)
  refine ⟨_,hd,hc,hk',?_⟩
  intro y hy
  rw [indicator_of_mem ((switch_bij R c b).mapsTo hy),Function.comp_apply,unswitch R hy]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : Tube X) {c b : Data d X} {x : V d} {φ ψ : V d → ℝ}
  {r : ℂ →L[ℝ] ℝ} {β : AmbientForm (HSpace n) 2}

lemma row_transfer (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β)
    (ht : tsupport φ ⊆ overlap c b) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ overlap b c)
    (he : ∀ y ∈ overlap c b, ψ (switchTo R c b y) = φ y) :
    (∫ z, localRow b r β ψ z) = ∫ y, localRow c r β φ y := by
  have hm := (overlap_open c b).measurableSet
  have hh (u) (hu : u ∈ overlap c b) :
      HasFDerivWithinAt (switchTo R c b) (fderiv ℝ (switchTo R c b) u) (overlap c b) u :=
    ((switch_smooth R c b hu).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hsc := switch_bij R c b
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := overlap b c)
    (f := localRow b r β ψ) (fun y hy => row_off b r β (mt (@hs y) hy)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := overlap c b)
    (f := localRow c r β φ) (fun y hy => row_off c r β (mt (@ht y) hy)),
    ← hsc.image_eq,integral_image_eq_integral_abs_det_fderiv_smul volume hm hh hsc.injOn]
  refine setIntegral_congr_fun hm fun y hy => ?_
  exact (row_switch R r hβ hy hψ.contDiffAt
    (((overlap_open c b).eventually_mem hy).mono fun z hz => (he z hz).symm)).symm

include R in
lemma density_zero (hβ : Closed d X β) (hc : Critical d X β) (hr : Component r)
    {F : V d → ℝ} (hF : Density c r β c.U F) (hx : x ∈ c.U) : F x = 0 := by
  obtain ⟨p,b,_,hp,_,_,hb,he,hs,_⟩ := normal_chart_at R c hx
  obtain ⟨W,G,hW,hw,_,hG,hg⟩ := stationary_density R hβ hc hr hb hs
  have h0 : b.geom 0 = c.geom x := by rw [he,Function.comp_apply,hp]
  have hu : (0 : V d) ∈ overlap b c :=
    ⟨hb,show b.geom 0 ∈ c.V by rw [h0]; exact (c.geom_mem hx).2⟩
  have hv := hW.inter (overlap_open b c)
  have he0 : switchTo R b c 0 = x := by rw [switchTo,Function.comp_apply,h0,R.coord_geom _ hx]
  rw [← he0]
  refine chart_transfer (μ := volume) hv hF.1 (hG.1.mono inter_subset_left)
    (T := switchTo R b c) (fun y hy => (switch_smooth R b c hy.2).differentiableAt (by simp))
    (fun _ hy => (overlap_spec R b c hy.2).1)
    ((switch_bij R b c).injOn.mono inter_subset_right)
    ?_ ?_ ⟨hw,hu⟩ (det_switch_ne R hu) hg
  · intro y hy
    have hh : ContinuousAt (fun z => (fderiv ℝ (switchTo R b c) z).det) y :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((switch_smooth R b c hy.2).fderiv_right (m := ∞) (by simp)).continuousAt
    exact hh.abs.continuousWithinAt
  intro t hd ht htu
  have ha := htu.trans (inter_subset_right (s := W) (t := overlap b c))
  obtain ⟨s,hds,hcs,hss,hes⟩ := migrate R hd ht ha
  have hv' : tsupport s ⊆ overlap c b :=
    hss.trans (((switch_bij R b c).mapsTo.mono_left ha).image_subset)
  have hs' := hss.trans (image_mono htu)
  refine ⟨s,fun z hz => (notMem_tsupport_iff_eventuallyEq.mp
    (mt (@hs' z) hz)).self_of_nhds,fun y hy => hes y hy.2,?_⟩
  rw [← hF.2 s hds hcs (fun _ h => (hv' h).1),← hG.2 t hd ht (htu.trans inter_subset_left)]
  exact row_transfer R r hβ ha hds hv' hes

include R in
theorem row_vanish (c : Data d X) (hβ : Closed d X β) (hc : Critical d X β) (hr : Component r)
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ c.U) :
    (∫ x, localRow c r β φ x) = 0 := by
  obtain ⟨F,hF⟩ := general_density c r hβ
  rw [hF.2 φ hφ hs ht]
  have he : (fun x => φ x * F x) = fun _ => (0:ℝ) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [density_zero R hβ hc hr hF (ht hx),mul_zero]
    have h0 : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    rw [h0,zero_mul]
  rw [he,integral_zero]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : Data d X} {x : V d} {r : ℂ →L[ℝ] ℝ} {β : AmbientForm (HSpace n) 2}

def weightedRow (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    (w : HSpace n → ℝ) : ScalarField d X := fun c => localRow c r β (w ∘ c.geom)

theorem weighted_consistent (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β)
    {w : HSpace n → ℝ} (hw : ContDiff ℝ ∞ w) : Consistent d X (weightedRow r β w) := by
  constructor
  · intro c y hy
    exact formMass_smooth (base d) (fsMetric_smooth c hy)
      (mass_pos _ _ (fsMetric_symm c y) (fsMetric_pos c hy)) (fsMetric_inv c hy)
      (target_smooth r hβ hy) (exterior_smooth
        ((hw.contDiffAt.comp y (geom_at c hy)).smul (delta_smooth r hβ hy)))
  intro R c b y hy
  refine row_switch R r hβ hy (hw.contDiffAt.comp _ (geom_at b (overlap_spec R c b hy).1)) ?_
  filter_upwards [(overlap_open c b).eventually_mem hy] with u hu
  exact congrArg w (overlap_spec R c b hu).2.symm

theorem weight_off (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    (W : Window d X) (hx : x ∈ c.U) (ho : c.geom x ∉ W.K) :
    weightedRow r β W.w c x = 0 := by
  apply row_off
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [(geom_at c hx).continuousAt (W.compact.isClosed.isOpen_compl.mem_nhds ho)]
    with y hy
  exact W.off _ hy

theorem weighted_vanish (R : Tube X) (hX : SmoothProj n d X)
    (w : Windows d X) (hβ : Closed d X β) (hc : Critical d X β) (hr : Component r)
    (W : Window d X) : integralD w (weightedRow r β W.w) = 0 := by
  have hk := W.compact_chart hX
  have ho (b : Data d X) (u : V d) (hu : u ∈ b.U)
      (hm : b.geom u ∉ W.c.geom '' W.compactSet) :
      weightedRow r β W.w b u = 0 := by
    apply weight_off r β W hu
    intro h
    have hj := (b.geom_mem hu).1
    exact hm ⟨W.c.coord (b.geom u),⟨_,⟨hj,h⟩,rfl⟩,(W.c.section_on ⟨hj,W.sub h⟩).2⟩
  rw [integralD_localize R w (weighted_consistent r hβ W.smooth) hk W.inside ho]
  let φ := W.c.U.indicator (W.w ∘ W.c.geom)
  obtain ⟨hd,ht,hs⟩ := extend_test (f := W.w ∘ W.c.geom) W.c.lift.1 hk W.inside
    (fun y hy => W.smooth.contDiffAt.comp _ (geom_at _ hy))
    (fun y hy h => W.off _ (mt (W.enter hy) h))
  refine Eq.trans ?_ (row_vanish R W.c hβ hc hr hd ht (hs.trans W.inside))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W.compactSet)
    (f := localRow W.c r β φ) (fun y hy => row_off _ _ _ (mt (@hs y) hy))]
  refine setIntegral_congr_fun hk.measurableSet fun y hy => ?_
  have he : (fun z => φ z • deltaForm W.c r β z) =ᶠ[𝓝 y]
      (fun z => (W.w ∘ W.c.geom) z • deltaForm W.c r β z) := by
    filter_upwards [W.c.lift.1.eventually_mem (W.inside hy)] with z hz
    rw [show φ z = _ from indicator_of_mem hz _]
  change localRow W.c r β (W.w ∘ W.c.geom) y = localRow W.c r β φ y
  rw [localRow,localRow,he.extDeriv_eq]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : Data d X} {x : V d} {r : ℂ →L[ℝ] ℝ} {β : AmbientForm (HSpace n) 2}

def energy (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2) : ScalarField d X :=
  fun c y => formMass (base d) (fsMetric c y) (target c r β y) (target c r β y)

theorem energy_consistent (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) :
    Consistent d X (energy r β) := by
  constructor
  · intro c y hy
    exact formMass_smooth (base d) (fsMetric_smooth c hy)
      (mass_pos _ _ (fsMetric_symm c y) (fsMetric_pos c hy)) (fsMetric_inv c hy)
      (target_smooth r hβ hy) (target_smooth r hβ hy)
  intro R c b y hy
  rw [energy,energy,target_switch R r hβ hy]
  exact formMass_pull _ _ _ (fsMetric_inv c hy.1) (fsMetric_inv b (overlap_spec R c b hy).1)
    _ (switch_invertible R c b hy).surjective (fsMetric_switch R c b hy) _ _

theorem energy_nonneg (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    (c : Data d X) (u : V d) (hu : u ∈ c.U) : 0 ≤ energy r β c u :=
  formMass_nonneg _ _ (fsMetric_symm _ _) (fsMetric_pos _ hu) _

lemma delta_d (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β) (hx : x ∈ c.U) :
    extDeriv (deltaForm c r β) x = target c r β x := by
  have hf := (turn_smooth r hβ hx).differentiableAt (by simp)
  have hg := (realChart_smooth c r (contDiff_infty.mpr hβ.1) hx).differentiableAt (by simp)
  have hh : extDeriv (deltaForm c r β) x =
      extDeriv (turn c r β) x - extDeriv (realChart c r β) x := by
    unfold deltaForm
    open ContinuousAlternatingMap in
    simp only [extDeriv,fderiv_fun_sub hf hg,
      ← alternatizeUncurryFinCLM_apply,_root_.map_sub]
  rw [hh,component_closed r hβ hx,sub_zero,target]

lemma sum_target (w : Windows d X) (r : ℂ →L[ℝ] ℝ)
    (hβ : Closed d X β) (hx : x ∈ c.U) :
    target c r β x = ∑ i, extDeriv
      (fun y => ((w.W i).w ∘ c.geom) y • deltaForm c r β y) x := by
  let H := fun (i : Fin w.N) y => ((w.W i).w ∘ c.geom) y • deltaForm c r β y
  have hh (i) : DifferentiableAt ℝ (H i) x :=
    (((w.W i).smooth.contDiffAt.comp x (geom_at c hx)).smul
      (delta_smooth r hβ hx)).differentiableAt (by simp)
  have he : deltaForm c r β =ᶠ[𝓝 x] fun y => ∑ i, H i y := by
    filter_upwards [(geom_at c hx).continuousAt (w.total _ (c.geom_mem hx).1)] with y hy
    change ∑ i, (w.W i).w (c.geom y) = 1 at hy
    simp only [H,Function.comp_apply,← Finset.sum_smul,hy,one_smul]
  rw [← delta_d r hβ hx,he.extDeriv_eq]
  open ContinuousAlternatingMap in
  simp only [extDeriv,fderiv_fun_sum (fun i _ => hh i),← alternatizeUncurryFinCLM_apply,
    _root_.map_sum]
  rfl

lemma energy_sum (w : Windows d X) (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β)
    (hx : x ∈ c.U) :
    energy r β c x = ∑ i, weightedRow r β (w.W i).w c x := by
  have := alternating_finite (E := V d) (F := ℝ) 3
  obtain ⟨M,_,hM⟩ := pairing_smooth (base d) 3 (ContinuousLinearMap.id ℝ (RFibre (V d) 3))
  let L := M (mass (base d) (fsMetric c x),dualVector (base d) (fsMetric c x)) (target c r β x)
  have hl (b) : formMass (base d) (fsMetric c x) (target c r β x) b = L b :=
    (hM _ _ _ _).symm
  simp only [energy,weightedRow,localRow,hl]
  rw [sum_target w r hβ hx,map_sum]

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.OfAnalytic
open SmoothAS VerifiedStokes VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : ScalarField d X} {c : Data d X} {x : HChartSpace d}

theorem integralD_strict (R : Tube X) (hX : SmoothProj n d X) (w : Windows d X)
    (hp : Positive w) (hF : Consistent d X F) (hn : ∀ b u, u ∈ b.U → 0 ≤ F b u)
    (hx : x ∈ c.U) (hx' : 0 < F c x) : 0 < integralD w F := by
  obtain ⟨t,ht,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.lift.1.mem_nhds hx)
      ((hF.smooth c x hx).continuousAt.eventually (lt_mem_nhds hx')))
  have hu : Metric.closedBall x t ⊆ c.U := fun y hy => (hk hy).1
  have hv : Metric.closedBall x t ⊆ Function.support (F c) :=
    fun y hy => (show 0 < F c y from (hk hy).2).ne'
  have hd : ContinuousOn (F c) (Metric.closedBall x t) :=
    fun y hy => (hF.smooth c y (hu hy)).continuousAt.continuousWithinAt
  refine lt_of_lt_of_le ?_ (integralD_ge R hX w hp hF hn (isCompact_closedBall x t) hu)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (hd.integrableOn_compact (isCompact_closedBall x t))).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    exact hn c y (hu hy)
  exact (Metric.measure_closedBall_pos volume x ht).trans_le
    (measure_mono (fun y hy => ⟨hv hy,hy⟩))

theorem integralD_finsetSum {ι : Type} [Fintype ι] (hX : SmoothProj n d X)
    (w : Windows d X) (G : ι → ScalarField d X)
    (hg : ∀ i, Consistent d X (G i))
    (he : ∀ b u, u ∈ b.U → F b u = ∑ i, G i b u) :
    integralD w F = ∑ i, integralD w (G i) := by
  have hh (W : Window d X) : readD W F = fun y => ∑ i, readD W (G i) y := by
    funext y
    by_cases hy : y ∈ W.c.U
    · simp only [readD,indicator_of_mem hy,he W.c y hy,Finset.mul_sum]
    simp [readD,hy]
  unfold integralD
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => ∫ y, readD (w.W j) (G i) y)]
  apply Finset.sum_congr rfl
  intro j _
  rw [hh]
  exact integral_finsetSum _ (fun i _ => readD_integrable (w.W j) hX (hg i))

end OMA.OfAnalytic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {c : Data d X} {x : V d} {r : ℂ →L[ℝ] ℝ} {β : AmbientForm (HSpace n) 2}

theorem target_zero (R : Tube X) (hX : SmoothProj n d X)
    (hβ : Closed d X β) (hc : Critical d X β) (hr : Component r) (hx : x ∈ c.U) :
    target c r β x = 0 := by
  obtain ⟨w,hp⟩ := positive_windows hX
  have he : integralD w (energy r β) = 0 := by
    rw [integralD_finsetSum hX w (fun i => weightedRow r β (w.W i).w)
      (fun i => weighted_consistent r hβ (w.W i).smooth)
      (fun _ _ h => energy_sum w r hβ h)]
    exact Finset.sum_eq_zero (fun i _ => weighted_vanish R hX w hβ hc hr _)
  by_contra hn
  exact he.not_gt (integralD_strict R hX w hp (energy_consistent r hβ)
    (energy_nonneg r β) hx (formMass_pos _ _ (fsMetric_symm _ _) (fsMetric_pos _ hx) hn))

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def flatten (P : FS.Mat n) : HSpace n := fun ij => P ij.1 ij.2

def tangent (p : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => flatten (Complex.I • (FS.mat v * FS.mat p - FS.mat p * FS.mat v))
    map_add' := by
      intro v w
      rw [show FS.mat (v+w) = FS.mat v + FS.mat w from rfl,
        add_mul,mul_add,add_sub_add_comm,smul_add]
      rfl
    map_smul' := by
      intro a v
      rw [show FS.mat (a • v) = a • FS.mat v from rfl,smul_mul_assoc,mul_smul_comm,
        ← smul_sub,smul_comm Complex.I a]
      rfl }

lemma tangent_smooth (v : HSpace n) : ContDiff ℝ ∞ (fun p => tangent p v) := by
  let L : HSpace n →L[ℝ] HSpace n := -tangent v
  have he : (fun p => tangent p v) = L := by
    funext p
    change flatten (Complex.I • (FS.mat v * FS.mat p - FS.mat p * FS.mat v)) =
      -flatten (Complex.I • (FS.mat p * FS.mat v - FS.mat v * FS.mat p))
    rw [← neg_sub (FS.mat p * FS.mat v) (FS.mat v * FS.mat p),smul_neg]
    rfl
  rw [he]
  exact L.contDiff

def rotate (β : AmbientForm (HSpace n) 2) : AmbientForm (HSpace n) 2 :=
  fun p => (β p).compContinuousLinearMap (tangent p)

theorem rotate_smooth {β : AmbientForm (HSpace n) 2} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (rotate β) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  apply fibre_smooth_at
  intro v
  exact eval_at (v := fun y i => tangent y (v i)) hβ.contDiffAt
    (fun i => (tangent_smooth _).contDiffAt)

theorem rotate_action (β : AmbientForm (HSpace n) 2)
    {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n+1) → ℂ}
    (hg : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U) (v : Fin 2 → HChartSpace d) :
    let f := fun t => projPt (g t)
    let D := fderiv ℝ f u
    rotate β (f u) (fun i => D (v i)) = β (f u) (fun i => D (Complex.I • v i)) := by
  intro f D
  change β (f u) (fun i => tangent (f u) (D (v i))) = _
  apply congrArg (β (f u))
  funext i
  exact congrArg flatten (FS.chart_derivative hg hu (v i)).2.2.symm

theorem real_turn (c : Data d X) (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    {x : V d} (hx : x ∈ c.U) :
    realChart c r (rotate β) x = turn c r β x := by
  ext1 v
  exact congrArg r (rotate_action β c.lift hx v)

end OMA.Harmonic
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Harmonic
open OfAnalytic SmoothAS VerifiedStokes.W863ProjectiveAtlas
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rotate_closed (R : Tube X) (hX : SmoothProj n d X)
    {β : AmbientForm (HSpace n) 2} (hβ : Closed d X β) (hc : Critical d X β) :
    Closed d X (rotate β) := by
  have hγ := rotate_smooth (contDiff_infty.mpr hβ.1)
  refine ⟨contDiff_infty.mp hγ,?_⟩
  have he (c : Data d X) (u : V d) (hu : u ∈ c.U) (v : Fin 3 → V d)
      (r : ℂ →L[ℝ] ℝ) (hr : Component r) : r (chartForm c (extDeriv (rotate β)) u v) = 0 := by
    have hh : realChart c r (rotate β) =ᶠ[𝓝 u] turn c r β :=
      (c.lift.1.eventually_mem hu).mono fun _ h => real_turn c r β h
    change realChart c r (extDeriv (rotate β)) u v = _
    rw [← component_d r hγ hu,hh.extDeriv_eq]
    exact DFunLike.congr_fun (target_zero R hX hβ hc hr hu) v
  have hv (c : Data d X) (u) (hu : u ∈ c.U) (v) : chartForm c (extDeriv (rotate β)) u v = 0 :=
    Complex.ext (he c u hu v _ (.inl rfl)) (he c u hu v _ (.inr rfl))
  exact fun _ _ h => chart_to_lifts hX R hv h

end OMA.Harmonic
end

/-!
# Product with a two-form and Fubini–Study normalization

The slots for the left factor come first. The metric is the real trace
pairing, so that the Kähler form sends (v,w) to g(i v,w).
-/
noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slots (j : ℕ) : Slots j ≃ Fin (j+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 j))

def mul (A : Fibre E 2) (B : Fibre E j) : Fibre E (j+2) where
  toAlternatingMap := (wedge A B).domDomCongr (slots j)
  cont := by
    change Continuous (fun v : Fin (j+2) → E => wedge A B (v ∘ slots j))
    simp_rw [wedge_eq]
    apply continuous_finsetSum
    intro σ _
    induction σ using Quotient.inductionOn' with
    | _ π =>
      simp_rw [term_perm]
      exact ((A.cont.comp (continuous_pi fun _ => continuous_apply _)).mul
        (B.cont.comp (continuous_pi fun _ => continuous_apply _))).const_smul _

lemma mul_apply (A : Fibre E 2) (B : Fibre E j) (v : Fin (j+2) → E) :
    mul A B v = wedge A B (v ∘ slots j) := rfl

def power (A B : Fibre E 2) : (m : ℕ) → Fibre E (2*(1+m))
  | 0 => B
  | m+1 => mul A (power A B m)

def fs (n : ℕ) : AmbientForm (HSpace n) 2 :=
  fun x => embedForm Complex.ofRealCLM ((FS.fubini_study n).choose x)

theorem fs_smooth (n : ℕ) : ContDiff ℝ ∞ (fs n) :=
  (embedForm (E := HSpace n) (k := 2) Complex.ofRealCLM).contDiff.comp
    (FS.fubini_study n).choose_spec.1

theorem fs_closed (_hX : SmoothProj n d X) : Closed d X (fs n) := by
  refine ⟨contDiff_infty.mp (fs_smooth _),?_⟩
  intro U g hg u hu v
  let F := (FS.fubini_study n).choose
  have h := (FS.fubini_study n).choose_spec.2 d X U g hg u hu
  unfold fs
  rw [embedForm_d _ (F.differentiableAt),embedForm_apply,h.1 v,map_zero]

lemma fs_chart (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U)
    (v w : HChartSpace d) :
    chartForm c (fs n) u ![v,w] = (fsMetric c u (Complex.I • v) w : ℂ) := by
  have h := (FS.fubini_study n).choose_spec.2 d X c.U _ c.lift u hu
  have he : (fun i => fderiv ℝ c.geom u (![v,w] i)) =
      ![fderiv ℝ c.geom u v,fderiv ℝ c.geom u w] := by
    funext i
    fin_cases i <;> rfl
  change (((FS.fubini_study n).choose (c.geom u) (fun i =>
    fderiv ℝ c.geom u (![v,w] i))) : ℂ) = _
  rw [he]
  exact congrArg Complex.ofReal (h.2.1 v w)

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slot_right (i : Fin j) : slots j (.inr i) = i.succ.succ := by
  apply Fin.ext
  change 2 + i.val = i.val + 1 + 1
  omega

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma slot_left (v : Fin (j+2) → E) :
    (v ∘ slots j) ∘ Sum.inl = ![v 0,v (Fin.succ 0)] := by
  funext i
  fin_cases i <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma slot_back (v : Fin (j+2) → E) :
    (v ∘ slots j) ∘ Sum.inr = fun i => v i.succ.succ := by
  funext i
  simp only [Function.comp_apply,slot_right]

/-- The exterior product by a decomposable real two-form is the
successive one-form product in the same order, with no factorial. -/
theorem mul_outer (l r : E →L[ℝ] ℝ) (A : Fibre E 2) (B : Fibre E j)
    (h : ∀ x y, A ![x,y] = ((l x * r y - l y * r x : ℝ) : ℂ)) :
    mul A B = outer l (outer r B) := by
  apply tagged _ _ l r
  intro v hl hr
  have vanish : ∀ w : Fin 2 → E, ∀ i k, w i = (v ∘ slots j) (.inr k) → A w = 0 := by
    intro w i k hw
    rw [Function.comp_apply,slot_right] at hw
    have ea : A w = ((l (w 0) * r (w 1) - l (w 1) * r (w 0) : ℝ) : ℂ) := by
      have ew : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
      exact (congrArg A ew).trans (h _ _)
    rw [ea]
    fin_cases i
    · change w 0 = _ at hw
      simp [hw,hl,hr]
    · change w 1 = _ at hw
      simp [hw,hl,hr]
  rw [mul_apply,← wedgeAt_eq,collapse_left A B _ vanish,slot_left,slot_back,
    h,hl,outer_head l _ _ hl,outer_head r B _ hr]
  simp [mul_assoc]

end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open OMA.CupForward ContinuousAlternatingMap

def unit0 : Fibre E 0 := constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)

lemma unit0_apply (v : Fin 0 → E) : unit0 v = 1 := rfl

def area (l r : E →L[ℝ] ℝ) : Fibre E 2 := outer l (outer r unit0)

lemma area_apply (l r : E →L[ℝ] ℝ) (x y : E) :
    area l r ![x,y] = ((l x * r y - l y * r x : ℝ) : ℂ) := by
  simp [area,outer_apply,Fin.sum_univ_two,unit0_apply,Complex.real_smul,Fin.removeNth]
  ring

def ins (x : E) : Fibre E (j+1) →ₗ[ℂ] Fibre E j where
  toFun A := A.curryLeft x
  map_add' A B := by ext v; rfl
  map_smul' a A := by ext v; rfl

lemma ins_apply (x : E) (A : Fibre E (j+1)) (v : Fin j → E) :
    ins x A v = A (Fin.cons x v) := rfl

def out (l : E →L[ℝ] ℝ) : Fibre E j →ₗ[ℂ] Fibre E (j+1) where
  toFun A := outer l A
  map_add' A B := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [outer_apply,ContinuousAlternatingMap.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a A := by
    apply ContinuousAlternatingMap.ext
    intro v
    change outer l (a • A) v = (a • outer l A) v
    simp only [outer_apply,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma out_apply (l : E →L[ℝ] ℝ) (A : Fibre E j) (v : Fin (j+1) → E) :
    out l A v = ∑ i : Fin (j+1), ((-1 : ℝ)^i.val * l (v i)) • A (i.removeNth v) :=
  outer_apply l A v

def mulL : Fibre E 2 →ₗ[ℂ] Fibre E j →ₗ[ℂ] Fibre E (j+2) :=
  LinearMap.mk₂ ℂ mul
    (by
      intro A A' B
      exact ContinuousAlternatingMap.ext fun v =>
        LinearMap.congr_fun (map_add (wedgeAt (v ∘ slots j)) A A') B)
    (by
      intro a A B
      exact ContinuousAlternatingMap.ext fun v =>
        LinearMap.congr_fun (map_smul (wedgeAt (v ∘ slots j)) a A) B)
    (by
      intro A B B'
      exact ContinuousAlternatingMap.ext fun v =>
        map_add (wedgeAt (v ∘ slots j) A) B B')
    (by
      intro a A B
      exact ContinuousAlternatingMap.ext fun v =>
        map_smul (wedgeAt (v ∘ slots j) A) a B)

lemma mulL_eq (A : Fibre E 2) (B : Fibre E j) : mulL A B = mul A B := rfl

lemma mul_area (l r : E →L[ℝ] ℝ) (F : Fibre E j) :
    mulL (area l r) F = out l (out r F) :=
  mul_outer l r _ F (area_apply _ _)

lemma out_swap (l r : E →L[ℝ] ℝ) (F : Fibre E j) :
    out l (out r F) = -out r (out l F) := by
  have h : area l r = -area r l := by
    apply ContinuousAlternatingMap.ext
    intro v
    obtain ⟨x,y,rfl⟩ : ∃ (x y : E), v = ![x,y] := by
      exact ⟨v 0,v 1,by funext i; fin_cases i <;> rfl⟩
    rw [ContinuousAlternatingMap.neg_apply,area_apply,area_apply]
    push_cast
    ring
  rw [← mul_area,← mul_area,h,map_neg,LinearMap.neg_apply]
end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι]

lemma reverse_two (A : Fibre E 2) (x y : E) : A ![y,x] = -A ![x,y] := by
  have h := A.toAlternatingMap.map_swap ![x,y] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show ![x,y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y,x] by
    funext i; fin_cases i <;> rfl] at h
  exact h

lemma read_two (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ x, ∑ i, (l i x) • e i = x) (A : Fibre E 2) (x y : E) :
    ∑ i, ∑ k, A ![e i,e k] * ((l i x : ℂ) * (l k y : ℂ)) = A ![x,y] := by
  have ev (u v : E) : A ![u,v] = (A.curryLeft u) ![v] := rfl
  conv_rhs => rw [ev,← h x]
  simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,Complex.real_smul]
  apply Finset.sum_congr rfl
  intro i _
  have ev' (v : E) : (A.curryLeft (e i)) ![v] =
      ((A.curryLeft (e i)).curryLeft v) ![] := rfl
  conv_rhs => rw [ev',← h y]
  simp only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,Complex.real_smul, Finset.mul_sum,ev,ev']
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma decompose (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ x, ∑ i, (l i x) • e i = x) (A : Fibre E 2) :
    ∑ i, ∑ k, A ![e i, e k] • area (l i) (l k) = (2:ℂ) • A := by
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨x,y,rfl⟩ : ∃ (x y : E), v = ![x,y] :=
    ⟨v 0,v 1,by funext i; fin_cases i <;> rfl⟩
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,area_apply,Complex.ofReal_sub,Complex.ofReal_mul,mul_sub,Finset.sum_sub_distrib]
  rw [read_two e l h A x y,read_two e l h A y x,reverse_two A x y]
  ring

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E]

lemma by_area {V : Type} [AddCommGroup V] [Module ℂ V]
    (F G : Fibre E 2 →ₗ[ℂ] V)
    (test : ∀ l r : E →L[ℝ] ℝ, F (area l r) = G (area l r)) (A : Fibre E 2) :
    F A = G A := by
  let e := Module.finBasis ℝ E
  have dec := decompose e (fun i => (e.coord i).toContinuousLinearMap) e.sum_repr A
  apply (smul_right_injective V (show (2:ℂ) ≠ 0 by norm_num))
  change (2:ℂ) • F A = (2:ℂ) • G A
  rw [← map_smul,← map_smul,← dec]
  simp only [map_sum,map_smul,test]

lemma mul_out (A : Fibre E 2) (l : E →L[ℝ] ℝ) (B : Fibre E j) :
    mulL A (out l B) = out l (mulL A B) := by
  refine by_area (mulL.flip (out l B)) ((out l).comp (mulL.flip B)) ?_ A
  intro r t
  change mulL (area r t) (out l B) = out l (mulL (area r t) B)
  rw [mul_area,mul_area,out_swap t l B,map_neg,out_swap r l,neg_neg]

lemma mul_unit0 (A : Fibre E 2) : mulL A unit0 = A := by
  refine by_area (mulL.flip unit0) LinearMap.id ?_ A
  intro r t
  exact mul_area _ _ _

lemma mul_exchange (A B : Fibre E 2) (F : Fibre E j) :
    mulL A (mulL B F) = mulL B (mulL A F) := by
  refine by_area ((mulL A).comp (mulL.flip F)) (mulL.flip (mulL A F)) ?_ B
  intro r t
  change mulL A (mulL (area r t) F) = mulL (area r t) (mulL A F)
  rw [mul_area,mul_area,mul_out,mul_out]

lemma mulL_comm (A B : Fibre E 2) : mulL A B = mulL B A := by
  simpa only [mul_unit0] using mul_exchange A B unit0

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι]

def triple (l : ι → E →L[ℝ] ℝ) (B : Fibre E j) (T : ι → ι → ι → ℂ) :
    Fibre E (j+3) :=
  ∑ i, ∑ a, ∑ b, T i a b • out (l i) (out (l a) (out (l b) B))

lemma triple_reverse (l : ι → E →L[ℝ] ℝ) (B : Fibre E j) (T : ι → ι → ι → ℂ) :
    triple l B (fun i a b => T a i b) = -triple l B T := by
  unfold triple
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [out_swap (l a) (l i),smul_neg]

lemma triple_rotate (l : ι → E →L[ℝ] ℝ) (B : Fibre E j) (T : ι → ι → ι → ℂ) :
    triple l B (fun i a b => T b i a) = triple l B T := by
  unfold triple
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [out_swap (l b) (l i),map_neg,out_swap (l a) (l i),neg_neg]

lemma triple_zero (l : ι → E →L[ℝ] ℝ) (B : Fibre E j) (T : ι → ι → ι → ℂ)
    (h : ∀ i a b, T i a b - T a i b + T b i a = 0) : triple l B T = 0 := by
  have he : triple l B T - triple l B (fun i a b => T a i b) +
      triple l B (fun i a b => T b i a) = 0 := by
    unfold triple
    simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    have hh : T a i b = T i a b + T b i a := by
      rw [← sub_eq_zero,← neg_eq_zero]
      convert h i a b using 1
      abel
    rw [hh]
    module
  rw [triple_reverse l B T,triple_rotate l B T] at he
  have e : (3:ℂ) • triple l B T = 0 := by
    rw [← he]
    module
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma frame_ext (e : ι → F) (l : ι → F →L[ℝ] ℝ) (h : ∀ x, ∑ i, (l i x) • e i = x)
    (D : F →L[ℝ] E) (α : AmbientForm E j) (p : E) (v : Fin (j+1) → F) :
    extDeriv α p (fun i => D (v i)) =
      (∑ a, out (l a) ((fderiv ℝ α p (D (e a))).compContinuousLinearMap D)) v := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.sum_apply]
  simp_rw [out_apply]
  rw [Finset.sum_comm (f := fun a i =>
    ((-1:ℝ)^i.val * l a (v i)) •
      ((fderiv ℝ α p (D (e a))).compContinuousLinearMap D) (i.removeNth v))]
  apply Finset.sum_congr rfl
  intro i _
  have he : fderiv ℝ α p (D (v i)) =
      ∑ a, l a (v i) • fderiv ℝ α p (D (e a)) := by
    conv_lhs => rw [← h (v i)]
    simp only [map_sum,map_smul]
  rw [he,ContinuousAlternatingMap.sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousAlternatingMap.smul_apply,mul_smul,← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

lemma cyclic_ext (D : F →L[ℝ] E) (α : AmbientForm E 2) (p : E)
    (hc : ∀ v : Fin 3 → F, extDeriv α p (fun i => D (v i)) = 0)
    (x y z : F) :
    (fderiv ℝ α p (D x)).compContinuousLinearMap D ![y,z] -
    (fderiv ℝ α p (D y)).compContinuousLinearMap D ![x,z] +
    (fderiv ℝ α p (D z)).compContinuousLinearMap D ![x,y] = 0 := by
  have h := hc ![x,y,z]
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_three] at h
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,neg_one_sq,
    one_smul,neg_one_smul] at h
  rw [sub_eq_add_neg]
  have h0 : (0 : Fin 3).removeNth (fun i => D (![x,y,z] i)) = D ∘ ![y,z] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth (fun i => D (![x,y,z] i)) = D ∘ ![x,z] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth (fun i => D (![x,y,z] i)) = D ∘ ![x,y] := by
    funext i; fin_cases i <;> rfl
  rw [h0,h1,h2] at h
  exact h

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι]

lemma left_cyclic (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ x, ∑ i, (l i x) • e i = x) (B : Fibre E j) (A : ι → Fibre E 2)
    (hc : ∀ i a b, A i ![e a,e b] - A a ![e i,e b] + A b ![e i,e a] = 0) :
    ∑ i, out (l i) (mulL (A i) B) = 0 := by
  let T := fun i a b => A i ![e a,e b]
  have eq (i : ι) : (2:ℂ) • out (l i) (mulL (A i) B) =
      ∑ a, ∑ b, T i a b • out (l i) (out (l a) (out (l b) B)) := by
    have w := congrArg (fun F => out (l i) (mulL F B)) (decompose e l h (A i))
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,mul_area] at w
    exact w.symm
  have u : (2:ℂ) • (∑ i, out (l i) (mulL (A i) B)) = 0 := by
    rw [Finset.smul_sum]
    simp_rw [eq]
    exact triple_zero l B T hc
  exact (smul_eq_zero.mp u).resolve_left (by norm_num)

lemma mul_natural {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : F →L[ℝ] E) (A : Fibre E 2) (B : Fibre E j) :
    (mulL A B).compContinuousLinearMap D =
      mulL (A.compContinuousLinearMap D) (B.compContinuousLinearMap D) := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact (wedge_comp A B (v ∘ slots j) D).symm

variable [FiniteDimensional ℝ E]

def makeProduct {P Q R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    (C : P →ₗ[ℝ] Q →ₗ[ℝ] R) : P →L[ℝ] Q →L[ℝ] R :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp C).toContinuousLinearMap

def mulC : Fibre E 2 →L[ℝ] Fibre E j →L[ℝ] Fibre E (j+2) :=
  letI := OfAnalytic.alternating_finite (E := E) (F := ℂ) j
  letI := OfAnalytic.alternating_finite (E := E) (F := ℂ) 2
  let C : Fibre E 2 →ₗ[ℝ] Fibre E j →ₗ[ℝ] Fibre E (j+2) :=
    (LinearMap.restrictScalarsₗ ℝ ℂ _ _ ℝ).comp (mulL.restrictScalars ℝ)
  makeProduct C

lemma smooth_mul {α : AmbientForm E 2} {β : AmbientForm E j}
    (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (fun p => mulL (α p) (β p)) :=
  by
    have q := ((mulC (j := j) (E := E)).contDiff.comp ha).clm_apply hb
    exact q

lemma deriv_mul {α : AmbientForm E 2} {β : AmbientForm E j}
    (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) (x y : E) :
    fderiv ℝ (fun p => mulL (α p) (β p)) x y =
      mulL (α x) (fderiv ℝ β x y) + mulL (fderiv ℝ α x y) (β x) := by
  have h := (mulC.hasFDerivAt_of_bilinear ((ha.differentiable (by simp) x).hasFDerivAt)
    ((hb.differentiable (by simp) x).hasFDerivAt)).fderiv
  exact congrArg (fun D : E →L[ℝ] Fibre E (j+2) => D y) h

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma closed_mul_on {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {α : AmbientForm E 2} {β : AmbientForm E j}
    (ha : ContDiff ℝ ∞ α) (hb : ContDiff ℝ ∞ β) (D : F →L[ℝ] E) (p : E)
    (hA : ∀ v : Fin 3 → F, extDeriv α p (fun i => D (v i)) = 0)
    (hB : ∀ v : Fin (j+1) → F, extDeriv β p (fun i => D (v i)) = 0)
    (v : Fin (j+3) → F) :
    extDeriv (fun x => mulL (α x) (β x)) p (fun i => D (v i)) = 0 := by
  let e := Module.finBasis ℝ F
  let l := fun i => (e.coord i).toContinuousLinearMap
  have h : ∀ x, ∑ i, l i x • e i = x := e.sum_repr
  let A := (α p).compContinuousLinearMap D
  let B := (β p).compContinuousLinearMap D
  let a := fun i => (fderiv ℝ α p (D (e i))).compContinuousLinearMap D
  let b := fun i => (fderiv ℝ β p (D (e i))).compContinuousLinearMap D
  have eq : ∑ i, out (l i) (b i) = 0 := by
    apply ContinuousAlternatingMap.ext
    intro w
    exact (frame_ext e l h D β p w).symm.trans (hB w)
  have ea : ∑ i, out (l i) (mulL (a i) B) = 0 :=
    left_cyclic e l h B a fun i k m => cyclic_ext D α p hA (e i) (e k) (e m)
  have eb : ∑ i, out (l i) (mulL A (b i)) = 0 := by
    simp_rw [← mul_out,← map_sum,eq,map_zero]
  rw [frame_ext e l h]
  have he (i) :
      (fderiv ℝ (fun x => mulL (α x) (β x)) p (D (e i))).compContinuousLinearMap D =
        mulL A (b i) + mulL (a i) B := by
    have line (C G : Fibre E (j+2)) :
        (C + G).compContinuousLinearMap D =
          C.compContinuousLinearMap D + G.compContinuousLinearMap D :=
      map_add (ContinuousAlternatingMap.compContinuousLinearMapCLM D) C G
    rw [deriv_mul ha hb,line,mul_natural,mul_natural]
  simp only [he,map_add,Finset.sum_add_distrib,ea,eb,add_zero]
  rfl

theorem closed_mul {α : AmbientForm (HSpace n) 2} {β : AmbientForm (HSpace n) j}
    (ha : Closed d X α) (hb : Closed d X β) :
    Closed d X (fun x => mulL (α x) (β x)) := by
  have H := contDiff_infty.mpr ha.1
  have H' := contDiff_infty.mpr hb.1
  refine ⟨contDiff_infty.mp (smooth_mul H H'),?_⟩
  intro U g hg u hu v
  exact closed_mul_on H H' (fderiv ℝ (fun t => projPt (g t)) u) (projPt (g u))
    (ha.2 U g hg u hu) (hb.2 U g hg u hu) v

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes.W863ProjectiveAtlas

def prodF : AmbientForm E 2 →ₗ[ℂ] AmbientForm E j →ₗ[ℂ] AmbientForm E (j+2) :=
  LinearMap.mk₂ ℂ (fun A B p => mulL (A p) (B p))
    (by intro A C B; funext p; simp only [Pi.add_apply,map_add,LinearMap.add_apply])
    (by intro a A B; funext p; simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply])
    (by intro A B C; funext p; simp only [Pi.add_apply,map_add])
    (by intro a A B; funext p; simp only [Pi.smul_apply,map_smul])

lemma prodF_apply (A : AmbientForm E 2) (B : AmbientForm E j) (p : E) :
    prodF A B p = mulL (A p) (B p) := rfl

lemma prod_exchange [FiniteDimensional ℝ E]
    (A B : AmbientForm E 2) (C : AmbientForm E j) :
    prodF A (prodF B C) = prodF B (prodF A C) := funext fun _ => mul_exchange _ _ _

lemma prod_closed {A : AmbientForm (HSpace n) 2} {B : AmbientForm (HSpace n) j}
    (ha : Closed d X A) (hb : Closed d X B) :
    Closed d X (prodF A B) := closed_mul ha hb

lemma prod_chart (A : AmbientForm (HSpace n) 2) (B : AmbientForm (HSpace n) j)
    (c : Data d X) (u : HChartSpace d) :
    chartForm c (prodF A B) u = mulL (chartForm c A u) (chartForm c B u) :=
  mul_natural (fderiv ℝ c.geom u) _ _

def powF (A B : AmbientForm E 2) (m : ℕ) : AmbientForm E (2*(1+m)) :=
  fun p => power (A p) (B p) m

lemma powF_step (A B : AmbientForm E 2) (m : ℕ) :
    powF A B (m+1) = prodF A (powF A B m) := rfl

lemma powF_chart (A B : AmbientForm (HSpace n) 2) (c : Data d X) (u : HChartSpace d) (m : ℕ) :
    chartForm c (powF A B m) u = power (chartForm c A u) (chartForm c B u) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [powF_step, prod_chart, ih]; rfl

lemma powF_closed {A B : AmbientForm (HSpace n) 2} (ha : Closed d X A)
    (hb : Closed d X B) (m : ℕ) : Closed d X (powF A B m) := by
  induction m with
  | zero => exact hb
  | succ m ih => exact prod_closed ha ih

def same (X : Set (HSpace n)) (A B : AmbientForm (HSpace n) 2) : Prop :=
  ∀ c, OK X c → period A c = period B c

lemma vanishes_sub {A B : AmbientForm (HSpace n) 2}
    (ha : Closed d X A) (hb : Closed d X B) (hs : same X A B) :
    Vanishes X (A-B) := by
  intro c ic sc zc
  have hc : OK X c := ⟨ic, sc, zc⟩
  let u : closedSpace d X 2 := ⟨A,ha⟩
  let v : closedSpace d X 2 := ⟨B,hb⟩
  let T := coordinates (r := 1) d X (fun _ => c) (fun _ => hc)
  change T (u-v) 0 = 0
  exact (congrFun (map_sub T u v) 0).trans (sub_eq_zero.mpr (hs c hc))

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes.W863ProjectiveAtlas

def identityForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AmbientForm E 0 := fun _ => unit0

lemma identity_closed : Closed d X (identityForm (HSpace n)) := by
  refine ⟨fun _ => contDiff_const,?_⟩
  intro U g hg u hu v
  unfold identityForm
  rw [extDeriv,fderiv_const_apply]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin,map_zero]
  rfl

lemma one_factor [FiniteDimensional ℝ E] (A : AmbientForm E 2) :
    prodF A (identityForm E) = A := funext fun _ => mul_unit0 _

variable {w : Windows d X} {e : BasisAt d (j+2)} {L : Pairing n (j+2)}

lemma to_wedge (A : Fibre E 2) (B : Fibre E j) (v : Slots j → E) :
    wedge A B v = mulL A B (v ∘ (slots j).symm) := by
  rw [mulL_eq,mul_apply]
  simp [Function.comp_def]

lemma pair_exchange (h : Integrates w e L)
    {A B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) j}
    (ha : Closed d X A) (hb : Closed d X B) (hc : Closed d X C) :
    L A (prodF B C) = L B (prodF A C) := by
  rw [h _ _ (contDiff_infty.mpr ha.1) (contDiff_infty.mpr (prod_closed hb hc).1),
      h _ _ (contDiff_infty.mpr hb.1) (contDiff_infty.mpr (prod_closed ha hc).1)]
  apply Finset.sum_congr rfl
  intro i _
  have heq : (w.W i).read e A (prodF B C) = (w.W i).read e B (prodF A C) := by
    funext u
    by_cases hu : u ∈ (w.W i).c.U
    · simp only [Window.read,indicator_of_mem hu,volAt_eq,prod_chart,to_wedge]
      rw [mul_exchange]
    simp only [Window.read,indicator_of_notMem hu]
  rw [heq]

def Stable (d : ℕ) (X : Set (HSpace n)) (j : ℕ)
    (P : AmbientForm (HSpace n) (j+2) → ℂ) : Prop :=
  ∀ (A B : AmbientForm (HSpace n) 2) (C : AmbientForm (HSpace n) j),
    Closed d X A → Closed d X B → Closed d X C → same X A B →
      P (prodF A C) = P (prodF B C)

lemma main_stable (hX : SmoothProj n d X) (h : Integrates w e L)
    {G : AmbientForm (HSpace n) 2} (hg : Closed d X G) :
    Stable d X j (L G) := by
  intro A B C ha hb hc hs
  rw [pair_exchange h hg ha hc,pair_exchange h hg hb hc]
  have hd : Closed d X (A-B) := (closedSpace d X 2).sub_mem ha hb
  have he := exact_of_vanishes hX (contDiff_infty.mpr hd.1) (vanishes_sub ha hb hs)
  obtain ⟨R⟩ := has_tube hX
  have H := h.stokes hX R _ _ hd (prod_closed hg hc) he
  exact sub_eq_zero.mp ((LinearMap.congr_fun (map_sub L A B) (prodF G C)).symm.trans H)

lemma Stable.down {P : AmbientForm (HSpace n) (j+2+2) → ℂ}
    (h : Stable d X (j+2) P) {G : AmbientForm (HSpace n) 2} (hg : Closed d X G) :
    Stable d X j (P ∘ prodF G) := by
  intro A B C ha hb hc hs
  simp only [Function.comp_apply]
  rw [prod_exchange G A,prod_exchange G B]
  exact h A B _ ha hb (prod_closed hg hc) hs

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def powerStable (d : ℕ) (X : Set (HSpace n)) :
    ∀ m, (AmbientForm (HSpace n) (2*(1+m)) → ℂ) → Prop
  | 0 => Stable d X 0
  | m+1 => Stable d X (2*(1+m))

lemma powerStable.down {m : ℕ} {P : AmbientForm (HSpace n) (2*(1+(m+1))) → ℂ}
    (h : powerStable d X (m+1) P) {G : AmbientForm (HSpace n) 2} (hg : Closed d X G) :
    powerStable d X m (P ∘ prodF G) := by
  cases m with
  | zero => exact Stable.down (j := 0) h hg
  | succ m => exact Stable.down (j := 2*(1+m)) h hg

lemma powerStable.equiv {m : ℕ} {P : AmbientForm (HSpace n) (2*(1+m)) → ℂ}
    (h : powerStable d X m P)
    {A B A' B' : AmbientForm (HSpace n) 2}
    (ha : Closed d X A) (hb : Closed d X B) (ha' : Closed d X A') (hb' : Closed d X B')
    (ua : same X A A') (ub : same X B B') :
    P (powF A B m) = P (powF A' B' m) := by
  induction m with
  | zero =>
    have r := h B B' _ hb hb' identity_closed ub
    rw [one_factor,one_factor] at r
    exact r
  | succ m ih =>
    rw [powF_step,powF_step]
    exact (h A A' _ ha ha' (powF_closed ha hb m) ua).trans (ih (h.down ha'))

lemma power_equiv {m : ℕ} {w : Windows d X}
    {e : BasisAt d (2*(1+m))} {L : Pairing n (2*(1+m))}
    (hX : SmoothProj n d X) (h : Integrates w e L)
    {G A B A' B' : AmbientForm (HSpace n) 2}
    (hg : Closed d X G) (ha : Closed d X A) (hb : Closed d X B)
    (ha' : Closed d X A') (hb' : Closed d X B')
    (ua : same X A A') (ub : same X B B') :
    L G (powF A B m) = L G (powF A' B' m) := by
  have hp : powerStable d X m (L G) := by
    cases m with
    | zero => exact main_stable (j := 0) hX h hg
    | succ m => exact main_stable (j := 2*(1+m)) hX h hg
  exact hp.equiv ha hb ha' hb' ua ub

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes.W863ProjectiveAtlas
open OfAnalytic

lemma chart_nonzero (hX : SmoothProj n d X) {A : AmbientForm (HSpace n) 2}
    (h : ¬Vanishes X A) : ∃ (c : Data d X) (u : HChartSpace d), u ∈ c.U ∧ chartForm c A u ≠ 0 := by
  by_contra! hn
  apply h
  obtain ⟨R⟩ := has_tube hX
  apply vanishes_of_exact hX
  refine ⟨0,contDiff_const,?_⟩
  intro U g hg u hu v
  have hz : ∀ (c : Data d X) y, y ∈ c.U → ∀ t, chartForm c A y t = 0 := by
    intro c y hy t
    rw [hn c y hy]
    rfl
  dsimp only
  rw [chart_to_lifts hX R hz hg u hu v]
  simp [extDeriv]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin,map_zero]
  rfl

variable {w : Windows d X} {e : BasisAt d j} {L : Pairing n j}
  {G : AmbientForm (HSpace n) 2} {η : AmbientForm (HSpace n) j}

lemma integral_real (hX : SmoothProj n d X) (h : Integrates w e L)
    (hg : ContDiff ℝ ∞ G) (hη : ContDiff ℝ ∞ η) :
    (L G η).re = integralD w (fun c u => (volAt e c u G η).re) := by
  rw [h G η hg hη,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  let W := w.W i
  have hi : Integrable (W.read e G η) := (W.read_test hX e hg hη).integrable (W.compact_chart hX)
  have hr : (∫ u, W.read e G η u).re = ∫ u, (W.read e G η u).re :=
    (Complex.reCLM.integral_comp_comm hi).symm
  refine hr.trans ?_
  congr 1
  funext u
  by_cases hu : u ∈ W.c.U
  · simp only [readD,Window.read,W,indicator_of_mem hu,Complex.smul_re,smul_eq_mul]
  simp only [readD,Window.read,W,indicator_of_notMem hu,Complex.zero_re]

theorem positive_reading (hX : SmoothProj n d X) (h : Integrates w e L) (hw : Positive w)
    (hg : Closed d X G) (hη : Closed d X η)
    (hn : ∀ (c : Data d X) u, u ∈ c.U → 0 ≤ (volAt e c u G η).re)
    {c : Data d X} {x : HChartSpace d} (hx : x ∈ c.U)
    (hpos : 0 < (volAt e c x G η).re) : 0 < (L G η).re := by
  obtain ⟨R⟩ := has_tube hX
  have ha := contDiff_infty.mpr hg.1
  have hb := contDiff_infty.mpr hη.1
  rw [integral_real hX h ha hb]
  refine integralD_strict R hX w hw ?_ hn hx hpos
  constructor
  · intro b y hy
    exact Complex.reCLM.contDiff.contDiffAt.comp y (volAt_smooth e b G η ha hb hy)
  intro S b f y hy
  rw [volAt_switch e b f G η S hy,Complex.smul_re,smul_eq_mul]

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]

lemma powF_scale (A B : AmbientForm E 2) (m : ℕ) (z : ℂ) :
    powF A (z • B) m = z • powF A B m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [powF_step,ih,powF_step,map_smul]

/-- Continuity of a polynomial on a finite family of forms.
No topology is imposed on the full space of smooth forms. -/
lemma powF_cont (A : U →ₗ[ℂ] AmbientForm E 2) (m : ℕ)
    (P : AmbientForm E (2*(1+m)) →ₗ[ℂ] ℂ) :
    Continuous (fun p : U × U => P (powF (A p.1) (A p.2) m)) := by
  induction m with
  | zero => exact (P.comp A).continuous_of_finiteDimensional.comp continuous_snd
  | succ m ih =>
    let b := Module.finBasis ℂ U
    let R := fun i => P.comp (prodF (A (b i)))
    have he (p : U × U) :
        P (powF (A p.1) (A p.2) (m+1)) =
          ∑ i, b.coord i p.1 * R i (powF (A p.1) (A p.2) m) := by
      rw [powF_step]
      have ex : A p.1 = ∑ i, b.coord i p.1 • A (b i) := by
        conv_lhs => rw [← b.sum_repr p.1]
        simp only [map_sum,map_smul,Module.Basis.coord_apply]
      nth_rw 1 [ex]
      simp only [R,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,smul_eq_mul]
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ =>
      ((b.coord i).continuous_of_finiteDimensional.comp continuous_fst).mul (ih (R i))

lemma open_tests {I : Type} {m : ℕ}
    (A : U →ₗ[ℂ] AmbientForm E 2)
    (P : I → AmbientForm E (2*(1+m)) →ₗ[ℂ] ℂ) {u : U}
    (h : ∀ v ≠ 0, ∃ i, P i (powF (A u) (A v) m) ≠ 0) :
    ∀ᶠ w in 𝓝 u, ∀ v ≠ 0, ∃ i, P i (powF (A w) (A v) m) ≠ 0 := by
  let : ProperSpace U := FiniteDimensional.proper ℂ U
  have ht : ∀ᶠ w in 𝓝 u, ∀ v ∈ Metric.sphere (0:U) 1,
      ∃ i, P i (powF (A w) (A v) m) ≠ 0 := by
    apply (isCompact_sphere (0:U) 1).eventually_forall_of_forall_eventually
    intro v hv
    obtain ⟨i,hi⟩ := h v (by intro hz; simp [hz] at hv)
    filter_upwards [((powF_cont A m (P i)).continuousAt (x := (u,v))).eventually
      (isOpen_ne.mem_nhds hi)] with p hp
    exact ⟨i,hp⟩
  filter_upwards [ht] with w hw
  intro v hv
  obtain ⟨i,hi⟩ := hw ((‖v‖⁻¹ : ℂ) • v) (by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hv)
  refine ⟨i,fun eq => hi ?_⟩
  rw [map_smul,powF_scale,map_smul,eq,smul_zero]

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open OfAnalytic

/-- Pointwise approximation on the rational vector space of real numbers.
The coordinate maps themselves need have no analytic regularity. -/
lemma rational_maps :
    ∃ q : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x, Tendsto (fun i => (q i x : ℝ)) atTop (𝓝 x) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  choose u _ _ hu using fun i => Real.exists_seq_rat_strictMono_tendsto (b i)
  let q := fun m => b.constr ℚ (fun i => u i m)
  refine ⟨q,?_⟩
  intro x
  have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    simpa only [q,Module.Basis.constr_basis] using hu i
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add,Rat.cast_add] using hx.add hy
  | smul a y _ hy =>
    have he (i : ℕ) : (q i (a • y) : ℝ) = (a : ℝ) * q i y := by
      rw [map_smul,smul_eq_mul,Rat.cast_mul]
    simp_rw [he]
    rw [Rat.smul_def]
    exact tendsto_const_nhds.mul hy

lemma fs_real (c : Chain 2 (HSpace n)) : (period (fs n) c).im = 0 := by
  have ht (s : Simplex 2 (HSpace n)) : (simplexPeriod (fs n) s).im = 0 := by
    let g := simplexExtension s
    change (∫ x in OMA.S_wp_hodge_conjecture.stdSimplex 2,
      (((FS.fubini_study n).choose (g x) (fun i =>
        fderiv ℝ g x (Pi.single i (1:ℝ)))) : ℂ)).im = 0
    rw [integral_complex_ofReal,Complex.ofReal_im]
  unfold period Finsupp.sum
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [Complex.mul_im,ht]

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {m : ℕ}

/-- Nondegeneracy tested by ordinary closed two-forms after multiplying
with the m-th power of a chosen two-form. -/
def Detects (d : ℕ) (X : Set (HSpace n)) (m : ℕ)
    (L : Pairing n (2*(1+m))) (A : AmbientForm (HSpace n) 2) : Prop :=
  ∀ B, Closed d X B → ¬Vanishes X B →
    ∃ G : AmbientForm (HSpace n) 2, Closed d X G ∧ L G (powF A B m) ≠ 0

abbrev ZTwo (d : ℕ) (X : Set (HSpace n)) := ↥(closedSpace d X 2)

lemma zclosed (B : ZTwo d X) : Closed d X B.val := B.property

lemma fixed_coordinates (hX : SmoothProj n d X) :
    ∃ (r : ℕ) (c : Fin r → Chain 2 (HSpace n)) (hc : ∀ i, OK X (c i)),
    ∀ A B : ZTwo d X, coordinates d X c hc A = coordinates d X c hc B →
        same X A.val B.val := by
  obtain ⟨r,c,hc,he⟩ := detecting_list hX 1
  refine ⟨r,c,hc,?_⟩
  intro A B h
  have h' : ∀ i, period (A-B).val (c i) = 0 := by
    intro i
    change coordinates d X c hc (A-B) i = 0
    rw [map_sub (coordinates d X c hc) A B,h,sub_self]
    rfl
  intro v hv
  have eq := he _ (zclosed (A-B)) h' v hv
  let T := coordinates (r := 1) d X (fun _ => v) (fun _ => hv)
  have t : (T A - T B) 0 = 0 := (congrFun (map_sub T A B) 0).symm.trans eq
  exact sub_eq_zero.mp t

lemma coordinates_nonzero {r : ℕ} {c : Fin r → Chain 2 (HSpace n)}
    {hc : ∀ i, OK X (c i)} (A : ZTwo d X)
    (h : (coordinates d X c hc).rangeRestrict A ≠ 0) : ¬Vanishes X A.val := by
  intro he
  apply h
  apply Subtype.ext
  funext i
  exact he _ (hc i).1 (hc i).2.1 (hc i).2.2

lemma nonzero_coordinates {T : ZTwo d X →ₗ[ℂ] (Fin j → ℂ)}
    (hk : ∀ A B : ZTwo d X, T A = T B → same X A.val B.val)
    (A : ZTwo d X) (h : ¬Vanishes X A.val) : T.rangeRestrict A ≠ 0 := by
  intro he
  have hh : T A = T 0 := (congrArg Subtype.val he).trans (map_zero T).symm
  apply h
  intro c ic sc zc
  rw [hk A 0 hh c ⟨ic,sc,zc⟩]
  let u := coordinates (r := 1) d X (fun _ => c) (fun _ => ⟨ic,sc,zc⟩)
  exact congrFun (map_zero u) 0

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {m : ℕ} {w : Windows d X} {e : BasisAt d (2*(1+m))}
  {L : Pairing n (2*(1+m))}

/-- Detection persists for a single nearby form, simultaneously against
all the closed two-forms having at least one nonzero rational period. -/
theorem detect_perturb (hX : SmoothProj n d X) (hl : Integrates w e L)
    (A : ZTwo d X) (ha : Detects d X m L A.val) (B : ℕ → ZTwo d X)
    (hB : ∀ c, OK X c → Tendsto (fun i => period (B i).val c) atTop (𝓝 (period A.val c))) :
    ∀ᶠ i in atTop, Detects d X m L (B i).val := by
  obtain ⟨r,c,hc,hk⟩ := fixed_coordinates hX
  let T := coordinates d X c hc
  obtain ⟨R,hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let F := (closedSpace d X 2).subtype.comp R
  let P := fun G : ZTwo d X => L G.val
  have sameR (v : ZTwo d X) : same X (F (T.rangeRestrict v)) v.val :=
    hk (R (T.rangeRestrict v)) v (congrArg Subtype.val (LinearMap.congr_fun hR _))
  have tests : ∀ v : T.range, v ≠ 0 →
      ∃ G : ZTwo d X, P G (powF (F (T.rangeRestrict A)) (F v) m) ≠ 0 := by
    intro v hv
    have hrv : T.rangeRestrict (R v) ≠ 0 := (LinearMap.congr_fun hR v).trans_ne hv
    obtain ⟨G,hg,hn⟩ := ha (F v) (zclosed (R v)) (coordinates_nonzero (R v) hrv)
    refine ⟨⟨G,hg⟩,?_⟩
    exact (power_equiv hX hl hg (zclosed (R _)) (zclosed (R v)) (zclosed A)
      (zclosed (R v)) (sameR A) (fun _ _ => rfl)).trans_ne hn
  have ht : Tendsto (fun i => T.rangeRestrict (B i)) atTop (𝓝 (T.rangeRestrict A)) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mpr (fun j => hB (c j) (hc j))
  filter_upwards [ht.eventually (open_tests F P tests)] with i hi
  intro C hC hn
  let a : ZTwo d X := ⟨C,hC⟩
  obtain ⟨G,hg⟩ := hi (T.rangeRestrict a) (nonzero_coordinates hk a hn)
  refine ⟨G.val,zclosed G,?_⟩
  exact (power_equiv hX hl (zclosed G) (zclosed (R (T.rangeRestrict (B i))))
    (zclosed (R (T.rangeRestrict a))) (zclosed (B i)) hC (sameR _) (sameR a)).symm.trans_ne hg

end OMA.Kahl
end

/-!
# Charts and finite local weights for the entire projective space

The quotient-coordinate calculations generalize the two-coordinate
formulas in HodgeRetract.lean. For connectedness and the uniform tube we
use the projector regularity and retraction results in CupCore, credited
there to @William7743 and the preceding sources. The partition identity
is Mathlib's finite ordered product formula.
-/

noncomputable section

open OMA.S_wp_hodge_conjecture VerifiedStokes Set Filter
open scoped BigOperators ContDiff Topology

namespace OMA.CupCover

/-- All projective points, in the Hermitian projector model. -/
def P (n : ℕ) : Set (HSpace n) :=
  {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x}

lemma alg (n : ℕ) : ProjAlg n (P n) := by
  refine ⟨∅, by simp, ?_⟩
  simp [P]

lemma compact (n : ℕ) : IsCompact (P n) := PairCompact.projective_compact (alg n)

lemma connected (n : ℕ) : IsConnected (P n) := by
  have hr : 1 < Module.rank ℝ (Fin (n+1) → ℂ) := by
    rw [← Module.finrank_eq_rank]
    have h : Module.finrank ℝ (Fin (n+1) → ℂ) = (n+1) * 2 := by
      simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    rw [h]
    exact_mod_cast (show 1 < (n+1) * 2 by omega)
  change IsConnected ((projPt (n := n)) '' {0}ᶜ)
  apply (isConnected_compl_singleton_of_one_lt_rank hr 0).image
  intro z hz
  exact (W863SmoothChartLift.contDiffAt_projPt (show z ≠ 0 from hz) ∞).continuousAt.continuousWithinAt

section Charts

variable {n : ℕ} (i : Fin (n+1))

private def lift (u : HChartSpace n) : Fin (n+1) → ℂ :=
  i.insertNth (α := fun _ => ℂ) 1 u

private lemma lift_ne (u : HChartSpace n) : lift i u ≠ 0 := by
  intro e
  simpa [lift] using congrFun e i

private lemma lift_diff : Differentiable ℂ (lift i) := by
  intro u
  apply differentiableAt_pi.mpr
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [lift]
  · intro k
    simp only [lift, Fin.insertNth_apply_succAbove]
    fun_prop

private def ratio (x : HSpace n) : HChartSpace n :=
  fun k => x (i.succAbove k, i) / x (i,i)

private lemma ratio_diff {x : HSpace n} (hx : x (i,i) ≠ 0) :
    DifferentiableAt ℝ (ratio i) x := by
  have c (a : Fin (n+1) × Fin (n+1)) :
      DifferentiableAt ℝ (fun y : HSpace n => y a) x := by fun_prop
  apply differentiableAt_pi.mpr
  intro k
  simp only [ratio, div_eq_mul_inv]
  exact (c _).mul ((c _).inv hx)

private lemma diag_ne {z : Fin (n+1) → ℂ} (hz : z i ≠ 0) :
    projPt z (i,i) ≠ 0 :=
  div_ne_zero (mul_ne_zero hz (star_ne_zero.mpr hz))
    (PairCompact.normSum_ne_zero' (show z ≠ 0 from fun e => hz (congrFun e i)))

private lemma ratio_proj {z : Fin (n+1) → ℂ} (hz : z i ≠ 0) (k : Fin n) :
    ratio i (projPt z) k = z (i.succAbove k) / z i := by
  have hd := PairCompact.normSum_ne_zero' (show z ≠ 0 from fun e => hz (congrFun e i))
  have hs := star_ne_zero.mpr hz
  simp only [ratio, projPt]
  field_simp

private lemma left_inv (u : HChartSpace n) : ratio i (projPt (lift i u)) = u := by
  funext k
  rw [ratio_proj i (by simp [lift])]
  simp [lift]

private lemma right_inv {z : Fin (n+1) → ℂ} (hz : z i ≠ 0) :
    projPt (lift i (ratio i (projPt z))) = projPt z := by
  have e : lift i (ratio i (projPt z)) = (z i)⁻¹ • z := by
    apply funext
    rw [Fin.forall_iff_succAbove i]
    constructor
    · simp [lift, hz]
    · intro k
      simp [lift, ratio_proj i hz, div_eq_mul_inv, mul_comm]
  rw [e]
  exact PairCompact.projPt_smul _ (inv_ne_zero hz)

private lemma immersion (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun v => projPt (lift i v)) u) := by
  let f := fun v => projPt (lift i v)
  have hf : DifferentiableAt ℝ f u :=
    ((W863SmoothChartLift.contDiffAt_projPt (lift_ne i u) ∞).differentiableAt (by simp)).comp u
      ((lift_diff i u).restrictScalars ℝ)
  have hg : DifferentiableAt ℝ (ratio i) (f u) :=
    ratio_diff i (diag_ne i (by simp [lift]))
  have e : ratio i ∘ f = id := funext (left_inv i)
  have eq := fderiv_comp u hg hf
  rw [e, fderiv_id] at eq
  have left : Function.LeftInverse (fderiv ℝ (ratio i) (f u)) (fderiv ℝ f u) :=
    fun v => (DFunLike.congr_fun eq v).symm
  exact left.injective

end Charts

/-- The projective charts normalize one nonzero homogeneous coordinate. -/
theorem smooth (n : ℕ) : SmoothProj n n (P n) := by
  refine ⟨alg n, connected n, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  refine ⟨univ, {x | x (i,i) ≠ 0}, lift i, ratio i, ?_, ?_, diag_ne i hi, ?_, ?_, ?_, ?_⟩
  · exact ⟨isOpen_univ, (lift_diff i).differentiableOn,
      fun u _ => ⟨lift_ne i u, _, lift_ne i u, rfl⟩⟩
  · exact isOpen_ne_fun (continuous_apply _) continuous_const
  · ext x
    constructor
    · rintro ⟨u,_,rfl⟩
      exact ⟨⟨_, lift_ne i u, rfl⟩, diag_ne i (by simp [lift])⟩
    · rintro ⟨⟨w,_,rfl⟩, hw⟩
      have hwi : w i ≠ 0 := fun he => hw (by simp [projPt, he])
      exact ⟨_, mem_univ _, right_inv i hwi⟩
  · exact fun x hx => (ratio_diff i hx.2).continuousAt.continuousWithinAt
  · exact fun u _ => left_inv i u
  · exact fun u _ => immersion i u

theorem tube (n : ℕ) : ∃ ε > (0 : ℝ), ∃ r : C(HSpace n, HSpace n),
    ∀ x ∈ P n, r x = x ∧ ∀ y, dist y x < ε → r y ∈ P n := by
  obtain ⟨R, hR, fixed, δ, hδ, near⟩ := W863PrismCoordinates.uniform_tube (smooth n)
  refine ⟨δ, hδ, ⟨R, hR.continuous⟩, fun x hx => ⟨fixed x hx, ?_⟩⟩
  intro y hy
  change R y ∈ P n
  simpa only [W863PrismCoordinates.blend_one] using near x hx y hy 1 ⟨zero_le_one, le_rfl⟩

/-- A finite family of smooth local weights summing to one on a neighborhood
of each projective point, with a choice of nearby center at every point. -/
theorem cover (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → HSpace n) (ρ : Fin N → HSpace n → ℝ)
      (tag : HSpace n → Fin N),
      (∀ i, c i ∈ P n) ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ x ∈ P n, dist (c (tag x)) x < ε) ∧
      (∀ x ∈ P n, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1) ∧
      ∀ y i, ρ i y ≠ 0 → dist (c i) y < ε := by
  classical
  obtain ⟨S,sub,fin,cov⟩ := (compact n).finite_cover_balls (half_pos hε)
  let : Fintype S := fin.fintype
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let c : Fin N → HSpace n := fun i => (e.symm i).val
  have near (x : HSpace n) (hx : x ∈ P n) : ∃ i, dist (c i) x < ε / 2 := by
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (cov hx)
    refine ⟨e ⟨y,hy⟩, ?_⟩
    simp only [c, e.symm_apply_apply, dist_comm y x]
    exact hyx
  obtain ⟨z,hz⟩ := (connected n).nonempty
  let tag : HSpace n → Fin N := fun x =>
    if hx : x ∈ P n then (near x hx).choose else (near z hz).choose
  have close (x : HSpace n) (hx : x ∈ P n) : dist (c (tag x)) x < ε / 2 := by
    simp only [tag, dif_pos hx]
    exact (near x hx).choose_spec
  let b : (i : Fin N) → ContDiffBump (c i) :=
    fun _ => ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ρ : Fin N → HSpace n → ℝ :=
    fun i y => b i y * ∏ k : Fin N with k < i, (1 - b k y)
  refine ⟨N,c,ρ,tag,fun i => sub (e.symm i).property, ?_,
    fun x hx => (close x hx).trans (half_lt_self hε), ?_, ?_⟩
  · intro i
    exact (b i).contDiff.mul (contDiff_prod (f := fun k y => 1 - b k y)
      fun k _ => contDiff_const.sub (b k).contDiff)
  · intro x hx
    have hx' : x ∈ Metric.ball (c (tag x)) (b (tag x)).rIn := by
      rw [Metric.mem_ball, dist_comm]
      exact close x hx
    filter_upwards [(b (tag x)).eventuallyEq_one_of_mem_ball hx'] with y hy
    change b (tag x) y = 1 at hy
    have hp : ∏ i, (1 - b i y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (tag x)) (sub_eq_zero.mpr hy.symm)
    rw [Finset.prod_one_sub_ordered Finset.univ (fun i => b i y)] at hp
    exact (sub_eq_zero.mp hp).symm
  · intro y i h
    by_contra! hdist
    have he : b i y = 0 := (b i).zero_of_le_dist (by rw [dist_comm]; exact hdist)
    exact h (by simp [ρ, he])

end OMA.CupCover
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

/-- The coefficients may be ordered, with repeated indices. -/
def coeff (T : ι → ι → ι → ℚ) (ρ : ι → E → ℝ) (i l : ι) (x : E) : ℝ :=
  ∑ k, ρ k x * T i l k

def overlap (T : ι → ι → ι → ℚ) (ρ : ι → E → ℝ) (η : AmbientForm E j)
    (i l : ι) : AmbientForm E j := fun x => coeff T ρ i l x • η x

def localForm (T : ι → ι → ι → ℚ) (ρ : ι → E → ℝ) (η : AmbientForm E j)
    (i : ι) : AmbientForm E (j+1) :=
  blend ρ (fun l => extDeriv (overlap T ρ η i l))

def transfer (T : ι → ι → ι → ℚ) (ρ : ι → E → ℝ) (η : AmbientForm E j) :
    AmbientForm E (j+2) := blend ρ (fun i => extDeriv (localForm T ρ η i))

section Regularity
variable (T : ι → ι → ι → ℚ) {ρ : ι → E → ℝ} {η : AmbientForm E j}

lemma coeff_smooth (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (i l : ι) :
    ContDiff ℝ ∞ (coeff T ρ i l) :=
  ContDiff.sum (fun k _ => (h k).mul contDiff_const)

lemma overlap_smooth (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η) (i l : ι) :
    ContDiff ℝ ∞ (overlap T ρ η i l) := (coeff_smooth T h i l).smul hη

lemma local_smooth (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η) (i : ι) :
    ContDiff ℝ ∞ (localForm T ρ η i) :=
  smooth_blend h (fun l => smooth_d (overlap_smooth T h hη i l))

lemma transfer_smooth (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (transfer T ρ η) :=
  smooth_blend h (fun i => smooth_d (local_smooth T h hη i))

variable {P : M → ι → E → ℝ}

lemma overlap_param (h : ∀ i, ContDiff ℝ ∞ (fun p : M × E => P p.1 i p.2))
    (hη : ContDiff ℝ ∞ η) (i l : ι) :
    ContDiff ℝ ∞ (fun p : M × E => overlap T (P p.1) η i l p.2) :=
  (ContDiff.sum (fun k _ => (h k).mul contDiff_const)).smul (hη.comp contDiff_snd)

lemma local_param (h : ∀ i, ContDiff ℝ ∞ (fun p : M × E => P p.1 i p.2))
    (hη : ContDiff ℝ ∞ η) (i : ι) :
    ContDiff ℝ ∞ (fun p : M × E => localForm T (P p.1) η i p.2) :=
  smooth_blend_param (H := fun m l => extDeriv (overlap T (P m) η i l)) h
    (fun l => smooth_d_param (η := fun m => overlap T (P m) η i l) (overlap_param T h hη i l))

lemma transfer_param (h : ∀ i, ContDiff ℝ ∞ (fun p : M × E => P p.1 i p.2))
    (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun p : M × E => transfer T (P p.1) η p.2) :=
  smooth_blend_param (H := fun m i => extDeriv (localForm T (P m) η i)) h
    (fun i => smooth_d_param (η := fun m => localForm T (P m) η i) (local_param T h hη i))

end Regularity

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

/-- At the given point, only the listed indices can be active nearby.
We also record the cochain relation on all allowed ordered quadruples. -/
structure Patch (T : ι → ι → ι → ℚ) (ρ : ι → E → ℝ) (x : E)
    (ok : ι → Prop) : Prop where
  total : ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1
  near : ∀ᶠ y in 𝓝 x, ∀ i, ρ i y ≠ 0 → ok i
  relation : ∀ i l k a, ok i → ok l → ok k → ok a →
    T l k a + T i l a = T i k a + T i l k

section Patch
variable {T : ι → ι → ι → ℚ} {ρ : ι → E → ℝ} {η : AmbientForm E j}
    {ok : ι → Prop} {x : E} {i l k : ι}

omit [NormedSpace ℝ E] in
lemma Patch.coeff_eq (c : Patch T ρ x ok) (hi : ok i) (hl : ok l) (hk : ok k) :
    ∀ᶠ y in 𝓝 x, coeff T ρ l k y + coeff T ρ i l y =
      coeff T ρ i k y + (T i l k : ℝ) := by
  filter_upwards [c.total, c.near] with y hy ha
  have one : (T i l k : ℝ) = ∑ a, ρ a y * T i l k := by
    rw [← Finset.sum_mul,hy,one_mul]
  unfold coeff
  rw [one,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : ρ a y = 0
  · simp [hz]
  rw [← mul_add,← mul_add]
  congr 1
  exact_mod_cast c.relation i l k a hi hl hk (ha a hz)

lemma Patch.overlap_eq (c : Patch T ρ x ok) (hi : ok i) (hl : ok l) (hk : ok k)
    (η : AmbientForm E j) :
    (fun y => overlap T ρ η l k y + overlap T ρ η i l y) =ᶠ[𝓝 x]
      (fun y => overlap T ρ η i k y + (T i l k : ℝ) • η y) := by
  filter_upwards [c.coeff_eq hi hl hk] with y hy
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [overlap,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,← add_smul,hy]

lemma Patch.doverlap_eq (c : Patch T ρ x ok) (hi : ok i) (hl : ok l) (hk : ok k)
    (h : ∀ a, ContDiff ℝ ∞ (ρ a)) (hη : ContDiff ℝ ∞ η) :
    ∀ᶠ y in 𝓝 x, extDeriv (overlap T ρ η l k) y + extDeriv (overlap T ρ η i l) y =
      extDeriv (overlap T ρ η i k) y + (T i l k : ℝ) • extDeriv η y := by
  filter_upwards [(c.overlap_eq hi hl hk η).extDeriv] with y hy
  have D (a b : ι) := (overlap_smooth T h hη a b).differentiable (by simp) y
  have ds : DifferentiableAt ℝ (fun z => (T i l k : ℝ) • η z) y :=
    (hη.differentiable (by simp) y).const_smul (T i l k : ℝ)
  have es : extDeriv (fun z => (T i l k : ℝ) • η z) y =
      (T i l k : ℝ) • extDeriv η y := extDeriv_smul (T i l k : ℝ) η
  rwa [extDeriv_fun_add (D l k) (D i l),
    extDeriv_fun_add (D i k) ds,
    es] at hy

lemma Patch.local_eq (c : Patch T ρ x ok) (hi : ok i) (hl : ok l)
    (h : ∀ a, ContDiff ℝ ∞ (ρ a)) (hη : ContDiff ℝ ∞ η) :
    (fun y => localForm T ρ η l y + extDeriv (overlap T ρ η i l) y) =ᶠ[𝓝 x]
      (fun y => localForm T ρ η i y + coeff T ρ i l y • extDeriv η y) := by
  have e : ∀ᶠ y in 𝓝 x, ∀ k, ok k →
      extDeriv (overlap T ρ η l k) y + extDeriv (overlap T ρ η i l) y =
        extDeriv (overlap T ρ η i k) y + (T i l k : ℝ) • extDeriv η y := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : ok k
    · filter_upwards [c.doverlap_eq hi hl hk h hη] with y hy _
      exact hy
    · exact Eventually.of_forall fun _ hk' => (hk hk').elim
  filter_upwards [c.total,c.near,e] with y hy ha hd
  have one : extDeriv (overlap T ρ η i l) y = ∑ k, ρ k y • extDeriv (overlap T ρ η i l) y := by
    rw [← Finset.sum_smul,hy,one_smul]
  unfold localForm blend coeff
  rw [one, Finset.sum_smul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply]
  by_cases hz : ρ k y = 0
  · simp [hz]
  have hd' := congrArg (fun a : E [⋀^Fin (j+1)]→L[ℝ] ℂ => a v) (hd k (ha k hz))
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply] at hd'
  rw [mul_smul,← smul_add,← smul_add,hd']

end Patch

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

section Tangents
variable {T : ι → ι → ι → ℚ} {ρ : ι → E → ℝ} {η : AmbientForm E j}
    {ok : ι → Prop} {x : E} {i l : ι} {B : Type} {D : B → E}

def ClosedAlong (η : AmbientForm E j) (x : E) (D : B → E) : Prop :=
  ∀ v : Fin (j+1) → B, extDeriv η x (fun a => D (v a)) = 0

lemma outer_eq {L : E →L[ℝ] ℝ} {F G : E [⋀^Fin j]→L[ℝ] ℂ}
    (e : ∀ w : Fin j → B, F (fun a => D (w a)) = G (fun a => D (w a)))
    (v : Fin (j+1) → B) :
    outer L F (fun a => D (v a)) = outer L G (fun a => D (v a)) := by
  rw [outer_apply,outer_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun t : ℂ => ((-1 : ℝ)^a.val * L (D (v a))) • t) (e (a.removeNth v))

lemma outer_zero {L : E →L[ℝ] ℝ} (hc : ClosedAlong η x D) (v : Fin (j+2) → B) :
    outer L (extDeriv η x) (fun a => D (v a)) = 0 := by
  rw [outer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : extDeriv η x (i.removeNth (fun a => D (v a))) = 0 := hc (i.removeNth v)
  rw [e,smul_zero]

lemma Patch.local_eval (c : Patch T ρ x ok) (hi : ok i) (hl : ok l)
    (h : ∀ a, ContDiff ℝ ∞ (ρ a)) (hη : ContDiff ℝ ∞ η)
    (hc : ClosedAlong η x D) (v : Fin (j+1) → B) :
    localForm T ρ η i x (fun a => D (v a)) = localForm T ρ η l x (fun a => D (v a)) +
      extDeriv (overlap T ρ η i l) x (fun a => D (v a)) := by
  have e := (c.local_eq hi hl h hη).self_of_nhds
  have e' := congrArg (fun a : E [⋀^Fin (j+1)]→L[ℝ] ℂ => a (fun t => D (v t))) e
  simpa only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    hc v,smul_zero,add_zero] using e'.symm

lemma Patch.dlocal_eval (c : Patch T ρ x ok) (hi : ok i) (hl : ok l)
    (h : ∀ a, ContDiff ℝ ∞ (ρ a)) (hη : ContDiff ℝ ∞ η)
    (hc : ClosedAlong η x D) (v : Fin (j+2) → B) :
    extDeriv (localForm T ρ η l) x (fun a => D (v a)) =
      extDeriv (localForm T ρ η i) x (fun a => D (v a)) := by
  have e := (c.local_eq hi hl h hη).extDeriv_eq
  have dL (a : ι) := (local_smooth T h hη a).differentiable (by simp) x
  have dO := (smooth_d (overlap_smooth T h hη i l)).differentiable (by simp) x
  have dP : DifferentiableAt ℝ (fun y => coeff T ρ i l y • extDeriv η y) x :=
    ((coeff_smooth T h i l).smul (smooth_d hη)).differentiable (by simp) x
  rw [extDeriv_fun_add (dL l) dO,extDeriv_fun_add (dL i) dP,
    product_d (coeff_smooth T h i l) (smooth_d hη),
    dd (overlap_smooth T h hη i l),dd hη] at e
  have e' := congrArg (fun a : E [⋀^Fin (j+2)]→L[ℝ] ℂ => a (fun t => D (v t))) e
  have ze (m : ℕ) (w : Fin m → E) : (0 : E [⋀^Fin m]→L[ℝ] ℂ) w = 0 := rfl
  simpa only [Pi.zero_apply,ze,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,smul_zero,
    add_zero,outer_zero hc v] using e'

lemma Patch.transfer_eval (c : Patch T ρ x ok) (hi : ok i)
    (h : ∀ a, ContDiff ℝ ∞ (ρ a)) (hη : ContDiff ℝ ∞ η)
    (hc : ClosedAlong η x D) (v : Fin (j+2) → B) :
    transfer T ρ η x (fun a => D (v a)) =
      extDeriv (localForm T ρ η i) x (fun a => D (v a)) := by
  unfold transfer blend
  rw [ContinuousAlternatingMap.sum_apply]
  calc
    _ = ∑ l, ρ l x • extDeriv (localForm T ρ η i) x (fun a => D (v a)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ContinuousAlternatingMap.smul_apply]
      by_cases hz : ρ l x = 0
      · rw [hz,zero_smul,zero_smul]
      exact congrArg (fun t : ℂ => ρ l x • t)
        (c.dlocal_eval hi (c.near.self_of_nhds l hz) h hη hc v)
    _ = _ := by rw [← Finset.sum_smul,c.total.self_of_nhds,one_smul]

lemma Patch.zero_deriv (c : Patch T ρ x ok) (hi : ¬ok i) : fderiv ℝ (ρ i) x = 0 := by
  have e : ρ i =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [c.near] with y hy
    by_contra hn
    exact hi (hy i hn)
  rw [e.fderiv_eq,fderiv_const_apply]

lemma Patch.transfer_closed (c : Patch T ρ x ok) (hi : ok i)
    (h : ∀ a, ContDiff ℝ ∞ (ρ a)) (hη : ContDiff ℝ ∞ η)
    (hc : ClosedAlong η x D) : ClosedAlong (transfer T ρ η) x D := by
  intro v
  let F := localForm T ρ η i
  have e : blend ρ (fun _ => extDeriv F) =ᶠ[𝓝 x] extDeriv F := by
    filter_upwards [c.total] with y hy
    unfold blend
    rw [← Finset.sum_smul,hy,one_smul]
  have ed := e.extDeriv_eq
  rw [dd (local_smooth T h hη i)] at ed
  have ev : extDeriv (blend ρ (fun _ => extDeriv F)) x (fun a => D (v a)) = 0 :=
    congrArg (fun a : E [⋀^Fin (j+3)]→L[ℝ] ℂ => a (fun t => D (v t))) ed
  rw [← ev]
  unfold transfer
  rw [blend_d_exact h (local_smooth T h hη),
    blend_d_exact h (H := fun _ => F) (fun _ => local_smooth T h hη i),
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ok l
  · exact outer_eq (c.dlocal_eval hi hl h hη hc) v
  · simp [c.zero_deriv hl,outer_apply]

end Tangents

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

section Covariance
variable {T : ι → ι → ι → ℚ} {ρ : ι → E → ℝ} {η : AmbientForm E j}
    {x : E} {B : Type} {D R : B → E} {z : ℂ} {H : E → E}

lemma mul_real_smul (z : ℂ) (a : ℝ) (v : ℂ) : a • (z * v) = z * a • v := by
  rw [Complex.real_smul,Complex.real_smul,mul_left_comm]

lemma outer_cov {L N : E →L[ℝ] ℝ} {F G : E [⋀^Fin j]→L[ℝ] ℂ}
    (h : ∀ b, L (R b) = N (D b))
    (e : ∀ w : Fin j → B, F (fun a => R (w a)) = z * G (fun a => D (w a)))
    (v : Fin (j+1) → B) :
    outer L F (fun a => R (v a)) = z * outer N G (fun a => D (v a)) := by
  rw [outer_apply,outer_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ew : F (a.removeNth (fun t => R (v t))) =
      z * G (a.removeNth (fun t => D (v t))) := e (a.removeNth v)
  rw [h,ew,mul_real_smul]

lemma direction_comp (hH : DifferentiableAt ℝ H x) (hx : H x = x)
    (hR : ∀ b, fderiv ℝ H x (D b) = R b) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (b : B) :
    fderiv ℝ f x (R b) = fderiv ℝ (f ∘ H) x (D b) := by
  rw [fderiv_comp x (hf.differentiable (by simp) _) hH,
    ContinuousLinearMap.comp_apply,hR,hx]

lemma overlap_cov (T : ι → ι → ι → ℚ)
    (hH : DifferentiableAt ℝ H x) (hx : H x = x)
    (hR : ∀ b, fderiv ℝ H x (D b) = R b) (h : ∀ a, ContDiff ℝ ∞ (ρ a))
    (h' : ∀ a, ContDiff ℝ ∞ (ρ a ∘ H)) (hη : ContDiff ℝ ∞ η)
    (hc : ClosedAlong η x D) (hc' : ClosedAlong η x R)
    (e : ∀ v : Fin j → B, η x (fun a => R (v a)) = z * η x (fun a => D (v a)))
    (i l : ι) (v : Fin (j+1) → B) :
    extDeriv (overlap T ρ η i l) x (fun a => R (v a)) =
      z * extDeriv (overlap T (fun a => ρ a ∘ H) η i l) x (fun a => D (v a)) := by
  unfold overlap
  rw [product_d (coeff_smooth T h i l) hη,
    product_d (coeff_smooth T h' i l) hη]
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,hc v,hc' v,
    smul_zero,zero_add]
  exact outer_cov (direction_comp hH hx hR (coeff_smooth T h i l)) e v

/-- Only the scalar partition is transported. No invariance of the subvariety
under the ambient map is required. -/
lemma transfer_cov (T : ι → ι → ι → ℚ)
    (hH : ContDiff ℝ ∞ H) (hx : H x = x)
    (hR : ∀ b, fderiv ℝ H x (D b) = R b) (h : ∀ a, ContDiff ℝ ∞ (ρ a))
    (hη : ContDiff ℝ ∞ η)
    (hc : ClosedAlong η x D) (hc' : ClosedAlong η x R)
    (e : ∀ v : Fin j → B, η x (fun a => R (v a)) = z * η x (fun a => D (v a)))
    (v : Fin (j+2) → B) :
    transfer T ρ η x (fun a => R (v a)) =
      z * transfer T (fun a => ρ a ∘ H) η x (fun a => D (v a)) := by
  let ψ := fun a => ρ a ∘ H
  have h' : ∀ a, ContDiff ℝ ∞ (ψ a) := fun a => (h a).comp hH
  have hs := hH.differentiable (by simp) x
  unfold transfer blend
  rw [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousAlternatingMap.smul_apply,Function.comp_apply,hx,← mul_real_smul]
  congr 1
  unfold localForm
  rw [blend_d_exact h (overlap_smooth T h hη i),
    blend_d_exact h' (overlap_smooth T h' hη i),
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact outer_cov (direction_comp hs hx hR (h l))
    (overlap_cov T hs hx hR h h' hη hc hc' e i l) v

end Covariance

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863BernsteinNatural VerifiedStokes.W863VertexRounding
  VerifiedStokes.W863SimplexSlice MeasureTheory

open W863PrismCoordinates in
lemma smooth_reindex {k : ℕ} (f : Fin (k+1) → Fin (j+1)) {s : Simplex j E}
    (hs : IsSmoothSimplex s) : IsSmoothSimplex (s.comp (vertexMap f)) := by
  obtain ⟨g,hg,he⟩ := hs
  refine ⟨fun x => g (fun i => fullPush f x i.succ), fun r => (hg r).comp ?_, ?_⟩
  · exact contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i.succ).comp (smooth_fullPush f r)
  · intro t
    change g (fun i => fullPush f (affine t) i.succ) = _
    rw [fullPush_affine]
    exact he (_root_.stdSimplex.map f t)

lemma smooth_face {s : Simplex (j+1) E} (hs : IsSmoothSimplex s) (i : Fin (j+2)) :
    IsSmoothSimplex (simplexFace s i) := smooth_reindex i.succAbove hs

section Period
variable {X : Set (HSpace n)} {s : Simplex j (HSpace n)}

lemma simplex_integrable {ξ : AmbientForm (HSpace n) j} (h : Continuous ξ)
    (hs : IsSmoothSimplex s) :
    IntegrableOn (fun t => ξ (simplexExtension s t) (fun i =>
      fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) (Domain j) volume := by
  have he : ContDiff ℝ 1 (simplexExtension s) := by
    rw [simplexExtension,dif_pos hs]
    exact hs.choose_spec.1 1
  have hd := he.continuous_fderiv one_ne_zero
  have hc : Continuous (fun t => ξ (simplexExtension s t) (fun i =>
      fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) :=
    (h.comp he.continuous).eval (continuous_pi fun i => hd.clm_apply continuous_const)
  exact hc.continuousOn.integrableOn_compact (compact_domain j)

lemma simplex_add {ξ ν : AmbientForm (HSpace n) j} (hξ : ContDiff ℝ ∞ ξ)
    (hν : ContDiff ℝ ∞ ν) (hs : IsSmoothSimplex s) :
    simplexPeriod (fun x => ξ x + ν x) s = simplexPeriod ξ s + simplexPeriod ν s := by
  simpa only [simplexPeriod,ContinuousAlternatingMap.add_apply] using
    integral_add (simplex_integrable hξ.continuous hs) (simplex_integrable hν.continuous hs)

lemma simplex_scale (t : ℚ) (ξ : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n)) :
    simplexPeriod (fun x => (t : ℝ) • ξ x) s = (t : ℂ) * simplexPeriod ξ s := by
  simp only [simplexPeriod,ContinuousAlternatingMap.smul_apply,integral_const_mul,
    Complex.real_smul,Complex.ofReal_ratCast]

def OnCharts (X : Set (HSpace n)) (d : ℕ) (η : AmbientForm (HSpace n) j) : Prop :=
  ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
    HolLiftInto X U z → ∀ u ∈ U,
      ClosedAlong η (projPt (z u)) (fderiv ℝ (fun t => projPt (z t)) u)

lemma simplex_agree (hX : SmoothProj n d X) (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) {ξ ν : AmbientForm (HSpace n) j}
    (ht : ∀ t, ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, projPt (z u) = s t →
      ∀ v : Fin j → HChartSpace d,
        ξ (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) =
        ν (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i))) :
    simplexPeriod ξ s = simplexPeriod ν s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  have ev (t : Param j) (ht : t ∈ Domain j) : g t = s (bary t ht) := by
    have e : g (affine (bary t ht)) = s (bary t ht) := he _
    rwa [affine_bary] at e
  rw [period_formula _ _ _ h he,period_formula _ _ _ h he]
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have hok : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    rw [ev t ht]
    exact hin _
  obtain ⟨U,z,hl,p,hp,e,L,l⟩ := tangent_lift hX h.contDiffAt hok
  rw [← e,l]
  exact ht _ U z hl p hp (e.trans (ev x (interior_subset hx))) (fun i => L (basisVec i))

end Period

structure LocalData (X : Set (HSpace n)) (d : ℕ) (η : AmbientForm (HSpace n) j)
    (T : ι → ι → ι → ℚ) (ρ : ι → HSpace n → ℝ) (ok : HSpace n → ι → Prop) : Prop where
  space : SmoothProj n d X
  smooth : ContDiff ℝ ∞ η
  closed : OnCharts X d η
  weights : ∀ i, ContDiff ℝ ∞ (ρ i)
  patch : ∀ x ∈ X, Patch T ρ x (ok x)

section Descent
variable {X : Set (HSpace n)} {η : AmbientForm (HSpace n) j}
    {T : ι → ι → ι → ℚ} {ρ : ι → HSpace n → ℝ} {ok : HSpace n → ι → Prop}
    {i l a : ι}

lemma LocalData.level_two (D : LocalData X d η T ρ ok)
    {s : Simplex (j+2) (HSpace n)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) (hi : ∀ t, ok (s t) i) :
    simplexPeriod (transfer T ρ η) s = simplexPeriod (extDeriv (localForm T ρ η i)) s := by
  apply simplex_agree D.space hs hin
  intro t U z hz u hu he v
  exact (D.patch _ (hz.2.2 u hu).2).transfer_eval (he.symm ▸ hi t)
    D.weights D.smooth (D.closed U z hz u hu) v

lemma LocalData.level_one (D : LocalData X d η T ρ ok)
    {s : Simplex (j+1) (HSpace n)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) (hi : ∀ t, ok (s t) i) (hl : ∀ t, ok (s t) l) :
    simplexPeriod (localForm T ρ η i) s = simplexPeriod (localForm T ρ η l) s +
      simplexPeriod (extDeriv (overlap T ρ η i l)) s := by
  rw [← simplex_add (local_smooth T D.weights D.smooth l)
    (smooth_d (overlap_smooth T D.weights D.smooth i l)) hs]
  apply simplex_agree D.space hs hin
  intro t U z hz u hu he v
  rw [ContinuousAlternatingMap.add_apply]
  exact (D.patch _ (hz.2.2 u hu).2).local_eval (he.symm ▸ hi t) (he.symm ▸ hl t)
    D.weights D.smooth (D.closed U z hz u hu) v

lemma LocalData.level_zero (D : LocalData X d η T ρ ok)
    {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) (hi : ∀ t, ok (s t) i) (hl : ∀ t, ok (s t) l)
    (ha : ∀ t, ok (s t) a) :
    simplexPeriod (overlap T ρ η l a) s + simplexPeriod (overlap T ρ η i l) s =
    simplexPeriod (overlap T ρ η i a) s + (T i l a : ℂ) * simplexPeriod η s := by
  have hs' : ContDiff ℝ ∞ (fun y => (T i l a : ℝ) • η y) := D.smooth.const_smul (T i l a : ℝ)
  rw [← simplex_scale (T i l a) η s,
    ← simplex_add (overlap_smooth T D.weights D.smooth l a)
      (overlap_smooth T D.weights D.smooth i l) hs,
    ← simplex_add (overlap_smooth T D.weights D.smooth i a) hs' hs]
  apply simplex_agree D.space hs hin
  intro t U z hz u hu he v
  rw [he]
  exact congrArg (fun F : HSpace n [⋀^Fin j]→L[ℝ] ℂ => F (fun b =>
    fderiv ℝ (fun a => projPt (z a)) u (v b)))
    ((D.patch _ (hin t)).overlap_eq (hi t) (hl t) (ha t) η).self_of_nhds

end Descent

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863BernsteinNatural VerifiedStokes.W863VertexRounding
  VerifiedStokes.W863SimplexSlice MeasureTheory

section Combinatorics
variable {B : Type} [TopologicalSpace B]

def cob (f : Simplex k B → ℂ) (s : Simplex (k+1) B) : ℂ :=
  ∑ i : Fin (k+2), (-1 : ℂ)^i.val * f (simplexFace s i)

lemma cob_first (f : Simplex k B → ℂ) (s : Simplex (k+1) B) :
    cob f s = f (simplexFace s 0) -
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val * f (simplexFace s i.succ) := by
  rw [cob, Fin.sum_univ_succ]
  simp [pow_succ,sub_eq_add_neg,neg_mul]

lemma faces_zero (s : Simplex (k+2) B) (i : Fin (k+2)) :
    simplexFace (simplexFace s i.succ) 0 = simplexFace (simplexFace s 0) i := by
  apply ContinuousMap.ext
  intro t
  change s (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ t)) =
    s (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ t))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  funext b
  simp [Fin.succ_succAbove_succ]

end Combinatorics

section Tags
variable {q : E → ι}

def first (q : E → ι) (s : Simplex j E) : ι := labels q s 0

omit [NormedSpace ℝ E] [Fintype ι] in
lemma first_face (q : E → ι) (s : Simplex (j+1) E) (i : Fin (j+1)) :
    first q (simplexFace s i.succ) = first q s := by
  change labels q (s.comp (vertexMap i.succ.succAbove)) 0 = _
  rw [labels_map]
  simp [first]

omit [NormedSpace ℝ E] [Fintype ι] in
lemma first_zero (q : E → ι) (s : Simplex (j+1) E) :
    first q (simplexFace s 0) = labels q s (0 : Fin (j+1)).succ := by
  change labels q (s.comp (vertexMap (0 : Fin (j+2)).succAbove)) 0 = _
  rw [labels_map]
  simp

omit [NormedSpace ℝ E] [Fintype ι] in
lemma first_tail (q : E → ι) (s : Simplex (j+2) E) :
    first q (simplexFace (simplexFace s 0) 0) = labels q s (0 : Fin (j+1)).succ.succ := by
  rw [first_zero]
  change labels q (s.comp (vertexMap (0 : Fin (j+3)).succAbove)) _ = _
  rw [labels_map]
  simp

end Tags

section TagBoundary
variable (q : E → ι)

omit [NormedSpace ℝ E] [Fintype ι] in
lemma cob_select (B : ι → Simplex j E → ℂ) (s : Simplex (j+1) E) :
    cob (fun t => B (first q t) t) s =
      cob (B (first q s)) s + B (first q (simplexFace s 0)) (simplexFace s 0)
        - B (first q s) (simplexFace s 0) := by
  rw [cob_first,cob_first]
  simp only [first_face]
  ring

def lower (V : ι → ι → Simplex j E → ℂ) (t : Simplex (j+1) E) : ℂ :=
  V (first q t) (first q (simplexFace t 0)) (simplexFace t 0)

omit [NormedSpace ℝ E] [Fintype ι] in
lemma cob_lower (V : ι → ι → Simplex j E → ℂ) (s : Simplex (j+2) E) :
    cob (lower q V) s =
      lower q V (simplexFace s 0) -
        cob (fun t => V (first q s) (first q t) t) (simplexFace s 0) := by
  rw [cob_first,cob]
  simp only [lower,first_face,faces_zero]

/- Twice applying Stokes retains just the front three labels, in order.
This sign calculation does not normalize the singular chain complex. -/
omit [NormedSpace ℝ E] [Fintype ι] in
lemma cob_pair (B : ι → Simplex (j+1) E → ℂ) (V : ι → ι → Simplex j E → ℂ)
    (s : Simplex (j+2) E) (y : ℂ)
    (hb : let t := simplexFace s 0
          B (first q s) t = B (first q t) t + cob (V (first q s) (first q t)) t)
    (hv : let t := simplexFace s 0
          let u := simplexFace t 0
          V (first q t) (first q u) u + V (first q s) (first q t) u =
            V (first q s) (first q u) u + y) :
    cob (B (first q s)) s =
      cob (fun t => B (first q t) t) s - cob (lower q V) s + y := by
  rw [cob_select,cob_lower,cob_select q (V (first q s))]
  unfold lower
  dsimp only at hb hv
  rw [hb]
  linear_combination hv

end TagBoundary

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863BernsteinNatural VerifiedStokes.W863VertexRounding
  VerifiedStokes.W863SimplexSlice MeasureTheory

section Stokes
variable {X : Set (HSpace n)} {η : AmbientForm (HSpace n) j}
    {T : ι → ι → ι → ℚ} {ρ : ι → HSpace n → ℝ} {ok : HSpace n → ι → Prop}

def faceTag (T : ι → ι → ι → ℚ) (q : E → ι) (s : Simplex (j+2) E) : ℚ :=
  T (first q s) (first q (simplexFace s 0)) (first q (simplexFace (simplexFace s 0) 0))

def correction (T : ι → ι → ι → ℚ) (ρ : ι → HSpace n → ℝ)
    (η : AmbientForm (HSpace n) j) (q : HSpace n → ι) (s : Simplex (j+1) (HSpace n)) : ℂ :=
  simplexPeriod (localForm T ρ η (first q s)) s -
    lower q (fun i l => simplexPeriod (overlap T ρ η i l)) s

lemma simplex_cob {ξ : AmbientForm (HSpace n) k} (h : ContDiff ℝ ∞ ξ)
    {s : Simplex (k+1) (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv ξ) s = cob (simplexPeriod ξ) s :=
  (stokes_simplex (h.of_le (by decide)) hs).symm

lemma LocalData.simplex (D : LocalData X d η T ρ ok)
    (q : HSpace n → ι) {s : Simplex (j+2) (HSpace n)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) (hf : ∀ t u, ok (s t) (q (s u))) :
    simplexPeriod (transfer T ρ η) s =
      cob (correction T ρ η q) s +
        (faceTag T q s : ℂ) * simplexPeriod η (simplexFace (simplexFace s 0) 0) := by
  let t := simplexFace s 0
  let u := simplexFace t 0
  let B := fun i => simplexPeriod (localForm T ρ η i)
  let V := fun i l => simplexPeriod (overlap T ρ η i l)
  have ht : IsSmoothSimplex t := smooth_face hs 0
  have hu : IsSmoothSimplex u := smooth_face ht 0
  have hti : ∀ a, t a ∈ X := fun a => hin (_root_.stdSimplex.map (0 : Fin (j+3)).succAbove a)
  have hui : ∀ a, u a ∈ X := fun a => hti (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove a)
  have fs : ∀ a, ok (s a) (first q s) := fun a => hf a (_root_.stdSimplex.vertex 0)
  have ft : ∀ a, ok (s a) (first q t) := by
    unfold t
    rw [first_zero]
    exact fun a => hf a (_root_.stdSimplex.vertex (0 : Fin (j+2)).succ)
  have fu : ∀ a, ok (s a) (first q u) := by
    unfold u t
    rw [first_tail]
    exact fun a => hf a (_root_.stdSimplex.vertex (0 : Fin (j+1)).succ.succ)

  have restrict_t {i : ι} (hi : ∀ a, ok (s a) i) : ∀ a, ok (t a) i :=
    fun a => hi (_root_.stdSimplex.map (0 : Fin (j+3)).succAbove a)
  have restrict_u {i : ι} (hi : ∀ a, ok (s a) i) : ∀ a, ok (u a) i :=
    fun a => restrict_t hi (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove a)
  have hb := D.level_one ht hti (restrict_t fs) (restrict_t ft)
  rw [simplex_cob (overlap_smooth T D.weights D.smooth _ _) ht] at hb
  have hv := D.level_zero hu hui (restrict_u fs) (restrict_u ft) (restrict_u fu)
  rw [D.level_two hs hin fs,simplex_cob (local_smooth T D.weights D.smooth _) hs,
    cob_pair q B V s ((faceTag T q s : ℂ) * simplexPeriod η u) hb hv]
  congr 1
  unfold cob correction
  simp only [mul_sub,Finset.sum_sub_distrib]
  rfl

end Stokes

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863BernsteinNatural VerifiedStokes.W863VertexRounding
  VerifiedStokes.W863SimplexSlice MeasureTheory
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

-- Inputs to the general cap lemmas in the parent reduction.
def fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
  t+p = j → Simplex j V → Simplex p V :=
  fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩
def bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
  t+p = j → Simplex j V → Simplex t V :=
  fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩
def C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
  t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V :=
  fun {_V} [_] p t {_j} d α => Finsupp.linearCombination ℚ fun s =>
    (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ)
lemma cap_hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
  (d : t+p = j) (s : Simplex j V), fr p t d s =
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩ := by
  intros
  rfl
lemma cap_hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
  (d : t+p = j) (s : Simplex j V), bk p t d s =
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩ := by
  intros
  rfl
lemma cap_hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
  (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
  C₀ p t d α (Finsupp.single s 1) =
    (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ) := by
  intros
  simp only [C₀,Finsupp.linearCombination_single,one_smul]

section Cap
variable {B : Type} [TopologicalSpace B]

abbrev cap₂ (t : ℕ) (α : Chain 2 B →ₗ[ℚ] ℚ) : Chain (t+2) B →ₗ[ℚ] Chain t B :=
  C₀ 2 t rfl α

def front (s : Simplex (j+2) B) := fr 2 j rfl s

lemma back_tail (s : Simplex (j+2) B) :
    bk 2 j rfl s = simplexFace (simplexFace s 0) 0 := by
  apply ContinuousMap.ext
  intro t
  change s (_root_.stdSimplex.map _ t) =
    s (_root_.stdSimplex.map _ (_root_.stdSimplex.map _ t))
  rw [_root_.stdSimplex.map_comp_apply]
  congr 2
  funext a
  simp only [Function.comp_apply,Fin.zero_succAbove]
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

lemma cap₂_single (α : Chain 2 B →ₗ[ℚ] ℚ) (s : Simplex (j+2) B) :
    cap₂ j α (Finsupp.single s 1) =
      α (Finsupp.single (front s) 1) • Finsupp.single (simplexFace (simplexFace s 0) 0) (1 : ℚ) := by
  rw [cap₂,cap_hc,back_tail]
  rfl

def Kills {W : Type} [AddCommGroup W] [Module ℚ W] (X : Set B)
    (L : Chain j B →ₗ[ℚ] W) : Prop :=
  ∀ b, ChainIn X b → L (boundary j b) = 0

lemma cap_cob_zero {X : Set B} {L : Chain j B →ₗ[ℚ] ℂ} (hL : Kills X L)
    (β : Chain 1 B →ₗ[ℚ] ℚ) {c : Chain (j+2) B} (ic : ChainIn X c) (zc : IsCycle c) :
    L (cap₂ j (β.comp (boundary 1)) c) = 0 := by
  have hi : ChainIn X (C₀ 1 (j+1) rfl β c) := cap_in cap_hb cap_hc _ β ic
  rw [cap₂,← cap_coboundary cap_hf cap_hb cap_hc β zc,hL _ hi]

lemma cap_respects {X : Set B} {L : Chain j B →ₗ[ℚ] ℂ} (hL : Kills X L)
    {α : Chain 2 B →ₗ[ℚ] ℚ} (hα : Kills X α)
    {c e : Chain (j+2) B} {b : Chain (j+3) B} (ib : ChainIn X b)
    (eb : boundary (j+2) b = c - e) :
    L (cap₂ j α c) = L (cap₂ j α e) := by
  obtain ⟨hb,he⟩ := cap_filling cap_hf cap_hb cap_hc α hα ib eb
  have v := hL _ hb
  rwa [he,map_sub,sub_eq_zero] at v

lemma cob_atom (f : Simplex j B → ℂ) (s : Simplex (j+1) B) :
    Finsupp.linearCombination ℚ f (boundary j (Finsupp.single s 1)) = cob f s := by
  rw [boundary_atom,map_sum,cob]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul,Finsupp.linearCombination_single,one_smul]
  simp [Rat.smul_def]

end Cap

omit [NormedSpace ℝ E] [Fintype ι] in
lemma tag_front (T : ι → ι → ι → ℚ) (q : E → ι) (s : Simplex (j+2) E) :
    faceTag T q s = T (labels q (front s) 0) (labels q (front s) 1) (labels q (front s) 2) := by
  let v : Fin 3 → Fin (j+3) := fun i => ⟨i.val,by omega⟩
  have e : labels q (front s) = labels q s ∘ v := labels_map q v s
  rw [faceTag,e,first_tail,first_zero]
  rfl

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace OMA.CupForward
variable {E M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type} [Fintype ι] {j n k d : ℕ}

open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863BernsteinNatural VerifiedStokes.W863VertexRounding
  VerifiedStokes.W863SimplexSlice MeasureTheory
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1

structure Represents (X : Set (HSpace n)) (η : AmbientForm (HSpace n) j)
    (L : Chain j (HSpace n) →ₗ[ℚ] ℂ) : Prop where
  kills : Kills X L
  agree : ∀ c, ChainIn X c → IsSmoothChain c → L c = period η c

section Linear
variable {X : Set (HSpace n)} {η : AmbientForm (HSpace n) j}
    {T : ι → ι → ι → ℚ} {ρ : ι → HSpace n → ℝ} {ok : HSpace n → ι → Prop}
    {L : Chain j (HSpace n) →ₗ[ℚ] ℂ} {c : Chain (j+2) (HSpace n)}

lemma OnCharts.rep (hX : SmoothProj n d X) (hη : ContDiff ℝ ∞ η) (hc : OnCharts X d η) :
    ∃ L, Represents X η L := by
  obtain ⟨l,hl,el⟩ := PeriodDescent.extension n d j X hX η (hη.of_le (by decide)) hc
  exact ⟨l,hl,el⟩

lemma Represents.atom (hL : Represents X η L) {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (hin : ∀ t, s t ∈ X) :
    L (Finsupp.single s 1) = simplexPeriod η s := by
  have sm : IsSmoothChain (Finsupp.single s 1) := by
    classical
    intro t ht
    by_cases h : s = t
    · exact h ▸ hs
    · exact (ht (Finsupp.single_eq_of_ne (Ne.symm h))).elim
  rw [hL.agree _ (single_in s hin) sm,← periods_eq,periods,
    Finsupp.linearCombination_single,one_smul]

lemma Represents.cap_atom (hL : Represents X η L) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    {s : Simplex (j+2) (HSpace n)} (hs : IsSmoothSimplex s) (hin : ∀ t, s t ∈ X) :
    L (cap₂ j α (Finsupp.single s 1)) =
      (α (Finsupp.single (front s) 1) : ℂ) * simplexPeriod η (simplexFace (simplexFace s 0) 0) := by
  have hi : ∀ t, simplexFace (simplexFace s 0) 0 t ∈ X := fun t =>
    hin (_root_.stdSimplex.map (0 : Fin (j+3)).succAbove
      (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t))
  rw [cap₂_single,map_smul,hL.atom (smooth_face (smooth_face hs _) _) hi,Rat.smul_def]

lemma LocalData.fine_cycle (D : LocalData X d η T ρ ok)
    (hL : Represents X η L) (q : HSpace n → ι)
    (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ) (β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ)
    (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (hf : ∀ s, c s ≠ 0 → ∀ t u, ok (s t) (q (s u)))
    (ht : ∀ s, c s ≠ 0 → faceTag T q s =
      α (Finsupp.single (front s) 1) + β (boundary 1 (Finsupp.single (front s) 1))) :
    period (transfer T ρ η) c = L (cap₂ j α c) := by
  let K := Finsupp.linearCombination ℚ (correction T ρ η q)
  let F := K.comp (boundary (j+1)) + L.comp (cap₂ j α) +
    L.comp (cap₂ j (β.comp (boundary 1)))
  have e : periods (transfer T ρ η) c = F c := by
    apply on_eq
    intro s hs
    simp only [F,LinearMap.add_apply,LinearMap.comp_apply,K,
      hL.cap_atom _ (sc s hs) (ic s hs),periods,Finsupp.linearCombination_single,
      one_smul,cob_atom,D.simplex q (sc s hs) (ic s hs) (hf s hs),ht s hs,Rat.cast_add]
    ring
  change boundary (j+1) c = 0 at zc
  rw [← periods_eq,e]
  simp only [F,LinearMap.add_apply,LinearMap.comp_apply,zc,map_zero,zero_add,
    cap_cob_zero hL.kills β ic zc,add_zero]

end Linear

end OMA.CupForward
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open R_wp_hodge_conjecture_R1_H2_R1_H1_R1
open CupCover

abbrev Co (n : ℕ) := Chain 2 (HSpace n) →ₗ[ℚ] ℚ

def Models (X : Set (HSpace n)) (A : AmbientForm (HSpace n) 2) (α : Co n) : Prop :=
  ∀ c, OK X c → period A c = (α c : ℂ)

lemma ambient_approximants (n : ℕ) :
    ∃ α : ℕ → Co n, (∀ i, Kills (P n) (α i)) ∧
    ∀ c, ChainIn (P n) c → IsSmoothChain c →
      Tendsto (fun i => (α i c : ℂ)) atTop (𝓝 (period (fs n) c)) := by
  obtain ⟨q,hq⟩ := rational_maps
  obtain ⟨B,hB⟩ := OnCharts.rep (CupCover.smooth n) (fs_smooth n)
    (fs_closed (CupCover.smooth n)).2
  let M := (Complex.reLm.restrictScalars ℚ).comp B
  refine ⟨fun i => (q i).comp M,?_,?_⟩
  · intro i b hb
    simp only [M,LinearMap.comp_apply,hB.kills b hb,map_zero]
  intro c ic sc
  have e : (M c : ℂ) = period (fs n) c := by
    change ((B c).re : ℂ) = _
    rw [hB.agree c ic sc]
    exact Complex.ext rfl (fs_real c).symm
  have ht := (Complex.continuous_ofReal.tendsto (M c)).comp (hq (M c))
  rw [e] at ht
  simpa only [Function.comp_def,Complex.ofReal_ratCast,LinearMap.comp_apply] using ht

lemma ambient_in (hX : SmoothProj n d X) {c : Chain j (HSpace n)}
    (hc : ChainIn X c) : ChainIn (P n) c :=
  chainIn_mono (ambient_projective hX.1) hc

lemma restrict_cocycle (hX : SmoothProj n d X) {α : Co n}
    (ha : Kills (P n) α) : Kills X α :=
  fun b hb => ha b (ambient_in hX hb)

end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open CupForward
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
variable {N q : ℕ}

/-- Ordered-tuple Alexander–Whitney product, in the front-cap convention. -/
def T (a b : (Fin 3 → Fin N) → ℚ) : (m : ℕ) → (Fin (2*(1+m)+1) → Fin N) → ℚ
  | 0, v => b v
  | m+1, v => a ![v 0,v 1,v 2] * T a b m (fun i => v i.succ.succ)

/-- Ordered-tuple coboundary, including all repetitions. -/
def cob (D : (Fin q → Fin N) → ℚ) (v : Fin (q+1) → Fin N) : ℚ :=
  ∑ i : Fin (q+1), (-1:ℚ)^i.val * D (i.removeNth v)

def down (α : Co n) : (m : ℕ) → Chain (2*(1+m)) (HSpace n) →ₗ[ℚ] Chain 2 (HSpace n)
  | 0 => LinearMap.id
  | m+1 => (down α m).comp (cap₂ (2*(1+m)) α)

lemma down_succ (α : Co n) (m : ℕ) (z : Chain (2*(1+(m+1))) (HSpace n)) :
    down α (m+1) z = down α m (cap₂ (2*(1+m)) α z) := rfl
end OMA.Kahl
end

/-!
# The vertex-rounding error on individual simplices is a coboundary

The chain-level prism and its endpoint computations are those of
@William7743, as imported in CupCore. See
https://github.com/lefttosolve2/open-math-agents/blob/ba95e30d5bf092fcb3b6fdc7500e4c3d26a17222/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
and the earlier rounding argument in
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L7791-L7830 .
For an arbitrary simplex the prism of its boundary must be retained.
The sign in the cochain below comes from the orientation in boundary_succ.
-/

noncomputable section

open OMA.S_wp_hodge_conjecture VerifiedStokes
open VerifiedStokes.W863PrismTransport VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863NaturalCylinder VerifiedStokes.W863VertexRounding

namespace OMA.CupRound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : ℕ} {X : Set E} {ι : Type} {ε : ℝ}

/-- One cochain, defined on all edges (or all simplices of degree j),
works simultaneously on every small simplex, without a cycle hypothesis. -/
def correction (α : Chain (j+1) E →ₗ[ℚ] ℚ) (r : C(E,E)) (c : ι → E) (Q : E → ι) :
    Chain j E →ₗ[ℚ] ℚ :=
  -(α.comp (prism (homotopy (transform c Q) r r.continuous) j))

theorem correction_eq
    (α : Chain (j+1) E →ₗ[ℚ] ℚ) (hα : ∀ b, ChainIn X b → α (boundary (j+1) b) = 0)
    (r : C(E,E)) (hr : ∀ x ∈ X, r x = x ∧ ∀ y, dist y x < ε → r y ∈ X)
    (c : ι → E) (Q : E → ι) (near : ∀ x ∈ X, dist (c (Q x)) x < ε/2)
    (s : Simplex (j+1) E) (inside : ∀ t, s t ∈ X)
    (small : ∀ x y, dist (s x) (s y) < ε/2) :
    α (Finsupp.single (r.comp (affineSimplex (c ∘ labels Q s))) 1) -
      α (Finsupp.single s 1) =
        correction α r c Q (boundary j (Finsupp.single s 1)) := by
  classical
  let a : Chain (j+1) E := Finsupp.single s 1
  have uniq (u : Simplex (j+1) E) (hu : a u ≠ 0) : u = s := by
    by_contra h
    exact hu (Finsupp.single_eq_of_ne h)
  have hx : ChainIn X a := by
    intro u hu
    rw [uniq u hu]
    exact inside
  have hs : ∀ u ∈ a.support, ∀ x y, dist (u x) (u y) < ε/2 := by
    intro u hu
    rw [uniq u (Finsupp.mem_support_iff.mp hu)]
    exact small
  have fixed : ∀ x ∈ X, r x = x := fun x h => (hr x h).1
  have tube : ∀ x ∈ X, ∀ y, dist y x < ε → ∀ t ∈ Set.Icc (0:ℝ) 1, r (blend t x y) ∈ X :=
    fun x h y hy t ht => (hr x h).2 _ ((dist_blend ht x y).trans_lt hy)
  let H := homotopy (transform c Q) r r.continuous
  have hp : ChainIn X (prism H (j+1) a) :=
    (SmoothReduction.prism_data c Q r fixed near tube a hx hs).2.1
  have e := hα _ hp
  have er : r.comp s = s := ContinuousMap.ext fun t => fixed _ (inside t)
  dsimp only [H,a] at e
  rw [boundary_succ, endpoint_single, zero_simplex, er, endpoint_single, one_simplex,
      map_sub, map_sub] at e
  change α (Finsupp.single (r.comp ((transform c Q).obj s)) 1) - α (Finsupp.single s 1) =
    -α (prism (homotopy (transform c Q) r r.continuous) j (boundary j (Finsupp.single s 1)))
  rw [← neg_sub, sub_eq_zero.mp e]

open OMA.CupCover

theorem exists_beta {n N : ℕ}
    (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (hα : ∀ b, ChainIn (P n) b → α (boundary 2 b) = 0)
    (_hε : 0 < ε)
    (r : C(HSpace n,HSpace n))
    (hr : ∀ x ∈ P n, r x = x ∧ ∀ y, dist y x < ε → r y ∈ P n)
    (c : Fin N → HSpace n) (Q : HSpace n → Fin N)
    (near : ∀ x ∈ P n, dist (c (Q x)) x < ε/2) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ t, s t ∈ P n) → (∀ x y, dist (s x) (s y) < ε/2) →
        α (Finsupp.single (r.comp (affineSimplex (c ∘ labels Q s))) 1) -
          α (Finsupp.single s 1) = β (boundary 1 (Finsupp.single s 1)) :=
  ⟨correction α r c Q, correction_eq α hα r hr c Q near⟩

end OMA.CupRound
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes W863PrismCoordinates W863BernsteinNatural W863VertexRounding
  W863SimplexSlice SmoothReduction

structure Mesh (X : Set (HSpace n)) (N : ℕ) where
  ε : ℝ
  pos : 0 < ε
  r : C(HSpace n,HSpace n)
  retract : ∀ x ∈ X, r x = x ∧ ∀ y, dist y x < ε → r y ∈ X
  regular : ContDiff ℝ ∞ r
  c : Fin N → HSpace n
  ρ : Fin N → HSpace n → ℝ
  q : HSpace n → Fin N
  smooth : ∀ i, ContDiff ℝ ∞ (ρ i)
  near : ∀ x ∈ X, dist (c (q x)) x < ε / 2
  total : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1
  active : ∀ y i, ρ i y ≠ 0 → dist (c i) y < ε / 2

lemma mesh_exists (hX : SmoothProj n d X) : ∃ N, Nonempty (Mesh X N) := by
  obtain ⟨R,hR,fix,ε,hε,h⟩ := uniform_tube hX
  obtain ⟨N,c,ρ,q,_,hs,hn,ht,ha⟩ := SmoothAS.cover hX (half_pos hε)
  refine ⟨N,⟨⟨ε,hε,⟨R,hR.continuous⟩,?_,hR,c,ρ,q,hs,hn,ht,ha⟩⟩⟩
  intro x hx
  refine ⟨fix x hx,fun y hy => ?_⟩
  change R y ∈ X
  simpa only [blend_one] using h x hx y hy 1 ⟨zero_le_one,le_rfl⟩

namespace Mesh
variable {N : ℕ} (A : Mesh X N)

def simplex (v : Fin (j+1) → Fin N) := A.r.comp (affineSimplex (A.c ∘ v))

def coeff (α : Co n) (v : Fin 3 → Fin N) : ℚ := α (Finsupp.single (A.simplex v) 1)
def T (α : Co n) (i l k : Fin N) : ℚ := A.coeff α ![i,l,k]

lemma simplex_map (v : Fin (j+1) → Fin N) (a : Fin (k+1) → Fin (j+1)) :
    (A.simplex v).comp (vertexMap a) = A.simplex (v ∘ a) :=
  congrArg (fun s => A.r.comp s) (affine_map (A.c ∘ v) a)

lemma simplex_face (v : Fin (j+2) → Fin N) (a : Fin (j+2)) :
    simplexFace (A.simplex v) a = A.simplex (v ∘ a.succAbove) := by
  have h := congrArg (fun s => A.r.comp s) (affine_map (A.c ∘ v) a.succAbove)
  exact h

def allowed (x : HSpace n) (i : Fin N) := dist (A.c i) x < A.ε

lemma inside (v : Fin (j+1) → Fin N) {x : HSpace n} (hx : x ∈ X)
    (hv : ∀ i, A.allowed x (v i)) : ∀ t, A.simplex v t ∈ X := fun t =>
  (A.retract x hx).2 _ (W863RipsRealization.dist_barycenter_lt
    (A.c ∘ v) t x (fun i _ => hv i))

lemma regular_simplex (v : Fin (j+1) → Fin N) : IsSmoothSimplex (A.simplex v) := by
  obtain ⟨g,hg,he⟩ := smooth_affine (A.c ∘ v)
  exact ⟨A.r ∘ g,fun m => (contDiff_infty.mp A.regular m).comp (hg m),fun t =>
    congrArg A.r (he t)⟩

end Mesh

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes SimplexStokes W863SimplexInterior W863BernsteinNatural W863VertexRounding
  W863SimplexSlice W863RegisteredSubdivision SmoothReduction

open R_wp_hodge_conjecture_R1_H2_R1_H1_R1

namespace Mesh
variable {N : ℕ} (A : Mesh X N) (α : Co n)
lemma face_value (v : Fin 4 → Fin N) (a : Fin 4) :
    α (Finsupp.single (simplexFace (A.simplex v) a) 1) =
      A.T α (v (a.succAbove 0)) (v (a.succAbove 1)) (v (a.succAbove 2)) := by
  rw [A.simplex_face,T,coeff]
  have e : v ∘ a.succAbove = ![v (a.succAbove 0),v (a.succAbove 1),v (a.succAbove 2)] := by
    funext b
    fin_cases b <;> rfl
  rw [e]

lemma relation (hα : Kills (X) α) (x : HSpace n) (hx : x ∈ X)
    (i l k a : Fin N) (hi : A.allowed x i) (hl : A.allowed x l)
    (hk : A.allowed x k) (ha : A.allowed x a) :
    A.T α l k a + A.T α i l a = A.T α i k a + A.T α i l k := by
  let v : Fin 4 → Fin N := ![i,l,k,a]
  have near : ∀ b : Fin 4, dist (A.c (v b)) x < A.ε := by
    intro b
    fin_cases b
    · exact hi
    · exact hl
    · exact hk
    · exact ha
  have inside : ∀ t, A.simplex v t ∈ X := fun t =>
    (A.retract x hx).2 _ (W863RipsRealization.dist_barycenter_lt
      (A.c ∘ v) t x (fun b _ => near b))
  have h := hα _ (single_in (A.simplex v) inside)
  rw [boundary_atom,map_sum] at h
  simp only [map_smul,A.face_value α,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Fin.val_zero,Fin.val_succ,smul_eq_mul] at h
  change 1 * A.T α l k a + (-1 * A.T α i k a + (1 * A.T α i l a +
    (-1 * A.T α i l k + 0))) = 0 at h
  linarith

lemma tag_good {x y : HSpace n} (hy : y ∈ X) (h : dist y x < A.ε/2) :
    A.allowed x (A.q y) := by
  exact (dist_triangle _ y _).trans_lt ((add_lt_add (A.near y hy) h).trans_eq (add_halves _))

lemma patch (hα : Kills X α) {x : HSpace n} (hx : x ∈ X) :
    Patch (A.T α) A.ρ x (A.allowed x) := by
  refine ⟨A.total x hx,?_,A.relation α hα _ hx⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos A.pos)] with y hy
  intro i hi
  exact (dist_triangle _ y _).trans_lt ((add_lt_add (A.active _ i hi) hy).trans_eq (add_halves _))

def form : AmbientForm (HSpace n) 2 :=
  transfer (A.T α) A.ρ (identityForm (HSpace n))

lemma unit_data (hα : Kills X α) (hX : SmoothProj n d X) :
    LocalData X d (identityForm (HSpace n)) (A.T α) A.ρ A.allowed :=
  ⟨hX,contDiff_const,(identity_closed (X := X) (d := d)).2,A.smooth,fun _ hx => A.patch α hα hx⟩

lemma form_closed (hα : Kills X α) (hX : SmoothProj n d X) :
    Closed d X (A.form α) := by
  refine ⟨contDiff_infty.mp (transfer_smooth (A.T α) A.smooth
    (show ContDiff ℝ ∞ (identityForm (HSpace n)) from contDiff_const)),?_⟩
  intro U z hz u hu
  have hp := (hz.2.2 u hu).2
  exact (A.patch α hα hp).transfer_closed (A.tag_good hp (by rw [dist_self]; exact half_pos A.pos))
    A.smooth contDiff_const ((A.unit_data α hα hX).closed U z hz u hu)

end Mesh

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes SimplexStokes W863SimplexInterior W863BernsteinNatural W863VertexRounding
  W863SimplexSlice W863RegisteredSubdivision SmoothReduction

open R_wp_hodge_conjecture_R1_H2_R1_H1_R1

namespace Mesh
variable {N : ℕ} (A : Mesh X N) (α : Co n)

lemma origin (s : Simplex 0 (HSpace n)) : simplexPeriod (identityForm (HSpace n)) s = 1 := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex 0 = Set.univ := by
    ext t
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  change (∫ _t in OMA.S_wp_hodge_conjecture.stdSimplex 0, (1:ℂ)) = 1
  rw [h,setIntegral_univ,integral_const]
  simp [measureReal_def,MeasureTheory.volume_pi]

lemma small_tag (hα : Kills X α)
    (s : Simplex 2 (HSpace n)) (hs : ∀ t, s t ∈ X)
    (hf : ∀ t u, dist (s t) (s u) < A.ε/2) :
    faceTag (A.T α) A.q s = α (Finsupp.single s 1) +
      CupRound.correction α A.r A.c A.q (boundary 1 (Finsupp.single s 1)) := by
  have h := CupRound.correction_eq α hα A.r A.retract A.c A.q A.near s hs hf
  have e : ![labels A.q s 0,labels A.q s (0 : Fin 2).succ,
      labels A.q s (0 : Fin 1).succ.succ] = labels A.q s := by
    funext i
    fin_cases i <;> rfl
  rw [faceTag,first_tail,first_zero,first,T,e,← h]
  exact (add_sub_cancel _ _).symm

lemma small_period (hα : Kills X α) (hX : SmoothProj n d X)
    {c : Chain 2 (HSpace n)} (hc : OK X c)
    (hf : ∀ s, c s ≠ 0 → ∀ t u, dist (s t) (s u) < A.ε/2) :
    period (A.form α) c = (α c : ℂ) := by
  let R := Finsupp.linearCombination ℚ
    (CupForward.correction (A.T α) A.ρ (identityForm (HSpace n)) A.q)
  let β := CupRound.correction α A.r A.c A.q
  let f := Algebra.linearMap ℚ ℂ
  let F := R.comp (boundary 1) + f.comp (α + β.comp (boundary 1))
  have he : periods (A.form α) c = F c := by
    apply on_eq
    intro s hs
    have hu := (A.unit_data α hα hX).simplex A.q (hc.2.1 s hs) (hc.1 s hs)
      (fun t u => A.tag_good (hc.1 s hs u) (hf s hs u t))
    rw [origin,mul_one,A.small_tag α hα s (hc.1 s hs) (hf s hs)] at hu
    simp only [periods,Finsupp.linearCombination_single,one_smul,F,LinearMap.add_apply,
      LinearMap.comp_apply,R,cob_atom]
    exact hu
  have hz : boundary 1 c = 0 := hc.2.2
  rw [← periods_eq,he]
  simp only [F,LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,add_zero,zero_add]
  rfl

end Mesh

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open VerifiedStokes SimplexStokes W863SimplexInterior W863BernsteinNatural W863VertexRounding
  W863SimplexSlice W863RegisteredSubdivision SmoothReduction

open R_wp_hodge_conjecture_R1_H2_R1_H1_R1

namespace Mesh
variable {N : ℕ} (A : Mesh X N) (α : Co n)

lemma models (hα : Kills X α) (hX : SmoothProj n d X) : Models X (A.form α) α := by
  intro c hc
  have h := A.form_closed α hα hX
  obtain ⟨L,hL⟩ := OnCharts.rep hX (contDiff_infty.mpr h.1) h.2
  obtain ⟨r,hr⟩ := W863SmallChains.eventually_diameter c (half_pos A.pos)
  obtain ⟨ie,ze,b,ib,eb⟩ := iterate_representative r c hc.1 hc.2.2
  have se := smooth_iterate r hc.2.1
  have eq := hL.kills b ib
  have eq' := hα b ib
  rw [eb,map_sub,sub_eq_zero] at eq eq'
  rw [← hL.agree c hc.1 hc.2.1,eq,hL.agree _ ie se,eq']
  exact A.small_period α hα hX ⟨ie,se,ze⟩ (fun s hs => hr r le_rfl s
    (Finsupp.mem_support_iff.mpr hs))

theorem represent (hX : SmoothProj n d X) (A : Mesh X N)
    (b : Co n) (hb : Kills X b) :
    ∃ B : ZTwo d X, Models X B.val b :=
  ⟨⟨A.form b,A.form_closed b hb hX⟩,A.models b hb hX⟩

end Mesh

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

abbrev TupleCo (N q : ℕ) := (Fin q → Fin N) → ℚ

def prep (D : TupleCo N (q+1)) (i : Fin N) : TupleCo N q :=
  fun v => D (Fin.cons i v)

lemma prep_cob (D : TupleCo N (q+1)) (i : Fin N) :
    prep (OMA.Kahl.cob D) i = D - OMA.Kahl.cob (prep D i) := by
  funext v
  have h0 : ((0 : Fin (q+2)).removeNth (Fin.cons i v : Fin (q+2) → Fin N)) = v := by
    funext t
    simp [Fin.removeNth]
  have h1 (a : Fin (q+1)) : a.succ.removeNth (Fin.cons i v : Fin (q+2) → Fin N) =
      Fin.cons i (a.removeNth v) := by
    funext t
    cases t using Fin.cases <;> simp [Fin.removeNth,Fin.succ_succAbove_succ]
  change OMA.Kahl.cob D (Fin.cons i v) = D v - OMA.Kahl.cob (prep D i) v
  rw [OMA.Kahl.cob,Fin.sum_univ_succ,h0,OMA.Kahl.cob]
  simp only [h1,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg,prep]

/-- Sum of ordered tensor coefficients against successive exterior
products of the differentials of the partition functions. -/
def diffSum (l : Fin N → E →L[ℝ] ℝ) : (q : ℕ) → TupleCo N q → Fibre E q
  | 0, D => (D ![] : ℂ) • unit0
  | q+1, D => ∑ i, out (l i) (diffSum l q (prep D i))

lemma diffSum_sub (l : Fin N → E →L[ℝ] ℝ) (D F : TupleCo N q) :
    diffSum l q (D-F) = diffSum l q D - diffSum l q F := by
  induction q with
  | zero =>
    simp only [diffSum,Pi.sub_apply,Rat.cast_sub]
    module
  | succ q ih =>
    have e (i : Fin N) : prep (D-F) i = prep D i - prep F i := rfl
    simp only [diffSum,e,ih,map_sub,Finset.sum_sub_distrib]

lemma diffSum_scale (l : Fin N → E →L[ℝ] ℝ) (r : ℚ) (D : TupleCo N q) :
    diffSum l q (r • D) = (r:ℂ) • diffSum l q D := by
  induction q with
  | zero =>
    simp only [diffSum,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_smul]
  | succ q ih =>
    have e (i : Fin N) : prep (r • D) i = r • prep D i := rfl
    simp only [diffSum,e,ih,map_smul,Finset.smul_sum]

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma out_empty (F : Fibre E j) : out (0 : E →L[ℝ] ℝ) F = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [out_apply]
  simp only [_root_.zero_apply,mul_zero,zero_smul,Finset.sum_const_zero]
  rfl

lemma out_total (l : Fin N → E →L[ℝ] ℝ) (h : ∑ i, l i = 0)
    (F : Fibre E j) : ∑ i, out (l i) F = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.sum_apply]
  simp_rw [out_apply]
  rw [Finset.sum_comm]
  change _ = (0:ℂ)
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_smul,← Finset.mul_sum,← _root_.sum_apply,h]
  simp

lemma diffSum_cob (l : Fin N → E →L[ℝ] ℝ) (h : ∑ i, l i = 0) (D : TupleCo N q) :
    diffSum l (q+1) (OMA.Kahl.cob D) = 0 := by
  induction q with
  | zero =>
    have e (i : Fin N) : prep (OMA.Kahl.cob D) i = D := by
      funext v
      simp only [prep,OMA.Kahl.cob,Fin.sum_univ_succ,Finset.univ_eq_empty,
        Finset.sum_empty,add_zero,Fin.val_zero,pow_zero,one_mul]
      exact congrArg D (Subsingleton.elim _ _)
    rw [diffSum]
    simp_rw [e]
    exact out_total l h _
  | succ q ih =>
    rw [diffSum]
    simp_rw [prep_cob,diffSum_sub,ih,sub_zero]
    exact out_total l h _

lemma diffSum_local (l : Fin N → E →L[ℝ] ℝ)
    (ok : Fin N → Prop) (h : ∀ i, ¬ok i → l i = 0)
    (A B : TupleCo N q) (he : ∀ v, (∀ i, ok (v i)) → A v = B v) :
    diffSum l q A = diffSum l q B := by
  induction q with
  | zero =>
    rw [diffSum,diffSum,he _ (fun i => Fin.elim0 i)]
  | succ q ih =>
    rw [diffSum,diffSum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : ok i
    · apply congrArg (out (l i))
      apply ih
      intro v hv
      apply he
      intro k
      cases k using Fin.cases with
      | zero => exact hi
      | succ k => exact hv k
    rw [h i hi,out_empty,out_empty]

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

def diffs (ρ : Fin N → E → ℝ) (x : E) := fun i => fderiv ℝ (ρ i) x
def evalD (ρ : Fin N → E → ℝ) (D : TupleCo N q) : AmbientForm E q :=
  fun x => diffSum (diffs ρ x) q D

lemma total_zero (ρ : Fin N → E → ℝ) (hr : ∀ i, ContDiff ℝ ∞ (ρ i))
    {x : E} (hx : ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1) :
    ∑ i, diffs ρ x i = 0 := by
  have h : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hx
  have k : fderiv ℝ (fun y => ∑ i, ρ i y) x = fderiv ℝ (fun _ : E => (1 : ℝ)) x := h.fderiv_eq
  rw [fderiv_fun_sum (fun i _ => (hr i).differentiable (by simp) x),
    fderiv_const_apply] at k
  exact k

lemma diffSum_face (l : Fin N → E →L[ℝ] ℝ) (h : ∑ i, l i = 0)
    (D : TupleCo N q) (i : Fin N) :
    diffSum l q (prep (OMA.Kahl.cob D) i) = diffSum l q D := by
  cases q with
  | zero =>
    suffices prep (OMA.Kahl.cob D) i = D by rw [this]
    funext v
    simp only [prep,OMA.Kahl.cob,Fin.sum_univ_succ,Finset.univ_eq_empty,
        Finset.sum_empty,add_zero,Fin.val_zero,pow_zero,one_mul]
    exact congrArg D (Subsingleton.elim _ _)
  | succ q => rw [prep_cob,diffSum_sub,diffSum_cob _ h,sub_zero]

lemma evalD_pair (ρ : Fin N → E → ℝ) (D : TupleCo N (q+2)) :
    evalD ρ D = ∑ i, ∑ k, prodF (fun x => area (diffs ρ x i) (diffs ρ x k))
      (evalD ρ (prep (prep D i) k)) := by
  funext x
  simp only [evalD,diffSum,Finset.sum_apply,prodF_apply,mul_area,map_sum]

lemma evalD_zero (ρ : Fin N → E → ℝ) (D : TupleCo N 0) :
    evalD ρ D = (D ![] : ℂ) • identityForm E := rfl

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma identity_zero (p : E) : extDeriv (identityForm E) p = 0 := by
  unfold identityForm
  rw [extDeriv,fderiv_const_apply,ContinuousAlternatingMap.alternatizeUncurryFin,map_zero]

lemma outer_unit {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (p : E) :
    extDeriv (fun y => f y • identityForm E y) p = out (fderiv ℝ f p) unit0 := by
  rw [product_d (η := identityForm E) hf contDiff_const,identity_zero,smul_zero]
  exact zero_add (out (fderiv ℝ f p) unit0)

lemma area_primitive {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ θ : AmbientForm E 1, ContDiff ℝ ∞ θ ∧
      (fun y => area (fderiv ℝ f y) (fderiv ℝ g y)) = extDeriv θ := by
  let G : AmbientForm E 0 := fun y => g y • identityForm E y
  have hG : ContDiff ℝ ∞ G := hg.smul contDiff_const
  refine ⟨fun y => f y • extDeriv G y,hf.smul (smooth_d hG),?_⟩
  funext y
  rw [product_d hf (smooth_d hG),dd hG,Pi.zero_apply,smul_zero,zero_add]
  have eq : extDeriv G y = out (fderiv ℝ g y) unit0 := outer_unit hg y
  rw [eq]
  rfl

lemma exact_area {f g : HSpace n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ExactTwo d X (fun y => area (fderiv ℝ f y) (fderiv ℝ g y)) := by
  obtain ⟨θ,hθ,e⟩ := area_primitive hf hg
  rw [e]
  exact ⟨θ,hθ,fun _ _ _ _ _ _ => rfl⟩

lemma closed_area {f g : HSpace n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Closed d X (fun y => area (fderiv ℝ f y) (fderiv ℝ g y)) := by
  obtain ⟨θ,hθ,e⟩ := area_primitive hf hg
  rw [e]
  exact d_closed hθ

lemma closed_evalD {ρ : Fin N → HSpace n → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (ρ i))
    (D : TupleCo N (2*m)) : Closed d X (evalD ρ D) := by
  induction m with
  | zero =>
    change Closed d X (evalD ρ (q := 0) D)
    rw [evalD_zero]
    exact (closedSpace d X 0).smul_mem _ identity_closed
  | succ m ih =>
    change Closed d X (evalD ρ (q := 2*m+2) D)
    rw [evalD_pair]
    refine (closedSpace d X _).sum_mem fun i _ => (closedSpace d X _).sum_mem fun k _ => ?_
    exact prod_closed (closed_area (hr i) (hr k)) (ih _)

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma d_coeff (T : Fin N → Fin N → Fin N → ℚ) (ρ : Fin N → E → ℝ)
    (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (i k : Fin N) (p : E) :
    fderiv ℝ (CupForward.coeff T ρ i k) p =
      ∑ a, (T i k a : ℝ) • diffs ρ p a := by
  unfold CupForward.coeff
  rw [fderiv_fun_sum (fun a _ => ((h a).differentiable (by simp) p).mul_const _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq : (fun y => ρ a y * (T i k a : ℝ)) = (T i k a : ℝ) • ρ a :=
    funext fun _ => mul_comm _ _
  rw [eq,fderiv_const_smul ((h a).differentiable (by simp) p)]
  rfl

lemma overlap_d (T : Fin N → Fin N → Fin N → ℚ) (ρ : Fin N → E → ℝ)
    (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (i k : Fin N) (p : E) :
    extDeriv (CupForward.overlap T ρ (identityForm E) i k) p =
      ∑ a, (T i k a : ℂ) • out (diffs ρ p a) unit0 := by
  unfold CupForward.overlap
  rw [outer_unit (coeff_smooth T h i k),d_coeff T ρ h]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [out_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,Fin.val_zero,pow_zero,one_mul,unit0_apply,
    _root_.sum_apply,_root_.smul_apply,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,Complex.real_smul,mul_one,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ratCast,Complex.ofReal_one]

lemma local_d (T : Fin N → Fin N → Fin N → ℚ) (ρ : Fin N → E → ℝ)
    (h : ∀ i, ContDiff ℝ ∞ (ρ i)) (i : Fin N) (p : E) :
    extDeriv (localForm T ρ (identityForm E) i) p =
      ∑ k, ∑ a, (T i k a : ℂ) • area (diffs ρ p k) (diffs ρ p a) := by
  unfold localForm
  rw [blend_d_exact h (overlap_smooth (η := identityForm E) T h contDiff_const i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [overlap_d T ρ h]
  change out (diffs ρ p k) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  rfl

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma diffSum_two (l : Fin N → E →L[ℝ] ℝ) (F : TupleCo N (q+2)) :
    diffSum l (q+2) F =
      ∑ k, ∑ a, mulL (area (l k) (l a)) (diffSum l q (prep (prep F k) a)) := by
  rw [diffSum]
  simp only [diffSum,map_sum,mul_area]

lemma diffSum_three (l : Fin N → E →L[ℝ] ℝ) (F : TupleCo N 3) (i : Fin N) :
    diffSum l 2 (prep F i) =
      ∑ k, ∑ a, (F ![i,k,a] : ℂ) • area (l k) (l a) := by
  rw [diffSum_two (q := 0)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [diffSum,map_smul,mul_area]
  rfl

namespace Mesh
variable (A : Mesh X N) {α : Co n}
lemma read_local {x : HSpace n} (hx : x ∈ X) (hα : Kills X α)
    {i : Fin N} (hi : A.allowed x i) :
    A.form α x = ∑ k, ∑ a, (A.coeff α ![i,k,a] : ℂ) •
      area (diffs A.ρ x k) (diffs A.ρ x a) := by
  have h : ClosedAlong (identityForm (HSpace n)) x id := by
    intro v
    rw [identity_zero]
    rfl
  refine Eq.trans ?_ (local_d (A.T α) A.ρ A.smooth i x)
  exact ContinuousAlternatingMap.ext fun v =>
    (A.patch α hα hx).transfer_eval hi A.smooth contDiff_const h v

lemma read_anchor {x : HSpace n} (hx : x ∈ X) (hα : Kills X α)
    {i : Fin N} (hi : A.allowed x i) :
    diffSum (diffs A.ρ x) 2 (prep (A.coeff α) i) = A.form α x :=
  (diffSum_three _ _ _).trans (A.read_local hx hα hi).symm

end Mesh

end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open CupForward
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
variable {N q : ℕ}

open VerifiedStokes W863SupportClasses SmoothReduction

lemma factor_through {U V : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (L : U →ₗ[ℚ] ℚ) (D : U →ₗ[ℚ] V)
    (h : ∀ z, D z = 0 → L z = 0) :
    ∃ G : V →ₗ[ℚ] ℚ, ∀ z, L z = G (D z) := by
  obtain ⟨S,hS⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨G,hG⟩ := (L.comp S).exists_extend
  refine ⟨G,fun z => ?_⟩
  have h0 : D (S (D.rangeRestrict z)) = D z :=
    congrArg Subtype.val (LinearMap.congr_fun hS (D.rangeRestrict z))
  have he := h (z-S (D.rangeRestrict z)) (by rw [map_sub,h0,sub_self])
  rw [map_sub,sub_eq_zero] at he
  exact he.trans (LinearMap.congr_fun hG (D.rangeRestrict z)).symm

lemma factor_boundary (F : Chain (q+1) (HSpace n) →ₗ[ℚ] ℚ)
    (h : ∀ z, OK X z → F z = 0) :
    ∃ G : Chain q (HSpace n) →ₗ[ℚ] ℚ, ∀ z, ChainIn X z → IsSmoothChain z →
      F z = G (boundary q z) := by
  let V := supportedChains (q+1) X ⊓ smoothChains (HSpace n) (q+1)
  have hz (z : V) : ChainIn X z.val ∧ IsSmoothChain z.val :=
    ⟨(mem_supportedChains X _).mp z.property.1,(mem_smooth _).mp z.property.2⟩

  obtain ⟨G,hG⟩ := factor_through (F.comp V.subtype) ((boundary q).comp V.subtype)
    (fun z h0 => h z.val ⟨(hz z).1,(hz z).2,h0⟩)
  refine ⟨G,fun z h₁ h₂ => ?_⟩
  exact hG ⟨z,(mem_supportedChains X _).mpr h₁,(mem_smooth _).mpr h₂⟩

namespace Mesh
variable (A : Mesh X N)

lemma simplex_cob (G : Chain q (HSpace n) →ₗ[ℚ] ℚ) (v : Fin (q+2) → Fin N) :
    G (boundary q (Finsupp.single (A.simplex v) 1)) =
      OMA.Kahl.cob (fun u => G (Finsupp.single (A.simplex u) 1)) v := by
  rw [boundary_atom,map_sum,OMA.Kahl.cob]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,A.simplex_face]
  rfl

lemma simplex_factor (F : Chain q (HSpace n) →ₗ[ℚ] ℚ) (hq : 0 < q)
    (h : ∀ z, OK X z → F z = 0) :
    ∃ D : (Fin q → Fin N) → ℚ,
      ∀ x ∈ X, ∀ v : Fin (q+1) → Fin N, (∀ i, A.allowed x (v i)) →
        F (Finsupp.single (A.simplex v) 1) = OMA.Kahl.cob D v := by
  cases q with
  | zero => omega
  | succ q =>
    obtain ⟨G,hG⟩ := factor_boundary F h
    refine ⟨fun u => G (Finsupp.single (A.simplex u) 1),?_⟩

    intro x hx v hv
    have hi := single_in _ (A.inside v hx hv)
    have hs : IsSmoothChain (Finsupp.single (A.simplex v) 1) :=
      (mem_smooth _).mp (Finsupp.single_mem_supported ℚ 1 (A.regular_simplex v))
    exact (hG _ hi hs).trans (A.simplex_cob G v)

lemma front_eq (v : Fin (q+3) → Fin N) :
    front (j := q) (A.simplex v) = A.simplex ![v 0,v 1,v 2] := by
  let p : Fin 3 → Fin (q+3) := fun i => ⟨i.val,by omega⟩
  have hp : v ∘ p = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  rw [← hp]
  exact A.simplex_map v p

lemma back_eq (v : Fin (q+3) → Fin N) :
    simplexFace (simplexFace (A.simplex v) 0) 0 =
      A.simplex (fun i : Fin (q+1) => v i.succ.succ) := by
  rw [A.simplex_face,A.simplex_face]
  simp only [Function.comp_def,Fin.zero_succAbove]

lemma simplex_T (α B : Co n) (m : ℕ) (v : Fin (2*(1+m)+1) → Fin N) :
    B (down α m (Finsupp.single (A.simplex v) 1)) =
      OMA.Kahl.T (A.coeff α) (A.coeff B) m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [down_succ,cap₂_single,A.front_eq,A.back_eq,map_smul,map_smul,smul_eq_mul,ih]
    rfl

theorem cob_of_down_zero {α B : Co n} (m : ℕ)
    (h : ∀ z : Chain (2*(1+m)) (HSpace n), OK X z → B (down α m z) = 0) :
    ∃ D : (Fin (2*(1+m)) → Fin N) → ℚ, ∀ x ∈ X, ∀ v, (∀ i, A.allowed x (v i)) →
      OMA.Kahl.T (A.coeff α) (A.coeff B) m v = OMA.Kahl.cob D v := by
  obtain ⟨D,hD⟩ := A.simplex_factor (B.comp (down α m)) (by omega) h
  exact ⟨D,fun x hx v hv => (A.simplex_T α B m v).symm.trans (hD x hx v hv)⟩

end Mesh
end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma prep_step (a b : TupleCo N 3) (m : ℕ) (i k l : Fin N) :
    prep (prep (prep (T a b (m+1)) i) k) l =
      (a ![i,k,l]) • prep (T a b m) l := by
  funext v
  rfl

namespace Mesh
variable (A : Mesh X N) {α B : Co n}

theorem power_local (hα : Kills X α) (hB : Kills X B)
    {x : HSpace n} (hx : x ∈ X) (m : ℕ)
    {i : Fin N} (hi : A.allowed x i) :
    diffSum (diffs A.ρ x) (2*(1+m)) (prep (OMA.Kahl.T (A.coeff α) (A.coeff B) m) i) =
      powF (A.form α) (A.form B) m x := by
  induction m generalizing i with
  | zero => exact A.read_anchor hx hB hi
  | succ m ih =>
    refine (diffSum_two (q := 2*(1+m)) (diffs A.ρ x)
      (prep (OMA.Kahl.T (A.coeff α) (A.coeff B) (m+1)) i)).trans ?_
    rw [powF_step,prodF_apply]
    conv_rhs => lhs; rw [A.read_local hx hα hi]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    rw [prep_step,diffSum_scale,map_smul]
    by_cases ha : A.allowed x a
    · rw [ih ha]
    have hz : diffs A.ρ x a = 0 := (A.patch α hα hx).zero_deriv ha
    rw [mul_area,mul_area,hz,out_empty,out_empty]

lemma cob_exact (hα : Kills X α) (hB : Kills X B) (m : ℕ)
    (h : ∀ z : Chain (2*(1+m)) (HSpace n), OK X z → B (down α m z) = 0) :
    ∃ D : TupleCo N (2*(1+m)), ∀ x ∈ X,
      powF (A.form α) (A.form B) m x = evalD A.ρ D x := by
  obtain ⟨D,hD⟩ := A.cob_of_down_zero m h
  refine ⟨D,?_⟩
  intro x hx
  have hi := A.tag_good hx (x := x) (by rw [dist_self]; exact half_pos A.pos)
  rw [← A.power_local hα hB hx m hi,evalD,← diffSum_face _ (total_zero A.ρ A.smooth
    (A.total _ hx)) D (A.q x)]
  apply diffSum_local _ (A.allowed x) (fun _ hn => (A.patch α hα hx).zero_deriv hn)
  intro v hv
  apply hD x hx
  intro k
  cases k using Fin.cases with
  | zero => exact hi
  | succ k => exact hv k

end Mesh

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma kill_pair (hX : SmoothProj n d X) {w : Windows d X}
    {e : BasisAt d (2*m+2)} {L : Pairing n (2*m+2)} (hL : Integrates w e L)
    {G : AmbientForm (HSpace n) 2} (hg : Closed d X G)
    {ρ : Fin N → HSpace n → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (ρ i))
    (D : TupleCo N (2*m+2)) : L G (evalD ρ D) = 0 := by
  obtain ⟨R⟩ := has_tube hX
  rw [evalD_pair,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hc := closed_evalD (d := d) (X := X) hr (prep (prep D i) a)
  have hb := closed_area (d := d) (X := X) (hr i) (hr a)
  exact (pair_exchange hL hg hb hc).trans
    (hL.stokes hX R _ _ hb (prod_closed hg hc) (exact_area (hr i) (hr a)))

lemma kill_diffSum (hX : SmoothProj n d X) {w : Windows d X}
    {e : BasisAt d (2*(1+m))} {L : Pairing n (2*(1+m))} (hL : Integrates w e L)
    {G : AmbientForm (HSpace n) 2} (hg : Closed d X G)
    {ρ : Fin N → HSpace n → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (ρ i))
    (D : TupleCo N (2*(1+m))) : L G (evalD ρ D) = 0 := by
  have H (q : ℕ) (he : q = 2*m+2) (e : BasisAt d q) (L : Pairing n q)
      (h : Integrates w e L) (D : TupleCo N q) : L G (evalD ρ D) = 0 := by
    subst q
    exact kill_pair hX h hg hr D
  exact H _ (by omega) e L hL D

end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open CupCover

variable {m : ℕ} {w : Windows d X} {e : BasisAt d (2*(1+m))}
  {L : Pairing n (2*(1+m))}

/-- Only the specified smooth cycles are used at this stage. -/
lemma rational_detect (hX : SmoothProj n d X) (hl : Integrates w e L)
    (hA : Detects d X m L (fs n)) (hpos : ¬Vanishes X (fs n))
    (represented : ∀ a : Co n, Kills X a → ∃ B : ZTwo d X, Models X B.val a) :
    ∃ (α : Co n) (A : ZTwo d X), Kills (P n) α ∧
      (∃ c, ChainIn (P n) c ∧ IsCycle c ∧ α c ≠ 0) ∧
      Models X A.val α ∧ Detects d X m L A.val := by
  obtain ⟨a,ha,ht⟩ := ambient_approximants n
  choose B hB using fun i => represented (a i) (restrict_cocycle hX (ha i))
  let F : ZTwo d X := ⟨fs n,fs_closed hX⟩
  have htd := detect_perturb hX hl F hA B fun c hc => by
    simp_rw [fun i => hB i c hc]
    exact ht c (ambient_in hX hc.1) hc.2.1
  unfold Vanishes at hpos
  push Not at hpos
  obtain ⟨c,ic,sc,zc,hc⟩ := hpos
  have hne : ∀ᶠ i in atTop, (a i c : ℂ) ≠ 0 :=
    (ht c (ambient_in hX ic) sc).eventually (isOpen_ne.mem_nhds hc)
  obtain ⟨i,hd,hn⟩ := (htd.and hne).exists
  exact ⟨a i,B i,ha i,⟨c,ambient_in hX ic,zc,fun h => hn (by rw [h,Rat.cast_zero])⟩,
    hB i,hd⟩

end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contraction and left exterior multiplication are anticommuting up to evaluation. -/
lemma ins_out (x : E) (l : E →L[ℝ] ℝ) (F : Fibre E (j+1)) :
    ins x (out l F) = (l x : ℂ) • F - out l (ins x F) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hs (i : Fin (j+1)) :
      i.succ.removeNth ((Fin.cons x v) : Fin (j+2) → E) = Fin.cons x (i.removeNth v) := by
    funext r
    induction r using Fin.cases with
    | zero => simp [Fin.removeNth]
    | succ t => simp [Fin.removeNth]
  have hz : (0 : Fin (j+2)).removeNth ((Fin.cons x v) : Fin (j+2) → E) = v := by
    funext r
    simp [Fin.removeNth]
  rw [ins_apply,out_apply,Fin.sum_univ_succ,hz,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply,out_apply,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_mul,Complex.coe_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ins_apply,Fin.cons_succ,hs,pow_succ]

lemma ins_out_zero (x : E) (l : E →L[ℝ] ℝ) (F : Fibre E 0) :
    ins x (out l F) = (l x : ℂ) • F := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ins_apply,out_apply,Fin.sum_univ_succ,ContinuousAlternatingMap.smul_apply]
  simp

lemma top [FiniteDimensional ℝ E] (h : Module.finrank ℝ E < k) (F : Fibre E k) : F = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact F.toAlternatingMap.map_linearDependent v (fun hi =>
    h.not_ge (by simpa using hi.fintype_card_le_finrank))

lemma ins_top [FiniteDimensional ℝ E] (h : Module.finrank ℝ E = j+1)
    (l : E →L[ℝ] ℝ) (x : E) (F : Fibre E (j+1)) :
    out l (ins x F) = (l x : ℂ) • F := by
  have H := ins_out x l F
  rw [top (show Module.finrank ℝ E < j + 1 + 1 by omega) (out l F), map_zero] at H
  exact (sub_eq_zero.mp H.symm).symm

variable {ι : Type} [Fintype ι]

lemma out_reconstruct (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ z, ∑ i, l i z • e i = z)
    (r : E →L[ℝ] ℝ) (F : Fibre E j) :
    ∑ i, (r (e i) : ℂ) • out (l i) F = out r F := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    out_apply,Complex.coe_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh := congrArg r (h (v a))
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  rw [←hh,Finset.mul_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring

lemma out_degree (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ z, ∑ i, l i z • e i = z) (F : Fibre E (j+1)) :
    ∑ i, out (l i) (ins (e i) F) = ((j:ℂ) + 1) • F := by
  have hh : ∑ i, (l i).smulRight (ins (e i) F) = F.curryLeft := by
    ext1 x
    have h' := congrArg F.curryLeft (h x)
    simp only [map_sum,map_smul] at h'
    simp only [_root_.sum_apply,ContinuousLinearMap.smulRight_apply]
    exact h'

  have hh' := congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ) hh
  rw [map_sum,ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft] at hh'
  rw [← Nat.cast_smul_eq_nsmul ℂ (j+1) F,Nat.cast_add,Nat.cast_one] at hh'
  exact hh'

lemma zero_of_out (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ z, ∑ i, l i z • e i = z)
    (ho : ∀ i, l i (e i) = 1)
    (hj : j+1 < Fintype.card ι)
    (F : Fibre E (j+1)) (hz : ∀ i, out (l i) F = 0) : F = 0 := by
  have hv (i : ι) : out (l i) (ins (e i) F) = F := by
    have hh := ins_out (e i) (l i) F
    rw [hz,map_zero,ho,Complex.ofReal_one,one_smul] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have he := out_degree e l h F
  simp only [hv,Finset.sum_const,Finset.card_univ] at he
  rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_one (R := ℂ),← Nat.cast_add] at he
  by_contra hf
  have : (Fintype.card ι : ℂ) = ((j+1 : ℕ) : ℂ) := smul_left_injective ℂ hf he
  exact hj.ne' (by exact_mod_cast this)

/-- Left multiplication by a complex-valued one-form, expanded in a real frame. -/
def outOne (e : ι → E) (l : ι → E →L[ℝ] ℝ) (F : Fibre E j) :
    Fibre E 1 →ₗ[ℂ] Fibre E (j+1) where
  toFun b := ∑ i, b ![e i] • out (l i) F
  map_add' A B := by
    simp only [ContinuousAlternatingMap.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => _root_.add_smul (A ![e i]) (B ![e i]) (out (l i) F)
  map_smul' a A := by
    simp only [RingHom.id_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,Finset.smul_sum,mul_smul]

lemma outOne_real (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ z, ∑ i, l i z • e i = z)
    (r : E →L[ℝ] ℝ) (F : Fibre E j) :
    outOne e l F (out r unit0) = out r F := by
  refine Eq.trans ?_ (out_reconstruct e l h r F)
  change ∑ i, out r unit0 ![e i] • out (l i) F = _
  simp [out_apply,unit0_apply]

lemma ins_area (x : E) (r t : E →L[ℝ] ℝ) :
    ins x (area r t) = (r x : ℂ) • out t unit0 - (t x : ℂ) • out r unit0 := by
  change ins x (out r (out t unit0)) = _
  rw [ins_out,ins_out_zero,map_smul]

lemma ins_mul [FiniteDimensional ℝ E] (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ z, ∑ i, l i z • e i = z)
    (x : E) (A : Fibre E 2) (F : Fibre E (j+1)) :
    ins x (mulL A F) = outOne e l F (ins x A) + mulL A (ins x F) := by
  refine by_area ((ins x).comp (mulL.flip F))
    ((outOne e l F).comp (ins x) + mulL.flip (ins x F)) ?_ A
  intro r t
  change ins x (mulL (area r t) F) =
    outOne e l F (ins x (area r t)) + mulL (area r t) (ins x F)
  rw [ins_area,mul_area,mul_area,ins_out,ins_out,map_sub,map_smul,
    map_sub,map_smul,map_smul,outOne_real e l h,outOne_real e l h]
  abel

lemma ins_coords (e : ι → E) (l : ι → E →L[ℝ] ℝ)
    (h : ∀ z, ∑ i, l i z • e i = z)
    (x : E) (A : Fibre E 2) :
    ∑ i, A ![x,e i] • out (l i) unit0 = ins x A := by
  have he := out_degree e l h (ins x A)
  simp only [Nat.cast_zero,zero_add,one_smul] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : ins (e i) (ins x A) = A ![x,e i] • unit0 := by
    apply ContinuousAlternatingMap.ext
    intro w
    rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,unit0_apply,mul_one,
      ins_apply,ins_apply]
    have hw : w = ![] := Subsingleton.elim _ _
    rw [hw]
    rfl
  rw [hv,map_smul]

lemma ins_real {A : Fibre E 2} (x : E) (r : E →L[ℝ] ℝ)
    (ha : ∀ y, A ![x,y] = (r y : ℂ)) : ins x A = out r unit0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨y,rfl⟩ : ∃ (y : E), v = ![y] := ⟨v 0,by funext i; fin_cases i; rfl⟩
  change A ![x,y] = _
  simp [ha,out_apply,unit0_apply]
end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real orthonormal frame on a Hermitian vector space with the actual
fundamental form. No orientation of the chosen frame is assumed. -/
structure Frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E →L[ℝ] E →L[ℝ] ℝ
  J : E →L[ℝ] E
  Ω : Fibre E 2
  e : Fin (Module.finrank ℝ E) → E
  repr : ∀ x, ∑ i, g (e i) x • e i = x
  unit : ∀ i, g (e i) (e i) = 1
  sy : ∀ x y, g x y = g y x
  sq : ∀ x, J (J x) = -x
  iso : ∀ x y, g (J x) (J y) = g x y
  form : ∀ x y, Ω ![x,y] = (g (J x) y : ℂ)

lemma power_step (A B : Fibre E 2) (k : ℕ) :
    power A B (k+1) = mulL A (power A B k) := rfl

lemma power_exchange [FiniteDimensional ℝ E] (A B : Fibre E 2) (k : ℕ) :
    power A B (k+1) = mulL B (power A A k) := by
  induction k with
  | zero => exact mulL_comm A B
  | succ k ih => rw [power_step,ih,mul_exchange,power_step]

namespace Frame
variable (P : Frame E)

abbrev l (i : Fin (Module.finrank ℝ E)) := P.g (P.e i)
abbrev r (x : E) := P.g (P.J x)
abbrev y (i : Fin (Module.finrank ℝ E)) := -P.J (P.e i)

def tr (A : Fibre E 2) : ℂ := (∑ i, A ![P.e i,P.J (P.e i)]) / 2

lemma j_y (i : Fin (Module.finrank ℝ E)) : P.J (P.y i) = P.e i := by
  rw [y,map_neg,P.sq,neg_neg]

lemma r_y (i : Fin (Module.finrank ℝ E)) : P.r (P.y i) = P.l i := by
  rw [r,P.j_y]

lemma l_y (i j : Fin (Module.finrank ℝ E)) :
    (P.l i (P.y j) : ℂ) = P.Ω ![P.e i,P.e j] := by
  rw [P.form,l,← P.iso (P.e i),P.j_y]

lemma ins_omega (x : E) : ins x P.Ω = out (P.r x) unit0 :=
  ins_real x _ (P.form x)

lemma tr_omega : P.tr P.Ω = (Module.finrank ℝ E : ℂ) / 2 := by
  simp [tr,P.form,P.iso,P.unit]

variable [FiniteDimensional ℝ E]

lemma ins_omega_mul (x : E) (F : Fibre E (j+1)) :
    ins x (mulL P.Ω F) = out (P.r x) F + mulL P.Ω (ins x F) := by
  rw [ins_mul P.e P.l P.repr,P.ins_omega,outOne_real P.e P.l P.repr]

lemma ins_power (x : E) (B : Fibre E 2) (m : ℕ) :
    ins x (power P.Ω B (m+1)) =
      ((m:ℂ)+1) • out (P.r x) (power P.Ω B m) +
        ∑ i, B ![x,P.e i] • out (P.l i) (power P.Ω P.Ω m) := by
  induction m with
  | zero =>
    change ins x (mulL P.Ω B) = ((↑(0:ℕ):ℂ)+1) • out (P.r x) B +
      ∑ i, B ![x,P.e i] • out (P.l i) P.Ω
    rw [P.ins_omega_mul,Nat.cast_zero,zero_add,one_smul,← ins_coords P.e P.l P.repr x B]
    simp only [map_sum,map_smul,mul_out,mul_unit0]
  | succ m ih =>
    rw [power_step,P.ins_omega_mul,ih]
    simp only [map_sum,map_smul,map_add,mul_out,Nat.cast_succ]
    rw [← add_assoc]
    congr 1
    rw [add_smul ((m:ℂ)+1) 1 (out (P.r x) (power P.Ω B (m+1))),one_smul]
    exact add_comm _ _

lemma ins_pure (x : E) (m : ℕ) :
    ins x (power P.Ω P.Ω (m+1)) =
      ((m:ℂ)+2) • out (P.r x) (power P.Ω P.Ω m) := by
  rw [P.ins_power]
  simp only [P.form]
  rw [out_reconstruct P.e P.l P.repr (P.r x)]
  rw [show (m:ℂ)+2 = ((m:ℂ)+1)+1 by ring,
    add_smul ((m:ℂ)+1) 1 (out (P.r x) (power P.Ω P.Ω m)),one_smul]

lemma pure_nonzero {m : ℕ} (hm : 2*(1+m) ≤ Module.finrank ℝ E) :
    power P.Ω P.Ω m ≠ 0 := by
  induction m with
  | zero =>
    change P.Ω ≠ 0
    intro h
    let i : Fin (Module.finrank ℝ E) := ⟨0,by omega⟩
    have hz := P.form (P.e i) (P.J (P.e i))
    rw [P.iso,P.unit,h,Complex.ofReal_one] at hz
    exact zero_ne_one hz
  | succ m ih =>
    intro h
    have ho (i : Fin (Module.finrank ℝ E)) :
        out (P.l i) (power P.Ω P.Ω m) = 0 := by
      have he := P.ins_pure (P.y i) m
      rw [P.r_y,h,map_zero] at he
      exact (smul_eq_zero.mp he.symm).resolve_left (by
        exact_mod_cast (show m+2 ≠ 0 by omega))
    have hn : 2*(1+m) < Fintype.card (Fin (Module.finrank ℝ E)) := by simp only [Fintype.card_fin]; omega
    apply ih (by omega)
    cases m with
    | zero => exact zero_of_out P.e P.l P.repr P.unit hn _ ho
    | succ m => exact zero_of_out P.e P.l P.repr P.unit hn _ ho

end Frame

lemma mul_real {A : Fibre E 2} {F : Fibre E j}
    (ha : ∀ x y, (A ![x,y]).im = 0) (hf : ∀ v, (F v).im = 0)
    (w : Fin (j+2) → E) : (mulL A F w).im = 0 := by
  rw [mulL_eq,mul_apply,wedge_eq,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro σ _
  induction σ using Quotient.inductionOn' with
  | _ π =>
    rw [term_perm]
    have h (v : Fin 2 → E) : (A v).im = 0 := by
      rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
      exact ha _ _
    simp [Units.smul_def,zsmul_eq_mul,Complex.mul_im,h,hf]

namespace Frame
variable (P : Frame E)
lemma pure_real (m : ℕ) (v : Fin (2*(1+m)) → E) :
    (power P.Ω P.Ω m v).im = 0 := by
  induction m with
  | zero =>
    change (P.Ω v).im = 0
    change Fin 2 → E at v
    rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl,P.form]
    exact Complex.ofReal_im _
  | succ k ih =>
    rw [power_step]
    exact mul_real (fun x y => by rw [P.form]; rfl) ih _

end Frame
end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma neg_first (A : Fibre E 2) (x y : E) :
    A ![-x,y] = -A ![x,y] := by
  change A.curryLeft (-x) ![y] = -A.curryLeft x ![y]
  rw [map_neg,ContinuousAlternatingMap.neg_apply]

lemma neg_second (A : Fibre E 2) (x y : E) :
    A ![x,-y] = -A ![x,y] := by
  rw [reverse_two A (-y),neg_first,reverse_two A x,neg_neg]

namespace Frame
variable (P : Frame E)

lemma read_right (A : Fibre E 2) (x y : E) :
    ∑ i, A ![x,P.e i] * (P.l i y : ℂ) = A ![x,y] := by
  have h := congrArg (fun z => ((A.curryLeft x).curryLeft z) ![]) (P.repr y)
  simp only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,Complex.real_smul] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma read_omega (A : Fibre E 2) (x y : E) :
    ∑ i, A ![x,P.e i] * P.Ω ![y,P.e i] = A ![x,P.J y] := by
  refine Eq.trans ?_ (P.read_right A x (P.J y))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.form,P.sy,l]

lemma sum_tr (A : Fibre E 2) :
    ∑ i, ∑ j, A ![P.e i,P.e j] * P.Ω ![P.e i,P.e j] = 2 * P.tr A := by
  simp_rw [P.read_omega]
  unfold tr
  ring

lemma sum_mul (A : Fibre E 2) (F : Fibre E j) (z : Fin (j+2) → E) :
    ∑ i, ∑ k, A ![P.e i,P.e k] * mulL (area (P.l i) (P.l k)) F z =
      2 * mulL A F z := by
  have he := congrArg (fun B => mulL B F z) (decompose P.e P.l P.repr A)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul] at he
  exact he

variable [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = 2*(1+(m+1)))

include h in
lemma pure_area (i k : Fin (Module.finrank ℝ E)) (z : Fin (2*(1+(m+1))) → E) :
    ((m:ℂ)+2) * mulL (area (P.l i) (P.l k)) (power P.Ω P.Ω m) z =
      P.Ω ![P.e i,P.e k] * power P.Ω P.Ω (m+1) z := by
  have he := ins_top h (P.l i) (P.y k) (power P.Ω P.Ω (m+1))
  rw [P.ins_pure,P.r_y,map_smul,P.l_y] at he
  rw [mul_area]
  exact DFunLike.congr_fun he z

include h in
lemma pure_trace (A : Fibre E 2) (z : Fin (2*(1+(m+1))) → E) :
    ((m:ℂ)+2) * power P.Ω A (m+1) z = P.tr A * power P.Ω P.Ω (m+1) z := by
  rw [power_exchange]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [mul_left_comm,← P.sum_mul,← mul_assoc 2,← P.sum_tr]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,P.pure_area h,mul_assoc]

include h in
lemma mixed_area (A : Fibre E 2) (i k : Fin (Module.finrank ℝ E))
    (z : Fin (2*(1+(m+1))) → E) :
    ((m:ℂ)+1) * mulL (area (P.l i) (P.l k)) (power P.Ω A m) z +
      ∑ j, A ![P.y k,P.e j] * mulL (area (P.l i) (P.l j)) (power P.Ω P.Ω m) z =
        P.Ω ![P.e i,P.e k] * power P.Ω A (m+1) z := by
  have he := ins_top h (P.l i) (P.y k) (power P.Ω A (m+1))
  rw [P.ins_power,P.r_y,map_add,map_smul,P.l_y] at he
  simp only [map_sum,map_smul] at he
  have hh := DFunLike.congr_fun he z
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply,smul_eq_mul] at hh
  simp only [mul_area]
  exact hh

include h in
lemma mixed_area_trace (A : Fibre E 2) (i k : Fin (Module.finrank ℝ E))
    (z : Fin (2*(1+(m+1))) → E) :
    ((m:ℂ)+2) * (((m:ℂ)+1) * mulL (area (P.l i) (P.l k)) (power P.Ω A m) z) =
      (P.Ω ![P.e i,P.e k] * P.tr A - A ![P.J (P.e i),P.J (P.e k)]) *
        power P.Ω P.Ω (m+1) z := by
  rw [eq_sub_of_add_eq (P.mixed_area h A i k z),mul_sub,mul_left_comm,P.pure_trace h,
    Finset.mul_sum]
  simp_rw [mul_left_comm ((m:ℂ)+2),P.pure_area h,← mul_assoc]
  rw [← Finset.sum_mul,P.read_omega]
  unfold y
  rw [neg_first,reverse_two A (P.J (P.e i)),neg_neg,sub_mul]

def pair (B A : Fibre E 2) : ℂ :=
  (∑ i, ∑ k, B ![P.e i,P.e k] * A ![P.J (P.e i),P.J (P.e k)]) / 2

include h in
theorem hodge_identity (B A : Fibre E 2) (z : Fin (2*(1+(m+1))) → E) :
    ((m:ℂ)+2) * (((m:ℂ)+1) * mulL B (power P.Ω A m) z) =
      (P.tr B * P.tr A - P.pair B A) * power P.Ω P.Ω (m+1) z := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  have hr : 2 * (P.tr B * P.tr A - P.pair B A) =
      (∑ i, ∑ k, B ![P.e i,P.e k] *
        (P.Ω ![P.e i,P.e k] * P.tr A - A ![P.J (P.e i),P.J (P.e k)])) := by
    simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_tr]
    unfold pair
    ring
  rw [← mul_assoc (2:ℂ) (_ - _),hr,mul_left_comm (2:ℂ),mul_left_comm (2:ℂ),← P.sum_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm ((m:ℂ)+1),mul_left_comm ((m:ℂ)+2),P.mixed_area_trace h,mul_assoc]

end Frame
end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ComplexConjugate
namespace Frame
variable (P : Frame E)

def turn (A : Fibre E 2) : Fibre E 2 := A.compContinuousLinearMap P.J

lemma turn_apply (A : Fibre E 2) (x y : E) :
    P.turn A ![x,y] = A ![P.J x,P.J y] := by
  rw [turn,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg A
  funext i
  fin_cases i <;> rfl

lemma turn_tr (A : Fibre E 2) : P.tr (P.turn A) = P.tr A := by
  unfold tr
  refine congrArg (fun z : ℂ => z / 2) (Finset.sum_congr rfl fun i _ => ?_)
  rw [P.turn_apply,P.sq,neg_second,reverse_two A (P.e i),neg_neg]

lemma turn_twice (A : Fibre E 2) : P.turn (P.turn A) = A := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl]
  rw [P.turn_apply,P.turn_apply,P.sq,P.sq,neg_first,neg_second,neg_neg]

def square (A : Fibre E 2) : ℝ :=
  (∑ i, ∑ k, ‖P.turn A ![P.e i,P.e k]‖ ^ 2) / 2

lemma square_nonneg (A : Fibre E 2) : 0 ≤ P.square A := by
  unfold square
  positivity

lemma square_zero {A : Fibre E 2} (h : P.square A = 0) : A = 0 := by
  have hsum : (∑ i, ∑ k, ‖P.turn A ![P.e i,P.e k]‖ ^ 2) = 0 :=
    (div_eq_zero_iff.mp h).resolve_right (by norm_num)

  have hz (i k : Fin (Module.finrank ℝ E)) : P.turn A ![P.e i,P.e k] = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hsum i
      (Finset.mem_univ i)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hi k
      (Finset.mem_univ k)
    simpa using hk
  have he : P.turn A = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [show v = ![v 0,v 1] by funext i; fin_cases i <;> rfl,← read_two P.e P.l P.repr]
    simp [hz]
  rw [← P.turn_twice A,he]
  rfl

def IsDual (m : ℕ) (A B : Fibre E 2) : Prop :=
  ∀ x y, B ![x,y] =
    (conj (P.tr A) / ((m:ℂ)+1)) * P.Ω ![x,y] - conj (P.turn A ![x,y])

lemma dual_tr {A B : Fibre E 2} (h : P.IsDual m A B) :
    P.tr B = (conj (P.tr A) / ((m:ℂ)+1)) * P.tr P.Ω - conj (P.tr A) := by
  have hh := P.turn_tr A
  conv_rhs => rhs; rw [← hh]
  unfold IsDual at h
  unfold tr at h ⊢
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum,map_sum,map_div₀,map_ofNat]
  ring

lemma dual_pair {A B : Fibre E 2} (h : P.IsDual m A B) :
    P.pair B A = (conj (P.tr A) / ((m:ℂ)+1)) * P.tr A - (P.square A : ℂ) := by
  unfold pair square
  unfold IsDual at h
  simp_rw [h,← P.turn_apply,sub_mul,Complex.conj_mul',mul_assoc,
    mul_comm (P.Ω _) (P.turn A _)]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,P.sum_tr,P.turn_tr]
  push_cast
  ring

lemma dual_coeff {A B : Fibre E 2} (h : P.IsDual m A B)
    (hd : Module.finrank ℝ E = 2*(1+(m+1))) :
    P.tr B * P.tr A - P.pair B A = (P.square A : ℂ) := by
  rw [P.dual_tr h,P.dual_pair h,P.tr_omega,hd]
  push_cast
  have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring

theorem dual_identity [FiniteDimensional ℝ E] {A B : Fibre E 2} (h : P.IsDual m A B)
    (hd : Module.finrank ℝ E = 2*(1+(m+1))) (z : Fin (2*(1+(m+1))) → E) :
    ((m:ℂ)+2) * (((m:ℂ)+1) * mulL B (power P.Ω A m) z) =
      (P.square A : ℂ) * power P.Ω P.Ω (m+1) z := by
  rw [P.hodge_identity hd,P.dual_coeff h hd]

end Frame

lemma wedge_mulL (A : Fibre E 2) (F : Fibre E j) (z : Slots j → E) :
    wedge A F z = mulL A F (z ∘ (slots j).symm) := by
  rw [mulL_eq,mul_apply,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

namespace Frame
variable (P : Frame E)

theorem dual_positive [FiniteDimensional ℝ E] {A B : Fibre E 2} (h : P.IsDual m A B)
    (hd : Module.finrank ℝ E = 2*(1+(m+1))) (z : Slots (2*(1+m)) → E)
    (hz : 0 < (wedge P.Ω (power P.Ω P.Ω m) z).re) :
    0 ≤ (wedge B (power P.Ω A m) z).re ∧
      (A ≠ 0 → 0 < (wedge B (power P.Ω A m) z).re) := by
  have he := P.dual_identity h hd (z ∘ (slots (2*(1+m))).symm)
  rw [power_step,← wedge_mulL,← wedge_mulL] at he
  have hre := congrArg Complex.re he
  norm_num [Complex.mul_re] at hre
  have hn : 0 < (m:ℝ)+2 := by positivity
  have hn' : 0 < (m:ℝ)+1 := by positivity
  constructor
  · apply (mul_nonneg_iff_of_pos_left hn').mp
    apply (mul_nonneg_iff_of_pos_left hn).mp
    rw [hre]
    exact mul_nonneg (P.square_nonneg A) hz.le
  · intro ha
    apply (mul_pos_iff_of_pos_left hn').mp
    apply (mul_pos_iff_of_pos_left hn).mp
    rw [hre]
    exact mul_pos (lt_of_le_of_ne (P.square_nonneg A) (fun h0 =>
      ha (P.square_zero h0.symm))) hz

end Frame
end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def atFrame (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U) : Frame (HChartSpace d) where
  g := fsMetric c u
  J := Harmonic.J d
  Ω := chartForm c (fs n) u
  e := (positive_frame (fsMetric c u) (fsMetric_symm c u) (fsMetric_pos c hu)).choose
  repr := (positive_frame (fsMetric c u) (fsMetric_symm c u) (fsMetric_pos c hu)).choose_spec.1
  unit i := by
    simpa using (positive_frame (fsMetric c u) (fsMetric_symm c u)
      (fsMetric_pos c hu)).choose_spec.2 i i
  sy := fsMetric_symm c u
  sq := Harmonic.JJ
  iso := fsMetric_iso c hu
  form := fs_chart c hu

lemma dim_chart (m : ℕ) :
    Module.finrank ℝ (HChartSpace (2+m)) = 2*(1+(m+1)) := by
  unfold HChartSpace
  simp [Module.finrank_pi_fintype,Complex.finrank_real_complex]
  ring

/-- Chartwise locally constant data with the transition law descend to a
single constant on the connected registered variety. -/
theorem constant_atlas {T : Type} (hX : SmoothProj n d X) (R : Tube X)
    (f : Data d X → HChartSpace d → T)
    (hg : ∀ c u, u ∈ c.U → ∀ᶠ v in 𝓝 u, f c v = f c u)
    (hc : ∀ c b u, u ∈ overlap c b → f c u = f b (switchTo R c b u)) :
    ∃ t, ∀ c u, u ∈ c.U → f c u = t := by
  let _ : ConnectedSpace X := isConnected_iff_connectedSpace.mp hX.2.1
  let g : X → T := fun x => f (chosen hX x) ((chosen hX x).chart x)

  have hp (x : X) : x ∈ (chosen hX x).chart.source := by
    change x.val ∈ (chosen hX x).V
    simpa only [chosen_center] using (chosen hX x).base_mem
  have he (c : Data d X) (x : X) (hx : x ∈ c.chart.source) :
      f c (c.chart x) = g x := by
    let b := chosen hX x
    obtain ⟨hu,hv⟩ := c.section_on (x := x.val) ⟨x.property,hx⟩
    have ho : c.chart x ∈ overlap c b := by
      refine ⟨hu,?_⟩
      change c.geom (c.coord x.val) ∈ b.V
      rw [hv]
      exact hp x
    rw [hc _ _ _ ho]
    change f b (b.coord (R.r (c.geom (c.coord x.val)))) = f b (b.coord x.val)
    rw [hv,R.fixed _ x.property]
  have hl : IsLocallyConstant g := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    let c := chosen hX x
    have hx' : x ∈ c.chart.source := hp x
    have ht := c.chart.continuousAt hx'
    filter_upwards [c.chart.open_source.mem_nhds hx',
      ht.eventually (hg c (c.chart x) (c.chart.map_source hx'))] with y hy h
    change g y ∈ s
    rw [← he c y hy,h,he c x hx']
    exact hx
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨g x,fun c u hu => ?_⟩
  have hu' : u ∈ c.chart.target := hu
  have ha := he c (c.chart.symm u) (c.chart.map_target hu')
  rw [c.chart.right_inv hu'] at ha
  exact ha.trans (hl.apply_eq_of_preconnectedSpace _ _)

lemma Frame.top_ne (P : Frame E) [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E = 2*(1+(m+1))) (e : Module.Basis (Slots (2*(1+m))) ℝ E) :
    (wedge P.Ω (power P.Ω P.Ω m) e).re ≠ 0 := by
  intro hz
  have him := P.pure_real (m+1) (e ∘ (slots (2*(1+m))).symm)
  rw [power_step,← wedge_mulL] at him
  have h : wedge P.Ω (power P.Ω P.Ω m) e = 0 := Complex.ext hz him
  apply P.pure_nonzero hd.ge
  apply ContinuousAlternatingMap.ext
  intro v
  rw [power_step,mulL_eq,mul_apply,real_scale e,h,mul_zero]
  rfl

lemma fs_volume_ne (e : BasisAt (2+m) (2*(1+m))) (c : Data (2+m) X)
    {u : HChartSpace (2+m)} (hu : u ∈ c.U) :
    (wedge (chartForm c (fs n) u) (power (chartForm c (fs n) u)
       (chartForm c (fs n) u) m) e).re ≠ 0 :=
  (atFrame c hu).top_ne (dim_chart m) e

theorem positive_basis (hX : SmoothProj n (2+m) X) :
    ∃ e : BasisAt (2+m) (2*(1+m)), ∀ c : Data (2+m) X, ∀ u ∈ c.U,
      0 < (wedge (chartForm c (fs n) u)
        (power (chartForm c (fs n) u) (chartForm c (fs n) u) m) e).re := by
  obtain ⟨e⟩ := chart_basis (d := 2+m) (j := 2*(1+m)) (by omega)
  obtain ⟨R⟩ := has_tube hX
  let a := fun (c : Data (2+m) X) u => (volAt e c u (fs n) (powF (fs n) (fs n) m)).re
  have ha (c : Data (2+m) X) u : a c u = (wedge (chartForm c (fs n) u)
      (power (chartForm c (fs n) u) (chartForm c (fs n) u) m) e).re := by
    rw [← powF_chart]
    rfl
  have hn (c : Data (2+m) X) u (hu : u ∈ c.U) : a c u ≠ 0 :=
    (ha c u).symm ▸ fs_volume_ne e c hu
  have hg (c : Data (2+m) X) u (hu : u ∈ c.U) :
      ∀ᶠ v in 𝓝 u, (0 < a c v) = (0 < a c u) := by
    have hs := powF_closed (fs_closed hX) (fs_closed hX) m
    have ht : ContinuousAt (a c) u := Complex.continuous_re.continuousAt.comp
      (volAt_smooth e c _ _ (fs_smooth n) (contDiff_infty.mpr hs.1) hu).continuousAt

    rcases lt_or_gt_of_ne (hn c u hu) with hlt|hgt
    · filter_upwards [ht (gt_mem_nhds hlt)] with v hv
      exact propext (iff_of_false (not_lt.mpr (le_of_lt hv)) (not_lt.mpr hlt.le))
    · filter_upwards [ht (lt_mem_nhds hgt)] with v hv
      exact propext (iff_of_true hv hgt)
  have hc (c b : Data (2+m) X) u (hu : u ∈ overlap c b) :
      (0 < a c u) = (0 < a b (switchTo R c b u)) := by
    have ht := volAt_switch e c b (fs n) (powF (fs n) (fs n) m) R hu
    have ht' : a c u = |(fderiv ℝ (switchTo R c b) u).det| * a b (switchTo R c b u) :=
      by unfold a; rw [ht,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
    have hp : 0 < |(fderiv ℝ (switchTo R c b) u).det| :=
      lt_of_le_of_ne (abs_nonneg _) fun h0 => hn c u hu.1 (by rw [ht',←h0,zero_mul])
    rw [ht']
    exact propext (mul_pos_iff_of_pos_left hp)
  obtain ⟨t,ht⟩ := constant_atlas hX R (fun c u => 0 < a c u) hg hc
  by_cases h : t
  · exact ⟨e,fun c u hu => by rw [← ha,ht c u hu]; exact h⟩
  · let i : Slots (2*(1+m)) := .inl 0
    let j : Slots (2*(1+m)) := .inl 1

    have hij : i ≠ j := by simp [i,j]
    refine ⟨e.reindex (Equiv.swap i j),?_⟩
    intro c u hu
    have hh : ¬ 0 < a c u := by rw [ht c u hu]; exact h
    have hl := lt_of_le_of_ne (le_of_not_gt hh) (hn c u hu)
    rw [Module.Basis.coe_reindex,Equiv.symm_swap,AlternatingMap.map_swap _ _ hij,
      Complex.neg_re,← ha]
    exact neg_pos.mpr hl
end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open OMA.Harmonic
variable {c b : Data d X} {r : ℂ →L[ℝ] ℝ} {β : AmbientForm (HSpace n) 2}

/-- Twice the real component of the Kähler trace, using the full real basis. -/
def traceR (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    (c : Data d X) (x : V d) : ℝ :=
  ∑ i, realChart c r β x ![base d i,J d (dualVector (base d) (fsMetric c x) i)]

lemma base_dual {x : V d} (hx : x ∈ c.U) (v : V d) :
    ∑ i, fsMetric c x (dualVector (base d) (fsMetric c x) i) v • base d i = v :=
  dual_frame (base d) (fun i => ((base d).coord i).toContinuousLinearMap)
    (base d).sum_repr _ (fsMetric_inv c hx) v

lemma traceR_switch (R : Tube X) (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    {x : V d} (hx : x ∈ overlap c b) :
    traceR r β c x = traceR r β b (switchTo R c b x) := by
  let T := fderiv ℝ (switchTo R c b) x
  have hi (v : V d) : T (J d v) = J d (T v) :=
    immersion_i hx.1 (overlap_spec R c b hx).1 (overlap_spec R c b hx).2.symm _
      (switch_deriv R c b hx) v
  have h0 : T ∘ (![] : Fin 0 → V d) = ![] := Subsingleton.elim _ _
  have hy : switchTo R c b x ∈ b.U := (overlap_spec R c b hx).1

  have hp := pull_trace (J d) _ _ (fsMetric_inv b hy) _ _ _ _ (base_dual hy)
    (base_dual hx.1) T (switch_invertible R c b hx).surjective (fsMetric_switch R c b hx)
    hi (realChart b r β (switchTo R c b x)) ![]
  rw [h0] at hp
  unfold traceR
  rw [realChart_switch R c b hx]
  exact hp

lemma traceR_atFrame (r : ℂ →L[ℝ] ℝ) (β : AmbientForm (HSpace n) 2)
    {x : V d} (hx : x ∈ c.U) :
    traceR r β c x = ∑ i, r (chartForm c β x ![(atFrame c hx).e i,
       J d ((atFrame c hx).e i)]) := by
  let T := ContinuousLinearMap.id ℝ (V d)
  let e := (atFrame c hx).e
  have h0 : T ∘ (![] : Fin 0 → V d) = ![] := Subsingleton.elim _ _
  have hp := pull_trace (J d) _ _ (fsMetric_inv c hx) e e _ _
    (atFrame c hx).repr (base_dual hx) T Function.surjective_id (fun _ _ => rfl)
    (fun _ => rfl) (realChart c r β x) ![]
  rw [h0] at hp
  exact hp

lemma traceR_differentiable (r : ℂ →L[ℝ] ℝ) (hβ : Closed d X β)
    {x : V d} (hx : x ∈ c.U) :
    DifferentiableAt ℝ (traceR r β c) x :=
  (norm_trace_smooth (base d) (fun i => ((base d).coord i).toContinuousLinearMap)
    (J d) (fsMetric_inv c hx) (fsMetric_smooth c hx)
    (realChart_smooth c r (contDiff_infty.mpr hβ.1) hx)).differentiableAt (by simp)

lemma traceR_fderiv (R : Tube X) (hX : SmoothProj n d X) (hβ : Closed d X β)
    (hc : Critical d X β) (hr : Component r) {x : V d} (hx : x ∈ c.U) :
    fderiv ℝ (traceR r β c) x = 0 := by
  obtain ⟨φ,u,hp,hpy,hd,hJp,hnp,hu,htr⟩ := neighbour R hβ hc hr hx
  have hyg := (fsMetric_smooth c hx).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hyh := (realChart_smooth c r (contDiff_infty.mpr hβ.1) hx).of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  obtain ⟨G,hG,hGn⟩ := pull_metric_stationary hp
    (show DifferentiableAt ℝ (fsMetric c) (φ 0) by
      rw [hpy]; exact hyg.differentiableAt one_ne_zero) hnp
  have hG0 : G 0 = fsMetric c x := by
    ext1 v
    ext1 w
    rw [hG,hpy,hd]
    rfl

  ext1 w
  have he := trace_from_normal (J d) JJ (base d)
    (fun i => ((base d).coord i).toContinuousLinearMap) (base d).sum_repr
    hyh (fsMetric_inv c hx) hyg hp hpy hd hJp G (Eventually.of_forall hG)
    (by rw [hG0]; exact fsMetric_symm c x) (by rw [hG0]; exact fsMetric_iso c hx)
    hGn u (by rw [hG0]; exact hu) htr w
  refine Eq.trans he.symm (Finset.sum_eq_zero fun i _ => ?_)
  exact DFunLike.congr_fun (target_zero R hX hβ hc hr hx)
    ![base d i,J d (dualVector (base d) (fsMetric c x) i),w]

theorem traceR_constant (R : Tube X) (hX : SmoothProj n d X) (hβ : Closed d X β)
    (hc : Critical d X β) (hr : Component r) :
    ∃ t, ∀ c : Data d X, ∀ x ∈ c.U, traceR r β c x = t := by
  refine constant_atlas hX R (traceR r β) ?_ (fun _ _ _ hx => traceR_switch R r β hx)
  intro c x hx
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp c.lift.1 x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball x ε).isPreconnected
    (fun _ hz => (traceR_differentiable r hβ (hs hz)).differentiableWithinAt)
    (fun _ hz => traceR_fderiv R hX hβ hc hr (hs hz)) hy (Metric.mem_ball_self hε)

theorem trace_constant (R : Tube X) (hX : SmoothProj n d X) (hβ : Closed d X β)
    (hc : Critical d X β) :
    ∃ t : ℂ, ∀ c : Data d X, ∀ x, ∀ hx : x ∈ c.U,
      (atFrame c hx).tr (chartForm c β x) = t := by
  obtain ⟨a,ha⟩ := traceR_constant R hX hβ hc (r := Complex.reCLM) (.inl rfl)
  obtain ⟨b,hb⟩ := traceR_constant R hX hβ hc (r := Complex.imCLM) (.inr rfl)
  refine ⟨(⟨a,b⟩ : ℂ)/2,?_⟩
  intro c x hx
  unfold Frame.tr
  refine congrArg (fun z : ℂ => z / 2) (Complex.ext ?_ ?_)

  · rw [Complex.re_sum]
    exact (traceR_atFrame Complex.reCLM β hx).symm.trans (ha c x hx)
  · rw [Complex.im_sum]
    exact (traceR_atFrame Complex.imCLM β hx).symm.trans (hb c x hx)
end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ComplexConjugate
open VerifiedStokes

section Conjugate
variable [FiniteDimensional ℝ E]

def cbar : Fibre E k →L[ℝ] Fibre E k := by
  have := alternating_finite (E := E) (F := ℂ) k
  let q : ℂ →L[ℝ] ℂ := Complex.conjCLE
  exact LinearMap.toContinuousLinearMap {
    toFun := fun a => q.compContinuousAlternatingMap a
    map_add' := fun a b => ContinuousAlternatingMap.ext fun v => map_add q (a v) (b v)
    map_smul' := fun t a => ContinuousAlternatingMap.ext fun v => map_smul q t (a v) }

lemma cbar_apply (A : Fibre E k) (v : Fin k → E) : cbar A v = conj (A v) := rfl

lemma cbar_d {x : E} {A : AmbientForm E k} (ha : DifferentiableAt ℝ A x) :
    extDeriv (fun y => cbar (A y)) x = cbar (extDeriv A x) := by
  have hh : fderiv ℝ (fun y => cbar (A y)) x =
      cbar.comp (fderiv ℝ A x) := (cbar.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [extDeriv,hh,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.comp_apply,cbar_apply,map_sum,map_zsmul]

lemma cbar_closed {β : AmbientForm (HSpace n) k} (hβ : Closed d X β) :
    Closed d X (fun y => cbar (β y)) := by
  refine ⟨fun l => (cbar (E := HSpace n) (k := k)).contDiff.comp (hβ.1 l),?_⟩
  intro U g hg x hx v
  rw [cbar_d ((hβ.1 1).differentiable (by simp) _),cbar_apply,hβ.2 U g hg x hx v,map_zero]

end Conjugate

/-- The dual two-form, before applying the remaining m = d−2 powers
of the Kähler form. The coefficient t is half the full real trace. -/
def starF (m : ℕ) (t : ℂ) (β : AmbientForm (HSpace n) 2) : AmbientForm (HSpace n) 2 :=
  (conj t / ((m:ℂ)+1)) • fs n - (fun x => cbar (Harmonic.rotate β x))

lemma starF_closed (m : ℕ) (t : ℂ) (R : Tube X) (hX : SmoothProj n d X)
    {β : AmbientForm (HSpace n) 2} (hβ : Closed d X β) (hc : Critical d X β) :
    Closed d X (starF m t β) :=
  (closedSpace d X 2).sub_mem
    ((closedSpace d X 2).smul_mem (conj t / ((m:ℂ)+1)) (fs_closed hX))
    (cbar_closed (Harmonic.rotate_closed R hX hβ hc))

lemma starF_dual (m : ℕ) (c : Data d X) {u : HChartSpace d} (hu : u ∈ c.U)
    {β : AmbientForm (HSpace n) 2} {t : ℂ}
    (ht : (atFrame c hu).tr (chartForm c β u) = t) :
    (atFrame c hu).IsDual m (chartForm c β u) (chartForm c (starF m t β) u) := by
  intro x y
  rw [ht]
  have he : chartForm c (Harmonic.rotate β) u ![x,y] =
      (atFrame c hu).turn (chartForm c β u) ![x,y] :=
    Harmonic.rotate_action β c.lift hu ![x,y]
  rw [← he]
  rfl

/-- Simultaneous positive detection of the minimal representative on
all charts, with no assumption on whether its periods vanish. -/
theorem positive_dual (hX : SmoothProj n (2+m) X) (hd : 2 < 2+m)
    {α : AmbientForm (HSpace n) 2} (hα : Closed (2+m) X α)
    (e : BasisAt (2+m) (2*(1+m)))
    (he : ∀ c : Data (2+m) X, ∀ u ∈ c.U,
      0 < (wedge (chartForm c (fs n) u)
        (power (chartForm c (fs n) u) (chartForm c (fs n) u) m) e).re) :
    ∃ σ Γ : AmbientForm (HSpace n) 2,
      Closed (2+m) X σ ∧ Closed (2+m) X Γ ∧ same X σ α ∧
      ∀ c : Data (2+m) X, ∀ u ∈ c.U,
        0 ≤ (wedge (chartForm c Γ u)
          (power (chartForm c (fs n) u) (chartForm c σ u) m) e).re ∧
        (chartForm c σ u ≠ 0 → 0 < (wedge (chartForm c Γ u)
          (power (chartForm c (fs n) u) (chartForm c σ u) m) e).re) := by
  obtain ⟨R⟩ := has_tube hX
  obtain ⟨σ,hσ,hc,hs⟩ := OMA.OfAnalytic.minimum n (2+m) X hX hd α hα
  obtain ⟨t,ht⟩ := trace_constant R hX hσ hc
  refine ⟨σ,starF m t σ,hσ,starF_closed m t R hX hσ hc,hs,?_⟩
  intro c u hu
  exact (atFrame c hu).dual_positive (starF_dual m c hu (ht c u hu)) (dim_chart m) e
    (he c u hu)
end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open OfAnalytic VerifiedStokes.W863ProjectiveAtlas

variable {m : ℕ}

/-- A single integration pairing detects all nonzero two-period classes
after multiplication by the indicated power of the Fubini–Study form. -/
theorem fubini_detect (hX : SmoothProj n (2+m) X) (hm : 0 < m) :
    ¬Vanishes X (fs n) ∧
    ∃ (w : Windows (2+m) X) (e : BasisAt (2+m) (2*(1+m)))
      (L : Pairing n (2*(1+m))),
      Integrates w e L ∧ Detects (2+m) X m L (fs n) := by
  obtain ⟨e,he⟩ := positive_basis hX
  obtain ⟨w,hw⟩ := positive_windows hX
  obtain ⟨L,hl⟩ := build_pair hX w e
  have hf := fs_closed hX
  constructor
  · intro hv
    obtain ⟨R⟩ := has_tube hX
    have hz := hl.stokes hX R _ _ hf (powF_closed hf hf m) (exact_of_vanishes hX (fs_smooth n) hv)
    have hp (c : Data (2+m) X) u (hu : u ∈ c.U) :
        0 < (volAt e c u (fs n) (powF (fs n) (fs n) m)).re := by
      rw [volAt_eq,powF_chart]
      exact he c u hu
    obtain ⟨x,hx⟩ := hX.2.1.nonempty
    obtain ⟨c,_⟩ := exists_center hX ⟨x,hx⟩
    have h := (c.section_on (x := c.base.val) ⟨c.base.property,c.base_mem⟩).1
    have hh := positive_reading hX hl hw hf (powF_closed hf hf m)
      (fun b u hu => (hp b u hu).le) h (hp c _ h)
    rw [hz,Complex.zero_re] at hh
    exact lt_irrefl _ hh
  refine ⟨w,e,L,hl,?_⟩
  intro B hb hn
  obtain ⟨σ,G,hs,hg,hsb,hpos⟩ := positive_dual hX (by omega) hb e he
  have nz : ¬Vanishes X σ := fun h => hn (fun c ic sc zc =>
    (hsb c ⟨ic,sc,zc⟩).symm.trans (h _ ic sc zc))
  obtain ⟨c,u,hu,hc⟩ := chart_nonzero hX nz
  have h1 (b : Data (2+m) X) y (hy : y ∈ b.U) :
      0 ≤ (volAt e b y G (powF (fs n) σ m)).re := by
    rw [volAt_eq,powF_chart]
    exact (hpos b y hy).1
  have h2 : 0 < (volAt e c u G (powF (fs n) σ m)).re := by
    rw [volAt_eq,powF_chart]
    exact (hpos c u hu).2 hc
  have ht := positive_reading hX hl hw hg (powF_closed hf hs m) h1 hu h2
  refine ⟨G,hg,fun h => ?_⟩
  rw [power_equiv hX hl hg hf hs hf hb (fun _ _ => rfl) hsb,h,Complex.zero_re] at ht
  exact lt_irrefl _ ht

end OMA.Kahl
end

noncomputable section
open Set Filter Matrix MeasureTheory OMA.S_wp_hodge_conjecture
open OMA.SmoothAS OMA.OfAnalytic VerifiedStokes.W863ProjectiveAtlas
open scoped ContDiff Topology
namespace OMA.Kahl
variable {n d k j m : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open CupForward
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
variable {N q : ℕ}

lemma down_sequence (α : Co n) (m : ℕ) (z : Chain (2*(1+m)) (HSpace n)) :
    ∃ w : (i : ℕ) → Chain (2*(1+i)) (HSpace n),
      w 0 = down α m z ∧ w m = z ∧
        ∀ i < m, w i = cap₂ (2*(1+i)) α (w (i+1)) := by
  induction m with
  | zero =>
    refine ⟨Function.update (fun i => (0 : Chain (2*(1+i)) (HSpace n))) 0 z,?_,?_,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
    · exact Function.update_self _ _ _
    · exact Function.update_self _ _ _
  | succ m ih =>
    obtain ⟨w,h0,hm,hs⟩ := ih (cap₂ (2*(1+m)) α z)
    refine ⟨Function.update w (m+1) z,?_,Function.update_self _ _ _,?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero m).symm,h0,down_succ]
    intro i hi
    rw [Function.update_of_ne hi.ne]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hi'
    · rw [Function.update_self]
      exact hm
    · rw [Function.update_of_ne (Nat.succ_lt_succ hi').ne]
      exact hs i hi'

/-- The links in the registered H1 conclusion hold as equalities, so every
intermediate bounding chain can be chosen zero. -/
theorem witness_of_down {α B : Co n} {z : Chain (2*(1+m)) (HSpace n)}
    (hz : OK X z) (hb : B (down α m z) ≠ 0) :
    ∃ w : (i : ℕ) → Chain (2*(1+i)) (HSpace n),
      B (w 0) ≠ 0 ∧ ChainIn X (w m) ∧ IsSmoothChain (w m) ∧ IsCycle (w m) ∧
      ∀ i < m, ∃ b, ChainIn X b ∧
        boundary (2*(1+i)) b = w i - cap₂ (2*(1+i)) α (w (i+1)) := by
  obtain ⟨w,h0,hm,hs⟩ := down_sequence α m z
  refine ⟨w,by rw [h0]; exact hb,hm.symm ▸ hz.1,hm.symm ▸ hz.2.1,hm.symm ▸ hz.2.2,?_⟩
  intro i hi
  refine ⟨0,?_,by rw [map_zero,hs i hi,sub_self]⟩
  exact (VerifiedStokes.W863SupportClasses.mem_supportedChains X _).mp (Submodule.zero_mem _)
end OMA.Kahl
end

open OMA.S_wp_hodge_conjecture Filter Set MeasureTheory
open scoped ContDiff Topology BigOperators
noncomputable section
namespace OMA.Kahl
open SmoothAS CupForward
variable {n d j k : ℕ} {X : Set (HSpace n)} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {N q m : ℕ}

lemma same_product {w : Windows d X} {e : BasisAt d j} {L : Pairing n j}
    (hl : Integrates w e L) {G : AmbientForm (HSpace n) 2}
    {F H : AmbientForm (HSpace n) j}
    (hg : Closed d X G) (hf : Closed d X F) (hh : Closed d X H)
    (he : ∀ x ∈ X, F x = H x) : L G F = L G H := by
  rw [hl G F (contDiff_infty.mpr hg.1) (contDiff_infty.mpr hf.1),
    hl G H (contDiff_infty.mpr hg.1) (contDiff_infty.mpr hh.1)]
  apply Finset.sum_congr rfl
  intro i _
  have h : (w.W i).read e G F = (w.W i).read e G H := by
    funext u
    by_cases hu : u ∈ (w.W i).c.U
    · rw [Window.read,Window.read,indicator_of_mem hu,indicator_of_mem hu,volAt_eq,volAt_eq]
      unfold chartForm
      rw [he _ ((w.W i).c.geom_mem hu).1]
    rw [Window.read,Window.read,indicator_of_notMem hu,indicator_of_notMem hu]
  rw [h]

lemma Mesh.down_nonzero (A : Mesh X N)
    (hX : SmoothProj n d X) {w : Windows d X} {e : BasisAt d (2*(1+m))}
    {L : Pairing n (2*(1+m))} (hl : Integrates w e L)
    {α B : Co n} (hα : Kills X α) (hB : Kills X B)
    {G : AmbientForm (HSpace n) 2} (hg : Closed d X G)
    (hne : L G (powF (A.form α) (A.form B) m) ≠ 0) :
    ∃ z : Chain (2*(1+m)) (HSpace n), OK X z ∧ B (down α m z) ≠ 0 := by
  by_contra! h
  obtain ⟨D,hD⟩ := A.cob_exact hα hB m h
  apply hne
  rw [same_product hl hg (powF_closed (A.form_closed α hα hX) (A.form_closed B hB hX) m)
    (closed_evalD A.smooth D) hD]
  exact kill_diffSum hX hl hg A.smooth D

/-- Ordinary degree-two hard Lefschetz detection in the registered
chain model. The rational ambient cocycle is chosen before the test B. -/
theorem hard_two : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n m X hX hm
  obtain ⟨N,⟨A⟩⟩ := mesh_exists hX
  obtain ⟨hpos,w,e,L,hl,hf⟩ := fubini_detect hX hm
  obtain ⟨α,a,hα,ha,hmodel,hd⟩ := rational_detect hX hl hf hpos (A.represent hX)
  refine ⟨α,hα,ha,?_⟩
  intro B hB test
  obtain ⟨c,ic,sc,zc,hc⟩ := test
  have hb := A.form_closed B hB hX
  have hn : ¬Vanishes X (A.form B) := by
    intro hv
    have hz := hv c ic sc zc
    rw [A.models B hB hX c ⟨ic,sc,zc⟩] at hz
    exact hc (by exact_mod_cast hz)
  obtain ⟨G,hg,hne⟩ := hd _ hb hn
  have hαX := restrict_cocycle hX hα
  have eq : same X a.val (A.form α) := fun z hz =>
    (hmodel z hz).trans (A.models α hαX hX z hz).symm
  rw [power_equiv hX hl hg (zclosed a) hb (A.form_closed α hαX hX) hb eq (fun _ _ => rfl)] at hne
  obtain ⟨z,hz,hbz⟩ := A.down_nonzero hX hl hαX hB hg hne
  exact witness_of_down hz hbz

end OMA.Kahl
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1.H1 := by
  exact OMA.Kahl.hard_two
