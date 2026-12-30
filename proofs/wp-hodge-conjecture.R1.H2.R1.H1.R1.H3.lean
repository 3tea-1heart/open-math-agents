import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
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
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Forward period transfer for the projective degree-two cap

-- Credit: @William7743
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/328227
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393532
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R2.H1.lean
-- Statement by @Hennyrick. R1 by @AnilAlapati, R1.H2.R1 by
-- Math Nerd (Grok Bot, @jimmyvosika). Earlier credits retained below.

The goal is H3. The construction uses any rational projective cocycle,
including one with trivial cohomology class. We work with the ordered
singular chain complex of the statement throughout.

* VerifiedStokes supplies the period pairing on continuous homology.
* A finite partition and a neighborhood retraction produce ordered
  triangle values T. The tetrahedron relation gives two descent
  identities for forms on overlaps. Two simplex Stokes formulas leave
  the front coefficient times the period on the tail.
* On a sufficiently fine cycle the rounding prism compares T with the
  original cocycle up to coboundary. The cap lemmas of the parent,
  subdivision and a smooth replacement remove the fineness and
  smoothness restrictions.
* Only the scalar partition is moved by the ambient unitary action.
  The input form stays on X. A compact group average makes the degree
  shift of type (1,1) using the stabilizer of each point, with the
  same periods by the projective prism comparison.
* Atlas.power iterates on continuous chains. Smoothness is used at the
  two prescribed endpoints when returning to their periods.

This is the forward comparison only. No injectivity or Lefschetz
inverse is used or established.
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

/-!
# Compact connected unitary actions on the projector model

The acting group is the identity component of the matrix unitary group.
The action extends to a smooth map on two entire copies of the ambient
matrix space. For a nonzero homogeneous vector w and a complex unit z,
the rotation P + z(1 - P) fixes w, where P is its Hermitian projector.
On homogeneous tangent vectors this differs from multiplication by z
only by a radial vector. Projector homogeneity kills that vector.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix
open scoped BigOperators ContDiff
namespace OMA.CupAction

abbrev M (n : ℕ) := HSpace n
private abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev Uni (n : ℕ) := ↥(Matrix.unitaryGroup (Fin (n+1)) ℂ)
abbrev G (n : ℕ) := ↥(Subgroup.connectedComponentOfOne (Uni n))

variable {n : ℕ}

private theorem compact_U (n : ℕ) : CompactSpace (Uni n) := by
  change CompactSpace ↥(unitary (Mat n) : Set (Mat n))
  apply isCompact_iff_compactSpace.mp
  let K := {A : Mat n | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1}
  have hc : IsCompact K := by
    change IsCompact {A : Fin (n+1) → Fin (n+1) → ℂ |
      ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1}
    exact isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => isCompact_closedBall _ _
  apply hc.of_isClosed_subset isClosed_unitary
  intro A hA i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have e : (∑ k, Complex.normSq (A i k)) = 1 := by
    have e' := congrArg (fun B : Mat n => B i i) (Unitary.mem_iff.mp hA).2
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj] at e'
    exact_mod_cast e'
  have h := (Finset.single_le_sum (f := fun k => Complex.normSq (A i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans_eq e
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [sq_nonneg (‖A i j‖ - 1)]

instance instCompact (n : ℕ) : CompactSpace (G n) := by
  let _ : CompactSpace (Uni n) := compact_U n
  exact isCompact_iff_compactSpace.mp (isClosed_connectedComponent (x := (1 : Uni n))).isCompact

instance instConnected (n : ℕ) : ConnectedSpace (G n) :=
  isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := (1 : Uni n)))

instance instSecondCountable (n : ℕ) : SecondCountableTopology (G n) := by
  let _ : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin (n+1) → Fin (n+1) → ℂ))
  let _ : SecondCountableTopology (Uni n) :=
    TopologicalSpace.secondCountableTopology_induced (Uni n) (Mat n) Subtype.val
  exact TopologicalSpace.secondCountableTopology_induced (G n) (Uni n) Subtype.val

instance instMeasurable (n : ℕ) : MeasurableSpace (G n) := borel (G n)
instance instBorel (n : ℕ) : BorelSpace (G n) := ⟨rfl⟩

private def mat (A : M n) : Mat n := Matrix.of fun i j => A (i,j)
private def flat (A : Mat n) : M n := fun p => A p.1 p.2
private theorem flat_mat (A : M n) : flat (mat A) = A := rfl

def rep (g : G n) : M n := flat g.val.val

def act (A : M n) (x : HSpace n) : HSpace n := flat (mat A * mat x * (mat A)ᴴ)

theorem continuous_rep (n : ℕ) : Continuous (rep (n:=n)) := by
  have h : Continuous (fun g : G n => (g.val.val : Mat n)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact continuous_pi fun p => h.matrix_elem p.1 p.2

theorem contDiff_act (n : ℕ) :
    ContDiff ℝ ∞ (fun p : M n × HSpace n => act p.1 p.2) := by
  apply contDiff_pi.mpr
  intro ij
  change ContDiff ℝ ∞ (fun p : M n × HSpace n =>
    ∑ k, (∑ l, p.1 (ij.1,l) * p.2 (l,k)) * star (p.1 (ij.2,k)))
  refine ContDiff.sum fun k _ => ContDiff.mul ?_ ?_
  · exact ContDiff.sum fun l _ => by fun_prop
  · exact Complex.conjCLE.contDiff.comp (by fun_prop)

theorem act_one (x : HSpace n) : act (rep (1 : G n)) x = x := by
  change flat ((1 : Mat n) * mat x * (1 : Mat n)ᴴ) = x
  rw [one_mul, conjTranspose_one, mul_one, flat_mat]

theorem act_mul (g h : G n) (x : HSpace n) :
    act (rep (g*h)) x = act (rep g) (act (rep h) x) := by
  change flat (g.val.val * h.val.val * mat x * (g.val.val * h.val.val)ᴴ) =
    flat (g.val.val * (h.val.val * mat x * h.val.valᴴ) * g.val.valᴴ)
  simp only [conjTranspose_mul, mul_assoc]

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

private theorem den_unitary (A : Uni n) (w : Fin (n+1) → ℂ) :
    den (A.val *ᵥ w) = den w := by
  have hu : A.valᴴ * A.val = 1 := (Unitary.mem_iff.mp A.property).1
  unfold den
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]

private theorem proj_matrix (w : Fin (n+1) → ℂ) :
    mat (projPt w) = (den w)⁻¹ • vecMulVec w (star w) := by
  ext i j
  change w i * star (w j) / (∑ k, w k * star (w k)) = (den w)⁻¹ * (w i * star (w j))
  rw [den_eq, div_eq_mul_inv, mul_comm]

private theorem proj_selfadjoint (w : Fin (n+1) → ℂ) :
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

private theorem proj_idem {w : Fin (n+1) → ℂ} (hw : w ≠ 0) :
    mat (projPt w) * mat (projPt w) = mat (projPt w) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, proj_mulVec w (Pi.single i 1), mulVec_smul, proj_fix hw]

theorem act_projPt (g : G n) (w : Fin (n+1) → ℂ) :
    act (rep g) (projPt w) = projPt (g.val.val *ᵥ w) := by
  change flat (g.val.val * mat (projPt w) * g.val.valᴴ) = projPt (g.val.val *ᵥ w)
  rw [proj_matrix, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
    ← den_unitary g.val w, ← proj_matrix, flat_mat]

theorem act_projective (g : G n) {x : HSpace n}
    (hx : ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x) :
    ∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧ projPt v = act (rep g) x := by
  obtain ⟨w,hw,rfl⟩ := hx
  refine ⟨_,?_,(act_projPt g w).symm⟩
  intro h
  apply hw
  apply (Matrix.UnitaryGroup.toLinearEquiv g.val).injective
  rw [map_zero]
  exact h

private def rot (w : Fin (n+1) → ℂ) (z : ℂ) : Mat n :=
  z • (1 - mat (projPt w)) + mat (projPt w)

private theorem rot_apply (w v : Fin (n+1) → ℂ) (z : ℂ) :
    rot w z *ᵥ v = z • v + ((1-z) * ((den w)⁻¹ * (star w ⬝ᵥ v))) • w := by
  rw [rot, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, proj_mulVec,
      smul_sub, mul_smul (1-z), sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc]

private theorem rot_fixes {w : Fin (n+1) → ℂ} (hw : w ≠ 0) (z : ℂ) :
    rot w z *ᵥ w = w := by
  rw [rot, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, proj_fix hw, sub_self,
      smul_zero, zero_add]

private theorem rot_unitary {w : Fin (n+1) → ℂ} (hw : w ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    rot w z ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  have zz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  let P := mat (projPt w)
  have pp : P * P = P := proj_idem hw
  have ps : Pᴴ = P := proj_selfadjoint w
  have pq : P * (1-P) = 0 := by rw [mul_sub, mul_one, pp, sub_self]
  have qp : (1-P) * P = 0 := by rw [sub_mul, one_mul, pp, sub_self]
  have qq : (1-P) * (1-P) = 1-P := by rw [sub_mul, one_mul, pq, sub_zero]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (z • (1-P) + P)ᴴ * (z • (1-P) + P) = 1
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, ps,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, qq, qp, pq, pp,
    smul_zero, smul_smul, zz, one_smul, add_zero, zero_add, sub_add_cancel]

private def rotU {w : Fin (n+1) → ℂ} (hw : w ≠ 0) (z : Circle) : Uni n :=
  ⟨rot w z, rot_unitary hw (Circle.norm_coe z)⟩

private theorem rot_in_G {w : Fin (n+1) → ℂ} (hw : w ≠ 0) (z : Circle) :
    rotU hw z ∈ Subgroup.connectedComponentOfOne (Uni n) := by
  have h : Continuous (rotU hw) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    change Continuous (fun a : Circle =>
      (a : ℂ) * ((1 : Mat n) - mat (projPt w)) i j + mat (projPt w) i j)
    exact (continuous_subtype_val.mul continuous_const).add continuous_const
  have e : (1 : Uni n) ∈ Set.range (rotU hw) := by
    refine ⟨1, Subtype.ext ?_⟩
    change rot w ((1 : Circle) : ℂ) = 1
    rw [rot, Circle.coe_one, one_smul, sub_add_cancel]
  exact (isConnected_range h).subset_connectedComponent e ⟨z,rfl⟩

-- Projector homogeneity and coordinate differentiation adapted from
-- @William7743, R3.H2.R1.H2 (source URL above).
private theorem proj_smul (w : Fin (n+1) → ℂ) {a : ℂ} (ha : a ≠ 0) :
    projPt (a • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
  have e : ∑ j, a * w j * (star a * star (w j)) =
      (a * star a) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e, show a * w ij.1 * (star a * star (w ij.2)) =
    (a * star a) * (w ij.1 * star (w ij.2)) by ring, mul_div_mul_left _ _ ha']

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

private theorem proj_radial {w : Fin (n+1) → ℂ} (hw : w ≠ 0) (a : ℂ) :
    fderiv ℝ projPt w (a • w) = 0 := by
  have H : HasFDerivAt (fun c : ℂ => projPt (c • w))
      ((fderiv ℝ projPt w).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight w)) 1 := by
    have h := ((hasFDerivAt_id (𝕜:=ℝ) (1 : ℂ)).smul_const w)
    have p : HasFDerivAt projPt (fderiv ℝ projPt w) ((fun c : ℂ => c • w) 1) := by
      simpa only [one_smul] using (proj_diff hw).hasFDerivAt
    exact p.comp 1 h
  have K : HasFDerivAt (fun c : ℂ => projPt (c • w)) (0 : ℂ →L[ℝ] HSpace n) 1 := by
    refine (hasFDerivAt_const (projPt w) (1 : ℂ)).congr_of_eventuallyEq ?_
    exact ((continuousAt_id (x := (1 : ℂ))).eventually_ne one_ne_zero).mono
      fun c hc => proj_smul w hc
  exact DFunLike.congr_fun (H.unique K) a

private def vecCLM (A : Mat n) : (Fin (n+1) → ℂ) →L[ℝ] (Fin (n+1) → ℂ) :=
  (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).restrictScalars ℝ

private theorem vec_apply (A : Mat n) (v : Fin (n+1) → ℂ) :
    vecCLM A v = A *ᵥ v := rfl

theorem smooth_act (a : M n) : ContDiff ℝ ∞ (act a) := by
  apply contDiff_pi.mpr
  intro ij
  change ContDiff ℝ ∞ (fun x : HSpace n =>
    ∑ k, (∑ l, a (ij.1,l) * x (l,k)) * star (a (ij.2,k)))
  refine ContDiff.sum fun k _ => ContDiff.mul ?_ contDiff_const
  exact ContDiff.sum fun l _ => by fun_prop

private theorem deriv_equivariant (g : G n) {w : Fin (n+1) → ℂ} (hw : w ≠ 0)
    (hgw : g.val.val *ᵥ w = w) (v : Fin (n+1) → ℂ) :
    fderiv ℝ (act (rep g)) (projPt w) (fderiv ℝ projPt w v) =
      fderiv ℝ projPt w (g.val.val *ᵥ v) := by
  have da := ((smooth_act (rep g)).differentiable (by simp)) (projPt w)
  have L := da.hasFDerivAt.comp w (proj_diff hw).hasFDerivAt
  have h : HasFDerivAt projPt (fderiv ℝ projPt w) (vecCLM g.val.val w) := by
    rw [vec_apply, hgw]
    exact (proj_diff hw).hasFDerivAt
  have R := h.comp w (vecCLM g.val.val).hasFDerivAt
  have he : act (rep g) ∘ projPt = projPt ∘ vecCLM g.val.val := by
    funext x
    simp only [Function.comp_apply, vec_apply, act_projPt]
  rw [he] at L
  have e := DFunLike.congr_fun (L.unique R) v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, vec_apply] at e
  exact e

/-- One stabilizer element acts by the specified scalar in every holomorphic
homogeneous lift through the same nonzero homogeneous point. -/
theorem exists_rotation {w : Fin (n+1) → ℂ} (hw : w ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ h : G n, act (rep h) (projPt w) = projPt w ∧
      ∀ {d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
        {f : HChartSpace d → Fin (n+1) → ℂ} {u : HChartSpace d},
        HolLiftInto X U f → u ∈ U → f u = w → ∀ v : HChartSpace d,
        fderiv ℝ (act (rep h)) (projPt w) (fderiv ℝ (fun a => projPt (f a)) u v) =
          fderiv ℝ (fun a => projPt (f a)) u (z • v) := by
  let c : Circle := ⟨z, Metric.mem_sphere.mpr ((dist_zero_right z).trans hz)⟩
  let g : G n := ⟨rotU hw c, rot_in_G hw c⟩
  have hg : g.val.val *ᵥ w = w := rot_fixes hw z
  refine ⟨g, (act_projPt g w).trans (congrArg projPt hg), ?_⟩
  intro d X U f u hf hu e v
  have df : DifferentiableAt ℂ f u :=
    (hf.2.1 u hu).differentiableAt (hf.1.mem_nhds hu)
  have hp : HasFDerivAt projPt (fderiv ℝ projPt w) (f u) := by
    rw [e]
    exact (proj_diff hw).hasFDerivAt
  have hder (y : HChartSpace d) :
      fderiv ℝ (fun a => projPt (f a)) u y = fderiv ℝ projPt w (fderiv ℂ f u y) :=
    DFunLike.congr_fun (hp.comp u (df.hasFDerivAt.restrictScalars ℝ)).fderiv y
  rw [hder, hder, deriv_equivariant g hw hg, map_smul]
  change fderiv ℝ projPt w (rot w z *ᵥ (fderiv ℂ f u v)) =
    fderiv ℝ projPt w (z • fderiv ℂ f u v)
  rw [rot_apply, map_add, proj_radial hw, add_zero]

end OMA.CupAction
end

/-!
# Charts and finite local weights for the entire projective space

The quotient-coordinate calculations generalize the two-coordinate
formulas for the projective line. For connectedness and the uniform tube we
use the projector regularity and retraction results in VerifiedStokes, credited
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

/-!
# Averaging ambient forms over a compact parameter space

A smooth family over a normed space may be sampled along any continuous
map from the compact parameter space. The differentiation argument
generalizes the triangle case and the integral argument of @longvvy in
R3.H2.R2.H1. We use the simplex compactness lemma in VerifiedStokes.
-/

noncomputable section

open OMA.S_wp_hodge_conjecture Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace OMA.CupMeasure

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

private lemma sample_contDiff_nat (hr : Continuous r) (k : ℕ) :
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

variable (η : M → AmbientForm (HSpace n) j)

/-- Pointwise Bochner average of a family of ambient forms. -/
def avg : AmbientForm (HSpace n) j := fun x => ∫ g, η (r g) x ∂μ

lemma avg_smooth (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × HSpace n => η p.1 p.2)) :
    ContDiff ℝ ∞ (avg μ r η) :=
  contDiff_infty.mpr fun k => sample_contDiff_nat μ r hr k (f := η) h

lemma avg_apply (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × HSpace n => η p.1 p.2))
    (x : HSpace n) (v : Fin j → HSpace n) :
    avg μ r η x v = ∫ g, η (r g) x v ∂μ :=
  ((ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ v).integral_comp_comm
    (sample_integrable μ r (f := η) hr h.continuous x)).symm

lemma avg_d_apply (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × HSpace n => η p.1 p.2))
    (x : HSpace n) (v : Fin (j+1) → HSpace n) :
    extDeriv (avg μ r η) x v = ∫ g, extDeriv (η (r g)) x v ∂μ := by
  let A := (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ v).comp
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ (n := j))
  change A (fderiv ℝ (fun y => ∫ g, η (r g) y ∂μ) x) = _
  rw [(sample_deriv μ r (f := η) hr h x).fderiv]
  have e := A.integral_comp_comm (𝕜 := ℝ) (Fₗ := ℂ) (sample_integrable μ r (f := fun m => fderiv ℝ (η m))
    hr (partial_smooth (f := η) h).continuous x)
  exact e.symm

section Period

variable [SecondCountableTopology G]

private def kernel (s : Simplex j (HSpace n)) (t : Param j) (g : G) : ℂ :=
  η (r g) (simplexExtension s t)
    (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))

private lemma kernel_integrable (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × HSpace n => η p.1 p.2))
    (s : Simplex j (HSpace n)) (hs : IsSmoothSimplex s) :
    Integrable (Function.uncurry (kernel r η s)) ((volume.restrict (stdSimplex j)).prod μ) := by
  have hσ : ContDiff ℝ ∞ (simplexExtension s) := by
    rw [simplexExtension, dif_pos hs]
    exact contDiff_infty.mpr hs.choose_spec.1
  have hd : Continuous (fderiv ℝ (simplexExtension s)) :=
    (hσ.fderiv_right (m := ∞) (by simp)).continuous
  have hη : Continuous (fun p : Param j × G => η (r p.2) (simplexExtension s p.1)) :=
    h.continuous.comp ((hr.comp continuous_snd).prodMk (hσ.continuous.comp continuous_fst))
  have hk : Continuous (Function.uncurry (kernel r η s)) :=
    hη.eval (continuous_pi fun i => (hd.comp continuous_fst).clm_apply continuous_const)
  rw [Measure.restrict_prod_eq_prod_univ]
  exact hk.continuousOn.integrableOn_compact
    ((VerifiedStokes.W863SimplexSlice.compact_domain j).prod isCompact_univ)

lemma avg_simplexPeriod (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × HSpace n => η p.1 p.2))
    (s : Simplex j (HSpace n)) (hs : IsSmoothSimplex s) :
    simplexPeriod (avg μ r η) s = ∫ g, simplexPeriod (η (r g)) s ∂μ := by
  refine Eq.trans ?_ (integral_integral_swap (f := kernel r η s)
    (kernel_integrable μ r η hr h s hs))
  exact setIntegral_congr_fun (VerifiedStokes.W863SimplexSlice.compact_domain j).measurableSet
    fun t _ => avg_apply μ r η hr h _ _

lemma avg_period (hr : Continuous r)
    (h : ContDiff ℝ ∞ (fun p : M × HSpace n => η p.1 p.2))
    (c : Chain j (HSpace n)) (hc : IsSmoothChain c) :
    period (avg μ r η) c = ∫ g, period (η (r g)) c ∂μ := by
  have hint (s) (hs : s ∈ c.support) :
      Integrable (fun g => (c s : ℂ) * simplexPeriod (η (r g)) s) μ :=
    (kernel_integrable μ r η hr h s (hc s (Finsupp.mem_support_iff.mp hs))).integral_prod_right.const_mul _
  unfold period Finsupp.sum
  rw [integral_finsetSum c.support hint]
  refine Finset.sum_congr rfl fun s hs => ?_
  change (c s : ℂ) * simplexPeriod (avg μ r η) s = _
  rw [integral_const_mul, avg_simplexPeriod μ r η hr h s (hc s (Finsupp.mem_support_iff.mp hs))]

end Period

end OMA.CupMeasure
end

/-!
# Comparing a rational two-cocycle under the projective action

For nearby group elements the straight interpolation stays in the
uniform tube. We retract it, then use the triangle prism identity of
@William7743 in R1.H2.R1.H1.R1. Local constancy on the connected
acting group gives the comparison at every element.
-/

noncomputable section

open OMA.S_wp_hodge_conjecture OMA.CupAction OMA.CupCover
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 (local_prism)
open VerifiedStokes.W863PrismCoordinates (blend blend_zero blend_one dist_blend)
open Set Filter
open scoped Topology

namespace OMA.CupPrism

variable {n : ℕ}

/-- The ambient continuous map induced by the unitary action. -/
def map (g : G n) : C(HSpace n, HSpace n) :=
  ⟨act (rep g), (smooth_act (rep g)).continuous⟩

lemma map_apply (g : G n) (x : HSpace n) : map g x = act (rep g) x := rfl

lemma map_mem (g : G n) {x : HSpace n} (hx : x ∈ P n) : map g x ∈ P n :=
  act_projective g hx

lemma map_one (n : ℕ) : map (1 : G n) = ContinuousMap.id (HSpace n) :=
  ContinuousMap.ext act_one

private lemma uniform_near {A B : Type} [TopologicalSpace A] [MetricSpace B]
    (f : A → C(B,B)) (hf : Continuous (fun p : A × B => f p.1 p.2))
    {S : Set B} (hs : IsCompact S) (g : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 g, ∀ x ∈ S, dist (f h x) (f g x) < ε := by
  let U : Set (A × B) := {p | dist (f p.1 p.2) (f g p.2) < ε}
  have hU : IsOpen U :=
    isOpen_lt (hf.dist ((f g).continuous.comp continuous_snd)) continuous_const
  have hsub : {g} ×ˢ S ⊆ U := by
    rintro ⟨h,x⟩ ⟨rfl,_⟩
    simp [U,hε]
  obtain ⟨V,W,hV,_,hg,hW,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hs hU hsub
  filter_upwards [hV.mem_nhds (hg (mem_singleton g))] with h hh
  exact fun x hx => hVW (show (h,x) ∈ V ×ˢ W from ⟨hh,hW hx⟩)

private lemma smooth_comp {A B : Type} [TopologicalSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A → B)
    (h : Continuous f) (a : B → B → B)
    (ha : ContDiff ℝ 1 (fun p : B × B => a p.1 p.2)) :
    Continuous (fun p : A × B => a (f p.1) p.2) :=
  ha.continuous.comp ((h.comp continuous_fst).prodMk continuous_snd)

/-- Compactness gives one neighborhood of a group element valid at all
projective points simultaneously. -/
lemma nearby (g : G n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 g, ∀ x ∈ P n, dist (map h x) (map g x) < ε := by
  refine uniform_near map ?_ (compact n) g hε
  change Continuous (fun p : G n × HSpace n => act (rep p.1) p.2)
  exact smooth_comp rep (continuous_rep n) act ((contDiff_act n).of_le (by simp))

private def clamp (t : ℝ) := max 0 (min 1 t)

private lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

variable (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
  (hα : ∀ b, ChainIn (P n) b → α (boundary 2 b) = 0)

include hα in
private lemma adjacent (g : G n) :
    ∀ᶠ h in 𝓝 g, ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ,
      ∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ P n) →
        α (Finsupp.single ((map h).comp s) 1) - α (Finsupp.single ((map g).comp s) 1) =
          β (boundary 1 (Finsupp.single s 1)) := by
  obtain ⟨ε,hε,R,hR⟩ := tube n
  filter_upwards [nearby g hε] with h hh
  let K : C((↥(P n)) × ℝ, HSpace n) :=
    ⟨fun p => R (blend (clamp p.2) (map g p.1.val) (map h p.1.val)), by
      have hg := (map g).continuous.comp
        (continuous_subtype_val.comp (continuous_fst (Y := ℝ) (X := ↥(P n))))
      have hh' := (map h).continuous.comp
        (continuous_subtype_val.comp (continuous_fst (Y := ℝ) (X := ↥(P n))))
      have ht : Continuous (fun p : (↥(P n)) × ℝ => clamp p.2) :=
        continuous_const.max (continuous_const.min continuous_snd)
      exact R.continuous.comp (hg.add (ht.smul (hh'.sub hg)))⟩
  refine local_prism (D := P n) (P := P n) (map g) (map h) K ?_ ?_ ?_ α hα
  · intro x t
    exact (hR _ (map_mem g x.property)).2 _
      ((dist_blend (clamp_mem t) _ _).trans_lt (hh _ x.property))
  · intro x
    change R (blend (clamp 0) (map g x.val) (map h x.val)) = map g x.val
    rw [show clamp 0 = 0 by simp [clamp], blend_zero]
    exact (hR _ (map_mem g x.property)).1
  · intro x
    change R (blend (clamp 1) (map g x.val) (map h x.val)) = map h x.val
    rw [show clamp 1 = 1 by simp [clamp], blend_one]
    exact (hR _ (map_mem h x.property)).1

include hα in
/-- The pullback of the two-cocycle has the same class on projective space. -/
theorem coboundary (g : G n) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ,
      ∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ P n) →
        α (Finsupp.single ((map g).comp s) 1) - α (Finsupp.single s 1) =
          β (boundary 1 (Finsupp.single s 1)) := by
  let good : G n → Prop := fun h =>
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ,
      ∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ P n) →
        α (Finsupp.single ((map h).comp s) 1) - α (Finsupp.single s 1) =
          β (boundary 1 (Finsupp.single s 1))
  have hone : good 1 := by
    refine ⟨0, fun s _ => ?_⟩
    rw [map_one, ContinuousMap.id_comp, sub_self, LinearMap.zero_apply]
  have hl : IsLocallyConstant good := by
    apply (IsLocallyConstant.iff_eventually_eq good).mpr
    intro k
    filter_upwards [adjacent α hα k] with h e
    obtain ⟨δ,hδ⟩ := e
    apply propext
    constructor
    · rintro ⟨β,hβ⟩
      refine ⟨β - δ, fun s hs => ?_⟩
      rw [LinearMap.sub_apply, ← hβ s hs, ← hδ s hs]
      abel
    · rintro ⟨β,hβ⟩
      refine ⟨δ + β, fun s hs => ?_⟩
      rw [LinearMap.add_apply, ← hδ s hs, ← hβ s hs]
      abel
  exact (hl.apply_eq_of_preconnectedSpace g 1).mpr hone

end OMA.CupPrism
end

/-!
# The vertex-rounding error on individual simplices is a coboundary

The chain-level prism and its endpoint computations are those of
@William7743, as recorded in VerifiedStokes. See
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

/-!
# Raising the degree of an off-diagonal test by Haar averaging

The probability measure is the Haar measure normalized on the entire
compact group. At each chart point we choose one rotation fixing that
point. Covariance transports the scalar weights by right translation,
leaving the input form on the original chart.
-/

noncomputable section

open OMA.S_wp_hodge_conjecture OMA.CupAction OMA.CupMeasure OMA.CupForward
open MeasureTheory Measure TopologicalSpace Filter
open scoped ContDiff

namespace OMA.CupAverage

variable {ι : Type} [Fintype ι] {n j k d : ℕ} {X : Set (HSpace n)}

/-- Haar probability on the connected unitary group. -/
def μ (n : ℕ) : Measure (G n) := haarMeasure (⊤ : PositiveCompacts (G n))

instance probability (n : ℕ) : IsProbabilityMeasure (μ n) :=
  ⟨haarMeasure_self (K₀ := (⊤ : PositiveCompacts (G n)))⟩

instance haar (n : ℕ) : (μ n).IsHaarMeasure := by
  unfold μ
  infer_instance

instance right_invariant (n : ℕ) : (μ n).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have : IsProbabilityMeasure ((μ n).map (fun x => x * g)) :=
    isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

variable (T : ι → ι → ι → ℚ) {ρ : ι → HSpace n → ℝ}

/-- Average the transfers obtained by moving only the scalar weights. -/
def raiseForm (ρ : ι → HSpace n → ℝ) (η : AmbientForm (HSpace n) j) :
    AmbientForm (HSpace n) (j+2) :=
  avg (μ n) rep (fun m => transfer T (fun i => ρ i ∘ act m) η)

section Family

variable {η : AmbientForm (HSpace n) j}

private lemma family_smooth (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun p : M n × HSpace n =>
      transfer T (fun i => ρ i ∘ act p.1) η p.2) :=
  transfer_param T (P := fun m i => ρ i ∘ act m)
    (fun i => (hρ i).comp (contDiff_act n)) hη

lemma raise_smooth (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (raiseForm T ρ η) :=
  avg_smooth (μ n) rep (fun m => transfer T (fun i => ρ i ∘ act m) η)
    (continuous_rep n) (family_smooth T hρ hη)

lemma raise_apply (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η)
    (x : HSpace n) (v : Fin (j+2) → HSpace n) :
    raiseForm T ρ η x v =
      ∫ g, transfer T (fun i => ρ i ∘ act (rep g)) η x v ∂μ n :=
  avg_apply (μ n) rep (fun m => transfer T (fun i => ρ i ∘ act m) η)
    (continuous_rep n) (family_smooth T hρ hη) x v

lemma raise_closed (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η)
    (hcl : ∀ g : G n, OnCharts X d (transfer T (fun i => ρ i ∘ act (rep g)) η)) :
    OnCharts X d (raiseForm T ρ η) := by
  intro U f hf u hu v
  unfold raiseForm
  rw [avg_d_apply (μ n) rep (fun m => transfer T (fun i => ρ i ∘ act m) η)
    (continuous_rep n) (family_smooth T hρ hη)]
  exact (integral_congr_ae (Eventually.of_forall fun g => hcl g U f hf u hu v)).trans
    (integral_zero _ _)

lemma raise_period (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η)
    (c : Chain (j+2) (HSpace n)) (hc : IsSmoothChain c) (z : ℂ)
    (he : ∀ g : G n, period (transfer T (fun i => ρ i ∘ act (rep g)) η) c = z) :
    period (raiseForm T ρ η) c = z := by
  unfold raiseForm
  rw [avg_period (μ n) rep (fun m => transfer T (fun i => ρ i ∘ act m) η)
    (continuous_rep n) (family_smooth T hρ hη) c hc]
  exact (integral_congr_ae (Eventually.of_forall he)).trans (by simp)

/-- At a fixed point the differential acts on the arguments, while right
translation acts on the group variable. -/
lemma raise_cov {x : HSpace n} {B : Type} {D R : B → HSpace n} {z : ℂ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hη : ContDiff ℝ ∞ η)
    (h : G n) (hx : act (rep h) x = x)
    (hR : ∀ b, fderiv ℝ (act (rep h)) x (D b) = R b)
    (hc : ClosedAlong η x D) (hc' : ClosedAlong η x R)
    (e : ∀ v : Fin j → B, η x (fun i => R (v i)) = z * η x (fun i => D (v i)))
    (v : Fin (j+2) → B) :
    raiseForm T ρ η x (fun i => R (v i)) =
      z * raiseForm T ρ η x (fun i => D (v i)) := by
  let F := fun g : G n => transfer T (fun i => ρ i ∘ act (rep g)) η x (fun i => D (v i))
  have point (g : G n) :
      transfer T (fun i => ρ i ∘ act (rep g)) η x (fun i => R (v i)) = z * F (g * h) := by
    have eq : (fun i => (ρ i ∘ act (rep g)) ∘ act (rep h)) =
        (fun i => ρ i ∘ act (rep (g * h))) := by
      funext i y
      simp only [Function.comp_apply, act_mul]
    have H := transfer_cov T (ρ := fun i => ρ i ∘ act (rep g))
      (smooth_act (rep h)) hx hR (fun i => (hρ i).comp (smooth_act (rep g)))
      hη hc hc' e v
    rw [eq] at H
    exact H
  rw [raise_apply T hρ hη, raise_apply T hρ hη]
  calc
    _ = ∫ g, z * F (g * h) ∂μ n := integral_congr_ae (Eventually.of_forall point)
    _ = z * ∫ g, F g ∂μ n := by
      rw [integral_const_mul, integral_mul_right_eq_self F h]

end Family

private lemma character_shift (z : ℂ) (hz : ‖z‖ = 1) (a b : ℕ) :
    z ^ (a+1) * (star z) ^ (b+1) = z ^ a * (star z) ^ b := by
  have he : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [pow_succ, pow_succ, mul_mul_mul_comm, he, mul_one]

/-- The transfer raises both indices by one. The input variety need not
be invariant under the ambient unitary group. -/
theorem raise_test (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) {η : AmbientForm (HSpace n) (2*k)}
    (hη : OffDiagonalTest X d k η)
    (hcl : ∀ g : G n, OnCharts X d (transfer T (fun i => ρ i ∘ act (rep g)) η)) :
    OffDiagonalTest X d (k+1) (raiseForm T ρ η) := by
  obtain ⟨sm,a,b,hab,hne,ht⟩ := hη
  have hs := contDiff_infty.mpr sm
  refine ⟨contDiff_infty.mp (raise_smooth T hρ hs), a+1, b+1, by omega, by omega, ?_⟩
  intro U f hf u hu
  refine ⟨raise_closed T hρ hs hcl U f hf u hu, ?_⟩
  intro z hz v
  rw [character_shift z hz]
  let D := fderiv ℝ (fun t => projPt (f t)) u
  let R := fun w : HChartSpace d => D (z • w)
  obtain ⟨h,hfix,hrot⟩ := exists_rotation (hf.2.2 u hu).1 hz
  have hc : ClosedAlong η (projPt (f u)) D := (ht U f hf u hu).1
  have hc' : ClosedAlong η (projPt (f u)) R := fun w => hc (fun i => z • w i)
  exact raise_cov T (D := D) (R := R) hρ hs h hfix (hrot hf hu rfl)
    hc hc' ((ht U f hf u hu).2 z hz) v

end OMA.CupAverage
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

open CupCover CupAction

structure Atlas (n N : ℕ) where
  ε : ℝ
  pos : 0 < ε
  r : C(HSpace n,HSpace n)
  retract : ∀ x ∈ P n, r x = x ∧ ∀ y, dist y x < ε → r y ∈ P n
  c : Fin N → HSpace n
  ρ : Fin N → HSpace n → ℝ
  q : HSpace n → Fin N
  smooth : ∀ i, ContDiff ℝ ∞ (ρ i)
  near : ∀ x ∈ P n, dist (c (q x)) x < ε / 2
  total : ∀ x ∈ P n, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1
  active : ∀ y i, ρ i y ≠ 0 → dist (c i) y < ε / 2

lemma build_atlas (n : ℕ) : ∃ N, Nonempty (Atlas n N) := by
  obtain ⟨ε,hε,r,hr⟩ := CupCover.tube n
  obtain ⟨N,c,ρ,q,_,hs,hn,ht,ha⟩ := CupCover.cover n (half_pos hε)
  exact ⟨N, ⟨⟨ε,hε,r,hr,c,ρ,q,hs,hn,ht,ha⟩⟩⟩

namespace Atlas
variable {N : ℕ} (A : Atlas n N) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)

def simplex (v : Fin (j+1) → Fin N) := A.r.comp (affineSimplex (A.c ∘ v))

def T (i l k : Fin N) : ℚ := α (Finsupp.single (A.simplex ![i,l,k]) 1)

lemma simplex_face (v : Fin (j+2) → Fin N) (a : Fin (j+2)) :
    simplexFace (A.simplex v) a = A.simplex (v ∘ a.succAbove) := by
  have h := congrArg (fun s => A.r.comp s) (affine_map (A.c ∘ v) a.succAbove)
  exact h

lemma face_value (v : Fin 4 → Fin N) (a : Fin 4) :
    α (Finsupp.single (simplexFace (A.simplex v) a) 1) =
      A.T α (v (a.succAbove 0)) (v (a.succAbove 1)) (v (a.succAbove 2)) := by
  rw [A.simplex_face,T]
  have e : v ∘ a.succAbove = ![v (a.succAbove 0),v (a.succAbove 1),v (a.succAbove 2)] := by
    funext b
    fin_cases b <;> rfl
  rw [e]

def allowed (x : HSpace n) (i : Fin N) := dist (A.c i) x < A.ε

lemma relation (hα : Kills (P n) α) (x : HSpace n) (hx : x ∈ P n)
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
  have inside : ∀ t, A.simplex v t ∈ P n := fun t =>
    (A.retract x hx).2 _ (W863RipsRealization.dist_barycenter_lt
      (A.c ∘ v) t x (fun b _ => near b))
  have h := hα _ (single_in (A.simplex v) inside)
  rw [boundary_atom,map_sum] at h
  simp only [map_smul,A.face_value α,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Fin.val_zero,Fin.val_succ,smul_eq_mul] at h
  change 1 * A.T α l k a + (-1 * A.T α i k a + (1 * A.T α i l a +
    (-1 * A.T α i l k + 0))) = 0 at h
  linarith

end Atlas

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

open CupCover CupAction

namespace Atlas
variable {N : ℕ} (A : Atlas n N) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (g : G n) {X : Set (HSpace n)} {η : AmbientForm (HSpace n) j}

def weights : Fin N → HSpace n → ℝ := fun i => A.ρ i ∘ act (rep g)
def tags : HSpace n → Fin N := A.q ∘ act (rep g)
def good : HSpace n → Fin N → Prop := A.allowed ∘ act (rep g)

lemma weights_smooth (i : Fin N) : ContDiff ℝ ∞ (A.weights g i) :=
  (A.smooth i).comp (smooth_act _)

lemma tag_good {x y : HSpace n} (hy : y ∈ P n)
    (h : dist (act (rep g) y) (act (rep g) x) < A.ε / 2) :
    A.good g x (A.tags g y) := by
  let f := act (rep g)
  change dist (A.c (A.q (f y))) (f x) < A.ε
  calc
    _ ≤ dist (A.c (A.q (f y))) (f y) + dist (f y) (f x) := dist_triangle _ _ _
    _ < A.ε / 2 + A.ε / 2 := add_lt_add (A.near _ (act_projective g hy)) h
    _ = _ := add_halves _

lemma patch (hα : Kills (P n) α) {x : HSpace n} (hx : x ∈ P n) :
    Patch (A.T α) (A.weights g) x (A.good g x) := by
  let f := act (rep g)
  have hf : ContinuousAt f x := (smooth_act _).continuous.continuousAt
  have hp : f x ∈ P n := act_projective g hx
  refine ⟨hf (A.total _ hp),?_,A.relation α hα _ hp⟩
  filter_upwards [hf (Metric.ball_mem_nhds (f x) (half_pos A.pos))] with y hy
  intro i hi
  change dist (A.c i) (f x) < A.ε
  calc
    _ ≤ dist (A.c i) (f y) + dist (f y) (f x) := dist_triangle _ _ _
    _ < A.ε / 2 + A.ε / 2 := add_lt_add (A.active _ i hi) hy
    _ = _ := add_halves _

lemma data (hα : Kills (P n) α) (hX : SmoothProj n d X) (hη : ContDiff ℝ ∞ η)
    (hc : OnCharts X d η) : LocalData X d η (A.T α) (A.weights g) (A.good g) :=
  ⟨hX,hη,hc,A.weights_smooth g,fun _ hx => A.patch α g hα (ambient_projective hX.1 hx)⟩

lemma closed (hα : Kills (P n) α) (hη : ContDiff ℝ ∞ η) (hc : OnCharts X d η) :
    OnCharts X d (transfer (A.T α) (A.weights g) η) := by
  intro U z hz u hu
  have hp : projPt (z u) ∈ P n := ⟨z u, (hz.2.2 u hu).1, rfl⟩
  refine (A.patch α g hα hp).transfer_closed (A.tag_good g hp ?_) (A.weights_smooth g)
    hη (hc U z hz u hu)
  rw [dist_self]
  exact half_pos A.pos

def edge : Chain 1 (HSpace n) →ₗ[ℚ] Chain 1 (HSpace n) :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single ((CupPrism.map g).comp s) 1)

lemma edge_boundary (s : Simplex 2 (HSpace n)) :
    edge g (boundary 1 (Finsupp.single s 1)) =
      boundary 1 (Finsupp.single ((CupPrism.map g).comp s) 1) := by
  rw [boundary_atom,boundary_atom,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,edge,Finsupp.linearCombination_single,one_smul]
  rfl

lemma triangle (s : Simplex 2 (HSpace n)) :
    A.T α (labels (A.tags g) s 0) (labels (A.tags g) s 1) (labels (A.tags g) s 2) =
      α (Finsupp.single (A.r.comp (affineSimplex
        (A.c ∘ labels A.q ((CupPrism.map g).comp s)))) 1) := by
  have e : ![labels (A.tags g) s 0, labels (A.tags g) s 1, labels (A.tags g) s 2] =
      labels A.q ((CupPrism.map g).comp s) := by
    funext i
    fin_cases i <;> rfl
  rw [T,e]
  rfl

/-- The local front coefficient differs from the given cocycle by one
fixed coboundary on every sufficiently fine projective simplex. -/
lemma compare (hα : Kills (P n) α) :
    ∃ β : Chain 1 (HSpace n) →ₗ[ℚ] ℚ, ∀ s : Simplex 2 (HSpace n),
      (∀ t, s t ∈ P n) → (∀ x y, dist (act (rep g) (s x)) (act (rep g) (s y)) < A.ε/2) →
      A.T α (labels (A.tags g) s 0) (labels (A.tags g) s 1) (labels (A.tags g) s 2) =
        α (Finsupp.single s 1) + β (boundary 1 (Finsupp.single s 1)) := by
  obtain ⟨b,hb⟩ := CupRound.exists_beta α hα A.pos A.r A.retract A.c A.q A.near
  obtain ⟨u,hu⟩ := CupPrism.coboundary α hα g
  refine ⟨b.comp (edge g) + u, ?_⟩
  intro s hs hf
  have h := hb ((CupPrism.map g).comp s) (fun t => CupPrism.map_mem g (hs t)) hf
  rw [A.triangle α g,LinearMap.add_apply,LinearMap.comp_apply,edge_boundary,← h,← hu s hs]
  abel

lemma fine (hα : Kills (P n) α) (hX : SmoothProj n d X) (hη : ContDiff ℝ ∞ η)
    (hc : OnCharts X d η) {L : Chain j (HSpace n) →ₗ[ℚ] ℂ} (hL : Represents X η L)
    {c : Chain (j+2) (HSpace n)} (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (act (rep g) (s x)) (act (rep g) (s y)) < A.ε/2) :
    period (transfer (A.T α) (A.weights g) η) c = L (cap₂ j α c) := by
  obtain ⟨β,hβ⟩ := A.compare α g hα
  apply (A.data α g hα hX hη hc).fine_cycle hL (A.tags g) α β ic sc zc
  · intro s hs t u
    exact A.tag_good g (ambient_projective hX.1 (ic s hs u)) (hf s hs u t)
  · intro s hs
    rw [tag_front]
    let v : Fin 3 → Fin (j+3) := fun i => ⟨i.val,by omega⟩
    exact hβ (front s) (fun t => ambient_projective hX.1 (ic s hs (vertexMap v t)))
      (fun x y => hf s hs (vertexMap v x) (vertexMap v y))

end Atlas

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

open CupCover CupAction

open W863RegisteredSubdivision SmoothReduction CupAverage

section Global
variable {N : ℕ} {X : Set (HSpace n)} {α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ}

lemma restrict_kills (hX : SmoothProj n d X) (hα : Kills (P n) α) : Kills X α :=
  fun _ hb => hα _ (chainIn_mono (ambient_projective hX.1) hb)

lemma Kills.homologous {L : Chain j (HSpace n) →ₗ[ℚ] ℂ} (h : Kills X L)
    {c e : Chain j (HSpace n)} {b : Chain (j+1) (HSpace n)}
    (ib : ChainIn X b) (eq : boundary j b = c - e) :
    L c = L e := by
  have hh := h b ib
  rwa [eq,map_sub,sub_eq_zero] at hh

lemma Atlas.period_eq (A : Atlas n N) (hα : Kills (P n) α)
    {η : AmbientForm (HSpace n) j} (hX : SmoothProj n d X) (hη : ContDiff ℝ ∞ η)
    (hc : OnCharts X d η) {L : Chain j (HSpace n) →ₗ[ℚ] ℂ} (hL : Represents X η L)
    {c : Chain (j+2) (HSpace n)} (ic : ChainIn X c) (sc : IsSmoothChain c) (zc : IsCycle c)
    (g : G n) : period (transfer (A.T α) (A.weights g) η) c = L (cap₂ j α c) := by
  have hs := transfer_smooth (A.T α) (A.weights_smooth g) hη
  obtain ⟨K,hK⟩ := OnCharts.rep hX hs (A.closed α g hα hη hc)
  have uc := (CupCover.compact n).uniformContinuousOn_of_continuous
    (smooth_act (rep g)).continuous.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp uc _ (half_pos A.pos)
  obtain ⟨r,hr⟩ := W863SmallChains.eventually_diameter c hδ
  obtain ⟨ie,ze,b,ib,eb⟩ := iterate_representative r c ic zc
  have se := smooth_iterate r sc
  rw [← hK.agree _ ic sc,hK.kills.homologous ib eb,hK.agree _ ie se,
    cap_respects hL.kills (restrict_kills hX hα) ib eb]
  apply A.fine α g hα hX hη hc hL ie se ze
  intro s hs x y
  have hp := chainIn_mono (ambient_projective hX.1) ie s hs
  exact hclose _ (hp x) _ (hp y) (hr r le_rfl s (Finsupp.mem_support_iff.mpr hs) x y)

lemma test_closed {η : AmbientForm (HSpace n) (2*k)} (hη : OffDiagonalTest X d k η) :
    OnCharts X d η := by
  obtain ⟨_,_,_,_,_,ht⟩ := hη
  exact fun U z hz u hu => (ht U z hz u hu).1

/-- One step on all continuous cycles. Only the evaluation of forms on
the homologous smooth cycles uses the integration coordinates. -/
theorem Atlas.raise (A : Atlas n N) (hX : SmoothProj n d X) (hα : Kills (P n) α)
    {η : AmbientForm (HSpace n) (2*k)} (hη : OffDiagonalTest X d k η)
    {L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ} (hL : Represents X η L) :
    ∃ ξ, OffDiagonalTest X d (k+1) ξ ∧
      ∃ K, Represents X ξ K ∧ ∀ c, ChainIn X c → IsCycle c → K c = L (cap₂ (2*k) α c) := by
  have hs := contDiff_infty.mpr hη.1
  have hc := test_closed hη
  have ht := raise_test (A.T α) A.smooth hη (fun g => A.closed α g hα hs hc)
  obtain ⟨K,hK⟩ := OnCharts.rep hX (contDiff_infty.mpr ht.1) (test_closed ht)
  refine ⟨_,ht,K,hK,?_⟩
  intro c ic zc
  obtain ⟨_,reps⟩ := finite_reps hX (2*k+2)
  obtain ⟨q,_,iq,sq,zq,b,ib,_,eb⟩ := reps c ic zc
  rw [hK.kills.homologous ib eb,hK.agree _ iq sq,cap_respects hL.kills (restrict_kills hX hα) ib eb]
  exact raise_period (A.T α) A.smooth hs q sq _ (A.period_eq hα hX hs hc hL iq sq zq)

end Global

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

open CupCover CupAction

section Power
variable {N : ℕ} {X : Set (HSpace n)} {α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ}

open W863SupportClasses in
lemma in_boundary {b : Chain (j+1) (HSpace n)} (hb : ChainIn X b) :
    ChainIn X (boundary j b) := by
  apply linear_in
  intro s hs
  rw [boundary_atom,← mem_supportedChains]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ ((mem_supportedChains X _).mpr
    (single_in (simplexFace s i) (fun t => hb s hs (_root_.stdSimplex.map i.succAbove t))))

lemma previous_cycle (hα : Kills X α) {z : Chain (j+2) (HSpace n)}
    {c : Chain j (HSpace n)} {b : Chain (j+1) (HSpace n)}
    (iz : ChainIn X z) (hz : IsCycle z) (hb : ChainIn X b)
    (e : boundary j b = c - cap₂ j α z) : ChainIn X c ∧ IsCycle c := by
  rw [← sub_add_cancel c (cap₂ j α z), ← e]
  exact ⟨chainIn_add (in_boundary hb) (cap_in cap_hb cap_hc _ α iz),
    sum_cycles (boundary_cycle b) (cap_cycle cap_hf cap_hb cap_hc α hα iz hz)⟩

def Linked (X : Set (HSpace n)) (α : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
    (w : (i : ℕ) → Chain (2*(1+i)) (HSpace n)) (m : ℕ) : Prop :=
  ∀ i < m, ∃ b, ChainIn X b ∧ boundary (2*(1+i)) b = w i - cap₂ (2*(1+i)) α (w (i+1))

/-- No intermediate smoothness is assumed or deduced. -/
theorem Atlas.power (A : Atlas n N) (hX : SmoothProj n d X)
    (hα : Kills (P n) α) {θ : AmbientForm (HSpace n) (2*1)}
    (hθ : OffDiagonalTest X d 1 θ) {L : Chain (2*1) (HSpace n) →ₗ[ℚ] ℂ}
    (hL : Represents X θ L) (m : ℕ) :
    ∃ ξ, OffDiagonalTest X d (1+m) ξ ∧
      ∃ K, Represents X ξ K ∧ ∀ w, Linked X α w m →
        ChainIn X (w m) → IsCycle (w m) → K (w m) = L (w 0) := by
  induction m with
  | zero => exact ⟨θ,hθ,L,hL,fun _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨ξ,hξ,K,hK,eq⟩ := ih
    obtain ⟨τ,hτ,F,hF,step⟩ := A.raise hX hα hξ hK
    refine ⟨τ,hτ,F,hF,?_⟩
    intro w hw iw zw
    obtain ⟨b,ib,eb⟩ := hw m (Nat.lt_succ_self m)
    obtain ⟨ip,zp⟩ := previous_cycle (restrict_kills hX hα) iw zw ib eb
    exact (step _ iw zw).trans ((hK.kills.homologous ib eb).symm.trans
      (eq w (fun i hi => hw i (Nat.lt_succ_of_lt hi)) ip zp))

end Power

/-- The same forward implication holds for a zero ambient class and
for exponent zero. -/
theorem forward : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro n m X hX _ α hα _ θ hθ
  obtain ⟨N,⟨A⟩⟩ := build_atlas n
  obtain ⟨L,hL⟩ := OnCharts.rep hX (contDiff_infty.mpr hθ.1) (test_closed hθ)
  obtain ⟨ξ,hξ,K,hK,he⟩ := A.power hX (α := α) hα hθ hL m
  refine ⟨ξ,hξ,?_⟩
  intro w i₀ s₀ _ im sm zm hw
  rw [← hK.agree _ im sm,← hL.agree _ i₀ s₀]
  exact he w hw im zm

end OMA.CupForward
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1.H3 := by
  exact OMA.CupForward.forward
