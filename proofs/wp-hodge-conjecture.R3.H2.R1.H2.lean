import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H2
-- Credit: @William7743

/-!
# Off-diagonal periods of continuous cycles on projective supports

Statement by @Hennyrick. R3 by @zxcipo753. R3.H2.R1 by @Falcury.
The support and test are exactly those of the registered statement.

1. Stokes on the prescribed simplex and smoothing of fillings produce a
   linear extension of periods killing continuous boundaries in X.
2. Projecting a small support in normalized charts gives finite auxiliary
   polynomial fibres over good values. A compact exceptional set admits
   countably many smooth local collapses of real rank below 2k.
3. At a regular pair, isolate the fibre by a cutoff. Small displacements
   preserve a closed period. A common integral representation on a fixed
   neighborhood and Fubini give a unique local coefficient. These
   coefficients are locally constant on the simple auxiliary sheets.
4. Compare after collapsing a neighborhood of the exceptional set.
   Controlled derivatives on suitable graphs and a finite measure on all
   fibres bound the total error, with a telescoping family of weights.
5. Smooth a continuous chain in any open neighborhood, preserving its
   class in that neighborhood. This supplies the pairing on closed germs,
   including its common integral representation and homotopy laws.
6. Retract a neighborhood of the smooth ambient variety, use tangential
   closedness and the plot calculation, and return to the given linear spans.

No smooth retraction onto the singular support is assumed. This proves
the support-to-vanishing direction only. The rank condition in sibling
H3 is outside this proof.

Projector identities adapted from @AnilAlapati and @matthewalbert-tech.
Charts, retraction, word subdivision and prism arguments are adapted
from @tharunekam. Source via LTS Wiki:
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/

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
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period η c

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
  intro c ic sc _
  exact (agree _ ⟨(mem_supportedChains X c).mpr ic, (mem_smooth c).mpr sc⟩).trans
    (periods_eq η c)

end PeriodDescent

end VerifiedStokes

namespace ProjectivePlots

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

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

open VerifiedStokes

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

end ProjectivePlots

-- CleanRoots
section
open Polynomial UniqueFactorizationMonoid
open scoped nonZeroDivisors Polynomial

namespace BranchControl
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Clear the finitely many denominators of a polynomial over a fraction field. -/
theorem clear_den (q : K[X]) :
    ∃ (p : R[X]) (s : R), s ≠ 0 ∧
      p.map (algebraMap R K) = C (algebraMap R K s) * q := by
  obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  refine ⟨_,b,nonZeroDivisors.ne_zero hb,e.trans ?_⟩
  rw [Algebra.smul_def,Polynomial.algebraMap_apply]

/-- Polynomial certificates survive any specialization off a single denominator.
The first identity controls the root set and the second controls ramification. -/
def ReducedCertificate (p g : R[X]) (c d : R) : Prop :=
  c ≠ 0 ∧ d ≠ 0 ∧ g ≠ 0 ∧
  (∃ n : ℕ, ∃ u : R[X], C c * g^n = p*u) ∧
  (∃ a b : R[X], a*g + b*derivative g = C d)

theorem reduce_aux (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [PerfectField K] (p : R[X]) (hp : p ≠ 0) :
    ∃ (g : R[X]) (c d : R), ReducedCertificate p g c d := by
  classical
  let ι := algebraMap R K
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have pinj := Polynomial.map_injective ι inj
  let P := p.map ι
  have ne : P ≠ 0 := fun h => hp (pinj (h.trans (Polynomial.map_zero ι).symm))
  let Q := radical P
  have hQ : Q.Separable := PerfectField.separable_iff_squarefree.mpr squarefree_radical
  obtain ⟨n,w,hw⟩ := exists_dvd_radical_self_pow ne
  change Q^n = P*w at hw
  obtain ⟨g,s,hs,eg⟩ := clear_den (R := R) Q
  change g.map ι = C (ι s) * Q at eg
  have ng : g ≠ 0 := by
    have nz : ι s ≠ 0 := fun h => hs (inj (h.trans (map_zero ι).symm))
    have nz' : Q ≠ 0 := (PerfectField.separable_iff_squarefree.mp hQ).ne_zero
    intro z
    rw [z,Polynomial.map_zero] at eg
    exact mul_ne_zero (C_ne_zero.mpr nz) nz' eg.symm
  obtain ⟨u,c,hc,eu⟩ := clear_den (R := R) (C (ι s)^n*w)
  change u.map ι = C (ι c) * (C (ι s)^n*w) at eu
  obtain ⟨A,B,e⟩ := (Polynomial.separable_def Q).mp hQ
  obtain ⟨a,t,ht,ea⟩ := clear_den (R := R) A
  obtain ⟨b,v,hv,eb⟩ := clear_den (R := R) B
  change a.map ι = C (ι t) * A at ea
  change b.map ι = C (ι v) * B at eb
  refine ⟨g,c,t*v*s,hc,mul_ne_zero (mul_ne_zero ht hv) hs,ng,
    ⟨n,u,?_⟩,C v*a,C t*b,?_⟩
  · apply pinj
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, eg,
      Polynomial.map_mul,eu,mul_pow,hw]
    change _ = P * _
    ring
  · apply pinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← derivative_map, eg, ea, eb, derivative_C_mul, map_mul]
    calc
      _ = (C (ι t) * C (ι v) * C (ι s)) * (A*Q+B*derivative Q) := by ring
      _ = _ := by rw [e,mul_one]

/-- Specializing away from a single deleted divisor controls degree and roots. -/
theorem reduce [CharZero R] (p : R[X]) (hp : p ≠ 0) :
    ∃ (g : R[X]) (d : R), d ≠ 0 ∧
    ∀ (F : Type) [Field F] (φ : R →+* F), φ d ≠ 0 →
      g.map φ ≠ 0 ∧ (g.map φ).natDegree = g.natDegree ∧
      (g.map φ).Separable ∧
      ∀ x, (p.map φ).eval x = 0 → (g.map φ).eval x = 0 := by
  let _ : CharZero (FractionRing R) := by
    constructor
    intro i j e
    apply Nat.cast_injective (R := R)
    apply IsFractionRing.injective R (FractionRing R)
    simpa only [map_natCast] using e
  obtain ⟨g,c,d,hc,hd,ng,⟨n,u,eq⟩,a,b,h⟩ := reduce_aux (FractionRing R) p hp
  refine ⟨g,c*d*g.leadingCoeff,mul_ne_zero (mul_ne_zero hc hd)
    (leadingCoeff_ne_zero.mpr ng),?_⟩
  intro F inst φ hz
  rw [map_mul,map_mul] at hz
  obtain ⟨ncd,nl⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨nc,nd⟩ := mul_ne_zero_iff.mp ncd
  have un : IsUnit (C (φ d) : F[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr nd)
  refine ⟨leadingCoeff_ne_zero.mp ?_,natDegree_map_of_leadingCoeff_ne_zero φ nl,
    (Polynomial.separable_def _).mpr ?_,?_⟩
  · rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ nl]
    exact nl
  · have ht := congrArg (Polynomial.map φ) h
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C, ← derivative_map] at ht
    obtain ⟨w, hw⟩ := un.exists_left_inv
    refine ⟨w * a.map φ,w * b.map φ,?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,ht,hw]
  · intro x hx
    have ht := congrArg (fun f : R[X] => (f.map φ).eval x) eq
    simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hx,zero_mul] at ht
    by_contra hn
    exact mul_ne_zero nc (pow_ne_zero _ hn) ht

end BranchControl
end

-- BranchSystem
section
namespace BranchControl
open Polynomial
variable {k : ℕ} {I A : Type}
abbrev Base (k : ℕ) := Fin k → ℂ
abbrev Pol (k : ℕ) := MvPolynomial (Fin k) ℂ
noncomputable abbrev spec (p : (Pol k)[X]) (y : Base k) : ℂ[X] := p.map (MvPolynomial.eval y)

theorem specialization (p : Pol (k+1)) (y : Base k) (t : ℂ) :
    (spec (MvPolynomial.finSuccEquiv ℂ k p) y).eval t =
      MvPolynomial.eval (Fin.cases t y) p := by
  have e := Polynomial.eval_map_apply (p := MvPolynomial.finSuccEquiv ℂ k p)
    (MvPolynomial.eval y) (MvPolynomial.C t)
  rw [MvPolynomial.eval_polynomial_eval_finSuccEquiv,
    MvPolynomial.eval_C] at e
  exact e

structure System (k : ℕ) (I : Type) where
  bad : Pol k
  proper : bad ≠ 0
  eqn : I → (Pol k)[X]
  unramified : ∀ y : Base k, MvPolynomial.eval y bad ≠ 0 → ∀ i,
    spec (eqn i) y ≠ 0 ∧
    (spec (eqn i) y).natDegree = (eqn i).natDegree ∧
    (spec (eqn i) y).Separable

namespace System

variable (B : System k I)

def Good (y : Base k) : Prop := MvPolynomial.eval y B.bad ≠ 0
def Above (y : Base k) (w : I → ℂ) : Prop :=
  ∀ i, (spec (B.eqn i) y).eval (w i) = 0

theorem exists_good : ∃ y, B.Good y := by
  by_contra h
  apply B.proper
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  by_contra ht
  exact h ⟨y,ht⟩

theorem simple {y : Base k} {w : I → ℂ} (h : B.Good y) (hw : B.Above y w) (i : I) :
    (derivative (spec (B.eqn i) y)).eval (w i) ≠ 0 := by
  obtain ⟨a,b,e⟩ := (Polynomial.separable_def _).mp ((B.unramified y h i).2.2)
  intro eq
  have hh := congrArg (Polynomial.eval (w i)) e
  simp only [eval_add,eval_mul,hw i,eq,mul_zero,add_zero,eval_one] at hh
  exact zero_ne_one hh

variable [Fintype I]

noncomputable def fibre (y : Base k) : Finset (I → ℂ) := by
  classical
  exact Fintype.piFinset fun i => (spec (B.eqn i) y).roots.toFinset

theorem mem_fibre {y : Base k} {w : I → ℂ} (h : B.Good y) :
    w ∈ B.fibre y ↔ B.Above y w := by
  classical
  unfold fibre Above
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [Multiset.mem_toFinset,mem_roots (B.unramified y h i).1]
  rfl

theorem card_fibre {y : Base k} (h : B.Good y) :
    (B.fibre y).card = ∏ i, (B.eqn i).natDegree := by
  classical
  unfold fibre
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨_,d,s⟩ := B.unramified y h i
  rw [Multiset.toFinset_card_of_nodup (nodup_roots s),
      IsAlgClosed.card_roots_eq_natDegree,d]

end System

/-- Generic auxiliary-coordinate tuples may contain more points than the input set. -/
theorem from_relations [Fintype I] (read : A → Base k) (aux : A → I → ℂ)
    (rel : ∀ i, ∃ p : Pol (k+1), p ≠ 0 ∧
      ∀ x, MvPolynomial.eval (Fin.cases (aux x i) (read x)) p = 0) :
    ∃ B : System k I, ∀ x, B.Good (read x) → B.Above (read x) (aux x) := by
  classical
  choose p np van using rel
  let r (i : I) := MvPolynomial.finSuccEquiv ℂ k (p i)
  have nr (i : I) : r i ≠ 0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ k).injective).mpr (np i)
  choose g d nd ht using fun i => reduce (r i) (nr i)
  have prod : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nd i
  have nice (y : Base k) (h : MvPolynomial.eval y (∏ i, d i) ≠ 0) (i : I) :
      MvPolynomial.eval y (d i) ≠ 0 := by
    rw [map_prod] at h
    exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)
  let B : System k I := {
    bad := ∏ i, d i
    proper := prod
    eqn := g
    unramified := fun y h i => by
      obtain ⟨e,n,s,_⟩ := ht i ℂ (MvPolynomial.eval y) (nice y h i)
      exact ⟨e,n,s⟩
  }
  refine ⟨B, fun x hx i => ?_⟩
  apply (ht i ℂ (MvPolynomial.eval (read x)) (nice _ hx i)).2.2.2
  exact (specialization (p i) (read x) (aux x i)).trans (van i x)

end BranchControl
end

-- LocalSheet
section
open Polynomial Filter
open scoped Topology ContDiff
namespace BranchControl
variable {k : ℕ} {I : Type}

theorem cont_eval (p : Pol k) :
    ContDiff ℂ ω (fun y : Base k => MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

noncomputable def joint (p : (Pol k)[X]) (z : Base k × ℂ) : ℂ :=
  (spec p z.1).eval z.2

theorem cont_joint (p : (Pol k)[X]) : ContDiff ℂ ω (joint p) := by
  unfold joint
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [spec,map_C,eval_C]
    exact (cont_eval c).comp contDiff_fst
  | add p q hp hq =>
    simp only [spec,Polynomial.map_add,eval_add] at *
    exact hp.add hq
  | monomial n c _ =>
    simp only [spec,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      eval_mul,eval_C,eval_pow,eval_X]
    exact ((cont_eval c).comp contDiff_fst).mul (contDiff_snd.pow _)

theorem simple_inverse {a : ℂ} (h : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro x
    change x * a⁻¹ * a = x
    rw [mul_assoc,inv_mul_cancel₀ h,mul_one]
  · apply ContinuousLinearMap.ext
    intro x
    change x * a * a⁻¹ = x
    rw [mul_assoc,mul_inv_cancel₀ h,mul_one]

theorem local_root (p : (Pol k)[X]) (y : Base k) (t : ℂ)
    (root : (spec p y).eval t = 0) (simpRoot : (derivative (spec p y)).eval t ≠ 0) :
    ∃ h : Base k → ℂ, h y = t ∧ ContDiffAt ℂ ω h y ∧
      (∀ᶠ u in 𝓝 y, (spec p u).eval (h u) = 0) ∧
      (∀ᶠ z in 𝓝 (y,t), (spec p z.1).eval z.2 = 0 ↔ h z.1 = z.2) := by
  have cd : ContDiffAt ℂ ω (joint p) (y,t) := (cont_joint p).contDiffAt
  have n : (ω : ℕ∞ω) ≠ 0 := by simp
  have h₁ := (cd.differentiableAt n).hasFDerivAt
  have h₂ := (hasFDerivAt_prodMk_right (𝕜 := ℂ) y t)
  have d := (h₁.comp t h₂).unique ((spec p y).hasDerivAt t).hasFDerivAt
  have inv : (fderiv ℂ (joint p) (y,t) ∘L
      ContinuousLinearMap.inr ℂ (Base k) ℂ).IsInvertible := by
    rw [d]
    exact simple_inverse simpRoot
  refine ⟨_,cd.implicitFunction_apply_self n inv,cd.contDiffAt_implicitFunction n inv,?_,?_⟩
  · exact (cd.eventually_apply_implicitFunction n inv).mono fun _ h => h.trans root
  · exact (cd.eventually_apply_eq_iff_implicitFunction n inv).mono fun z h =>
      (iff_of_eq (congrArg ((joint p z) = ·) root.symm)).trans h

namespace System

variable [Fintype I] (B : System k I)

omit [Fintype I] in
theorem isOpen_good : IsOpen {y | B.Good y} :=
  isOpen_ne_fun (cont_eval B.bad).continuous continuous_const

theorem local_graph {y : Base k} {w : I → ℂ} (good : B.Good y) (pt : B.Above y w) :
    ∃ h : Base k → I → ℂ, h y = w ∧ ContDiffAt ℂ ω h y ∧
      (∀ᶠ u in 𝓝 y, B.Above u (h u)) ∧
      (∀ᶠ z in 𝓝 (y,w), B.Above z.1 z.2 ↔ h z.1 = z.2) := by
  choose f e d r u using fun i => local_root (B.eqn i) y (w i) (pt i) (B.simple good pt i)
  refine ⟨fun x i => f i x,funext e,contDiffAt_pi.mpr d,eventually_all.mpr r,?_⟩
  have all (i : I) : ∀ᶠ z : Base k × (I → ℂ) in 𝓝 (y,w),
      (spec (B.eqn i) z.1).eval (z.2 i) = 0 ↔ f i z.1 = z.2 i := by
    have cv : Continuous (fun z : Base k × (I → ℂ) => (z.1,z.2 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    exact (cv.tendsto (y,w)).eventually (u i)
  filter_upwards [eventually_all.mpr all] with z hz
  exact (forall_congr' hz).trans funext_iff.symm

end System

end BranchControl
end

-- FiniteLabels
section
open Filter Polynomial
open scoped Topology
namespace BranchControl
variable {k : ℕ} {I : Type}

open scoped ContDiff

theorem line_poly (p : Pol k) (x y : Base k) :
    ∃ r : ℂ[X], ∀ t : ℂ, r.eval t = MvPolynomial.eval (x + t • (y-x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    exact ⟨r+s,fun t => by rw [eval_add,hr,hs,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    refine ⟨r*(C (x i)+X*C (y i-x i)), fun t => ?_⟩
    simp only [eval_mul,eval_add,eval_C,eval_X,hr,map_mul,MvPolynomial.eval_X,
      Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]

theorem principal_connected (p : Pol k) : IsPreconnected {x | MvPolynomial.eval x p ≠ 0} := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let l : ℂ → Base k := fun t => x + t • (y-x)
  have a : l 0 = x := by simp [l]
  have b : l 1 = y := by simp [l]
  obtain ⟨r,h⟩ := line_poly p x y
  change ∀ t, r.eval t = MvPolynomial.eval (l t) p at h
  have h₀ : r.eval 0 ≠ 0 := by rw [h,a]; exact hx
  have h₁ : r.eval 1 ≠ 0 := by rw [h,b]; exact hy
  have nr : r ≠ 0 := fun eq => h₀ (by rw [eq,eval_zero])
  have conn := Set.Countable.isPathConnected_compl_of_one_lt_rank
    (E := ℂ) (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    (finite_setOfPred_isRoot nr).countable
  refine ⟨l '' {t | r.IsRoot t}ᶜ,?_,⟨0,h₀,a⟩,⟨1,h₁,b⟩,
    conn.isConnected.isPreconnected.image l (by unfold l; fun_prop)⟩
  rintro _ ⟨t,ht,rfl⟩
  change MvPolynomial.eval (l t) p ≠ 0
  rw [← h]
  exact ht

namespace System

variable [Fintype I] (B : System k I)

theorem branch_family {y : Base k} (hy : B.Good y) :
    ∃ f : (I → ℂ) → Base k → I → ℂ,
      (∀ w ∈ B.fibre y, f w y = w ∧ ContDiffAt ℂ ω (f w) y) ∧
      ∀ᶠ u in 𝓝 y, B.Good u ∧
        Set.InjOn (fun w => f w u) (B.fibre y) ∧
        ∀ v, v ∈ B.fibre u ↔ ∃ w ∈ B.fibre y, f w u = v := by
  classical
  have ex (w : I → ℂ) : ∃ h : Base k → I → ℂ, w ∈ B.fibre y →
      h y = w ∧ ContDiffAt ℂ ω h y ∧ ∀ᶠ u in 𝓝 y, B.Above u (h u) := by
    by_cases hw : w ∈ B.fibre y
    · obtain ⟨h,e,d,r,_⟩ := B.local_graph hy ((B.mem_fibre hy).mp hw)
      exact ⟨h,fun _ => ⟨e,d,r⟩⟩
    · exact ⟨fun _ => w,fun h => (hw h).elim⟩
  choose f hf using ex
  refine ⟨f,fun w hw => ⟨(hf w hw).1,(hf w hw).2.1⟩,?_⟩
  have sep : ∀ᶠ u in 𝓝 y, ∀ w ∈ B.fibre y, ∀ z ∈ B.fibre y, f w u = f z u → w = z := by
    refine (B.fibre y).eventually_all.mpr fun w hw =>
      (B.fibre y).eventually_all.mpr fun z hz => ?_
    by_cases eq : w = z
    · exact Eventually.of_forall fun _ _ => eq
    have diff : f w y ≠ f z y := by rw [(hf w hw).1,(hf z hz).1]; exact eq
    have ev := (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
      (show (f w y, f z y) ∈ {a : (I → ℂ) × (I → ℂ) | a.1 ≠ a.2} from diff)
    have tend := (hf w hw).2.1.continuousAt.prodMk_nhds
      (hf z hz).2.1.continuousAt
    exact (tend.eventually ev).mono fun _ h ht => (h ht).elim
  have hit : ∀ᶠ u in 𝓝 y, ∀ w ∈ B.fibre y, B.Above u (f w u) :=
    (B.fibre y).eventually_all.mpr fun w hw => (hf w hw).2.2
  filter_upwards [B.isOpen_good.mem_nhds hy,sep,hit] with u hu hsep hhit
  have hno : Set.InjOn (fun w => f w u) (B.fibre y) := fun w hw z hz => hsep w hw z hz
  have eq : (B.fibre y).image (fun w => f w u) = B.fibre u := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (B.mem_fibre hu).mpr (hhit w hw)
    · rw [Finset.card_image_of_injOn hno,B.card_fibre hy,B.card_fibre hu]
  refine ⟨hu,hno,fun v => ?_⟩
  rw [← eq, Finset.mem_image]

variable {T : Type*}

/-- Constancy is required only on the auxiliary unramified cover.
Later one can assign zero to germs on which a given cycle is absent. -/
def FlatLabels (m : Base k → (I → ℂ) → T) : Prop :=
  ∀ y, B.Good y → ∀ w ∈ B.fibre y,
  ∀ᶠ z in 𝓝 (y,w), z.2 ∈ B.fibre z.1 → m z.1 z.2 = m y w

def values (m : Base k → (I → ℂ) → T) (y : Base k) : Set T :=
   m y '' (B.fibre y : Set (I → ℂ))

theorem values_local {m : Base k → (I → ℂ) → T} (hm : B.FlatLabels m)
    {y : Base k} (hy : B.Good y) : ∀ᶠ u in 𝓝 y, B.values m u = B.values m y := by
  obtain ⟨f,hf,hg⟩ := B.branch_family hy
  have eq : ∀ᶠ u in 𝓝 y, ∀ w ∈ B.fibre y, f w u ∈ B.fibre u → m u (f w u) = m y w := by
    refine (B.fibre y).eventually_all.mpr fun w hw => ?_
    have ht : Tendsto (fun u => (u, f w u)) (𝓝 y) (𝓝 (y,w)) := by
      have h := (continuousAt_id (x := y)).prodMk_nhds (hf w hw).2.continuousAt
      rw [(hf w hw).1] at h
      exact h
    exact ht.eventually (hm y hy w hw)
  filter_upwards [hg,eq] with u hu he
  obtain ⟨_,_,cover⟩ := hu
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,hw,rfl⟩ := (cover v).mp hv
    exact ⟨w,hw,(he w hw hv).symm⟩
  · rintro ⟨w,hw,rfl⟩
    have hit := (cover (f w u)).mpr ⟨w,hw,rfl⟩
    exact ⟨f w u,hit,he w hw hit⟩

theorem values_eq {m : Base k → (I → ℂ) → T} (hm : B.FlatLabels m)
    {x y : Base k} (hx : B.Good x) (hy : B.Good y) :
    B.values m x = B.values m y := by
  let _ : TopologicalSpace (Set T) := ⊥
  let _ : DiscreteTopology (Set T) := ⟨rfl⟩
  have cont : ContinuousOn (B.values m) {u | B.Good u} :=
    fun _ hu => (Filter.EventuallyEq.continuousAt (B.values_local hm hu)).continuousWithinAt
  exact (principal_connected B.bad).constant cont hx hy

theorem finite_labels {m : Base k → (I → ℂ) → T} (hm : B.FlatLabels m) :
    ∃ S : Set T, S.Finite ∧ ∀ y, B.Good y → ∀ w ∈ B.fibre y, m y w ∈ S := by
  obtain ⟨x,hx⟩ := B.exists_good
  refine ⟨B.values m x, (B.fibre x).finite_toSet.image (m x),fun y hy w hw => ?_⟩
  rw [B.values_eq hm hx hy]
  exact ⟨w,hw,rfl⟩

end System
end BranchControl
end

-- ChartControl
section
open OMA.S_wp_hodge_conjecture
open ProjectivePlots
namespace BranchControl
/-- Normalized cone points on a chosen projective chart. -/
def ChartSet {n : ℕ} (Y : Set (HSpace n)) (b : Fin (n+1)) :=
  {z : HChartSpace (n+1) | z b = 1 ∧ projPt z ∈ Y}

variable {k n : ℕ} {Y : Set (HSpace n)}

theorem chart_control (sm : SmallSupport n k Y)
    (b : Fin (n+1)) (L : HChartSpace (n+1) →ₗ[ℂ] Base k) :
    ∃ B : System k (Fin (n+1)), ∀ z ∈ ChartSet Y b, B.Good (L z) → B.Above (L z) z := by
  let a := ChartSet Y b
  have rel (i : Fin (n+1)) :
      ∃ p : Pol (k+1), p ≠ 0 ∧ ∀ x : a,
        MvPolynomial.eval (Fin.cases (x.val i) (L x.val)) p = 0 := by
    let T : HChartSpace (n+1) →ₗ[ℂ] HChartSpace (k+1) :=
      LinearMap.pi (fun j => Fin.cases (LinearMap.proj i)
        (fun l => (LinearMap.proj l).comp L) j)
    obtain ⟨p,np,hp⟩ := ConeChart.ratio_relation n k Y sm b T
    refine ⟨p,np,fun x => ?_⟩
    have h : (fun j => Fin.cases (x.val i) (L x.val) j) = T x.val := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [h]
    exact hp _ x.property.1 x.property.2
  obtain ⟨B,hB⟩ := from_relations (fun x : a => L x.val) (fun x => x.val) rel
  exact ⟨B,fun z hz => hB ⟨z,hz⟩⟩

theorem fibre_bound (sm : SmallSupport n k Y)
    (b : Fin (n+1)) (L : HChartSpace (n+1) →ₗ[ℂ] Base k) :
    ∃ (d : Pol k) (m : ℕ), d ≠ 0 ∧
      ∀ y, MvPolynomial.eval y d ≠ 0 →
        ∃ S : Finset (HChartSpace (n+1)), S.card = m ∧
          ∀ z ∈ ChartSet Y b, L z = y → z ∈ S := by
  obtain ⟨B,hB⟩ := chart_control sm b L
  refine ⟨B.bad,∏ i, (B.eqn i).natDegree,B.proper,fun y hy =>
    ⟨B.fibre y,B.card_fibre hy,?_⟩⟩
  intro z hz e
  subst y
  exact (B.mem_fibre hy).mpr (hB z hz hy)

open Filter
open scoped Topology ContDiff

/-- If the multiplicity is nonzero, an entire local graph belongs to
the normalized input set. The label hypothesis is deliberately explicit. -/
theorem active_graph {B : System k (Fin (n+1))}
    {b : Fin (n+1)} {L : HChartSpace (n+1) →ₗ[ℂ] Base k}
    {m : Base k → HChartSpace (n+1) → ℂ}
    (flat : B.FlatLabels m)
    (support : ∀ y, B.Good y → ∀ w ∈ B.fibre y, m y w ≠ 0 →
      w ∈ ChartSet Y b ∧ L w = y)
    {y : Base k} (good : B.Good y) {w : HChartSpace (n+1)}
    (pt : w ∈ B.fibre y) (nz : m y w ≠ 0) :
    ∃ f : Base k → HChartSpace (n+1), f y = w ∧ ContDiffAt ℂ ω f y ∧
      (∀ᶠ u in 𝓝 y, f u ∈ ChartSet Y b ∧ L (f u) = u ∧ m u (f u) = m y w) ∧
      (∀ᶠ z in 𝓝 (y,w), B.Above z.1 z.2 ↔ f z.1 = z.2) := by
  obtain ⟨f,e,d,r,unic⟩ := B.local_graph good ((B.mem_fibre good).mp pt)
  have h : Tendsto (fun u => (u,f u)) (𝓝 y) (𝓝 (y,w)) := by
    rw [← e]
    exact (continuousAt_id (x := y)).prodMk_nhds d.continuousAt
  refine ⟨f,e,d,?_,unic⟩
  filter_upwards [B.isOpen_good.mem_nhds good, r, h.eventually (flat y good w pt)] with u hu hr hm
  have pt' := (B.mem_fibre hu).mpr hr
  have same : m u (f u) = m y w := hm pt'
  exact ⟨(support u hu _ pt' (same.trans_ne nz)).1,
    (support u hu _ pt' (same.trans_ne nz)).2,same⟩

/-- Each active analytic sheet kills every off-diagonal test
after smooth parametrization of its base. -/
theorem sheet_test {B : System k (Fin (n+1))}
    {b : Fin (n+1)} {L : HChartSpace (n+1) →ₗ[ℂ] Base k}
    {m : Base k → HChartSpace (n+1) → ℂ}
    (flat : B.FlatLabels m)
    (support : ∀ y, B.Good y → ∀ w ∈ B.fibre y, m y w ≠ 0 →
      w ∈ ChartSet Y b ∧ L w = y)
    {y : Base k} (good : B.Good y) {w : HChartSpace (n+1)}
    (pt : w ∈ B.fibre y) (nz : m y w ≠ 0)
    {d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (sub : Y ⊆ X)
    (sm : SmallSupport n k Y) {η : AmbientForm (HSpace n) (2*k)}
    (test : OffDiagonalTest X d k η) :
    ∃ f : Base k → HChartSpace (n+1), f y = w ∧ ContDiffAt ℂ ω f y ∧
      (∀ᶠ u in 𝓝 y, L (f u) = u ∧ m u (f u) = m y w) ∧
      ∀ (g : Param (2*k) → Base k) (x : Param (2*k)),
        g x = y → ContDiffAt ℝ ∞ g x → ∀ v : Fin (2*k) → Param (2*k),
        η (projPt w) (fun i => fderiv ℝ (fun t => projPt (f (g t))) x (v i)) = 0 := by
  obtain ⟨f,e,d,h,_⟩ := active_graph flat support good pt nz
  refine ⟨f,e,d,h.mono (fun _ ht => ht.2),?_⟩
  intro g x ex dx v
  have df : ContDiffAt ℝ ∞ f (g x) := by
    rw [ex]
    exact (d.restrict_scalars ℝ).of_le (by simp)
  have dg := df.comp x dx
  have inY : ∀ᶠ t in 𝓝 x, projPt (f (g t)) ∈ Y := by
    have lim : Tendsto g (𝓝 x) (𝓝 y) := by rw [← ex]; exact dx.continuousAt
    exact (lim.eventually h).mono fun _ ht => ht.1.2
  have nonzero : (f ∘ g) x ≠ 0 := by
    have hb : f y b = 1 := h.self_of_nhds.1.1
    rw [Function.comp_apply,ex]
    exact fun eq => zero_ne_one (by rw [eq] at hb; exact hb)
  have smooth : ContDiffAt ℝ ∞ (fun t => projPt (f (g t))) x := by
    exact (VerifiedStokes.W863SmoothChartLift.contDiffAt_projPt nonzero ∞).comp x dg
  have vanish := PlotRank.value_zero hX sub sm test smooth inY v
  simpa only [ex,e] using vanish

end BranchControl
end

-- LocalCollapse
section
open Filter Metric Set
open scoped Topology Manifold ContDiff NNReal
namespace ThinCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem cutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x ∈ K, ∀ᶠ t in 𝓝 x, a t = 1) ∧
      (∀ x ∉ U, ∀ᶠ t in 𝓝 x, a t = 0) := by
  obtain ⟨V,hV,kv,vu⟩ := exists_compact_between hK hU h
  obtain ⟨a,ha,hb,hc⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E) (n := ⊤) hK.isClosed kv
  refine ⟨a,a.contMDiff.contDiff,HasCompactSupport.of_support_subset_isCompact hV
    (fun x hx => by by_contra hn; exact hx (hb x hn)),?_,?_,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hc x).1]
    exact (hc x).2
  · exact fun x hx => ha.filter_mono (nhds_le_nhdsSet hx)
  · intro x hx
    filter_upwards [hV.isClosed.isOpen_compl.mem_nhds (show x ∈ Vᶜ from mt (@vu x) hx)] with t ht
    exact hb t ht

theorem small_map :
    ∃ B : ℝ≥0, ∀ δ : ℝ, 0 < δ → ∃ h : E → E,
      ContDiff ℝ ∞ h ∧ LipschitzWith B h ∧ (∀ x, ‖h x‖ ≤ δ) ∧
      (h =ᶠ[𝓝 0] id) := by
  obtain ⟨a,ha,hc,bd,one,_⟩ := cutoff (isCompact_singleton (x := (0 : E))) isOpen_univ
    (subset_univ _)
  let H : E → E := fun x => a x • x
  have sm : ContDiff ℝ ∞ H := ha.smul contDiff_id
  have com : HasCompactSupport H := hc.smul_right (f' := id)
  obtain ⟨B,hB⟩ := sm.lipschitzWith_of_hasCompactSupport com (by simp)
  obtain ⟨M,hM⟩ := com.exists_bound_of_continuous sm.continuous
  have pos : 0 < M+1 := by linarith [hM 0,norm_nonneg (H 0)]
  refine ⟨B,fun δ hd => ?_⟩
  let r := δ/(M+1)
  have hr : 0 < r := div_pos hd pos
  let h : E → E := fun x => r • H (r⁻¹ • x)
  refine ⟨h, contDiff_const.smul (sm.comp (contDiff_const.smul contDiff_id)),?_,?_,?_⟩
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    unfold h
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
    calc
      _ ≤ r * ((B : ℝ) * dist (r⁻¹ • x) (r⁻¹ • y)) :=
        mul_le_mul_of_nonneg_left (hB.dist_le_mul _ _) hr.le
      _ = _ := by
        rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
        field_simp
  · intro x
    unfold h
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    calc
      _ ≤ r * (M+1) := mul_le_mul_of_nonneg_left (by linarith [hM (r⁻¹ • x)]) hr.le
      _ = δ := div_mul_cancel₀ _ pos.ne'
  · have ht : Tendsto (fun x : E => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
      have cv : Continuous (fun x : E => r⁻¹ • x) := by fun_prop
      simpa only [smul_zero] using cv.tendsto 0
    filter_upwards [ht.eventually (one 0 (mem_singleton _))] with x hx
    change r • a (r⁻¹ • x) • (r⁻¹ • x) = x
    rw [hx,one_smul,smul_inv_smul₀ hr.ne']

omit [FiniteDimensional ℝ E] in
theorem cut_lip {v : E → E} {a : E → ℝ} {L C : ℝ≥0} {δ : ℝ}
    (hv : LipschitzWith L v) (ha : LipschitzWith C a)
    (bv : ∀ x, ‖v x‖ ≤ δ) (ba : ∀ x, ‖a x‖ ≤ 1) (small : C * δ ≤ 1) :
    LipschitzWith (L + 1) (fun x => a x • v x) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  calc
    _ ≤ dist (a x • v x) (a x • v y) + dist (a x • v y) (a y • v y) := dist_triangle _ _ _
    _ ≤ 1 * (L * dist x y) + (C * dist x y) * δ := by
      apply add_le_add
      · exact (dist_smul_le _ _ _).trans (mul_le_mul (ba x) (hv.dist_le_mul _ _) dist_nonneg zero_le_one)
      · apply (dist_pair_smul _ _ _).trans
        rw [dist_zero_right]
        exact mul_le_mul (ha.dist_le_mul _ _) (bv y) (norm_nonneg _) (by positivity)
    _ ≤ ↑(L+1 : ℝ≥0) * dist x y := by
      rw [NNReal.coe_add,NNReal.coe_one]
      linarith [mul_le_mul_of_nonneg_right small (dist_nonneg (x := x) (y := y))]

/-- Uniform Lipschitz constant independent of the open support and displacement. -/
theorem localize {K : Set E} (hK : IsCompact K) {r : E → E} (hr : ContDiff ℝ ∞ r)
    (fix : ∀ x ∈ K, r x = x) :
    ∃ B : ℝ≥0, ∀ (U : Set E), IsOpen U → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∃ G : E → E, ContDiff ℝ ∞ G ∧ LipschitzWith B G ∧
      (∀ x, dist (G x) x < ε) ∧ (∀ x ∈ K, G =ᶠ[𝓝 x] r) ∧
      (∀ x ∉ U, G =ᶠ[𝓝 x] id) := by
  obtain ⟨b,hb,cb,_,one,_⟩ := cutoff hK isOpen_univ (subset_univ _)
  let D : E → E := fun x => b x • (r x - x)
  have sm : ContDiff ℝ ∞ D := hb.smul (hr.sub contDiff_id)
  have hc : HasCompactSupport D := cb.smul_right (f' := fun x => r x - x)
  obtain ⟨A,hA⟩ := sm.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨L,hl⟩ := small_map (E := E)
  refine ⟨(L*A+1)+1,fun U hU ku ε he => ?_⟩
  obtain ⟨a,ha,ca,ba,ok,off⟩ := cutoff hK hU ku
  obtain ⟨C,hC⟩ := ha.lipschitzWith_of_hasCompactSupport ca (by simp)
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (lt_min he zero_lt_one) ((C : ℝ)+1)
  have sd : (C : ℝ) * δ ≤ 1 := by linarith [(lt_min_iff.mp hsmall).2]
  have ed : δ < ε := by linarith [(lt_min_iff.mp hsmall).1,mul_nonneg C.coe_nonneg hδ.le]
  obtain ⟨h,dh,lh,bh,eq⟩ := hl δ hδ
  have li : LipschitzWith 1 (id : E → E) :=
    lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by simp
  have la := cut_lip (lh.comp hA) hC (fun x => bh (D x)) ba sd
  refine ⟨fun x => a x • h (D x) + x, (ha.smul (dh.comp sm)).add contDiff_id,
     la.add li, ?_, ?_, ?_⟩
  · intro x
    rw [dist_add_self_left,norm_smul]
    exact lt_of_le_of_lt (mul_le_mul (ba x) (bh (D x)) (norm_nonneg _) zero_le_one)
      (by rw [one_mul]; exact ed)
  · intro x hx
    have z : D x = 0 := by simp [D,fix x hx]
    have tt : Tendsto D (𝓝 x) (𝓝 0) := z ▸ sm.continuous.tendsto x
    filter_upwards [ok x hx,one x hx,tt.eventually eq] with y ay by1 hy
    rw [ay,one_smul,hy,id_eq]
    simp [D,by1]
  · intro x hx
    filter_upwards [off x hx] with y hy
    change a y • h (D y) + y = y
    rw [hy,zero_smul,zero_add]

end ThinCollapse
end

-- RankCost
section
open Filter Metric Set
open scoped Topology ContDiff NNReal
namespace ThinCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : ℕ} {F G : E → E} {x : E}

/-- The differential contains no frame of length q in its image. -/
def Low (q : ℕ) (F : E → E) (x : E) : Prop :=
  ∀ v : Fin q → E, ¬LinearIndependent ℝ (fun i => fderiv ℝ F x (v i))

theorem low_iff {G : E → E} (e : F =ᶠ[𝓝 x] G) :
    Low q F x ↔ Low q G x := by
  unfold Low
  rw [e.fderiv_eq]

theorem low_comp_left (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (h : Low q F (G x)) : Low q (F ∘ G) x := by
  unfold Low
  rw [fderiv_comp x (hF _) (hG _)]
  exact fun v => h (fun i => fderiv ℝ G x (v i))

theorem low_comp_right (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (h : Low q G x) : Low q (F ∘ G) x := by
  unfold Low
  rw [fderiv_comp x (hF _) (hG _)]
  exact fun v hv => h v (LinearIndependent.of_comp (fderiv ℝ F (G x)).toLinearMap hv)

theorem low_factor {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (dim : Module.finrank ℝ D < q)
    {a : E → D} {b : D → E} (e : F =ᶠ[𝓝 x] (b ∘ a))
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b (a x)) : Low q F x := by
  rw [low_iff e]
  unfold Low
  rw [fderiv_comp x hb ha]
  intro v hv
  have ind : LinearIndependent ℝ (fun i => fderiv ℝ a x (v i)) :=
    LinearIndependent.of_comp (fderiv ℝ b (a x)).toLinearMap hv
  have le := ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at le
  exact dim.not_ge le

theorem Low.zero {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (h : Low q F x) (a : E [⋀^Fin q]→L[ℝ] D) :
    a.compContinuousLinearMap (fderiv ℝ F x) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact a.toAlternatingMap.map_linearDependent _ (h v)

/-- A price need only be nonnegative on the open sets used for a cover. -/
def Paid (q : ℕ) (F : E → E) (l : List (Set E × ℝ)) : Prop :=
  (∀ t ∈ l, IsOpen t.1 ∧ 0 ≤ t.2) ∧
  ∀ x, (F =ᶠ[𝓝 x] id) ∨ ∃ t ∈ l, x ∈ t.1 ∧ ‖fderiv ℝ F x‖^q + 1 ≤ t.2

def total (p : Set E → ℝ) (l : List (Set E × ℝ)) : ℝ :=
  (l.map fun t => t.2 * p t.1).sum

theorem Paid.precompose {l : List (Set E × ℝ)} {U : Set E}
    (h : Paid q F l) (ho : IsOpen U) (off : ∀ x ∉ U, G =ᶠ[𝓝 x] id)
    (sm : Differentiable ℝ (F ∘ G)) {B : ℝ≥0} (lip : LipschitzWith B (F ∘ G)) :
    Paid q (F ∘ G) ((U,(B:ℝ)^q + 1)::l) := by
  refine ⟨?_,fun x => ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|hm
    · exact ⟨ho,add_nonneg (pow_nonneg B.coe_nonneg _) zero_le_one⟩
    · exact h.1 _ hm
  · by_cases hx : x ∈ U
    · exact Or.inr ⟨_,List.mem_cons_self,hx,
        add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) ((sm x).hasFDerivAt.le_of_lipschitz lip) _) 1⟩
    have eq : (F ∘ G) =ᶠ[𝓝 x] F := (off _ hx).fun_comp F
    rcases h.2 x with fixed|⟨t,ht,hx',bd⟩
    · exact Or.inl (eq.trans fixed)
    · refine Or.inr ⟨t,List.mem_cons_of_mem _ ht,hx',?_⟩
      rw [eq.fderiv_eq]
      exact bd

end ThinCollapse
end

-- CountableCover
section
open Filter Metric Set
open scoped Topology ContDiff NNReal
namespace ThinCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Patch (p : Set E → ℝ) (q : ℕ) (K : Set E) : Prop where
  compact : IsCompact K
  small : ∀ ε : ℝ, 0 < ε → ∃ U, IsOpen U ∧ K ⊆ U ∧ p U < ε
  retract : ∃ r : E → E, ContDiff ℝ ∞ r ∧ (∀ x ∈ K, r x = x) ∧
    K ⊆ interior {x | Low q r x}

/-- The compact set saved at each step may contain interior around many patches. -/
structure Stage (p : Set E → ℝ) (q : ℕ) (ε δ : ℝ) where
  F : E → E
  smooth : ContDiff ℝ ∞ F
  b : ℝ≥0
  lip : LipschitzWith b F
  J : Set E
  comp : IsCompact J
  safe : J ⊆ interior {x | Low q F x}
  l : List (Set E × ℝ)
  paid : Paid q F l
  cost : total p l < ε
  d : ℝ
  slack : d < δ
  move : ∀ x, dist (F x) x ≤ d

namespace Stage
variable {p : Set E → ℝ} {q : ℕ} {ε δ : ℝ}

def start (p : Set E → ℝ) (q : ℕ) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    Stage p q ε δ where
  F := id
  smooth := contDiff_id
  b := 1
  lip := lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by simp
  J := ∅
  comp := isCompact_empty
  safe := empty_subset _
  l := []
  paid := ⟨by simp,fun _ => Or.inl (Filter.EventuallyEq.rfl)⟩
  cost := by simpa [total] using he
  d := 0
  slack := hd
  move := fun _ => by simp

theorem protected_region (s : Stage p q ε δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ G : E → E, ContDiff ℝ ∞ G →
      (∀ x, dist (G x) x < ρ) →
      s.J ⊆ interior {x | Low q (s.F ∘ G) x} := by
  obtain ⟨ρ,pos,hh⟩ := s.comp.exists_cthickening_subset_open isOpen_interior s.safe
  refine ⟨ρ,pos,fun G cg close x hx => ?_⟩
  have loc := hh (mem_cthickening_of_dist_le (G x) x ρ s.J hx (close x).le)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [cg.continuous.continuousAt (isOpen_interior.mem_nhds loc)] with y hy
  exact low_comp_left (s.smooth.differentiable (by simp))
    (cg.differentiable (by simp)) (interior_subset hy)

variable [FiniteDimensional ℝ E]

theorem advance (s : Stage p q ε δ) {K : Set E} (h : Patch p q K) :
    ∃ t : Stage p q ε δ, s.J ∪ K ⊆ interior t.J := by
  obtain ⟨ρ,pos,keep⟩ := s.protected_region
  obtain ⟨r,dr,fix,rank⟩ := h.retract
  obtain ⟨B,gb⟩ := localize h.compact dr fix
  let L := s.b * B
  obtain ⟨η,hη,hcost⟩ := exists_pos_mul_lt (sub_pos.mpr s.cost) ((L:ℝ)^q+1)
  obtain ⟨U,ou,ku,hu⟩ := h.small η hη
  obtain ⟨a,ha,hm⟩ := exists_pos_mul_lt (sub_pos.mpr s.slack) (s.b : ℝ)
  obtain ⟨G,cg,lg,near,nearK,off⟩ := gb U ou ku (min ρ a) (lt_min pos ha)
  have safe := keep G cg (fun x => (lt_min_iff.mp (near x)).1)
  have act : K ⊆ interior {x | Low q (s.F ∘ G) x} := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(nearK x hx).eventually_nhds,
      mem_interior_iff_mem_nhds.mp (rank hx)] with y he hy
    exact low_comp_right (s.smooth.differentiable (by simp))
      (cg.differentiable (by simp)) ((low_iff he).mpr hy)
  obtain ⟨M,cm,inside,shield⟩ := exists_compact_between (s.comp.union h.compact)
    isOpen_interior (union_subset safe act)
  have smooth := s.smooth.comp cg
  have lip : LipschitzWith L (s.F ∘ G) := s.lip.comp lg
  have bill := s.paid.precompose ou off (smooth.differentiable (by simp)) lip
  refine ⟨⟨_,smooth,L,lip,M,cm,shield,_,bill,?_,(s.b:ℝ)*a+s.d,by linarith,?_⟩,inside⟩
  · change ((L:ℝ)^q+1) * p U + total p s.l < ε
    linarith [mul_le_mul_of_nonneg_left hu.le (add_nonneg (pow_nonneg L.coe_nonneg q) zero_le_one)]
  · intro x
    calc
      _ ≤ dist (s.F (G x)) (s.F x) + dist (s.F x) x := dist_triangle _ _ _
      _ ≤ _ := add_le_add ((s.lip.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (lt_min_iff.mp (near x)).2.le s.b.coe_nonneg)) (s.move x)

end Stage

theorem collapse [FiniteDimensional ℝ E] {p : Set E → ℝ} {q : ℕ}
    {S : Set E} (hs : IsCompact S) (K : ℕ → Set E) (cover : S ⊆ ⋃ i, K i)
    (patch : ∀ i, Patch p q (K i)) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ x, dist (F x) x < δ) ∧
      S ⊆ interior {x | Low q F x} ∧
      ∃ l : List (Set E × ℝ), Paid q F l ∧ total p l < ε := by
  classical
  choose step hn using fun i (s : Stage p q ε δ) => Stage.advance s (patch i)
  let s : ℕ → Stage p q ε δ :=
    Nat.rec (Stage.start p q ε δ he hd) (fun i u => step i u)
  have grow (i : ℕ) : (s i).J ∪ K i ⊆ interior (s (i+1)).J := hn i (s i)
  let V (i : ℕ) := interior (s i).J
  have mono : Monotone V := monotone_nat_of_le_succ fun i x hx =>
    grow i (Or.inl (interior_subset hx))
  have U : S ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨i+1,grow i (Or.inr hi)⟩
  obtain ⟨i,hit⟩ := hs.elim_directed_cover V (fun _ => isOpen_interior) U mono.directed_le
  exact ⟨(s i).F,(s i).smooth,fun x => lt_of_le_of_lt ((s i).move x) (s i).slack,
    hit.trans (interior_subset.trans (s i).safe),(s i).l,(s i).paid,(s i).cost⟩

end ThinCollapse
end

-- PullEstimate
section
open Filter Metric Set MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
namespace ThinCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {q : ℕ} {F : E → E}

noncomputable def pull (F : E → E) (a : E → E [⋀^Fin q]→L[ℝ] D) (x : E) :=
  (a (F x)).compContinuousLinearMap (fderiv ℝ F x)

theorem pull_cont {a : E → E [⋀^Fin q]→L[ℝ] D} (ha : Continuous a)
    (hF : ContDiff ℝ ∞ F) : Continuous (pull F a) := by
  have lin : Continuous (fun x =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ F x) :
        (E [⋀^Fin q]→L[ℝ] D) →L[ℝ] (E [⋀^Fin q]→L[ℝ] D))) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp
      (hF.continuous_fderiv (by simp))
  exact lin.clm_apply (ha.comp hF.continuous)

theorem pull_identity (a : E → E [⋀^Fin q]→L[ℝ] D) {x : E} (h : F =ᶠ[𝓝 x] id) :
    pull F a x = a x := by
  unfold pull
  rw [h.fderiv_eq,h.self_of_nhds,fderiv_id]
  ext v
  rfl

noncomputable def density : List (Set E × ℝ) → E → ℝ
  | [] => fun _ => 0
  | t :: l => fun x => t.1.indicator (fun _ => t.2) x + density l x

omit [NormedSpace ℝ E] in
theorem density_bound (l : List (Set E × ℝ)) (hl : ∀ t ∈ l, IsOpen t.1 ∧ 0 ≤ t.2)
    (x : E) : 0 ≤ density l x ∧ ∀ t ∈ l, x ∈ t.1 → t.2 ≤ density l x := by
  induction l with
  | nil => simp [density]
  | cons t l ih =>
    have h := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    have tn := (hl t List.mem_cons_self).2
    have b : 0 ≤ t.1.indicator (fun _ => t.2) x := indicator_nonneg (fun _ _ => tn) _
    rw [density]
    refine ⟨add_nonneg b h.1,?_⟩
    intro u hu hx
    rcases List.mem_cons.mp hu with rfl|hh
    · simp only [indicator_of_mem hx]
      exact le_add_of_nonneg_right h.1
    · exact le_trans (h.2 _ hh hx) (le_add_of_nonneg_left b)

theorem Paid.pointwise {l : List (Set E × ℝ)} (hl : Paid q F l)
    {a : E → E [⋀^Fin q]→L[ℝ] D} {M : ℝ} (ha : ∀ x, ‖a x‖ ≤ M) (x : E) :
    ‖pull F a x - a x‖ ≤ M * density l x := by
  have pos := le_trans (norm_nonneg _) (ha x)
  have h := density_bound _ hl.1 x
  rcases hl.2 x with e|⟨t,ht,mem,bd⟩
  · rw [pull_identity a e,sub_self,norm_zero]
    exact mul_nonneg pos h.1
  · have est := (a (F x)).norm_compContinuousLinearMap_le (fderiv ℝ F x)
    rw [Fintype.card_fin] at est
    calc
      _ ≤ ‖pull F a x‖ + ‖a x‖ := norm_sub_le _ _
      _ ≤ M * ‖fderiv ℝ F x‖^q + M :=
        add_le_add (est.trans (mul_le_mul_of_nonneg_right (ha _) (by positivity))) (ha x)
      _ = M * (‖fderiv ℝ F x‖^q + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bd.trans (h.2 t ht mem)) pos

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]

omit [NormedSpace ℝ E] in
theorem density_integral (l : List (Set E × ℝ)) (hl : ∀ t ∈ l, IsOpen t.1 ∧ 0 ≤ t.2) :
    Integrable (density l) μ ∧ (∫ x, density l x ∂μ) = total μ.real l := by
  induction l with
  | nil => simp [density,total]
  | cons t l ih =>
    have h := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    have ms := (hl t List.mem_cons_self).1.measurableSet
    have hit := (integrable_const (μ := μ) t.2).indicator ms
    refine ⟨hit.add h.1, ?_⟩
    simp only [density,integral_add hit h.1,integral_indicator_const _ ms, h.2,
      smul_eq_mul,total,List.map_cons,List.sum_cons]
    ring

theorem approx [FiniteDimensional ℝ E] [μ.OuterRegular]
    {S : Set E} (hs : IsCompact S) (K : ℕ → Set E)
    (cover : S ⊆ ⋃ i, K i) (hK : ∀ i, IsCompact (K i)) (null : ∀ i, μ (K i) = 0)
    (patches : ∀ i, ∃ r : E → E, ContDiff ℝ ∞ r ∧ (∀ x ∈ K i, r x = x) ∧
      K i ⊆ interior {x | Low q r x})
    {a : E → E [⋀^Fin q]→L[ℝ] D} (ha : Continuous a) {M : ℝ} (bd : ∀ x, ‖a x‖ ≤ M)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ x, dist (F x) x < δ) ∧
      S ⊆ interior {x | Low q F x} ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, pull F a y = 0) ∧
      Integrable (fun x => ‖pull F a x - a x‖) μ ∧
      (∫ x, ‖pull F a x - a x‖ ∂μ) < ε := by
  have c (i : ℕ) : Patch μ.real q (K i) := by
    refine ⟨hK i,?_,patches i⟩
    intro b hb
    obtain ⟨U,sub,ou,lt⟩ := (K i).exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal b)
      (by rw [null i]; exact ENNReal.ofReal_pos.mpr hb)
    refine ⟨U,ou,sub,?_⟩
    have l := (ENNReal.toReal_lt_toReal (measure_ne_top μ U) ENNReal.ofReal_ne_top).mpr lt
    rwa [ENNReal.toReal_ofReal hb.le] at l
  obtain ⟨t,pt,tiny⟩ := exists_pos_mul_lt he M
  obtain ⟨F,sm,near,low,l,paid,cost⟩ := collapse hs K cover c t δ pt hd
  have bound := paid.pointwise bd
  have d := density_integral μ l paid.1
  have e := d.1.const_mul M
  have cv := ((pull_cont ha sm).sub ha).norm
  have im : Integrable (fun x => ‖pull F a x-a x‖) μ :=
    e.mono' cv.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [norm_norm]; exact bound x)
  refine ⟨F,sm,near,low,?_,im,?_⟩
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (low hx)] with y hy
    exact Low.zero hy (a (F y))
  · have mp : 0 ≤ M := (norm_nonneg _).trans (bd 0)
    apply lt_of_le_of_lt (integral_mono im e bound)
    rw [integral_const_mul,d.2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left cost.le mp) tiny

end ThinCollapse
end

-- ThinGraphs
section
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology
namespace ThinCollapse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {q : ℕ}

def SmoothNear (f : E → D) (x : E) : Prop :=
  ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z

def Thin (q : ℕ) (S : Set E) : Prop :=
  ∃ r : ℕ → E → E, ∀ x ∈ S, ∃ n, r n x = x ∧
     ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (r n) z ∧ Low q (r n) z

theorem Thin.subset {S T : Set E} (h : Thin q T) (ht : S ⊆ T) : Thin q S := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun x hx => hr x (ht hx)⟩

theorem Thin.empty (q : ℕ) : Thin q (∅ : Set E) :=
  ⟨fun _ => id, fun _ h => h.elim⟩

theorem Thin.union {S T : Set E} (h : Thin q S) (g : Thin q T) : Thin q (S ∪ T) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := g
  refine ⟨fun n => if n.unpair.1 = 0 then f n.unpair.2 else g n.unpair.2, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i,hi⟩ := hf x hx
    exact ⟨Nat.pair 0 i,by simpa only [Nat.unpair_pair,if_true] using hi⟩
  · obtain ⟨i,hi⟩ := hg x hx
    exact ⟨Nat.pair 1 i,by simpa only [Nat.unpair_pair,one_ne_zero,if_false] using hi⟩

theorem Thin.countable {I : Type*} [Countable I] {V : I → Set E} {S : Set E}
    (cov : ∀ x ∈ S, ∃ i, x ∈ V i) (h : ∀ i, Thin q (V i)) : Thin q S := by
  cases isEmpty_or_nonempty I with
  | inl hI =>
    apply (Thin.empty q).subset
    intro x hx
    obtain ⟨i,_⟩ := cov x hx
    exact isEmptyElim i
  | inr hI =>
    obtain ⟨e,he⟩ := exists_surjective_nat I
    choose f hf using h
    refine ⟨fun n => f (e n.unpair.1) n.unpair.2,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := cov x hx
    obtain ⟨j,rfl⟩ := he i
    obtain ⟨k,hk⟩ := hf _ x hi
    exact ⟨Nat.pair j k,by simpa only [Nat.unpair_pair] using hk⟩

theorem Thin.low_dim [FiniteDimensional ℝ E] (S : Set E) (h : Module.finrank ℝ E < q) :
    Thin q S := by
  refine ⟨fun _ => id,fun x _ => ⟨0,rfl,Eventually.of_forall fun z => ?_⟩⟩
  refine ⟨contDiffAt_id,?_⟩
  exact low_factor h (a := id) (b := id) Filter.EventuallyEq.rfl
    (differentiableAt_id) (differentiableAt_id)

theorem Thin.graph {T : Set D} {S : Set E} (h : Thin q T)
    {a : E → D} {b : D → E} (map : ∀ x ∈ S, a x ∈ T)
    (fix : ∀ x ∈ S, b (a x) = x)
    (ha : ∀ x ∈ S, SmoothNear a x) (hb : ∀ x ∈ S, SmoothNear b (a x)) : Thin q S := by
  obtain ⟨r,hr⟩ := h
  refine ⟨fun n => b ∘ r n ∘ a,fun x hx => ?_⟩
  obtain ⟨n,hn,hg⟩ := hr _ (map _ hx)
  refine ⟨n,by simp only [Function.comp_apply,hn,fix x hx],?_⟩
  have ca := (ha _ hx).self_of_nhds.continuousAt
  have tr : Tendsto (r n ∘ a) (𝓝 x) (𝓝 (a x)) := by
    have tr := hg.self_of_nhds.1.continuousAt.comp ca
    simpa only [ContinuousAt, Function.comp_apply,hn] using tr
  filter_upwards [ha _ hx,ca.eventually hg,tr.eventually (hb _ hx)] with z da dh db
  refine ⟨db.comp z (dh.1.comp z da),?_⟩
  have d₁ := da.differentiableAt (by simp)
  have d₂ := dh.1.differentiableAt (by simp)
  have d₃ := db.differentiableAt (by simp)
  unfold Low
  rw [fderiv_comp z d₃ (d₂.comp z d₁), fderiv_comp z d₂ d₁]
  intro v hv
  exact dh.2 (fun i => fderiv ℝ a z (v i))
    (LinearIndependent.of_comp (fderiv ℝ b ((r n ∘ a) z)).toLinearMap hv)

theorem open_exhaustion [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U) :
    IsSigmaCompact U := by
  let _ : LocallyCompactSpace U := ho.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

variable [FiniteDimensional ℝ E]

theorem extend_low {K : Set E} (c : IsCompact K) (r : E → E) (fix : ∀ x ∈ K, r x = x)
    (thin : K ⊆ interior {x | ContDiffAt ℝ ∞ r x ∧ Low q r x}) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ x ∈ K, F x = x) ∧
      K ⊆ interior {x | Low q F x} := by
  obtain ⟨a,ha,_,_,one,off⟩ := cutoff c isOpen_interior thin
  let F : E → E := fun x => a x • r x
  have eq (x : E) (hx : x ∈ K) : F =ᶠ[𝓝 x] r := by
    filter_upwards [one x hx] with z he
    simp only [F,he,one_smul]
  refine ⟨F,?_,fun x hx => (eq x hx).self_of_nhds.trans (fix x hx),?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ interior {z | ContDiffAt ℝ ∞ r z ∧ Low q r z}
    · exact ha.contDiffAt.smul (interior_subset h).1
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [off x h] with y e
      simp only [F,e,zero_smul]
  · intro x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(eq x hx).eventually_nhds,
      mem_interior_iff_mem_nhds.mp (thin hx)] with z hz hr
    exact (low_iff hz).mpr hr.2

theorem Thin.compact_patches {S : Set E} (h : Thin q S) (c : IsCompact S) :
    ∃ K : ℕ → Set E, S ⊆ ⋃ i, K i ∧ (∀ i, K i ⊆ S) ∧ (∀ i, IsCompact (K i)) ∧
      ∀ i, ∃ r : E → E, ContDiff ℝ ∞ r ∧ (∀ x ∈ K i, r x = x) ∧
        K i ⊆ interior {x | Low q r x} := by
  obtain ⟨r,hr⟩ := h
  let U (i : ℕ) := interior {z | ContDiffAt ℝ ∞ (r i) z ∧ Low q (r i) z}
  choose V cV eV using fun i => (show IsSigmaCompact (U i) from open_exhaustion isOpen_interior)
  have sub (i j : ℕ) : V i j ⊆ U i := by
    rw [← eV]
    exact subset_iUnion _ j
  let P (i j : ℕ) := {x | x ∈ V i j ∧ r i x = x}
  have cp (i j : ℕ) : IsCompact (P i j) := by
    have con : ContinuousOn (r i) (V i j) :=
      fun _ hx => (interior_subset (sub _ _ hx)).1.continuousAt.continuousWithinAt
    exact (cV i j).of_isClosed_subset ((cV i j).isClosed.isClosed_eq con continuousOn_id)
      fun _ hx => hx.1
  let K (n : ℕ) := P n.unpair.1 n.unpair.2 ∩ S
  have comp (n : ℕ) : IsCompact (K n) := (cp _ _).inter_right c.isClosed
  refine ⟨K,?_,fun _ => inter_subset_right,comp,fun n => ?_⟩
  · intro x hx
    obtain ⟨i,e,near⟩ := hr x hx
    have h : x ∈ U i := mem_interior_iff_mem_nhds.mpr near
    rw [← eV] at h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨Nat.pair i j,?_⟩
    simp only [K,Nat.unpair_pair]
    exact ⟨⟨hj,e⟩,hx⟩
  · exact extend_low (comp n) (r n.unpair.1) (fun x hx => hx.1.2)
      (fun x hx => sub _ n.unpair.2 hx.1.1)

theorem Thin.approx [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] [μ.OuterRegular] {S : Set E} (thin : Thin q S)
    (hs : IsCompact S) (null : μ S = 0)
    {a : E → E [⋀^Fin q]→L[ℝ] D} (ha : Continuous a) {M : ℝ}
    (bd : ∀ x, ‖a x‖ ≤ M) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ x, dist (F x) x < δ) ∧
      S ⊆ interior {x | Low q F x} ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, pull F a y = 0) ∧
      Integrable (fun x => ‖pull F a x - a x‖) μ ∧
      (∫ x, ‖pull F a x - a x‖ ∂μ) < ε := by
  obtain ⟨K,cov,sub,compact,localL⟩ := thin.compact_patches hs
  exact ThinCollapse.approx μ hs K cov compact (fun i => measure_mono_null (sub i) null)
    localL ha bd ε δ he hd

end ThinCollapse
end

-- ImplicitSection
section
open MvPolynomial Set Filter
open scoped Topology ContDiff
open ThinCollapse BranchControl
noncomputable section
namespace ProjectionDrop
variable {n k : ℕ}

namespace Partials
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

end Partials

theorem locally_thin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {q : ℕ} {S : Set E}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, Thin q (S ∩ U)) : Thin q S := by
  choose U hu ht using h
  obtain ⟨a,c,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  let := c.to_subtype
  refine Thin.countable (I := a) (V := fun i => S ∩ U i.val i.val.property) ?_
    (fun i => ht _ _)
  intro x hx
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hcov hx)
  exact ⟨⟨z,hz⟩, hx,h⟩

def drop (i : Fin (n+1)) : Base (n+1) →L[ℂ] Base n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)

def paste (i : Fin (n+1)) : (Base n × ℂ) →L[ℂ] Base (n+1) :=
  ContinuousLinearMap.pi <| Fin.insertNth (α := fun _ => (Base n × ℂ) →L[ℂ] ℂ) i
    (ContinuousLinearMap.snd ℂ (Base n) ℂ)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Base n) ℂ))

theorem paste_same (i : Fin (n+1)) (v : Base n × ℂ) : paste i v i = v.2 := by
  simp [paste]

theorem paste_other (i : Fin (n+1)) (v : Base n × ℂ) (j : Fin n) :
    paste i v (i.succAbove j) = v.1 j := by
  simp [paste]

theorem paste_drop (i : Fin (n+1)) (z : Base (n+1)) : paste i (drop i z, z i) = z := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => exact paste_same _ _
  | p j => exact paste_other _ _ _

theorem paste_unit (i : Fin (n+1)) (t : ℂ) :
    paste i (0,t) = t • Pi.single i (1 : ℂ) := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => simp [paste_same]
  | p j => simp [paste_other,i.succAbove_ne j]

theorem implicit_section (p : Pol (n+1)) (i : Fin (n+1)) (z : Base (n+1))
    (hz : eval z p = 0) (reg : eval z (pderiv i p) ≠ 0) :
    ∃ b : Base n → Base (n+1), ContDiffAt ℂ ω b (drop i z) ∧
      (∀ᶠ v in 𝓝 z, eval v p = 0 → b (drop i v) = v) := by
  let F := (fun x => eval x p) ∘ paste i
  let u := (drop i z,z i)
  have ep : paste i u = z := paste_drop _ _
  have cur : F u = 0 := by simp only [F,Function.comp_apply,ep,hz]
  have dn : (ω : ℕ∞ω) ≠ 0 := by simp
  have cd : ContDiffAt ℂ ω F u := ((cont_eval p).comp (paste i).contDiff).contDiffAt
  obtain ⟨D,dD,hD⟩ := Partials.strict_poly p z
  have der : fderiv ℂ F u = D ∘L paste i := by
    have d₁ : HasFDerivAt (fun x => eval x p) D (paste i u) := by
      rw [ep]; exact dD.hasFDerivAt
    exact (d₁.comp u (paste i).hasFDerivAt).fderiv
  have inv : (fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ (Base n) ℂ).IsInvertible := by
    have eq : fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ (Base n) ℂ =
        ContinuousLinearMap.toSpanSingleton ℂ (eval z (pderiv i p)) := by
      apply ContinuousLinearMap.ext
      intro t
      rw [der]
      change D (paste i (0,t)) = t • _
      rw [paste_unit,map_smul,hD]
    rw [eq]
    exact simple_inverse reg
  let b := cd.implicitFunction dn inv
  refine ⟨fun x => paste i (x,b x),
    (paste i).contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk
      (cd.contDiffAt_implicitFunction dn inv)),?_⟩
  have c : Continuous (fun x => (drop i x,x i)) :=
    (drop i).continuous.prodMk (continuous_apply i)
  filter_upwards [(c.tendsto z).eventually
    (cd.eventually_apply_eq_iff_implicitFunction dn inv)] with v hv
  intro h
  have h₁ : b (drop i v) = v i :=
    hv.mp (by rw [cur]; simpa only [F,Function.comp_apply,paste_drop] using h)
  rw [h₁,paste_drop]

theorem real_near {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] {f : E → D} {x : E}
    (h : ContDiffAt ℂ ω f x) : SmoothNear f x := by
  filter_upwards [h.eventually (by simp)] with v hv
  exact (hv.restrict_scalars ℝ).of_le (by simp)

end ProjectionDrop
end
end

-- CoordinateDrop
section
open MvPolynomial Set Filter ThinCollapse BranchControl
open scoped Topology ContDiff
noncomputable section
namespace ProjectionDrop
variable {n k : ℕ}

def select (e : Fin k → Fin n) : Base n →L[ℂ] Base k :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)

/-- Each ordered selection of k distinct coordinates satisfies a polynomial relation. -/
def Dependent (k : ℕ) (S : Set (Base n)) : Prop :=
  ∀ e : Fin k → Fin n, Function.Injective e →
    ∃ p : Pol k, p ≠ 0 ∧ ∀ z ∈ S, eval (select e z) p = 0

theorem Dependent.drop_point {S : Set (Base (n+1))} (h : Dependent k S) (i : Fin (n+1)) :
    Dependent k (drop i '' S) := by
  intro e he
  obtain ⟨p,hp,hv⟩ := h (i.succAbove ∘ e) (Fin.succAbove_right_injective.comp he)
  refine ⟨p,hp,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hv z hz

theorem Dependent.polynomial {S : Set (Base n)} (h : Dependent k S) (kn : k ≤ n) :
    ∃ p : Pol n, p ≠ 0 ∧ ∀ z ∈ S, eval z p = 0 := by
  obtain ⟨p,hp,hv⟩ := h (Fin.castLE kn) (Fin.castLE_injective kn)
  refine ⟨rename (Fin.castLE kn) p,?_,fun z hz => ?_⟩
  · intro eq
    exact hp (rename_injective _ (Fin.castLE_injective kn) (eq.trans (map_zero _).symm))
  · rw [eval_rename]
    exact hv z hz

theorem thin_low (S : Set (Base n)) (s : n < k) : Thin (2*k) S := by
  apply Thin.low_dim
  simp only [Base, Module.finrank_pi_fintype,Complex.finrank_real_complex,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem thin_constant {p : Pol n} {S : Set (Base n)} {q : ℕ}
    (hp : p ≠ 0) (hc : p = C (coeff 0 p)) (hz : ∀ z ∈ S, eval z p = 0) : Thin q S := by
  apply (Thin.empty q).subset
  intro z h
  have e := hz z h
  rw [hc,eval_C] at e
  exact (hp (hc.trans (by rw [e,map_zero]))).elim

theorem thin_zero {S : Set (Base (n+1))} {q : ℕ}
    (hd : ∀ i, Thin q (drop i '' S))
    (p : Pol (n+1)) (hp : p ≠ 0) (hz : ∀ z ∈ S, eval z p = 0) : Thin q S := by
  by_cases hc : p = C (coeff 0 p)
  · exact thin_constant hp hc hz
  obtain ⟨i,hi⟩ := Partials.some_deriv p hc
  let A := {z ∈ S | eval z (pderiv i p) = 0}
  have thinA : Thin q A := thin_zero
    (fun j => (hd j).subset (image_mono fun _ hx => hx.1))
    (pderiv i p) hi (fun _ hx => hx.2)
  suffices Thin q (S \ A) from (thinA.union this).subset (by grind)
  apply locally_thin
  intro x hx
  have reg : eval x (pderiv i p) ≠ 0 := fun he => hx.2 ⟨hx.1,he⟩
  obtain ⟨b,cb,eq⟩ := implicit_section p i x (hz x hx.1) reg
  have near : ∀ᶠ z in 𝓝 x, (eval z p = 0 → b (drop i z) = z) ∧
      SmoothNear b (drop i z) :=
    eq.and ((drop i).continuous.continuousAt.tendsto.eventually
      (real_near cb).eventually_nhds)
  refine ⟨_, near, (hd i).graph (a := drop i) (b := b)
    (fun z h => ⟨z,h.1.1,rfl⟩) (fun z h => h.2.1 (hz z h.1.1))
    (fun z _ => real_near (drop i).contDiff.contDiffAt) (fun _ h => h.2.2)⟩
termination_by p.totalDegree
decreasing_by exact Partials.lower _ hc _

theorem Dependent.thin {S : Set (Base n)} (h : Dependent k S) : Thin (2*k) S := by
  induction n with
  | zero =>
    obtain lt | le := lt_or_ge 0 k
    · exact thin_low _ lt
    obtain ⟨p,hp,hz⟩ := h.polynomial le
    apply thin_constant hp _ hz
    by_contra hc
    obtain ⟨i,_⟩ := Partials.some_deriv p hc
    exact Fin.elim0 i
  | succ n ih =>
    obtain lt | le := lt_or_ge (n+1) k
    · exact thin_low _ lt
    obtain ⟨p,hp,hz⟩ := h.polynomial le
    exact thin_zero (fun i => ih (h.drop_point i)) p hp hz

theorem hypersurface (p : Pol k) (hp : p ≠ 0) : Thin (2*k) {z | eval z p = 0} := by
  cases k with
  | zero =>
    apply thin_constant hp _ (fun _ h => h)
    by_contra hc
    obtain ⟨i,_⟩ := Partials.some_deriv p hc
    exact Fin.elim0 i
  | succ n =>
    exact thin_zero (fun i => thin_low _ (Nat.lt_succ_self _)) p hp (fun _ h => h)

end ProjectionDrop
end
end

-- BestMinor
section
open BranchControl ProjectionDrop
open scoped ContDiff Topology
noncomputable section
namespace BoundedSheet
variable {k n : ℕ}

abbrev rows (D : Base k →L[ℂ] Base n) (e : Fin k → Fin n) :
    Base k →ₗ[ℂ] Base k := (select e ∘L D).toLinearMap

def minor (D : Base k →L[ℂ] Base n) (e : Fin k → Fin n) : ℂ :=
  (LinearMap.toMatrix' (rows D e)).det

theorem minor_one {D : Base k →L[ℂ] Base n} {e : Fin k → Fin n}
    (h : ∀ v, select e (D v) = v) : minor D e = 1 := by
  have he : rows D e = LinearMap.id := LinearMap.ext h
  rw [minor,he,LinearMap.toMatrix'_id,Matrix.det_one]

theorem minor_comp (D : Base k →L[ℂ] Base n) (e : Fin k → Fin n)
    (L : Base k →L[ℂ] Base k) :
    minor (D ∘L L) e = minor D e * (LinearMap.toMatrix' L.toLinearMap).det := by
  have he : rows (D ∘L L) e = rows D e ∘ₗ L.toLinearMap := rfl
  rw [minor,he,LinearMap.toMatrix'_comp,Matrix.det_mul]
  rfl

theorem coord_minor {D : Base k →L[ℂ] Base n} {e : Fin k → Fin n}
    (h : ∀ v, select e (D v) = v) (i : Fin n) (j : Fin k) :
    minor D (Function.update e j i) = D (Pi.single j 1) i := by
  let c : Fin k → ℂ := fun t => D (Pi.single t 1) i
  let A : Matrix (Fin k) (Fin k) ℂ := 1
  have col : ∑ t, c t • A t = c := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A,Matrix.one_apply]
    simp
  have rep : LinearMap.toMatrix' (rows D (Function.update e j i)) = A.updateRow j c := by
    ext a b
    rw [Matrix.updateRow_apply,LinearMap.toMatrix'_apply]
    change D (Pi.single b 1) (Function.update e j i a) = _
    by_cases eq : a = j
    · simp [eq,c]
    · rw [if_neg eq,Function.update_of_ne eq]
      have he := congrFun (h (Pi.single b 1)) a
      simpa [select,Pi.single_apply,Matrix.one_apply,A] using he
  rw [minor,rep,← col,Matrix.det_updateRow_sum]
  simp [c,A]

theorem norm_le_k {D : Base k →L[ℂ] Base n}
    (h : ∀ i j, ‖D (Pi.single j 1) i‖ ≤ 1) : ‖D‖ ≤ (k:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have e : D x i = ∑ j, D (Pi.single j 1) i * x j := by
    exact (congrFun (LinearMap.toMatrix'_mulVec D.toLinearMap x) i).symm
  rw [e]
  calc
    _ ≤ ∑ j, ‖D (Pi.single j 1) i * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin k, ‖x‖ := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h i j)).trans (norm_le_pi_norm x j)
    _ = _ := by simp

theorem best_minor {D : Base k →L[ℂ] Base n} {e : Fin k → Fin n}
    (h : ∀ v, select e (D v) = v) :
    ∃ (j : Fin k → Fin n) (L : Base k ≃L[ℂ] Base k),
      (∀ v, L v = select j (D v)) ∧ ‖D ∘L L.symm.toContinuousLinearMap‖ ≤ (k:ℝ) := by
  obtain ⟨j,_,max⟩ := Finset.exists_max_image Finset.univ (fun a => ‖minor D a‖)
    ⟨e,Finset.mem_univ _⟩
  have ne : minor D j ≠ 0 := by
    have le := max e (Finset.mem_univ _)
    rw [minor_one h,norm_one] at le
    exact norm_pos_iff.mp (lt_of_lt_of_le one_pos le)
  have inj : Function.Injective (rows D j) := by
    intro x y eq
    apply Matrix.mulVec_injective_of_det_ne_zero (M := LinearMap.toMatrix' (rows D j)) ne
    rwa [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  let L := (LinearEquiv.ofBijective (rows D j)
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  let T := L.symm.toContinuousLinearMap
  have inv : ∀ v, select j ((D ∘L T) v) = v := L.apply_symm_apply
  refine ⟨j,L,fun _ => rfl,norm_le_k ?_⟩
  intro i a
  rw [← coord_minor inv]
  have le : ‖minor (D ∘L T) (Function.update j a i)‖ ≤ ‖minor (D ∘L T) j‖ := by
    rw [minor_comp,minor_comp,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (max _ (Finset.mem_univ _)) (norm_nonneg _)
  rw [minor_one inv,norm_one] at le
  exact le

end BoundedSheet
end
end

-- TurnSection
section
open BranchControl ProjectionDrop Filter Set
open scoped ContDiff Topology
noncomputable section
namespace BoundedSheet
variable {k n : ℕ}

/-- A normalized graph need only contain the support locally. -/
structure SectionAt (f : Base k → Base n) (b : Fin n) (e : Fin k → Fin n)
    (y : Base k) : Prop where
  hol : ContDiffAt ℂ ω f y
  sec : ∀ᶠ t in 𝓝 y, f t b = 1 ∧ select e (f t) = t

variable {e : Fin k → Fin n} {b : Fin n} {y : Base k} {f : Base k → Base n}

theorem fill (hi : Function.Injective e) (hb : ∀ i, e i ≠ b)
    (d : ContDiffAt ℂ ω f y) :
    ∃ g : Base k → Base n, SectionAt g b e y ∧
      ∀ t, f t b = 1 → select e (f t) = t → g t = f t := by
  let g := fun (t : Base k) => Function.extend e t (Function.update (f t) b 1)
  have reg : ContDiffAt ℂ ω g y := by
    apply contDiffAt_pi.mpr
    intro i
    by_cases hx : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hx
      simp only [g,hi.extend_apply]
      exact (contDiff_apply ℂ ℂ j).contDiffAt
    · simp only [g,Function.extend_apply' _ _ _ hx]
      by_cases ho : i = b
      · simp only [ho,Function.update_self]
        exact contDiffAt_const
      · simp only [Function.update_of_ne ho]
        exact contDiffAt_pi.mp d i
  refine ⟨g,⟨reg,Eventually.of_forall fun t => ?_⟩,?_⟩
  · constructor
    · rw [show g t b = _ from Function.extend_apply' _ _ _ (not_exists.mpr hb),
        Function.update_self]
    · exact funext (hi.extend_apply _ _)
  intro t he hs
  funext i
  by_cases hx : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hx
    exact (hi.extend_apply _ _ j).trans (congrFun hs j).symm
  · simp only [g,Function.extend_apply' _ _ _ hx,← he,Function.update_eq_self]

theorem SectionAt.near (h : SectionAt f b e y) :
    ∀ᶠ t in 𝓝 y, SectionAt f b e t :=
  ((h.hol.eventually (by simp)).and h.sec.eventually_nhds).mono fun _ ⟨a,c⟩ => ⟨a,c⟩

theorem SectionAt.deriv (h : SectionAt f b e y) :
    ∀ v, select e (fderiv ℂ f y v) = v := by
  have d := (select e).hasFDerivAt.comp y (h.hol.differentiableAt (by simp)).hasFDerivAt
  have eq : select e ∘ f =ᶠ[𝓝 y] id := h.sec.mono (fun _ hx => hx.2)
  have en := (eq.hasFDerivAt_iff.mp d).unique (hasFDerivAt_id y)
  intro v
  exact DFunLike.congr_fun en v

theorem SectionAt.turn (h : SectionAt f b e y) :
    ∃ (j : Fin k → Fin n) (g : Base k → Base n),
      SectionAt g b j (select j (f y)) ∧
      ‖fderiv ℂ g (select j (f y))‖ ≤ (k:ℝ) ∧
      ∀ᶠ t in 𝓝 y, g (select j (f t)) = f t := by
  have dn : (ω : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨j,L,hl,mx⟩ := best_minor h.deriv
  let u := select j ∘ f
  have cu : ContDiffAt ℂ ω u y := (select j).contDiff.contDiffAt.comp y h.hol
  have du : HasFDerivAt u L.toContinuousLinearMap y := by
    have eL : L.toContinuousLinearMap = select j ∘L fderiv ℂ f y :=
      ContinuousLinearMap.ext hl
    rw [eL]
    exact (select j).hasFDerivAt.comp y (h.hol.differentiableAt dn).hasFDerivAt
  have st := cu.hasStrictFDerivAt' du dn
  let v := cu.localInverse du dn
  have cv : ContDiffAt ℂ ω v (u y) := cu.to_localInverse du dn
  have dv : HasFDerivAt v L.symm.toContinuousLinearMap (u y) :=
    st.to_localInverse.hasFDerivAt
  have eq : v (u y) = y := st.localInverse_apply_image
  have tv : Tendsto v (𝓝 (u y)) (𝓝 y) := by
    simpa only [eq] using cv.continuousAt.tendsto
  have df : ContDiffAt ℂ ω f (v (u y)) := by rw [eq]; exact h.hol
  refine ⟨j, f ∘ v,⟨df.comp _ cv,?_⟩,?_,?_⟩
  · filter_upwards [tv.eventually h.sec,st.eventually_right_inverse] with z hz hu
    exact ⟨hz.1,hu⟩
  · change ‖fderiv ℂ (f ∘ v) (u y)‖ ≤ _
    rw [(((df.differentiableAt dn).hasFDerivAt).comp (u y) dv).fderiv,eq]
    exact mx
  · exact st.eventually_left_inverse.mono fun t ht => congrArg f ht

end BoundedSheet
end
end

-- ProjectiveDrop
section
open OMA.S_wp_hodge_conjecture
open ProjectivePlots
open Filter Set BranchControl ThinCollapse ProjectionDrop
open scoped Topology ContDiff
noncomputable section
namespace ProjectiveDrop
open ConeChart
-- Homogeneity calculation reused from the local @William7743 PairCompact proof.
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
    exact isClosed_iInter fun p => isClosed_eq (cont_eval p.val).continuous continuous_const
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
  exact (VerifiedStokes.W863SmoothChartLift.contDiffAt_projPt nz ∞).continuousAt.continuousWithinAt

variable {n k : ℕ} {Y : Set (HSpace n)}
abbrev Axes (n k : ℕ) := Fin k → Fin (n+1)

def liftAt (b : Fin (n+1)) (x : HSpace n) : Base (n+1) :=
  fun j => x (j,b) / x (b,b)

def Room (b : Fin (n+1)) (x : HSpace n) : Prop :=
  x (b,b) ≠ 0 ∧ ‖liftAt b x‖ < 2

theorem norm_coord {z : Base (n+1)} {b : Fin (n+1)}
    (hz : z ≠ 0) (h : z b ≠ 0) : projPt z (b,b) ≠ 0 :=
  div_ne_zero (mul_ne_zero h (star_ne_zero.mpr h)) (normSum_ne_zero' hz)

theorem lift_proj {z : Base (n+1)} {b : Fin (n+1)}
    (hz : z ≠ 0) (h : z b ≠ 0) : liftAt b (projPt z) = (z b)⁻¹ • z := by
  funext j
  change (z j * star (z b) / _) / (z b * star (z b) / _) = _ * z j
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' hz),
    mul_div_mul_right _ _ (star_ne_zero.mpr h),div_eq_inv_mul]

theorem repr (alg : ProjAlg n Y) {x : HSpace n} (hx : x ∈ Y) :
    ∃ z : Base (n+1), z ≠ 0 ∧ projPt z = x := by
  obtain ⟨_,_,e⟩ := alg
  obtain ⟨z,hz,r,_⟩ := (e x).mp hx
  exact ⟨z,hz,r⟩

theorem lift_normal {x : HSpace n} {b : Fin (n+1)} (h : x (b,b) ≠ 0) :
    liftAt b x b = 1 := div_self h

theorem lift_nz {x : HSpace n} {b : Fin (n+1)} (h : x (b,b) ≠ 0) : liftAt b x ≠ 0 := by
  intro eq
  have e := lift_normal h
  rw [eq] at e
  exact zero_ne_one e

theorem proj_lift (alg : ProjAlg n Y) {x : HSpace n} (hx : x ∈ Y)
    {b : Fin (n+1)} (h : x (b,b) ≠ 0) : projPt (liftAt b x) = x := by
  obtain ⟨z,hz,rfl⟩ := repr alg hx
  have nz : z b ≠ 0 := fun h₀ => h (by simp [projPt,h₀])
  rw [lift_proj hz nz,projPt_smul _ (inv_ne_zero nz)]

theorem smooth_lift {x : HSpace n} {b : Fin (n+1)} (h : x (b,b) ≠ 0) :
    SmoothNear (liftAt b) x := by
  apply real_near
  exact contDiffAt_pi.mpr fun j =>
    (contDiff_apply ℂ ℂ (j,b)).contDiffAt.div (contDiff_apply ℂ ℂ (b,b)).contDiffAt h

theorem smooth_proj {z : Base (n+1)} (hz : z ≠ 0) : SmoothNear projPt z := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact VerifiedStokes.W863SmoothChartLift.contDiffAt_projPt hw ∞

theorem room_open (b : Fin (n+1)) : IsOpen {x : HSpace n | Room b x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  exact ((continuous_apply (b,b)).continuousAt.eventually_ne h.1).and
    (((smooth_lift h.1).self_of_nhds.continuousAt.norm).eventually
      (gt_mem_nhds h.2))

theorem room_exists (alg : ProjAlg n Y) {x : HSpace n} (hx : x ∈ Y) :
    ∃ b, Room b x := by
  obtain ⟨z,hz,rfl⟩ := repr alg hx
  obtain ⟨b,_,max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    Finset.univ_nonempty
  have le : ‖z‖ ≤ ‖z b‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => max i (Finset.mem_univ _)
  have nz : 0 < ‖z b‖ := (norm_pos_iff.mpr hz).trans_le le
  have nb := norm_pos_iff.mp nz
  refine ⟨b,norm_coord hz nb,?_⟩
  rw [lift_proj hz nb,norm_smul,norm_inv,inv_mul_eq_div]
  exact (div_le_one_of_le₀ le nz.le).trans_lt one_lt_two

def readAt (b : Fin (n+1)) (e : Axes n k) : HSpace n → Base k :=
  select e ∘ liftAt b

theorem read_near {x : HSpace n} {b : Fin (n+1)} (e : Axes n k)
    (h : x (b,b) ≠ 0) : SmoothNear (readAt b e) x := by
  exact (smooth_lift h).mono fun y hy =>
    ((select e).contDiff.contDiffAt.restrict_scalars ℝ).comp y hy

theorem select_norm (z : Base (n+1)) (e : Axes n k) : ‖select e z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (e i)

structure Atlas (Y : Set (HSpace n)) (k : ℕ) where
  small : SmallSupport n k Y
  cover : Fin (n+1) → Axes n k → BranchControl.System k (Fin (n+1))
  control : ∀ b e z, z ∈ ChartSet Y b → (cover b e).Good (select e z) →
    (cover b e).Above (select e z) z

def atlas (sm : SmallSupport n k Y) : Atlas Y k :=
  ⟨sm, fun b e => (chart_control sm b (select e).toLinearMap).choose,
    fun b e => (chart_control sm b (select e).toLinearMap).choose_spec⟩

namespace Atlas
variable (A : Atlas Y k)

def Admissible (b : Fin (n+1)) (e : Axes n k) :=
  Function.Injective e ∧ ∀ i, e i ≠ b

def Visible (b : Fin (n+1)) (e : Axes n k) (x : HSpace n) :=
  Room b x ∧ (A.cover b e).Good (readAt b e x) ∧ Admissible b e

def Exceptional : Set (HSpace n) := {x ∈ Y | ∀ b e, ¬ A.Visible b e x}

theorem visible_open (b : Fin (n+1)) (e : Axes n k) :
    IsOpen {x | A.Visible b e x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  filter_upwards [(room_open b).mem_nhds h.1,
    (read_near e h.1.1).self_of_nhds.continuousAt
      ((A.cover b e).isOpen_good.mem_nhds h.2.1)] with y hy hg
  exact ⟨hy,hg,h.2.2⟩

theorem compact_exceptional : IsCompact A.Exceptional := by
  have closed : IsClosed {x | ∀ b e, ¬ A.Visible b e x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun e => (A.visible_open b e).isClosed_compl
  exact (projective_compact A.small.1).inter_right closed

theorem thin_exceptional : Thin (2*k) A.Exceptional := by
  let U := fun b => A.Exceptional ∩ {x | Room b x}
  refine Thin.countable (V := U) ?_ ?_
  · intro x hx
    obtain ⟨b,hb⟩ := room_exists A.small.1 hx.1
    exact ⟨b,hx,hb⟩
  intro b
  have small : Dependent k (liftAt b '' U b) := by
    intro e inj
    by_cases ne : ∀ i, e i ≠ b
    · refine ⟨(A.cover b e).bad,(A.cover b e).proper,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact not_ne_iff.mp fun h => hx.1.2 b e ⟨hx.2,h,inj,ne⟩
    push Not at ne
    obtain ⟨i,hi⟩ := ne
    refine ⟨MvPolynomial.X i - 1,?_,?_⟩
    · intro eq
      have ha := congrArg (MvPolynomial.eval (0 : Base k)) eq
      simp at ha
    · rintro _ ⟨x,hx,rfl⟩
      rw [map_sub,MvPolynomial.eval_X,map_one]
      exact sub_eq_zero.mpr (show liftAt b x (e i) = 1 by rw [hi,lift_normal hx.2.1])
  exact small.thin.graph (a := liftAt b) (b := projPt)
    (fun x hx => ⟨x,hx,rfl⟩) (fun x hx => proj_lift A.small.1 hx.1.1 hx.2.1)
    (fun x hx => smooth_lift hx.2.1) (fun x hx => smooth_proj (lift_nz hx.2.1))

theorem above {x : HSpace n} {b : Fin (n+1)} {e : Axes n k} (hx : x ∈ Y)
    (h : A.Visible b e x) :
    (A.cover b e).Above (readAt b e x) (liftAt b x) :=
  A.control b e _ ⟨lift_normal h.1.1,(proj_lift A.small.1 hx h.1.1).symm ▸ hx⟩ h.2.1

end Atlas
end ProjectiveDrop
end
end

-- BoundedZone
section
open OMA.S_wp_hodge_conjecture
open Filter Set BranchControl ThinCollapse ProjectionDrop BoundedSheet
open scoped Topology ContDiff
noncomputable section
namespace ProjectiveDrop.Atlas
variable {n k : ℕ} {Y : Set (HSpace n)}
variable {b : Fin (n+1)} {e : Axes n k} {x : HSpace n} {f : Base k → Base (n+1)}
variable (A : Atlas Y k)

def Fits (Y : Set (HSpace n)) (b : Fin (n+1)) (e : Axes n k)
    (f : Base k → Base (n+1)) (x : HSpace n) :=
  ∀ᶠ z in 𝓝 x, z ∈ Y → f (readAt b e z) = liftAt b z

theorem fit_section (hx : x ∈ Y) (h : A.Visible b e x) :
    ∃ g : Base k → Base (n+1), SectionAt g b e (readAt b e x) ∧ Fits Y b e g x := by
  obtain ⟨g,_,cg,_,unique⟩ := (A.cover b e).local_graph h.2.1 (A.above hx h)
  obtain ⟨f,s,fix⟩ := fill h.2.2.1 h.2.2.2 cg
  have r := (read_near e h.1.1).self_of_nhds.continuousAt
  have l := (smooth_lift h.1.1).self_of_nhds.continuousAt
  refine ⟨f,s,?_⟩
  filter_upwards [(r.prodMk_nhds l).eventually unique,(A.visible_open b e).mem_nhds h]
    with z hz vz
  intro hy
  have eq : g (readAt b e z) = liftAt b z := hz.mp (A.above hy vz)
  exact (fix _ (eq.symm ▸ lift_normal vz.1.1) (by rw [eq];rfl)).trans eq

theorem turn_fit (hx : x ∈ Y) (h : A.Visible b e x) :
    ∃ (j : Axes n k) (g : Base k → Base (n+1)),
      SectionAt g b j (readAt b j x) ∧
      ‖fderiv ℂ g (readAt b j x)‖ < (k:ℝ) + 1 ∧ Fits Y b j g x := by
  obtain ⟨f,s,fit⟩ := A.fit_section hx h
  obtain ⟨j,g,cg,bg,eq⟩ := s.turn
  have atx := fit.self_of_nhds hx
  rw [atx] at cg bg
  refine ⟨j,g,cg, bg.trans_lt (lt_add_one _),?_⟩
  filter_upwards [fit,(read_near e h.1.1).self_of_nhds.continuousAt.tendsto.eventually eq]
    with z hz he
  intro hy
  rw [hz hy] at he
  exact he

/-- Local conditions for a bounded section do not assert that its entire image lies in Y. -/
structure Candidate (Y : Set (HSpace n)) (b : Fin (n+1)) (e : Axes n k)
    (f : Base k → Base (n+1)) (x : HSpace n) : Prop where
  room : Room b x
  sectionAt : SectionAt f b e (readAt b e x)
  derivative : ‖fderiv ℂ f (readAt b e x)‖ < (k:ℝ) + 1
  fits : Fits Y b e f x

theorem Candidate.near (h : Candidate Y b e f x) :
    ∀ᶠ z in 𝓝 x, Candidate Y b e f z := by
  have t := (read_near e h.room.1).self_of_nhds.continuousAt.tendsto
  have d := h.sectionAt.hol.continuousAt_fderiv (by simp)
  filter_upwards [(room_open _).mem_nhds h.room, t.eventually h.sectionAt.near,
    t.eventually (d.norm.eventually (gt_mem_nhds h.derivative)), h.fits.eventually_nhds]
    with z hz hs hb hf
  exact ⟨hz,hs,hb,hf⟩

def Zone (b : Fin (n+1)) (e : Axes n k) (f : Base k → Base (n+1)) (x : HSpace n) :=
  Candidate Y b e f x ∧ (A.cover b e).Good (readAt b e x)

theorem zone_open (b : Fin (n+1)) (e : Axes n k) (f : Base k → Base (n+1)) :
    IsOpen {x | A.Zone b e f x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x h
  exact h.1.near.and ((read_near e h.1.room.1).self_of_nhds.continuousAt.tendsto.eventually
    (show ∀ᶠ t in 𝓝 (readAt b e x), (A.cover b e).Good t from
      (A.cover b e).isOpen_good.mem_nhds h.2))

def Residual : Set (HSpace n) := {x ∈ Y | ∀ b e f, ¬ A.Zone b e f x}

theorem compact_residual : IsCompact A.Residual := by
  have closed : IsClosed {x | ∀ b e f, ¬ A.Zone b e f x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun e =>
      isClosed_iInter fun f => (A.zone_open b e f).isClosed_compl
  exact (projective_compact A.small.1).inter_right closed

theorem candidate_exception (h : Candidate Y b e f x) :
    ∃ U ∈ 𝓝 x, Thin (2*k) (A.Residual ∩ U) := by
  let U := {z | Candidate Y b e f z}
  let B := A.cover b e
  have low := hypersurface B.bad B.proper
  refine ⟨U,h.near,low.graph (a := readAt b e) (b := projPt ∘ f)
    (fun z hz => not_ne_iff.mp fun u => hz.1.2 b e f ⟨hz.2,u⟩)
    ?_ (fun z hz => read_near e hz.2.room.1) ?_⟩
  · intro z hz
    rw [Function.comp_apply,hz.2.fits.self_of_nhds hz.1.1,
      proj_lift A.small.1 hz.1.1 hz.2.room.1]
  · intro z hz
    have d := hz.2.sectionAt.hol
    have nz : f (readAt b e z) ≠ 0 := by
      rw [hz.2.fits.self_of_nhds hz.1.1]
      exact lift_nz hz.2.room.1
    filter_upwards [real_near d,d.continuousAt.tendsto.eventually (smooth_proj nz)]
      with y dy dp
    exact dp.comp y dy

theorem thin_residual : Thin (2*k) A.Residual := by
  suffices Thin (2*k) (A.Residual \ A.Exceptional) from
    (A.thin_exceptional.union this).subset (by grind)
  apply locally_thin
  intro x hx
  obtain ⟨b,e,h⟩ : ∃ b e, A.Visible b e x := by
    by_contra! h
    exact hx.2 ⟨hx.1.1,h⟩
  obtain ⟨j,g,s,m,fit⟩ := A.turn_fit hx.1.1 h
  obtain ⟨U,hU,thin⟩ := A.candidate_exception
    (show Candidate Y b j g x from ⟨h.1,s,m,fit⟩)
  exact ⟨U,hU,thin.subset fun _ hz => ⟨hz.1.1,hz.2⟩⟩

end ProjectiveDrop.Atlas
end
end

-- SheetBounds
section
open OMA.S_wp_hodge_conjecture
open Filter Set BranchControl ThinCollapse ProjectionDrop BoundedSheet Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace ProjectiveDrop

variable {n k : ℕ} {Y : Set (HSpace n)}
variable {b : Fin (n+1)} {e : Axes n k} {x : HSpace n} {f : Base k → Base (n+1)}

theorem normalized {z : Base (n+1)} (e : z b = 1) : 1 ≤ ‖z‖ ∧ z ≠ 0 ∧
    liftAt b (projPt z) = z := by
  have pos := norm_le_pi_norm z b
  rw [e,norm_one] at pos
  have nz := norm_pos_iff.mp (one_pos.trans_le pos)
  refine ⟨pos,nz,?_⟩
  rw [lift_proj nz (e.trans_ne one_ne_zero),e,inv_one,one_smul]

theorem norm_bound (n : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ z : Base (n+1),
    1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ‖fderiv ℝ projPt z‖ ≤ M := by
  let T := closedBall (0 : Base (n+1)) 2 ∩ {z | (1:ℝ) ≤ ‖z‖}
  have compact : IsCompact T :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have c : ContinuousOn (fderiv ℝ projPt) T := by
    intro z hz
    have d := (smooth_proj (norm_pos_iff.mp (one_pos.trans_le hz.2))).self_of_nhds
    exact (d.continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨M,h⟩ := compact.exists_bound_of_continuousOn c
  exact ⟨max M 1,one_pos.trans_le (le_max_right _ _),fun z l r =>
    (h z ⟨by simpa only [mem_closedBall,dist_zero_right] using r,l⟩).trans (le_max_left _ _)⟩

theorem sheet_bound (n k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (b : Fin (n+1)) (f : Base k → Base (n+1)) (t : Base k), f t b = 1 →
      ‖f t‖ ≤ 2 → ContDiffAt ℂ ω f t → ‖fderiv ℂ f t‖ < (k:ℝ)+1 →
      ‖fderiv ℝ (projPt ∘ f) t‖ ≤ C := by
  obtain ⟨M,hM,bd⟩ := norm_bound n
  refine ⟨M*((k:ℝ)+1), by positivity,fun b f t he hn d hd => ?_⟩
  obtain ⟨l,nz,_⟩ := normalized he
  have df := (d.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have dp := (smooth_proj nz).self_of_nhds.differentiableAt (by simp)
  rw [(dp.hasFDerivAt.comp t df).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (bd _ l hn)
      ((ContinuousLinearMap.norm_restrictScalars _).le.trans hd.le) (norm_nonneg _) hM.le)

namespace Atlas
variable {A : Atlas Y k}

theorem Zone.above (h : A.Zone b e f x) (hx : x ∈ Y) :
    (A.cover b e).Above (readAt b e x) (liftAt b x) :=
  A.control b e _ ⟨lift_normal h.1.room.1,(proj_lift A.small.1 hx h.1.room.1).symm ▸ hx⟩ h.2

theorem Zone.fix (h : A.Zone b e f x) (hx : x ∈ Y) :
    (projPt ∘ f) (readAt b e x) = x := by
  rw [Function.comp_apply,h.1.fits.self_of_nhds hx,proj_lift A.small.1 hx h.1.room.1]

theorem Zone.local_data (h : A.Zone b e f x) (hx : x ∈ Y) :
    ∀ᶠ t in 𝓝 (readAt b e x), (A.cover b e).Good t ∧ f t b = 1 ∧
      ‖f t‖ < 2 ∧ readAt b e (projPt (f t)) = t ∧
      ContDiffAt ℂ ω f t ∧ ‖fderiv ℂ f t‖ < (k:ℝ)+1 ∧
      ContDiffAt ℝ ∞ (projPt ∘ f) t ∧ A.Zone b e f (projPt (f t)) := by
  have cs := h.1.sectionAt
  have nz := (normalized cs.sec.self_of_nhds.1).2.1
  have dh := (smooth_proj nz).self_of_nhds.comp (readAt b e x) (real_near cs.hol).self_of_nhds
  have t : Tendsto (projPt ∘ f) (𝓝 (readAt b e x)) (𝓝 x) := by
    simpa only [h.fix hx] using dh.continuousAt.tendsto
  have lt : ‖f (readAt b e x)‖ < 2 := by
    rw [h.1.fits.self_of_nhds hx]; exact h.1.room.2
  filter_upwards [cs.near,cs.hol.continuousAt.norm.eventually (gt_mem_nhds lt),
    t.eventually (show ∀ᶠ p in 𝓝 x, A.Zone b e f p from (A.zone_open b e f).mem_nhds h)]
    with y sy byy hy
  obtain ⟨one,eq⟩ := sy.sec.self_of_nhds
  have inv : readAt b e (projPt (f y)) = y := by
    rw [readAt,Function.comp_apply,(normalized one).2.2,eq]
  have z : A.Zone b e f (projPt (f y)) := hy
  exact ⟨inv ▸ z.2,one,byy,inv,sy.hol,by simpa only [inv] using z.1.derivative,
    (smooth_proj (normalized one).2.1).self_of_nhds.comp y (real_near sy.hol).self_of_nhds,z⟩

theorem Zone.bounds (h : A.Zone b e f x) :
    ‖readAt b e x‖ < 2 ∧ (∀ᶠ z in 𝓝 x, z ∈ Y → (projPt ∘ f) (readAt b e z) = z) :=
  by
    have near : ∀ᶠ z in 𝓝 x, A.Zone b e f z := (A.zone_open _ _ _).mem_nhds h
    exact ⟨(select_norm _ e).trans_lt h.1.room.2,near.mono fun _ hz => hz.fix⟩

theorem zone_exists (A : Atlas Y k) (hx : x ∈ Y) (hr : x ∉ A.Residual) :
    ∃ b e f, A.Zone b e f x := by
  by_contra! h
  exact hr ⟨hx,h⟩

/-- The estimate requires a finite measure giving zero mass to the specified residual. -/
theorem cut (A : Atlas Y k) (μ : Measure (HSpace n)) [IsFiniteMeasure μ] [μ.OuterRegular]
    (null : μ A.Residual = 0) {a : AmbientForm (HSpace n) (2*k)}
    (ha : Continuous a) {M : ℝ} (bd : ∀ x, ‖a x‖ ≤ M)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ F : HSpace n → HSpace n, ContDiff ℝ ∞ F ∧ (∀ p, dist (F p) p < δ) ∧
      A.Residual ⊆ interior {p | Low (2*k) F p} ∧
      (∀ p ∈ A.Residual, ∀ᶠ z in 𝓝 p, pull F a z = 0) ∧
      Integrable (fun p => ‖pull F a p - a p‖) μ ∧
      (∫ p, ‖pull F a p - a p‖ ∂μ) < ε :=
  A.thin_residual.approx μ A.compact_residual null ha bd ε δ he hd

end Atlas
end ProjectiveDrop
end
end

-- FibreKernel
section
open Set Filter MeasureTheory Metric BranchControl
open scoped Topology ContDiff ENNReal
noncomputable section
namespace FibreMeasure
variable {k : ℕ} {I : Type} [Fintype I] {D : Type*} [MeasurableSpace D]

theorem locally_measurable {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {U : Set E} (o : IsOpen U)
    {f : E → D} (d : D) (off : ∀ x, x ∉ U → f x = d)
    (loc : ∀ x ∈ U, ∃ g : E → D, Measurable g ∧ g =ᶠ[𝓝 x] f) : Measurable f := by
  choose g mg hg using loc
  have a (x) (hx : x ∈ U) : ∃ V ∈ 𝓝 x, IsOpen V ∧ V ⊆ U ∧ Set.EqOn (g x hx) f V := by
    obtain ⟨V,hV,oV,p⟩ := _root_.mem_nhds_iff.mp (hg x hx)
    refine ⟨V ∩ U,inter_mem (oV.mem_nhds p) (o.mem_nhds hx),oV.inter o,
      inter_subset_right,?_⟩
    exact fun z hz => hV hz.1
  choose V hv vo _ eq using a
  obtain ⟨t,ht,sub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover' V hv
  intro s hs
  have r : f ⁻¹' s = (Uᶜ ∩ (fun _ => d) ⁻¹' s) ∪
      ⋃ i ∈ t, V i.val i.property ∩ g i.val i.property ⁻¹' s := by
    ext z
    constructor
    · intro hz
      by_cases hx : z ∈ U
      · obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (sub hx)
        exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,he,by
          show g i.val i.property z ∈ s
          rw [eq _ _ he]; exact hz⟩)
      · exact Or.inl ⟨hx,by show d ∈ s; rw [← off z hx]; exact hz⟩
    · rintro (hh|hh)
      · show f z ∈ s
        rw [off z hh.1]; exact hh.2
      · obtain ⟨i,_,hv',hg'⟩ := mem_iUnion₂.mp hh
        show f z ∈ s
        rw [← eq _ _ hv']; exact hg'
  rw [r]
  exact (o.measurableSet.compl.inter (measurable_const hs)).union
    (MeasurableSet.biUnion ht fun i _ => (vo _ _).measurableSet.inter (mg _ _ hs))

variable (B : BranchControl.System k I) (P : (I → ℂ) → D)
open scoped Classical in
def points (y : Base k) : Measure D :=
  if B.Good y then ∑ w ∈ B.fibre y, Measure.dirac (P w) else 0

theorem measurable_points (p : Measurable P) : Measurable (points B P) := by
  classical
  refine locally_measurable B.isOpen_good 0
    (fun x hx => if_neg (show ¬B.Good x from hx)) ?_
  intro x hx
  obtain ⟨f,df,ev⟩ := B.branch_family hx
  have a (w) (hw : w ∈ B.fibre x) : ∃ h : Base k → I → ℂ,
      Measurable h ∧ h =ᶠ[𝓝 x] f w := by
    obtain ⟨V,hV,oV,pV⟩ := _root_.mem_nhds_iff.mp ((df w hw).2.eventually (by simp))
    have cw : ContinuousOn (f w) V := fun y h =>
      (show ContDiffAt ℂ ω (f w) y from hV h).continuousAt.continuousWithinAt
    refine ⟨V.piecewise (f w) (fun _ => 0),
      cw.measurable_piecewise continuousOn_const oV.measurableSet,?_⟩
    filter_upwards [oV.mem_nhds pV] with z hz
    exact piecewise_eq_of_mem _ _ _ hz
  choose! g mg eq using a
  refine ⟨fun y => ∑ w ∈ B.fibre x, Measure.dirac (P (g w y)),?_,?_⟩
  · apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.finsetSum_apply]
    exact Finset.measurable_fun_sum _ fun w hw =>
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (p.comp (mg w hw)))
  · filter_upwards [ev,(B.fibre x).eventually_all.mpr eq] with z hz he
    rw [points,if_pos hz.1]
    apply Finset.sum_bij (fun w _ => f w z) (fun w hw => (hz.2.2 _).mpr ⟨w,hw,rfl⟩)
      (fun _ h₁ _ h₂ e => hz.2.1 h₁ h₂ e) (fun u hv => by
        obtain ⟨w,hw,ew⟩ := (hz.2.2 u).mp hv
        exact ⟨w,hw,ew⟩)
    intro w hw
    rw [he w hw]

end FibreMeasure
end
end

-- TraceMeasure
section
open Set Filter MeasureTheory Metric BranchControl
open scoped Topology ContDiff ENNReal
noncomputable section
namespace FibreMeasure
variable {k : ℕ} {I : Type} [Fintype I] {D : Type*} [MeasurableSpace D]
variable (B : BranchControl.System k I) (P : (I → ℂ) → D)

def trace (ν : Measure (Base k)) : Measure D :=
  (ν.restrict (ball 0 2)).bind (points B P)

theorem mass_le (p : Measurable P) (ν : Measure (Base k)) :
    (trace B P ν) univ ≤ (∏ i, (B.eqn i).natDegree : ℕ) * ν (ball 0 2) := by
  classical
  rw [trace,Measure.bind_apply MeasurableSet.univ (measurable_points B P p).aemeasurable]
  conv_rhs =>
    rw [← Measure.restrict_apply_univ,← lintegral_const]
  apply lintegral_mono
  intro y
  by_cases hy : B.Good y
  · simp [points,hy,Measure.finsetSum_apply,B.card_fibre hy]
  · simp [points,hy]

theorem finite_trace (p : Measurable P) (ν : Measure (Base k)) [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasure (trace B P ν) :=
  (isFiniteMeasure_iff _).mpr ((mass_le B P p ν).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top))

theorem dirac_le {y : Base k} (h : B.Good y) {w : I → ℂ} (hw : w ∈ B.fibre y)
    {s : Set D} (hs : P w ∈ s) : 1 ≤ points B P y s := by
  classical
  rw [points,if_pos h,Measure.finsetSum_apply]
  exact (Measure.dirac_apply_of_mem hs).symm.le.trans
    (Finset.single_le_sum_of_canonicallyOrdered (f := fun a => Measure.dirac (P a) s) hw)

theorem map_le (p : Measurable P) (ν : Measure (Base k)) {W : Set (Base k)}
    (hW : MeasurableSet W) (f : Base k → I → ℂ)
    (hf : AEMeasurable (P ∘ f) (ν.restrict W))
    (hit : ∀ t ∈ W, ‖t‖ < 2 ∧ B.Good t ∧ f t ∈ B.fibre t) :
    (ν.restrict W).map (P ∘ f) ≤ trace B P ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply_of_aemeasurable hf hs,Measure.restrict_apply' hW,
    trace,Measure.bind_apply hs (measurable_points B P p).aemeasurable]
  let T := (P ∘ f) ⁻¹' s ∩ W
  have incl : T ⊆ ball (0 : Base k) 2 := by
    intro t ht
    rw [mem_ball,dist_zero_right]
    exact (hit t ht.2).1
  rw [← setLIntegral_one T]
  refine le_trans ?_ (lintegral_mono_set incl)
  apply setLIntegral_mono ((Measure.measurable_coe hs).comp (measurable_points B P p))
  intro y hy
  exact dirac_le B P (hit y hy.2).2.1 (hit y hy.2).2.2 hy.1

theorem map_le_cut (p : Measurable P) (ν : Measure (Base k)) {W : Set (Base k)}
    (hW : MeasurableSet W) (f : Base k → I → ℂ)
    (hf : AEMeasurable (P ∘ f) (ν.restrict W))
    (hit : ∀ t ∈ W, ‖t‖ < 2 ∧ B.Good t ∧ f t ∈ B.fibre t)
    {S : Set D} (hs : MeasurableSet S) (avoid : ∀ t ∈ W, P (f t) ∉ S) :
    (ν.restrict W).map (P ∘ f) ≤ (trace B P ν).restrict Sᶜ := by
  have reg : ∀ᵐ z ∂(ν.restrict W).map (P ∘ f), z ∈ Sᶜ := by
    apply (ae_map_iff hf hs.compl).mpr
    filter_upwards [ae_restrict_mem hW] with t ht
    exact avoid t ht
  exact (Measure.restrict_eq_self_of_ae_mem reg).symm.le.trans
    (Measure.restrict_mono subset_rfl (map_le B P p ν hW f hf hit))

end FibreMeasure
end
end

-- WeightedBound
section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace FibreMeasure
variable {E D : Type*} [MeasurableSpace D] [MeasurableSpace E] {ι : Type*}

theorem map_integral_le {μ : Measure D} {ν : Measure E} {F : E → D}
    (a : AEMeasurable F ν) (le : ν.map F ≤ μ)
    {g : D → ℝ} (h : Integrable g μ) (pos : ∀ x, 0 ≤ g x) :
    (∫ t, g (F t) ∂ν) ≤ ∫ x, g x ∂μ := by
  rw [← integral_map a (h.mono_measure le).aestronglyMeasurable]
  exact integral_mono_measure le (Eventually.of_forall pos) h

theorem weighted_sum {μ : Measure D} {a : D → ℝ} (int : Integrable a μ)
    (pos : ∀ x, 0 ≤ a x) {C : ℝ} (hc : 0 ≤ C) (s : Finset ι)
    (w : ι → D → ℝ) (mw : ∀ i ∈ s, Measurable (w i))
    (pw : ∀ i ∈ s, ∀ x, 0 ≤ w i x)
    (sw : ∀ x, ∑ i ∈ s, w i x ≤ 1) (v : ι → ℂ)
    (hv : ∀ i ∈ s, v i ≠ 0 → ∃ (ν : Measure E) (F : E → D),
      AEMeasurable F ν ∧ ν.map F ≤ μ ∧
        ‖v i‖ ≤ C * ∫ t, w i (F t) * a (F t) ∂ν) :
    ‖∑ i ∈ s, v i‖ ≤ C * ∫ x, a x ∂μ := by
  let g (i : ι) (x : D) := w i x * a x
  have p (i) (h : i ∈ s) (x) : 0 ≤ g i x := mul_nonneg (pw i h x) (pos x)
  have it (i) (h : i ∈ s) : Integrable (g i) μ := by
    refine int.bdd_mul (c := 1) (mw i h).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pw i h x)]
    exact (Finset.single_le_sum (fun j hj => pw j hj x) h).trans (sw x)
  calc
    _ ≤ ∑ i ∈ s, ‖v i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, C * ∫ x, g i x ∂μ := by
      apply Finset.sum_le_sum
      intro i h
      by_cases hz : v i = 0
      · rw [hz,norm_zero]
        exact mul_nonneg hc (integral_nonneg (p i h))
      obtain ⟨ν,F,mf,le,b⟩ := hv i h hz
      exact b.trans (mul_le_mul_of_nonneg_left (map_integral_le mf le (it i h) (p i h)) hc)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← integral_finsetSum _ it]
      apply mul_le_mul_of_nonneg_left _ hc
      apply integral_mono (integrable_finsetSum _ it) int
      intro x
      simp only [g,← Finset.sum_mul]
      exact mul_le_of_le_one_left (pos x) (sw x)

theorem sum_finite (s : Finset ι) (μ : ι → Measure D)
    (h : ∀ i ∈ s, IsFiniteMeasure (μ i)) : IsFiniteMeasure (∑ i ∈ s, μ i) := by
  rw [isFiniteMeasure_iff,Measure.finsetSum_apply,ENNReal.sum_lt_top]
  exact fun i hi => (isFiniteMeasure_iff _).mp (h i hi)

end FibreMeasure
end
end

-- AtlasMass
section
open OMA.S_wp_hodge_conjecture
open Set Filter MeasureTheory Metric BranchControl ProjectionDrop ThinCollapse FibreMeasure
open scoped Topology ContDiff ENNReal
noncomputable section
namespace ProjectiveDrop
variable {n k : ℕ} {Y : Set (HSpace n)}

theorem meas_proj (n : ℕ) : Measurable (projPt (n := n)) := by
  apply measurable_pi_lambda
  intro i
  unfold projPt
  fun_prop

namespace Atlas
variable (A : Atlas Y k) (ν : Measure (Base k))

/-- Sum all auxiliary sheets. Only the residual is removed. -/
def mass : Measure (HSpace n) :=
  (∑ b, ∑ e, FibreMeasure.trace (A.cover b e) projPt ν).restrict A.Residualᶜ

theorem finite_mass [IsFiniteMeasureOnCompacts ν] : IsFiniteMeasure (A.mass ν) := by
  have a : IsFiniteMeasure (∑ b, ∑ e, FibreMeasure.trace (A.cover b e) projPt ν) :=
    sum_finite _ _ fun _ _ => sum_finite _ _ fun _ _ =>
      finite_trace _ _ (meas_proj _) ν
  unfold mass
  infer_instance

theorem mass_null : A.mass ν A.Residual = 0 := by
  rw [mass,Measure.restrict_apply A.compact_residual.measurableSet,inter_compl_self,measure_empty]

variable {A : Atlas Y k} {b : Fin (n+1)} {e : Axes n k}
  {f : Base k → Base (n+1)} {x : HSpace n}

theorem map_le_mass {W : Set (Base k)} (hW : MeasurableSet W)
    (hf : AEMeasurable (projPt ∘ f) (ν.restrict W))
    (hit : ∀ t ∈ W, ‖t‖ < 2 ∧ (A.cover b e).Good t ∧ f t ∈ (A.cover b e).fibre t ∧
      projPt (f t) ∉ A.Residual) :
    (ν.restrict W).map (projPt ∘ f) ≤ A.mass ν := by
  have h := map_le_cut (A.cover b e) _ (meas_proj _) ν hW f hf
    (fun t ht => ⟨(hit t ht).1,(hit t ht).2.1,(hit t ht).2.2.1⟩)
    A.compact_residual.measurableSet (fun t ht => (hit t ht).2.2.2)
  refine h.trans (Measure.restrict_mono subset_rfl ?_)
  apply Measure.le_iff.mpr
  intro s _
  simp only [Measure.finsetSum_apply]
  exact (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j => FibreMeasure.trace (A.cover b j) projPt ν s)
      (Finset.mem_univ e)).trans
    (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i => ∑ j, FibreMeasure.trace (A.cover i j) projPt ν s)
      (Finset.mem_univ b))

theorem Zone.hit (z : A.Zone b e f x) (hx : x ∈ Y)
    (he : f (readAt b e x) = liftAt b x) :
    ‖readAt b e x‖ < 2 ∧ (A.cover b e).Good (readAt b e x) ∧
      f (readAt b e x) ∈ (A.cover b e).fibre (readAt b e x) ∧
      projPt (f (readAt b e x)) ∉ A.Residual := by
  refine ⟨z.bounds.1,z.2,(A.cover b e).mem_fibre z.2 |>.mpr ?_,?_⟩
  · rw [he]
    exact z.above hx
  · change (projPt ∘ f) (readAt b e x) ∉ A.Residual
    rw [z.fix hx]
    exact fun h => h.2 b e f z

theorem Zone.map_le (z : A.Zone b e f x) (hx : x ∈ Y)
    (active : ∀ᶠ t in 𝓝 (readAt b e x), projPt (f t) ∈ Y) :
    ∃ U ∈ 𝓝 (readAt b e x), IsOpen U ∧ ∀ W ⊆ U, MeasurableSet W →
      AEMeasurable (projPt ∘ f) (ν.restrict W) ∧
      (ν.restrict W).map (projPt ∘ f) ≤ A.mass ν := by
  obtain ⟨U,hu,ou,h0⟩ := _root_.mem_nhds_iff.mp ((z.local_data hx).and active)
  refine ⟨U,ou.mem_nhds h0,ou,fun W hw mw => ?_⟩
  have cont : ContinuousOn (projPt ∘ f) W := by
    intro t ht
    exact (hu (hw ht)).1.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
  have mf := cont.aemeasurable (μ := ν) mw
  refine ⟨mf,map_le_mass (b := b) (e := e) ν mw mf ?_⟩
  intro t ht
  obtain ⟨⟨_,_,_,inv,_,_,_,hz⟩,hy⟩ := hu (hw ht)
  simpa only [inv] using hz.hit hy (hz.1.fits.self_of_nhds hy)

theorem cut_mass [IsFiniteMeasureOnCompacts ν] (A : Atlas Y k)
    {a : AmbientForm (HSpace n) (2*k)}
    (ha : Continuous a) {M : ℝ} (bd : ∀ x, ‖a x‖ ≤ M)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∃ F : HSpace n → HSpace n, ContDiff ℝ ∞ F ∧ (∀ p, dist (F p) p < δ) ∧
      (∀ p ∈ A.Residual, ∀ᶠ z in 𝓝 p, pull F a z = 0) ∧
      Integrable (fun p => ‖pull F a p - a p‖) (A.mass ν) ∧
      (∫ p, ‖pull F a p - a p‖ ∂A.mass ν) < ε := by
  have mf := A.finite_mass ν
  obtain ⟨F,d,m,_,z,i,b⟩ := A.cut (A.mass ν) (A.mass_null ν) ha bd ε δ he hd
  exact ⟨F,d,m,z,i,b⟩

end Atlas
end ProjectiveDrop
end
end

-- ActiveZone
section
open OMA.S_wp_hodge_conjecture
open ProjectivePlots
open Set Filter MeasureTheory Metric BranchControl ProjectionDrop ThinCollapse
open scoped Topology ContDiff ENNReal
noncomputable section
namespace ProjectiveDrop
variable {n k : ℕ} {Y : Set (HSpace n)}
variable {b : Fin (n+1)} {e : Axes n k}
  {f : Base k → Base (n+1)} {x : HSpace n}

theorem in_support_zero {X : Set (HSpace n)} {d : ℕ} (hX : SmoothProj n d X)
    (sub : Y ⊆ X) (sm : SmallSupport n k Y) {η : AmbientForm (HSpace n) (2*k)}
    (test : OffDiagonalTest X d k η) {g : Base k → HSpace n} {y : Base k}
    (cg : ContDiffAt ℝ ∞ g y) (ig : ∀ᶠ t in 𝓝 y, g t ∈ Y)
    (v : Fin (2*k) → Base k) :
    η (g y) (fun i => fderiv ℝ g y (v i)) = 0 := by
  let L : Param (2*k) →L[ℝ] Base k :=
    ∑ i, (ContinuousLinearMap.proj i : Param (2*k) →L[ℝ] ℝ).smulRight (v i)
  let u : Param (2*k) → Base k := fun z => y + L z
  have eq : u 0 = y := by simp [u]
  have cd : ContDiff ℝ ∞ u := contDiff_const.add L.contDiff
  have diff : HasFDerivAt u L 0 := L.hasFDerivAt.const_add y
  let w := fun i => Pi.single (M := fun _ : Fin (2*k) => ℝ) i (1:ℝ)
  have app (i : Fin (2*k)) : L (w i) = v i := by
    simp [L,w,Pi.single_apply,ite_smul]
  have dg : ContDiffAt ℝ ∞ g (u 0) := by rw [eq]; exact cg
  have t : Tendsto u (𝓝 0) (𝓝 y) := by simpa only [eq] using cd.continuous.tendsto 0
  have hit : ∀ᶠ z in 𝓝 (0 : Param (2*k)), (g ∘ u) z ∈ Y := t.eventually ig
  have r := PlotRank.value_zero hX sub sm test (dg.comp 0 cd.contDiffAt) hit w
  rw [((dg.differentiableAt (by simp)).hasFDerivAt.comp 0 diff).fderiv] at r
  simpa only [Function.comp_apply,ContinuousLinearMap.comp_apply,app,eq] using r

namespace Atlas
variable {A : Atlas Y k}

structure Labels (A : Atlas Y k) where
  m : Fin (n+1) → Axes n k → Base k → Base (n+1) → ℂ
  flat : ∀ b e, (A.cover b e).FlatLabels (m b e)
  support : ∀ b e y, (A.cover b e).Good y → ∀ w ∈ (A.cover b e).fibre y,
    m b e y w ≠ 0 → w ∈ ChartSet Y b ∧ select e w = y

def Labels.value (L : Labels A) (b : Fin (n+1)) (e : Axes n k) (x : HSpace n) :=
  L.m b e (readAt b e x) (liftAt b x)

theorem Labels.bound (L : Labels A) :
    ∃ M : ℝ, 0 < M ∧ ∀ b e f x, A.Zone b e f x → x ∈ Y →
      ‖L.value b e x‖ ≤ M := by
  choose S fs hs using fun b e => (A.cover b e).finite_labels (L.flat b e)
  let T := ⋃ b, ⋃ e, S b e
  have fin : T.Finite := finite_iUnion fun b => finite_iUnion (fs b)
  obtain ⟨M,bd⟩ := fin.isCompact.exists_bound_of_continuousOn
    (continuousOn_id (s := T))
  refine ⟨max M 1,one_pos.trans_le (le_max_right _ _),fun b e f x z hx => ?_⟩
  apply le_trans _ (le_max_left _ _)
  exact bd _ (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨e,
    hs b e _ z.2 _ (((A.cover b e).mem_fibre z.2).mpr (z.above hx))⟩⟩)

theorem Zone.active (z : A.Zone b e f x) (hx : x ∈ Y) {L : Labels A}
    (nz : L.value b e x ≠ 0) :
    ∀ᶠ t in 𝓝 (readAt b e x), projPt (f t) ∈ Y ∧
      L.m b e t (f t) = L.value b e x := by
  have pt := ((A.cover b e).mem_fibre z.2).mpr (z.above hx)
  obtain ⟨g,eg,cg,hit,_⟩ := active_graph (L := (select e).toLinearMap) (L.flat b e)
    (L.support b e) z.2 pt nz
  have nzg : g (readAt b e x) ≠ 0 := by rw [eg]; exact lift_nz z.1.room.1
  have cont := (smooth_proj nzg).self_of_nhds.continuousAt.comp cg.continuousAt
  have t : Tendsto (projPt ∘ g) (𝓝 (readAt b e x)) (𝓝 x) := by
    simpa only [Function.comp_apply,eg,proj_lift A.small.1 hx z.1.room.1]
      using cont.tendsto
  filter_upwards [hit,t.eventually z.1.fits] with u hu hf
  have eq : f u = g u := by
    have a := hf hu.1.2
    have inv : liftAt b (projPt (g u)) = g u := (normalized hu.1.1).2.2
    have m : select e (g u) = u := hu.2.1
    simpa only [readAt,Function.comp_apply,inv,m] using a
  rw [eq]
  exact ⟨hu.1.2,hu.2.2⟩

theorem Zone.kill (z : A.Zone b e f x) (hx : x ∈ Y) {L : Labels A}
    (nz : L.value b e x ≠ 0)
    {X : Set (HSpace n)} {d : ℕ} (hX : SmoothProj n d X) (sub : Y ⊆ X)
    {η : AmbientForm (HSpace n) (2*k)} (test : OffDiagonalTest X d k η) :
    ∀ᶠ t in 𝓝 (readAt b e x), ∀ v : Fin (2*k) → Base k,
      η ((projPt ∘ f) t) (fun i => fderiv ℝ (projPt ∘ f) t (v i)) = 0 := by
  have a := (z.active hx nz).mono (fun _ ht => ht.1)
  filter_upwards [z.local_data hx,a.eventually_nhds] with y hy h
  exact in_support_zero hX sub A.small test hy.2.2.2.2.2.2.1 h

end Atlas
end ProjectiveDrop
end
end

-- PatchEstimate
section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section
namespace FibreMeasure
variable {q : ℕ} {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E → E [⋀^Fin q]→L[ℝ] ℂ

def along (a : Form E q) (G : D → E) (v : Fin q → D) (t : D) : ℂ :=
  a (G t) (fun i => fderiv ℝ G t (v i))

def factor (v : Fin q → D) (C : ℝ) := ∏ i, C * ‖v i‖

omit [NormedSpace ℝ D] in
theorem factor_nonneg (v : Fin q → D) {C : ℝ} (h : 0 ≤ C) : 0 ≤ factor v C :=
  Finset.prod_nonneg fun _ _ => mul_nonneg h (norm_nonneg _)

theorem along_bound {a : Form E q} {G : D → E} (v : Fin q → D)
    {C : ℝ} {t : D} (h : ‖fderiv ℝ G t‖ ≤ C) :
    ‖along a G v t‖ ≤ factor v C * ‖a (G t)‖ := by
  rw [mul_comm]
  exact (a (G t)).le_opNorm_mul_prod_of_le (fun i =>
    ((fderiv ℝ G t).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

variable [MeasurableSpace E] [MeasurableSpace D] {μ : Measure E} {ν : Measure D}

/-- Pointwise comparison followed by domination of the pushed-forward measure. -/
theorem patch_estimate (v : Fin q → D) (a : Form E q)
    {G : D → E} {W : Set D} (mw : MeasurableSet W)
    (ag : AEMeasurable G (ν.restrict W)) (le : (ν.restrict W).map G ≤ μ)
    {w : E → ℝ} (p : ∀ x, 0 ≤ w x)
    (it : Integrable (fun x => w x * ‖a x‖) μ)
    {m : ℂ} {M : ℝ} (hm : ‖m‖ ≤ M)
    {C : ℝ} (hc : 0 ≤ C) (bd : ∀ t ∈ W, ‖fderiv ℝ G t‖ ≤ C)
    {c : D → ℂ} (eq : ∀ t ∈ W, c t = w (G t) • along a G v t) :
    ‖m * ∫ t in W, c t ∂ν‖ ≤ (M * factor v C) * ∫ x, w x * ‖a x‖ ∂μ := by
  have pos (x : E) := mul_nonneg (p x) (norm_nonneg (a x))
  have ig : Integrable (fun t => w (G t) * ‖a (G t)‖) (ν.restrict W) :=
    (it.mono_measure le).comp_aemeasurable ag
  have h := map_integral_le ag le it pos
  have hk := factor_nonneg v hc
  rw [norm_mul,mul_assoc M]
  refine mul_le_mul hm ?_ (norm_nonneg _) ((norm_nonneg _).trans hm)
  apply le_trans _ (mul_le_mul_of_nonneg_left h hk)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ig.const_mul _)
  filter_upwards [ae_restrict_mem mw] with t ht
  rw [eq t ht,norm_smul,Real.norm_of_nonneg (p _),mul_left_comm (factor v C)]
  exact mul_le_mul_of_nonneg_left (along_bound v (bd t ht)) (p _)

end FibreMeasure
end
end

-- LocalEstimate
section
open OMA.S_wp_hodge_conjecture
open Set Filter MeasureTheory Metric BranchControl ProjectionDrop ThinCollapse FibreMeasure
open scoped Topology ContDiff ENNReal
noncomputable section
namespace ProjectiveDrop
variable {n k : ℕ} {Y : Set (HSpace n)}

/-- Vanishing on locally supported plots, with pointwise smoothness. -/
def Kills (Y : Set (HSpace n)) (k : ℕ) (a : Form (HSpace n) (2*k)) :=
  ∀ (G : Base k → HSpace n) (t : Base k), ContDiffAt ℝ ∞ G t →
    (∀ᶠ u in 𝓝 t, G u ∈ Y) → ∀ v : Fin (2*k) → Base k, along a G v t = 0

theorem test_kills {X : Set (HSpace n)} {d : ℕ} (hX : SmoothProj n d X)
    (sub : Y ⊆ X) (sm : SmallSupport n k Y) {η : AmbientForm (HSpace n) (2*k)}
    (test : OffDiagonalTest X d k η) : Kills Y k η :=
  fun _ _ h hi => in_support_zero hX sub sm test h hi

namespace Atlas
variable {A : Atlas Y k} (ν : Measure (Base k)) (L : Labels A)
  (v : Fin (2*k) → Base k)

/-- A uniform estimate for all sufficiently small pieces. The same constant works
with every measurable weight and every ambient form d. -/
theorem local_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ b e f x, A.Zone b e f x → x ∈ Y →
      ∃ U ∈ 𝓝 (readAt b e x), IsOpen U ∧
      ∀ W ⊆ U, MeasurableSet W → ∀ (w : HSpace n → ℝ), (∀ z, 0 ≤ w z) →
      ∀ (d : Form (HSpace n) (2*k)), Integrable (fun z => w z * ‖d z‖) (A.mass ν) →
      ∀ (c : Base k → ℂ),
        (∀ t ∈ W, projPt (f t) ∈ Y →
          c t = w (projPt (f t)) • along d (projPt ∘ f) v t) →
        ‖L.value b e x * ∫ t in W, c t ∂ν‖ ≤ K * ∫ z, w z * ‖d z‖ ∂A.mass ν := by
  obtain ⟨C,pc,bc⟩ := sheet_bound n k
  obtain ⟨M,pm,bm⟩ := L.bound
  let K := max 1 (M * factor v C)
  have pk : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨K,pk,fun b e f x hz hx => ?_⟩
  by_cases nz : L.value b e x = 0
  · refine ⟨univ,univ_mem,isOpen_univ,fun W _ _ w pw d _ c _ => ?_⟩
    rw [nz,zero_mul,norm_zero]
    exact mul_nonneg pk.le (integral_nonneg fun _ => mul_nonneg (pw _) (norm_nonneg _))
  have hit := (hz.active hx nz).mono (fun _ ht => ht.1)
  obtain ⟨V,hV,oV,hmap⟩ := hz.map_le ν hx hit
  obtain ⟨U,hu,ou,h0⟩ := _root_.mem_nhds_iff.mp ((hz.local_data hx).and hit)
  refine ⟨U ∩ V,inter_mem (ou.mem_nhds h0) hV,ou.inter oV,?_⟩
  intro W hw mw w pw d it c hc
  obtain ⟨me,le⟩ := hmap W (hw.trans inter_subset_right) mw
  have bd : ∀ t ∈ W, ‖fderiv ℝ (projPt ∘ f) t‖ ≤ C := by
    intro t ht
    obtain ⟨⟨_,one,s,_,df,db,_⟩,_⟩ := hu (hw ht).1
    exact bc _ _ _ one s.le df db
  exact (patch_estimate v d mw me le pw it (bm _ _ _ _ hz hx) pc.le bd
    (fun t ht => hc t ht (hu (hw ht).1).2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (integral_nonneg fun _ => mul_nonneg (pw _) (norm_nonneg _)))

end Atlas
end ProjectiveDrop
end
end

-- ClosedGerm
section
open Filter Set MeasureTheory FibreMeasure
open scoped Topology ContDiff
noncomputable section
namespace ClosedPeriod
variable {q : ℕ}
variable {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

-- Evaluation induction reused from the earlier simplex Stokes verification.
lemma eval_smooth {n : ℕ} {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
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

def back (f : E → D) (a : Form D q) : Form E q :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem back_c1 [FiniteDimensional ℝ E] {f : E → D} (d : ContDiff ℝ ∞ f)
    {a : Form D q} (s : ContDiff ℝ 1 a) : ContDiff ℝ 1 (back f a) := by
  apply from_evaluations
  intro v
  have df : ContDiff ℝ 1 (fderiv ℝ f) := d.fderiv_right (by decide)
  have df' := s.comp (contDiff_infty.mp d 1)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) df'
    (fun i => df.clm_apply contDiff_const)

theorem back_comp {f : E → D} {g : D → B} (a : Form B q) {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    back (g ∘ f) a x = back f (back g a) x := by
  unfold back
  rw [fderiv_comp x dg df]
  rfl

theorem back_eq {f g : E → D} (a : Form D q) {x : E} (h : f =ᶠ[𝓝 x] g) :
    back f a x = back g a x := by
  simp only [back,h.self_of_nhds,h.fderiv_eq]

def ClosedNear (Y : Set E) (a : Form E q) : Prop :=
  ∀ x ∈ Y, ∀ᶠ z in 𝓝 x, extDeriv a z = 0

def Dead (a : Form E q) (x : E) : Prop :=
  ∀ᶠ z in 𝓝 x, a z = 0

structure Germ (Y : Set E) (a : Form E q) : Prop where
  c1 : ContDiff ℝ 1 a
  closed : ClosedNear Y a

theorem closed_top [FiniteDimensional ℝ D] (dim : Module.finrank ℝ D = q)
    (a : Form D q) (x : D) : extDeriv a x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply (extDeriv a x).toAlternatingMap.map_linearDependent v
  intro hi
  have h := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,dim] at h
  exact (Nat.not_succ_le_self _) h

theorem d_back {a : Form D q} (s : ContDiff ℝ 1 a)
    {f : E → D} (d : ContDiff ℝ ∞ f) {x : E} (h : extDeriv a (f x) = 0) :
    extDeriv (back f a) x = 0 := by
  unfold back
  rw [extDeriv_pullback (s.differentiable one_ne_zero _) d.contDiffAt (by simp; decide),h]
  rfl

theorem Germ.pull [FiniteDimensional ℝ E] {Y : Set E} {Z : Set D}
    {a : Form D q} (s : Germ Z a)
    {f : E → D} (d : ContDiff ℝ ∞ f) (hf : MapsTo f Y Z) :
    Germ Y (back f a) := by
  refine ⟨back_c1 d s.c1, fun x hx => ?_⟩
  filter_upwards [(d.continuous.tendsto _).eventually (s.closed _ (hf hx))] with z hz
  exact d_back s.c1 d hz

theorem Germ.sub {Y : Set E} {a c : Form E q} (s : Germ Y a) (t : Germ Y c) :
    Germ Y (a-c) := by
  refine ⟨s.c1.sub t.c1,fun x hx => ?_⟩
  filter_upwards [s.closed x hx,t.closed x hx] with z hs ht
  rw [sub_eq_add_neg,← neg_one_smul ℝ c,extDeriv_add (s.c1.differentiable one_ne_zero z)
    ((t.c1.differentiable one_ne_zero z).const_smul (-1:ℝ)),hs,extDeriv_smul,ht,
    smul_zero,add_zero]

end ClosedPeriod
end
end

-- ProbeCutoff
section
open Filter Set MeasureTheory FibreMeasure
open scoped Topology ContDiff
noncomputable section
namespace ClosedPeriod
variable {q : ℕ}
variable {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {Y : Set E} {x : E} {p : E → D} {y : D}

def Near {E F : Type*} [TopologicalSpace E] [Zero F] (f : E → F) (x : E) :=
  ∀ᶠ z in 𝓝 x, f z = 0

theorem bump [FiniteDimensional ℝ E] {V : Set E} (h : V ∈ 𝓝 x) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ᶠ z in 𝓝 x, u z = 1) ∧
      (∀ z ∉ V, Near u z) := by
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp h
  obtain ⟨v,dv,cv,bv,one,off⟩ :=
    ThinCollapse.cutoff (isCompact_singleton (x := x)) oU (singleton_subset_iff.mpr hx)
  refine ⟨fun z => v z * v z,dv.mul dv,cv.mul_right,?_,
    (one x rfl).mono fun z hz => by simp [hz],?_⟩
  · intro z
    refine ⟨mul_self_nonneg _,?_⟩
    have le := mul_le_mul (bv z) (bv z) (norm_nonneg _) zero_le_one
    simpa [Real.norm_eq_abs,← abs_mul,abs_of_nonneg (mul_self_nonneg (v z))] using le
  intro z hz
  exact (off z (mt (@hU z) hz)).mono fun w hw => by simp [hw]

theorem extend [FiniteDimensional ℝ E] {g : E → D} (d : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z) :
    ∃ r : E → D, ContDiff ℝ ∞ r ∧ r =ᶠ[𝓝 x] g := by
  obtain ⟨u,du,_,_,one,off⟩ := bump (V := {z | ContDiffAt ℝ ∞ g z}) d
  refine ⟨fun z => u z • g z,contDiff_iff_contDiffAt.mpr ?_,
    one.mono fun z hz => by simp [hz]⟩
  intro z
  by_cases h : ContDiffAt ℝ ∞ g z
  · exact du.contDiffAt.smul h
  · exact (contDiffAt_const (c := (0:D))).congr_of_eventuallyEq
      ((off z h).mono fun w hw => by simp [hw])

structure Probe (Y : Set E) (p : E → D) (x : E) where
  r : E → D
  gate : E → ℝ
  dr : ContDiff ℝ ∞ r
  dg : ContDiff ℝ ∞ gate
  pos : ∀ z, 0 ≤ gate z ∧ gate z ≤ 1
  agree : r =ᶠ[𝓝 x] p
  one : ∀ᶠ z in 𝓝 x, gate z = 1
  separates : ∀ z ∈ Y, r z = p x → z ≠ x → Near gate z

namespace Probe

variable (P : Probe Y p x)

def insert (a : Form D q) : Form E q := fun z => P.gate z • back P.r a z

theorem c1 [FiniteDimensional ℝ E] {a : Form D q} (s : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (P.insert a) :=
  (contDiff_infty.mp P.dg 1).smul (back_c1 P.dr s)

theorem isolate (c : IsCompact Y) {V : Set E} (v : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 (p x), IsOpen U ∧
      ∀ z ∈ Y, z ∈ V ∨ Near P.gate z ∨ P.r z ∉ U := by
  obtain ⟨W,hw,ow,xw⟩ := mem_nhds_iff.mp v
  let J := (Y ∩ tsupport P.gate) ∩ Wᶜ
  have kj : IsCompact J := (c.inter_right (isClosed_tsupport _)).inter_right ow.isClosed_compl
  have m : p x ∉ P.r '' J := by
    rintro ⟨z,⟨⟨hy,hs⟩,hz⟩,eq⟩
    have ne : z ≠ x := fun e => hz (e.symm ▸ xw)
    exact (notMem_tsupport_iff_eventuallyEq.mpr (P.separates z hy eq ne)) hs
  have co := (kj.image P.dr.continuous).isClosed.isOpen_compl
  refine ⟨_,co.mem_nhds m,co,fun z hz => ?_⟩
  by_cases zW : z ∈ W
  · exact Or.inl (hw zW)
  by_cases zg : z ∈ tsupport P.gate
  · exact Or.inr (Or.inr (notMem_compl_iff.mpr ⟨z,⟨⟨hz,zg⟩,zW⟩,rfl⟩))
  exact Or.inr (Or.inl (notMem_tsupport_iff_eventuallyEq.mp zg))

theorem dead {a : Form D q} {z : E} (h : Near P.gate z ∨ Near a (P.r z)) :
    Dead (P.insert a) z := by
  rcases h with h | h
  · exact h.mono fun w hw => by
      apply ContinuousAlternatingMap.ext; intro v
      change P.gate w • back P.r a w v = (0:ℂ)
      rw [hw,zero_smul]
  · filter_upwards [(P.dr.continuous.tendsto z).eventually h] with w hw
    have eq : back P.r a w = 0 := by unfold back; rw [hw];rfl
    apply ContinuousAlternatingMap.ext; intro v
    change P.gate w • back P.r a w v = (0:ℂ)
    rw [eq]; exact smul_zero _

theorem dead_closed {a : Form E q} {z : E} (h : Dead a z) :
    ∀ᶠ w in 𝓝 z, extDeriv a w = 0 := by
  filter_upwards [h.eventually_nhds] with w hw
  have eq : a =ᶠ[𝓝 w] 0 := hw
  rw [eq.extDeriv_eq]
  simp [extDeriv]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem ready [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] (c : IsCompact Y) (dim : Module.finrank ℝ D = q) :
    ∃ U ∈ 𝓝 (p x), IsOpen U ∧
      ∀ a : Form D q, ContDiff ℝ 1 a → (∀ z ∉ U, Near a z) → Germ Y (P.insert a) := by
  let V := {z | ∀ᶠ w in 𝓝 z, P.gate w = 1}
  obtain ⟨U,hu,ou,h⟩ := P.isolate c (V := V) P.one.eventually_nhds
  refine ⟨U,hu,ou,fun a s ha => ⟨P.c1 s,fun z hz => ?_⟩⟩
  rcases h z hz with hv | ht
  · have eq : P.insert a =ᶠ[𝓝 z] back P.r a := by
      filter_upwards [show ∀ᶠ w in 𝓝 z, P.gate w = 1 from hv] with w hw
      rw [insert,hw]; exact one_smul ℝ _
    filter_upwards [eq.eventuallyEq_nhds] with w hw
    rw [hw.extDeriv_eq]
    exact d_back s P.dr (closed_top dim _ _)
  · exact dead_closed (P.dead (ht.imp_right (ha _)))

end Probe
end ClosedPeriod
end
end

-- LocalCollar
section
open Filter Set MeasureTheory FibreMeasure
open scoped Topology ContDiff
noncomputable section
namespace ClosedPeriod
variable {q : ℕ}
variable {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {Y : Set E} {x : E} {p : E → D} {G : D → E}

/-- A deformation which agrees with the section at every point where the gate matters. -/
structure Collar (Y : Set E) (p : E → D) (G : D → E) (x : E) where
  probe : Probe Y p x
  g : D → E
  dg : ContDiff ℝ ∞ g
  useG : g =ᶠ[𝓝 (p x)] G
  r : E → E
  dr : ContDiff ℝ ∞ r
  fix : ∀ z ∈ Y, r z = z
  rule : ∀ z, Near probe.gate z ∨ r =ᶠ[𝓝 z] g ∘ probe.r

theorem collar [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] (hx : x ∈ Y)
    (dp : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ p z)
    (dg : ∀ᶠ t in 𝓝 (p x), ContDiffAt ℝ ∞ G t)
    (hf : ∀ᶠ z in 𝓝 x, z ∈ Y → G (p z) = z) :
    Nonempty (Collar Y p G x) := by
  obtain ⟨s,ds,es⟩ := extend dp
  obtain ⟨g,dg,eg⟩ := extend dg
  have ok : ∀ᶠ z in 𝓝 x, z ∈ Y → g (s z) = z := by
    filter_upwards [es, (dp.self_of_nhds.continuousAt.tendsto.eventually eg),hf]
      with z sz gz hz
    intro hy
    rw [sz,gz,hz hy]
  obtain ⟨b,db,_,_,one,off⟩ := bump (x := x) (V := {z | z ∈ Y → g (s z) = z}) ok
  let r (z : E) := z + b z • (g (s z) - z)
  have dr : ContDiff ℝ ∞ r := contDiff_id.add (db.smul ((dg.comp ds).sub contDiff_id))
  have fix (z) (hz : z ∈ Y) : r z = z := by
    by_cases eq : g (s z) = z
    · simp [r,eq]
    · have z0 : b z = 0 := (off z (fun h => eq (h hz))).self_of_nhds
      simp [r,z0]
  let V := {z | ∀ᶠ u in 𝓝 z, b u = 1}
  obtain ⟨u,du,_,pu,au,ou⟩ := bump (x := x) (V := V) one.eventually_nhds
  have on (z : E) (hz : z ∈ V) : r =ᶠ[𝓝 z] g ∘ s := by
    filter_upwards [show ∀ᶠ w in 𝓝 z, b w = 1 from hz] with w hw
    simp [r,hw]
  have sep (z) (hz : z ∈ Y) (eq : s z = p x) (ne : z ≠ x) : Near u z := by
    apply ou
    intro h
    have ee : g (s z) = z := (on z h).self_of_nhds.symm.trans (fix _ hz)
    rw [eq,eg.self_of_nhds,hf.self_of_nhds hx] at ee
    exact ne ee.symm
  let P : Probe Y p x := ⟨s,u,ds,du,pu,es,au,sep⟩
  exact ⟨P,g,dg,eg,r,dr,fix,fun z => or_iff_not_imp_left.mpr
    (fun hn => on _ (not_not.mp (mt (ou z) hn)))⟩

namespace Collar
variable (R : Collar Y p G x)

def weight (a : D → ℝ) (z : E) : ℝ := R.probe.gate z * a (R.probe.r z)

def slice (a : D → ℝ) (η : Form E q) : Form D q := fun t => a t • back R.g η t

theorem slice_c1 [FiniteDimensional ℝ D] {a : D → ℝ} (da : ContDiff ℝ ∞ a)
    {η : Form E q} (s : ContDiff ℝ 1 η) : ContDiff ℝ 1 (R.slice a η) :=
  (contDiff_infty.mp da 1).smul (back_c1 R.dg s)

theorem slice_off {a : D → ℝ} {y : D} (ha : Near a y) (η : Form E q) :
    Near (R.slice a η) y := by
  filter_upwards [ha] with z hz
  apply ContinuousAlternatingMap.ext
  intro v
  change a z • back R.g η z v = (0:ℂ)
  rw [hz,zero_smul]

theorem weight_smooth {a : D → ℝ} (da : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (R.weight a) := R.probe.dg.mul (da.comp R.probe.dr)

theorem weight_bounds {a : D → ℝ} (h : ∀ t, 0 ≤ a t ∧ a t ≤ 1) (z : E) :
    0 ≤ R.weight a z ∧ R.weight a z ≤ 1 :=
  ⟨mul_nonneg (R.probe.pos z).1 (h _).1,
    (mul_le_of_le_one_right (R.probe.pos z).1 (h _).2).trans (R.probe.pos z).2⟩

theorem weight_one {a : D → ℝ} (h : ∀ᶠ t in 𝓝 (p x), a t = 1) :
    ∀ᶠ z in 𝓝 x, R.weight a z = 1 := by
  have hr := R.probe.dr.continuous.tendsto x
  rw [R.probe.agree.self_of_nhds] at hr
  filter_upwards [R.probe.one,hr.eventually h] with z hz he
  rw [weight,hz,he,one_mul]

theorem weight_graph (eq : G (p x) = x) :
    ∀ᶠ t in 𝓝 (p x), G t ∈ Y → R.probe.r (G t) = t →
      ∀ a, R.weight a (G t) = a t := by
  · have t : Tendsto G (𝓝 (p x)) (𝓝 x) := by
      have c := (R.dg.continuous.continuousAt.congr R.useG).tendsto
      rwa [eq] at c
    filter_upwards [t.eventually R.probe.one] with u hu
    intro _ h a
    rw [weight,h,hu,one_mul]

theorem insert_eq (a : D → ℝ) (η : Form E q) (z : E) :
    R.probe.insert (R.slice a η) z = R.weight a z • back R.r η z := by
  apply ContinuousAlternatingMap.ext
  intro v
  change R.probe.gate z • (a (R.probe.r z) •
    (back R.probe.r (back R.g η) z v)) = (R.probe.gate z * a (R.probe.r z)) •
    (back R.r η z v)
  rcases R.rule z with h | h
  · rw [h.self_of_nhds,zero_smul,zero_mul,zero_smul]
  · rw [back_eq η h, back_comp η (R.probe.dr.differentiable (by simp) _)
      (R.dg.differentiable (by simp) _),mul_smul]

end Collar
end ClosedPeriod
end
end

-- PairingAction
section
open Filter Set MeasureTheory FibreMeasure
open scoped Topology ContDiff
noncomputable section
namespace ClosedPeriod
variable {q : ℕ}
variable {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {Y : Set E} {x : E} {p : E → D} {G : D → E}

/-- A pairing on germs of closed forms. Data on non-closed inputs are immaterial. -/
structure Pairing (Y : Set E) (q : ℕ) where
  value : Form E q → ℂ
  zero : ∀ a, Germ Y a → (∀ z ∈ Y, Dead a z) → value a = 0
  sub : ∀ a b, Germ Y a → Germ Y b → value (a-b) = value a - value b
  fixed : ∀ a, Germ Y a → ∀ r : E → E, ContDiff ℝ ∞ r → (∀ z ∈ Y, r z = z) →
    value (back r a) = value a
  small : ∀ a, Germ Y a → ∃ δ : ℝ, 0 < δ ∧ ∀ r : E → E, ContDiff ℝ ∞ r →
    (∀ z, dist (r z) z < δ) → Germ Y (back r a) ∧ value (back r a) = value a

def Represents [MeasurableSpace D] (T : Pairing Y q) (ν : Measure D) (v : Fin q → D)
    (p : E → D) (x : E) (m : ℂ) : Prop :=
  ∀ P : Probe Y p x, ∃ U ∈ 𝓝 (p x), ∀ W ⊆ U, IsOpen W →
    ∀ a : Form D q, ContDiff ℝ 1 a → (∀ t ∉ W, Near a t) →
      T.value (P.insert a) = m * ∫ t in W, a t v ∂ν

/-- The comparison is only on smooth plots landing locally in the support. -/
def Agrees (Y : Set E) (v : Fin q → D) (a : Form E q) (w : E → ℝ) (d : Form E q) :=
  ∀ (g : D → E) (t : D), ContDiffAt ℝ ∞ g t → (∀ᶠ u in 𝓝 t, g u ∈ Y) →
    along a g v t = w (g t) • along d g v t

variable {a d : Form E q} {w : E → ℝ} {v : Fin q → D}

theorem fixed_along {r : E → E} (dr : ContDiff ℝ ∞ r) (fix : ∀ z ∈ Y, r z = z)
    (θ : Form E q) (t : D) (dg : ContDiffAt ℝ ∞ G t)
    (hit : ∀ᶠ u in 𝓝 t, G u ∈ Y) :
    along (back r θ) G v t = along θ G v t := by
  have eq : r ∘ G =ᶠ[𝓝 t] G := hit.mono fun _ hz => fix _ hz
  change back G (back r θ) t v = back G θ t v
  rw [← back_comp θ (dg.differentiableAt (by simp)) (dr.differentiable (by simp) _),
    back_eq θ eq]

namespace Collar
variable (R : Collar Y p G x)

def rest (u : D → ℝ) (a : Form E q) :=
  back R.r a - R.probe.insert (R.slice u a)

theorem rest_eq (u : D → ℝ) (a : Form E q) (z : E) :
    R.rest u a z = (1 - R.weight u z) • back R.r a z := by
  rw [rest,Pi.sub_apply,R.insert_eq]
  apply ContinuousAlternatingMap.ext
  intro v
  change back R.r a z v - R.weight u z • back R.r a z v =
    (1 - R.weight u z) • back R.r a z v
  rw [sub_smul,one_smul]

theorem preserves (u : D → ℝ) {z : E} (hz : z ∈ Y) (h : Dead a z) :
    Dead (R.rest u a) z := by
  have t := R.dr.continuous.tendsto z
  rw [R.fix z hz] at t
  filter_upwards [t.eventually h] with z' hz'
  apply ContinuousAlternatingMap.ext
  intro v
  rw [R.rest_eq]
  change (1 - R.weight u z') • a (R.r z') _ = (0:ℂ)
  rw [hz']
  exact smul_zero _

theorem clears {u : D → ℝ} {z : E} (h : ∀ᶠ y in 𝓝 z, R.weight u y = 1) (a : Form E q) :
    Dead (R.rest u a) z := by
  filter_upwards [h] with y hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [R.rest_eq,hy,sub_self]
  change (0:ℝ) • back R.r a y v = (0:ℂ)
  rw [zero_smul]

theorem agrees (u : D → ℝ) (h : Agrees Y v a w d) :
    Agrees Y v (R.rest u a) (fun z => (1-R.weight u z)*w z) d := by
  intro g t dg hit
  unfold along
  rw [R.rest_eq]
  change (1-R.weight u (g t)) • along (back R.r a) g v t =
    ((1-R.weight u (g t))*w (g t)) • along d g v t
  rw [fixed_along R.dr R.fix a t dg hit,h g t dg hit,mul_smul]

theorem local_weight (eq : G (p x) = x)
    (inv : ∀ᶠ t in 𝓝 (p x), p (G t) = t)
    (dg : ∀ᶠ t in 𝓝 (p x), ContDiffAt ℝ ∞ G t) :
    ∀ᶠ t in 𝓝 (p x), ∀ (a d : Form E q) (u : D → ℝ) (w : E → ℝ),
      Agrees Y v a w d → (∀ᶠ s in 𝓝 t, G s ∈ Y) →
      R.slice u a t v = (R.weight u (G t) * w (G t)) • along d G v t := by
  have c := dg.self_of_nhds.continuousAt.tendsto
  rw [eq] at c
  filter_upwards [R.useG.eventuallyEq_nhds,R.weight_graph eq,inv,dg,
    c.eventually R.probe.agree] with t ht wt it dt pt
  intro a d u w h hit
  change u t • back R.g a t v = _
  rw [back_eq a ht,wt hit.self_of_nhds (pt.trans it) u,mul_smul]
  exact congrArg (u t • ·) (h _ _ dt hit)

end Collar
end ClosedPeriod
end
end

-- WeightedSteps
section
open Filter Set MeasureTheory FibreMeasure
open scoped Topology ContDiff
noncomputable section
namespace ClosedPeriod
variable {q : ℕ}
variable {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {Y : Set E} {x : E} {p : E → D} {G : D → E}
variable [MeasurableSpace E] [MeasurableSpace D]

structure State (Y : Set E) (v : Fin q → D) (d : Form E q) where
  a : Form E q
  germ : Germ Y a
  w : E → ℝ
  mw : Measurable w
  bounds : ∀ z, 0 ≤ w z ∧ w z ≤ 1
  tang : Agrees Y v a w d

variable {v : Fin q → D} {d : Form E q} {μ : Measure E} {K : ℝ}

def StableStep (T : Pairing Y q) (v : Fin q → D) (d : Form E q)
    (K : ℝ) (μ : Measure E) (x : E) : Prop :=
  ∃ V ∈ 𝓝 x, ∀ s : State Y v d, ∃ s' : State Y v d,
    (∀ z ∈ Y, Dead s.a z → Dead s'.a z) ∧ (∀ z ∈ V, Dead s'.a z) ∧
    ‖T.value s.a‖ + K * (∫ z, s'.w z * ‖d z‖ ∂μ) ≤
      ‖T.value s'.a‖ + K * (∫ z, s.w z * ‖d z‖ ∂μ)

omit [MeasurableSpace D] in
theorem local_to_global (T : Pairing Y q) (c : IsCompact Y) (pk : 0 ≤ K)
    (s : State Y v d)
    (loc : ∀ x ∈ Y, ¬ Dead s.a x → StableStep T v d K μ x) :
    ‖T.value s.a‖ ≤ K * ∫ z, s.w z * ‖d z‖ ∂μ := by
  classical
  have op : IsOpen {z | Dead s.a z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (show ∀ᶠ w in 𝓝 z, s.a w = 0 from hz).eventually_nhds
  let A := Y ∩ {z | Dead s.a z}ᶜ
  have ca : IsCompact A := c.inter_right op.isClosed_compl
  choose V nv step using (fun x (hx : x ∈ A) => loc x hx.1 hx.2)
  obtain ⟨l,cov⟩ := ca.elim_nhds_subcover' V nv
  suffices ∀ (u : Finset A) (r : State Y v d),
      (∀ z ∈ Y, ¬Dead r.a z → ∃ i ∈ u, z ∈ V i.val i.property) →
      ‖T.value r.a‖ ≤ K * ∫ z, r.w z * ‖d z‖ ∂μ by
    apply this l s
    intro z hz hn
    obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp (cov ⟨hz,hn⟩)
    exact ⟨i,hi,hv⟩
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro r h
    have dead : ∀ z ∈ Y, Dead r.a z := by
      intro z hz
      by_contra hn
      obtain ⟨_,e,_⟩ := h z hz hn
      exact (Finset.notMem_empty _ e).elim
    rw [T.zero _ r.germ dead,norm_zero]
    exact mul_nonneg pk (integral_nonneg fun z => mul_nonneg (r.bounds z).1 (norm_nonneg _))
  | @insert i u hi ih =>
    intro r h
    obtain ⟨t,prev,more,le⟩ := step _ i.property r
    have next : ∀ z ∈ Y, ¬Dead t.a z → ∃ j ∈ u, z ∈ V j.val j.property := by
      intro z hz hn
      obtain ⟨j,hj,hv⟩ := h z hz (mt (prev z hz) hn)
      rcases Finset.mem_insert.mp hj with e|mem
      · subst j; exact (hn (more z hv)).elim
      exact ⟨j,mem,hv⟩
    exact le_of_add_le_add_right
      (le.trans ((add_le_add_left (ih t next) _).trans_eq (add_comm _ _)))

def LocalBound (Y : Set E) (v : Fin q → D) (K : ℝ) (μ : Measure E)
    (ν : Measure D) (G : D → E) (y : D) (m : ℂ) :=
  ∃ U ∈ 𝓝 y, ∀ W ⊆ U, IsOpen W →
    ∀ w : E → ℝ, (∀ z, 0 ≤ w z) →
    ∀ d : Form E q, Integrable (fun z => w z * ‖d z‖) μ →
    ∀ c : D → ℂ,
      (∀ t ∈ W, (∀ᶠ u in 𝓝 t, G u ∈ Y) → c t = w (G t) • along d G v t) →
      ‖m * ∫ t in W, c t ∂ν‖ ≤ K * ∫ z, w z * ‖d z‖ ∂μ

end ClosedPeriod
end
end

-- LocalTransition
section
open Filter Set MeasureTheory FibreMeasure
open scoped Topology ContDiff
noncomputable section
namespace ClosedPeriod
variable {q : ℕ}
variable {E D B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {Y : Set E} {x : E} {p : E → D} {G : D → E}
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
variable {v : Fin q → D} {d : Form E q} {μ : Measure E} {ν : Measure D} {K : ℝ}
variable {m : ℂ} {T : Pairing Y q}

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem split_weight {h w : E → ℝ} (pos : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (mw : Measurable w) {u : E → ℝ} (pu : ∀ z, 0 ≤ u z ∧ u z ≤ 1) (mu : Measurable u)
    (it : Integrable h μ) :
    Integrable (fun z => (u z * w z)*h z) μ ∧
      (∫ z, (u z * w z)*h z ∂μ) + (∫ z, ((1-u z)*w z)*h z ∂μ) =
        ∫ z, w z * h z ∂μ := by
  have iw := it.bdd_mul (c := 1) mw.aestronglyMeasurable (Eventually.of_forall fun z =>
    (Real.norm_of_nonneg (pos z).1).le.trans (pos z).2)
  have ip : Integrable (fun z => (u z * w z)*h z) μ := by
    simp only [mul_assoc]
    exact iw.bdd_mul (c := 1) mu.aestronglyMeasurable (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (pu z).1).le.trans (pu z).2)
  have eq : (fun z => ((1-u z)*w z)*h z) =
      fun z => w z*h z - (u z*w z)*h z := by
    funext z; ring
  refine ⟨ip,?_⟩
  rw [eq,integral_sub iw ip]
  exact add_sub_cancel _ _

omit [BorelSpace D] in
theorem transition (c : IsCompact Y) (dim : Module.finrank ℝ D = q)
    (hx : x ∈ Y) (it : Integrable (fun z => ‖d z‖) μ)
    (rep : Represents T ν v p x m)
    (bound : LocalBound Y v K μ ν G (p x) m)
    (dp : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ p z)
    (dg : ∀ᶠ t in 𝓝 (p x), ContDiffAt ℝ ∞ G t)
    (inv : ∀ᶠ t in 𝓝 (p x), p (G t) = t)
    (hf : ∀ᶠ z in 𝓝 x, z ∈ Y → G (p z) = z) :
    StableStep T v d K μ x := by
  obtain ⟨R⟩ := collar hx dp dg hf
  obtain ⟨U,hu,law⟩ := rep R.probe
  obtain ⟨V,hv,_,ready⟩ := R.probe.ready c dim
  obtain ⟨J,hj,bd⟩ := bound
  have wt := R.local_weight (v := v) (hf.self_of_nhds hx) inv dg
  obtain ⟨W,hw,ow,h0⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem hv (inter_mem hj wt)))
  obtain ⟨u,du,_,pu,au,ou⟩ := bump (ow.mem_nhds h0)
  have near := (R.weight_one au).eventually_nhds
  refine ⟨_, near,fun s => ?_⟩
  have sc := R.slice_c1 du s.germ.c1
  have sz : ∀ t ∉ W, Near (R.slice u s.a) t := fun t ht => R.slice_off (ou t ht) s.a
  have g1 := ready (R.slice u s.a) sc (fun t ht =>
    sz t fun hw' => ht (hw hw').2.1)
  have g2 := s.germ.pull R.dr (show MapsTo R.r Y Y from
    fun z hz => (R.fix _ hz).symm ▸ hz)
  have eq := law W (fun t ht => (hw ht).1) ow (R.slice u s.a) sc sz
  have mu := (R.weight_smooth du).continuous.measurable
  have pb := R.weight_bounds pu
  let r : State Y v d := {
    a := R.rest u s.a
    germ := g2.sub g1
    w := fun z => (1-R.weight u z)*s.w z
    mw := (measurable_const.sub mu).mul s.mw
    bounds := fun z => ⟨mul_nonneg (sub_nonneg.mpr (pb z).2) (s.bounds z).1,
      (mul_le_of_le_one_left (s.bounds z).1
        (sub_le_self _ (pb z).1)).trans (s.bounds z).2⟩
    tang := R.agrees u s.tang }
  refine ⟨r,fun _ hy => R.preserves u hy,fun _ h => R.clears h _,?_⟩
  obtain ⟨pay,total⟩ := split_weight s.bounds s.mw pb mu it
  have cost : ‖T.value (R.probe.insert (R.slice u s.a))‖ ≤
      K * ∫ z, (R.weight u z * s.w z) * ‖d z‖ ∂μ := by
    rw [eq]
    exact bd W (fun z hz => (hw hz).2.2.1) ow _ (fun z =>
      mul_nonneg (pb z).1 (s.bounds z).1) d pay (fun t => R.slice u s.a t v)
      (fun t ht hit => (hw ht).2.2.2 s.a d u s.w s.tang hit)
  have rel : T.value r.a =
      T.value s.a - T.value (R.probe.insert (R.slice u s.a)) :=
    (T.sub _ _ g2 g1).trans (by rw [T.fixed _ s.germ R.r R.dr R.fix])
  have norm := norm_sub_le (T.value s.a - T.value (R.probe.insert (R.slice u s.a)))
      (-T.value (R.probe.insert (R.slice u s.a)))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,← rel] at norm
  change ‖T.value s.a‖ + K * (∫ z, ((1-R.weight u z)*s.w z)*‖d z‖ ∂μ) ≤ _
  rw [← total,mul_add,← add_assoc]
  exact add_le_add_left (norm.trans (add_le_add_right cost _)) _

end ClosedPeriod
end
end

-- PeriodComparison
section
open OMA.S_wp_hodge_conjecture
open Set Filter MeasureTheory BranchControl ProjectionDrop ThinCollapse
open FibreMeasure ClosedPeriod
open scoped Topology ContDiff ENNReal
noncomputable section
namespace ProjectiveDrop.Atlas
variable {n k : ℕ} {Y : Set (HSpace n)} {A : Atlas Y k}
variable {ν : Measure (Base k)} {T : Pairing Y (2*k)}
  {v : Fin (2*k) → Base k} {L : Labels A}

/-- The local input still needed from a chain on the support. -/
def Law (T : Pairing Y (2*k)) (ν : Measure (Base k))
    (v : Fin (2*k) → Base k) (L : Labels A) :=
  ∀ b e f x, A.Zone b e f x → x ∈ Y →
    Represents T ν v (readAt b e) x (L.value b e x)

theorem local_bounds (ν : Measure (Base k)) (v : Fin (2*k) → Base k) (L : Labels A) :
    ∃ K : ℝ, 0 < K ∧ ∀ b e f x, A.Zone b e f x → x ∈ Y →
      LocalBound Y v K (A.mass ν) ν (projPt ∘ f) (readAt b e x) (L.value b e x) := by
  obtain ⟨K,pk,est⟩ := local_estimate ν L v
  refine ⟨K,pk,fun b e f x z hx => ?_⟩
  obtain ⟨U,hu,_,h⟩ := est b e f x z hx
  by_cases zero : L.value b e x = 0
  · refine ⟨U,hu,fun W _ _ w pw d _ c _ => ?_⟩
    rw [zero,zero_mul,norm_zero]
    exact mul_nonneg pk.le (integral_nonneg fun _ => mul_nonneg (pw _) (norm_nonneg _))
  have ev : ∀ᶠ u in 𝓝 (readAt b e x), (projPt ∘ f) u ∈ Y :=
    (z.active hx zero).mono fun _ hs => hs.1
  refine ⟨_,inter_mem hu ev.eventually_nhds,fun W hw ow w pw d it c eq =>
    h W (hw.trans inter_subset_left) ow.measurableSet w pw d it c
      (fun t ht _ => eq t ht (hw ht).2)⟩

theorem comparison (law : Law T ν v L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a d : Form (HSpace n) (2*k)),
      Germ Y a → (∀ z ∈ A.Residual, Dead a z) →
      Integrable (fun z => ‖d z‖) (A.mass ν) → Agrees Y v a (fun _ => 1) d →
      ‖T.value a‖ ≤ K * (∫ z, ‖d z‖ ∂A.mass ν) := by
  obtain ⟨K,pk,est⟩ := local_bounds ν v L
  have compact := projective_compact A.small.1
  have dim : Module.finrank ℝ (Base k) = 2*k := by
    simp only [Base,Module.finrank_pi_fintype,Complex.finrank_real_complex,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  refine ⟨K,pk,fun a d ha hz it ag => ?_⟩
  let s : State Y v d := ⟨a,ha,fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,ag⟩
  suffices ∀ x ∈ Y, ¬ Dead s.a x → StableStep T v d K (A.mass ν) x by
    simpa only [s,one_mul] using local_to_global T compact pk.le s this
  intro x hx h
  obtain ⟨b,e,f,z⟩ := A.zone_exists hx (fun r => h (hz _ r))
  have ed := z.local_data hx
  exact transition compact dim hx it (law b e f x z hx) (est b e f x z hx)
    (read_near e z.1.room.1)
    (ed.mono fun _ hg => hg.2.2.2.2.2.2.1)
    (ed.mono fun _ hg => hg.2.2.2.1)
    z.bounds.2

/-- Period vanishing from specified local degree data. No assumption of an
ambient smooth neighborhood retraction to the singular support is made. -/
theorem value_zero [IsFiniteMeasureOnCompacts ν] (law : Law T ν v L)
    {a : Form (HSpace n) (2*k)} (ha : Germ Y a) {M : ℝ} (bd : ∀ z, ‖a z‖ ≤ M)
    (kill : Kills Y k a) :
    T.value a = 0 := by
  by_contra nz
  have pos := norm_pos_iff.mpr nz
  obtain ⟨δ,pd,stable⟩ := T.small a ha
  obtain ⟨K,pk,est⟩ := comparison law
  obtain ⟨F,df,moved,off,it,le⟩ := cut_mass ν A ha.c1.continuous bd
    (‖T.value a‖/K) δ (div_pos pos pk) pd
  obtain ⟨gf,ef⟩ := stable F df moved
  have ag : Agrees Y v (back F a) (fun _ => 1) (back F a - a) := by
    intro g t ct hit
    have eq : along (back F a - a) g v t =
        along (back F a) g v t - along a g v t := rfl
    rw [eq,kill g t ct hit v,sub_zero,one_smul]
  have ine := est _ _ gf off it ag
  rw [ef] at ine
  have lt := (lt_div_iff₀ pk).mp le
  rw [mul_comm] at lt
  exact lt.not_ge ine

end ProjectiveDrop.Atlas
end
end

-- TopCross
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem cross (v : Module.Basis (Fin q) ℝ D) (a b : D [⋀^Fin q]→L[ℝ] ℂ) (z : Fin q → D) :
    b v * a z = a v * b z := by
  have h : b v • a.toAlternatingMap = a v • b.toAlternatingMap := by
    apply v.ext_alternating
    intro i hi
    let σ : Equiv.Perm (Fin q) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change b v * a.toAlternatingMap (v ∘ σ) = a v * b.toAlternatingMap (v ∘ σ)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
    change b v * (Equiv.Perm.sign σ • a v) = a v * (Equiv.Perm.sign σ • b v)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he,mul_comm]
  exact DFunLike.congr_fun h z

variable [FiniteDimensional ℝ D]
theorem real_volume (v : Module.Basis (Fin q) ℝ D) :
    ∃ a : D [⋀^Fin q]→L[ℝ] ℂ, a v = 1 := by
  let h := Complex.ofRealCLM.toLinearMap.compAlternatingMap v.det
  have hc : Continuous h := by
    have cm : Continuous (fun z : Fin q → D => v.toMatrix z) := by
      apply continuous_matrix
      intro i j
      exact (v.coord i).toContinuousLinearMap.continuous.comp (continuous_apply j)
    exact Complex.continuous_ofReal.comp cm.matrix_det
  let a : D [⋀^Fin q]→L[ℝ] ℂ := ⟨⟨h.toMultilinearMap,hc⟩,h.map_eq_zero_of_eq'⟩
  refine ⟨a,?_⟩
  change (v.det v : ℂ) = 1
  rw [v.det_self,Complex.ofReal_one]

variable [MeasurableSpace D] [BorelSpace D] (ν : Measure D) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
theorem positive_test (v : Module.Basis (Fin q) ℝ D) {y : D} {U : Set D} (hu : U ∈ 𝓝 y) :
    ∃ a : Form D q, ContDiff ℝ 1 a ∧ HasCompactSupport a ∧ (∀ z ∉ U, Near a z) ∧
      (∫ t, a t v ∂ν) ≠ 0 := by
  obtain ⟨b,hb⟩ := real_volume v
  obtain ⟨u,du,cu,pu,one,off⟩ := bump hu
  have pos : 0 < ∫ t, u t ∂ν :=
    du.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero cu
      (fun z => (pu z).1) (one.self_of_nhds.trans_ne one_ne_zero)
  let f : Form D q := fun t => u t • b
  have c : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact cu
    intro z hz
    exact subset_tsupport u (show u z ≠ 0 from fun e => hz (by
      apply ContinuousAlternatingMap.ext
      intro w
      change u z • b w = (0 : ℂ)
      rw [e,zero_smul]))
  have df : ContDiff ℝ 1 f := (contDiff_infty.mp du 1).smul (contDiff_const (c := b))
  refine ⟨f,df,c,?_,?_⟩
  · intro z hz
    filter_upwards [off _ hz] with w hw
    apply ContinuousAlternatingMap.ext
    intro v
    change (u w) • b v = (0:ℂ)
    rw [hw,zero_smul]
  · have ev : (fun t => f t v) = fun t => (u t : ℂ) := by
      funext t
      change u t • b v = _
      rw [hb,Complex.real_smul,mul_one]
    rw [ev]
    have ie : (∫ t, (u t : ℂ) ∂ν) = Complex.ofReal (∫ t, u t ∂ν) :=
      integral_ofReal (μ := ν) (𝕜 := ℂ) (f := u)
    rw [ie]
    exact Complex.ofReal_ne_zero.mpr pos.ne'

end LocalDegree
end
end

-- UniformSampler
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

abbrev Domain (q : ℕ) := Fin q → ℝ

/-- A single finite sum of parameter integrals, used for all forms closed on one open set. -/
structure Sampler (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) where
  I : Type
  terms : Finset I
  K : Set (Domain q)
  comp : IsCompact K
  value : I → Domain q → E
  vel : I → Domain q → Fin q → E
  c : I → ℂ
  cv : ∀ i ∈ terms, Continuous (value i)
  cd : ∀ i ∈ terms, Continuous (vel i)

namespace Sampler
variable (J : Sampler E q)
def run (a : Form E q) : ℂ :=
  ∑ i ∈ J.terms, J.c i * ∫ z in J.K, a (J.value i z) (J.vel i z)

def mixed {x : E} {p : E → D} {Y : Set E} (P : Probe Y p x) (v : Fin q → D)
    (y : D) (a b : Form D q) (i : J.I) (t : D) (z : Domain q) : ℂ :=
  b t v * ((P.gate (J.value i z)) •
    (a (P.r (J.value i z) + (y-t)) (fun j => fderiv ℝ P.r (J.value i z) (J.vel i z j))))

variable {x : E} {p : E → D} {Y : Set E} (P : Probe Y p x)
  (v : Fin q → D) (y : D) {a b : Form D q}

theorem continuous_mixed (da : ContDiff ℝ 1 a) (db : ContDiff ℝ 1 b)
    {i : J.I} (hi : i ∈ J.terms) :
    Continuous (Function.uncurry (J.mixed P v y a b i)) := by
  let r := fun w : D × Domain q => J.value i w.2
  have cr : Continuous r := (J.cv i hi).comp continuous_snd
  have c₀ : Continuous (fun w : D × Domain q => b w.1 v) :=
    (ContinuousAlternatingMap.apply ℝ D ℂ v).continuous.comp (db.continuous.comp continuous_fst)
  have c₁ := P.dg.continuous.comp cr
  have c₂ : Continuous (fun w : D × Domain q => a (P.r (r w) + (y-w.1))) :=
    da.continuous.comp ((P.dr.continuous.comp cr).add (continuous_const.sub continuous_fst))
  have c₃ : Continuous (fun w : D × Domain q => fun j =>
      fderiv ℝ P.r (r w) (J.vel i w.2 j)) := by
    apply continuous_pi
    intro j
    exact ((P.dr.continuous_fderiv (by simp)).comp cr).clm_apply
      ((continuous_apply j).comp ((J.cd i hi).comp continuous_snd))
  have ce := eval_smooth (r := 0) (v := fun w : D × Domain q => fun j =>
    fderiv ℝ P.r (r w) (J.vel i w.2 j)) (contDiff_zero.mpr c₂)
    (fun j => contDiff_zero.mpr ((continuous_apply j).comp c₃))
  exact c₀.mul (c₁.smul ce.continuous)

variable [MeasurableSpace D] [BorelSpace D]
variable (ν : Measure D) [IsFiniteMeasureOnCompacts ν] [SFinite ν]

theorem int_mixed (da : ContDiff ℝ 1 a) (db : ContDiff ℝ 1 b)
    (cb : HasCompactSupport b) {i : J.I} (hi : i ∈ J.terms) :
    Integrable (Function.uncurry (J.mixed P v y a b i))
      (ν.prod (volume.restrict J.K)) := by
  have sub : Function.support (Function.uncurry (J.mixed P v y a b i)) ⊆
      tsupport b ×ˢ univ := by
    intro w hw
    refine ⟨subset_tsupport b ?_,mem_univ _⟩
    intro h
    apply hw
    simp [Function.uncurry,mixed,h]
  rw [← integrableOn_iff_integrable_of_support_subset sub, IntegrableOn,
    ← Measure.restrict_prod_eq_prod_univ, Measure.prod_restrict]
  exact (J.continuous_mixed P v y da db hi).continuousOn.integrableOn_compact
    (cb.prod J.comp)

end Sampler

/-- Uniformity on a fixed tube is needed for exchanging a local pairing and integration. -/
def Regular {Y : Set E} (T : Pairing Y q) :=
  ∀ U, IsOpen U → Y ⊆ U → ∃ J : Sampler E q,
    ∀ a, ContDiff ℝ 1 a → (∀ z ∈ U, extDeriv a z = 0) → T.value a = J.run a

end LocalDegree
end
end

-- ExchangeTop
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def shift (a : Form D q) (u : D) : Form D q := fun z => a (z+u)

namespace Sampler
variable (J : Sampler E q) {x : E} {p : E → D} {Y : Set E} (P : Probe Y p x)
  (v : Module.Basis (Fin q) ℝ D) (y : D) {a b : Form D q}
  [MeasurableSpace D] [BorelSpace D] (ν : Measure D) [IsFiniteMeasureOnCompacts ν]
  [SFinite ν] [ν.IsNegInvariant] [ν.IsAddLeftInvariant]

omit [IsFiniteMeasureOnCompacts ν] [SFinite ν] in
theorem exchange_point (a b : Form D q) (i : J.I) (z : Domain q) :
    (∫ t, J.mixed P v y a b i t z ∂ν) =
    ∫ t, J.mixed P v y b a i t z ∂ν := by
  let r := P.r (J.value i z)
  let w := fun j => fderiv ℝ P.r (J.value i z) (J.vel i z j)
  rw [← integral_sub_left_eq_self (fun t => J.mixed P v y b a i t z) ν (r+y)]
  apply integral_congr_ae
  filter_upwards with t
  change b t v * (P.gate (J.value i z) • a (r+(y-t)) w) =
    a (r+y-t) v * (P.gate (J.value i z) • b (r+(y-(r+y-t))) w)
  rw [show r+(y-(r+y-t)) = t by abel,← add_sub_assoc,
    mul_smul_comm,mul_smul_comm,cross v _ _ w]

omit [ν.IsNegInvariant] [ν.IsAddLeftInvariant] in
theorem mixed_formula (da : ContDiff ℝ 1 a) (db : ContDiff ℝ 1 b)
    (cb : HasCompactSupport b) :
    (∫ t, b t v * J.run (P.insert (shift a (y-t))) ∂ν) =
      ∑ i ∈ J.terms, J.c i * ∫ z in J.K, ∫ t, J.mixed P v y a b i t z ∂ν := by
  have eq (t : D) : b t v * J.run (P.insert (shift a (y-t))) =
      ∑ i ∈ J.terms, J.c i * ∫ z in J.K, J.mixed P v y a b i t z := by
    rw [run,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm,← integral_const_mul]
    rfl
  simp only [eq]
  have ig (i) (hi : i ∈ J.terms) := J.int_mixed P v y ν da db cb hi
  have it (i) (hi : i ∈ J.terms) :
      Integrable (fun t => J.c i * ∫ z in J.K, J.mixed P v y a b i t z) ν :=
    (ig i hi).integral_prod_left.const_mul _
  rw [integral_finsetSum _ it]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul,integral_integral_swap (ig i hi)]

theorem exchange (da : ContDiff ℝ 1 a) (db : ContDiff ℝ 1 b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b) :
    (∫ t, b t v * J.run (P.insert (shift a (y-t))) ∂ν) =
    ∫ t, a t v * J.run (P.insert (shift b (y-t))) ∂ν := by
  rw [J.mixed_formula P v y ν da db cb,J.mixed_formula P v y ν db da ca]
  simp only [J.exchange_point P v y ν a b]

end Sampler
end LocalDegree
end
end

-- ProbeTube
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
variable {Y : Set E} {x : E} {p : E → D} {T : Pairing Y q}

/-- A translation in the selected coordinates can be extended to a small ambient motion. -/
def Movable (p : E → D) (x : E) :=
  ∃ (F : D → E → E) (U : Set E), U ∈ 𝓝 x ∧
    (∀ u, ContDiff ℝ ∞ (F u)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ u in 𝓝 0, ∀ z, dist (F u z) z < δ) ∧
    ∀ z ∈ U, ∀ u, p (F u z) = p z + u

variable (P : Probe Y p x)

structure Tube (P : Probe Y p x) (q : ℕ) where
  U : Set E
  o : IsOpen U
  inside : Y ⊆ U
  δ : ℝ
  pd : 0 < δ
  r : ℝ
  pr : 0 < r
  home : ∀ z ∈ ball x (2*δ), P.r z = p z ∧ P.gate z = 1
  valid : ∀ a : Form D q, ContDiff ℝ 1 a → (∀ t ∉ closedBall (p x) r, a t = 0) →
    (∀ z ∈ U, extDeriv (P.insert a) z = 0) ∧
    ∀ z ∈ Y, z ∉ ball x δ → Dead (P.insert a) z

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [NormedSpace ℝ D] in
theorem zero_away {A : Type*} [Zero A] {a : D → A} {S : Set D}
    (cs : IsClosed S) (h : ∀ z ∉ S, a z = 0) {z} (hz : z ∉ S) : Near a z :=
  (show ∀ᶠ w in 𝓝 z, w ∈ Sᶜ from cs.isOpen_compl.mem_nhds hz).mono h

omit [FiniteDimensional ℝ E] in
theorem tube (c : IsCompact Y) (dim : Module.finrank ℝ D = q) {U₀ : Set E}
    (h : U₀ ∈ 𝓝 x) :
    ∃ H : Tube P q, ball x (2*H.δ) ⊆ U₀ := by
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem h (P.agree.and P.one))
  let δ := s/2
  have d : 0 < δ := by positivity
  have b2 : 2*δ = s := by unfold δ; ring
  have eq (z) (hz : z ∈ ball x (2*δ)) : P.r z = p z ∧ P.gate z = 1 :=
    (sub (by rwa [b2] at hz)).2
  obtain ⟨V,hv,ov,iso⟩ := P.isolate c (ball_mem_nhds x d)
  have pv : p x ∈ V := mem_of_mem_nhds hv
  obtain ⟨r,pr,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ov.mem_nhds pv)
  let B := closedBall (p x) r
  let W := interior {z | P.gate z = 0} ∪ P.r ⁻¹' Bᶜ
  have ow : IsOpen W :=
    isOpen_interior.union (isClosed_closedBall.isOpen_compl.preimage P.dr.continuous)
  have all : Y ⊆ ball x δ ∪ W := by
    intro z hz
    rcases iso z hz with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl (mem_interior_iff_mem_nhds.mpr a))
    · exact Or.inr (Or.inr (fun b => a (inc b)))
  refine ⟨⟨ball x δ ∪ W,isOpen_ball.union ow,all,δ,d,r,pr,eq,?_⟩,
    fun z hz => (sub (by change z ∈ ball x (2*δ) at hz; rwa [b2] at hz)).1⟩
  intro a da ha
  have dead (z) (hz : z ∈ W) : Dead (P.insert a) z := by
    apply P.dead
    rcases hz with h|h
    · exact Or.inl (mem_interior_iff_mem_nhds.mp h)
    · exact Or.inr (zero_away isClosed_closedBall ha h)
  refine ⟨fun z hz => ?_,fun z hz hn => dead _ ((all hz).resolve_left hn)⟩
  rcases hz with hz|hz
  · have g : P.insert a =ᶠ[𝓝 z] back P.r a := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball x (2*δ) from
        ball_subset_ball (by linarith : δ ≤ 2*δ) hz)] with w hw
      rw [Probe.insert,(eq w hw).2];exact one_smul ℝ _
    rw [g.extDeriv_eq]
    exact d_back da P.dr (closed_top dim _ _)
  exact (Probe.dead_closed (dead _ hz)).self_of_nhds

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem shift_c1 {a : Form D q} (da : ContDiff ℝ 1 a) (u : D) :
    ContDiff ℝ 1 (shift a u) := da.comp (contDiff_id.add contDiff_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem shift_zero {a : Form D q} {y : D} {r : ℝ}
    (za : ∀ z ∉ ball y (r/3), a z = 0)
    {u : D} (hu : u ∈ ball (0:D) (r/3)) (z : D) (hz : z ∉ closedBall y r) :
    shift a u z = 0 := by
  apply za
  intro e
  have h := dist_triangle z (z+u) y
  rw [dist_self_add_right] at h
  rw [mem_ball,dist_zero_right] at hu
  rw [mem_ball] at e
  rw [mem_closedBall] at hz
  linarith [norm_nonneg u]

end LocalDegree
end
end

-- LocalShift
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

variable {Y : Set E} {x : E} {p : E → D} {T : Pairing Y q}

theorem pair_congr {a b : Form E q} (ha : Germ Y a) (hb : Germ Y b)
    (h : ∀ z ∈ Y, a =ᶠ[𝓝 z] b) : T.value a = T.value b := by
  apply sub_eq_zero.mp
  rw [← T.sub a b ha hb]
  apply T.zero _ (ha.sub hb)
  intro z hz
  filter_upwards [h z hz] with w eq
  exact sub_eq_zero.mpr eq

variable {P : Probe Y p x} (H : Tube P q)

theorem on_ball {F : E → E} (cf : ContDiff ℝ ∞ F) {s t : D}
    (step : ∀ z ∈ ball x (2*H.δ), p (F z) = p z + (t-s))
    (close : ∀ z, dist (F z) z < H.δ)
    (a : Form D q) {z : E} (hz : z ∈ ball x H.δ) :
    back F (P.insert (shift a s)) =ᶠ[𝓝 z] P.insert (shift a t) := by
  have facts (w) (hw : w ∈ ball x H.δ) :
      P.r (F w) = P.r w + (t-s) ∧ P.gate w = 1 ∧ P.gate (F w) = 1 := by
    have fw : F w ∈ ball x (2*H.δ) := by
      rw [mem_ball,two_mul]
      exact (dist_triangle _ w _).trans_lt (add_lt_add (close _) hw)
    have h2 : w ∈ ball x (2*H.δ) := ball_subset_ball (by linarith [H.pd]) hw
    exact ⟨by rw [(H.home _ fw).1,(H.home _ h2).1,step w h2],
      (H.home _ h2).2,(H.home _ fw).2⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  obtain ⟨eq,g1,g2⟩ := facts w hw
  have er : P.r ∘ F =ᶠ[𝓝 w] (fun u => P.r u + (t-s)) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    exact (facts u hu).1
  have de : fderiv ℝ (P.r ∘ F) w = fderiv ℝ P.r w := by
    rw [er.fderiv_eq]
    exact (((P.dr.differentiable (by simp) w).hasFDerivAt).add_const _).fderiv
  have ins : P.insert (shift a s) (F w) = back P.r (shift a s) (F w) := by
    rw [Probe.insert,g2];exact one_smul ℝ _
  change (P.insert (shift a s) (F w)).compContinuousLinearMap (fderiv ℝ F w) = _
  rw [ins]
  change back F (back P.r (shift a s)) w = _
  rw [← back_comp _ (cf.differentiable (by simp) _) (P.dr.differentiable (by simp) _),
    Probe.insert,g1,one_smul]
  simp only [back,shift,de,Function.comp_apply,eq,add_assoc,sub_add_cancel]

theorem dead_uniform {K : Set E} (hc : IsCompact K) {a : Form E q}
    (dead : ∀ z ∈ K, Dead a z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (F : E → E), Continuous F → (∀ z, dist (F z) z < δ) →
      ∀ z ∈ K, Dead (back F a) z := by
  have o : IsOpen {z | Dead a z} := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ∀ᶠ w in 𝓝 z, a w = 0 from hz).eventually_nhds
  obtain ⟨δ,pos,sub⟩ := hc.exists_cthickening_subset_open o (fun z hz => dead z hz)
  refine ⟨δ,pos,fun F cf hf z hz => ?_⟩
  have off : Dead a (F z) := sub (mem_cthickening_of_dist_le (F z) z δ K hz (hf z).le)
  filter_upwards [(cf.tendsto z).eventually off] with w hw
  unfold back
  rw [hw]
  rfl

variable [FiniteDimensional ℝ E]

theorem adaptive [FiniteDimensional ℝ D] (P : Probe Y p x) (T : Pairing Y q)
    (c : IsCompact Y) (dim : Module.finrank ℝ D = q) (mob : Movable p x) :
    ∃ H : Tube P q, ∀ a : Form D q, ContDiff ℝ 1 a →
      (∀ z ∉ ball (p x) (H.r/3), a z = 0) →
      ∀ t ∈ ball (0 : D) (H.r/3),
        T.value (P.insert (shift a t)) = T.value (P.insert a) := by
  obtain ⟨F,U,hu,df,move,act⟩ := mob
  obtain ⟨W,w⟩ := tube P c dim hu
  refine ⟨W,fun a da za => ?_⟩
  let B := ball (0:D) (W.r/3)
  let b := fun s => P.insert (shift a s)
  have good (s) (hs : s ∈ B) : Germ Y (b s) := by
    have d := shift_c1 da s
    have eq := (W.valid _ d (shift_zero za hs)).1
    refine ⟨P.c1 d,fun z hz => ?_⟩
    filter_upwards [W.o.mem_nhds (W.inside hz)] with u h
    exact eq u h
  have dead (s) (hs : s ∈ B) : ∀ z ∈ Y ∩ (ball x W.δ)ᶜ, Dead (b s) z :=
    fun z hz => (W.valid _ (shift_c1 da s) (shift_zero za hs)).2 z hz.1 hz.2
  have eq (s) (hs : s ∈ B) :
      ∀ᶠ t in 𝓝 s, T.value (b t) = T.value (b s) := by
    obtain ⟨α,hα,small⟩ := T.small (b s) (good s hs)
    obtain ⟨β,hβ,flat⟩ := dead_uniform (c.inter_right isOpen_ball.isClosed_compl) (dead s hs)
    have conv : Tendsto (fun t => t - s) (𝓝 s) (𝓝 0) := by
      have ct : Continuous (fun t : D => t - s) := by fun_prop
      simpa only [sub_self] using ct.tendsto s
    filter_upwards [isOpen_ball.mem_nhds hs,conv.eventually (move α hα),
      conv.eventually (move β hβ),conv.eventually (move W.δ W.pd)] with t ht f₁ f₂ f₃
    obtain ⟨gs,es⟩ := small (F (t-s)) (df _) f₁
    refine (pair_congr (good t ht) gs ?_).trans es
    intro z hz
    by_cases z0 : z ∈ ball x W.δ
    · exact (on_ball W (df _) (s := s) (t := t)
        (fun u h => act u (w h) _) f₃ a z0).symm
    have kk : z ∈ Y ∩ (ball x W.δ)ᶜ := ⟨hz,z0⟩
    filter_upwards [dead t ht z kk,flat _ (df _).continuous f₂ z kk] with y e₁ e₂
    exact e₁.trans e₂.symm
  let _ : TopologicalSpace ℂ := ⊥
  let _ : DiscreteTopology ℂ := ⟨rfl⟩
  have cont : ContinuousOn (fun t => T.value (b t)) B :=
    fun s hs => (Filter.EventuallyEq.continuousAt (eq s hs)).continuousWithinAt
  intro t ht
  have h0 : (0:D) ∈ B := mem_ball_self (div_pos W.pr (by norm_num))
  have same := isPreconnected_ball.constant cont ht h0
  have sh : shift a 0 = a := by funext z; simp [shift]
  simpa only [b,sh] using same

end LocalDegree
end
end

-- LocalCoefficient
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

variable {Y : Set E} {x : E} {p : E → D} {T : Pairing Y q}

variable [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
variable (ν : Measure D) [ν.IsAddHaarMeasure] (v : Module.Basis (Fin q) ℝ D)

def Coefficient (T : Pairing Y q) (ν : Measure D) (v : Fin q → D)
    (P : Probe Y p x) (m : ℂ) :=
  ∃ U ∈ 𝓝 (p x), ∀ a : Form D q, ContDiff ℝ 1 a → (∀ t ∉ U, Near a t) →
    T.value (P.insert a) = m * ∫ t, a t v ∂ν

omit [FiniteDimensional ℝ D] [BorelSpace D] [ν.IsAddHaarMeasure] in
theorem assemble {m : ℂ}
    (h : ∀ P : Probe Y p x, Coefficient T ν v P m) :
    Represents T ν v p x m := by
  intro P
  obtain ⟨U,hU,b⟩ := h P
  refine ⟨U,hU,fun W hw _ a da za => ?_⟩
  have ne (t) (ht : t ∉ U) := za t (mt (@hw t) ht)
  have van (t) (ht : t ∉ W) : a t v = 0 := by
    rw [(za t ht).self_of_nhds];rfl
  rw [b a da ne,setIntegral_eq_integral_of_forall_compl_eq_zero van]

theorem unique_coefficient {P : Probe Y p x} {m n : ℂ}
    (h : Coefficient T ν v P m) (g : Coefficient T ν v P n) : m = n := by
  obtain ⟨U,hu,a⟩ := h
  obtain ⟨V,hv,b⟩ := g
  obtain ⟨f,df,_,off,nz⟩ := positive_test ν v (inter_mem hu hv)
  exact mul_right_cancel₀ nz ((a f df (fun t ht => off t fun e => ht e.1)).symm.trans
    (b f df (fun t ht => off t fun e => ht e.2)))

omit [BorelSpace D] [ν.IsAddHaarMeasure] [FiniteDimensional ℝ D] in
theorem transfer_integral [FiniteDimensional ℝ E] {P : Probe Y p x} (W : Tube P q) (J : Sampler E q)
    {a b : Form D q}
    (za : ∀ z ∉ ball (p x) (W.r/3), a z = 0)
    (zb : ∀ z ∉ ball (p x) (W.r/3), b z = 0) (da : ContDiff ℝ 1 a)
    (reg : ∀ η, ContDiff ℝ 1 η → (∀ z ∈ W.U, extDeriv η z = 0) → T.value η = J.run η)
    (h : ∀ s ∈ ball (0:D) (W.r/3), T.value (P.insert (shift a s)) = T.value (P.insert a)) :
    (∫ t, b t v * J.run (P.insert (shift a (p x-t))) ∂ν) =
      (∫ t, b t v ∂ν) * T.value (P.insert a) := by
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ ball (p x) (W.r/3)
  · have s : p x-t ∈ ball (0:D) (W.r/3) := by
      rw [mem_ball,dist_zero_right,← dist_eq_norm_sub,dist_comm]; exact ht
    have d := shift_c1 da (p x-t)
    rw [← reg _ (P.c1 d) (W.valid _ d (shift_zero za s)).1,h _ s]
  · rw [zb t ht]
    simp

variable [FiniteDimensional ℝ E]

theorem coefficient (c : IsCompact Y) (reg : Regular T) (mob : Movable p x)
    (P : Probe Y p x) : ∃ m, Coefficient T ν v P m := by
  have dim : Module.finrank ℝ D = q := (Module.finrank_eq_card_basis v).trans (Fintype.card_fin _)
  obtain ⟨W,h⟩ := adaptive P T c dim mob
  obtain ⟨J,j⟩ := reg W.U W.o W.inside
  let U := ball (p x) (W.r/3)
  have hu : U ∈ 𝓝 (p x) := ball_mem_nhds _ (div_pos W.pr (by norm_num))
  obtain ⟨b,db,cb,vb,nz⟩ := positive_test ν v hu
  have zb (t) (h : t ∉ U) : b t = 0 := (vb t h).self_of_nhds
  refine ⟨T.value (P.insert b) / (∫ t, b t v ∂ν),U,hu,fun a da va => ?_⟩
  have za (t) (h : t ∉ U) : a t = 0 := (va t h).self_of_nhds
  have ca : HasCompactSupport a := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (p x) (W.r/3)) (fun t ht => ball_subset_closedBall
      (not_not.mp (fun hn => ht (za t hn))))
  have same := J.exchange P v (p x) ν da db ca cb
  rw [transfer_integral ν v W J za zb da j (h _ da za),
      transfer_integral ν v W J zb za db j (h _ db zb)] at same
  rw [div_mul_eq_mul_div,eq_div_iff nz,mul_comm, same,mul_comm]

end LocalDegree
end
end

-- ProbeIndependence
section
open Set Filter MeasureTheory FibreMeasure ClosedPeriod Metric
open scoped Topology ContDiff
noncomputable section
namespace LocalDegree
variable {q : ℕ} {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

variable {Y : Set E} {x : E} {p : E → D} {T : Pairing Y q}

variable [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
variable [FiniteDimensional ℝ E]
variable {m : ℂ} {P : Probe Y p x} {v : Module.Basis (Fin q) ℝ D}
  {ν : Measure D} [ν.IsAddHaarMeasure]

omit [ν.IsAddHaarMeasure] [BorelSpace D] in
theorem all_probes (c : IsCompact Y) (h : Coefficient T ν v P m) :
    Represents T ν v p x m := by
  have dim : Module.finrank ℝ D = q := (Module.finrank_eq_card_basis v).trans (Fintype.card_fin _)
  apply assemble
  intro Q
  obtain ⟨U,hu,hU⟩ := h
  have eq : ∀ᶠ z in 𝓝 x, P.r z = Q.r z ∧ P.gate z = Q.gate z :=
    (P.agree.trans Q.agree.symm).and ((P.one.and Q.one).mono
      fun _ h => h.1.trans h.2.symm)
  let V := {z | ∀ᶠ u in 𝓝 z, P.r u = Q.r u ∧ P.gate u = Q.gate u}
  obtain ⟨W,hw,_,ew⟩ := P.isolate c (V := V) eq.eventually_nhds
  obtain ⟨J,hj,_,ej⟩ := Q.isolate c (V := V) eq.eventually_nhds
  obtain ⟨B,hb,_,eb⟩ := P.ready c dim
  obtain ⟨C,hc,_,ec⟩ := Q.ready c dim
  refine ⟨_,inter_mem hu (inter_mem hw (inter_mem hj (inter_mem hb hc))),?_⟩
  intro a da ha
  have s₁ := eb a da (fun t ht => ha t (fun g => ht g.2.2.2.1))
  have s₂ := ec a da (fun t ht => ha t (fun g => ht g.2.2.2.2))
  refine (pair_congr s₂ s₁ ?_).trans (hU a da (fun t ht => ha t fun g => ht g.1))
  intro z hz
  by_cases win : z ∈ V
  · have near : ∀ᶠ u in 𝓝 z, P.r u = Q.r u ∧ P.gate u = Q.gate u := win
    filter_upwards [near,near.eventually_nhds] with t he hn
    have er : P.r =ᶠ[𝓝 t] Q.r := hn.mono fun _ hg => hg.1
    rw [Probe.insert,Probe.insert,he.2,back_eq a er]
  have dead₁ := P.dead (a := a) (((ew z hz).resolve_left win).imp_right
    fun ht => ha _ fun g => ht g.2.1)
  have dead₂ := Q.dead (a := a) (((ej z hz).resolve_left win).imp_right
    fun ht => ha _ fun g => ht g.2.2.1)
  filter_upwards [dead₁,dead₂] with u eu ev
  exact ev.trans eu.symm

omit [FiniteDimensional ℝ E] in
theorem unique_label (P : Probe Y p x) {n : ℂ}
    (h : Represents T ν v p x m) (g : Represents T ν v p x n) : m = n := by
  obtain ⟨U,hu,a⟩ := h P
  obtain ⟨V,hv,b⟩ := g P
  obtain ⟨W,hw,ow,pw⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hv)
  obtain ⟨f,df,_,off,nz⟩ := positive_test ν v (ow.mem_nhds pw)
  have zt (t) (ht : t ∉ W) : f t v = 0 := by rw [(off t ht).self_of_nhds];rfl
  have eq := (a W (hw.trans inter_subset_left) ow f df off).symm.trans
    (b W (hw.trans inter_subset_right) ow f df off)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zt] at eq
  exact mul_right_cancel₀ nz eq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
theorem empty_fibre (c : IsCompact Y) (P : Probe Y p x) {y : D}
    (h : ∀ z ∈ Y, P.r z = y → Near P.gate z) :
    ∃ V ∈ 𝓝 y, ∀ a : Form D q, (∀ u ∉ V, Near a u) →
      ∀ z ∈ Y, Dead (P.insert a) z := by
  let B := Y ∩ tsupport P.gate
  have cb : IsCompact B := c.inter_right (isClosed_tsupport _)
  have off : y ∉ P.r '' B := by
    rintro ⟨z,⟨hz,hs⟩,eq⟩
    exact (notMem_tsupport_iff_eventuallyEq.mpr (h z hz eq)) hs
  refine ⟨_,(cb.image P.dr.continuous).isClosed.isOpen_compl.mem_nhds off,?_⟩
  intro a ha z hz
  apply P.dead
  by_cases g : z ∈ tsupport P.gate
  · exact Or.inr (ha (P.r z) (notMem_compl_iff.mpr ⟨z,⟨hz,g⟩,rfl⟩))
  exact Or.inl (notMem_tsupport_iff_eventuallyEq.mp g)

theorem targets (c : IsCompact Y) (h : Coefficient T ν v P m) (nz : m ≠ 0) :
    ∀ᶠ u in 𝓝 (p x), ∃ z ∈ Y, P.r z = u ∧ ¬Near P.gate z := by
  have dim : Module.finrank ℝ D = q := (Module.finrank_eq_card_basis v).trans (Fintype.card_fin _)
  obtain ⟨U,hu,f⟩ := h
  obtain ⟨W,hw,_,use⟩ := P.ready c dim
  have ev : ∀ᶠ z in 𝓝 (p x), z ∈ U := hu
  have ew : ∀ᶠ z in 𝓝 (p x), z ∈ W := hw
  filter_upwards [ev.eventually_nhds, ew.eventually_nhds] with u hU hW
  by_contra! miss
  obtain ⟨V,hv,empty⟩ := empty_fibre c P (y := u) miss
  obtain ⟨a,da,_,off,pos⟩ := positive_test ν v
    (inter_mem (show U ∈ 𝓝 u from hU) (inter_mem (show W ∈ 𝓝 u from hW) hv))
  have same := f a da (fun t ht => off t fun he => ht he.1)
  have ready := use a da (fun t ht => off t fun he => ht he.2.1)
  have ne := empty a (fun t ht => off t fun he => ht he.2.2)
  exact mul_ne_zero nz pos (same.symm.trans (T.zero _ ready ne))

omit [ν.IsAddHaarMeasure] [BorelSpace D] in
theorem relabel (c : IsCompact Y) (h : Coefficient T ν v P m) :
    ∀ᶠ z in 𝓝 x, (∀ w ∈ Y, P.r w = p z → ¬ Near P.gate w → w = z) →
      Represents T ν v p z m := by
  have cont : ContinuousAt p x := P.dr.continuous.continuousAt.congr P.agree
  obtain ⟨U,hu,test⟩ := h
  have ev : ∀ᶠ z in 𝓝 (p x), z ∈ U := hu
  filter_upwards [P.one.eventually_nhds, P.agree.eventuallyEq_nhds,
    cont.tendsto.eventually ev.eventually_nhds] with z gz rz uz
  intro focus
  let Q : Probe Y p z := ⟨P.r,P.gate,P.dr,P.dg,P.pos,rz,gz,fun w hw e ne =>
    not_not.mp (fun hn => ne (focus _ hw e hn))⟩
  exact all_probes c (P := Q) ⟨U,uz,test⟩

theorem choice (c : IsCompact Y) (reg : Regular T) (mob : Movable p x)
    (P : Probe Y p x) (ν : Measure D) [ν.IsAddHaarMeasure] (v : Module.Basis (Fin q) ℝ D) :
    ∃! m, Represents T ν v p x m := by
  obtain ⟨m,hm⟩ := coefficient ν v c reg mob P
  have r := all_probes c hm
  exact ⟨m,r,fun _ h => unique_label P h r⟩

end LocalDegree
end
end

-- ChartMotion
section
open OMA.S_wp_hodge_conjecture
open Set Filter MeasureTheory Metric BranchControl ProjectionDrop ThinCollapse
open FibreMeasure ClosedPeriod BoundedSheet
open scoped Topology ContDiff
noncomputable section
namespace ProjectiveDrop.Atlas
open LocalDegree
variable {n k : ℕ} {Y : Set (HSpace n)} {A : Atlas Y k}
  {b : Fin (n+1)} {e : Axes n k}
  {w : Base (n+1)} {y : Base k} {x : HSpace n}

theorem admissible_section {f : Base k → Base (n+1)} (s : SectionAt f b e y) :
    Admissible b e := by
  have lin (i : Fin k) (v : Base k) : fderiv ℂ f y v (e i) = v i :=
    congrFun (s.deriv v) i
  have vanish (v : Base k) : fderiv ℂ f y v b = 0 := by
    let L : Base (n+1) →L[ℂ] ℂ := ContinuousLinearMap.proj b
    have d := L.hasFDerivAt.comp y (s.hol.differentiableAt (by simp)).hasFDerivAt
    have eq : L ∘ f =ᶠ[𝓝 y] (fun _ => 1) := s.sec.mono fun _ h => h.1
    have a := (eq.hasFDerivAt_iff.mp d).unique (hasFDerivAt_const _ _)
    exact DFunLike.congr_fun a v
  constructor
  · intro i j he
    by_contra hn
    have l := lin i (Pi.single i 1)
    rw [he,lin] at l
    simp [Ne.symm hn] at l
  · intro i he
    have l := lin i (Pi.single i 1)
    rw [he,vanish] at l
    simp at l

theorem motion (adm : Admissible b e) (nz : x (b,b) ≠ 0) :
    Movable (readAt b e) x := by
  obtain ⟨a,da,ca,_,one,_⟩ := ClosedPeriod.bump (x := x) (V := univ) univ_mem
  let g := fun z : HSpace n => a z • z (b,b)
  have dg : ContDiff ℝ ∞ g := da.smul (contDiff_apply ℝ ℂ (b,b))
  have cg : HasCompactSupport g := ca.smul_right
  obtain ⟨M,bd⟩ := cg.exists_bound_of_continuous dg.continuous
  let L := fun (u : Base k) (j : Fin (n+1) × Fin (n+1)) =>
    Function.extend e u (fun _ => 0) j.1
  have nL (u : Base k) : ‖L u‖ ≤ ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    by_cases h : ∃ i, e i = j.1
    · obtain ⟨i,hi⟩ := h
      simp only [L,← hi,adm.1.extend_apply];exact norm_le_pi_norm _ _
    · simp [L,Function.extend_apply' _ _ _ h]
  let F := fun (u : Base k) (z : HSpace n) => z + g z • (L u)
  have h0 := (continuous_apply (b,b)).continuousAt.eventually_ne nz
  refine ⟨F,_,one.and h0, fun u => contDiff_id.add (dg.smul contDiff_const),?_,?_⟩
  · intro δ hδ
    have t : Tendsto (fun u : Base k => M * ‖u‖) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun u : Base k => M * ‖u‖) by fun_prop).tendsto 0
    filter_upwards [t.eventually (gt_mem_nhds hδ)] with u hu
    intro z
    change dist (z + g z • L u) z < δ
    rw [dist_eq_norm_sub,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul (bd _) (nL _) (norm_nonneg _) ((norm_nonneg _).trans (bd x))).trans_lt hu
  · intro z hz u
    have zero : L u (b,b) = 0 := Function.extend_apply' _ _ b (not_exists.mpr adm.2)
    funext i
    have eL : L u (e i,b) = u i := adm.1.extend_apply _ _ i
    change (z (e i,b) + g z * L u (e i,b)) / (z (b,b) + g z * L u (b,b)) =
      z (e i,b)/z (b,b) + u i
    rw [zero,eL,mul_zero,add_zero,show g z = z (b,b) from by
      unfold g;rw [hz.1,one_smul],add_div,mul_div_cancel_left₀ _ hz.2]

end ProjectiveDrop.Atlas
end
end

-- FibreFocus
section
open OMA.S_wp_hodge_conjecture
open Set Filter MeasureTheory Metric BranchControl ProjectionDrop ThinCollapse
open FibreMeasure ClosedPeriod BoundedSheet
open scoped Topology ContDiff
noncomputable section
namespace ProjectiveDrop.Atlas
open LocalDegree
variable {n k : ℕ} {Y : Set (HSpace n)} {A : Atlas Y k}
  {b : Fin (n+1)} {e : Axes n k}
  {w : Base (n+1)} {y : Base k} {x : HSpace n}

def Actual (Y : Set (HSpace n)) (b : Fin (n+1)) (e : Axes n k)
    (y : Base k) (w : Base (n+1)) :=
  w ∈ ChartSet Y b ∧ select e w = y

theorem Actual.read (a : Actual Y b e y w) : readAt b e (projPt w) = y := by
  rw [readAt,Function.comp_apply,(normalized a.1.1).2.2,a.2]

theorem Actual.coord (a : Actual Y b e y w) : projPt w (b,b) ≠ 0 :=
  norm_coord (normalized a.1.1).2.1 (a.1.1.trans_ne one_ne_zero)

theorem absent (c : IsClosed Y) (h : ¬ Actual Y b e y w) :
    ∀ᶠ z in 𝓝 (y,w), ¬Actual Y b e z.1 z.2 := by
  have q : IsClosed {z : Base k × Base (n+1) | z.2 b = 1 ∧ select e z.2 = z.1} :=
    (isClosed_eq ((continuous_apply b).comp continuous_snd) continuous_const).inter
      (isClosed_eq ((select e).continuous.comp continuous_snd) continuous_fst)
  by_cases key : w b = 1 ∧ select e w = y
  · have nz := (normalized key.1).2.1
    have cp : ContinuousAt (projPt (n := n)) w := (smooth_proj nz).self_of_nhds.continuousAt
    have ct : Tendsto (projPt ∘ Prod.snd) (𝓝 (y,w)) (𝓝 (projPt w)) :=
      cp.tendsto.comp (continuous_snd.tendsto (y,w))
    have hy : projPt w ∈ Yᶜ := fun e => h ⟨⟨key.1,e⟩,key.2⟩
    filter_upwards [ct (c.isOpen_compl.mem_nhds hy)] with z hz
    exact fun a => hz a.1.2
  · filter_upwards [q.isOpen_compl.mem_nhds (x := (y,w)) key] with z hz
    exact fun a => hz ⟨a.1.1,a.2⟩

theorem focus (a : Actual Y b e y w) (good : (A.cover b e).Good y)
    (pt : w ∈ (A.cover b e).fibre y) :
    ∃ P : Probe Y (readAt b e) (projPt w),
      ∀ᶠ z in 𝓝 (y,w), z.2 ∈ (A.cover b e).fibre z.1 →
        ∀ t ∈ Y, P.r t = z.1 → ¬ Near P.gate t →
          Actual Y b e z.1 z.2 ∧ projPt z.2 = t := by
  let p := readAt b e
  let B := A.cover b e
  have pv : p (projPt w) = y := a.read
  have l0 := (normalized a.1.1).2.2
  obtain ⟨g,eg,_,_,uniq⟩ := B.local_graph good ((B.mem_fibre good).mp pt)
  have dp := read_near e a.coord
  obtain ⟨s,ds,sp⟩ := ClosedPeriod.extend dp
  have tp : Tendsto p (𝓝 (projPt w)) (𝓝 y) := by
    simpa only [pv] using (show ContinuousAt p (projPt w) from dp.self_of_nhds.continuousAt).tendsto
  have tl : Tendsto (liftAt b) (𝓝 (projPt w)) (𝓝 w) := by
    simpa only [l0] using (smooth_lift a.coord).self_of_nhds.continuousAt.tendsto
  have loc : ∀ᶠ t in 𝓝 (projPt w), t ∈ Y →
      s t = p t ∧ liftAt b t = g (p t) ∧ projPt (liftAt b t) = t ∧ liftAt b t b = 1 := by
    filter_upwards [sp,(tp.prodMk_nhds tl).eventually uniq,
      tp.eventually (show ∀ᶠ u in 𝓝 y, B.Good u from B.isOpen_good.mem_nhds good),
      (continuous_apply (b,b)).continuousAt.eventually_ne a.coord] with t st u h nf
    intro ht
    have kp := proj_lift A.small.1 ht nf
    have lp : liftAt b t ∈ ChartSet Y b := ⟨lift_normal nf,by rw [kp];exact ht⟩
    have gr : g (p t) = liftAt b t := u.mp (A.control b e _ lp h)
    exact ⟨st,gr.symm,kp,lift_normal nf⟩
  obtain ⟨τ,dτ,_,pτ,oτ,zτ⟩ := ClosedPeriod.bump (x := projPt w)
    (V := {t | t ∈ Y → s t = p t ∧ liftAt b t = g (p t) ∧ projPt (liftAt b t) = t ∧
      liftAt b t b = 1}) loc
  have ctl (t : HSpace n) (ht : t ∈ Y) (hn : ¬ Near τ t) :
      s t = p t ∧ liftAt b t = g (p t) ∧ projPt (liftAt b t) = t ∧ liftAt b t b = 1 :=
    (show t ∈ _ from not_not.mp (mt (zτ t) hn)) ht
  have sep (t : HSpace n) (ht : t ∈ Y) (e₁ : s t = p (projPt w))
      (ne : t ≠ projPt w) : Near τ t := by
    by_contra hn
    obtain ⟨st,fg,ea,_⟩ := ctl t ht hn
    rw [← st,e₁,pv,eg] at fg
    exact ne (ea.symm.trans (congrArg projPt fg))
  let P : Probe Y p (projPt w) := ⟨s,τ,ds,dτ,pτ,sp,oτ,sep⟩
  refine ⟨P,?_⟩
  filter_upwards [uniq,continuousAt_fst.tendsto.eventually
    (show ∀ᶠ u in 𝓝 y, B.Good u from B.isOpen_good.mem_nhds good)] with z hz gz
  intro mem t ht e₁ hn
  obtain ⟨st,fg,ea,na⟩ := ctl t ht hn
  have hgr : g z.1 = z.2 := hz.mp ((B.mem_fibre gz).mp mem)
  have ep : p t = z.1 := st.symm.trans e₁
  rw [ep,hgr] at fg
  rw [← fg]
  exact ⟨⟨⟨na,ea.symm ▸ ht⟩,ep⟩,ea⟩

end ProjectiveDrop.Atlas
end
end

-- DegreeLaw
section
open OMA.S_wp_hodge_conjecture
open Set Filter MeasureTheory Metric BranchControl ProjectionDrop ThinCollapse
open FibreMeasure ClosedPeriod BoundedSheet
open scoped Topology ContDiff
noncomputable section
namespace ProjectiveDrop.Atlas
open LocalDegree
variable {n k : ℕ} {Y : Set (HSpace n)} {A : Atlas Y k}
  {b : Fin (n+1)} {e : Axes n k}
  {w : Base (n+1)} {y : Base k} {x : HSpace n}

variable {ν : Measure (Base k)} [ν.IsAddHaarMeasure] {T : Pairing Y (2*k)}
  {v : Module.Basis (Fin (2*k)) ℝ (Base k)}

def Recorded (A : Atlas Y k) (T : Pairing Y (2*k))
    (ν : Measure (Base k)) (v : Module.Basis (Fin (2*k)) ℝ (Base k))
    (b : Fin (n+1)) (e : Axes n k) (y : Base k) (w : Base (n+1)) (m : ℂ) :=
  (A.cover b e).Good y → w ∈ (A.cover b e).fibre y →
    (m ≠ 0 → Admissible b e ∧ Actual Y b e y w) ∧
    (Admissible b e → Actual Y b e y w →
      Represents T ν v (readAt b e) (projPt w) m)

theorem record_exists (A : Atlas Y k) (reg : LocalDegree.Regular T)
    (ν : Measure (Base k)) [ν.IsAddHaarMeasure]
    (v : Module.Basis (Fin (2*k)) ℝ (Base k))
    (b : Fin (n+1)) (e : Axes n k) (y : Base k) (w : Base (n+1)) :
    ∃ m, Recorded A T ν v b e y w m := by
  by_cases h : (A.cover b e).Good y ∧ w ∈ (A.cover b e).fibre y ∧
      Admissible b e ∧ Actual Y b e y w
  · obtain ⟨P,_⟩ := focus h.2.2.2 h.1 h.2.1
    obtain ⟨m,hm,_⟩ := LocalDegree.choice (projective_compact A.small.1) reg
      (motion h.2.2.1 h.2.2.2.coord) P ν v
    exact ⟨m,fun _ _ => ⟨fun _ => h.2.2,fun _ _ => hm⟩⟩
  exact ⟨0,fun g i => ⟨fun n => (n rfl).elim,fun a u => (h ⟨g,i,a,u⟩).elim⟩⟩

theorem same_label (reg : LocalDegree.Regular T) {m : ℂ}
    (ad : Admissible b e) (a : Actual Y b e y w)
    (gy : (A.cover b e).Good y) (mem : w ∈ (A.cover b e).fibre y)
    (hr : Recorded A T ν v b e y w m) :
    ∀ᶠ z in 𝓝 (y,w), ∀ m' : ℂ, Recorded A T ν v b e z.1 z.2 m' →
      z.2 ∈ (A.cover b e).fibre z.1 → m' = m := by
  have c := projective_compact A.small.1
  obtain ⟨P,p⟩ := focus a gy mem
  obtain ⟨r,h⟩ := coefficient ν v c reg (motion ad a.coord) P
  have er := unique_label P ((hr gy mem).2 ad a) (all_probes c h)
  subst r
  have ev : ∀ᶠ t in 𝓝 y, m ≠ 0 →
      ∃ z ∈ Y, P.r z = t ∧ ¬Near P.gate z := by
    by_cases h0 : m = 0
    · exact Eventually.of_forall fun _ n => (n h0).elim
    have e := targets c h h0
    rw [a.read] at e
    exact e.mono fun _ ht _ => ht
  have fst : Tendsto Prod.fst (𝓝 (y,w)) (𝓝 y) := continuousAt_fst
  have snd : Tendsto (fun z : Base k × Base (n+1) => projPt z.2)
      (𝓝 (y,w)) (𝓝 (projPt w)) :=
    (smooth_proj (normalized a.1.1).2.1).self_of_nhds.continuousAt.tendsto.comp
      (continuous_snd.tendsto (y,w))
  filter_upwards [p,fst.eventually ev,snd.eventually (relabel c h),
    fst.eventually (show ∀ᶠ u in 𝓝 y, (A.cover b e).Good u from
      (A.cover b e).isOpen_good.mem_nhds gy)]
    with z hz hu hf good
  intro m' hm' hm
  by_cases hit : Actual Y b e z.1 z.2
  · have r' := hf (fun t ht et u => (hz hm t ht (et.trans hit.read) u).2.symm)
    obtain ⟨Q,_⟩ := focus hit good hm
    exact unique_label Q ((hm' good hm).2 ad hit) r'
  have z0 : m' = 0 := not_ne_iff.mp fun n => hit ((hm' good hm).1 n).2
  have m0 : m = 0 := by
    by_contra ne
    obtain ⟨t,ht,pt,nt⟩ := hu ne
    exact hit (hz hm t ht pt nt).1
  exact z0.trans m0.symm

theorem records_flat (reg : LocalDegree.Regular T)
    {m : Base k → Base (n+1) → ℂ}
    (h : ∀ y w, Recorded A T ν v b e y w (m y w)) :
    (A.cover b e).FlatLabels m := by
  intro y gy w mem
  by_cases ha : Admissible b e ∧ Actual Y b e y w
  · exact (same_label reg ha.1 ha.2 gy mem (h y w)).mono
      fun z hz => hz _ (h _ _)
  have zero : m y w = 0 := not_ne_iff.mp fun n => ha ((h y w gy mem).1 n)
  have near : ∀ᶠ z in 𝓝 (y,w), ¬(Admissible b e ∧ Actual Y b e z.1 z.2) := by
    by_cases ad : Admissible b e
    · have na : ¬ Actual Y b e y w := fun a => ha ⟨ad,a⟩
      exact (absent (projective_compact A.small.1).isClosed na).mono fun z a g => a g.2
    exact Eventually.of_forall fun z h => ad h.1
  have fst : Tendsto Prod.fst (𝓝 (y,w)) (𝓝 y) := continuousAt_fst
  filter_upwards [near,fst.eventually
    (show ∀ᶠ t in 𝓝 y, (A.cover b e).Good t from
      (A.cover b e).isOpen_good.mem_nhds gy)] with z nz gz
  intro hmem
  exact (not_ne_iff.mp fun n => nz ((h _ _ gz hmem).1 n)).trans zero.symm

theorem law_of_regular (A : Atlas Y k) (reg : LocalDegree.Regular T)
    (ν : Measure (Base k)) [ν.IsAddHaarMeasure]
    (v : Module.Basis (Fin (2*k)) ℝ (Base k)) :
    ∃ L : Labels A, Law T ν v L := by
  choose f hf using record_exists A reg ν v
  let labels : Labels A := {
    m := f
    flat := fun b e => records_flat reg (hf b e)
    support := fun b e y gy w mem nz => ((hf b e y w gy mem).1 nz).2 }
  refine ⟨labels,fun b e g x z hx => ?_⟩
  have adm := admissible_section z.1.sectionAt
  have a : Actual Y b e (readAt b e x) (liftAt b x) :=
    ⟨⟨lift_normal z.1.room.1,by rw [proj_lift A.small.1 hx z.1.room.1]; exact hx⟩,rfl⟩
  have pt := ((A.cover b e).mem_fibre z.2).mpr (z.above hx)
  have h := (hf b e _ _ z.2 pt).2 adm a
  rw [proj_lift A.small.1 hx z.1.room.1] at h
  exact h

theorem vanishing_of_regular (sm : SmallSupport n k Y) (reg : LocalDegree.Regular T)
    {a : Form (HSpace n) (2*k)} (ha : Germ Y a) {M : ℝ} (bd : ∀ z, ‖a z‖ ≤ M)
    (kill : Kills Y k a) :
    T.value a = 0 := by
  have dim : Module.finrank ℝ (Base k) = 2*k := by
    simp only [Base,Module.finrank_pi_fintype,Complex.finrank_real_complex,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  let B := Module.finBasisOfFinrankEq ℝ (Base k) dim
  obtain ⟨_,law⟩ := law_of_regular (atlas sm) reg volume B
  exact value_zero law ha bd kill

end ProjectiveDrop.Atlas
end
end

-- OpenPrism
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open CategoryTheory VerifiedStokes.W863SingularHomology VerifiedStokes.W863PrismTransport
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863NaturalCylinder VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives VerifiedStokes.W863SimplexInterior
open VerifiedStokes.W863SupportClasses VerifiedStokes.W863RegisteredSubdivision
open VerifiedStokes.W863SmallChains VerifiedStokes.SmoothReduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U V : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem enlarge {a : Chain j E} (hx : ChainIn X a) (sub : X ⊆ U) : ChainIn U a :=
  fun s h t => sub (hx s h t)

theorem stays_open {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ U)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ U := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩

theorem prism_open {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ U)
    (a : Chain j E) (hx : ChainIn X a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    let q := rounded c Q R j a
    let P := prism (homotopy (transform c Q) R R.continuous) j a
    ChainIn U q ∧ ChainIn U P ∧ (IsCycle a → boundary j P = a - q) := by
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn U z := by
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
  have in_prism : ChainIn U (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_open R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  exact ⟨inside,in_prism,fun hz => (boundary_on_cycle H a hz).trans
    (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)⟩

theorem compare_open {ι : Type} (sub : X ⊆ U) (c : ι → E) (Q : E → ι) (R : C(E,E))
    (hr : ContDiff ℝ ∞ R) (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ U)
    (m : ℕ) (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : controlled δ (((subdivision j)^[m]) a)) :
    let q := rounded c Q R j (((subdivision j)^[m]) a)
    ChainIn U q ∧ IsSmoothChain q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) E, ChainIn U b ∧ (IsSmoothChain a → IsSmoothChain b) ∧
        boundary j b = a - q := by
  classical
  let u := ((subdivision j)^[m]) a
  let q := rounded c Q R j u
  let P := prism (homotopy (transform c Q) R R.continuous) j u
  obtain ⟨hi,hP,hb⟩ := prism_open c Q R fixed near tube u (iterate_inside m a hx) small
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
    b+P,(mem_supportedChains U _).mp (Submodule.add_mem _ ((mem_supportedChains U _).mpr (enlarge ib sub))
      ((mem_supportedChains U _).mpr hP)),fun ha => ?_,?_⟩
  · exact (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb ha))
      ((mem_smooth _).mpr (smooth_prism c Q R hr (smooth_iterate m ha))))
  · rw [map_add,eb,e]
    change a - u + (u - q) = a - q
    abel

end CycleIntegral
end
end

-- OpenApproximation
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open CategoryTheory VerifiedStokes.W863SingularHomology VerifiedStokes.W863PrismTransport
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863NaturalCylinder VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives VerifiedStokes.W863SimplexInterior
open VerifiedStokes.W863SupportClasses VerifiedStokes.W863RegisteredSubdivision
open VerifiedStokes.W863SmallChains VerifiedStokes.SmoothReduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U V : Set E} {j : ℕ}

open Metric

omit [NormedSpace ℝ E] in
theorem carrier (a : Chain j E) (ha : ChainIn U a) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ChainIn K a := by
  let K := ⋃ s ∈ (↑a.support : Set (Simplex j E)), Set.range s
  refine ⟨K,a.support.finite_toSet.isCompact_biUnion
    (fun s _ => isCompact_range s.continuous),?_,?_⟩
  · intro x hx
    obtain ⟨s,hs,t,rfl⟩ := mem_iUnion₂.mp hx
    exact ha s (Finsupp.mem_support_iff.mp hs) t
  intro s hs t
  exact mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,t,rfl⟩

theorem blend_tube (c : IsCompact X) (o : IsOpen U) (sub : X ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y : E, dist y x < δ →
      ∀ t ∈ Icc (0:ℝ) 1, blend t x y ∈ U := by
  obtain ⟨δ,hδ,h⟩ := c.exists_cthickening_subset_open o sub
  exact ⟨δ,hδ,fun x hx y hy t ht =>
    h (mem_cthickening_of_dist_le _ _ _ _ hx ((dist_blend ht x y).trans hy.le))⟩

theorem smooth_near (o : IsOpen U) {a : Chain j E} (hx : ChainIn U a) (hz : IsCycle a) :
    ∃ b : Chain j E, ChainIn U b ∧ IsSmoothChain b ∧ IsCycle b ∧
      ∃ p : Chain (j+1) E, ChainIn U p ∧ boundary j p = a - b := by
  obtain ⟨K,c,sub,h⟩ := carrier a hx
  obtain ⟨δ,hδ,tube⟩ := blend_tube c o sub
  obtain ⟨m,hm⟩ := eventually_diameter a (half_pos hδ)
  have ne : ∀ x ∈ K, dist (id (id x)) x < δ / 2 :=
    fun x _ => (dist_self x).trans_lt (half_pos hδ)
  obtain ⟨i,s,z,p,ip,_,eq⟩ := compare_open sub id id (ContinuousMap.id E) contDiff_id
    (fun _ _ => rfl) ne tube m a h hz (hm m le_rfl)
  exact ⟨_,i,s,z,p,ip,eq⟩

theorem smooth_bound (o : IsOpen U) {a : Chain j E} (hx : ChainIn U a) (hs : IsSmoothChain a)
    {p : Chain (j+1) E} (hp : ChainIn U p) (ep : boundary j p = a) :
    ∃ b : Chain (j+1) E, ChainIn U b ∧ IsSmoothChain b ∧ boundary j b = a := by
  classical
  obtain ⟨K,c,s,h⟩ := carrier a hx
  obtain ⟨L,d,t,k⟩ := carrier p hp
  have sub := union_subset s t
  obtain ⟨δ,hδ,tube⟩ := blend_tube (c.union d) o sub
  let R := ContinuousMap.id E
  have hz : IsCycle a := ep ▸ isCycle_boundary j p
  have ne : ∀ x ∈ K ∪ L, dist (id (id x)) x < δ / 2 :=
    fun x _ => (dist_self x).trans_lt (half_pos hδ)
  obtain ⟨ma,ha⟩ := eventually_diameter a (half_pos hδ)
  obtain ⟨mp,hm⟩ := eventually_diameter p (half_pos hδ)
  let m := max ma mp
  let v := ((subdivision (j+1))^[m]) p
  obtain ⟨_,_,_,b,ib,sb,eb⟩ := compare_open sub id id R contDiff_id (fun _ _ => rfl)
    ne tube m a (enlarge h subset_union_left) hz (ha m (le_max_left _ _))
  have i := (prism_open id id R (fun _ _ => rfl) ne tube v
    (iterate_inside m p (enlarge k subset_union_right)) (hm m (le_max_right _ _))).1
  refine ⟨b + rounded id id R (j+1) v,
    (mem_supportedChains U _).mp (Submodule.add_mem _ ((mem_supportedChains U _).mpr ib)
      ((mem_supportedChains U _).mpr i)),
    (mem_smooth _).mp (Submodule.add_mem _ ((mem_smooth _).mpr (sb hs))
      ((mem_smooth _).mpr (smooth_rounded id id R contDiff_id v))),?_⟩
  rw [map_add,eb,rounded_boundary,boundary_iterate,ep,sub_add_cancel]

end CycleIntegral
end
end

-- OpenStokes
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

theorem zero_period (van : ∀ x ∈ U, η x = 0) (ia : ChainIn U a) (sa : IsSmoothChain a) :
    periods η a = 0 := by
  rw [periods_eq,period]
  apply Finset.sum_eq_zero
  intro s hs
  have h := Finsupp.mem_support_iff.mp hs
  dsimp only
  obtain ⟨g,d,e⟩ := sa _ h
  rw [period_formula _ _ _ (contDiff_infty.mpr d) e]
  suffices (∫ x in Domain j, η (g x) (fun i => fderiv ℝ g x (basisVec i))) = 0 from
    by rw [this,mul_zero]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := j)] with x hi
  have hx := interior_subset hi
  have eq : g (affine (bary x hx)) = s (bary x hx) := e _
  rw [affine_bary] at eq
  have inside : g x ∈ U := by rw [eq]; exact ia _ h _
  rw [van _ inside]
  rfl

theorem continuous_stokes (o : IsOpen U) (d : ContDiff ℝ 1 η)
    (cl : ∀ x ∈ U, extDeriv η x = 0)
    (ia : ChainIn U a) (sa : IsSmoothChain a)
    {p : Chain (j+1) (HSpace n)} (hp : ChainIn U p) (ep : boundary j p = a) :
    periods η a = 0 := by
  obtain ⟨b,i,s,e⟩ := smooth_bound o ia sa hp ep
  rw [← e,stokes_chain d s]
  exact zero_period cl i s

structure Approx (U : Set (HSpace n)) (c a : Chain j (HSpace n)) : Prop where
  inside : ChainIn U a
  smooth : IsSmoothChain a
  cycle : IsCycle a
  bound : ∃ p : Chain (j+1) (HSpace n), ChainIn U p ∧ boundary j p = c - a

theorem exists_approx (o : IsOpen U) (ic : ChainIn U c) (zc : IsCycle c) :
    ∃ a, Approx U c a := by
  obtain ⟨a,i,s,z,b⟩ := smooth_near o ic zc
  exact ⟨a,i,s,z,b⟩

theorem Approx.mono (h : Approx U c a) (sub : U ⊆ V) : Approx V c a := by
  obtain ⟨p,i,e⟩ := h.bound
  exact ⟨enlarge h.inside sub,h.smooth,h.cycle,p,enlarge i sub,e⟩

theorem compare_periods (o : IsOpen U) (d : ContDiff ℝ 1 η)
    (cl : ∀ x ∈ U, extDeriv η x = 0) (ha : Approx U c a) (hb : Approx U c b) :
    periods η a = periods η b := by
  obtain ⟨p,i,e⟩ := ha.bound
  obtain ⟨q,k,f⟩ := hb.bound
  have ia : ChainIn U (a-b) := (mem_supportedChains U _).mp
    (Submodule.sub_mem _ ((mem_supportedChains U _).mpr ha.inside)
      ((mem_supportedChains U _).mpr hb.inside))
  have sa : IsSmoothChain (a-b) := (mem_smooth _).mp
    (Submodule.sub_mem _ ((mem_smooth _).mpr ha.smooth) ((mem_smooth _).mpr hb.smooth))
  have ip : ChainIn U (q-p) := (mem_supportedChains U _).mp
    (Submodule.sub_mem _ ((mem_supportedChains U _).mpr k) ((mem_supportedChains U _).mpr i))
  have ep : boundary j (q-p) = a-b := by rw [map_sub,e,f]; abel
  rw [← sub_eq_zero,← map_sub]
  exact continuous_stokes o d cl ia sa ip ep

end CycleIntegral
end
end

-- ChainSampler
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open ClosedPeriod FibreMeasure
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

theorem extension_smooth {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s) :
    ContDiff ℝ ∞ (simplexExtension s) := by
  rw [simplexExtension,dif_pos hs]
  exact contDiff_infty.mpr hs.choose_spec.1

def sample (a : Chain j (HSpace n)) (sa : IsSmoothChain a) : LocalDegree.Sampler (HSpace n) j where
  I := Simplex j (HSpace n)
  terms := a.support
  K := Domain j
  comp := compact_domain _
  value := simplexExtension
  vel := fun s t i => fderiv ℝ (simplexExtension s) t (basisVec i)
  c := fun s => ↑(a s)
  cv := fun s h => (extension_smooth (sa s (Finsupp.mem_support_iff.mp h))).continuous
  cd := fun s h => continuous_pi fun i =>
    ((extension_smooth (sa s (Finsupp.mem_support_iff.mp h))).continuous_fderiv
      (by simp)).clm_apply continuous_const

theorem read_sample (sa : IsSmoothChain a) (η : AmbientForm (HSpace n) j) :
    periods η a = (sample a sa).run η := by
  rw [periods_eq]
  rfl

theorem integrable_sample (sa : IsSmoothChain a) {s : Simplex j (HSpace n)}
    (hs : s ∈ a.support) (d : ContDiff ℝ 1 η) :
    IntegrableOn (fun t => η (simplexExtension s t)
      (fun i => fderiv ℝ (simplexExtension s) t (basisVec i))) (Domain j) := by
  have h := extension_smooth (sa _ (Finsupp.mem_support_iff.mp hs))
  have df : ContDiff ℝ 1 (fderiv ℝ (simplexExtension s)) := h.fderiv_right (by decide)
  have r := ClosedPeriod.eval_smooth (v := fun t i =>
    fderiv ℝ (simplexExtension s) t (basisVec i))
    (d.comp (contDiff_infty.mp h 1)) (fun _ => df.clm_apply contDiff_const)
  exact r.continuous.continuousOn.integrableOn_compact (compact_domain _)

theorem period_sub (sa : IsSmoothChain a) (d : ContDiff ℝ 1 η) (e : ContDiff ℝ 1 θ) :
    periods (η-θ) a = periods η a - periods θ a := by
  rw [periods_eq,periods_eq,periods_eq,period,period,period]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s h
  dsimp only
  rw [← mul_sub]
  congr 1
  exact integral_sub (integrable_sample sa h d) (integrable_sample sa h e)

end CycleIntegral
end
end

-- ChainPush
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open CategoryTheory VerifiedStokes.W863SingularHomology VerifiedStokes.W863PrismTransport
open VerifiedStokes.W863PrismSupport VerifiedStokes.W863PrismCoordinates
open VerifiedStokes.W863NaturalCylinder VerifiedStokes.W863VertexRounding
open VerifiedStokes.W863SmallRepresentatives VerifiedStokes.W863SimplexInterior
open VerifiedStokes.W863SupportClasses VerifiedStokes.W863RegisteredSubdivision
open VerifiedStokes.W863SmallChains VerifiedStokes.SmoothReduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U V : Set E} {j : ℕ}

variable (F : C(E,E))
def push (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => F.comp s)

omit [NormedSpace ℝ E] in
theorem push_single (s : Simplex j E) (v : ℚ) :
    push F j (Finsupp.single s v) = Finsupp.single (F.comp s) v :=
  Finsupp.mapDomain_single

omit [NormedSpace ℝ E] in
theorem push_pre {c : Chain j E} (s : Simplex j E) (hs : push F j c s ≠ 0) :
    ∃ t ∈ c.support, F.comp t = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => F.comp t)
      (s := c) (Finsupp.mem_support_iff.mpr hs))

omit [NormedSpace ℝ E] in
theorem push_boundary (a : Chain (j+1) E) :
    boundary j (push F (j+1) a) = push F j (boundary j a) := by
  classical
  suffices (boundary j).comp (push F (j+1)) = (push F j).comp (boundary j) from
    LinearMap.congr_fun this a
  apply Finsupp.lhom_ext
  intro s r
  simp only [LinearMap.comp_apply,push_single,boundary,Finsupp.linearCombination_single,
    map_smul,map_sum]
  rfl

omit [NormedSpace ℝ E] in
theorem push_inside {a : Chain j E} (ha : ChainIn X a) (map : MapsTo F X U) :
    ChainIn U (push F j a) := by
  intro s hs t
  obtain ⟨s',h,rfl⟩ := push_pre F s hs
  exact map (ha _ (Finsupp.mem_support_iff.mp h) _)

theorem push_smooth {a : Chain j E} (ha : IsSmoothChain a) (d : ContDiff ℝ ∞ F) :
    IsSmoothChain (push F j a) := by
  intro s hs
  obtain ⟨s',h,rfl⟩ := push_pre F s hs
  obtain ⟨g,hg,he⟩ := ha _ (Finsupp.mem_support_iff.mp h)
  exact ⟨F ∘ g,fun i => (contDiff_infty.mp d i).comp (hg i),
    fun t => congrArg F (he t)⟩

omit [NormedSpace ℝ E] in
theorem push_fixed {a : Chain j E} (ha : ChainIn X a) (fix : ∀ x ∈ X, F x = x) :
    push F j a = a := by
  apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
  intro s hs
  have eq : F.comp s = s := ContinuousMap.ext fun x => fix _ (ha s (Finsupp.mem_support_iff.mp hs) x)
  rw [push_single,eq,LinearMap.id_apply]

theorem push_close {a : Chain j E} (ha : ChainIn X a) (z : IsCycle a)
    {δ : ℝ} (near : ∀ x, dist (F x) x < δ)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, blend t x y ∈ U) :
    ∃ p : Chain (j+1) E, ChainIn U p ∧ boundary j p = a - push F j a := by
  let A : Transform E := { obj := fun s => F.comp s, map_obj := fun _ _ => rfl }
  let R := ContinuousMap.id E
  let H := homotopy A R R.continuous
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s _
    rw [endpoint_single,zero_simplex,LinearMap.id_apply]
    rfl
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = push F j a := by
    apply agree_on_support
    intro s _
    rw [endpoint_single,one_simplex,push_single]
    rfl
  refine ⟨prism H j a,?_,(boundary_on_cycle H a z).trans
    (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)⟩
  apply inside_prism
  intro s hs i
  rw [show piece H i s = _ from piece_eq A R R.continuous i s]
  exact stays_open R R.continuous tube s (A.obj s) (ha _ (Finsupp.mem_support_iff.mp hs))
    (fun t => near _) (spatial i) (temporal i)

end CycleIntegral
end
end

-- NaturalPush
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open ClosedPeriod FibreMeasure
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

open VerifiedStokes.W863SmallRepresentatives
variable (F : C(HSpace n,HSpace n))
theorem simplex_push (d : ContDiff ℝ ∞ F) {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (η : AmbientForm (HSpace n) j) :
    simplexPeriod η (F.comp s) = simplexPeriod (back F η) s := by
  obtain ⟨g,h,e⟩ := hs
  have dg := contDiff_infty.mpr h
  rw [period_formula η (F.comp s) (F ∘ g) (d.comp dg) (fun t => congrArg F (e t)),period_formula _ _ _ dg e]
  apply integral_congr_ae
  filter_upwards with t
  rw [fderiv_comp _ (d.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl

theorem period_push (d : ContDiff ℝ ∞ F) (sa : IsSmoothChain a) (η : AmbientForm (HSpace n) j) :
    periods η (push F j a) = periods (back F η) a := by
  apply VerifiedStokes.W863PrismSupport.agree_on_support ((periods η).comp (push F j))
    (periods (back F η)) a
  intro s hs
  rw [LinearMap.comp_apply,push_single]
  simp only [periods,Finsupp.linearCombination_single,
    simplex_push F d (sa _ (Finsupp.mem_support_iff.mp hs))]

theorem Approx.transport (d : ContDiff ℝ ∞ F) (map : MapsTo F V U) (z : IsCycle c)
    (h : Approx V c a)
    {q : Chain (j+1) (HSpace n)} (iq : ChainIn U q) (eq : boundary j q = c - push F j c) :
    Approx U c (push F j a) := by
  obtain ⟨p,i,e⟩ := h.bound
  have ip := push_inside F i map
  have eb : boundary j (q + push F (j+1) p) = c - push F j a := by
    rw [map_add,push_boundary,e,map_sub,eq]
    abel
  exact ⟨push_inside F h.inside map,push_smooth F h.smooth d,
    cycle_of_boundary_sub z _ eb,_,(mem_supportedChains U _).mp
      (Submodule.add_mem _ ((mem_supportedChains U _).mpr iq)
        ((mem_supportedChains U _).mpr ip)),eb⟩

theorem Approx.fix (d : ContDiff ℝ ∞ F) (map : MapsTo F V U) (z : IsCycle c)
    (h : Approx V c a) (fc : push F j c = c) :
    Approx U c (push F j a) :=
  Approx.transport F d map z h ((mem_supportedChains U (0 : Chain (j+1) (HSpace n))).mp
    (Submodule.zero_mem _)) (by rw [map_zero,fc,sub_self])

end CycleIntegral
end
end

-- GermValue
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open ClosedPeriod FibreMeasure
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

def Reads (X : Set (HSpace n)) (c : Chain j (HSpace n)) (η : AmbientForm (HSpace n) j)
    (z : ℂ) :=
  ∀ U, IsOpen U → X ⊆ U → (∀ x ∈ U, extDeriv η x = 0) →
    ∀ a, Approx U c a → z = periods η a

def value (X : Set (HSpace n)) (c : Chain j (HSpace n))
    (η : AmbientForm (HSpace n) j) : ℂ := by
  classical
  exact if h : ∃ z, Reads X c η z then h.choose else 0

theorem neighborhood (g : Germ X η) :
    ∃ U, IsOpen U ∧ X ⊆ U ∧ ∀ x ∈ U, extDeriv η x = 0 :=
  ⟨interior {x | extDeriv η x = 0},isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (g.closed x hx),fun x h => show x ∈ {z | extDeriv η z = 0} from interior_subset h⟩

theorem germ_on (o : IsOpen U) (sub : X ⊆ U) (d : ContDiff ℝ 1 η)
    (cl : ∀ x ∈ U, extDeriv η x = 0) : Germ X η :=
  ⟨d,fun _ h => Filter.mem_of_superset (o.mem_nhds (sub h)) (fun x hx => cl x hx)⟩

variable (ic : ChainIn X c) (zc : IsCycle c)
include ic zc

theorem read_value (d : ContDiff ℝ 1 η) : Reads X c η (value X c η) := by
  classical
  intro U o sub cl a ha
  have h : ∃ z, Reads X c η z := by
    refine ⟨periods η a,fun V v t cv b hb => ?_⟩
    obtain ⟨p,hp⟩ := exists_approx (o.inter v) (enlarge ic (subset_inter sub t)) zc
    exact (compare_periods o d cl ha (hp.mono inter_subset_left)).trans
      (compare_periods v d cv (hp.mono inter_subset_right) hb)
  rw [value,dif_pos h]
  exact h.choose_spec U o sub cl a ha

theorem regular_values (o : IsOpen U) (sub : X ⊆ U) :
    ∃ J : LocalDegree.Sampler (HSpace n) j, ∀ η,
      ContDiff ℝ 1 η → (∀ x ∈ U, extDeriv η x = 0) → value X c η = J.run η := by
  obtain ⟨a,h⟩ := exists_approx o (enlarge ic sub) zc
  exact ⟨sample a h.smooth,fun η d cl =>
    (read_value ic zc d U o sub cl a h).trans (read_sample h.smooth η)⟩

theorem value_zero (g : Germ X η) (off : ∀ z ∈ X, Dead η z) :
    value X c η = 0 := by
  obtain ⟨U,o,sub,cl⟩ := neighborhood g
  let V := U ∩ interior {z | η z = 0}
  have i : X ⊆ V := fun x hx => ⟨sub hx,mem_interior_iff_mem_nhds.mpr (off _ hx)⟩
  have v : IsOpen V := o.inter isOpen_interior
  obtain ⟨a,h⟩ := exists_approx v (enlarge ic i) zc
  rw [read_value ic zc g.c1 V v i (fun z hz => cl z hz.1) a h]
  exact zero_period (fun x hz => show x ∈ {z | η z = 0} from interior_subset hz.2) h.inside h.smooth

theorem value_sub (g : Germ X η) (h : Germ X θ) :
    value X c (η-θ) = value X c η - value X c θ := by
  obtain ⟨U,o,sub,cl⟩ := neighborhood g
  obtain ⟨V,v,t,cv⟩ := neighborhood h
  obtain ⟨W,w,u,cw⟩ := neighborhood (g.sub h)
  obtain ⟨a,k⟩ := exists_approx ((o.inter v).inter w)
    (enlarge ic (subset_inter (subset_inter sub t) u)) zc
  have b := k.mono inter_subset_left
  rw [read_value ic zc (g.sub h).c1 W w u cw a (k.mono inter_subset_right),
      read_value ic zc g.c1 U o sub cl a (b.mono inter_subset_left),
      read_value ic zc h.c1 V v t cv a (b.mono inter_subset_right)]
  exact period_sub k.smooth g.c1 h.c1

end CycleIntegral
end
end

-- CyclePairing
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open ClosedPeriod FibreMeasure
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

variable (ic : ChainIn X c) (zc : IsCycle c)
include ic zc

theorem invariant (F : C(HSpace n,HSpace n)) (d : ContDiff ℝ ∞ F)
    (o : IsOpen U) (sub : X ⊆ U) (map : MapsTo F X U)
    (de : ContDiff ℝ 1 η) (cl : ∀ z ∈ U, extDeriv η z = 0)
    {q : Chain (j+1) (HSpace n)} (iq : ChainIn U q) (eq : boundary j q = c - push F j c) :
    Germ X (back F η) ∧ value X c (back F η) = value X c η := by
  let V := F ⁻¹' U
  have v : IsOpen V := o.preimage F.continuous
  have t : X ⊆ V := fun _ hx => map hx
  have f : MapsTo F V U := fun _ h => h
  have df := back_c1 d de
  have cv : ∀ z ∈ V, extDeriv (back F η) z = 0 :=
    fun _ h => d_back de d (cl _ (f h))
  obtain ⟨a,k⟩ := exists_approx v (enlarge ic t) zc
  have p := Approx.transport F d f zc k iq eq
  refine ⟨germ_on v t df cv,?_⟩
  rw [read_value ic zc df V v t cv a k,read_value ic zc de U o sub cl _ p,
    period_push F d k.smooth]

theorem fixed_value (g : Germ X η) {r : HSpace n → HSpace n}
    (d : ContDiff ℝ ∞ r) (fix : ∀ z ∈ X, r z = z) : value X c (back r η) = value X c η := by
  obtain ⟨U,o,sub,cl⟩ := neighborhood g
  let F : C(HSpace n,HSpace n) := ⟨r,d.continuous⟩
  have map : MapsTo F X U := fun z h => (show F z = z from fix z h).symm ▸ sub h
  have h := push_fixed F ic fix
  exact (invariant ic zc F d o sub map g.c1 cl
    ((mem_supportedChains U (0 : Chain (j+1) (HSpace n))).mp (Submodule.zero_mem _))
    (by rw [map_zero,h,sub_self])).2

theorem small_value (comp : IsCompact X) (g : Germ X η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : HSpace n → HSpace n, ContDiff ℝ ∞ r →
      (∀ z, dist (r z) z < δ) → Germ X (back r η) ∧ value X c (back r η) = value X c η := by
  obtain ⟨U,o,sub,cl⟩ := neighborhood g
  obtain ⟨δ,h,tube⟩ := blend_tube comp o sub
  refine ⟨δ,h,fun r d near => ?_⟩
  let F : C(HSpace n,HSpace n) := ⟨r,d.continuous⟩
  have map : MapsTo F X U := by
    intro z hz
    simpa only [VerifiedStokes.W863PrismCoordinates.blend_one] using
      tube z hz (F z) (near z) 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨q,iq,eq⟩ := push_close F ic zc near tube
  exact invariant ic zc F d o sub map g.c1 cl iq eq

def pairing (ic : ChainIn X c) (zc : IsCycle c) (comp : IsCompact X) : Pairing X j where
  value := value X c
  zero := fun _ g => value_zero ic zc g
  sub := fun _ _ g h => value_sub ic zc g h
  fixed := fun _ g _ d fix => fixed_value ic zc g d fix
  small := fun _ g => small_value ic zc comp g

theorem regular_pairing (comp : IsCompact X) : LocalDegree.Regular (pairing ic zc comp) :=
  fun _ o sub => regular_values ic zc o sub

omit ic zc in
theorem vanishing {k : ℕ} {Y : Set (HSpace n)} {b : Chain (2*k) (HSpace n)}
    (sm : SmallSupport n k Y) (ib : ChainIn Y b) (zb : IsCycle b)
    {a : Form (HSpace n) (2*k)} (ha : Germ Y a) {M : ℝ} (bd : ∀ z, ‖a z‖ ≤ M)
    (kill : ProjectiveDrop.Kills Y k a) : value Y b a = 0 :=
  ProjectiveDrop.Atlas.vanishing_of_regular sm
    (regular_pairing ib zb (VerifiedStokes.PairCompact.projective_compact sm.1)) ha bd kill

end CycleIntegral
end
end

-- TestGerms
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open ClosedPeriod FibreMeasure
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

variable {k d : ℕ} {Y : Set (HSpace n)}

theorem unbounded {T : Pairing Y (2*k)} (sm : SmallSupport n k Y)
    (reg : LocalDegree.Regular T) {a : Form (HSpace n) (2*k)}
    (g : Germ Y a) (kill : ProjectiveDrop.Kills Y k a) : T.value a = 0 := by
  obtain ⟨f,hf,cf,_,plateau,_⟩ := ThinCollapse.cutoff
    (VerifiedStokes.PairCompact.projective_compact sm.1) isOpen_univ (subset_univ Y)
  let b : Form (HSpace n) (2*k) := fun z => f z • a z
  have db : ContDiff ℝ 1 b := (contDiff_infty.mp hf 1).smul g.c1
  have eq (z) (hz : z ∈ Y) : a =ᶠ[𝓝 z] b := by
    filter_upwards [plateau z hz] with w hw
    simp only [b,hw,one_smul]
  have gb : Germ Y b := by
    refine ⟨db,fun z hz => ?_⟩
    filter_upwards [g.closed z hz,(eq z hz).eventuallyEq_nhds] with w cl h
    rw [← h.extDeriv_eq,cl]
  have cb : HasCompactSupport b := cf.smul_right (f' := a)
  obtain ⟨M,bd⟩ := cb.exists_bound_of_continuous db.continuous
  have kb : ProjectiveDrop.Kills Y k b := by
    intro G t s i v
    unfold along
    rw [← (eq _ i.self_of_nhds).self_of_nhds]
    exact kill _ _ s i v
  rw [LocalDegree.pair_congr (T := T) g gb eq]
  exact ProjectiveDrop.Atlas.vanishing_of_regular sm reg gb bd kb

theorem tangential {η : AmbientForm (HSpace n) (2*k)}
    (hX : SmoothProj n d X) (test : OffDiagonalTest X d k η)
    {r : HSpace n → HSpace n} (dr : ContDiff ℝ ∞ r) (o : IsOpen U) (map : MapsTo r U X) :
    ∀ z ∈ U, extDeriv (back r η) z = 0 := by
  have de : ContDiff ℝ 1 η := by simpa using test.1 1
  obtain ⟨a,b,_,_,tangent⟩ := test.2
  intro z hz
  have im : ∀ᶠ w in 𝓝 z, r w ∈ X := (o.eventually_mem hz).mono fun _ h => map h
  obtain ⟨V,f,hol,p,hp,e,L,l⟩ := tangent_lift hX dr.contDiffAt im
  unfold back
  rw [extDeriv_pullback (de.differentiable one_ne_zero _) dr.contDiffAt (by simp; decide)]
  apply ContinuousAlternatingMap.ext
  intro v
  change extDeriv η (r z) (fun i => fderiv ℝ r z (v i)) = 0
  rw [← e,l]
  exact (tangent V f hol p hp).1 (fun i => L (v i))

theorem still_kills {η : AmbientForm (HSpace n) (2*k)}
    (hX : SmoothProj n d X) (test : OffDiagonalTest X d k η)
    (sm : SmallSupport n k Y) (sub : Y ⊆ X)
    {r : HSpace n → HSpace n} (dr : ContDiff ℝ ∞ r) (fix : ∀ z ∈ X, r z = z) :
    ProjectiveDrop.Kills Y k (back r η) := by
  intro G t s h v
  rw [fixed_along dr (fun z hz => fix z (sub hz)) η t s h]
  exact ProjectiveDrop.test_kills hX sub sm test G t s h v

end CycleIntegral
end
end

-- SupportedPeriods
section
open VerifiedStokes OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CycleIntegral
open VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SupportClasses
open VerifiedStokes.W863SimplexSlice VerifiedStokes.SmoothReduction VerifiedStokes.SimplexStokes
open ClosedPeriod FibreMeasure
variable {n j : ℕ} {X U V : Set (HSpace n)} {c a b : Chain j (HSpace n)}
  {η θ : AmbientForm (HSpace n) j}

theorem support_zero {k d : ℕ} {Y : Set (HSpace n)} {η : AmbientForm (HSpace n) (2*k)}
    (hX : SmoothProj n d X) (test : OffDiagonalTest X d k η)
    (L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℂ)
    (kill : ∀ b, ChainIn X b → L (boundary (2*k) b) = 0)
    (read : ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → L c = period η c)
    (sub : Y ⊆ X) (sm : SmallSupport n k Y)
    {c : Chain (2*k) (HSpace n)} (ic : ChainIn Y c) (zc : IsCycle c) :
    L c = 0 := by
  obtain ⟨r,dr,fix,V,v,s,map⟩ := VerifiedStokes.W863ProjectiveRetraction.exists_retraction hX
  let F : C(HSpace n,HSpace n) := ⟨r,dr.continuous⟩
  have dr' : ContDiff ℝ ∞ F := dr
  have dη : ContDiff ℝ 1 η := by simpa using test.1 1
  have d := back_c1 dr' dη
  have cl := tangential hX test dr' v map
  have i := sub.trans s
  obtain ⟨a,ha⟩ := exists_approx v (enlarge ic i) zc
  have compact := VerifiedStokes.PairCompact.projective_compact sm.1
  have zero : value Y c (back F η) = 0 := unbounded sm (regular_pairing ic zc compact)
    (germ_on v i d cl) (still_kills hX test sm sub dr' fix)
  rw [read_value ic zc d V v i cl a ha,← period_push F dr' ha.smooth,periods_eq] at zero
  have fc := push_fixed F (enlarge ic sub) fix
  have h := Approx.fix F dr' map zc ha fc
  obtain ⟨p,hp,ep⟩ := h.bound
  have e := kill p hp
  rw [ep,map_sub,read _ h.inside h.smooth h.cycle,zero,sub_zero] at e
  exact e

theorem solution : OMA.R_wp_hodge_conjecture_R3_H2_R1.H2 := by
  intro n d X hX k _
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  change ∀ c ∈ Z, c ∈ B → ∀ η, OffDiagonalTest X d k η → period η c = 0
  intro c hc hb η test
  obtain ⟨a,b,_,_,tangent⟩ := test.2
  obtain ⟨L,kill,read⟩ := VerifiedStokes.PeriodDescent.extension n d (2*k) X hX η (by simpa using test.1 1)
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
    · exact support_zero hX test L kill read sub sm iv zv
    · apply kill
      intro t ht
      by_cases eq : t = s
      · subst t
        exact hs
      · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have e := LinearMap.mem_ker.mp (agree hc)
  rw [LinearMap.sub_apply,ev,LinearMap.mem_ker.mp (small hb),sub_zero] at e
  exact e

end CycleIntegral
end
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1.H2 :=
  CycleIntegral.solution
