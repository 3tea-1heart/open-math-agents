import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H4_R1
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

section

/-!
# Continuous frames off a proper algebraic subset

Proof of wp-hodge-conjecture.R2.H1.R2.H4.R1.H1 by @William7743.
The root statement is by @Hennyrick. R2 is by @matthewalbert-tech.
The next two reductions in this branch are by @William7743.

This is a classical line bundle result. The specified cocycle has a
nowhere vanishing continuous trivialization on the complement of a
proper projective subset. Nothing here asserts a solution of the
general Hodge problem.

The proof builds a nonzero twisted section for both the line bundle
and its dual. Restrict their product to the affine cone. It defines a
homogeneous function with dense nonzero locus. A finite sample bound
combined with interpolation produces a homogeneous polynomial vanishing
on the zeros. We must ensure this polynomial does not vanish everywhere
on X, even after we multiply it by the denominator of the affine chart.

The key additional argument is FlagCech.hit_grid. Choose the number of
interpolation nodes first. The first homogeneous jet has a left inverse.
Consequently a linear projection of the cone contains a neighbourhood
of the first coordinate vector. Rescale the leading linear form to put
every prescribed affine grid point in this projected chart. Hence the
nonzero first coefficient selected by DenseFrame.proper_support is
nonzero at an actual point of the cone with nonzero denominator.
On the resulting nonempty open set, take the section of the dual
bundle evaluated on the normalized lift to get the exact orientation
of the required transition rule.

The interpolation and density proofs adapt my earlier divisor reduction.
The twisted section theorem and its analytic lemmas are from my proof
below, with the necessary change of namespace. The homogeneous projector
identification is due to @AnilAlapati. The code is included so that
only the registered parent and Mathlib need to be imported.
-- Source: https://github.com/William7743/open-math-agents/blob/c4b855c701eef241c82c7ec870673a0b57724164/reductions/wp-hodge-conjecture.R1.H2.R1.H2.R1.lean
-- Source: https://github.com/William7743/open-math-agents/blob/49d375d798971a3b53351047daafe8d6c1bd41e3/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d5dd41dfd7cf6aa0dbe42d876ebfdb85d9760331/reductions/wp-hodge-conjecture.R1.lean
-/

end

section

namespace DenseProjection
open MeasureTheory Metric Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical Topology
noncomputable section

def Twisted : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x) →
    ∃ (m : ℕ) (s : Fin r → (Fin (n+1) → ℂ) → ℂ),
      (∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → ∀ a : ℂ, a ≠ 0 →
        s i (a • z) = a^m * s i z) ∧
      (∀ i (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
        ∀ y ∈ V, projPt (p y) ∈ U i → DifferentiableAt ℂ (fun w => s i (p w)) y) ∧
      (∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j →
        s j z = g i j (projPt z) * s i z) ∧
      ∃ i z, z ≠ 0 ∧ projPt z ∈ X ∩ U i ∧ s i z ≠ 0

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := sum_mul_star_ne_zero hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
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

/-- Division by one linear factor, with the value at the center
subtracted, reduces the bound on the disk by a factor of four. -/
lemma divided_disk {f : ℂ → ℂ} {a : ℂ} {M : ℝ} (ha : ‖a‖ ≤ 1)
    (hd : DifferentiableOn ℂ f (closedBall 0 9))
    (bound : ∀ w : ℂ, ‖w‖ ≤ 9 → ‖f w‖ ≤ M) :
    DifferentiableOn ℂ (dslope f a) (closedBall 0 9) ∧
      ∀ w : ℂ, ‖w‖ ≤ 9 → ‖dslope f a w‖ ≤ M/4 := by
  have at₀ : closedBall (0:ℂ) 9 ∈ 𝓝 a :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball,dist_zero_right]; linarith)
  have h := (Complex.differentiableOn_dslope at₀).2 hd
  refine ⟨h, ?_⟩
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diffContOnCl_ball subset_rfl)
  · intro z hz
    have h9 : ‖z‖ = 9 := by
      simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
    have y : 8 ≤ ‖z-a‖ := by linarith [norm_sub_norm_le z a]
    have ne : z ≠ a := by intro e; rw [e] at h9; linarith
    have m := bound z h9.le
    have p : 0 ≤ M := (norm_nonneg _).trans m
    rw [dslope_of_ne _ ne,slope_def_field,norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖z-a‖)).2
    nlinarith [norm_sub_le (f z) (f a), bound a (by linarith)]
  · rw [closure_ball (0 : ℂ) (by norm_num : (9:ℝ) ≠ 0),mem_closedBall,dist_zero_right]
    exact hw

/-- Newton division on distinct nodes. No bound on inverse node
separation is taken. The last-variable estimate is an inductive input,
stable under linear combinations of values at unused nodes. -/
lemma divided_family {J : Type} (T : Set J) (y : J) (hy : y ∈ T)
    (G : (J → ℂ) → Prop)
    (lin : ∀ u v, G u → G v → ∀ c : ℂ, G (fun x => (u x - v x)/c))
    {D : ℝ} (dn : 0 ≤ D)
    (low : ∀ u, G u → ∀ m : ℝ, 0 ≤ m → (∀ x ∈ T, ‖u x‖ ≤ m) → ‖u y‖ ≤ D*m)
    (S : Finset ℂ) (small : ∀ a ∈ S, ‖a‖ ≤ 1)
    (f : ℂ → J → ℂ) {M : ℝ} (mp : 0 ≤ M)
    (hd : ∀ x ∈ T, DifferentiableOn ℂ (fun w => f w x) (closedBall 0 9))
    (bound : ∀ x ∈ T, ∀ w : ℂ, ‖w‖ ≤ 9 → ‖f w x‖ ≤ M)
    (node : ∀ a ∈ S, G (f a)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖f z y‖ ≤ (2*D+(1/2:ℝ)^S.card)*M := by
  induction S using Finset.induction_on generalizing f M with
  | empty =>
    simp only [Finset.card_empty,pow_zero]
    nlinarith [bound y hy z (by linarith)]
  | @insert a S fresh ih =>
    have ha := small a (Finset.mem_insert_self _ _)
    let g (w : ℂ) (x : J) := dslope (fun t => f t x) a w
    have loc (x : J) (hx : x ∈ T) := divided_disk ha (hd x hx) (bound x hx)
    have gn (w : ℂ) (hw : w ∈ S) : G (g w) := by
      have ne : w ≠ a := by intro e; exact fresh (e ▸ hw)
      have eq : g w = fun x => (f w x - f a x)/(w-a) := by
        funext x
        unfold g
        rw [dslope_of_ne _ ne,slope_def_field]
      rw [eq]
      exact lin _ _ (node w (Finset.mem_insert_of_mem hw)) (node a (Finset.mem_insert_self _ _)) _
    have m4 : 0 ≤ M/4 := by positivity
    have h := ih (fun i hi => small i (Finset.mem_insert_of_mem hi)) g m4
      (fun x hx => (loc x hx).1) (fun x hx => (loc x hx).2) gn
    have k := low (f a) (node a (Finset.mem_insert_self _ _)) M mp
      (fun x hx => bound x hx a (by linarith))
    have step : f z y = f a y + (z-a) * g z y := by
      change f z y = f a y + (z-a) • dslope (fun t => f t y) a z
      rw [sub_smul_dslope, add_sub_cancel]
    rw [step,Finset.card_insert_of_notMem fresh,pow_succ]
    calc
      _ ≤ ‖f a y‖ + ‖z-a‖ * ‖g z y‖ := by
        rw [← norm_mul]
        exact norm_add_le _ _
      _ ≤ D*M + 2*((2*D+(1/2:ℝ)^S.card)*(M/4)) :=
        add_le_add k (mul_le_mul (by linarith [norm_sub_le z a]) h (norm_nonneg _) (by norm_num))
      _ = _ := by ring

lemma cons_box {d : ℕ} (z : ℂ) (x : Fin d → ℂ) {r : ℝ}
    (p : 0 ≤ r) (a : ‖z‖ ≤ r) (b : ‖x‖ ≤ r) :
    ‖(Fin.cons z x : Fin (d+1) → ℂ)‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg p]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using a
  · simpa using (norm_le_pi_norm x j).trans b

lemma first_slot {d : ℕ} (x : Fin d → ℂ) :
    Differentiable ℂ (fun z : ℂ => (Fin.cons z x : Fin (d+1) → ℂ)) := by
  intro z
  rw [differentiableAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact differentiableAt_id
  · simp only [Fin.cons_succ]
    exact differentiableAt_const _

lemma other_slots (d : ℕ) (z : ℂ) :
    Differentiable ℂ (fun x : Fin d → ℂ => (Fin.cons z x : Fin (d+1) → ℂ)) := by
  intro x
  rw [differentiableAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact differentiableAt_const _
  · simp only [Fin.cons_succ]
    exact (differentiableAt_pi.mp (differentiableAt_id (𝕜 := ℂ) (x := x))) j

/-- A holomorphic function vanishing on a finite product grid is small
on the inner polydisk, uniformly in the choice of distinct nodes. -/
theorem grid_bound (d : ℕ) (S : Finset ℂ) (small : ∀ a ∈ S, ‖a‖ ≤ 1)
    (f : (Fin d → ℂ) → ℂ) (hd : DifferentiableOn ℂ f (closedBall 0 9))
    {M : ℝ} (mp : 0 ≤ M) (bound : ∀ w, ‖w‖ ≤ 9 → ‖f w‖ ≤ M)
    (zero : ∀ w, (∀ i, w i ∈ S) → f w = 0)
    (x : Fin d → ℂ) (hx : ‖x‖ ≤ 1) :
    ‖f x‖ ≤ 3^d * (1/2:ℝ)^S.card * M := by
  induction d generalizing M with
  | zero =>
    rw [zero x (by intro i; exact Fin.elim0 i), norm_zero]
    positivity
  | succ d ih =>
    let T := closedBall (0 : Fin d → ℂ) 9
    let G (g : (Fin d → ℂ) → ℂ) := DifferentiableOn ℂ g T ∧
      ∀ w, (∀ i, w i ∈ S) → g w = 0
    have lin : ∀ g h, G g → G h → ∀ c : ℂ, G (fun w => (g w-h w)/c) := by
      intro g h hg hh c
      refine ⟨?_,?_⟩
      · have e : (fun w => (g w - h w)/c) = c⁻¹ • (g-h) := by
          funext w
          simp [div_eq_mul_inv,mul_comm]
        exact e.symm ▸ (hg.1.sub hh.1).const_smul c⁻¹
      intro w hw
      simp only [hg.2 w hw, hh.2 w hw,sub_self, zero_div]
    let z := x 0
    let y : Fin d → ℂ := Fin.tail x
    have a : ‖z‖ ≤ 1 := (norm_le_pi_norm x 0).trans hx
    have b : ‖y‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).2 ?_
      intro i
      exact (norm_le_pi_norm x i.succ).trans hx
    have yT : y ∈ T := by
      unfold T
      rw [mem_closedBall,dist_zero_right]
      linarith
    let F (t : ℂ) (w : Fin d → ℂ) := f (Fin.cons t w)
    have box (t : ℂ) (w : Fin d → ℂ) (ht : ‖t‖ ≤ 9) (hw : w ∈ T) :
        Fin.cons t w ∈ closedBall (0 : Fin (d+1) → ℂ) 9 := by
      rw [mem_closedBall,dist_zero_right]
      exact cons_box t w (by norm_num) ht (by simpa [T] using hw)
    have node : ∀ t ∈ S, G (F t) := by
      intro t ht
      constructor
      · exact hd.comp (other_slots d t).differentiableOn
          (fun w hw => box t w ((small t ht).trans (by norm_num)) hw)
      · intro w hw
        apply zero
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ht
        · simpa using hw j
    have est := divided_family T y yT G lin
      (D := 3^d * (1/2:ℝ)^S.card) (by positivity)
      (fun g hg m pm bd =>
        ih g hg.1 pm (fun w hw => bd w (by simpa only [T,mem_closedBall,dist_zero_right] using hw))
          hg.2 y b)
      S small F mp
      (fun w hw => hd.comp (first_slot w).differentiableOn
        (fun t ht => box t w (by simpa using ht) hw))
      (fun w hw t ht => bound _ (by simpa using box t w ht hw)) node z a
    have e : F z y = f x := congrArg f (Fin.cons_self_tail x)
    rw [e] at est
    apply est.trans
    apply mul_le_mul_of_nonneg_right _ mp
    have pos : (1:ℝ) ≤ (3:ℝ)^d := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr pos) (by positivity : (0:ℝ) ≤ (1/2:ℝ)^S.card)]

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

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

lemma continuousAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (zn : z ≠ 0) :
    ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' zn)


lemma local_box_in {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) {O : Set (HSpace n)} (ho : IsOpen O) (xo : x ∈ O) :
    ∃ (V : Set (HSpace n)) (p : HChartSpace d → (Fin (n+1) → ℂ)),
      IsOpen V ∧ x ∈ V ∧ HolLiftInto X (ball 0 10) p ∧
      (∀ z ∈ ball 0 10, projPt (p z) ∈ O) ∧
      ∀ y ∈ X ∩ V, ∃ z, ‖z‖ ≤ 1 ∧ projPt (p z) = y := by
  obtain ⟨U,W,g,h,hg,hw,xw,im,cont,inv,_⟩ := hX.2.2 x hx
  have recover (y : HSpace n) (hy : y ∈ X ∩ W) : h y ∈ U ∧ projPt (g (h y)) = y := by
    rw [← im] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [inv u hu]
    exact ⟨hu,rfl⟩
  obtain ⟨xm,xe⟩ := recover x ⟨hx,xw⟩
  have cproj := (continuousAt_projPt (hg.2.2 _ xm).1).comp
    ((hg.2.1.continuousOn _ xm).continuousAt (hg.1.mem_nhds xm))
  have setup : U ∩ (projPt ∘ g) ⁻¹' O ∈ 𝓝 (h x) :=
    Filter.inter_mem (hg.1.mem_nhds xm)
      (cproj.preimage_mem_nhds (ho.mem_nhds (by simp only [Function.comp_apply,xe,xo])))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp setup
  let c : ℂ := ↑(ε/11)
  have ch : ‖c‖ = ε/11 := by
    rw [show c = ((ε/11:ℝ):ℂ) from rfl, Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have cp : 0 < ‖c‖ := by rw [ch]; positivity
  have ne : c ≠ 0 := norm_pos_iff.mp cp
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp (cont x ⟨hx,xw⟩) _ cp
  let P (z : HChartSpace d) := h x + c • z
  have good : MapsTo P (ball 0 10) (U ∩ (projPt ∘ g) ⁻¹' O) := by
    intro z hz
    apply he
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_eq_norm,show P z = h x + c • z from rfl,add_sub_cancel_left,norm_smul,ch]
    nlinarith
  have maps : MapsTo P (ball 0 10) U := fun _ h => (good h).1
  refine ⟨W ∩ ball x δ,g ∘ P,hw.inter isOpen_ball,⟨xw,mem_ball_self hδ⟩,
    ⟨isOpen_ball,hg.2.1.comp (by unfold P; fun_prop) maps,fun z hz => hg.2.2 _ (maps hz)⟩,
    fun _ h => (good h).2,?_⟩
  intro y hy
  obtain ⟨_,eq⟩ := recover y ⟨hy.1,hy.2.1⟩
  let z := c⁻¹ • (h y - h x)
  refine ⟨z,?_,?_⟩
  · have lt := hh ⟨hy.1,hy.2.1⟩ (mem_ball.mp hy.2.2)
    rw [dist_eq_norm] at lt
    unfold z
    rw [norm_smul,norm_inv]
    exact (inv_mul_le_iff₀ cp).mpr (by simpa using lt.le)
  · simp only [Function.comp_apply,P,z,smul_inv_smul₀ ne,add_sub_cancel,eq]

lemma local_box {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) :
    ∃ (V : Set (HSpace n)) (p : HChartSpace d → (Fin (n+1) → ℂ)),
      IsOpen V ∧ x ∈ V ∧ HolLiftInto X (ball 0 10) p ∧
      ∀ y ∈ X ∩ V, ∃ z, ‖z‖ ≤ 1 ∧ projPt (p z) = y := by
  obtain ⟨V,p,op,vx,hp,_,cov⟩ := local_box_in hX hx isOpen_univ (mem_univ x)
  exact ⟨V,p,op,vx,hp,cov⟩

lemma atlas {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ (r : ℕ) (p : Fin r → HChartSpace d → (Fin (n+1) → ℂ)),
      (∀ i, HolLiftInto X (ball 0 10) (p i)) ∧
      ∀ x ∈ X, ∃ i z, ‖z‖ ≤ 1 ∧ projPt (p i z) = x := by
  choose V P ho hm hg hc using fun x : X => local_box hX x.property
  have cover : X ⊆ ⋃ x : X, V x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  obtain ⟨s,hs⟩ := (projective_compact hX.1).elim_finite_subcover V ho cover
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s,fun i => P (e.symm i).val,fun i => hg _, ?_⟩
  intro x hx
  obtain ⟨y,hy,hV⟩ := mem_iUnion₂.mp (hs hx)
  refine ⟨e ⟨y,hy⟩,?_⟩
  simp only [e.symm_apply_apply]
  exact hc y x ⟨hx,hV⟩

lemma little_nodes (N : ℕ) : ∃ s : Finset ℂ, s.card = N ∧ ∀ z ∈ s, ‖z‖ ≤ 1 := by
  let f (i : ℕ) := ((↑(i+1):ℂ))⁻¹
  have inj : Function.Injective f := by
    intro i j h
    have e : ((↑(i+1):ℂ)) = (↑(j+1):ℂ) := inv_injective h
    have e' : i+1 = j+1 := by exact_mod_cast e
    omega
  refine ⟨Finset.univ.image (fun i : Fin N => f i.val), ?_, ?_⟩
  · have hj : Function.Injective (fun i : Fin N => f i.val) :=
      fun _ _ h => Fin.ext (inj h)
    rw [Finset.card_image_of_injective _ hj,Finset.card_univ,Fintype.card_fin]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    simp only [f,norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by norm_cast; omega)

lemma uniform_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : Set V) (compact : IsCompact T) (nz : ∀ z ∈ T, z ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w ∈ T, ∀ a : ℂ, a • w ∈ T → ‖a‖ ≤ K := by
  let f (p : V × V) := ‖p.1‖/‖p.2‖
  have cont : ContinuousOn f (T ×ˢ T) :=
    continuous_fst.norm.continuousOn.div continuous_snd.norm.continuousOn
      (fun p hp => norm_ne_zero_iff.mpr (nz p.2 hp.2))
  obtain ⟨b,hb⟩ := (compact.prod compact).bddAbove_image cont
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  intro w hw a ha
  have hi : f (a • w,w) ≤ b := hb (mem_image_of_mem f (show (a • w,w) ∈ T ×ˢ T from ⟨ha,hw⟩))
  have ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (nz w hw)
  simp only [f,norm_smul,mul_div_cancel_right₀ _ ne] at hi
  exact hi.trans (le_max_right _ _)

lemma scale_decay {K : ℝ} (kp : 1 ≤ K) (d u : ℕ) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N →
       K^(u*N) * (3^d * (1/2:ℝ)^(c*N)) < 1 := by
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (K^u * (3:ℝ)^d) (by norm_num : (1:ℝ) < 2)
  refine ⟨c,fun N hn => ?_⟩
  have k : 0 ≤ K := by linarith
  have a := pow_lt_pow_left₀ hc (by positivity) hn.ne'
  have b := le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=d)) hn.ne'
  rw [mul_pow] at a
  rw [one_div_pow,← mul_assoc,← mul_div_assoc,mul_one,div_lt_one (by positivity),pow_mul,pow_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity)) a


/-- At fixed positive N, a section of degree u*N is determined by
r*(c*N)^d scalar values. The constants are uniform in N. -/
theorem samples {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (u : ℕ) :
    ∃ r c : ℕ, ∀ N : ℕ, 0 < N →
      ∃ (S : Finset ℂ) (z : (Fin r × (Fin d → S)) → (Fin (n+1) → ℂ)),
        S.card = c*N ∧
        ∀ F : (Fin (n+1) → ℂ) → ℂ,
          (∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
            DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9)) →
          (∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 →
            F (a • w) = a^(u*N) * F w) →
          (∀ i, F (z i) = 0) → ∀ w, w ≠ 0 → projPt w ∈ X → F w = 0 := by
  obtain ⟨r,p,hp,cover⟩ := atlas hX
  let B := closedBall (0 : HChartSpace d) 9
  have inc : B ⊆ ball 0 10 := closedBall_subset_ball (by norm_num)
  let T := ⋃ i, p i '' B
  have compact : IsCompact T := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn ((hp i).2.1.continuousOn.mono inc)
  have good (z) (hz : z ∈ T) : z ≠ 0 ∧ projPt z ∈ X := by
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hz
    exact (hp i).2.2 _ (inc hy)
  obtain ⟨K,kp,scale⟩ := uniform_scale T compact (fun z hz => (good z hz).1)
  have k0 : 0 ≤ K := by linarith
  obtain ⟨c,hc⟩ := scale_decay kp d u
  refine ⟨r,c,?_⟩
  intro N hn
  obtain ⟨S,size,small⟩ := little_nodes (c*N)
  let z (i : Fin r × (Fin d → S)) := p i.1 (fun j => (i.2 j).val)
  refine ⟨S,z,size,?_⟩
  intro F hol hom zero w wn wx
  let D := ⋃ i, (fun y => F (p i y)) '' B
  have dc : IsCompact D := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (hol (p i) (hp i)).continuousOn
  have mem (v) (hv : v ∈ T) : F v ∈ D := by
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
  have lift (v) (vn : v ≠ 0) (vx : projPt v ∈ X) :
      ∃ (i : Fin r) (y : HChartSpace d) (a : ℂ), ‖y‖ ≤ 1 ∧
        p i y ∈ T ∧ a ≠ 0 ∧ v = a • p i y := by
    obtain ⟨i,y,hy,e⟩ := cover _ vx
    have yb : y ∈ B := by
      unfold B
      rw [mem_closedBall,dist_zero_right]
      linarith
    have py : p i y ∈ T := mem_iUnion.mpr ⟨i,y,yb,rfl⟩
    obtain ⟨a,an,f⟩ := (projPt_eq_iff vn (good _ py).1).mp e.symm
    exact ⟨i,y,a,hy,py,an,funext f⟩
  obtain ⟨i,y,a,_,py,an,e⟩ := lift w wn wx
  have dn : D.Nonempty := ⟨_,mem _ py⟩
  obtain ⟨m,hm,maximal⟩ := dc.exists_isMaxOn dn continuous_norm.continuousOn
  let M := ‖m‖
  have mp : 0 ≤ M := norm_nonneg _
  have maxv (v) (hv : v ∈ T) : ‖F v‖ ≤ M := maximal (mem v hv)
  have grid (j : Fin r) (t : HChartSpace d) (ht : ‖t‖ ≤ 1) :
      ‖F (p j t)‖ ≤ 3^d * (1/2:ℝ)^(c*N)*M := by
    rw [← size]
    refine grid_bound d S small (fun v => F (p j v)) (hol _ (hp j)) mp ?_ ?_ t ht
    · intro v hv
      exact maxv _ (mem_iUnion.mpr ⟨j,v,by simpa [B] using hv,rfl⟩)
    · intro v hv
      exact zero (j,fun l => ⟨v l,hv l⟩)
  have invalid (v) (hv : v ∈ T) (ev : F v = m) : M = 0 := by
    obtain ⟨j,t,b,hb,pt,bn,f⟩ := lift v (good _ hv).1 (good _ hv).2
    have kb : ‖b‖ ≤ K := scale _ pt b (f ▸ hv)
    have eq : M = ‖b‖^(u*N) * ‖F (p j t)‖ := by
      change ‖m‖ = _
      rw [← ev,f,hom _ (good _ pt).1 (good _ pt).2 _ bn,norm_mul,norm_pow]
    have k := calc
      M = ‖b‖^(u*N) * ‖F (p j t)‖ := eq
      _ ≤ K^(u*N) * (3^d * (1/2:ℝ)^(c*N)*M) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) kb _) (grid _ _ hb) (norm_nonneg _) (by positivity)
      _ = K^(u*N) * (3^d * (1/2:ℝ)^(c*N)) * M := (mul_assoc _ _ _).symm
    by_contra ne
    exact k.not_gt (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hc N hn) (lt_of_le_of_ne mp (Ne.symm ne)))
  obtain ⟨j,t,ht,em⟩ := mem_iUnion.mp hm
  have mz := invalid (p j t) (mem_iUnion.mpr ⟨j,t,ht,rfl⟩) em
  have fy : F (p i y) = 0 := norm_le_zero_iff.mp ((maxv _ py).trans mz.le)
  rw [e,hom _ (good _ py).1 (good _ py).2 _ an,fy,mul_zero]

section Interpolation

open MvPolynomial

lemma poly_differentiable {n d : ℕ} {V : Set (HChartSpace d)}
    {p : HChartSpace d → (Fin (n+1) → ℂ)} (hp : DifferentiableOn ℂ p V)
    (P : MvPolynomial (Fin (n+1)) ℂ) :
    DifferentiableOn ℂ (fun y => eval (p y) P) V := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, eval_X]
    exact hP.mul (fun y hy => differentiableWithinAt_pi.mp (hp y hy) i)

lemma table_kernel {J I Q : Type} [Fintype J] [Fintype I] [Fintype Q]
    (A : J → I → Q → ℂ) (size : Fintype.card Q < Fintype.card J * Fintype.card I) :
    ∃ c : J → I → ℂ, (∃ j i, c j i ≠ 0) ∧ ∀ q, ∑ j, ∑ i, c j i * A j i q = 0 := by
  let L : (J × I → ℂ) →ₗ[ℂ] (Q → ℂ) := {
    toFun := fun c q => ∑ j, ∑ i, c (j,i) * A j i q
    map_add' := by
      intro c e
      funext q
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro a c
      funext q
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have ne : L.ker ≠ ⊥ := by
    intro h
    have bad := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp only [Module.finrank_pi,Fintype.card_prod] at bad
    exact size.not_ge bad
  obtain ⟨c, hc, hn⟩ := (Submodule.ne_bot_iff _).mp ne
  refine ⟨fun j i => c (j,i),?_,fun q => congrFun (LinearMap.mem_ker.mp hc) q⟩
  by_contra! h
  exact hn (funext fun ji => h ji.1 ji.2)


lemma interpolation_forms {n d : ℕ}
    (b : Fin (d+1) → MvPolynomial (Fin (n+1)) ℂ) (hb : ∀ t, (b t).IsHomogeneous 1) (N : ℕ) :
    ∃ P : (Fin d → Fin N) → MvPolynomial (Fin (n+1)) ℂ,
      (∀ i, (P i).IsHomogeneous (d*N)) ∧
      ∀ i z, eval z (b 0) ≠ 0 →
      (∀ t : Fin d, eval z (b t.succ) = ((i t).val : ℂ) * eval z (b 0)) →
      eval z (P i) ≠ 0 ∧ ∀ i' ≠ i, eval z (P i') = 0 := by
  let U (i : Fin d → Fin N) (t : Fin d) (l : Fin N) :=
    if l = i t then b 0 else b t.succ - C (l.val:ℂ) * b 0
  refine ⟨fun i => ∏ t, ∏ l, U i t l, ?_, ?_⟩
  · intro i
    have hom (t : Fin d) : (∏ l, U i t l).IsHomogeneous N := by
      have hp := IsHomogeneous.prod Finset.univ (U i t) (fun _ => 1) (fun l _ => by
        unfold U
        split
        · exact hb 0
        · exact (hb _).sub ((hb _).C_mul _))
      simpa using hp
    simpa using IsHomogeneous.prod Finset.univ (fun t => ∏ l, U i t l) (fun _ => N)
      (fun t _ => hom t)
  · intro i z hn eq
    constructor
    · simp only [map_prod, Finset.prod_ne_zero_iff]
      intro t _ l _
      by_cases e : l = i t
      · simpa only [U, if_pos e] using hn
      · simp only [U, if_neg e, map_sub, map_mul, eval_C, eq, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (fun h => e (Fin.ext (Nat.cast_injective h.symm)))) hn
    · intro i' ne
      obtain ⟨t, ht⟩ : ∃ t, i' t ≠ i t := by
        by_contra! h
        exact ne (funext h)
      simp only [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      apply Finset.prod_eq_zero (Finset.mem_univ (i t))
      simp only [U, if_neg (Ne.symm ht), map_sub, map_mul, eval_C, eq, sub_self]


lemma homogeneous_dependence {n d h N : ℕ} {X : Set (HSpace n)}
    (F : (Fin (n+1) → ℂ) → ℂ)
    (hol : ∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9))
    (hom : ∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 → F (a • w) = a^h * F w)
    {I Q : Type} [Fintype I] [Fintype Q] (z : Q → (Fin (n+1) → ℂ))
    (size : Fintype.card Q < N * Fintype.card I)
    (test : ∀ G : (Fin (n+1) → ℂ) → ℂ,
      (∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
        DifferentiableOn ℂ (fun y => G (p y)) (closedBall 0 9)) →
      (∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 →
        G (a • w) = a^((h+d)*N) * G w) →
      (∀ i, G (z i) = 0) → ∀ w, w ≠ 0 → projPt w ∈ X → G w = 0)
    (P : Fin N → I → MvPolynomial (Fin (n+1)) ℂ)
    (hp : ∀ j i, (P j i).IsHomogeneous (h*(N-j.val)+d*N)) :
    ∃ c : Fin N → I → ℂ, (∃ j i, c j i ≠ 0) ∧
      ∀ w, w ≠ 0 → projPt w ∈ X →
        ∑ j, F w ^ j.val * eval w (∑ i, C (c j i) * P j i) = 0 := by
  obtain ⟨c,ne,van⟩ := table_kernel
    (fun (j : Fin N) i q => F (z q) ^ j.val * eval (z q) (P j i))
    (by simpa only [Fintype.card_fin] using size)
  let A := fun j => ∑ i, C (c j i) * P j i
  have ha (j) : (A j).IsHomogeneous (h*(N-j.val)+d*N) :=
    IsHomogeneous.sum _ _ _ (fun i _ => (hp j i).C_mul _)
  refine ⟨c,ne,test (fun w => ∑ j, F w ^ j.val * eval w (A j)) ?_ ?_ ?_⟩
  · intro p pl
    apply DifferentiableOn.fun_sum
    intro j _
    exact ((hol p pl).pow _).mul (poly_differentiable
      (pl.2.1.mono (closedBall_subset_ball (by norm_num))) (A j))
  · intro w wn wx a an
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have e : (h+d)*N = h*j.val + (h*(N-j.val)+d*N) := by
      rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_of_le j.isLt.le, Nat.add_mul]
    rw [hom _ wn wx _ an,eval_smul (ha j),mul_pow,← pow_mul,e,pow_add]
    ring
  · intro q
    rw [← van q]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [A, map_sum, map_mul, eval_C, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)


lemma initial_coefficient {n N : ℕ}
    {D : Set (Fin (n+1) → ℂ)} {F : (Fin (n+1) → ℂ) → ℂ}
    (hc : ContinuousOn F D) (hd : ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ F w ≠ 0})
    (A : Fin N → MvPolynomial (Fin (n+1)) ℂ)
    (rel : ∀ z ∈ D, ∑ j, F z ^ j.val * eval z (A j) = 0)
    (k : Fin N) (early : ∀ j < k, A j = 0) :
    ∀ z ∈ D, F z = 0 → eval z (A k) = 0 := by
  let G := fun w => ∑ j, F w ^ (j.val-k.val) * eval w (A j)
  have cg : ContinuousOn G D :=
    continuousOn_finsetSum _ (fun j _ => (hc.pow _).mul (A j).continuous_eval.continuousOn)
  have zero : MapsTo G {w | w ∈ D ∧ F w ≠ 0} ({0} : Set ℂ) := by
    intro w hw
    change G w = 0
    apply (mul_eq_zero.mp (show G w * F w ^ k.val = 0 from ?_)).resolve_right (pow_ne_zero _ hw.2)
    unfold G
    rw [Finset.sum_mul,← rel _ hw.1]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_or_ge j k with hj | hj
    · simp [early j hj]
    rw [mul_right_comm,pow_sub_mul_pow _ (show k.val ≤ j.val from hj)]
  intro z hz fz
  have gz := ((cg z hz).mono (fun _ h => h.1)).mem_closure (hd _ hz) zero
  rw [closure_singleton] at gz
  change ∑ j, F z ^ (j.val-k.val) * eval z (A j) = 0 at gz
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) ?_, Nat.sub_self, pow_zero, one_mul] at gz
  · exact gz
  intro j _ ne
  rcases lt_or_gt_of_ne ne with e|e
  · simp [early j e]
  · rw [fz,zero_pow (Nat.sub_pos_of_lt (show k.val < j.val from e)).ne',zero_mul]


lemma cut_by_equation {n e : ℕ} {X : Set (HSpace n)} (hx : ProjAlg n X)
    {P : MvPolynomial (Fin (n+1)) ℂ} (hp : P.IsHomogeneous e) :
    ∃ Y ⊆ X, ProjAlg n Y ∧
      ∀ z, z ≠ 0 → projPt z ∈ X → (projPt z ∈ Y ↔ eval z P = 0) := by
  obtain ⟨E,he,hx⟩ := hx
  let Y := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ insert P E, eval z f = 0}
  refine ⟨Y,?_,⟨insert P E,?_,fun x => Iff.rfl⟩,?_⟩
  · rintro x ⟨z,zn,eq,h⟩
    exact (hx x).mpr ⟨z,zn,eq,fun f hf => h f (by simp [hf])⟩
  · intro f hf
    rcases mem_insert_iff.mp hf with rfl|h
    · exact ⟨e,hp⟩
    · exact he f h
  · intro z zn zx
    constructor
    · rintro ⟨w,wn,eq,h⟩
      obtain ⟨a,_,ew⟩ := (projPt_eq_iff zn wn).mp eq.symm
      have ew' : z = a • w := funext ew
      rw [ew',eval_smul hp,h P (by simp),mul_zero]
    · intro vz
      obtain ⟨w,wn,eq,h⟩ := (hx _).mp zx
      obtain ⟨a,_,ew⟩ := (projPt_eq_iff wn zn).mp eq
      have ew' : w = a • z := funext ew
      refine ⟨w,wn,eq,?_⟩
      intro f hf
      rcases mem_insert_iff.mp hf with rfl|hf
      · rw [ew',eval_smul hp,vz,mul_zero]
      · exact h f hf


open MvPolynomial

end Interpolation

lemma propagate_open {V : Type} [TopologicalSpace V] {X Q : Set V}
    (hx : IsPreconnected X) (ne : (X ∩ Q).Nonempty)
    (step : ∀ x ∈ X, x ∈ closure Q → ∃ W, IsOpen W ∧ x ∈ W ∧ X ∩ W ⊆ closure Q) :
    X ⊆ closure Q := by
  let A := interior (Xᶜ ∪ closure Q)
  have enter (x) (xx : x ∈ X) (xq : x ∈ closure Q) : x ∈ A := by
    obtain ⟨W,op,xw,inc⟩ := step x xx xq
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds xw)
      (fun y yw => or_iff_not_imp_left.mpr (fun h => inc ⟨not_not.mp h,yw⟩)))
  have leave (x) (xx : x ∈ X) (xa : x ∈ A) : x ∈ closure Q :=
    (show x ∈ Xᶜ ∪ closure Q from interior_subset xa).resolve_left (fun h => h xx)
  intro y hy
  by_contra bad
  obtain ⟨x,xx,xq⟩ := ne
  have cover : X ⊆ A ∪ (closure Q)ᶜ := by
    intro z hz
    by_cases e : z ∈ closure Q
    · exact Or.inl (enter z hz e)
    · exact Or.inr e
  obtain ⟨z,hz,za,zq⟩ := hx A _ isOpen_interior isClosed_closure.isOpen_compl cover
    ⟨x,xx,enter _ xx (subset_closure xq)⟩ ⟨y,hy,bad⟩
  exact zq (leave _ hz za)


lemma identity_on_box {d : ℕ} (f : HChartSpace d → ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 10)) {u v : HChartSpace d}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (zero : ∀ᶠ w in 𝓝 u, f w = 0) : f v = 0 := by
  let p (t : ℂ) := u + t • (v-u)
  have df : Differentiable ℂ p := by unfold p; fun_prop
  have inside : MapsTo p (ball 0 2) (ball 0 10) := by
    intro t ht
    rw [mem_ball,dist_zero_right] at ht ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul]
    nlinarith [norm_sub_le v u, norm_nonneg t, norm_nonneg (v-u)]
  have e : p 0 = u := by simp [p]
  have a := (hf.comp df.differentiableOn inside).analyticOnNhd isOpen_ball
  have z : (f ∘ p) =ᶠ[𝓝 0] 0 := by
    rw [← e] at zero
    exact (df.continuous.continuousAt (x := 0)).eventually zero
  have r := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) z (show (1:ℂ) ∈ ball 0 2 by norm_num [mem_ball])
  simpa [p] using r


/-- Unique continuation for a nonzero twisted section. -/
lemma dense_section {n d r m : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    {U : Fin r → Set (HSpace n)} (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (g : Fin r → Fin r → HSpace n → ℂ) (s : Fin r → (Fin (n+1) → ℂ) → ℂ)
    (ms : ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → ∀ a : ℂ, a ≠ 0 →
      s i (a • z) = a^m * s i z)
    (hs : ∀ i (V : Set (HChartSpace d)) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i → DifferentiableAt ℂ (fun w => s i (p w)) y)
    (gs : ∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j →
      s j z = g i j (projPt z) * s i z)
    (ne : ∃ i z, z ≠ 0 ∧ projPt z ∈ X ∩ U i ∧ s i z ≠ 0) :
    ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i →
      z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i ∧ s i w ≠ 0} := by
  let Q := {x | ∃ i z, z ≠ 0 ∧ projPt z = x ∧ x ∈ X ∩ U i ∧ s i z ≠ 0}
  have start : (X ∩ Q).Nonempty := by
    obtain ⟨i,z,zn,zx,sz⟩ := ne
    exact ⟨_,zx.1,i,z,zn,rfl,zx,sz⟩
  have away (i z) (zn : z ≠ 0) (zx : projPt z ∈ X ∩ U i) (sz : s i z = 0) :
      projPt z ∉ Q := by
    rintro ⟨j,w,wn,e,wx,sw⟩
    obtain ⟨a,an,wa⟩ := (projPt_eq_iff wn zn).mp e
    have h : w = a • z := funext wa
    apply sw
    rw [gs i j w wn (by rw [e]; exact ⟨zx,wx.2⟩),h,ms i z zn zx a an,sz,mul_zero,mul_zero]
  have near (i x) (xx : x ∈ X) (xi : x ∈ U i) (xq : x ∈ closure Q) :
      ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ z, z ≠ 0 → projPt z ∈ X ∩ W →
        z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i ∧ s i w ≠ 0} := by
    obtain ⟨W,p,wo,xw,hp,pi,cover⟩ := local_box_in hx xx (op i) xi
    obtain ⟨y,yw,yq⟩ := mem_closure_iff_nhds.mp xq W (wo.mem_nhds xw)
    obtain ⟨j,w,_,_,hy,_⟩ := (show y ∈ Q from yq)
    obtain ⟨v,hv,ve⟩ := cover y ⟨hy.1,yw⟩
    have vb : v ∈ ball (0 : HChartSpace d) 10 := by rw [mem_ball,dist_zero_right]; linarith
    have df : DifferentiableOn ℂ (fun u => s i (p u)) (ball 0 10) :=
      fun u hu => (hs i _ p hp u hu (pi u hu)).differentiableWithinAt
    refine ⟨W,wo,xw,?_⟩
    intro z zn zw
    obtain ⟨u,hu,ue⟩ := cover _ zw
    have ub : u ∈ ball (0 : HChartSpace d) 10 := by rw [mem_ball,dist_zero_right]; linarith
    obtain ⟨a,an,za⟩ := (projPt_eq_iff zn (hp.2.2 _ ub).1).mp ue.symm
    have eq : z = a • p u := funext za
    apply mem_closure_iff_nhds.mpr
    intro O ho
    by_contra bad
    have cp := (hp.2.1.continuousOn u ub).continuousAt (hp.1.mem_nhds ub)
    have inO : ∀ᶠ t in 𝓝 u, a • p t ∈ O := (cp.const_smul a).preimage_mem_nhds (by change O ∈ 𝓝 (a • p u); rwa [← eq])
    have zero : ∀ᶠ t in 𝓝 u, s i (p t) = 0 := by
      filter_upwards [inO,hp.1.mem_nhds ub] with t ht tb
      obtain ⟨tn,tx⟩ := hp.2.2 t tb
      have ti : projPt (p t) ∈ X ∩ U i := ⟨tx,pi t tb⟩
      by_contra nz
      exact bad ⟨_,ht,smul_ne_zero an tn,by rw [projPt_smul _ an]; exact ti,
        by rw [ms i _ tn ti a an]; exact mul_ne_zero (pow_ne_zero _ an) nz⟩
    have sv := identity_on_box _ df hu hv zero
    exact away i _ (hp.2.2 _ vb).1 ⟨(hp.2.2 _ vb).2,pi v vb⟩ sv (ve.symm ▸ yq)
  have dense : X ⊆ closure Q := by
    refine propagate_open hx.2.1.isPreconnected start ?_
    intro x xx xq
    obtain ⟨i,xi⟩ := mem_iUnion.mp (cov xx)
    obtain ⟨W,wo,xw,all⟩ := near i x xx xi xq
    refine ⟨W,wo,xw,?_⟩
    intro y hy
    obtain ⟨_,_,descr⟩ := hx.1
    obtain ⟨w,wn,eq,_⟩ := (descr y).mp hy.1
    subst y
    apply ((continuousAt_projPt wn).continuousWithinAt).mem_closure (all _ wn hy)
    exact fun v hv => ⟨i,v,hv.1,rfl,hv.2⟩
  intro i z zn zx
  obtain ⟨_,_,zw,h⟩ := near i _ zx.1 zx.2 (dense zx.1)
  exact h z zn ⟨zx.1,zw⟩


/-- Holomorphy on lifted charts and the weight law already imply
relative continuity in the nonzero cone. -/
lemma section_continuous {n d m : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    {O : Set (HSpace n)} (s : (Fin (n+1) → ℂ) → ℂ)
    (ms : ∀ z, z ≠ 0 → projPt z ∈ X ∩ O → ∀ a : ℂ, a ≠ 0 → s (a • z) = a^m * s z)
    (hs : ∀ (V : Set (HChartSpace d)) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ O → DifferentiableAt ℂ (fun w => s (p w)) y) :
    ContinuousOn s {z | z ≠ 0 ∧ projPt z ∈ X ∩ O} := by
  intro z hz
  let D := {z | z ≠ 0 ∧ projPt z ∈ X ∩ O}
  obtain ⟨V,W,p,q,hp,wo,zw,im,cq,inv,_⟩ := hx.2.2 _ hz.2.1
  let T := {w | w ∈ D ∧ projPt w ∈ W}
  have zt : z ∈ T := ⟨hz,zw⟩
  have around : T ∈ 𝓝[D] z :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_projPt hz.1).preimage_mem_nhds (wo.mem_nhds zw)))
  let u := q ∘ projPt
  have recover (w) (hw : w ∈ T) : u w ∈ V ∧ projPt (p (u w)) = projPt w := by
    have h : projPt w ∈ X ∩ W := ⟨hw.1.2.1,hw.2⟩
    rw [← im] at h
    obtain ⟨y,yv,e⟩ := h
    simp only [u,Function.comp_apply,← e,inv y yv]
    exact ⟨yv,trivial⟩
  obtain ⟨zv,pe⟩ := recover z zt
  have cu : ContinuousWithinAt u T z := (cq _ ⟨hz.2.1,zw⟩).comp
    (continuousAt_projPt hz.1).continuousWithinAt (fun _ hw => ⟨hw.1.2.1,hw.2⟩)
  have cp : ContinuousWithinAt (p ∘ u) T z :=
    (hp.2.1.continuousOn _ zv).comp cu (fun _ hw => (recover _ hw).1)
  have cs : ContinuousWithinAt (fun w => s (p (u w))) T z :=
    (hs V p hp _ zv (by rw [pe];exact hz.2.2)).continuousAt.comp_continuousWithinAt cu
  obtain ⟨j,nj⟩ : ∃ j, p (u z) j ≠ 0 := by
    by_contra! h
    exact (hp.2.2 _ zv).1 (funext h)
  have cj : ContinuousWithinAt (fun w => p (u w) j) T z :=
    (continuous_apply j).continuousAt.comp_continuousWithinAt cp
  have cf := (((continuous_apply j).continuousAt.continuousWithinAt.div cj nj).pow m).mul cs
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ around
  apply cf.congr_of_eventuallyEq_of_mem _ zt
  have good : ∀ᶠ w in 𝓝[T] z, p (u w) j ≠ 0 :=
    cj.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds
      (show p (u z) j ∈ ({0} : Set ℂ)ᶜ from nj))
  filter_upwards [good,self_mem_nhdsWithin] with w nw hw
  obtain ⟨wv,we⟩ := recover _ hw
  have pn := (hp.2.2 _ wv).1
  obtain ⟨a,an,e⟩ := (projPt_eq_iff hw.1.1 pn).mp we.symm
  have wa : w = a • p (u w) := funext e
  change s w = (w j / p (u w) j)^m * s (p (u w))
  rw [e j,mul_div_cancel_right₀ _ nw]
  exact (congrArg s wa).trans (ms _ pn (by rw [we];exact hw.1.2) _ an)


lemma regular_twists (pos : Twisted) :
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x) →
    ∃ (m : ℕ) (s : Fin r → (Fin (n+1) → ℂ) → ℂ),
      (∀ i, ContinuousOn (s i) {z | z ≠ 0 ∧ projPt z ∈ X ∩ U i}) ∧
      (∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → ∀ a : ℂ, a ≠ 0 →
        s i (a • z) = a^m * s i z) ∧
      (∀ i (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
        ∀ y ∈ V, projPt (p y) ∈ U i → DifferentiableAt ℂ (fun w => s i (p w)) y) ∧
      (∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j →
        s j z = g i j (projPt z) * s i z) ∧
      ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i →
        z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i ∧ s i w ≠ 0} := by
  intro n k X hx r U g op cov cg ng hg coc
  obtain ⟨m,s,ms,hs,gs,nonzero⟩ := pos n k X hx r U g op cov cg ng hg coc
  exact ⟨m,s,fun i => section_continuous hx _ (ms i) (hs i),ms,hs,gs,
    dense_section hx op cov g s ms hs gs nonzero⟩


/-- The projector matrix gives a continuous lift off one hyperplane. -/
lemma linear_lift {n : ℕ} (B : Fin (n+1) → ℂ) :
    ∃ v : HSpace n → (Fin (n+1) → ℂ), Continuous v ∧
      ∀ z, z ≠ 0 → (∑ i, B i * z i) ≠ 0 →
        v (projPt z) ≠ 0 ∧ projPt (v (projPt z)) = projPt z := by
  let v (x : HSpace n) (i : Fin (n+1)) := ∑ j, star (B j) * x (i,j)
  refine ⟨v,continuous_pi (fun i => continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (continuous_apply (i,j)))),?_⟩
  intro z zn nz
  let a := star (∑ i, B i * z i) / ∑ j, z j * star (z j)
  have an : a ≠ 0 := div_ne_zero (star_ne_zero.mpr nz) (normSum_ne_zero' zn)
  have eq : v (projPt z) = a • z := by
    funext i
    simp only [v, projPt, a, star_sum, star_mul', Pi.smul_apply, smul_eq_mul,
      Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [eq]
  exact ⟨smul_ne_zero an zn,projPt_smul _ an⟩


lemma dense_product {V : Type} [TopologicalSpace V] (D : Set V) (s t : V → ℂ)
    (cs : ContinuousOn s D)
    (ds : ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ s w ≠ 0})
    (dt : ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ t w ≠ 0}) :
    ∀ z ∈ D, z ∈ closure {w | w ∈ D ∧ s w * t w ≠ 0} := by
  intro z hz
  refine closure_minimal ?_ isClosed_closure (ds z hz)
  rintro y ⟨hy,ny⟩
  have H := (cs y hy).preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds
    (show s y ∈ ({0} : Set ℂ)ᶜ from ny))
  obtain ⟨O,hO,inc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp H
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨w,⟨ww,wo⟩,wd,tw⟩ := mem_closure_iff_nhds.mp (dt _ hy) (W ∩ O) (Filter.inter_mem hW hO)
  exact ⟨w,ww,wd,mul_ne_zero (inc ⟨wo,wd⟩) tw⟩

lemma descend_products {n r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
    (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (s : Fin r → (Fin (n+1) → ℂ) → ℂ)
    (cs : ∀ i, ContinuousOn (s i) {z | z ≠ 0 ∧ projPt z ∈ X ∩ U i})
    (glue : ∀ i j z, z ≠ 0 → projPt z ∈ X ∩ U i ∩ U j → s i z = s j z) :
    ∃ F : (Fin (n+1) → ℂ) → ℂ, ContinuousOn F {z | z ≠ 0 ∧ projPt z ∈ X} ∧
      ∀ i z, z ≠ 0 → projPt z ∈ X ∩ U i → F z = s i z := by
  let D := {z | z ≠ 0 ∧ projPt z ∈ X}
  let F (z) := if h : projPt z ∈ ⋃ i, U i then s (mem_iUnion.mp h).choose z else 0
  have agree (i z) (zn : z ≠ 0) (zx : projPt z ∈ X ∩ U i) : F z = s i z := by
    have h := cov zx.1
    rw [show F z = s (mem_iUnion.mp h).choose z from dif_pos h]
    exact glue _ _ z zn ⟨⟨zx.1,(mem_iUnion.mp h).choose_spec⟩,zx.2⟩
  refine ⟨F,?_,agree⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hz.2)
  have around : ∀ᶠ w in 𝓝[D] z, w ≠ 0 ∧ projPt w ∈ X ∩ U i := by
    have inside : ∀ᶠ w in 𝓝[D] z, w ∈ D := self_mem_nhdsWithin
    have hi' : ∀ᶠ w in 𝓝 z, projPt w ∈ U i :=
      (continuousAt_projPt hz.1).preimage_mem_nhds ((op i).mem_nhds hi)
    filter_upwards [inside,hi'.filter_mono nhdsWithin_le_nhds] with w hw h
    exact ⟨hw.1,hw.2,h⟩
  have c := (cs i z ⟨hz.1,hz.2,hi⟩).mono_of_mem_nhdsWithin (s := D) around
  exact c.congr_of_eventuallyEq_of_mem (around.mono (fun w hw => agree i w hw.1 hw.2)) hz


end
end DenseProjection

end

section

section

namespace SingleFlag
open Function Module LinearMap
noncomputable section
variable {K : Type} [Field K]
variable {A B A' B' C D : Type}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- A lower bound on the index. Only the auxiliary spaces are finite.
In particular, there is no need to prove finiteness of the section space. -/
def Balance (d : A →ₗ[K] B) (i : ℤ) : Prop :=
  ∃ (P Q : Type) (_ : AddCommGroup P) (_ : Module K P) (_ : FiniteDimensional K P)
    (_ : AddCommGroup Q) (_ : Module K Q) (_ : FiniteDimensional K Q)
    (e : P →ₗ[K] A) (q : Q →ₗ[K] B), Injective e ∧
    (∀ x, d (e x) ∈ LinearMap.range q) ∧
    (∀ b, ∃ a z, d a + q z = b) ∧ i ≤ (finrank K P : ℤ) - finrank K Q

/-- Split on the range, then extend linearly without any condition off it. -/
lemma pseudo (d : A →ₗ[K] B) :
    ∃ f : B →ₗ[K] A, ∀ y ∈ LinearMap.range d, d (f y) = y := by
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨f,hf⟩ := g.exists_extend
  refine ⟨f,fun y hy => ?_⟩
  let w : LinearMap.range d := ⟨y,hy⟩
  have a : f y = g w := LinearMap.congr_fun hf w
  rw [a]
  exact congrArg Subtype.val (LinearMap.congr_fun hg w)

lemma Balance.weaken {d : A →ₗ[K] B} {i j : ℤ} (h : Balance d i) (le : j ≤ i) :
    Balance d j := by
  obtain ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,hi⟩ := h
  exact ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,le.trans hi⟩

lemma Balance.nonzero {d : A →ₗ[K] B} {i : ℤ} (h : Balance d i) (pos : 0 < i) :
    ∃ x, x ≠ 0 ∧ d x = 0 := by
  obtain ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,hi⟩ := h
  obtain ⟨f,hf⟩ := pseudo q
  let T := f.comp (d.comp e)
  have bad : ¬Injective T := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    omega
  obtain ⟨v,w,same,diff⟩ := Function.not_injective_iff.mp bad
  refine ⟨e v - e w,sub_ne_zero.mpr (fun h => diff (ie h)),?_⟩
  rw [map_sub,sub_eq_zero,← hf _ (fit v),← hf _ (fit w)]
  exact congrArg q same

lemma finite_start (d : A →ₗ[K] B)
    (fin : FiniteDimensional K (B ⧸ LinearMap.range d)) :
    Balance d (-(finrank K (B ⧸ LinearMap.range d) : ℤ)) := by
  let π := (LinearMap.range d).mkQ
  have onto : Surjective π := Submodule.mkQ_surjective _
  obtain ⟨f,hf⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  refine ⟨↥(⊥ : Submodule K A),B ⧸ LinearMap.range d,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,fin,(⊥ : Submodule K A).subtype,f,
    Subtype.val_injective,?_,?_,?_⟩
  · intro v
    change d v.val ∈ _
    rw [show v.val = (0:A) from v.property,map_zero]
    exact Submodule.zero_mem _
  · intro b
    have h : b - f (π b) ∈ LinearMap.range d := by
      have ker : LinearMap.ker π = LinearMap.range d := Submodule.ker_mkQ _
      apply (le_of_eq ker)
      apply LinearMap.mem_ker.mpr
      rw [map_sub,show π (f (π b)) = π b from LinearMap.congr_fun hf (π b),sub_self]
    obtain ⟨a,ha⟩ := h
    exact ⟨a,π b,by rw [ha,sub_add_cancel]⟩
  · omega

lemma point_start (d : A →ₗ[K] B) (onto : Surjective d) (sec : ∃ x, x ≠ 0 ∧ d x = 0) :
    Balance d 1 := by
  obtain ⟨x,hx,ex⟩ := sec
  let e : K →ₗ[K] A := LinearMap.toSpanSingleton K A x
  refine ⟨K, Fin 0 → K,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,e,0,?_,?_,?_,?_⟩
  · intro a b h
    change a • x = b • x at h
    exact smul_left_injective K hx h
  · intro v
    change d (v • x) ∈ _
    rw [map_smul,ex,smul_zero]
    exact Submodule.zero_mem _
  · intro b
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨a,0,by simp⟩
  · simp

/-- One restriction suffices. No surjectivity on one-cocycles is used.
Only divisible cocycles with zero restriction need an antecedent. -/
theorem one_cut {i j : ℤ} {d : A →ₗ[K] B} {δ : C →ₗ[K] D}
    (d' : A' →ₗ[K] B') (t : A →ₗ[K] A') (u : B →ₗ[K] B')
    (r : A' →ₗ[K] C) (s : B' →ₗ[K] D)
    (tin : Injective t) (mul : ∀ a, d' (t a) = u (d a)) (zero : ∀ a, r (t a) = 0)
    (res : ∀ x, s (d' x) = δ (r x))
    (lift : Surjective r) (divide : ∀ b, s b = 0 → ∃ z, u z = b)
    (h : Balance d i) (g : Balance δ j) : Balance d' (i+j) := by
  obtain ⟨P,Q,hp,mp,fp,hq,mq,fq,e,q,ie,fit,span,hi⟩ := h
  obtain ⟨V,W,hv,mv,fv,hw,mw,fw,f,w,jf,live,all,hj⟩ := g
  obtain ⟨l,hl⟩ := pseudo s
  let q' : Q × W →ₗ[K] B' := (u.comp q).coprod (l.comp w)
  have ev (y z) : q' (y,z) = u (q y) + l (w z) := rfl
  have correct (b : B') (z : W) (hz : s b = w z) :
      ∃ a y, b = d' (t a) + q' (y,z) := by
    have ok : s (b - l (w z)) = 0 := by
      rw [map_sub,hl _ ⟨b,hz⟩,hz,sub_self]
    obtain ⟨v,eq⟩ := divide _ ok
    obtain ⟨a,y,rfl⟩ := span v
    refine ⟨a,y,?_⟩
    rw [mul,ev,← add_assoc,← map_add,eq,sub_add_cancel]
  let S := (LinearMap.range q').comap d'
  let R := r.comp S.subtype
  have hit (v) : f v ∈ LinearMap.range R := by
    obtain ⟨x,hx⟩ := lift (f v)
    obtain ⟨z,hz⟩ := live v
    obtain ⟨a,y,eq⟩ := correct (d' x) z (by rw [res,hx,hz])
    have m : x - t a ∈ S := by
      change d' (x - t a) ∈ LinearMap.range q'
      exact ⟨(y,z),by rw [map_sub,eq]; abel⟩
    exact ⟨⟨x - t a,m⟩,show r (x - t a) = f v by rw [map_sub,zero,sub_zero,hx]⟩
  obtain ⟨k,hk⟩ := pseudo R
  let g' := S.subtype.comp (k.comp f)
  have hg (v) : r (g' v) = f v := hk _ (hit v)
  let e' : P × V →ₗ[K] A' := (t.comp e).coprod g'
  refine ⟨P × V,Q × W,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,e',q',?_,?_,?_,?_⟩
  · rintro ⟨x,v⟩ ⟨y,w'⟩ heq
    change t (e x) + g' v = t (e y) + g' w' at heq
    have a := congrArg r heq
    rw [map_add,map_add,zero,zero,zero_add,zero_add,hg,hg] at a
    have b := jf a
    subst w'
    exact Prod.ext (ie (tin (add_right_cancel heq))) rfl
  · rintro ⟨x,v⟩
    change d' (t (e x) + g' v) ∈ LinearMap.range q'
    rw [map_add,mul]
    apply Submodule.add_mem
    · obtain ⟨y,hy⟩ := fit x
      exact ⟨(y,0),by rw [ev,hy,map_zero,map_zero,add_zero]⟩
    · exact (k (f v)).property
  · intro b
    obtain ⟨c,z,hz⟩ := all (s b)
    obtain ⟨x,hx⟩ := lift c
    obtain ⟨a,y,eq⟩ := correct (b - d' x) z (by rw [map_sub,res,hx,← hz];abel)
    exact ⟨x+t a,(y,z),by rw [map_add,add_assoc,← eq];abel⟩
  · rw [Module.finrank_prod,Module.finrank_prod]
    omega

/-- One success at each sufficiently late child degree overcomes
any fixed finite initial deficit on the parent. -/
theorem growth (I : ℕ → ℕ → ℤ → Prop) (d : ℕ)
    (base : ∀ m, I 0 m 1)
    (init : ∀ h < d, ∃ i, I (h+1) 0 i)
    (step : ∀ h < d, ∀ m i j, I (h+1) m i → I h (m+1) j → I (h+1) (m+1) (i+j)) :
    ∃ M, ∀ m ≥ M, ∃ i > (0:ℤ), I d m i := by
  induction d with
  | zero => exact ⟨0,fun m _ => ⟨1,by decide,base m⟩⟩
  | succ d ih =>
    have early (h : ℕ) (hd : h ≤ d+1) : ∀ m, ∃ i, I h m i := by
      induction h with
      | zero => exact fun m => ⟨1,base m⟩
      | succ h ih' =>
        have hh : h < d+1 := hd
        intro m
        induction m with
        | zero => exact init h hh
        | succ m hm =>
          obtain ⟨i,hi⟩ := hm
          obtain ⟨j,hj⟩ := ih' (by omega) (m+1)
          exact ⟨i+j,step h hh m i j hi hj⟩
    obtain ⟨M,good⟩ := ih (fun h l => init h (by omega)) (fun h l => step h (by omega))
    obtain ⟨a,ha⟩ := early (d+1) le_rfl M
    have tail (s : ℕ) : ∃ z : ℤ, a + s ≤ z ∧ I (d+1) (M+s) z := by
      induction s with
      | zero => exact ⟨a,by simp,ha⟩
      | succ s hs =>
        obtain ⟨i,hi,ii⟩ := hs
        obtain ⟨j,hj,jj⟩ := good (M+s+1) (by omega)
        exact ⟨i+j,by omega,step d (Nat.lt_succ_self _) _ _ _ ii jj⟩
    refine ⟨M+(-a).toNat+1,?_⟩
    intro m hm
    obtain ⟨z,hz,mem⟩ := tail (m-M)
    rw [show M+(m-M) = m by omega] at mem
    exact ⟨z,by omega,mem⟩

/-- A short list of algebraic relations checked in a chosen trivialization.
No simultaneous choice over a linear system is required. -/
structure Cut (d : A →ₗ[K] B) (d' : A' →ₗ[K] B') (δ : C →ₗ[K] D) where
  t : A →ₗ[K] A'
  u : B →ₗ[K] B'
  r : A' →ₗ[K] C
  s : B' →ₗ[K] D
  tin : Injective t
  mul : ∀ a, d' (t a) = u (d a)
  zero : ∀ a, r (t a) = 0
  res : ∀ x, s (d' x) = δ (r x)
  lift : Surjective r
  divide : ∀ b, s b = 0 → ∃ z, u z = b

/-- Finiteness only at the initial twist, one flag, and exact local lifting
and division imply sections at every sufficiently large twist. -/
theorem sections (a b : ℕ → ℕ → Type)
    [∀ h m, AddCommGroup (a h m)] [∀ h m, Module K (a h m)]
    [∀ h m, AddCommGroup (b h m)] [∀ h m, Module K (b h m)]
    (D : ∀ h m, a h m →ₗ[K] b h m) (d : ℕ)
    (point : ∀ m, Surjective (D 0 m) ∧ ∃ x, x ≠ 0 ∧ D 0 m x = 0)
    (fin : ∀ h < d, FiniteDimensional K (b (h+1) 0 ⧸ LinearMap.range (D (h+1) 0)))
    (flag : ∀ h < d, ∀ m, Nonempty
      (Cut (D (h+1) m) (D (h+1) (m+1)) (D h (m+1)))) :
    ∃ M, ∀ m ≥ M, ∃ x, x ≠ 0 ∧ D d m x = 0 := by
  have base (m : ℕ) := point_start _ (point m).1 (point m).2
  have start (h : ℕ) (hh : h < d) : ∃ i, Balance (D (h+1) 0) i :=
    ⟨_,finite_start _ (fin h hh)⟩
  have add (h : ℕ) (hh : h < d) (m : ℕ) (i j : ℤ)
      (x : Balance (D (h+1) m) i) (y : Balance (D h (m+1)) j) :
      Balance (D (h+1) (m+1)) (i+j) := by
    obtain ⟨c⟩ := flag h hh m
    exact one_cut _ c.t c.u c.r c.s c.tin c.mul c.zero c.res c.lift c.divide x y
  obtain ⟨M,good⟩ := growth (fun h m => Balance (D h m)) d base start add
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨i,pos,g⟩ := good m hm
  exact g.nonzero pos

end
end SingleFlag

end

section

/-! One fixed cover and the Cech complex of local sections.
One fiber coordinate at each point is used to take differences.
The holomorphy test is expressed in local trivializations later. -/
namespace FlagCech
noncomputable section
open Set Function SingleFlag
variable {P I : Type}

abbrev LocalSpace (P : Type) := Set P → Submodule ℂ (P → ℂ)

def Restricts (O : LocalSpace P) : Prop :=
  ∀ ⦃s t : Set P⦄, s ⊆ t → ∀ ⦃f g : P → ℂ⦄, f ∈ O t → EqOn g f s → g ∈ O s

variable {O O' H : LocalSpace P} {U : I → Set P} {Z : Set P}

lemma Restricts.on {s t : Set P} (ho : Restricts O) (st : s ⊆ t)
    {f : P → ℂ} (hf : f ∈ O t) : f ∈ O s := ho st hf (fun _ _ => rfl)

def A (O : LocalSpace P) (U : I → Set P) : Submodule ℂ (I → P → ℂ) where
  carrier := {a | (∀ i, a i ∈ O (U i)) ∧ ∀ i x, x ∉ U i → a i x = 0}
  zero_mem' := ⟨fun i => (O _).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,sa⟩ ⟨hb,sb⟩
    exact ⟨fun i => (O _).add_mem (ha i) (hb i),
      fun i x hx => by simp only [Pi.add_apply,sa i x hx,sb i x hx,add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha,sa⟩
    exact ⟨fun i => (O _).smul_mem c (ha i),
      fun i x hx => by simp only [Pi.smul_apply,sa i x hx,smul_zero]⟩

def B (O : LocalSpace P) (U : I → Set P) : Submodule ℂ (I → I → P → ℂ) where
  carrier := {b | (∀ i j, b i j ∈ O (U i ∩ U j)) ∧
    (∀ i j x, x ∉ U i ∩ U j → b i j x = 0) ∧
    ∀ i j k x, x ∈ U i ∩ U j ∩ U k → b i j x + b j k x = b i k x}
  zero_mem' := ⟨fun _ _ => (O _).zero_mem,fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => zero_add _⟩
  add_mem' := by
    rintro a b ⟨ha,sa,ca⟩ ⟨hb,sb,cb⟩
    refine ⟨fun i j => (O _).add_mem (ha i j) (hb i j),
      fun i j x hx => by simp only [Pi.add_apply,sa i j x hx,sb i j x hx,add_zero],?_⟩
    intro i j k x hx
    simp only [Pi.add_apply]
    rw [add_add_add_comm,ca i j k x hx,cb i j k x hx]
  smul_mem' := by
    rintro c a ⟨ha,sa,ca⟩
    refine ⟨fun i j => (O _).smul_mem c (ha i j),
      fun i j x hx => by simp only [Pi.smul_apply,sa i j x hx,smul_zero],?_⟩
    intro i j k x hx
    simp only [Pi.smul_apply,← smul_add,ca i j k x hx]

def diff (ho : Restricts O) (U : I → Set P) :
    ↥(A O U) →ₗ[ℂ] ↥(B O U) where
  toFun a := ⟨fun i j => (U i ∩ U j).indicator (a.val j - a.val i), by
    refine ⟨?_,fun _ _ _ hx => indicator_of_notMem hx _,?_⟩
    · intro i j
      apply ho (Subset.refl _) ((O _).sub_mem
        (ho.on inter_subset_right (a.property.1 j))
        (ho.on inter_subset_left (a.property.1 i)))
      exact fun _ hx => indicator_of_mem hx _
    · intro i j k x hx
      dsimp only
      rw [indicator_of_mem hx.1,indicator_of_mem (show x ∈ U j ∩ U k from ⟨hx.1.2,hx.2⟩),
        indicator_of_mem (show x ∈ U i ∩ U k from ⟨hx.1.1,hx.2⟩)]
      simp only [Pi.sub_apply]
      abel⟩
  map_add' a b := by
    apply Subtype.ext
    funext i j x
    change (U i ∩ U j).indicator ((a.val j + b.val j) - (a.val i + b.val i)) x =
      (U i ∩ U j).indicator (a.val j - a.val i) x +
        (U i ∩ U j).indicator (b.val j - b.val i) x
    rw [add_sub_add_comm]
    by_cases hx : x ∈ U i ∩ U j
    · simp only [indicator_of_mem hx,Pi.add_apply]
    · simp only [indicator_of_notMem hx,add_zero]
  map_smul' c a := by
    apply Subtype.ext
    funext i j x
    change (U i ∩ U j).indicator (c • a.val j - c • a.val i) x =
      c • (U i ∩ U j).indicator (a.val j - a.val i) x
    rw [← smul_sub]
    by_cases hx : x ∈ U i ∩ U j
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero]

lemma diff_apply (ho : Restricts O) (a : A O U) {i j : I} {x : P}
    (hx : x ∈ U i ∩ U j) :
    (diff ho U a).val i j x = a.val j x - a.val i x :=
  indicator_of_mem hx _

lemma extA {a b : A O U} (eq : ∀ i x, x ∈ U i → a.val i x = b.val i x) : a = b := by
  apply Subtype.ext
  funext i x
  by_cases h : x ∈ U i
  · exact eq i x h
  · rw [a.property.2 i x h,b.property.2 i x h]

lemma extB {a b : B O U} (eq : ∀ i j x, x ∈ U i ∩ U j → a.val i j x = b.val i j x) :
    a = b := by
  apply Subtype.ext
  funext i j x
  by_cases h : x ∈ U i ∩ U j
  · exact eq i j x h
  · rw [a.property.2.1 i j x h,b.property.2.1 i j x h]

lemma solution (ho : Restricts O) {b : B O U} (a : I → P → ℂ)
    (ha : ∀ i, a i ∈ O (U i))
    (eq : ∀ i j x, x ∈ U i ∩ U j → a j x - a i x = b.val i j x) :
    ∃ v, diff ho U v = b := by
  let v : A O U := ⟨fun i => (U i).indicator (a i),
    fun i => ho (Subset.refl _) (ha i) (fun _ h => indicator_of_mem h _),
    fun _ _ h => indicator_of_notMem h _⟩
  refine ⟨v,extB ?_⟩
  intro i j x hx
  rw [diff_apply ho _ hx]
  change (U j).indicator (a j) x - (U i).indicator (a i) x = _
  rw [indicator_of_mem hx.1,indicator_of_mem hx.2,eq _ _ _ hx]

lemma glue (ho : Restricts O) (a : A O U) (nz : a ≠ 0) (cl : diff ho U a = 0) :
    ∃ f : P → ℂ, (∀ i, f ∈ O (U i)) ∧ ∃ i x, x ∈ U i ∧ f x ≠ 0 := by
  classical
  have witness : ∃ i x, x ∈ U i ∧ a.val i x ≠ 0 := by
    by_contra! zero
    exact nz (extA zero)
  obtain ⟨i,x,hx,ne⟩ := witness
  have lab (y : P) : ∃ j, (∃ k, y ∈ U k) → y ∈ U j := by
    by_cases h : ∃ k, y ∈ U k
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨i,fun w => False.elim (h w)⟩
  choose l hl using lab
  let f (t : P) := a.val (l t) t
  have same (j : I) : EqOn f (a.val j) (U j) := by
    intro t ht
    apply sub_eq_zero.mp
    change a.val (l t) t - a.val j t = 0
    rw [← diff_apply ho a (show t ∈ U j ∩ U (l t) from ⟨ht,hl t ⟨j,ht⟩⟩),cl]
    rfl
  exact ⟨f,fun j => ho (Subset.refl _) (a.property.1 j) (same j),
    i,x,hx,fun e => ne ((same i hx).symm.trans e)⟩

lemma point (ho : Restricts O) (nl : ∃ i, (U i).Nonempty)
    (all : ∀ i f, f ∈ O (U i)) :
    Surjective (diff ho U) ∧ ∃ x, x ≠ 0 ∧ diff ho U x = 0 := by
  classical
  obtain ⟨i,x,hx⟩ := nl
  constructor
  · intro b
    have lab (y : P) : ∃ j, (∃ k, y ∈ U k) → y ∈ U j := by
      by_cases h : ∃ k, y ∈ U k
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨i,fun w => False.elim (h w)⟩
    choose l hl using lab
    refine solution ho (fun j t => b.val (l t) j t) (fun j => all j _) ?_
    intro j k t ht
    have eq := b.property.2.2 (l t) j k t ⟨⟨hl t ⟨j,ht.1⟩,ht.1⟩,ht.2⟩
    rw [← eq,add_sub_cancel_left]
  · let a : A O U := ⟨fun j => (U j).indicator (fun _ => 1),
      fun j => all j _,fun _ _ h => indicator_of_notMem h _⟩
    have ev (j t) (h : t ∈ U j) : a.val j t = 1 := indicator_of_mem h (fun _ => (1:ℂ))
    refine ⟨a,?_,extB ?_⟩
    · intro eq
      have h := ev i x hx
      rw [eq] at h
      exact zero_ne_one h
    · intro j k t h
      rw [diff_apply ho _ h,ev j t h.1,ev k t h.2,sub_self]
      rfl

/-- A restriction together with a change of fiber coordinates. -/
structure Along (O H : LocalSpace P) (U V : I → Set P) (w : P → ℂ) : Prop where
  into : ∀ i, V i ⊆ U i
  a : ∀ i f, f ∈ O (U i) → (fun x => w x * f x) ∈ H (V i)
  b : ∀ i j f, f ∈ O (U i ∩ U j) → (fun x => w x * f x) ∈ H (V i ∩ V j)

namespace Along
variable {V : I → Set P} {w : P → ℂ}
    (g : Along O H U V w) (hh : Restricts H)

def mapA : ↥(A O U) →ₗ[ℂ] ↥(A H V) where
  toFun a := ⟨fun i => (V i).indicator (fun x => w x * a.val i x),
    fun i => hh (Subset.refl _) (g.a i _ (a.property.1 i)) (fun _ h => indicator_of_mem h _),
    fun _ _ h => indicator_of_notMem h _⟩
  map_add' a b := by
    apply extA
    intro i x h
    change (V i).indicator (fun y => w y * (a.val i y + b.val i y)) x =
      (V i).indicator (fun y => w y * a.val i y) x + (V i).indicator (fun y => w y * b.val i y) x
    simp only [indicator_of_mem h,mul_add]
  map_smul' c a := by
    apply extA
    intro i x h
    change (V i).indicator (fun y => w y * (c * a.val i y)) x =
      c * (V i).indicator (fun y => w y * a.val i y) x
    simp only [indicator_of_mem h,mul_left_comm (w x) c]

def mapB : ↥(B O U) →ₗ[ℂ] ↥(B H V) where
  toFun b := ⟨fun i j => (V i ∩ V j).indicator (fun x => w x * b.val i j x),
    fun i j => hh (Subset.refl _) (g.b i j _ (b.property.1 i j)) (fun _ h => indicator_of_mem h _),
    fun _ _ _ h => indicator_of_notMem h _,by
      intro i j k x h
      dsimp only
      rw [indicator_of_mem h.1,indicator_of_mem (show x ∈ V j ∩ V k from ⟨h.1.2,h.2⟩),
        indicator_of_mem (show x ∈ V i ∩ V k from ⟨h.1.1,h.2⟩),← mul_add,
        b.property.2.2 i j k x ⟨⟨g.into i h.1.1,g.into j h.1.2⟩,g.into k h.2⟩]⟩
  map_add' a b := by
    apply extB
    intro i j x h
    change (V i ∩ V j).indicator (fun y => w y * (a.val i j y + b.val i j y)) x =
      (V i ∩ V j).indicator (fun y => w y * a.val i j y) x +
        (V i ∩ V j).indicator (fun y => w y * b.val i j y) x
    simp only [indicator_of_mem h,mul_add]
  map_smul' c a := by
    apply extB
    intro i j x h
    change (V i ∩ V j).indicator (fun y => w y * (c * a.val i j y)) x =
      c * (V i ∩ V j).indicator (fun y => w y * a.val i j y) x
    simp only [indicator_of_mem h,mul_left_comm (w x) c]

lemma a_apply (a : A O U) {i : I} {x : P} (h : x ∈ V i) :
    (g.mapA hh a).val i x = w x * a.val i x := indicator_of_mem h (fun y => w y * a.val i y)

lemma b_apply (b : B O U) {i j : I} {x : P} (h : x ∈ V i ∩ V j) :
    (g.mapB hh b).val i j x = w x * b.val i j x := indicator_of_mem h (fun y => w y * b.val i j y)

lemma commute (ho : Restricts O) (a : A O U) :
    diff hh V (g.mapA hh a) = g.mapB hh (diff ho U a) := by
  apply extB
  intro i j x h
  rw [diff_apply hh _ h,g.a_apply hh _ h.2,g.a_apply hh _ h.1,g.b_apply hh _ h,
    diff_apply ho _ (show x ∈ U i ∩ U j from ⟨g.into i h.1,g.into j h.2⟩),mul_sub]
end Along

/-- The local hypotheses on one inclusion of slices. Cancellation is
only required on the triple overlaps of the coarser level. -/
structure Slice (O O' H : LocalSpace P) (U V : I → Set P) (w : P → ℂ) : Prop where
  mult : Along O O' U U w
  rest : Along O' H U V (fun _ => 1)
  van : ∀ i x, x ∈ V i → w x = 0
  extend : ∀ i f, f ∈ H (V i) → ∃ g ∈ O' (U i), EqOn g f (V i)
  divide : ∀ i j f, f ∈ O' (U i ∩ U j) → (∀ x ∈ V i ∩ V j, f x = 0) →
    ∃ g ∈ O (U i ∩ U j), ∀ x ∈ U i ∩ U j, w x * g x = f x
  cancel : ∀ i j k f, f ∈ O (U i ∩ U j ∩ U k) →
    (∀ x ∈ U i ∩ U j ∩ U k, w x * f x = 0) → ∀ x ∈ U i ∩ U j ∩ U k, f x = 0

namespace Slice
variable {V : I → Set P} {w : P → ℂ}
    (g : Slice O O' H U V w) (ho : Restricts O) (ho' : Restricts O') (hh : Restricts H)

lemma inject (g : Slice O O' H U V w) (ho : Restricts O) (ho' : Restricts O') :
    Injective (g.mult.mapA ho') := by
  intro a b e
  apply extA
  intro i x hx
  have eq (t) (ht : t ∈ U i) : w t * (a.val i - b.val i) t = 0 := by
    have q := congrArg (fun v : A O' U => v.val i t) e
    rw [g.mult.a_apply ho' _ ht,g.mult.a_apply ho' _ ht] at q
    rw [Pi.sub_apply,mul_sub,q,sub_self]
  exact sub_eq_zero.mp (g.cancel i i i (a.val i - b.val i)
    (ho.on (fun _ h => h.2) ((O _).sub_mem (a.property.1 i) (b.property.1 i)))
    (fun t ht => eq t ht.2) x ⟨⟨hx,hx⟩,hx⟩)

include ho' in
lemma lift : Surjective (g.rest.mapA hh) := by
  intro a
  choose v hv ev using fun i => g.extend i _ (a.property.1 i)
  let y : A O' U := ⟨fun i => (U i).indicator (v i),
    fun i => ho' (Subset.refl _) (hv i) (fun _ h => indicator_of_mem h _),
    fun _ _ h => indicator_of_notMem h _⟩
  refine ⟨y,extA ?_⟩
  intro i x hx
  rw [g.rest.a_apply hh _ hx,one_mul]
  exact (indicator_of_mem (g.rest.into i hx) (v i)).trans (ev i hx)

include ho in
lemma divide_cocycle {b : B O' U} (eq : g.rest.mapB hh b = 0) :
    ∃ a, g.mult.mapB ho' a = b := by
  have hz (i j) (x : P) (hx : x ∈ V i ∩ V j) : b.val i j x = 0 := by
    have e := g.rest.b_apply hh b hx
    rw [eq,one_mul] at e
    exact e.symm
  choose a ha ea using fun i j => g.divide i j _ (b.property.1 i j) (hz i j)
  have coc (i j k x) (h : x ∈ U i ∩ U j ∩ U k) : a i j x + a j k x = a i k x := by
    let s := U i ∩ U j ∩ U k
    let f := a i j + a j k - a i k
    have mem : f ∈ O s := (O s).sub_mem ((O s).add_mem
      (ho.on inter_subset_left (ha i j))
      (ho.on (t:=U j ∩ U k) (fun _ r => ⟨r.1.2,r.2⟩) (ha j k)))
      (ho.on (t:=U i ∩ U k) (fun _ r => ⟨r.1.1,r.2⟩) (ha i k))
    have z (t : P) (r : t ∈ s) : w t * f t = 0 := by
      simp only [f,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,
        ea i j t r.1,ea j k t ⟨r.1.2,r.2⟩,ea i k t ⟨r.1.1,r.2⟩,b.property.2.2 i j k t r,sub_self]
    exact sub_eq_zero.mp (g.cancel i j k f mem z x h)
  let y : B O U := ⟨fun i j => (U i ∩ U j).indicator (a i j),
    fun i j => ho (Subset.refl _) (ha i j) (fun _ h => indicator_of_mem h _),
    fun _ _ _ h => indicator_of_notMem h _,by
      intro i j k x h
      dsimp only
      rw [indicator_of_mem h.1,indicator_of_mem (show x ∈ U j ∩ U k from ⟨h.1.2,h.2⟩),
        indicator_of_mem (show x ∈ U i ∩ U k from ⟨h.1.1,h.2⟩),coc i j k x h]⟩
  refine ⟨y,extB ?_⟩
  intro i j x hx
  rw [g.mult.b_apply ho' _ hx]
  change w x * (U i ∩ U j).indicator (a i j) x = _
  rw [indicator_of_mem hx,ea i j x hx]

include g in
theorem cut : Nonempty (Cut (diff ho U) (diff ho' U) (diff hh V)) := by
  refine ⟨g.mult.mapA ho',g.mult.mapB ho',g.rest.mapA hh,g.rest.mapB hh,
    g.inject ho ho',g.mult.commute ho' ho,?_,fun a => (g.rest.commute hh ho' a).symm,
    g.lift ho' hh,fun _ e => g.divide_cocycle ho ho' hh e⟩
  intro a
  apply extA
  intro i x hx
  rw [g.rest.a_apply hh _ hx,g.mult.a_apply ho' _ (g.rest.into i hx),g.van i x hx,
    zero_mul,one_mul]
  rfl

end Slice

/-- A single flag with finitely many initial Cech obstructions. -/
theorem by_flag (d : ℕ) (O : ℕ → ℕ → LocalSpace P) (U : ℕ → I → Set P)
    (ho : ∀ h m, Restricts (O h m)) (nl : ∃ i, (U 0 i).Nonempty)
    (pt : ∀ m i f, f ∈ O 0 m (U 0 i))
    (start : ∀ h < d, FiniteDimensional ℂ
      (↥(B (O (h+1) 0) (U (h+1))) ⧸ LinearMap.range (diff (ho (h+1) 0) (U (h+1)))))
    (slices : ∀ h < d, ∀ m, ∃ w, Slice (O (h+1) m) (O (h+1) (m+1)) (O h (m+1))
      (U (h+1)) (U h) w) :
    ∃ M, ∀ m ≥ M, ∃ f : P → ℂ, (∀ i, f ∈ O d m (U d i)) ∧ ∃ i x, x ∈ U d i ∧ f x ≠ 0 := by
  have flag (h) (hh : h < d) (m) := (slices h hh m).choose_spec.cut
    (ho (h+1) m) (ho (h+1) (m+1)) (ho h (m+1))
  obtain ⟨M,hit⟩ := sections
    (fun h m => ↥(A (O h m) (U h))) (fun h m => ↥(B (O h m) (U h)))
    (fun h m => diff (ho h m) (U h)) d
    (fun m => point (ho 0 m) nl (pt m)) start flag
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨a,nz,cl⟩ := hit m hm
  exact glue (ho d m) a nz cl

end
end FlagCech

end

section

/-!
# Sections in discontinuously chosen fiber coordinates

All derivatives are tested after returning to an actual holomorphic
trivialization. The choice of two labels need not itself be continuous.
-/
namespace FlagCech
open OMA.S_wp_hodge_conjecture DenseProjection
open Set Function Filter
open scoped Topology
noncomputable section
variable {n d r : ℕ} {I : Type}
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ

structure Bundle (n d r : ℕ) where
  X : Set (HSpace n)
  U : Fin r → Set (HSpace n)
  g : Fin r → Fin r → HSpace n → ℂ
  smooth : SmoothProj n d X
  op : ∀ i, IsOpen (U i)
  cov : X ⊆ ⋃ i, U i
  cont : ∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)
  nz : ∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0
  hol : ∀ i j (V : Set (HChartSpace d)) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y
  coc : ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x

structure Frame (D : Bundle n d r) where
  i : HSpace n → Fin r
  b : HSpace n → Fin (n+1)
  mem : ∀ x ∈ D.X, x ∈ D.U (i x)
  coord : ∀ z, z ≠ 0 → projPt z ∈ D.X → z (b (projPt z)) ≠ 0

namespace Bundle
variable (D : Bundle n d r)

lemma representative (x) (hx : x ∈ D.X) :
    ∃ z : Vec n, z ≠ 0 ∧ projPt z = x := by
  obtain ⟨A,_,e⟩ := D.smooth.1
  obtain ⟨z,zn,rep,_⟩ := (e x).mp hx
  exact ⟨z,zn,rep⟩

lemma exists_frame : Nonempty (Frame D) := by
  classical
  obtain ⟨x0,h0⟩ := D.smooth.2.1.nonempty
  have pick (x) : ∃ i, x ∈ D.X → x ∈ D.U i := by
    by_cases h : x ∈ D.X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cov h)
      exact ⟨i,fun _ => hi⟩
    · obtain ⟨i,_⟩ := mem_iUnion.mp (D.cov h0)
      exact ⟨i,fun a => False.elim (h a)⟩
  choose i hi using pick
  have col (x : HSpace n) : ∃ b : Fin (n+1), x ∈ D.X → x (b,b) ≠ 0 := by
    by_cases h : x ∈ D.X
    · obtain ⟨z,zn,rfl⟩ := D.representative x h
      obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
        by_contra! q
        exact zn (funext q)
      exact ⟨j,fun _ => div_ne_zero (mul_ne_zero hj (star_ne_zero.mpr hj)) (normSum_ne_zero' zn)⟩
    · exact ⟨0,fun a => False.elim (h a)⟩
  choose b hb using col
  refine ⟨i,b,hi,fun z zn hx hz => hb (projPt z) hx ?_⟩
  simp only [projPt,hz,zero_mul,zero_div]

end Bundle

namespace Frame
variable {D : Bundle n d r} (F : Frame D)

def value (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n) : ℂ :=
  z (F.b (projPt z)) ^ m * D.g (F.i (projPt z)) i (projPt z) * f (projPt z)

lemma homogeneous (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n) (a : ℂ) (ha : a ≠ 0) :
    F.value m f i (a • z) = a^m * F.value m f i z := by
  simp only [value,projPt_smul _ ha,Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc]

lemma transition (m : ℕ) (f : HSpace n → ℂ) (i j : Fin r) (z : Vec n)
    (h : projPt z ∈ D.X ∩ D.U i ∩ D.U j) :
    F.value m f j z = D.g i j (projPt z) * F.value m f i z := by
  have e := D.coc (F.i (projPt z)) i j (projPt z) ⟨⟨⟨h.1.1,F.mem _ h.1.1⟩,h.1.2⟩,h.2⟩
  unfold value
  rw [← e]
  ring

lemma value_ne (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n)
    (zn : z ≠ 0) (h : projPt z ∈ D.X ∩ D.U i) (nz : f (projPt z) ≠ 0) :
    F.value m f i z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (F.coord z zn h.1))
    (D.nz _ i _ ⟨⟨h.1,F.mem _ h.1⟩,h.2⟩)) nz

def space (m : ℕ) : LocalSpace (HSpace n) := fun S =>
  { carrier := {f | ∀ (i : Fin r) (V : Set (HChartSpace d)) (p : HChartSpace d → Vec n),
      HolLiftInto S V p → ∀ y ∈ V, projPt (p y) ∈ D.U i →
        DifferentiableAt ℂ (fun t => F.value m f i (p t)) y}
    zero_mem' := by
      intro i V p hp y hy hit
      simp only [value,Pi.zero_apply,mul_zero]
      exact differentiableAt_const _
    add_mem' := by
      intro f g hf hg i V p hp y hy hit
      have e : (fun t => F.value m (f+g) i (p t)) =
          (fun t => F.value m f i (p t)) + (fun t => F.value m g i (p t)) := by
        funext t
        simp only [value,Pi.add_apply,mul_add]
      rw [e]
      exact (hf i V p hp y hy hit).add (hg i V p hp y hy hit)
    smul_mem' := by
      intro a f hf i V p hp y hy hit
      have e : (fun t => F.value m (a • f) i (p t)) =
          (fun t => a * F.value m f i (p t)) := by
        funext t
        simp only [value,Pi.smul_apply,smul_eq_mul]
        ring
      rw [e]
      exact (hf i V p hp y hy hit).const_mul a }

theorem restricts (m : ℕ) : Restricts (F.space m) := by
  intro S T st f g hf e i V p hp y hy hit
  have into : HolLiftInto T V p :=
    ⟨hp.1,hp.2.1,fun t ht => ⟨(hp.2.2 t ht).1,st (hp.2.2 t ht).2⟩⟩
  apply (hf i V p into y hy hit).congr_of_eventuallyEq
  filter_upwards [hp.1.mem_nhds hy] with t ht
  simp only [value,e (hp.2.2 t ht).2]

lemma point {S : Set (HSpace n)} (m : ℕ) (hs : S.Subsingleton) (f : HSpace n → ℂ) :
    f ∈ F.space m S := by
  intro i V p hp y hy hit
  let x := projPt (p y)
  have hd := (differentiableAt_pi.mp (hp.2.1.differentiableAt (hp.1.mem_nhds hy))) (F.b x)
  apply (((hd.pow m).mul_const (D.g (F.i x) i x)).mul_const (f x)).congr_of_eventuallyEq
  filter_upwards [hp.1.mem_nhds hy] with t ht
  have z : projPt (p t) = x := hs (hp.2.2 t ht).2 (hp.2.2 y hy).2
  simp only [value,z,Pi.pow_apply]

/-- Multiplication by a linear form expressed in the chosen coordinate. -/
def factor (L : Vec n) (x : HSpace n) : ℂ :=
  (∑ i, L i * x (i,F.b x)) / x (F.b x,F.b x)

lemma factor_eval (L z : Vec n) (zn : z ≠ 0) (h : projPt z ∈ D.X) :
    F.factor L (projPt z) * z (F.b (projPt z)) = ∑ i, L i * z i := by
  have co := F.coord z zn h
  let b := F.b (projPt z)
  have cb : z b ≠ 0 := co
  have eq : F.factor L (projPt z) =
      (((∑ i, L i * z i) * star (z b)) / (∑ j, z j * star (z j))) /
      ((z b * star (z b)) / (∑ j, z j * star (z j))) := by
    rw [factor,dot_projPt_col]
    rfl
  rw [eq]
  change _ * z b = _
  have dn := normSum_ne_zero' zn
  have sb := star_ne_zero.mpr cb
  field_simp

lemma raises (L : Vec n) (m : ℕ) {S : Set (HSpace n)} (sx : S ⊆ D.X)
    {f : HSpace n → ℂ} (hf : f ∈ F.space m S) :
    (fun x => F.factor L x * f x) ∈ F.space (m+1) S := by
  intro i V p hp y hy hit
  have dh := differentiableAt_pi.mp (hp.2.1.differentiableAt (hp.1.mem_nhds hy))
  have lin : DifferentiableAt ℂ (fun t => ∑ j, L j * p t j) y := by
    exact DifferentiableAt.fun_sum (fun j _ => (dh j).const_mul _)
  apply (lin.mul (hf i V p hp y hy hit)).congr_of_eventuallyEq
  filter_upwards [hp.1.mem_nhds hy] with t ht
  have eq := F.factor_eval L (p t) (hp.2.2 t ht).1 (sx (hp.2.2 t ht).2)
  simp only [value,Pi.mul_apply,pow_succ]
  rw [← eq]
  ring

lemma along (L : Vec n) (m : ℕ) {U : I → Set (HSpace n)} (sub : ∀ i, U i ⊆ D.X) :
    Along (F.space m) (F.space (m+1)) U U (F.factor L) :=
  ⟨fun _ => Subset.refl _,fun i _ hf => F.raises L m (sub i) hf,
    fun i _ _ hf => F.raises L m (inter_subset_left.trans (sub i)) hf⟩

lemma down (m : ℕ) {U V : I → Set (HSpace n)} (sub : ∀ i, V i ⊆ U i) :
    Along (F.space m) (F.space m) U V (fun _ => 1) := by
  refine ⟨sub,?_,?_⟩
  · intro i f hf
    simpa only [one_mul] using (F.restricts m).on (sub i) hf
  · intro i j f hf
    simpa only [one_mul] using
      (F.restricts m).on (inter_subset_inter (sub i) (sub j)) hf

lemma from_cover (m : ℕ) {W : I → Set (HSpace n)}
    (cov : ∀ x ∈ D.X, ∃ i, ∃ O, IsOpen O ∧ x ∈ O ∧ D.X ∩ O ⊆ W i)
    {f : HSpace n → ℂ} (sec : ∀ i, f ∈ F.space m (W i)) :
    f ∈ F.space m D.X := by
  intro i V p hp y hy hit
  obtain ⟨j,O,op,yo,sub⟩ := cov _ (hp.2.2 y hy).2
  have c : ContinuousAt (fun t => projPt (p t)) y :=
    (continuousAt_projPt (hp.2.2 y hy).1).comp
      (hp.2.1.differentiableAt (hp.1.mem_nhds hy)).continuousAt
  obtain ⟨B,bv,bo,yb⟩ := mem_nhds_iff.mp
    (inter_mem (hp.1.mem_nhds hy) (c.preimage_mem_nhds (op.mem_nhds yo)))
  have good : HolLiftInto (W j) B p :=
    ⟨bo,hp.2.1.mono (fun _ h => (bv h).1),fun t ht =>
      ⟨(hp.2.2 t (bv ht).1).1,sub ⟨(hp.2.2 t (bv ht).1).2,(bv ht).2⟩⟩⟩
  exact sec j i B p good y yb hit

/-- All remaining local facts on one cover. The weak formulation
allows empty sets at any level. -/
structure LocalFlag (F : Frame D) (I : Type) where
  W : ℕ → I → Set (HSpace n)
  L : ℕ → Vec n
  sub : ∀ h ≤ d, ∀ i, W h i ⊆ D.X
  top : ∀ x ∈ D.X, ∃ i, ∃ O, IsOpen O ∧ x ∈ O ∧ D.X ∩ O ⊆ W d i
  point : ∀ i, (W 0 i).Subsingleton
  nl : ∃ i, (W 0 i).Nonempty
  down : ∀ h < d, ∀ i, W h i ⊆ W (h+1) i
  van : ∀ h < d, ∀ i x, x ∈ W h i → F.factor (L h) x = 0
  extend : ∀ h < d, ∀ m i f, f ∈ F.space (m+1) (W h i) →
    ∃ g ∈ F.space (m+1) (W (h+1) i), EqOn g f (W h i)
  divide : ∀ h < d, ∀ m i j f, f ∈ F.space (m+1) (W (h+1) i ∩ W (h+1) j) →
    (∀ x ∈ W h i ∩ W h j, f x = 0) →
    ∃ g ∈ F.space m (W (h+1) i ∩ W (h+1) j),
      ∀ x ∈ W (h+1) i ∩ W (h+1) j, F.factor (L h) x * g x = f x
  cancel : ∀ h < d, ∀ m i j k f, f ∈ F.space m (W (h+1) i ∩ W (h+1) j ∩ W (h+1) k) →
    (∀ x ∈ W (h+1) i ∩ W (h+1) j ∩ W (h+1) k, F.factor (L h) x * f x = 0) →
    ∀ x ∈ W (h+1) i ∩ W (h+1) j ∩ W (h+1) k, f x = 0

def FiniteStart (F : Frame D) (G : LocalFlag F I) : Prop :=
  ∀ h < d, FiniteDimensional ℂ
    (↥(B (F.space 0) (G.W (h+1))) ⧸ LinearMap.range (diff (F.restricts 0) (G.W (h+1))))

theorem eventually_has_section (G : LocalFlag F I) (fin : F.FiniteStart G) :
    ∃ M, ∀ m ≥ M, ∃ f ∈ F.space m D.X, ∃ x ∈ D.X, f x ≠ 0 := by
  have local_cut (h) (hh : h < d) (m) :
      Slice (F.space m) (F.space (m+1)) (F.space (m+1))
        (G.W (h+1)) (G.W h) (F.factor (G.L h)) :=
    ⟨F.along _ _ (G.sub (h+1) hh),F.down _ (G.down h hh),
      G.van h hh,G.extend h hh m,G.divide h hh m,G.cancel h hh m⟩
  obtain ⟨M,sec⟩ := by_flag d (fun _ => F.space) G.W (fun _ => F.restricts)
    G.nl (fun m i => F.point m (G.point i)) fin (fun h hh m => ⟨_,local_cut h hh m⟩)
  refine ⟨M,fun m hm => ?_⟩
  obtain ⟨f,hf,i,x,hx,ne⟩ := sec m hm
  exact ⟨f,F.from_cover m G.top hf,x,G.sub d le_rfl i hx,ne⟩

/-- Exact type of the registered H3, conditional only on a local
one-flag construction and its initial Cech finiteness. -/
theorem to_target
    (data : ∀ (n k r : ℕ) (D : Bundle n (k+1) r),
      ∃ (F : Frame D) (N : ℕ) (G : LocalFlag F (Fin N)), F.FiniteStart G) :
    DenseProjection.Twisted := by
  intro n k X hx r U g op cov cont nz hol coc
  let T : Bundle n (k+1) r := ⟨X,U,g,hx,op,cov,cont,nz,hol,coc⟩
  obtain ⟨F,N,G,fin⟩ := data n k r T
  obtain ⟨M,sec⟩ := F.eventually_has_section G fin
  obtain ⟨f,hf,x,xX,ne⟩ := sec M le_rfl
  obtain ⟨z,zn,zx⟩ := T.representative x xX
  obtain ⟨i,hi⟩ := mem_iUnion.mp (T.cov xX)
  refine ⟨M,F.value M f,fun j w _ _ => F.homogeneous M f j w,hf,
    fun j l w _ h => F.transition M f j l w h,i,z,zn,?_,?_⟩
  · rw [zx]
    exact ⟨xX,hi⟩
  · exact F.value_ne M f i z zn (zx.symm ▸ (show x ∈ T.X ∩ T.U i from ⟨xX,hi⟩))
      (by rw [zx];exact ne)

end Frame
end
end FlagCech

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
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ A] in
lemma retract_of_inj (g : A →L[ℂ] E) (hg : Injective g) :
    ∃ r : E →L[ℂ] A, ∀ a, r (g a) = a := by
  obtain ⟨r,e⟩ := g.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact ⟨r.toContinuousLinearMap,fun a => LinearMap.congr_fun e a⟩

lemma dual_dim (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    Module.finrank ℂ (V →L[ℂ] ℂ) = Module.finrank ℂ V := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ)).finrank_eq,
    Module.finrank_linearMap,Module.finrank_self,mul_one]

lemma real_twice (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

lemma prod_dim (V W : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] :
    Module.finrank ℂ (V × W) = Module.finrank ℂ V + Module.finrank ℂ W :=
  Module.finrank_prod

lemma inverse_codim (g : (ℂ × A) →L[ℂ] E) (R : E →L[ℂ] (ℂ × A))
    (left : ∀ a, R (g a) = a) :
    ∃ K : Submodule ℂ (E →L[ℂ] ℂ), (∀ L, L ∈ K ↔ L.comp g = 0) ∧
      Module.finrank ℝ (A × ↥K) + 2 = Module.finrank ℝ (E →L[ℂ] ℂ) := by
  let pre : (E →L[ℂ] ℂ) →ₗ[ℂ] ((ℂ × A) →L[ℂ] ℂ) :=
    { toFun := fun L => L.comp g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have surj : Surjective pre := by
    intro M
    refine ⟨M.comp R,?_⟩
    apply ContinuousLinearMap.ext
    intro a
    change M (R (g a)) = M a
    rw [left]
  refine ⟨LinearMap.ker pre,fun _ => Iff.rfl,?_⟩
  have rk := pre.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,dual_dim,Module.finrank_prod,
    Module.finrank_self] at rk
  have h : Module.finrank ℂ (A × ↥pre.ker) + 1 = Module.finrank ℂ (E →L[ℂ] ℂ) := by
    rw [prod_dim A ↥pre.ker]
    omega
  rw [real_twice (A × ↥pre.ker),real_twice (E →L[ℂ] ℂ),← h]
  omega

omit [FiniteDimensional ℂ A] in
/-- Trivialize the family of first jets by ambient changes of basis. -/
lemma move_matrix {S : Set A} (op : IsOpen S) {p : A} (hp : p ∈ S)
    (J : A → ((ℂ × A) →L[ℂ] E)) (hj : ContDiffOn ℂ 1 J S)
    (R : E →L[ℂ] (ℂ × A)) (left : ∀ a, R (J p a) = a) :
    ∃ (r : ℝ) (T : A → (E →L[ℂ] E)), 0 < r ∧ Metric.ball p r ⊆ S ∧
      ∀ x ∈ Metric.ball p r, (T x).IsInvertible ∧
        ContDiffAt ℂ 1 T x ∧ ∀ a, T x (J p a) = J x a := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let T (u : A) := ContinuousLinearMap.id ℂ E + (J u - J p).comp R
  have diff (x : A) (hx : x ∈ S) : ContDiffAt ℂ 1 T x :=
    contDiffAt_const.add (((hj.contDiffAt (op.mem_nhds hx)).sub contDiffAt_const).clm_comp
      contDiffAt_const)
  have ev : ∀ᶠ x in 𝓝 p, (T x).IsInvertible := by
    have tp : T p = ContinuousLinearMap.id ℂ E := by simp [T]
    exact (diff _ hp).continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨ContinuousLinearEquiv.refl ℂ E,tp.symm⟩)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hp) ev)
  refine ⟨r,T,rp,fun _ hx => (sub hx).1,fun x hx => ⟨(sub hx).2,diff x (sub hx).1,?_⟩⟩
  intro a
  simp [T,left]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ A] in
lemma second_val (K : Submodule ℂ E) (z : A × ↥K) :
    ContDiffAt ℂ 1 (fun w : A × ↥K => w.2.val) z :=
  ((K.subtypeL.comp (ContinuousLinearMap.snd ℂ A ↥K)).contDiff (n := 1)).contDiffAt

/-- The bad hyperplanes on a sufficiently small patch have real
Hausdorff dimension at most the ambient dimension minus two. -/
lemma jet_null {S : Set A} (op : IsOpen S) {p : A} (hp : p ∈ S)
    (J : A → ((ℂ × A) →L[ℂ] E)) (hj : ContDiffOn ℂ 1 J S)
    (inj : Injective (J p)) :
    ∃ B : Set A, IsOpen B ∧ p ∈ B ∧ B ⊆ S ∧
      dimH {L : E →L[ℂ] ℂ | ∃ x ∈ B, L.comp (J x) = 0} ≤
        ↑(Module.finrank ℝ (E →L[ℂ] ℂ) - 2) := by
  obtain ⟨R,hr⟩ := retract_of_inj (J p) inj
  obtain ⟨K,hK,rank⟩ := inverse_codim (J p) R hr
  obtain ⟨r,T,rp,sub,hT⟩ := move_matrix op hp J hj R hr
  let B := Metric.ball p r
  refine ⟨B,Metric.isOpen_ball,Metric.mem_ball_self rp,sub,?_⟩
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let s : Set (A × ↥K) := B ×ˢ univ
  let P (z : A × ↥K) := z.2.val.comp (T z.1).inverse
  have dP : ContDiffOn ℝ 1 P s := by
    intro z hz
    obtain ⟨iv,dt,_⟩ := hT z.1 hz.1
    have inv : ContDiffAt ℂ 1 (fun z : A × ↥K => (T z.1).inverse) z :=
      ContDiffAt.comp (f := T ∘ Prod.fst) (g := ContinuousLinearMap.inverse) z
        iv.contDiffAt_map_inverse (dt.comp z contDiffAt_fst)
    have sec : ContDiffAt ℂ 1 (fun w : A × ↥K => w.2.val) z :=
      second_val K z
    exact ((sec.clm_comp inv).restrict_scalars ℝ).contDiffWithinAt
  have subP : {L : E →L[ℂ] ℂ | ∃ x ∈ B, L.comp (J x) = 0} ⊆ P '' s := by
    rintro L ⟨x,hx,z⟩
    obtain ⟨iv,_,tr⟩ := hT x hx
    have mem : L.comp (T x) ∈ K := by
      rw [hK]
      apply ContinuousLinearMap.ext
      intro a
      change L (T x (J p a)) = 0
      rw [tr]
      exact congrArg (fun m : (ℂ × A) →L[ℂ] ℂ => m a) z
    refine ⟨(x,⟨L.comp (T x),mem⟩),⟨hx,mem_univ _⟩,?_⟩
    apply ContinuousLinearMap.ext
    intro y
    exact congrArg L (iv.self_apply_inverse y)
  refine (dimH_mono subP).trans ((dP.dimH_image_le
    ((convex_ball p r).prod convex_univ) Subset.rfl).trans ?_)
  refine (dimH_mono (subset_univ s)).trans ?_
  refine (Real.dimH_univ_eq_finrank (A × ↥K)).le.trans ?_
  rw [← rank,Nat.add_sub_cancel]

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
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

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {n d h : ℕ}

lemma scalar_of_proj {z w : Vec n} (zn : z ≠ 0) (wn : w ≠ 0)
    (hh : projPt z = projPt w) {b : Fin (n+1)} (bn : w b ≠ 0) :
    z b / w b ≠ 0 ∧ (z b / w b) • w = z := by
  obtain ⟨a,an,e⟩ := (DenseProjection.projPt_eq_iff zn wn).mp hh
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

/-- A projective coordinate patch, without connectedness of the whole
space or a fixed choice of local frame. -/
structure Patch (Y : Set (HSpace n)) (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] where
  U : Set A
  p : A → Vec n
  q : HSpace n → A
  op : IsOpen U
  hol : DifferentiableOn ℂ p U
  nz : ∀ u ∈ U, p u ≠ 0
  sub : ∀ u ∈ U, projPt (p u) ∈ Y
  left : ∀ u ∈ U, q (projPt (p u)) = u
  ct : ∀ u ∈ U, ContinuousWithinAt q Y (projPt (p u))
  right : ∀ u ∈ U, ∀ᶠ y in 𝓝[Y] (projPt (p u)), projPt (p (q y)) = y
  inj : ∀ u ∈ U, Injective (jet p u)

namespace Patch
variable {Y : Set (HSpace n)} (P : Patch Y A)

def map (u : A) := projPt (P.p u)
def range (P : Patch Y A) := P.map '' P.U
lemma mem {u} (hu : u ∈ P.U) : P.map u ∈ P.range := ⟨u,hu,rfl⟩

lemma subset : P.range ⊆ Y := by
  rintro _ ⟨u,h,rfl⟩
  exact P.sub u h

lemma inv {x} (h : x ∈ P.range) : P.q x ∈ P.U ∧ P.map (P.q x) = x := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [show P.q (P.map u) = u from P.left u hu]
  exact ⟨hu,rfl⟩

lemma cont_inv {x} (h : x ∈ P.range) : ContinuousWithinAt P.q Y x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact P.ct u hu

lemma holAt {u} (hu : u ∈ P.U) : DifferentiableAt ℂ P.p u :=
  (P.hol u hu).differentiableAt (P.op.mem_nhds hu)

lemma cont {u} (hu : u ∈ P.U) : ContinuousAt P.map u :=
  (continuousAt_projPt (P.nz u hu)).comp (P.holAt hu).continuousAt

lemma open_image {S : Set A} (op : IsOpen S) (sub : S ⊆ P.U)
    {x} (h : x ∈ P.map '' S) : P.map '' S ∈ 𝓝[Y] x := by
  obtain ⟨u,hu,rfl⟩ := h
  have qu := P.left u (sub hu)
  have ev := P.ct u (sub hu) (op.mem_nhds (qu.symm ▸ hu : P.q (P.map u) ∈ S))
  filter_upwards [ev,P.right u (sub hu)] with y hy r
  exact ⟨P.q y,hy,r⟩

lemma nbhd {x} (h : x ∈ P.range) : P.range ∈ 𝓝[Y] x :=
  P.open_image P.op Subset.rfl h

lemma lift [FiniteDimensional ℂ A] {z : B → Vec n} {x : B} (dz : DifferentiableAt ℂ z x) (nz : z x ≠ 0)
    (memY : ∀ᶠ y in 𝓝 x, projPt (z y) ∈ Y) (hit : projPt (z x) ∈ P.range) :
    DifferentiableAt ℂ (fun y => P.q (projPt (z y))) x := by
  have ct : Tendsto (projPt ∘ z) (𝓝 x) (𝓝[Y] (projPt (z x))) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_projPt nz).comp dz.continuousAt,memY⟩
  have ctq := (P.cont_inv hit).tendsto.comp ct
  have hu := (P.inv hit).1
  refine diff_chart_inverse (((ComplexLocal.smooth P.op P.hol).contDiffAt
    (P.op.mem_nhds hu)).of_le (by simp)) (P.inj _ hu) ctq dz ?_
  filter_upwards [ct (P.nbhd hit),dz.continuousAt.eventually_ne nz] with y h w
  exact ⟨w,P.nz _ (P.inv h).1,(P.inv h).2.symm⟩

end Patch

structure Layer (Y : Set (HSpace n)) (h : ℕ) : Prop where
  cpt : IsCompact Y
  ne : Y.Nonempty
  chart : ∀ x ∈ Y, ∃ P : Patch Y (HChartSpace h), x ∈ P.range

lemma layer_of_smooth {X : Set (HSpace n)} (hX : SmoothProj n d X) : Layer X d := by
  refine ⟨projective_compact hX.1,hX.2.1.nonempty,?_⟩
  intro x hx
  obtain ⟨U,V,p,q,hp,op,xv,im,hq,l,di⟩ := hX.2.2 x hx
  have mem (u) (hu : u ∈ U) : projPt (p u) ∈ X ∩ V :=
    im ▸ (show projPt (p u) ∈ (fun t => projPt (p t)) '' U from ⟨u,hu,rfl⟩)
  have rhs (y) (hy : y ∈ X ∩ V) : projPt (p (q y)) = y := by
    rw [← im] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    rw [l v hv]
  have event (u) (hu : u ∈ U) : X ∩ V ∈ 𝓝[X] (projPt (p u)) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (op.mem_nhds (mem u hu).2))
  have ct (u) (hu : u ∈ U) : ContinuousWithinAt q X (projPt (p u)) :=
    (hq _ (mem u hu)).mono_of_mem_nhdsWithin (event u hu)
  have inj (u) (hu : u ∈ U) : Injective (jet p u) :=
    jet_inj ((hp.2.1 u hu).differentiableAt (hp.1.mem_nhds hu)) (hp.2.2 u hu).1 (di u hu)
  let P : Patch X (HChartSpace d) := ⟨U,p,q,hp.1,hp.2.1,fun u hu => (hp.2.2 u hu).1,
    fun u hu => (hp.2.2 u hu).2,l,ct,fun u hu => Filter.mem_of_superset (event u hu) (fun y hy => rhs y hy),inj⟩
  refine ⟨P,?_⟩
  change x ∈ (fun t => projPt (p t)) '' U
  rw [im]
  exact ⟨hx,xv⟩

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {Y : Set (HSpace n)}

abbrev Form (n : ℕ) := Vec n →L[ℂ] ℂ

def coeff (L : Form n) : Vec n := fun i => L (Pi.single i 1)

lemma coeff_sum (L : Form n) (z : Vec n) : ∑ i, coeff L i * z i = L z := by
  have e : ∑ i, (z i) • (Pi.single i (1:ℂ) : Vec n) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i, (z i) • (Pi.single i (1:ℂ) : Vec n)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp [coeff,mul_comm])
    _ = _ := congrArg L e

def hyper (L : Form n) := {x : HSpace n | ∀ b : Fin (n+1), ∑ i, coeff L i * x (i,b) = 0}

lemma hyper_closed (L : Form n) : IsClosed (hyper L) := by
  unfold hyper
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun b => isClosed_eq (by fun_prop) continuous_const)

lemma mem_hyper (L : Form n) {z : Vec n} (zn : z ≠ 0) : projPt z ∈ hyper L ↔ L z = 0 := by
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := exists_coord zn
    have m := hz i
    rw [dot_projPt_col,coeff_sum,div_eq_zero_iff] at m
    exact (mul_eq_zero.mp (m.resolve_right (normSum_ne_zero' zn))).resolve_right
      (star_ne_zero.mpr hi)
  · intro h i
    rw [dot_projPt_col,coeff_sum,h,zero_mul,zero_div]

lemma incident_open {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] (P : Patch Y A) {u : A} (hu : u ∈ P.U)
    {L : Form n} (eq : L (P.p u) = 0) {v : A} (reg : L (fderiv ℂ P.p u v) = 1) :
    ∀ᶠ M : Form n in 𝓝 L, (Y ∩ hyper M).Nonempty := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  let f (w : Form n × A) := (w.1,w.1 (P.p w.2))
  have df := (hasFDerivAt_fst (𝕜:=ℂ) (p:=(L,u))).prodMk
    ((hasFDerivAt_fst (𝕜:=ℂ) (p:=(L,u))).clm_apply
      ((P.holAt hu).hasFDerivAt.comp (f := Prod.snd) (L,u) hasFDerivAt_snd))
  have sm : ContDiffAt ℂ 1 f (L,u) :=
    contDiffAt_fst.prodMk (contDiffAt_fst.clm_apply
      ((((ComplexLocal.smooth P.op P.hol).contDiffAt (P.op.mem_nhds hu)).of_le
        (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).comp (f := Prod.snd) (L,u) contDiffAt_snd))
  have oe : Filter.map f (𝓝 (L,u)) = 𝓝 (f (L,u)) := by
    apply (sm.hasStrictFDerivAt' df one_ne_zero).map_nhds_eq_of_surj
    apply LinearMap.range_eq_top.mpr
    rintro ⟨M,t⟩
    refine ⟨(M,(t-M (P.p u)) • v),?_⟩
    change (M,L (fderiv ℂ P.p u ((t - M (P.p u)) • v)) + M (P.p u)) = (M,t)
    rw [map_smul,map_smul,reg,smul_eq_mul,mul_one,sub_add_cancel]
  have im : f '' (univ ×ˢ P.U) ∈ 𝓝 (f (L,u)) := by
    rw [← oe]
    apply Filter.image_mem_map
    exact (isOpen_univ.prod P.op).mem_nhds ⟨mem_univ _,hu⟩
  have ci : Tendsto (fun M : Form n => (M,(0:ℂ))) (𝓝 L) (𝓝 (f (L,u))) := by
    simp only [f,eq]
    exact continuousAt_id.prodMk continuousAt_const
  filter_upwards [ci im] with M ht
  obtain ⟨⟨G,x⟩,hx,e⟩ := ht
  change (G,G (P.p x)) = (M,(0:ℂ)) at e
  obtain ⟨rfl,hz⟩ := Prod.mk.inj e
  exact ⟨P.map x,P.sub x hx.2,(mem_hyper G (P.nz x hx.2)).mpr hz⟩

def RegularCut (Y : Set (HSpace n)) (h : ℕ) (L : Form n) : Prop :=
  ∀ x ∈ Y ∩ hyper L, ∃ (P : Patch Y (HChartSpace h)) (u : HChartSpace h),
    u ∈ P.U ∧ P.map u = x ∧ ∃ v, L (fderiv ℂ P.p u v) = 1

lemma jet_witness {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (P : Patch Y A) {u} {L : Form n} (eq : L (P.p u) = 0)
    (hn : L.comp (jet P.p u) ≠ 0) : ∃ v, L (fderiv ℂ P.p u v) = 1 := by
  obtain ⟨v,h⟩ : ∃ v, L (fderiv ℂ P.p u v) ≠ 0 := by
    by_contra! fail
    apply hn
    apply ContinuousLinearMap.ext
    rintro ⟨a,v⟩
    change L (jet P.p u (a,v)) = 0
    rw [jet_apply,map_add,map_smul,eq,smul_zero,fail,add_zero]
  exact ⟨(L (fderiv ℂ P.p u v))⁻¹ • v,by
    rw [map_smul,map_smul,smul_eq_mul,inv_mul_cancel₀ h]⟩

lemma compact_patches {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) (W : ↥S → Set X) (hw : ∀ x : ↥S, W x ∈ 𝓝[S] x.val) :
    ∃ t : Finset ↥S, ∀ x ∈ S, ∃ i : ↥S, i ∈ t ∧ x ∈ W i := by
  have openers (x : ↥S) : ∃ O, IsOpen O ∧ x.val ∈ O ∧ O ∩ S ⊆ W x :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hw x) |>.elim fun T h => by
      obtain ⟨U,us,op,xu⟩ := mem_nhds_iff.mp h.1
      exact ⟨U,op,xu,fun y hy => h.2 ⟨us hy.1,hy.2⟩⟩
  choose O op hit sub using openers
  obtain ⟨t,cover⟩ := hc.elim_finite_subcover O op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit ⟨x,hx⟩⟩)
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cover hx)
  exact ⟨i,hi,sub i ⟨h,hx⟩⟩

lemma dense_regular (H : Layer Y h) : Dense {L : Form n | RegularCut Y h L} := by
  have pc (x : ↥Y) : ∃ (W : Set (HSpace n)) (B : Set (Form n)), W ∈ 𝓝[Y] x.val ∧
      dimH B ≤ ↑(Module.finrank ℝ (Form n) - 2) ∧
      ∀ L ∉ B, ∀ y ∈ W ∩ hyper L, ∃ (P : Patch Y (HChartSpace h)) (u : HChartSpace h),
        u ∈ P.U ∧ P.map u = y ∧ ∃ v, L (fderiv ℂ P.p u v) = 1 := by
    obtain ⟨P,u,hu,e⟩ := H.chart x.val x.property
    obtain ⟨S,op,mem,sub,dim⟩ := jet_null P.op hu (jet P.p) (smooth_jet P.op P.hol)
      (P.inj u hu)
    refine ⟨P.map '' S,_,P.open_image op sub ⟨u,mem,e⟩,dim,?_⟩
    rintro L hn y ⟨⟨a,ha,rfl⟩,hy⟩
    exact ⟨P,a,sub ha,rfl,jet_witness P ((mem_hyper L (P.nz a (sub ha))).mp hy)
      (fun t => hn ⟨a,ha,t⟩)⟩
  choose W B op dim reg using pc
  obtain ⟨t,cover⟩ := compact_patches H.cpt W op
  have small : dimH (⋃ i : ↥t, B i.val) < ↑(Module.finrank ℝ (Form n)) := by
    rw [dimH_iUnion]
    refine (iSup_le fun i : ↥t => dim i.val).trans_lt ?_
    apply Nat.cast_lt.mpr
    have e : Module.finrank ℝ (Form n) = 2 * (n+1) := by
      unfold Form Vec
      rw [real_twice,dual_dim]
      simp
    omega
  apply (dense_compl_of_dimH_lt_finrank small).mono
  intro L hi x hx
  obtain ⟨i,mem,hit⟩ := cover x hx.1
  exact reg i L (fun h => hi (mem_iUnion.mpr ⟨⟨i,mem⟩,h⟩)) x ⟨hit,hx.2⟩

theorem pick_cut (H : Layer Y (h+1)) :
    ∃ L : Form n, RegularCut Y (h+1) L ∧ (Y ∩ hyper L).Nonempty := by
  obtain ⟨x,hx⟩ := H.ne
  obtain ⟨P,u,hu,_⟩ := H.chart x hx
  obtain ⟨R,e⟩ := retract_of_inj (jet P.p u) (P.inj u hu)
  let L : Form n := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (h+1) => ℂ) 0).comp
    ((ContinuousLinearMap.snd ℂ ℂ (HChartSpace (h+1))).comp R)
  have eq : L (P.p u) = 0 := by
    have t := e (1,0)
    rw [jet_apply,map_zero,add_zero,one_smul] at t
    change (R (P.p u)).2 0 = 0
    rw [t]
    rfl
  have reg : L (fderiv ℂ P.p u (fun _ => 1)) = 1 := by
    have t := e (0,fun _ => 1)
    rw [jet_apply,zero_smul,zero_add] at t
    change (R (fderiv ℂ P.p u (fun _ => 1))).2 0 = 1
    rw [t]
  have ht := incident_open P hu eq reg
  obtain ⟨M,ne,good⟩ := mem_closure_iff_nhds.mp (dense_regular H L) _ ht
  exact ⟨M,good,ne⟩


end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {Y : Set (HSpace n)}
  {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

lemma augment (a : HChartSpace (h+1) →L[ℂ] ℂ) {v} (av : a v = 1) :
    ∃ b : HChartSpace (h+1) →L[ℂ] HChartSpace h, (a.prod b).IsInvertible := by
  have surj : Surjective a.toLinearMap := by
    intro c
    refine ⟨c • v,?_⟩
    change a (c • v) = c
    rw [map_smul,av,smul_eq_mul,mul_one]
  let K := LinearMap.ker a.toLinearMap
  have dim : Module.finrank ℂ ↥K = Module.finrank ℂ (HChartSpace h) := by
    have t := a.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self] at t
    change 1 + Module.finrank ℂ ↥K = Module.finrank ℂ (Fin (h+1) → ℂ) at t
    simp [HChartSpace] at t ⊢
    omega
  let c : ↥K ≃L[ℂ] HChartSpace h := ContinuousLinearEquiv.ofFinrankEq dim
  let f := ContinuousLinearMap.id ℂ (HChartSpace (h+1)) - a.smulRight v
  have mem (x) : f x ∈ K := by
    change a (x - a x • v) = 0
    rw [map_sub,map_smul,av,smul_eq_mul,mul_one,sub_self]
  let g := f.codRestrict K mem
  let b := c.toContinuousLinearMap.comp g
  refine ⟨b,?_⟩
  let T := (a.prod b).toLinearMap
  have inj : Injective T := by
    intro x y he
    have e : (a x,c (g x)) = (a y,c (g y)) := he
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have hi := congrArg Subtype.val (c.injective e2)
    change x - a x • v = y - a y • v at hi
    rw [e1] at hi
    exact sub_left_inj.mp hi
  have rk : Module.finrank ℂ (HChartSpace (h+1)) =
      Module.finrank ℂ (ℂ × HChartSpace h) := by
    rw [Module.finrank_prod]
    simp [HChartSpace,Nat.add_comm]
  have sub := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).mp inj
  exact ⟨(LinearEquiv.ofBijective T ⟨inj,sub⟩).toContinuousLinearEquiv,rfl⟩

lemma jet_comp_inj {p : A → Vec n} {g : B → A} {y : B}
    (dp : DifferentiableAt ℂ p (g y)) (dg : DifferentiableAt ℂ g y)
    (inj : Injective (jet p (g y))) (ig : Injective (fderiv ℂ g y)) :
    Injective (jet (p ∘ g) y) := by
  rintro ⟨a,v⟩ ⟨b,w⟩ e
  rw [jet_apply,jet_apply,fderiv_comp _ dp dg] at e
  have t : jet p (g y) (a,fderiv ℂ g y v) = jet p (g y) (b,fderiv ℂ g y w) := e
  obtain ⟨rfl,ev⟩ := Prod.mk.inj (inj t)
  rw [ig ev]

lemma deriv_inj {f : A → B} {g : B → A} {y}
    (df : DifferentiableAt ℂ f (g y)) (dg : DifferentiableAt ℂ g y)
    (iv : ∀ᶠ z in 𝓝 y, f (g z) = z) : Injective (fderiv ℂ g y) := by
  have eq : f ∘ g =ᶠ[𝓝 y] id := iv
  have e := eq.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ df dg,fderiv_id] at e
  have h (v) : fderiv ℂ f (g y) (fderiv ℂ g y v) = v :=
    congrArg (fun T : B →L[ℂ] B => T v) e
  exact LeftInverse.injective (show LeftInverse _ _ from h)

lemma change_chart [FiniteDimensional ℂ A] (P : Patch Y A) {u} (hu : u ∈ P.U) (f : A → B)
    (sm : ContDiffAt ℂ 1 f u) (iv : (fderiv ℂ f u).IsInvertible) :
    ∃ (Q : Patch Y B), f u ∈ Q.U ∧ Q.p (f u) = P.p u ∧
      ∀ y ∈ Q.U, ∃ v ∈ P.U, f v = y ∧ Q.p y = P.p v := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  obtain ⟨e,he⟩ := iv
  have d : HasFDerivAt f (↑e : A →L[ℂ] B) u := by
    rw [he]
    exact (sm.differentiableAt one_ne_zero).hasFDerivAt
  have hs := sm.hasStrictFDerivAt' d one_ne_zero
  let g := hs.localInverse f e u
  have hit : g (f u) = u := hs.localInverse_apply_image
  have dd : ContDiffAt ℂ 1 g (f u) := sm.to_localInverse d one_ne_zero
  have ev : ∀ᶠ y in 𝓝 (f u), g y ∈ P.U ∧ DifferentiableAt ℂ g y ∧
      DifferentiableAt ℂ f (g y) ∧ (∀ᶠ a in 𝓝 (g y), g (f a) = a) ∧
      ∀ᶠ b in 𝓝 y, f (g b) = b := by
    have eg : Tendsto g (𝓝 (f u)) (𝓝 u) := hs.localInverse_tendsto
    filter_upwards [eg (P.op.mem_nhds hu),dd.eventually (by simp),
      eg.eventually (sm.eventually (by simp)),
      eg.eventually hs.eventually_left_inverse.eventually_nhds,
      hs.eventually_right_inverse.eventually_nhds] with y hy dy fy la rb
    exact ⟨hy,dy.differentiableAt one_ne_zero,fy.differentiableAt one_ne_zero,la,rb⟩
  obtain ⟨U,her,op,mem⟩ := eventually_nhds_iff.mp ev
  have into (y) (hy : y ∈ U) := (her y hy).1
  have dh (y) (hy : y ∈ U) := (her y hy).2.1
  have ig (y) (hy : y ∈ U) := (her y hy).2.2.2.2.self_of_nhds
  let Q : Patch Y B :=
    { U := U, p := P.p ∘ g, q := f ∘ P.q, op := op
      hol := fun y hy => ((P.holAt (into y hy)).comp y (dh y hy)).differentiableWithinAt
      nz := fun y hy => P.nz _ (into y hy)
      sub := fun y hy => P.sub _ (into y hy)
      left := fun y hy => by
        simp only [comp_apply,P.left _ (into y hy),ig y hy]
      ct := fun y hy => (her y hy).2.2.1.continuousAt.comp_continuousWithinAt_of_eq
        (P.ct _ (into y hy)) (P.left _ (into y hy))
      right := fun y hy => by
        have hq : Tendsto P.q (𝓝[Y] (projPt (P.p (g y)))) (𝓝 (g y)) := by
          simpa only [P.left _ (into y hy)] using (P.ct _ (into y hy)).tendsto
        filter_upwards [hq.eventually (her y hy).2.2.2.1,P.right _ (into y hy)] with x hx rx
        simp only [comp_apply,hx,rx]
      inj := fun y hy => jet_comp_inj (P.holAt (into y hy)) (dh y hy) (P.inj _ (into y hy))
        (deriv_inj (her y hy).2.2.1 (dh y hy) (her y hy).2.2.2.2) }
  exact ⟨Q,mem,congrArg P.p hit,fun y hy => ⟨g y,into y hy,ig y hy,rfl⟩⟩

def Straight (Y : Set (HSpace n)) (h : ℕ) (L : Form n) : Prop :=
  ∀ x ∈ Y ∩ hyper L, ∃ P : Patch Y (ℂ × HChartSpace h),
    x ∈ P.range ∧ ∀ w ∈ P.U, L (P.p w) = w.1

lemma straighten {L : Form n} (reg : RegularCut Y (h+1) L) : Straight Y h L := by
  intro x hx
  obtain ⟨P,u,hu,e,v,hv⟩ := reg x hx
  let a := L.comp (fderiv ℂ P.p u)
  obtain ⟨b,ib⟩ := augment a (v:=v) hv
  let f (t) := (L (P.p t), b t)
  have sm : ContDiffAt ℂ 1 f u := by
    have dh := ((ComplexLocal.smooth P.op P.hol).contDiffAt (P.op.mem_nhds hu)).of_le
      (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    exact (L.contDiff.contDiffAt.comp u dh).prodMk b.contDiff.contDiffAt
  have df : HasFDerivAt f (a.prod b) u :=
    (L.hasFDerivAt.comp u (P.holAt hu).hasFDerivAt).prodMk b.hasFDerivAt
  obtain ⟨Q,hq,m,coord⟩ := change_chart P hu f sm (df.fderiv.symm ▸ ib)
  refine ⟨Q,⟨f u,hq,?_⟩,?_⟩
  · exact (congrArg projPt m).trans e
  · intro w hw
    obtain ⟨t,_,rfl,h⟩ := coord w hw
    rw [h]

namespace Patch
variable (P : Patch Y (ℂ × A)) {L : Form n} (axis : ∀ w ∈ P.U, L (P.p w) = w.1)

include axis in
lemma fst_zero {x} (hx : x ∈ P.range) (hl : x ∈ hyper L) : (P.q x).1 = 0 := by
  obtain ⟨a,b⟩ := P.inv hx
  rw [← b] at hl
  rw [← axis _ a]
  exact (mem_hyper L (P.nz _ a)).mp hl

def cut (axis : ∀ w ∈ P.U, L (P.p w) = w.1) : Patch (Y ∩ hyper L) A :=
  let j := ContinuousLinearMap.inr ℂ ℂ A
  { U := j ⁻¹' P.U, p := P.p ∘ j, q := fun x => (P.q x).2
    op := P.op.preimage j.continuous
    hol := fun u hu => ((P.holAt hu).comp u j.differentiableAt).differentiableWithinAt
    nz := fun u hu => P.nz _ hu
    sub := fun u hu => ⟨P.sub _ hu,(mem_hyper L (P.nz _ hu)).mpr (axis _ hu)⟩
    left := fun u hu => congrArg Prod.snd (P.left _ hu)
    ct := fun u hu => ((P.ct _ hu).mono inter_subset_left).snd
    right := fun u hu => by
      have ss : 𝓝[Y ∩ hyper L] (projPt (P.p (j u))) ≤ 𝓝[Y] (projPt (P.p (j u))) :=
        nhdsWithin_mono _ inter_subset_left
      filter_upwards [ss (P.nbhd (P.mem hu)),self_mem_nhdsWithin] with x hx hy
      have e : j (P.q x).2 = P.q x := Prod.ext (P.fst_zero axis hx hy.2).symm rfl
      change P.map (j (P.q x).2) = x
      rw [e,(P.inv hx).2]
    inj := fun u hu => by
      apply jet_comp_inj (P.holAt hu) j.differentiableAt (P.inj _ hu)
      rw [j.hasFDerivAt.fderiv]
      exact fun _ _ e => congrArg Prod.snd e }

lemma cut_range : (P.cut axis).range = P.range ∩ hyper L := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨(0,w),hw,rfl⟩,((P.cut axis).sub w hw).2⟩
  · rintro ⟨hx,hl⟩
    have he : ((0:ℂ),(P.q x).2) = P.q x := Prod.ext (P.fst_zero axis hx hl).symm rfl
    refine ⟨(P.q x).2,?_,?_⟩
    · change ((0:ℂ),(P.q x).2) ∈ P.U
      rw [he]
      exact (P.inv hx).1
    · change P.map ((0:ℂ),(P.q x).2) = x
      rw [he,(P.inv hx).2]

end Patch

lemma next_layer (H : Layer Y (h+1)) :
    ∃ L : Form n, Straight Y h L ∧ Layer (Y ∩ hyper L) h := by
  obtain ⟨L,reg,ne⟩ := pick_cut H
  have axis := straighten reg
  refine ⟨L,axis,H.cpt.inter_right (hyper_closed L),ne,?_⟩
  intro x hx
  obtain ⟨P,mem,hp⟩ := axis x hx
  exact ⟨P.cut hp,by rw [P.cut_range hp]; exact ⟨mem,hx.2⟩⟩

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {X : Set (HSpace n)}

structure Flag (X : Set (HSpace n)) (d : ℕ) where
  Y : ℕ → Set (HSpace n)
  L : ℕ → Form n
  top : Y d = X
  layer : ∀ h ≤ d, Layer (Y h) h
  down : ∀ h < d, Y h = Y (h+1) ∩ hyper (L h)
  axis : ∀ h < d, Straight (Y (h+1)) h (L h)

namespace Flag
theorem exists_flag (H : Layer X d) : Nonempty (Flag X d) := by
  classical
  induction d generalizing X with
  | zero =>
    refine ⟨fun _ => X,fun _ => 0,rfl,?_,?_,?_⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact H
    · intro i hi
      omega
    · intro i hi
      omega
  | succ d ih =>
    obtain ⟨L,axis,child⟩ := next_layer H
    obtain ⟨F⟩ := ih child
    let Y' i := if i = d+1 then X else F.Y i
    let L' i := if i = d then L else F.L i
    have old (i) (hi : i ≤ d) : Y' i = F.Y i := if_neg (by omega)
    have tp : Y' (d+1) = X := if_pos rfl
    refine ⟨Y',L',tp,?_,?_,?_⟩
    · intro i hi
      by_cases e : i = d+1
      · subst i
        rw [tp]
        exact H
      · rw [old i (by omega)]
        exact F.layer i (by omega)
    · intro i hi
      by_cases e : i = d
      · subst i
        rw [old d le_rfl,tp,show L' d = L from if_pos rfl]
        exact F.top
      · rw [old i (by omega),old (i+1) (by omega),show L' i = F.L i from if_neg e]
        exact F.down i (by omega)
    · intro i hi
      by_cases e : i = d
      · subst i
        rw [tp,show L' d = L from if_pos rfl]
        exact axis
      · rw [old (i+1) (by omega),show L' i = F.L i from if_neg e]
        exact F.axis i (by omega)

variable (G : Flag X d)
lemma sub {i j} (e : i ≤ j) (hj : j ≤ d) : G.Y i ⊆ G.Y j := by
  induction j, e using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j h ih =>
    have a : G.Y j ⊆ G.Y (j+1) := by
      rw [G.down j hj]
      exact inter_subset_left
    exact (ih (by omega)).trans a

lemma ambient {i} (hi : i ≤ d) : G.Y i ⊆ X := by
  have t := G.sub hi le_rfl
  rw [G.top] at t
  exact t

end Flag

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {D : Bundle n d r} {S Y : Set (HSpace n)} {m : ℕ} {f : HSpace n → ℂ} {i : Fin r}

lemma insert_vars (hn : Module.finrank ℂ A ≤ d) :
    ∃ (j : A →L[ℂ] HChartSpace d) (l : HChartSpace d →L[ℂ] A), ∀ u, l (j u) = u := by
  let B := HChartSpace (d - Module.finrank ℂ A)
  have dim : Module.finrank ℂ (A × B) = Module.finrank ℂ (HChartSpace d) := by
    rw [Module.finrank_prod]
    simp [B,HChartSpace]
    omega
  let e : (A × B) ≃L[ℂ] HChartSpace d := ContinuousLinearEquiv.ofFinrankEq dim
  refine ⟨e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ A B),
    (ContinuousLinearMap.fst ℂ A B).comp e.symm.toContinuousLinearMap,?_⟩
  intro u
  exact congrArg Prod.fst (e.symm_apply_apply (u,0))

lemma lifting_test (hn : Module.finrank ℂ A ≤ d) {U : Set A} {p : A → Vec n}
    (op : IsOpen U) (dp : DifferentiableOn ℂ p U)
    (mem : ∀ u ∈ U, p u ≠ 0 ∧ projPt (p u) ∈ S)
    {w : Vec n → ℂ} {Z : Set (HSpace n)}
    (test : ∀ (V : Set (HChartSpace d)) z, HolLiftInto S V z →
      ∀ y ∈ V, projPt (z y) ∈ Z → DifferentiableAt ℂ (w ∘ z) y)
    {x : A} (hx : x ∈ U) (hi : projPt (p x) ∈ Z) :
    DifferentiableAt ℂ (w ∘ p) x := by
  obtain ⟨j,l,e⟩ := insert_vars hn
  have hl : HolLiftInto S (l ⁻¹' U) (p ∘ l) :=
    ⟨op.preimage l.continuous,fun y hy =>
       ((dp _ hy).differentiableAt (op.mem_nhds hy) |>.comp y l.differentiableAt).differentiableWithinAt,
       fun y hy => mem _ hy⟩
  have h := test _ _ hl (j x) (show l (j x) ∈ U by rw [e];exact hx)
    (by simp only [comp_apply,e];exact hi)
  apply (h.comp x j.differentiableAt).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => by simp only [comp_apply,e])

namespace Frame
variable (F : Frame D)

lemma test_component (hf : f ∈ F.space m S) (P : Patch Y A)
    (hn : Module.finrank ℂ A ≤ d) {u} (hu : u ∈ P.U)
    (hs : S ∈ 𝓝[Y] (P.map u)) (hi : P.map u ∈ D.U i) :
    DifferentiableAt ℂ (F.value m f i ∘ P.p) u := by
  have t : Tendsto P.map (𝓝 u) (𝓝[Y] (P.map u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont hu,Filter.mem_of_superset (P.op.mem_nhds hu) P.sub⟩
  obtain ⟨V,hv,op,xv⟩ := mem_nhds_iff.mp (inter_mem (P.op.mem_nhds hu) (t hs))
  exact lifting_test (S:=S) (Z:=D.U i) (w:=F.value m f i) hn op
    (P.hol.mono (fun _ h => (hv h).1)) (fun y hy => ⟨P.nz y (hv hy).1,(hv hy).2⟩)
    (hf i) xv hi

/-- It suffices to test a section in one chart and one frame. -/
lemma of_component (P : Patch Y A) (sub : S ⊆ P.range) (sx : S ⊆ D.X) (cont : S ⊆ D.U i)
    (dh : ∀ u ∈ P.U, P.map u ∈ S → DifferentiableAt ℂ (F.value m f i ∘ P.p) u) :
    f ∈ F.space m S := by
  intro j V z hz y hy hit
  let c (t) := P.q (projPt (z t))
  have hp := hz.2.2 y hy
  have dz := (hz.2.1 y hy).differentiableAt (hz.1.mem_nhds hy)
  have dc : DifferentiableAt ℂ c y := by
    apply P.lift dz hp.1 _ (sub hp.2)
    filter_upwards [hz.1.mem_nhds hy] with t ht
    exact P.subset (sub (hz.2.2 t ht).2)
  have h := P.inv (sub hp.2)
  have dy : P.map (c y) ∈ S := h.2.symm ▸ hp.2
  have pulled := (dh (c y) h.1 dy).comp y dc
  obtain ⟨b,bn⟩ := exists_coord (P.nz _ h.1)
  let a (t) := z t b / P.p (c t) b
  have da : DifferentiableAt ℂ a y := by
    simp only [a,div_eq_mul_inv]
    exact (differentiableAt_pi.mp dz b).mul
      ((differentiableAt_pi.mp ((P.holAt h.1).comp y dc) b).inv bn)
  have hl : HolLiftInto D.X V z := ⟨hz.1,hz.2.1,
    fun t ht => ⟨(hz.2.2 t ht).1,sx (hz.2.2 t ht).2⟩⟩
  have tr := D.hol i j V z hl y hy ⟨cont hp.2,hit⟩
  apply (tr.mul ((da.pow m).mul pulled)).congr_of_eventuallyEq
  have e : ContinuousAt (fun t => projPt (z t)) y :=
    (continuousAt_projPt hp.1).comp dz.continuousAt
  filter_upwards [hz.1.mem_nhds hy,e.preimage_mem_nhds ((D.op j).mem_nhds hit),
    ((differentiableAt_pi.mp ((P.holAt h.1).comp y dc) b).continuousAt.eventually_ne bn)]
      with t ht hj hn
  obtain ⟨nz,mem⟩ := hz.2.2 t ht
  have inv := P.inv (sub mem)
  obtain ⟨an,eq⟩ := scalar_of_proj nz (P.nz _ inv.1) inv.2.symm hn
  change F.value m f j (z t) =
    D.g i j (projPt (z t)) * (a t ^ m * F.value m f i (P.p (c t)))
  rw [F.transition m f i j _ ⟨⟨sx mem,cont mem⟩,hj⟩]
  congr 1
  exact (congrArg (F.value m f i) eq.symm).trans (F.homogeneous m f i _ _ an)

omit [FiniteDimensional ℂ A] in
lemma weighted (m : ℕ) (f : HSpace n → ℂ) (i : Fin r) (P : Patch Y A) (u : A) :
    F.value m f i (P.p u) =
      F.value m (fun _ => 1) i (P.p u) * f (P.map u) := by
  simp only [value,Patch.map,mul_one]

lemma value_inj (m : ℕ) {f g : HSpace n → ℂ} {z : Vec n}
    (zn : z ≠ 0) (h : projPt z ∈ D.X ∩ D.U i)
    (e : F.value m f i z = F.value m g i z) : f (projPt z) = g (projPt z) :=
  mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (F.coord z zn h.1))
    (D.nz _ i _ ⟨⟨h.1,F.mem _ h.1⟩,h.2⟩)) e

lemma realize (P : Patch Y A) (m : ℕ) (sub : S ⊆ P.range) (sx : S ⊆ D.X)
    (cont : S ⊆ D.U i) (op : ∀ x ∈ S, S ∈ 𝓝[Y] x)
    (θ : A → ℂ) (dθ : ∀ u ∈ P.U, P.map u ∈ S → DifferentiableAt ℂ θ u) :
    ∃ f ∈ F.space m S, ∀ u ∈ P.U, P.map u ∈ S → F.value m f i (P.p u) = θ u := by
  let g (x) := θ (P.q x) / F.value m (fun _ => 1) i (P.p (P.q x))
  have e (u) (hu : u ∈ P.U) (hx : P.map u ∈ S) : F.value m g i (P.p u) = θ u := by
    have nz := F.value_ne m (fun _ => 1) i (P.p u) (P.nz _ hu) ⟨sx hx,cont hx⟩ one_ne_zero
    rw [F.weighted m g i P u]
    simp only [g,show P.q (P.map u) = u from P.left u hu,mul_div_cancel₀ _ nz]
  refine ⟨g,F.of_component P sub sx cont ?_,e⟩
  intro u hu hx
  have t : Tendsto P.map (𝓝 u) (𝓝[Y] (P.map u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont hu,Filter.mem_of_superset (P.op.mem_nhds hu) P.sub⟩
  apply (dθ u hu hx).congr_of_eventuallyEq
  filter_upwards [P.op.mem_nhds hu,t (op _ hx)] with w hw h
  exact e w hw h

lemma value_raise (m : ℕ) (L : Form n) (f : HSpace n → ℂ) (i : Fin r) (z : Vec n)
    (zn : z ≠ 0) (hx : projPt z ∈ D.X) :
    F.value (m+1) (fun x => F.factor (coeff L) x * f x) i z =
      L z * F.value m f i z := by
  have e := F.factor_eval (coeff L) z zn hx
  rw [coeff_sum] at e
  simp only [value,pow_succ]
  rw [← e]
  ring

lemma zero_iff {x} (hx : x ∈ D.X) (L : Form n) :
    F.factor (coeff L) x = 0 ↔ x ∈ hyper L := by
  obtain ⟨z,zn,rfl⟩ := D.representative x hx
  have e := F.factor_eval (coeff L) z zn hx
  rw [coeff_sum] at e
  rw [mem_hyper _ zn,← e,mul_eq_zero]
  simp only [F.coord z zn hx,or_false]


end Frame
end
end FlagCech

end

section

open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Interval
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]

omit [NormedSpace ℂ A] [FiniteDimensional ℂ A] in
lemma tube {x : A} {V : Set (A × ℂ)} (op : IsOpen V)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, (x,(t:ℂ)) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ closedBall x ε, ∀ t ∈ Icc (0:ℝ) 1, (y,(t:ℂ)) ∈ V := by
  let G (w : A × ℝ) := (w.1,(w.2:ℂ))
  have s : ({x} : Set A) ×ˢ Icc (0:ℝ) 1 ⊆ G ⁻¹' V := by
    rintro ⟨y,t⟩ ⟨(rfl : y = x),ht⟩
    exact hv t ht
  obtain ⟨a,b,oa,_,xa,ib,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (op.preimage (show Continuous G by unfold G;fun_prop)) s
  obtain ⟨ε,ep,hε⟩ := nhds_basis_closedBall.mem_iff.mp (oa.mem_nhds (xa (mem_singleton x)))
  exact ⟨ε,ep,fun y hy t ht => sub (show (y,t) ∈ a ×ˢ b from ⟨hε hy,ib ht⟩)⟩

/-- Holomorphic dependence of an integral over a real segment.
Only a neighbourhood of the particular segment is used. -/
lemma param_integral (F : A × ℂ → ℂ) (x : A)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ w in 𝓝 (x,(t:ℂ)), DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (fun y => ∫ t : ℝ in (0:ℝ)..1, F (y,(t:ℂ))) x := by
  let : ProperSpace A := FiniteDimensional.proper ℂ A
  let U := interior {z | DifferentiableAt ℂ F z}
  have d (z) (hz : z ∈ U) : DifferentiableAt ℂ F z := interior_subset (s:={z | DifferentiableAt ℂ F z}) hz
  have dp := ComplexLocal.fderiv_holomorphic (f := F) (show IsOpen U from isOpen_interior)
    (fun z hz => (d z hz).differentiableWithinAt)
  obtain ⟨ε,ep,sub⟩ := tube (V:=U) isOpen_interior
    (x:=x) (fun t ht => mem_interior_iff_mem_nhds.mpr (h t ht))
  let S := closedBall x ε
  let I := Icc (0:ℝ) 1
  let G (y : A) (t : ℝ) := F (y,(t:ℂ))
  let J (y : A) (t : ℝ) := (fderiv ℂ F (y,(t:ℂ))).comp (ContinuousLinearMap.inl ℂ A ℂ)
  have cg (y) (hy : y ∈ S) : IntervalIntegrable (G y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((d _ (sub y hy t ht)).continuousAt.comp (f:=fun s : ℝ => (y,(s:ℂ)))
      (continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have cj : ContinuousOn (fun w : A × ℝ => J w.1 w.2) (S ×ˢ I) := by
    intro w hw
    have k : ContinuousAt (fun t : A × ℝ => (t.1,(t.2:ℂ))) w := by fun_prop
    have dw := (dp _ (sub w.1 hw.1 w.2 hw.2)).differentiableAt
      (isOpen_interior.mem_nhds (sub w.1 hw.1 w.2 hw.2))
    exact ((dw.continuousAt.comp (f:=fun u : A × ℝ => (u.1,(u.2:ℂ))) k).clm_comp continuousAt_const).continuousWithinAt
  have ji : IntervalIntegrable (J x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact cj.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_closedBall_self ep.le,ht⟩)
  obtain ⟨C,c⟩ := ((isCompact_closedBall x ε).prod isCompact_Icc).exists_bound_of_continuousOn cj
  have sm : S ∈ 𝓝 x := closedBall_mem_nhds x ep
  refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜:=ℂ) (F:=G) (F':=J) (a:=0) (b:=1) (μ:=volume) (bound:=fun _ => C)
    sm ?_ (cg x (mem_of_mem_nhds sm)) ?_ ?_ intervalIntegrable_const ?_).differentiableAt
  · filter_upwards [sm] with y hy
    rw [uIoc_of_le zero_le_one]
    exact (cg y hy).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact ji.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall (fun t ht y hy => c (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩)
  · rw [uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun t ht y hy => ?_
    have der : HasFDerivAt (fun z : A => (z,(t:ℂ))) (ContinuousLinearMap.inl ℂ A ℂ) y :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact (d _ (sub y hy t (Ioc_subset_Icc_self ht))).hasFDerivAt.comp y der


def normal (f : ℂ × A → ℂ) (w : (ℂ × A) × ℂ) : ℂ :=
  fderiv ℂ f (w.2 * w.1.1, w.1.2) ((1:ℂ),0)

lemma normal_diff {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) {w : (ℂ × A) × ℂ} (hw : (w.2 * w.1.1, w.1.2) ∈ S) :
    DifferentiableAt ℂ (normal f) w := by
  let Φ (a : (ℂ × A) × ℂ) := (a.2 * a.1.1, a.1.2)
  have dΦ : DifferentiableAt ℂ Φ w := by unfold Φ;fun_prop
  have dg := ((ComplexLocal.fderiv_holomorphic op df _ hw).differentiableAt
    (op.mem_nhds hw)).comp (f:=Φ) w dΦ
  exact dg.clm_apply (differentiableAt_const _)

lemma normal_formula {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) {y : ℂ × A}
    (hy : ∀ t ∈ Icc (0:ℝ) 1, ((t:ℂ) * y.1,y.2) ∈ S) :
    y.1 * (∫ t : ℝ in (0:ℝ)..1, normal f (y,t)) = f y - f (0,y.2) := by
  let g (z : ℂ) := (z * y.1,y.2)
  let F (t : ℝ) := f (g t)
  let D (t : ℝ) := y.1 * normal f (y,t)
  have dr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have e : HasDerivAt g (y.1,0) (t:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (t:ℂ)).mul_const y.1).prodMk
        (hasDerivAt_const (t:ℂ) y.2))
    have v := ((df _ (hy _ ht)).differentiableAt (op.mem_nhds (hy _ ht))).hasFDerivAt
    have val : (y.1,(0:A)) = y.1 • ((1:ℂ),(0:A)) := by simp
    have a := v.comp_hasDerivAt (f:=g) (t:ℂ) e
    rw [val,map_smul,smul_eq_mul] at a
    exact a.comp_ofReal
  have ct : ContinuousOn D (Icc (0:ℝ) 1) := by
    intro t ht
    have d := normal_diff op df (w:=(y,(t:ℂ))) (hy t ht)
    have cc := d.continuousAt.comp (f:=fun t : ℝ => (y,(t:ℂ)))
      (continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt)
    exact (continuousAt_const.mul cc).continuousWithinAt
  have iv : IntervalIntegrable D volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one];exact ct)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F)
    (by rw [uIcc_of_le zero_le_one];exact dr) iv
  unfold D F g at e
  rw [intervalIntegral.integral_const_mul,Complex.ofReal_one,one_mul,
    Complex.ofReal_zero,zero_mul,Prod.mk.eta] at e
  exact e

/-- A holomorphic function vanishing on the first coordinate plane
can be divided on the whole open set, even if the fibres are disconnected. -/
theorem divide_axis {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) (van : ∀ x ∈ S, x.1 = 0 → f x = 0) :
    ∃ g : ℂ × A → ℂ, (∀ x ∈ S, DifferentiableAt ℂ g x) ∧
      ∀ x ∈ S, x.1 * g x = f x := by
  classical
  let G (x : ℂ × A) := ∫ t : ℝ in (0:ℝ)..1, normal f (x,t)
  let g (x : ℂ × A) := if x.1 = 0 then G x else f x / x.1
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases xz : x.1 = 0
    · let Φ (w : (ℂ × A) × ℂ) := (w.2*w.1.1,w.1.2)
      have cont : Continuous Φ := by unfold Φ;fun_prop
      have all (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : (x,(t:ℂ)) ∈ Φ ⁻¹' S := by
        change ((t:ℂ) * x.1,x.2) ∈ S
        rw [xz,mul_zero,← xz]
        exact hx
      have dG : DifferentiableAt ℂ G x := by
        apply param_integral
        intro t ht
        filter_upwards [(op.preimage cont).mem_nhds (all t ht)] with y hy
        exact normal_diff op df hy
      obtain ⟨δ,ne,sub⟩ := tube (op.preimage cont) all
      apply dG.congr_of_eventuallyEq
      filter_upwards [closedBall_mem_nhds x ne] with y hy
      unfold g
      split
      · rfl
      · rename_i hn
        have sf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ((t:ℂ)*y.1,y.2) ∈ S :=
          sub y hy t ht
        have fs : (0,y.2) ∈ S := by simpa using sf 0 (left_mem_Icc.mpr zero_le_one)
        have e := normal_formula op df sf
        rw [van _ fs rfl,sub_zero] at e
        exact (div_eq_iff hn).mpr (e.symm.trans (mul_comm _ _))
    · have dg := ((df x hx).differentiableAt (op.mem_nhds hx)).mul
        ((differentiableAt_fst (𝕜:=ℂ)).inv xz)
      apply dg.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually_ne xz] with w hw
      simp only [g,if_neg hw,div_eq_mul_inv,Pi.mul_apply,Pi.inv_apply]
  · intro x hx
    by_cases xz : x.1 = 0
    · rw [xz,zero_mul,van x hx xz]
    · simp only [g,if_neg xz,mul_div_cancel₀ _ xz]

omit [FiniteDimensional ℂ A] in
lemma cancel_axis {f : ℂ × A → ℂ} {S : Set (ℂ × A)} (op : IsOpen S)
    (df : DifferentiableOn ℂ f S) (van : ∀ x ∈ S, x.1 * f x = 0) :
    ∀ x ∈ S, f x = 0 := by
  intro x hx
  by_cases ne : x.1 = 0
  · have h := (hasFDerivAt_fst (𝕜:=ℂ) (p:=x)).mul
      ((df x hx).differentiableAt (op.mem_nhds hx)).hasFDerivAt
    have e := h.unique ((hasFDerivAt_const (𝕜:=ℂ) (0:ℂ) x).congr_of_eventuallyEq
      (show Prod.fst * f =ᶠ[𝓝 x] (fun _ => 0) from
        Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => van y hy)))
    have t := congrArg (fun T : (ℂ × A) →L[ℂ] ℂ => T (1,0)) e
    simpa [ne] using t
  · exact (mul_eq_zero.mp (van x hx)).resolve_left ne

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section

variable {n h d r : ℕ} {Y S T : Set (HSpace n)} {L : Form n}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {D : Bundle n d r} {i : Fin r}

def LocalOpen (Y S : Set (HSpace n)) := ∀ x ∈ S, S ∈ 𝓝[Y] x

namespace LocalOpen
lemma inter (hs : LocalOpen Y S) (ht : LocalOpen Y T) : LocalOpen Y (S ∩ T) :=
  fun x hx => inter_mem (hs x hx.1) (ht x hx.2)
lemma slice (hs : LocalOpen Y S) (T) : LocalOpen (Y ∩ T) (S ∩ T) :=
  fun x hx => inter_mem (nhdsWithin_mono _ inter_subset_left (hs x hx.1))
    (mem_of_superset self_mem_nhdsWithin inter_subset_right)
end LocalOpen

namespace Patch
variable (P : Patch Y A)

def domain (S : Set (HSpace n)) := P.U ∩ P.map ⁻¹' S

lemma open_domain (op : LocalOpen Y S) : IsOpen (P.domain S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have t : Tendsto P.map (𝓝 u) (𝓝[Y] (P.map u)) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.cont hu.1,Filter.mem_of_superset (P.op.mem_nhds hu.1) P.sub⟩
  exact inter_mem (P.op.mem_nhds hu.1) (t (op _ hu.2))
end Patch

namespace Frame
variable (F : Frame D)

/-- Exactness on one set. The last two statements apply on all
relatively open subsets for use on arbitrary overlaps. -/
structure Good (Y S : Set (HSpace n)) (L : Form n) : Prop where
  extend : ∀ m f, f ∈ F.space m (S ∩ hyper L) →
    ∃ g ∈ F.space m S, EqOn g f (S ∩ hyper L)
  divide : ∀ T ⊆ S, LocalOpen Y T → ∀ m f, f ∈ F.space (m+1) T →
    (∀ x ∈ T ∩ hyper L, f x = 0) →
    ∃ g ∈ F.space m T, ∀ x ∈ T, F.factor (coeff L) x * g x = f x
  cancel : ∀ T ⊆ S, LocalOpen Y T → ∀ m f, f ∈ F.space m T →
    (∀ x ∈ T, F.factor (coeff L) x * f x = 0) → ∀ x ∈ T, f x = 0

lemma good_away (sx : S ⊆ D.X) (sep : ∀ x ∈ S, x ∉ hyper L) : F.Good Y S L := by
  have ne (x) (hx : x ∈ S) : F.factor (coeff L) x ≠ 0 :=
    fun h => sep x hx ((F.zero_iff (sx hx) L).mp h)
  constructor
  · exact fun m f _ => ⟨0,Submodule.zero_mem _,fun _ h => (sep _ h.1 h.2).elim⟩
  · intro T ts _ m f hf _
    let g x := f x / F.factor (coeff L) x
    have mul (x) (hx : x ∈ T) : F.factor (coeff L) x * g x = f x :=
      mul_div_cancel₀ _ (ne _ (ts hx))
    refine ⟨g,?_,mul⟩
    intro i V p hp y hy hi
    have nz := (hp.2.2 y hy).1
    have yy := (hp.2.2 y hy).2
    have dn : L (p y) ≠ 0 := fun e => sep _ (ts yy) ((mem_hyper _ nz).mpr e)
    have d := L.differentiableAt.comp y ((hp.2.1 y hy).differentiableAt (hp.1.mem_nhds hy))
    apply ((hf i V p hp y hy hi).mul (d.inv dn)).congr_of_eventuallyEq
    filter_upwards [hp.1.mem_nhds hy] with w hw
    obtain ⟨pn,ww⟩ := hp.2.2 w hw
    have nn : L (p w) ≠ 0 := fun e => sep _ (ts ww) ((mem_hyper _ pn).mpr e)
    have lhs := F.value_raise m L g i (p w) pn (sx (ts ww))
    have e : F.value (m+1) f i (p w) = L (p w) * F.value m g i (p w) := by
      rw [← lhs]
      simp only [value,mul _ ww]
    change F.value m g i (p w) = F.value (m+1) f i (p w) * (L (p w))⁻¹
    rw [e,mul_comm (L (p w)),mul_assoc,mul_inv_cancel₀ nn,mul_one]
  · exact fun T ts _ _ _ _ van x hx => (mul_eq_zero.mp (van x hx)).resolve_left (ne x (ts hx))


lemma good_axis (P : Patch Y (ℂ × HChartSpace h)) (hd : h < d)
    (axis : ∀ w ∈ P.U, L (P.p w) = w.1)
    (sub : S ⊆ P.range) (sx : S ⊆ D.X) (si : S ⊆ D.U i)
    (op : LocalOpen Y S)
    (ret : ∀ w ∈ P.domain S, ((0:ℂ),w.2) ∈ P.domain S) : F.Good Y S L := by
  have hd' : Module.finrank ℂ (ℂ × HChartSpace h) ≤ d := by
    rw [Module.finrank_prod]
    simp [HChartSpace]
    omega
  have dh {T} (ts : T ⊆ S) (ot : LocalOpen Y T)
      {m f} (hf : f ∈ F.space m T) : DifferentiableOn ℂ (F.value m f i ∘ P.p) (P.domain T) :=
    fun w hw => (F.test_component hf P hd' hw.1 (ot _ hw.2) (si (ts hw.2))).differentiableWithinAt
  constructor
  · intro m f hf
    let Q := P.cut axis
    let θ := (F.value m f i ∘ Q.p) ∘ Prod.snd (α:=ℂ)
    have dθ (w) (hw : w ∈ P.U) (hy : P.map w ∈ S) : DifferentiableAt ℂ θ w := by
      obtain ⟨mem,sm⟩ := ret w ⟨hw,hy⟩
      have ty : Q.map w.2 ∈ S ∩ hyper L := ⟨sm,(Q.sub _ mem).2⟩
      have dr : Module.finrank ℂ (HChartSpace h) ≤ d := by
        simp [HChartSpace]
        omega
      exact (F.test_component hf Q dr mem ((op.slice _ ) _ ty) (si sm)).comp w
        differentiableAt_snd
    obtain ⟨g,hg,e⟩ := F.realize P m sub sx si op θ dθ
    refine ⟨g,hg,?_⟩
    rintro x hx
    obtain ⟨w,hw,rfl⟩ := sub hx.1
    have hz : w.1 = 0 := (axis w hw).symm.trans ((mem_hyper L (P.nz _ hw)).mp hx.2)
    apply F.value_inj m (P.nz _ hw) (i:=i) ⟨sx hx.1,si hx.1⟩
    rw [e w hw hx.1]
    change F.value m f i (P.p (0,w.2)) = F.value m f i (P.p w)
    rw [← hz]
  · intro T ts ot m f hf van
    obtain ⟨g,dg,eg⟩ := divide_axis (P.open_domain ot) (dh ts ot hf)
      (fun w hw z => by
        have h : P.map w ∈ hyper L :=
          (mem_hyper _ (P.nz _ hw.1)).mpr ((axis w hw.1).trans z)
        simp only [comp_apply,value,van (projPt (P.p w)) ⟨hw.2,h⟩,mul_zero])
    obtain ⟨u,hu,e⟩ := F.realize P m (ts.trans sub) (ts.trans sx) (ts.trans si) ot g
      (fun w hw h => dg w ⟨hw,h⟩)
    refine ⟨u,hu,?_⟩
    intro x hx
    obtain ⟨w,hw,rfl⟩ := sub (ts hx)
    apply F.value_inj (m+1) (f:=fun x => F.factor (coeff L) x * u x) (g:=f)
      (P.nz _ hw) (i:=i) ⟨sx (ts hx),si (ts hx)⟩
    rw [F.value_raise _ _ _ _ _ (P.nz _ hw) (sx (ts hx)),e w hw hx,axis w hw]
    exact eg w ⟨hw,hx⟩
  · intro T ts ot m f hf van
    have s := cancel_axis (P.open_domain ot) (dh ts ot hf) (fun w hw => by
      change w.1 * F.value m f i (P.p w) = 0
      rw [← axis w hw.1,← F.value_raise _ _ _ _ _ (P.nz _ hw.1) (sx (ts hw.2))]
      simp only [value,van (projPt (P.p w)) hw.2,mul_zero])
    intro x hx
    obtain ⟨w,hw,rfl⟩ := sub (ts hx)
    by_contra hn
    exact F.value_ne m f i (P.p w) (P.nz w hw) ⟨sx (ts hx),si (ts hx)⟩ hn (s w ⟨hw,hx⟩)

end Frame
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {Y S T : Set (HSpace n)} {L : Form n}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {D : Bundle n d r} {i : Fin r}

/-- A patch can be enlarged by a fixed factor while staying in one
trivialization. There is no requirement that the small set be a ball. -/
def Room (D : Bundle n d r) (Y : Set (HSpace n)) (h : ℕ) (S : Set (HSpace n)) :=
  S = ∅ ∨ ∃ (P : Patch Y (HChartSpace h)) (i : Fin r) (u : HChartSpace h)
    (ρ : ℝ), 0 < ρ ∧ closedBall u (8*ρ) ⊆ P.domain (D.U i) ∧ S ⊆ P.map '' ball u ρ

lemma Room.mono (hs : Room D Y h S) (sub : T ⊆ S) : Room D Y h T := by
  rcases hs with e | ⟨P,i,u,ρ,p,v,t⟩
  · exact Or.inl (eq_empty_of_subset_empty (sub.trans (le_of_eq e)))
  · exact Or.inr ⟨P,i,u,ρ,p,v,sub.trans t⟩

lemma room_near (F : Frame D) (H : Layer Y h) (sy : Y ⊆ D.X)
    {x} (hx : x ∈ Y) : ∃ U, U ∈ 𝓝[Y] x ∧ Room D Y h U := by
  obtain ⟨P,u,hu,rfl⟩ := H.chart x hx
  let i := F.i (P.map u)
  have hi : P.map u ∈ D.U i := F.mem _ (sy (P.sub _ hu))
  have nb : P.domain (D.U i) ∈ 𝓝 u :=
    inter_mem (P.op.mem_nhds hu) ((P.cont hu).preimage_mem_nhds ((D.op i).mem_nhds hi))
  obtain ⟨ε,ep,s⟩ := nhds_basis_closedBall.mem_iff.mp nb
  have pos : 0 < ε/8 := by positivity
  have bu : ball u (ε/8) ⊆ P.U :=
    fun v hv => (s (ball_subset_closedBall (ball_subset_ball (by linarith) hv))).1
  refine ⟨P.map '' ball u (ε/8),P.open_image isOpen_ball bu ⟨u,mem_ball_self pos,rfl⟩,
    Or.inr ⟨P,i,u,ε/8,pos,?_,Subset.rfl⟩⟩
  rwa [show 8*(ε/8) = ε by ring]

lemma relative_inside {x : HSpace n} (hx : x ∈ Y) (s : S ∈ 𝓝[Y] x) :
    ∃ U, x ∈ U ∧ U ⊆ Y ∧ LocalOpen Y U ∧ U ⊆ S := by
  obtain ⟨V,nv,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp s
  obtain ⟨O,ov,op,xo⟩ := _root_.mem_nhds_iff.mp nv
  exact ⟨O ∩ Y,⟨xo,hx⟩,inter_subset_right,fun _ h =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds h.1)) self_mem_nhdsWithin,
    fun _ h => sub ⟨ov h.1,h.2⟩⟩

/-- Thicken an arbitrary relatively open subset of the child. This
allows the choices on lower layers to be made first. -/
lemma thicken (P : Patch Y (ℂ × A)) (axis : ∀ w ∈ P.U, L (P.p w) = w.1)
    (sp : S ⊆ P.range) (op : LocalOpen Y S) (ts : T ⊆ S ∩ hyper L)
    (ot : LocalOpen (Y ∩ hyper L) T) :
    ∃ W, W ⊆ S ∧ LocalOpen Y W ∧ T = W ∩ hyper L ∧
      ∀ w ∈ P.domain W, ((0:ℂ),w.2) ∈ P.domain W := by
  let Q := P.cut axis
  let B := P.domain S ∩ Prod.snd ⁻¹' Q.domain T
  let W := P.map '' B
  have ob : IsOpen B :=
    (P.open_domain op).inter ((Q.open_domain ot).preimage continuous_snd)
  have bu : B ⊆ P.U := fun _ h => h.1.1
  have mem {w} (hw : w ∈ P.domain W) : w ∈ B := by
    obtain ⟨a,ha,e⟩ := hw.2
    have t := congrArg P.q e
    rw [show P.q (P.map a) = a from P.left _ (bu ha),
      show P.q (P.map w) = w from P.left _ hw.1] at t
    exact t ▸ ha
  have eq : T = W ∩ hyper L := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hu,rfl⟩ := sp (ts hx).1
      have z : w.1 = 0 := (axis w hu).symm.trans ((mem_hyper L (P.nz _ hu)).mp (ts hx).2)
      have e : ((0:ℂ),w.2) = w := Prod.ext z.symm rfl
      refine ⟨⟨w,⟨⟨hu,(ts hx).1⟩,?_⟩,rfl⟩,(ts hx).2⟩
      change ((0:ℂ),w.2) ∈ P.U ∧ P.map (0,w.2) ∈ T
      rw [e]
      exact ⟨hu,hx⟩
    · rintro ⟨⟨w,hw,rfl⟩,hl⟩
      have z : w.1 = 0 := (axis w (bu hw)).symm.trans ((mem_hyper L (P.nz _ (bu hw))).mp hl)
      have e : ((0:ℂ),w.2) = w := Prod.ext z.symm rfl
      have ty : P.map (0,w.2) ∈ T := hw.2.2
      rwa [e] at ty
  refine ⟨W,?_,fun _ h => P.open_image ob bu h,eq,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hw.1.2
  · intro w hw
    have ht : Q.map w.2 ∈ T := (mem hw).2.2
    rw [eq] at ht
    exact ⟨(mem hw).2.1,ht.1⟩

namespace Flag
variable (G : Flag D.X d) (F : Frame D)

structure Tower (t : ℕ) (W : ℕ → Set (HSpace n)) : Prop where
  sub : ∀ i ≤ t, W i ⊆ G.Y i
  op : ∀ i ≤ t, LocalOpen (G.Y i) (W i)
  room : ∀ i ≤ t, Room D (G.Y i) i (W i)
  point : (W 0).Subsingleton
  down : ∀ i < t, W i = W (i+1) ∩ hyper (G.L i)
  seq : ∀ i < t, F.Good (G.Y (i+1)) (W (i+1)) (G.L i)

lemma empty (t) : G.Tower F t (fun _ => ∅) :=
  ⟨fun _ _ => empty_subset _,fun _ _ _ h => h.elim,fun _ _ => Or.inl rfl,
    subsingleton_empty,fun _ _ => by simp,fun _ _ =>
      F.good_away (empty_subset _) (fun _ h => h.elim)⟩

lemma push {t} {W : ℕ → Set (HSpace n)} (H : G.Tower F t W)
    (sub : S ⊆ G.Y (t+1)) (op : LocalOpen (G.Y (t+1)) S)
    (rm : Room D (G.Y (t+1)) (t+1) S)
    (eq : W t = S ∩ hyper (G.L t)) (good : F.Good (G.Y (t+1)) S (G.L t)) :
    ∃ W', G.Tower F (t+1) W' ∧ W' (t+1) = S := by
  let W' i := if i = t+1 then S else W i
  have old (i) (hi : i ≤ t) : W' i = W i := if_neg (by omega)
  have top : W' (t+1) = S := if_pos rfl
  refine ⟨W',⟨?_,?_,?_,?_,?_,?_⟩,top⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|e
    · rw [top]
      exact sub
    · rw [old _ (by omega)]
      exact H.sub i (by omega)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|e
    · rw [top]
      exact op
    · rw [old _ (by omega)]
      exact H.op i (by omega)
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|e
    · rw [top]
      exact rm
    · rw [old _ (by omega)]
      exact H.room i (by omega)
  · rw [old _ (Nat.zero_le _)]
    exact H.point
  · intro i hi
    rw [old i (by omega)]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · rw [top,eq]
    · rw [old _ e]
      exact H.down i e
  · intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · rw [top]
      exact good
    · rw [old _ e]
      exact H.seq i e

lemma around (t) (ht : t ≤ d) (x) (hx : x ∈ G.Y t)
    (U : Set (HSpace n)) (hu : U ∈ 𝓝[G.Y t] x) :
    ∃ W, G.Tower F t W ∧ x ∈ W t ∧ W t ⊆ U := by
  induction t generalizing x U with
  | zero =>
    obtain ⟨P,hp⟩ := (G.layer _ ht).chart x hx
    obtain ⟨V,hv,rm⟩ := room_near F (G.layer _ ht) (G.ambient ht) hx
    have hp' : P.range.Subsingleton := by
      rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩
      rw [Subsingleton.elim u v]
    have op : LocalOpen (G.Y 0) {x} := by
      rintro _ rfl
      exact mem_of_superset (P.nbhd hp) (fun _ h => hp' h hp)
    refine ⟨fun _ => {x},⟨?_,?_,?_,subsingleton_singleton,?_,?_⟩,rfl,
      singleton_subset_iff.mpr (mem_of_mem_nhdsWithin hx hu)⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact singleton_subset_iff.mpr hx
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact op
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact rm.mono (singleton_subset_iff.mpr (mem_of_mem_nhdsWithin hx hv))
    · intro i hi
      omega
    · intro i hi
      omega
  | succ t ih =>
    obtain ⟨V,hv,rm⟩ := room_near F (G.layer _ ht) (G.ambient ht) hx
    have ix : x ∈ D.U (F.i x) := F.mem x (G.ambient ht hx)
    by_cases hit : x ∈ hyper (G.L t)
    · obtain ⟨P,px,axis⟩ := G.axis t ht x ⟨hx,hit⟩
      obtain ⟨S,xs,sy,os,ss⟩ := relative_inside hx (inter_mem (inter_mem hu hv)
        (inter_mem (P.nbhd px) (mem_nhdsWithin_of_mem_nhds ((D.op _).mem_nhds ix))))
      have sp : S ⊆ P.range := fun _ h => (ss h).2.1
      have si : S ⊆ D.U (F.i x) := fun _ h => (ss h).2.2
      have mem : x ∈ G.Y t := by rw [G.down t ht];exact ⟨hx,hit⟩
      have nb : S ∩ hyper (G.L t) ∈ 𝓝[G.Y t] x := by
        rw [G.down t ht]
        exact os.slice _ x ⟨xs,hit⟩
      obtain ⟨W,tw,xw,ws⟩ := ih (by omega) x mem _ nb
      have ow := tw.op t le_rfl
      rw [G.down t ht] at ow
      obtain ⟨T,ts,ot,eq,ret⟩ := thicken P axis sp os ws ow
      obtain ⟨W',tw',top⟩ := G.push F tw (ts.trans sy) ot
        (rm.mono (fun _ h => (ss (ts h)).1.2)) eq
        (F.good_axis P ht axis (ts.trans sp) (ts.trans (sy.trans (G.ambient ht)))
          (ts.trans si) ot ret)
      rw [eq] at xw
      exact ⟨W',tw',by rw [top];exact xw.1,by rw [top];exact fun _ h => (ss (ts h)).1.1⟩
    · obtain ⟨S,xs,sy,os,ss⟩ := relative_inside hx (inter_mem (inter_mem hu hv)
        (mem_nhdsWithin_of_mem_nhds ((hyper_closed (G.L t)).isOpen_compl.mem_nhds hit)))
      have sep : ∀ y ∈ S, y ∉ hyper (G.L t) := fun _ h => (ss h).2
      have eq : ∅ = S ∩ hyper (G.L t) :=
        (eq_empty_of_forall_notMem (fun y h => sep y h.1 h.2)).symm
      obtain ⟨W,tw,top⟩ := G.push F (G.empty F t) sy os (rm.mono (fun _ h => (ss h).1.2))
        eq (F.good_away (sy.trans (G.ambient ht)) sep)
      exact ⟨W,tw,by rw [top];exact xs,by rw [top];exact fun _ h => (ss h).1.1⟩

end Flag

end
end FlagCech

end

section

open Set Filter Function
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {D : Bundle n d r} {F : Frame D} {G : Flag D.X d}

namespace Flag
lemma descend {W} (T : G.Tower F d W) {i j} (e : i ≤ j) (hj : j ≤ d)
    {x} (hx : x ∈ G.Y i) (w : x ∈ W j) : x ∈ W i := by
  induction j, e using Nat.le_induction with
  | base => exact w
  | succ j h ih =>
    apply ih (by omega)
    rw [T.down j hj]
    have y := G.sub h (show j ≤ d by omega) hx
    rw [G.down j hj] at y
    exact ⟨w,y.2⟩

structure Atlas (G : Flag D.X d) (F : Frame D) (N : ℕ) where
  W : ℕ → Fin N → Set (HSpace n)
  tower : ∀ i, G.Tower F d (fun h => W h i)
  cov : ∀ h ≤ d, ∀ x ∈ G.Y h, ∃ i, x ∈ W h i

lemma finite_atlas (G : Flag D.X d) (F : Frame D) : ∃ N, Nonempty (G.Atlas F N) := by
  classical
  have all (x : ↥(G.Y d)) : ∃ W, G.Tower F d W ∧ x.val ∈ W d := by
    obtain ⟨W,tw,xt,_⟩ := G.around F d le_rfl x.val x.property univ univ_mem
    exact ⟨W,tw,xt⟩
  choose V tw hit using all
  obtain ⟨t,cover⟩ := compact_patches (G.layer d le_rfl).cpt (fun x => V x d)
    (fun x => (tw x).op d le_rfl _ (hit x))
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨_,⟨fun h i => V (e i).val h,fun i => tw (e i).val,?_⟩⟩
  intro h hh x hx
  obtain ⟨y,hy,mem⟩ := cover x (G.sub hh le_rfl hx)
  refine ⟨e.symm ⟨y,hy⟩,?_⟩
  rw [e.apply_symm_apply]
  exact descend (tw y) hh le_rfl hx mem

namespace Atlas
variable {N : ℕ} (E : G.Atlas F N)

lemma subset {h} (hh : h ≤ d) (i) : E.W h i ⊆ D.X :=
  ((E.tower i).sub h hh).trans (G.ambient hh)

lemma lower {h} (hh : h < d) (i) : E.W h i = E.W (h+1) i ∩ hyper (G.L h) :=
  (E.tower i).down h hh

def localFlag : F.LocalFlag (Fin N) where
  W := E.W
  L := fun h => coeff (G.L h)
  sub := fun _ hh i => E.subset hh i
  top := by
    intro x hx
    have xd : x ∈ G.Y d := by rw [G.top];exact hx
    obtain ⟨i,hi⟩ := E.cov d le_rfl x xd
    have op : E.W d i ∈ 𝓝[D.X] x := by
      have t : E.W d i ∈ 𝓝[G.Y d] x := (E.tower i).op _ le_rfl _ hi
      rw [G.top] at t
      exact t
    obtain ⟨V,nv,v⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp op
    obtain ⟨O,sub,o,xo⟩ := mem_nhds_iff.mp nv
    exact ⟨i,O,o,xo,fun y h => v ⟨sub h.2,h.1⟩⟩
  point := fun i => (E.tower i).point
  nl := by
    obtain ⟨x,h⟩ := (G.layer 0 (Nat.zero_le d)).ne
    obtain ⟨i,hi⟩ := E.cov 0 (Nat.zero_le d) x h
    exact ⟨i,x,hi⟩
  down := fun h hh i => by rw [E.lower hh i];exact inter_subset_left
  van := by
    intro h hh i x hx
    have sub := E.subset (le_of_lt hh) i hx
    rw [E.lower hh i] at hx
    exact (F.zero_iff sub _).mpr hx.2
  extend := by
    intro h hh m i
    rw [E.lower hh i]
    exact ((E.tower i).seq h hh).extend (m+1)
  divide := by
    intro h hh m i j f hf van
    apply ((E.tower i).seq h hh).divide _ inter_subset_left
      (((E.tower i).op (h+1) hh).inter ((E.tower j).op (h+1) hh)) m f hf
    intro x hx
    apply van
    rw [E.lower hh i,E.lower hh j]
    exact ⟨⟨hx.1.1,hx.2⟩,hx.1.2,hx.2⟩
  cancel := by
    intro h hh m i j k f hf van
    exact ((E.tower i).seq h hh).cancel _ (fun _ hx => hx.1.1)
      ((((E.tower i).op (h+1) hh).inter ((E.tower j).op (h+1) hh)).inter
        ((E.tower k).op (h+1) hh)) m f hf van
end Atlas
end Flag

/-- Only the finite-dimensionality of one fixed degree of Cech
cohomology remains. There is no uniform bound in the twist parameter. -/
def InitialFinite (F : Frame D) : Prop :=
  ∀ (j : ℕ) (Y : Set (HSpace n)), j ≤ d → Y ⊆ D.X → Layer Y j →
    ∀ (N : ℕ) (W : Fin N → Set (HSpace n)), (∀ i, W i ⊆ Y) →
      (∀ i, LocalOpen Y (W i)) → (∀ y ∈ Y, ∃ i, y ∈ W i) →
      (∀ i, Room D Y j (W i)) →
      FiniteDimensional ℂ (↥(B (F.space 0) W) ⧸ LinearMap.range (diff (F.restricts 0) W))

theorem reduce_H3
    (fin : ∀ (n d r : ℕ) (D : Bundle n d r), ∃ F : Frame D, InitialFinite F) :
    DenseProjection.Twisted := by
  apply Frame.to_target
  intro n k r D
  obtain ⟨F,hF⟩ := fin n (k+1) r D
  obtain ⟨G⟩ := Flag.exists_flag (layer_of_smooth D.smooth)
  obtain ⟨N,⟨E⟩⟩ := G.finite_atlas F
  refine ⟨F,N,E.localFlag,?_⟩
  intro h hh
  exact hF (h+1) _ hh (G.ambient hh) (G.layer _ hh) N (E.W (h+1))
    (fun i => (E.tower i).sub _ hh) (fun i => (E.tower i).op _ hh)
    (E.cov _ hh) (fun i => (E.tower i).room _ hh)

end
end FlagCech

end

section

open Set Filter Function MeasureTheory Metric Complex
open scoped Topology ContDiff Interval Real
noncomputable section
namespace RectSplit

def xy (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ)*I

@[simp] lemma xy_re (x y : ℝ) : (xy x y).re = x := by simp [xy]
@[simp] lemma xy_im (x y : ℝ) : (xy x y).im = y := by simp [xy]

def box (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d
def innerBox (a b c d : ℝ) : Set ℂ := Ioo a b ×ℂ Ioo c d

def border (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (xy x c)) - (∫ x : ℝ in a..b, f (xy x d)) +
    I * (∫ y : ℝ in c..d, f (xy b y)) - I * (∫ y : ℝ in c..d, f (xy a y))

variable {a b c d : ℝ} {z : ℂ}
lemma corner (w : ℂ) (hw : w.im < 0) : log (I*w) = log I + log w := by
  have wn : w ≠ 0 := by intro h;rw [h] at hw;exact lt_irrefl _ hw
  apply (log_mul_eq_add_log_iff I_ne_zero wn).mpr
  rw [arg_I]
  have t := arg_neg_iff.mpr hw
  have h := neg_pi_lt_arg w
  constructor <;> linarith [Real.pi_pos]

lemma log_edge {f : ℂ → ℂ} {v σ : ℂ}
    (hf : ∀ w, HasDerivAt f v w)
    (hs : ∀ t ∈ uIcc a b, 0 < (σ * f t).re) :
    v * (∫ t : ℝ in a..b, (f t)⁻¹) = log (σ * f b) - log (σ * f a) := by
  have sl (t : ℝ) (ht : t ∈ uIcc a b) : σ * f t ∈ slitPlane := Or.inl (hs t ht)
  have iv : IntervalIntegrable (fun t : ℝ => v * (f t)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have nz := right_ne_zero_of_mul (slitPlane_ne_zero (sl t ht))
    have ct := (hf (t:ℂ)).continuousAt.comp Complex.continuous_ofReal.continuousAt
    exact (continuousAt_const.mul (ct.inv₀ nz)).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log (σ * f s)) _ iv
  intro t ht
  have nz := left_ne_zero_of_mul (slitPlane_ne_zero (sl t ht))
  have h := (((hf (t:ℂ)).const_mul σ).clog (sl t ht)).comp_ofReal
  rw [mul_div_mul_left _ _ nz,div_eq_mul_inv] at h
  exact h

lemma horizontal (y : ℝ) (σ : ℂ)
    (hs : ∀ t ∈ uIcc a b, 0 < (σ * (xy t y - z)).re) :
    (∫ t : ℝ in a..b, (xy t y - z)⁻¹) =
      log (σ * (xy b y - z)) - log (σ * (xy a y - z)) := by
  have e := log_edge (a:=a) (b:=b) (σ:=σ) (f:=fun u => u + y*I - z) (v:=1)
    (fun w => ((hasDerivAt_id' w).add_const _).sub_const _) hs
  rw [one_mul] at e
  exact e

lemma vertical (x : ℝ) (σ : ℂ)
    (hs : ∀ t ∈ uIcc c d, 0 < (σ * (xy x t - z)).re) :
    I * (∫ t : ℝ in c..d, (xy x t - z)⁻¹) =
      log (σ * (xy x d - z)) - log (σ * (xy x c - z)) := by
  apply log_edge (a:=c) (b:=d) (σ:=σ) (f:=fun u => (x:ℂ) + u*I - z) (v:=I) _ hs
  intro w
  simpa only [one_mul] using ((((hasDerivAt_id' w).mul_const I).const_add (x:ℂ)).sub_const z)

lemma winding (hz : z ∈ innerBox a b c d) :
    border a b c d (fun w => (w-z)⁻¹) = 4 * log I := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  have bot := horizontal (a:=a) (b:=b) (z:=z) c I (by
    intro t _
    simp; linarith)
  have top := horizontal (a:=a) (b:=b) (z:=z) d (-I) (by
    intro t _
    simp; linarith)
  have lft := vertical (c:=c) (d:=d) (z:=z) a (-1) (by
    intro t _
    simp; linarith)
  have rgt := vertical (c:=c) (d:=d) (z:=z) b 1 (by
    intro t _
    simp; linarith)
  have h0 := corner (I * (xy a c-z)) (by simp; linarith)
  have h1 := corner (xy b c-z) (by simp; linarith)
  have h2 := corner (-I * (xy b d-z)) (by simp; linarith)
  have h3 := corner (-(xy a d-z)) (by simp; linarith)
  simp only [← mul_assoc,I_mul_I,one_mul,mul_neg,neg_mul,neg_neg] at h0 h2 h3 lft rgt top
  unfold border
  rw [bot,top,rgt,lft]
  linear_combination h0 + h1 + h2 + h3

lemma wind_ne : (4:ℂ) * log I ≠ 0 := by
  rw [log_I]
  exact mul_ne_zero (by norm_num) (mul_ne_zero
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (by norm_num)) I_ne_zero)

def kernel (f : ℂ → ℂ) (z w : ℂ) := f w * (w-z)⁻¹

lemma edge_difference {s t : ℝ} (p : ℝ → ℂ) (cp : Continuous p)
    (step : ∀ x ∈ uIcc s t, p x ∈ box a b c d ∧ p x ≠ z)
    {f : ℂ → ℂ} (cf : ContinuousOn f (box a b c d)) :
    (∫ x : ℝ in s..t, dslope f z (p x)) =
      (∫ x : ℝ in s..t, kernel f z (p x)) - f z * (∫ x : ℝ in s..t, (p x-z)⁻¹) := by
  have ci : ContinuousOn (fun x => (p x-z)⁻¹) (uIcc s t) :=
    (cp.continuousOn.sub continuousOn_const).inv₀
      (fun x hx => sub_ne_zero.mpr (step x hx).2)
  have i1 : IntervalIntegrable (fun x => kernel f z (p x)) volume s t :=
    ((cf.comp cp.continuousOn (fun x hx => (step x hx).1)).mul ci).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => f z * (p x-z)⁻¹) volume s t :=
    (continuousOn_const.mul ci).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub i1 i2]
  apply intervalIntegral.integral_congr
  intro x hx
  change dslope f z (p x) = kernel f z (p x) - f z * (p x - z)⁻¹
  rw [dslope_of_ne _ (step x hx).2,slope_def_field,kernel,div_eq_mul_inv,sub_mul]

lemma border_zero (ab : a ≤ b) (cd : c ≤ d)
    {f : ℂ → ℂ} (df : DifferentiableOn ℂ f (box a b c d)) :
    border a b c d f = 0 := by
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (xy a c) (xy b d)
    (by rwa [xy_re,xy_re,xy_im,xy_im,uIcc_of_le ab,uIcc_of_le cd])
  simp only [xy_re,xy_im,smul_eq_mul] at e
  exact e

lemma box_nhds (hz : z ∈ innerBox a b c d) : box a b c d ∈ 𝓝 z := by
  apply mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)
  exact fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

lemma edge_h (hz : z ∈ innerBox a b c d) {y} (hy : y = c ∨ y = d) :
    ∀ x ∈ uIcc a b, xy x y ∈ box a b c d ∧ xy x y ≠ z := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  rw [uIcc_of_le (ha.trans hb).le]
  intro x hx
  constructor
  · rw [box,mem_reProdIm,xy_re,xy_im]
    exact ⟨hx,by rcases hy with rfl|rfl <;> constructor <;> linarith⟩
  · intro e
    have t := congrArg im e
    rw [xy_im] at t
    rcases hy with h|h <;> linarith

lemma edge_v (hz : z ∈ innerBox a b c d) {x} (hx : x = a ∨ x = b) :
    ∀ y ∈ uIcc c d, xy x y ∈ box a b c d ∧ xy x y ≠ z := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := hz
  rw [uIcc_of_le (hc.trans hd).le]
  intro y hy
  constructor
  · rw [box,mem_reProdIm,xy_re,xy_im]
    exact ⟨by rcases hx with rfl|rfl <;> constructor <;> linarith,hy⟩
  · intro e
    have t := congrArg re e
    rw [xy_re] at t
    rcases hx with h|h <;> linarith

/-- Cauchy's formula on a rectangle, with normalization by four
quarter turns. The only complex integral theorem needed is Goursat. -/
lemma cauchy (hz : z ∈ innerBox a b c d) {f : ℂ → ℂ} (df : DifferentiableOn ℂ f (box a b c d)) :
    border a b c d (kernel f z) = (4*log I) * f z := by
  have t := border_zero (hz.1.1.trans hz.1.2).le (hz.2.1.trans hz.2.2).le
    ((Complex.differentiableOn_dslope (box_nhds hz)).mpr df)
  have w := winding hz
  unfold border at t w ⊢
  rw [edge_difference (fun x => xy x c) (by unfold xy;fun_prop) (edge_h hz (Or.inl rfl)) df.continuousOn,
    edge_difference (fun x => xy x d) (by unfold xy;fun_prop) (edge_h hz (Or.inr rfl)) df.continuousOn,
    edge_difference (xy b) (by unfold xy;fun_prop) (edge_v hz (Or.inr rfl)) df.continuousOn,
    edge_difference (xy a) (by unfold xy;fun_prop) (edge_v hz (Or.inl rfl)) df.continuousOn] at t
  linear_combination t + f z * w

end RectSplit
end

end

section

open Set Filter Function MeasureTheory Metric Complex
open scoped Topology ContDiff Interval Real
noncomputable section
namespace RectSplit
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {a b c d s m M : ℝ}

lemma segment_param {F : A × ℂ → ℂ} {x : A} (ab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ᶠ w in 𝓝 (x,(t:ℂ)), DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (fun y => ∫ t : ℝ in a..b, F (y,t)) x := by
  let G (w : A × ℂ) := (w.1,(↑(b-a):ℂ) * w.2 + ↑a)
  have d : DifferentiableAt ℂ (fun y => ∫ t : ℝ in (0:ℝ)..1, (F ∘ G) (y,t)) x := by
    apply FlagCech.param_integral
    intro t ht
    have u : (b-a)*t + a ∈ Icc a b := by
      constructor <;> nlinarith [ht.1,ht.2]
    have cg : ContinuousAt G (x,(t:ℂ)) := by unfold G;fun_prop
    have e := h _ u
    rw [Complex.ofReal_add,Complex.ofReal_mul] at e
    filter_upwards [cg.eventually e] with w hw
    exact hw.comp w (show DifferentiableAt ℂ G w by unfold G;fun_prop)
  apply (d.const_smul (↑(b-a):ℂ)).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  have p := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
    (fun t => F (y,(t:ℂ))) (b-a) a
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.real_smul] at p
  exact p.symm

def move (L : A →L[ℂ] ℂ) (e y : A) (z : ℂ) : A := y + (z - L y) • e
def C (L : A →L[ℂ] ℂ) (e : A) (g : A → ℂ) (p : ℂ → ℂ) (a b : ℝ) (y : A) :=
  ∫ t : ℝ in a..b, kernel (g ∘ move L e y) (L y) (p t)

variable {L : A →L[ℂ] ℂ} {e : A} {S : Set A} {g : A → ℂ} {y : A}

lemma piece (op : IsOpen S) (dg : DifferentiableOn ℂ g S)
    {p : ℂ → ℂ} (dp : Differentiable ℂ p) (ab : a ≤ b)
    (ok : ∀ t ∈ Icc a b, move L e y (p t) ∈ S ∧ p t ≠ L y) :
    DifferentiableAt ℂ (C L e g p a b) y := by
  let k (w : A × ℂ) := p w.2 - L w.1
  let f (w : A × ℂ) := move L e w.1 (p w.2)
  let F (w : A × ℂ) := g (f w) * (k w)⁻¹
  have dk : Differentiable ℂ k := by unfold k;fun_prop
  have df : Differentiable ℂ f := by unfold f move;fun_prop
  apply segment_param (F:=F) ab
  intro t ht
  have m : f (y,(t:ℂ)) ∈ S := (ok t ht).1
  have n : k (y,(t:ℂ)) ≠ 0 := sub_ne_zero.mpr (ok t ht).2
  filter_upwards [(df _).continuousAt.preimage_mem_nhds (op.mem_nhds m),
    (dk _).continuousAt.eventually_ne n] with w hw ne
  exact (((dg _ hw).differentiableAt (op.mem_nhds hw)).comp w (df w)).mul ((dk w).inv ne)

def minusPart (L : A →L[ℂ] ℂ) (e : A) (g : A → ℂ) (a b c d : ℝ) (y : A) :=
  (C L e g (fun w => w + c*I) a b y - C L e g (fun w => w + d*I) a b y +
    I * C L e g (fun w => ↑b + w*I) c d y) / (4*log I)
def plusPart (L : A →L[ℂ] ℂ) (e : A) (g : A → ℂ) (a c d : ℝ) (y : A) :=
  (I * C L e g (fun w => ↑a + w*I) c d y) / (4*log I)

lemma minus_diff (op : IsOpen S) (dg : DifferentiableOn ℂ g S) (ab : a ≤ b)
    (cd : c ≤ d) (ok : ∀ z ∈ box a b c d, move L e y z ∈ S)
    (le : (L y).re < b) (lo : c < (L y).im) (hi : (L y).im < d) :
    DifferentiableAt ℂ (minusPart L e g a b c d) y := by
  have bot := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => w + c*I) (by fun_prop) ab (by
      intro t ht
      change move L e y (xy t c) ∈ S ∧ xy t c ≠ L y
      refine ⟨ok _ ?_,fun eq => lo.ne ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨ht,left_mem_Icc.mpr cd⟩
      · exact (xy_im t c).symm.trans (congrArg im eq))
  have top := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => w + d*I) (by fun_prop) ab (by
      intro t ht
      change move L e y (xy t d) ∈ S ∧ xy t d ≠ L y
      refine ⟨ok _ ?_,fun eq => hi.ne' ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨ht,right_mem_Icc.mpr cd⟩
      · exact (xy_im t d).symm.trans (congrArg im eq))
  have rgt := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => ↑b + w*I) (by fun_prop) cd (by
      intro t ht
      change move L e y (xy b t) ∈ S ∧ xy b t ≠ L y
      refine ⟨ok _ ?_,fun eq => le.ne' ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨right_mem_Icc.mpr ab,ht⟩
      · exact (xy_re b t).symm.trans (congrArg re eq))
  unfold minusPart
  simp only [div_eq_mul_inv]
  exact ((bot.sub top).add (rgt.const_mul I)).mul_const (4*log I)⁻¹

lemma plus_diff (op : IsOpen S) (dg : DifferentiableOn ℂ g S) (ab : a ≤ b)
    (cd : c ≤ d) (ok : ∀ z ∈ box a b c d, move L e y z ∈ S)
    (ge : a < (L y).re) :
    DifferentiableAt ℂ (plusPart L e g a c d) y := by
  have lft := piece (L:=L) (e:=e) (y:=y) op dg
    (p:=fun w => ↑a + w*I) (by fun_prop) cd (by
      intro t ht
      change move L e y (xy a t) ∈ S ∧ xy a t ≠ L y
      refine ⟨ok _ ?_,fun eq => ge.ne ?_⟩
      · rw [box,mem_reProdIm,xy_re,xy_im]
        exact ⟨left_mem_Icc.mpr ab,ht⟩
      · exact (xy_re a t).symm.trans (congrArg re eq))
  unfold plusPart
  simp only [div_eq_mul_inv]
  exact (lft.const_mul I).mul_const (4*log I)⁻¹

omit [FiniteDimensional ℂ A] in
lemma decompose (dg : DifferentiableOn ℂ g S)
    (ok : ∀ z ∈ box a b c d, move L e y z ∈ S)
    (hz : L y ∈ innerBox a b c d) :
    minusPart L e g a b c d y - plusPart L e g a c d y = g y := by
  have d : DifferentiableOn ℂ (g ∘ move L e y) (box a b c d) :=
    dg.comp (show Differentiable ℂ (move L e y) by unfold move;fun_prop).differentiableOn ok
  have cauch := cauchy hz d
  have my : move L e y (L y) = y := by simp [move]
  rw [comp_apply,my] at cauch
  unfold minusPart plusPart
  rw [← sub_div]
  exact (div_eq_iff wind_ne).mpr (cauch.trans (mul_comm _ _))

lemma thicken_segment (mM : m ≤ M) {V : Set ℂ} (op : IsOpen V)
    (seg : ∀ t ∈ Icc m M, xy s t ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ box (s-δ) (s+δ) (m-δ) (M+δ) ⊆ V := by
  let f (w : ℝ × ℝ × ℝ) := xy (s+w.2.1) (w.1+w.2.2)
  have cf : Continuous f := by unfold f xy;fun_prop
  have sub : Icc m M ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ f ⁻¹' V := by
    rintro ⟨t,w⟩ ⟨ht,(rfl : w = 0)⟩
    simpa [f] using seg t ht
  obtain ⟨A,B,_,opB,ia,zb,inV⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (op.preimage cf) sub
  obtain ⟨δ,pos,bd⟩ := nhds_basis_closedBall.mem_iff.mp (opB.mem_nhds (zb (mem_singleton _)))
  refine ⟨δ,pos,?_⟩
  intro z hz
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hz
  let t := max m (min M z.im)
  have ht : t ∈ Icc m M := ⟨le_max_left _ _,max_le mM (min_le_left _ _)⟩
  have ty : |z.im-t| ≤ δ := by
    have ha : t ≤ z.im+δ := max_le (by linarith) ((min_le_right M z.im).trans (by linarith))
    have hb : z.im-δ ≤ t := (le_min (show z.im-δ ≤ M by linarith) (by linarith)).trans
      (le_max_right m (min M z.im))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have w : (z.re-s,z.im-t) ∈ B := by
    apply bd
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,ty⟩
  have y : f (t,z.re-s,z.im-t) ∈ V := inV
    (show (t,z.re-s,z.im-t) ∈ A ×ˢ B from ⟨ia ht,w⟩)
  simpa [f,xy] using y

/-- Split one additive jump across a real cut of a rectangular box.
The form L may also be a rotated coordinate. -/
theorem jump {K : Set A} (ck : IsCompact K) (mM : m ≤ M)
    (bounds : ∀ x ∈ K, (L x).im ∈ Icc m M)
    (op : IsOpen S) (dg : DifferentiableOn ℂ g S)
    (slice : ∀ x ∈ K, ∀ t ∈ Icc m M, move L e x (xy s t) ∈ S) :
    ∃ (U V : Set A) (f h : A → ℂ), IsOpen U ∧ IsOpen V ∧
      K ∩ {x | (L x).re ≤ s} ⊆ U ∧ K ∩ {x | s ≤ (L x).re} ⊆ V ∧
      U ∩ V ⊆ S ∧ DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ h V ∧
      ∀ x ∈ U ∩ V, f x - h x = g x := by
  let q (w : A × ℂ) := move L e w.1 w.2
  have cq : Continuous q := by unfold q move;fun_prop
  have ci : Continuous (xy s) := by unfold xy;fun_prop
  have all : K ×ˢ ((xy s) '' Icc m M) ⊆ q ⁻¹' S := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    obtain ⟨t,ht,rfl⟩ := hz
    exact slice x hx t ht
  obtain ⟨W,T,ow,ot,kw,it,qq⟩ := generalized_tube_lemma ck
    (isCompact_Icc.image ci) (op.preimage cq) all
  obtain ⟨δ,pos,rect⟩ := thicken_segment (s:=s) mM ot (fun t ht => it ⟨t,ht,rfl⟩)
  let a := s-δ
  let b := s+δ
  let c := m-δ
  let d := M+δ
  let Z := W ∩ {x | (L x).im ∈ Ioo c d}
  let U := Z ∩ {x | (L x).re < b}
  let V := Z ∩ {x | a < (L x).re}
  have ab : a < s := sub_lt_self _ pos
  have sb : s < b := lt_add_of_pos_right _ pos
  have cd : c ≤ d := by unfold c d; linarith
  have OZ : IsOpen Z := ow.inter (isOpen_Ioo.preimage (continuous_im.comp L.continuous))
  have reL := continuous_re.comp L.continuous
  have kz : K ⊆ Z := fun x hx =>
    ⟨kw hx,(sub_lt_self _ pos).trans_le (bounds x hx).1,
      (bounds x hx).2.trans_lt (lt_add_of_pos_right _ pos)⟩
  have ok (x) (hx : x ∈ Z) (z) (hz : z ∈ box a b c d) : move L e x z ∈ S :=
    qq (show (x,z) ∈ W ×ˢ T from ⟨hx.1,rect hz⟩)
  have both (x) (hx : x ∈ U ∩ V) : L x ∈ innerBox a b c d :=
    ⟨⟨hx.2.2,hx.1.2⟩,hx.1.1.2⟩
  refine ⟨U,V,minusPart L e g a b c d,plusPart L e g a c d,
    OZ.inter (isOpen_lt reL continuous_const),OZ.inter (isOpen_lt continuous_const reL),
    fun x h => ⟨kz h.1,lt_of_le_of_lt h.2 sb⟩,fun x h => ⟨kz h.1,lt_of_lt_of_le ab h.2⟩,
    ?_,?_,?_,fun x hx => decompose dg (ok x hx.1.1) (both x hx)⟩
  · intro x hx
    have t := ok x hx.1.1 (L x) (mem_of_mem_nhds (box_nhds (both x hx)))
    simpa [move] using t
  · intro x hx
    exact (minus_diff op dg (ab.trans sb).le cd (ok x hx.1) hx.2 hx.1.2.1
      hx.1.2.2).differentiableWithinAt
  · intro x hx
    exact (plus_diff op dg (ab.trans sb).le cd (ok x hx.1) hx.2).differentiableWithinAt

end RectSplit
end

end

section

open Set Filter Function Complex
open scoped Topology
open OMA.S_wp_hodge_conjecture
noncomputable section
namespace RectSplit

/-- Stability on some neighbourhood of the compact set. -/
def Stable {X : Type} [TopologicalSpace X] (P : Set X → Prop) :=
  ∀ K, P K → ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ S ⊆ V, P S

lemma coordinate {X : Type} [TopologicalSpace X] {P : Set X → Prop}
    (stable : Stable P) {K : Set X} (ck : IsCompact K)
    {R : X → ℝ} (cr : Continuous R) {a b : ℝ} (ab : a ≤ b)
    (bounds : ∀ x ∈ K, R x ∈ Icc a b)
    (base : ∀ t ∈ Icc a b, P (K ∩ {x | R x = t}))
    (step : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      P (K ∩ {x | R x ≤ u}) → P (K ∩ {x | R x ∈ Icc u v}) →
      P (K ∩ {x | R x ≤ v})) : P K := by
  have neighborhoods (t : Icc a b) : ∃ U : Set ℝ, IsOpen U ∧ t.val ∈ U ∧
      ∀ u v, Icc u v ⊆ U → P (K ∩ {x | R x ∈ Icc u v}) := by
    obtain ⟨V,op,sub,thick⟩ := stable _ (base _ t.property)
    let U := (R '' (K ∩ Vᶜ))ᶜ
    have o : IsOpen U := ((ck.inter_right op.isClosed_compl).image cr).isClosed.isOpen_compl
    refine ⟨U,o,?_,?_⟩
    · rintro ⟨x,hx,e⟩
      exact hx.2 (sub ⟨hx.1,e⟩)
    · intro u v h
      apply thick
      intro x hx
      by_contra n
      exact h hx.2 ⟨x,⟨hx.1,n⟩,rfl⟩
  choose V op mem good using neighborhoods
  obtain ⟨t,z,mono,⟨n,hn⟩,small⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (c:=fun t => Subtype.val ⁻¹' V t) ab (fun t => (op t).preimage continuous_subtype_val)
    (fun t _ => mem_iUnion.mpr ⟨t,mem t⟩)
  have all (m : ℕ) : P (K ∩ {x | R x ≤ (t m).val}) := by
    induction m with
    | zero =>
      rw [z]
      obtain ⟨U,_,sub,th⟩ := stable _ (base a (left_mem_Icc.mpr ab))
      exact th _ (fun x hx => sub ⟨hx.1,le_antisymm hx.2 (bounds _ hx.1).1⟩)
    | succ m ih =>
      obtain ⟨i,hi⟩ := small m
      apply step (t m) _ (t m).property.1 (mono (Nat.le_succ m)) (t (m+1)).property.2 ih
      apply good i
      intro t' h
      exact hi (show (⟨t',⟨(t m).property.1.trans h.1,h.2.trans (t (m+1)).property.2⟩⟩ :
        Icc a b) ∈ Icc (t m) (t (m+1)) from ⟨h.1,h.2⟩)
  have p := all n
  rw [hn n le_rfl,inter_eq_left.mpr (show K ⊆ {x | R x ≤ b} from fun x hx =>
    (bounds x hx).2)] at p
  exact p

abbrev Axis (h : ℕ) := Fin h × Bool
abbrev Corners (h : ℕ) := Axis h → ℝ
variable {h : ℕ}

def form (j : Axis h) : HChartSpace h →L[ℂ] ℂ :=
  let p : HChartSpace h →L[ℂ] ℂ := ContinuousLinearMap.proj j.1
  if j.2 then (-I : ℂ) • p else p

def dir (j : Axis h) : HChartSpace h := Pi.single j.1 (if j.2 then I else 1)

def realPart (x : HChartSpace h) (j : Axis h) := (form j x).re
def assemble (u : Corners h) (i : Fin h) := xy (u (i,false)) (u (i,true))

@[simp] lemma form_false (i : Fin h) (x : HChartSpace h) : form (i,false) x = x i := rfl
@[simp] lemma form_true (i : Fin h) (x : HChartSpace h) : form (i,true) x = -I * x i := rfl
@[simp] lemma real_false (i : Fin h) (x : HChartSpace h) : realPart x (i,false) = (x i).re := rfl
@[simp] lemma real_true (i : Fin h) (x : HChartSpace h) : realPart x (i,true) = (x i).im := by
  simp [realPart]

lemma assemble_real (x : HChartSpace h) : assemble (realPart x) = x := by
  funext i
  simp [assemble,xy]

lemma real_assemble (u : Corners h) : realPart (assemble u) = u := by
  funext j
  rcases j with ⟨i,_|_⟩ <;> simp [assemble]

def block (l u : Corners h) := {x : HChartSpace h | realPart x ∈ Icc l u}

lemma block_eq (l u : Corners h) : block l u = assemble '' Icc l u := by
  ext x
  constructor
  · exact fun hx => ⟨_,hx,assemble_real x⟩
  · rintro ⟨w,hw,rfl⟩
    unfold block
    simpa only [mem_ofPred,real_assemble] using hw

lemma compact_block (l u : Corners h) : IsCompact (block l u) := by
  rw [block_eq]
  apply isCompact_Icc.image
  exact continuous_pi (fun i => by unfold assemble xy;fun_prop)

def varied (u : Corners h) (j : Axis h) (t : ℝ) (k : Axis h) : ℝ :=
  if j = k then t else u k

lemma fix_one (l u : Corners h) (j : Axis h) {t : ℝ} (ht : t ∈ Icc (l j) (u j)) :
    block l u ∩ {x | realPart x j = t} = block (varied l j t) (varied u j t) := by
  ext x
  constructor
  · rintro ⟨hx,e⟩
    change realPart x j = t at e
    constructor
    · intro k
      by_cases w : j = k
      · subst k
        simp [varied,e]
      · simpa [varied,w] using hx.1 k
    · intro k
      by_cases w : j = k
      · subst k
        simp [varied,e]
      · simpa [varied,w] using hx.2 k
  · intro hx
    have e : realPart x j = t := by
      exact le_antisymm (by simpa [varied] using hx.2 j) (by simpa [varied] using hx.1 j)
    refine ⟨⟨?_,?_⟩,e⟩
    · intro k
      by_cases w : j = k
      · subst k
        rw [e]
        exact ht.1
      · simpa [varied,w] using hx.1 k
    · intro k
      by_cases w : j = k
      · subst k
        rw [e]
        exact ht.2
      · simpa [varied,w] using hx.2 k

def twin (j : Axis h) : Axis h := (j.1,!j.2)
lemma im_twin (x : HChartSpace h) (j : Axis h) :
    (form j x).im = if j.2 then -realPart x (twin j) else realPart x (twin j) := by
  rcases j with ⟨i,_|_⟩ <;> simp [twin]

lemma evaluate_dir (j : Axis h) : form j (dir j) = 1 := by
  rcases j with ⟨i,_|_⟩ <;> simp [dir]

lemma move_eq (j : Axis h) (x : HChartSpace h) (z : ℂ) :
    form j (move (form j) (dir j) x z) = z := by
  rw [move,map_add,map_smul,evaluate_dir,smul_eq_mul,mul_one]
  ring

lemma move_other {j k : Axis h} (jk : k ≠ j) (jt : k ≠ twin j)
    (x : HChartSpace h) (z : ℂ) :
    realPart (move (form j) (dir j) x z) k = realPart x k := by
  have n : k.1 ≠ j.1 := by
    intro e
    rcases j with ⟨i,b⟩
    rcases k with ⟨a,c⟩
    change a = i at e
    subst a
    cases b <;> cases c <;> simp [twin] at jk jt
  have ez : form k (dir j) = 0 := by
    rcases k with ⟨i,_|_⟩ <;> change i ≠ j.1 at n <;> simp [dir,Pi.single_eq_of_ne n]
  rw [realPart,move,map_add,map_smul,ez,smul_zero,add_zero]
  rfl

lemma face {l u : Corners h} (lu : l ≤ u) (j : Axis h) :
    ∃ m M, m ≤ M ∧ (∀ x ∈ block l u, (form j x).im ∈ Icc m M) ∧
      ∀ x ∈ block l u, ∀ s ∈ Icc (l j) (u j), ∀ t ∈ Icc m M,
        move (form j) (dir j) x (xy s t) ∈ block l u ∩ {y | realPart y j = s} := by
  let m := if j.2 then -u (twin j) else l (twin j)
  let M := if j.2 then -l (twin j) else u (twin j)
  have unit (x : HChartSpace h) :
      (form j x).im ∈ Icc m M ↔ realPart x (twin j) ∈ Icc (l (twin j)) (u (twin j)) := by
    rw [im_twin]
    unfold m M
    split <;> simp [and_comm]
  refine ⟨m,M,?_,fun x h => (unit x).mpr ⟨h.1 _,h.2 _⟩,?_⟩
  · unfold m M
    split
    · exact neg_le_neg (lu _)
    · exact lu _
  · intro x hx s hs t ht
    let y := move (form j) (dir j) x (xy s t)
    have own : realPart y j = s := by rw [realPart,show form j y = _ from move_eq _ _ _,xy_re]
    have all (k : Axis h) : realPart y k ∈ Icc (l k) (u k) := by
      by_cases h1 : k = j
      · rw [h1,own];exact hs
      by_cases h2 : k = twin j
      · rw [h2,← unit,show form j y = xy s t from move_eq _ _ _,xy_im];exact ht
      rw [show realPart y k = _ from move_other h1 h2 x (xy s t)]
      exact ⟨hx.1 _,hx.2 _⟩
    exact ⟨⟨fun k => (all k).1,fun k => (all k).2⟩,own⟩


def CanJoin (P : Set (HChartSpace h) → Prop) :=
  ∀ (K : Set (HChartSpace h)), IsCompact K → ∀ (L : HChartSpace h →L[ℂ] ℂ)
    (e : HChartSpace h) (s m M : ℝ), m ≤ M → (∀ x ∈ K, (L x).im ∈ Icc m M) →
    (∀ x ∈ K, ∀ t ∈ Icc m M, move L e x (xy s t) ∈ K ∩ {y | (L y).re = s}) →
    P (K ∩ {x | (L x).re ≤ s}) → P (K ∩ {x | s ≤ (L x).re}) → P K

lemma stable_mono {P : Set (HChartSpace h) → Prop} (st : Stable P)
    {K T : Set (HChartSpace h)} (pk : P K) (s : T ⊆ K) : P T := by
  obtain ⟨_,_,u,v⟩ := st K pk
  exact v _ (s.trans u)

theorem by_boxes {P : Set (HChartSpace h) → Prop} (st : Stable P) (join : CanJoin P)
    {l u : Corners h} (lu : l ≤ u) (pt : ∀ x ∈ block l u, P {x}) : P (block l u) := by
  suffices ∀ (J : Finset (Axis h)) (a b : Corners h), a ≤ b →
      (∀ j ∉ J, a j = b j) → (∀ x ∈ block a b, P {x}) → P (block a b) from
    this Finset.univ l u lu (fun j hj => (hj (Finset.mem_univ j)).elim) pt
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro a b h eq point
    have e : a = b := funext (fun j => eq j (Finset.notMem_empty _))
    subst b
    rw [block_eq,Icc_self,image_singleton] at point ⊢
    exact point _ rfl
  | @insert j J _ ih =>
    intro l u lu fixed point
    have c : Continuous (fun x : HChartSpace h => realPart x j) :=
      continuous_re.comp (form j).continuous
    apply coordinate st (compact_block _ _) c (lu j) (fun x hx => ⟨hx.1 _,hx.2 _⟩)
    · intro t ht
      rw [fix_one l u j ht]
      apply ih
      · intro k
        unfold varied
        split
        · exact le_rfl
        · exact lu k
      · intro k hk
        by_cases h : j = k
        · simp [varied,h]
        · simpa [varied,h] using fixed k (by simp [hk,Ne.symm h])
      · intro x hx
        rw [← fix_one l u j ht] at hx
        exact point x hx.1
    · intro a b la ab bu p q
      let K := block l u ∩ {x | realPart x j ≤ b}
      have ck : IsCompact K := (compact_block l u).inter_right (isClosed_le c continuous_const)
      obtain ⟨m,M,mM,bounds,faceOK⟩ := face lu j
      apply join K ck (form j) (dir j) a m M mM (fun x hx => bounds x hx.1)
      · intro x hx t ht
        obtain ⟨ok,e⟩ := faceOK x hx.1 a ⟨la,ab.trans bu⟩ t ht
        exact ⟨⟨ok,le_trans (le_of_eq e) ab⟩,e⟩
      · exact stable_mono st p (fun _ h => ⟨h.1.1,h.2⟩)
      · exact stable_mono st q (fun _ h => ⟨h.1.1,h.2,h.1.2⟩)

end RectSplit
end

end

section

open Set Filter Function
open scoped Topology
open OMA.S_wp_hodge_conjecture
noncomputable section
namespace RectSplit

variable {h : ℕ} {ι : Type} {V : ι → Set (HChartSpace h)}
  {c : ι → ι → HChartSpace h → ℂ}

structure JumpData (V : ι → Set (HChartSpace h)) (c : ι → ι → HChartSpace h → ℂ) : Prop where
  op : ∀ i, IsOpen (V i)
  diff : ∀ i j x, x ∈ V i ∩ V j → DifferentiableAt ℂ (c i j) x
  coc : ∀ i j k x, x ∈ V i ∩ V j ∩ V k → c i j x + c j k x = c i k x

structure Solves (V : ι → Set (HChartSpace h)) (c : ι → ι → HChartSpace h → ℂ)
    (U : Set (HChartSpace h)) (p : ι → HChartSpace h → ℂ) : Prop where
  op : IsOpen U
  cov : ∀ x ∈ U, ∃ i, x ∈ V i
  diff : ∀ i x, x ∈ U ∩ V i → DifferentiableAt ℂ (p i) x
  eq : ∀ i j x, x ∈ U ∩ V i ∩ V j → p j x - p i x = c i j x

def Solvable (V : ι → Set (HChartSpace h)) (c : ι → ι → HChartSpace h → ℂ)
    (K : Set (HChartSpace h)) :=
  ∃ U p, K ⊆ U ∧ Solves V c U p

lemma solvable_stable : Stable (Solvable V c) := by
  rintro K ⟨U,p,s,g⟩
  exact ⟨U,g.op,s,fun T t => ⟨U,p,t,g⟩⟩

lemma on_one (D : JumpData V c) {x} {i} (hx : x ∈ V i) : Solvable V c {x} := by
  refine ⟨V i,c i,singleton_subset_iff.mpr hx,D.op _,fun _ t => ⟨i,t⟩,D.diff i,?_⟩
  intro j k y hy
  exact sub_eq_of_eq_add' (D.coc i j k y hy).symm

variable {U W : Set (HChartSpace h)} {p q : ι → HChartSpace h → ℂ}

lemma difference (D : JumpData V c) (su : Solves V c U p) (sw : Solves V c W q) :
    ∃ g, DifferentiableOn ℂ g (U ∩ W) ∧
      ∀ x ∈ U ∩ W, ∀ i, x ∈ V i → g x = p i x - q i x := by
  classical
  let g (x) := if t : x ∈ U ∩ W then
    p (su.cov x t.1).choose x - q (su.cov x t.1).choose x else 0
  have e (x) (hx : x ∈ U ∩ W) (i) (hi : x ∈ V i) : g x = p i x - q i x := by
    rw [show g x = _ from dif_pos hx]
    let j := (su.cov x hx.1).choose
    have hj : x ∈ V j := (su.cov x hx.1).choose_spec
    have a := su.eq i j x ⟨⟨hx.1,hi⟩,hj⟩
    have b := sw.eq i j x ⟨⟨hx.2,hi⟩,hj⟩
    change p j x - q j x = p i x - q i x
    linear_combination a - b
  refine ⟨g,?_,e⟩
  intro x hx
  obtain ⟨i,hi⟩ := su.cov x hx.1
  apply DifferentiableAt.differentiableWithinAt
  apply ((su.diff i x ⟨hx.1,hi⟩).sub (sw.diff i x ⟨hx.2,hi⟩)).congr_of_eventuallyEq
  filter_upwards [(su.op.inter sw.op).mem_nhds hx,(D.op i).mem_nhds hi] with y hy h
  exact e y hy i h

lemma shift {A : Set (HChartSpace h)} (su : Solves V c U p)
    {f} (a : IsOpen A) (df : DifferentiableOn ℂ f A) :
    Solves V c (U ∩ A) (fun i x => p i x - f x) := by
  refine ⟨su.op.inter a,fun x h => su.cov x h.1,?_,?_⟩
  · intro i x hx
    exact (su.diff i x ⟨hx.1.1,hx.2⟩).sub ((df x hx.1.2).differentiableAt (a.mem_nhds hx.1.2))
  · intro i j x hx
    rw [sub_sub_sub_cancel_right]
    exact su.eq i j x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩

lemma combine (D : JumpData V c) (su : Solves V c U p) (sw : Solves V c W q)
    (agree : ∀ x ∈ U ∩ W, ∀ i, x ∈ V i → p i x = q i x) :
    ∃ r, Solves V c (U ∪ W) r := by
  classical
  let r i x := if x ∈ U then p i x else q i x
  have eu (i) (x) (hx : x ∈ U) : r i x = p i x := if_pos hx
  have ew (i) (x) (hx : x ∈ W) (hi : x ∈ V i) : r i x = q i x := by
    by_cases h : x ∈ U
    · exact (eu i x h).trans (agree x ⟨h,hx⟩ i hi)
    · exact if_neg h
  refine ⟨r,su.op.union sw.op,fun x h => h.elim (su.cov x) (sw.cov x),?_,?_⟩
  · rintro i x ⟨hu|hw,hi⟩
    · apply (su.diff i x ⟨hu,hi⟩).congr_of_eventuallyEq
      filter_upwards [su.op.mem_nhds hu] with y hy
      exact eu i y hy
    · apply (sw.diff i x ⟨hw,hi⟩).congr_of_eventuallyEq
      filter_upwards [sw.op.mem_nhds hw,(D.op i).mem_nhds hi] with y hy hh
      exact ew i y hy hh
  · rintro i j x ⟨⟨hu|hw,hi⟩,hj⟩
    · rw [eu _ _ hu,eu _ _ hu]
      exact su.eq i j x ⟨⟨hu,hi⟩,hj⟩
    · rw [ew _ _ hw hj,ew _ _ hw hi]
      exact sw.eq i j x ⟨⟨hw,hi⟩,hj⟩

lemma can_join (D : JumpData V c) : CanJoin (Solvable V c) := by
  rintro K ck L e s m M mM bound good ⟨U,p,ku,su⟩ ⟨W,q,kw,sw⟩
  obtain ⟨g,dg,same⟩ := difference D su sw
  have step (x) (hx : x ∈ K) (t) (ht : t ∈ Icc m M) : move L e x (xy s t) ∈ U ∩ W := by
    obtain ⟨k,h⟩ := good x hx t ht
    exact ⟨ku ⟨k,le_of_eq h⟩,kw ⟨k,ge_of_eq h⟩⟩
  obtain ⟨A,B,f,v,oa,ob,ka,kb,_,df,dv,jump⟩ :=
    RectSplit.jump ck mM bound (su.op.inter sw.op) dg step
  have eq (x) (hx : x ∈ (U ∩ A) ∩ (W ∩ B)) (i) (hi : x ∈ V i) :
      p i x - f x = q i x - v x := by
    have s := same x ⟨hx.1.1,hx.2.1⟩ i hi
    have j := jump x ⟨hx.1.2,hx.2.2⟩
    linear_combination -s - j
  obtain ⟨r,hr⟩ := combine D (shift su oa df) (shift sw ob dv) eq
  refine ⟨_,r,?_,hr⟩
  intro x hx
  rcases le_total (L x).re s with h|h
  · exact Or.inl ⟨ku ⟨hx,h⟩,ka ⟨hx,h⟩⟩
  · exact Or.inr ⟨kw ⟨hx,h⟩,kb ⟨hx,h⟩⟩

theorem additive (D : JumpData V c) {l u : Corners h} (lu : l ≤ u)
    (cover : ∀ x ∈ block l u, ∃ i, x ∈ V i) : Solvable V c (block l u) := by
  apply by_boxes solvable_stable (can_join D) lu
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact on_one D hi

open Metric Complex in
theorem additive_ball (D : JumpData V c) {x : HChartSpace h} {ρ : ℝ} (hp : 0 < ρ)
    (cover : ∀ y ∈ closedBall x (2*ρ), ∃ i, y ∈ V i) :
    Solvable V c (closedBall x ρ) := by
  let l j := realPart x j - ρ
  let u j := realPart x j + ρ
  have m : l ≤ u := fun j => by unfold l u;linarith
  have big : block l u ⊆ closedBall x (2*ρ) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have v (j : Axis h) : |realPart y j - realPart x j| ≤ ρ := by
      have a := hy.1 j
      have b := hy.2 j
      unfold l at a
      unfold u at b
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have vr := v (i,false)
    have vi := v (i,true)
    simp only [real_false,real_true] at vr vi
    rw [Pi.sub_apply]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re,sub_im]
    linarith
  apply stable_mono solvable_stable (additive D m (fun y hy => cover y (big hy)))
  intro y hy
  rw [mem_closedBall,dist_eq_norm] at hy
  have v (j : Axis h) : |realPart y j - realPart x j| ≤ ρ := by
    rcases j with ⟨i,_|_⟩
    · exact (abs_re_le_norm ((y-x) i)).trans ((norm_le_pi_norm (y-x) i).trans hy)
    · rw [real_true,real_true]
      exact (abs_im_le_norm ((y-x) i)).trans ((norm_le_pi_norm (y-x) i).trans hy)
  exact ⟨fun j => by unfold l;linarith [(abs_le.mp (v j)).1],
    fun j => by unfold u;linarith [(abs_le.mp (v j)).2]⟩

end RectSplit
end

end

section

open Set Filter Function Metric
open scoped Topology
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n h d r : ℕ} {D : Bundle n d r} {Y : Set (HSpace n)} {ι : Type}
  {U : ι → Set (HSpace n)} {i : Fin r}

structure Cover (Y : Set (HSpace n)) (U : ι → Set (HSpace n)) : Prop where
  sub : ∀ j, U j ⊆ Y
  op : ∀ j, LocalOpen Y (U j)
  cov : ∀ y ∈ Y, ∃ j, y ∈ U j

def Trivializes (O : LocalSpace (HSpace n)) (U : ι → Set (HSpace n))
    (T : Set (HSpace n)) :=
  ∀ c : B O U, ∃ p : ι → HSpace n → ℂ, (∀ i, p i ∈ O (T ∩ U i)) ∧
    ∀ i j x, x ∈ T ∩ U i ∩ U j → p j x - p i x = c.val i j x

structure Easy (O : LocalSpace (HSpace n)) (Y S : Set (HSpace n))
    (U : ι → Set (HSpace n)) (V T : Set (HSpace n)) : Prop where
  small : closure S ⊆ V
  large : closure V ⊆ T
  sub : T ⊆ Y
  op : LocalOpen Y V
  op' : LocalOpen Y T
  solve : Trivializes O U T

namespace Frame
variable (F : Frame D)

lemma datum (P : Patch Y (HChartSpace h)) (hd : h ≤ d)
    (cov : Cover Y U) (i : Fin r) (c : B (F.space 0) U) :
    RectSplit.JumpData (fun j => P.domain (U j ∩ D.U i))
      (fun j k => F.value 0 (c.val j k) i ∘ P.p) := by
  constructor
  · exact fun j => P.open_domain ((cov.op j).inter (fun _ hx =>
      mem_nhdsWithin_of_mem_nhds ((D.op i).mem_nhds hx)))
  · intro j k y hy
    exact F.test_component (c.property.1 j k) P (by simpa [HChartSpace] using hd)
      hy.1.1 (((cov.op j).inter (cov.op k)) _ ⟨hy.1.2.1,hy.2.2.1⟩) hy.1.2.2
  · intro j k l y hy
    have e := c.property.2.2 j k l (projPt (P.p y))
      ⟨⟨hy.1.1.2.1,hy.1.2.2.1⟩,hy.2.2.1⟩
    simp only [comp_apply,value,← mul_add,e]

lemma ball_split (P : Patch Y (HChartSpace h)) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (cov : Cover Y U) {u : HChartSpace h} {ρ : ℝ} (pos : 0 < ρ)
    (sub : closedBall u (2*ρ) ⊆ P.domain (D.U i)) :
    Trivializes (F.space 0) U (P.map '' ball u ρ) := by
  intro c
  let V (j) := P.domain (U j ∩ D.U i)
  have cover (y) (hy : y ∈ closedBall u (2*ρ)) : ∃ j, y ∈ V j := by
    obtain ⟨j,hj⟩ := cov.cov _ (P.sub y (sub hy).1)
    exact ⟨j,(sub hy).1,hj,(sub hy).2⟩
  obtain ⟨W,p,s,sol⟩ := RectSplit.additive_ball (F.datum P hd cov i c) pos cover
  let T := P.map '' ball u ρ
  have b : ball u ρ ⊆ P.domain (D.U i) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans sub
  have bu : ball u ρ ⊆ P.U := fun _ h => (b h).1
  have op : LocalOpen Y T := fun _ hy => P.open_image isOpen_ball bu hy
  have ti : T ⊆ D.U i := by
    rintro _ ⟨y,hy,rfl⟩
    exact (b hy).2
  have tp : T ⊆ P.range := image_mono bu
  have pre (w) (hw : w ∈ P.U) (ht : P.map w ∈ T) : w ∈ W := by
    obtain ⟨y,hy,eq⟩ := ht
    have yv : y = w := (P.left _ (bu hy)).symm.trans ((congrArg P.q eq).trans (P.left _ hw))
    exact s (ball_subset_closedBall (yv ▸ hy))
  have real (j) : ∃ g ∈ F.space 0 (T ∩ U j), ∀ y ∈ P.U, P.map y ∈ T ∩ U j →
      F.value 0 g i (P.p y) = p j y := by
    apply F.realize P 0 (fun _ h => tp h.1) (fun _ h => sy (cov.sub _ h.2))
      (fun _ h => ti h.1) (op.inter (cov.op j))
    intro y hy h
    exact sol.diff j y ⟨pre y hy h.1,hy,h.2,ti h.1⟩
  choose g hg e using real
  refine ⟨g,hg,?_⟩
  intro j k x hx
  obtain ⟨w,hw,rfl⟩ := tp hx.1.1
  apply F.value_inj 0 (f:=g k - g j) (g:=c.val j k) (P.nz _ hw) (i:=i)
    ⟨sy (P.sub _ hw),ti hx.1.1⟩
  have subval : F.value 0 (g k - g j) i (P.p w) =
      F.value 0 (g k) i (P.p w) - F.value 0 (g j) i (P.p w) := by
    simp only [value,Pi.sub_apply,mul_sub]
  rw [subval,e k w hw ⟨hx.1.1,hx.2⟩,e j w hw hx.1]
  exact sol.eq j k w ⟨⟨pre w hw hx.1.1,hw,hx.1.2,ti hx.1.1⟩,hw,hx.2,ti hx.1.1⟩

lemma room_split (hd : h ≤ d) (sy : Y ⊆ D.X) (cov : Cover Y U)
    {S} (room : Room D Y h S) :
    ∃ V T, Easy (F.space 0) Y S U V T := by
  rcases room with rfl|⟨P,i,u,ρ,pos,sub,small⟩
  · refine ⟨∅,∅,by simp,by simp,empty_subset _,fun _ h => h.elim,fun _ h => h.elim,?_⟩
    intro c
    exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun _ _ _ h => h.1.1.elim⟩
  have p (a : ℝ) (h : a ≤ 8*ρ) : closedBall u a ⊆ P.U :=
    fun _ k => (sub (closedBall_subset_closedBall h k)).1
  have cl (a b) (ab : a < b) (bh : b ≤ 8*ρ) :
      closure (P.map '' ball u a) ⊆ P.map '' ball u b := by
    let : ProperSpace (HChartSpace h) := FiniteDimensional.proper ℂ _
    have ct : ContinuousOn P.map (closedBall u a) :=
      fun x hx => (P.cont (p a (ab.le.trans bh) hx)).continuousWithinAt
    have first : closure (P.map '' ball u a) ⊆ P.map '' closedBall u a :=
      closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall u a).image_of_continuousOn ct).isClosed
    exact first.trans (image_mono (closedBall_subset_ball ab))
  have op (a) (ha : a ≤ 8*ρ) : LocalOpen Y (P.map '' ball u a) :=
    fun _ h => P.open_image isOpen_ball (ball_subset_closedBall.trans (p a ha)) h
  refine ⟨P.map '' ball u (2*ρ),P.map '' ball u (4*ρ),
    (closure_mono small).trans (cl _ _ (by linarith) (by linarith)),cl _ _ (by linarith)
      (by linarith),?_,op _ (by linarith),op _ (by linarith),
    F.ball_split P hd sy cov (by positivity) (i:=i) ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact P.sub _ (p _ (by linarith) (ball_subset_closedBall hx))
  · exact (closedBall_subset_closedBall (by linarith)).trans sub

theorem covers_split (hd : h ≤ d) (sy : Y ⊆ D.X) (cov : Cover Y U)
    (rm : ∀ i, Room D Y h (U i)) :
    ∃ V T : ι → Set (HSpace n), ∀ i, Easy (F.space 0) Y (U i) U (V i) (T i) := by
  choose V T e using fun i => F.room_split hd sy cov (rm i)
  exact ⟨V,T,e⟩

end Frame
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {Y S K : Set (HSpace n)}
  {ι : Type}

lemma finite_bound [Finite ι] (P : ι → ℝ → Prop) (up : ∀ i a b, a ≤ b → P i a → P i b)
    (each : ∀ i, ∃ a, P i a) : ∃ C > 0, ∀ i, P i C := by
  choose a e using each
  obtain ⟨C,b⟩ := (finite_range a).bddAbove
  exact ⟨max 1 C,lt_max_of_lt_left one_pos,
    fun i => up i (a i) _ ((b (mem_range_self i)).trans (le_max_right _ _)) (e i)⟩

namespace Frame
variable (F : Frame D)

def scalar (i : Fin r) (x : HSpace n) (s : ℂ) := D.g (F.i x) i x * s
lemma simplify (f : HSpace n → ℂ) (i : Fin r) (v : Vec n) :
    F.value 0 f i v = F.scalar i (projPt v) (f (projPt v)) := by
  simp [value,scalar]

def Tame (F : Frame D) :=
  ∀ i K, IsCompact K → K ⊆ D.X ∩ D.U i →
    ∃ C > 0, ∀ x ∈ K, ∀ s, ‖F.scalar i x s‖ ≤ C*‖s‖ ∧ ‖s‖ ≤ C*‖F.scalar i x s‖

lemma reverse (i : Fin r) (x : HSpace n) (hx : x ∈ D.X ∩ D.U i) (s : ℂ) :
    D.g i (F.i x) x * F.scalar i x s = s := by
  have coh := D.coc i (F.i x) i x ⟨⟨hx,F.mem _ hx.1⟩,hx.2⟩
  have u : D.g i i x = 1 := mul_left_cancel₀ (D.nz i i x ⟨hx,hx.2⟩)
    ((D.coc i i i x ⟨⟨hx,hx.2⟩,hx.2⟩).trans (mul_one _).symm)
  rw [scalar,← mul_assoc,coh,u,one_mul]

lemma tame_exists (D : Bundle n d r) : ∃ F : Frame D, F.Tame := by
  classical
  obtain ⟨F⟩ := D.exists_frame
  obtain ⟨V,cov,cl,sub⟩ := exists_subset_iUnion_closed_subset
    (projective_compact D.smooth.1).isClosed D.op (fun _ _ => toFinite _) D.cov
  have lab (x) : ∃ i, x ∈ D.X → x ∈ V i := by
    by_cases t : x ∈ D.X
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (cov t)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨F.i x,fun h => (t h).elim⟩
  choose b hb using lab
  let G : Frame D := ⟨b,F.b,fun x hx => sub _ (hb x hx),F.coord⟩
  refine ⟨G,?_⟩
  intro i K ck q
  let P (j : Fin r) (C : ℝ) := ∀ x ∈ K ∩ V j, ‖D.g j i x‖ ≤ C ∧ ‖D.g i j x‖ ≤ C
  have each (j) : ∃ C, P j C := by
    have c := ck.inter_right (cl j)
    obtain ⟨a,ha⟩ := c.exists_bound_of_continuousOn ((D.cont j i).mono
      (fun x hx => ⟨⟨(q hx.1).1,sub _ hx.2⟩,(q hx.1).2⟩))
    obtain ⟨b,hb⟩ := c.exists_bound_of_continuousOn ((D.cont i j).mono
      (fun x hx => ⟨q hx.1,sub _ hx.2⟩))
    exact ⟨max a b,fun x hx => ⟨(ha x hx).trans (le_max_left _ _),(hb x hx).trans (le_max_right _ _)⟩⟩
  obtain ⟨C,pos,bd⟩ := finite_bound P (fun j a b le h x hx =>
    ⟨(h x hx).1.trans le,(h x hx).2.trans le⟩) each
  refine ⟨C,pos,?_⟩
  intro x hx s
  have t := bd (G.i x) x ⟨hx,hb x (q hx).1⟩
  constructor
  · rw [scalar,norm_mul]
    exact mul_le_mul_of_nonneg_right t.1 (norm_nonneg _)
  · calc
      ‖s‖ = ‖D.g i (G.i x) x * G.scalar i x s‖ := congrArg norm (G.reverse i x (q hx) s).symm
      _ ≤ _ := by rw [norm_mul];exact mul_le_mul_of_nonneg_right t.2 (norm_nonneg _)

variable {F : Frame D}

lemma scalar_sub (i : Fin r) (x) (s t : ℂ) :
    F.scalar i x (s-t) = F.scalar i x s - F.scalar i x t := mul_sub _ _ _

lemma uniform_closed (tame : F.Tame) (sx : S ⊆ D.X)
    {f : ℕ → HSpace n → ℂ} {g} (hf : ∀ n, f n ∈ F.space 0 S)
    (lim : TendstoUniformlyOn f g atTop S) : g ∈ F.space 0 S := by
  intro i V p hp y hy hi
  let q (w) := projPt (p w)
  have dp (w) (hw : w ∈ V) : ContinuousAt q w :=
    (continuousAt_projPt (hp.2.2 w hw).1).comp
      ((hp.2.1 w hw).differentiableAt (hp.1.mem_nhds hw)).continuousAt
  have ns : V ∩ q ⁻¹' D.U i ∈ 𝓝 y :=
    inter_mem (hp.1.mem_nhds hy) ((dp y hy).preimage_mem_nhds ((D.op i).mem_nhds hi))
  obtain ⟨ρ,pos,sm⟩ := nhds_basis_closedBall.mem_iff.mp ns
  have ct : ContinuousOn q (closedBall y ρ) := fun w hw => (dp w (sm hw).1).continuousWithinAt
  have cc := (isCompact_closedBall y ρ).image_of_continuousOn ct
  have sub : q '' closedBall y ρ ⊆ D.X ∩ D.U i := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨sx (hp.2.2 w (sm hw).1).2,(sm hw).2⟩
  obtain ⟨C,cp,bound⟩ := tame i _ cc sub
  let a (k : ℕ) := F.value 0 (f k) i ∘ p
  have da (k) (w) (hw : w ∈ ball y (2*(ρ/2))) : DifferentiableAt ℂ (a k) w := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hw
    have t := sm (ball_subset_closedBall hw)
    exact hf k i V p hp w t.1 t.2
  apply ComplexLocal.uniform_holomorphic (half_pos pos) da
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim (ε/C) (div_pos ep cp)] with k hk
  intro w hw
  have ww := ball_subset_closedBall hw
  have e := hk (q w) (hp.2.2 w (sm ww).1).2
  simp only [a,comp_apply,simplify,dist_eq_norm,← scalar_sub]
  rw [dist_eq_norm] at e
  exact (bound _ ⟨w,ww,rfl⟩ _).1.trans_lt ((mul_lt_mul_of_pos_left e cp).trans_eq
    (mul_div_cancel₀ _ cp.ne'))

lemma patch_bounds (tame : F.Tame) (H : Layer Y h) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) {x} (hx : x ∈ S) (xy : x ∈ Y) :
    ∃ (P : Patch Y (HChartSpace h)) (i : Fin r) (u : HChartSpace h) (ρ C : ℝ),
      P.map u = x ∧ 0 < ρ ∧ 0 < C ∧
      ∀ w ∈ closedBall u ρ, w ∈ P.U ∧ P.map w ∈ S ∧ P.map w ∈ D.U i ∧
        ∀ s, ‖F.scalar i (P.map w) s‖ ≤ C*‖s‖ ∧ ‖s‖ ≤ C*‖F.scalar i (P.map w) s‖ := by
  obtain ⟨P,u,hu,rfl⟩ := H.chart x xy
  let i := F.i (P.map u)
  have hi : P.map u ∈ D.U i := F.mem _ (sy xy)
  have px : LocalOpen Y (D.U i) :=
    fun _ h => mem_nhdsWithin_of_mem_nhds ((D.op _).mem_nhds h)
  have hit : u ∈ P.domain (S ∩ D.U i) := ⟨hu,hx,hi⟩
  obtain ⟨ρ,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((P.open_domain (op.inter px)).mem_nhds hit)
  have ct : ContinuousOn P.map (closedBall u ρ) :=
    fun w hw => (P.cont (sub hw).1).continuousWithinAt
  have ck := (isCompact_closedBall u ρ).image_of_continuousOn ct
  have j : P.map '' closedBall u ρ ⊆ D.X ∩ D.U i := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨sy (P.sub _ (sub hw).1),(sub hw).2.2⟩
  obtain ⟨C,p,c⟩ := tame i _ ck j
  exact ⟨P,i,u,ρ,C,rfl,pos,p,fun w hw =>
    ⟨(sub hw).1,(sub hw).2.1,(sub hw).2.2,c _ ⟨w,hw,rfl⟩⟩⟩

lemma local_bound (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (op : LocalOpen Y S) {f} (hf : f ∈ F.space 0 S)
    {x} (hx : x ∈ S) (xy : x ∈ Y) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝[Y] x, ‖f y‖ ≤ M := by
  obtain ⟨P,i,u,ρ,C,rfl,pos,cp,sub⟩ := patch_bounds tame H sy op hx xy
  have h0 := sub u (mem_closedBall_self pos.le)
  let g := F.value 0 f i ∘ P.p
  have ct : ContinuousAt g u := (F.test_component hf P (by simpa [HChartSpace] using hd)
    h0.1 (op _ hx) h0.2.2.1).continuousAt
  let B := ball u ρ ∩ interior (g ⁻¹' {v | ‖v‖ < ‖g u‖ + 1})
  have be : u ∈ B := ⟨mem_ball_self pos,mem_interior_iff_mem_nhds.mpr
    (ct.norm.preimage_mem_nhds (gt_mem_nhds (lt_add_of_pos_right _ one_pos)))⟩
  have opb : IsOpen B := isOpen_ball.inter isOpen_interior
  have bu : B ⊆ P.U := fun _ h => (sub _ (ball_subset_closedBall h.1)).1
  refine ⟨C*(‖g u‖ + 1),?_⟩
  filter_upwards [P.open_image opb bu ⟨u,be,rfl⟩] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  have eq : ‖g w‖ < ‖g u‖ + 1 := (show w ∈ g ⁻¹' {v | ‖v‖ < ‖g u‖ + 1} from
    interior_subset hw.2)
  refine ((sub _ (ball_subset_closedBall hw.1)).2.2.2 (f (P.map w))).2.trans ?_
  have same : F.scalar i (P.map w) (f (P.map w)) = g w := (F.simplify f i _).symm
  rw [same]
  exact mul_le_mul_of_nonneg_left eq.le cp.le

/-- Control a bounded family on a neighbourhood by one sampled value.
The chosen trivializing indices need not be locally constant. -/
lemma one_sample (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) {x} (hx : x ∈ S) (xy : x ∈ Y) {ε : ℝ} (ep : 0 < ε) :
    ∃ (δ : ℝ) (W : Set (HSpace n)), 0 < δ ∧ W ∈ 𝓝[Y] x ∧
      ∀ f ∈ F.space 0 S, (∀ y ∈ S, ‖f y‖ ≤ 2) → ‖f x‖ < δ → ∀ y ∈ W, ‖f y‖ < ε := by
  obtain ⟨P,i,u,ρ,C,rfl,pos,cp,sub⟩ := patch_bounds tame H sy op hx xy
  let r := ρ/2
  let M := C*2/r
  let η := ε / C / 2
  have rp : 0 < r := half_pos pos
  have mp : 0 < M := by unfold M;positivity
  have et : 0 < η := by unfold η;positivity
  let W := ball u (min r (η/M))
  have own : u ∈ W := mem_ball_self (lt_min rp (div_pos et mp))
  have incl : ball u r ⊆ closedBall u ρ := (ball_subset_ball (show r ≤ ρ from
    half_le_self pos.le)).trans ball_subset_closedBall
  have sm : W ⊆ ball u r := ball_subset_ball (min_le_left _ _)
  have wu : W ⊆ P.U := fun _ v => (sub _ (incl (sm v))).1
  refine ⟨η/C,P.map '' W,div_pos et cp,P.open_image isOpen_ball wu ⟨u,own,rfl⟩,?_⟩
  intro f hf normf nf
  let g := F.value 0 f i ∘ P.p
  have dg (w) (hw : w ∈ closedBall u ρ) : DifferentiableAt ℂ g w := by
    obtain ⟨mem,hx,hi,_⟩ := sub w hw
    exact F.test_component hf P (by simpa [HChartSpace] using hd) mem (op _ hx) hi
  have sc (w) (hw : w ∈ closedBall u ρ) :
      ‖g w‖ ≤ C * ‖f (P.map w)‖ ∧ ‖f (P.map w)‖ ≤ C * ‖g w‖ := by
    simp only [g,comp_apply,F.simplify]
    exact (sub w hw).2.2.2 _
  have der (w) (hw : w ∈ ball u r) : ‖fderiv ℂ g w‖ ≤ M := by
    have b := ComplexLocal.inner_ball (x:=u) (r:=r) hw
    rw [show 2*r = ρ by unfold r;ring] at b
    have cc := b.trans ball_subset_closedBall
    exact ComplexLocal.cauchy_operator rp (by positivity) (fun z hz => dg _ (cc hz))
      (fun z hz => (sc _ (cc hz)).1.trans
        (mul_le_mul_of_nonneg_left (normf _ (sub _ (cc hz)).2.1) cp.le))
  have base : ‖g u‖ < η := (sc _ (incl (sm own))).1.trans_lt
    ((mul_lt_mul_of_pos_left nf cp).trans_eq (mul_div_cancel₀ _ cp.ne'))
  rintro _ ⟨w,hw,rfl⟩
  have dv : ‖g w - g u‖ ≤ M * ‖w-u‖ :=
    (convex_ball u r).norm_image_sub_le_of_norm_fderiv_le (fun z hz => dg _ (incl hz))
      der (sm own) (sm hw)
  have near : ‖w-u‖ < η/M := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _)
  have err : ‖g w - g u‖ < η :=
    dv.trans_lt ((mul_lt_mul_of_pos_left near mp).trans_eq (mul_div_cancel₀ _ mp.ne'))
  have small : ‖g w‖ < ε / C := by
    have tr := norm_add_le (g w - g u) (g u)
    rw [sub_add_cancel] at tr
    unfold η at base err
    linarith
  exact (sc _ (incl (sm hw))).2.trans_lt
    ((mul_lt_mul_of_pos_left small cp).trans_eq (mul_div_cancel₀ _ cp.ne'))

end Frame
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y S K : Set (HSpace n)}
  {ι : Type}

lemma min_pos_uniform [Finite ι] (f : ι → ℝ) (p : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  classical
  let := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with e|e
  · exact ⟨1,one_pos,isEmptyElim⟩
  · obtain ⟨x,_,a⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
    exact ⟨f x,p x,fun y => a y (Finset.mem_univ y)⟩

lemma local_to_global_bound {X : Type} [TopologicalSpace X] {K Y : Set X}
    (ck : IsCompact K) (ky : K ⊆ Y) (f : X → ℝ)
    (loc : ∀ x ∈ K, ∃ M, ∀ᶠ y in 𝓝[Y] x, f y ≤ M) : ∃ M > 0, ∀ x ∈ K, f x ≤ M := by
  choose a h using fun x : ↥K => loc x.val x.property
  obtain ⟨t,cover⟩ := compact_patches ck (fun x => {y | f y ≤ a x})
    (fun x => nhdsWithin_mono x.val ky (h x))
  obtain ⟨M,p,b⟩ := finite_bound (fun i : ↥t => fun m => a i.val ≤ m)
    (fun _ _ _ e h => h.trans e) (fun i => ⟨_,le_rfl⟩)
  refine ⟨M,p,?_⟩
  intro x hx
  obtain ⟨i,hi,xh⟩ := cover x hx
  exact le_trans xh (b ⟨i,hi⟩)

namespace Frame
lemma bounded_on (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) (ck : IsCompact K) (ky : K ⊆ Y) (ks : K ⊆ S)
    {f} (hf : f ∈ F.space 0 S) : ∃ M > 0, ∀ x ∈ K, ‖f x‖ ≤ M :=
  local_to_global_bound ck ky (fun x => ‖f x‖)
    (fun _ h => local_bound tame H hd sy op hf (ks h) (ky h))

lemma samples (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (op : LocalOpen Y S) (ck : IsCompact K) (ky : K ⊆ Y) (ks : K ⊆ S)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (t : Finset (HSpace n)) (δ : ℝ), 0 < δ ∧
      ∀ f ∈ F.space 0 S, (∀ y ∈ S, ‖f y‖ ≤ 2) → (∀ x ∈ t, ‖f x‖ < δ) →
        ∀ y ∈ K, ‖f y‖ < ε := by
  classical
  choose d W p nb tr using fun x : ↥K =>
    one_sample tame H hd sy op (ks x.property) (ky x.property) ep
  obtain ⟨t,cover⟩ := compact_patches ck W (fun x => nhdsWithin_mono _ ky (nb x))
  obtain ⟨δ,pos,small⟩ := min_pos_uniform (fun i : ↥t => d i.val) (fun i => p i.val)
  refine ⟨t.image Subtype.val,δ,pos,?_⟩
  intro f hf b h y hy
  obtain ⟨x,hx,xw⟩ := cover y hy
  exact tr x f hf b ((h x.val (Finset.mem_image.mpr ⟨x,hx,rfl⟩)).trans_le
    (small ⟨x,hx⟩)) y xw

lemma samples_family [Fintype ι] (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X)
    (S K : ι → Set (HSpace n)) (op : ∀ i, LocalOpen Y (S i)) (ck : ∀ i, IsCompact (K i))
    (ky : ∀ i, K i ⊆ Y) (ks : ∀ i, K i ⊆ S i)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (t : Finset (HSpace n)) (δ : ℝ), 0 < δ ∧
      ∀ i f, f ∈ F.space 0 (S i) → (∀ y ∈ S i, ‖f y‖ ≤ 2) → (∀ x ∈ t, ‖f x‖ < δ) →
        ∀ y ∈ K i, ‖f y‖ < ε := by
  classical
  choose T z p test using fun i => samples tame H hd sy (op i) (ck i) (ky i) (ks i) ep
  obtain ⟨δ,pos,sm⟩ := min_pos_uniform z p
  refine ⟨Finset.univ.biUnion T,δ,pos,?_⟩
  intro i f hf b h
  exact test i f hf b (fun x hx =>
    (h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)).trans_le (sm i))
end Frame

lemma approximate_by_projection {X Z B : Type} [PseudoMetricSpace Z] [PseudoMetricSpace B]
    (D : Set X) (T : X → B) (p : X → Z) (tot : TotallyBounded (p '' D))
    {ε δ : ℝ} (pos : 0 < δ)
    (h : ∀ x ∈ D, ∀ y ∈ D, dist (p x) (p y) < δ → dist (T x) (T y) < ε) :
    ∃ t : Set B, t.Finite ∧ T '' D ⊆ ⋃ y ∈ t, ball y ε := by
  obtain ⟨t,sub,fin,net⟩ := finite_approx_of_totallyBounded tot δ pos
  choose g hg eq using fun c : ↥t => sub c.property
  let : Finite ↥t := fin
  refine ⟨range (fun c => T (g c)),finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,near⟩ := mem_iUnion₂.mp (net ⟨x,hx,rfl⟩)
  let c : ↥t := ⟨y,hy⟩
  refine mem_iUnion₂.mpr ⟨T (g c),⟨c,rfl⟩,mem_ball.mpr (h x hx _ (hg c) ?_)⟩
  rw [eq c]
  exact near


end
end FlagCech

end

section

/-
The step from a geometrically decaying error to an exact preimage
modulo a closed space draws on the argument of
Mathlib.Analysis.Normed.Operator.Banach, exists_preimage_norm_le
(Sébastien Gouëzel, 2019, Apache License 2.0).
-/




/-!
# A surjective compact perturbation yields a finite algebraic quotient

The target Q of q has no topology. This is useful when q sends bounded
Cech cocycles to the cohomology computed by all holomorphic cocycles.
No closed-range or continuity hypothesis on q is needed.
-/
namespace CechFinite
open Function Filter Metric Set Topology
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem approximate_modulo (d : A →L[ℂ] B) (E : Submodule ℂ B)
    (closed : IsClosed (E : Set B)) {C : ℝ} (hC : 0 ≤ C)
    (approx : ∀ y : B, ∃ x : A, ∃ z : B, z ∈ E ∧ ‖x‖ ≤ C * ‖y‖ ∧
      ‖y - d x - z‖ ≤ 1 / 2 * ‖y‖) :
    ∀ y : B, ∃ x : A, y - d x ∈ E := by
  choose g u hu using approx
  let h (y : B) := y - d (g y) - u y
  intro y
  have bound (n : ℕ) : ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      apply le_trans (hu _).2.2
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  let a (n : ℕ) := g (h^[n] y)
  have major (n : ℕ) : ‖a n‖ ≤ (1 / 2) ^ n * (C * ‖y‖) := by
    apply le_trans (hu _).2.1
    apply le_trans (mul_le_mul_of_nonneg_left (bound n) hC)
    rw [mul_left_comm]
  have conv : Summable a := by
    apply Summable.of_norm
    exact .of_nonneg_of_le (fun n => norm_nonneg _) major
      (Summable.mul_right _ summable_geometric_two)
  let p (n : ℕ) := ∑ i ∈ Finset.range n, a i
  have err (n : ℕ) : y - d (p n) - h^[n] y ∈ E := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      have pn : p (n+1) = p n + a n := Finset.sum_range_succ a n
      rw [pn, map_add, iterate_succ_apply']
      have eq : y - (d (p n) + d (a n)) - h (h^[n] y) =
          y - d (p n) - h^[n] y + u (h^[n] y) := by
        change y - (d (p n) + d (a n)) - (h^[n] y - d (a n) - u (h^[n] y)) = _
        abel
      rw [eq]
      exact E.add_mem ih (hu _).1
  have drop : Tendsto (fun n : ℕ => h^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) bound ?_
    rw [← zero_mul ‖y‖]
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_).mul tendsto_const_nhds <;> norm_num
  have limit : Tendsto p atTop (𝓝 (∑' i, a i)) := conv.hasSum.tendsto_sum_nat
  have dc := (d.continuous.tendsto _).comp limit
  have all : Tendsto (fun n => y - d (p n) - h^[n] y) atTop (𝓝 (y - d (∑' i, a i) - 0)) :=
    (tendsto_const_nhds.sub dc).sub drop
  rw [sub_zero] at all
  exact ⟨_,closed.mem_of_tendsto all (Eventually.of_forall err)⟩

variable [CompleteSpace B]

/-- The finite net spans a closed error space.  We first normalize y
and lift it through d+T, then rescale both the lift and its correction. -/
theorem finite_remainder (d T : A →L[ℂ] B) (compact : IsCompactOperator T)
    (surj : Surjective (d + T)) :
    ∃ E : Submodule ℂ B, FiniteDimensional ℂ E ∧ ∀ y : B, ∃ x : A, y - d x ∈ E := by
  obtain ⟨C, pos, pre⟩ := (d + T).exists_preimage_norm_le surj
  obtain ⟨K,hK,im⟩ := compact.image_closedBall_subset_compact C
  obtain ⟨s,_,fs,net⟩ := finite_cover_balls_of_compact hK (show (0:ℝ) < 1/2 by norm_num)
  let E := Submodule.span ℂ s
  have fd : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ fs
  refine ⟨E,fd,approximate_modulo d E E.closed_of_finiteDimensional pos.le ?_⟩
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0,0, E.zero_mem, by simp, by simp⟩
  let c : ℂ := ‖y‖
  have cn : ‖c‖ = ‖y‖ := by simp [c]
  have nz : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have nc : c ≠ 0 := norm_ne_zero_iff.mp (cn.symm ▸ nz)
  have unit : ‖c⁻¹ • y‖ = 1 := by rw [norm_smul,norm_inv,cn,inv_mul_cancel₀ nz]
  obtain ⟨x,hx,bx⟩ := pre (c⁻¹ • y)
  rw [unit,mul_one] at bx
  have tx : T x ∈ K := im ⟨x,by rwa [mem_closedBall,dist_zero_right],rfl⟩
  obtain ⟨z,zs,near⟩ := mem_iUnion₂.mp (net tx)
  refine ⟨c • x,c • z,E.smul_mem _ (Submodule.subset_span zs),?_,?_⟩
  · rw [norm_smul,cn,mul_comm]
    exact mul_le_mul_of_nonneg_right bx (norm_nonneg _)
  · have eq : y - d (c • x) - c • z = c • (T x - z) := by
      have eqy : c • (d x + T x) = y := by
        change c • ((d + T) x) = _
        rw [hx,smul_inv_smul₀ nc]
      rw [map_smul,smul_sub]
      rw [smul_add] at eqy
      exact congrArg (fun z' => z' - c • z) (sub_eq_of_eq_add' eqy.symm)
    rw [eq,norm_smul,cn,mul_comm]
    rw [mem_ball,dist_eq_norm] at near
    exact mul_le_mul_of_nonneg_right near.le (norm_nonneg _)

/-- This version does not put a norm on cohomology. -/
theorem compact_cokernel {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (d T : A →L[ℂ] B) (q : B →ₗ[ℂ] Q) (compact : IsCompactOperator T)
    (surj : Surjective (d + T)) (onto : Surjective q) (kills : ∀ x, q (d x) = 0) :
    FiniteDimensional ℂ Q := by
  obtain ⟨E,fd,lift⟩ := finite_remainder d T compact surj
  apply FiniteDimensional.of_surjective (q.comp E.subtype)
  intro v
  obtain ⟨y,rfl⟩ := onto v
  obtain ⟨x,hx⟩ := lift y
  refine ⟨⟨y - d x,hx⟩,?_⟩
  change q (y - d x) = q y
  rw [map_sub,kills,sub_zero]

end CechFinite

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {P ι : Type} {O : LocalSpace P} {U V : ι → Set P}

abbrev Sup (P : Type) := ↥(lp (fun _ : P => ℂ) ∞)

lemma atMost (a : Sup P) (x : P) : ‖a x‖ ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a x

lemma bounded_mk (f : P → ℂ) {M : ℝ} (b : ∀ x, ‖f x‖ ≤ M) :
    ∃ a : Sup P, ∀ x, a x = f x :=
  ⟨⟨f,memℓp_infty (E:=fun _ : P => ℂ) ⟨M,by rintro _ ⟨x,rfl⟩;exact b x⟩⟩,fun _ => rfl⟩

def UA : (ι → Sup P) →ₗ[ℂ] (ι → P → ℂ) where
  toFun a i x := a i x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def UB : (ι → ι → Sup P) →ₗ[ℂ] (ι → ι → P → ℂ) where
  toFun b i j x := b i j x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def BA (O : LocalSpace P) (U : ι → Set P) : Submodule ℂ (ι → Sup P) := (A O U).comap UA
def BB (O : LocalSpace P) (U : ι → Set P) : Submodule ℂ (ι → ι → Sup P) := (B O U).comap UB

def rawA : ↥(BA O U) →ₗ[ℂ] ↥(A O U) where
  toFun a := ⟨UA a.val,a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawB : ↥(BB O U) →ₗ[ℂ] ↥(B O U) where
  toFun a := ⟨UB a.val,a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rawB_inj : Injective (rawB (O:=O) (U:=U)) := by
  intro b c he
  apply Subtype.ext
  funext i j
  apply lp.ext
  funext x
  exact congrArg (fun a : B O U => a.val i j x) he

lemma packA (a : A O U) (bound : ∀ i, ∃ M, ∀ x ∈ U i, ‖a.val i x‖ ≤ M) :
    ∃ v : BA O U, rawA v = a := by
  have b (i : ι) : ∃ f : Sup P, ∀ x, f x = a.val i x := by
    obtain ⟨M,c⟩ := bound i
    apply bounded_mk _ (M:=max 0 M)
    intro x
    by_cases hx : x ∈ U i
    · exact le_max_of_le_right (c x hx)
    · rw [a.property.2 _ _ hx,norm_zero]
      exact le_max_left _ _
  choose f e using b
  have eq : UA f = a.val := funext fun i => funext (e i)
  have hf : f ∈ BA O U := show UA f ∈ A O U from eq.symm ▸ a.property
  exact ⟨⟨f,hf⟩,Subtype.ext eq⟩

lemma packB (b : B O U) (bound : ∀ i j, ∃ M, ∀ x ∈ U i ∩ U j, ‖b.val i j x‖ ≤ M) :
    ∃ v : BB O U, rawB v = b := by
  have s (i j : ι) : ∃ f : Sup P, ∀ x, f x = b.val i j x := by
    obtain ⟨M,c⟩ := bound i j
    apply bounded_mk _ (M:=max 0 M)
    intro x
    by_cases hx : x ∈ U i ∩ U j
    · exact le_max_of_le_right (c x hx)
    · rw [b.property.2.1 _ _ _ hx,norm_zero]
      exact le_max_left _ _
  choose f e using s
  have eq : UB f = b.val := funext fun i => funext fun j => funext (e i j)
  have hf : f ∈ BB O U := show UB f ∈ B O U from eq.symm ▸ b.property
  exact ⟨⟨f,hf⟩,Subtype.ext eq⟩

section
variable [Fintype ι]

lemma atA (a : BA O U) (i : ι) (x : P) : ‖(rawA a).val i x‖ ≤ ‖a‖ :=
  (atMost (a.val i) x).trans (norm_le_pi_norm a.val i)

lemma atB (b : BB O U) (i j : ι) (x : P) : ‖(rawB b).val i j x‖ ≤ ‖b‖ :=
  (atMost (b.val i j) x).trans
    ((norm_le_pi_norm (b.val i) j).trans (norm_le_pi_norm b.val i))

lemma normB (b : BB O U) {C : ℝ} (c : 0 ≤ C)
    (bound : ∀ i j x, x ∈ U i ∩ U j → ‖(rawB b).val i j x‖ ≤ C) : ‖b‖ ≤ C := by
  change ‖b.val‖ ≤ C
  apply (pi_norm_le_iff_of_nonneg c).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg c).mpr
  intro j
  apply lp.norm_le_of_forall_le c
  intro x
  change ‖(rawB b).val i j x‖ ≤ C
  by_cases hx : x ∈ U i ∩ U j
  · exact bound i j x hx
  · rw [(rawB b).property.2.1 i j x hx,norm_zero]
    exact c
end

lemma uniform_sup {a : ℕ → Sup P} {b : Sup P} (lim : Tendsto a atTop (𝓝 b)) (S : Set P) :
    TendstoUniformlyOn (fun n x => a n x) (fun x => b x) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [Metric.tendsto_nhds.mp lim ε ep] with n hn
  intro x _
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hn
  exact (atMost (a n - b) x).trans_lt hn

lemma point_sup {a : ℕ → Sup P} {b : Sup P} (lim : Tendsto a atTop (𝓝 b)) (x : P) :
    Tendsto (fun n => a n x) atTop (𝓝 (b x)) :=
  (uniform_sup lim univ).tendsto_at (mem_univ x)

section
variable {n d r : ℕ} {D : Bundle n d r} {F : Frame D}
   {U : ι → Set (HSpace n)} [Fintype ι]

lemma closedA (tame : F.Tame) (sx : ∀ i, U i ⊆ D.X) :
    IsClosed (BA (F.space 0) U : Set (ι → Sup (HSpace n))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha lim
  have h (n) : UA (a n) ∈ A (F.space 0) U := ha n
  have e i := tendsto_pi_nhds.mp lim i
  constructor
  · intro i
    exact Frame.uniform_closed tame (sx i) (fun n => (h n).1 i) (uniform_sup (e i) _)
  · intro i x hx
    exact tendsto_nhds_unique (point_sup (e i) x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((h n).2 i x hx).symm))

lemma closedB (tame : F.Tame) (sx : ∀ i, U i ⊆ D.X) :
    IsClosed (BB (F.space 0) U : Set (ι → ι → Sup (HSpace n))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha lim
  have h (n) : UB (a n) ∈ B (F.space 0) U := ha n
  have e i j := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact Frame.uniform_closed tame (inter_subset_left.trans (sx i)) (fun n => (h n).1 i j)
      (uniform_sup (e i j) _)
  · intro i j x hx
    exact tendsto_nhds_unique (point_sup (e i j) x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((h n).2.1 i j x hx).symm))
  · intro i j k x hx
    exact tendsto_nhds_unique ((point_sup (e i j) x).add (point_sup (e j k) x))
      ((point_sup (e i k) x).congr' (Eventually.of_forall fun n => ((h n).2.2 i j k x hx).symm))
end


lemma along_sub (ho : Restricts O) (sub : ∀ i, U i ⊆ V i) :
    Along O O V U (fun _ => 1) := by
  refine ⟨sub,?_,?_⟩
  · intro i f hf
    exact ho (sub i) hf (fun _ _ => one_mul _)
  · intro i j f hf
    exact ho (inter_subset_inter (sub i) (sub j)) hf (fun _ _ => one_mul _)

section
variable [Fintype ι]

lemma lift_bounded {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E →ₗ[ℂ] ↥(B O U)) {C : ℝ} (p : 0 ≤ C)
    (b : ∀ a i j x, x ∈ U i ∩ U j → ‖(g a).val i j x‖ ≤ C*‖a‖) :
    ∃ T : E →L[ℂ] ↥(BB O U), ∀ a, rawB (T a) = g a := by
  choose f e using fun a => packB (g a) (fun i j => ⟨_,b a i j⟩)
  let t : E →ₗ[ℂ] ↥(BB O U) :=
    { toFun := f
      map_add' := fun x y => by
        apply rawB_inj
        rw [e,map_add,map_add,e,e]
      map_smul' := fun c x => by
        apply rawB_inj
        simp only [RingHom.id_apply,map_smul,e] }
  have bd (a) : ‖t a‖ ≤ C*‖a‖ := by
    apply normB (f a) (mul_nonneg p (norm_nonneg _))
    rw [e]
    exact b a
  exact ⟨t.mkContinuous C bd,e⟩

lemma bounded_d (ho : Restricts O) (U : ι → Set P) :
    ∃ d : ↥(BA O U) →L[ℂ] ↥(BB O U), ∀ a, rawB (d a) = diff ho U (rawA a) := by
  apply lift_bounded ((diff ho U).comp rawA) (C:=2) (by norm_num)
  intro a i j x hx
  rw [LinearMap.comp_apply,diff_apply ho _ hx,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (atA a j x) (atA a i x))

lemma bounded_r (ho : Restricts O) (sub : ∀ i, U i ⊆ V i) :
    ∃ R : ↥(BB O V) →L[ℂ] ↥(BB O U), ∀ b i j x, x ∈ U i ∩ U j →
      (rawB (R b)).val i j x = (rawB b).val i j x := by
  let m := along_sub ho sub
  let g := (m.mapB ho).comp rawB
  have app (b) (i j) (x) (hx : x ∈ U i ∩ U j) :
      (g b).val i j x = (rawB b).val i j x := (m.b_apply ho _ hx).trans (one_mul _)
  have bd (b i j x) (hx : x ∈ U i ∩ U j) : ‖(g b).val i j x‖ ≤ 1*‖b‖ := by
    rw [app b i j x hx,one_mul]
    exact atB b i j x
  obtain ⟨R,e⟩ := lift_bounded g zero_le_one bd
  exact ⟨R,fun b i j x hx => by rw [e]; exact app b i j x hx⟩

end

end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y S K : Set (HSpace n)}
    {ι : Type} [Fintype ι] {U V : ι → Set (HSpace n)}

lemma nested_compact (H : Layer Y h) (sub : S ⊆ Y) : IsCompact (closure S) :=
  H.cpt.of_isClosed_subset isClosed_closure (closure_minimal sub H.cpt.isClosed)

lemma compact_restriction (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (cov : Cover Y V) (sub : ∀ i, closure (U i) ⊆ V i)
    (R : ↥(BB (F.space 0) V) →L[ℂ] ↥(BB (F.space 0) U))
    (res : ∀ b i j x, x ∈ U i ∩ U j → (rawB (R b)).val i j x = (rawB b).val i j x) :
    IsCompactOperator R := by
  let S (w : ι × ι) := V w.1 ∩ V w.2
  let K (w : ι × ι) := closure (U w.1) ∩ closure (U w.2)
  have ks (w) : K w ⊆ S w := inter_subset_inter (sub w.1) (sub w.2)
  have ky (w) : K w ⊆ Y := (ks w).trans (inter_subset_left.trans (cov.sub _))
  have ck (w) : IsCompact (K w) :=
    H.cpt.of_isClosed_subset (isClosed_closure.inter isClosed_closure) (ky w)
  have op (w) : LocalOpen Y (S w) := (cov.op _).inter (cov.op _)
  have su (i) : U i ⊆ D.X :=
    subset_closure.trans ((sub i).trans ((cov.sub _).trans sy))
  let : CompleteSpace ↥(BB (F.space 0) U) := (closedB tame su).completeSpace_coe
  let Z := closedBall (0:↥(BB (F.space 0) V)) 1
  have unit (a) (ha : a ∈ Z) : ‖a‖ ≤ 1 := by rwa [mem_closedBall,dist_zero_right] at ha
  suffices tot : TotallyBounded (R '' Z) by
    apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap one_pos).mpr
    exact ⟨closure (R '' Z),isCompact_iff_totallyBounded_isComplete.mpr
      ⟨tot.closure,isClosed_closure.isComplete⟩,subset_closure⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε ep
  obtain ⟨t,δ,pos,prop⟩ := Frame.samples_family tame H hd sy S K op ck ky ks (half_pos ep)
  let v (a : BB (F.space 0) V) (w : ι × ι × ↥t) : ℂ :=
    (rawB a).val w.1 w.2.1 w.2.2.val
  have bound : v '' Z ⊆ closedBall 0 1 := by
    rintro _ ⟨b,hb,rfl⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun w => (atB b _ _ _).trans (unit b hb)
  have tc : TotallyBounded (v '' Z) :=
    (isCompact_closedBall (0:ι × ι × ↥t → ℂ) 1).totallyBounded.subset bound
  apply approximate_by_projection Z R v tc pos
  intro a ha b hb near
  rw [dist_eq_norm,← map_sub]
  rw [dist_eq_norm] at near
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply normB _ (half_pos ep).le
  intro i j x hx
  rw [res _ i j x hx]
  apply le_of_lt
  apply prop (i,j) _ ((rawB (a-b)).property.1 i j) _ _ x ⟨subset_closure hx.1,subset_closure hx.2⟩
  · intro y _
    exact (atB (a-b) i j y).trans ((norm_sub_le _ _).trans
      ((add_le_add (unit a ha) (unit b hb)).trans (by norm_num)))
  · intro y hy
    exact (norm_le_pi_norm (v a-v b) (i,j,⟨y,hy⟩)).trans_lt near

end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y S K : Set (HSpace n)}
    {ι : Type} {U V T : ι → Set (HSpace n)}

lemma space_local {f} (cov : Cover Y U) (sy : S ⊆ Y)
    (hf : ∀ i, f ∈ F.space 0 (S ∩ U i)) : f ∈ F.space 0 S := by
  intro j W p hp y hy hi
  have d := (hp.2.1 y hy).differentiableAt (hp.1.mem_nhds hy)
  have cy : ContinuousAt (fun t => projPt (p t)) y :=
    (DenseProjection.continuousAt_projPt
      (hp.2.2 y hy).1).comp d.continuousAt
  have hit : Tendsto (fun t => projPt (p t)) (𝓝 y) (𝓝[Y] (projPt (p y))) :=
    tendsto_nhdsWithin_iff.mpr ⟨cy,mem_of_superset (hp.1.mem_nhds hy)
      (fun t ht => sy (hp.2.2 t ht).2)⟩
  obtain ⟨i,h⟩ := cov.cov _ (sy (hp.2.2 y hy).2)
  obtain ⟨R,b,op,yr⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hp.1.mem_nhds hy) (hit (cov.op i _ h)))
  have lift : HolLiftInto (S ∩ U i) R p := by
    refine ⟨op,hp.2.1.mono (fun _ h => (b h).1),?_⟩
    intro t ht
    obtain ⟨m,n⟩ := hp.2.2 t (b ht).1
    exact ⟨m,n,(b ht).2⟩
  exact hf i j R p lift y yr hi

structure Enlargement (F : Frame D) (Y : Set (HSpace n)) (U V T : ι → Set (HSpace n)) : Prop where
  cov : Cover Y U
  easy : ∀ i, Easy (F.space 0) Y (U i) U (V i) (T i)

namespace Enlargement
variable (E : Enlargement F Y U V T)

include E

lemma uv (i) : U i ⊆ V i := subset_closure.trans (E.easy i).small
lemma vt (i) : V i ⊆ T i := subset_closure.trans (E.easy i).large
lemma ut (i) : U i ⊆ T i := (E.uv i).trans (E.vt i)

lemma enlarged : Cover Y V := by
  refine ⟨fun i => (E.vt i).trans (E.easy i).sub,fun i => (E.easy i).op,?_⟩
  intro x hx
  obtain ⟨i,m⟩ := E.cov.cov x hx
  exact ⟨i,E.uv i m⟩

lemma diagonal_bounded (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (c : B (F.space 0) U)
    (p : ι → ι → HSpace n → ℂ) (hp : ∀ i j, p i j ∈ F.space 0 (T i ∩ U j))
    (eq : ∀ i j k x, x ∈ T i ∩ U j ∩ U k → p i k x - p i j x = c.val j k x)
    (bounded : ∃ b, rawB b = c) (i : ι) [Fintype ι] :
    ∃ M, ∀ x ∈ U i, ‖p i i x‖ ≤ M := by
  classical
  obtain ⟨b,rfl⟩ := bounded
  let f := (U i).indicator (p i i)
  have local_estimate (x) (hx : x ∈ closure (U i)) :
      ∃ M : ℝ, ∀ᶠ y in 𝓝[Y] x, ‖f y‖ ≤ M := by
    have xt : x ∈ T i := E.vt i ((E.easy i).small hx)
    have xy := (E.easy i).sub xt
    obtain ⟨j,hj⟩ := E.cov.cov x xy
    have op := (E.easy i).op'.inter (E.cov.op j)
    obtain ⟨M,m⟩ := Frame.local_bound tame H hd sy op (hp i j) ⟨xt,hj⟩ xy
    refine ⟨max 0 (‖b‖ + M),?_⟩
    filter_upwards [op x ⟨xt,hj⟩,m] with y hy hm
    by_cases hu : y ∈ U i
    · rw [show f y = p i i y from indicator_of_mem hu _]
      have e := eq i j i y ⟨hy,hu⟩
      rw [sub_eq_iff_eq_add.mp e]
      exact ((norm_add_le _ _).trans (add_le_add (atB b _ _ _) hm)).trans (le_max_right _ _)
    · rw [show f y = 0 from indicator_of_notMem hu _,norm_zero]
      exact le_max_left _ _
  have ky := (E.easy i).small.trans (E.enlarged.sub i)
  obtain ⟨M,_,bound⟩ := local_to_global_bound (nested_compact H (E.cov.sub i)) ky
    (fun x => ‖f x‖) local_estimate
  exact ⟨M,fun x hx => by simpa only [f,indicator_of_mem hx] using bound _ (subset_closure hx)⟩

lemma larger_cocycle (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X) (c : B (F.space 0) U)
    (p : ι → ι → HSpace n → ℂ) (hp : ∀ i j, p i j ∈ F.space 0 (T i ∩ U j))
    (eq : ∀ i j k x, x ∈ T i ∩ U j ∩ U k → p i k x - p i j x = c.val j k x) :
    ∃ b : BB (F.space 0) V, ∀ i j x, x ∈ U i ∩ U j →
      (rawB b).val i j x = p i j x - p j j x := by
  classical
  obtain ⟨y,hy⟩ := H.ne
  obtain ⟨i0,_⟩ := E.cov.cov y hy
  have pick (x) : ∃ i, x ∈ Y → x ∈ U i := by
    by_cases h : x ∈ Y
    · obtain ⟨i,hi⟩ := E.cov.cov x h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨i0,fun h' => (h h').elim⟩
  choose k hk using pick
  let f (i j : ι) (x) := p i (k x) x - p j (k x) x
  have agree (i j l : ι) (x) (hx : x ∈ T i ∩ T j ∩ U l) :
      f i j x = p i l x - p j l x := by
    have hl := hk x (E.cov.sub l hx.2)
    have a := eq i l (k x) x ⟨⟨hx.1.1,hx.2⟩,hl⟩
    have b := eq j l (k x) x ⟨⟨hx.1.2,hx.2⟩,hl⟩
    unfold f
    linear_combination a - b
  have hol (i j) : f i j ∈ F.space 0 (T i ∩ T j) := by
    apply space_local E.cov (inter_subset_left.trans (E.easy i).sub)
    intro l
    have a := (F.restricts 0).on
      (show T i ∩ T j ∩ U l ⊆ T i ∩ U l from fun _ h => ⟨h.1.1,h.2⟩) (hp i l)
    have b := (F.restricts 0).on
      (show T i ∩ T j ∩ U l ⊆ T j ∩ U l from fun _ h => ⟨h.1.2,h.2⟩) (hp j l)
    exact F.restricts 0 Subset.rfl ((F.space 0 _).sub_mem a b)
      (fun x hx => agree i j l x hx)
  let t : B (F.space 0) V :=
    ⟨fun i j => (V i ∩ V j).indicator (f i j),by
      refine ⟨fun i j => F.restricts 0 (inter_subset_inter (E.vt i) (E.vt j))
        (hol i j) (fun _ h => indicator_of_mem h _),fun _ _ _ h =>
          indicator_of_notMem h _,?_⟩
      intro i j l x hx
      simp only [indicator_of_mem hx.1,indicator_of_mem (show x ∈ V j ∩ V l from ⟨hx.1.2,hx.2⟩),
        indicator_of_mem (show x ∈ V i ∩ V l from ⟨hx.1.1,hx.2⟩),f,sub_add_sub_cancel]⟩
  have et (i j x) (hx : x ∈ V i ∩ V j) : t.val i j x = f i j x := indicator_of_mem hx (f i j)
  have bound (i j) : ∃ M, ∀ x ∈ V i ∩ V j, ‖t.val i j x‖ ≤ M := by
    let K := closure (V i) ∩ closure (V j)
    have sub : K ⊆ T i ∩ T j := inter_subset_inter (E.easy i).large (E.easy j).large
    have ky := sub.trans (inter_subset_left.trans (E.easy i).sub)
    have ck : IsCompact K := H.cpt.of_isClosed_subset (isClosed_closure.inter isClosed_closure) ky
    obtain ⟨M,_,hb⟩ := Frame.bounded_on tame H hd sy
      ((E.easy i).op'.inter (E.easy j).op') ck ky sub (hol i j)
    exact ⟨M,fun x hx => by rw [et _ _ _ hx];exact hb x ⟨subset_closure hx.1,subset_closure hx.2⟩⟩
  obtain ⟨b,e⟩ := packB t bound
  refine ⟨b,?_⟩
  intro i j x hx
  rw [e,et i j x ⟨E.uv i hx.1,E.uv j hx.2⟩]
  exact agree i j j x ⟨⟨E.ut i hx.1,E.ut j hx.2⟩,hx.2⟩


/-- Every cocycle is a coboundary plus the restriction of a bounded
cocycle from the larger cover. For a bounded input the primitive can
itself be taken bounded. -/
lemma separate [Fintype ι] (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d)
    (sy : Y ⊆ D.X)
    (R : ↥(BB (F.space 0) V) →L[ℂ] ↥(BB (F.space 0) U))
    (res : ∀ b i j x, x ∈ U i ∩ U j → (rawB (R b)).val i j x = (rawB b).val i j x)
    (c : B (F.space 0) U) :
    ∃ (a : A (F.space 0) U) (b : BB (F.space 0) V),
        diff (F.restricts 0) U a + rawB (R b) = c ∧
        ((∃ v, rawB v = c) → ∃ w, rawA w = a) := by
  choose p hp eq using fun i => (E.easy i).solve c
  obtain ⟨b,hb⟩ := E.larger_cocycle tame H hd sy c p hp eq
  let a : A (F.space 0) U :=
    ⟨fun i => (U i).indicator (p i i),fun i => F.restricts 0
      (show U i ⊆ T i ∩ U i from fun _ h => ⟨E.ut i h,h⟩) (hp i i) (fun _ h => indicator_of_mem h _),
      fun _ _ h => indicator_of_notMem h _⟩
  have ea (i) (x) (hx : x ∈ U i) : a.val i x = p i i x := indicator_of_mem hx (p i i)
  refine ⟨a,b,extB ?_,?_⟩
  · intro i j x hx
    change (diff (F.restricts 0) U a).val i j x + (rawB (R b)).val i j x = c.val i j x
    rw [diff_apply _ a hx,ea _ _ hx.2,ea _ _ hx.1,res b i j x hx,hb i j x hx,
      add_comm,sub_add_sub_cancel]
    exact eq i i j x ⟨⟨E.ut i hx.1,hx.1⟩,hx.2⟩
  · intro bound
    apply packA
    intro i
    obtain ⟨M,h⟩ := E.diagonal_bounded tame H hd sy c p hp eq bound i
    exact ⟨M,fun x hx => by rw [ea i x hx];exact h x hx⟩

end Enlargement
end
end FlagCech

end

section

open Set Filter Function Metric
open scoped Topology ContDiff ENNReal
open OMA.S_wp_hodge_conjecture
namespace FlagCech
noncomputable section
variable {n d r h : ℕ} {D : Bundle n d r} {F : Frame D} {Y : Set (HSpace n)}
    {ι : Type} [Fintype ι] {U V T : ι → Set (HSpace n)}

/-- A compact restriction after a split of cocycles. The finite
dimensional quotient uses all cocycles on the original cover. -/
theorem Enlargement.finite (E : Enlargement F Y U V T)
    (tame : F.Tame) (H : Layer Y h) (hd : h ≤ d) (sy : Y ⊆ D.X) :
    FiniteDimensional ℂ (↥(B (F.space 0) U) ⧸ LinearMap.range (diff (F.restricts 0) U)) := by
  have su i := (E.cov.sub i).trans sy
  have sv i := (E.enlarged.sub i).trans sy
  let : CompleteSpace ↥(BA (F.space 0) U) := (closedA tame su).completeSpace_coe
  let : CompleteSpace ↥(BB (F.space 0) U) := (closedB tame su).completeSpace_coe
  let : CompleteSpace ↥(BB (F.space 0) V) := (closedB tame sv).completeSpace_coe
  obtain ⟨D₀,ed⟩ := bounded_d (F.restricts 0) U
  obtain ⟨R,res⟩ := bounded_r (F.restricts 0) E.uv
  have comp := compact_restriction tame H hd sy E.enlarged (fun i => (E.easy i).small) R res
  let d' := D₀.comp (ContinuousLinearMap.fst ℂ _ ↥(BB (F.space 0) V))
  let t' := R.comp (ContinuousLinearMap.snd ℂ ↥(BA (F.space 0) U) _)
  let B₀ := LinearMap.range (diff (F.restricts 0) U)
  have zero (a) : B₀.mkQ (diff (F.restricts 0) U a) = 0 :=
    LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact ⟨a,rfl⟩)
  refine CechFinite.compact_cokernel d' t' (B₀.mkQ.comp rawB)
    (comp.comp_clm (ContinuousLinearMap.snd ℂ _ _)) ?_ ?_ ?_
  · intro z
    obtain ⟨a,b,e,bd⟩ := E.separate tame H hd sy R res (rawB z)
    obtain ⟨w,hw⟩ := bd ⟨z,rfl⟩
    refine ⟨(w,b),rawB_inj ?_⟩
    change rawB (D₀ w + R b) = rawB z
    rw [map_add,ed,hw,e]
  · intro q
    obtain ⟨c,rfl⟩ := B₀.mkQ_surjective q
    obtain ⟨a,b,e,_⟩ := E.separate tame H hd sy R res c
    refine ⟨R b,?_⟩
    rw [LinearMap.comp_apply,← e,map_add,zero,zero_add]
  · intro x
    change B₀.mkQ (rawB (D₀ x.1)) = 0
    rw [ed,zero]

lemma initial (tame : F.Tame) : InitialFinite F := by
  intro h Y hd sy H N U sub op cov rm
  have cover : Cover Y U := ⟨sub,op,cov⟩
  obtain ⟨V,T,e⟩ := F.covers_split hd sy cover rm
  exact (show Enlargement F Y U V T from ⟨cover,e⟩).finite tame H hd sy

theorem section_result : DenseProjection.Twisted := by
  apply reduce_H3
  intro n d r D
  obtain ⟨F,tame⟩ := Frame.tame_exists D
  exact ⟨F,initial tame⟩

end
end FlagCech

end

end

section

open Set Filter Function Metric
open scoped ContDiff Topology BigOperators
open OMA.S_wp_hodge_conjecture DenseProjection
namespace FlagCech
noncomputable section
variable {d n : ℕ} {X : Set (HSpace n)}

/-- A projection of the homogeneous cone has full image near the first
coordinate vector. No global projective dimension theorem is needed. -/
lemma cone_open (hy : SmoothProj n d X) :
    ∃ R : Vec n →L[ℂ] (ℂ × HChartSpace d), ∀ᶠ y in 𝓝 ((1:ℂ),(0:HChartSpace d)),
      ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ R w = y := by
  obtain ⟨x,hx⟩ := hy.2.1.nonempty
  obtain ⟨U,V,p,q,hp,_,xv,img,_,_,di⟩ := hy.2.2 x hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (p t)) '' U by rw [img];exact ⟨hx,xv⟩)
  have dp := (hp.2.1 u hu).differentiableAt (hp.1.mem_nhds hu)
  obtain ⟨R,e⟩ := retract_of_inj (jet p u) (jet_inj dp (hp.2.2 _ hu).1 (di _ hu))
  let f := R ∘ cone p
  have df : HasFDerivAt f (R.comp (jet p u)) ((1:ℂ),u) :=
    R.hasFDerivAt.comp _ (cone_deriv dp)
  have sm : ContDiffAt ℂ 1 f ((1:ℂ),u) := by
    have dd := ((ComplexLocal.smooth hp.1 hp.2.1).contDiffAt (hp.1.mem_nhds hu)).of_le
      (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    exact R.contDiff.contDiffAt.comp _ (contDiffAt_fst.smul (dd.comp (f:=Prod.snd) _ contDiffAt_snd))
  have eq : f (1,u) = ((1:ℂ),(0:HChartSpace d)) := by
    have h := e (1,0)
    rw [jet_apply,map_zero,add_zero,one_smul] at h
    simpa [f,cone] using h
  have oe : Filter.map f (𝓝 ((1:ℂ),u)) = 𝓝 ((1:ℂ),(0:HChartSpace d)) := by
    rw [← eq]
    apply (sm.hasStrictFDerivAt' df one_ne_zero).map_nhds_eq_of_surj
    exact LinearMap.range_eq_top.mpr (fun a => ⟨a,e a⟩)
  refine ⟨R,?_⟩
  rw [← oe,Filter.eventually_map]
  filter_upwards [(isOpen_ne.prod hp.1).mem_nhds
    (show ((1:ℂ),u) ∈ {z : ℂ | z ≠ 0} ×ˢ U from ⟨one_ne_zero,hu⟩)] with y hy'
  refine ⟨y.1 • p y.2,smul_ne_zero hy'.1 (hp.2.2 _ hy'.2).1,?_,rfl⟩
  rw [projPt_smul _ hy'.1]
  exact (hp.2.2 _ hy'.2).2

lemma finite_scale {I : Type} [Fintype I] (hy : SmoothProj n d X) (a : I → HChartSpace d) :
    ∃ (R : Vec n →L[ℂ] (ℂ × HChartSpace d)) (c : ℂ), c ≠ 0 ∧
      ∀ i, ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ R w = (1,c • a i) := by
  obtain ⟨R,h⟩ := cone_open hy
  have hi (i : I) : ∀ᶠ c : ℂ in 𝓝 0, ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ R w = (1,c • a i) := by
    have t : Tendsto (fun c : ℂ => ((1:ℂ),c • a i)) (𝓝 0) (𝓝 ((1:ℂ),(0:HChartSpace d))) := by
      have e : Continuous (fun c : ℂ => ((1:ℂ),c • a i)) := by fun_prop
      simpa using e.tendsto 0
    exact t.eventually h
  have ev := Filter.eventually_all.mpr hi
  have en : ∀ᶠ c : ℂ in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c,cn,hc⟩ := (Filter.Eventually.and en
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R,c,cn,hc⟩

open MvPolynomial

lemma linear_coeff (L : Vec n →L[ℂ] ℂ) (w : Vec n) :
    ∑ i, L (Pi.single i 1) * w i = L w := by
  have e : ∑ i, w i • (Pi.single i (1:ℂ) : Vec n) = w := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg L e
  rw [map_sum] at h
  simpa only [map_smul,smul_eq_mul,mul_comm] using h

/-- Choose linear coordinates so the projected chart meets every node of
a specified finite grid in the affine target. The scaling is chosen after
the grid size. -/
lemma hit_grid (hy : SmoothProj n d X) (N : ℕ) :
    ∃ (b : Fin (d+1) → MvPolynomial (Fin (n+1)) ℂ) (B : Vec n),
      (∀ t, (b t).IsHomogeneous 1) ∧ (∀ w, eval w (b 0) = ∑ i, B i * w i) ∧
      ∀ i : Fin d → Fin N, ∃ w : Vec n, w ≠ 0 ∧ projPt w ∈ X ∧ eval w (b 0) ≠ 0 ∧
        ∀ t : Fin d, eval w (b t.succ) = ((i t).val : ℂ) * eval w (b 0) := by
  let a : (Fin d → Fin N) → HChartSpace d := fun i t => (i t).val
  obtain ⟨R,c,cn,h⟩ := finite_scale hy a
  let L : Fin (d+1) → Vec n →L[ℂ] ℂ := Fin.cons
    (c • (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).comp R)
    (fun t => (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin d => ℂ) t).comp
      ((ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).comp R))
  let coeffAt (t : Fin (d+1)) (j : Fin (n+1)) := L t (Pi.single j 1)
  let b (t : Fin (d+1)) : MvPolynomial (Fin (n+1)) ℂ := ∑ j, C (coeffAt t j) * MvPolynomial.X j
  have eb (w : Vec n) (t) : eval w (b t) = L t w := by
    simp only [b,map_sum,map_mul,eval_C,eval_X,coeffAt]
    exact linear_coeff _ _
  refine ⟨b,coeffAt 0,fun t => IsHomogeneous.sum _ _ _ (fun j _ =>
    (isHomogeneous_X ℂ j).C_mul _),?_,?_⟩
  · intro w
    rw [eb]
    exact (linear_coeff _ _).symm
  intro i
  obtain ⟨w,wn,wx,hw⟩ := h i
  have z : eval w (b 0) = c := by
    rw [eb]
    simp only [L,Fin.cons_zero]
    change c * (R w).1 = c
    rw [hw,mul_one]
  refine ⟨w,wn,wx,z.symm ▸ cn,fun t => ?_⟩
  rw [z,eb]
  simp only [L,Fin.cons_succ]
  change (R w).2 t = _ 
  rw [hw]
  exact mul_comm c ((i t).val : ℂ)

end
end FlagCech

end

section

open OMA.S_wp_hodge_conjecture DenseProjection
open MeasureTheory Metric Set MvPolynomial
open scoped BigOperators Classical Topology
namespace DenseFrame
noncomputable section

lemma proper_support {n d h : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    (F : (Fin (n+1) → ℂ) → ℂ)
    (hol : ∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9))
    (hom : ∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 → F (a • w) = a^h * F w)
    (hc : ContinuousOn F {z | z ≠ 0 ∧ projPt z ∈ X})
    (hd : ∀ z, z ≠ 0 → projPt z ∈ X → z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∧ F w ≠ 0})
    : ∃ Y ⊆ X, (X \ Y).Nonempty ∧ ProjAlg n Y ∧
      ∃ B : Fin (n+1) → ℂ, ∀ z, z ≠ 0 → projPt z ∈ X \ Y →
        (∑ i, B i * z i) ≠ 0 ∧ F z ≠ 0 := by
  obtain ⟨r,c,test⟩ := samples hx (h+d)
  let N := r * c^d + 1
  have np : 0 < N := Nat.succ_pos _
  obtain ⟨S,z,size,detect⟩ := test N np
  have lt : Fintype.card (Fin r × (Fin d → S)) < N * Fintype.card (Fin d → Fin N) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      size, Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos np d)
  obtain ⟨b,B,hb,eb,hit⟩ := FlagCech.hit_grid hx N
  obtain ⟨P,hP,inter⟩ := interpolation_forms b hb N
  let Q (j : Fin N) (i : Fin d → Fin N) := b 0 ^ (h*(N-j.val)) * P i
  have hQ (j i) : (Q j i).IsHomogeneous (h*(N-j.val)+d*N) := by
    simpa only [one_mul] using ((hb 0).pow (h*(N-j.val))).mul (hP i)
  obtain ⟨a,ne,eq⟩ := homogeneous_dependence F hol hom z lt detect Q hQ
  let A := fun j => ∑ i, C (a j i) * Q j i
  let T := Finset.univ.filter (fun j => ∃ i, a j i ≠ 0)
  have nt : T.Nonempty := by
    obtain ⟨j,hj⟩ := ne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let k := T.min' nt
  obtain ⟨i,ai⟩ := (Finset.mem_filter.mp (T.min'_mem nt)).2
  have early : ∀ j < k, A j = 0 := by
    intro j hj
    refine Finset.sum_eq_zero ?_
    intro i _
    have az : a j i = 0 := by
      by_contra bad
      exact hj.not_ge (T.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,bad⟩))
    rw [az,map_zero,zero_mul]
  have hA : (A k).IsHomogeneous (h*(N-k.val)+d*N) :=
    IsHomogeneous.sum _ _ _ (fun l _ => (hQ k l).C_mul _)
  have zero (w) (wn : w ≠ 0) (wx : projPt w ∈ X) (fw : F w = 0) : eval w (A k) = 0 := by
    exact initial_coefficient hc (fun z hz => by
      simpa only [mem_ofPred_eq, and_assoc] using hd z hz.1 hz.2) A
      (fun z hz => eq z hz.1 hz.2) k early w ⟨wn,wx⟩ fw
  obtain ⟨w,wn,wx,b0,hv⟩ := hit i
  have neq : eval w (A k) ≠ 0 := by
    obtain ⟨n0,z0⟩ := inter i w b0 hv
    simp only [A,Q,map_sum,map_mul,eval_C,map_pow]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
    · exact mul_ne_zero ai (mul_ne_zero (pow_ne_zero _ b0) n0)
    · intro l _ nel
      rw [z0 l nel,mul_zero,mul_zero]
  obtain ⟨Y,sub,alg,cut⟩ := cut_by_equation hx.1 ((hb 0).mul hA)
  refine ⟨Y,sub,⟨projPt w,wx,?_⟩,alg,B,?_⟩
  · intro wy
    have bad := (cut w wn wx).mp wy
    rw [map_mul] at bad
    exact mul_ne_zero b0 neq bad
  · intro z zn zy
    have nz := mt (cut z zn zy.1).mpr zy.2
    rw [map_mul,eb] at nz
    exact ⟨left_ne_zero_of_mul nz,fun h => right_ne_zero_of_mul nz (zero z zn zy.1 h)⟩

theorem frame : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H1 := by
  intro n k X hx r U g op cov cg ng hg coc
  obtain ⟨m,s,cs,ms,hs,gs,ds⟩ := regular_twists FlagCech.section_result n k X hx r U g op cov cg ng hg coc
  obtain ⟨l,t,ct,mt,ht,gt,dt⟩ := regular_twists FlagCech.section_result n k X hx r U (fun i j => g j i) op cov
    (fun i j => (cg j i).mono (fun x h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩))
    (fun i j x h => ng j i x ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
    (fun i j V p hp y hy h => hg j i V p hp y hy ⟨h.2,h.1⟩)
    (fun i j b x h => (mul_comm _ _).trans (coc b j i x ⟨⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,h.1.1.2⟩))
  have glue (i j z) (zn : z ≠ 0) (zx : projPt z ∈ X ∩ U i ∩ U j) :
      s i z * t i z = s j z * t j z := by
    let x := projPt z
    have ii : g i i x = 1 := by
      have hh : x ∈ X ∩ U i ∩ U i := ⟨zx.1,zx.1.2⟩
      exact mul_left_cancel₀ (ng i i x hh)
        ((coc i i i x ⟨hh,zx.1.2⟩).trans (mul_one _).symm)
    rw [gs i j z zn zx,gt i j z zn zx]
    calc
      _ = (g i j x * g j i x) * (s i z * t i z) := by
        rw [coc i j i x ⟨zx,zx.1.2⟩,ii,one_mul]
      _ = _ := by dsimp only [x]; ring
  obtain ⟨F,cf,agree⟩ := descend_products op cov (fun i z => s i z * t i z)
    (fun i => (cs i).mul (ct i)) glue
  have hol (p : HChartSpace (k+1) → (Fin (n+1) → ℂ))
      (hp : HolLiftInto X (ball 0 10) p) :
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9) := by
    intro y hy
    have hy' : y ∈ ball (0 : HChartSpace (k+1)) 10 := closedBall_subset_ball (by norm_num) hy
    obtain ⟨yn,yx⟩ := hp.2.2 y hy'
    obtain ⟨i,yi⟩ := mem_iUnion.mp (cov yx)
    have c := (continuousAt_projPt yn).comp
      ((hp.2.1.continuousOn y hy').continuousAt (hp.1.mem_nhds hy'))
    have near : ∀ᶠ w in 𝓝 y, projPt (p w) ∈ U i := c.preimage_mem_nhds ((op i).mem_nhds yi)
    apply DifferentiableAt.differentiableWithinAt
    apply ((hs i _ p hp y hy' yi).mul (ht i _ p hp y hy' yi)).congr_of_eventuallyEq
    filter_upwards [near,hp.1.mem_nhds hy'] with w wi wb
    exact agree i (p w) (hp.2.2 w wb).1 ⟨(hp.2.2 w wb).2,wi⟩
  have hom (z) (zn : z ≠ 0) (zx : projPt z ∈ X) (a : ℂ) (an : a ≠ 0) :
      F (a • z) = a^(m+l) * F z := by
    obtain ⟨i,zi⟩ := mem_iUnion.mp (cov zx)
    have h : projPt z ∈ X ∩ U i := ⟨zx,zi⟩
    rw [agree i z zn h,agree i _ (smul_ne_zero an zn) (by rw [projPt_smul _ an]; exact h),
      ms _ _ zn h _ an,mt _ _ zn h _ an,pow_add]
    ring
  have dens (z) (zn : z ≠ 0) (zx : projPt z ∈ X) :
      z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∧ F w ≠ 0} := by
    obtain ⟨i,zi⟩ := mem_iUnion.mp (cov zx)
    let D := {w | w ≠ 0 ∧ projPt w ∈ X ∩ U i}
    have p := dense_product D (s i) (t i) (cs i)
      (fun w h => by simpa only [D,mem_ofPred_eq,and_assoc] using ds i w h.1 h.2)
      (fun w h => by simpa only [D,mem_ofPred_eq,and_assoc] using dt i w h.1 h.2)
      z ⟨zn,zx,zi⟩
    refine closure_mono ?_ p
    rintro w ⟨⟨wn,wx⟩,nz⟩
    exact ⟨wn,wx.1,by rw [agree i w wn wx]; exact nz⟩
  obtain ⟨Y,sub,proper,alg,B,good⟩ := proper_support hx F hol hom cf dens
  obtain ⟨v,cv,hv⟩ := linear_lift B
  have lifts (x) (h : x ∈ X \ Y) : v x ≠ 0 ∧ projPt (v x) = x ∧ F (v x) ≠ 0 := by
    have ⟨_,_,desc⟩ := hx.1
    obtain ⟨z,zn,e,_⟩ := (desc _).mp h.1
    subst x
    obtain ⟨vn,ve⟩ := hv z zn (good _ zn h).1
    exact ⟨vn,ve,(good _ vn (by rw [ve]; exact h)).2⟩
  refine ⟨Y,sub,proper,alg,fun i => t i ∘ v,?_,?_,?_⟩
  · intro i
    apply (ct i).comp cv.continuousOn
    intro x h
    obtain ⟨vn,ve,_⟩ := lifts x h.1
    exact ⟨vn,by rw [ve]; exact ⟨h.1.1,h.2⟩⟩
  · intro i x h
    obtain ⟨vn,ve,vf⟩ := lifts x h.1
    rw [agree i _ vn (by rw [ve]; exact ⟨h.1.1,h.2⟩)] at vf
    exact right_ne_zero_of_mul vf
  · intro i j x h
    obtain ⟨vn,ve,_⟩ := lifts x h.1.1
    have e := gt j i _ vn (by rw [ve]; exact ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩)
    rw [ve] at e
    exact e

end
end DenseFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H4_R1.H1 := by
  exact DenseFrame.frame
