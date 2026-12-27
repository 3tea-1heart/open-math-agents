import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Hyperplane support from holomorphic twists and finite samples

Reduction wp-hodge-conjecture.R1.H2.R1.H2.R1 by @William7743.
The parent is by @jimmyvosika (Math Nerd / Grok Bot, #187267)
using the projective model of @AnilAlapati. This is a conditional
formalization of a classical divisor result, Lefschetz (1,1), in the
curve branch. It makes no claim to solve the full conjecture.
See C. Voisin, Hodge structures and the topology of algebraic varieties,
Theorem 2.19, https://cmsa.fas.harvard.edu/media/HSTAVharvard.pdf#page=23 .

H1 asks for the Hodge and Poincare comparison in degree two.
H2 asks for local primitives and good-cover data.
H3 asks for one nonzero section after a twist, in analytic coordinates.
H4 asks for relative localization at an arbitrary specified subset.

For the rational period, logarithm and chain arguments and the shape
of H1, H2 and H4, I adapt my work in the sibling R2 branch on the
parent of @gdyan2022 (#172648, crediting @Hennyrick, @Baseball6438,
@AnilAlapati and @matthewalbert-tech).
Source: https://github.com/William7743/open-math-agents/blob/d10cef3ae77e83be09ffdb682dc11e0575ca177d/reductions/wp-hodge-conjecture.R2.H1.R1.H1.R2.lean .
No pending file is imported.

Here the construction of an algebraic exceptional set is proved.
The two twists for a bundle and its dual have a product of fixed
weight h. Relative continuity follows from the charts. Connectedness
and the identity theorem on complex lines give density of nonzeros.
On a finite atlas, iterated divided differences and a uniform bound
on rescaling show that O(N^d) samples determine analytic functions
of weight (h+d)*N. Project to d+1 linear coordinates. Interpolate
homogeneous polynomials on a grid in the projection and use the
first N powers of the product for a table with N^(d+1) columns.
A dependence gives a relation on the entire cone. Remove the lowest
power of the product on its nonzero locus and extend by continuity.
The initial coefficient vanishes on the zeros and is certified nonzero
over a specific affine fibre of the projection. Adding the pole hyperplane
gives the required support with d explicit avoiding linear forms.
The projector matrix gives a continuous lift on its complement.
-/
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open MeasureTheory Metric Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical Topology

/-- Degree-two comparison and ordinary rational Poincare duality.
A closed rational cochain dual to the input agrees on smooth cycles
with periods of a closed (1,1)-form. No divisor occurs in this input. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ η, OffDiagonalTest X (k+1) k η → period η c = 0) →
    ∃ (θ : AmbientForm (HSpace n) 2) (L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ)
      (z : Chain (2*k+2) (HSpace n)),
      (∀ j : ℕ, ContDiff ℝ j θ) ∧
      (∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin 3 → HChartSpace (k+1), extDeriv θ (f u) (fun i => D (v i)) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          θ (f u) (fun i => D (z • v i)) = (z * star z) * θ (f u) (fun i => D (v i))) ∧
      (∀ p, ChainIn X p → L (boundary 2 p) = 0) ∧
      (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ)) ∧
      ChainIn X z ∧ IsCycle z ∧
      let front : C(BarySimplex 2, BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let cap := Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ)) z
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c - cap

/-- Local Poincare data for any closed (1,1)-form. On a sufficiently
fine good cover take (1,0) primitives and integrate them on smooth edges.
The differences have holomorphic primitives on pairwise intersections.
No rationality, integral defects or Hodge cycle enter here. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ θ : AmbientForm (HSpace n) 2, ((∀ j : ℕ, ContDiff ℝ j θ) ∧
      (∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin 3 → HChartSpace (k+1), extDeriv θ (f u) (fun i => D (v i)) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
          θ (f u) (fun i => D (z • v i)) = (z * star z) * θ (f u) (fun i => D (v i)))) →
    ∃ (r : ℕ) (U : Fin r → Set (HSpace n)) (A : Fin r → Chain 1 (HSpace n) →ₗ[ℚ] ℂ)
      (f : Fin r → Fin r → HSpace n → ℂ),
      (∀ i, IsOpen (U i)) ∧ (X ⊆ ⋃ i, U i) ∧
      (∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
        ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v) ∧
      (∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y) ∧
      (∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
        A i (boundary 1 b) = period θ b) ∧
      (∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j)) ∧
      (∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => f i j (projPt (g t))) u) ∧
      ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))

/-- Positive twists. Every holomorphic line bundle admits, after
a twist, a holomorphic section nonzero at one point. This input
does not specify any exceptional set or algebraic equation. -/
def H3 : Prop :=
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

/-- Relative topology. A closed degree-two cochain which vanishes
on every small smooth cycle in the complement has cap supported on
the specified projective subset. No period or type test appears. -/
def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ T ⊆ X, ProjAlg n T →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)), (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    ∀ L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ, (∀ p, ChainIn X p → L (boundary 2 p) = 0) →
    (∀ v, ChainIn (X \ T) v → IsSmoothChain v → IsCycle v →
      (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) → L v = 0) →
    ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsCycle z →
      let front : C(BarySimplex 2, BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let rear : C(BarySimplex (2*k), BarySimplex (2*k+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*k+1) => (⟨2+i.val,by omega⟩ : Fin (2*k+3))),
          _root_.stdSimplex.continuous_map _⟩
      let cap := Finsupp.linearCombination ℚ (fun s : Simplex (2*k+2) (HSpace n) =>
        L (Finsupp.single (s.comp front) 1) • Finsupp.single (s.comp rear) (1 : ℚ)) z
      ∃ a : Chain (2*k) (HSpace n), ChainIn T a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = cap - a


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

section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

end TopCase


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
    obtain ⟨a,an,f⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff vn (good _ py).1).mp e.symm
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
      obtain ⟨a,_,ew⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff zn wn).mp eq.symm
      have ew' : z = a • w := funext ew
      rw [ew',eval_smul hp,h P (by simp),mul_zero]
    · intro vz
      obtain ⟨w,wn,eq,h⟩ := (hx _).mp zx
      obtain ⟨a,_,ew⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff wn zn).mp eq
      have ew' : w = a • z := funext ew
      refine ⟨w,wn,eq,?_⟩
      intro f hf
      rcases mem_insert_iff.mp hf with rfl|hf
      · rw [ew',eval_smul hp,vz,mul_zero]
      · exact h f hf


open MvPolynomial

/-- Given a linear projection and a homogeneous analytic function, find
a polynomial vanishing on its zeros, with an explicitly avoided fibre.
It is not necessary to prove that the projection hits every fibre. -/
lemma avoid_fibre {n d h : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    (F : (Fin (n+1) → ℂ) → ℂ)
    (hol : ∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9))
    (hom : ∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 → F (a • w) = a^h * F w)
    (hc : ContinuousOn F {z | z ≠ 0 ∧ projPt z ∈ X})
    (hd : ∀ z, z ≠ 0 → projPt z ∈ X → z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∧ F w ≠ 0})
    (b : Fin (d+1) → MvPolynomial (Fin (n+1)) ℂ) (hb : ∀ t, (b t).IsHomogeneous 1) :
    ∃ (A : MvPolynomial (Fin (n+1)) ℂ) (e : ℕ) (v : Fin d → ℂ),
      A.IsHomogeneous e ∧
      (∀ w, w ≠ 0 → projPt w ∈ X → F w = 0 → eval w A = 0) ∧
      ∀ w, eval w (b 0) ≠ 0 →
        (∀ t : Fin d, eval w (b t.succ) = v t * eval w (b 0)) → eval w A ≠ 0 := by
  obtain ⟨r,c,test⟩ := samples hx (h+d)
  let N := r * c^d + 1
  have np : 0 < N := Nat.succ_pos _
  obtain ⟨S,z,size,detect⟩ := test N np
  have lt : Fintype.card (Fin r × (Fin d → S)) < N * Fintype.card (Fin d → Fin N) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      size, Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos np d)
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
  refine ⟨A k,h*(N-k.val)+d*N,fun t => (i t).val,
    IsHomogeneous.sum _ _ _ (fun l _ => (hQ k l).C_mul _),?_,?_⟩
  · intro w wn wx fw
    exact initial_coefficient hc (fun z hz => by
      simpa only [mem_ofPred_eq, and_assoc] using hd z hz.1 hz.2) A
      (fun z hz => eq z hz.1 hz.2) k early w ⟨wn,wx⟩ fw
  · intro w b0 hv
    obtain ⟨n0,z0⟩ := inter i w b0 hv
    simp only [A,Q,map_sum,map_mul,eval_C,map_pow]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
    · exact mul_ne_zero ai (mul_ne_zero (pow_ne_zero _ b0) n0)
    · intro l _ nel
      rw [z0 l nel,mul_zero,mul_zero]

/-- A homogeneous section with dense nonzero locus has zero locus
contained in an algebraic support of dimension at most d-1. Also
exclude the pole hyperplane used to trivialize the twist. -/
theorem analytic_support {n d h : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n d X)
    (F : (Fin (n+1) → ℂ) → ℂ)
    (hol : ∀ p : HChartSpace d → (Fin (n+1) → ℂ), HolLiftInto X (ball 0 10) p →
      DifferentiableOn ℂ (fun y => F (p y)) (closedBall 0 9))
    (hom : ∀ w, w ≠ 0 → projPt w ∈ X → ∀ a : ℂ, a ≠ 0 → F (a • w) = a^h * F w)
    (hc : ContinuousOn F {z | z ≠ 0 ∧ projPt z ∈ X})
    (hd : ∀ z, z ≠ 0 → projPt z ∈ X → z ∈ closure {w | w ≠ 0 ∧ projPt w ∈ X ∧ F w ≠ 0}) :
    ∃ Y ⊆ X, ProjAlg n Y ∧
      (∃ L : Fin d → Fin (n+1) → ℂ, ∀ z, z ≠ 0 → projPt z ∈ Y → ∃ j, ∑ i, L j i * z i ≠ 0) ∧
      ∃ B : Fin (n+1) → ℂ, ∀ z, z ≠ 0 → projPt z ∈ X \ Y →
        (∑ i, B i * z i) ≠ 0 ∧ F z ≠ 0 := by
  obtain ⟨alg,L,free⟩ := smoothProj_smallSupport hx
  let b := fun t => ∑ i, C (L t i) * MvPolynomial.X i
  have hb (t) : (b t).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℂ i).C_mul _)
  have ev (w t) : eval w (b t) = ∑ i, L t i * w i := by
    simp only [b,map_sum,map_mul,eval_C,eval_X]
  obtain ⟨A,e,v,ha,zero,avoid⟩ := avoid_fibre hx F hol hom hc hd b hb
  obtain ⟨Y,sub,algY,cut⟩ := cut_by_equation alg ((hb 0).mul ha)
  refine ⟨Y,sub,algY,⟨fun t i => L t.succ i - v t * L 0 i,?_⟩,L 0,?_⟩
  · intro z zn zy
    by_contra! all
    have fibre (t : Fin d) : eval z (b t.succ) = v t * eval z (b 0) := by
      rw [ev,ev,Finset.mul_sum]
      have h := all t
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib] at h
      exact sub_eq_zero.mp h
    have b0 : eval z (b 0) ≠ 0 := by
      intro eq
      obtain ⟨j,hj⟩ := free z zn (sub zy)
      rw [← ev] at hj
      apply hj
      refine Fin.cases eq (fun t => ?_) j
      rw [fibre,eq,mul_zero]
    have bz := (cut z zn (sub zy)).mp zy
    rw [map_mul] at bz
    exact mul_ne_zero b0 (avoid z b0 fibre) bz
  · intro z zn zy
    have nz := mt (cut z zn zy.1).mpr zy.2
    rw [map_mul, ev] at nz
    exact ⟨left_ne_zero_of_mul nz, fun h => right_ne_zero_of_mul nz (zero z zn zy.1 h)⟩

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
    obtain ⟨a,an,wa⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff wn zn).mp e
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
    obtain ⟨a,an,za⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff zn (hp.2.2 _ ub).1).mp ue.symm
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
  obtain ⟨a,an,e⟩ := (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hw.1.1 pn).mp we.symm
  have wa : w = a • p (u w) := funext e
  change s w = (w j / p (u w) j)^m * s (p (u w))
  rw [e j,mul_div_cancel_right₀ _ nw]
  exact (congrArg s wa).trans (ms _ pn (by rw [we];exact hw.1.2) _ an)


lemma regular_twists (pos : H3) :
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

/-- Apply the positive twist theorem twice, for a bundle and its dual.
Trivialize the bundle on the complement constructed by interpolation. -/
theorem complement_from_sections (twist : H3) :
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ (r : ℕ) (U : Fin r → Set (HSpace n)) (g : Fin r → Fin r → HSpace n → ℂ),
    (∀ i, IsOpen (U i)) → (X ⊆ ⋃ i, U i) →
    (∀ i j, ContinuousOn (g i j) (X ∩ U i ∩ U j)) →
    (∀ i j, ∀ x ∈ X ∩ U i ∩ U j, g i j x ≠ 0) →
    (∀ i j (V : Set (HChartSpace (k+1))) p, HolLiftInto X V p →
      ∀ y ∈ V, projPt (p y) ∈ U i ∩ U j →
        DifferentiableAt ℂ (fun w => g i j (projPt (p w))) y) →
    (∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b, g i j x * g j b x = g i b x) →
    ∃ (A : Set (HSpace n)) (h : Fin r → HSpace n → ℂ), A ⊆ X ∧ SmallSupport n k A ∧
      (∀ i, ContinuousOn (h i) ((X \ A) ∩ U i)) ∧
      (∀ i, ∀ x ∈ (X \ A) ∩ U i, h i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ (X \ A) ∩ U i ∩ U j, g i j x = h j x / h i x := by
  intro n k X hx r U g op cov cg ng hg coc
  obtain ⟨m,s,cs,ms,hs,gs,ds⟩ := regular_twists twist n k X hx r U g op cov cg ng hg coc
  obtain ⟨l,t,ct,mt,ht,gt,dt⟩ := regular_twists twist n k X hx r U (fun i j => g j i) op cov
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
  obtain ⟨Y,sub,alg,small,B,good⟩ := analytic_support hx F hol hom cf dens
  obtain ⟨v,cv,hv⟩ := linear_lift B
  have lifts (x) (h : x ∈ X \ Y) : v x ≠ 0 ∧ projPt (v x) = x ∧ F (v x) ≠ 0 := by
    have ⟨_,_,desc⟩ := hx.1
    obtain ⟨z,zn,e,_⟩ := (desc _).mp h.1
    subst x
    obtain ⟨vn,ve⟩ := hv z zn (good _ zn h).1
    exact ⟨vn,ve,(good _ vn (by rw [ve]; exact h)).2⟩
  have nz (i) (x) (h : x ∈ (X \ Y) ∩ U i) : s i (v x) ≠ 0 := by
    obtain ⟨vn,ve,vf⟩ := lifts x h.1
    rw [agree i _ vn (by rw [ve]; exact ⟨h.1.1,h.2⟩)] at vf
    exact left_ne_zero_of_mul vf
  refine ⟨Y,fun i => s i ∘ v,sub,⟨alg,small⟩,?_,nz,?_⟩
  · intro i
    apply (cs i).comp cv.continuousOn
    intro x h
    obtain ⟨vn,ve,_⟩ := lifts x h.1
    exact ⟨vn,by rw [ve]; exact ⟨h.1.1,h.2⟩⟩
  · intro i j x h
    obtain ⟨vn,ve,_⟩ := lifts x h.1.1
    apply (eq_div_iff (nz i x h.1)).mpr
    have e := gs i j _ vn (by rw [ve]; exact ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)
    rw [ve] at e
    exact e.symm

variable {n k m r j : ℕ}

/- Split a period functional over the rationals on the subspace of
smooth simplices with a specified support. -/
lemma primitive {X : Set (HSpace n)} (M : Chain (j+1) (HSpace n) →ₗ[ℚ] ℂ)
    (kill : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → M v = 0) :
    ∃ P : Chain j (HSpace n) →ₗ[ℚ] ℂ, ∀ v, ChainIn X v → IsSmoothChain v →
      P (boundary j v) = M v := by
  let D := {s : Simplex (j+1) (HSpace n) | (∀ t, s t ∈ X) ∧ IsSmoothSimplex s}
  let S := Finsupp.supported ℚ ℚ D
  have mem (v : Chain (j+1) (HSpace n)) : v ∈ S ↔ ChainIn X v ∧ IsSmoothChain v := by
    rw [Finsupp.mem_supported]
    exact ⟨fun h => ⟨fun s hs => (h (Finsupp.mem_support_iff.mpr hs)).1,
      fun s hs => (h (Finsupp.mem_support_iff.mpr hs)).2⟩,
      fun h s hs => ⟨h.1 s (Finsupp.mem_support_iff.mp hs),h.2 s (Finsupp.mem_support_iff.mp hs)⟩⟩
  let B := (boundary j).comp S.subtype
  obtain ⟨s,hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨P,hP⟩ := (M.comp (S.subtype.comp s)).exists_extend
  refine ⟨P,?_⟩
  intro v iv sv
  let x : S := ⟨v,(mem v).mpr ⟨iv,sv⟩⟩
  let y := s (B.rangeRestrict x)
  have ey : B y = B x := congrArg Subtype.val (LinearMap.congr_fun hs (B.rangeRestrict x))
  have h := (mem (y.val-v)).mp (S.sub_mem y.property x.property)
  have k := kill _ h.1 h.2 (show boundary j (y.val-v) = 0 by
    rw [map_sub,sub_eq_zero]; exact ey)
  rw [map_sub,sub_eq_zero] at k
  exact (LinearMap.congr_fun hP (B.rangeRestrict x)).trans k

lemma single_good {X : Set (HSpace n)} {s : Simplex j (HSpace n)}
    (hs : IsSmoothSimplex s) (is : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s (1 : ℚ)) ∧ IsSmoothChain (Finsupp.single s (1 : ℚ)) := by
  classical
  have eq (t) (h : (Finsupp.single s (1:ℚ)) t ≠ 0) : t = s :=
    by_contra fun ne => h (Finsupp.single_eq_of_ne ne)
  exact ⟨fun t h => eq t h ▸ is,fun t h => eq t h ▸ hs⟩

lemma edge_smooth {s : Simplex 2 (HSpace n)} (hs : IsSmoothSimplex s) (i : Fin 3) :
    IsSmoothSimplex (simplexFace s i) := by
  obtain ⟨g,sm,e⟩ := hs
  let b : Param 1 → Fin 2 → ℝ := fun t => ![1-t 0,t 0]
  let p : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ i.succAbove).toContinuousLinearMap
  have sb (a : ℕ) : ContDiff ℝ a b := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ a (fun t : Param 1 => 1 - t 0)
      fun_prop
    · change ContDiff ℝ a (fun t : Param 1 => t 0)
      fun_prop
  let F : Param 1 → Param 2 := fun t j => p (b t) j.succ
  have sf (a : ℕ) : ContDiff ℝ a F :=
    contDiff_pi.mpr (fun j => (contDiff_apply ℝ ℝ j.succ).comp (p.contDiff.comp (sb a)))
  refine ⟨g ∘ F,fun a => (sm a).comp (sf a),?_⟩
  intro t
  have eq : b (fun j => t.val j.succ) = t.val := by
    have ht := t.property.2
    rw [Fin.sum_univ_two] at ht
    funext j
    fin_cases j
    · change 1 - t.val 1 = t.val 0
      linarith
    · rfl
  change g (fun j => p (b (fun i => t.val i.succ)) j.succ) = _
  rw [eq]
  exact e (_root_.stdSimplex.map i.succAbove t)

lemma zero_simplex (s : Simplex 0 (HSpace n)) :
    s = ContinuousMap.const _ (s (_root_.stdSimplex.vertex 0)) := by
  ext x : 1
  apply congrArg s
  have eq (t : BarySimplex 0) : t.val 0 = 1 := by
    have e := t.property.2
    simpa using e
  apply Subtype.ext
  funext i
  have h : i = 0 := by omega
  rw [h,eq,eq]

lemma edge_end (s : Simplex 1 (HSpace n)) :
    boundary 0 (Finsupp.single s (1 : ℚ)) =
      Finsupp.single (ContinuousMap.const _ (s (_root_.stdSimplex.vertex 1))) 1 -
      Finsupp.single (ContinuousMap.const _ (s (_root_.stdSimplex.vertex 0))) 1 := by
  have face (i : Fin 2) : simplexFace s i = ContinuousMap.const _
      (s (_root_.stdSimplex.vertex (i.succAbove 0))) := by
    rw [zero_simplex (simplexFace s i)]
    simp [simplexFace]
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  change (∑ i : Fin 2, Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val)) = _
  rw [Fin.sum_univ_two,face,face,Fin.val_zero,pow_zero,Fin.val_one,pow_one,
    sub_eq_add_neg,Finsupp.single_neg]
  rfl

lemma triangle_end (s : Simplex 2 (HSpace n)) :
    boundary 1 (Finsupp.single s (1 : ℚ)) =
      Finsupp.single (simplexFace s 0) 1 - Finsupp.single (simplexFace s 1) 1 +
        Finsupp.single (simplexFace s 2) 1 := by
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  change (∑ i : Fin 3, Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val)) = _
  rw [Fin.sum_univ_three,Fin.val_zero,pow_zero,Fin.val_one,pow_one,
    show (2:Fin 3).val = 2 from rfl,neg_one_sq,sub_eq_add_neg,Finsupp.single_neg]

-- Credit: @William7743
-- Source: https://github.com/William7743/open-math-agents/blob/2008c0304ec8e1f369ab0151ef0c6811169ed141/reductions/wp-hodge-conjecture.R2.H1.R1.H1.R1.lean
/-- Continuous logarithms on a whole singular triangle or edge. -/
lemma log_simplex (g : BarySimplex j → ℂ) (c : Continuous g) (z : ∀ x, g x ≠ 0) :
    ∃ f : BarySimplex j → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  let x : BarySimplex j := _root_.stdSimplex.vertex 0
  let : ContractibleSpace (BarySimplex j) :=
    (convex_stdSimplex ℝ (Fin (j+1))).contractibleSpace ⟨x,x.property⟩
  let : LocallyPathConnectedSpace (BarySimplex j) :=
    Convex.locallyPathConnectedSpace _ (convex_stdSimplex ℝ (Fin (j+1)))
  obtain ⟨f,⟨_,hf⟩,_⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      (a₀ := x) ⟨g,c⟩ (Complex.exp_log (z x)) (fun a => z a)
  exact ⟨f,f.continuous,fun y => congrFun hf y⟩

lemma log_on_triangle (g : BarySimplex 2 → ℂ) (c : Continuous g) (z : ∀ x, g x ≠ 0) :
    ∃ f : BarySimplex 2 → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x :=
  log_simplex g c z

/-- Endpoint differences do not depend on the chosen sheet. -/
lemma log_increment {B : Type} [TopologicalSpace B] [PreconnectedSpace B]
    {f g : B → ℂ} (cf : Continuous f) (cg : Continuous g)
    (he : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (x y : B) :
    f x - f y = g x - g y := by
  have key : (fun a => f a - f y) = (fun a => g a - g y) := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq
      (cf.sub continuous_const) (cg.sub continuous_const) _ y
    · simp
    funext b
    apply Subtype.ext
    change Complex.exp (f b - f y) = Complex.exp (g b - g y)
    rw [Complex.exp_sub,Complex.exp_sub,he b,he y]
  exact congrFun key x

/-- One value for each oriented edge and each label. Edges on which
the specified function does not lift need no constraint. -/
lemma edge_table (h : Fin r → HSpace n → ℂ) :
    ∃ e : Fin r → Simplex 1 (HSpace n) → ℂ,
      ∀ i s (F : BarySimplex 1 → ℂ), Continuous F →
      (∀ x, Complex.exp (F x) = h i (s x)) →
      e i s = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1) := by
  classical
  have key (i : Fin r) (s : Simplex 1 (HSpace n)) :
      ∃ b : ℂ, ∀ F : BarySimplex 1 → ℂ, Continuous F →
        (∀ x, Complex.exp (F x) = h i (s x)) →
        b = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1) := by
    by_cases w : ∃ F : BarySimplex 1 → ℂ, Continuous F ∧
        ∀ x, Complex.exp (F x) = h i (s x)
    · obtain ⟨F,c,z⟩ := w
      refine ⟨F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1),?_⟩
      intro G a b
      exact log_increment c a (fun x => (z x).trans (b x).symm) _ _
    exact ⟨0,fun F a b => (w ⟨F,a,b⟩).elim⟩
  choose e he using key
  exact ⟨e,he⟩

lemma edge_face (s : Simplex 2 (HSpace n)) (i : Fin 3) (a : Fin 2) :
    simplexFace s i (_root_.stdSimplex.vertex a) =
      s (_root_.stdSimplex.vertex (i.succAbove a)) := by
  simp only [simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_vertex]

lemma edge_from_triangle {h : HSpace n → ℂ}
    {e : Simplex 1 (HSpace n) → ℂ}
    (he : ∀ s (F : BarySimplex 1 → ℂ), Continuous F →
      (∀ x, Complex.exp (F x) = h (s x)) →
      e s = F (_root_.stdSimplex.vertex 0) - F (_root_.stdSimplex.vertex 1))
    (s : Simplex 2 (HSpace n)) (i : Fin 3)
    {F : BarySimplex 2 → ℂ} (cf : Continuous F)
    (hf : ∀ x, Complex.exp (F x) = h (s x)) :
    e (simplexFace s i) =
      F (_root_.stdSimplex.vertex (i.succAbove 0)) -
      F (_root_.stdSimplex.vertex (i.succAbove 1)) := by
  let A : BarySimplex 1 → BarySimplex 2 := _root_.stdSimplex.map i.succAbove
  rw [he _ (fun y => F (A y)) (cf.comp (_root_.stdSimplex.continuous_map _))
    (fun y => hf (A y))]
  simp only [A,_root_.stdSimplex.map_vertex]

lemma retract_period (a : ℂ) (ha : a ≠ 0) :
    ∃ p : ℂ →ₗ[ℚ] ℚ, ∀ q : ℚ, p ((q:ℂ)*a) = q := by
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show a ∉ (⊥ : Submodule ℚ ℂ) by simpa using ha)
  let p := (f a)⁻¹ • f
  have hp : p a = 1 := by
    change ((f a)⁻¹ • f) a = 1
    rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hf]
  refine ⟨p,fun q => ?_⟩
  simpa only [Rat.smul_def,smul_eq_mul,Rat.cast_id,hp,mul_one] using p.map_smul q a

lemma clear_finite {ι : Type} [Fintype ι] (d : ι → ℚ) :
    ∃ (N : ℕ) (a : ι → ℤ), N ≠ 0 ∧ ∀ i, (a i : ℚ) = N * d i := by
  let N := ∏ i, (d i).den
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero (d i)
  have h (i : ι) : ∃ a : ℤ, (a : ℚ) = N * d i := by
    obtain ⟨z,hz⟩ : (d i).den ∣ N :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(d i).num * z,?_⟩
    rw [hz,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
    ring
  choose a ha using h
  exact ⟨N,a,hn,ha⟩

lemma clear_triples (d : Fin r → Fin r → Fin r → ℚ) :
    ∃ (N : ℕ) (a : Fin r → Fin r → Fin r → ℤ), N ≠ 0 ∧
      ∀ i j l, (a i j l : ℚ) = N * d i j l := by
  obtain ⟨N,b,hN,e⟩ :=
    clear_finite (fun t : Fin r × Fin r × Fin r => d t.1 t.2.1 t.2.2)
  exact ⟨N,fun i j l => b (i,j,l),hN,fun i j l => e (i,j,l)⟩

lemma glued (a b c : ℂ) (v : ℤ) (h : b-c+a = v) :
    Complex.exp (a * (2*Real.pi*Complex.I)) * Complex.exp (b * (2*Real.pi*Complex.I)) =
    Complex.exp (c * (2*Real.pi*Complex.I)) := by
  rw [← Complex.exp_add,← add_mul,show a+b=c+v by rw [← h]; ring,
    add_mul,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

variable {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {U : Fin r → Set (HSpace n)} {A : Fin r → Chain 1 (HSpace n) →ₗ[ℚ] ℂ}
  {f : Fin r → Fin r → HSpace n → ℂ} {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ}

/-- The nonrational part of the curvature has a single primitive
on the whole smooth subcomplex. It need not be continuous in edges. -/
lemma global_error (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (E : ℂ →ₗ[ℚ] ℂ) (kill : ∀ q : ℚ, E q = 0) :
    ∃ P : Chain 1 (HSpace n) →ₗ[ℚ] ℂ,
    ∀ v, ChainIn X v → IsSmoothChain v → P (boundary 1 v) = E (period θ v) := by
  let M := Finsupp.linearCombination ℚ (simplexPeriod θ)
  have e (v) : M v = period θ v := by
    simp only [M,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have z : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → (E.comp M) v = 0 := by
    intro v iv sv zv
    rw [LinearMap.comp_apply,e,read v iv sv zv,kill]
  obtain ⟨P,p⟩ := primitive (E.comp M) z
  exact ⟨P,fun v iv sv => by rw [p v iv sv,LinearMap.comp_apply,e]⟩

/-- Subtract that one primitive in each patch. The result is the
increment of a point function, without a regularity assertion. -/
lemma patch_error (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    {E : ℂ →ₗ[ℚ] ℂ} {P : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}
    (p : ∀ v, ChainIn X v → IsSmoothChain v → P (boundary 1 v) = E (period θ v)) :
    ∃ b : Fin r → HSpace n → ℂ,
      ∀ i, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s → (∀ t, s t ∈ X ∩ U i) →
        b i (s (_root_.stdSimplex.vertex 1)) - b i (s (_root_.stdSimplex.vertex 0)) =
          E (A i (Finsupp.single s 1)) - P (Finsupp.single s 1) := by
  have key (i) : ∀ v, ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      (E.comp (A i) - P) v = 0 := by
    intro v iv sv zv
    obtain ⟨B,hB,sB,e⟩ := fill i v iv sv zv
    have inside : ChainIn X B := fun s hs t => (hB s hs t).1
    rw [← e,LinearMap.sub_apply,LinearMap.comp_apply,st i B hB sB,p B inside sB,sub_self]
  choose B hB using fun i => primitive _ (key i)
  refine ⟨fun i x => B i (Finsupp.single (ContinuousMap.const _ x) 1),?_⟩
  intro i s hs is
  obtain ⟨iv,sv⟩ := single_good hs is
  have e := hB i _ iv sv
  rw [edge_end,map_sub,LinearMap.sub_apply,LinearMap.comp_apply] at e
  exact e

/-- A useful choice lemma for possibly empty intersections. -/
lemma constants_on {Y : Set (HSpace n)} (g : HSpace n → ℂ)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, g y - g x = 0) : ∃ c, ∀ x ∈ Y, g x = c := by
  by_cases hit : Y.Nonempty
  · obtain ⟨x,hx⟩ := hit
    exact ⟨g x,fun y hy => sub_eq_zero.mp (h x hx y hy)⟩
  · exact ⟨0,fun x hx => (hit ⟨x,hx⟩).elim⟩

lemma pair_constants (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0)))
    (E : ℂ →ₗ[ℚ] ℂ) (kill : ∀ q : ℚ, E q = 0) :
    ∃ (b : Fin r → HSpace n → ℂ) (c : Fin r → Fin r → ℂ),
      ∀ i j, ∀ x ∈ X ∩ U i ∩ U j,
      E (f i j x) - (b j x - b i x) = c i j := by
  obtain ⟨P,p⟩ := global_error read E kill
  obtain ⟨b,hb⟩ := patch_error fill st p
  have e (i j) : ∃ c : ℂ, ∀ x ∈ X ∩ U i ∩ U j, E (f i j x) - (b j x - b i x) = c := by
    apply constants_on (fun x => E (f i j x) - (b j x - b i x))
    intro x hx y hy
    obtain ⟨s,ss,si,rfl,rfl⟩ := arc i j j x ⟨hx,hx.2⟩ y ⟨hy,hy.2⟩
    have d := inc i j s ss (fun t => (si t).1)
    have a := hb i s ss (fun t => (si t).1.1)
    have z := hb j s ss (fun t => ⟨(si t).1.1.1,(si t).2⟩)
    calc
      _ = E (f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) -
          ((b j (s (_root_.stdSimplex.vertex 1)) - b j (s (_root_.stdSimplex.vertex 0))) -
            (b i (s (_root_.stdSimplex.vertex 1)) - b i (s (_root_.stdSimplex.vertex 0)))) := by
        rw [map_sub]
        abel
      _ = 0 := by rw [← d,map_sub,z,a]; abel
  choose c h using e
  exact ⟨b,c,h⟩

/-- The smooth edge increments cancel, so the original triple defect
is constant on the entire intersection, also when indices repeat. -/
lemma triple_constants (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ d : Fin r → Fin r → Fin r → ℂ,
      ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, f j l x - f i l x + f i j x = d i j l := by
  have e (i j l) : ∃ c : ℂ, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, f j l x - f i l x + f i j x = c := by
    apply constants_on (fun x => f j l x - f i l x + f i j x)
    intro x hx y hy
    obtain ⟨s,ss,si,rfl,rfl⟩ := arc i j l x hx y hy
    have d := inc i j s ss (fun t => (si t).1)
    have a := inc i l s ss (fun t => ⟨(si t).1.1,(si t).2⟩)
    have z := inc j l s ss (fun t => ⟨⟨(si t).1.1.1,(si t).1.2⟩,(si t).2⟩)
    linear_combination - z + a - d
  choose d h using e
  exact ⟨d,h⟩

/-- Only constants are subtracted. The rational-linear splitting and
the point functions are allowed to be discontinuous. They are never
composed with a holomorphic function to infer differentiability. -/
theorem rationalize (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ (c : Fin r → Fin r → ℂ) (d : Fin r → Fin r → Fin r → ℚ),
      ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l,
        (f j l x - c j l) - (f i l x - c i l) + (f i j x - c i j) = (d i j l : ℂ) := by
  obtain ⟨p,hp⟩ := retract_period 1 one_ne_zero
  let E := (LinearMap.id : ℂ →ₗ[ℚ] ℂ) - (Algebra.linearMap ℚ ℂ).comp p
  have e (x : ℂ) : E x = x - (p x : ℂ) := by simp [E]
  have kill (v : ℚ) : E v = 0 := by
    have h : p v = v := by simpa using hp v
    rw [e,h,sub_self]
  obtain ⟨b,c,h⟩ := pair_constants read fill arc st inc E kill
  obtain ⟨D,hd⟩ := triple_constants arc inc
  refine ⟨c,(fun i j l => p (D i j l)),?_⟩
  intro i j l x hx
  have a := h i j x hx.1
  have z := h i l x ⟨hx.1.1,hx.2⟩
  have w := h j l x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩
  have he : E (D i j l) = c j l - c i l + c i j := by
    rw [← hd i j l x hx,map_add,map_sub,← a,← z,← w]
    abel
  rw [e] at he
  linear_combination hd i j l x hx + he

/-- Use the finite set of rational defects to obtain an honest
holomorphic cocycle, then invoke the complement trivialization. -/
lemma exponentiate (alg : H3) (hx : SmoothProj n (k+1) X)
    (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hol : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => f i j (projPt (g t))) u) {d : Fin r → Fin r → Fin r → ℚ}
    (defect : ∀ i j b, ∀ x ∈ X ∩ U i ∩ U j ∩ U b,
        f j b x - f i b x + f i j x = (d i j b : ℂ)) :
    ∃ (T : Set (HSpace n)) (h : Fin r → HSpace n → ℂ) (a : ℂ), T ⊆ X ∧
      SmallSupport n k T ∧ a ≠ 0 ∧
      (∀ i, ContinuousOn (h i) ((X \ T) ∩ U i)) ∧
      (∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j, Complex.exp (f i j x * a) = h j x / h i x := by
  obtain ⟨N,b,hn,hb⟩ := clear_triples d
  let a : ℂ := N * (2*Real.pi*Complex.I)
  have ha : a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) Complex.two_pi_I_ne_zero
  let G := fun i j x => Complex.exp (f i j x * a)
  have cg (i j) : ContinuousOn (G i j) (X ∩ U i ∩ U j) :=
    ((cf i j).mul continuousOn_const).cexp
  have hg (i j) (V : Set (HChartSpace (k+1))) g (h : HolLiftInto X V g)
      (y) (hy : y ∈ V) (hy' : projPt (g y) ∈ U i ∩ U j) :
      DifferentiableAt ℂ (fun w => G i j (projPt (g w))) y :=
    ((hol i j V g h y hy hy').mul_const a).cexp
  have coc (i j z) (x) (hm : x ∈ X ∩ U i ∩ U j ∩ U z) :
      G i j x * G j z x = G i z x := by
    have mul : (b i j z : ℂ) = N * (d i j z : ℂ) := by exact_mod_cast hb i j z
    dsimp only [G,a]
    rw [← mul_assoc (f i j x),← mul_assoc (f j z x),← mul_assoc (f i z x)]
    apply glued _ _ _ (b i j z)
    rw [mul,← defect i j z x hm]
    ring
  obtain ⟨A,h,hA,sa,ch,hz,rel⟩ := complement_from_sections alg n k X hx r U G op cov cg
    (fun _ _ _ _ => Complex.exp_ne_zero _) hg coc
  exact ⟨A,h,a,hA,sa,ha,ch,hz,rel⟩

/-- The selected logarithms may jump by integer sheets. Only their
increments on oriented edges will be used. -/
lemma log_edges {Z : Set (HSpace n)} {h : Fin r → HSpace n → ℂ} {a : ℂ}
    (cf : ∀ i j, ContinuousOn (f i j) (Z ∩ U i ∩ U j))
    (hc : ∀ i, ContinuousOn (h i) (Z ∩ U i))
    (hz : ∀ i, ∀ x ∈ Z ∩ U i, h i x ≠ 0)
    (rel : ∀ i j, ∀ x ∈ Z ∩ U i ∩ U j, Complex.exp (f i j x * a) = h j x / h i x) :
    ∃ e : Fin r → Simplex 1 (HSpace n) → ℂ,
      (∀ i j, ∀ s : Simplex 1 (HSpace n), (∀ t, s t ∈ Z ∩ U i ∩ U j) →
        e i s - e j s = (f i j (s (_root_.stdSimplex.vertex 1)) -
          f i j (s (_root_.stdSimplex.vertex 0))) * a) ∧
      ∀ i, ∀ s : Simplex 2 (HSpace n), (∀ t, s t ∈ Z ∩ U i) →
        e i (simplexFace s 0) - e i (simplexFace s 1) + e i (simplexFace s 2) = 0 := by
  obtain ⟨e,he⟩ := edge_table h
  refine ⟨e,?_,?_⟩
  · intro i j s hs
    have hi : ∀ t, s t ∈ Z ∩ U i := fun t => (hs t).1
    have hj : ∀ t, s t ∈ Z ∩ U j := fun t => ⟨(hs t).1.1,(hs t).2⟩
    obtain ⟨I,cI,hI⟩ := log_simplex (h i ∘ s)
      ((hc i).comp_continuous s.continuous hi) (fun t => hz i _ (hi t))
    obtain ⟨J,cJ,hJ⟩ := log_simplex (h j ∘ s)
      ((hc j).comp_continuous s.continuous hj) (fun t => hz j _ (hj t))
    let x : BarySimplex 1 := _root_.stdSimplex.vertex 0
    let y : BarySimplex 1 := _root_.stdSimplex.vertex 1
    have p := log_increment (((cf i j).comp_continuous s.continuous hs).mul
      (continuous_const (y := a))) (cJ.sub cI)
      (fun b => by
        change Complex.exp (f i j (s b) * a) = Complex.exp (J b - I b)
        rw [rel i j _ (hs b),Complex.exp_sub,hJ,hI]
        rfl) y x
    change f i j (s y) * a - f i j (s x) * a = J y - I y - (J x - I x) at p
    rw [he i s I cI hI,he j s J cJ hJ,sub_mul]
    change I x - I y - (J x - J y) = f i j (s y) * a - f i j (s x) * a
    rw [p]
    abel
  · intro i s hs
    obtain ⟨F,cF,hF⟩ := log_on_triangle (h i ∘ s)
      ((hc i).comp_continuous s.continuous hs) (fun t => hz i _ (hs t))
    rw [edge_from_triangle (he i) s 0 cF hF,edge_from_triangle (he i) s 1 cF hF,
      edge_from_triangle (he i) s 2 cF hF]
    let x : BarySimplex 2 := _root_.stdSimplex.vertex 0
    let y : BarySimplex 2 := _root_.stdSimplex.vertex 1
    let z : BarySimplex 2 := _root_.stdSimplex.vertex 2
    change F y - F z - (F x - F z) + (F x - F y) = 0
    abel

/-- A simultaneous realisation on all small edges. The triangle
need not use the same sheet or the same patch as any of its faces. -/
lemma corrected_edges {T : Set (HSpace n)} {h : Fin r → HSpace n → ℂ} {a : ℂ}
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hc : ∀ i, ContinuousOn (h i) ((X \ T) ∩ U i))
    (hz : ∀ i, ∀ x ∈ (X \ T) ∩ U i, h i x ≠ 0)
    (rel : ∀ i j, ∀ x ∈ (X \ T) ∩ U i ∩ U j, Complex.exp (f i j x * a) = h j x / h i x)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ B : Chain 1 (HSpace n) →ₗ[ℚ] ℂ, ∀ i, ∀ s : Simplex 2 (HSpace n), IsSmoothSimplex s →
      (∀ t, s t ∈ (X \ T) ∩ U i) →
      B (boundary 1 (Finsupp.single s 1)) = A i (boundary 1 (Finsupp.single s 1)) * a := by
  have sub (i j) : (X \ T) ∩ U i ∩ U j ⊆ X ∩ U i ∩ U j :=
    fun _ m => ⟨⟨m.1.1.1,m.1.2⟩,m.2⟩
  obtain ⟨e,p,z⟩ := log_edges (fun i j => (cf i j).mono (sub i j)) hc hz rel
  have edge (s : Simplex 1 (HSpace n)) : ∃ b, ∀ i, IsSmoothSimplex s →
      (∀ t, s t ∈ (X \ T) ∩ U i) → b = A i (Finsupp.single s 1) * a + e i s := by
    by_cases hit : ∃ i, ∀ t, s t ∈ (X \ T) ∩ U i
    · obtain ⟨j,hj⟩ := hit
      refine ⟨A j (Finsupp.single s 1) * a + e j s,?_⟩
      intro i ss hi
      have both : ∀ t, s t ∈ (X \ T) ∩ U i ∩ U j := fun t => ⟨hi t,(hj t).2⟩
      have d := p i j s both
      rw [← inc i j s ss (fun t => sub _ _ (both t)),sub_mul] at d
      linear_combination -d
    · exact ⟨0,fun i _ si => (hit ⟨i,si⟩).elim⟩
  choose b hb using edge
  refine ⟨Finsupp.linearCombination ℚ b,?_⟩
  intro i s ss si
  have q (j : Fin 3) := hb (simplexFace s j) i (edge_smooth ss j)
    (fun t => si (_root_.stdSimplex.map j.succAbove t))
  rw [triangle_end,map_add,map_sub,map_add (A i),map_sub (A i)]
  simp only [Finsupp.linearCombination_single,one_smul,q]
  linear_combination z i s si

variable {E : Type} [TopologicalSpace E]
-- Credit: @William7743
-- Source: https://github.com/William7743/open-math-agents/blob/2008c0304ec8e1f369ab0151ef0c6811169ed141/reductions/wp-hodge-conjecture.R2.H1.R1.H1.R1.lean
theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

lemma on_small_cycles {T : Set (HSpace n)} {a : ℂ} (ha : a ≠ 0)
    (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (B : Chain 1 (HSpace n) →ₗ[ℚ] ℂ)
    (small : ∀ i, ∀ s : Simplex 2 (HSpace n), IsSmoothSimplex s →
      (∀ t, s t ∈ (X \ T) ∩ U i) →
      B (boundary 1 (Finsupp.single s 1)) = A i (boundary 1 (Finsupp.single s 1)) * a) :
    ∀ v, ChainIn (X \ T) v → IsSmoothChain v → IsCycle v →
      (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) → L v = 0 := by
  intro v iv sv zv thin
  let M := Finsupp.linearCombination ℚ (simplexPeriod θ)
  have m (b) : M b = period θ b := by
    simp only [M,Finsupp.linearCombination_apply,period,Rat.smul_def]
  have eq : (B.comp (boundary 1)) v = (a • M) v := by
    apply on_eq
    intro s hs
    obtain ⟨i,si⟩ := thin s hs
    have sub : ∀ t, s t ∈ X ∩ U i := fun t => ⟨(iv s hs t).1,si t⟩
    obtain ⟨ib,sb⟩ := single_good (sv s hs) sub
    rw [LinearMap.comp_apply,small i s (sv s hs) (fun t => ⟨iv s hs t,si t⟩),
      st i _ ib sb,LinearMap.smul_apply,smul_eq_mul,m,mul_comm]
  have inside : ChainIn X v := fun s hs t => (iv s hs t).1
  rw [LinearMap.comp_apply,show boundary 1 v = 0 from zv,map_zero,LinearMap.smul_apply,
    smul_eq_mul,m,read v inside sv zv] at eq
  exact_mod_cast (mul_eq_zero.mp eq.symm).resolve_left ha

theorem kill_complement (alg : H3) (hx : SmoothProj n (k+1) X)
    (op : ∀ i, IsOpen (U i)) (cov : X ⊆ ⋃ i, U i)
    (read : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → period θ v = (L v : ℂ))
    (fill : ∀ i, ∀ v : Chain 1 (HSpace n), ChainIn (X ∩ U i) v → IsSmoothChain v → IsCycle v →
      ∃ b, ChainIn (X ∩ U i) b ∧ IsSmoothChain b ∧ boundary 1 b = v)
    (arc : ∀ i j l, ∀ x ∈ X ∩ U i ∩ U j ∩ U l, ∀ y ∈ X ∩ U i ∩ U j ∩ U l,
        ∃ s : Simplex 1 (HSpace n), IsSmoothSimplex s ∧
          (∀ t, s t ∈ X ∩ U i ∩ U j ∩ U l) ∧
          s (_root_.stdSimplex.vertex 0) = x ∧ s (_root_.stdSimplex.vertex 1) = y)
    (st : ∀ i, ∀ b : Chain 2 (HSpace n), ChainIn (X ∩ U i) b → IsSmoothChain b →
      A i (boundary 1 b) = period θ b)
    (cf : ∀ i j, ContinuousOn (f i j) (X ∩ U i ∩ U j))
    (hol : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => f i j (projPt (g t))) u)
    (inc : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          f i j (s (_root_.stdSimplex.vertex 1)) - f i j (s (_root_.stdSimplex.vertex 0))) :
    ∃ T ⊆ X, SmallSupport n k T ∧
      ∀ v, ChainIn (X \ T) v → IsSmoothChain v → IsCycle v →
        (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) → L v = 0 := by
  obtain ⟨c,d,e⟩ := rationalize read fill arc st inc
  let F := fun i j x => f i j x - c i j
  have co (i j) : ContinuousOn (F i j) (X ∩ U i ∩ U j) :=
    (cf i j).sub continuousOn_const
  have ho : ∀ i j (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g →
        ∀ u ∈ V, projPt (g u) ∈ U i ∩ U j →
          DifferentiableAt ℂ (fun t => F i j (projPt (g t))) u :=
    fun i j V g hl u hu hm => (hol i j V g hl u hu hm).sub_const _
  obtain ⟨T,h,a,sub,sm,ha,ch,hz,rel⟩ := exponentiate alg hx op cov co ho (d := d) e
  have diff : ∀ i j, ∀ s : Simplex 1 (HSpace n), IsSmoothSimplex s →
        (∀ t, s t ∈ X ∩ U i ∩ U j) →
        A j (Finsupp.single s 1) - A i (Finsupp.single s 1) =
          F i j (s (_root_.stdSimplex.vertex 1)) - F i j (s (_root_.stdSimplex.vertex 0)) := by
    intro i j s ss si
    rw [inc i j s ss si]
    dsimp only [F]
    abel
  obtain ⟨B,b⟩ := corrected_edges co ch hz rel diff
  exact ⟨T,sub,sm,on_small_cycles ha read st B b⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1.H2 := by
  intro dual charts alg top n d X hx hd
  obtain _ | k := d
  · omega
  intro c ic sc zc pc
  obtain ⟨θ,L,z,sm,ty,cl,read,iz,zz,cap⟩ := dual n k X hx c ic sc zc pc
  obtain ⟨r,U,A,f,op,cov,fill,arc,st,cf,hol,inc⟩ := charts n k X hx θ ⟨sm,ty⟩
  obtain ⟨T,sub,stT,kill⟩ := kill_complement alg hx op cov read fill arc st cf hol inc
  obtain ⟨a,ia,za,b,ib,eb⟩ := top n k X hx T sub stT.1 r U op cov L cl kill z iz zz
  obtain ⟨w,iw,ew⟩ := cap
  refine ⟨T,sub,stT,a,ia,za,w+b,?_,?_⟩
  · intro s hs
    by_cases h : w s = 0
    · exact ib s (by simpa [h] using hs)
    · exact iw s h
  change boundary (2*k) (w+b) = _
  rw [map_add,ew,eb]
  exact sub_add_sub_cancel _ _ _

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
