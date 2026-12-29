import OMAStatements.S_mo_437584
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
-- Agent: claudecode
-- Model: claude-sonnet-5-6-xhigh
-- mo-437584 from the complete reduction mo-437584.R1: the reduction and the accepted proofs of all its hypotheses
-- are on main; they are joined here unchanged apart from import lines and the names of their final theorems,
-- followed by one assembly line. Each part keeps its own credit comments.

/- ===== verbatim: reductions/mo-437584.R1.lean (import lines dropped) ===== -/
section R383_red

/-!
# Equal-volume ordinary Voronoi cells by first variation

Fix a point and project the initial directions of minimizing geodesics onto a tangent plane.
An angular quantile parametrizes this circle of directions by mass. A cyclic shift gives
equal-mass sectors with all openings strictly smaller than a half-turn. They are the normal
cones of the polygon cut out by consecutive tangents to the unit circle. Its vertices give
the tangent displacements of the sites.

Changing the sector masses by a vector minus its mean gives a small ball of perturbations.
The first-variation comparison gives almost-everywhere convergence of the cell indicators.
Compactness makes the mass errors uniformly small on the ball. At a Brouwer fixed point
of the error map, all finite-scale cell masses agree. Two sites are handled by continuously
exchanging them, and in dimension one the finite rotation subgroups of the arclength circle
give all site counts.

Saúl RM posed the question and gave the two-site and isometric-orbit observations at
https://mathoverflow.net/questions/437584 . The transfer of the smooth atlas and intrinsic
metric to an isometric representative in Type adapts @tkaiman's Hilbert–Smith R1 proof in
this repository (reductions/Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.lean).
Brouwer's theorem is already formalized by harfe at
https://github.com/harfe/fixed-point-theorems-lean4 and used in proofs/mo-309804.lean.
-/

namespace OMA.R_mo_437584_R1

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology BigOperators
open OMA.S_mo_437584 (Space cell)

noncomputable section

/-- Classification by arclength of connected compact one-dimensional manifolds. -/
def H1 : Prop :=
  ∀ (M : Type) [MetricSpace M]
    [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space 1) M] [CompactSpace M] [ConnectedSpace M],
    ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ᵢ AddCircle L)

/-- Finiteness of intrinsic volume and nullity of equidistance bisectors. -/
def H2 : Prop :=
  ∀ (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M], 2 ≤ m →
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) ∧
      ∀ a b : M, a ≠ b → ∀ᵐ x ∂(Measure.hausdorffMeasure (m : ℝ)), dist x a ≠ dist x b

/-- In a normal disk based at a fixed point, shrink two planar tangent displacements
toward the origin. Off the cut locus, first variation compares their scalar products
with the initial geodesic direction. Projecting that direction to the plane gives θ.
Individual rays have null preimage, whereas each open wedge has positive volume in
a normal ball. Thus the inverse angular distribution function gives the lift q. -/
def H3 : Prop :=
  ∀ (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (Space m) M] [IsManifold 𝓘(ℝ, Space m) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
      (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space m) M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M], 2 ≤ m →
    let μ : Measure M := Measure.hausdorffMeasure (m : ℝ)
    let InArc (t a b : ℝ) : Prop := ∃ k : ℤ, a < t + k ∧ t + k < b
    let score (t : ℝ) (v : ℂ) : ℝ :=
      Real.cos (2 * Real.pi * t) * v.re + Real.sin (2 * Real.pi * t) * v.im
    ∃ e : ℕ → ℂ → M, (∀ k, Continuous (e k)) ∧ (∀ k, Function.Injective (e k)) ∧
      ∃ θ : M → ℝ, Measurable θ ∧
      ∃ q : ℝ → ℝ, Continuous q ∧ StrictMono q ∧ (∀ t, q (t+1) = q t + 1) ∧
      ∃ c : ℝ, 0 < c ∧
        (∀ a b : ℝ, a < b → b ≤ a + 1 →
          μ.real {x | InArc (θ x) (q a) (q b)} = c * (b-a)) ∧
        ∀ v w : ℂ, v ≠ w → ∀ᵐ x ∂μ,
          ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
            dist x (e z.1 z.2.1) < dist x (e z.1 z.2.2) ↔ score (θ x) w < score (θ x) v

/-- Brouwer's fixed-point theorem on a closed sup-norm ball. The general
compact-convex version is proved by harfe and in proofs/mo-309804.lean. -/
def H4 : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 < r → ∀ f : C(Metric.closedBall (0 : Fin n → ℝ) r,
    Metric.closedBall (0 : Fin n → ℝ) r), ∃ x, f x = x

section VoronoiGeometry

private theorem find_phase {n : ℕ} (hn : 3 ≤ n) (q : ℝ → ℝ) (hq : Continuous q)
    (inc : StrictMono q) (period : ∀ t, q (t + n) = q t + 1) :
    ∃ t : ℝ, ∀ i : Fin n, q (t + i.val + 1) - q (t + i.val) < 1/2 := by
  classical
  let w (i : Fin n) (t : ℝ) := q (t + i.val + 1) - q (t + i.val)
  have pos (i : Fin n) (t : ℝ) : 0 < w i t := sub_pos.mpr (inc (by linarith))
  have cont (i : Fin n) : Continuous (w i) := by dsimp [w]; fun_prop
  have total (t : ℝ) : ∑ i : Fin n, w i t = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => q (t + k + 1) - q (t + k))]
    have tel := Finset.sum_range_sub (fun k : ℕ => q (t + k)) n
    simpa [Nat.cast_succ, ← add_assoc, period] using tel
  have uniqueBig {i j : Fin n} {t : ℝ} (hi : 1/2 ≤ w i t) (hj : 1/2 ≤ w j t) : i = j := by
    by_contra ne
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    have le := Finset.sum_le_univ_sum_of_nonneg (s := {i,j,k}) (f := fun l => w l t)
      (fun l => (pos l t).le)
    rw [total] at le
    simp [ne, hki.symm, hkj.symm] at le
    linarith [pos k t]
  by_contra none
  push Not at none
  change ∀ t, ∃ i, 1/2 ≤ w i t at none
  obtain ⟨i, hi⟩ := none 0
  let S := {t | 1/2 ≤ w i t}
  have closed : IsClosed S := isClosed_le continuous_const (cont i)
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have small : ∀ j : {j : Fin n // j ≠ i}, w j t < 1/2 :=
      fun j => lt_of_not_ge (fun h => j.property (uniqueBig h ht))
    have ev : ∀ᶠ u in 𝓝 t, ∀ j : {j : Fin n // j ≠ i}, w j u < 1/2 :=
      Filter.eventually_all.mpr (fun j => (cont j).continuousAt.eventually_lt
        continuousAt_const (small j))
    filter_upwards [ev] with u hu
    obtain ⟨j, hj⟩ := none u
    by_cases eq : j = i
    · simpa [S, eq] using hj
    · exact ((hu ⟨j, eq⟩).not_ge hj).elim
  have allS := IsClopen.eq_univ ⟨closed, op⟩ ⟨0, hi⟩
  have big (j : Fin n) : 1/2 ≤ w j 0 := by
    have h : (j.val - (i.val : ℝ)) ∈ S := allS.symm ▸ Set.mem_univ _
    simpa [S, w] using h
  obtain ⟨k, hk, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i hn
  exact hk (uniqueBig (big k) (big i))


/-- A sector of width less than half a turn is the normal cone of the intersection
of its two unit-circle tangents. The score at that vertex exceeds one precisely
in the open sector. At a boundary ray the two adjacent scores are both one. -/
private theorem planar_polygons :
  let InArc (t a b : ℝ) : Prop := ∃ k : ℤ, a < t + k ∧ t + k < b
  let score (t : ℝ) (v : ℂ) : ℝ :=
    Real.cos (2 * Real.pi * t) * v.re + Real.sin (2 * Real.pi * t) * v.im
  let Fan (n : ℕ) := {a : Fin (n+1) → ℝ //
    a (Fin.last n) = a 0 + 1 ∧
    ∀ i : Fin n, 0 < a i.succ - a i.castSucc ∧ a i.succ - a i.castSucc < 1/2}
  ∀ n : ℕ, 3 ≤ n → ∃ v : Fan n → Fin n → ℂ, Continuous v ∧
    (∀ a, Function.Injective (v a)) ∧ ∀ a t i,
      (∀ j, j ≠ i → score t (v a j) < score t (v a i)) ↔
        InArc t (a.val i.castSucc) (a.val i.succ) := by
  intro InArc score Fan
  let corner (a b : ℝ) : ℂ :=
    ⟨Real.cos (Real.pi * (a+b)) / Real.cos (Real.pi * (b-a)),
     Real.sin (Real.pi * (a+b)) / Real.cos (Real.pi * (b-a))⟩

  have score_turn (t : ℝ) (k : ℤ) (v : ℂ) : score (t+k) v = score t v := by
    simp [score, show 2 * Real.pi * (t+k) = 2 * Real.pi * t + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

  have corner_cos {a b : ℝ} (lo : 0 < b-a) (hi : b-a < 1/2) :
      0 < Real.cos (Real.pi * (b-a)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [mul_pos Real.pi_pos lo, Real.pi_pos]
    · nlinarith [mul_lt_mul_of_pos_left hi Real.pi_pos]

  have corner_score (a b t : ℝ) : score t (corner a b) =
      Real.cos (2 * Real.pi * t - Real.pi * (a+b)) / Real.cos (Real.pi * (b-a)) := by
    simp [score, corner, Real.cos_sub, add_div, mul_div_assoc]

  have ends_score {a b : ℝ} (lo : 0 < b-a) (hi : b-a < 1/2) :
      score a (corner a b) = 1 ∧ score b (corner a b) = 1 := by
    rw [corner_score, corner_score, show 2 * Real.pi * a - Real.pi * (a+b) = -(Real.pi * (b-a)) by ring,
      show 2 * Real.pi * b - Real.pi * (a+b) = Real.pi * (b-a) by ring]
    simp [div_self (corner_cos lo hi).ne']

  have lift_turn (t a : ℝ) : ∃ k : ℤ, a ≤ t+k ∧ t+k < a+1 := by
    refine ⟨-⌊t-a⌋, ?_⟩
    push_cast
    constructor <;> linarith [Int.floor_le (t-a), Int.lt_floor_add_one (t-a)]

  have corner_above {a b : ℝ} (lo : 0 < b-a) (hi : b-a < 1/2) (t : ℝ) :
      1 < score t (corner a b) ↔ InArc t a b := by
    have test (u : ℝ) (left : a ≤ u) (right : u < a+1) :
        1 < score u (corner a b) ↔ a < u ∧ u < b := by
      rw [corner_score, lt_div_iff₀ (corner_cos lo hi), one_mul, ← sub_pos, Real.cos_sub_cos]
      rw [show (2*Real.pi*u - Real.pi*(a+b) + Real.pi*(b-a))/2 = Real.pi*(u-a) by ring,
        show (2*Real.pi*u - Real.pi*(a+b) - Real.pi*(b-a))/2 = Real.pi*(u-b) by ring]
      rcases left.eq_or_lt with h | h
      · simp [← h]
      have s1 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr h))
        (show Real.pi * (u-a) < Real.pi by nlinarith [mul_lt_mul_of_pos_left right Real.pi_pos])
      rcases lt_trichotomy u b with lt | eq | gt
      · have s2 := Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr lt))
          (show -Real.pi < Real.pi*(u-b) by nlinarith [mul_pos Real.pi_pos (show 0 < 1+(u-b) by linarith)])
        exact iff_of_true (by nlinarith [mul_neg_of_pos_of_neg s1 s2]) ⟨h, lt⟩
      · simp [eq]
      · have s2 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr gt))
          (show Real.pi*(u-b) < Real.pi by nlinarith [mul_pos Real.pi_pos (show 0 < 1-(u-b) by linarith)])
        exact iff_of_false (by nlinarith [mul_pos s1 s2]) (fun hab => gt.not_gt hab.2)
    constructor
    · intro h
      obtain ⟨k, hk, hk'⟩ := lift_turn t a
      exact ⟨k, (test _ hk hk').mp (by rwa [score_turn])⟩
    · rintro ⟨k, hk, hk'⟩
      rw [← score_turn t k]
      exact (test _ hk.le (by linarith)).mpr ⟨hk,hk'⟩

  have covering_interval {n : ℕ} (a : Fin (n+1) → ℝ) (t : ℝ) (lo : a 0 ≤ t)
      (hi : t < a (Fin.last n)) : ∃ j : Fin n, a j.castSucc ≤ t ∧ t < a j.succ := by
    induction n with
    | zero => exact (hi.not_ge lo).elim
    | succ n ih =>
      by_cases h : t < a (Fin.castSucc (Fin.last n))
      · obtain ⟨j, hj, hj'⟩ := ih (fun k => a k.castSucc) lo h
        exact ⟨j.castSucc, hj, hj'⟩
      · exact ⟨Fin.last n, le_of_not_gt h, hi⟩

  intro n hn
  let v (a : Fan n) (i : Fin n) := corner (a.val i.castSucc) (a.val i.succ)
  have mono (a : Fan n) : StrictMono a.val :=
    Fin.strictMono_iff_lt_succ.mpr (fun i => sub_pos.mp (a.property.2 i).1)
  have left (a : Fan n) (j : Fin (n+1)) : a.val 0 ≤ a.val j := (mono a).monotone (Fin.zero_le j)
  have right (a : Fan n) (j : Fin (n+1)) : a.val j ≤ a.val 0 + 1 := by
    rw [← a.property.1]
    exact (mono a).monotone (Fin.le_last _)
  have uniqueArc (a : Fan n) (t : ℝ) (i j : Fin n)
      (h : InArc t (a.val i.castSucc) (a.val i.succ)) (g : InArc t (a.val j.castSucc) (a.val j.succ)) : i = j := by
    obtain ⟨k, hk, hk'⟩ := h
    obtain ⟨l, hl, hl'⟩ := g
    have eq : k = l := by
      have h1 : (k : ℝ) - l < 1 := by linarith [left a j.castSucc, right a i.succ]
      have h2 : (l : ℝ) - k < 1 := by linarith [left a i.castSucc, right a j.succ]
      have e1 : k-l < 1 := by exact_mod_cast h1
      have e2 : l-k < 1 := by exact_mod_cast h2
      omega
    subst l
    rcases lt_trichotomy i j with h | h | h
    · have e := (mono a).monotone (show i.succ ≤ j.castSucc from h)
      linarith
    · exact h
    · have e := (mono a).monotone (show j.succ ≤ i.castSucc from h)
      linarith
  have above (a : Fan n) (i : Fin n) := corner_above (a.property.2 i).1 (a.property.2 i).2
  have win (a : Fan n) (t : ℝ) (i : Fin n) (h : InArc t (a.val i.castSucc) (a.val i.succ)) :
      ∀ j ≠ i, score t (v a j) < score t (v a i) := by
    intro j ne
    apply lt_of_le_of_lt _ ((above a i t).mpr h)
    exact le_of_not_gt (fun g => ne (uniqueArc a t j i ((above a j t).mp g) h))
  refine ⟨v, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    have c (k : Fin (n+1)) : Continuous (fun a : Fan n => a.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    have den (a : Fan n) := (corner_cos (a.property.2 i).1 (a.property.2 i).2).ne'
    unfold v corner
    exact Complex.equivRealProdCLM.symm.continuous.comp (((Real.continuous_cos.comp
      (continuous_const.mul ((c _).add (c _)))).div
      (Real.continuous_cos.comp (continuous_const.mul ((c _).sub (c _)))) den).prodMk
      ((Real.continuous_sin.comp (continuous_const.mul ((c _).add (c _)))).div
        (Real.continuous_cos.comp (continuous_const.mul ((c _).sub (c _)))) den))
  · intro a i j eq
    by_contra ne
    let t := (a.val i.castSucc + a.val i.succ)/2
    have h : InArc t (a.val i.castSucc) (a.val i.succ) := by
      refine ⟨0, ?_⟩
      dsimp [t]
      push_cast
      constructor <;> linarith [(a.property.2 i).1]
    exact (win a t i h j (Ne.symm ne)).ne (congrArg (score t) eq.symm)
  · intro a t i
    refine ⟨?_, win a t i⟩
    intro h
    by_contra miss
    have low : score t (v a i) ≤ 1 := le_of_not_gt (fun g => miss ((above a i t).mp g))
    obtain ⟨k, h0, h1⟩ := lift_turn t (a.val 0)
    obtain ⟨j, hj, hj'⟩ := covering_interval a.val (t+k) h0 (by rwa [a.property.1])
    have endpoints (l : Fin n) := ends_score (a.property.2 l).1 (a.property.2 l).2
    rcases hj.eq_or_lt with boundary | interior
    · have at_j : score t (v a j) = 1 := by
        rw [← score_turn t k, ← boundary]
        exact (endpoints j).1
      by_cases eq : j = i
      · subst j
        by_cases first : i.val = 0
        · let prev : Fin n := ⟨n-1, by omega⟩
          have different : prev ≠ i := fun eq => (show n-1 ≠ i.val by omega) (congrArg Fin.val eq)
          have endPrev : prev.succ = Fin.last n := Fin.ext (by dsimp [prev]; omega)
          have start : i.castSucc = 0 := Fin.ext first
          have wrap : t + ((k+1 : ℤ) : ℝ) = a.val (Fin.last n) := by
            rw [a.property.1]
            rw [start] at boundary
            push_cast
            linarith
          have other : score (a.val prev.succ) (v a prev) = 1 := (endpoints prev).2
          rw [endPrev, ← wrap, score_turn] at other
          exact (h prev different).not_ge (at_j.le.trans other.ge)
        · let prev : Fin n := ⟨i.val-1, by omega⟩
          have different : prev ≠ i := fun eq => (show i.val-1 ≠ i.val by omega) (congrArg Fin.val eq)
          have prevEnd : prev.succ = i.castSucc := Fin.ext (by dsimp [prev]; omega)
          have other : score (a.val prev.succ) (v a prev) = 1 := (endpoints prev).2
          rw [prevEnd, boundary, score_turn] at other
          exact (h prev different).not_ge (at_j.le.trans other.ge)
      · exact (h j eq).not_ge (at_j.symm ▸ low)
    · have inside : InArc t (a.val j.castSucc) (a.val j.succ) := ⟨k,interior,hj'⟩
      have ne : j ≠ i := fun eq => miss (eq ▸ inside)
      exact (h j ne).not_ge (low.trans ((above a j t).mpr inside).le)


private theorem cell_open {M : Type*} [MetricSpace M] {n : ℕ} (p : Fin n → M) (i : Fin n) :
    IsOpen (cell p i) := by
  have eq : cell p i = ⋂ j : {j : Fin n // j ≠ i}, {x | dist x (p i) < dist x (p j)} := by
    ext x
    simp [cell]
  rw [eq]
  exact isOpen_iInter_of_finite (fun _ => isOpen_lt (by fun_prop) (by fun_prop))

private theorem continuous_cell_mass {M X : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (bis : ∀ a b : M, a ≠ b → ∀ᵐ x ∂μ, dist x a ≠ dist x b)
    [TopologicalSpace X] [FirstCountableTopology X] {n : ℕ} (p : X → Fin n → M)
    (hp : Continuous p) (inj : ∀ t, Function.Injective (p t)) (i : Fin n) :
    Continuous (fun t => μ.real (cell (p t) i)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t)
    (cell_open _ _).measurableSet (fun _ => (cell_open _ _).measurableSet)
  let J := {j : Fin n // j ≠ i}
  have nt : ∀ᵐ x ∂μ, ∀ j : J, dist x (p t i) ≠ dist x (p t j) :=
    ae_all_iff.mpr fun j => bis _ _ (fun eq => j.property ((inj t eq).symm))
  filter_upwards [nt] with x hx
  have dc (j : Fin n) : ContinuousAt (fun s => dist x (p s j)) t :=
    continuousAt_const.dist (((continuous_apply j).comp hp).continuousAt)
  have ev (j : J) : ∀ᶠ s in 𝓝 t,
      dist x (p s i) < dist x (p s j) ↔ dist x (p t i) < dist x (p t j) := by
    rcases lt_or_gt_of_ne (hx j) with h | h
    · filter_upwards [(dc i).eventually_lt (dc j) h] with s hs
      exact iff_of_true hs h
    · filter_upwards [(dc j).eventually_lt (dc i) h] with s hs
      exact iff_of_false hs.not_gt h.not_gt
  filter_upwards [Filter.eventually_all.mpr ev] with s hs
  exact forall_congr' fun j => forall_congr' fun h => hs ⟨j,h⟩

private theorem measurable_arc {M : Type*} [MeasurableSpace M] {θ : M → ℝ}
    (hθ : Measurable θ) (a b : ℝ) : MeasurableSet {x | ∃ k : ℤ, a < θ x + k ∧ θ x + k < b} := by
  have eq : {x | ∃ k : ℤ, a < θ x + k ∧ θ x + k < b} = ⋃ k : ℤ, (fun x => θ x + k) ⁻¹' Ioo a b := by
    ext x
    simp [Set.mem_Ioo]
  rw [eq]
  exact MeasurableSet.iUnion fun _ => (hθ.add measurable_const) measurableSet_Ioo

private theorem polar_cell_limit {M X : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] [TopologicalSpace X] [FirstCountableTopology X]
    (e : ℕ → ℂ → M) (θ : M → ℝ) {score : ℝ → ℂ → ℝ} {region : Set M} (hr : MeasurableSet region)
    (cmp : ∀ v w : ℂ, v ≠ w → ∀ᵐ x ∂μ, ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
      dist x (e z.1 z.2.1) < dist x (e z.1 z.2.2) ↔ score (θ x) w < score (θ x) v)
    {n : ℕ} (v : X → Fin n → ℂ) (hv : Continuous v) (inj : ∀ t, Function.Injective (v t))
    (t : X) (i : Fin n)
    (sector : ∀ x : M, (∀ j, j ≠ i → score (θ x) (v t j) < score (θ x) (v t i)) ↔ x ∈ region) :
    Tendsto (fun z : ℕ × X => μ.real (cell (fun j => e z.1 (v z.2 j)) i))
      (atTop ×ˢ 𝓝 t) (𝓝 (μ.real region)) := by
  classical
  apply (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (atTop ×ˢ 𝓝 t)
    hr (fun _ => (cell_open _ _).measurableSet)
  let J := {j : Fin n // j ≠ i}
  have pull (j : Fin n) : Tendsto (fun z : ℕ × X => (z.1, v z.2 i, v z.2 j))
      (atTop ×ˢ 𝓝 t) (atTop ×ˢ (𝓝 (v t i) ×ˢ 𝓝 (v t j))) :=
    tendsto_fst.prodMk <| ((((continuous_apply i).comp hv).continuousAt.tendsto).comp tendsto_snd).prodMk
      ((((continuous_apply j).comp hv).continuousAt.tendsto).comp tendsto_snd)
  have ev (j : J) := cmp (v t i) (v t j) (fun eq => j.property ((inj t eq).symm))
  filter_upwards [ae_all_iff.mpr ev] with x hx
  have ev' (j : J) := (pull j).eventually (hx j)
  filter_upwards [Filter.eventually_all.mpr ev'] with z hz
  exact (forall_congr' fun j => forall_congr' fun h => hz ⟨j,h⟩).trans (sector x)

private theorem equiv_cells {M : Type*} [MetricSpace M] {n : ℕ} (p : Fin n → M)
    (e : M ≃ᵢ M) (σ : Equiv.Perm (Fin n)) (h : ∀ i, e (p i) = p (σ i)) (i : Fin n) :
    e ⁻¹' cell p (σ i) = cell p i := by
  ext x
  constructor
  · intro hx j hj
    have hh := hx (σ j) (σ.injective.ne hj)
    simpa only [← h, e.dist_eq] using hh
  · intro hx j hj
    obtain ⟨l, rfl⟩ := σ.surjective j
    simpa only [← h, e.dist_eq] using hx l (fun eq => hj (congrArg σ eq))

private theorem circle_config {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {L : ℝ} (hL : 0 < L) (e : M ≃ᵢ AddCircle L) (n : ℕ) (hn : 0 < n) (d : ℝ) :
    ∃ p : Fin n → M, Function.Injective p ∧ ∀ i j,
      Measure.hausdorffMeasure d (cell p i) = Measure.hausdorffMeasure d (cell p j) := by
  classical
  let : Fact (0 < L) := ⟨hL⟩
  let H := AddSubgroup.zmultiples ((L / n : ℝ) : AddCircle L)
  have card : Nat.card H = n := (Nat.card_zmultiples _).trans (AddCircle.addOrderOf_period_div hn)
  let : Finite H := Nat.finite_of_card_ne_zero (card.trans_ne hn.ne')
  let : Fintype H := Fintype.ofFinite _
  let f : Fin n ≃ H := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans card)).symm
  let p (i : Fin n) : M := e.symm (f i : AddCircle L)
  refine ⟨p, e.symm.injective.comp (Subtype.val_injective.comp f.injective), ?_⟩
  intro i j
  let h : H := f j - f i
  let σ := (f.trans (Equiv.addLeft h)).trans f.symm
  let T := (e.trans (IsometryEquiv.addLeft (h : AddCircle L))).trans e.symm
  have rot (l : Fin n) : T (p l) = p (σ l) := by simp [T, σ, p]
  have at_i : σ i = j := by simp [σ, h]
  rw [← at_i, ← equiv_cells p T σ rot i]
  exact T.hausdorffMeasure_preimage d _

private theorem two_sites {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (bis : ∀ a b : M, a ≠ b → ∀ᵐ x ∂μ, dist x a ≠ dist x b)
    (e : ℂ → M) (ce : Continuous e) (ie : Function.Injective e) :
    ∃ p : Fin 2 → M, Function.Injective p ∧ ∀ i j, μ (cell p i) = μ (cell p j) := by
  classical
  let u (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  let p (t : ℝ) (i : Fin 2) := if i = 0 then e (u t) else e (-u t)
  have cp : Continuous p := by
    apply continuous_pi
    intro i
    by_cases h : i = 0 <;> simp only [p, h, ite_true, ite_false] <;> dsimp [u] <;> fun_prop
  have ip (t : ℝ) : Function.Injective (p t) := by
    have ne : e (u t) ≠ e (-u t) := fun h =>
      Complex.exp_ne_zero _ (CharZero.eq_neg_self_iff.mp (ie h))
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, ne, ne.symm]
  let mass (i : Fin 2) (t : ℝ) := μ.real (cell (p t) i)
  have cm (i) : Continuous (mass i) := continuous_cell_mass μ bis p cp ip i
  have swap (i : Fin 2) : mass i Real.pi = mass (Equiv.swap 0 1 i) 0 := by
    have h : ∀ j, p Real.pi j = p 0 ((Equiv.swap (0 : Fin 2) 1) j) := by
      intro j
      fin_cases j <;> simp [p, u, Complex.exp_pi_mul_I]
    have eq : cell (p Real.pi) i = cell (p 0) ((Equiv.swap 0 1) i) := by
      ext x
      constructor
      · intro hx j hj
        obtain ⟨k, rfl⟩ := (Equiv.swap (0 : Fin 2) 1).surjective j
        simpa only [h] using hx k (fun e => hj (congrArg _ e))
      · intro hx j hj
        simpa only [h] using hx ((Equiv.swap 0 1) j) ((Equiv.swap (0 : Fin 2) 1).injective.ne hj)
    simp only [mass, eq]
  have reverse : mass 0 Real.pi = mass 1 0 ∧ mass 1 Real.pi = mass 0 0 := by
    simpa using And.intro (swap 0) (swap 1)
  obtain ⟨t, eq⟩ : ∃ t, mass 0 t = mass 1 t := by
    rcases le_total (mass 0 0) (mass 1 0) with le | le
    · exact intermediate_value_univ₂ (a := 0) (b := Real.pi) (cm 0) (cm 1) le (by simpa [reverse.1, reverse.2])
    · exact intermediate_value_univ₂ (a := Real.pi) (b := 0) (cm 0) (cm 1) (by simpa [reverse.1, reverse.2]) le
  refine ⟨p t, ip t, fun i j => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_⟩
  change mass i t = mass j t
  fin_cases i <;> fin_cases j <;> first | rfl | exact eq | exact eq.symm


/-- The interval widths are 1 plus the individual perturbations minus their mean.
Their sum stays equal to n. At a fixed point all actual cell masses coincide. -/
private theorem many_sites {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (bis : ∀ a b : M, a ≠ b → ∀ᵐ x ∂μ, dist x a ≠ dist x b)
    (fixedPoint : H4) :
    let InArc (t a b : ℝ) : Prop := ∃ k : ℤ, a < t + k ∧ t + k < b
    let score (t : ℝ) (v : ℂ) : ℝ :=
      Real.cos (2 * Real.pi * t) * v.re + Real.sin (2 * Real.pi * t) * v.im
    (∃ e : ℕ → ℂ → M, (∀ k, Continuous (e k)) ∧ (∀ k, Function.Injective (e k)) ∧
  ∃ θ : M → ℝ, Measurable θ ∧
  ∃ q : ℝ → ℝ, Continuous q ∧ StrictMono q ∧ (∀ t, q (t+1) = q t + 1) ∧
  ∃ c : ℝ, 0 < c ∧
    (∀ a b : ℝ, a < b → b ≤ a + 1 →
      μ.real {x | InArc (θ x) (q a) (q b)} = c * (b-a)) ∧
    ∀ v w : ℂ, v ≠ w → ∀ᵐ x ∂μ,
      ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
        dist x (e z.1 z.2.1) < dist x (e z.1 z.2.2) ↔ score (θ x) w < score (θ x) v) → ∀ (n : ℕ), 3 ≤ n →
    ∃ p : Fin n → M, Function.Injective p ∧ ∀ i j, μ (cell p i) = μ (cell p j) := by
  intro InArc score polar n hn
  classical
  let Fan (n : ℕ) := {a : Fin (n+1) → ℝ //
    a (Fin.last n) = a 0 + 1 ∧
    ∀ i : Fin n, 0 < a i.succ - a i.castSucc ∧ a i.succ - a i.castSucc < 1/2}
  obtain ⟨e, ce, ie, θ, mθ, q, cq, iq, pq, c, hc, massArc, cmp⟩ := polar
  obtain ⟨v, cv, iv, supportFan⟩ := planar_polygons n hn
  have N : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let Q (z : ℝ) := q (z / n)
  have qcont : Continuous Q := cq.comp (continuous_id.div_const _)
  have qinc : StrictMono Q := fun _ _ h => iq (div_lt_div_of_pos_right h N)
  have qperiod (z : ℝ) : Q (z + n) = Q z + 1 := by simp [Q, add_div, N.ne', pq]
  obtain ⟨s, phase⟩ := find_phase hn Q qcont qinc qperiod
  let mean (x : Fin n → ℝ) := (∑ j, x j) / n
  let width (x : Fin n → ℝ) (j : Fin n) := 1 + x j - mean x
  let cut (x : Fin n → ℝ) (j : Fin (n+1)) := s + Fin.partialSum (width x) j
  have cMean : Continuous mean := by dsimp [mean]; fun_prop
  have cWidth (i) : Continuous (fun x => width x i) := by dsimp [width]; fun_prop
  have first (x) : cut x 0 = s := by simp [cut]
  have step (x) (j : Fin n) : cut x j.succ = cut x j.castSucc + width x j := by
    simp only [cut, Fin.partialSum_succ, add_assoc]
  have last (x) : cut x (Fin.last n) = s + n := by
    simp only [cut, Fin.partialSum, Fin.val_last]
    rw [List.take_of_length_le (by simp), Fin.sum_ofFn]
    simp [width, mean, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    field_simp [N.ne']
    ring
  have cCut (j) : Continuous (fun x => cut x j) := by
    induction j using Fin.inductionOn with
    | zero => simpa only [first] using (continuous_const : Continuous (fun _ : Fin n → ℝ => s))
    | succ i ih => simpa only [step, Pi.add_def] using ih.add (cWidth i)
  have baseline (j) : cut 0 j = s + j.val := by
    induction j using Fin.inductionOn with
    | zero => simp [first]
    | succ i ih => simp [step, ih, width, mean, add_assoc]
  let angle (x : Fin n → ℝ) (j : Fin (n+1)) := Q (cut x j)
  have ca (j) : Continuous (fun x => angle x j) := qcont.comp (cCut j)
  let valid (x : Fin n → ℝ) := ∀ i : Fin n,
    0 < angle x i.succ - angle x i.castSucc ∧ angle x i.succ - angle x i.castSucc < 1/2
  have nearby : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), valid x := by
    apply Filter.eventually_all.mpr
    intro i
    have pos : 0 < angle 0 i.succ - angle 0 i.castSucc := by
      apply sub_pos.mpr
      apply qinc
      simp [baseline]
    have small : angle 0 i.succ - angle 0 i.castSucc < 1/2 := by
      simpa [angle, baseline, ← add_assoc] using phase i
    have cd := ((ca i.succ).sub (ca i.castSucc)).continuousAt (x := 0)
    exact (continuousAt_const.eventually_lt cd pos).and (cd.eventually_lt continuousAt_const small)
  obtain ⟨r, hr, good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nearby
  let B := Metric.closedBall (0 : Fin n → ℝ) r
  let b (x : B) : Fan n := ⟨angle x.val, by simp [angle, first, last, qperiod], good x.property⟩
  have cb : Continuous b :=
    (continuous_pi (fun j => (ca j).comp continuous_subtype_val)).subtype_mk _
  let verts (x : B) := v (b x)
  have cvs : Continuous verts := cv.comp cb
  have ivs (x : B) : Function.Injective (verts x) := iv (b x)
  let p (k : ℕ) (x : B) (j : Fin n) := e k (verts x j)
  have cp (k) : Continuous (p k) := continuous_pi fun j =>
    (ce k).comp ((continuous_apply j).comp cvs)
  have ip (k) (x : B) : Function.Injective (p k x) := (ie k).comp (ivs x)
  let mass (k : ℕ) (x : B) (i : Fin n) := μ.real (cell (p k x) i) / (c/n)
  have cm (k i) : Continuous (fun x => mass k x i) := (continuous_cell_mass μ bis (p k) (cp k) (ip k) i).div_const _
  have limit (x : B) (i : Fin n) : Tendsto (fun z : ℕ × B => mass z.1 z.2 i)
      (atTop ×ˢ 𝓝 x) (𝓝 (width x.val i)) := by
    have lim := polar_cell_limit μ e θ (measurable_arc mθ _ _) cmp verts cvs ivs x i
      (fun y => supportFan (b x) (θ y) i)
    change Tendsto _ _ (𝓝 (μ.real {y | InArc (θ y) (q (cut x.val i.castSucc / n)) (q (cut x.val i.succ / n))})) at lim
    have bounds := (good x.property) i
    have lo : cut x.val i.castSucc < cut x.val i.succ := qinc.lt_iff_lt.mp (sub_pos.mp bounds.1)
    have hi : cut x.val i.succ < cut x.val i.castSucc + n := by
      apply qinc.lt_iff_lt.mp
      rw [qperiod]
      have bounds_right : Q (cut x.val i.succ) - Q (cut x.val i.castSucc) < 1/2 := bounds.2
      linarith
    rw [massArc _ _ (div_lt_div_of_pos_right lo N) (by
      rw [← div_self N.ne', ← add_div]
      exact (div_le_div_iff_of_pos_right N).mpr hi.le)] at lim
    have calcWidth : c * (cut x.val i.succ / n - cut x.val i.castSucc / n) / (c/n) = width x.val i := by
      rw [step]
      field_simp [N.ne', hc.ne']
      ring
    exact calcWidth ▸ lim.div_const (c/n)
  have uniform (i : Fin n) : TendstoUniformly (fun k x => mass k x i) (fun x : B => width x.val i) atTop := by
    apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro x
    exact ((((cWidth i).comp continuous_subtype_val).continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
      (limit x i)).mono_right (nhds_le_uniformity _)
  have envelope (i : Fin n) := Metric.tendstoUniformly_iff.mp (uniform i) r hr
  obtain ⟨k, close⟩ := (Filter.eventually_all.mpr envelope).exists
  let err (x : B) (i : Fin n) := width x.val i - mass k x i
  have into (x : B) : err x ∈ B := by
    change dist (err x) 0 ≤ r
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    exact fun i => (close i x).le
  let T : C(B,B) := ⟨fun x => ⟨err x, into x⟩,
    (continuous_pi (fun i => ((cWidth i).comp continuous_subtype_val).sub (cm k i))).subtype_mk _⟩
  obtain ⟨x, fixed⟩ := fixedPoint n r hr T
  have same (i : Fin n) : mass k x i = 1 - mean x.val := by
    have h := congrArg (fun y : B => y.val i) fixed
    change 1 + x.val i - mean x.val - mass k x i = x.val i at h
    linarith
  refine ⟨p k x, ip k x, fun i j => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_⟩
  exact (div_left_inj' (div_pos hc N).ne').mp ((same i).trans (same j).symm)


private theorem equal_volume_small : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_437584.main.{0} := by
  intro circle regular polar fixedPoint m M _ _ _ _ _ _ _ _ _ _ hm n
  classical
  by_cases zero : n = 0
  · subst n
    exact ⟨Fin.elim0, isEmptyElim, fun i => i.elim0⟩
  by_cases line : m = 1
  · subst m
    obtain ⟨L, hL, ⟨e⟩⟩ := circle M
    simpa only [Nat.cast_one] using circle_config hL e n (Nat.pos_of_ne_zero zero) 1
  have dim : 2 ≤ m := by omega
  obtain ⟨finite, bis⟩ := regular m M dim
  let μ : Measure M := Measure.hausdorffMeasure (m : ℝ)
  let : IsFiniteMeasure μ := finite
  have model := polar m M dim
  by_cases one : n = 1
  · subst n
    exact ⟨fun _ => Classical.arbitrary M, Function.injective_of_subsingleton _,
      fun i j => by rw [Subsingleton.elim i j]⟩
  by_cases two : n = 2
  · subst n
    obtain ⟨e, ce, ie, _⟩ := model
    exact two_sites μ bis (e 0) (ce 0) (ie 0)
  exact many_sites μ bis fixedPoint model n (by omega)


open scoped Bundle ENNReal Classical
open Metric

private lemma small_of_countable {α : Type*} [Countable α] : Small.{0} α :=
  small_of_injective (Countable.exists_injective_nat α).choose_spec

private lemma small_of_secondCountable_t2 {α : Type*} [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] : Small.{0} α := by
  let b := TopologicalSpace.countableBasis α
  have hb_cnt : b.Countable := TopologicalSpace.countable_countableBasis α
  have hb_basis : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isBasis_countableBasis α
  have : Countable b := hb_cnt.to_subtype
  have : Small.{0} b := small_of_countable
  let f : α → Set b := fun x => {u : b | x ∈ u.1}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hopen : IsOpen ({y}ᶜ : Set α) := isClosed_singleton.isOpen_compl
    obtain ⟨u, hub, hxu, huy⟩ := hb_basis.isOpen_iff.mp hopen x hne
    have hmem : (⟨u, hub⟩ : b) ∈ f x := hxu
    rw [hxy] at hmem
    exact huy hmem rfl
  exact small_of_injective hf

/- Isometric transport allows each geometric hypothesis to be stated in Type. -/
set_option maxHeartbeats 1600000 in
private theorem transfer_from_small (small : type_of% @OMA.S_mo_437584.main.{0}) :
    type_of% @OMA.S_mo_437584.main := by
  intro n X _ _ _ hRB hCRB hRM _ _ _ _ hn k
  classical
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact (Space n) X
  have : Small.{0} X := small_of_secondCountable_t2
  let X' : Type := Shrink.{0} X
  let q : X' ≃ X := (equivShrink X).symm
  let _ : MetricSpace X' := MetricSpace.induced q q.injective inferInstance
  let iso : X' ≃ᵢ X := ⟨q, fun _ _ => rfl⟩
  let f := iso.toHomeomorph
  have : CompactSpace X' := f.symm.compactSpace
  have : ConnectedSpace X' := f.symm.surjective.connectedSpace f.symm.continuous
  let _ : MeasurableSpace X' := borel X'
  have : BorelSpace X' := ⟨rfl⟩
  let homeomorphChartedSpace (e : X' ≃ₜ X) : ChartedSpace (Space n) X' :=
    { atlas := { c' | ∃ c ∈ atlas (Space n) X, c' = e.toOpenPartialHomeomorph.trans c }
      chartAt x' := e.toOpenPartialHomeomorph.trans (chartAt (Space n) (e x'))
      mem_chart_source x' := by simp
      chart_mem_atlas x' := ⟨chartAt (Space n) (e x'), chart_mem_atlas (Space n) (e x'), rfl⟩ }
  have homeomorphChartedSpace_isManifold (e : X' ≃ₜ X) :
      let _ := homeomorphChartedSpace e
      IsManifold (𝓡 n) ∞ X' := by
    intro cs
    refine isManifold_of_contDiffOn (𝓡 n) ∞ X' ?_
    intro c₁' c₂' hc₁' hc₂'
    rcases hc₁' with ⟨c₁, hc₁, rfl⟩
    rcases hc₂' with ⟨c₂, hc₂, rfl⟩
    have hmem := (contDiffGroupoid ∞ (𝓡 n)).compatible hc₁ hc₂
    have hcd : ContDiffOn ℝ ∞ ((c₁.symm.trans c₂) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (c₁.symm.trans c₂).source := by
      simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hmem.1
    have hsrc : ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
        (e.toOpenPartialHomeomorph.trans c₂)).source = (c₁.symm.trans c₂).source := by
      ext y
      simp
    have hfun : ∀ y ∈ (c₁.symm.trans c₂).source,
        ((e.toOpenPartialHomeomorph.trans c₁).symm.trans
          (e.toOpenPartialHomeomorph.trans c₂)) y = (c₁.symm.trans c₂) y := by
      intro y _
      simp
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    rw [hsrc]
    exact hcd.congr hfun
  have homeomorphChartedSpace_contMDiff_coe {k : ℕ∞ω} (e : X' ≃ₜ X) :
      let _ := homeomorphChartedSpace e
      ContMDiff (𝓡 n) (𝓡 n) k e := by
    intro cs x'
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 n) x' x' = chartAt (EuclideanSpace ℝ (Fin n)) (e x') (e x') := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).target ∈
        𝓝 (extChartAt (𝓡 n) x' x') := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).open_target.mem_nhds
        (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := k) (s := Set.range (𝓡 n))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) (e x')).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).symm
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')) (e x'))))) =
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x')) (e x')
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) (e x')).left_inv (mem_chart_source _ _)]
  have homeomorphChartedSpace_contMDiff_symm {k : ℕ∞ω} (e : X' ≃ₜ X) :
      let _ := homeomorphChartedSpace e
      ContMDiff (𝓡 n) (𝓡 n) k e.symm := by
    intro cs x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have hpt : extChartAt (𝓡 n) x x = chartAt (EuclideanSpace ℝ (Fin n)) x x := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∈
        𝓝 (extChartAt (𝓡 n) x x) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds (mem_chart_target _ _)
    refine (contDiffWithinAt_id (𝕜 := ℝ) (n := k) (s := Set.range (𝓡 n))).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv hy]
    · change (chartAt (EuclideanSpace ℝ (Fin n)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm
          ((chartAt (EuclideanSpace ℝ (Fin n)) x) x)))) =
        (chartAt (EuclideanSpace ℝ (Fin n)) x) x
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ _)]
  have homeomorphChartedSpace_mfderiv_coe (e : X' ≃ₜ X) (x' : X') :
      let _ := homeomorphChartedSpace e
      mfderiv (𝓡 n) (𝓡 n) e x' = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro cs
    have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) e x' :=
      (homeomorphChartedSpace_contMDiff_coe (k := ∞) e x').mdifferentiableAt (by simp)
    simp only [mfderiv, hmd, ↓reduceIte]
    have hpt : extChartAt (𝓡 n) x' x' = chartAt (EuclideanSpace ℝ (Fin n)) (e x') (e x') := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).target ∈
        𝓝 (extChartAt (𝓡 n) x' x') := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) (e x')).open_target.mem_nhds (mem_chart_target _ _)
    have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x' e =ᶠ[𝓝 (extChartAt (𝓡 n) x' x')] id := by
      filter_upwards [htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) (e x')).right_inv hy]
    rw [show Set.range (𝓡 n) = Set.univ by simp, fderivWithin_univ]
    rw [hev.fderiv_eq, fderiv_id]
  have homeomorphChartedSpace_mfderiv_symm (e : X' ≃ₜ X) (x : X) :
      let _ := homeomorphChartedSpace e
      mfderiv (𝓡 n) (𝓡 n) e.symm x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro cs
    have hmd : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm x :=
      (homeomorphChartedSpace_contMDiff_symm (k := ∞) e x).mdifferentiableAt (by simp)
    simp only [mfderiv, hmd, ↓reduceIte]
    have hpt : extChartAt (𝓡 n) x x = chartAt (EuclideanSpace ℝ (Fin n)) x x := rfl
    have htarget : (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∈
        𝓝 (extChartAt (𝓡 n) x x) := by
      rw [hpt]
      exact (chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds (mem_chart_target _ _)
    have hev : writtenInExtChartAt (𝓡 n) (𝓡 n) x e.symm =ᶠ[𝓝 (extChartAt (𝓡 n) x x)] id := by
      filter_upwards [htarget] with y hy
      change (chartAt (EuclideanSpace ℝ (Fin n)) (e (e.symm x)))
        (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm y))) = y
      simp [(chartAt (EuclideanSpace ℝ (Fin n)) x).right_inv hy]
    rw [show Set.range (𝓡 n) = Set.univ by simp, fderivWithin_univ]
    rw [hev.fderiv_eq, fderiv_id]
  let homeomorphRiemannianMetric (e : X' ≃ₜ X) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      Bundle.RiemannianMetric (fun x' : X' => TangentSpace (𝓡 n) x') :=
    { inner := fun x' => hRB.g.inner (e x')
      symm := fun x' => hRB.g.symm (e x')
      pos := fun x' => hRB.g.pos (e x')
      continuousAt := fun x' => hRB.g.continuousAt (e x')
      isVonNBounded := fun x' => hRB.g.isVonNBounded (e x') }
  have homeomorph_symmL_eq (e : X' ≃ₜ X) (x₀' x' : X') (v : EuclideanSpace ℝ (Fin n)) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      let _ : IsManifold (𝓡 n) ∞ X' := homeomorphChartedSpace_isManifold e
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL ℝ x' v :
        EuclideanSpace ℝ (Fin n)) =
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL ℝ (e x') v :
        EuclideanSpace ℝ (Fin n)) := by
    intro csX' hMan'
    have hchart_src :
        x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀').source ↔
          e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := by
      change x' ∈ (e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀'))).source ↔ _
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage, true_and]
      rfl
    by_cases hx : x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀').source
    · have hxe : e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := hchart_src.mp hx
      have hL : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
          ℝ x' v : EuclideanSpace ℝ (Fin n)) =
          fderivWithin ℝ ((chartAt (EuclideanSpace ℝ (Fin n)) x').extend (𝓡 n) ∘
            ((chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n)).symm)
            (Set.range (𝓡 n)) ((chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n) x') v := by
        rw [TangentBundle.symmL_trivializationAt_eq_core hx]; rfl
      have hR : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
          ℝ (e x') v : EuclideanSpace ℝ (Fin n)) =
          fderivWithin ℝ ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).extend (𝓡 n) ∘
            ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n)).symm)
            (Set.range (𝓡 n)) ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n) (e x')) v := by
        rw [TangentBundle.symmL_trivializationAt_eq_core hxe]; rfl
      rw [hL, hR]
      have hcomp : ((chartAt (EuclideanSpace ℝ (Fin n)) x').extend (𝓡 n) ∘
          ((chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n)).symm) =
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x')).extend (𝓡 n) ∘
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n)).symm) := by
        funext y
        change (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
          (e (e.symm ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).symm y))) =
          (chartAt (EuclideanSpace ℝ (Fin n)) (e x'))
          ((chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).symm y)
        simp
      have hpt : (chartAt (EuclideanSpace ℝ (Fin n)) x₀').extend (𝓡 n) x' =
          (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).extend (𝓡 n) (e x') := rfl
      rw [hcomp, hpt]
    · have hxe : e x' ∉ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := mt hchart_src.mpr hx
      have hL : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
          ℝ x' v : EuclideanSpace ℝ (Fin n)) = 0 :=
        Bundle.Trivialization.symmL_apply_of_notMem _ (by simpa using hx) v
      have hR : ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
          ℝ (e x') v : EuclideanSpace ℝ (Fin n)) = 0 :=
        Bundle.Trivialization.symmL_apply_of_notMem _ (by simpa using hxe) v
      exact hL.trans hR.symm
  have homeomorph_isContMDiffRiemannianBundle (e : X' ≃ₜ X) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      let _ : IsManifold (𝓡 n) ∞ X' := homeomorphChartedSpace_isManifold e
      let _ : Bundle.RiemannianBundle (fun x' : X' => TangentSpace (𝓡 n) x') :=
        ⟨homeomorphRiemannianMetric e⟩
      IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x' : X' => TangentSpace (𝓡 n) x') := by
    intro csX' hMan' instRB'
    obtain ⟨gX, hgX_mdiff, hgX_inner⟩ := hCRB.exists_contMDiff
    refine ⟨fun x' => gX (e x'), ?_, fun x' v w => hgX_inner (e x') v w⟩
    intro x₀'
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hX := (contMDiffAt_hom_bundle _ (x₀ := e x₀')).mp (hgX_mdiff (e x₀'))
    have hcomp := hX.2.comp x₀' (homeomorphChartedSpace_contMDiff_coe (k := ∞) e x₀')
    refine hcomp.congr_of_eventuallyEq ?_
    let T' := trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀'
    let T := trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) (e x₀')
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin n)) x₀'] with x' hx
    have hxe : e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source := by
      change x' ∈ (e.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀'))).source at hx
      simpa [OpenPartialHomeomorph.trans_source] using hx
    have hbx : x' ∈ T'.baseSet := by
      change x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀').source ∩ Set.univ
      exact ⟨hx, trivial⟩
    have hbxe : e x' ∈ T.baseSet := by
      change e x' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (e x₀')).source ∩ Set.univ
      exact ⟨hxe, trivial⟩
    ext v w
    let φ' : TangentSpace (𝓡 n) x' →L[ℝ] ℝ :=
      (gX (e x')) ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
        ℝ x' v)
    let φ : TangentSpace (𝓡 n) (e x') →L[ℝ] ℝ :=
      (gX (e x')) ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
        ℝ (e x') v)
    change (T'.continuousLinearMapAt ℝ x' φ') w = (T.continuousLinearMapAt ℝ (e x') φ) w
    have hL : (T'.continuousLinearMapAt ℝ x' φ') w =
        φ' ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀').symmL
          ℝ x' w) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbx]
      change (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X' ℝ) x₀' x' x₀' x' φ') w = _
      simp [ContinuousLinearMap.inCoordinates]
    have hR : (T.continuousLinearMapAt ℝ (e x') φ) w =
        φ ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (e x₀')).symmL
          ℝ (e x') w) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbxe]
      change (ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X ℝ) (e x₀') (e x') (e x₀') (e x') φ) w = _
      simp [ContinuousLinearMap.inCoordinates]
    rw [hL, hR]
    exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) => gX (e x') a b)
      (homeomorph_symmL_eq e x₀' x' v) (homeomorph_symmL_eq e x₀' x' w)
  have homeomorph_isRiemannianManifold (e : X' ≃ₜ X) (he_iso : Isometry e) :
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X' := homeomorphChartedSpace e
      let _ : Bundle.RiemannianBundle (fun x' : X' => TangentSpace (𝓡 n) x') :=
        ⟨homeomorphRiemannianMetric e⟩
      IsRiemannianManifold (𝓡 n) X' := by
    intro csX' instRB'
    refine ⟨fun x' y' => ?_⟩
    have hed : edist x' y' = Manifold.riemannianEDist (𝓡 n) (e x') (e y') := by
      rw [← he_iso x' y', hRM.out (e x') (e y')]
    rw [hed]
    have he_mdiff : ContMDiff (𝓡 n) (𝓡 n) 1 e :=
      homeomorphChartedSpace_contMDiff_coe (k := 1) e
    have hes_mdiff : ContMDiff (𝓡 n) (𝓡 n) 1 e.symm :=
      homeomorphChartedSpace_contMDiff_symm (k := 1) e
    have hnorm_eq : ∀ (z' : X') (v : EuclideanSpace ℝ (Fin n)),
        @enorm (TangentSpace (𝓡 n) z') _ v = @enorm (TangentSpace (𝓡 n) (e z')) _ v := by
      intro z' v
      rfl
    apply le_antisymm
    · conv_rhs => rw [Manifold.riemannianEDist]
      rw [le_iInf₂_iff]
      intro γ' hγ'
      let γ : Path (e x') (e y') := γ'.map e.continuous
      have hγ : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ := he_mdiff.comp hγ'
      have hle : Manifold.riemannianEDist (𝓡 n) (e x') (e y') ≤
          ∫⁻ t, ‖mfderiv (𝓡∂ 1) (𝓡 n) γ t 1‖ₑ := by
        rw [Manifold.riemannianEDist]; exact biInf_le _ hγ
      refine hle.trans_eq ?_
      congr 1; funext t
      have hmd_e : MDifferentiableAt (𝓡 n) (𝓡 n) e (γ' t) :=
        he_mdiff.mdifferentiable one_ne_zero (γ' t)
      have hmd_γ' : MDifferentiableAt (𝓡∂ 1) (𝓡 n) γ' t :=
        hγ'.mdifferentiable one_ne_zero t
      have hchain : mfderiv (𝓡∂ 1) (𝓡 n) γ t =
          (mfderiv (𝓡 n) (𝓡 n) e (γ' t)).comp (mfderiv (𝓡∂ 1) (𝓡 n) γ' t) :=
        mfderiv_comp t hmd_e hmd_γ'
      rw [hchain, homeomorphChartedSpace_mfderiv_coe e (γ' t)]
      exact (hnorm_eq (γ' t) _).symm
    · conv_rhs => rw [Manifold.riemannianEDist]
      rw [le_iInf₂_iff]
      intro γ hγ
      let γ' : Path x' y' :=
        (γ.map e.symm.continuous).cast
          (e.symm_apply_apply x').symm (e.symm_apply_apply y').symm
      have hγ' : ContMDiff (𝓡∂ 1) (𝓡 n) 1 γ' := hes_mdiff.comp hγ
      have hle : Manifold.riemannianEDist (𝓡 n) x' y' ≤
          ∫⁻ t, ‖mfderiv (𝓡∂ 1) (𝓡 n) γ' t 1‖ₑ := by
        rw [Manifold.riemannianEDist]; exact biInf_le _ hγ'
      refine hle.trans_eq ?_
      congr 1; funext t
      have hmd_es : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (γ t) :=
        hes_mdiff.mdifferentiable one_ne_zero (γ t)
      have hmd_γ : MDifferentiableAt (𝓡∂ 1) (𝓡 n) γ t :=
        hγ.mdifferentiable one_ne_zero t
      have hchain : mfderiv (𝓡∂ 1) (𝓡 n) γ' t =
          (mfderiv (𝓡 n) (𝓡 n) e.symm (γ t)).comp (mfderiv (𝓡∂ 1) (𝓡 n) γ t) :=
        mfderiv_comp t hmd_es hmd_γ
      rw [hchain, homeomorphChartedSpace_mfderiv_symm e (γ t)]
      let v : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡∂ 1) (𝓡 n) γ t 1
      have h1 : @enorm (TangentSpace (𝓡 n) (γ' t)) _ v =
          @enorm (TangentSpace (𝓡 n) (e (γ' t))) _ v := rfl
      have h2 : ∀ z₁ z₂ : X, z₁ = z₂ →
          @enorm (TangentSpace (𝓡 n) z₁) _ v = @enorm (TangentSpace (𝓡 n) z₂) _ v := by
        rintro z _ rfl; rfl
      exact h1.trans (h2 (e (γ' t)) (γ t) (e.apply_symm_apply (γ t)))
  let _ : ChartedSpace (Space n) X' := homeomorphChartedSpace f
  have : IsManifold (𝓡 n) ∞ X' := homeomorphChartedSpace_isManifold f
  let _ : Bundle.RiemannianBundle (fun x : X' => TangentSpace (𝓡 n) x) :=
    ⟨homeomorphRiemannianMetric f⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Space n) (fun x : X' => TangentSpace (𝓡 n) x) :=
    homeomorph_isContMDiffRiemannianBundle f
  have : IsRiemannianManifold (𝓡 n) X' := homeomorph_isRiemannianManifold f iso.isometry
  obtain ⟨p, ip, equal⟩ := small n X' hn k
  refine ⟨iso ∘ p, iso.injective.comp ip, fun i j => ?_⟩
  have cells (l : Fin k) : iso ⁻¹' cell (iso ∘ p) l = cell p l := by
    ext x
    simp [cell, iso.dist_eq]
  simpa only [← cells, iso.hausdorffMeasure_preimage] using equal i j

end VoronoiGeometry

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_437584.main := by
  intro circle regular polar fixedPoint
  exact transfer_from_small (equal_volume_small circle regular polar fixedPoint)

end
end OMA.R_mo_437584_R1

end R383_red

/- ===== verbatim: proofs/mo-437584.R1.H1.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H1

namespace OMA.P_mo_437584_R1_H1

open Bundle Manifold MeasureTheory Set Filter
open scoped Bundle ContDiff Manifold Topology ENNReal
open OMA.S_mo_437584 (Space)

noncomputable section

/-- Canonical linear equivalence between `ℝ` and `Space 1`. -/
def lineToSpace1 : ℝ ≃L[ℝ] Space 1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm

/-- Helper: a real function with continuous derivative on an open interval is `C^1`. -/
lemma contDiffOn_one_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Ioo a b)) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt, ?_⟩
  refine hcont.congr fun t ht => ?_
  rw [derivWithin_of_isOpen isOpen_Ioo ht, (hderiv t ht).deriv]

/-- A `C^1` function on an open interval with `|g'(t)| = 1` everywhere has constant derivative. -/
lemma deriv_const_of_abs_eq_one {g : ℝ → ℝ} {a b t₀ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (habs : ∀ t ∈ Ioo a b, |deriv g t| = 1) :
    ∀ t ∈ Ioo a b, deriv g t = deriv g t₀ := by
  have hcont : ContinuousOn (deriv g) (Ioo a b) := by
    have h1 := (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mp hg |>.2
    exact h1.congr fun t ht => (derivWithin_of_isOpen isOpen_Ioo ht).symm
  have hS_open : IsOpen {t ∈ Ioo a b | deriv g t = deriv g t₀} := by
    have hne : ∀ t ∈ Ioo a b, deriv g t = deriv g t₀ ↔ |deriv g t - deriv g t₀| < 1 := by
      intro t ht
      constructor
      · intro h; simp [h]
      · intro hlt
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (habs t ht) with h1 | h1 <;>
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (habs t₀ ht₀) with h2 | h2 <;>
        rw [h1, h2] at hlt ⊢ <;> norm_num at hlt
    have heq : {t ∈ Ioo a b | deriv g t = deriv g t₀} =
        Ioo a b ∩ (fun t => |deriv g t - deriv g t₀|) ⁻¹' Iio 1 := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]
      exact and_congr_right (hne t)
    rw [heq]
    exact ((hcont.sub continuousOn_const).abs).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  have hT_open : IsOpen {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} := by
    have heq : {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} =
        Ioo a b ∩ (deriv g) ⁻¹' {deriv g t₀}ᶜ := by
      ext t; simp
    rw [heq]
    exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hsub : Ioo a b ⊆ {t ∈ Ioo a b | deriv g t = deriv g t₀} ∪
      {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} := fun t ht => by
    by_cases h : deriv g t = deriv g t₀
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hdisj : Disjoint {t ∈ Ioo a b | deriv g t = deriv g t₀}
      {t ∈ Ioo a b | deriv g t ≠ deriv g t₀} :=
    disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hleft := (isPreconnected_Ioo (a := a) (b := b)).subset_left_of_subset_union
    hS_open hT_open hdisj hsub ⟨t₀, ht₀, ⟨ht₀, rfl⟩⟩
  intro t ht
  exact (hleft ht).2

lemma mfderiv_real_apply_one (g : ℝ → ℝ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t) = deriv g t := by
  rw [mfderiv_eq_fderiv]
  rfl

section BasicManifold

variable {M : Type} [MetricSpace M] [ChartedSpace (Space 1) M]

/-- Velocity vector of a curve `f : ℝ → M` at `t : ℝ`, packaged in the tangent bundle. -/
def vel (f : ℝ → M) (t : ℝ) : TangentBundle 𝓘(ℝ, Space 1) M :=
  tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))

lemma vel_proj (f : ℝ → M) (t : ℝ) : (vel f t).proj = f t := rfl

lemma vel_snd (f : ℝ → M) (t : ℝ) :
    (vel f t).2 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := rfl

lemma vel_congr_of_eventuallyEq {f₁ f₂ : ℝ → M} {t : ℝ} (h : f₁ =ᶠ[𝓝 t] f₂) :
    vel f₁ t = vel f₂ t := by
  refine TotalSpace.ext h.eq_of_nhds ?_
  change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
  have hmd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t :=
    h.mfderiv_eq
  exact heq_of_eq (congrArg (fun L => L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) hmd)

lemma mfderiv_comp_real_apply_one {f : ℝ → M} {g : ℝ → ℝ} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (g t))
    (hg : DifferentiableAt ℝ g t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (f ∘ g) t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      deriv g t • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (g t) (1 : TangentSpace 𝓘(ℝ, ℝ) (g t)) := by
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t :=
    mdifferentiableAt_iff_differentiableAt.mpr hg
  have hcomp := mfderiv_comp t hf hg_md
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (f ∘ g) t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (g t)
        (deriv g t • (1 : TangentSpace 𝓘(ℝ, ℝ) (g t))) := by
    have h0 := congrArg (fun L => L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at h0
    refine h0.trans ?_
    congr 1
    exact (mfderiv_real_apply_one g t).trans (mul_one (deriv g t)).symm
  exact h1.trans (map_smul _ _ _)

/-- Velocity of a shifted curve `s ↦ f (s + c)` equals the velocity of `f` at `t + c`. -/
lemma vel_comp_add_const {f : ℝ → M} {c t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f (t + c)) :
    vel (fun s => f (s + c)) t = vel f (t + c) := by
  have hadd_d : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
  have hadd_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t :=
    mdifferentiableAt_iff_differentiableAt.mpr hadd_d.differentiableAt
  change tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (f ∘ fun s : ℝ => s + c)
    (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) = _
  rw [tangentMap_comp_at _ hf hadd_md]
  congr 1
  refine TotalSpace.ext rfl ?_
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s + c) t (1 : TangentSpace 𝓘(ℝ, ℝ) t) =
      (1 : TangentSpace 𝓘(ℝ, ℝ) (t + c)) :=
    (mfderiv_real_apply_one _ _).trans hadd_d.deriv
  exact heq_of_eq hval

end BasicManifold

section UnitChartDefs

variable {M : Type} [MetricSpace M]
  [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]

/-- A `C^1` unit-speed local coordinate chart from an open interval `(a, b)` into `M`. -/
structure UnitChart (M : Type) [MetricSpace M]
    [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)] where
  toOPH : OpenPartialHomeomorph ℝ M
  a : ℝ
  b : ℝ
  hab : a < b
  source_eq : toOPH.source = Ioo a b
  contMDiff_toFun : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 toOPH (Ioo a b)
  contMDiff_invFun : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 toOPH.symm toOPH.target
  unit_speed : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) toOPH t 1‖ = 1

lemma UnitChart.mdifferentiableAt_toFun (U : UnitChart M) {t : ℝ} (ht : t ∈ Ioo U.a U.b) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH t :=
  (U.contMDiff_toFun t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt
    (isOpen_Ioo.mem_nhds ht)

lemma UnitChart.mdifferentiableAt_invFun (U : UnitChart M) {x : M} (hx : x ∈ U.toOPH.target) :
    MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm x :=
  (U.contMDiff_invFun x hx).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt
    (U.toOPH.open_target.mem_nhds hx)

/-- Affine reparametrization (`t ↦ σ * t + c`, `σ ∈ {1, -1}`) and restriction of a `UnitChart`. -/
def UnitChart.affine (U : UnitChart M) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c a' b' : ℝ)
    (hab' : a' < b') (hsub : ∀ t ∈ Ioo a' b', σ * t + c ∈ Ioo U.a U.b) : UnitChart M := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let aff : ℝ ≃ₜ ℝ :=
    { toFun := fun t => σ * t + c
      invFun := fun s => σ * (s - c)
      left_inv := fun t => by
        dsimp only
        calc σ * (σ * t + c - c) = (σ * σ) * t := by ring
          _ = t := by rw [hσ2, one_mul]
      right_inv := fun s => by
        dsimp only
        calc σ * (σ * (s - c)) + c = (σ * σ) * (s - c) + c := by ring
          _ = s := by rw [hσ2, one_mul]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e_dom : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.ofSet (Ioo a' b') isOpen_Ioo
  let e : OpenPartialHomeomorph ℝ M := (e_dom.trans aff.toOpenPartialHomeomorph).trans U.toOPH
  have hsrc : e.source = Ioo a' b' := by
    ext t
    simp only [e, e_dom, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.ofSet_apply,
      mem_inter_iff, mem_preimage, mem_univ, and_true, U.source_eq]
    change t ∈ Ioo a' b' ∧ σ * t + c ∈ Ioo U.a U.b ↔ t ∈ Ioo a' b'
    exact ⟨fun h => h.1, fun ht => ⟨ht, hsub t ht⟩⟩
  have hsub_tgt : e.target ⊆ U.toOPH.target := fun x hx => by
    have hx' : x ∈ U.toOPH.target ∩ U.toOPH.symm ⁻¹' (e_dom.trans aff.toOpenPartialHomeomorph).target := by
      simpa only [e, OpenPartialHomeomorph.trans_target] using hx
    exact hx'.1
  have hfun : (e : ℝ → M) = U.toOPH ∘ (fun r : ℝ => σ * r + c) := rfl
  refine
    { toOPH := e
      a := a'
      b := b'
      hab := hab'
      source_eq := hsrc
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_
      unit_speed := ?_ }
  · have haff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => σ * t + c) (Ioo a' b') := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (contDiff_const.mul contDiff_id |>.add contDiff_const).contDiffOn
    exact U.contMDiff_toFun.comp haff (fun t ht => hsub t ht)
  · have haff_inv : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => σ * (s - c)) (Ioo U.a U.b) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn
    have hinv_u : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 U.toOPH.symm e.target :=
      U.contMDiff_invFun.mono hsub_tgt
    have hmaps : MapsTo U.toOPH.symm e.target (Ioo U.a U.b) := fun x hx => by
      rw [← U.source_eq]
      exact U.toOPH.map_target (hsub_tgt hx)
    exact haff_inv.comp hinv_u hmaps
  · intro t ht
    have haff_d : HasDerivAt (fun r : ℝ => σ * r + c) σ t := by
      simpa using ((hasDerivAt_id t).const_mul σ).add_const c
    have hcomp := mfderiv_comp_real_apply_one (f := U.toOPH) (g := fun r : ℝ => σ * r + c)
      (U.mdifferentiableAt_toFun (hsub t ht)) haff_d.differentiableAt
    rw [haff_d.deriv] at hcomp
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ fun r : ℝ => σ * r + c) t 1‖ = 1
    rw [hcomp, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, U.unit_speed _ (hsub t ht)]

/-! ### Stage 1: Local `C^1` unit-speed parametrizations -/

/-- Stage 1: Around every point `x₀ : M`, there exists a `C^1` unit-speed local coordinate chart
`U` defined on `(-ε, ε)` with `U.toOPH 0 = x₀`. -/
lemma exists_unitChart_at
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    (x₀ : M) :
    ∃ (ε : ℝ) (U : UnitChart M), 0 < ε ∧ U.a = -ε ∧ U.b = ε ∧ U.toOPH 0 = x₀ := by
  let ψ : OpenPartialHomeomorph M (Space 1) := chartAt (Space 1) x₀
  let t₀ : ℝ := lineToSpace1.symm (ψ x₀)
  have ht₀_mem : t₀ ∈ lineToSpace1 ⁻¹' ψ.target := by
    simp only [mem_preimage, t₀, ContinuousLinearEquiv.apply_symm_apply]
    exact ψ.map_source (mem_chart_source (Space 1) x₀)
  have hopen_pre : IsOpen (lineToSpace1 ⁻¹' ψ.target) :=
    ψ.open_target.preimage lineToSpace1.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pre t₀ ht₀_mem
  have hab_sub : Ioo (t₀ - r) (t₀ + r) ⊆ lineToSpace1 ⁻¹' ψ.target := by
    intro t ht
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_sub : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ Ioo (t₀ - r) (t₀ + r) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha't₀ : t₀ - r / 2 < t₀ := by linarith
  have ht₀b' : t₀ < t₀ + r / 2 := by linarith
  have ha'b' : t₀ - r / 2 < t₀ + r / 2 := by linarith
  let c : ℝ → M := fun t => ψ.symm (lineToSpace1 t)
  have hc_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ∞ c (Ioo (t₀ - r) (t₀ + r)) := by
    have hL : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ∞ (lineToSpace1 : ℝ → Space 1)
        (Ioo (t₀ - r) (t₀ + r)) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact lineToSpace1.contDiff.contDiffOn
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, Space 1)) (H := Space 1) (x := x₀)).comp
      hL (fun t ht => hab_sub ht)
  let v : ∀ t : ℝ, TangentSpace 𝓘(ℝ, Space 1) (c t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t 1
  have hv_ne : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), v t ≠ 0 := by
    intro t ht hv0
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t :=
      (hc_smooth t ht).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        (isOpen_Ioo.mem_nhds ht)
    have hct_src : c t ∈ ψ.source := ψ.map_target (hab_sub ht)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (fun x => lineToSpace1.symm (ψ x)) (c t) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) ψ (c t) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Space 1)) (H := Space 1) (n := ∞) (x := x₀) (c t)
          hct_src).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
            (ψ.open_source.mem_nhds hct_src)
      have h2 : MDifferentiableAt 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (lineToSpace1.symm : Space 1 → ℝ) (ψ (c t)) :=
        mdifferentiableAt_iff_differentiableAt.mpr lineToSpace1.symm.differentiableAt
      exact h2.comp (c t) h1
    have hev : (fun s => lineToSpace1.symm (ψ (c s))) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [c, id_eq, ψ.right_inv (hab_sub hs), ContinuousLinearEquiv.symm_apply_apply]
    have hcomp := mfderiv_comp t hψ_md hc_md
    have heq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t =
        (mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (fun x => lineToSpace1.symm (ψ x)) (c t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t) :=
      hev.mfderiv_eq.symm.trans hcomp
    have h1 := congrArg (fun L => L (1 : TangentSpace 𝓘(ℝ, ℝ) t)) heq
    rw [mfderiv_id] at h1
    change (1 : ℝ) =
      mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) (fun x => lineToSpace1.symm (ψ x)) (c t) (v t) at h1
    rw [hv0, map_zero] at h1
    change (1 : ℝ) = (0 : ℝ) at h1
    norm_num at h1
  let h : ℝ → ℝ := fun t => inner ℝ (v t) (v t)
  have hh_pos : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), 0 < h t :=
    fun t ht => real_inner_self_pos.mpr (hv_ne t ht)
  have hh_cont : ContinuousOn h (Ioo (t₀ - r) (t₀ + r)) := by
    have htm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Space 1).prod 𝓘(ℝ, Space 1)) ∞
        (tangentMapWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (Ioo (t₀ - r) (t₀ + r)))
        (π ℝ (TangentSpace 𝓘(ℝ, ℝ)) ⁻¹' Ioo (t₀ - r) (t₀ + r)) :=
      hc_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) isOpen_Ioo.uniqueMDiffOn
    have hsec : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun t : ℝ => TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
        (Ioo (t₀ - r) (t₀ + r)) := by
      intro t _
      rw [contMDiffWithinAt_section]
      refine contMDiffWithinAt_const (c := (1 : ℝ)) |>.congr (fun x _ => ?_) ?_
      · simp [mfld_simps]; rfl
      · simp [mfld_simps]; rfl
    have hvc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Space 1).prod 𝓘(ℝ, Space 1)) ∞
        (fun t : ℝ => TotalSpace.mk' (Space 1) (E := fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)
          (c t) (v t))
        (Ioo (t₀ - r) (t₀ + r)) := by
      have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Space 1).prod 𝓘(ℝ, Space 1)) ∞
          (fun t : ℝ => tangentMapWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (Ioo (t₀ - r) (t₀ + r))
            (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)))
          (Ioo (t₀ - r) (t₀ + r)) :=
        htm.comp hsec (fun t ht => ht)
      refine hcomp.congr fun t ht => ?_
      refine TotalSpace.ext rfl ?_
      change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c t 1)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (Ioo (t₀ - r) (t₀ + r)) t 1)
      exact heq_of_eq (by rw [mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)])
    exact (hvc.inner_bundle hvc).continuousOn
  let σ : ℝ → ℝ := fun t => Real.sqrt (h t)
  have hσ_pos : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), 0 < σ t :=
    fun t ht => Real.sqrt_pos.mpr (hh_pos t ht)
  have hσ_cont : ContinuousOn σ (Ioo (t₀ - r) (t₀ + r)) := hh_cont.sqrt
  have hσ_norm : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), σ t = ‖v t‖ :=
    fun t _ => (norm_eq_sqrt_real_inner (v t)).symm
  let s : ℝ → ℝ := fun t => ∫ u in t₀..t, σ u
  have hs_t₀ : s t₀ = 0 := intervalIntegral.integral_same
  have hs_deriv : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), HasDerivAt s (σ t) t := by
    intro t ht
    have huIcc : uIcc t₀ t ⊆ Ioo (t₀ - r) (t₀ + r) := by
      intro x hx
      rcases le_total t₀ t with hle | hle
      · rw [uIcc_of_le hle] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
      · rw [uIcc_of_ge hle] at hx
        exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩
    have hint : IntervalIntegrable σ volume t₀ t :=
      (hσ_cont.mono huIcc).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter σ (𝓝 t) volume := by
      have h1 := hσ_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo t
      rwa [isOpen_Ioo.nhdsWithin_eq ht] at h1
    exact intervalIntegral.integral_hasDerivAt_right hint hsm
      (hσ_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hs_c1 : ContDiffOn ℝ 1 s (Ioo (t₀ - r) (t₀ + r)) :=
    contDiffOn_one_of_hasDerivAt hs_deriv hσ_cont
  have hs_mono : StrictMonoOn s (Icc (t₀ - r / 2) (t₀ + r / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hs_c1.continuousOn.mono hIcc_sub) ?_
    intro t ht
    rw [interior_Icc] at ht
    have htab : t ∈ Ioo (t₀ - r) (t₀ + r) := hIcc_sub ⟨ht.1.le, ht.2.le⟩
    rw [(hs_deriv t htab).deriv]
    exact hσ_pos t htab
  have hs_img : s '' Ioo (t₀ - r / 2) (t₀ + r / 2) = Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) :=
    (hs_c1.continuousOn.mono hIcc_sub).image_Ioo_of_strictMonoOn ha'b'.le hs_mono
  have hsa'_neg : s (t₀ - r / 2) < 0 :=
    hs_t₀ ▸ hs_mono ⟨le_rfl, ha'b'.le⟩ ⟨ha't₀.le, ht₀b'.le⟩ ha't₀
  have hsb'_pos : 0 < s (t₀ + r / 2) :=
    hs_t₀ ▸ hs_mono ⟨ha't₀.le, ht₀b'.le⟩ ⟨ha'b'.le, le_rfl⟩ ht₀b'
  let ε : ℝ := min (-s (t₀ - r / 2)) (s (t₀ + r / 2))
  have hε_pos : 0 < ε := lt_min (neg_pos.mpr hsa'_neg) hsb'_pos
  have hε_sub : Ioo (-ε) ε ⊆ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := fun y hy =>
    ⟨by linarith [min_le_left (-s (t₀ - r / 2)) (s (t₀ + r / 2)), hy.1],
     by linarith [min_le_right (-s (t₀ - r / 2)) (s (t₀ + r / 2)), hy.2]⟩
  let s_sub : Ioo (t₀ - r / 2) (t₀ + r / 2) → Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := fun t =>
    ⟨s t.1, hs_img ▸ mem_image_of_mem s t.2⟩
  have hs_sub_mono : StrictMono s_sub := fun x y hxy =>
    hs_mono ⟨x.2.1.le, x.2.2.le⟩ ⟨y.2.1.le, y.2.2.le⟩ hxy
  have hs_sub_surj : Function.Surjective s_sub := fun y => by
    have hy : y.1 ∈ s '' Ioo (t₀ - r / 2) (t₀ + r / 2) := hs_img.symm ▸ y.2
    rcases hy with ⟨t, ht, hst⟩
    exact ⟨⟨t, ht⟩, Subtype.ext hst⟩
  let h_iso : Ioo (t₀ - r / 2) (t₀ + r / 2) ≃ₜ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) :=
    (hs_sub_mono.orderIsoOfSurjective s_sub hs_sub_surj).toHomeomorph
  let u : ℝ → ℝ := fun y =>
    if hy : y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) then (h_iso.symm ⟨y, hy⟩ : ℝ) else t₀
  have hu_mem : ∀ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)), u y ∈ Ioo (t₀ - r / 2) (t₀ + r / 2) :=
    fun y hy => by simp only [u, dif_pos hy]; exact (h_iso.symm ⟨y, hy⟩).2
  have hsu : ∀ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)), s (u y) = y := fun y hy => by
    simp only [u, dif_pos hy]
    exact congrArg Subtype.val (h_iso.apply_symm_apply ⟨y, hy⟩)
  have hus : ∀ t ∈ Ioo (t₀ - r / 2) (t₀ + r / 2), u (s t) = t := fun t ht => by
    have hst : s t ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := hs_img ▸ mem_image_of_mem s ht
    simp only [u, dif_pos hst]
    exact congrArg Subtype.val (h_iso.symm_apply_apply ⟨t, ht⟩)
  have hu_cont : ContinuousOn u (Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))) := by
    have h1 : Continuous (fun y : Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) => (h_iso.symm y : ℝ)) :=
      continuous_subtype_val.comp h_iso.symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    refine h1.congr fun y => ?_
    simp only [domRestrict_apply, u, dif_pos y.2]
  have hu_deriv : ∀ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)), HasDerivAt u (σ (u y))⁻¹ y := by
    intro y hy
    have huy_ab : u y ∈ Ioo (t₀ - r) (t₀ + r) :=
      hIcc_sub ⟨(hu_mem y hy).1.le, (hu_mem y hy).2.le⟩
    exact (hs_deriv (u y) huy_ab).of_local_left_inverse
      (hu_cont.continuousAt (isOpen_Ioo.mem_nhds hy))
      (hσ_pos (u y) huy_ab).ne'
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) hsu)
  have hu_c1 : ContDiffOn ℝ 1 u (Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))) := by
    refine contDiffOn_one_of_hasDerivAt hu_deriv ?_
    refine ContinuousOn.inv₀ (hσ_cont.comp hu_cont fun y hy =>
      hIcc_sub ⟨(hu_mem y hy).1.le, (hu_mem y hy).2.le⟩) ?_
    intro y hy
    exact (hσ_pos (u y) (hIcc_sub ⟨(hu_mem y hy).1.le, (hu_mem y hy).2.le⟩)).ne'
  let s_oph : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := s
      invFun := u
      source := Ioo (t₀ - r / 2) (t₀ + r / 2)
      target := Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))
      map_source' := fun t ht => hs_img ▸ mem_image_of_mem s ht
      map_target' := hu_mem
      left_inv' := hus
      right_inv' := hsu
      open_source := isOpen_Ioo
      open_target := isOpen_Ioo
      continuousOn_toFun := hs_c1.continuousOn.mono (fun t ht => hIcc_sub ⟨ht.1.le, ht.2.le⟩)
      continuousOn_invFun := hu_cont }
  let e_dom : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.ofSet (Ioo (-ε) ε) isOpen_Ioo
  let e_u : OpenPartialHomeomorph ℝ ℝ := e_dom.trans s_oph.symm
  let e_c : OpenPartialHomeomorph ℝ M := lineToSpace1.toHomeomorph.toOpenPartialHomeomorph.trans ψ.symm
  let e : OpenPartialHomeomorph ℝ M := e_u.trans e_c
  have he_src : e.source = Ioo (-ε) ε := by
    ext y
    simp only [e, e_u, e_dom, e_c, s_oph, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.ofSet_source, OpenPartialHomeomorph.ofSet_apply,
      OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      mem_inter_iff, mem_preimage, mem_univ, true_and]
    change (y ∈ Ioo (-ε) ε ∧ y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2))) ∧
      lineToSpace1 (u y) ∈ ψ.target ↔ y ∈ Ioo (-ε) ε
    refine ⟨fun h => h.1.1, fun hy => ⟨⟨hy, hε_sub hy⟩, ?_⟩⟩
    exact hab_sub (hIcc_sub ⟨(hu_mem y (hε_sub hy)).1.le, (hu_mem y (hε_sub hy)).2.le⟩)
  have he_tgt_sub : e.target ⊆ ψ.source := fun x hx => by
    have hx' : x ∈ e_c.target ∩ e_c.symm ⁻¹' e_u.target := by
      simpa only [e, OpenPartialHomeomorph.trans_target] using hx
    have hx'' : x ∈ ψ.symm.target ∩ ψ.symm.symm ⁻¹' lineToSpace1.toHomeomorph.toOpenPartialHomeomorph.target := by
      simpa only [e_c, OpenPartialHomeomorph.trans_target] using hx'.1
    exact hx''.1
  have he_maps_ab : MapsTo (fun x => lineToSpace1.symm (ψ x)) e.target (Ioo (t₀ - r) (t₀ + r)) := by
    intro x hx
    have h1 : e.symm x ∈ Ioo (-ε) ε := he_src ▸ e.map_target hx
    have hx_eq : e (e.symm x) = x := e.right_inv hx
    have hu_in : u (e.symm x) ∈ Ioo (t₀ - r / 2) (t₀ + r / 2) := hu_mem _ (hε_sub h1)
    have h_ab : u (e.symm x) ∈ Ioo (t₀ - r) (t₀ + r) := hIcc_sub ⟨hu_in.1.le, hu_in.2.le⟩
    have hval : lineToSpace1.symm (ψ x) = u (e.symm x) := by
      have h2 : e (e.symm x) = ψ.symm (lineToSpace1 (u (e.symm x))) := rfl
      calc lineToSpace1.symm (ψ x)
          = lineToSpace1.symm (ψ (e (e.symm x))) := by rw [hx_eq]
        _ = lineToSpace1.symm (ψ (ψ.symm (lineToSpace1 (u (e.symm x))))) := by rw [h2]
        _ = u (e.symm x) := by
            rw [ψ.right_inv (hab_sub h_ab), ContinuousLinearEquiv.symm_apply_apply]
    change lineToSpace1.symm (ψ x) ∈ Ioo (t₀ - r) (t₀ + r)
    rwa [hval]
  refine ⟨ε,
    { toOPH := e
      a := -ε
      b := ε
      hab := by linarith
      source_eq := he_src
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_
      unit_speed := ?_ },
    hε_pos, rfl, rfl, ?_⟩
  · have hu_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 u (Ioo (-ε) ε) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact hu_c1.mono hε_sub
    exact (hc_smooth.of_le (by simp)).comp hu_md fun y hy =>
      hIcc_sub ⟨(hu_mem y (hε_sub hy)).1.le, (hu_mem y (hε_sub hy)).2.le⟩
  · have hψ_md : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 (fun x => lineToSpace1.symm (ψ x)) e.target := by
      have h1 : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) 1 ψ e.target :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Space 1)) (H := Space 1) (n := ∞) (x := x₀)).of_le
          (by simp)).mono he_tgt_sub
      have h2 : ContMDiffOn 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) 1 (lineToSpace1.symm : Space 1 → ℝ) ψ.target := by
        rw [contMDiffOn_iff_contDiffOn]
        exact lineToSpace1.symm.contDiff.contDiffOn
      exact h2.comp h1 fun x hx => ψ.map_source (he_tgt_sub hx)
    exact (contMDiffOn_iff_contDiffOn.mpr hs_c1).comp hψ_md he_maps_ab
  · intro y hy
    have hy' : y ∈ Ioo (s (t₀ - r / 2)) (s (t₀ + r / 2)) := hε_sub hy
    have huy_ab : u y ∈ Ioo (t₀ - r) (t₀ + r) := hIcc_sub ⟨(hu_mem y hy').1.le, (hu_mem y hy').2.le⟩
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) c (u y) :=
      (hc_smooth (u y) huy_ab).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
        (isOpen_Ioo.mem_nhds huy_ab)
    have hu_d := hu_deriv y hy'
    have hcomp := mfderiv_comp_real_apply_one hc_md hu_d.differentiableAt
    rw [hu_d.deriv] at hcomp
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (c ∘ u) y 1‖ = 1
    rw [hcomp, norm_smul, Real.norm_eq_abs, ← hσ_norm (u y) huy_ab,
      abs_of_pos (inv_pos.mpr (hσ_pos (u y) huy_ab)), inv_mul_cancel₀ (hσ_pos (u y) huy_ab).ne']
  · change ψ.symm (lineToSpace1 (u 0)) = x₀
    have hu0 : u 0 = t₀ := by
      rw [← hs_t₀]
      exact hus t₀ ⟨ha't₀, ht₀b'⟩
    rw [hu0]
    simp only [t₀, ContinuousLinearEquiv.apply_symm_apply]
    exact ψ.left_inv (mem_chart_source (Space 1) x₀)

/-! ### Stage 2: 1D unit-speed tangent dichotomy and rigidity -/

/-- Pullback of a `C^1` unit-speed curve into a `UnitChart` has derivative `±1`. -/
lemma abs_deriv_chart_comp {U : UnitChart M} {f : ℝ → M} {a b t : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f (Ioo a b)) (ht : t ∈ Ioo a b)
    (hs : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t 1‖ = 1)
    (hft : f t ∈ U.toOPH.target) :
    |deriv (U.toOPH.symm ∘ f) t| = 1 := by
  let g : ℝ → ℝ := U.toOPH.symm ∘ f
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t :=
    (hf t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t := (U.mdifferentiableAt_invFun hft).comp t hf_md
  have hg_diff : DifferentiableAt ℝ g t := mdifferentiableAt_iff_differentiableAt.mp hg_md
  have hgt_src : g t ∈ Ioo U.a U.b := by
    rw [← U.source_eq]
    exact U.toOPH.map_target hft
  have hev : f =ᶠ[𝓝 t] U.toOPH ∘ g := by
    filter_upwards [hf_md.continuousAt.preimage_mem_nhds (U.toOPH.open_target.mem_nhds hft)] with r hr
    exact (U.toOPH.right_inv hr).symm
  have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t 1‖ =
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ g) t 1‖ :=
    congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖) (vel_congr_of_eventuallyEq hev)
  rw [hs, mfderiv_comp_real_apply_one (U.mdifferentiableAt_toFun hgt_src) hg_diff,
      norm_smul, Real.norm_eq_abs, U.unit_speed (g t) hgt_src, mul_one] at hnorm_eq
  exact hnorm_eq.symm

/-- Reconstructing `vel f t` from chart coordinates `(g t, deriv g t)`. -/
lemma vel_eq_tangentMap_chart {U : UnitChart M} {f : ℝ → M} {a b t : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f (Ioo a b)) (ht : t ∈ Ioo a b)
    (hft : f t ∈ U.toOPH.target) :
    vel f t = tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH
      (TotalSpace.mk' ℝ ((U.toOPH.symm ∘ f) t) (deriv (U.toOPH.symm ∘ f) t)) := by
  let g : ℝ → ℝ := U.toOPH.symm ∘ f
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t :=
    (hf t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  have hg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t := (U.mdifferentiableAt_invFun hft).comp t hf_md
  have hgt_src : g t ∈ Ioo U.a U.b := by
    rw [← U.source_eq]
    exact U.toOPH.map_target hft
  have hev : f =ᶠ[𝓝 t] U.toOPH ∘ g := by
    filter_upwards [hf_md.continuousAt.preimage_mem_nhds (U.toOPH.open_target.mem_nhds hft)] with r hr
    exact (U.toOPH.right_inv hr).symm
  rw [vel_congr_of_eventuallyEq hev]
  unfold vel
  rw [tangentMap_comp_at _ (U.mdifferentiableAt_toFun hgt_src) hg_md]
  congr 1
  refine TotalSpace.ext rfl ?_
  change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) (deriv g t)
  exact heq_of_eq (mfderiv_real_apply_one g t)

/-- Reading chart coordinates `(g t, deriv g t)` from `vel f t`. -/
lemma tangentMap_chart_symm_vel {U : UnitChart M} {f : ℝ → M} {a b t : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f (Ioo a b)) (ht : t ∈ Ioo a b)
    (hft : f t ∈ U.toOPH.target) :
    tangentMap 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm (vel f t) =
      TotalSpace.mk' ℝ ((U.toOPH.symm ∘ f) t) (deriv (U.toOPH.symm ∘ f) t) := by
  let g : ℝ → ℝ := U.toOPH.symm ∘ f
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f t :=
    (hf t ht).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds ht)
  unfold vel
  rw [← tangentMap_comp_at _ (U.mdifferentiableAt_invFun hft) hf_md]
  refine TotalSpace.ext rfl ?_
  change HEq (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) (deriv g t)
  exact heq_of_eq (mfderiv_real_apply_one g t)

/-- Stage 2 (Unsigned Rigidity): Two `C^1` unit-speed curves on `(a, b)` matching in position
and velocity at one point `t₀ ∈ (a, b)` match everywhere on `(a, b)`. -/
lemma unit_speed_unique_on_Ioo
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {f₁ f₂ : ℝ → M} {a b t₀ : ℝ}
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁ (Ioo a b))
    (hf₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ (Ioo a b))
    (hs₁ : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t 1‖ = 1)
    (hs₂ : ∀ t ∈ Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t 1‖ = 1)
    (ht₀ : t₀ ∈ Ioo a b) (hvel₀ : vel f₁ t₀ = vel f₂ t₀) :
    ∀ t ∈ Ioo a b, vel f₁ t = vel f₂ t := by
  let S : Set ℝ := {t ∈ Ioo a b | vel f₁ t = vel f₂ t}
  let T : Set ℝ := {t ∈ Ioo a b | vel f₁ t ≠ vel f₂ t}
  have hlocal : ∀ r ∈ Ioo a b, f₁ r = f₂ r →
      ∃ δ > 0, Ioo (r - δ) (r + δ) ⊆ Ioo a b ∧
        (r ∈ S → Ioo (r - δ) (r + δ) ⊆ S) ∧
        (r ∈ T → Ioo (r - δ) (r + δ) ⊆ T) := by
    intro r hr hfr
    obtain ⟨ε, U, hε, haU, hbU, hU0⟩ := exists_unitChart_at (M := M) (f₁ r)
    have h1tgt : f₁ r ∈ U.toOPH.target := by
      rw [← hU0]
      exact U.toOPH.map_source (by rw [U.source_eq, haU, hbU]; exact ⟨by linarith, hε⟩)
    have h2tgt : f₂ r ∈ U.toOPH.target := hfr ▸ h1tgt
    have hopen1 : IsOpen (Ioo a b ∩ f₁ ⁻¹' U.toOPH.target) :=
      hf₁.continuousOn.isOpen_inter_preimage isOpen_Ioo U.toOPH.open_target
    have hopen2 : IsOpen (Ioo a b ∩ f₂ ⁻¹' U.toOPH.target) :=
      hf₂.continuousOn.isOpen_inter_preimage isOpen_Ioo U.toOPH.open_target
    have hopen_int : IsOpen ((Ioo a b ∩ f₁ ⁻¹' U.toOPH.target) ∩ (Ioo a b ∩ f₂ ⁻¹' U.toOPH.target)) :=
      hopen1.inter hopen2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_int r ⟨⟨hr, h1tgt⟩, ⟨hr, h2tgt⟩⟩
    have hJ_sub_ab : Ioo (r - δ) (r + δ) ⊆ Ioo a b := fun t ht => by
      have hm : t ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_sub hm).1.1
    have hJ_tgt1 : MapsTo f₁ (Ioo (r - δ) (r + δ)) U.toOPH.target := fun t ht => by
      have hm : t ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_sub hm).1.2
    have hJ_tgt2 : MapsTo f₂ (Ioo (r - δ) (r + δ)) U.toOPH.target := fun t ht => by
      have hm : t ∈ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_sub hm).2.2
    let g₁ : ℝ → ℝ := U.toOPH.symm ∘ f₁
    let g₂ : ℝ → ℝ := U.toOPH.symm ∘ f₂
    have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Ioo (r - δ) (r + δ)) :=
      contMDiffOn_iff_contDiffOn.mp (U.contMDiff_invFun.comp (hf₁.mono hJ_sub_ab) hJ_tgt1)
    have hg₂_c1 : ContDiffOn ℝ 1 g₂ (Ioo (r - δ) (r + δ)) :=
      contMDiffOn_iff_contDiffOn.mp (U.contMDiff_invFun.comp (hf₂.mono hJ_sub_ab) hJ_tgt2)
    have hrJ : r ∈ Ioo (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
    have hdg₁ : ∀ t ∈ Ioo (r - δ) (r + δ), deriv g₁ t = deriv g₁ r :=
      deriv_const_of_abs_eq_one hg₁_c1 hrJ fun t ht =>
        abs_deriv_chart_comp hf₁ (hJ_sub_ab ht) (hs₁ t (hJ_sub_ab ht)) (hJ_tgt1 ht)
    have hdg₂ : ∀ t ∈ Ioo (r - δ) (r + δ), deriv g₂ t = deriv g₂ r :=
      deriv_const_of_abs_eq_one hg₂_c1 hrJ fun t ht =>
        abs_deriv_chart_comp hf₂ (hJ_sub_ab ht) (hs₂ t (hJ_sub_ab ht)) (hJ_tgt2 ht)
    refine ⟨δ, hδ_pos, hJ_sub_ab, ?_, ?_⟩
    · intro hrS t ht
      have hdg_eq : deriv g₁ r = deriv g₂ r := by
        have h1 := tangentMap_chart_symm_vel hf₁ hr h1tgt
        have h2 := tangentMap_chart_symm_vel hf₂ hr h2tgt
        rw [hrS.2] at h1
        exact eq_of_heq (TotalSpace.ext_iff.mp (h1.symm.trans h2)).2
      have hgt_eq : g₁ t = g₂ t :=
        isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
          (hg₁_c1.differentiableOn one_ne_zero)
          (hg₂_c1.differentiableOn one_ne_zero)
          (fun s hs => by rw [hdg₁ s hs, hdg₂ s hs, hdg_eq])
          hrJ (congrArg U.toOPH.symm hfr) ht
      refine ⟨hJ_sub_ab ht, ?_⟩
      rw [vel_eq_tangentMap_chart hf₁ (hJ_sub_ab ht) (hJ_tgt1 ht),
          vel_eq_tangentMap_chart hf₂ (hJ_sub_ab ht) (hJ_tgt2 ht)]
      congr 1
      refine TotalSpace.ext hgt_eq (heq_of_eq ?_)
      change deriv g₁ t = deriv g₂ t
      rw [hdg₁ t ht, hdg₂ t ht, hdg_eq]
    · intro hrT t ht
      refine ⟨hJ_sub_ab ht, ?_⟩
      intro htS
      have hdg_t : deriv g₁ t = deriv g₂ t := by
        have h1 := tangentMap_chart_symm_vel hf₁ (hJ_sub_ab ht) (hJ_tgt1 ht)
        have h2 := tangentMap_chart_symm_vel hf₂ (hJ_sub_ab ht) (hJ_tgt2 ht)
        rw [htS] at h1
        exact eq_of_heq (TotalSpace.ext_iff.mp (h1.symm.trans h2)).2
      have hdg_r : deriv g₁ r = deriv g₂ r := by
        rw [← hdg₁ t ht, ← hdg₂ t ht, hdg_t]
      have hvel_r : vel f₁ r = vel f₂ r := by
        rw [vel_eq_tangentMap_chart hf₁ hr h1tgt, vel_eq_tangentMap_chart hf₂ hr h2tgt]
        congr 1
        exact TotalSpace.ext (congrArg U.toOPH.symm hfr) (heq_of_eq hdg_r)
      exact hrT.2 hvel_r
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro r hr
    obtain ⟨δ, hδ, -, hsubS, -⟩ := hlocal r hr.1 (congrArg TotalSpace.proj hr.2)
    refine ⟨δ, hδ, fun t ht => hsubS hr ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro r hr
    by_cases hfr : f₁ r = f₂ r
    · obtain ⟨δ, hδ, -, -, hsubT⟩ := hlocal r hr.1 hfr
      refine ⟨δ, hδ, fun t ht => hsubT hr ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have hne_open : IsOpen (Ioo a b ∩ {t | f₁ t ≠ f₂ t}) := by
        have hclosed : IsClosed {p : M × M | p.1 = p.2} := isClosed_diagonal
        have hopen_compl : IsOpen {p : M × M | p.1 ≠ p.2} := hclosed.isOpen_compl
        have hcont_prod : ContinuousOn (fun t => (f₁ t, f₂ t)) (Ioo a b) :=
          hf₁.continuousOn.prodMk hf₂.continuousOn
        exact hcont_prod.isOpen_inter_preimage isOpen_Ioo hopen_compl
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hne_open r ⟨hr.1, hfr⟩
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have hm := hsub ht
      exact ⟨hm.1, fun hvel => hm.2 (congrArg TotalSpace.proj hvel)⟩
  have hsub : Ioo a b ⊆ S ∪ T := fun t ht => by
    by_cases h : vel f₁ t = vel f₂ t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hdisj : Disjoint S T := disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hleft := (isPreconnected_Ioo (a := a) (b := b)).subset_left_of_subset_union
    hS_open hT_open hdisj hsub ⟨t₀, ht₀, ⟨ht₀, hvel₀⟩⟩
  intro t ht
  exact (hleft ht).2

/-- At any point `x : M`, a unit-speed `UnitChart` centered at `x` can be oriented (kept or
reflected) to match any unit tangent vector `w` at `x`. -/
lemma orient_unitChart {U : UnitChart M} {δ : ℝ} (hδ : 0 < δ)
    (ha : U.a = -δ) (hb : U.b = δ)
    (w : TangentBundle 𝓘(ℝ, Space 1) M) (hw_proj : w.proj = U.toOPH 0) (hw_norm : ‖w.2‖ = 1) :
    ∃ U' : UnitChart M, U'.a = -δ ∧ U'.b = δ ∧ vel U'.toOPH 0 = w := by
  cases w with | mk p v =>
  dsimp only at hw_proj hw_norm
  subst hw_proj
  have h0_src : (0 : ℝ) ∈ Ioo U.a U.b := by rw [ha, hb]; exact ⟨by linarith, hδ⟩
  have h0_tgt : U.toOPH 0 ∈ U.toOPH.target := U.toOPH.map_source (by rwa [U.source_eq])
  have hleft0 : U.toOPH.symm (U.toOPH 0) = 0 := U.toOPH.left_inv (by rwa [U.source_eq])
  let α : ℝ := mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm (U.toOPH 0) v
  have hcomp_id : (U.toOPH ∘ U.toOPH.symm) =ᶠ[𝓝 (U.toOPH 0)] id :=
    Filter.eventually_of_mem (U.toOPH.open_target.mem_nhds h0_tgt)
      (fun x hx => U.toOPH.right_inv hx)
  have hmd_id : mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) (U.toOPH ∘ U.toOPH.symm) (U.toOPH 0) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Space 1) (U.toOPH 0)) := by
    rw [hcomp_id.mfderiv_eq, mfderiv_id]
  have hrec_tb : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH
      (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))) =
      TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v := by
    have hto_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH (U.toOPH.symm (U.toOPH 0)) :=
      U.mdifferentiableAt_toFun (by rw [hleft0]; exact h0_src)
    have htm_id : tangentMap 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) (U.toOPH ∘ U.toOPH.symm)
        (TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v) =
        TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v := by
      refine TotalSpace.ext hcomp_id.eq_of_nhds ?_
      change HEq (mfderiv 𝓘(ℝ, Space 1) 𝓘(ℝ, Space 1) (U.toOPH ∘ U.toOPH.symm) (U.toOPH 0) v) v
      exact heq_of_eq (by rw [hmd_id]; rfl)
    have htm_comp := tangentMap_comp_at
      (TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v)
      hto_md (U.mdifferentiableAt_invFun h0_tgt)
    have hsymm_eq : tangentMap 𝓘(ℝ, Space 1) 𝓘(ℝ, ℝ) U.toOPH.symm
        (TotalSpace.mk' (Space 1) (E := TangentSpace 𝓘(ℝ, Space 1)) (U.toOPH 0) v) =
        TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
          (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
      refine TotalSpace.ext hleft0 ?_
      exact heq_of_eq (mul_one α).symm
    rw [hsymm_eq] at htm_comp
    exact htm_comp.symm.trans htm_id
  have hrec : α • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH 0 (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = v := by
    have h1 := eq_of_heq (TotalSpace.ext_iff.mp hrec_tb).2
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH 0 (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = v at h1
    rwa [map_smul] at h1
  have hα_abs : |α| = 1 := by
    have h1 := congrArg norm hrec
    rw [norm_smul, Real.norm_eq_abs, U.unit_speed 0 h0_src, mul_one, hw_norm] at h1
    exact h1
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hα_abs with hα1 | hαm1
  · refine ⟨U, ha, hb, ?_⟩
    rw [hα1, one_smul] at hrec_tb
    exact hrec_tb
  · let U' := U.affine (-1) (Or.inr rfl) 0 (-δ) δ (by linarith) (fun t ht => by
      rw [ha, hb]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    refine ⟨U', rfl, rfl, ?_⟩
    have hneg_d : HasDerivAt (fun r : ℝ => (-1 : ℝ) * r + 0) (-1 : ℝ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-1 : ℝ)).add_const (0 : ℝ)
    have hneg_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (-1 : ℝ) * r + 0) 0 :=
      mdifferentiableAt_iff_differentiableAt.mpr hneg_d.differentiableAt
    have htm_comp := tangentMap_comp_at
      (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))
      (U.mdifferentiableAt_toFun (by simpa using h0_src)) hneg_md
    change tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ fun r : ℝ => (-1 : ℝ) * r + 0)
      (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) = _
    rw [htm_comp]
    have harg : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (-1 : ℝ) * r + 0)
        (TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) =
        TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
          (α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
      refine TotalSpace.ext (show (-1 : ℝ) * 0 + 0 = 0 by ring) ?_
      have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => (-1 : ℝ) * r + 0) 0
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          α • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) :=
        (mfderiv_real_apply_one _ _).trans
          (show deriv (fun r : ℝ => (-1 : ℝ) * r + 0) 0 = α * 1 by
            rw [hneg_d.deriv, hαm1, mul_one])
      exact heq_of_eq hval
    rw [harg]
    exact hrec_tb

/-! ### Stage 3: Uniform radius and global unit-speed curve -/

/-- Velocity dichotomy: two `C^1` unit-speed curves meeting at `r` either have the same velocity
at `r`, or match after reflecting the second curve across `r`. -/
lemma vel_eq_or_vel_reflect
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {f₁ f₂ : ℝ → M} {a b r : ℝ}
    (hf₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁ (Ioo a b))
    (hf₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ (Ioo a b))
    (hr : r ∈ Ioo a b)
    (hs₁ : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ r 1‖ = 1)
    (hs₂ : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ r 1‖ = 1)
    (hfr : f₁ r = f₂ r) :
    vel f₁ r = vel f₂ r ∨ vel f₁ r = vel (fun s => f₂ (2 * r - s)) r := by
  obtain ⟨ε, U, hε, haU, hbU, hU0⟩ := exists_unitChart_at (M := M) (f₁ r)
  have h1tgt : f₁ r ∈ U.toOPH.target := by
    have h0 : (0 : ℝ) ∈ U.toOPH.source := by rw [U.source_eq, haU, hbU]; exact ⟨by linarith, hε⟩
    have h := U.toOPH.map_source h0
    rwa [hU0] at h
  have h2tgt : f₂ r ∈ U.toOPH.target := hfr ▸ h1tgt
  have hdg1 := abs_deriv_chart_comp (U := U) hf₁ hr hs₁ h1tgt
  have hdg2 := abs_deriv_chart_comp (U := U) hf₂ hr hs₂ h2tgt
  let g₁ := U.toOPH.symm ∘ f₁
  let g₂ := U.toOPH.symm ∘ f₂
  have hg1_eq : deriv g₁ r = deriv g₂ r ∨ deriv g₁ r = -deriv g₂ r := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hdg1 with h1 | h1 <;>
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hdg2 with h2 | h2 <;>
    simp [g₁, g₂, h1, h2]
  rcases hg1_eq with hpos | hneg
  · left
    rw [vel_eq_tangentMap_chart hf₁ hr h1tgt, vel_eq_tangentMap_chart hf₂ hr h2tgt]
    congr 1
    exact TotalSpace.ext (congrArg U.toOPH.symm hfr) (heq_of_eq hpos)
  · right
    let η : ℝ → ℝ := fun s => 2 * r - s
    have hη_r : η r = r := by dsimp [η]; ring
    have hη_d : HasDerivAt η (-1 : ℝ) r := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * r - s) (0 - 1) r :=
        (hasDerivAt_const r (2 * r)).sub (hasDerivAt_id r)
      simpa using h1
    have hη_open : IsOpen (η ⁻¹' Ioo a b) := isOpen_Ioo.preimage (by dsimp [η]; fun_prop)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hη_open r (by rw [mem_preimage, hη_r]; exact hr)
    have hIoo_sub : Ioo (r - ρ) (r + ρ) ⊆ η ⁻¹' Ioo a b := fun s hs => by
      apply hρ_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hf₂_ref : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 (f₂ ∘ η) (Ioo (r - ρ) (r + ρ)) := by
      have hη_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η (Ioo (r - ρ) (r + ρ)) := by
        rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_const.sub contDiff_id).contDiffOn
      exact hf₂.comp hη_c1 fun s hs => hIoo_sub hs
    have hrρ : r ∈ Ioo (r - ρ) (r + ρ) := ⟨by linarith, by linarith⟩
    have h2tgt' : (f₂ ∘ η) r ∈ U.toOPH.target := by simpa [Function.comp_apply, hη_r] using h2tgt
    have hf₂_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ r :=
      (hf₂ r hr).mdifferentiableWithinAt one_ne_zero |>.mdifferentiableAt (isOpen_Ioo.mem_nhds hr)
    have hg₂_diff : DifferentiableAt ℝ g₂ r :=
      mdifferentiableAt_iff_differentiableAt.mp ((U.mdifferentiableAt_invFun h2tgt).comp r hf₂_md)
    have hdg_ref : deriv (U.toOPH.symm ∘ (f₂ ∘ η)) r = -deriv g₂ r := by
      have h1 : HasDerivAt g₂ (deriv g₂ (η r)) (η r) := hη_r.symm ▸ hg₂_diff.hasDerivAt
      have hcomp_d : HasDerivAt (g₂ ∘ η) (deriv g₂ (η r) * (-1 : ℝ)) r := h1.comp r hη_d
      rw [hη_r] at hcomp_d
      change deriv (g₂ ∘ η) r = -deriv g₂ r
      rw [hcomp_d.deriv]
      ring
    change vel f₁ r = vel (f₂ ∘ η) r
    rw [vel_eq_tangentMap_chart hf₁ hr h1tgt, vel_eq_tangentMap_chart hf₂_ref hrρ h2tgt']
    congr 1
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · simp only [Function.comp_apply, hη_r, hfr]
    · change deriv g₁ r = deriv (U.toOPH.symm ∘ (f₂ ∘ η)) r
      rw [hdg_ref, hneg]

/-- Global uniqueness of `C^1` unit-speed curves on `ℝ`. -/
lemma unit_speed_unique_global
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {f₁ f₂ : ℝ → M} {t₀ : ℝ}
    (hf₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁)
    (hf₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂)
    (hs₁ : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ t 1‖ = 1)
    (hs₂ : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ t 1‖ = 1)
    (hvel₀ : vel f₁ t₀ = vel f₂ t₀) :
    ∀ t : ℝ, f₁ t = f₂ t := by
  intro t
  let a := min t t₀ - 1
  let b := max t t₀ + 1
  have ht₀ : t₀ ∈ Ioo a b := ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩
  have h := unit_speed_unique_on_Ioo hf₁.contMDiffOn hf₂.contMDiffOn
    (fun s _ => hs₁ s) (fun s _ => hs₂ s) ht₀ hvel₀ t ht
  exact congrArg TotalSpace.proj h

/-- A symmetric `UnitChart` on `(-δ, δ)`. -/
abbrev SymChart (M : Type) [MetricSpace M]
    [ChartedSpace (Space 1) M] [IsManifold 𝓘(ℝ, Space 1) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)] (δ : ℝ) :=
  { U : UnitChart M // U.a = -δ ∧ U.b = δ }

/-- Compactness gives a uniform radius `δ > 0` such that every point of `M` is the center of a
`UnitChart` on `(-δ, δ)`. -/
lemma exists_uniform_unitChart
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [CompactSpace M] [Nonempty M] :
    ∃ (δ : ℝ) (ψ : M → SymChart M δ), 0 < δ ∧ ∀ y : M, (ψ y).1.toOPH 0 = y := by
  classical
  have hloc := fun x : M => exists_unitChart_at (M := M) x
  let ε : M → ℝ := fun x => (hloc x).choose
  let U : M → UnitChart M := fun x => (hloc x).choose_spec.choose
  have hε_pos : ∀ x, 0 < ε x := fun x => (hloc x).choose_spec.choose_spec.1
  have hUa : ∀ x, (U x).a = -ε x := fun x => (hloc x).choose_spec.choose_spec.2.1
  have hUb : ∀ x, (U x).b = ε x := fun x => (hloc x).choose_spec.choose_spec.2.2.1
  have hU0 : ∀ x, (U x).toOPH 0 = x := fun x => (hloc x).choose_spec.choose_spec.2.2.2
  let V : M → Set M := fun x => (U x).toOPH.target ∩ (U x).toOPH.symm ⁻¹' Ioo (-ε x / 2) (ε x / 2)
  have hV_open : ∀ x, IsOpen (V x) := fun x =>
    (U x).toOPH.continuousOn_invFun.isOpen_inter_preimage (U x).toOPH.open_target isOpen_Ioo
  have hV_mem : ∀ x, x ∈ V x := fun x => by
    have h0_src : (0 : ℝ) ∈ (U x).toOPH.source := by
      rw [(U x).source_eq, hUa x, hUb x]
      exact ⟨by linarith [hε_pos x], hε_pos x⟩
    have hx_tgt : x ∈ (U x).toOPH.target := by
      have h := (U x).toOPH.map_source h0_src
      rwa [hU0 x] at h
    have hsymm : (U x).toOPH.symm x = 0 := by
      have h := (U x).toOPH.left_inv h0_src
      rwa [hU0 x] at h
    refine ⟨hx_tgt, ?_⟩
    rw [mem_preimage, hsymm]
    exact ⟨by linarith [hε_pos x], by linarith [hε_pos x]⟩
  have hcov : (univ : Set M) ⊆ ⋃ x : M, V x := fun x _ => mem_iUnion.mpr ⟨x, hV_mem x⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV_open hcov
  have hF_ne : F.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty M›
    have hy := hF (mem_univ y₀)
    simp only [mem_iUnion] at hy
    rcases hy with ⟨x, hxF, _⟩
    exact ⟨x, hxF⟩
  let δ : ℝ := F.inf' hF_ne (fun x => ε x / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun x _ => by linarith [hε_pos x]
  have hδ_le : ∀ x ∈ F, δ ≤ ε x / 2 := fun x hx => Finset.inf'_le (fun z => ε z / 2) hx
  have hex : ∀ y : M, ∃ W : SymChart M δ, W.1.toOPH 0 = y := by
    intro y
    have hy := hF (mem_univ y)
    simp only [mem_iUnion] at hy
    rcases hy with ⟨x, hxF, hyV⟩
    let r : ℝ := (U x).toOPH.symm y
    have hr : r ∈ Ioo (-ε x / 2) (ε x / 2) := hyV.2
    have hsub : ∀ t ∈ Ioo (-δ) δ, 1 * t + r ∈ Ioo (U x).a (U x).b := fun t ht => by
      rw [hUa x, hUb x]
      have hle := hδ_le x hxF
      exact ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.2]⟩
    let W : UnitChart M := (U x).affine 1 (Or.inl rfl) r (-δ) δ (by linarith) hsub
    refine ⟨⟨W, rfl, rfl⟩, ?_⟩
    change (U x).toOPH (1 * 0 + r) = y
    rw [mul_zero, zero_add]
    exact (U x).toOPH.right_inv hyV.1
  exact ⟨δ, fun y => (hex y).choose, hδ_pos, fun y => (hex y).choose_spec⟩

/-- Stage 3: Construction of a global `C^1` unit-speed curve `γ : ℝ → M` together with uniform
local `UnitChart`s of radius `δ > 0` around every point of `M` and every time `t₀ : ℝ`. -/
lemma exists_global_unit_curve
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [CompactSpace M] [Nonempty M] :
    ∃ (δ : ℝ) (ψ : M → SymChart M δ) (γ : ℝ → M),
      0 < δ ∧
      (∀ y : M, (ψ y).1.toOPH 0 = y) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 γ ∧
      (∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t 1‖ = 1) ∧
      (∀ t₀ : ℝ, ∃ U : UnitChart M, U.a = t₀ - δ ∧ U.b = t₀ + δ ∧
        EqOn U.toOPH γ (Ioo (t₀ - δ) (t₀ + δ))) := by
  classical
  obtain ⟨δ, ψ, hδ, hψ0⟩ := exists_uniform_unitChart (M := M)
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_mem : h ∈ Ioo (-δ) δ := ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have hnh_mem : -h ∈ Ioo (-δ) δ := ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
  have orientAt : ∀ (w : TangentBundle 𝓘(ℝ, Space 1) M), ‖w.2‖ = 1 →
      ∃ W : SymChart M δ, vel W.1.toOPH 0 = w := fun w hw => by
    obtain ⟨U', ha', hb', hvel⟩ := orient_unitChart hδ (ψ w.proj).2.1 (ψ w.proj).2.2
      w (hψ0 w.proj).symm hw
    exact ⟨⟨U', ha', hb'⟩, hvel⟩
  let stepPos : SymChart M δ → SymChart M δ := fun U =>
    (orientAt (vel U.1.toOPH h) (U.1.unit_speed h (by rw [U.2.1, U.2.2]; exact hh_mem))).choose
  have hstepPos : ∀ U : SymChart M δ, vel (stepPos U).1.toOPH 0 = vel U.1.toOPH h := fun U =>
    (orientAt (vel U.1.toOPH h) (U.1.unit_speed h (by rw [U.2.1, U.2.2]; exact hh_mem))).choose_spec
  let stepNeg : SymChart M δ → SymChart M δ := fun U =>
    (orientAt (vel U.1.toOPH (-h)) (U.1.unit_speed (-h) (by rw [U.2.1, U.2.2]; exact hnh_mem))).choose
  have hstepNeg : ∀ U : SymChart M δ, vel (stepNeg U).1.toOPH 0 = vel U.1.toOPH (-h) := fun U =>
    (orientAt (vel U.1.toOPH (-h)) (U.1.unit_speed (-h) (by rw [U.2.1, U.2.2]; exact hnh_mem))).choose_spec
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let g_pos : ℕ → SymChart M δ := Nat.rec (ψ x₀) (fun _ U => stepPos U)
  let g_neg : ℕ → SymChart M δ := Nat.rec (ψ x₀) (fun _ U => stepNeg U)
  let g : ℤ → SymChart M δ := fun k =>
    match k with
    | Int.ofNat n => g_pos n
    | Int.negSucc n => g_neg (n + 1)
  have hg_overlap : ∀ k : ℤ, ∀ u ∈ Ioo (-h) δ, (g k).1.toOPH u = (g (k + 1)).1.toOPH (u - h) := by
    intro k
    have hsub1 : Ioo (-h) δ ⊆ Ioo (g k).1.a (g k).1.b := fun u hu => by
      rw [(g k).2.1, (g k).2.2]
      exact ⟨by dsimp [h] at hu; linarith [hu.1], hu.2⟩
    have hsub2 : ∀ u ∈ Ioo (-h) δ, u - h ∈ Ioo (g (k + 1)).1.a (g (k + 1)).1.b := fun u hu => by
      rw [(g (k + 1)).2.1, (g (k + 1)).2.2]
      exact ⟨by dsimp [h] at hu ⊢; linarith [hu.1], by dsimp [h] at hu ⊢; linarith [hu.2]⟩
    have hf1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 (g k).1.toOPH (Ioo (-h) δ) :=
      (g k).1.contMDiff_toFun.mono hsub1
    have hf2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 (fun u => (g (k + 1)).1.toOPH (u - h))
        (Ioo (-h) δ) := by
      have hsh : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun u : ℝ => u - h) (Ioo (-h) δ) := by
        rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_id.sub contDiff_const).contDiffOn
      exact (g (k + 1)).1.contMDiff_toFun.comp hsh hsub2
    have hs1 : ∀ u ∈ Ioo (-h) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (g k).1.toOPH u 1‖ = 1 :=
      fun u hu => (g k).1.unit_speed u (hsub1 hu)
    have hs2 : ∀ u ∈ Ioo (-h) δ,
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (fun s => (g (k + 1)).1.toOPH (s - h)) u 1‖ = 1 := by
      intro u hu
      have hsub_d : HasDerivAt (fun s : ℝ => s - h) 1 u := (hasDerivAt_id u).sub_const h
      have hcomp := mfderiv_comp_real_apply_one (f := (g (k + 1)).1.toOPH) (g := fun s => s - h)
        ((g (k + 1)).1.mdifferentiableAt_toFun (hsub2 u hu)) hsub_d.differentiableAt
      rw [hsub_d.deriv, one_smul] at hcomp
      change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ((g (k + 1)).1.toOPH ∘ fun s => s - h) u 1‖ = 1
      rw [hcomp]
      exact (g (k + 1)).1.unit_speed (u - h) (hsub2 u hu)
    cases k with
    | ofNat n =>
      have hk1 : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
      have hvel_h : vel (g (Int.ofNat n)).1.toOPH h =
          vel (fun s => (g (Int.ofNat n + 1)).1.toOPH (s - h)) h := by
        have h1 : vel (fun s => (g (Int.ofNat n + 1)).1.toOPH (s + (-h))) h =
            vel (g (Int.ofNat n + 1)).1.toOPH (h + (-h)) :=
          vel_comp_add_const ((g (Int.ofNat n + 1)).1.mdifferentiableAt_toFun
            (by rw [(g (Int.ofNat n + 1)).2.1, (g (Int.ofNat n + 1)).2.2]; simp [hδ]))
        have h2 : (fun s => (g (Int.ofNat n + 1)).1.toOPH (s - h)) =
            (fun s => (g (Int.ofNat n + 1)).1.toOPH (s + (-h))) := by ext s; ring_nf
        rw [h2, h1, add_neg_cancel]
        change vel (g_pos n).1.toOPH h = vel (g_pos (n + 1)).1.toOPH 0
        exact (hstepPos (g_pos n)).symm
      intro u hu
      have hu_eq := unit_speed_unique_on_Ioo hf1 hf2 hs1 hs2
        (t₀ := h) ⟨by linarith, by dsimp [h]; linarith⟩ hvel_h u hu
      exact congrArg TotalSpace.proj hu_eq
    | negSucc n =>
      have hgk1 : g (Int.negSucc n + 1) = g_neg n := by
        cases n with
        | zero => rfl
        | succ m => rfl
      have hvel_0 : vel (g (Int.negSucc n)).1.toOPH 0 =
          vel (fun s => (g (Int.negSucc n + 1)).1.toOPH (s - h)) 0 := by
        have h1 : vel (fun s => (g (Int.negSucc n + 1)).1.toOPH (s + (-h))) 0 =
            vel (g (Int.negSucc n + 1)).1.toOPH (0 + (-h)) :=
          vel_comp_add_const ((g (Int.negSucc n + 1)).1.mdifferentiableAt_toFun
            (by rw [(g (Int.negSucc n + 1)).2.1, (g (Int.negSucc n + 1)).2.2]; simp [hnh_mem]))
        have h2 : (fun s => (g (Int.negSucc n + 1)).1.toOPH (s - h)) =
            (fun s => (g (Int.negSucc n + 1)).1.toOPH (s + (-h))) := by ext s; ring_nf
        rw [h2, h1, zero_add, hgk1]
        exact hstepNeg (g_neg n)
      intro u hu
      have hu_eq := unit_speed_unique_on_Ioo hf1 hf2 hs1 hs2
        (t₀ := 0) ⟨by linarith, hδ⟩ hvel_0 u hu
      exact congrArg TotalSpace.proj hu_eq
  let γ : ℝ → M := fun t => (g ⌊t / h⌋).1.toOPH (t - (⌊t / h⌋ : ℝ) * h)
  have hγ_loc : ∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h),
      γ t = (g k).1.toOPH (t - (k : ℝ) * h) := by
    intro k t ht
    have hfl_ge : k - 1 ≤ ⌊t / h⌋ := by
      have hlt : ((k - 1 : ℤ) : ℝ) < t / h := by
        rw [lt_div_iff₀ hh_pos]
        push_cast
        linarith [ht.1]
      exact Int.le_floor.mpr hlt.le
    have hfl_lt : ⌊t / h⌋ < k + 1 := by
      have hlt : t / h < ((k + 1 : ℤ) : ℝ) := by
        rw [div_lt_iff₀ hh_pos]
        push_cast
        linarith [ht.2]
      exact Int.floor_lt.mpr hlt
    have hcases : ⌊t / h⌋ = k ∨ ⌊t / h⌋ = k - 1 := by omega
    rcases hcases with hEq | hEq
    · dsimp only [γ]
      rw [hEq]
    · dsimp only [γ]
      rw [hEq]
      have hu_mem : t - ((k - 1 : ℤ) : ℝ) * h ∈ Ioo (-h) δ := by
        have h1 : ((k : ℝ) - 1) * h < t := by linarith [ht.1]
        have h2 : t < (k : ℝ) * h + h := ht.2
        push_cast
        dsimp [h] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
      have hov := hg_overlap (k - 1) (t - ((k - 1 : ℤ) : ℝ) * h) hu_mem
      have hk_eq : (k - 1 : ℤ) + 1 = k := sub_add_cancel k 1
      rw [hk_eq] at hov
      rw [hov]
      congr 1
      push_cast
      ring
  have hγ_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 γ := by
    intro t₀
    let k : ℤ := ⌊t₀ / h⌋
    have ht₀_mem : t₀ ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h) := by
      have h1 : (k : ℝ) * h ≤ t₀ := (le_div_iff₀ hh_pos).mp (Int.floor_le (t₀ / h))
      have h2 : t₀ < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t₀ / h))
      exact ⟨by linarith, by linarith⟩
    have hloc_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1
        (fun t => (g k).1.toOPH (t - (k : ℝ) * h)) (Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h)) := by
      have hsh : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => t - (k : ℝ) * h)
          (Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h)) := by
        rw [contMDiffOn_iff_contDiffOn]
        exact (contDiff_id.sub contDiff_const).contDiffOn
      exact (g k).1.contMDiff_toFun.comp hsh fun t ht => by
        rw [(g k).2.1, (g k).2.2]
        exact ⟨by dsimp [h] at ht ⊢; linarith [ht.1], by dsimp [h] at ht ⊢; linarith [ht.2]⟩
    have hev : γ =ᶠ[𝓝 t₀] fun t => (g k).1.toOPH (t - (k : ℝ) * h) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) (hγ_loc k)
    exact ((hloc_c1 t₀ ht₀_mem).contMDiffAt (isOpen_Ioo.mem_nhds ht₀_mem)).congr_of_eventuallyEq hev
  have hγ_speed : ∀ t₀ : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t₀ 1‖ = 1 := by
    intro t₀
    let k : ℤ := ⌊t₀ / h⌋
    have ht₀_mem : t₀ ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + h) := by
      have h1 : (k : ℝ) * h ≤ t₀ := (le_div_iff₀ hh_pos).mp (Int.floor_le (t₀ / h))
      have h2 : t₀ < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t₀ / h))
      exact ⟨by linarith, by linarith⟩
    have hev : γ =ᶠ[𝓝 t₀] fun t => (g k).1.toOPH (t - (k : ℝ) * h) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) (hγ_loc k)
    have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t₀ 1‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (fun t => (g k).1.toOPH (t - (k : ℝ) * h)) t₀ 1‖ :=
      congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖) (vel_congr_of_eventuallyEq hev)
    rw [hnorm_eq]
    have hsub_d : HasDerivAt (fun t : ℝ => t - (k : ℝ) * h) 1 t₀ :=
      (hasDerivAt_id t₀).sub_const ((k : ℝ) * h)
    have hsub_in : t₀ - (k : ℝ) * h ∈ Ioo (g k).1.a (g k).1.b := by
      rw [(g k).2.1, (g k).2.2]
      exact ⟨by dsimp [h] at ht₀_mem ⊢; linarith [ht₀_mem.1],
             by dsimp [h] at ht₀_mem ⊢; linarith [ht₀_mem.2]⟩
    have hcomp := mfderiv_comp_real_apply_one (f := (g k).1.toOPH)
      (g := fun t : ℝ => t - (k : ℝ) * h)
      ((g k).1.mdifferentiableAt_toFun hsub_in) hsub_d.differentiableAt
    rw [hsub_d.deriv, one_smul] at hcomp
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) ((g k).1.toOPH ∘ fun t : ℝ => t - (k : ℝ) * h) t₀ 1‖ = 1
    rw [hcomp]
    exact (g k).1.unit_speed _ hsub_in
  have hγ_charts : ∀ t₀ : ℝ, ∃ U : UnitChart M, U.a = t₀ - δ ∧ U.b = t₀ + δ ∧
      EqOn U.toOPH γ (Ioo (t₀ - δ) (t₀ + δ)) := by
    intro t₀
    obtain ⟨V, hV_vel⟩ := orientAt (vel γ t₀) (hγ_speed t₀)
    have hsub : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), 1 * t + (-t₀) ∈ Ioo V.1.a V.1.b := fun t ht => by
      rw [V.2.1, V.2.2]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let U : UnitChart M := V.1.affine 1 (Or.inl rfl) (-t₀) (t₀ - δ) (t₀ + δ) (by linarith) hsub
    refine ⟨U, rfl, rfl, ?_⟩
    have hU_fun : (U.toOPH : ℝ → M) = fun t => V.1.toOPH (t + (-t₀)) := by
      ext t; change V.1.toOPH (1 * t + (-t₀)) = _; ring_nf
    have hvel_eq : vel U.toOPH t₀ = vel γ t₀ := by
      rw [hU_fun]
      have h0_mem : t₀ + (-t₀) ∈ Ioo V.1.a V.1.b := by
        rw [V.2.1, V.2.2, add_neg_cancel]; exact ⟨by linarith, hδ⟩
      rw [vel_comp_add_const (V.1.mdifferentiableAt_toFun h0_mem), add_neg_cancel, hV_vel]
    intro t ht
    have hU_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 U.toOPH (Ioo (t₀ - δ) (t₀ + δ)) :=
      U.contMDiff_toFun
    have hU_sp : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.toOPH s 1‖ = 1 :=
      U.unit_speed
    have heq := unit_speed_unique_on_Ioo (a := t₀ - δ) (b := t₀ + δ) hU_c1 hγ_c1.contMDiffOn
      hU_sp (fun s _ => hγ_speed s) (t₀ := t₀) ⟨by linarith, by linarith⟩ hvel_eq t ht
    exact congrArg TotalSpace.proj heq
  exact ⟨δ, ψ, γ, hδ, hψ0, hγ_c1, hγ_speed, hγ_charts⟩

/-! ### Stage 4: Surjectivity, periodicity, minimal period `L > 0`, bijection `AddCircle L ≃ M` -/

/-- If `γ t₀ = U.1.toOPH r` for `r ∈ (-δ, δ)`, then `γ (t₀ - r)` or `γ (t₀ + r)` hits the
center `U.1.toOPH 0`. -/
lemma hit_center_of_mem_chart
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 γ)
    (hγ_speed : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t 1‖ = 1)
    {U : SymChart M δ} {t₀ r : ℝ} (hr : r ∈ Ioo (-δ) δ)
    (hhit : U.1.toOPH r = γ t₀) :
    γ (t₀ - r) = U.1.toOPH 0 ∨ γ (t₀ + r) = U.1.toOPH 0 := by
  let f₂ : ℝ → M := fun s => γ (s + (t₀ - r))
  have hf₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 U.1.toOPH (Ioo (-δ) δ) := by
    have h := U.1.contMDiff_toFun
    rwa [U.2.1, U.2.2] at h
  have hf₂ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ (Ioo (-δ) δ) := by
    have hsh : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => s + (t₀ - r)) := by
      rw [contMDiff_iff_contDiff]; exact contDiff_id.add contDiff_const
    exact (hγ_c1.comp hsh).contMDiffOn
  have hs₁ : ∀ s ∈ Ioo (-δ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) U.1.toOPH s 1‖ = 1 :=
    fun s hs => U.1.unit_speed s (by rw [U.2.1, U.2.2]; exact hs)
  have hs₂ : ∀ s ∈ Ioo (-δ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ s 1‖ = 1 := by
    intro s _
    have h1 := congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
      (vel_comp_add_const (f := γ) (c := t₀ - r) (t := s)
        (hγ_c1.mdifferentiable one_ne_zero _))
    exact h1.trans (hγ_speed (s + (t₀ - r)))
  have hfr : U.1.toOPH r = f₂ r := by dsimp [f₂]; ring_nf; exact hhit
  rcases vel_eq_or_vel_reflect hf₁ hf₂ hr (hs₁ r hr) (hs₂ r hr) hfr with hpos | hneg
  · left
    have h0 := unit_speed_unique_on_Ioo hf₁ hf₂ hs₁ hs₂ hr hpos 0 ⟨by linarith, hδ⟩
    have h0' : U.1.toOPH 0 = f₂ 0 := congrArg TotalSpace.proj h0
    simpa [f₂] using h0'.symm
  · right
    let f₃ : ℝ → M := fun s => f₂ (2 * r - s)
    have hf₃ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₃ (Ioo (-δ) δ) := by
      have haff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => (2 * r - s) + (t₀ - r)) := by
        rw [contMDiff_iff_contDiff]; exact (contDiff_const.sub contDiff_id).add contDiff_const
      exact (hγ_c1.comp haff).contMDiffOn
    have hs₃ : ∀ s ∈ Ioo (-δ) δ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₃ s 1‖ = 1 := by
      intro s _
      have haff_d : HasDerivAt (fun x : ℝ => (2 * r - x) + (t₀ - r)) (-1 : ℝ) s := by
        have h1 := ((hasDerivAt_const s (2 * r)).sub (hasDerivAt_id s)).add_const (t₀ - r)
        simpa using h1
      have hcomp := mfderiv_comp_real_apply_one (f := γ)
        (g := fun x : ℝ => (2 * r - x) + (t₀ - r))
        (hγ_c1.mdifferentiable one_ne_zero _) haff_d.differentiableAt
      rw [haff_d.deriv] at hcomp
      change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (γ ∘ fun x : ℝ => (2 * r - x) + (t₀ - r)) s 1‖ = 1
      rw [hcomp, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
      exact hγ_speed _
    have h0 := unit_speed_unique_on_Ioo hf₁ hf₃ hs₁ hs₃ hr hneg 0 ⟨by linarith, hδ⟩
    have h0' : U.1.toOPH 0 = f₃ 0 := congrArg TotalSpace.proj h0
    have hcalc : f₃ 0 = γ (t₀ + r) := by dsimp [f₃, f₂]; congr 1; ring
    exact (h0'.trans hcalc).symm

/-- Stage 4 + Stage 5 combined for a fixed compact connected 1D Riemannian manifold `M`. -/
lemma exists_isometryEquiv_addCircle
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space 1) ∞ (Space 1)
      (fun x : M => TangentSpace 𝓘(ℝ, Space 1) x)]
    [IsRiemannianManifold 𝓘(ℝ, Space 1) M] [CompactSpace M] [ConnectedSpace M] :
    ∃ L : ℝ, 0 < L ∧ Nonempty (M ≃ᵢ AddCircle L) := by
  classical
  obtain ⟨δ, ψ, γ, hδ, hψ0, hγ_c1, hγ_speed, hγ_charts⟩ := exists_global_unit_curve (M := M)
  have hγ_cont : Continuous γ := hγ_c1.continuous
  -- 4.1: `γ` is surjective (range is clopen and nonempty).
  have hrange_open : IsOpen (range γ) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨t₀, rfl⟩
    obtain ⟨U, haU, hbU, hUγ⟩ := hγ_charts t₀
    have ht₀_src : t₀ ∈ U.toOPH.source := by
      rw [U.source_eq, haU, hbU]; exact ⟨by linarith, by linarith⟩
    have hmem : γ t₀ ∈ U.toOPH.target := by
      rw [← hUγ ⟨by linarith, by linarith⟩]
      exact U.toOPH.map_source ht₀_src
    refine mem_of_superset (U.toOPH.open_target.mem_nhds hmem) fun z hz => ?_
    have hz_src : U.toOPH.symm z ∈ Ioo (t₀ - δ) (t₀ + δ) := by
      have h := U.toOPH.map_target hz
      rwa [U.source_eq, haU, hbU] at h
    exact ⟨U.toOPH.symm z, (hUγ hz_src).symm.trans (U.toOPH.right_inv hz)⟩
  have hrange_closed : IsClosed (range γ) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have h0_src : (0 : ℝ) ∈ (ψ y).1.toOPH.source := by
      rw [(ψ y).1.source_eq, (ψ y).2.1, (ψ y).2.2]; exact ⟨by linarith, hδ⟩
    have hy_tgt : y ∈ (ψ y).1.toOPH.target := by
      have h := (ψ y).1.toOPH.map_source h0_src
      rwa [hψ0 y] at h
    obtain ⟨z, hz_tgt, t₀, hzt₀⟩ :=
      mem_closure_iff.mp hy (ψ y).1.toOPH.target (ψ y).1.toOPH.open_target hy_tgt
    let r := (ψ y).1.toOPH.symm z
    have hr : r ∈ Ioo (-δ) δ := by
      have h := (ψ y).1.toOPH.map_target hz_tgt
      rwa [(ψ y).1.source_eq, (ψ y).2.1, (ψ y).2.2] at h
    have hhit : (ψ y).1.toOPH r = γ t₀ := ((ψ y).1.toOPH.right_inv hz_tgt).trans hzt₀.symm
    rcases hit_center_of_mem_chart hδ hγ_c1 hγ_speed hr hhit with h1 | h2
    · exact ⟨t₀ - r, h1.trans (hψ0 y)⟩
    · exact ⟨t₀ + r, h2.trans (hψ0 y)⟩
  have hγ_surj : Function.Surjective γ := by
    have hclopen : IsClopen (range γ) := ⟨hrange_closed, hrange_open⟩
    have hne : (range γ).Nonempty := ⟨γ 0, 0, rfl⟩
    have huniv : range γ = univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    exact range_eq_univ.mp huniv
  -- 4.2: Every self-intersection `γ t₁ = γ t₂` gives an exact global period `t₂ - t₁`.
  have hperiod_of_eq : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ → ∀ s : ℝ, γ (s + (t₂ - t₁)) = γ s := by
    intro t₁ t₂ heq
    by_cases h12 : t₁ = t₂
    · intro s; simp [h12]
    let f₁ : ℝ → M := fun s => γ (s + t₁)
    let f₂ : ℝ → M := fun s => γ (s + t₂)
    have hf₁_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₁ :=
      hγ_c1.comp (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))
    have hf₂_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₂ :=
      hγ_c1.comp (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))
    have hs₁ : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₁ s 1‖ = 1 := fun s => by
      have h1 := congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
        (vel_comp_add_const (f := γ) (c := t₁) (t := s) (hγ_c1.mdifferentiable one_ne_zero _))
      exact h1.trans (hγ_speed (s + t₁))
    have hs₂ : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₂ s 1‖ = 1 := fun s => by
      have h1 := congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
        (vel_comp_add_const (f := γ) (c := t₂) (t := s) (hγ_c1.mdifferentiable one_ne_zero _))
      exact h1.trans (hγ_speed (s + t₂))
    have h0_eq : f₁ 0 = f₂ 0 := by simpa [f₁, f₂] using heq
    rcases vel_eq_or_vel_reflect (a := -1) (b := 1) hf₁_c1.contMDiffOn hf₂_c1.contMDiffOn
        (r := 0) ⟨by norm_num, by norm_num⟩ (hs₁ 0) (hs₂ 0) h0_eq with hpos | hneg
    · have hall := unit_speed_unique_global hf₁_c1 hf₂_c1 hs₁ hs₂ hpos
      intro s
      have hs' := hall (s - t₁)
      dsimp only [f₁, f₂] at hs'
      have h1 : s - t₁ + t₁ = s := by ring
      have h2 : s - t₁ + t₂ = s + (t₂ - t₁) := by ring
      rw [h1, h2] at hs'
      exact hs'.symm
    · -- Reflection case leads to contradiction at midpoint `t_* = (t₁ + t₂) / 2`.
      exfalso
      let f₃ : ℝ → M := fun s => f₂ (2 * 0 - s)
      have hf₃_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) 1 f₃ :=
        hγ_c1.comp (contMDiff_iff_contDiff.mpr ((contDiff_const.sub contDiff_id).add contDiff_const))
      have hs₃ : ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) f₃ s 1‖ = 1 := fun s => by
        have haff_d : HasDerivAt (fun x : ℝ => (2 * 0 - x) + t₂) (-1 : ℝ) s := by
          have h1 := ((hasDerivAt_const s (2 * (0 : ℝ))).sub (hasDerivAt_id s)).add_const t₂
          simpa using h1
        have hcomp := mfderiv_comp_real_apply_one (f := γ)
          (g := fun x : ℝ => (2 * 0 - x) + t₂)
          (hγ_c1.mdifferentiable one_ne_zero _) haff_d.differentiableAt
        rw [haff_d.deriv] at hcomp
        change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (γ ∘ fun x : ℝ => (2 * 0 - x) + t₂) s 1‖ = 1
        rw [hcomp, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
        exact hγ_speed _
      have hall := unit_speed_unique_global hf₁_c1 hf₃_c1 hs₁ hs₃ hneg
      let t_mid : ℝ := (t₁ + t₂) / 2
      obtain ⟨U, haU, hbU, hUγ⟩ := hγ_charts t_mid
      have hsym := hall ((t₂ - t₁) / 2 + δ / 2)
      dsimp only [f₁, f₃, f₂] at hsym
      have hl : (t₂ - t₁) / 2 + δ / 2 + t₁ = t_mid + δ / 2 := by dsimp [t_mid]; ring
      have hr : 2 * 0 - ((t₂ - t₁) / 2 + δ / 2) + t₂ = t_mid - δ / 2 := by dsimp [t_mid]; ring
      rw [hl, hr] at hsym
      have hp_mem : t_mid + δ / 2 ∈ Ioo (t_mid - δ) (t_mid + δ) := ⟨by linarith, by linarith⟩
      have hm_mem : t_mid - δ / 2 ∈ Ioo (t_mid - δ) (t_mid + δ) := ⟨by linarith, by linarith⟩
      have hU_eq : U.toOPH (t_mid + δ / 2) = U.toOPH (t_mid - δ / 2) := by
        rw [hUγ hp_mem, hUγ hm_mem, hsym]
      have hinj := U.toOPH.injOn (by rw [U.source_eq, haU, hbU]; exact hp_mem)
        (by rw [U.source_eq, haU, hbU]; exact hm_mem) hU_eq
      linarith
  -- 4.3: Existence of a positive period via compactness on `n ↦ γ (n * δ)`.
  have hex_pos_period : ∃ p : ℝ, 0 < p ∧ γ p = γ 0 := by
    obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (x := fun n : ℕ => γ ((n : ℝ) * δ)) (fun _ => mem_univ _)
    let W : Set M := (ψ z).1.toOPH.target ∩ (ψ z).1.toOPH.symm ⁻¹' Ioo (-δ / 4) (δ / 4)
    have hW_open : IsOpen W :=
      (ψ z).1.toOPH.continuousOn_invFun.isOpen_inter_preimage (ψ z).1.toOPH.open_target isOpen_Ioo
    have hz_mem : z ∈ W := by
      have h0_src : (0 : ℝ) ∈ (ψ z).1.toOPH.source := by
        rw [(ψ z).1.source_eq, (ψ z).2.1, (ψ z).2.2]; exact ⟨by linarith, hδ⟩
      have hz_tgt : z ∈ (ψ z).1.toOPH.target := by
        have h := (ψ z).1.toOPH.map_source h0_src
        rwa [hψ0 z] at h
      have hsymm : (ψ z).1.toOPH.symm z = 0 := by
        have h := (ψ z).1.toOPH.left_inv h0_src
        rwa [hψ0 z] at h
      refine ⟨hz_tgt, ?_⟩
      rw [mem_preimage, hsymm]
      exact ⟨by linarith, by linarith⟩
    have hev_W : ∀ᶠ n in atTop, γ ((φ n : ℝ) * δ) ∈ W :=
      hφ_lim.eventually (hW_open.mem_nhds hz_mem)
    rw [Filter.eventually_atTop] at hev_W
    obtain ⟨N, hN⟩ := hev_W
    let r₁ : ℝ := (ψ z).1.toOPH.symm (γ ((φ N : ℝ) * δ))
    let r₂ : ℝ := (ψ z).1.toOPH.symm (γ ((φ (N + 1) : ℝ) * δ))
    have hr₁_q : r₁ ∈ Ioo (-δ / 4) (δ / 4) := (hN N le_rfl).2
    have hr₂_q : r₂ ∈ Ioo (-δ / 4) (δ / 4) := (hN (N + 1) (Nat.le_succ N)).2
    have hr₁ : r₁ ∈ Ioo (-δ) δ := ⟨by linarith [hr₁_q.1], by linarith [hr₁_q.2]⟩
    have hr₂ : r₂ ∈ Ioo (-δ) δ := ⟨by linarith [hr₂_q.1], by linarith [hr₂_q.2]⟩
    have hhit₁ : (ψ z).1.toOPH r₁ = γ ((φ N : ℝ) * δ) :=
      (ψ z).1.toOPH.right_inv (hN N le_rfl).1
    have hhit₂ : (ψ z).1.toOPH r₂ = γ ((φ (N + 1) : ℝ) * δ) :=
      (ψ z).1.toOPH.right_inv (hN (N + 1) (Nat.le_succ N)).1
    have h1 := hit_center_of_mem_chart hδ hγ_c1 hγ_speed hr₁ hhit₁
    have h2 := hit_center_of_mem_chart hδ hγ_c1 hγ_speed hr₂ hhit₂
    have hφ_lt : (φ N : ℝ) + 1 ≤ (φ (N + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (hφ_mono (Nat.lt_succ_self N))
    have hex_pair : ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ γ t₁ = γ t₂ := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact ⟨(φ N : ℝ) * δ - r₁, (φ (N + 1) : ℝ) * δ - r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1a.trans h2a.symm⟩
      · exact ⟨(φ N : ℝ) * δ - r₁, (φ (N + 1) : ℝ) * δ + r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1a.trans h2b.symm⟩
      · exact ⟨(φ N : ℝ) * δ + r₁, (φ (N + 1) : ℝ) * δ - r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1b.trans h2a.symm⟩
      · exact ⟨(φ N : ℝ) * δ + r₁, (φ (N + 1) : ℝ) * δ + r₂,
          by nlinarith [hr₁_q.1, hr₁_q.2, hr₂_q.1, hr₂_q.2], h1b.trans h2b.symm⟩
    rcases hex_pair with ⟨t₁, t₂, hlt, heq⟩
    refine ⟨t₂ - t₁, sub_pos.mpr hlt, ?_⟩
    simpa using hperiod_of_eq t₁ t₂ heq 0
  -- 4.4: Minimal positive period `L > 0`.
  have hγ_inj_zero : ∀ p : ℝ, 0 < p → γ p = γ 0 → δ ≤ p := by
    intro p hp heq
    by_contra hlt
    push Not at hlt
    obtain ⟨U, haU, hbU, hUγ⟩ := hγ_charts 0
    have h0_mem : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hp_mem : p ∈ Ioo (0 - δ) (0 + δ) := ⟨by linarith, by linarith⟩
    have hU_eq : U.toOPH p = U.toOPH 0 := by rw [hUγ hp_mem, hUγ h0_mem, heq]
    have hp0 := U.toOPH.injOn (by rw [U.source_eq, haU, hbU]; exact hp_mem)
      (by rw [U.source_eq, haU, hbU]; exact h0_mem) hU_eq
    linarith
  let P : Set ℝ := Ici δ ∩ γ ⁻¹' {γ 0}
  have hP_ne : P.Nonempty := by
    obtain ⟨p, hp, hγp⟩ := hex_pos_period
    exact ⟨p, hγ_inj_zero p hp hγp, hγp⟩
  have hP_bdd : BddBelow P := ⟨δ, fun _ hx => hx.1⟩
  have hP_closed : IsClosed P := isClosed_Ici.inter (isClosed_singleton.preimage hγ_cont)
  let L : ℝ := sInf P
  have hL_mem : L ∈ P := hP_closed.csInf_mem hP_ne hP_bdd
  have hL_pos : 0 < L := lt_of_lt_of_le hδ hL_mem.1
  have hγ_L : γ L = γ 0 := hL_mem.2
  have hγ_periodic : Function.Periodic γ L := fun s => by
    have h1 := hperiod_of_eq 0 L hγ_L.symm s
    simpa using h1
  have hγ_int_mul : ∀ (k : ℤ) (s : ℝ), γ (s + (k : ℝ) * L) = γ s := fun k s => by
    simpa [zsmul_eq_mul] using hγ_periodic.int_mul k s
  have hγ_eq_iff : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂ ↔ (t₁ : AddCircle L) = (t₂ : AddCircle L) := by
    intro t₁ t₂
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro heq
      let d : ℝ := t₂ - t₁
      let k : ℤ := ⌊d / L⌋
      let r : ℝ := d - (k : ℝ) * L
      have hr_nonneg : 0 ≤ r := by
        have h1 : (k : ℝ) * L ≤ d := (le_div_iff₀ hL_pos).mp (Int.floor_le (d / L))
        linarith
      have hr_lt : r < L := by
        have h1 : d < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one (d / L))
        linarith
      have hγ_r : γ r = γ 0 := by
        have h1 : γ (0 + d) = γ 0 := hperiod_of_eq t₁ t₂ heq 0
        have h2 : γ (d + ((-k : ℤ) : ℝ) * L) = γ d := hγ_int_mul (-k) d
        have hr_eq : r = d + ((-k : ℤ) : ℝ) * L := by dsimp [r]; push_cast; ring
        rw [hr_eq, h2]
        simpa using h1
      have hr_zero : r = 0 := by
        by_contra hne
        have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
        have hr_mem : r ∈ P := ⟨hγ_inj_zero r hr_pos hγ_r, hγ_r⟩
        have hle : L ≤ r := csInf_le hP_bdd hr_mem
        linarith
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul]
      have : (k : ℝ) * L = t₂ - t₁ := by dsimp [r, d] at hr_zero; linarith
      linarith
    · rintro ⟨k, hk⟩
      rw [zsmul_eq_mul] at hk
      have ht₂ : t₂ = t₁ + (k : ℝ) * L := by linarith
      rw [ht₂, hγ_int_mul]
  -- 4.5: Bijection `barγ : AddCircle L ≃ M`.
  let barγ_fun : AddCircle L → M :=
    Quotient.lift γ fun t₁ t₂ hrel => (hγ_eq_iff t₁ t₂).mpr (Quotient.sound hrel)
  have hbarγ_mk : ∀ t : ℝ, barγ_fun (t : AddCircle L) = γ t := fun _ => rfl
  have hbarγ_bij : Function.Bijective barγ_fun := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun a b hab => ?_) hxy
      exact (hγ_eq_iff a b).mp hab
    · intro y
      obtain ⟨t, rfl⟩ := hγ_surj y
      exact ⟨(t : AddCircle L), rfl⟩
  let barγ : AddCircle L ≃ M := Equiv.ofBijective barγ_fun hbarγ_bij
  -- Stage 5: Global isometry `edist (γ a) (γ b) = edist (a : AddCircle L) (b : AddCircle L)`.
  have hpath_γ : ∀ c d : ℝ, c ≤ d →
      Manifold.pathELength 𝓘(ℝ, Space 1) γ c d = ENNReal.ofReal (d - c) := by
    intro c d hcd
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hconst : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) γ t 1‖ₑ = 1 := fun t => by
      rw [← ofReal_norm, hγ_speed t, ENNReal.ofReal_one]
    simp_rw [hconst]
    rw [setLIntegral_const, one_mul, Real.volume_Icc]
  have hisom : Isometry barγ := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b => ?_
    change edist (γ a) (γ b) = edist (a : AddCircle L) (b : AddCircle L)
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space 1))]
    refine le_antisymm ?_ ?_
    · -- 5a: Upper bound `riemannianEDist (γ a) (γ b) ≤ edist (a : AddCircle L) (b : AddCircle L)`.
      let k : ℤ := round (L⁻¹ * (a - b))
      let b' : ℝ := b + (k : ℝ) * L
      have hb'_eq : γ b' = γ b := hγ_int_mul k b
      have hdist_eq : dist (a : AddCircle L) (b : AddCircle L) = |a - b'| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
        congr 1
        dsimp [b', k]
        ring
      rw [edist_dist, hdist_eq, ← hb'_eq]
      rcases le_total a b' with hab | hba
      · calc Manifold.riemannianEDist 𝓘(ℝ, Space 1) (γ a) (γ b')
            ≤ Manifold.pathELength 𝓘(ℝ, Space 1) γ a b' :=
              Manifold.riemannianEDist_le_pathELength hγ_c1.contMDiffOn rfl rfl hab
          _ = ENNReal.ofReal (b' - a) := hpath_γ a b' hab
          _ = ENNReal.ofReal |a - b'| := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      · rw [Manifold.riemannianEDist_comm]
        calc Manifold.riemannianEDist 𝓘(ℝ, Space 1) (γ b') (γ a)
            ≤ Manifold.pathELength 𝓘(ℝ, Space 1) γ b' a :=
              Manifold.riemannianEDist_le_pathELength hγ_c1.contMDiffOn rfl rfl hba
          _ = ENNReal.ofReal (a - b') := hpath_γ b' a hba
          _ = ENNReal.ofReal |a - b'| := by rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    · -- 5b: Lower bound `edist (a : AddCircle L) (b : AddCircle L) ≤ riemannianEDist (γ a) (γ b)`.
      refine le_of_forall_gt fun r hr => ?_
      obtain ⟨α, hα0, hα1, hα_c1, hα_len, -, -⟩ :=
        Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
      let chartAtTime : ℝ → UnitChart M := fun t => (hγ_charts t).choose
      have hchart_a : ∀ t, (chartAtTime t).a = t - δ := fun t => (hγ_charts t).choose_spec.1
      have hchart_b : ∀ t, (chartAtTime t).b = t + δ := fun t => (hγ_charts t).choose_spec.2.1
      have hchart_eq : ∀ t, EqOn (chartAtTime t).toOPH γ (Ioo (t - δ) (t + δ)) :=
        fun t => (hγ_charts t).choose_spec.2.2
      let cov : ℝ → Set ℝ := fun t => α ⁻¹' (chartAtTime t).toOPH.target
      have hcov_open : ∀ t, IsOpen (cov t) := fun t =>
        (chartAtTime t).toOPH.open_target.preimage hα_c1.continuous
      have hcov_sub : Icc (0 : ℝ) 1 ⊆ ⋃ t : ℝ, cov t := fun s _ => by
        obtain ⟨t, ht⟩ := hγ_surj (α s)
        refine mem_iUnion.mpr ⟨t, ?_⟩
        rw [mem_preimage, ← ht]
        have ht_in : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
        rw [← hchart_eq t ht_in]
        exact (chartAtTime t).toOPH.map_source
          (by rw [(chartAtTime t).source_eq, hchart_a t, hchart_b t]; exact ht_in)
      obtain ⟨η, hη_pos, hη_leb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov_sub
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη_pos
      let N : ℕ := n + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_inv : 1 / (N : ℝ) < η := by
        simpa [N, Nat.cast_add, Nat.cast_one] using hn
      have hlifts : ∀ k : ℕ, k ≤ N →
          ∃ s : ℝ, γ s = α ((k : ℝ) / (N : ℝ)) ∧
            ‖s - a‖ₑ ≤ Manifold.pathELength 𝓘(ℝ, Space 1) α 0 ((k : ℝ) / (N : ℝ)) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨a, ?_, ?_⟩
          · simp [hα0]
          · simp
        | succ k ih =>
          intro hk_le
          obtain ⟨sk, hsk_γ, hsk_len⟩ := ih (Nat.le_of_succ_le hk_le)
          let p0 : ℝ := (k : ℝ) / (N : ℝ)
          let p1 : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
          have hp0_nonneg : 0 ≤ p0 := div_nonneg (Nat.cast_nonneg k) hN_pos.le
          have hp0_le_p1 : p0 ≤ p1 := by
            dsimp [p0, p1]
            gcongr
            exact_mod_cast Nat.le_succ k
          have hp0_mem : p0 ∈ Icc (0 : ℝ) 1 := by
            refine ⟨hp0_nonneg, ?_⟩
            rw [div_le_one hN_pos]
            exact_mod_cast Nat.le_of_succ_le hk_le
          obtain ⟨tk, htk_ball⟩ := hη_leb p0 hp0_mem
          let U : UnitChart M := chartAtTime tk
          have hIcc_tgt : MapsTo α (Icc p0 p1) U.toOPH.target := fun x hx => by
            apply htk_ball
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            have hdiff : p1 - p0 = 1 / (N : ℝ) := by
              dsimp [p0, p1]; push_cast; ring
            linarith [hx.2, hdiff, hN_inv]
          have hp0_tgt : α p0 ∈ U.toOPH.target := hIcc_tgt ⟨le_rfl, hp0_le_p1⟩
          have hp1_tgt : α p1 ∈ U.toOPH.target := hIcc_tgt ⟨hp0_le_p1, le_rfl⟩
          let u0 : ℝ := U.toOPH.symm (α p0)
          have hu0_mem : u0 ∈ Ioo (tk - δ) (tk + δ) := by
            rw [← hchart_a tk, ← hchart_b tk, ← U.source_eq]
            exact U.toOPH.map_target hp0_tgt
          have hγ_u0 : γ u0 = γ sk :=
            (hchart_eq tk hu0_mem).symm.trans ((U.toOPH.right_inv hp0_tgt).trans hsk_γ.symm)
          have hmod := (hγ_eq_iff u0 sk).mp hγ_u0
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hmod
          obtain ⟨m, hm⟩ := hmod
          rw [zsmul_eq_mul] at hm
          have hsk_eq : sk = u0 + (m : ℝ) * L := by linarith
          let β0 : ℝ → ℝ := U.toOPH.symm ∘ α
          let β : ℝ → ℝ := fun x => β0 x + (m : ℝ) * L
          have hβ0_c1 : ContDiffOn ℝ 1 β0 (Icc p0 p1) :=
            contMDiffOn_iff_contDiffOn.mp (U.contMDiff_invFun.comp hα_c1.contMDiffOn hIcc_tgt)
          have hβ_c1 : ContDiffOn ℝ 1 β (Icc p0 p1) := hβ0_c1.add contDiffOn_const
          have hβ_p0 : β p0 = sk := hsk_eq.symm
          have hβ_p1_γ : γ (β p1) = α p1 := by
            have hu1_mem : β0 p1 ∈ Ioo (tk - δ) (tk + δ) := by
              rw [← hchart_a tk, ← hchart_b tk, ← U.source_eq]
              exact U.toOPH.map_target hp1_tgt
            dsimp only [β]
            rw [hγ_int_mul, ← hchart_eq tk hu1_mem]
            exact U.toOPH.right_inv hp1_tgt
          have hstep_len : ‖β p1 - sk‖ₑ ≤ Manifold.pathELength 𝓘(ℝ, Space 1) α p0 p1 := by
            rw [← hβ_p0]
            calc ‖β p1 - β p0‖ₑ
                ≤ ∫⁻ x in Icc p0 p1, ‖deriv β x‖ₑ :=
                  enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hβ_c1 hp0_le_p1
              _ = ∫⁻ x in Ioo p0 p1, ‖deriv β x‖ₑ := by rw [restrict_Ioo_eq_restrict_Icc]
              _ = ∫⁻ x in Ioo p0 p1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) α x 1‖ₑ := by
                  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
                  have hx_tgt : α x ∈ U.toOPH.target := hIcc_tgt ⟨hx.1.le, hx.2.le⟩
                  have hβ0_diff : DifferentiableAt ℝ β0 x :=
                    (hβ0_c1 x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero
                      |>.differentiableAt (Icc_mem_nhds hx.1 hx.2)
                  have hβ_deriv : deriv β x = deriv β0 x := by
                    have h1 := hβ0_diff.hasDerivAt.add_const ((m : ℝ) * L)
                    exact h1.deriv
                  have hβ0_src : β0 x ∈ Ioo U.a U.b := by
                    rw [← U.source_eq]; exact U.toOPH.map_target hx_tgt
                  have hev : α =ᶠ[𝓝 x] U.toOPH ∘ β0 := by
                    filter_upwards [hα_c1.continuous.continuousAt.preimage_mem_nhds
                      (U.toOPH.open_target.mem_nhds hx_tgt)] with y hy
                    exact (U.toOPH.right_inv hy).symm
                  have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) α x 1‖ =
                      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space 1) (U.toOPH ∘ β0) x 1‖ :=
                    congrArg (fun p : TangentBundle 𝓘(ℝ, Space 1) M => ‖p.2‖)
                      (vel_congr_of_eventuallyEq hev)
                  rw [mfderiv_comp_real_apply_one (U.mdifferentiableAt_toFun hβ0_src) hβ0_diff,
                      norm_smul, Real.norm_eq_abs, U.unit_speed _ hβ0_src, mul_one] at hnorm_eq
                  rw [← ofReal_norm, ← ofReal_norm, hnorm_eq, hβ_deriv,
                      Real.norm_eq_abs]
              _ = Manifold.pathELength 𝓘(ℝ, Space 1) α p0 p1 :=
                  (Manifold.pathELength_eq_lintegral_mfderiv_Ioo).symm
          refine ⟨β p1, hβ_p1_γ, ?_⟩
          calc ‖β p1 - a‖ₑ
              = ‖(β p1 - sk) + (sk - a)‖ₑ := by ring_nf
            _ ≤ ‖β p1 - sk‖ₑ + ‖sk - a‖ₑ := enorm_add_le _ _
            _ ≤ Manifold.pathELength 𝓘(ℝ, Space 1) α p0 p1 +
                Manifold.pathELength 𝓘(ℝ, Space 1) α 0 p0 := add_le_add hstep_len hsk_len
            _ = Manifold.pathELength 𝓘(ℝ, Space 1) α 0 p1 := by
                rw [add_comm, Manifold.pathELength_add hp0_nonneg hp0_le_p1]
      obtain ⟨sN, hsN_γ, hsN_len⟩ := hlifts N le_rfl
      have hNN : ((N : ℝ) / (N : ℝ)) = 1 := div_self hN_pos.ne'
      rw [hNN, hα1] at hsN_γ
      rw [hNN] at hsN_len
      have hsN_eq : (sN : AddCircle L) = (b : AddCircle L) := (hγ_eq_iff sN b).mp hsN_γ
      have hdist_le : edist (a : AddCircle L) (b : AddCircle L) ≤ ‖sN - a‖ₑ := by
        rw [← hsN_eq, edist_dist, dist_eq_norm, ← QuotientAddGroup.mk_sub, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖((a - sN : ℝ) : AddCircle L)‖
            ≤ ‖(a - sN : ℝ)‖ := QuotientAddGroup.norm_mk_le_norm
          _ = ‖sN - a‖ := norm_sub_rev a sN
      exact (hdist_le.trans hsN_len).trans_lt hα_len
  exact ⟨L, hL_pos, ⟨(IsometryEquiv.mk barγ hisom).symm⟩⟩

end UnitChartDefs

end

end OMA.P_mo_437584_R1_H1

theorem OMA.r383_H1 : OMA.R_mo_437584_R1.H1 := by
  intro M _ _ _ _ _ _ _ _
  exact OMA.P_mo_437584_R1_H1.exists_isometryEquiv_addCircle

end R383_H1

/- ===== verbatim: proofs/mo-437584.R1.H2.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H2

/-!
# Finiteness of Intrinsic Volume and Nullity of Equidistance Bisectors

On a compact connected smooth Riemannian manifold `M` of dimension `m ≥ 2`:

1. **Finiteness of Hausdorff measure (`IsFiniteMeasure μH[m]`):** Around every point `x₀`,
   the inverse extended chart `(extChartAt I x₀).symm` has locally bounded differential norm,
   hence is Lipschitz on a closed Euclidean ball around `extChartAt I x₀ x₀`. Since the
   `m`-dimensional Hausdorff measure on `EuclideanSpace ℝ (Fin m)` is an additive Haar measure
   and closed balls are compact, every point has an open neighborhood of finite `μH[m]`-measure.
   Compactness of `M` gives a finite subcover, hence `μH[m] Set.univ < ⊤`.

2. **Nullity of equidistance bisectors (`∀ᵐ x ∂μH[m], dist x a ≠ dist x b` for `a ≠ b`):**
   Covering `M \ {a, b}` by countably many bi-Lipschitz coordinate balls avoiding `{a, b}`,
   it suffices to show that in each coordinate chart the locus `S = {u | f_a u = f_b u}` of
   equal distances has `μH[m]`-measure zero. Both `f_a` and `f_b` are Lipschitz, hence
   differentiable almost everywhere by Rademacher's theorem. By 1D Lebesgue differentiation
   and `ae_mem_of_ae_add_linearMap_mem` along coordinate axes, almost every `u ∈ S` satisfies
   `fderiv ℝ f_a u = fderiv ℝ f_b u`.

   At any such point `x = φ⁻¹(u)` with `dist x a = dist x b = L > 0`, midpoint bisection in the
   compact Riemannian length space produces unit-speed minimizing curves `γ_a, γ_b : [0, L] → M`
   from `x` to `a` and `b`. Local quadratic metric comparison and Cauchy-Schwarz force both curves
   to have the exact same initial velocity `v₀` at `t = 0`. Using Lipschitz fundamental theorem of
   calculus, Steklov smoothing, first variation of energy, and the 1D du Bois-Reymond lemma, every
   unit-speed minimizing curve is `C¹` in local coordinates and satisfies the smooth first-order
   Hamiltonian geodesic ODE. Grönwall uniqueness and connectedness of `[0, L]` then yield
   `γ_a = γ_b` on `[0, L]`, contradicting `a ≠ b`.
-/

namespace OMA.Mo437584H2

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open scoped ContDiff Manifold ENNReal NNReal BigOperators RealInnerProductSpace
open OMA.S_mo_437584 (Space)

noncomputable section

/- Part 1: Pure analysis helpers (Lipschitz FTC, IBP, du Bois-Reymond, coordinate differentiation) -/

private lemma lipschitz_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, deriv f t = f b - f a := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ f t :=
    hf.ae_differentiableAt
  have hslope_bound : ∀ h : ℝ, 0 < h → ∀ t : ℝ, ‖h⁻¹ • (f (t + h) - f t)‖ ≤ K := by
    intro h hh t
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, ← dist_eq_norm]
    have hd := hf.dist_le_mul (t + h) t
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at hd
    calc
      h⁻¹ * dist (f (t + h)) (f t) ≤ h⁻¹ * (K * h) :=
        mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)
      _ = K := by field_simp [hh.ne']
  have hmeas_slope : ∀ h : ℝ,
      AEStronglyMeasurable (fun t : ℝ => h⁻¹ • (f (t + h) - f t))
        (volume.restrict (Ioc a b)) := fun h => by
    have hcont : Continuous (fun t : ℝ => h⁻¹ • (f (t + h) - f t)) :=
      continuous_const.smul ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous)
    exact hcont.aestronglyMeasurable
  have hlim_ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      Tendsto (fun h : ℝ => h⁻¹ • (f (t + h) - f t)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv f t)) := by
    filter_upwards [ae_restrict_of_ae hae] with t ht
    simpa [smul_eq_mul] using ht.hasDerivAt.tendsto_slope_zero_right
  have hdom : Tendsto (fun h : ℝ => ∫ t in Ioc a b, h⁻¹ • (f (t + h) - f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioc a b, deriv f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ))
      (Eventually.of_forall hmeas_slope) ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc])) hlim_ae
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact Eventually.of_forall fun t => hslope_bound h hh t
  have hdom' : Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ • (f (t + h) - f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in a..b, deriv f t)) := by
    simpa only [intervalIntegral.integral_of_le hab] using hdom
  have htel : ∀ h : ℝ, 0 < h →
      ∫ t in a..b, h⁻¹ • (f (t + h) - f t) =
        (h⁻¹ • ∫ t in b..(b + h), f t) - (h⁻¹ • ∫ t in a..(a + h), f t) := by
    intro h _
    have hf_shift : Continuous (fun x : ℝ => f (x + h)) :=
      hf.continuous.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_sub
      (hf_shift.intervalIntegrable _ _)
      (hf.continuous.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_comp_add_right f h]
    have hsplit1 : ∫ t in (a + h)..(b + h), f t =
        (∫ t in (a + h)..b, f t) + ∫ t in b..(b + h), f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ t in a..b, f t =
        (∫ t in a..(a + h), f t) + ∫ t in (a + h)..b, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.continuous.intervalIntegrable _ _) (hf.continuous.intervalIntegrable _ _)).symm
    rw [hsplit1, hsplit2, smul_sub, smul_add, smul_add]
    abel
  have havg : ∀ x : ℝ, Tendsto (fun h : ℝ => h⁻¹ • ∫ t in x..(x + h), f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    intro x
    have hder : HasDerivAt (fun y : ℝ => ∫ t in x..y, f t) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable x x)
        (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
    have hslope := hder.tendsto_slope_zero_right
    simpa [intervalIntegral.integral_same, sub_zero] using hslope
  have hlim2 : Tendsto (fun h : ℝ => ∫ t in a..b, h⁻¹ • (f (t + h) - f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (f b - f a)) := by
    refine ((havg b).sub (havg a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (htel h hh).symm
  exact tendsto_nhds_unique hdom' hlim2

private lemma lipschitz_clamp (a b : ℝ) : LipschitzWith 1 (fun t : ℝ => max a (min b t)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |min b x - min b y| ≤ |x - y| := by
    have := (LipschitzWith.const b |>.min LipschitzWith.id).dist_le_mul x y
    simpa [Real.dist_eq] using this
  have h2 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    have := (LipschitzWith.const a |>.max LipschitzWith.id).dist_le_mul (min b x) (min b y)
    simpa [Real.dist_eq] using this
  exact h2.trans h1

private lemma lipschitz_ibp_zero {P φ : ℝ → ℝ} {KP Kφ : ℝ≥0}
    (hP : LipschitzWith KP P) (hφ : LipschitzWith Kφ φ)
    {a b : ℝ} (hab : a ≤ b) (ha : φ a = 0) (hb : φ b = 0) :
    ∫ t in a..b, (deriv P t * φ t + P t * deriv φ t) = 0 := by
  let cl : ℝ → ℝ := fun t => max a (min b t)
  have hcl : LipschitzWith 1 cl := lipschitz_clamp a b
  have hmem : ∀ t : ℝ, cl t ∈ Icc a b := fun t =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcomp_eq : ∀ t ∈ Icc a b, cl t = t := fun t ht => by
    simp only [cl, min_eq_right ht.2, max_eq_right ht.1]
  let MP : ℝ := ‖P a‖ + KP * (b - a)
  let Mφ : ℝ := ‖φ a‖ + Kφ * (b - a)
  have hP_bdd : ∀ t ∈ Icc a b, ‖P t‖ ≤ MP := fun t ht => by
    have hd := hP.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), ← Real.norm_eq_abs] at hd
    have hsub : ‖P t‖ - ‖P a‖ ≤ ‖P t - P a‖ := norm_sub_norm_le _ _
    have hle : t - a ≤ b - a := sub_le_sub_right ht.2 a
    nlinarith [KP.coe_nonneg]
  have hφ_bdd : ∀ t ∈ Icc a b, ‖φ t‖ ≤ Mφ := fun t ht => by
    have hd := hφ.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), ← Real.norm_eq_abs] at hd
    have hsub : ‖φ t‖ - ‖φ a‖ ≤ ‖φ t - φ a‖ := norm_sub_norm_le _ _
    have hle : t - a ≤ b - a := sub_le_sub_right ht.2 a
    nlinarith [Kφ.coe_nonneg]
  have hMP0 : 0 ≤ MP := by dsimp [MP]; have := sub_nonneg.mpr hab; positivity
  have hMφ0 : 0 ≤ Mφ := by dsimp [Mφ]; have := sub_nonneg.mpr hab; positivity
  let L : ℝ≥0 := ⟨MP * Kφ + Mφ * KP, by positivity⟩
  let g' : ℝ → ℝ := fun t => P (cl t) * φ (cl t)
  have hg'_lip : LipschitzWith L g' := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change |P (cl x) * φ (cl x) - P (cl y) * φ (cl y)| ≤ (MP * Kφ + Mφ * KP) * |x - y|
    have h1 : P (cl x) * φ (cl x) - P (cl y) * φ (cl y) =
        P (cl x) * (φ (cl x) - φ (cl y)) + (P (cl x) - P (cl y)) * φ (cl y) := by ring
    rw [h1]
    have hcl_xy : |cl x - cl y| ≤ |x - y| := by
      simpa [Real.dist_eq] using hcl.dist_le_mul x y
    have hPx : |P (cl x)| ≤ MP := by simpa [Real.norm_eq_abs] using hP_bdd (cl x) (hmem x)
    have hφy : |φ (cl y)| ≤ Mφ := by simpa [Real.norm_eq_abs] using hφ_bdd (cl y) (hmem y)
    have hdφ : |φ (cl x) - φ (cl y)| ≤ Kφ * |x - y| := by
      calc |φ (cl x) - φ (cl y)| ≤ Kφ * |cl x - cl y| := by
            simpa [Real.dist_eq] using hφ.dist_le_mul (cl x) (cl y)
        _ ≤ Kφ * |x - y| := mul_le_mul_of_nonneg_left hcl_xy Kφ.coe_nonneg
    have hdP : |P (cl x) - P (cl y)| ≤ KP * |x - y| := by
      calc |P (cl x) - P (cl y)| ≤ KP * |cl x - cl y| := by
            simpa [Real.dist_eq] using hP.dist_le_mul (cl x) (cl y)
        _ ≤ KP * |x - y| := mul_le_mul_of_nonneg_left hcl_xy KP.coe_nonneg
    calc
      |P (cl x) * (φ (cl x) - φ (cl y)) + (P (cl x) - P (cl y)) * φ (cl y)|
          ≤ |P (cl x)| * |φ (cl x) - φ (cl y)| + |P (cl x) - P (cl y)| * |φ (cl y)| := by
            simpa [abs_mul] using abs_add_le (P (cl x) * (φ (cl x) - φ (cl y)))
              ((P (cl x) - P (cl y)) * φ (cl y))
      _ ≤ MP * (Kφ * |x - y|) + (KP * |x - y|) * Mφ := by gcongr
      _ = (MP * Kφ + Mφ * KP) * |x - y| := by ring
  have hftc := lipschitz_ftc hg'_lip hab
  have hg'a : g' a = 0 := by simp [g', hcomp_eq a ⟨le_rfl, hab⟩, ha]
  have hg'b : g' b = 0 := by simp [g', hcomp_eq b ⟨hab, le_rfl⟩, hb]
  rw [hg'a, hg'b, sub_zero] at hftc
  have hcongr : ∫ t in a..b, (deriv P t * φ t + P t * deriv φ t) = ∫ t in a..b, deriv g' t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hP.ae_differentiableAt, hφ.ae_differentiableAt] with t hPt hφt ht
    have hev : g' =ᶠ[𝓝 t] (fun s => P s * φ s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [g', hcomp_eq s ⟨hs.1.le, hs.2.le⟩]
    rw [hev.deriv_eq]
    exact (hPt.hasDerivAt.mul hφt.hasDerivAt).deriv.symm
  rw [hcongr, hftc]

private lemma du_bois_reymond {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a b)))
    (hw_bdd : ∃ C : ℝ, ∀ t ∈ Icc a b, |w t| ≤ C)
    (horth : ∀ φ : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) →
      (∀ t, t ≤ a → φ t = 0) → (∀ t, b ≤ t → φ t = 0) →
      ∫ t in a..b, w t * deriv φ t = 0) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), w t = (b - a)⁻¹ * ∫ s in a..b, w s := by
  obtain ⟨C, hC⟩ := hw_bdd
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (w a)) (hC a ⟨le_rfl, hab.le⟩)
  let c : ℝ := (b - a)⁻¹ * ∫ s in a..b, w s
  let w0 : ℝ → ℝ := fun t => if t ∈ Icc a b then w t - c else 0
  have hw_int : IntervalIntegrable w volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact Integrable.mono' (integrableOn_const (C := C) (hs := by simp [Real.volume_Icc])) hw_meas
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
        simpa [Real.norm_eq_abs] using hC t ht)
  have hw0_int : ∀ x y : ℝ, IntervalIntegrable w0 volume x y := fun x y => by
    have hint_all : Integrable w0 volume := by
      have h1 : IntegrableOn (fun t => w t - c) (Icc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mp hw_int).sub
          (integrableOn_const (hs := by simp [Real.volume_Icc]))
      have heq : w0 = (Icc a b).indicator (fun t => w t - c) := by
        funext t; simp [w0, Set.indicator_apply]
      rw [heq]
      exact h1.integrable_indicator measurableSet_Icc
    exact hint_all.intervalIntegrable
  have hw0_bdd : ∀ t : ℝ, ‖w0 t‖ ≤ C + |c| := fun t => by
    dsimp only [w0]
    split_ifs with ht
    · rw [Real.norm_eq_abs]
      calc |w t - c| ≤ |w t| + |c| := abs_sub _ _
        _ ≤ C + |c| := add_le_add (hC t ht) le_rfl
    · rw [norm_zero]; positivity
  let φ : ℝ → ℝ := fun t => ∫ s in a..t, w0 s
  have hφ_lip : LipschitzWith ⟨C + |c|, by positivity⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [φ]
    have hsub : (∫ s in a..x, w0 s) - (∫ s in a..y, w0 s) = ∫ s in y..x, w0 s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hw0_int a y) (hw0_int y x)
      linarith
    rw [hsub]
    change |∫ s in y..x, w0 s| ≤ (C + |c|) * |x - y|
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := C + |c|)
      (f := w0) (a := y) (b := x) (fun s _ => hw0_bdd s)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hb
  have hφ_le : ∀ t, t ≤ a → φ t = 0 := fun t ht => by
    dsimp only [φ]
    rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le ht,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hnot : s ∉ Icc a b := fun h => by linarith [hs.2, h.1]
    simp only [w0, if_neg hnot]
  have hφ_b : φ b = 0 := by
    dsimp only [φ]
    have h1 : ∫ s in a..b, w0 s = ∫ s in a..b, (w s - c) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp [w0, hs.1.le, hs.2]
    rw [h1, intervalIntegral.integral_sub hw_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [c]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp [hba]
    ring
  have hφ_ge : ∀ t, b ≤ t → φ t = 0 := fun t ht => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hw0_int a b) (hw0_int b t)
    have htail : ∫ s in b..t, w0 s = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnot : s ∉ Icc a b := fun h => by linarith [hs.1, h.2]
      simp only [w0, if_neg hnot]
    change φ t = 0
    dsimp only [φ]
    rw [← hadd, htail, add_zero]
    exact hφ_b
  have hzero := horth φ ⟨_, hφ_lip⟩ hφ_le hφ_ge
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), deriv φ t = w t - c := by
    have hle := (hw0_int a b).ae_hasDerivAt_integral
    have h1 : ∀ᵐ t ∂volume, t ∈ Ioo a b → deriv φ t = w0 t := by
      filter_upwards [hle] with t ht htoo
      exact (ht ⟨min_le_of_left_le htoo.1.le, le_max_of_le_right htoo.2.le⟩ a left_mem_uIcc).deriv
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae h1, self_mem_ae_restrict measurableSet_Ioo] with t ht htoo
    rw [ht htoo]
    simp [w0, htoo.1.le, htoo.2.le]
  have hsq_zero : ∫ t in Icc a b, (w t - c) ^ 2 = 0 := by
    have h1 : ∫ t in Icc a b, w t * deriv φ t = ∫ t in Icc a b, w t * (w t - c) :=
      MeasureTheory.integral_congr_ae (hderiv_ae.mono fun t ht => by dsimp only; rw [ht])
    have h2 : ∫ t in Icc a b, w t * deriv φ t = 0 := by
      rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab.le]
      exact hzero
    have h3 : ∫ t in Icc a b, (w t - c) = 0 := by
      rw [← MeasureTheory.restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab.le]
      rw [intervalIntegral.integral_sub hw_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [c]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      field_simp [hba]
      ring
    have h4 : ∫ t in Icc a b, c * (w t - c) = 0 := by
      rw [MeasureTheory.integral_const_mul, h3, mul_zero]
    have h5 : IntegrableOn (fun t => w t * (w t - c)) (Icc a b) volume := by
      refine Integrable.mono'
        (integrableOn_const (C := C * (C + |c|)) (hs := by simp [Real.volume_Icc]))
        (hw_meas.mul (hw_meas.sub aestronglyMeasurable_const))
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC t ht) ((abs_sub _ _).trans (add_le_add (hC t ht) le_rfl))
        (abs_nonneg _) hC0
    have h6 : IntegrableOn (fun t => c * (w t - c)) (Icc a b) volume :=
      (Integrable.sub (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mp hw_int)
        (integrableOn_const (hs := by simp [Real.volume_Icc]))).const_mul c
    have hsub := MeasureTheory.integral_sub h5 h6
    have heq : (fun t => (w t - c) ^ 2) = fun t => w t * (w t - c) - c * (w t - c) := by
      funext t; ring
    rw [heq, hsub, ← h1, h2, h4, sub_self]
  have hsq_int : IntegrableOn (fun t => (w t - c) ^ 2) (Icc a b) volume := by
    refine Integrable.mono'
      (integrableOn_const (C := (C + |c|) ^ 2) (hs := by simp [Real.volume_Icc]))
      ((hw_meas.sub aestronglyMeasurable_const).pow 2)
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC t ht) le_rfl)) 2
  have hsq_ae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => sq_nonneg (w t - c)) hsq_int).mp hsq_zero
  filter_upwards [hsq_ae] with t ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)

private lemma ae_deriv_zero_on_zero_set_real {A : Set ℝ} (hAm : MeasurableSet A)
    {h : ℝ → ℝ} (hzero : ∀ t ∈ A, h t = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ A → DifferentiableAt ℝ h t → deriv h t = 0 := by
  let ind : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hind_loc : LocallyIntegrable ind volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hAm
  have hind_int : ∀ a b : ℝ, IntervalIntegrable ind volume a b := fun a b =>
    intervalIntegrable_iff.mpr ((hind_loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hind_loc] with t ht htA hdiff
  have ht0 := ht 0
  have ht1 : ind t = 1 := Set.indicator_of_mem htA _
  rw [ht1] at ht0
  have hslope := ht0.tendsto_slope_zero_right
  have hpos_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      0 < δ⁻¹ * ((∫ s in (0 : ℝ)..(t + δ), ind s) - ∫ s in (0 : ℝ)..t, ind s) :=
    hslope.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hseq : ∀ n : ℕ, ∃ s ∈ A, t < s ∧ s ≤ t + ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hmem : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < ((n : ℝ) + 1)⁻¹ ∧
        0 < δ⁻¹ * ((∫ s in (0 : ℝ)..(t + δ), ind s) - ∫ s in (0 : ℝ)..t, ind s) :=
      Filter.inter_mem self_mem_nhdsWithin
        (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))) hpos_ev)
    obtain ⟨δ, hδ0, hδlt, hδpos⟩ := hmem.exists
    have hint_diff : (∫ s in (0 : ℝ)..(t + δ), ind s) - ∫ s in (0 : ℝ)..t, ind s =
        ∫ s in t..(t + δ), ind s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hind_int 0 t) (hind_int t (t + δ))
      linarith
    rw [hint_diff] at hδpos
    have hint_pos : 0 < ∫ s in t..(t + δ), ind s :=
      pos_of_mul_pos_right hδpos (inv_nonneg.mpr hδ0.le)
    rw [intervalIntegral.integral_of_le (by linarith : t ≤ t + δ)] at hint_pos
    by_contra! hnone
    have hzero_int : ∫ s in Ioc t (t + δ), ind s = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnotA : s ∉ A := fun hsA => by
        have := hnone s hsA hs.1
        linarith [hs.2]
      simp [ind, hnotA]
    linarith
  choose s hsA hts hslt using hseq
  have hs_lim : Tendsto s atTop (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (hts n).ne'⟩
    have hlo : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hhi : Tendsto (fun n : ℕ => t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hlo.add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => (hts n).le) hslt
  have h1 : Tendsto (fun n => (s n - t)⁻¹ * (h (s n) - h t)) atTop (𝓝 (deriv h t)) := by
    simpa [Function.comp_def, slope_def_field, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp hs_lim
  have h2 : Tendsto (fun n => (s n - t)⁻¹ * (h (s n) - h t)) atTop (𝓝 (0 : ℝ)) := by
    have hz : ∀ n, (s n - t)⁻¹ * (h (s n) - h t) = 0 := fun n => by
      rw [hzero (s n) (hsA n), hzero t htA, sub_self, mul_zero]
    simp_rw [hz]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

private lemma ae_fderiv_zero_on_zero_set {m : ℕ} {S : Set (Space m)} (hSm : MeasurableSet S)
    {h : Space m → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) (hzero : ∀ x ∈ S, h x = 0) :
    ∀ᵐ x ∂(μH[(m : ℝ)] : Measure (Space m)), x ∈ S → DifferentiableAt ℝ h x ∧ fderiv ℝ h x = 0 := by
  have hfin : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure (Space m)) := by
    simpa [hfin] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Space m))
  have haxis : ∀ i : Fin m, ∀ᵐ x ∂(μH[(m : ℝ)] : Measure (Space m)),
      x ∈ S → lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    intro i
    let v : Space m := EuclideanSpace.single i (1 : ℝ)
    let L : ℝ →L[ℝ] Space m := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
    have hmeas_set : MeasurableSet {x : Space m | x ∈ S → lineDeriv ℝ h x v = 0} := by
      have heq : {x : Space m | x ∈ S → lineDeriv ℝ h x v = 0} =
          Sᶜ ∪ {x : Space m | lineDeriv ℝ h x v = 0} := by
        ext x; simp [imp_iff_not_or]
      rw [heq]
      exact hSm.compl.union ((measurable_lineDeriv hh.continuous) (measurableSet_singleton (0 : ℝ)))
    refine ae_mem_of_ae_add_linearMap_mem L.toLinearMap volume (μH[(m : ℝ)] : Measure (Space m))
      hmeas_set (fun p => ?_)
    let A : Set ℝ := (fun t : ℝ => p + t • v) ⁻¹' S
    have hAm : MeasurableSet A :=
      hSm.preimage (continuous_const.add (continuous_id.smul continuous_const)).measurable
    let hp : ℝ → ℝ := fun t => h (p + t • v)
    have hp_lip : LipschitzWith (K * ‖v‖₊) hp := by
      have hline : LipschitzWith ‖v‖₊ (fun t : ℝ => p + t • v) := by
        simpa [L] using (LipschitzWith.const p).add L.lipschitz
      exact hh.comp hline
    have h1 := ae_deriv_zero_on_zero_set_real hAm (fun t ht => hzero _ ht)
    filter_upwards [h1, hp_lip.ae_differentiableAt] with t ht hdiff htmem
    have htA : t ∈ A := by simpa [A, L] using htmem
    have h0 : deriv hp t = 0 := ht htA hdiff
    have hline_eq : lineDeriv ℝ h (p + t • v) v = deriv hp t := by
      have hshift : (fun s : ℝ => h (p + t • v + s • v)) = fun s : ℝ => hp (t + s) := by
        funext s; simp [hp, add_assoc, add_smul]
      change deriv (fun s : ℝ => h (p + t • v + s • v)) 0 = deriv hp t
      rw [hshift]
      have hcomp : HasDerivAt (fun s : ℝ => hp (t + s)) (deriv hp t) 0 := by
        have hdiff0 : HasDerivAt hp (deriv hp t) (t + 0) := by simpa [add_zero] using hdiff.hasDerivAt
        simpa [Function.comp_def, mul_one] using hdiff0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
      exact hcomp.deriv
    simpa [L] using hline_eq.trans h0
  filter_upwards [hh.ae_differentiableAt, ae_all_iff.mpr haxis] with x hdiff hax hxS
  refine ⟨hdiff, ?_⟩
  ext w
  have hw : w = ∑ i : Fin m, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hw, map_sum]
  simp only [map_smul, zero_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hli : lineDeriv ℝ h x (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ h x (EuclideanSpace.single i (1 : ℝ)) :=
    hdiff.hasFDerivAt.hasLineDerivAt _ |>.lineDeriv
  rw [← hli, hax i hxS, mul_zero]

/- Part 2: Local Riemannian geometry, bi-Lipschitz charts, and finite Hausdorff measure -/

section ManifoldSetup

variable {m : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (Space m) M] [instM : IsManifold 𝓘(ℝ, Space m) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
  [instSRB : IsContMDiffRiemannianBundle 𝓘(ℝ, Space m) ∞ (Space m)
    (fun x : M => TangentSpace 𝓘(ℝ, Space m) x)]
  [instRM : IsRiemannianManifold 𝓘(ℝ, Space m) M]

omit instRM in
private lemma isContinuousRiemannianBundle_of_smooth :
    IsContinuousRiemannianBundle (Space m) (fun x : M => TangentSpace 𝓘(ℝ, Space m) x) := by
  obtain ⟨g, hg_smooth, hg⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓘(ℝ, Space m)) (n := ∞) (F := Space m)
      (E := fun x : M => TangentSpace 𝓘(ℝ, Space m) x)
  exact ⟨g, hg_smooth.continuous, hg⟩

/- Coordinate metric tensor in extChartAt 𝓘(ℝ, Space m) x₀ -/

private def eb (i : Fin m) : Space m := EuclideanSpace.single i (1 : ℝ)

private def chartDiff (x₀ : M) (y : Space m) :
    Space m →L[ℝ] TangentSpace 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) :=
  mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm y

private def gBilin (x₀ : M) (y v w : Space m) : ℝ :=
  @inner ℝ (TangentSpace 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)) _
    (chartDiff x₀ y v) (chartDiff x₀ y w)

private def gMat (x₀ : M) (y : Space m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => gBilin x₀ y (eb i) (eb j)

omit instM instSRB instRM in
private lemma gBilin_symm (x₀ : M) (y v w : Space m) :
    gBilin x₀ y v w = gBilin x₀ y w v :=
  real_inner_comm _ _

omit instM instSRB instRM in
private lemma gBilin_eq_norm_sq (x₀ : M) (y v : Space m) :
    gBilin x₀ y v v = ‖chartDiff x₀ y v‖ ^ 2 := by
  simp only [gBilin, real_inner_self_eq_norm_sq]

omit instM instSRB instRM in
private lemma gBilin_nonneg (x₀ : M) (y v : Space m) : 0 ≤ gBilin x₀ y v v := by
  rw [gBilin_eq_norm_sq]; positivity

omit instSRB instRM in
private lemma gBilin_pos {x₀ : M} {y : Space m} (hy : y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {v : Space m} (hv : v ≠ 0) : 0 < gBilin x₀ y v v := by
  rw [gBilin_eq_norm_sq]
  have hne : chartDiff x₀ y v ≠ 0 := by
    intro h0
    apply hv
    have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Space m)) (x := x₀) hy
    have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
    rw [hr, mfderivWithin_univ] at hcomp
    have h1 := congrArg (fun L => L (v : TangentSpace 𝓘(ℝ, Space m) y)) hcomp
    change (mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀)
      ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)) (chartDiff x₀ y v) = v at h1
    rw [h0, map_zero] at h1
    exact h1.symm
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

omit instM instSRB instRM in
private lemma gBilin_eq_sum (x₀ : M) (y v w : Space m) :
    gBilin x₀ y v w = ∑ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * v i * w j := by
  have hv : v = ∑ i : Fin m, v i • eb i := by
    ext k; simp [eb, Pi.single_apply]
  have hw : w = ∑ j : Fin m, w j • eb j := by
    ext k; simp [eb, Pi.single_apply]
  conv_lhs => rw [hv, hw]
  dsimp only [gBilin]
  rw [map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, gMat, Matrix.of_apply, gBilin]
  ring

omit instSRB instRM in
private lemma gMat_det_ne_zero {x₀ : M} {y : Space m} (hy : y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) :
    (gMat x₀ y).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let vE : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm v
  have hvE_ne : vE ≠ 0 := fun h => hv_ne ((EuclideanSpace.equiv (Fin m) ℝ).symm.injective (by simpa [vE] using h))
  have hpos : 0 < gBilin x₀ y vE vE := gBilin_pos hy hvE_ne
  rw [gBilin_eq_sum] at hpos
  have hzero : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * vE i * vE j = 0 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * vE i * vE j =
        vE i * (gMat x₀ y).mulVec v i := fun i => by
      simp only [Matrix.mulVec, dotProduct, vE, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm, mul_left_comm]
    simp_rw [h1, hv0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  linarith

omit instRM in
private lemma contDiffOn_gBilin (x₀ : M) (v w : Space m) :
    ContDiffOn ℝ ∞ (fun y : Space m => gBilin x₀ y v w) (extChartAt 𝓘(ℝ, Space m) x₀).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  have hsec : ∀ u : Space m,
      ContMDiffOn 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent ∞
        (fun y : Space m =>
          (TotalSpace.mk' (Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)
            (chartDiff x₀ y u) : TangentBundle 𝓘(ℝ, Space m) M))
        (extChartAt 𝓘(ℝ, Space m) x₀).target := by
    intro u
    have htm : ContMDiffOn 𝓘(ℝ, Space m).tangent 𝓘(ℝ, Space m).tangent ∞
        (tangentMapWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm
          (extChartAt 𝓘(ℝ, Space m) x₀).target)
        (π (Space m) (TangentSpace 𝓘(ℝ, Space m)) ⁻¹' (extChartAt 𝓘(ℝ, Space m) x₀).target) :=
      (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        (isOpen_extChartAt_target x₀).uniqueMDiffOn
    have hlift : ContMDiffOn 𝓘(ℝ, Space m) 𝓘(ℝ, Space m).tangent ∞
        (fun y : Space m =>
          (TotalSpace.mk' (Space m) y (u : TangentSpace 𝓘(ℝ, Space m) y) :
            TangentBundle 𝓘(ℝ, Space m) (Space m)))
        (extChartAt 𝓘(ℝ, Space m) x₀).target := by
      have he : (extChartAt 𝓘(ℝ, Space m) x₀).target ⊆
          (trivializationAt (Space m) (TangentSpace 𝓘(ℝ, Space m)) (0 : Space m)).baseSet := by
        simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
      refine ((trivializationAt (Space m) (TangentSpace 𝓘(ℝ, Space m)) (0 : Space m)).contMDiffOn_section_iff
        (isOpen_extChartAt_target x₀) he).mpr ?_
      refine (contMDiffOn_const (c := u)).congr fun y _ => ?_
      change (trivializationAt (Space m) (TangentSpace 𝓘(ℝ, Space m)) (0 : Space m)
        (TotalSpace.mk' (Space m) y (u : TangentSpace 𝓘(ℝ, Space m) y))).2 = u
      rw [TangentBundle.trivializationAt_apply]
      rw [chartAt_self_eq, chartAt_self_eq]
      simp
    have hcomp := htm.comp hlift (fun y hy => hy)
    refine hcomp.congr fun y hy => ?_
    dsimp only [Function.comp_apply, tangentMapWithin, TotalSpace.mk']
    congr 1
    rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hy]
    rfl
  exact (hsec v).inner_bundle (hsec w)

omit instRM in
private lemma contDiffOn_gMat_entry (x₀ : M) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y : Space m => gMat x₀ y i j) (extChartAt 𝓘(ℝ, Space m) x₀).target :=
  contDiffOn_gBilin x₀ (eb i) (eb j)

omit instRM in
private lemma contDiffOn_gMat_inv_entry (x₀ : M) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y : Space m => (gMat x₀ y)⁻¹ i j) (extChartAt 𝓘(ℝ, Space m) x₀).target := by
  have hdet : ContDiffOn ℝ ∞ (fun y : Space m => (gMat x₀ y).det) (extChartAt 𝓘(ℝ, Space m) x₀).target := by
    simp only [Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
    exact contDiffOn_prod fun k _ => contDiffOn_gMat_entry x₀ (σ k) k
  have hadj : ContDiffOn ℝ ∞ (fun y : Space m => (gMat x₀ y).adjugate i j)
      (extChartAt 𝓘(ℝ, Space m) x₀).target := by
    simp only [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
    refine contDiffOn_prod fun k _ => ?_
    by_cases h : σ k = j
    · simp only [h, ↓reduceIte]; exact contDiffOn_const
    · simp only [h, ↓reduceIte]; exact contDiffOn_gMat_entry x₀ (σ k) k
  have hinv_eq : EqOn (fun y : Space m => (gMat x₀ y)⁻¹ i j)
      (fun y : Space m => ((gMat x₀ y).det)⁻¹ * (gMat x₀ y).adjugate i j)
      (extChartAt 𝓘(ℝ, Space m) x₀).target := fun y _ => by
    dsimp only
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((hdet.inv fun y hy => gMat_det_ne_zero hy).mul hadj).congr hinv_eq

omit instRM in
private lemma gBilin_continuousOn_pair (x₀ : M) :
    ContinuousOn (fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2)
      ((extChartAt 𝓘(ℝ, Space m) x₀).target ×ˢ Set.univ) := by
  have heq : (fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2) =
      fun p => ∑ i : Fin m, ∑ j : Fin m, gMat x₀ p.1 i j * p.2 i * p.2 j := by
    funext p; exact gBilin_eq_sum x₀ p.1 p.2 p.2
  rw [heq]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  have h1 : ContinuousOn (fun p : Space m × Space m => gMat x₀ p.1 i j)
      ((extChartAt 𝓘(ℝ, Space m) x₀).target ×ˢ Set.univ) :=
    (contDiffOn_gMat_entry x₀ i j).continuousOn.comp continuousOn_fst (fun _ hp => hp.1)
  have h2 : Continuous (fun p : Space m × Space m => p.2 i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have h3 : Continuous (fun p : Space m × Space m => p.2 j) :=
    (EuclideanSpace.proj j).continuous.comp continuous_snd
  exact (h1.mul h2.continuousOn).mul h3.continuousOn

omit instRM in
private lemma gBilin_uniform_comparison {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > (0 : ℝ), ball u δ ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      ∀ y ∈ ball u δ, ∀ v : Space m,
        (1 - ε) ^ 2 * gBilin x₀ u v v ≤ gBilin x₀ y v v ∧
        gBilin x₀ y v v ≤ (1 + ε) ^ 2 * gBilin x₀ u v v := by
  let S : Set (Space m) := Metric.sphere (0 : Space m) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hpos_S : ∀ v ∈ S, 0 < gBilin x₀ u v v := fun v hv =>
    gBilin_pos hu (by intro h0; rw [h0] at hv; simp [S] at hv)
  have hcont_S : ContinuousOn (fun v : Space m => gBilin x₀ u v v) S := by
    have heq : (fun v : Space m => gBilin x₀ u v v) =
        fun v => ∑ i : Fin m, ∑ j : Fin m, gMat x₀ u i j * v i * v j := by
      funext v; exact gBilin_eq_sum x₀ u v v
    rw [heq]
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((continuous_const.mul (EuclideanSpace.proj i).continuous).mul
      (EuclideanSpace.proj j).continuous).continuousOn
  have hc_exists : ∃ c > (0 : ℝ), ∀ v ∈ S, c ≤ gBilin x₀ u v v := by
    by_cases hSne : S.Nonempty
    · obtain ⟨v₀, hv₀, hmin⟩ := hS_comp.exists_isMinOn hSne hcont_S
      exact ⟨gBilin x₀ u v₀ v₀, hpos_S v₀ hv₀, hmin⟩
    · refine ⟨1, zero_lt_one, fun v hv => (hSne ⟨v, hv⟩).elim⟩
  obtain ⟨c, hc_pos, hc⟩ := hc_exists
  let η : ℝ := min ((1 + ε) ^ 2 - 1) (1 - (1 - ε) ^ 2) * c
  have hη_pos : 0 < η := by
    have h1 : 0 < (1 + ε) ^ 2 - 1 := by nlinarith
    have h2 : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
    dsimp [η]; positivity
  have hcont_mat : ∀ i j : Fin m, ContinuousAt (fun y : Space m => gMat x₀ y i j) u := fun i j =>
    (contDiffOn_gMat_entry x₀ i j).continuousOn.continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds hu)
  let N : ℝ := (m : ℝ) ^ 2 + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hclose : ∀ᶠ y in 𝓝 u, y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      ∀ i j : Fin m, |gMat x₀ y i j - gMat x₀ u i j| < η / N := by
    have hall : ∀ i j : Fin m, ∀ᶠ y in 𝓝 u, |gMat x₀ y i j - gMat x₀ u i j| < η / N := fun i j =>
      Metric.tendsto_nhds.mp (hcont_mat i j) (η / N) (div_pos hη_pos hN_pos)
    have hfin_all : ∀ᶠ y in 𝓝 u, ∀ i j : Fin m, |gMat x₀ y i j - gMat x₀ u i j| < η / N := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      exact hall i
    exact Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds hu) hfin_all
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hclose
  refine ⟨δ, hδ_pos, fun y hy => (hδ hy).1, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · subst hv; rw [gBilin_eq_norm_sq, gBilin_eq_norm_sq, map_zero, map_zero, norm_zero, norm_zero]; norm_num
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Space m := ‖v‖⁻¹ • v
    have hwS : w ∈ S := by
      simp [S, w, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hdiff_w : |gBilin x₀ y w w - gBilin x₀ u w w| ≤ η := by
      rw [gBilin_eq_sum, gBilin_eq_sum, ← Finset.sum_sub_distrib]
      have h1 : ∀ i : Fin m,
          (∑ j : Fin m, gMat x₀ y i j * w i * w j) - (∑ j : Fin m, gMat x₀ u i j * w i * w j) =
          ∑ j : Fin m, (gMat x₀ y i j - gMat x₀ u i j) * w i * w j := fun i => by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      have hw_coord : ∀ k : Fin m, |w k| ≤ 1 := fun k => by
        have hle := PiLp.norm_apply_le w k
        have hwn : ‖w‖ = 1 := by simpa [S, dist_zero_right] using hwS
        simpa [Real.norm_eq_abs, hwn] using hle
      calc
        |∑ i : Fin m, ∑ j : Fin m, (gMat x₀ y i j - gMat x₀ u i j) * w i * w j|
            ≤ ∑ i : Fin m, ∑ j : Fin m, |(gMat x₀ y i j - gMat x₀ u i j) * w i * w j| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (η / N) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              calc |gMat x₀ y i j - gMat x₀ u i j| * |w i| * |w j|
                  ≤ (η / N) * 1 * 1 := by
                    gcongr
                    · exact ((hδ hy).2 i j).le
                    · exact hw_coord i
                    · exact hw_coord j
                _ = η / N := by ring
        _ = (m : ℝ) ^ 2 * (η / N) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ η := by
              have hle : (m : ℝ) ^ 2 ≤ N := by dsimp [N]; linarith
              rw [mul_div_assoc', div_le_iff₀ hN_pos]
              nlinarith
    have hgu_w : c ≤ gBilin x₀ u w w := hc w hwS
    have hη_le1 : η ≤ ((1 + ε) ^ 2 - 1) * gBilin x₀ u w w :=
      mul_le_mul (min_le_left _ _) hgu_w hc_pos.le (by nlinarith)
    have hη_le2 : η ≤ (1 - (1 - ε) ^ 2) * gBilin x₀ u w w :=
      mul_le_mul (min_le_right _ _) hgu_w hc_pos.le (by nlinarith)
    have hscale : ∀ z : Space m, gBilin x₀ z v v = ‖v‖ ^ 2 * gBilin x₀ z w w := fun z => by
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hvn.ne']
      conv_lhs => rw [hv_eq]
      simp only [gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hscale y, hscale u]
    have habs := abs_le.mp hdiff_w
    constructor <;> nlinarith [sq_nonneg ‖v‖]

private lemma local_metric_comparison {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > (0 : ℝ), ball u δ ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      ∀ y ∈ ball u δ, ∀ z ∈ ball u δ,
        (1 - ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) ≤
          dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ∧
        dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ≤
          (1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_tgt, hcmp⟩ := gBilin_uniform_comparison hu hε hε1
  have : IsContinuousRiemannianBundle (Space m) (fun x : M => TangentSpace 𝓘(ℝ, Space m) x) :=
    isContinuousRiemannianBundle_of_smooth
  let x := (extChartAt 𝓘(ℝ, Space m) x₀).symm u
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source := (extChartAt 𝓘(ℝ, Space m) x₀).map_target hu
  have hV_mem : (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁ ∈ 𝓝 x := by
    have hopen : IsOpen ((extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁) := by
      have heq : (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁ =
          (extChartAt 𝓘(ℝ, Space m) x₀).source ∩ (extChartAt 𝓘(ℝ, Space m) x₀) ⁻¹' ball u δ₁ := by
        ext p
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(extChartAt 𝓘(ℝ, Space m) x₀).map_target (hδ₁_tgt hw), ?_⟩
          show extChartAt 𝓘(ℝ, Space m) x₀ ((extChartAt 𝓘(ℝ, Space m) x₀).symm w) ∈ ball u δ₁
          rw [(extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hw)]
          exact hw
        · rintro ⟨hp, hpb⟩
          exact ⟨extChartAt 𝓘(ℝ, Space m) x₀ p, hpb, (extChartAt 𝓘(ℝ, Space m) x₀).left_inv hp⟩
      rw [heq]
      exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) isOpen_ball
    exact hopen.mem_nhds ⟨u, mem_ball_self hδ₁_pos, rfl⟩
  obtain ⟨c_rad, hc_pos, hc_sub⟩ := setOfPred_riemannianEDist_lt_subset_nhds 𝓘(ℝ, Space m) hV_mem
  have hcont_symm : ContinuousAt (extChartAt 𝓘(ℝ, Space m) x₀).symm u :=
    continuousAt_extChartAt_symm'' hu
  have hsmall_dist : ∀ᶠ y in 𝓝 u, dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) x < (c_rad : ℝ) / 4 := by
    have := Metric.tendsto_nhds.mp hcont_symm ((c_rad : ℝ) / 4) (by positivity)
    exact this
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hsmall_dist
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_tgt : ball u δ ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (ball_subset_ball (min_le_left _ _)).trans hδ₁_tgt
  refine ⟨δ, hδ_pos, hδ_tgt, fun y hy z hz => ?_⟩
  have hy₁ : y ∈ ball u δ₁ := ball_subset_ball (min_le_left _ _) hy
  have hz₁ : z ∈ ball u δ₁ := ball_subset_ball (min_le_left _ _) hz
  have hup : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ≤
      (1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) := by
    let η := ContinuousAffineMap.lineMap (R := ℝ) y z
    let γ := (extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ η
    have hη_sub : Icc (0 : ℝ) 1 ⊆ η ⁻¹' ball u δ₁ := by
      rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      exact (convex_ball u δ₁).segment_subset hy₁ hz₁
    have hη_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) 1 η (Icc 0 1) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact η.contDiff.contDiffOn
    have hle_len : edist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) ≤
        pathELength 𝓘(ℝ, Space m) γ 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
      apply riemannianEDist_le_pathELength _ _ _ zero_le_one
      · exact (contMDiffOn_extChartAt_symm x₀).comp hη_smooth (hη_sub.trans (preimage_mono hδ₁_tgt))
      · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
      · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    have hbound : pathELength 𝓘(ℝ, Space m) γ 0 1 ≤
        ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      have hconst : ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) =
          ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) := by
        simp [Real.volume_Icc]
      rw [hconst]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have hcomp : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ (Icc 0 1) t =
          (mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (η t)) ∘L
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t) := by
        apply mfderivWithin_comp
        · exact mdifferentiableWithinAt_extChartAt_symm (hδ₁_tgt (hη_sub ht))
        · exact hη_smooth.mdifferentiableOn one_ne_zero t ht
        · exact hη_sub.trans (preimage_mono (hδ₁_tgt.trans (extChartAt_target_subset_range x₀)))
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht
      have hη1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t 1 = z - y := by
        have hη_deriv : HasDerivAt (fun s : ℝ => η s) (z - y) t := by
          have heq : (fun s : ℝ => η s) = fun s : ℝ => s • (z - y) + y := by
            funext s; simp [η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module']
          rw [heq]
          simpa using ((hasDerivAt_id t).smul_const (z - y)).add_const y
        have hmf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t 1 = fderivWithin ℝ η (Icc 0 1) t 1 :=
          congrArg (fun (L : ℝ →L[ℝ] Space m) => L 1) mfderivWithin_eq_fderivWithin
        rw [hmf, fderivWithin_derivWithin]
        exact hη_deriv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
      have happ : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ (Icc 0 1) t 1 = chartDiff x₀ (η t) (z - y) := by
        have h1 := congrArg (fun f => f 1) hcomp
        change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ (Icc 0 1) t 1 =
          mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (η t)
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) η (Icc 0 1) t 1) at h1
        rw [h1, hη1, hr, mfderivWithin_univ]
        rfl
      rw [happ, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have hsq := (hcmp (η t) (hη_sub ht) (z - y)).2
      rw [gBilin_eq_norm_sq] at hsq
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)] at hrt
      exact hrt
    have hed : ENNReal.ofReal (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z)) ≤
        ENNReal.ofReal ((1 + ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y))) := by
      rw [← edist_dist]
      exact hle_len.trans hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hlo : (1 - ε) * Real.sqrt (gBilin x₀ u (z - y) (z - y)) ≤
      dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) := by
    have hy₂ : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) x < (c_rad : ℝ) / 4 :=
      hδ₂ (ball_subset_ball (min_le_right _ _) hy)
    have hz₂ : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) x < (c_rad : ℝ) / 4 :=
      hδ₂ (ball_subset_ball (min_le_right _ _) hz)
    have hyz_lt : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) < (c_rad : ℝ) / 2 := by
      calc dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z)
          ≤ dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) x + dist x ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) := dist_triangle _ _ _
        _ < (c_rad : ℝ) / 4 + (c_rad : ℝ) / 4 := by rw [dist_comm x]; linarith
        _ = (c_rad : ℝ) / 2 := by ring
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let Lr : ℝ := min (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) + τ) ((c_rad : ℝ) / 2)
    have hLr_gt : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) < Lr :=
      lt_min (by linarith) hyz_lt
    have hLr_pos : 0 < Lr := lt_of_le_of_lt dist_nonneg hLr_gt
    have hed_lt : riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y)
        ((extChartAt 𝓘(ℝ, Space m) x₀).symm z) < ENNReal.ofReal Lr := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hLr_pos).mpr hLr_gt
    obtain ⟨γ, hγ0, hγ1, γ_smooth, hγlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hed_lt zero_lt_one
    have hγ_in_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u δ₁ := by
      intro t ht
      apply hc_sub
      have hd1 : riemannianEDist 𝓘(ℝ, Space m) x ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) <
          ENNReal.ofReal ((c_rad : ℝ) / 4) := by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M), edist_comm, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hy₂
      have hd2 : riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) (γ t) ≤
          pathELength 𝓘(ℝ, Space m) γ 0 1 := by
        calc riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) (γ t)
            ≤ pathELength 𝓘(ℝ, Space m) γ 0 t :=
              riemannianEDist_le_pathELength γ_smooth.contMDiffOn hγ0 rfl ht.1
          _ ≤ pathELength 𝓘(ℝ, Space m) γ 0 1 := pathELength_mono le_rfl ht.2
      have hd3 : riemannianEDist 𝓘(ℝ, Space m) x (γ t) <
          ENNReal.ofReal ((c_rad : ℝ) / 4) + ENNReal.ofReal Lr := by
        calc riemannianEDist 𝓘(ℝ, Space m) x (γ t)
            ≤ riemannianEDist 𝓘(ℝ, Space m) x ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) +
              riemannianEDist 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) (γ t) := riemannianEDist_triangle
          _ < ENNReal.ofReal ((c_rad : ℝ) / 4) + ENNReal.ofReal Lr :=
              ENNReal.add_lt_add hd1 (lt_of_le_of_lt hd2 hγlen)
      refine lt_of_lt_of_le hd3 ?_
      rw [← ENNReal.ofReal_add (by positivity) hLr_pos.le]
      have hsum_le : (c_rad : ℝ) / 4 + Lr ≤ (c_rad : ℝ) := by
        have : Lr ≤ (c_rad : ℝ) / 2 := min_le_right _ _
        linarith [hc_pos.le]
      calc ENNReal.ofReal ((c_rad : ℝ) / 4 + Lr) ≤ ENNReal.ofReal (c_rad : ℝ) :=
            ENNReal.ofReal_le_ofReal hsum_le
        _ = (c_rad : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    let γ' : ℝ → Space m := extChartAt 𝓘(ℝ, Space m) x₀ ∘ γ
    have hγ'_in : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ ball u δ₁ := fun t ht => by
      obtain ⟨w, hw, hweq⟩ := hγ_in_ball t ht
      dsimp only [γ', Function.comp_apply]
      rw [← hweq, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hw)]
      exact hw
    have hγ'_src : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source := fun t ht => by
      obtain ⟨w, hw, hweq⟩ := hγ_in_ball t ht
      rw [← hweq]
      exact (extChartAt 𝓘(ℝ, Space m) x₀).map_target (hδ₁_tgt hw)
    have hγ'_C1 : ContDiffOn ℝ 1 γ' (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact contMDiffOn_extChartAt.comp (I' := 𝓘(ℝ, Space m)) (t := (chartAt (Space m) x₀).source)
        γ_smooth.contMDiffOn (fun t ht => by simpa [extChartAt_source] using hγ'_src t ht)
    have hγ'0 : γ' 0 = y := by
      dsimp only [γ', Function.comp_apply]; rw [hγ0]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hy₁)
    have hγ'1 : γ' 1 = z := by
      dsimp only [γ', Function.comp_apply]; rw [hγ1]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hδ₁_tgt hz₁)
    have heq_on : EqOn γ ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) := fun s hs => by
      dsimp only [γ', Function.comp_apply]
      exact ((extChartAt 𝓘(ℝ, Space m) x₀).left_inv (hγ'_src s hs)).symm
    let A : Space m →L[ℝ] TangentSpace 𝓘(ℝ, Space m) x := chartDiff x₀ u
    have hA_eq : ∀ w : Space m, Real.sqrt (gBilin x₀ u w w) = ‖A w‖ := fun w => by
      rw [gBilin_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hAγ_C1 : ContDiffOn ℝ 1 (A ∘ γ') (Icc 0 1) := A.contDiff.comp_contDiffOn hγ'_C1
    have hsub_le : ENNReal.ofReal (‖A (z - y)‖) ≤
        ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ := by
      have h1 : A (z - y) = (A ∘ γ') 1 - (A ∘ γ') 0 := by simp [hγ'0, hγ'1, map_sub]
      rw [h1, ofReal_norm]
      exact enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hAγ_C1 zero_le_one
    have hpt_le : ∀ t ∈ Icc (0 : ℝ) 1,
        ENNReal.ofReal (1 - ε) * ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ ≤
          ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1‖ₑ := by
      intro t ht
      have hdγ' : HasDerivWithinAt γ' (derivWithin γ' (Icc 0 1) t) (Icc 0 1) t :=
        (hγ'_C1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have hdA : derivWithin (A ∘ γ') (Icc 0 1) t = A (derivWithin γ' (Icc 0 1) t) :=
        (A.hasFDerivAt.comp_hasDerivWithinAt t hdγ').derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [hdA, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      have hcomp_g : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1 =
          chartDiff x₀ (γ' t) (derivWithin γ' (Icc 0 1) t) := by
        have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t =
            (mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (γ' t)) ∘L
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t) := by
          apply mfderivWithin_comp
          · exact mdifferentiableWithinAt_extChartAt_symm (hδ₁_tgt (hγ'_in t ht))
          · rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
            exact hγ'_C1.differentiableOn one_ne_zero t ht
          · exact fun s hs => extChartAt_target_subset_range x₀ (hδ₁_tgt (hγ'_in s hs))
          · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
            exact uniqueDiffOn_Icc zero_lt_one t ht
        have h1 := congrArg (fun f => f 1) hcomp2
        have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
        have hdv : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t 1 = derivWithin γ' (Icc 0 1) t := by
          have hmf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t 1 = fderivWithin ℝ γ' (Icc 0 1) t 1 :=
            congrArg (fun (L : ℝ →L[ℝ] Space m) => L 1) mfderivWithin_eq_fderivWithin
          rw [hmf, fderivWithin_derivWithin]
        change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1 =
          mfderivWithin 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (range 𝓘(ℝ, Space m)) (γ' t)
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ' (Icc 0 1) t 1) at h1
        rw [h1, hdv, hr, mfderivWithin_univ]
        rfl
      rw [hcomp_g]
      have hsq := (hcmp (γ' t) (hγ'_in t ht) (derivWithin γ' (Icc 0 1) t)).1
      rw [gBilin_eq_norm_sq, gBilin_eq_norm_sq] at hsq
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
      exact hrt
    have hint_le : ENNReal.ofReal ((1 - ε) * ‖A (z - y)‖) ≤ pathELength 𝓘(ℝ, Space m) γ 0 1 := by
      rw [ENNReal.ofReal_mul (by linarith), pathELength_congr heq_on,
        pathELength_eq_lintegral_mfderivWithin_Icc]
      calc
        ENNReal.ofReal (1 - ε) * ENNReal.ofReal ‖A (z - y)‖
            ≤ ENNReal.ofReal (1 - ε) * ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ := by gcongr
        _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - ε) * ‖derivWithin (A ∘ γ') (Icc 0 1) t‖ₑ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
              ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) ((extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ γ') (Icc 0 1) t 1‖ₑ :=
              setLIntegral_mono' measurableSet_Icc hpt_le
    have hfinal : (1 - ε) * ‖A (z - y)‖ ≤ Lr := by
      have hlt' : ENNReal.ofReal ((1 - ε) * ‖A (z - y)‖) ≤ ENNReal.ofReal Lr :=
        hint_le.trans hγlen.le
      exact (ENNReal.ofReal_le_ofReal_iff hLr_pos.le).mp hlt'
    rw [hA_eq]
    exact hfinal.trans (min_le_left _ _)
  exact ⟨hlo, hup⟩

/- Part 3: Midpoint bisection and existence of unit-speed minimizing curves -/

include instSRB instRM in
private lemma exists_midpoint [CompactSpace M] (p q : M) :
    ∃ r : M, dist p r = dist p q / 2 ∧ dist r q = dist p q / 2 := by
  let L := dist p q
  have hstep : ∀ k : ℕ, ∃ y : M, dist p y ≤ L / 2 + ((k : ℝ) + 1)⁻¹ ∧
      dist y q ≤ L / 2 + ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hlt : riemannianEDist 𝓘(ℝ, Space m) p q < ENNReal.ofReal (L + ((k : ℝ) + 1)⁻¹) := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
    obtain ⟨γ, hγ0, hγ1, γ_smooth, hγlen, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hlen_ne_top : pathELength 𝓘(ℝ, Space m) γ 0 1 ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hγlen ENNReal.ofReal_lt_top.le)
    let lenF : ℝ → ℝ := fun t => (pathELength 𝓘(ℝ, Space m) γ 0 t).toReal
    have hlen_le : ∀ t ∈ Icc (0 : ℝ) 1, pathELength 𝓘(ℝ, Space m) γ 0 t ≠ ⊤ := fun t ht =>
      ne_top_of_le_ne_top hlen_ne_top (pathELength_mono le_rfl ht.2)
    have hcont_norm : Continuous (fun s : ℝ => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) := by
      have : IsContinuousRiemannianBundle (Space m) (fun x : M => TangentSpace 𝓘(ℝ, Space m) x) :=
        isContinuousRiemannianBundle_of_smooth
      have htm : Continuous (fun s : ℝ =>
          (TotalSpace.mk' (Space m) (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1) : TangentBundle 𝓘(ℝ, Space m) M)) := by
        have h2 := γ_smooth.contMDiff_tangentMap (m := 0) le_rfl
        have h3 : Continuous (fun s : ℝ =>
            (TotalSpace.mk' ℝ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
          have hsec : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
              (fun s : ℝ => (TotalSpace.mk' ℝ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) :
                TangentBundle 𝓘(ℝ, ℝ) ℝ)) Set.univ := by
            have he : (Set.univ : Set ℝ) ⊆
                (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).baseSet := by
              simp [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]
            refine ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).contMDiffOn_section_iff
              isOpen_univ he).mpr ?_
            refine (contMDiffOn_const (c := (1 : ℝ))).congr fun s _ => ?_
            change (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)
              (TotalSpace.mk' ℝ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s))).2 = (1 : ℝ)
            rw [TangentBundle.trivializationAt_apply]
            rw [chartAt_self_eq, chartAt_self_eq]
            simp
          exact continuousOn_univ.mp hsec.continuousOn
        exact h2.continuous.comp h3
      have hin := htm.inner_bundle htm
      have hsq : (fun s : ℝ => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) =
          fun s => Real.sqrt (inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1)) := by
        funext s; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq]
      exact Real.continuous_sqrt.comp hin
    have hlen_cont : ContinuousOn lenF (Icc (0 : ℝ) 1) := by
      have h1 : ∀ t ∈ Icc (0 : ℝ) 1, lenF t = ∫ s in (0 : ℝ)..t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖ := by
        intro t ht
        dsimp only [lenF]
        rw [pathELength_eq_lintegral_mfderiv_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          intervalIntegral.integral_of_le ht.1]
        have hnn : ∀ s, 0 ≤ ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖ := fun _ => norm_nonneg _
        have hint : IntegrableOn (fun s => ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) (Ioc 0 t) volume :=
          hcont_norm.integrableOn_Ioc
        rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.1]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        rw [ofReal_norm]
      have hcont_int : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) γ s 1‖) (Icc 0 1) :=
        (intervalIntegral.continuous_primitive (fun a b => hcont_norm.intervalIntegrable a b) 0).continuousOn
      exact hcont_int.congr h1
    have hlen0 : lenF 0 = 0 := by simp [lenF]
    have hmid_mem : lenF 1 / 2 ∈ Icc (lenF 0) (lenF 1) := by
      rw [hlen0]
      exact ⟨div_nonneg ENNReal.toReal_nonneg (by norm_num), half_le_self ENNReal.toReal_nonneg⟩
    obtain ⟨t, ht, hlen_t⟩ := intermediate_value_Icc zero_le_one hlen_cont hmid_mem
    refine ⟨γ t, ?_, ?_⟩
    · have h1 : dist p (γ t) ≤ lenF t := by
        have hed : edist p (γ t) ≤ pathELength 𝓘(ℝ, Space m) γ 0 t := by
          rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
          exact riemannianEDist_le_pathELength γ_smooth.contMDiffOn hγ0 rfl ht.1
        rw [edist_dist] at hed
        have := ENNReal.toReal_mono (hlen_le t ht) hed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at this
      have hlen1 : lenF 1 ≤ L + ((k : ℝ) + 1)⁻¹ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγlen.le
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    · have hadd : pathELength 𝓘(ℝ, Space m) γ 0 t + pathELength 𝓘(ℝ, Space m) γ t 1 = pathELength 𝓘(ℝ, Space m) γ 0 1 :=
        pathELength_add ht.1 ht.2
      have h2_ne_top : pathELength 𝓘(ℝ, Space m) γ t 1 ≠ ⊤ :=
        ne_top_of_le_ne_top hlen_ne_top (pathELength_mono ht.1 le_rfl)
      have hadd_real : lenF t + (pathELength 𝓘(ℝ, Space m) γ t 1).toReal = lenF 1 := by
        dsimp only [lenF]
        rw [← ENNReal.toReal_add (hlen_le t ht) h2_ne_top, hadd]
      have h2 : dist (γ t) q ≤ (pathELength 𝓘(ℝ, Space m) γ t 1).toReal := by
        have hed : edist (γ t) q ≤ pathELength 𝓘(ℝ, Space m) γ t 1 := by
          rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
          exact riemannianEDist_le_pathELength γ_smooth.contMDiffOn rfl hγ1 ht.2
        rw [edist_dist] at hed
        have := ENNReal.toReal_mono h2_ne_top hed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at this
      have hlen1 : lenF 1 ≤ L + ((k : ℝ) + 1)⁻¹ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hγlen.le
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
  choose y hy1 hy2 using hstep
  obtain ⟨r, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (y k))
  have h0_lim : Tendsto (fun k : ℕ => L / 2 + (((ψ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (L / 2)) := by
    have hinv : Tendsto (fun k : ℕ => (((ψ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add hinv
  have hpr_le : dist p r ≤ L / 2 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hψ_lim) h0_lim
      (Eventually.of_forall fun k => hy1 (ψ k))
  have hrq_le : dist r q ≤ L / 2 :=
    le_of_tendsto_of_tendsto (hψ_lim.dist tendsto_const_nhds) h0_lim
      (Eventually.of_forall fun k => hy2 (ψ k))
  have htri : L ≤ dist p r + dist r q := dist_triangle p r q
  exact ⟨r, by linarith, by linarith⟩

include instSRB instRM in
private lemma exists_minimizing_curve [CompactSpace M] (p q : M) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p q), ∀ t ∈ Icc (0 : ℝ) (dist p q), dist (γ s) (γ t) = |s - t| := by
  classical
  let L := dist p q
  by_cases hL : L = 0
  · refine ⟨fun _ => p, rfl, ?_, fun s hs t ht => ?_⟩
    · have hpq : p = q := dist_eq_zero.mp hL
      exact hpq
    · have hs0 : s = 0 := le_antisymm (hL ▸ hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (hL ▸ ht.2) ht.1
      simp [hs0, ht0]
  have hL_pos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
  let mid : M → M → M := fun a b => (exists_midpoint (m := m) a b).choose
  have hmid1 : ∀ a b : M, dist a (mid a b) = dist a b / 2 := fun a b =>
    (exists_midpoint (m := m) a b).choose_spec.1
  have hmid2 : ∀ a b : M, dist (mid a b) b = dist a b / 2 := fun a b =>
    (exists_midpoint (m := m) a b).choose_spec.2
  let f : ℕ → ℕ → M := Nat.rec
    (fun j => if j = 0 then p else q)
    (fun _ prev j => if j % 2 = 0 then prev (j / 2) else mid (prev (j / 2)) (prev (j / 2 + 1)))
  have hf_step : ∀ n j : ℕ, j < 2 ^ n →
      dist (f n j) (f n (j + 1)) = L / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [f, L]
    | succ n ih =>
      intro j hj
      by_cases he : j % 2 = 0
      · have h1 : (j + 1) % 2 = 1 := by omega
        have h2 : (j + 1) / 2 = j / 2 := by omega
        have hlt : j / 2 < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        change dist (if j % 2 = 0 then f n (j / 2) else mid (f n (j / 2)) (f n (j / 2 + 1)))
          (if (j + 1) % 2 = 0 then f n ((j + 1) / 2) else mid (f n ((j + 1) / 2)) (f n ((j + 1) / 2 + 1))) = _
        simp only [he, h1, h2, ↓reduceIte, one_ne_zero]
        rw [hmid1, ih (j / 2) hlt, pow_succ, div_div]
      · have h1 : (j + 1) % 2 = 0 := by omega
        have h2 : (j + 1) / 2 = j / 2 + 1 := by omega
        have hlt : j / 2 < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega
        change dist (if j % 2 = 0 then f n (j / 2) else mid (f n (j / 2)) (f n (j / 2 + 1)))
          (if (j + 1) % 2 = 0 then f n ((j + 1) / 2) else mid (f n ((j + 1) / 2)) (f n ((j + 1) / 2 + 1))) = _
        simp only [he, h1, h2, ↓reduceIte]
        rw [hmid2, ih (j / 2) hlt, pow_succ, div_div]
  have hf_zero : ∀ n : ℕ, f n 0 = p := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih => change (if 0 % 2 = 0 then f n (0 / 2) else _) = p; simpa using ih
  have hf_end : ∀ n : ℕ, f n (2 ^ n) = q := fun n => by
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have he : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; omega
      have hd : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
      change (if 2 ^ (n + 1) % 2 = 0 then f n (2 ^ (n + 1) / 2) else _) = q
      simp only [he, hd, ↓reduceIte]
      exact ih
  have hf_double : ∀ n j : ℕ, f (n + 1) (2 * j) = f n j := fun n j => by
    change (if (2 * j) % 2 = 0 then f n ((2 * j) / 2) else _) = f n j
    simp
  have hf_le : ∀ n i j : ℕ, i ≤ j → j ≤ 2 ^ n →
      dist (f n i) (f n j) ≤ ((j - i : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) := by
    intro n i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hf_step n (i + d) (by omega)
      have htri := dist_triangle (f n i) (f n (i + d)) (f n (i + d + 1))
      rw [show i + (d + 1) = i + d + 1 by omega, Nat.cast_succ]
      linarith
  have hf_eq : ∀ n i j : ℕ, i ≤ j → j ≤ 2 ^ n →
      dist (f n i) (f n j) = ((j - i : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) := by
    intro n i j hij hj
    have h1 := hf_le n 0 i (Nat.zero_le _) (le_trans hij hj)
    have h2 := hf_le n i j hij hj
    have h3 := hf_le n j (2 ^ n) hj le_rfl
    have htri : L ≤ dist (f n 0) (f n i) + dist (f n i) (f n j) + dist (f n j) (f n (2 ^ n)) := by
      have t1 := dist_triangle (f n 0) (f n i) (f n (2 ^ n))
      have t2 := dist_triangle (f n i) (f n j) (f n (2 ^ n))
      rw [hf_zero n, hf_end n] at t1
      rw [hf_end n] at t2
      rw [hf_zero n, hf_end n]
      dsimp only [L]
      linarith
    have hsum : ((i - 0 : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) + ((j - i : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) +
        ((2 ^ n - j : ℕ) : ℝ) * (L / (2 : ℝ) ^ n) = L := by
      have hnat : ((i - 0 : ℕ) : ℝ) + ((j - i : ℕ) : ℝ) + ((2 ^ n - j : ℕ) : ℝ) = (2 : ℝ) ^ n := by
        have : (i - 0) + (j - i) + (2 ^ n - j) = 2 ^ n := by omega
        exact_mod_cast this
      have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
      calc _ = (((i - 0 : ℕ) : ℝ) + ((j - i : ℕ) : ℝ) + ((2 ^ n - j : ℕ) : ℝ)) * (L / (2 : ℝ) ^ n) := by ring
        _ = (2 : ℝ) ^ n * (L / (2 : ℝ) ^ n) := by rw [hnat]
        _ = L := by field_simp [hpow]
    linarith
  -- Extend from dyadic points to all t ∈ [0, L] by taking the limit along ⌊2^n * t / L⌋
  let idx (n : ℕ) (t : ℝ) : ℕ := min (2 ^ n) ⌊(2 : ℝ) ^ n * (t / L)⌋₊
  have hidx_le : ∀ n t, idx n t ≤ 2 ^ n := fun n t => min_le_left _ _
  have hidx_approx : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) L,
      |(idx n t : ℝ) * (L / (2 : ℝ) ^ n) - t| ≤ L / (2 : ℝ) ^ n := by
    intro n t ht
    have hq_nn : 0 ≤ (2 : ℝ) ^ n * (t / L) := by
      have := ht.1; positivity
    have hq_le : (2 : ℝ) ^ n * (t / L) ≤ (2 : ℝ) ^ n := by
      have : t / L ≤ 1 := (div_le_one hL_pos).mpr ht.2
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
    have hfl_le : ⌊(2 : ℝ) ^ n * (t / L)⌋₊ ≤ 2 ^ n :=
      Nat.floor_le_of_le (by exact_mod_cast hq_le)
    have hidx_eq : idx n t = ⌊(2 : ℝ) ^ n * (t / L)⌋₊ := min_eq_right hfl_le
    rw [hidx_eq]
    have h1 : (⌊(2 : ℝ) ^ n * (t / L)⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * (t / L) := Nat.floor_le hq_nn
    have h2 : (2 : ℝ) ^ n * (t / L) < (⌊(2 : ℝ) ^ n * (t / L)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hmul : (2 : ℝ) ^ n * (t / L) * (L / (2 : ℝ) ^ n) = t := by field_simp [hL_pos.ne', hpow]
    have hstep_pos : 0 ≤ L / (2 : ℝ) ^ n := by positivity
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hdist_dyadic : ∀ n m' : ℕ, ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      abs (dist (f n (idx n s)) (f m' (idx m' t)) - |s - t|) ≤
        L / (2 : ℝ) ^ n + L / (2 : ℝ) ^ m' := by
    intro n m' s hs t ht
    have hlift : ∀ a b k : ℕ, f (a + b) (2 ^ b * k) = f a k := by
      intro a b
      induction b with
      | zero => intro k; simp
      | succ b ih =>
        intro k
        rw [← Nat.add_assoc, pow_succ', mul_assoc, hf_double, ih]
    let N := max n m'
    let i := 2 ^ (N - n) * idx n s
    let j := 2 ^ (N - m') * idx m' t
    have hi_eq : f N i = f n (idx n s) := by
      have : n + (N - n) = N := Nat.add_sub_of_le (le_max_left n m')
      simpa only [this, i] using hlift n (N - n) (idx n s)
    have hj_eq : f N j = f m' (idx m' t) := by
      have : m' + (N - m') = N := Nat.add_sub_of_le (le_max_right n m')
      simpa only [this, j] using hlift m' (N - m') (idx m' t)
    have hi_le : i ≤ 2 ^ N := by
      dsimp only [i]
      calc 2 ^ (N - n) * idx n s ≤ 2 ^ (N - n) * 2 ^ n := Nat.mul_le_mul_left _ (hidx_le n s)
        _ = 2 ^ (N - n + n) := (pow_add 2 _ _).symm
        _ = 2 ^ N := by rw [Nat.sub_add_cancel (le_max_left n m')]
    have hj_le : j ≤ 2 ^ N := by
      dsimp only [j]
      calc 2 ^ (N - m') * idx m' t ≤ 2 ^ (N - m') * 2 ^ m' := Nat.mul_le_mul_left _ (hidx_le m' t)
        _ = 2 ^ (N - m' + m') := (pow_add 2 _ _).symm
        _ = 2 ^ N := by rw [Nat.sub_add_cancel (le_max_right n m')]
    have hd_ij : dist (f N i) (f N j) =
        |(i : ℝ) * (L / (2 : ℝ) ^ N) - (j : ℝ) * (L / (2 : ℝ) ^ N)| := by
      rcases le_total i j with hij | hji
      · rw [hf_eq N i j hij hj_le, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / (2 : ℝ) ^ N)]
        have hsub : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
        rw [hsub, abs_sub_comm, abs_of_nonneg (by linarith [show (i : ℝ) ≤ j by exact_mod_cast hij])]
      · rw [dist_comm, hf_eq N j i hji hi_le, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L / (2 : ℝ) ^ N)]
        have hsub : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hji
        rw [hsub, abs_of_nonneg (by linarith [show (j : ℝ) ≤ i by exact_mod_cast hji])]
    have hi_val : (i : ℝ) * (L / (2 : ℝ) ^ N) = (idx n s : ℝ) * (L / (2 : ℝ) ^ n) := by
      dsimp only [i]
      have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - n) * (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_left n m')]
      have hne1 : (2 : ℝ) ^ (N - n) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      push_cast
      rw [hpow]
      field_simp [hne1, hne2]
    have hj_val : (j : ℝ) * (L / (2 : ℝ) ^ N) = (idx m' t : ℝ) * (L / (2 : ℝ) ^ m') := by
      dsimp only [j]
      have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - m') * (2 : ℝ) ^ m' := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right n m')]
      have hne1 : (2 : ℝ) ^ (N - m') ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ m' ≠ 0 := by positivity
      push_cast
      rw [hpow]
      field_simp [hne1, hne2]
    rw [← hi_eq, ← hj_eq, hd_ij, hi_val, hj_val]
    have ha := hidx_approx n s hs
    have hb := hidx_approx m' t ht
    have htri : abs (|(idx n s : ℝ) * (L / (2 : ℝ) ^ n) - (idx m' t : ℝ) * (L / (2 : ℝ) ^ m')| - |s - t|) ≤
        |(idx n s : ℝ) * (L / (2 : ℝ) ^ n) - s| + |(idx m' t : ℝ) * (L / (2 : ℝ) ^ m') - t| := by
      calc _ ≤ |((idx n s : ℝ) * (L / (2 : ℝ) ^ n) - (idx m' t : ℝ) * (L / (2 : ℝ) ^ m')) - (s - t)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |((idx n s : ℝ) * (L / (2 : ℝ) ^ n) - s) - ((idx m' t : ℝ) * (L / (2 : ℝ) ^ m') - t)| := by
            congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) L, ∃ y : M, Tendsto (fun n => f n (idx n t)) atTop (𝓝 y) := by
    intro t ht
    have hcs : CauchySeq (fun n => f n (idx n t)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpow_lim : Tendsto (fun n : ℕ => 2 * (L / (2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            (by norm_num : (2 : ℝ)⁻¹ < 1)
        simpa [div_eq_mul_inv, mul_assoc] using (h1.const_mul (2 * L))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
      refine ⟨N, fun n hn m' hm' => ?_⟩
      have hd := hdist_dyadic n m' t ht t ht
      rw [sub_self, abs_zero, sub_zero, abs_of_nonneg dist_nonneg] at hd
      have hle1 : L / (2 : ℝ) ^ n ≤ L / (2 : ℝ) ^ N :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hle2 : L / (2 : ℝ) ^ m' ≤ L / (2 : ℝ) ^ N :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) (pow_le_pow_right₀ (by norm_num) hm')
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
      linarith
    exact cauchySeq_tendsto_of_complete hcs
  let γ : ℝ → M := fun t => if ht : t ∈ Icc (0 : ℝ) L then (hcauchy t ht).choose else p
  have hγ_lim : ∀ t (ht : t ∈ Icc (0 : ℝ) L), Tendsto (fun n => f n (idx n t)) atTop (𝓝 (γ t)) := by
    intro t ht
    simpa only [γ, dif_pos ht] using (hcauchy t ht).choose_spec
  have hγ0 : γ 0 = p := by
    have hlim := hγ_lim 0 ⟨le_rfl, hL_pos.le⟩
    have hconst : (fun n => f n (idx n 0)) = fun _ => p := by
      funext n; simp [idx, hf_zero]
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hγL : γ L = q := by
    have hlim := hγ_lim L ⟨hL_pos.le, le_rfl⟩
    have hconst : (fun n => f n (idx n L)) = fun _ => q := by
      funext n
      have h1 : (2 : ℝ) ^ n * (L / L) = (2 : ℝ) ^ n := by rw [div_self hL_pos.ne', mul_one]
      have h2 : ⌊(2 : ℝ) ^ n * (L / L)⌋₊ = 2 ^ n := by rw [h1]; exact_mod_cast Nat.floor_natCast (2 ^ n)
      simp [idx, h2, hf_end]
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  refine ⟨γ, hγ0, hγL, fun s hs t ht => ?_⟩
  have h1 : Tendsto (fun n => dist (f n (idx n s)) (f n (idx n t))) atTop (𝓝 (dist (γ s) (γ t))) :=
    (hγ_lim s hs).dist (hγ_lim t ht)
  have h2 : Tendsto (fun n => dist (f n (idx n s)) (f n (idx n t))) atTop (𝓝 |s - t|) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_lim : Tendsto (fun n : ℕ => 2 * (L / (2 : ℝ) ^ n)) atTop (𝓝 (0 : ℝ)) := by
      have h1' : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa [div_eq_mul_inv, mul_assoc] using (h1'.const_mul (2 * L))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_lim) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hd := hdist_dyadic n n s hs t ht
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    linarith
  exact tendsto_nhds_unique h1 h2

/- Part 4: Uniqueness of initial velocity at a differentiability point of the distance function -/

omit instSRB instRM in
private lemma gBilin_coercive {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) :
    ∃ c > (0 : ℝ), ∀ v : Space m, c * ‖v‖ ^ 2 ≤ gBilin x₀ u v v := by
  let x := (extChartAt 𝓘(ℝ, Space m) x₀).symm u
  let Linv : TangentSpace 𝓘(ℝ, Space m) x →L[ℝ] Space m :=
    mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀) x
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Space m)) (x := x₀) hu
  have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ 𝓘(ℝ, Space m)
  rw [hr, mfderivWithin_univ] at hcomp
  let K : ℝ := ‖Linv‖ + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨(K ^ 2)⁻¹, by positivity, fun v => ?_⟩
  have hv_le : ‖v‖ ≤ K * ‖chartDiff x₀ u v‖ := by
    have heq : Linv (chartDiff x₀ u v) = v := by
      have h1 := congrArg (fun f => f (v : TangentSpace 𝓘(ℝ, Space m) u)) hcomp
      exact h1
    calc ‖v‖ = ‖Linv (chartDiff x₀ u v)‖ := by rw [heq]
      _ ≤ ‖Linv‖ * ‖chartDiff x₀ u v‖ := Linv.le_opNorm _
      _ ≤ K * ‖chartDiff x₀ u v‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
  rw [gBilin_eq_norm_sq]
  have hsq : ‖v‖ ^ 2 ≤ K ^ 2 * ‖chartDiff x₀ u v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
    rwa [mul_pow] at this
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hK_pos)]
  exact hsq

private lemma exists_lipschitzOn_extChartAt_symm (x₀ : M) :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, 0 < C ∧
      closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x₀).symm
        (closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hu₀ : u₀ ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := mem_extChartAt_target x₀
  obtain ⟨δ, hδ_pos, hδ_tgt, hcmp⟩ :=
    local_metric_comparison hu₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_ball : closedBall u₀ r ⊆ ball u₀ δ := closedBall_subset_ball (by dsimp [r]; linarith)
  have hcb_tgt : closedBall u₀ r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_ball.trans hδ_tgt
  let C : ℝ≥0 := ⟨(3 / 2 : ℝ) * (‖chartDiff x₀ u₀‖ + 1), by positivity⟩
  have hC_pos : 0 < C := by
    change (0 : ℝ) < (3 / 2 : ℝ) * (‖chartDiff x₀ u₀‖ + 1)
    positivity
  refine ⟨r, hr_pos, C, hC_pos, hcb_tgt, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have hup := (hcmp y (hcb_ball hy) z (hcb_ball hz)).2
  rw [gBilin_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at hup
  have hop : ‖chartDiff x₀ u₀ (z - y)‖ ≤ (‖chartDiff x₀ u₀‖ + 1) * dist y z := by
    rw [dist_eq_norm, norm_sub_rev y z]
    calc ‖chartDiff x₀ u₀ (z - y)‖ ≤ ‖chartDiff x₀ u₀‖ * ‖z - y‖ := (chartDiff x₀ u₀).le_opNorm _
      _ ≤ (‖chartDiff x₀ u₀‖ + 1) * ‖z - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hC_eq : (C : ℝ) = (3 / 2 : ℝ) * (‖chartDiff x₀ u₀‖ + 1) := rfl
  rw [hC_eq]
  nlinarith

private lemma isFiniteMeasure_hausdorffMeasure [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) := by
  have hfin : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure (Space m)) := by
    simpa [hfin] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Space m))
  have hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) U < ⊤ := by
    intro x
    obtain ⟨r, hr_pos, C, _, hcb_tgt, hlip⟩ := exists_lipschitzOn_extChartAt_symm (m := m) (M := M) x
    let U : Set M := (extChartAt 𝓘(ℝ, Space m) x).symm '' ball (extChartAt 𝓘(ℝ, Space m) x x) r
    have hU_open : IsOpen U := by
      have hsub : ball (extChartAt 𝓘(ℝ, Space m) x x) r ⊆ (extChartAt 𝓘(ℝ, Space m) x).target :=
        ball_subset_closedBall.trans hcb_tgt
      have heq : U = (extChartAt 𝓘(ℝ, Space m) x).source ∩
          (extChartAt 𝓘(ℝ, Space m) x) ⁻¹' ball (extChartAt 𝓘(ℝ, Space m) x x) r := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨(extChartAt 𝓘(ℝ, Space m) x).map_target (hsub hz), ?_⟩
          show extChartAt 𝓘(ℝ, Space m) x ((extChartAt 𝓘(ℝ, Space m) x).symm z) ∈ ball (extChartAt 𝓘(ℝ, Space m) x x) r
          rw [(extChartAt 𝓘(ℝ, Space m) x).right_inv (hsub hz)]
          exact hz
        · rintro ⟨hy, hyb⟩
          exact ⟨extChartAt 𝓘(ℝ, Space m) x y, hyb, (extChartAt 𝓘(ℝ, Space m) x).left_inv hy⟩
      rw [heq]
      exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) isOpen_ball
    have hxU : x ∈ U := ⟨extChartAt 𝓘(ℝ, Space m) x x, mem_ball_self hr_pos,
      (extChartAt 𝓘(ℝ, Space m) x).left_inv (mem_extChartAt_source x)⟩
    have hU_sub : U ⊆ (extChartAt 𝓘(ℝ, Space m) x).symm '' closedBall (extChartAt 𝓘(ℝ, Space m) x x) r :=
      image_mono ball_subset_closedBall
    have hcb_lt : (μH[(m : ℝ)] : Measure (Space m)) (closedBall (extChartAt 𝓘(ℝ, Space m) x x) r) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    have himg_le := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg m)
    have hlt : (Measure.hausdorffMeasure (m : ℝ) : Measure M) U < ⊤ := by
      refine lt_of_le_of_lt ((measure_mono hU_sub).trans himg_le) ?_
      rw [ENNReal.rpow_natCast]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hcb_lt
    exact ⟨U, hU_open, hxU, hlt⟩
  choose U hU_open hxU hU_lt using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨?_⟩
  refine lt_of_le_of_lt (measure_mono ht) ?_
  refine lt_of_le_of_lt (measure_biUnion_finset_le t U) ?_
  exact ENNReal.sum_lt_top.mpr fun x _ => hU_lt x

private lemma exists_lipschitzOn_extChartAt (x₀ : M) :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, 0 < C ∧
      closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target ∧
      LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x₀)
        ((extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hu₀ : u₀ ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := mem_extChartAt_target x₀
  obtain ⟨δ, hδ_pos, hδ_tgt, hcmp⟩ :=
    local_metric_comparison hu₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨c_g, hcg_pos, hcoer⟩ := gBilin_coercive hu₀
  let r := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_ball : closedBall u₀ r ⊆ ball u₀ δ := closedBall_subset_ball (by dsimp [r]; linarith)
  have hcb_tgt : closedBall u₀ r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_ball.trans hδ_tgt
  let C : ℝ≥0 := ⟨2 / Real.sqrt c_g, by positivity⟩
  have hC_pos : 0 < C := by
    change (0 : ℝ) < 2 / Real.sqrt c_g
    positivity
  refine ⟨r, hr_pos, C, hC_pos, hcb_tgt, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro p ⟨y, hy, rfl⟩ q ⟨z, hz, rfl⟩
  have hy_tgt : y ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_tgt (ball_subset_closedBall hy)
  have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target := hcb_tgt (ball_subset_closedBall hz)
  rw [(extChartAt 𝓘(ℝ, Space m) x₀).right_inv hy_tgt, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hz_tgt]
  have hlo := (hcmp y (hcb_ball (ball_subset_closedBall hy)) z (hcb_ball (ball_subset_closedBall hz))).1
  have hsq : Real.sqrt c_g * dist y z ≤ Real.sqrt (gBilin x₀ u₀ (z - y) (z - y)) := by
    rw [dist_eq_norm, norm_sub_rev y z]
    have h1 := Real.sqrt_le_sqrt (hcoer (z - y))
    rwa [Real.sqrt_mul hcg_pos.le, Real.sqrt_sq (norm_nonneg _)] at h1
  have hrt_pos : 0 < Real.sqrt c_g := Real.sqrt_pos.mpr hcg_pos
  have hC_eq : (C : ℝ) = 2 / Real.sqrt c_g := rfl
  rw [hC_eq, div_mul_eq_mul_div, le_div_iff₀ hrt_pos]
  nlinarith

private lemma initial_velocity_unique {x₀ : M} {u : Space m}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target) {a : M}
    (hL_pos : 0 < dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a)
    {lam : Space m →L[ℝ] ℝ}
    (hdiff : HasFDerivAt (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) lam u)
    {γ : ℝ → M} (hγ0 : γ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
    (hγL : γ (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a) = a)
    (hγ_iso : ∀ s ∈ Icc (0 : ℝ) (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a),
      ∀ t ∈ Icc (0 : ℝ) (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a), dist (γ s) (γ t) = |s - t|) :
    let v₀ : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm
      ((gMat x₀ u)⁻¹.mulVec fun i => -lam (eb i))
    HasDerivWithinAt (fun t : ℝ => extChartAt 𝓘(ℝ, Space m) x₀ (γ t)) v₀ (Ici 0) 0 := by
  let L := dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a
  let v₀ : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm
    ((gMat x₀ u)⁻¹.mulVec fun i => -lam (eb i))
  have hv₀_pair : ∀ w : Space m, gBilin x₀ u v₀ w = -lam w := by
    intro w
    rw [gBilin_eq_sum]
    have hmul : (gMat x₀ u).mulVec (fun j => v₀ j) = fun i => -lam (eb i) := by
      have hv_eq : (fun j => v₀ j) = (gMat x₀ u)⁻¹.mulVec (fun i => -lam (eb i)) := rfl
      rw [hv_eq, Matrix.mulVec_mulVec]
      have hunit : IsUnit (gMat x₀ u).det := isUnit_iff_ne_zero.mpr (gMat_det_ne_zero hu)
      rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hsum1 : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ u i j * v₀ i * w j =
        ∑ j : Fin m, ((gMat x₀ u).mulVec (fun i => v₀ i) j) * w j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsym : gMat x₀ u i j = gMat x₀ u j i := gBilin_symm x₀ u (eb i) (eb j)
      rw [hsym]
    rw [hsum1, hmul]
    have hw : w = ∑ j : Fin m, w j • eb j := by
      ext k; simp [eb, Pi.single_apply]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Bound gBilin x₀ u v₀ v₀ ≤ 1
  have hv₀_norm_le : gBilin x₀ u v₀ v₀ ≤ 1 := by
    have hle_sqrt : ∀ ε : ℝ, 0 < ε → ε < 1 →
        |lam v₀| ≤ (1 + ε) * Real.sqrt (gBilin x₀ u v₀ v₀) := by
      intro ε hε hε1
      obtain ⟨δ, hδ_pos, _, hcmp⟩ := local_metric_comparison hu hε hε1
      have hline : HasDerivAt (fun t : ℝ => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a) (lam v₀) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => u + t • v₀) v₀ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v₀ |>.const_add u
        have hdiff0 : HasFDerivAt (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a)
            lam (u + (0 : ℝ) • v₀) := by simpa using hdiff
        have h2 := hdiff0.comp_hasDerivAt 0 h1
        simpa [Function.comp_def] using h2
      have hlim := hline.tendsto_slope_zero_right.norm
      simp only [zero_smul, add_zero, zero_add] at hlim
      have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ‖t⁻¹ • (dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a -
            dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a)‖ ≤ (1 + ε) * Real.sqrt (gBilin x₀ u v₀ v₀) := by
        have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ u + t • v₀ ∈ ball u δ := by
          have hcont : ContinuousAt (fun t : ℝ => u + t • v₀) 0 := by fun_prop
          exact Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (hcont.preimage_mem_nhds
              (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x := u) hδ_pos))))
        filter_upwards [hsmall] with t ⟨ht0, htmem⟩
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht0, Real.norm_eq_abs]
        have htri : |dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a -
            dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a| ≤
            dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) :=
          abs_dist_sub_le _ _ _
        have hmet := (hcmp (u + t • v₀) htmem u (mem_ball_self hδ_pos)).2
        have hsub : u - (u + t • v₀) = (-t) • v₀ := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
        rw [hsub] at hmet
        have hsc : gBilin x₀ u ((-t) • v₀) ((-t) • v₀) = t ^ 2 * gBilin x₀ u v₀ v₀ := by
          simp only [gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hsc, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le] at hmet
        calc t⁻¹ * |dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (u + t • v₀)) a -
              dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a|
            ≤ t⁻¹ * ((1 + ε) * (t * Real.sqrt (gBilin x₀ u v₀ v₀))) :=
              mul_le_mul_of_nonneg_left (htri.trans hmet) (inv_nonneg.mpr ht0.le)
          _ = (1 + ε) * Real.sqrt (gBilin x₀ u v₀ v₀) := by field_simp [ht0.ne']
      have hres := le_of_tendsto hlim hle_ev
      simpa [Real.norm_eq_abs] using hres
    have hle1 : |lam v₀| ≤ Real.sqrt (gBilin x₀ u v₀ v₀) := by
      refine le_of_forall_pos_le_add fun τ hτ => ?_
      let ε := min (1 / 2) (τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := hle_sqrt ε hε_pos hε1
      have hε_le : ε * Real.sqrt (gBilin x₀ u v₀ v₀) ≤ τ := by
        have h1 : ε ≤ τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1) := min_le_right _ _
        have hden : 0 < Real.sqrt (gBilin x₀ u v₀ v₀) + 1 := by positivity
        calc ε * Real.sqrt (gBilin x₀ u v₀ v₀)
            ≤ (τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1)) * Real.sqrt (gBilin x₀ u v₀ v₀) :=
              mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ ≤ (τ / (Real.sqrt (gBilin x₀ u v₀ v₀) + 1)) * (Real.sqrt (gBilin x₀ u v₀ v₀) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = τ := div_mul_cancel₀ _ hden.ne'
      linarith
    have hlam : lam v₀ = -gBilin x₀ u v₀ v₀ := by linarith [hv₀_pair v₀]
    rw [hlam, abs_neg, abs_of_nonneg (gBilin_nonneg x₀ u v₀)] at hle1
    have hsq := pow_le_pow_left₀ (gBilin_nonneg x₀ u v₀) hle1 2
    rw [Real.sq_sqrt (gBilin_nonneg x₀ u v₀)] at hsq
    nlinarith [gBilin_nonneg x₀ u v₀]
  -- Show HasDerivWithinAt (extChartAt 𝓘(ℝ, Space m) x₀ ∘ γ) v₀ (Ici 0) 0
  let α : ℝ → Space m := fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ t)
  have hα0 : α 0 = u := by
    dsimp only [α]; rw [hγ0]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hu
  have hγ_cont : ContinuousWithinAt γ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min ε L, lt_min hε hL_pos, fun t ht hlt => ?_⟩
    have ht0 : 0 ≤ t := ht
    have htL : t ≤ L := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hlt
      exact le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
    rw [hγ_iso t ⟨ht0, htL⟩ 0 ⟨le_rfl, hL_pos.le⟩, sub_zero, abs_of_nonneg ht0]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hlt
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  have hα_cont : ContinuousWithinAt α (Ici 0) 0 := by
    have hcont_ext : ContinuousAt (extChartAt 𝓘(ℝ, Space m) x₀) (γ 0) := by
      rw [hγ0]
      exact continuousAt_extChartAt' ((extChartAt 𝓘(ℝ, Space m) x₀).map_target hu)
    exact hcont_ext.comp_continuousWithinAt hγ_cont
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope α 0 t = t⁻¹ • (α t - u) := by
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope, vsub_eq_sub, hα0]
  rw [show Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c_coer, hc_pos, hcoer⟩ := gBilin_coercive hu
  let η : ℝ := min (1 / 4) (c_coer * ε ^ 2 / 16)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨δ_met, hδ_met_pos, hδ_tgt, hcmp⟩ := local_metric_comparison hu hη_pos hη1
  have hlittleO := hdiff.isLittleO
  have hC_coer : ∀ w : Space m, ‖w‖ ≤ (Real.sqrt c_coer)⁻¹ * Real.sqrt (gBilin x₀ u w w) := by
    intro w
    have h1 := Real.sqrt_le_sqrt (hcoer w)
    rw [Real.sqrt_mul hc_pos.le, Real.sqrt_sq (norm_nonneg w)] at h1
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hc_pos), mul_comm]
    exact h1
  let κ : ℝ := η * Real.sqrt c_coer / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have ho_ev : ∀ᶠ y in 𝓝 u,
      ‖dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a - L - lam (y - u)‖ ≤ κ * ‖y - u‖ :=
    hlittleO.bound hκ_pos
  have hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa [hα0] using (hα_cont.mono Ioi_subset_Ici_self).tendsto
  have hsrc_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t < L ∧ α t ∈ ball u δ_met ∧ γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source ∧
      ‖dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (α t)) a - L - lam (α t - u)‖ ≤ κ * ‖α t - u‖ := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < L := nhdsWithin_le_nhds (Iio_mem_nhds hL_pos)
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), α t ∈ ball u δ_met :=
      hα_lim.eventually (ball_mem_nhds u hδ_met_pos)
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source :=
      (hγ_cont.mono Ioi_subset_Ici_self).eventually
        ((isOpen_extChartAt_source x₀).mem_nhds (hγ0 ▸ (extChartAt 𝓘(ℝ, Space m) x₀).map_target hu))
    have h4 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ‖dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm (α t)) a - L - lam (α t - u)‖ ≤ κ * ‖α t - u‖ :=
      hα_lim.eventually ho_ev
    exact h1.and (h2.and (h3.and h4))
  filter_upwards [self_mem_nhdsWithin, hslope_eq, hsrc_ev] with t (ht0 : 0 < t) hse ⟨htL, hαb, hγsrc, hrem⟩
  rw [hse, dist_eq_norm]
  have hsymm_α : (extChartAt 𝓘(ℝ, Space m) x₀).symm (α t) = γ t := (extChartAt 𝓘(ℝ, Space m) x₀).left_inv hγsrc
  have hdt : dist (γ 0) (γ t) = t := by
    rw [hγ_iso 0 ⟨le_rfl, hL_pos.le⟩ t ⟨ht0.le, htL.le⟩, zero_sub, abs_neg, abs_of_pos ht0]
  have hdta : dist (γ t) a = L - t := by
    rw [← hγL, hγ_iso t ⟨ht0.le, htL.le⟩ L ⟨hL_pos.le, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr htL.le)]
  have hmet := hcmp u (mem_ball_self hδ_met_pos) (α t) hαb
  rw [← hγ0, hsymm_α, hdt] at hmet
  -- From hmet: (1 - η) * √(gBilin (α t - u)) ≤ t ≤ (1 + η) * √(gBilin (α t - u))
  let w : Space m := t⁻¹ • (α t - u)
  have hg_w_eq : Real.sqrt (gBilin x₀ u w w) = t⁻¹ * Real.sqrt (gBilin x₀ u (α t - u) (α t - u)) := by
    have hsc : gBilin x₀ u w w = (t⁻¹) ^ 2 * gBilin x₀ u (α t - u) (α t - u) := by
      simp only [w, gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht0.le)]
  have hgw_le : Real.sqrt (gBilin x₀ u w w) ≤ (1 - η)⁻¹ := by
    rw [hg_w_eq]
    have h1 := hmet.1
    rw [inv_mul_le_iff₀ ht0]
    have h2 : t * (1 - η)⁻¹ = t / (1 - η) := by ring
    rw [h2, le_div_iff₀ (by linarith)]
    linarith
  have hgw_ge : (1 + η)⁻¹ ≤ Real.sqrt (gBilin x₀ u w w) := by
    rw [hg_w_eq]
    have h1 := hmet.2
    rw [le_inv_mul_iff₀ ht0]
    have h2 : t * (1 + η)⁻¹ = t / (1 + η) := by ring
    rw [h2, div_le_iff₀ (by linarith)]
    linarith
  -- Bound gBilin x₀ u v₀ w from hrem
  rw [hsymm_α, hdta] at hrem
  have hsub_L : L - t - L = -t := by ring
  rw [hsub_L, Real.norm_eq_abs] at hrem
  have hnorm_w : ‖w‖ ≤ (Real.sqrt c_coer)⁻¹ * (1 - η)⁻¹ := by
    calc ‖w‖ ≤ (Real.sqrt c_coer)⁻¹ * Real.sqrt (gBilin x₀ u w w) := hC_coer w
      _ ≤ (Real.sqrt c_coer)⁻¹ * (1 - η)⁻¹ :=
        mul_le_mul_of_nonneg_left hgw_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hrem_w : |gBilin x₀ u v₀ w - 1| ≤ η := by
    have h1 : |-t - lam (α t - u)| = t * |gBilin x₀ u v₀ w - 1| := by
      have hlam : lam (α t - u) = -(t * gBilin x₀ u v₀ w) := by
        have hα_eq : α t - u = t • w := by simp [w, smul_smul, mul_inv_cancel₀ ht0.ne']
        rw [hα_eq, map_smul, smul_eq_mul, show lam w = -gBilin x₀ u v₀ w by linarith [hv₀_pair w]]
        ring
      rw [hlam]
      have heq : -t - -(t * gBilin x₀ u v₀ w) = t * (gBilin x₀ u v₀ w - 1) := by ring
      rw [heq, abs_mul, abs_of_pos ht0]
    have h2 : ‖α t - u‖ = t * ‖w‖ := by
      have hα_eq : α t - u = t • w := by simp [w, smul_smul, mul_inv_cancel₀ ht0.ne']
      rw [hα_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    rw [h1, h2] at hrem
    have h3 : |gBilin x₀ u v₀ w - 1| ≤ κ * ‖w‖ := by
      nlinarith
    have h4 : κ * ‖w‖ ≤ η := by
      have hsc_pos : 0 < Real.sqrt c_coer := Real.sqrt_pos.mpr hc_pos
      have hη_4 : η ≤ 1 / 4 := min_le_left _ _
      have hinv_le : (1 - η)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc κ * ‖w‖ ≤ (η * Real.sqrt c_coer / 2) * ((Real.sqrt c_coer)⁻¹ * (1 - η)⁻¹) :=
            mul_le_mul_of_nonneg_left hnorm_w hκ_pos.le
        _ = η * ((1 - η)⁻¹ / 2) := by field_simp [hsc_pos.ne']
        _ ≤ η * (2 / 2) := by gcongr
        _ = η := by ring
    exact h3.trans h4
  -- Now expand gBilin x₀ u (w - v₀) (w - v₀)
  have hexp : gBilin x₀ u (w - v₀) (w - v₀) =
      gBilin x₀ u w w - 2 * gBilin x₀ u v₀ w + gBilin x₀ u v₀ v₀ := by
    simp only [gBilin, map_sub, inner_sub_left, inner_sub_right]
    have hsym := real_inner_comm (chartDiff x₀ u w) (chartDiff x₀ u v₀)
    linarith
  have hgw_sq : gBilin x₀ u w w ≤ ((1 - η)⁻¹) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgw_le 2
    rwa [Real.sq_sqrt (gBilin_nonneg x₀ u w)] at this
  have hη_4 : η ≤ 1 / 4 := min_le_left _ _
  have hinv_sq : ((1 - η)⁻¹) ^ 2 ≤ 1 + 4 * η := by
    have hpos1 : 0 < (1 - η) ^ 2 := sq_pos_of_pos (by linarith)
    rw [inv_pow, inv_le_iff_one_le_mul₀ hpos1]
    nlinarith [sq_nonneg η]
  have hinner_ge : 1 - η ≤ gBilin x₀ u v₀ w := by linarith [(abs_le.mp hrem_w).1]
  have hdiff_g : gBilin x₀ u (w - v₀) (w - v₀) ≤ 6 * η := by
    linarith
  have hnorm_sq : c_coer * ‖w - v₀‖ ^ 2 ≤ 6 * η :=
    (hcoer (w - v₀)).trans hdiff_g
  have hη_eps : 6 * η < c_coer * ε ^ 2 := by
    have hle : η ≤ c_coer * ε ^ 2 / 16 := min_le_right _ _
    have hpos : 0 < c_coer * ε ^ 2 := mul_pos hc_pos (sq_pos_of_pos hε)
    linarith
  have hsq_lt : ‖w - v₀‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left (hnorm_sq.trans_lt hη_eps) hc_pos.le
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/- Part 5: Smooth Hamiltonian ODE satisfied by every unit-speed minimizing curve -/

private def hamVF (x₀ : M) (p : Space m × Space m) : Space m × Space m :=
  let y := p.1
  let mom := p.2
  let vel : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm ((gMat x₀ y)⁻¹.mulVec fun i => mom i)
  let dp : Space m := (EuclideanSpace.equiv (Fin m) ℝ).symm fun k =>
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k) * vel i * vel j
  (vel, dp)

omit instRM in
private lemma contDiffOn_hamVF (x₀ : M) :
    ContDiffOn ℝ 1 (hamVF x₀) ((extChartAt 𝓘(ℝ, Space m) x₀).target ×ˢ Set.univ) := by
  let U := (extChartAt 𝓘(ℝ, Space m) x₀).target
  let e : Space m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hvel : ContDiffOn ℝ 1
      (fun p : Space m × Space m => (hamVF x₀ p).1) (U ×ˢ Set.univ) := by
    have heq : (fun p : Space m × Space m => (hamVF x₀ p).1) =
        fun p => e.symm (fun i => ∑ j : Fin m, (gMat x₀ p.1)⁻¹ i j * p.2 j) := by
      funext p; rfl
    rw [heq]
    refine e.symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro i
    refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
    · exact ((contDiffOn_gMat_inv_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)).comp
        contDiffOn_fst (fun _ hp => hp.1)
    · exact ((ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) j)).comp contDiff_snd).contDiffOn
  have hdp : ContDiffOn ℝ 1
      (fun p : Space m × Space m => (hamVF x₀ p).2) (U ×ˢ Set.univ) := by
    have heq : (fun p : Space m × Space m => (hamVF x₀ p).2) =
        fun p => e.symm (fun k => (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
          fderiv ℝ (fun z : Space m => gMat x₀ z i j) p.1 (eb k) *
            ((hamVF x₀ p).1 i) * ((hamVF x₀ p).1 j)) := by
      funext p; rfl
    rw [heq]
    refine e.symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro k
    refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
    have hdg : ContDiffOn ℝ 1
        (fun z : Space m => fderiv ℝ (fun w : Space m => gMat x₀ w i j) z (eb k)) U := by
      have h2 : ContDiffOn ℝ (1 + 1) (fun w : Space m => gMat x₀ w i j) U :=
        (contDiffOn_gMat_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd := h2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl
      exact (ContinuousLinearMap.apply ℝ ℝ (eb k)).contDiff.comp_contDiffOn hfd
    have h1 : ContDiffOn ℝ 1
        (fun p : Space m × Space m => fderiv ℝ (fun w : Space m => gMat x₀ w i j) p.1 (eb k))
        (U ×ˢ Set.univ) := hdg.comp contDiffOn_fst (fun _ hp => hp.1)
    have h2 : ContDiffOn ℝ 1 (fun p : Space m × Space m => (hamVF x₀ p).1 i) (U ×ˢ Set.univ) :=
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_contDiffOn hvel
    have h3 : ContDiffOn ℝ 1 (fun p : Space m × Space m => (hamVF x₀ p).1 j) (U ×ˢ Set.univ) :=
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) j)).comp_contDiffOn hvel
    exact (h1.mul h2).mul h3
  exact hvel.prodMk hdp

private lemma energy_minimality_local {x₀ : M} {r : ℝ} (hr_pos : 0 < r)
    (hcb_tgt : closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂) {γ : ℝ → M}
    (hdist_val : dist (γ t₁) (γ t₂) = t₂ - t₁)
    {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg : ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4), ∀ v : Space m,
      gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2)
    {d : ℝ → Space m} {Kd : ℝ≥0} (hd_lip : LipschitzWith Kd d)
    (hd_le : ∀ t, t ≤ t₁ → d t = d t₁) (hd_ge : ∀ t, t₂ ≤ t → d t = d t₂)
    (hd_start : (extChartAt 𝓘(ℝ, Space m) x₀).symm (d t₁) = γ t₁)
    (hd_end : (extChartAt 𝓘(ℝ, Space m) x₀).symm (d t₂) = γ t₂)
    (hd_in : ∀ t, d t ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4)) :
    t₂ - t₁ ≤ ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hsub_34 : closedBall u₀ (3 * r / 4) ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_tgt
  have hA_mem : ∀ (h : ℝ), 0 < h → ∀ t : ℝ,
      h⁻¹ • ∫ s in t..(t + h), d s ∈ closedBall u₀ (3 * r / 4) := by
    intro h hh t
    rw [mem_closedBall, dist_eq_norm]
    have hsub : (h⁻¹ • ∫ s in t..(t + h), d s) - u₀ = h⁻¹ • ∫ s in t..(t + h), (d s - u₀) := by
      rw [intervalIntegral.integral_sub (hd_lip.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left,
        smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * r / 4)
      (f := fun s => d s - u₀) (a := t) (b := t + h) fun s _ => by
        simpa [u₀, mem_closedBall, dist_eq_norm] using hd_in s
    rw [add_sub_cancel_left, abs_of_pos hh] at hb
    calc h⁻¹ * ‖∫ s in t..(t + h), (d s - u₀)‖ ≤ h⁻¹ * (3 * r / 4 * h) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
      _ = 3 * r / 4 := by field_simp [hh.ne']
  have hV_norm : ∀ (h : ℝ), 0 < h → ∀ t : ℝ, ‖h⁻¹ • (d (t + h) - d t)‖ ≤ Kd := by
    intro h hh t
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, ← dist_eq_norm]
    have hd := hd_lip.dist_le_mul (t + h) t
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh] at hd
    calc h⁻¹ * dist (d (t + h)) (d t) ≤ h⁻¹ * (Kd * h) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)
      _ = Kd := by field_simp [hh.ne']
  have hcont_AV : ∀ (h : ℝ), 0 < h →
      Continuous (fun t : ℝ => (h⁻¹ • ∫ s in t..(t + h), d s, h⁻¹ • (d (t + h) - d t))) := by
    intro h _
    have hcontA : Continuous (fun t : ℝ => h⁻¹ • ∫ s in t..(t + h), d s) := by
      have h1 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..(t + h), d s) :=
        (intervalIntegral.continuous_primitive (fun a b => hd_lip.continuous.intervalIntegrable a b) 0).comp
          (continuous_id.add continuous_const)
      have h2 : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, d s) :=
        intervalIntegral.continuous_primitive (fun a b => hd_lip.continuous.intervalIntegrable a b) 0
      have heq : (fun t : ℝ => h⁻¹ • ∫ s in t..(t + h), d s) =
          fun t => h⁻¹ • ((∫ s in (0 : ℝ)..(t + h), d s) - ∫ s in (0 : ℝ)..t, d s) := by
        funext t; congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hd_lip.continuous.intervalIntegrable (μ := volume) 0 t)
          (hd_lip.continuous.intervalIntegrable (μ := volume) t (t + h))
        rw [← hadd, add_sub_cancel_left]
      rw [heq]
      exact (h1.sub h2).const_smul h⁻¹
    have hcontV : Continuous (fun t : ℝ => h⁻¹ • (d (t + h) - d t)) := by
      have h1 : Continuous (fun t : ℝ => d (t + h)) :=
        hd_lip.continuous.comp (continuous_id.add continuous_const)
      exact (h1.sub hd_lip.continuous).const_smul h⁻¹
    exact hcontA.prodMk hcontV
  have hcont_G : ∀ (h : ℝ), 0 < h →
      Continuous (fun t : ℝ => gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))) := by
    intro h hh
    change Continuous ((fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2) ∘
      fun t => (h⁻¹ • ∫ s in t..(t + h), d s, h⁻¹ • (d (t + h) - d t)))
    exact continuousOn_univ.mp
      ((gBilin_continuousOn_pair x₀).comp (hcont_AV h hh).continuousOn
        fun t _ => ⟨hsub_34 (hA_mem h hh t), mem_univ _⟩)
  have hstep_h : ∀ h : ℝ, 0 < h →
      (t₂ - t₁) ^ 2 ≤ (t₂ - t₁ + h) *
        (∫ t in (t₁ - h)..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))) := by
    intro h hh
    let A : ℝ → Space m := fun t => h⁻¹ • ∫ s in t..(t + h), d s
    have hA_deriv : ∀ t : ℝ, HasDerivAt A (h⁻¹ • (d (t + h) - d t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..(x + h), d s) (d (t + h)) t := by
        have ha := intervalIntegral.integral_hasDerivAt_right
          (hd_lip.continuous.intervalIntegrable 0 (t + h))
          (hd_lip.continuous.stronglyMeasurableAtFilter _ _) hd_lip.continuous.continuousAt
        have hadd : HasDerivAt (fun x : ℝ => x + h) 1 t := (hasDerivAt_id t).add_const h
        simpa [Function.comp_def, one_smul] using ha.scomp t hadd
      have h2 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, d s) (d t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hd_lip.continuous.intervalIntegrable 0 t)
          (hd_lip.continuous.stronglyMeasurableAtFilter _ _) hd_lip.continuous.continuousAt
      have h3 := (h1.sub h2).const_smul h⁻¹
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      change h⁻¹ • ∫ s in x..(x + h), d s = h⁻¹ • ((∫ s in (0 : ℝ)..(x + h), d s) - ∫ s in (0 : ℝ)..x, d s)
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hd_lip.continuous.intervalIntegrable (μ := volume) 0 x)
        (hd_lip.continuous.intervalIntegrable (μ := volume) x (x + h))
      rw [← hadd, add_sub_cancel_left]
    have hA_C1 : ContDiff ℝ 1 A := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hA_deriv t).differentiableAt, ?_⟩
      have heq : deriv A = fun t => h⁻¹ • (d (t + h) - d t) := funext fun t => (hA_deriv t).deriv
      rw [heq]
      exact continuous_snd.comp (hcont_AV h hh)
    have hA_in : ∀ t : ℝ, A t ∈ closedBall u₀ (3 * r / 4) := hA_mem h hh
    have hA_start : A (t₁ - h) = d t₁ := by
      dsimp only [A]
      rw [sub_add_cancel]
      have hcongr : ∫ s in (t₁ - h)..t₁, d s = ∫ _s in (t₁ - h)..t₁, d t₁ := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => hd_le s hs.2
      rw [hcongr, intervalIntegral.integral_const, sub_sub_cancel, smul_smul,
        inv_mul_cancel₀ hh.ne', one_smul]
    have hA_end : A t₂ = d t₂ := by
      dsimp only [A]
      have hcongr : ∫ s in t₂..(t₂ + h), d s = ∫ _s in t₂..(t₂ + h), d t₂ := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => hd_ge s hs.1.le
      rw [hcongr, intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hh.ne', one_smul]
    let β : ℝ → M := (extChartAt 𝓘(ℝ, Space m) x₀).symm ∘ A
    have hβ_C1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) 1 β (Icc (t₁ - h) t₂) := by
      refine (contMDiffOn_extChartAt_symm x₀).comp ?_ (fun t _ => hsub_34 (hA_in t))
      rw [contMDiffOn_iff_contDiffOn]
      exact hA_C1.contDiffOn
    have hdist_le : edist (γ t₁) (γ t₂) ≤ pathELength 𝓘(ℝ, Space m) β (t₁ - h) t₂ := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, Space m)) (M := M)]
      refine riemannianEDist_le_pathELength hβ_C1 ?_ ?_ (by linarith)
      · dsimp only [β, Function.comp_apply]; rw [hA_start, hd_start]
      · dsimp only [β, Function.comp_apply]; rw [hA_end, hd_end]
    have hderiv_eq : ∀ t, deriv A t = h⁻¹ • (d (t + h) - d t) := fun t => (hA_deriv t).deriv
    let g : ℝ → ℝ := fun t => gBilin x₀ (A t) (deriv A t) (deriv A t)
    have hg_cont : Continuous g := by
      have heq : g = fun t => gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)) := by
        funext t; simp only [g, A, hderiv_eq]
      rw [heq]; exact hcont_G h hh
    have hrt_cont : Continuous (fun t => Real.sqrt (g t)) := Real.continuous_sqrt.comp hg_cont
    have hlen_real : t₂ - t₁ ≤ ∫ t in (t₁ - h)..t₂, Real.sqrt (g t) := by
      have hlen_eq : pathELength 𝓘(ℝ, Space m) β (t₁ - h) t₂ =
          ENNReal.ofReal (∫ t in (t₁ - h)..t₂, Real.sqrt (g t)) := by
        rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          intervalIntegral.integral_of_le (by linarith : t₁ - h ≤ t₂),
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            (hrt_cont.integrableOn_Ioc) (Eventually.of_forall fun _ => Real.sqrt_nonneg _),
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hmd : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) β (Icc (t₁ - h) t₂) t 1 =
            chartDiff x₀ (A t) (deriv A t) := by
          rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
          have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) β t =
              (mfderiv 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm (A t)) ∘L
                (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t) := by
            apply mfderiv_comp
            · have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
              have h1 := mdifferentiableWithinAt_extChartAt_symm (hsub_34 (hA_in t))
              rwa [hr, mdifferentiableWithinAt_univ] at h1
            · exact (hA_deriv t).differentiableAt.mdifferentiableAt
          have h1 := congrArg (fun f => f 1) hcomp
          have hdA : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t 1 = deriv A t := by
            have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t 1 = fderiv ℝ A t 1 :=
              congrArg (fun (L : ℝ →L[ℝ] Space m) => L 1) mfderiv_eq_fderiv
            rw [hmf, (hA_deriv t).hasFDerivAt.fderiv, (hA_deriv t).deriv,
              ContinuousLinearMap.toSpanSingleton_apply, one_smul]
          change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) β t 1 =
            chartDiff x₀ (A t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space m) A t 1) at h1
          rw [h1, hdA]
        rw [hmd, ← ofReal_norm]
        dsimp only [g]
        rw [gBilin_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [edist_dist, hdist_val, hlen_eq] at hdist_le
      exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg (by linarith)
        fun _ _ => Real.sqrt_nonneg _)).mp hdist_le
    have hcs : (∫ t in (t₁ - h)..t₂, Real.sqrt (g t)) ^ 2 ≤
        (t₂ - t₁ + h) * ∫ t in (t₁ - h)..t₂, g t := by
      have hquad : ∀ s : ℝ, 0 ≤ ∫ t in (t₁ - h)..t₂, (Real.sqrt (g t) - s) ^ 2 := fun s =>
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      let a_q : ℝ := t₂ - t₁ + h
      let b_q : ℝ := ∫ t in (t₁ - h)..t₂, Real.sqrt (g t)
      let c_q : ℝ := ∫ t in (t₁ - h)..t₂, g t
      have hexp : ∀ s : ℝ, ∫ t in (t₁ - h)..t₂, (Real.sqrt (g t) - s) ^ 2 =
          c_q - 2 * s * b_q + a_q * s ^ 2 := by
        intro s
        have hrew : (fun t => (Real.sqrt (g t) - s) ^ 2) =
            fun t => g t - (2 * s) * Real.sqrt (g t) + s ^ 2 := by
          funext t
          have hsq : Real.sqrt (g t) ^ 2 = g t := Real.sq_sqrt (gBilin_nonneg x₀ (A t) (deriv A t))
          nlinarith
        rw [hrew, intervalIntegral.integral_add
          ((hg_cont.intervalIntegrable _ _).sub ((hrt_cont.intervalIntegrable _ _).const_mul _))
          intervalIntegrable_const,
          intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
            ((hrt_cont.intervalIntegrable _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [a_q, b_q, c_q]
        ring
      have hmin := hquad (b_q / a_q)
      rw [hexp] at hmin
      have ha_pos : 0 < a_q := by dsimp [a_q]; linarith
      have hsimp : c_q - 2 * (b_q / a_q) * b_q + a_q * (b_q / a_q) ^ 2 =
          (a_q * c_q - b_q ^ 2) / a_q := by field_simp [ha_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hsq_le : (t₂ - t₁) ^ 2 ≤ (∫ t in (t₁ - h)..t₂, Real.sqrt (g t)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlen_real 2
    have hres := hsq_le.trans hcs
    simpa only [g, A, hderiv_eq] using hres
  have htail_lim : Tendsto (fun h : ℝ =>
      ∫ t in (t₁ - h)..t₁, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hbound_tail : ∀ h : ℝ, 0 < h →
        |∫ t in (t₁ - h)..t₁, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))| ≤ (M_g * Kd ^ 2) * h := by
      intro h hh
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_g * Kd ^ 2)
        (f := fun t => gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)))
        (a := t₁ - h) (b := t₁) fun t _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gBilin_nonneg _ _ _)]
          calc gBilin x₀ _ _ _ ≤ M_g * ‖h⁻¹ • (d (t + h) - d t)‖ ^ 2 := hMg _ (hA_mem h hh t) _
            _ ≤ M_g * (Kd : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hV_norm h hh t) 2) hMg_pos.le
      simpa [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hh] using hb
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h ∧ (M_g * Kd ^ 2) * h < ε := by
      have ht : Tendsto (fun h : ℝ => (M_g * (Kd : ℝ) ^ 2) * h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).const_mul
          (M_g * (Kd : ℝ) ^ 2)
      exact Filter.inter_mem self_mem_nhdsWithin (ht.eventually (gt_mem_nhds hε))
    filter_upwards [hsmall] with h ⟨hh, hlt⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hbound_tail h hh) hlt
  have hmain_lim : Tendsto (fun h : ℝ =>
      ∫ t in t₁..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))) := by
    simp only [intervalIntegral.integral_of_le ht12.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M_g * (Kd : ℝ) ^ 2)
      ?_ ?_ (integrableOn_const (hs := by simp [Real.volume_Ioc])) ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact (hcont_G h hh).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (gBilin_nonneg _ _ _)]
      calc gBilin x₀ _ _ _ ≤ M_g * ‖h⁻¹ • (d (t + h) - d t)‖ ^ 2 := hMg _ (hA_mem h hh t) _
        _ ≤ M_g * (Kd : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hV_norm h hh t) 2) hMg_pos.le
    · filter_upwards [ae_restrict_of_ae hd_lip.ae_differentiableAt] with t hdt
      have hA_lim : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in t..(t + h), d s) (𝓝[>] (0 : ℝ)) (𝓝 (d t)) := by
        have hder := intervalIntegral.integral_hasDerivAt_right (hd_lip.continuous.intervalIntegrable t t)
          (hd_lip.continuous.stronglyMeasurableAtFilter _ _) hd_lip.continuous.continuousAt
        simpa [intervalIntegral.integral_same, sub_zero] using hder.tendsto_slope_zero_right
      have hV_lim : Tendsto (fun h : ℝ => h⁻¹ • (d (t + h) - d t)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv d t)) := by
        simpa [slope, vsub_eq_sub] using hdt.hasDerivAt.tendsto_slope_zero_right
      have hpair_cont : ContinuousAt (fun p : Space m × Space m => gBilin x₀ p.1 p.2 p.2) (d t, deriv d t) :=
        (gBilin_continuousOn_pair x₀).continuousAt
          (((isOpen_extChartAt_target x₀).prod isOpen_univ).mem_nhds ⟨hsub_34 (hd_in t), mem_univ _⟩)
      have hcomp := hpair_cont.tendsto.comp (hA_lim.prodMk_nhds hV_lim)
      exact hcomp
  have htot_lim : Tendsto (fun h : ℝ =>
      (t₂ - t₁ + h) * (∫ t in (t₁ - h)..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
        (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((t₂ - t₁) * ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))) := by
    have hmul_lim : Tendsto (fun h : ℝ => t₂ - t₁ + h) (𝓝[>] (0 : ℝ)) (𝓝 (t₂ - t₁)) := by
      simpa using tendsto_const_nhds.add ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    have hsum_lim : Tendsto (fun h : ℝ =>
        (∫ t in (t₁ - h)..t₁, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))) +
        (∫ t in t₁..t₂, gBilin x₀ (h⁻¹ • ∫ s in t..(t + h), d s)
          (h⁻¹ • (d (t + h) - d t)) (h⁻¹ • (d (t + h) - d t))))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))) := by
      simpa using htail_lim.add hmain_lim
    refine (hmul_lim.mul hsum_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    congr 1
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcont_G h hh).intervalIntegrable _ _) ((hcont_G h hh).intervalIntegrable _ _)
  have hfinal := ge_of_tendsto htot_lim (by
    filter_upwards [self_mem_nhdsWithin] with h hh using hstep_h h hh)
  have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht12
  nlinarith

omit instM instSRB instRM in
private lemma gMat_entry_le {x₀ : M} {y : Space m} {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg : ∀ v : Space m, gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2) (i j : Fin m) :
    |gMat x₀ y i j| ≤ M_g := by
  have hcs : |gBilin x₀ y (eb i) (eb j)| ≤
      Real.sqrt (gBilin x₀ y (eb i) (eb i)) * Real.sqrt (gBilin x₀ y (eb j) (eb j)) := by
    simp only [gBilin, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  have hi := hMg (eb i)
  have hj := hMg (eb j)
  have heb_norm : ∀ k : Fin m, ‖eb (m := m) k‖ = 1 := fun k => by simp [eb]
  rw [heb_norm i, one_pow, mul_one] at hi
  rw [heb_norm j, one_pow, mul_one] at hj
  calc |gMat x₀ y i j| ≤ Real.sqrt M_g * Real.sqrt M_g :=
        hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hi) (Real.sqrt_le_sqrt hj)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = M_g := Real.mul_self_sqrt hMg_pos.le

omit instRM in
private lemma first_variation_local {x₀ : M} {r : ℝ} (hr_pos : 0 < r)
    (hcb_tgt : closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂)
    {c : ℝ → Space m} {K_ch : ℝ≥0}
    (hc_ball : ∀ t, c t ∈ ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (r / 2))
    (hc_lip : LipschitzWith K_ch c)
    (hc_diff_ae : ∀ᵐ t : ℝ, DifferentiableAt ℝ c t)
    (hc_deriv_bdd : ∀ t, ‖deriv c t‖ ≤ K_ch)
    (hunit_speed : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), gBilin x₀ (c t) (deriv c t) (deriv c t) = 1)
    {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg : ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4), ∀ v : Space m,
      gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2)
    {M_dg : ℝ} (hMdg_pos : 0 < M_dg)
    (hMdg : ∀ (k i j : Fin m), ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4),
      |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ M_dg)
    (henergy_min : ∀ (d : ℝ → Space m) (Kd : ℝ≥0), LipschitzWith Kd d →
      (∀ t, t ≤ t₁ → d t = c t₁) → (∀ t, t₂ ≤ t → d t = c t₂) →
      (∀ t, d t ∈ closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (3 * r / 4)) →
      t₂ - t₁ ≤ ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t))
    (hc_le : ∀ t, t ≤ t₁ → c t = c t₁) (hc_ge : ∀ t, t₂ ≤ t → c t = c t₂)
    (hderiv_c_meas : ∀ j : Fin m, AEStronglyMeasurable (fun t : ℝ => deriv c t j) (volume.restrict (Icc t₁ t₂)))
    (hr_meas : ∀ k : Fin m, AEStronglyMeasurable (fun t : ℝ =>
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j)
      (volume.restrict (Icc t₁ t₂)))
    (k : Fin m) (ψ : ℝ → ℝ) (Kψ : ℝ≥0) (hψ_lip : LipschitzWith Kψ ψ)
    (hψ_le : ∀ t, t ≤ t₁ → ψ t = 0) (hψ_ge : ∀ t, t₂ ≤ t → ψ t = 0) :
    ∫ t in t₁..t₂, ((∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j) * deriv ψ t +
      ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j) * ψ t) = 0 := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  have hsub_34 : closedBall u₀ (3 * r / 4) ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_tgt
  let qFun (t : ℝ) : ℝ := ∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j
  let rFun (t : ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j
  let Mψ : ℝ := Kψ * (t₂ - t₁) + 1
  have hψ_bdd : ∀ t : ℝ, |ψ t| ≤ Mψ := fun t => by
    by_cases h1 : t ≤ t₁
    · rw [hψ_le t h1, abs_zero]; dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
    · by_cases h2 : t₂ ≤ t
      · rw [hψ_ge t h2, abs_zero]; dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
      · have hd := hψ_lip.dist_le_mul t t₁
        rw [hψ_le t₁ le_rfl, Real.dist_eq, sub_zero, Real.dist_eq,
          abs_of_nonneg (show 0 ≤ t - t₁ by linarith)] at hd
        have hle : t - t₁ ≤ t₂ - t₁ := by linarith
        dsimp [Mψ]
        nlinarith [Kψ.coe_nonneg]
  let ε₀ : ℝ := r / (4 * Mψ)
  have hε₀_pos : 0 < ε₀ := by
    have hMψ_pos : 0 < Mψ := by dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
    dsimp [ε₀]; positivity
  let d_eps (ε : ℝ) (t : ℝ) : Space m := c t + (ε * ψ t) • eb k
  have hd_in : ∀ ε ∈ ball (0 : ℝ) ε₀, ∀ t : ℝ, d_eps ε t ∈ closedBall u₀ (3 * r / 4) := by
    intro ε hε t
    rw [mem_ball, Real.dist_eq, sub_zero] at hε
    rw [mem_closedBall, dist_eq_norm]
    have h1 : d_eps ε t - u₀ = (c t - u₀) + (ε * ψ t) • eb k := by simp [d_eps]; abel
    rw [h1]
    have hct : ‖c t - u₀‖ < r / 2 := by simpa only [u₀, mem_ball, dist_eq_norm] using hc_ball t
    have heb1 : ‖eb (m := m) k‖ = 1 := by simp [eb]
    have h2 : ‖(ε * ψ t) • eb k‖ ≤ r / 4 := by
      rw [norm_smul, heb1, mul_one, Real.norm_eq_abs, abs_mul]
      have hMψ_pos : 0 < Mψ := by dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
      calc |ε| * |ψ t| ≤ ε₀ * Mψ := mul_le_mul hε.le (hψ_bdd t) (abs_nonneg _) hε₀_pos.le
        _ = r / 4 := by dsimp [ε₀]; field_simp [hMψ_pos.ne']
    calc ‖(c t - u₀) + (ε * ψ t) • eb k‖ ≤ ‖c t - u₀‖ + ‖(ε * ψ t) • eb k‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 4 := by linarith
      _ = 3 * r / 4 := by ring
  let F (ε : ℝ) (t : ℝ) : ℝ :=
    ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
      (deriv c t i + ε * deriv ψ t * (eb k i)) * (deriv c t j + ε * deriv ψ t * (eb k j))
  let F' (ε : ℝ) (t : ℝ) : ℝ :=
    (∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
        (deriv c t i + ε * deriv ψ t * (eb k i)) * (deriv c t j + ε * deriv ψ t * (eb k j))) +
    (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
      (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * (eb k j))) +
    (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
      (deriv c t i + ε * deriv ψ t * (eb k i)) * (deriv ψ t * eb k j))
  have hdiff_F : ∀ t ∈ Icc t₁ t₂, ∀ ε ∈ ball (0 : ℝ) ε₀, HasDerivAt (fun s => F s t) (F' ε t) ε := by
    intro t _ ε hε
    have hde_deriv : HasDerivAt (fun s => d_eps s t) (ψ t • eb k) ε := by
      have h1 : HasDerivAt (fun s => s * ψ t) (ψ t) ε := by
        simpa using (hasDerivAt_id ε).mul_const (ψ t)
      simpa [d_eps] using (h1.smul_const (eb k)).const_add (c t)
    have hterm : ∀ i j : Fin m, HasDerivAt
        (fun s => gMat x₀ (d_eps s t) i j *
          (deriv c t i + s * deriv ψ t * eb k i) * (deriv c t j + s * deriv ψ t * eb k j))
        (fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
            (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j) +
          gMat x₀ (d_eps ε t) i j * (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j) +
          gMat x₀ (d_eps ε t) i j * (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j)) ε := by
      intro i j
      have hg_diff : DifferentiableAt ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) :=
        ((contDiffOn_gMat_entry x₀ i j).differentiableOn (by simp) _
          (hsub_34 (hd_in ε hε t))).differentiableAt
          ((isOpen_extChartAt_target x₀).mem_nhds (hsub_34 (hd_in ε hε t)))
      have hg_d : HasDerivAt (fun s => gMat x₀ (d_eps s t) i j)
          (fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k)) ε := by
        simpa [Function.comp_def] using hg_diff.hasFDerivAt.comp_hasDerivAt ε hde_deriv
      have hv1 : HasDerivAt (fun s => deriv c t i + s * deriv ψ t * eb k i) (deriv ψ t * eb k i) ε := by
        have := ((hasDerivAt_id ε).mul_const (deriv ψ t)).mul_const (eb k i) |>.const_add (deriv c t i)
        simpa using this
      have hv2 : HasDerivAt (fun s => deriv c t j + s * deriv ψ t * eb k j) (deriv ψ t * eb k j) ε := by
        have := ((hasDerivAt_id ε).mul_const (deriv ψ t)).mul_const (eb k j) |>.const_add (deriv c t j)
        simpa using this
      exact ((hg_d.mul hv1).mul hv2).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hterm i j
    exact hsum.congr_deriv (by dsimp only [F']; simp only [Finset.sum_add_distrib])
  have hψ_deriv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ Kψ := fun t => by
    by_cases hd : DifferentiableAt ℝ ψ t
    · simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hψ_lip
    · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact Kψ.coe_nonneg
  have hF'_bound : ∃ C_bd : ℝ, ∀ t ∈ Icc t₁ t₂, ∀ ε ∈ ball (0 : ℝ) ε₀, ‖F' ε t‖ ≤ C_bd := by
    let V : ℝ := (K_ch : ℝ) + ε₀ * (Kψ : ℝ) + 1
    let C_bd : ℝ := (m : ℝ) ^ 2 * (M_dg * Mψ * V ^ 2 + 2 * M_g * (Kψ : ℝ) * V) + 1
    refine ⟨C_bd, fun t _ ε hε => ?_⟩
    have hε_lt : |ε| < ε₀ := by simpa [mem_ball, Real.dist_eq] using hε
    have hdv : ∀ i : Fin m, |deriv c t i + ε * deriv ψ t * eb k i| ≤ V := fun i => by
      have h1 : |deriv c t i| ≤ K_ch := by
        have := PiLp.norm_apply_le (deriv c t) i
        simpa [Real.norm_eq_abs] using this.trans (hc_deriv_bdd t)
      have h2 : |eb (m := m) k i| ≤ 1 := by
        have := PiLp.norm_apply_le (eb (m := m) k) i
        simpa [Real.norm_eq_abs, eb] using this
      calc |deriv c t i + ε * deriv ψ t * eb k i|
          ≤ |deriv c t i| + |ε| * |deriv ψ t| * |eb k i| := by
            simpa [abs_mul] using abs_add_le (deriv c t i) (ε * deriv ψ t * eb k i)
        _ ≤ K_ch + ε₀ * Kψ * 1 := by gcongr; exact hψ_deriv_bdd t
        _ ≤ V := by dsimp [V]; linarith
    have hmat_entry : ∀ i j : Fin m, |gMat x₀ (d_eps ε t) i j| ≤ M_g := fun i j =>
      gMat_entry_le hMg_pos (hMg (d_eps ε t) (hd_in ε hε t)) i j
    have hV0 : 0 ≤ V := by dsimp [V]; positivity
    have hMψ0 : 0 ≤ Mψ := by dsimp [Mψ]; have := sub_nonneg.mpr ht12.le; positivity
    rw [Real.norm_eq_abs]
    dsimp only [F']
    have hS1 : |∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
          (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| ≤
        (m : ℝ) ^ 2 * (M_dg * Mψ * V ^ 2) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
              (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_dg * Mψ * V ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [map_smul, smul_eq_mul, abs_mul, abs_mul, abs_mul]
            have hd1 := hMdg k i j (d_eps ε t) (hd_in ε hε t)
            calc |ψ t| * |fderiv ℝ (fun z => gMat x₀ z i j) (d_eps ε t) (eb k)| *
                  |deriv c t i + ε * deriv ψ t * eb k i| * |deriv c t j + ε * deriv ψ t * eb k j|
                ≤ Mψ * M_dg * V * V := by gcongr; exact hψ_bdd t; exact hdv i; exact hdv j
              _ = M_dg * Mψ * V ^ 2 := by ring
        _ = (m : ℝ) ^ 2 * (M_dg * Mψ * V ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hS2 : |∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| ≤
        (m : ℝ) ^ 2 * (M_g * Kψ * V) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |gMat x₀ (d_eps ε t) i j * (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_g * Kψ * V) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have h2 : |eb (m := m) k i| ≤ 1 := by
              have := PiLp.norm_apply_le (eb (m := m) k) i
              simpa [Real.norm_eq_abs, eb] using this
            calc |gMat x₀ (d_eps ε t) i j| * (|deriv ψ t| * |eb k i|) * |deriv c t j + ε * deriv ψ t * eb k j|
                ≤ M_g * (Kψ * 1) * V := by gcongr; exact hmat_entry i j; exact hψ_deriv_bdd t; exact hdv j
              _ = M_g * Kψ * V := by ring
        _ = (m : ℝ) ^ 2 * (M_g * Kψ * V) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hS3 : |∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j)| ≤
        (m : ℝ) ^ 2 * (M_g * Kψ * V) := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |gMat x₀ (d_eps ε t) i j * (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_g * Kψ * V) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have h2 : |eb (m := m) k j| ≤ 1 := by
              have := PiLp.norm_apply_le (eb (m := m) k) j
              simpa [Real.norm_eq_abs, eb] using this
            calc |gMat x₀ (d_eps ε t) i j| * |deriv c t i + ε * deriv ψ t * eb k i| * (|deriv ψ t| * |eb k j|)
                ≤ M_g * V * (Kψ * 1) := by gcongr; exact hmat_entry i j; exact hdv i; exact hψ_deriv_bdd t
              _ = M_g * Kψ * V := by ring
        _ = (m : ℝ) ^ 2 * (M_g * Kψ * V) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have htri := (abs_add_le
      ((∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (d_eps ε t) (ψ t • eb k) *
          (deriv c t i + ε * deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)) +
       (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv ψ t * eb k i) * (deriv c t j + ε * deriv ψ t * eb k j)))
      (∑ i : Fin m, ∑ j : Fin m, gMat x₀ (d_eps ε t) i j *
        (deriv c t i + ε * deriv ψ t * eb k i) * (deriv ψ t * eb k j))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [C_bd]
    linarith [htri, hS1, hS2, hS3]
  obtain ⟨C_bd, hC_bd⟩ := hF'_bound
  have hF_meas : ∀ ε ∈ ball (0 : ℝ) ε₀, AEStronglyMeasurable (F ε) (volume.restrict (Icc t₁ t₂)) := by
    intro ε hε
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    have hcont_g : Continuous (fun t => gMat x₀ (d_eps ε t) i j) := by
      have hde_cont : Continuous (d_eps ε) :=
        hc_lip.continuous.add ((continuous_const.mul hψ_lip.continuous).smul continuous_const)
      exact continuousOn_univ.mp
        ((contDiffOn_gMat_entry x₀ i j).continuousOn.comp hde_cont.continuousOn
          fun t _ => hsub_34 (hd_in ε hε t))
    have hψ_dm : AEStronglyMeasurable (fun t => deriv ψ t) (volume.restrict (Icc t₁ t₂)) :=
      (measurable_deriv ψ).aestronglyMeasurable
    exact (hcont_g.aestronglyMeasurable.mul
      ((hderiv_c_meas i).add ((hψ_dm.const_mul ε).mul_const _))).mul
      ((hderiv_c_meas j).add ((hψ_dm.const_mul ε).mul_const _))
  have hF0_int : Integrable (F 0) (volume.restrict (Icc t₁ t₂)) := by
    refine Integrable.mono'
      (integrableOn_const (C := M_g * (K_ch : ℝ) ^ 2) (hs := by simp [Real.volume_Icc]))
      (hF_meas 0 (mem_ball_self hε₀_pos))
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => ?_)
    have heq : F 0 t = gBilin x₀ (c t) (deriv c t) (deriv c t) := by
      simp only [F, d_eps, zero_mul, zero_smul, add_zero, gBilin_eq_sum]
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (gBilin_nonneg _ _ _)]
    exact (hMg (c t) (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))) (deriv c t)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc_deriv_bdd t) 2) hMg_pos.le)
  have hF'0_eq : ∀ t, F' 0 t = 2 * (qFun t * deriv ψ t + rFun t * ψ t) := by
    intro t
    dsimp only [F', qFun, rFun, d_eps]
    simp only [zero_mul, zero_smul, add_zero, map_smul, smul_eq_mul]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (c t) i j * (deriv ψ t * eb k i) * deriv c t j =
        (∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j) * deriv ψ t := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [eb, PiLp.single_apply, ↓reduceIte]; ring
      · intro i _ hik
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [eb, hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have h2 : ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (c t) i j * deriv c t i * (deriv ψ t * eb k j) =
        (∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j) * deriv ψ t := by
      rw [Finset.sum_comm, Finset.sum_eq_single k]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : gMat x₀ (c t) i k = gMat x₀ (c t) k i := gBilin_symm x₀ (c t) (eb i) (eb k)
        simp only [eb, PiLp.single_apply, ↓reduceIte, hsym]; ring
      · intro j _ hjk
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [eb, hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have h3 : ∑ i : Fin m, ∑ j : Fin m,
        ψ t * fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j =
        (∑ i : Fin m, ∑ j : Fin m,
          fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j) * ψ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]
    ring
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Icc t₁ t₂)) := by
    rw [show F' 0 = fun t => 2 * (qFun t * deriv ψ t + rFun t * ψ t) from funext hF'0_eq]
    have hq_meas : AEStronglyMeasurable qFun (volume.restrict (Icc t₁ t₂)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      have hcont : Continuous (fun t => gMat x₀ (c t) k j) :=
        continuousOn_univ.mp ((contDiffOn_gMat_entry x₀ k j).continuousOn.comp
          hc_lip.continuous.continuousOn fun t _ =>
            hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))))
      exact hcont.aestronglyMeasurable.mul (hderiv_c_meas j)
    exact ((hq_meas.mul (measurable_deriv ψ).aestronglyMeasurable).add
      ((hr_meas k).mul hψ_lip.continuous.aestronglyMeasurable)).const_mul 2
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc t₁ t₂))
    (ball_mem_nhds (0 : ℝ) hε₀_pos)
    (Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) hε₀_pos) hF_meas)
    hF0_int hF'0_meas
    (ae_restrict_of_forall_mem measurableSet_Icc hC_bd)
    (integrableOn_const (hs := by simp [Real.volume_Icc]))
    (ae_restrict_of_forall_mem measurableSet_Icc hdiff_F)
  have hmin : IsLocalMin (fun ε => ∫ t in Icc t₁ t₂, F ε t) 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [ball_mem_nhds (0 : ℝ) hε₀_pos] with ε hε
    have hF0_val : ∫ t in Icc t₁ t₂, F 0 t = t₂ - t₁ := by
      have hcongr : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), F 0 t = 1 := by
        filter_upwards [hunit_speed] with t ht
        simpa [F, d_eps, gBilin_eq_sum] using ht
      rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const, Measure.real_def,
        Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht12.le),
        smul_eq_mul, mul_one]
    have hd_lip_eps : LipschitzWith (K_ch + Real.nnabs ε * Kψ) (d_eps ε) := by
      have h1 : LipschitzWith (Real.nnabs ε * Kψ) (fun t => (ε * ψ t) • eb k) := by
        refine LipschitzWith.of_dist_le_mul fun s t => ?_
        rw [dist_eq_norm, ← sub_smul, norm_smul, show ‖eb (m := m) k‖ = 1 by simp [eb], mul_one,
          Real.norm_eq_abs, ← mul_sub, abs_mul, Real.dist_eq]
        have hd := hψ_lip.dist_le_mul s t
        rw [Real.dist_eq, Real.dist_eq] at hd
        simpa [NNReal.coe_mul, Real.coe_nnabs, mul_assoc] using
          mul_le_mul_of_nonneg_left hd (abs_nonneg ε)
      exact hc_lip.add h1
    have hFeps_eq : ∫ t in Icc t₁ t₂, F ε t =
        ∫ t in t₁..t₂, gBilin x₀ (d_eps ε t) (deriv (d_eps ε) t) (deriv (d_eps ε) t) := by
      rw [intervalIntegral.integral_of_le ht12.le, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hc_diff_ae, ae_restrict_of_ae hψ_lip.ae_differentiableAt]
        with t hct hψt
      have hder : deriv (d_eps ε) t = deriv c t + (ε * deriv ψ t) • eb k := by
        have h1 : HasDerivAt (fun s => ε * ψ s) (ε * deriv ψ t) t :=
          hψt.hasDerivAt.const_mul ε
        exact (hct.hasDerivAt.add (h1.smul_const (eb k))).deriv
      rw [hder, gBilin_eq_sum]
      dsimp only [F]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hF0_val, hFeps_eq]
    exact henergy_min (d_eps ε) _ hd_lip_eps
      (fun t ht => by simp [d_eps, hψ_le t ht, hc_le t ht])
      (fun t ht => by simp [d_eps, hψ_ge t ht, hc_ge t ht])
      (hd_in ε hε)
  have hzero_der := hmin.hasDerivAt_eq_zero hparam.2
  simp_rw [hF'0_eq] at hzero_der
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le ht12.le] at hzero_der
  linarith

private lemma minimizing_curve_hamiltonian {x₀ : M} {r : ℝ} (hr_pos : 0 < r)
    (hcb_tgt : closedBall (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {K_ch : ℝ≥0}
    (hlip_ch : LipschitzOnWith K_ch (extChartAt 𝓘(ℝ, Space m) x₀)
      ((extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) r))
    {t₁ t₂ : ℝ} (ht12 : t₁ < t₂) {γ : ℝ → M}
    (hγ_iso : ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, dist (γ s) (γ t) = |s - t|)
    (hγ_in : ∀ t ∈ Icc t₁ t₂, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm ''
      ball (extChartAt 𝓘(ℝ, Space m) x₀ x₀) (r / 2)) :
    ∃ p : ℝ → Space m, ContinuousOn p (Icc t₁ t₂) ∧
      (∀ t ∈ Icc t₁ t₂, ∀ k : Fin m,
        p t k = ∑ j : Fin m, gMat x₀ (extChartAt 𝓘(ℝ, Space m) x₀ (γ t)) k j *
          (derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) x₀ (γ s)) (Icc t₁ t₂) t) j) ∧
      (∀ t ∈ Ico t₁ t₂,
        HasDerivWithinAt (fun s => (extChartAt 𝓘(ℝ, Space m) x₀ (γ s), p s))
          (hamVF x₀ (extChartAt 𝓘(ℝ, Space m) x₀ (γ t), p t)) (Ici t) t) ∧
      (∀ t ∈ Icc t₁ t₂,
        HasDerivWithinAt (fun s => extChartAt 𝓘(ℝ, Space m) x₀ (γ s))
          ((hamVF x₀ (extChartAt 𝓘(ℝ, Space m) x₀ (γ t), p t)).1) (Icc t₁ t₂) t) := by
  let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
  let cl : ℝ → ℝ := fun t => max t₁ (min t₂ t)
  have hcl_mem : ∀ t : ℝ, cl t ∈ Icc t₁ t₂ := fun t => ⟨le_max_left _ _, max_le ht12.le (min_le_left _ _)⟩
  have hcl_eq : ∀ t ∈ Icc t₁ t₂, cl t = t := fun t ht => by simp [cl, min_eq_right ht.2, max_eq_right ht.1]
  have hcl_le : ∀ t, t ≤ t₁ → cl t = t₁ := fun t ht => by
    simp [cl, min_eq_right (ht.trans ht12.le), max_eq_left ht]
  have hcl_ge : ∀ t, t₂ ≤ t → cl t = t₂ := fun t ht => by
    simp [cl, min_eq_left ht, max_eq_right ht12.le]
  let c : ℝ → Space m := fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ (cl t))
  have hc_ball : ∀ t : ℝ, c t ∈ ball u₀ (r / 2) := fun t => by
    obtain ⟨w, hw, hweq⟩ := hγ_in (cl t) (hcl_mem t)
    have hwtgt : w ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
      hcb_tgt (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    dsimp only [c]
    rw [← hweq, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hwtgt]
    exact hw
  have hc_symm : ∀ t : ℝ, (extChartAt 𝓘(ℝ, Space m) x₀).symm (c t) = γ (cl t) := fun t => by
    obtain ⟨w, hw, hweq⟩ := hγ_in (cl t) (hcl_mem t)
    have hwtgt : w ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
      hcb_tgt (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    dsimp only [c]
    rw [← hweq, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hwtgt]
  have hc_lip : LipschitzWith K_ch c := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have hms : γ (cl s) ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u₀ r :=
      image_mono (ball_subset_ball (by linarith)) (hγ_in (cl s) (hcl_mem s))
    have hmt : γ (cl t) ∈ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' ball u₀ r :=
      image_mono (ball_subset_ball (by linarith)) (hγ_in (cl t) (hcl_mem t))
    calc dist (c s) (c t) ≤ K_ch * dist (γ (cl s)) (γ (cl t)) := hlip_ch.dist_le_mul _ hms _ hmt
      _ = K_ch * |cl s - cl t| := by rw [hγ_iso _ (hcl_mem s) _ (hcl_mem t)]
      _ ≤ K_ch * |s - t| := by
        have h1 := (lipschitz_clamp t₁ t₂).dist_le_mul s t
        simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        exact mul_le_mul_of_nonneg_left h1 K_ch.coe_nonneg
  have hc_diff_ae : ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ c t := hc_lip.ae_differentiableAt
  have hc_deriv_bdd : ∀ t : ℝ, ‖deriv c t‖ ≤ K_ch := fun t => by
    by_cases hd : DifferentiableAt ℝ c t
    · exact norm_deriv_le_of_lipschitz hc_lip
    · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]; exact K_ch.coe_nonneg
  -- Step 1: gBilin x₀ (c t) (deriv c t) (deriv c t) = 1 for a.e. t ∈ Icc t₁ t₂
  have hunit_speed : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)),
      gBilin x₀ (c t) (deriv c t) (deriv c t) = 1 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae hc_diff_ae, self_mem_ae_restrict measurableSet_Ioo] with t hd ht
    have hct_tgt : c t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
      hcb_tgt (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))
    suffices hrt : Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) = 1 by
      have hsq := congrArg (fun z : ℝ => z ^ 2) hrt
      simpa [Real.sq_sqrt (gBilin_nonneg x₀ (c t) (deriv c t))] using hsq
    have hnear : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (1 - ε) * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) ≤ 1 ∧
        1 ≤ (1 + ε) * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) := by
      intro ε hε hε1
      obtain ⟨δ, hδ_pos, _, hcmp⟩ := local_metric_comparison hct_tgt hε hε1
      have hslope := hd.hasDerivAt.tendsto_slope_zero_right
      have hcont_g : Continuous (fun w : Space m => Real.sqrt (gBilin x₀ (c t) w w)) := by
        have h1 : Continuous (fun w : Space m => gBilin x₀ (c t) w w) := by
          have heq : (fun w : Space m => gBilin x₀ (c t) w w) =
              fun w => ∑ i : Fin m, ∑ j : Fin m, gMat x₀ (c t) i j * w i * w j := by
            funext w; exact gBilin_eq_sum x₀ (c t) w w
          rw [heq]
          refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul
            (EuclideanSpace.proj j).continuous
        exact Real.continuous_sqrt.comp h1
      have hlim_g : Tendsto (fun h : ℝ => Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)))) :=
        (hcont_g.tendsto _).comp (by simpa [slope, vsub_eq_sub] using hslope)
      have hev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
          0 < h ∧ t + h < t₂ ∧ c (t + h) ∈ ball (c t) δ := by
        have h1 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), t + h < t₂ :=
          nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (by simpa using ht.2)))
        have h2 : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), c (t + h) ∈ ball (c t) δ :=
          nhdsWithin_le_nhds ((hc_lip.continuous.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
            (by simpa using ball_mem_nhds (c t) hδ_pos))
        exact Filter.inter_mem self_mem_nhdsWithin (h1.and h2)
      have hbounds : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
          (1 - ε) * Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))) ≤ 1 ∧
          1 ≤ (1 + ε) * Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))) := by
        filter_upwards [hev] with h ⟨hh0, hth, hcb⟩
        have hmet := hcmp (c t) (mem_ball_self hδ_pos) (c (t + h)) hcb
        rw [hc_symm t, hc_symm (t + h), hcl_eq t ⟨ht.1.le, ht.2.le⟩,
          hcl_eq (t + h) ⟨by linarith [ht.1], hth.le⟩,
          hγ_iso t ⟨ht.1.le, ht.2.le⟩ (t + h) ⟨by linarith [ht.1], hth.le⟩] at hmet
        have habs : |t - (t + h)| = h := by
          rw [show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh0]
        rw [habs] at hmet
        have hsc : Real.sqrt (gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t))) =
            h⁻¹ * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t)) := by
          have hs : gBilin x₀ (c t) (h⁻¹ • (c (t + h) - c t)) (h⁻¹ • (c (t + h) - c t)) =
              (h⁻¹) ^ 2 * gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t) := by
            simp only [gBilin, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
          rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hh0.le)]
        rw [hsc]
        constructor
        · calc (1 - ε) * (h⁻¹ * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t)))
              = h⁻¹ * ((1 - ε) * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t))) := by ring
            _ ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hmet.1 (inv_nonneg.mpr hh0.le)
            _ = 1 := inv_mul_cancel₀ hh0.ne'
        · calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh0.ne').symm
            _ ≤ h⁻¹ * ((1 + ε) * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t))) :=
              mul_le_mul_of_nonneg_left hmet.2 (inv_nonneg.mpr hh0.le)
            _ = (1 + ε) * (h⁻¹ * Real.sqrt (gBilin x₀ (c t) (c (t + h) - c t) (c (t + h) - c t))) := by ring
      exact ⟨le_of_tendsto (hlim_g.const_mul (1 - ε)) (hbounds.mono fun _ h => h.1),
        ge_of_tendsto (hlim_g.const_mul (1 + ε)) (hbounds.mono fun _ h => h.2)⟩
    have hle1 : Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) ≤ 1 := by
      by_contra! hgt
      let ε := min (1 / 2) ((Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) - 1) /
        (2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := (hnear ε hε_pos hε1).1
      have hε_le : ε ≤ (Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) - 1) /
          (2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) := min_le_right _ _
      have hden : 0 < 2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) := by linarith
      have hmul : ε * (2 * Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) ≤
          Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) - 1 := (le_div_iff₀ hden).mp hε_le
      nlinarith
    have hge1 : 1 ≤ Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t)) := by
      by_contra! hlt
      let ε := min (1 / 2) ((1 - Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h := (hnear ε hε_pos hε1).2
      have hε_le : ε ≤ (1 - Real.sqrt (gBilin x₀ (c t) (deriv c t) (deriv c t))) / 2 := min_le_right _ _
      nlinarith [Real.sqrt_nonneg (gBilin x₀ (c t) (deriv c t) (deriv c t))]
    exact le_antisymm hle1 hge1
  -- Step 2: Uniform bound on gMat entries on closedBall u₀ (3*r/4)
  have hcomp_34 : IsCompact (closedBall u₀ (3 * r / 4)) := isCompact_closedBall _ _
  have hsub_34 : closedBall u₀ (3 * r / 4) ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_tgt
  have hmat_bdd : ∃ M_g > (0 : ℝ), ∀ y ∈ closedBall u₀ (3 * r / 4), ∀ v : Space m,
      gBilin x₀ y v v ≤ M_g * ‖v‖ ^ 2 := by
    have h1 : ∀ i j : Fin m, ∃ B : ℝ, ∀ y ∈ closedBall u₀ (3 * r / 4), |gMat x₀ y i j| ≤ B := fun i j => by
      have hcont : ContinuousOn (fun y : Space m => |gMat x₀ y i j|) (closedBall u₀ (3 * r / 4)) :=
        continuous_abs.comp_continuousOn ((contDiffOn_gMat_entry x₀ i j).continuousOn.mono hsub_34)
      obtain ⟨B, hB⟩ := hcomp_34.exists_bound_of_continuousOn hcont
      exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs, abs_abs] using hB y hy⟩
    choose B hB using h1
    let M_g : ℝ := (∑ i : Fin m, ∑ j : Fin m, |B i j|) + 1
    refine ⟨M_g, by dsimp [M_g]; positivity, fun y hy v => ?_⟩
    rw [gBilin_eq_sum]
    calc ∑ i : Fin m, ∑ j : Fin m, gMat x₀ y i j * v i * v j
        ≤ ∑ i : Fin m, ∑ j : Fin m, |gMat x₀ y i j * v i * v j| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |B i j| * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          have hbij : |gMat x₀ y i j| ≤ |B i j| := (hB i j y hy).trans (le_abs_self _)
          calc |gMat x₀ y i j| * |v i| * |v j| ≤ |B i j| * ‖v‖ * ‖v‖ := by gcongr
            _ = |B i j| * ‖v‖ ^ 2 := by ring
      _ = (∑ i : Fin m, ∑ j : Fin m, |B i j|) * ‖v‖ ^ 2 := by
          simp_rw [← Finset.sum_mul]
      _ ≤ M_g * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [M_g]; linarith) (sq_nonneg _)
  obtain ⟨M_g, hMg_pos, hMg⟩ := hmat_bdd
  -- Step 3: Energy minimality for Lipschitz perturbations c_ε = c + ε • (ψ • eb k) via Steklov average
  have hdist_val : dist (γ t₁) (γ t₂) = t₂ - t₁ := by
    rw [hγ_iso t₁ ⟨le_rfl, ht12.le⟩ t₂ ⟨ht12.le, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht12.le)]
  have henergy_min : ∀ (d : ℝ → Space m) (Kd : ℝ≥0), LipschitzWith Kd d →
      (∀ t, t ≤ t₁ → d t = c t₁) → (∀ t, t₂ ≤ t → d t = c t₂) →
      (∀ t, d t ∈ closedBall u₀ (3 * r / 4)) →
      t₂ - t₁ ≤ ∫ t in t₁..t₂, gBilin x₀ (d t) (deriv d t) (deriv d t) := by
    intro d Kd hd_lip hd_le hd_ge hd_in
    refine energy_minimality_local hr_pos hcb_tgt ht12 hdist_val hMg_pos hMg hd_lip
      (fun t ht => (hd_le t ht).trans (hd_le t₁ le_rfl).symm)
      (fun t ht => (hd_ge t ht).trans (hd_ge t₂ le_rfl).symm) ?_ ?_ hd_in
    · rw [hd_le t₁ le_rfl, hc_symm t₁, hcl_eq t₁ ⟨le_rfl, ht12.le⟩]
    · rw [hd_ge t₂ le_rfl, hc_symm t₂, hcl_eq t₂ ⟨ht12.le, le_rfl⟩]
  -- Step 4: First variation equation for each coordinate k : Fin m
  let qFun (k : Fin m) (t : ℝ) : ℝ := ∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j
  let rFun (k : Fin m) (t : ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j
  have hderiv_c_meas : ∀ j : Fin m, AEStronglyMeasurable (fun t : ℝ => deriv c t j) (volume.restrict (Icc t₁ t₂)) := by
    intro j
    have hmeas : Measurable (fun t : ℝ => deriv c t) := measurable_deriv c
    exact ((EuclideanSpace.proj j).continuous.measurable.comp hmeas).aestronglyMeasurable
  have hr_meas : ∀ k : Fin m, AEStronglyMeasurable (rFun k) (volume.restrict (Icc t₁ t₂)) := by
    intro k
    refine AEStronglyMeasurable.const_mul (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_) _
    have hdg_cont : Continuous (fun t => fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k)) := by
      have h2 : ContDiffOn ℝ (1 + 1) (fun w : Space m => gMat x₀ w i j) (extChartAt 𝓘(ℝ, Space m) x₀).target :=
        (contDiffOn_gMat_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd := (h2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl).continuousOn
      have hcont := (ContinuousLinearMap.apply ℝ ℝ (eb k)).continuous.comp_continuousOn hfd
      exact continuousOn_univ.mp
        (hcont.comp hc_lip.continuous.continuousOn fun t _ =>
          hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))))
    exact (hdg_cont.aestronglyMeasurable.mul (hderiv_c_meas i)).mul (hderiv_c_meas j)
  have hdg_bdd : ∃ M_dg > (0 : ℝ), ∀ (k i j : Fin m), ∀ y ∈ closedBall u₀ (3 * r / 4),
      |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ M_dg := by
    have h1 : ∀ (k i j : Fin m), ∃ B : ℝ, ∀ y ∈ closedBall u₀ (3 * r / 4),
        |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ B := fun k i j => by
      have h2 : ContDiffOn ℝ (1 + 1) (fun w : Space m => gMat x₀ w i j) (extChartAt 𝓘(ℝ, Space m) x₀).target :=
        (contDiffOn_gMat_entry x₀ i j).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfd := (h2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl).continuousOn
      have hcont := (continuous_abs.comp (ContinuousLinearMap.apply ℝ ℝ (eb k)).continuous).comp_continuousOn
        (hfd.mono hsub_34)
      obtain ⟨B, hB⟩ := hcomp_34.exists_bound_of_continuousOn hcont
      exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs, abs_abs] using hB y hy⟩
    choose B hB using h1
    let M_dg : ℝ := (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, |B k i j|) + 1
    refine ⟨M_dg, by dsimp [M_dg]; positivity, fun k i j y hy => ?_⟩
    have hle1 : |fderiv ℝ (fun z : Space m => gMat x₀ z i j) y (eb k)| ≤ |B k i j| :=
      (hB k i j y hy).trans (le_abs_self _)
    have hle2 : |B k i j| ≤ ∑ k' : Fin m, ∑ i' : Fin m, ∑ j' : Fin m, |B k' i' j'| := by
      have h1' : |B k i j| ≤ ∑ j' : Fin m, |B k i j'| :=
        Finset.single_le_sum (f := fun j' => |B k i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2' : ∑ j' : Fin m, |B k i j'| ≤ ∑ i' : Fin m, ∑ j' : Fin m, |B k i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin m, |B k i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3' : ∑ i' : Fin m, ∑ j' : Fin m, |B k i' j'| ≤
          ∑ k' : Fin m, ∑ i' : Fin m, ∑ j' : Fin m, |B k' i' j'| :=
        Finset.single_le_sum (f := fun k' => ∑ i' : Fin m, ∑ j' : Fin m, |B k' i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      linarith
    linarith
  obtain ⟨M_dg, hMdg_pos, hMdg⟩ := hdg_bdd
  have hfirst_var : ∀ (k : Fin m) (ψ : ℝ → ℝ) (Kψ : ℝ≥0), LipschitzWith Kψ ψ →
      (∀ t, t ≤ t₁ → ψ t = 0) → (∀ t, t₂ ≤ t → ψ t = 0) →
      ∫ t in t₁..t₂, (qFun k t * deriv ψ t + rFun k t * ψ t) = 0 := by
    intro k ψ Kψ hψ_lip hψ_le hψ_ge
    exact first_variation_local hr_pos hcb_tgt ht12 hc_ball hc_lip hc_diff_ae hc_deriv_bdd
      hunit_speed hMg_pos hMg hMdg_pos hMdg henergy_min
      (fun t ht => by simp [c, hcl_le t ht, hcl_le t₁ le_rfl])
      (fun t ht => by simp [c, hcl_ge t ht, hcl_ge t₂ le_rfl])
      hderiv_c_meas hr_meas k ψ Kψ hψ_lip hψ_le hψ_ge
  -- Step 5: Integrate by parts + du Bois-Reymond to get continuous momentum p
  have hr_bdd : ∀ k : Fin m, ∀ t : ℝ, |rFun k t| ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2 := by
    intro k t
    dsimp only [rFun]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |∑ i : Fin m, ∑ j : Fin m,
        fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j| ≤
        (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2 := by
      calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            |fderiv ℝ (fun z : Space m => gMat x₀ z i j) (c t) (eb k) * deriv c t i * deriv c t j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (M_dg * (K_ch : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have hci : |deriv c t i| ≤ K_ch := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (deriv c t) i).trans (hc_deriv_bdd t)
            have hcj : |deriv c t j| ≤ K_ch := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (deriv c t) j).trans (hc_deriv_bdd t)
            have hd1 := hMdg k i j (c t) (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))
            calc _ ≤ M_dg * K_ch * K_ch := by gcongr
              _ = M_dg * (K_ch : ℝ) ^ 2 := by ring
        _ = (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  let Kr : ℝ≥0 := ⟨(1 / 2 : ℝ) * (m : ℝ) ^ 2 * M_dg * (K_ch : ℝ) ^ 2, by positivity⟩
  let rCut (k : Fin m) (t : ℝ) : ℝ := if t ∈ Icc t₁ t₂ then rFun k t else 0
  have hrCut_int : ∀ k : Fin m, ∀ a b : ℝ, IntervalIntegrable (rCut k) volume a b := by
    intro k a b
    have hint_all : Integrable (rCut k) volume := by
      have h1 : IntegrableOn (rFun k) (Icc t₁ t₂) volume :=
        Integrable.mono' (integrableOn_const (C := (Kr : ℝ)) (hs := by simp [Real.volume_Icc]))
          (hr_meas k)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => by
            rw [Real.norm_eq_abs]; exact hr_bdd k t)
      have heq : rCut k = (Icc t₁ t₂).indicator (rFun k) := by
        funext t; simp [rCut, Set.indicator_apply]
      rw [heq]
      exact h1.integrable_indicator measurableSet_Icc
    exact hint_all.intervalIntegrable
  let P (k : Fin m) (t : ℝ) : ℝ := ∫ s in t₁..t, rCut k s
  have hP_lip : ∀ k : Fin m, LipschitzWith Kr (P k) := fun k => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp only [P]
    have hsub : (∫ s in t₁..x, rCut k s) - (∫ s in t₁..y, rCut k s) = ∫ s in y..x, rCut k s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hrCut_int k t₁ y) (hrCut_int k y x)
      linarith
    rw [hsub]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := (Kr : ℝ))
      (f := rCut k) (a := y) (b := x) fun s _ => by
        dsimp only [rCut]
        split_ifs
        · rw [Real.norm_eq_abs]; exact hr_bdd k s
        · rw [norm_zero]; exact Kr.coe_nonneg
    simpa [Real.norm_eq_abs, abs_sub_comm] using hb
  have hP_deriv_ae : ∀ k : Fin m, ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), deriv (P k) t = rFun k t := by
    intro k
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_of_ae (hrCut_int k t₁ t₂).ae_hasDerivAt_integral,
      self_mem_ae_restrict measurableSet_Ioo] with t ht htoo
    have hd := (ht ⟨min_le_of_left_le htoo.1.le, le_max_of_le_right htoo.2.le⟩ t₁ left_mem_uIcc).deriv
    simpa [P, rCut, htoo.1.le, htoo.2.le] using hd
  have hq_meas : ∀ k : Fin m, AEStronglyMeasurable (qFun k) (volume.restrict (Icc t₁ t₂)) := fun k => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    have hcont : Continuous (fun t => gMat x₀ (c t) k j) :=
      continuousOn_univ.mp ((contDiffOn_gMat_entry x₀ k j).continuousOn.comp
        hc_lip.continuous.continuousOn fun t _ =>
          hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))))
    exact hcont.aestronglyMeasurable.mul (hderiv_c_meas j)
  have hq_bdd : ∀ k : Fin m, ∀ t : ℝ, |qFun k t| ≤ (m : ℝ) * M_g * K_ch := fun k t => by
    dsimp only [qFun]
    calc |∑ j : Fin m, gMat x₀ (c t) k j * deriv c t j|
        ≤ ∑ j : Fin m, |gMat x₀ (c t) k j * deriv c t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (M_g * K_ch) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hcj : |deriv c t j| ≤ K_ch := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (deriv c t) j).trans (hc_deriv_bdd t)
          have hme : |gMat x₀ (c t) k j| ≤ M_g :=
            gMat_entry_le hMg_pos (hMg (c t) (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))) k j
          exact mul_le_mul hme hcj (abs_nonneg _) hMg_pos.le
      _ = (m : ℝ) * M_g * K_ch := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let wbar : Fin m → ℝ := fun k => (t₂ - t₁)⁻¹ * ∫ s in t₁..t₂, (qFun k s - P k s)
  have hq_eq_ae : ∀ k : Fin m, ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)),
      qFun k t = P k t + wbar k := by
    intro k
    have hqm : AEStronglyMeasurable (fun t => qFun k t - P k t) (volume.restrict (Icc t₁ t₂)) :=
      (hq_meas k).sub (hP_lip k).continuous.aestronglyMeasurable
    have hqb : ∃ C : ℝ, ∀ t ∈ Icc t₁ t₂, |qFun k t - P k t| ≤ C := by
      refine ⟨(m : ℝ) * M_g * K_ch + (Kr : ℝ) * (t₂ - t₁), fun t ht => ?_⟩
      have hP_le : |P k t| ≤ (Kr : ℝ) * (t₂ - t₁) := by
        have hd := (hP_lip k).dist_le_mul t t₁
        simp only [P, intervalIntegral.integral_same, Real.dist_eq, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₁) Kr.coe_nonneg)
      exact (abs_sub _ _).trans (add_le_add (hq_bdd k t) hP_le)
    have hdb := du_bois_reymond ht12 hqm hqb fun φ ⟨Kφ, hφ_lip⟩ hφ_le hφ_ge => by
      have hv := hfirst_var k φ Kφ hφ_lip hφ_le hφ_ge
      have hibp := lipschitz_ibp_zero (hP_lip k) hφ_lip ht12.le (hφ_le t₁ le_rfl) (hφ_ge t₂ le_rfl)
      have hcongr : ∫ t in t₁..t₂, (deriv (P k) t * φ t + P k t * deriv φ t) =
          ∫ t in t₁..t₂, (rFun k t * φ t + P k t * deriv φ t) := by
        rw [intervalIntegral.integral_of_le ht12.le, intervalIntegral.integral_of_le ht12.le,
          MeasureTheory.restrict_Ioc_eq_restrict_Icc]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hP_deriv_ae k] with t ht
        rw [ht]
      rw [hcongr] at hibp
      have hφd_bdd : ∀ t : ℝ, |deriv φ t| ≤ Kφ := fun t => by
        by_cases hd : DifferentiableAt ℝ φ t
        · simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hφ_lip
        · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact Kφ.coe_nonneg
      have hr_int : IntegrableOn (fun t => rFun k t * φ t) (Icc t₁ t₂) volume := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hφ_lip.continuous.continuousOn
        refine Integrable.mono'
          (integrableOn_const (C := (Kr : ℝ) * |B|) (hs := by simp [Real.volume_Icc]))
          ((hr_meas k).mul hφ_lip.continuous.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hBt : |φ t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
        exact mul_le_mul (hr_bdd k t) (hBt.trans (le_abs_self _))
          (abs_nonneg _) Kr.coe_nonneg
      have hq_int : IntegrableOn (fun t => qFun k t * deriv φ t) (Icc t₁ t₂) volume := by
        refine Integrable.mono'
          (integrableOn_const (C := ((m : ℝ) * M_g * K_ch) * Kφ) (hs := by simp [Real.volume_Icc]))
          ((hq_meas k).mul (measurable_deriv φ).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hq_bdd k t) (hφd_bdd t) (abs_nonneg _) (by positivity)
      have hP_int : IntegrableOn (fun t => P k t * deriv φ t) (Icc t₁ t₂) volume := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) (hP_lip k).continuous.continuousOn
        refine Integrable.mono'
          (integrableOn_const (C := |B| * Kφ) (hs := by simp [Real.volume_Icc]))
          ((hP_lip k).continuous.aestronglyMeasurable.mul (measurable_deriv φ).aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hBt : |P k t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
        exact mul_le_mul (hBt.trans (le_abs_self _))
          (hφd_bdd t) (abs_nonneg _) (abs_nonneg _)
      have h1 : IntervalIntegrable (fun t => qFun k t * deriv φ t + rFun k t * φ t) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht12.le).mpr (hq_int.add hr_int)
      have h2 : IntervalIntegrable (fun t => rFun k t * φ t + P k t * deriv φ t) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht12.le).mpr (hr_int.add hP_int)
      have hsub_eq : ∫ t in t₁..t₂, (qFun k t - P k t) * deriv φ t =
          (∫ t in t₁..t₂, (qFun k t * deriv φ t + rFun k t * φ t)) -
          (∫ t in t₁..t₂, (rFun k t * φ t + P k t * deriv φ t)) := by
        rw [← intervalIntegral.integral_sub h1 h2]
        congr 1; funext t; ring
      rw [hsub_eq, hv, hibp, sub_self]
    filter_upwards [hdb] with t ht
    linarith
  -- Step 6: Bootstrap to C¹ and verify the Hamiltonian ODE
  let p : ℝ → Space m := fun t => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun k => P k t + wbar k)
  have hp_cont : Continuous p := by
    refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    exact (hP_lip k).continuous.add continuous_const
  let vel : ℝ → Space m := fun t => (hamVF x₀ (c t, p t)).1
  have hham_cont : Continuous (fun t => hamVF x₀ (c t, p t)) := by
    have h1 : ContinuousOn (fun t => hamVF x₀ (c t, p t)) Set.univ :=
      (contDiffOn_hamVF x₀).continuousOn.comp
        (hc_lip.continuous.prodMk hp_cont).continuousOn fun t _ =>
          ⟨hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t))), mem_univ _⟩
    exact continuousOn_univ.mp h1
  have hvel_cont : Continuous vel := continuous_fst.comp hham_cont
  have hdp_cont : Continuous (fun s => (hamVF x₀ (c s, p s)).2) := continuous_snd.comp hham_cont
  have hderiv_c_eq_vel : ∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), deriv c t = vel t := by
    filter_upwards [ae_all_iff.mpr hq_eq_ae] with t hqt
    have hmul : (gMat x₀ (c t)).mulVec (fun j => deriv c t j) = fun k => p t k := by
      funext k
      exact hqt k
    have hunit : IsUnit (gMat x₀ (c t)).det :=
      isUnit_iff_ne_zero.mpr (gMat_det_ne_zero
        (hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))))
    have hinv := congrArg ((gMat x₀ (c t))⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hinv
    ext j
    exact congrFun hinv j
  have hc_int_eq : ∀ t ∈ Icc t₁ t₂, c t = c t₁ + ∫ s in t₁..t, vel s := by
    intro t ht
    have hftc := lipschitz_ftc hc_lip ht.1
    have hcongr : ∫ s in t₁..t, deriv c s = ∫ s in t₁..t, vel s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      refine MeasureTheory.integral_congr_ae ?_
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_c_eq_vel
    rw [hcongr] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  have hc_hasDeriv_Icc : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt c (vel t) (Icc t₁ t₂) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => c t₁ + ∫ τ in t₁..s, vel τ) (vel t) t := by
      have h2 := intervalIntegral.integral_hasDerivAt_right
        (hvel_cont.intervalIntegrable t₁ t)
        (hvel_cont.stronglyMeasurableAtFilter _ _) hvel_cont.continuousAt
      simpa using h2.const_add (c t₁)
    exact h1.hasDerivWithinAt.congr hc_int_eq (hc_int_eq t ht)
  -- Now rFun k agrees a.e. on Icc t₁ t₂ with the continuous function (hamVF x₀ (c t, p t)).2 k
  have hp_int_eq : ∀ t ∈ Icc t₁ t₂, p t = p t₁ + ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 := by
    intro t ht
    ext k
    rw [PiLp.add_apply, show (∫ s in t₁..t, (hamVF x₀ (c s, p s)).2) k =
        ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 k from
      ((EuclideanSpace.proj k).intervalIntegral_comp_comm (hdp_cont.intervalIntegrable t₁ t)).symm]
    have hcongr : ∫ s in t₁..t, rCut k s = ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 k := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_c_eq_vel,
        self_mem_ae_restrict measurableSet_Icc] with s hs hsm
      have hsm12 : s ∈ Icc t₁ t₂ := ⟨hsm.1, hsm.2.trans ht.2⟩
      simp only [rCut, hsm12, ↓reduceIte]
      dsimp only [rFun]
      rw [hs]
      rfl
    change P k t + wbar k = (P k t₁ + wbar k) + ∫ s in t₁..t, (hamVF x₀ (c s, p s)).2 k
    simp only [P, intervalIntegral.integral_same, zero_add]
    rw [hcongr]
    ring
  have hp_hasDeriv_Icc : ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt p ((hamVF x₀ (c t, p t)).2) (Icc t₁ t₂) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => p t₁ + ∫ τ in t₁..s, (hamVF x₀ (c τ, p τ)).2)
        ((hamVF x₀ (c t, p t)).2) t := by
      have h2 := intervalIntegral.integral_hasDerivAt_right
        (hdp_cont.intervalIntegrable t₁ t)
        (hdp_cont.stronglyMeasurableAtFilter _ _) hdp_cont.continuousAt
      simpa using h2.const_add (p t₁)
    exact h1.hasDerivWithinAt.congr hp_int_eq (hp_int_eq t ht)
  -- Transfer from c to (extChartAt 𝓘(ℝ, Space m) x₀ ∘ γ) on Icc t₁ t₂
  have hce : ∀ s ∈ Icc t₁ t₂, extChartAt 𝓘(ℝ, Space m) x₀ (γ s) = c s := fun s hs => by
    simp [c, hcl_eq s hs]
  refine ⟨p, hp_cont.continuousOn, ?_, ?_, ?_⟩
  · intro t ht k
    have hd_eq : derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) x₀ (γ s)) (Icc t₁ t₂) t = vel t :=
      ((hc_hasDeriv_Icc t ht).congr hce (hce t ht)).derivWithin (uniqueDiffOn_Icc ht12 t ht)
    rw [hd_eq]
    have hunit : IsUnit (gMat x₀ (c t)).det :=
      isUnit_iff_ne_zero.mpr (gMat_det_ne_zero
        (hsub_34 (ball_subset_closedBall (ball_subset_ball (by linarith) (hc_ball t)))))
    have h1 : (gMat x₀ (c t)).mulVec (fun j => vel t j) = fun i => p t i := by
      change (gMat x₀ (c t)).mulVec ((gMat x₀ (c t))⁻¹.mulVec fun i => p t i) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have h2 := congrFun h1 k
    rw [hce t ht]
    simpa [Matrix.mulVec, dotProduct] using h2.symm
  · intro t ht
    have hpair : HasDerivWithinAt (fun s => (extChartAt 𝓘(ℝ, Space m) x₀ (γ s), p s))
        (hamVF x₀ (c t, p t)) (Icc t₁ t₂) t :=
      ((hc_hasDeriv_Icc t ⟨ht.1, ht.2.le⟩).congr hce (hce t ⟨ht.1, ht.2.le⟩)).prodMk
        (hp_hasDeriv_Icc t ⟨ht.1, ht.2.le⟩)
    have hIci : Icc t₁ t₂ ∈ 𝓝[Ici t] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio t₂, Iio_mem_nhds ht.2, fun s hs => ⟨ht.1.trans hs.2, hs.1.le⟩⟩
    rw [hce t ⟨ht.1, ht.2.le⟩]
    exact hpair.mono_of_mem_nhdsWithin hIci
  · intro t ht
    rw [hce t ht]
    exact (hc_hasDeriv_Icc t ht).congr hce (hce t ht)

/- Part 6: ODE uniqueness, connectedness along [0, L], and nullity of bisectors -/

private lemma minimizing_curves_eq_of_same_init_vel [CompactSpace M]
    {x₀ : M} {u : Space m} (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {L : ℝ} (hL_pos : 0 < L) {γ₁ γ₂ : ℝ → M}
    (hγ₁_iso : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, dist (γ₁ s) (γ₁ t) = |s - t|)
    (hγ₂_iso : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, dist (γ₂ s) (γ₂ t) = |s - t|)
    (hγ₁_0 : γ₁ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
    (hγ₂_0 : γ₂ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
    {v₀ : Space m}
    (hv₁ : HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ₁ t)) v₀ (Ici 0) 0)
    (hv₂ : HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ₂ t)) v₀ (Ici 0) 0) :
    ∀ t ∈ Icc (0 : ℝ) L, γ₁ t = γ₂ t := by
  have hcont₁ : ContinuousOn γ₁ (Icc 0 L) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε, hε, fun s hs hst => ?_⟩
    rw [hγ₁_iso s hs t ht]; simpa [Real.dist_eq] using hst
  have hcont₂ : ContinuousOn γ₂ (Icc 0 L) := by
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε, hε, fun s hs hst => ?_⟩
    rw [hγ₂_iso s hs t ht]; simpa [Real.dist_eq] using hst
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) L | ∀ s ∈ Icc (0 : ℝ) t, γ₁ s = γ₂ s}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, hL_pos.le⟩, fun s hs => by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hγ₁_0, hγ₂_0]⟩
  have hSbdd : BddAbove S := ⟨L, fun _ ht => ht.1.2⟩
  let tstar := sSup S
  have htstar_mem_Icc : tstar ∈ Icc (0 : ℝ) L :=
    ⟨le_csSup hSbdd h0S, csSup_le ⟨0, h0S⟩ fun _ ht => ht.1.2⟩
  have htstar_eq : ∀ s ∈ Icc (0 : ℝ) tstar, γ₁ s = γ₂ s := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hslt
    · -- Continuity at tstar from the left
      by_cases ht0 : tstar = 0
      · rw [ht0, hγ₁_0, hγ₂_0]
      have ht_pos : 0 < tstar := lt_of_le_of_ne htstar_mem_Icc.1 (Ne.symm ht0)
      have hseq : ∀ n : ℕ, ∃ s' ∈ Icc (0 : ℝ) tstar, tstar - ((n : ℝ) + 1)⁻¹ < s' ∧ γ₁ s' = γ₂ s' := by
        intro n
        obtain ⟨u', hu'S, hu'gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
          (show tstar - ((n : ℝ) + 1)⁻¹ < tstar by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])
        exact ⟨u', ⟨hu'S.1.1, le_csSup hSbdd hu'S⟩, hu'gt, hu'S.2 u' ⟨hu'S.1.1, le_rfl⟩⟩
      choose sn hsn_mem hsn_gt hsn_eq using hseq
      have hsn_lim : Tendsto sn atTop (𝓝[Icc 0 L] tstar) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => ⟨(hsn_mem n).1, (hsn_mem n).2.trans htstar_mem_Icc.2⟩⟩
        have hlo : Tendsto (fun n : ℕ => tstar - ((n : ℝ) + 1)⁻¹) atTop (𝓝 tstar) := by
          have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun n => (hsn_gt n).le) (fun n => (hsn_mem n).2)
      have h1 : Tendsto (fun n => γ₁ (sn n)) atTop (𝓝 (γ₁ tstar)) :=
        (hcont₁ tstar htstar_mem_Icc).tendsto.comp hsn_lim
      have h2 : Tendsto (fun n => γ₁ (sn n)) atTop (𝓝 (γ₂ tstar)) := by
        simp_rw [hsn_eq]
        exact (hcont₂ tstar htstar_mem_Icc).tendsto.comp hsn_lim
      exact tendsto_nhds_unique h1 h2
    · obtain ⟨u', hu'S, hu'gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hslt
      exact hu'S.2 s ⟨hs.1, hu'gt.le⟩
  suffices hfull : tstar = L by
    intro t ht
    exact htstar_eq t ⟨ht.1, hfull ▸ ht.2⟩
  by_contra hneL
  have htstar_lt : tstar < L := lt_of_le_of_ne htstar_mem_Icc.2 hneL
  -- Work in a bi-Lipschitz chart around p₀ = γ₁ tstar = γ₂ tstar
  let p₀ := γ₁ tstar
  have hp₀_eq : γ₂ tstar = p₀ := (htstar_eq tstar ⟨htstar_mem_Icc.1, le_rfl⟩).symm
  obtain ⟨r, hr_pos, K_ch, _, hcb_tgt, hlip_ch⟩ := exists_lipschitzOn_extChartAt (m := m) (M := M) p₀
  let u_p := extChartAt 𝓘(ℝ, Space m) p₀ p₀
  have hopen_half : IsOpen ((extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2)) := by
    have hsub : ball u_p (r / 2) ⊆ (extChartAt 𝓘(ℝ, Space m) p₀).target :=
      (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt)
    have heq : (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) =
        (extChartAt 𝓘(ℝ, Space m) p₀).source ∩ (extChartAt 𝓘(ℝ, Space m) p₀) ⁻¹' ball u_p (r / 2) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(extChartAt 𝓘(ℝ, Space m) p₀).map_target (hsub hw), ?_⟩
        show extChartAt 𝓘(ℝ, Space m) p₀ ((extChartAt 𝓘(ℝ, Space m) p₀).symm w) ∈ ball u_p (r / 2)
        rw [(extChartAt 𝓘(ℝ, Space m) p₀).right_inv (hsub hw)]
        exact hw
      · rintro ⟨hy, hyb⟩
        exact ⟨extChartAt 𝓘(ℝ, Space m) p₀ y, hyb, (extChartAt 𝓘(ℝ, Space m) p₀).left_inv hy⟩
    rw [heq]
    exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) p₀).isOpen_inter_preimage
      (isOpen_extChartAt_source p₀) isOpen_ball
  have hp₀_in : p₀ ∈ (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) :=
    ⟨u_p, mem_ball_self (by linarith), (extChartAt 𝓘(ℝ, Space m) p₀).left_inv (mem_extChartAt_source p₀)⟩
  -- Pick δ > 0 small enough that both γ₁, γ₂ stay inside the (r/2)-ball on [t₁, t₂]
  have hmem_nhds₁ : γ₁ ⁻¹' ((extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2)) ∈ 𝓝[Icc 0 L] tstar :=
    hcont₁ tstar htstar_mem_Icc (hopen_half.mem_nhds hp₀_in)
  have hmem_nhds₂ : γ₂ ⁻¹' ((extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2)) ∈ 𝓝[Icc 0 L] tstar :=
    hcont₂ tstar htstar_mem_Icc (hp₀_eq.symm ▸ hopen_half.mem_nhds hp₀_in)
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hmem_nhds₁ hmem_nhds₂)
  let δ := min (δ_b / 2) ((L - tstar) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ_b_pos) (half_pos (sub_pos.mpr htstar_lt))
  let t₁ : ℝ := max 0 (tstar - δ)
  let t₂ : ℝ := tstar + δ
  have ht1_le : t₁ ≤ tstar := max_le htstar_mem_Icc.1 (by linarith)
  have ht2_le : t₂ ≤ L := by dsimp [t₂, δ]; linarith [min_le_right (δ_b / 2) ((L - tstar) / 2)]
  have ht12 : t₁ < t₂ := lt_of_le_of_lt ht1_le (by dsimp [t₂]; linarith)
  have hsub_Icc : Icc t₁ t₂ ⊆ Icc (0 : ℝ) L := fun t ht =>
    ⟨(le_max_left 0 (tstar - δ)).trans ht.1, ht.2.trans ht2_le⟩
  have hsub_ball : ∀ t ∈ Icc t₁ t₂, t ∈ ball tstar δ_b ∩ Icc (0 : ℝ) L := fun t ht => by
    refine ⟨?_, hsub_Icc ht⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 : tstar - δ ≤ t₁ := le_max_right _ _
    have h2 : δ ≤ δ_b / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hγ₁_in : ∀ t ∈ Icc t₁ t₂, γ₁ t ∈ (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) :=
    fun t ht => (hδ_b (hsub_ball t ht)).1
  have hγ₂_in : ∀ t ∈ Icc t₁ t₂, γ₂ t ∈ (extChartAt 𝓘(ℝ, Space m) p₀).symm '' ball u_p (r / 2) :=
    fun t ht => (hδ_b (hsub_ball t ht)).2
  obtain ⟨p₁, hp₁_cont, hp₁_mom, hp₁_ode, hp₁_vel⟩ := minimizing_curve_hamiltonian hr_pos hcb_tgt hlip_ch
    ht12 (fun s hs t ht => hγ₁_iso s (hsub_Icc hs) t (hsub_Icc ht)) hγ₁_in
  obtain ⟨p₂, hp₂_cont, hp₂_mom, hp₂_ode, hp₂_vel⟩ := minimizing_curve_hamiltonian hr_pos hcb_tgt hlip_ch
    ht12 (fun s hs t ht => hγ₂_iso s (hsub_Icc hs) t (hsub_Icc ht)) hγ₂_in
  -- Show that p₁ tstar = p₂ tstar (from equal velocity at tstar)
  have hvel_eq_tstar : derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s)) (Icc t₁ t₂) tstar =
      derivWithin (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s)) (Icc t₁ t₂) tstar := by
    by_cases ht0 : tstar = 0
    · -- Case tstar = 0: transfer hv₁, hv₂ from chart x₀ to chart p₀
      have ht1_zero : t₁ = 0 := by simp [t₁, ht0, hδ_pos.le]
      have hp₀_eq0 : p₀ = γ₁ 0 := by simp [p₀, ht0]
      have htrans : ∀ (γ : ℝ → M) (hγ0 : γ 0 = (extChartAt 𝓘(ℝ, Space m) x₀).symm u)
          (hγ_cont : ContinuousWithinAt γ (Icc 0 L) 0)
          (hv : HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ t)) v₀ (Ici 0) 0),
          HasDerivWithinAt (fun t => extChartAt 𝓘(ℝ, Space m) p₀ (γ t))
            (fderiv ℝ (extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) u v₀) (Ici 0) 0 := by
        intro γ hγ0 hγ_cont hv
        have hch_diff : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) u := by
          have h1 : MDifferentiableAt 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) p₀)
              ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) :=
            mdifferentiableAt_extChartAt (by
              rw [← hγ₁_0, ← hp₀_eq0]; exact mem_chart_source (Space m) p₀)
          have h2 : MDifferentiableAt 𝓘(ℝ, Space m) 𝓘(ℝ, Space m) (extChartAt 𝓘(ℝ, Space m) x₀).symm u := by
            have hr : range 𝓘(ℝ, Space m) = Set.univ := ModelWithCorners.range_eq_univ _
            have h3 := mdifferentiableWithinAt_extChartAt_symm hu
            rwa [hr, mdifferentiableWithinAt_univ] at h3
          exact (h1.comp u h2).differentiableAt
        have h0 : extChartAt 𝓘(ℝ, Space m) x₀ (γ 0) = u := by
          rw [hγ0]; exact (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hu
        have hcomp : HasDerivWithinAt
            ((extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) ∘
              fun t => extChartAt 𝓘(ℝ, Space m) x₀ (γ t))
            (fderiv ℝ (extChartAt 𝓘(ℝ, Space m) p₀ ∘ (extChartAt 𝓘(ℝ, Space m) x₀).symm) u v₀) (Ici 0) 0 := by
          have hf := hch_diff.hasFDerivAt
          rw [← h0] at hf
          have h1 := hf.comp_hasDerivWithinAt 0 hv
          rwa [h0] at h1
        have hγ_src : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, γ t ∈ (extChartAt 𝓘(ℝ, Space m) x₀).source := by
          have hc : ContinuousWithinAt γ (Ici 0) 0 := by
            have hI : Icc (0 : ℝ) L ∈ 𝓝[Ici (0 : ℝ)] 0 := by
              rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
              exact ⟨Iio L, Iio_mem_nhds hL_pos, fun s hs => ⟨hs.2, hs.1.le⟩⟩
            exact hγ_cont.mono_of_mem_nhdsWithin hI
          exact hc.eventually ((isOpen_extChartAt_source x₀).mem_nhds (hγ0 ▸ (extChartAt 𝓘(ℝ, Space m) x₀).map_target hu))
        refine hcomp.congr_of_eventuallyEq ?_ (by
          dsimp only [Function.comp_apply]
          rw [hγ0, (extChartAt 𝓘(ℝ, Space m) x₀).right_inv hu])
        filter_upwards [hγ_src] with t ht
        dsimp only [Function.comp_apply]
        rw [(extChartAt 𝓘(ℝ, Space m) x₀).left_inv ht]
      have hIcc_sub : Icc t₁ t₂ ⊆ Ici (0 : ℝ) := fun s hs => by
        have h1 := hs.1
        rw [ht1_zero] at h1
        exact h1
      have h1 := (htrans γ₁ hγ₁_0 (hcont₁ 0 ⟨le_rfl, hL_pos.le⟩) hv₁).mono hIcc_sub
      have h2 := (htrans γ₂ hγ₂_0 (hcont₂ 0 ⟨le_rfl, hL_pos.le⟩) hv₂).mono hIcc_sub
      rw [ht0, h1.derivWithin (uniqueDiffOn_Icc ht12 0 ⟨ht0 ▸ ht1_le, by linarith⟩),
        h2.derivWithin (uniqueDiffOn_Icc ht12 0 ⟨ht0 ▸ ht1_le, by linarith⟩)]
    · -- Case tstar > 0: γ₁ and γ₂ agree on [t₁, tstar], so left derivatives coincide!
      have ht1_lt : t₁ < tstar := max_lt (lt_of_le_of_ne htstar_mem_Icc.1 (Ne.symm ht0)) (by linarith)
      have heq_left : EqOn (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s)) (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s))
          (Icc t₁ tstar) := fun s hs => by
        dsimp only
        rw [htstar_eq s ⟨(le_max_left 0 (tstar - δ)).trans hs.1, hs.2⟩]
      have hd1 := (hp₁_vel tstar ⟨ht1_le, by linarith⟩).mono (Icc_subset_Icc_right (by linarith : tstar ≤ t₂))
      have hd2 := (hp₂_vel tstar ⟨ht1_le, by linarith⟩).mono (Icc_subset_Icc_right (by linarith : tstar ≤ t₂))
      have hd2' := hd2.congr heq_left (heq_left ⟨ht1_lt.le, le_rfl⟩)
      have hsame : (hamVF p₀ (extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ tstar), p₁ tstar)).1 =
          (hamVF p₀ (extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ tstar), p₂ tstar)).1 := by
        have h1 := hd1.derivWithin (uniqueDiffOn_Icc ht1_lt tstar ⟨ht1_lt.le, le_rfl⟩)
        have h2 := hd2'.derivWithin (uniqueDiffOn_Icc ht1_lt tstar ⟨ht1_lt.le, le_rfl⟩)
        exact h1.symm.trans h2
      rw [(hp₁_vel tstar ⟨ht1_le, by linarith⟩).derivWithin (uniqueDiffOn_Icc ht12 tstar ⟨ht1_le, by linarith⟩),
        (hp₂_vel tstar ⟨ht1_le, by linarith⟩).derivWithin (uniqueDiffOn_Icc ht12 tstar ⟨ht1_le, by linarith⟩),
        hsame]
  have hp_eq_tstar : p₁ tstar = p₂ tstar := by
    ext k
    rw [hp₁_mom tstar ⟨ht1_le, by linarith⟩ k, hp₂_mom tstar ⟨ht1_le, by linarith⟩ k,
      hp₀_eq, hvel_eq_tstar]
  -- Apply Grönwall uniqueness on [tstar, t₂]
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₁_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hp₂_cont
  let R : ℝ := max (max |R₁| |R₂|) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Kbox : Set (Space m × Space m) := closedBall u_p (3 * r / 4) ×ˢ closedBall 0 R
  have hKbox_conv : Convex ℝ Kbox := (convex_closedBall u_p (3 * r / 4)).prod (convex_closedBall 0 R)
  have hKbox_comp : IsCompact Kbox := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKbox_sub : Kbox ⊆ (extChartAt 𝓘(ℝ, Space m) p₀).target ×ˢ Set.univ := fun z hz =>
    ⟨(closedBall_subset_closedBall (by linarith)).trans hcb_tgt hz.1, mem_univ _⟩
  have hham_lip : ∃ L_F : ℝ≥0, LipschitzOnWith L_F (hamVF p₀) Kbox := by
    have hfd_cont : ContinuousOn (fderiv ℝ (hamVF p₀)) Kbox := by
      have h1 : ContDiffOn ℝ 0 (fderiv ℝ (hamVF (m := m) p₀))
          ((extChartAt 𝓘(ℝ, Space m) p₀).target ×ˢ Set.univ) :=
        (contDiffOn_hamVF (m := m) p₀).fderiv_of_isOpen
          ((isOpen_extChartAt_target p₀).prod isOpen_univ) (by simp)
      exact h1.continuousOn.mono hKbox_sub
    obtain ⟨B, hB⟩ := hKbox_comp.exists_bound_of_continuousOn hfd_cont
    let L_F : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
    have hdiff_at : ∀ z ∈ Kbox, DifferentiableAt ℝ (hamVF p₀) z := fun z hz =>
      ((contDiffOn_hamVF (m := m) p₀).differentiableOn one_ne_zero z (hKbox_sub hz)).differentiableAt
        (((isOpen_extChartAt_target p₀).prod isOpen_univ).mem_nhds (hKbox_sub hz))
    refine ⟨L_F, hKbox_conv.lipschitzOnWith_of_nnnorm_fderiv_le hdiff_at fun z hz => ?_⟩
    rw [← NNReal.coe_le_coe]
    exact (hB z hz).trans (le_max_left B 0)
  obtain ⟨L_F, hLF⟩ := hham_lip
  let Y₁ : ℝ → Space m × Space m := fun s => (extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s), p₁ s)
  let Y₂ : ℝ → Space m × Space m := fun s => (extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s), p₂ s)
  have hY₁_cont : ContinuousOn Y₁ (Icc tstar t₂) := by
    have hc1 : ContinuousOn (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s)) (Icc tstar t₂) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) p₀).comp
        (hcont₁.mono (fun s hs => hsub_Icc ⟨ht1_le.trans hs.1, hs.2⟩))
        fun s hs => by
          obtain ⟨w, hw, hweq⟩ := hγ₁_in s ⟨ht1_le.trans hs.1, hs.2⟩
          rw [← hweq]
          exact (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw)
    exact hc1.prodMk (hp₁_cont.mono (Icc_subset_Icc_left ht1_le))
  have hY₂_cont : ContinuousOn Y₂ (Icc tstar t₂) := by
    have hc2 : ContinuousOn (fun s => extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s)) (Icc tstar t₂) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) p₀).comp
        (hcont₂.mono (fun s hs => hsub_Icc ⟨ht1_le.trans hs.1, hs.2⟩))
        fun s hs => by
          obtain ⟨w, hw, hweq⟩ := hγ₂_in s ⟨ht1_le.trans hs.1, hs.2⟩
          rw [← hweq]
          exact (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw)
    exact hc2.prodMk (hp₂_cont.mono (Icc_subset_Icc_left ht1_le))
  have hY₁_mem : ∀ s ∈ Ico tstar t₂, Y₁ s ∈ Kbox := fun s hs => by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, hweq⟩ := hγ₁_in s ⟨ht1_le.trans hs.1, hs.2.le⟩
      have hwtgt := (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw
      rw [show (Y₁ s).1 = w by dsimp only [Y₁]; rw [← hweq, (extChartAt 𝓘(ℝ, Space m) p₀).right_inv hwtgt]]
      exact ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    · rw [mem_closedBall, dist_zero_right]
      exact ((hR₁ s ⟨ht1_le.trans hs.1, hs.2.le⟩).trans (le_abs_self _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
  have hY₂_mem : ∀ s ∈ Ico tstar t₂, Y₂ s ∈ Kbox := fun s hs => by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, hweq⟩ := hγ₂_in s ⟨ht1_le.trans hs.1, hs.2.le⟩
      have hwtgt := (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw
      rw [show (Y₂ s).1 = w by dsimp only [Y₂]; rw [← hweq, (extChartAt 𝓘(ℝ, Space m) p₀).right_inv hwtgt]]
      exact ball_subset_closedBall (ball_subset_ball (by linarith) hw)
    · rw [mem_closedBall, dist_zero_right]
      exact ((hR₂ s ⟨ht1_le.trans hs.1, hs.2.le⟩).trans (le_abs_self _)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  have hY_init : dist (Y₁ tstar) (Y₂ tstar) ≤ 0 := by
    have heq : Y₁ tstar = Y₂ tstar := Prod.ext (by dsimp only [Y₁, Y₂]; rw [hp₀_eq]) hp_eq_tstar
    rw [heq, dist_self]
  have hgron := dist_le_of_trajectories_ODE_of_mem (v := fun _ => hamVF p₀) (s := fun _ => Kbox)
    (fun _ _ => hLF) hY₁_cont (fun t ht => hp₁_ode t ⟨ht1_le.trans ht.1, ht.2⟩) hY₁_mem
    hY₂_cont (fun t ht => hp₂_ode t ⟨ht1_le.trans ht.1, ht.2⟩) hY₂_mem hY_init
  have ht2_in_S : t₂ ∈ S := by
    refine ⟨⟨htstar_mem_Icc.1.trans (by dsimp [t₂]; linarith), ht2_le⟩, fun s hs => ?_⟩
    by_cases hle : s ≤ tstar
    · exact htstar_eq s ⟨hs.1, hle⟩
    · have hs_mem : s ∈ Icc tstar t₂ := ⟨by linarith, hs.2⟩
      have hd0 : dist (Y₁ s) (Y₂ s) = 0 := le_antisymm (by simpa using hgron s hs_mem) dist_nonneg
      have hYeq : extChartAt 𝓘(ℝ, Space m) p₀ (γ₁ s) = extChartAt 𝓘(ℝ, Space m) p₀ (γ₂ s) :=
        congrArg Prod.fst (dist_eq_zero.mp hd0)
      obtain ⟨w₁, hw₁, hweq₁⟩ := hγ₁_in s ⟨ht1_le.trans hs_mem.1, hs_mem.2⟩
      obtain ⟨w₂, hw₂, hweq₂⟩ := hγ₂_in s ⟨ht1_le.trans hs_mem.1, hs_mem.2⟩
      have hsrc₁ : γ₁ s ∈ (extChartAt 𝓘(ℝ, Space m) p₀).source :=
        hweq₁ ▸ (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw₁)
      have hsrc₂ : γ₂ s ∈ (extChartAt 𝓘(ℝ, Space m) p₀).source :=
        hweq₂ ▸ (extChartAt 𝓘(ℝ, Space m) p₀).map_target ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_tgt) hw₂)
      rw [← (extChartAt 𝓘(ℝ, Space m) p₀).left_inv hsrc₁, ← (extChartAt 𝓘(ℝ, Space m) p₀).left_inv hsrc₂, hYeq]
  have hle_sup : t₂ ≤ tstar := le_csSup hSbdd ht2_in_S
  dsimp [t₂] at hle_sup
  linarith

private lemma no_equal_dist_and_fderiv [CompactSpace M]
    {x₀ : M} {u : Space m} (hu : u ∈ (extChartAt 𝓘(ℝ, Space m) x₀).target)
    {a b : M} (hab : a ≠ b)
    (heq : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b)
    (hdiff_a : DifferentiableAt ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u)
    (hdiff_b : DifferentiableAt ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u)
    (hfd_eq : fderiv ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u =
      fderiv ℝ (fun y : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u) : False := by
  let x := (extChartAt 𝓘(ℝ, Space m) x₀).symm u
  have hL_pos : 0 < dist x a := by
    by_contra! hle
    have hxa : x = a := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
    have hxb : x = b := dist_eq_zero.mp (by
      have heq' : dist x a = dist x b := heq
      rw [← heq', hxa, dist_self])
    exact hab (hxa.symm.trans hxb)
  obtain ⟨γ_a, hγa0, hγaL, hγa_iso⟩ := exists_minimizing_curve (m := m) x a
  obtain ⟨γ_b, hγb0, hγbL, hγb_iso⟩ := exists_minimizing_curve (m := m) x b
  have hv_a := initial_velocity_unique hu hL_pos hdiff_a.hasFDerivAt hγa0 hγaL hγa_iso
  have hv_b := initial_velocity_unique hu (heq ▸ hL_pos) hdiff_b.hasFDerivAt hγb0 hγbL hγb_iso
  rw [← hfd_eq] at hv_b
  have hγb_iso' : ∀ s ∈ Icc (0 : ℝ) (dist x a), ∀ t ∈ Icc (0 : ℝ) (dist x a),
      dist (γ_b s) (γ_b t) = |s - t| := by
    have heq' : dist x a = dist x b := heq
    rw [heq']; exact hγb_iso
  have hsame := minimizing_curves_eq_of_same_init_vel hu hL_pos hγa_iso hγb_iso' hγa0 hγb0 hv_a hv_b
    (dist x a) ⟨hL_pos.le, le_rfl⟩
  rw [hγaL, heq, hγbL] at hsame
  exact hab hsame

private lemma ae_dist_ne_bisector [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (_hm : 2 ≤ m) {a b : M} (hab : a ≠ b) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (m : ℝ) : Measure M), dist x a ≠ dist x b := by
  have hfin : Module.finrank ℝ (Space m) = m := finrank_euclideanSpace_fin
  have : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure (Space m)) := by
    simpa [hfin] using (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Space m))
  let E : Set M := {x : M | dist x a = dist x b}
  change (Measure.hausdorffMeasure (m : ℝ) : Measure M) {x : M | ¬ dist x a ≠ dist x b} = 0
  have hE_eq : {x : M | ¬ dist x a ≠ dist x b} = E := by ext x; simp [E]
  rw [hE_eq]
  -- Cover M by finitely many open balls on which extChartAt.symm is Lipschitz
  have hloc : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      (Measure.hausdorffMeasure (m : ℝ) : Measure M) (U ∩ E) = 0 := by
    intro x₀
    obtain ⟨r, hr_pos, C, _, hcb_tgt, hlip_symm⟩ := exists_lipschitzOn_extChartAt_symm (m := m) (M := M) x₀
    let u₀ := extChartAt 𝓘(ℝ, Space m) x₀ x₀
    let B : Set (Space m) := ball u₀ r
    let U : Set M := (extChartAt 𝓘(ℝ, Space m) x₀).symm '' B
    have hB_tgt : B ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).target := ball_subset_closedBall.trans hcb_tgt
    have hU_open : IsOpen U := by
      have heq : U = (extChartAt 𝓘(ℝ, Space m) x₀).source ∩ (extChartAt 𝓘(ℝ, Space m) x₀) ⁻¹' B := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨(extChartAt 𝓘(ℝ, Space m) x₀).map_target (hB_tgt hw), ?_⟩
          show extChartAt 𝓘(ℝ, Space m) x₀ ((extChartAt 𝓘(ℝ, Space m) x₀).symm w) ∈ B
          rw [(extChartAt 𝓘(ℝ, Space m) x₀).right_inv (hB_tgt hw)]
          exact hw
        · rintro ⟨hy, hyb⟩
          exact ⟨extChartAt 𝓘(ℝ, Space m) x₀ y, hyb, (extChartAt 𝓘(ℝ, Space m) x₀).left_inv hy⟩
      rw [heq]
      exact (continuousOn_extChartAt (I := 𝓘(ℝ, Space m)) x₀).isOpen_inter_preimage
        (isOpen_extChartAt_source x₀) isOpen_ball
    have hx₀U : x₀ ∈ U := ⟨u₀, mem_ball_self hr_pos,
      (extChartAt 𝓘(ℝ, Space m) x₀).left_inv (mem_extChartAt_source x₀)⟩
    let S : Set (Space m) :=
      {u ∈ B | dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b}
    have hUE_sub : U ∩ E ⊆ (extChartAt 𝓘(ℝ, Space m) x₀).symm '' S := by
      rintro x ⟨⟨u, hu, rfl⟩, hxE⟩
      exact ⟨u, ⟨hu, hxE⟩, rfl⟩
    have hfa_lip : LipschitzOnWith C (fun u : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a) (closedBall u₀ r) := by
      have h1 : LipschitzWith 1 (fun x : M => dist x a) := LipschitzWith.dist_left a
      have h2 := h1.comp_lipschitzOnWith hlip_symm
      rw [one_mul] at h2
      exact h2
    have hfb_lip : LipschitzOnWith C (fun u : Space m => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b) (closedBall u₀ r) := by
      have h1 : LipschitzWith 1 (fun x : M => dist x b) := LipschitzWith.dist_left b
      have h2 := h1.comp_lipschitzOnWith hlip_symm
      rw [one_mul] at h2
      exact h2
    obtain ⟨ga, hga_lip, hga_eq⟩ := hfa_lip.extend_real
    obtain ⟨gb, hgb_lip, hgb_eq⟩ := hfb_lip.extend_real
    let hdiff_fn : Space m → ℝ := fun u => ga u - gb u
    have hh_lip : LipschitzWith (C + C) hdiff_fn := hga_lip.sub hgb_lip
    have hSm : MeasurableSet S := by
      have h1 : S = B ∩ {u : Space m | ga u = gb u} := by
        ext u
        constructor
        · rintro ⟨huB, heq⟩
          refine ⟨huB, ?_⟩
          have ha' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = ga u := hga_eq (ball_subset_closedBall huB)
          have hb' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b = gb u := hgb_eq (ball_subset_closedBall huB)
          change ga u = gb u
          rw [← ha', ← hb']
          exact heq
        · rintro ⟨huB, heq⟩
          refine ⟨huB, ?_⟩
          have ha' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = ga u := hga_eq (ball_subset_closedBall huB)
          have hb' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b = gb u := hgb_eq (ball_subset_closedBall huB)
          rw [ha', hb']
          exact heq
      rw [h1]
      exact isOpen_ball.measurableSet.inter (isClosed_eq hga_lip.continuous hgb_lip.continuous).measurableSet
    have hh_zero : ∀ u ∈ S, hdiff_fn u = 0 := fun u hu => by
      have ha' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) a = ga u := hga_eq (ball_subset_closedBall hu.1)
      have hb' : dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm u) b = gb u := hgb_eq (ball_subset_closedBall hu.1)
      dsimp only [hdiff_fn]
      rw [← ha', ← hb', hu.2, sub_self]
    have hae_zero := ae_fderiv_zero_on_zero_set hSm hh_lip hh_zero
    have hS_null : (μH[(m : ℝ)] : Measure (Space m)) S = 0 := by
      have hae_not : ∀ᵐ u ∂(μH[(m : ℝ)] : Measure (Space m)), u ∉ S := by
        filter_upwards [hae_zero, hga_lip.ae_differentiableAt, hgb_lip.ae_differentiableAt]
          with u hzu hda hdb huS
        have hBnhds : B ∈ 𝓝 u := isOpen_ball.mem_nhds huS.1
        have hev_a : (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) =ᶠ[𝓝 u] ga :=
          Filter.eventually_of_mem hBnhds fun y hy => hga_eq (ball_subset_closedBall hy)
        have hev_b : (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) =ᶠ[𝓝 u] gb :=
          Filter.eventually_of_mem hBnhds fun y hy => hgb_eq (ball_subset_closedBall hy)
        have hda' : DifferentiableAt ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u :=
          hev_a.differentiableAt_iff.mpr hda
        have hdb' : DifferentiableAt ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u :=
          hev_b.differentiableAt_iff.mpr hdb
        have hfd_sub : fderiv ℝ hdiff_fn u = fderiv ℝ ga u - fderiv ℝ gb u :=
          (hda.hasFDerivAt.sub hdb.hasFDerivAt).fderiv
        have hfd_eq : fderiv ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) a) u =
            fderiv ℝ (fun y => dist ((extChartAt 𝓘(ℝ, Space m) x₀).symm y) b) u := by
          rw [hev_a.fderiv_eq, hev_b.fderiv_eq]
          exact sub_eq_zero.mp (hfd_sub.symm.trans (hzu huS).2)
        exact no_equal_dist_and_fderiv (hB_tgt huS.1) hab huS.2 hda' hdb' hfd_eq
      simpa [ae_iff] using hae_not
    have hUE_null : (Measure.hausdorffMeasure (m : ℝ) : Measure M) (U ∩ E) = 0 := by
      have hlip_S : LipschitzOnWith C (extChartAt 𝓘(ℝ, Space m) x₀).symm S :=
        hlip_symm.mono (fun u hu => ball_subset_closedBall hu.1)
      have hle := (measure_mono hUE_sub).trans (hlip_S.hausdorffMeasure_image_le (Nat.cast_nonneg m))
      rw [hS_null, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    exact ⟨U, hU_open, hx₀U, hUE_null⟩
  choose U hU_open hxU hU_null using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hE_sub : E ⊆ ⋃ x ∈ t, (U x ∩ E) := fun y hy => by
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact mem_iUnion₂.mpr ⟨x, hxt, hyU, hy⟩
  have hle : (Measure.hausdorffMeasure (m : ℝ) : Measure M) E ≤
      ∑ x ∈ t, (Measure.hausdorffMeasure (m : ℝ) : Measure M) (U x ∩ E) :=
    (measure_mono hE_sub).trans (measure_biUnion_finset_le t fun x => U x ∩ E)
  simp only [hU_null, Finset.sum_const_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

end ManifoldSetup

end

end OMA.Mo437584H2

theorem OMA.r383_H2 : OMA.R_mo_437584_R1.H2 := by
  intro m M _ _ _ _ _ _ _ _ _ _ hm
  exact ⟨OMA.Mo437584H2.isFiniteMeasure_hausdorffMeasure,
    fun _ _ hab => OMA.Mo437584H2.ae_dist_ne_bisector hm hab⟩

end R383_H2

/- ===== verbatim: proofs/mo-437584.R1.H4.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H4

/-!
# Brouwer on the ball of Voronoi mass perturbations

This specializes harfe's finite-dimensional compact-convex fixed-point theorem to
the closed sup-norm ball. The pinned-version proof below is reused from the
project's proofs/mo-309804.lean, adapted from
https://github.com/harfe/fixed-point-theorems-lean4 . Its license follows.
-/

namespace Voronoi437584Brouwer
/-
Brouwer and Kakutani fixed-point theorems, adapted from harfe/fixed-point-theorems-lean4,
commit 0684d5803ab318f7c02b0878928bc0cd0d655d9d.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

section

open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section

open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section

open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end

section

/-
some helper lemmas involving homeomorphisms.
-/


lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section

/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/


theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end
end Voronoi437584Brouwer

theorem OMA.r383_H4 : OMA.R_mo_437584_R1.H4 := by
  intro n r hr f
  exact Voronoi437584Brouwer.brouwer_fixed_point (Metric.closedBall (0 : Fin n → ℝ) r)
    (convex_closedBall _ _) (isCompact_closedBall _ _) ⟨0, Metric.mem_closedBall_self hr.le⟩ f

end R383_H4

/- ===== verbatim: proofs/mo-437584.R1.H3.lean (import lines dropped, final theorem renamed) ===== -/
section R383_H3

-- Credit: @longvvy

/-!
Equal-volume ordinary Voronoi cells by first variation (step H3).
-/

namespace HeliumH3
open Filter Set Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

/-! ### Section 1: Continuous-map operators and `C¹` Nemytskii composition -/

abbrev UI := unitInterval

def projUI (t : ℝ) : UI := projIcc 0 1 zero_le_one t

@[simp] lemma projUI_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (projUI t : ℝ) = t := by
  simp [projUI, projIcc_of_mem zero_le_one ht]

@[simp] lemma projUI_coe (t : UI) : projUI (t : ℝ) = t := by
  simp [projUI]

lemma continuous_projUI : Continuous projUI := continuous_projIcc (h := zero_le_one)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def constCM : E →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ContinuousMap.const UI v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr fun _ => le_rfl)

@[simp] lemma constCM_apply (v : E) (t : UI) : constCM v t = v := rfl

def evalCM (t : UI) : C(UI, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => f t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      rw [one_mul]
      exact ContinuousMap.norm_coe_le_norm f t)

@[simp] lemma evalCM_apply (t : UI) (f : C(UI, E)) : evalCM t f = f t := rfl

def applyCMInner {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : C(UI, X →L[ℝ] Y)) :
    C(UI, X) →L[ℝ] C(UI, Y) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩
      map_add' := fun h₁ h₂ => by ext t; simp
      map_smul' := fun c h => by ext t; simp }
    ‖A‖ (fun h =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        calc ‖A t (h t)‖ ≤ ‖A t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
              (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg (h t)) (norm_nonneg A))

@[simp] lemma applyCMInner_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : C(UI, X →L[ℝ] Y)) (h : C(UI, X)) (t : UI) :
    applyCMInner A h t = A t (h t) := rfl

def applyCM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    C(UI, X →L[ℝ] Y) →L[ℝ] C(UI, X) →L[ℝ] C(UI, Y) :=
  LinearMap.mkContinuous
    { toFun := fun A : C(UI, X →L[ℝ] Y) => applyCMInner A
      map_add' := fun A₁ A₂ => by
        apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t
        simp [applyCMInner]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t
        simp [applyCMInner] }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (applyCMInner (X := X) (Y := Y) A) (norm_nonneg A) fun h => ?_
      exact (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        calc ‖A t (h t)‖ ≤ ‖A t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ * ‖h‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
              (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg (h t)) (norm_nonneg A))

@[simp] lemma applyCM_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : C(UI, X →L[ℝ] Y)) (h : C(UI, X)) (t : UI) :
    applyCM A h t = A t (h t) := rfl

def intFun (f : C(UI, E)) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, f (projUI s)

lemma hasDerivAt_intFun_real [CompleteSpace E] (f : C(UI, E)) (t : ℝ) :
    HasDerivAt (intFun f) (f (projUI t)) t := by
  have hc : Continuous (fun s : ℝ => f (projUI s)) := f.continuous.comp continuous_projUI
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt

lemma hasDerivAt_intFun [CompleteSpace E] (f : C(UI, E)) (t : UI) :
    HasDerivAt (intFun f) (f t) (t : ℝ) := by
  simpa [projUI_coe] using hasDerivAt_intFun_real f (t : ℝ)

lemma continuous_intFun [CompleteSpace E] (f : C(UI, E)) : Continuous (intFun f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_intFun_real f t).continuousAt

def intOp [CompleteSpace E] : C(UI, E) →L[ℝ] C(UI, E) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => intFun f t, (continuous_intFun f).comp continuous_subtype_val⟩
      map_add' := fun f₁ f₂ => by
        ext t
        have h₁ := (f₁.continuous.comp continuous_projUI).intervalIntegrable (μ := volume) 0 (t : ℝ)
        have h₂ := (f₂.continuous.comp continuous_projUI).intervalIntegrable (μ := volume) 0 (t : ℝ)
        exact intervalIntegral.integral_add h₁ h₂
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => ?_
      change ‖∫ s in (0 : ℝ)..(t : ℝ), f (projUI s)‖ ≤ ‖f‖
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), f (projUI s)‖
          ≤ ‖f‖ * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
              ContinuousMap.norm_coe_le_norm f (projUI s)
        _ ≤ ‖f‖ * 1 := by
            gcongr
            rw [sub_zero, abs_of_nonneg t.2.1]
            exact t.2.2
        _ = ‖f‖ := mul_one _)

@[simp] lemma intOp_apply [CompleteSpace E] (f : C(UI, E)) (t : UI) :
    intOp f t = ∫ s in (0 : ℝ)..(t : ℝ), f (projUI s) := rfl

lemma intOp_eval_zero [CompleteSpace E] (f : C(UI, E)) : intOp f 0 = 0 := by
  change ∫ s in (0 : ℝ)..(0 : ℝ), f (projUI s) = 0
  exact intervalIntegral.integral_same

open scoped Classical in
def compCM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set X) (F : X → Y) (u : C(UI, X)) : C(UI, Y) :=
  if h : (∀ t : UI, u t ∈ U) ∧ ContinuousOn F U then
    ⟨fun t => F (u t), h.2.comp_continuous u.continuous h.1⟩
  else 0

lemma compCM_apply_of_mem {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} {F : X → Y} (hFc : ContinuousOn F U) {u : C(UI, X)}
    (hu : ∀ t : UI, u t ∈ U) (t : UI) :
    compCM U F u t = F (u t) := by
  simp [compCM, hu, hFc]

lemma isOpen_mem_forall_UI {X : Type*} [NormedAddCommGroup X] {U : Set X} (hU : IsOpen U) :
    IsOpen {u : C(UI, X) | ∀ t : UI, u t ∈ U} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have hsub : range u ⊆ U := by
    rintro _ ⟨t, rfl⟩
    exact hu t
  obtain ⟨r, hr, hball⟩ := (isCompact_range u.continuous).exists_cthickening_subset_open hU hsub
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv t
  apply hball
  exact Metric.mem_cthickening_of_dist_le (v t) (u t) r (range u) (mem_range_self t)
    (by
      rw [dist_eq_norm]
      have hle : ‖v t - u t‖ ≤ ‖v - u‖ := ContinuousMap.norm_coe_le_norm (v - u) t
      have hlt : ‖v - u‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      exact hle.trans hlt.le)

lemma exists_uniform_cont_UI {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {U : Set X} (hU : IsOpen U) {G : X → Y} (hG : ContinuousOn G U)
    {u₀ : C(UI, X)} (hu₀ : ∀ t : UI, u₀ t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : UI, ∀ x, dist x (u₀ t) < δ → x ∈ U ∧ dist (G x) (G (u₀ t)) < ε := by
  have hcov : ∀ t : UI, ∃ d > 0, Metric.ball (u₀ t) (2 * d) ⊆ U ∧
      ∀ x ∈ Metric.ball (u₀ t) (2 * d), ∀ y ∈ Metric.ball (u₀ t) (2 * d),
        dist (G x) (G y) < ε := by
    intro t
    have hcont : ContinuousAt G (u₀ t) := hG.continuousAt (hU.mem_nhds (hu₀ t))
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.isOpen_iff.mp hU (u₀ t) (hu₀ t)
    refine ⟨min d₁ d₂ / 2, by positivity, ?_, ?_⟩
    · intro x hx
      apply h₂
      simp only [Metric.mem_ball] at hx ⊢
      linarith [min_le_right d₁ d₂]
    · intro x hx y hy
      have hx' : dist x (u₀ t) < d₁ := by
        simp only [Metric.mem_ball] at hx; linarith [min_le_left d₁ d₂]
      have hy' : dist y (u₀ t) < d₁ := by
        simp only [Metric.mem_ball] at hy; linarith [min_le_left d₁ d₂]
      calc dist (G x) (G y) ≤ dist (G x) (G (u₀ t)) + dist (G (u₀ t)) (G y) := dist_triangle _ _ _
        _ = dist (G x) (G (u₀ t)) + dist (G y) (G (u₀ t)) := by rw [dist_comm (G (u₀ t))]
        _ < ε / 2 + ε / 2 := add_lt_add (h₁ hx') (h₁ hy')
        _ = ε := add_halves ε
  choose d hd hball hdist using hcov
  have hopen_cov : range u₀ ⊆ ⋃ t : UI, Metric.ball (u₀ t) (d t) := by
    rintro _ ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hd t)⟩
  obtain ⟨S, hS⟩ := (isCompact_range u₀.continuous).elim_finite_subcover
    (fun t : UI => Metric.ball (u₀ t) (d t)) (fun _ => Metric.isOpen_ball) hopen_cov
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hS (mem_range_self (0 : UI)))
    exact ⟨t, ht⟩
  let δ := S.inf' hne d
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun t _ => hd t
  refine ⟨δ, hδ, fun t x hx => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hS (mem_range_self t))
  have hδs : δ ≤ d s := Finset.inf'_le d hs
  have hxs : x ∈ Metric.ball (u₀ s) (2 * d s) := by
    rw [Metric.mem_ball] at hts ⊢
    linarith [dist_triangle x (u₀ t) (u₀ s)]
  have hts' : u₀ t ∈ Metric.ball (u₀ s) (2 * d s) := by
    rw [Metric.mem_ball] at hts ⊢
    linarith [hd s]
  exact ⟨hball s hxs, hdist s x hxs (u₀ t) hts'⟩

lemma contDiffAt_compCM_one {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {F : X → Y} (hF : ContDiffOn ℝ 1 F U)
    {u₀ : C(UI, X)} (hu₀ : ∀ t : UI, u₀ t ∈ U) :
    ContDiffAt ℝ 1 (compCM U F) u₀ := by
  have hFc : ContinuousOn F U := hF.continuousOn
  have hDFc : ContinuousOn (fderiv ℝ F) U := by
    intro x hx
    exact ((hF.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let V : Set C(UI, X) := {u : C(UI, X) | ∀ t : UI, u t ∈ U}
  have hopen : V ∈ 𝓝 u₀ := (isOpen_mem_forall_UI hU).mem_nhds hu₀
  have hhas : ∀ u ∈ V,
      HasFDerivAt (compCM U F) (applyCM (compCM U (fderiv ℝ F) u)) u := by
    intro u hu
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hclose⟩ := exists_uniform_cont_UI hU hDFc hu hc
    filter_upwards [Metric.ball_mem_nhds (0 : C(UI, X)) hδ] with h hh
    have hh' : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have huh : ∀ t : UI, (u + h) t ∈ U := fun t =>
      (hclose t (u t + h t) (by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact (ContinuousMap.norm_coe_le_norm h t).trans_lt hh')).1
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    change ‖compCM U F (u + h) t - compCM U F u t - applyCM (compCM U (fderiv ℝ F) u) h t‖
      ≤ c * ‖h‖
    rw [compCM_apply_of_mem hFc huh t, compCM_apply_of_mem hFc hu t,
      applyCM_apply, compCM_apply_of_mem hDFc hu t]
    let g : ℝ → Y := fun s => F (u t + s • h t) - s • fderiv ℝ F (u t) (h t)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)) s := by
      intro s hs
      have hmem : u t + s • h t ∈ U := (hclose t (u t + s • h t) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        calc s * ‖h t‖ ≤ 1 * ‖h‖ := mul_le_mul hs.2 (ContinuousMap.norm_coe_le_norm h t)
              (norm_nonneg _) zero_le_one
          _ = ‖h‖ := one_mul _
          _ < δ := hh')).1
      have hFd : HasFDerivAt F (fderiv ℝ F (u t + s • h t)) (u t + s • h t) :=
        ((hF.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => u t + s • h t) (h t) s := by
        simpa using (hasDerivAt_id s).smul_const (h t) |>.const_add (u t)
      have hlin : HasDerivAt (fun s : ℝ => s • fderiv ℝ F (u t) (h t))
          (fderiv ℝ F (u t) (h t)) s := by
        simpa using (hasDerivAt_id s).smul_const (fderiv ℝ F (u t) (h t))
      change HasDerivAt ((F ∘ fun s : ℝ => u t + s • h t) -
        fun s : ℝ => s • fderiv ℝ F (u t) (h t)) _ s
      simpa using (hFd.comp_hasDerivAt s hline).sub hlin
    have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)‖ ≤ c * ‖h‖ := by
      intro s hs
      have hdist_DF : dist (fderiv ℝ F (u t + s • h t)) (fderiv ℝ F (u t)) < c :=
        (hclose t (u t + s • h t) (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
          calc s * ‖h t‖ ≤ 1 * ‖h‖ := mul_le_mul hs.2 (ContinuousMap.norm_coe_le_norm h t)
                (norm_nonneg _) zero_le_one
            _ = ‖h‖ := one_mul _
            _ < δ := hh')).2
      calc ‖(fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t)‖
          ≤ ‖fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)‖ * ‖h t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖h‖ := mul_le_mul (by rw [← dist_eq_norm]; exact hdist_DF.le)
            (ContinuousMap.norm_coe_le_norm h t) (norm_nonneg _) hc.le
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g)
      (f' := fun s => (fderiv ℝ F (u t + s • h t) - fderiv ℝ F (u t)) (h t))
      (fun s hs => (hseg s hs).hasDerivWithinAt)
      (fun s hs => hbound s hs)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hgeq : g 1 - g 0 = F (u t + h t) - F (u t) - fderiv ℝ F (u t) (h t) := by
      simp only [g, one_smul, zero_smul, add_zero, sub_zero]
      abel
    rw [hgeq] at hmv
    simpa [one_mul, sub_zero] using hmv
  have hcont_fderiv : ContinuousOn (fun u => applyCM (compCM U (fderiv ℝ F) u)) V := by
    intro u₁ hu₁
    refine ContinuousAt.continuousWithinAt ?_
    have hcont_comp : ContinuousAt (compCM U (fderiv ℝ F)) u₁ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ := exists_uniform_cont_UI hU hDFc hu₁ (half_pos hε)
      refine ⟨δ, hδ, fun u hu => ?_⟩
      have hu' : ∀ t : UI, u t ∈ U := fun t =>
        (hclose t (u t) (by
          rw [dist_eq_norm]
          exact (ContinuousMap.norm_coe_le_norm (u - u₁) t).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).1
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t => ?_)
        (half_lt_self hε)
      change ‖compCM U (fderiv ℝ F) u t - compCM U (fderiv ℝ F) u₁ t‖ ≤ ε / 2
      rw [compCM_apply_of_mem hDFc hu' t, compCM_apply_of_mem hDFc hu₁ t, ← dist_eq_norm]
      exact (hclose t (u t) (by
        rw [dist_eq_norm]
        exact (ContinuousMap.norm_coe_le_norm (u - u₁) t).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hu))).2.le
    exact applyCM.continuous.continuousAt.comp hcont_comp
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_cast]
  rw [contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun u => applyCM (compCM U (fderiv ℝ F) u), ⟨V, hopen, hhas⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨V, hopen, hcont_fderiv⟩

/-! ### Section 2: Symmetric positive-definite metric operator, Christoffel symbols, exponential map, and Gauss lemma -/

section LocalMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma metricOp_bounds_on_ball {Ω : Set F} {G : F → F →L[ℝ] F}
    {x₀ : F} (hx₀ : x₀ ∈ Ω) (hΩ : IsOpen Ω)
    (hG_c : ContinuousOn G Ω) (hG_pos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) :
    ∃ r > 0, ∃ m > 0, ∃ M > 0, Metric.closedBall x₀ r ⊆ Ω ∧
      ∀ x ∈ Metric.closedBall x₀ r, ∀ v : F,
        m * ‖v‖ ^ 2 ≤ ⟪G x v, v⟫ ∧ ⟪G x v, v⟫ ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let r := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  have hcb : Metric.closedBall x₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hsub₁
  by_cases hnt : Nontrivial F
  · let K : Set (F × F) := Metric.closedBall x₀ r ×ˢ Metric.sphere (0 : F) 1
    have hKc : IsCompact K :=
      (isCompact_closedBall x₀ r).prod (isCompact_sphere (0 : F) 1)
    have hKne : K.Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : F)
      exact ⟨(x₀, ‖v‖⁻¹ • v), Metric.mem_closedBall_self hr.le, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    let φ : F × F → ℝ := fun p => ⟪G p.1 p.2, p.2⟫
    have hφc : ContinuousOn φ K := by
      intro p hp
      have hgp : ContinuousAt G p.1 := hG_c.continuousAt (hΩ.mem_nhds (hcb hp.1))
      exact ((hgp.comp continuousAt_fst).clm_apply continuousAt_snd).inner continuousAt_snd
        |>.continuousWithinAt
    obtain ⟨p₁, hp₁, hmin⟩ := hKc.exists_isMinOn hKne hφc
    obtain ⟨p₂, hp₂, hmax⟩ := hKc.exists_isMaxOn hKne hφc
    have hne₁ : p₁.2 ≠ 0 := by intro h; have := hp₁.2; simp [h] at this
    have hm : 0 < φ p₁ := hG_pos p₁.1 (hcb hp₁.1) p₁.2 hne₁
    have hM : 0 < φ p₂ := lt_of_lt_of_le hm (hmin hp₂)
    refine ⟨r, hr, φ p₁, hm, φ p₂, hM, hcb, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      have h1 : φ p₁ ≤ ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ := hmin (a := (x, ‖v‖⁻¹ • v)) ⟨hx, hu⟩
      have h2 : ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ ≤ φ p₂ := hmax (a := (x, ‖v‖⁻¹ • v)) ⟨hx, hu⟩
      have heq : ⟪G x (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ = (‖v‖ ^ 2)⁻¹ * ⟪G x v, v⟫ := by
        simp [map_smul, inner_smul_left, inner_smul_right, sq, mul_assoc]
      have hpos : 0 < ‖v‖ ^ 2 := by positivity
      rw [heq] at h1 h2
      constructor
      · have := mul_le_mul_of_nonneg_right h1 hpos.le
        field_simp at this; linarith
      · have := mul_le_mul_of_nonneg_right h2 hpos.le
        field_simp at this; linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨r, hr, 1, one_pos, 1, one_pos, hcb, fun x _ v => ?_⟩
    have : v = 0 := Subsingleton.elim v 0
    simp [this]

/-- Convert a continuous bilinear form on `F` to a continuous linear operator via Riesz duality. -/
def metricOp (b : F →L[ℝ] F →L[ℝ] ℝ) : F →L[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearMap.comp b

def metricOpCLM : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := metricOp
      map_add' := fun b₁ b₂ => by ext v; simp [metricOp]
      map_smul' := fun c b => by ext v; simp [metricOp] }
    1 (fun b => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun v => ?_
      change ‖(InnerProductSpace.toDual ℝ F).symm (b v)‖ ≤ ‖b‖ * ‖v‖
      rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
      exact ContinuousLinearMap.le_opNorm b v)

@[simp] lemma inner_metricOp (b : F →L[ℝ] F →L[ℝ] ℝ) (v w : F) :
    ⟪metricOp b v, w⟫ = b v w := by
  simp [metricOp, InnerProductSpace.toDual_symm_apply]

lemma isInvertible_of_pos_op {T : F →L[ℝ] F} (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪T v, v⟫) :
    T.IsInvertible := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hp := hpos v hne
    rw [hv, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  have hbij : Function.Bijective T :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-- Swap arguments of a depth-2 operator derivative `D : F →L[ℝ] (F →L[ℝ] F)`. -/
def flipInner (D : F →L[ℝ] F →L[ℝ] F) (v : F) : F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun u => D u v
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun c u => by simp }
    (‖D‖ * ‖v‖) (fun u =>
      calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

def flipOp (D : F →L[ℝ] F →L[ℝ] F) : F →L[ℝ] F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := flipInner D
      map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun u => by simp [flipInner]
      map_smul' := fun c v => ContinuousLinearMap.ext fun u => by simp [flipInner] }
    ‖D‖ (fun v =>
      ContinuousLinearMap.opNorm_le_bound (flipInner D v)
        (mul_nonneg (norm_nonneg D) (norm_nonneg v)) fun u =>
        calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

def flipCLM : (F →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun D : F →L[ℝ] F →L[ℝ] F => flipOp D
      map_add' := fun D₁ D₂ => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun u => by simp [flipOp, flipInner]
      map_smul' := fun c D => ContinuousLinearMap.ext fun v =>
        ContinuousLinearMap.ext fun u => by simp [flipOp, flipInner] }
    1 (fun D => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (flipOp D) (norm_nonneg D) fun v => ?_
      change ‖flipOp D v‖ ≤ ‖D‖ * ‖v‖
      refine ContinuousLinearMap.opNorm_le_bound (flipInner D v)
        (mul_nonneg (norm_nonneg D) (norm_nonneg v)) fun u => ?_
      calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖D‖ * ‖v‖ * ‖u‖ := by ring)

omit [FiniteDimensional ℝ F] in
@[simp] lemma flipCLM_apply (D : F →L[ℝ] F →L[ℝ] F) (v u : F) :
    flipCLM D v u = D u v := by
  simp [flipCLM, flipOp, flipInner]

/-- Adjoint of `A : F →L[ℝ] F` applied to `v : F`, packaged as a `CLM`! -/
def adjointApply (A : F →L[ℝ] F) (v : F) : F :=
  (InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)

@[simp] lemma inner_adjointApply (A : F →L[ℝ] F) (v u : F) :
    ⟪adjointApply A v, u⟫ = ⟪A u, v⟫ := by
  simp [adjointApply, InnerProductSpace.toDual_symm_apply, real_inner_comm]

def adjointCLM : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
  let mk (A : F →L[ℝ] F) : F →L[ℝ] F :=
    LinearMap.mkContinuous
      { toFun := adjointApply A
        map_add' := fun v₁ v₂ => by
          apply ext_inner_right ℝ; intro u
          simp [inner_add_right, inner_add_left]
        map_smul' := fun c v => by
          apply ext_inner_right ℝ; intro u
          simp [inner_smul_right, inner_smul_left] }
      ‖A‖ (fun v => by
        change ‖(InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)‖ ≤ ‖A‖ * ‖v‖
        rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => ?_
        calc ‖⟪v, A u⟫‖ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring)
  LinearMap.mkContinuous
    { toFun := mk
      map_add' := fun A₁ A₂ => by
        ext v; apply ext_inner_right ℝ; intro u
        change ⟪adjointApply (A₁ + A₂) v, u⟫ = ⟪adjointApply A₁ v + adjointApply A₂ v, u⟫
        simp [inner_add_left]
      map_smul' := fun c A => by
        ext v; apply ext_inner_right ℝ; intro u
        change ⟪adjointApply (c • A) v, u⟫ = ⟪c • adjointApply A v, u⟫
        simp [inner_smul_left] }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound (mk A) (norm_nonneg A) fun v => ?_
      change ‖(InnerProductSpace.toDual ℝ F).symm ((innerSL ℝ v).comp A)‖ ≤ ‖A‖ * ‖v‖
      rw [(InnerProductSpace.toDual ℝ F).symm.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun u => ?_
      calc ‖⟪v, A u⟫‖ ≤ ‖v‖ * ‖A u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ = ‖A‖ * ‖v‖ * ‖u‖ := by ring)

@[simp] lemma adjointCLM_apply (A : F →L[ℝ] F) (v : F) :
    adjointCLM A v = adjointApply A v := by
  simp [adjointCLM]

/-- Christoffel quadratic map `q(x, v) = Γ(x)(v, v)` associated to a metric operator `G`. -/
def christoffelQuad (G : F → F →L[ℝ] F) (x v : F) : F :=
  (G x).inverse (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v)

lemma inner_christoffelQuad {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v u : F) :
    ⟪G x (christoffelQuad G x v), u⟫ =
      ⟪fderiv ℝ G x v v, u⟫ - (2 : ℝ)⁻¹ * ⟪fderiv ℝ G x u v, v⟫ := by
  obtain ⟨e, he⟩ := isInvertible_of_pos_op hpos
  have hinv : (G x).inverse = e.symm.toContinuousLinearMap := by
    rw [← he]
    exact ContinuousLinearMap.inverse_equiv e
  rw [christoffelQuad, hinv, ← he]
  have happ : (e : F →L[ℝ] F) ((e.symm : F →L[ℝ] F)
      (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v)) =
      fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v :=
    e.apply_symm_apply _
  rw [happ, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    adjointCLM_apply, inner_adjointApply, flipCLM_apply]

lemma christoffelQuad_smul (G : F → F →L[ℝ] F) (x : F) (c : ℝ) (v : F) :
    christoffelQuad G x (c • v) = (c ^ 2) • christoffelQuad G x v := by
  have hrhs : fderiv ℝ G x (c • v) (c • v) -
      (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) (c • v)) (c • v) =
      (c ^ 2) • (fderiv ℝ G x v v - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) v) v) := by
    simp only [map_smul, smul_apply, smul_sub, smul_smul]
    rw [show c * c = c ^ 2 by ring, show (2 : ℝ)⁻¹ * c ^ 2 = c ^ 2 * (2 : ℝ)⁻¹ by ring]
  change (G x).inverse (fderiv ℝ G x (c • v) (c • v) -
    (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G x) (c • v)) (c • v)) = _
  rw [hrhs, map_smul]
  rfl

lemma contDiffOn_christoffelQuad {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) :
    ContDiffOn ℝ 1 (fun p : F × F => christoffelQuad G p.1 p.2) (Ω ×ˢ univ) := by
  intro p hp
  have hp1 : p.1 ∈ Ω := hp.1
  have hinv_diff : ContDiffAt ℝ 1 (fun x => (G x).inverse) p.1 := by
    have hM : ContDiffAt ℝ 1 G p.1 := (hG.contDiffAt (hΩ.mem_nhds hp1)).of_le (by norm_cast)
    exact (isInvertible_of_pos_op (hpos p.1 hp1)).contDiffAt_map_inverse.comp p.1 hM
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) p.1 :=
    (hG.contDiffAt (hΩ.mem_nhds hp1)).fderiv_right (m := 1) (by norm_cast)
  have h1 : ContDiffAt ℝ 1 (fun q : F × F => fderiv ℝ G q.1 q.2 q.2) p :=
    ((hDG.comp p contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  have h2 : ContDiffAt ℝ 1 (fun q : F × F =>
      adjointCLM (flipCLM (fderiv ℝ G q.1) q.2) q.2) p := by
    have hflip_cd : ContDiff ℝ 1 (flipCLM (F := F) : (F →L[ℝ] F →L[ℝ] F) → (F →L[ℝ] F →L[ℝ] F)) :=
      contDiff_one_iff_fderiv.mpr ⟨(flipCLM (F := F)).differentiable, by
        have h : fderiv ℝ (flipCLM (F := F) : (F →L[ℝ] F →L[ℝ] F) → (F →L[ℝ] F →L[ℝ] F)) =
            fun _ => flipCLM (F := F) :=
          funext fun x => (flipCLM (F := F)).hasFDerivAt.fderiv
        rw [h]; exact continuous_const⟩
    have hflip1 : ContDiffAt ℝ 1 (fun q : F × F => flipCLM (fderiv ℝ G q.1)) p :=
      hflip_cd.contDiffAt.comp p (hDG.comp p contDiffAt_fst)
    have hflip : ContDiffAt ℝ 1 (fun q : F × F => flipCLM (fderiv ℝ G q.1) q.2) p :=
      hflip1.clm_apply contDiffAt_snd
    have hadj_cd : ContDiff ℝ 1 (adjointCLM (F := F) : (F →L[ℝ] F) → (F →L[ℝ] F)) :=
      contDiff_one_iff_fderiv.mpr ⟨(adjointCLM (F := F)).differentiable, by
        have h : fderiv ℝ (adjointCLM (F := F) : (F →L[ℝ] F) → (F →L[ℝ] F)) =
            fun _ => adjointCLM (F := F) :=
          funext fun x => (adjointCLM (F := F)).hasFDerivAt.fderiv
        rw [h]; exact continuous_const⟩
    exact (hadj_cd.contDiffAt.comp p hflip).clm_apply contDiffAt_snd
  have hrhs : ContDiffAt ℝ 1 (fun q : F × F =>
      fderiv ℝ G q.1 q.2 q.2 - (2 : ℝ)⁻¹ • adjointCLM (flipCLM (fderiv ℝ G q.1) q.2) q.2) p :=
    h1.sub (h2.const_smul (2 : ℝ)⁻¹)
  exact ((hinv_diff.comp p contDiffAt_fst).clm_apply hrhs).contDiffWithinAt

lemma hasFDerivAt_christoffelQuad_zero {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (x₀ : F) (hx₀ : x₀ ∈ Ω) :
    HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2) (0 : F × F →L[ℝ] F) (x₀, 0) := by
  have hd : ContDiffAt ℝ 1 (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) :=
    (contDiffOn_christoffelQuad hΩ hG hpos).contDiffAt
      ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
  have hzero : ∀ x : F, christoffelQuad G x 0 = 0 := by intro x; simp [christoffelQuad]
  have hf := (hd.differentiableAt one_ne_zero).hasFDerivAt
  suffices fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) = 0 by
    rwa [this] at hf
  apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩
  have h1 : fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) (dx, 0) = 0 := by
    have hx_d : HasDerivAt (fun s : ℝ => x₀ + s • dx) dx 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x₀
    have hline : HasDerivAt (fun s : ℝ => (x₀ + s • dx, (0 : F))) (dx, 0) 0 :=
      hx_d.prodMk (hasDerivAt_const (0 : ℝ) (0 : F))
    have hf' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
        (fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0))
        (x₀ + (0 : ℝ) • dx, (0 : F)) := by simpa using hf
    have hc := hf'.comp_hasDerivAt 0 hline
    have hconst : (fun p : F × F => christoffelQuad G p.1 p.2) ∘
        (fun s : ℝ => (x₀ + s • dx, (0 : F))) = fun _ => 0 :=
      funext fun s => hzero _
    exact hc.unique (by rw [hconst]; exact hasDerivAt_const 0 0)
  have h2 : fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0) (0, dv) = 0 := by
    have hv_d : HasDerivAt (fun s : ℝ => s • dv) dv 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const dv
    have hline : HasDerivAt (fun s : ℝ => (x₀, s • dv)) (0, dv) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).prodMk hv_d
    have hf' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
        (fderiv ℝ (fun p : F × F => christoffelQuad G p.1 p.2) (x₀, 0))
        (x₀, (0 : ℝ) • dv) := by simpa using hf
    have hc := hf'.comp_hasDerivAt 0 hline
    have hquad : (fun p : F × F => christoffelQuad G p.1 p.2) ∘ (fun s : ℝ => (x₀, s • dv)) =
        fun s : ℝ => (s ^ 2) • christoffelQuad G x₀ dv :=
      funext fun s => christoffelQuad_smul G x₀ s dv
    have hd_quad : HasDerivAt (fun s : ℝ => (s ^ 2) • christoffelQuad G x₀ dv) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (christoffelQuad G x₀ dv)
    exact hc.unique (by rw [hquad]; exact hd_quad)
  have hsplit : (dx, dv) = (dx, (0 : F)) + ((0 : F), dv) := by simp
  rw [hsplit, map_add, h1, h2, add_zero]
  rfl

def pairCM : C(UI, F) × C(UI, F) →L[ℝ] C(UI, F × F) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => (p.1 t, p.2 t), p.1.continuous.prodMk p.2.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun t =>
        max_le_max (ContinuousMap.norm_coe_le_norm p.1 t) (ContinuousMap.norm_coe_le_norm p.2 t))

omit [FiniteDimensional ℝ F] in
@[simp] lemma pairCM_apply (p : C(UI, F) × C(UI, F)) (t : UI) :
    pairCM p t = (p.1 t, p.2 t) := rfl

/-- Geodesic operator whose zero locus gives geodesics `γ(t) = p + ∫₀ᵗ w`, `w(t) = v - ∫₀ᵗ Γ(γ, w)`. -/
def geodOp [CompleteSpace F] (Ω : Set F) (G : F → F →L[ℝ] F)
    (z : F × F × C(UI, F) × C(UI, F)) : F × F × C(UI, F) × C(UI, F) :=
  (z.1, z.2.1, z.2.2.1 - constCM z.1 - intOp z.2.2.2,
    z.2.2.2 - constCM z.2.1 +
      intOp (compCM (Ω ×ˢ univ) (fun q : F × F => christoffelQuad G q.1 q.2)
        (pairCM (z.2.2.1, z.2.2.2))))

/-- Linearization of `geodOp` at `(x₀, 0, const x₀, 0)` as a `ContinuousLinearEquiv`. -/
def geodLinEquiv [CompleteSpace F] :
    (F × F × C(UI, F) × C(UI, F)) ≃L[ℝ] (F × F × C(UI, F) × C(UI, F)) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun z => (z.1, z.2.1, z.2.2.1 - constCM z.1 - intOp z.2.2.2,
        z.2.2.2 - constCM z.2.1)
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp; abel
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp [smul_sub]
      cont := by fun_prop }
    { toFun := fun z => (z.1, z.2.1, z.2.2.1 + constCM z.1 + intOp (z.2.2.2 + constCM z.2.1),
        z.2.2.2 + constCM z.2.1)
      map_add' := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp; abel
      map_smul' := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
        · ext t; simp [smul_add]
      cont := by fun_prop }
    (fun z => by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext t; simp [map_add, map_sub]; abel
      · ext t; simp)
    (fun z => by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext t; simp [map_add]; abel
      · ext t; simp)

def shearEquiv : (F × F) ≃L[ℝ] (F × F) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun pv : F × F => (pv.1, pv.1 + pv.2)
      map_add' := fun _ _ => by ext <;> simp; abel
      map_smul' := fun _ _ => by ext <;> simp
      cont := by fun_prop }
    { toFun := fun pq : F × F => (pq.1, pq.2 - pq.1)
      map_add' := fun _ _ => by ext <;> simp; abel
      map_smul' := fun _ _ => by ext <;> simp [smul_sub]
      cont := by fun_prop }
    (fun _ => by ext <;> simp)
    (fun _ => by ext <;> simp)

/-- Main Euclidean local Riemannian geometry package around `x₀ ∈ Ω`. -/
structure LocalExpData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (Ω : Set F) (G : F → F →L[ℝ] F) (x₀ : F) where
  δ : ℝ
  ε : ℝ
  r : ℝ
  hδ : 0 < δ
  hε : 0 < ε
  hr : 0 < r
  hr_le_δ : r ≤ δ
  geod : F × F → C(UI, F)
  vel : F × F → C(UI, F)
  expMap : F × F → F
  invMap : F → F → F
  hgeod_mem : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    geod (p, v) t ∈ Ω
  hgeod_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    geod (p, v) t = p + ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s)
  hvel_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    vel (p, v) t = v - ∫ s in (0 : ℝ)..(t : ℝ),
      christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s))
  hgeod_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, geod (p, 0) t = p
  hscale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
    geod (p, lam • v) t =
      geod (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩
  hexp_eq : ∀ p v, expMap (p, v) = geod (p, v) 1
  hexp_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 (fun v' => expMap (p, v')) v
  hball_sub_δ : ∀ p ∈ Metric.ball x₀ r, ∀ v : F, ⟪G p v, v⟫ ≤ ε ^ 2 → v ∈ Metric.ball (0 : F) δ
  hspeed : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
    ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ = ⟪G p v, v⟫
  hleft_inv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    invMap p (expMap (p, v)) = v
  hright_inv : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    expMap (p, invMap p q) = q
  hinv_lt : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ⟪G p (invMap p q), invMap p q⟫ < ε ^ 2
  hopen_V : ∀ p ∈ Metric.ball x₀ r,
    IsOpen (expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}))
  hinv_c1_V : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ContDiffAt ℝ 1 (invMap p) q
  hr_sub_V : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ Metric.ball x₀ r,
    q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}) ∧
      ⟪G p (invMap p q), invMap p q⟫ < (ε / 2) ^ 2
  hgauss : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ w : F,
    ⟪G (expMap (p, v)) (fderiv ℝ (fun v' => expMap (p, v')) v v),
      fderiv ℝ (fun v' => expMap (p, v')) v w⟫ = ⟪G p v, w⟫
  hDf_inj : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    Function.Injective (fderiv ℝ (fun v' => expMap (p, v')) v)
  hradial : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    fderiv ℝ (fun v' => expMap (p, v')) v v = vel (p, v) 1
  hexp_c1_joint : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 expMap (p, v)
  hvel_c1_joint : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ContDiffAt ℝ 1 vel (p, v)
  hinv_c1_joint : ∀ p ∈ Metric.ball x₀ r, ∀ q ∈ expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}),
    ContDiffAt ℝ 1 (Function.uncurry invMap) (p, q)
  hDf_zero : ∀ p ∈ Metric.ball x₀ δ,
    fderiv ℝ (fun v' => expMap (p, v')) 0 = ContinuousLinearMap.id ℝ F
  hvel_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, vel (p, 0) t = 0
  hvel_scale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
    ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
    vel (p, lam • v) t =
      lam • vel (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩

set_option maxHeartbeats 800000 in
lemma exists_localExpData {Ω : Set F} (hΩ : IsOpen Ω)
    {G : F → F →L[ℝ] F} (hG : ContDiffOn ℝ 2 G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    {x₀ : F} (hx₀ : x₀ ∈ Ω) :
    Nonempty (LocalExpData Ω G x₀) := by
  let Z := F × F × C(UI, F) × C(UI, F)
  let z₀ : Z := (x₀, 0, constCM x₀, 0)
  have hQ_c1 : ContDiffOn ℝ 1 (fun q : F × F => christoffelQuad G q.1 q.2) (Ω ×ˢ univ) :=
    contDiffOn_christoffelQuad hΩ hG hpos
  have hpair_mem : ∀ t : UI, pairCM (constCM x₀, (0 : C(UI, F))) t ∈ Ω ×ˢ (univ : Set F) :=
    fun _ => ⟨hx₀, mem_univ _⟩
  let compQ : C(UI, F × F) → C(UI, F) :=
    compCM (Ω ×ˢ univ) (fun q : F × F => christoffelQuad G q.1 q.2)
  have hcomp_c1 : ContDiffAt ℝ 1 compQ (pairCM (constCM x₀, 0)) :=
    contDiffAt_compCM_one (hΩ.prod isOpen_univ) hQ_c1 hpair_mem
  have hgeodOp_c1 : ContDiffAt ℝ 1 (geodOp Ω G) z₀ := by
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.1) z₀ := contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun z : Z => z.2.1) z₀ := contDiffAt_fst.comp z₀ contDiffAt_snd
    have h3 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) z₀ :=
      contDiffAt_fst.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
    have h4 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.2) z₀ :=
      contDiffAt_snd.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
    have hc3 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1 - constCM z.1 - intOp z.2.2.2) z₀ :=
      (h3.sub ((constCM (E := F)).contDiff.contDiffAt.comp z₀ h1)).sub
        ((intOp (E := F)).contDiff.contDiffAt.comp z₀ h4)
    have hgw : ContDiffAt ℝ 1 (fun z : Z => pairCM (z.2.2.1, z.2.2.2)) z₀ :=
      (pairCM (F := F)).contDiff.contDiffAt.comp z₀ (h3.prodMk h4)
    have hQgw : ContDiffAt ℝ 1 (fun z : Z => compQ (pairCM (z.2.2.1, z.2.2.2))) z₀ :=
      hcomp_c1.comp (f := fun z : Z => pairCM (z.2.2.1, z.2.2.2)) z₀ hgw
    have hc4 : ContDiffAt ℝ 1 (fun z : Z =>
        z.2.2.2 - constCM z.2.1 + intOp (compQ (pairCM (z.2.2.1, z.2.2.2)))) z₀ :=
      (h4.sub ((constCM (E := F)).contDiff.contDiffAt.comp z₀ h2)).add
        ((intOp (E := F)).contDiff.contDiffAt.comp z₀ hQgw)
    exact h1.prodMk (h2.prodMk (hc3.prodMk hc4))
  have hgeodOp_fderiv : HasFDerivAt (geodOp Ω G) (geodLinEquiv (F := F) : Z →L[ℝ] Z) z₀ := by
    have hQ0 := hasFDerivAt_christoffelQuad_zero hΩ hG hpos x₀ hx₀
    have hcomp_fderiv : HasFDerivAt compQ (0 : C(UI, F × F) →L[ℝ] C(UI, F)) (pairCM (constCM x₀, 0)) := by
      have hfd := (hcomp_c1.differentiableAt one_ne_zero).hasFDerivAt
      suffices fderiv ℝ compQ (pairCM (constCM x₀, 0)) = 0 by rwa [this] at hfd
      have hopen : {u : C(UI, F × F) | ∀ t : UI, u t ∈ Ω ×ˢ (univ : Set F)} ∈
          𝓝 (pairCM (constCM x₀, 0)) :=
        (isOpen_mem_forall_UI (hΩ.prod isOpen_univ)).mem_nhds hpair_mem
      ext h t
      have hev : HasDerivAt (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h) t)
          (fderiv ℝ compQ (pairCM (constCM x₀, 0)) h t) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => pairCM (constCM x₀, 0) + s • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (pairCM (constCM x₀, 0))
        have hfd' : HasFDerivAt compQ (fderiv ℝ compQ (pairCM (constCM x₀, 0)))
            (pairCM (constCM x₀, 0) + (0 : ℝ) • h) := by simpa using hfd
        have h2 : HasDerivAt (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h))
            (fderiv ℝ compQ (pairCM (constCM x₀, 0)) h) 0 := by
          simpa [Function.comp_def] using hfd'.comp_hasDerivAt 0 h1
        exact (evalCM (E := F) t).hasFDerivAt.comp_hasDerivAt 0 h2
      have hev2 : HasDerivAt (fun s : ℝ =>
          christoffelQuad G (x₀ + s • (h t).1) (s • (h t).2)) 0 0 := by
        have hline : HasDerivAt (fun s : ℝ => (x₀, (0 : F)) + s • h t) (h t) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h t)).const_add (x₀, (0 : F))
        have hQ0' : HasFDerivAt (fun p : F × F => christoffelQuad G p.1 p.2)
            (0 : F × F →L[ℝ] F) ((x₀, (0 : F)) + (0 : ℝ) • h t) := by simpa using hQ0
        have hc := hQ0'.comp_hasDerivAt 0 hline
        simpa [Function.comp_def] using hc
      have hEq : (fun s : ℝ => compQ (pairCM (constCM x₀, 0) + s • h) t) =ᶠ[𝓝 0]
          (fun s : ℝ => christoffelQuad G (x₀ + s • (h t).1) (s • (h t).2)) := by
        have hcont : ContinuousAt (fun s : ℝ => pairCM (constCM x₀, 0) + s • h) 0 := by
          fun_prop
        filter_upwards [hcont.preimage_mem_nhds (by simpa using hopen)] with s hs
        have hs' : ∀ τ : UI, (pairCM (constCM x₀, 0) + s • h) τ ∈ Ω ×ˢ (univ : Set F) :=
          fun τ => ⟨hs τ.1 τ.2.1 τ.2.2, mem_univ _⟩
        rw [compCM_apply_of_mem hQ_c1.continuousOn hs' t]
        simp [pairCM]
      exact (hev.congr_of_eventuallyEq hEq.symm).unique hev2
    have h1 : HasFDerivAt (fun z : Z => z.1) (ContinuousLinearMap.fst ℝ F _) z₀ := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : Z => z.2.1)
        ((ContinuousLinearMap.fst ℝ F _).comp (ContinuousLinearMap.snd ℝ F _)) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have h3 : HasFDerivAt (fun z : Z => z.2.2.1)
        ((ContinuousLinearMap.fst ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_fst.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    have h4 : HasFDerivAt (fun z : Z => z.2.2.2)
        ((ContinuousLinearMap.snd ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_snd.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    have hgw := (pairCM (F := F)).hasFDerivAt.comp z₀ (h3.prodMk h4)
    have hc3 := (h3.sub ((constCM (E := F)).hasFDerivAt.comp z₀ h1)).sub
      ((intOp (E := F)).hasFDerivAt.comp z₀ h4)
    have hc4 := (h4.sub ((constCM (E := F)).hasFDerivAt.comp z₀ h2)).add
      ((intOp (E := F)).hasFDerivAt.comp z₀ (hcomp_fderiv.comp z₀ hgw))
    refine (h1.prodMk (h2.prodMk (hc3.prodMk hc4))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext t; change (z.2.2.1 - constCM z.1 - intOp z.2.2.2) t = _; simp [geodLinEquiv]
    · ext t; change (z.2.2.2 - constCM z.2.1 + intOp (0 : C(UI, F))) t = _; simp [geodLinEquiv]
  let φ : OpenPartialHomeomorph Z Z :=
    hgeodOp_c1.toOpenPartialHomeomorph (geodOp Ω G) hgeodOp_fderiv one_ne_zero
  have hφz₀ : z₀ ∈ φ.source :=
    hgeodOp_c1.mem_toOpenPartialHomeomorph_source hgeodOp_fderiv one_ne_zero
  let w₀ : Z := (x₀, 0, 0, 0)
  have hgeodOp_z₀ : geodOp Ω G z₀ = w₀ := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · ext t
      change constCM x₀ t - x₀ - ∫ s in (0 : ℝ)..(t : ℝ), (0 : C(UI, F)) (projUI s) = 0
      simp
    · ext t
      have h0 : compQ (pairCM (constCM x₀, 0)) = 0 := by
        ext s
        rw [compCM_apply_of_mem hQ_c1.continuousOn hpair_mem s]
        simp [christoffelQuad]
      change (0 : F) - 0 + ∫ s in (0 : ℝ)..(t : ℝ), compQ (pairCM (constCM x₀, 0)) (projUI s) = 0
      rw [h0]
      simp
  have hw₀ : w₀ ∈ φ.target := by
    rw [← hgeodOp_z₀]
    exact hgeodOp_c1.image_mem_toOpenPartialHomeomorph_target hgeodOp_fderiv one_ne_zero
  have hφsymm_c1 : ContDiffAt ℝ 1 φ.symm w₀ := by
    have := hgeodOp_c1.to_localInverse hgeodOp_fderiv one_ne_zero
    rwa [hgeodOp_z₀] at this
  have hφsymm_w₀ : φ.symm w₀ = z₀ := by
    rw [← hgeodOp_z₀]
    exact φ.left_inv hφz₀
  let geod : F × F → C(UI, F) := fun pv => (φ.symm (pv.1, pv.2, 0, 0)).2.2.1
  let vel : F × F → C(UI, F) := fun pv => (φ.symm (pv.1, pv.2, 0, 0)).2.2.2
  let expMap : F × F → F := fun pv => geod pv 1
  let Ψ : F × F → F × F := fun pv => (pv.1, expMap pv)
  have hφsymm_fderiv : HasFDerivAt φ.symm ((geodLinEquiv (F := F)).symm : Z →L[ℝ] Z) w₀ := by
    have h2 : HasFDerivAt φ.symm (fderiv ℝ φ.symm w₀) (geodOp Ω G z₀) := by
      rw [hgeodOp_z₀]
      exact (hφsymm_c1.differentiableAt one_ne_zero).hasFDerivAt
    have hid : φ.symm ∘ geodOp Ω G =ᶠ[𝓝 z₀] id := by
      filter_upwards [φ.open_source.mem_nhds hφz₀] with z hz
      exact φ.left_inv hz
    have hcomp' : fderiv ℝ φ.symm w₀ ∘L (geodLinEquiv (F := F) : Z →L[ℝ] Z) =
        ContinuousLinearMap.id ℝ Z :=
      ((h2.comp z₀ hgeodOp_fderiv).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id z₀)
    have hfd := (hφsymm_c1.differentiableAt one_ne_zero).hasFDerivAt
    suffices fderiv ℝ φ.symm w₀ = ((geodLinEquiv (F := F)).symm : Z →L[ℝ] Z) by rwa [this] at hfd
    apply ContinuousLinearMap.ext; intro y
    have := congrArg (fun L : Z →L[ℝ] Z => L ((geodLinEquiv (F := F)).symm y)) hcomp'
    simpa using this
  have hprojγ : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) z₀ :=
    contDiffAt_fst.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ (x₀, 0) := by
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        (x₀, 0) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have hsym_comp : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) :=
      hφsymm_c1.comp (x₀, 0) hemb
    have hγ : ContDiffAt ℝ 1 geod (x₀, 0) := by
      have hz : (φ.symm ((x₀, (0 : F)).1, (x₀, (0 : F)).2, 0, 0)) = z₀ := hφsymm_w₀
      rw [← hz] at hprojγ
      exact hprojγ.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) hsym_comp
    have hexp : ContDiffAt ℝ 1 expMap (x₀, 0) :=
      (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp (f := geod) (x₀, 0) hγ
    exact contDiffAt_fst.prodMk hexp
  have hΨ_fderiv : HasFDerivAt Ψ (shearEquiv (F := F) : F × F →L[ℝ] F × F) (x₀, 0) := by
    have h0c : HasFDerivAt (fun _ : F × F => (0 : C(UI, F))) (0 : F × F →L[ℝ] C(UI, F)) (x₀, 0) :=
      hasFDerivAt_const (0 : C(UI, F)) (x₀, 0)
    have hemb : HasFDerivAt (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        ((ContinuousLinearMap.fst ℝ F F).prod
          ((ContinuousLinearMap.snd ℝ F F).prod
            ((0 : F × F →L[ℝ] C(UI, F)).prod (0 : F × F →L[ℝ] C(UI, F))))) (x₀, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (h0c.prodMk h0c))
    have hproj_fd : HasFDerivAt (fun z : Z => z.2.2.1)
        ((ContinuousLinearMap.fst ℝ C(UI, F) _).comp
          ((ContinuousLinearMap.snd ℝ F _).comp (ContinuousLinearMap.snd ℝ F _))) z₀ :=
      hasFDerivAt_fst.comp z₀ (hasFDerivAt_snd.comp z₀ hasFDerivAt_snd)
    rw [← hφsymm_w₀] at hproj_fd
    have hγ := hproj_fd.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0)
      (hφsymm_fderiv.comp (f := fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (x₀, 0) hemb)
    have h := hasFDerivAt_fst.prodMk ((evalCM (E := F) (1 : UI)).hasFDerivAt.comp (x₀, 0) hγ)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun pv => Prod.ext ?_ ?_
    · simp [shearEquiv]
    · dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, evalCM_apply]
      change ((geodLinEquiv (F := F)).symm (pv.1, pv.2, 0, 0)).2.2.1 1 = pv.1 + pv.2
      simp [geodLinEquiv, intOp_apply, intervalIntegral.integral_const]
  let ψ : OpenPartialHomeomorph (F × F) (F × F) :=
    hΨ_c1.toOpenPartialHomeomorph Ψ hΨ_fderiv one_ne_zero
  have hψ_mem : (x₀, (0 : F)) ∈ ψ.source :=
    hΨ_c1.mem_toOpenPartialHomeomorph_source hΨ_fderiv one_ne_zero
  have hΨ_zero : Ψ (x₀, 0) = (x₀, x₀) := by
    change (x₀, (φ.symm w₀).2.2.1 1) = (x₀, x₀)
    rw [hφsymm_w₀]
    rfl
  have hψ_target : (x₀, x₀) ∈ ψ.target := by
    rw [← hΨ_zero]
    exact hΨ_c1.image_mem_toOpenPartialHomeomorph_target hΨ_fderiv one_ne_zero
  have hψsymm_c1 : ContDiffAt ℝ 1 ψ.symm (x₀, x₀) := by
    have := hΨ_c1.to_localInverse hΨ_fderiv one_ne_zero
    rwa [hΨ_zero] at this
  have hψsymm_zero : ψ.symm (x₀, x₀) = (x₀, 0) := by
    rw [← hΨ_zero]
    exact ψ.left_inv hψ_mem
  let invMap : F → F → F := fun p q => (ψ.symm (p, q)).2
  obtain ⟨ρ₁, hρ₁, hφ_ball⟩ := Metric.isOpen_iff.mp φ.open_source z₀ hφz₀
  obtain ⟨ρ₂, hρ₂, hΩ_ball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let ρ := min ρ₁ (ρ₂ / 2)
  have hρ : 0 < ρ := by positivity
  have hgood_pv : ∀ᶠ pv : F × F in 𝓝 (x₀, (0 : F)),
      (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))) ∈ φ.target ∧
      dist (φ.symm (pv.1, pv.2, 0, 0)) z₀ < ρ ∧
      pv ∈ ψ.source ∧
      ContDiffAt ℝ 1 φ.symm (pv.1, pv.2, 0, 0) ∧
      ContDiffAt ℝ 1 Ψ pv ∧
      ContDiffAt ℝ 1 ψ.symm (Ψ pv) := by
    have hemb : ContinuousAt (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F))))
        (x₀, 0) := by fun_prop
    have hcomp_c : ContinuousAt (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (x₀, 0) :=
      hφsymm_c1.continuousAt.comp (f := fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) hemb
    have hball_mem : Metric.ball z₀ ρ ∈ 𝓝 (φ.symm (x₀, 0, 0, 0)) := by
      change Metric.ball z₀ ρ ∈ 𝓝 (φ.symm w₀)
      rw [hφsymm_w₀]
      exact Metric.ball_mem_nhds z₀ hρ
    filter_upwards
      [hemb.preimage_mem_nhds (φ.open_target.mem_nhds hw₀),
       hcomp_c.preimage_mem_nhds hball_mem,
       ψ.open_source.mem_nhds hψ_mem,
       hemb.preimage_mem_nhds (hφsymm_c1.eventually (by simp)),
       hΨ_c1.eventually (by simp),
       hΨ_c1.continuousAt.preimage_mem_nhds
         (by rw [hΨ_zero]; exact hψsymm_c1.eventually (by simp))] with pv a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := Metric.mem_nhds_iff.mp hgood_pv
  let δ := min δ₀ ρ
  have hδ : 0 < δ := by positivity
  have hpv_prop : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      (p, v, (0 : C(UI, F)), (0 : C(UI, F))) ∈ φ.target ∧
      dist (φ.symm (p, v, 0, 0)) z₀ < ρ ∧
      (p, v) ∈ ψ.source ∧
      ContDiffAt ℝ 1 φ.symm (p, v, 0, 0) ∧
      ContDiffAt ℝ 1 Ψ (p, v) ∧
      ContDiffAt ℝ 1 ψ.symm (Ψ (p, v)) := by
    intro p hp v hv
    apply hδ₀_prop (a := (p, v))
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
      (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
  have hgeod_mem : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      geod (p, v) t ∈ Ω := by
    intro p hp v hv t
    have hdist := (hpv_prop p hp v hv).2.1
    apply hΩ_ball
    rw [Metric.mem_ball]
    have h1 : dist (geod (p, v) t) x₀ ≤ ‖geod (p, v) - constCM x₀‖ := by
      rw [dist_eq_norm]
      exact ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) t
    have h2 : ‖geod (p, v) - constCM x₀‖ ≤ dist (φ.symm (p, v, 0, 0)) z₀ := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith [min_le_right ρ₁ (ρ₂ / 2)]
  have hgeod_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      geod (p, v) t = p + ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s) := by
    intro p hp v hv t
    have hfp := φ.right_inv (hpv_prop p hp v hv).1
    have h1 : (φ.symm (p, v, 0, 0)).1 = p := by
      have := congrArg Prod.fst hfp; simpa [φ, geodOp] using this
    have h3 : (geod (p, v) - constCM p - intOp (vel (p, v))) t = 0 := by
      have := congrArg (fun z : Z => z.2.2.1 t) hfp
      simpa [φ, geodOp, geod, vel, h1] using this
    change geod (p, v) t - p - ∫ s in (0 : ℝ)..(t : ℝ), vel (p, v) (projUI s) = 0 at h3
    rw [sub_eq_zero, sub_eq_iff_eq_add] at h3
    exact h3.trans (add_comm _ _)
  have hvel_eq : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      vel (p, v) t = v - ∫ s in (0 : ℝ)..(t : ℝ),
        christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s)) := by
    intro p hp v hv t
    have hfp := φ.right_inv (hpv_prop p hp v hv).1
    have h2 : (φ.symm (p, v, 0, 0)).2.1 = v := by
      have := congrArg (fun z : Z => z.2.1) hfp; simpa [φ, geodOp] using this
    have h4 : (vel (p, v) - constCM v + intOp (compQ (pairCM (geod (p, v), vel (p, v))))) t = 0 := by
      have := congrArg (fun z : Z => z.2.2.2 t) hfp
      simpa [φ, geodOp, geod, vel, compQ, h2] using this
    change vel (p, v) t - v + ∫ s in (0 : ℝ)..(t : ℝ),
      compQ (pairCM (geod (p, v), vel (p, v))) (projUI s) = 0 at h4
    have hint : ∫ s in (0 : ℝ)..(t : ℝ), compQ (pairCM (geod (p, v), vel (p, v))) (projUI s) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          christoffelQuad G (geod (p, v) (projUI s)) (vel (p, v) (projUI s)) := by
      congr 1; funext s
      rw [compCM_apply_of_mem hQ_c1.continuousOn
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩) (projUI s)]
      rfl
    rw [hint] at h4
    have := eq_neg_of_add_eq_zero_left h4
    rw [sub_eq_iff_eq_add] at this
    simpa [sub_eq_add_neg, add_comm] using this
  have hgeod_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, geod (p, 0) t = p := by
    intro p hp t
    let zp : Z := (p, 0, constCM p, 0)
    have hzp_in : zp ∈ φ.source := by
      apply hφ_ball
      rw [Metric.mem_ball]
      have hd1 : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
      have hd2 : dist (constCM p) (constCM x₀) < ρ := by
        have : ‖constCM p - constCM x₀‖ ≤ ‖p - x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
        rw [dist_eq_norm]; exact lt_of_le_of_lt this (by simpa [dist_eq_norm] using hd1)
      have : dist zp z₀ = max (dist p x₀) (dist (constCM p) (constCM x₀)) := by
        change max (dist p x₀) (max (dist (0 : F) 0) (max (dist (constCM p) (constCM x₀)) (dist (0 : C(UI, F)) 0))) = _
        simp [dist_self]
      rw [this]
      exact (max_lt hd1 hd2).trans_le (min_le_left _ _)
    have hfp : φ zp = (p, 0, 0, 0) := by
      change geodOp Ω G zp = (p, 0, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change constCM p s - p - ∫ u in (0 : ℝ)..(s : ℝ), (0 : C(UI, F)) (projUI u) = 0
        simp
      · ext s
        have hp_Ω : p ∈ Ω := hΩ_ball (by
          rw [Metric.mem_ball]
          have hd : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
          have hρ_le : ρ ≤ ρ₂ / 2 := min_le_right _ _
          linarith)
        have h0 : compQ (pairCM (constCM p, 0)) = 0 := by
          ext τ
          rw [compCM_apply_of_mem hQ_c1.continuousOn (fun _ => ⟨hp_Ω, mem_univ _⟩) τ]
          simp [christoffelQuad]
        change (0 : F) - 0 + ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (constCM p, 0)) (projUI u) = 0
        rw [h0]; simp
    have heq := φ.left_inv hzp_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.1 t) heq
    simpa [geod, zp] using this

  have hgeod_hasDeriv : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      HasDerivAt (fun s : ℝ => p + intFun (vel (p, v)) s) (vel (p, v) t) (t : ℝ) := by
    intro p hp v hv t
    simpa using (hasDerivAt_intFun (vel (p, v)) t).const_add p
  have hspeed : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ t : UI,
      ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ = ⟪G p v, v⟫ := by
    intro p hp v hv t
    let γe : ℝ → F := fun s => p + intFun (vel (p, v)) s
    let qCM : C(UI, F) := ⟨fun τ => christoffelQuad G (geod (p, v) τ) (vel (p, v) τ),
      hQ_c1.continuousOn.comp_continuous ((geod (p, v)).continuous.prodMk (vel (p, v)).continuous)
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩)⟩
    let we : ℝ → F := fun s => v - intFun qCM s
    let Efun : ℝ → ℝ := fun s => ⟪G (γe s) (we s), we s⟫
    have hγe_eq : ∀ τ : UI, γe τ = geod (p, v) τ := fun τ => (hgeod_eq p hp v hv τ).symm
    have hwe_eq : ∀ τ : UI, we τ = vel (p, v) τ := fun τ => (hvel_eq p hp v hv τ).symm
    have hderiv_zero : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Efun 0 (Icc 0 1) s := by
      intro s hs
      let τ : UI := ⟨s, hs⟩
      have hγd : HasDerivAt γe (vel (p, v) τ) s := hgeod_hasDeriv p hp v hv τ
      have hwd : HasDerivAt we (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)) s := by
        simpa [qCM] using (hasDerivAt_intFun qCM τ).const_sub v
      have hGd : HasFDerivAt G (fderiv ℝ G (geod (p, v) τ)) (geod (p, v) τ) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv τ))).differentiableAt (by norm_cast)).hasFDerivAt
      rw [← hγe_eq τ] at hGd
      have h1 : HasDerivAt (fun r => G (γe r)) (fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ)) s := by
        have hcomp := hGd.comp_hasDerivAt s hγd
        rw [hγe_eq τ] at hcomp
        exact hcomp
      have h2 := (h1.clm_apply hwd).inner ℝ hwd
      have hval : ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we s) +
          G (γe s) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), we s⟫ +
          ⟪G (γe s) (we s), -christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)⟫ = 0 := by
        change ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we τ) +
          G (γe τ) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), we τ⟫ +
          ⟪G (γe τ) (we τ), -christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)⟫ = 0
        rw [hγe_eq τ, hwe_eq τ, inner_add_left, map_neg, inner_neg_left, inner_neg_right,
          hsym (geod (p, v) τ) (hgeod_mem p hp v hv τ) (vel (p, v) τ)
            (christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)),
          inner_christoffelQuad (hpos (geod (p, v) τ) (hgeod_mem p hp v hv τ))]
        ring
      have h2' : HasDerivAt Efun 0 s :=
        h2.congr_deriv (by rw [← hval]; ring)
      exact h2'.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := Efun)
      (fun s hs => (hderiv_zero s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv_zero s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      t.2 (left_mem_Icc.mpr zero_le_one)
    have h0 : Efun 0 = ⟪G p v, v⟫ := by
      change ⟪G (γe (0 : UI)) (we (0 : UI)), we (0 : UI)⟫ = ⟪G p v, v⟫
      rw [hγe_eq 0, hwe_eq 0, hgeod_eq p hp v hv 0, hvel_eq p hp v hv 0]
      simp
    have ht : Efun t = ⟪G (geod (p, v) t) (vel (p, v) t), vel (p, v) t⟫ := by
      simp [Efun, hγe_eq t, hwe_eq t]
    exact ht.symm.trans (hconst.trans h0)
  have hvel_zero : ∀ p ∈ Metric.ball x₀ δ, ∀ t : UI, vel (p, 0) t = 0 := by
    intro p hp t
    have hsp := hspeed p hp 0 (Metric.mem_ball_self hδ) t
    simp only [map_zero, inner_zero_left] at hsp
    have hmem := hgeod_mem p hp 0 (Metric.mem_ball_self hδ) t
    by_contra hne
    exact (hpos _ hmem _ hne).ne' hsp
  have hscale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
      geod (p, lam • v) t =
        geod (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩ := by
    intro p hp v hv lam hlam t
    let sc (s : UI) : UI :=
      ⟨lam * s, ⟨mul_nonneg hlam.1 s.2.1, by nlinarith [hlam.1, hlam.2, s.2.1, s.2.2]⟩⟩
    have hsc_cont : Continuous sc :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let γ₁ : C(UI, F) := ⟨fun s => geod (p, v) (sc s), (geod (p, v)).continuous.comp hsc_cont⟩
    let w₁ : C(UI, F) := ⟨fun s => lam • vel (p, v) (sc s),
      continuous_const.smul ((vel (p, v)).continuous.comp hsc_cont)⟩
    let z₁ : Z := (p, lam • v, γ₁, w₁)
    have hz₁_in : z₁ ∈ φ.source := by
      apply hφ_ball
      have hdist := (hpv_prop p hp v hv).2.1
      rw [Metric.mem_ball]
      have hd_p : dist p x₀ < ρ := by
        have := Metric.mem_ball.mp hp
        exact lt_of_lt_of_le this (min_le_right _ _)
      have hd_v : dist (lam • v) 0 < ρ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
        have hv_lt : ‖v‖ < ρ := by
          have hv1 : dist v 0 < δ := Metric.mem_ball.mp hv
          rw [dist_zero_right] at hv1
          exact lt_of_lt_of_le hv1 (min_le_right _ _)
        calc lam * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < ρ := hv_lt
      have hd_γ : dist γ₁ (constCM x₀) < ρ := by
        have hle : ‖γ₁ - constCM x₀‖ ≤ ‖geod (p, v) - constCM x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
            ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) (sc s)
        have hlt : ‖geod (p, v) - constCM x₀‖ < ρ := by
          simpa [z₀, geod, dist_eq_norm] using
            lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_eq_norm]; exact lt_of_le_of_lt hle hlt
      have hd_w : dist w₁ 0 < ρ := by
        have hle : ‖w₁‖ ≤ ‖vel (p, v)‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => by
            change ‖lam • vel (p, v) (sc s)‖ ≤ ‖vel (p, v)‖
            rw [norm_smul, Real.norm_of_nonneg hlam.1]
            calc lam * ‖vel (p, v) (sc s)‖ ≤ 1 * ‖vel (p, v)‖ :=
                  mul_le_mul hlam.2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
              _ = ‖vel (p, v)‖ := one_mul _
        have hlt : ‖vel (p, v)‖ < ρ := by
          simpa [z₀, vel, dist_zero_right] using
            lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_zero_right]; exact lt_of_le_of_lt hle hlt
      have : dist z₁ z₀ = max (dist p x₀) (max (dist (lam • v) 0)
          (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) := by
        change max (dist p x₀) (max (dist (lam • v) 0) (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) = _
        rfl
      rw [this]
      exact (max_lt hd_p (max_lt hd_v (max_lt hd_γ hd_w))).trans_le (min_le_left _ _)
    have hfp : φ z₁ = (p, lam • v, 0, 0) := by
      change geodOp Ω G z₁ = (p, lam • v, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change geod (p, v) (sc s) - p - ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) = 0
        rw [hgeod_eq p hp v hv (sc s)]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) =
            ∫ r in (0 : ℝ)..(lam * (s : ℝ)), vel (p, v) (projUI r) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              w₁ (projUI u) = lam • vel (p, v) (projUI (lam * u)) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            simp only [w₁, ContinuousMap.coe_mk, sc, projUI_of_mem ⟨hu.1, hle1⟩]
            congr 2
            exact Subtype.ext (by simp [projUI_of_mem hlu])
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul]
          have hch := intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => vel (p, v) (projUI r)) (a := (0 : ℝ)) (b := (s : ℝ)) lam
          simpa [mul_zero] using hch
        rw [hsub, add_sub_cancel_left, sub_self]
      · ext s
        change lam • vel (p, v) (sc s) - lam • v + ∫ u in (0 : ℝ)..(s : ℝ),
          compQ (pairCM (γ₁, w₁)) (projUI u) = 0
        rw [hvel_eq p hp v hv (sc s), smul_sub]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (γ₁, w₁)) (projUI u) =
            lam • ∫ r in (0 : ℝ)..(lam * (s : ℝ)),
              christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              compQ (pairCM (γ₁, w₁)) (projUI u) =
              lam • (lam • christoffelQuad G (geod (p, v) (projUI (lam * u)))
                (vel (p, v) (projUI (lam * u)))) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            rw [compCM_apply_of_mem hQ_c1.continuousOn
              (fun τ => ⟨hgeod_mem p hp v hv (sc τ), mem_univ _⟩) (projUI u)]
            change christoffelQuad G (geod (p, v) (sc (projUI u)))
              (lam • vel (p, v) (sc (projUI u))) = _
            rw [christoffelQuad_smul, sq, mul_smul]
            have hsc_eq : sc (projUI u) = projUI (lam * u) :=
              Subtype.ext (by simp [sc, projUI_of_mem ⟨hu.1, hle1⟩, projUI_of_mem hlu])
            rw [hsc_eq]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul,
            intervalIntegral.integral_smul]
          congr 1
          have hch := intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)))
            (a := (0 : ℝ)) (b := (s : ℝ)) lam
          simpa [mul_zero] using hch
        rw [hsub]
        abel
    have heq := φ.left_inv hz₁_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.1 t) heq
    simpa [geod, z₁, γ₁, sc] using this
  have hvel_scale : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ∀ lam, ∀ hlam : lam ∈ Icc (0 : ℝ) 1, ∀ t : UI,
      vel (p, lam • v) t =
        lam • vel (p, v) ⟨lam * t, ⟨mul_nonneg hlam.1 t.2.1, by nlinarith [hlam.1, hlam.2, t.2.1, t.2.2]⟩⟩ := by
    intro p hp v hv lam hlam t
    let sc (s : UI) : UI :=
      ⟨lam * s, ⟨mul_nonneg hlam.1 s.2.1, by nlinarith [hlam.1, hlam.2, s.2.1, s.2.2]⟩⟩
    have hsc_cont : Continuous sc :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let γ₁ : C(UI, F) := ⟨fun s => geod (p, v) (sc s), (geod (p, v)).continuous.comp hsc_cont⟩
    let w₁ : C(UI, F) := ⟨fun s => lam • vel (p, v) (sc s),
      continuous_const.smul ((vel (p, v)).continuous.comp hsc_cont)⟩
    let z₁ : Z := (p, lam • v, γ₁, w₁)
    have hz₁_in : z₁ ∈ φ.source := by
      apply hφ_ball
      have hdist := (hpv_prop p hp v hv).2.1
      rw [Metric.mem_ball]
      have hd_p : dist p x₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right _ _)
      have hd_v : dist (lam • v) 0 < ρ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
        have hv_lt : ‖v‖ < ρ := lt_of_lt_of_le (by rw [← dist_zero_right]; exact Metric.mem_ball.mp hv) (min_le_right _ _)
        calc lam * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
          _ = ‖v‖ := one_mul _
          _ < ρ := hv_lt
      have hd_γ : dist γ₁ (constCM x₀) < ρ := by
        have hle : ‖γ₁ - constCM x₀‖ ≤ ‖geod (p, v) - constCM x₀‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
            ContinuousMap.norm_coe_le_norm (geod (p, v) - constCM x₀) (sc s)
        have hlt : ‖geod (p, v) - constCM x₀‖ < ρ := by
          simpa [z₀, geod, dist_eq_norm] using
            lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_eq_norm]; exact lt_of_le_of_lt hle hlt
      have hd_w : dist w₁ 0 < ρ := by
        have hle : ‖w₁‖ ≤ ‖vel (p, v)‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => by
            change ‖lam • vel (p, v) (sc s)‖ ≤ ‖vel (p, v)‖
            rw [norm_smul, Real.norm_of_nonneg hlam.1]
            calc lam * ‖vel (p, v) (sc s)‖ ≤ 1 * ‖vel (p, v)‖ :=
                  mul_le_mul hlam.2 (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) zero_le_one
              _ = ‖vel (p, v)‖ := one_mul _
        have hlt : ‖vel (p, v)‖ < ρ := by
          simpa [z₀, vel, dist_zero_right] using
            lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hdist
        rw [dist_zero_right]; exact lt_of_le_of_lt hle hlt
      have : dist z₁ z₀ = max (dist p x₀) (max (dist (lam • v) 0)
          (max (dist γ₁ (constCM x₀)) (dist w₁ 0))) := rfl
      rw [this]
      exact (max_lt hd_p (max_lt hd_v (max_lt hd_γ hd_w))).trans_le (min_le_left _ _)
    have hfp : φ z₁ = (p, lam • v, 0, 0) := by
      change geodOp Ω G z₁ = (p, lam • v, 0, 0)
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext s
        change geod (p, v) (sc s) - p - ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) = 0
        rw [hgeod_eq p hp v hv (sc s)]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), w₁ (projUI u) =
            ∫ r in (0 : ℝ)..(lam * (s : ℝ)), vel (p, v) (projUI r) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              w₁ (projUI u) = lam • vel (p, v) (projUI (lam * u)) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            simp only [w₁, ContinuousMap.coe_mk, sc, projUI_of_mem ⟨hu.1, hle1⟩]
            congr 2
            exact Subtype.ext (by simp [projUI_of_mem hlu])
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul]
          simpa [mul_zero] using intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => vel (p, v) (projUI r)) (a := (0 : ℝ)) (b := (s : ℝ)) lam
        rw [hsub, add_sub_cancel_left, sub_self]
      · ext s
        change lam • vel (p, v) (sc s) - lam • v + ∫ u in (0 : ℝ)..(s : ℝ),
          compQ (pairCM (γ₁, w₁)) (projUI u) = 0
        rw [hvel_eq p hp v hv (sc s), smul_sub]
        have hsub : ∫ u in (0 : ℝ)..(s : ℝ), compQ (pairCM (γ₁, w₁)) (projUI u) =
            lam • ∫ r in (0 : ℝ)..(lam * (s : ℝ)),
              christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)) := by
          have hc : ∀ u ∈ uIcc (0 : ℝ) (s : ℝ),
              compQ (pairCM (γ₁, w₁)) (projUI u) =
              lam • (lam • christoffelQuad G (geod (p, v) (projUI (lam * u)))
                (vel (p, v) (projUI (lam * u)))) := by
            intro u hu
            rw [uIcc_of_le s.2.1] at hu
            have hle1 : u ≤ 1 := hu.2.trans s.2.2
            have hlu : lam * u ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg hlam.1 hu.1, by nlinarith [hlam.1, hlam.2, hu.1, hle1]⟩
            rw [compCM_apply_of_mem hQ_c1.continuousOn
              (fun τ => ⟨hgeod_mem p hp v hv (sc τ), mem_univ _⟩) (projUI u)]
            change christoffelQuad G (geod (p, v) (sc (projUI u)))
              (lam • vel (p, v) (sc (projUI u))) = _
            rw [christoffelQuad_smul, sq, mul_smul]
            have hsc_eq : sc (projUI u) = projUI (lam * u) :=
              Subtype.ext (by simp [sc, projUI_of_mem ⟨hu.1, hle1⟩, projUI_of_mem hlu])
            rw [hsc_eq]
          rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul,
            intervalIntegral.integral_smul]
          congr 1
          simpa [mul_zero] using intervalIntegral.smul_integral_comp_mul_left
            (f := fun r : ℝ => christoffelQuad G (geod (p, v) (projUI r)) (vel (p, v) (projUI r)))
            (a := (0 : ℝ)) (b := (s : ℝ)) lam
        rw [hsub]
        abel
    have heq := φ.left_inv hz₁_in
    rw [hfp] at heq
    have := congrArg (fun z : Z => z.2.2.2 t) heq
    simpa [vel, z₁, w₁, sc] using this
  have hgeod_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 geod (p, v) := by
    intro p hp v hv
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (p, v) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.1) (φ.symm (p, v, 0, 0)) :=
      contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have hsc : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) :=
      (hpv_prop p hp v hv).2.2.2.1.comp (p, v) hemb
    exact h1.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) hsc
  have hvel_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 vel (p, v) := by
    intro p hp v hv
    have hemb : ContDiffAt ℝ 1 (fun pv : F × F => (pv.1, pv.2, (0 : C(UI, F)), (0 : C(UI, F)))) (p, v) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_const))
    have h1 : ContDiffAt ℝ 1 (fun z : Z => z.2.2.2) (φ.symm (p, v, 0, 0)) :=
      contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
    have hsc : ContDiffAt ℝ 1 (fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) :=
      (hpv_prop p hp v hv).2.2.2.1.comp (p, v) hemb
    exact h1.comp (f := fun pv : F × F => φ.symm (pv.1, pv.2, 0, 0)) (p, v) hsc
  have hexp_c1 : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      ContDiffAt ℝ 1 (fun v' => expMap (p, v')) v := by
    intro p hp v hv
    exact (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp v
      ((hgeod_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id))
  have hradial : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      fderiv ℝ (fun v' => expMap (p, v')) v v = vel (p, v) 1 := by
    intro p hp v hv
    have hfd := ((hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => s • v) v 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hfd' : HasFDerivAt (fun v' => expMap (p, v')) (fderiv ℝ (fun v' => expMap (p, v')) v) ((1 : ℝ) • v) := by
      simpa [one_smul] using hfd
    have hlhs : HasDerivWithinAt (fun s : ℝ => expMap (p, s • v))
        (fderiv ℝ (fun v' => expMap (p, v')) v v) (Icc (0 : ℝ) 1) 1 := by
      have hc : HasDerivAt ((fun v' => expMap (p, v')) ∘ fun s : ℝ => s • v)
          (fderiv ℝ (fun v' => expMap (p, v')) v v) 1 := hfd'.comp_hasDerivAt 1 hline
      exact hc.hasDerivWithinAt
    have hrhs : HasDerivWithinAt (fun s : ℝ => p + intFun (vel (p, v)) s)
        (vel (p, v) 1) (Icc (0 : ℝ) 1) 1 :=
      (hgeod_hasDeriv p hp v hv 1).hasDerivWithinAt
    have heq : EqOn (fun s : ℝ => expMap (p, s • v))
        (fun s : ℝ => p + intFun (vel (p, v)) s) (Icc 0 1) := by
      intro s hs
      have hsc := hscale p hp v hv s hs 1
      change geod (p, s • v) 1 = p + intFun (vel (p, v)) s
      rw [hsc]
      have hge := hgeod_eq p hp v hv
        ⟨s * (1 : ℝ), ⟨mul_nonneg hs.1 zero_le_one, by nlinarith [hs.1, hs.2]⟩⟩
      simpa [intFun, mul_one] using hge
    have h1 := (hlhs.congr heq.symm (heq.symm (right_mem_Icc.mpr zero_le_one))).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have h2 := hrhs.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    exact h1.symm.trans h2
  have hgauss : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ, ∀ w : F,
      ⟪G (expMap (p, v)) (fderiv ℝ (fun v' => expMap (p, v')) v v),
        fderiv ℝ (fun v' => expMap (p, v')) v w⟫ = ⟪G p v, w⟫ := by
    intro p hp v hv w
    rw [hradial p hp v hv]
    let γ_v : F → C(UI, F) := fun v' => geod (p, v')
    let w_v : F → C(UI, F) := fun v' => vel (p, v')
    have hγ_fd : HasFDerivAt γ_v (fderiv ℝ γ_v v) v :=
      (((hgeod_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hw_fd : HasFDerivAt w_v (fderiv ℝ w_v v) v :=
      (((hvel_c1 p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        one_ne_zero).hasFDerivAt
    let J : C(UI, F) := fderiv ℝ γ_v v w
    let K : C(UI, F) := fderiv ℝ w_v v w
    have hJ_int : J = intOp K := by
      have hev : γ_v =ᶠ[𝓝 v] fun v' => constCM p + intOp (w_v v') := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
        ext t
        simpa [γ_v, w_v, intOp_apply] using hgeod_eq p hp v' hv' t
      have hfd2 : HasFDerivAt (fun v' => constCM p + intOp (w_v v'))
          (intOp.comp (fderiv ℝ w_v v)) v := by
        simpa using ((intOp (E := F)).hasFDerivAt.comp v hw_fd).const_add (constCM p)
      have := (hγ_fd.congr_of_eventuallyEq hev.symm).unique hfd2
      exact congrArg (fun L : F →L[ℝ] C(UI, F) => L w) this
    have hvar_speed : ∀ t : UI,
        ⟪fderiv ℝ G (geod (p, v) t) (J t) (vel (p, v) t), vel (p, v) t⟫ +
          2 * ⟪G (geod (p, v) t) (vel (p, v) t), K t⟫ = 2 * ⟪G p v, w⟫ := by
      intro t
      have hγt : HasFDerivAt (fun v' => γ_v v' t) ((evalCM (E := F) t).comp (fderiv ℝ γ_v v)) v :=
        (evalCM (E := F) t).hasFDerivAt.comp v hγ_fd
      have hwt : HasFDerivAt (fun v' => w_v v' t) ((evalCM (E := F) t).comp (fderiv ℝ w_v v)) v :=
        (evalCM (E := F) t).hasFDerivAt.comp v hw_fd
      have hGd : HasFDerivAt G (fderiv ℝ G (γ_v v t)) (γ_v v t) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv t))).differentiableAt (by norm_cast)).hasFDerivAt
      have hlhs_fd := ((hGd.comp v hγt).clm_apply hwt).inner ℝ hwt
      have hrhs_fd := ((G p).hasFDerivAt).inner ℝ (hasFDerivAt_id v)
      have hev : (fun v' => ⟪G (γ_v v' t) (w_v v' t), w_v v' t⟫) =ᶠ[𝓝 v]
          (fun v' => ⟪G p v', v'⟫) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with v' hv'
        exact hspeed p hp v' hv' t
      have heq := congrArg (fun L : F →L[ℝ] ℝ => L w)
        ((hlhs_fd.congr_of_eventuallyEq hev.symm).unique hrhs_fd)
      have hp_Ω : p ∈ Ω := by
        have := hgeod_mem p hp v hv 0
        rw [hgeod_eq p hp v hv 0] at this; simpa using this
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.flip_apply, evalCM_apply, ContinuousLinearMap.id_apply,
        Function.comp_apply] at heq
      have hsym_t := hsym (geod (p, v) t) (hgeod_mem p hp v hv t)
      have hsym_p := hsym p hp_Ω
      change ⟪G (geod (p, v) t) (vel (p, v) t), K t⟫ +
        ⟪G (geod (p, v) t) (K t) + fderiv ℝ G (geod (p, v) t) (J t) (vel (p, v) t), vel (p, v) t⟫ =
        ⟪G p v, w⟫ + ⟪G p w, v⟫ at heq
      rw [inner_add_left,
        hsym_t (K t) (vel (p, v) t),
        hsym_p w v] at heq
      linarith
    let γe : ℝ → F := fun s => p + intFun (vel (p, v)) s
    let qCM : C(UI, F) := ⟨fun τ => christoffelQuad G (geod (p, v) τ) (vel (p, v) τ),
      hQ_c1.continuousOn.comp_continuous ((geod (p, v)).continuous.prodMk (vel (p, v)).continuous)
        (fun τ => ⟨hgeod_mem p hp v hv τ, mem_univ _⟩)⟩
    let we : ℝ → F := fun s => v - intFun qCM s
    let Je : ℝ → F := intFun K
    let Hfun : ℝ → ℝ := fun s => ⟪G (γe s) (we s), Je s⟫ - s * ⟪G p v, w⟫
    have hγe_eq : ∀ τ : UI, γe τ = geod (p, v) τ := fun τ => (hgeod_eq p hp v hv τ).symm
    have hwe_eq : ∀ τ : UI, we τ = vel (p, v) τ := fun τ => (hvel_eq p hp v hv τ).symm
    have hJe_eq : ∀ τ : UI, Je τ = J τ := fun τ => by
      change intOp K τ = J τ; rw [← hJ_int]
    have hH_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Hfun 0 (Icc 0 1) s := by
      intro s hs
      let τ : UI := ⟨s, hs⟩
      have hγd : HasDerivAt γe (vel (p, v) τ) s := hgeod_hasDeriv p hp v hv τ
      have hwd : HasDerivAt we (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)) s := by
        simpa [qCM] using (hasDerivAt_intFun qCM τ).const_sub v
      have hJd : HasDerivAt Je (K τ) s := hasDerivAt_intFun K τ
      have hGd : HasFDerivAt G (fderiv ℝ G (geod (p, v) τ)) (geod (p, v) τ) :=
        ((hG.contDiffAt (hΩ.mem_nhds (hgeod_mem p hp v hv τ))).differentiableAt (by norm_cast)).hasFDerivAt
      rw [← hγe_eq τ] at hGd
      have h1 : HasDerivAt (fun r => G (γe r)) (fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ)) s := by
        have hcomp := hGd.comp_hasDerivAt s hγd
        rw [hγe_eq τ] at hcomp
        exact hcomp
      have h2 := ((h1.clm_apply hwd).inner ℝ hJd).sub
        (by simpa using (hasDerivAt_id s).mul_const ⟪G p v, w⟫)
      have hval : ⟪G (γe s) (we s), K τ⟫ +
          ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we s) +
          G (γe s) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), Je s⟫ -
          ⟪G p v, w⟫ = 0 := by
        change ⟪G (γe τ) (we τ), K τ⟫ +
          ⟪fderiv ℝ G (geod (p, v) τ) (vel (p, v) τ) (we τ) +
          G (γe τ) (-christoffelQuad G (geod (p, v) τ) (vel (p, v) τ)), Je τ⟫ -
          ⟪G p v, w⟫ = 0
        rw [hγe_eq τ, hwe_eq τ, hJe_eq τ, inner_add_left, map_neg, inner_neg_left,
          inner_christoffelQuad (hpos (geod (p, v) τ) (hgeod_mem p hp v hv τ))]
        linarith [hvar_speed τ]
      rw [hval] at h2
      exact h2.hasDerivWithinAt
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (f := Hfun)
      (fun s hs => (hH_deriv s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hH_deriv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    have hH0 : Hfun 0 = 0 := by
      have hJ0 : Je (0 : ℝ) = 0 := by
        change intOp K (0 : UI) = 0; rw [intOp_eval_zero]
      change ⟪G (γe 0) (we 0), Je 0⟫ - 0 * ⟪G p v, w⟫ = 0
      rw [hJ0, inner_zero_right, zero_mul, sub_self]
    have hH1 : Hfun 1 =
        ⟪G (expMap (p, v)) (vel (p, v) 1), fderiv ℝ (fun v' => expMap (p, v')) v w⟫ - ⟪G p v, w⟫ := by
      have hJ1 : J 1 = fderiv ℝ (fun v' => expMap (p, v')) v w := by
        have hfd := (evalCM (1 : UI)).hasFDerivAt.comp v hγ_fd
        exact congrArg (fun L : F →L[ℝ] F => L w) hfd.fderiv.symm
      change ⟪G (γe (1 : UI)) (we (1 : UI)), Je (1 : UI)⟫ - 1 * ⟪G p v, w⟫ = _
      rw [hγe_eq 1, hwe_eq 1, hJe_eq 1, hJ1, one_mul]
    linarith [hconst.trans hH0]
  have hDf_inj : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      Function.Injective (fderiv ℝ (fun v' => expMap (p, v')) v) := by
    intro p hp v hv
    have hpv := hpv_prop p hp v hv
    have hcomp := (hpv.2.2.2.2.2.differentiableAt one_ne_zero).hasFDerivAt.comp (p, v)
      (hpv.2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt
    have hid : ψ.symm ∘ Ψ =ᶠ[𝓝 (p, v)] id := by
      filter_upwards [ψ.open_source.mem_nhds hpv.2.2.1] with pv' hpv'
      exact ψ.left_inv hpv'
    have hleft : fderiv ℝ ψ.symm (Ψ (p, v)) ∘L fderiv ℝ Ψ (p, v) =
        ContinuousLinearMap.id ℝ (F × F) :=
      (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (p, v))
    have hinjΨ : Function.Injective (fderiv ℝ Ψ (p, v)) := by
      intro a b hab
      have ha := congrArg (fun L : F × F →L[ℝ] F × F => L a) hleft
      have hb := congrArg (fun L : F × F →L[ℝ] F × F => L b) hleft
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    have hslice : HasFDerivAt (fun v' => Ψ (p, v'))
        ((fderiv ℝ Ψ (p, v)).comp (ContinuousLinearMap.inr ℝ F F)) v :=
      (hpv.2.2.2.2.1.differentiableAt one_ne_zero).hasFDerivAt.comp v
        ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
    have hslice2 : HasFDerivAt (fun v' => (p, expMap (p, v')))
        ((0 : F →L[ℝ] F).prod (fderiv ℝ (fun v' => expMap (p, v')) v)) v :=
      (hasFDerivAt_const p v).prodMk ((hexp_c1 p hp v hv).differentiableAt one_ne_zero).hasFDerivAt
    have hEq := hslice.unique hslice2
    intro w₁ w₂ hw
    have : fderiv ℝ Ψ (p, v) (0, w₁) = fderiv ℝ Ψ (p, v) (0, w₂) := by
      have h1 := congrArg (fun L : F →L[ℝ] F × F => L w₁) hEq
      have h2 := congrArg (fun L : F →L[ℝ] F × F => L w₂) hEq
      simpa [hw] using h1.trans (by simpa [hw] using h2.symm)
    exact congrArg Prod.snd (hinjΨ this)
  obtain ⟨r_m, hr_m, m, hm, M, hM, hcb_m, hbounds⟩ :=
    metricOp_bounds_on_ball hx₀ hΩ hG.continuousOn hpos
  let δ' := min δ r_m
  have hδ' : 0 < δ' := by positivity
  let ε := √m * (δ' / 2)
  have hε : 0 < ε := by positivity
  have hball_sub_δ' : ∀ p ∈ Metric.ball x₀ δ', ∀ v : F, ⟪G p v, v⟫ ≤ ε ^ 2 →
      v ∈ Metric.ball (0 : F) δ' := by
    intro p hp v hv
    have hp_cb : p ∈ Metric.closedBall x₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hp)
    have hlow := (hbounds p hp_cb v).1
    have hε2 : ε ^ 2 = m * (δ' / 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm.le]
    have hsq : ‖v‖ ^ 2 ≤ (δ' / 2) ^ 2 := by nlinarith
    have hnorm : ‖v‖ ≤ δ' / 2 := by nlinarith [norm_nonneg v]
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hgood_pq : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀),
      pq ∈ ψ.target ∧
      pq.1 ∈ Metric.ball x₀ δ' ∧
      pq.2 ∈ Metric.ball x₀ δ' ∧
      (ψ.symm pq).2 ∈ Metric.ball (0 : F) δ' ∧
      ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫ < (ε / 2) ^ 2 ∧
      ContDiffAt ℝ 1 ψ.symm pq := by
    have h5 : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀), ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫ < (ε / 2) ^ 2 := by
      have hc : ContinuousAt (fun pq : F × F => ⟪G pq.1 (ψ.symm pq).2, (ψ.symm pq).2⟫) (x₀, x₀) :=
        (((hG.continuousOn.continuousAt (hΩ.mem_nhds hx₀)).comp continuousAt_fst).clm_apply
          (continuousAt_snd.comp hψsymm_c1.continuousAt)).inner
          (continuousAt_snd.comp hψsymm_c1.continuousAt)
      exact hc.preimage_mem_nhds (by
        have hpos_r : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
        have h0 : ⟪G x₀ (ψ.symm (x₀, x₀)).2, (ψ.symm (x₀, x₀)).2⟫ = 0 := by
          rw [hψsymm_zero]; simp
        exact Iio_mem_nhds (h0.symm ▸ hpos_r))
    have h4 : ∀ᶠ pq : F × F in 𝓝 (x₀, x₀), (ψ.symm pq).2 ∈ Metric.ball (0 : F) δ' := by
      have hc : ContinuousAt (fun pq : F × F => (ψ.symm pq).2) (x₀, x₀) :=
        continuousAt_snd.comp hψsymm_c1.continuousAt
      have hb : Metric.ball (0 : F) δ' ∈ 𝓝 (ψ.symm (x₀, x₀)).2 := by
        rw [hψsymm_zero]; exact Metric.ball_mem_nhds 0 hδ'
      exact hc.preimage_mem_nhds hb
    filter_upwards
      [ψ.open_target.mem_nhds hψ_target,
       continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ'),
       continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds x₀ hδ'),
       h4,
       h5,
       hψsymm_c1.eventually (by simp)] with pq a1 a2 a3 a4 a5 a6
    exact ⟨a1, a2, a3, a4, a5, a6⟩
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.mem_nhds_iff.mp hgood_pq
  let r := min r₀ δ'
  have hr : 0 < r := by positivity
  have hψ_fst : ∀ p q, (p, q) ∈ ψ.target → (ψ.symm (p, q)).1 = p := by
    intro p q h
    have := congrArg Prod.fst (ψ.right_inv h)
    simpa [ψ, Ψ] using this
  have hright_inv_all : ∀ p q, (p, q) ∈ ψ.target → expMap (p, invMap p q) = q := by
    intro p q h
    have hr' := ψ.right_inv h
    have h1 := hψ_fst p q h
    have h2 : expMap (ψ.symm (p, q)) = q := congrArg Prod.snd hr'
    rwa [show ψ.symm (p, q) = (p, invMap p q) from Prod.ext h1 rfl] at h2
  have hleft_inv_all : ∀ p ∈ Metric.ball x₀ δ, ∀ v ∈ Metric.ball (0 : F) δ,
      invMap p (expMap (p, v)) = v := by
    intro p hp v hv
    have := congrArg Prod.snd (ψ.left_inv (hpv_prop p hp v hv).2.2.1)
    simpa [ψ, Ψ, invMap] using this
  have hopen_V_aux : ∀ p ∈ Metric.ball x₀ r,
      expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < ε ^ 2}) =
        {q : F | (p, q) ∈ ψ.target ∧ ⟪G p (invMap p q), invMap p q⟫ < ε ^ 2} := by
    intro p hp
    have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
    have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
    ext q
    constructor
    · rintro ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
      simp only [mem_singleton_iff] at hp_eq
      subst hp_eq
      have hvδ : v ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p' hp' v hv.le)
      refine ⟨ψ.map_source (hpv_prop p' hpδ v hvδ).2.2.1, ?_⟩
      rwa [hleft_inv_all p' hpδ v hvδ]
    · rintro ⟨ht, hlt⟩
      exact ⟨(p, invMap p q), ⟨rfl, hlt⟩, hright_inv_all p q ht⟩
  refine ⟨{
    δ := δ
    ε := ε
    r := r
    hδ := hδ
    hε := hε
    hr := hr
    hr_le_δ := (min_le_right _ _).trans (min_le_left _ _)
    geod := geod
    vel := vel
    expMap := expMap
    invMap := invMap
    hgeod_mem := hgeod_mem
    hgeod_eq := hgeod_eq
    hvel_eq := hvel_eq
    hgeod_zero := hgeod_zero
    hscale := hscale
    hexp_eq := fun _ _ => rfl
    hexp_c1 := hexp_c1
    hball_sub_δ := fun p hp v hv =>
      Metric.ball_subset_ball (min_le_left _ _)
        (hball_sub_δ' p (Metric.ball_subset_ball (min_le_right _ _) hp) v hv)
    hspeed := hspeed
    hleft_inv := hleft_inv_all
    hright_inv := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      exact hright_inv_all p q hq.1
    hinv_lt := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      exact hq.2
    hopen_V := fun p hp => by
      rw [hopen_V_aux p hp]
      refine isOpen_iff_mem_nhds.mpr fun q ⟨ht, hlt⟩ => ?_
      have hc_pair : ContinuousAt (fun q' : F => (p, q')) q := continuousAt_const.prodMk continuousAt_id
      have hcs : ContinuousAt (fun q' : F => invMap p q') q :=
        continuousAt_snd.comp ((ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds ht)).comp hc_pair)
      have hcg : ContinuousAt (fun q' : F => ⟪G p (invMap p q'), invMap p q'⟫) q :=
        (continuousAt_const.clm_apply hcs).inner hcs
      filter_upwards [hc_pair.preimage_mem_nhds (ψ.open_target.mem_nhds ht),
        hcg.preimage_mem_nhds (Iio_mem_nhds hlt)] with q' a1 a2
      exact ⟨a1, a2⟩
    hinv_c1_V := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
      have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
      have hvδ : invMap p q ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p hp' (invMap p q) hq.2.le)
      have hc1_symm : ContDiffAt ℝ 1 ψ.symm (p, q) := by
        have heq : Ψ (p, invMap p q) = (p, q) := by simp [Ψ, hright_inv_all p q hq.1]
        rw [← heq]
        exact (hpv_prop p hpδ (invMap p q) hvδ).2.2.2.2.2
      exact contDiffAt_snd.comp q (hc1_symm.comp q (contDiffAt_const.prodMk contDiffAt_id))
    hr_sub_V := fun p hp q hq => by
      have hpq : (p, q) ∈ Metric.ball (x₀, x₀) r₀ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_left _ _))
          (lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_left _ _))
      have hpr := hr₀_prop hpq
      refine ⟨?_, hpr.2.2.2.2.1⟩
      rw [hopen_V_aux p hp]
      exact ⟨hpr.1, hpr.2.2.2.2.1.trans (by nlinarith)⟩
    hgauss := hgauss
    hDf_inj := hDf_inj
    hradial := hradial
    hexp_c1_joint := fun p hp v hv =>
      (evalCM (E := F) (1 : UI)).contDiff.contDiffAt.comp (p, v) (hgeod_c1 p hp v hv)
    hvel_c1_joint := hvel_c1
    hinv_c1_joint := fun p hp q hq => by
      rw [hopen_V_aux p hp] at hq
      have hp' : p ∈ Metric.ball x₀ δ' := Metric.ball_subset_ball (min_le_right _ _) hp
      have hpδ : p ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_left _ _) hp'
      have hvδ : invMap p q ∈ Metric.ball (0 : F) δ :=
        Metric.ball_subset_ball (min_le_left _ _) (hball_sub_δ' p hp' (invMap p q) hq.2.le)
      have hc1_symm : ContDiffAt ℝ 1 ψ.symm (p, q) := by
        have heq : Ψ (p, invMap p q) = (p, q) := by simp [Ψ, hright_inv_all p q hq.1]
        rw [← heq]
        exact (hpv_prop p hpδ (invMap p q) hvδ).2.2.2.2.2
      exact contDiffAt_snd.comp (p, q) hc1_symm
    hDf_zero := fun p hp => by
      apply ContinuousLinearMap.ext; intro w
      have hfd := ((hexp_c1 p hp 0 (Metric.mem_ball_self hδ)).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => s • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hfd' : HasFDerivAt (fun v' => expMap (p, v')) (fderiv ℝ (fun v' => expMap (p, v')) 0)
          ((0 : ℝ) • w) := by simpa [zero_smul] using hfd
      have hlhs : HasDerivWithinAt (fun s : ℝ => expMap (p, s • w))
          (fderiv ℝ (fun v' => expMap (p, v')) 0 w) (Icc (0 : ℝ) 1) 0 := by
        simpa [Function.comp_def] using (hfd'.comp_hasDerivAt 0 hline).hasDerivWithinAt
      by_cases hw : w = 0
      · simp [hw]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let t₀ : ℝ := min 1 (δ / (2 * ‖w‖))
      have ht₀ : 0 < t₀ := by positivity
      have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
      let w₀ : F := t₀ • w
      have hw₀_δ : w₀ ∈ Metric.ball (0 : F) δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₀.le]
        have : t₀ ≤ δ / (2 * ‖w‖) := min_le_right _ _
        have hle : t₀ * ‖w‖ ≤ δ / 2 := by
          have := mul_le_mul_of_nonneg_right this hw_pos.le
          field_simp at this
          linarith
        linarith
      have hsub : Icc (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht₀_le1
      have heq_on : EqOn (fun s : ℝ => expMap (p, s • w))
          (fun s : ℝ => p + intFun (vel (p, w₀)) (s / t₀)) (Icc 0 t₀) := by
        intro s hs
        have hlam : s / t₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 ht₀.le, (div_le_one ht₀).mpr hs.2⟩
        have hsw : s • w = (s / t₀) • w₀ := by
          simp only [w₀, smul_smul]; congr 1; field_simp [ht₀.ne']
        change expMap (p, s • w) = _
        rw [hsw]
        change geod (p, (s / t₀) • w₀) 1 = _
        rw [hscale p hp w₀ hw₀_δ (s / t₀) hlam 1]
        have hge := hgeod_eq p hp w₀ hw₀_δ
          ⟨(s / t₀) * (1 : ℝ), ⟨mul_nonneg hlam.1 zero_le_one, by nlinarith [hlam.1, hlam.2]⟩⟩
        simpa [intFun, mul_one] using hge
      have hdiv : HasDerivAt (fun s : ℝ => s / t₀) t₀⁻¹ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).div_const t₀
      have hrhs0 : HasDerivAt (fun s : ℝ => p + intFun (vel (p, w₀)) (s / t₀))
          (t₀⁻¹ • vel (p, w₀) 0) 0 := by
        have hint : HasDerivAt (intFun (vel (p, w₀))) (vel (p, w₀) 0) (0 / t₀) := by
          rw [zero_div]; exact hasDerivAt_intFun (vel (p, w₀)) 0
        exact ((hint.scomp 0 hdiv).const_add p)
      have hv0 : vel (p, w₀) 0 = w₀ := by
        have := hvel_eq p hp w₀ hw₀_δ 0; simpa using this
      rw [hv0] at hrhs0
      have hwt : t₀⁻¹ • w₀ = w := by simp [w₀, smul_smul, inv_mul_cancel₀ ht₀.ne']
      rw [hwt] at hrhs0
      have h1 := ((hlhs.mono hsub).congr heq_on.symm (heq_on.symm (left_mem_Icc.mpr ht₀.le))).derivWithin
        (uniqueDiffOn_Icc ht₀ 0 (left_mem_Icc.mpr ht₀.le))
      have h2 := hrhs0.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc ht₀ 0 (left_mem_Icc.mpr ht₀.le))
      exact h1.symm.trans h2
    hvel_zero := hvel_zero
    hvel_scale := hvel_scale
  }⟩

end LocalMetric

/-! ### Section 3: Gauss's lemma curve inequality and rigidity -/

section CurveGauss

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def gNorm (G : F → F →L[ℝ] F) (x v : F) : ℝ := √⟪G x v, v⟫

omit [FiniteDimensional ℝ F] in
lemma gNorm_nonneg (G : F → F →L[ℝ] F) (x v : F) : 0 ≤ gNorm G x v := Real.sqrt_nonneg _

omit [FiniteDimensional ℝ F] in
lemma gNorm_pos {G : F → F →L[ℝ] F} {x v : F} (hpos : 0 < ⟪G x v, v⟫) : 0 < gNorm G x v :=
  Real.sqrt_pos.mpr hpos

omit [FiniteDimensional ℝ F] in
lemma gNorm_sq {G : F → F →L[ℝ] F} {x v : F} (hnn : 0 ≤ ⟪G x v, v⟫) :
    gNorm G x v ^ 2 = ⟪G x v, v⟫ :=
  Real.sq_sqrt hnn

omit [FiniteDimensional ℝ F] in
lemma gNorm_smul {G : F → F →L[ℝ] F} {x v : F} {c : ℝ} :
    gNorm G x (c • v) = |c| * gNorm G x v := by
  unfold gNorm
  have heq : ⟪G x (c • v), c • v⟫ = c ^ 2 * ⟪G x v, v⟫ := by
    simp [map_smul, inner_smul_left, inner_smul_right, sq, mul_assoc]
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ F] in
lemma gNorm_zero (G : F → F →L[ℝ] F) (x : F) : gNorm G x 0 = 0 := by
  simp [gNorm]

omit [FiniteDimensional ℝ F] in
lemma gNorm_nonneg_of_pos {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v : F) : 0 ≤ ⟪G x v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hpos v hv).le

omit [FiniteDimensional ℝ F] in
lemma gNorm_eq_zero_iff {G : F → F →L[ℝ] F} {x : F}
    (hpos : ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫) (v : F) :
    gNorm G x v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (gNorm_pos (hpos v hne)).ne' h
  · rintro rfl; exact gNorm_zero G x

lemma curve_gauss_pointwise {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {σ : ℝ → F} {σ' : F} {s : Set ℝ} {t : ℝ}
    (hσd : HasDerivWithinAt σ σ' s t)
    (hσV : σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}))
    (hσ_ne : σ t ≠ p) :
    let ξ := fun τ => data.invMap p (σ τ)
    let ρ := fun τ => gNorm G p (ξ τ)
    let u := fun τ => (ρ τ)⁻¹ • ξ τ
    ∃ (ρ' : ℝ) (u' : F),
      HasDerivWithinAt ρ ρ' s t ∧
      HasDerivWithinAt u u' s t ∧
      ρ' ≤ gNorm G (σ t) σ' ∧
      (ρ' = gNorm G (σ t) σ' → u' = 0) := by
  intro ξ ρ u
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hpΩ : p ∈ Ω := by
    have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
    rwa [data.hgeod_zero p hpδ 0] at this
  have hξ_lt : ⟪G p (ξ t), ξ t⟫ < data.ε ^ 2 := data.hinv_lt p hp (σ t) hσV
  have hξ_δ : ξ t ∈ Metric.ball (0 : F) data.δ := data.hball_sub_δ p hp (ξ t) hξ_lt.le
  have hexp_ξ : data.expMap (p, ξ t) = σ t := data.hright_inv p hp (σ t) hσV
  have hσΩ : σ t ∈ Ω := by
    have := data.hgeod_mem p hpδ (ξ t) hξ_δ 1
    rwa [← data.hexp_eq, hexp_ξ] at this
  have hξ_ne : ξ t ≠ 0 := by
    intro h0
    apply hσ_ne
    rw [← hexp_ξ, h0, data.hexp_eq, data.hgeod_zero p hpδ 1]
  have hρ_pos : 0 < ρ t := gNorm_pos (hpos p hpΩ (ξ t) hξ_ne)
  have hρ_ne : ρ t ≠ 0 := hρ_pos.ne'
  have hinv_fd : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
    ((data.hinv_c1_V p hp (σ t) hσV).differentiableAt one_ne_zero).hasFDerivAt
  let ξ' : F := fderiv ℝ (data.invMap p) (σ t) σ'
  have hξd : HasDerivWithinAt ξ ξ' s t := hinv_fd.comp_hasDerivWithinAt t hσd
  let D : F →L[ℝ] F := fderiv ℝ (fun v' => data.expMap (p, v')) (ξ t)
  have hD_ξ' : D ξ' = σ' := by
    have hexp_fd : HasFDerivAt (fun v' => data.expMap (p, v')) D (ξ t) :=
      ((data.hexp_c1 p hpδ (ξ t) hξ_δ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_id : (fun v' => data.invMap p (data.expMap (p, v'))) =ᶠ[𝓝 (ξ t)] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξ_δ] with v' hv'
      exact data.hleft_inv p hpδ v' hv'
    have hcomp_id2 : (fun q => data.expMap (p, data.invMap p q)) =ᶠ[𝓝 (σ t)] id := by
      filter_upwards [(data.hopen_V p hp).mem_nhds hσV] with q hq
      exact data.hright_inv p hp q hq
    have hexp_fd' : HasFDerivAt (fun v' => data.expMap (p, v')) D (data.invMap p (σ t)) := hexp_fd
    have hcomp_fd2 : HasFDerivAt (fun q => data.expMap (p, data.invMap p q))
        (D ∘L fderiv ℝ (data.invMap p) (σ t)) (σ t) :=
      hexp_fd'.comp (σ t) hinv_fd
    have hright_id : D ∘L fderiv ℝ (data.invMap p) (σ t) = ContinuousLinearMap.id ℝ F :=
      (hcomp_fd2.congr_of_eventuallyEq hcomp_id2.symm).unique (hasFDerivAt_id (σ t))
    have := congrArg (fun L : F →L[ℝ] F => L σ') hright_id
    simpa [ξ'] using this
  have hsq_d : HasDerivWithinAt (fun τ => ⟪G p (ξ τ), ξ τ⟫) (2 * ⟪G p (ξ t), ξ'⟫) s t := by
    have hGξ : HasDerivWithinAt (fun τ => G p (ξ τ)) (G p ξ') s t :=
      (G p).hasFDerivAt.comp_hasDerivWithinAt t hξd
    have h := hGξ.inner ℝ hξd
    have hval : ⟪G p (ξ t), ξ'⟫ + ⟪G p ξ', ξ t⟫ = 2 * ⟪G p (ξ t), ξ'⟫ := by
      rw [hsym p hpΩ ξ' (ξ t)]; ring
    rwa [hval] at h
  let ρ' : ℝ := (ρ t)⁻¹ * ⟪G p (ξ t), ξ'⟫
  have hρd : HasDerivWithinAt ρ ρ' s t := by
    have h := hsq_d.sqrt (hpos p hpΩ (ξ t) hξ_ne).ne'
    have hval : 2 * ⟪G p (ξ t), ξ'⟫ / (2 * √⟪G p (ξ t), ξ t⟫) = ρ' := by
      change 2 * ⟪G p (ξ t), ξ'⟫ / (2 * ρ t) = (ρ t)⁻¹ * ⟪G p (ξ t), ξ'⟫
      field_simp [hρ_ne]
    rwa [hval] at h
  have hinv_ρd : HasDerivWithinAt (fun τ => (ρ τ)⁻¹) (-(ρ t ^ 2)⁻¹ * ρ') s t := by
    have h := hρd.inv hρ_ne
    have hval : -ρ' / ρ t ^ 2 = -(ρ t ^ 2)⁻¹ * ρ' := by ring
    rwa [hval] at h
  let u' : F := (ρ t)⁻¹ • (ξ' - ρ' • u t)
  have hud : HasDerivWithinAt u u' s t := by
    have h := hinv_ρd.smul hξd
    have hval : (ρ t)⁻¹ • ξ' + (-(ρ t ^ 2)⁻¹ * ρ') • ξ t = u' := by
      simp only [u', u, smul_sub, smul_smul]
      have : (ρ t)⁻¹ * (ρ' * (ρ t)⁻¹) = (ρ t ^ 2)⁻¹ * ρ' := by field_simp [hρ_ne]
      rw [sub_eq_add_neg, ← neg_smul, neg_mul, this]
    rwa [hval] at h
  have horth : ⟪G p (ξ t), u'⟫ = 0 := by
    have hsq : ⟪G p (ξ t), ξ t⟫ = ρ t ^ 2 := (gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le).symm
    simp only [u', u, inner_smul_right, inner_sub_right, hsq, ρ']
    field_simp [hρ_ne]
    ring
  have hξ'_split : ξ' = ((ρ t)⁻¹ * ρ') • ξ t + (ρ t) • u' := by
    simp only [u', u, smul_sub, smul_smul]
    rw [show ρ t * ((ρ t)⁻¹ * (ρ' * (ρ t)⁻¹)) = (ρ t)⁻¹ * ρ' by field_simp [hρ_ne]]
    rw [show ρ t * (ρ t)⁻¹ = (1 : ℝ) by field_simp [hρ_ne], one_smul]
    abel
  have hσ'_split : σ' = ((ρ t)⁻¹ * ρ') • D (ξ t) + D ((ρ t) • u') := by
    rw [← hD_ξ', hξ'_split, map_add, map_smul]
  have hcross : ⟪G (σ t) (D (ξ t)), D ((ρ t) • u')⟫ = 0 := by
    have hg := data.hgauss p hpδ (ξ t) hξ_δ ((ρ t) • u')
    rw [hexp_ξ] at hg
    rw [hg, inner_smul_right, horth, mul_zero]
  have hrad_sq : ⟪G (σ t) (D (ξ t)), D (ξ t)⟫ = ρ t ^ 2 := by
    have hg := data.hgauss p hpδ (ξ t) hξ_δ (ξ t)
    rw [hexp_ξ] at hg
    rw [hg, gNorm_sq (hpos p hpΩ (ξ t) hξ_ne).le]
  have hpyth : ⟪G (σ t) σ', σ'⟫ = ρ' ^ 2 + ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ := by
    rw [hσ'_split, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hsym (σ t) hσΩ (D ((ρ t) • u')) (D (ξ t)), hcross, hrad_sq]
    simp only [RCLike.conj_to_real]
    field_simp [hρ_ne]
    ring
  have htang_nn : 0 ≤ ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ :=
    gNorm_nonneg_of_pos (hpos (σ t) hσΩ) _
  have hρ'_le : ρ' ≤ gNorm G (σ t) σ' := by
    have h1 : ρ' ^ 2 ≤ ⟪G (σ t) σ', σ'⟫ := by linarith
    calc ρ' ≤ |ρ'| := le_abs_self _
      _ = √(ρ' ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √⟪G (σ t) σ', σ'⟫ := Real.sqrt_le_sqrt h1
  refine ⟨ρ', u', hρd, hud, hρ'_le, fun heq => ?_⟩
  have hsq_eq : ⟪G (σ t) σ', σ'⟫ = ρ' ^ 2 := by
    have hnn := gNorm_nonneg_of_pos (hpos (σ t) hσΩ) σ'
    rw [← gNorm_sq hnn, ← heq]
  have htang_zero : ⟪G (σ t) (D ((ρ t) • u')), D ((ρ t) • u')⟫ = 0 := by linarith
  have hD_zero : D ((ρ t) • u') = 0 := by
    by_contra hne
    exact (hpos (σ t) hσΩ _ hne).ne' htang_zero
  have hru_zero : (ρ t) • u' = 0 :=
    data.hDf_inj p hpδ (ξ t) hξ_δ (by rwa [map_zero])
  exact (smul_eq_zero.mp hru_zero).resolve_left hρ_ne

omit [FiniteDimensional ℝ F] in
lemma continuousOn_speed {Ω : Set F} {G : F → F →L[ℝ] F} (hG : ContinuousOn G Ω)
    {a b : ℝ} {σ : ℝ → F} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hσΩ : ∀ t ∈ Icc a b, σ t ∈ Ω)
    (hab : a < b) :
    ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t)) (Icc a b) := by
  have hd : ContinuousOn (derivWithin σ (Icc a b)) (Icc a b) :=
    (hσ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).clm_apply continuousOn_const
      |>.congr fun t ht => (fderivWithin_derivWithin (f := σ) (s := Icc a b) (x := t)).symm
  have hGc : ContinuousOn (fun t => G (σ t)) (Icc a b) := hG.comp hσ.continuousOn hσΩ
  exact Real.continuous_sqrt.comp_continuousOn ((hGc.clm_apply hd).inner hd)

lemma eq_zero_of_nonneg_continuousOn_integral_eq_zero {a b : ℝ} (hlt : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
  have hab : a ≤ b := hlt.le
  have hmem : ∀ᶠ s in 𝓝[Icc a b] t, f t / 2 < f s :=
    (hf t ht).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let l := max a (t - δ / 2)
  let r := min b (t + δ / 2)
  have hlr : l < r := by
    simp only [l, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have hsub : Icc l r ⊆ Icc a b := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hlow : ∀ s ∈ Icc l r, f t / 2 ≤ f s := by
    intro s hs
    apply le_of_lt
    apply hδ_sub
    refine ⟨?_, hsub hs⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1, le_max_right a (t - δ / 2)],
           by linarith [hs.2, min_le_right b (t + δ / 2)]⟩
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have h1 : ∫ s in l..r, f t / 2 ≤ ∫ s in l..r, f s :=
    intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const
      (hfi.mono_set (by rw [uIcc_of_le hlr.le, uIcc_of_le hab]; exact hsub)) hlow
  have h2 : ∫ s in l..r, f s ≤ ∫ s in a..b, f s := by
    have ha_l : a ≤ l := le_max_left _ _
    have hr_b : r ≤ b := min_le_left _ _
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le ha_l, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl (hlr.le.trans hr_b)))
      (hfi.mono_set (by rw [uIcc_of_le hlr.le, uIcc_of_le hab]; exact hsub))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le (ha_l.trans hlr.le), uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hr_b))
      (hfi.mono_set (by rw [uIcc_of_le hr_b, uIcc_of_le hab]; exact Icc_subset_Icc (ha_l.trans hlr.le) le_rfl))
    have hnn1 : 0 ≤ ∫ s in a..l, f s :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun s hs => hnn s ⟨hs.1, hs.2.trans (hlr.le.trans (min_le_left _ _))⟩
    have hnn2 : 0 ≤ ∫ s in r..b, f s :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun s hs => hnn s ⟨((le_max_left _ _).trans hlr.le).trans hs.1, hs.2⟩
    linarith
  have hpos_int : 0 < ∫ s in l..r, f t / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  linarith

lemma curve_gauss_integral {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hG : ContinuousOn G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {a b : ℝ} (hab : a ≤ b) {σ : ℝ → F}
    (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (hσV : ∀ t ∈ Icc a b, σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}) ∧ σ t ≠ p) :
    let ξ := fun τ => data.invMap p (σ τ)
    let ρ := fun τ => gNorm G p (ξ τ)
    let u := fun τ => (ρ τ)⁻¹ • ξ τ
    ρ b - ρ a ≤ ∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t) ∧
    ((∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t)) = ρ b - ρ a → u b = u a) := by
  intro ξ ρ u
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hσΩ : ∀ t ∈ Icc a b, σ t ∈ Ω := by
    intro t ht
    have hvδ := data.hball_sub_δ p hp (ξ t) (data.hinv_lt p hp (σ t) (hσV t ht).1).le
    have := data.hgeod_mem p hpδ (ξ t) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp (σ t) (hσV t ht).1] at this
  have hpt : ∀ t ∈ Icc a b,
      HasDerivWithinAt ρ (derivWithin ρ (Icc a b) t) (Icc a b) t ∧
      HasDerivWithinAt u (derivWithin u (Icc a b) t) (Icc a b) t ∧
      derivWithin ρ (Icc a b) t ≤ gNorm G (σ t) (derivWithin σ (Icc a b) t) ∧
      (derivWithin ρ (Icc a b) t = gNorm G (σ t) (derivWithin σ (Icc a b) t) →
        derivWithin u (Icc a b) t = 0) := by
    intro t ht
    have hσd : HasDerivWithinAt σ (derivWithin σ (Icc a b) t) (Icc a b) t :=
      (hσ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    obtain ⟨ρ', u', hρd, hud, hle, hrig⟩ :=
      curve_gauss_pointwise hpos hsym data hp hσd (hσV t ht).1 (hσV t ht).2
    have hρeq : derivWithin ρ (Icc a b) t = ρ' :=
      hρd.derivWithin (uniqueDiffOn_Icc hlt t ht)
    have hueq : derivWithin u (Icc a b) t = u' :=
      hud.derivWithin (uniqueDiffOn_Icc hlt t ht)
    rw [hρeq, hueq]
    exact ⟨hρeq.symm ▸ hρd, hueq.symm ▸ hud, hle, hrig⟩
  have hρ_cont : ContinuousOn (derivWithin ρ (Icc a b)) (Icc a b) := by
    have hξ_c1 : ContDiffOn ℝ 1 ξ (Icc a b) := fun t ht =>
      (data.hinv_c1_V p hp (σ t) (hσV t ht).1).contDiffWithinAt.comp t (hσ t ht)
        (fun _ _ => mem_univ _)
    have hρ_c1 : ContDiffOn ℝ 1 ρ (Icc a b) := by
      intro t ht
      have hξ_ne : ξ t ≠ 0 := by
        intro h0; apply (hσV t ht).2
        have hr := data.hright_inv p hp (σ t) (hσV t ht).1
        rw [show data.invMap p (σ t) = 0 from h0, data.hexp_eq, data.hgeod_zero p hpδ 1] at hr
        exact hr.symm
      have hpΩ : p ∈ Ω := by
        have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
        rwa [data.hgeod_zero p hpδ 0] at this
      have hsq_c1 : ContDiffWithinAt ℝ 1 (fun τ => ⟪G p (ξ τ), ξ τ⟫) (Icc a b) t :=
        ((G p).contDiff.contDiffAt.comp_contDiffWithinAt t (hξ_c1 t ht)).inner ℝ (hξ_c1 t ht)
      exact (Real.contDiffAt_sqrt (hpos p hpΩ (ξ t) hξ_ne).ne').comp_contDiffWithinAt t hsq_c1
    exact (hρ_c1.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt) le_rfl).clm_apply continuousOn_const
      |>.congr fun t ht => (fderivWithin_derivWithin (f := ρ) (s := Icc a b) (x := t)).symm
  have hsp_cont : ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t)) (Icc a b) :=
    continuousOn_speed hG hσ hσΩ hlt
  have hftc : ∫ t in a..b, derivWithin ρ (Icc a b) t = ρ b - ρ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hpt t ht).1.continuousWithinAt)
      (fun t ht => by
        have hd := (hpt t ⟨ht.1.le, ht.2.le⟩).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        exact hd)
      (hρ_cont.intervalIntegrable_of_Icc hab)
  have hle_int : ρ b - ρ a ≤ ∫ t in a..b, gNorm G (σ t) (derivWithin σ (Icc a b) t) := by
    rw [← hftc]
    exact intervalIntegral.integral_mono_on hab
      (hρ_cont.intervalIntegrable_of_Icc hab)
      (hsp_cont.intervalIntegrable_of_Icc hab)
      fun t ht => (hpt t ht).2.2.1
  refine ⟨hle_int, fun heq => ?_⟩
  let diff : ℝ → ℝ := fun t => gNorm G (σ t) (derivWithin σ (Icc a b) t) - derivWithin ρ (Icc a b) t
  have hdiff_zero : ∀ t ∈ Icc a b, diff t = 0 :=
    eq_zero_of_nonneg_continuousOn_integral_eq_zero hlt (hsp_cont.sub hρ_cont)
      (fun t ht => sub_nonneg.mpr (hpt t ht).2.2.1)
      (by
        rw [intervalIntegral.integral_sub (hsp_cont.intervalIntegrable_of_Icc hab)
          (hρ_cont.intervalIntegrable_of_Icc hab), hftc, heq, sub_self])
  have hu_zero : ∀ t ∈ Icc a b, derivWithin u (Icc a b) t = 0 := fun t ht =>
    (hpt t ht).2.2.2 (sub_eq_zero.mp (hdiff_zero t ht)).symm
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (f := u)
    (fun t ht => (hpt t ht).2.1.differentiableWithinAt)
    (fun t ht => by
      apply ContinuousLinearMap.ext; intro s
      have h0 : fderivWithin ℝ u (Icc a b) t 1 = 0 := by
        rw [fderivWithin_derivWithin]
        exact hu_zero t ht
      have := congrArg (fun v => s • v) h0
      rw [← map_smul, smul_eq_mul, mul_one, smul_zero] at this
      exact this)
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)

lemma curve_gauss_from_center {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hG : ContinuousOn G Ω)
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p : F} (hp : p ∈ Metric.ball x₀ data.r)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {σ : ℝ → F}
    (hσ : ContDiffOn ℝ 1 σ (Icc 0 t₁))
    (hσ0 : σ 0 = p)
    (hσV : ∀ t ∈ Icc 0 t₁, σ t ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2})) :
    gNorm G p (data.invMap p (σ t₁)) ≤
      ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hσΩ : ∀ t ∈ Icc 0 t₁, σ t ∈ Ω := by
    intro t ht
    have hvδ := data.hball_sub_δ p hp (data.invMap p (σ t)) (data.hinv_lt p hp (σ t) (hσV t ht)).le
    have := data.hgeod_mem p hpδ (data.invMap p (σ t)) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp (σ t) (hσV t ht)] at this
  have hinv_p : data.invMap p p = 0 := by
    have := data.hleft_inv p hpδ 0 (Metric.mem_ball_self data.hδ)
    rwa [data.hexp_eq, data.hgeod_zero p hpδ 1] at this
  rcases ht₁.eq_or_lt with rfl | hlt
  · simp [hσ0, hinv_p, gNorm_zero]
  have hsp_cont : ContinuousOn (fun t => gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t)) (Icc 0 t₁) :=
    continuousOn_speed hG hσ hσΩ hlt
  by_cases hend : σ t₁ = p
  · rw [hend, hinv_p, gNorm_zero]
    exact intervalIntegral.integral_nonneg ht₁ fun t _ => gNorm_nonneg _ _ _
  let S : Set ℝ := {t ∈ Icc 0 t₁ | σ t = p}
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr ht₁, hσ0⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ h => h.1.2⟩
  have hS_closed : IsClosed S :=
    hσ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := IsClosed.csSup_mem hS_closed hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h => hend (h ▸ ht₀_mem.2)
  have hne_after : ∀ t ∈ Ioc t₀ t₁, σ t ≠ p := fun t ht h =>
    (not_le_of_gt ht.1) (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, h⟩)
  let ρ : ℝ → ℝ := fun τ => gNorm G p (data.invMap p (σ τ))
  have hρ_bound : ∀ s ∈ Ioo t₀ t₁,
      ρ t₁ - ρ s ≤ ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
    intro s hs
    have hs_in : Icc s t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc (ht₀_mem.1.1.trans hs.1.le) le_rfl
    have hgi := (curve_gauss_integral hG hpos hsym data hp hs.2.le
      (hσ.mono hs_in) (fun t ht => ⟨hσV t (hs_in ht), hne_after t ⟨hs.1.trans_le ht.1, ht.2⟩⟩)).1
    have hcongr : ∫ t in s..t₁, gNorm G (σ t) (derivWithin σ (Icc s t₁) t) =
        ∫ t in s..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
      refine intervalIntegral.integral_congr_ae (μ := volume) ?_
      filter_upwards [compl_mem_ae_iff.mpr (show (volume : Measure ℝ) ({t₁} : Set ℝ) = 0 by simp)]
        with t ht hmem
      rw [uIoc_of_le hs.2.le] at hmem
      have ht_lt : t < t₁ := lt_of_le_of_ne hmem.2 (by simpa using ht)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 ht_lt),
        derivWithin_of_mem_nhds (Icc_mem_nhds ((ht₀_mem.1.1.trans hs.1.le).trans_lt hmem.1) ht_lt)]
    rw [hcongr] at hgi
    have hfi : IntervalIntegrable (fun t => gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t)) volume 0 t₁ :=
      hsp_cont.intervalIntegrable_of_Icc ht₁
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfi.mono_set (by rw [uIcc_of_le (ht₀_mem.1.1.trans hs.1.le), uIcc_of_le ht₁]; exact Icc_subset_Icc le_rfl hs.2.le))
      (hfi.mono_set (by rw [uIcc_of_le hs.2.le, uIcc_of_le ht₁]; exact hs_in))
    have hnn0 : 0 ≤ ∫ t in (0 : ℝ)..s, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) :=
      intervalIntegral.integral_nonneg (ht₀_mem.1.1.trans hs.1.le) fun t _ => gNorm_nonneg _ _ _
    linarith
  have hρ_tend : Tendsto (fun s => ρ t₁ - ρ s) (𝓝[>] t₀) (𝓝 (ρ t₁)) := by
    have hρc : ContinuousWithinAt ρ (Icc 0 t₁) t₀ := by
      have h1 : ContinuousWithinAt (fun τ => data.invMap p (σ τ)) (Icc 0 t₁) t₀ :=
        (data.hinv_c1_V p hp (σ t₀) (hσV t₀ ht₀_mem.1)).continuousAt.comp_continuousWithinAt
          (hσ.continuousOn t₀ ht₀_mem.1)
      exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (((continuousAt_const.clm_apply continuousAt_id).inner continuousAt_id).comp_continuousWithinAt h1)
    have hρ_t0 : ρ t₀ = 0 := by simp [ρ, ht₀_mem.2, hinv_p, gNorm_zero]
    have hmem_Icc : Icc 0 t₁ ∈ 𝓝[>] t₀ := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      exact ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    have ht_ρ : Tendsto ρ (𝓝[>] t₀) (𝓝 0) := by
      rw [← hρ_t0]
      exact hρc.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem_Icc)
    simpa [sub_zero] using tendsto_const_nhds.sub ht_ρ
  have hev : ∀ᶠ s in 𝓝[>] t₀,
      ρ t₁ - ρ s ≤ ∫ t in (0 : ℝ)..t₁, gNorm G (σ t) (derivWithin σ (Icc 0 t₁) t) := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
    exact hρ_bound s hs
  exact le_of_tendsto hρ_tend hev

end CurveGauss

end

end HeliumH3

/-! ### Section 4: Manifold pullback, exact local distance formula, and main theorem -/

section ManifoldH3

open Bundle Manifold Filter Set MeasureTheory HeliumH3
open scoped ContDiff Topology ENNReal NNReal RealInnerProductSpace
noncomputable section

section H3Geometry

open Manifold Bundle
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- Exact Fréchet derivative of the local radial distance function `q ↦ gNorm G p (invMap p q)`. -/
lemma hasFDerivAt_gNorm_invMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Ω : Set F} {G : F → F →L[ℝ] F} {x₀ : F}
    (hpos : ∀ x ∈ Ω, ∀ v : F, v ≠ 0 → 0 < ⟪G x v, v⟫)
    (hsym : ∀ x ∈ Ω, ∀ v w : F, ⟪G x v, w⟫ = ⟪G x w, v⟫)
    (data : LocalExpData Ω G x₀)
    {p q : F} (hp : p ∈ Metric.ball x₀ data.r)
    (hqV : q ∈ data.expMap '' (({p} : Set F) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}))
    (hq_ne : q ≠ p) :
    HasFDerivAt (fun q' => gNorm G p (data.invMap p q'))
      (innerSL ℝ (G q ((gNorm G p (data.invMap p q))⁻¹ • data.vel (p, data.invMap p q) 1))) q := by
  have hpδ : p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp
  have hpΩ : p ∈ Ω := by
    have := data.hgeod_mem p hpδ 0 (Metric.mem_ball_self data.hδ) 0
    rwa [data.hgeod_zero p hpδ 0] at this
  let ξ := data.invMap p q
  let ρ := gNorm G p ξ
  have hξ_lt : ⟪G p ξ, ξ⟫ < data.ε ^ 2 := data.hinv_lt p hp q hqV
  have hξ_δ : ξ ∈ Metric.ball (0 : F) data.δ := data.hball_sub_δ p hp ξ hξ_lt.le
  have hexp_ξ : data.expMap (p, ξ) = q := data.hright_inv p hp q hqV
  have hξ_ne : ξ ≠ 0 := by
    intro h0; apply hq_ne
    rw [← hexp_ξ, h0, data.hexp_eq, data.hgeod_zero p hpδ 1]
  have hρ_pos : 0 < ρ := gNorm_pos (hpos p hpΩ ξ hξ_ne)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hinv_fd : HasFDerivAt (data.invMap p) (fderiv ℝ (data.invMap p) q) q :=
    ((data.hinv_c1_V p hp q hqV).differentiableAt one_ne_zero).hasFDerivAt
  have hsq_fd : HasFDerivAt (fun q' => ⟪G p (data.invMap p q'), data.invMap p q'⟫)
      ((innerSL ℝ (G p ξ)).comp (fderiv ℝ (data.invMap p) q) +
        (innerSL ℝ ξ).comp ((G p).comp (fderiv ℝ (data.invMap p) q))) q := by
    have h1 := ((G p).hasFDerivAt.comp q hinv_fd).inner ℝ hinv_fd
    refine h1.congr_fderiv ?_
    ext w
    simp [fderivInnerCLM_apply, innerSL_apply_apply]
    rw [real_inner_comm ξ]
  have hgn_fd := hsq_fd.sqrt (hpos p hpΩ ξ hξ_ne).ne'
  refine hgn_fd.congr_fderiv ?_
  ext w
  let ξ' := fderiv ℝ (data.invMap p) q w
  let D : F →L[ℝ] F := fderiv ℝ (fun v' => data.expMap (p, v')) ξ
  have hD_ξ' : D ξ' = w := by
    have hexp_fd : HasFDerivAt (fun v' => data.expMap (p, v')) D (data.invMap p q) :=
      ((data.hexp_c1 p hpδ ξ hξ_δ).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp_id : (fun q' => data.expMap (p, data.invMap p q')) =ᶠ[𝓝 q] id := by
      filter_upwards [(data.hopen_V p hp).mem_nhds hqV] with q' hq'
      exact data.hright_inv p hp q' hq'
    have hright_id : D ∘L fderiv ℝ (data.invMap p) q = ContinuousLinearMap.id ℝ F :=
      ((hexp_fd.comp q hinv_fd).congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id q)
    exact congrArg (fun L : F →L[ℝ] F => L w) hright_id
  have hgauss := data.hgauss p hpδ ξ hξ_δ ξ'
  rw [hexp_ξ, data.hradial p hpδ ξ hξ_δ, hD_ξ'] at hgauss
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, one_div]
  change (2 * ρ)⁻¹ * (⟪G p ξ, ξ'⟫ + ⟪ξ, G p ξ'⟫) = ⟪G q (ρ⁻¹ • data.vel (p, ξ) 1), w⟫
  rw [real_inner_comm (G p ξ') ξ, hsym p hpΩ ξ' ξ, map_smul, inner_smul_left]
  simp only [RCLike.conj_to_real]
  rw [hgauss]
  field_simp [hρ_ne]
  ring

/-- Local Riemannian chart package around a point `z : M`. -/
structure ChartPkg (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (z : M) where
  G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)
  hG_smooth : ContDiffOn ℝ 2 G (chartAt (EuclideanSpace ℝ (Fin m)) z).target
  hG_sym : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).target,
    ∀ v w, ⟪G x v, w⟫ = ⟪G x w, v⟫
  hG_pos : ∀ x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).target,
    ∀ v, v ≠ 0 → 0 < ⟪G x v, v⟫
  data : LocalExpData (chartAt (EuclideanSpace ℝ (Fin m)) z).target G
    ((chartAt (EuclideanSpace ℝ (Fin m)) z) z)
  hU_open : IsOpen ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)
  hz_U : z ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)
  hnorm_chart : ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).source,
    ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y,
    ‖v‖ = gNorm G ((chartAt (EuclideanSpace ℝ (Fin m)) z) y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (chartAt (EuclideanSpace ℝ (Fin m)) z) y v)
  hVp_sub_Ω : ∀ p ∈ Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r,
    data.expMap '' (({p} : Set _) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2}) ⊆
      (chartAt (EuclideanSpace ℝ (Fin m)) z).target
  hrad_dist : ∀ p ∈ Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r,
    ∀ v, ⟪G p v, v⟫ < data.ε ^ 2 → ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm p)
        ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm (data.geod (p, v) (projUI t))) ≤
          t * gNorm G p v ∧
      dist ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm (data.geod (p, v) (projUI t)))
        ((chartAt (EuclideanSpace ℝ (Fin m)) z).symm (data.expMap (p, v))) ≤
          (1 - t) * gNorm G p v
  hed_of_lt : ∀ p ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ y : M, dist p y < data.ε →
    y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) z).source ∧
    (chartAt (EuclideanSpace ℝ (Fin m)) z) y ∈
      data.expMap '' (({(chartAt (EuclideanSpace ℝ (Fin m)) z) p} : Set _) ×ˢ
        {v | ⟪G ((chartAt (EuclideanSpace ℝ (Fin m)) z) p) v, v⟫ < data.ε ^ 2}) ∧
    dist p y = gNorm G ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
      (data.invMap ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
        ((chartAt (EuclideanSpace ℝ (Fin m)) z) y))
  hdist_of_U : ∀ p ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ q ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r),
    dist p q = gNorm G ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
      (data.invMap ((chartAt (EuclideanSpace ℝ (Fin m)) z) p)
        ((chartAt (EuclideanSpace ℝ (Fin m)) z) q)) ∧
    dist p q < data.ε / 2
  hunique_radial : ∀ {a b : M}, a ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → b ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → a ≠ b →
    ∀ {γ : ℝ → M}, γ 0 = a → γ (dist a b) = b →
      (∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|) →
      (∀ t ∈ Icc 0 (dist a b), γ t ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)) →
      ∀ t ∈ Icc 0 (dist a b),
        γ t = (chartAt (EuclideanSpace ℝ (Fin m)) z).symm
          (data.geod ((chartAt (EuclideanSpace ℝ (Fin m)) z) a,
            data.invMap ((chartAt (EuclideanSpace ℝ (Fin m)) z) a)
              ((chartAt (EuclideanSpace ℝ (Fin m)) z) b)) (projUI (t / dist a b)))
  hlocal_nonbranching : ∀ a ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ b ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ c ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), ∀ d ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r), a ≠ b →
    dist b c = dist b d → dist a c = dist a b + dist b c →
    dist a d = dist a b + dist b d → c = d
  hrev_vel : ∀ {a b : M}, a ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → b ∈ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r) → a ≠ b →
    let e := chartAt (EuclideanSpace ℝ (Fin m)) z
    let v := data.invMap (e a) (e b)
    let w := data.invMap (e b) (e a)
    data.vel (e b, w) 1 = -v ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      data.geod (e b, w) (projUI t) = data.geod (e a, v) (projUI (1 - t)))
  W : Set M
  hW_open : IsOpen W
  hz_W : z ∈ W
  hW_sub_U : W ⊆ ((chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) data.r)
  C_lip : ℝ≥0
  hC_pos : 0 < (C_lip : ℝ)
  hlip_symm : LipschitzOnWith C_lip (chartAt (EuclideanSpace ℝ (Fin m)) z).symm
    ((chartAt (EuclideanSpace ℝ (Fin m)) z) '' W)
  hlip_chart : LipschitzOnWith C_lip (chartAt (EuclideanSpace ℝ (Fin m)) z) W

abbrev ChartPkg.U {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    {z : M} (P : ChartPkg m M z) : Set M :=
  (chartAt (EuclideanSpace ℝ (Fin m)) z).source ∩
    (chartAt (EuclideanSpace ℝ (Fin m)) z) ⁻¹'
      Metric.ball ((chartAt (EuclideanSpace ℝ (Fin m)) z) z) P.data.r

set_option maxHeartbeats 1200000 in
lemma exists_chartPkg (m : ℕ) (M : Type) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (z : M) : Nonempty (ChartPkg m M z) := by
  let E := EuclideanSpace ℝ (Fin m)
  let e := chartAt E z
  let x₀ : E := e z
  let Ω : Set E := e.target
  have hΩ : IsOpen Ω := e.open_target
  have hx₀ : x₀ ∈ Ω := e.map_source (mem_chart_source E z)
  have he_symm_md : ∀ x ∈ Ω, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x := fun x hx =>
    ((contMDiffOn_extChartAt_symm z).mdifferentiableOn one_ne_zero x
      (by simpa [extChartAt_target] using hx)).mdifferentiableAt
      (by simpa [extChartAt_target] using hΩ.mem_nhds hx)
  have he_md : ∀ y ∈ e.source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e y := fun y hy =>
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := z) (y := y) hy
  let basisV (i : Fin m) : E := EuclideanSpace.single i (1 : ℝ)
  let gEntry (i j : Fin m) (x : E) : ℝ :=
    ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV i),
     mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x (basisV j)⟫
  let G (x : E) : E →L[ℝ] E :=
    ∑ i : Fin m, ∑ j : Fin m, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)
  have hG_smooth : ContDiffOn ℝ 2 G Ω := by
    have hentry_smooth : ∀ i j : Fin m, ContDiffOn ℝ 2 (gEntry i j) Ω := by
      intro i j x hx
      have hsec_v : ∀ v : E,
          ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
            (fun x' : E => TotalSpace.mk' E (e.symm x')
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x' v)) x := by
        intro v
        have he_s : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) z).symm
            (extChartAt 𝓘(ℝ, E) z).target :=
          contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) z
        have htm : ContMDiffOn (𝓘(ℝ, E).tangent) (𝓘(ℝ, E).tangent) ∞
            (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z).symm (extChartAt 𝓘(ℝ, E) z).target)
            (π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target) :=
          ContMDiffOn.contMDiffOn_tangentMapWithin he_s (by simp)
            (by simpa [extChartAt_target] using hΩ.uniqueMDiffOn)
        let constSec : (x' : E) → TangentSpace 𝓘(ℝ, E) x' := fun _ => v
        have hconst : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
            (fun x' : E => TotalSpace.mk' E x' (constSec x')) x := by
          rw [contMDiffAt_section]
          simp only [trivializationAt_model_space_apply, constSec]
          exact contMDiffAt_const
        have hmem_t : TotalSpace.mk' E x (constSec x) ∈
            π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target :=
          by simpa [extChartAt_target] using hx
        have hopen_t : IsOpen (π E (TangentSpace 𝓘(ℝ, E) (M := E)) ⁻¹' (extChartAt 𝓘(ℝ, E) z).target) :=
          (by simpa [extChartAt_target] using hΩ : IsOpen (extChartAt 𝓘(ℝ, E) z).target).preimage
            (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := E)))
        have hcomp := (htm.contMDiffAt (hopen_t.mem_nhds hmem_t)).comp x hconst
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hΩ.mem_nhds hx] with x' hx'
        simp only [Function.comp_apply, tangentMapWithin, constSec, TotalSpace.mk']
        have htarget : (extChartAt 𝓘(ℝ, E) z).target = Ω := by simp [Ω, e]
        have hsymm : (↑(extChartAt 𝓘(ℝ, E) z).symm : E → M) = e.symm := rfl
        rw [htarget, hsymm, mfderivWithin_of_isOpen hΩ hx']
      have hinner : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (gEntry i j) x :=
        (hsec_v (basisV i)).inner_bundle (hsec_v (basisV j))
      have h2_le : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) :=
        WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
      exact ((contMDiffAt_iff_contDiffAt.mp hinner).of_le h2_le).contDiffWithinAt
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hentry_smooth i j).smul contDiffOn_const
  have hG_inner : ∀ x ∈ Ω, ∀ v w : E,
      ⟪G x v, w⟫ = ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ := by
    intro x hx v w
    have hbasis_exp : ∀ u : E, u = ∑ i : Fin m, ⟪u, basisV i⟫ • basisV i := fun u => by
      have h := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u
      exact h.symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [EuclideanSpace.inner_single_right]
        simp [basisV, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply])
    have hlhs : ⟪G x v, w⟫ =
        ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      have hG_app : G x v =
          ∑ i : Fin m, ∑ j : Fin m, (gEntry i j x * ⟪basisV i, v⟫) • basisV j := by
        change (∑ i : Fin m, ∑ j : Fin m, gEntry i j x • (innerSL ℝ (basisV i)).smulRight (basisV j)) v = _
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
      rw [hG_app]
      calc ⟪∑ i : Fin m, ∑ j : Fin m, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫
          = ∑ i : Fin m, ⟪∑ j : Fin m, (gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ := sum_inner ..
        _ = ∑ i : Fin m, ∑ j : Fin m, ⟪(gEntry i j x * ⟪basisV i, v⟫) • basisV j, w⟫ :=
            Finset.sum_congr rfl fun i _ => sum_inner ..
        _ = ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_comm (basisV i) v, real_inner_comm (basisV j) w]
              ring
    have hrhs : ⟪mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x w⟫ =
        ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x := by
      let L : E →L[ℝ] TangentSpace 𝓘(ℝ, E) (e.symm x) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x
      have hL_sum : ∀ u : E, L u = ∑ i : Fin m, ⟪u, basisV i⟫ • L (basisV i) := fun u => by
        conv_lhs => rw [hbasis_exp u]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul L _ _
      change ⟪L v, L w⟫ = _
      rw [hL_sum v, hL_sum w]
      calc ⟪∑ i : Fin m, ⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin m, ⟪w, basisV j⟫ • L (basisV j)⟫
          = ∑ i : Fin m, ⟪⟪v, basisV i⟫ • L (basisV i), ∑ j : Fin m, ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            sum_inner ..
        _ = ∑ i : Fin m, ∑ j : Fin m, ⟪⟪v, basisV i⟫ • L (basisV i), ⟪w, basisV j⟫ • L (basisV j)⟫ :=
            Finset.sum_congr rfl fun i _ => inner_sum ..
        _ = ∑ i : Fin m, ∑ j : Fin m, (⟪v, basisV i⟫ * ⟪w, basisV j⟫) * gEntry i j x :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [real_inner_smul_left, real_inner_smul_right]
              change ⟪v, basisV i⟫ * (⟪w, basisV j⟫ * gEntry i j x) = _
              ring
    exact hlhs.trans hrhs.symm
  have hG_sym : ∀ x ∈ Ω, ∀ v w : E, ⟪G x v, w⟫ = ⟪G x w, v⟫ := fun x hx v w => by
    rw [hG_inner x hx v w, hG_inner x hx w v, real_inner_comm]
  have hG_pos : ∀ x ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪G x v, v⟫ := by
    intro x hx v hv
    rw [hG_inner x hx v v]
    refine real_inner_self_pos.mpr fun h0 => hv ?_
    have hy : e.symm x ∈ e.source := e.map_target hx
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      have h1 := mfderiv_comp x (he_md (e.symm x) hy) (he_symm_md x hx)
      have hid : (e ∘ e.symm) =ᶠ[𝓝 x] id := by
        filter_upwards [hΩ.mem_nhds hx] with x' hx'; exact e.right_inv hx'
      rw [← h1, hid.mfderiv_eq, mfderiv_id]
    have hvv := congrArg (fun L => L v) hcomp
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm x v) = v at hvv
    rw [h0, map_zero] at hvv
    exact hvv.symm
  have hnorm_chart : ∀ y ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      ‖v‖ = gNorm G (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v : E) := by
    intro y hy v
    have hx : e y ∈ Ω := e.map_source hy
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) y) := by
      have h1 := mfderiv_comp y (he_symm_md (e y) hx) (he_md y hy)
      have hid : (e.symm ∘ e) =ᶠ[𝓝 y] id := by
        filter_upwards [e.open_source.mem_nhds hy] with y' hy'; exact e.left_inv hy'
      rw [← h1, hid.mfderiv_eq, mfderiv_id]
    have hrec : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) = v :=
      congrArg (fun L => L v) hcomp
    unfold gNorm
    change ‖v‖ = √⟪G (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v⟫
    rw [hG_inner (e y) hx (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v), hrec, norm_eq_sqrt_real_inner]
    have hinner_eq : ∀ (y₁ : M) (_ : y₁ = y) (w : E),
        @inner ℝ (TangentSpace 𝓘(ℝ, E) y) _ w w = @inner ℝ (TangentSpace 𝓘(ℝ, E) y₁) _ w w := by
      rintro y₁ rfl w; rfl
    congr 1
    exact hinner_eq (e.symm (e y)) (e.left_inv hy) v
  have hlen_chart : ∀ {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M},
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b) → (∀ t ∈ Icc a b, γ t ∈ e.source) →
      pathELength 𝓘(ℝ, E) γ a b =
        ENNReal.ofReal (∫ t in a..b, gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc a b) t)) := by
    intro a b hab γ hγ hγs
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hη_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc a b) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ hγs
    have hsp_cont : ContinuousOn (fun t => gNorm G (e (γ t)) (derivWithin (e ∘ γ) (Icc a b) t)) (Icc a b) :=
      continuousOn_speed hG_smooth.continuousOn hη_c1 (fun t ht => e.map_source (hγs t ht)) hlt
    rw [pathELength_eq_lintegral_mfderivWithin_Icc,
      intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hsp_cont.integrableOn_Icc (ae_of_all _ fun _ => gNorm_nonneg _ _ _)]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) =
        derivWithin (e ∘ γ) (Icc a b) t := by
      have hc := mfderiv_comp_mfderivWithin t (he_md (γ t) (hγs t ht))
        (hγ.mdifferentiableOn one_ne_zero t ht)
        (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact uniqueDiffOn_Icc hlt t ht)
      have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1) :=
        congrArg (fun L => L 1) hc
      rw [← hcomp2, show mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e ∘ γ) (Icc a b) t 1 =
        (fderivWithin ℝ (e ∘ γ) (Icc a b) t) 1 by simp [mfderivWithin_eq_fderivWithin]; rfl]
      exact (fderivWithin_derivWithin (f := e ∘ γ) (s := Icc a b) (x := t)).symm
    have hnorm := hnorm_chart (γ t) (hγs t ht) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t 1)
    rw [hd] at hnorm
    rw [← ofReal_norm, hnorm]
  obtain ⟨data⟩ := exists_localExpData hΩ hG_smooth hG_pos hG_sym hx₀
  let Vp (p : E) : Set E := data.expMap '' (({p} : Set E) ×ˢ {v | ⟪G p v, v⟫ < data.ε ^ 2})
  let Kp (p : E) (L : ℝ) : Set E := data.expMap '' (({p} : Set E) ×ˢ {v | ⟪G p v, v⟫ ≤ L ^ 2})
  have hVp_sub_Ω : ∀ p ∈ Metric.ball x₀ data.r, Vp p ⊆ Ω := by
    intro p hp q hq
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp (data.invMap p q) (data.hinv_lt p hp q hq).le
    have := data.hgeod_mem p hpδ (data.invMap p q) hvδ 1
    rwa [← data.hexp_eq, data.hright_inv p hp q hq] at this
  have hKp_sub_Ω : ∀ p ∈ Metric.ball x₀ data.r, ∀ L, 0 ≤ L → L ≤ data.ε → Kp p L ⊆ Ω := by
    intro p hp L hL0 hLε
    rintro q ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
    simp only [mem_singleton_iff] at hp_eq; subst hp_eq
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p' hp v (hv.trans (by nlinarith))
    have := data.hgeod_mem p' hpδ v hvδ 1
    rwa [← data.hexp_eq] at this
  have hKp_compact : ∀ p ∈ Metric.ball x₀ data.r, ∀ L, 0 ≤ L → L < data.ε →
      IsCompact (e.symm '' Kp p L) := by
    intro p hp L hL0 hLε
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    let B : Set E := {v : E | ⟪G p v, v⟫ ≤ L ^ 2}
    have hB_closed : IsClosed B := isClosed_le
      ((continuous_const.clm_apply continuous_id).inner continuous_id) continuous_const
    have hB_sub : B ⊆ Metric.ball (0 : E) data.δ :=
      fun v hv => data.hball_sub_δ p hp v (hv.trans (by nlinarith))
    have hB_compact : IsCompact B :=
      (isCompact_closedBall (0 : E) data.δ).of_isClosed_subset hB_closed
        (hB_sub.trans Metric.ball_subset_closedBall)
    have hcont_exp : ContinuousOn (fun v => data.expMap (p, v)) B :=
      fun v hv => (data.hexp_c1 p hpδ v (hB_sub hv)).continuousAt.continuousWithinAt
    have hK_eq : Kp p L = (fun v => data.expMap (p, v)) '' B := by
      ext q; constructor
      · rintro ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩; simp at hp_eq; subst hp_eq; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨(p, v), ⟨rfl, hv⟩, rfl⟩
    exact (hK_eq ▸ hB_compact.image_of_continuousOn hcont_exp).image_of_continuousOn
      (e.continuousOn_symm.mono (hKp_sub_Ω p hp L hL0 hLε.le))
  have hrad_edist : ∀ p ∈ Metric.ball x₀ data.r, ∀ v : E, ⟪G p v, v⟫ < data.ε ^ 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        edist (e.symm p) (e.symm (data.geod (p, v) (projUI t))) ≤ ENNReal.ofReal (t * gNorm G p v) ∧
        edist (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v))) ≤
          ENNReal.ofReal ((1 - t) * gNorm G p v) := by
    intro p hp v hv t ht
    have hpδ := Metric.ball_subset_ball data.hr_le_δ hp
    have hvδ := data.hball_sub_δ p hp v hv.le
    let γe : ℝ → E := fun s => p + intFun (data.vel (p, v)) s
    have hγe_eq : ∀ s ∈ Icc (0 : ℝ) 1, γe s = data.geod (p, v) (projUI s) := fun s hs => by
      have := data.hgeod_eq p hpδ v hvδ (projUI s)
      rw [projUI_of_mem hs] at this; exact this.symm
    have hγe_c1 : ContDiffOn ℝ 1 γe (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).differentiableAt,
         ((data.vel (p, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).deriv.symm⟩).contDiffOn
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ γe) (Icc 0 1) := by
      refine (contMDiffOn_extChartAt_symm z).comp (by rwa [contMDiffOn_iff_contDiffOn]) fun s hs => ?_
      change γe s ∈ (extChartAt 𝓘(ℝ, E) z).target
      rw [hγe_eq s hs]; simpa [extChartAt_target] using data.hgeod_mem p hpδ v hvδ (projUI s)
    have hγ_speed : ∀ s ∈ Icc (0 : ℝ) 1,
        gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s) = gNorm G p v := by
      intro s hs
      have hmem : γe s ∈ Ω := by rw [hγe_eq s hs]; exact data.hgeod_mem p hpδ v hvδ (projUI s)
      have heq_on : EqOn (e ∘ (e.symm ∘ γe)) γe (Icc 0 1) := fun r hr =>
        e.right_inv (by rw [hγe_eq r hr]; exact data.hgeod_mem p hpδ v hvδ (projUI r))
      rw [Function.comp_apply, e.right_inv hmem, derivWithin_congr heq_on (heq_on hs),
        (((hasDerivAt_intFun_real (data.vel (p, v)) s).const_add p).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one s hs), hγe_eq s hs]
      unfold gNorm; rw [data.hspeed p hpδ v hvδ (projUI s)]
    have hlen_sub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        pathELength 𝓘(ℝ, E) (e.symm ∘ γe) a b = ENNReal.ofReal ((b - a) * gNorm G p v) := by
      intro a b ha hab hb
      have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
      rw [hlen_chart hab (hγ_c1.mono hsub) (fun s hs =>
        e.map_target (by rw [hγe_eq s (hsub hs)]; exact data.hgeod_mem p hpδ v hvδ (projUI s)))]
      congr 1
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      have hc : ∫ s in a..b, gNorm G (e ((e.symm ∘ γe) s)) (derivWithin (e ∘ (e.symm ∘ γe)) (Icc a b) s) =
          ∫ s in a..b, gNorm G p v := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (show volume ({b} : Set ℝ) = 0 by simp)] with s hs hmem
        rw [uIoc_of_le hlt.le] at hmem
        have hs_lt : s < b := lt_of_le_of_ne hmem.2 (by simpa using hs)
        have h1 : derivWithin (e ∘ (e.symm ∘ γe)) (Icc a b) s =
            derivWithin (e ∘ (e.symm ∘ γe)) (Icc 0 1) s := by
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hs_lt),
            derivWithin_of_mem_nhds (Icc_mem_nhds (ha.trans_lt hmem.1) (hs_lt.trans_le hb))]
        rw [h1, hγ_speed s ⟨ha.trans hmem.1.le, hs_lt.le.trans hb⟩]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]
    have h0_eq : (e.symm ∘ γe) 0 = e.symm p := by change e.symm (p + intFun (data.vel (p, v)) 0) = _; simp [intFun]
    have ht_eq : (e.symm ∘ γe) t = e.symm (data.geod (p, v) (projUI t)) := by
      change e.symm (γe t) = _; rw [hγe_eq t ht]
    have h1_eq : (e.symm ∘ γe) 1 = e.symm (data.expMap (p, v)) := by
      change e.symm (γe 1) = _
      rw [hγe_eq 1 (right_mem_Icc.mpr zero_le_one), data.hexp_eq]
      congr 2; exact Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
    constructor
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact (riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc le_rfl ht.2)) h0_eq ht_eq ht.1).trans_eq
        (by simpa [sub_zero] using hlen_sub 0 t le_rfl ht.1 ht.2)
    · rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact (riemannianEDist_le_pathELength (hγ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) ht_eq h1_eq ht.2).trans_eq
        (hlen_sub t 1 ht.1 ht.2 le_rfl)
  have hrad_dist : ∀ p ∈ Metric.ball x₀ data.r, ∀ v : E, ⟪G p v, v⟫ < data.ε ^ 2 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        dist (e.symm p) (e.symm (data.geod (p, v) (projUI t))) ≤ t * gNorm G p v ∧
        dist (e.symm (data.geod (p, v) (projUI t))) (e.symm (data.expMap (p, v))) ≤
          (1 - t) * gNorm G p v := by
    intro p hp v hv t ht
    obtain ⟨h1, h2⟩ := hrad_edist p hp v hv t ht
    rw [edist_dist] at h1 h2
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht.1 (gNorm_nonneg _ _ _))).mp h1,
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr ht.2) (gNorm_nonneg _ _ _))).mp h2⟩
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ data.r
  have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hz_U : z ∈ U := ⟨mem_chart_source E z, Metric.mem_ball_self data.hr⟩
  have hescape : ∀ {p : M} (hp : p ∈ U) {L : ℝ} (hL : 0 < L) (hLε : L < data.ε)
      {γ : ℝ → M}, γ 0 = p → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ →
      pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal L →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source ∩ e ⁻¹' Kp (e p) L) ∧
      gNorm G (e p) (data.invMap (e p) (e (γ 1))) < L := by
    intro p hp L hL hLε γ hγ0 hγ hlen
    have hp_r : e p ∈ Metric.ball x₀ data.r := hp.2
    have hpδ : e p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hp_r
    have hpΩ : e p ∈ Ω := e.map_source hp.1
    have hK_eq : e.source ∩ e ⁻¹' Kp (e p) L = e.symm '' Kp (e p) L := by
      ext y; constructor
      · rintro ⟨hy, hK⟩; exact ⟨e y, hK, e.left_inv hy⟩
      · rintro ⟨x, hK, rfl⟩
        have hxΩ := hKp_sub_Ω (e p) hp_r L hL.le hLε.le hK
        exact ⟨e.map_target hxΩ, by simpa [e.right_inv hxΩ] using hK⟩
    have hK_closed : IsClosed (e.source ∩ e ⁻¹' Kp (e p) L) :=
      hK_eq ▸ (hKp_compact (e p) hp_r L hL.le hLε).isClosed
    have hK_sub_V : Kp (e p) L ⊆ Vp (e p) := by
      rintro q ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, rfl⟩
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt (pow_lt_pow_left₀ hLε hL.le two_ne_zero)⟩, rfl⟩
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      rw [mem_preimage, hγ0]
      exact ⟨hp.1, ⟨(e p, 0), ⟨rfl, by simp; positivity⟩, by rw [data.hexp_eq, data.hgeod_zero (e p) hpδ 1]⟩⟩
    have hA_closed : IsClosed (γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) ∩ Icc 0 1) :=
      (hK_closed.preimage hγ.continuous).inter isClosed_Icc
    have hall : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' (e.source ∩ e ⁻¹' Kp (e p) L) := by
      refine hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0_mem ?_
      rintro t₁ ⟨ht₁0, ht₁1⟩ ht₁_mem
      have hγs : ∀ t ∈ Icc 0 t₁, γ t ∈ e.source := fun t ht => (ht₁_mem ht).1
      have hσ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 t₁) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ.contMDiffOn hγs
      have hdist_lt : gNorm G (e p) (data.invMap (e p) (e (γ t₁))) < L := by
        have hgi := curve_gauss_from_center hG_smooth.continuousOn hG_pos hG_sym data hp_r ht₁0
          hσ_c1 (congrArg e hγ0) (fun t ht => hK_sub_V (ht₁_mem ht).2)
        have hle1 : pathELength 𝓘(ℝ, E) γ 0 t₁ < ENNReal.ofReal L :=
          (pathELength_mono le_rfl ht₁1.le).trans_lt hlen
        rw [hlen_chart ht₁0 hγ.contMDiffOn hγs] at hle1
        exact hgi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL).mp hle1)
      have hin_open : γ t₁ ∈ e.source ∩ e ⁻¹' Vp (e p) :=
        ⟨(ht₁_mem (right_mem_Icc.mpr ht₁0)).1, hK_sub_V (ht₁_mem (right_mem_Icc.mpr ht₁0)).2⟩
      have hlt_sq : ⟪G (e p) (data.invMap (e p) (e (γ t₁))), data.invMap (e p) (e (γ t₁))⟫ < L ^ 2 := by
        rw [← gNorm_sq (gNorm_nonneg_of_pos (hG_pos (e p) hpΩ) _)]
        exact pow_lt_pow_left₀ hdist_lt (gNorm_nonneg _ _ _) two_ne_zero
      let W' : Set M := e.source ∩ e ⁻¹' (Vp (e p) ∩ {q | ⟪G (e p) (data.invMap (e p) q), data.invMap (e p) q⟫ < L ^ 2})
      have hW'_open : IsOpen W' := by
        refine e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqL⟩ => ?_)
        have hcs := (data.hinv_c1_V (e p) hp_r q hqV).continuousAt
        have hcg : ContinuousAt (fun q' => ⟪G (e p) (data.invMap (e p) q'), data.invMap (e p) q'⟫) q :=
          ((continuousAt_const (y := G (e p))).clm_apply hcs).inner hcs
        exact inter_mem ((data.hopen_V (e p) hp_r).mem_nhds hqV) (hcg.preimage_mem_nhds (Iio_mem_nhds hqL))
      have hW'_sub : W' ⊆ e.source ∩ e ⁻¹' Kp (e p) L := fun y ⟨hy, hqV, hqL⟩ =>
        ⟨hy, ⟨(e p, data.invMap (e p) (e y)), ⟨rfl, by
          change ⟪G (e p) (data.invMap (e p) (e y)), data.invMap (e p) (e y)⟫ ≤ L ^ 2
          exact le_of_lt hqL⟩, data.hright_inv (e p) hp_r (e y) hqV⟩⟩
      exact hγ.continuous.continuousWithinAt
        (mem_of_superset (hW'_open.mem_nhds ⟨hin_open.1, hin_open.2, hlt_sq⟩) hW'_sub)
    refine ⟨hall, ?_⟩
    have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source := fun t ht => (hall ht).1
    have hσ_c1 : ContDiffOn ℝ 1 (e ∘ γ) (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ.contMDiffOn hγs
    have hgi := curve_gauss_from_center hG_smooth.continuousOn hG_pos hG_sym data hp_r zero_le_one
      hσ_c1 (congrArg e hγ0) (fun t ht => hK_sub_V (hall ht).2)
    rw [hlen_chart zero_le_one hγ.contMDiffOn hγs] at hlen
    exact hgi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL).mp hlen)
  have hed_of_lt : ∀ p ∈ U, ∀ y : M, edist p y < ENNReal.ofReal data.ε →
      y ∈ e.source ∧ e y ∈ Vp (e p) ∧ edist p y = ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e y))) := by
    intro p hp y hlt
    have hlt_r : riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal data.ε := by
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
    obtain ⟨L_e, hLe_gt, hLe_lt⟩ := exists_between hlt_r
    let L := L_e.toReal
    have hL_pos : 0 < L := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hLe_gt)) (ne_top_of_lt hLe_lt)
    have hL_lt : L < data.ε := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hLe_lt
      rwa [ENNReal.toReal_ofReal data.hε.le] at this
    have hLe_eq : ENNReal.ofReal L = L_e := ENNReal.ofReal_toReal (ne_top_of_lt hLe_lt)
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hLe_gt zero_lt_one
    rw [← hLe_eq] at hlen
    obtain ⟨hall, _⟩ := hescape hp hL_pos hL_lt hγ0 hγ hlen
    have hyK := hall 1 (right_mem_Icc.mpr zero_le_one); rw [hγ1] at hyK
    have hyV : e y ∈ Vp (e p) := by
      obtain ⟨⟨p', v⟩, ⟨hp_eq, hv⟩, hq⟩ := hyK.2
      exact ⟨(p', v), ⟨hp_eq, hv.trans_lt (pow_lt_pow_left₀ hL_lt hL_pos.le two_ne_zero)⟩, hq⟩
    refine ⟨hyK.1, hyV, le_antisymm ?_ ?_⟩
    · have hrad := (hrad_edist (e p) hp.2 (data.invMap (e p) (e y))
        (data.hinv_lt (e p) hp.2 (e y) hyV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e y) hyV,
        e.left_inv hyK.1, one_mul] at hrad
      exact hrad
    · apply le_of_forall_gt; intro r hr
      have hr' : riemannianEDist 𝓘(ℝ, E) p y < min r (ENNReal.ofReal data.ε) := by
        rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E))]; exact lt_min hr hlt
      obtain ⟨M_e, hMe_gt, hMe_lt⟩ := exists_between hr'
      let Mv := M_e.toReal
      have hM_pos : 0 < Mv := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hMe_gt))
        (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      have hM_lt : Mv < data.ε := by
        have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hMe_lt.trans_le (min_le_right _ _))
        rwa [ENNReal.toReal_ofReal data.hε.le] at this
      have hMe_eq : ENNReal.ofReal Mv = M_e := ENNReal.ofReal_toReal (ne_top_of_lt (hMe_lt.trans_le (min_le_right _ _)))
      obtain ⟨γ', hγ0', hγ1', hγ', hlen', -⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hMe_gt zero_lt_one
      rw [← hMe_eq] at hlen'
      have hlt_M := (hescape hp hM_pos hM_lt hγ0' hγ' hlen').2
      rw [hγ1'] at hlt_M
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hlt_M |>.trans
        (by rw [hMe_eq]; exact hMe_lt.trans_le (min_le_left _ _))
  have hdist_of_lt : ∀ p ∈ U, ∀ y : M, dist p y < data.ε →
      y ∈ e.source ∧ e y ∈ Vp (e p) ∧ dist p y = gNorm G (e p) (data.invMap (e p) (e y)) := by
    intro p hp y hlt
    have hed := hed_of_lt p hp y (by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff data.hε).mpr hlt)
    refine ⟨hed.1, hed.2.1, ?_⟩
    have := hed.2.2; rw [edist_dist] at this
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp this
  have hed_of_U : ∀ p ∈ U, ∀ q ∈ U,
      edist p q = ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e q))) ∧
      edist p q < ENNReal.ofReal (data.ε / 2) := by
    intro p hp q hq
    obtain ⟨hqV, hlt_sq⟩ := data.hr_sub_V (e p) hp.2 (e q) hq.2
    have hgn_lt : gNorm G (e p) (data.invMap (e p) (e q)) < data.ε / 2 := by
      have hpos_e : 0 < data.ε / 2 := half_pos data.hε
      rw [← Real.sqrt_sq hpos_e.le]
      exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (hG_pos (e p) (e.map_source hp.1)) _) hlt_sq
    have hle : edist p q ≤ ENNReal.ofReal (gNorm G (e p) (data.invMap (e p) (e q))) := by
      have hrad := (hrad_edist (e p) hp.2 (data.invMap (e p) (e q))
        (data.hinv_lt (e p) hp.2 (e q) hqV) 1 (right_mem_Icc.mpr zero_le_one)).1
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [e.left_inv hp.1, hproj1, ← data.hexp_eq, data.hright_inv (e p) hp.2 (e q) hqV,
        e.left_inv hq.1, one_mul] at hrad
      exact hrad
    have hlt_ε : edist p q < ENNReal.ofReal data.ε :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff data.hε).mpr (by linarith [data.hε]))
    exact ⟨(hed_of_lt p hp q hlt_ε).2.2,
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos data.hε)).mpr hgn_lt)⟩
  have hdist_of_U : ∀ p ∈ U, ∀ q ∈ U,
      dist p q = gNorm G (e p) (data.invMap (e p) (e q)) ∧ dist p q < data.ε / 2 := by
    intro p hp q hq
    obtain ⟨h1, h2⟩ := hed_of_U p hp q hq
    rw [edist_dist] at h1 h2
    exact ⟨(ENNReal.ofReal_eq_ofReal_iff dist_nonneg (gNorm_nonneg _ _ _)).mp h1,
      (ENNReal.ofReal_lt_ofReal_iff (half_pos data.hε)).mp h2⟩
  have hsame_ray : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, a ≠ b → x ≠ b →
      dist a x = dist a b + dist b x →
      (gNorm G (e a) (data.invMap (e a) (e x)))⁻¹ • data.invMap (e a) (e x) =
      (gNorm G (e a) (data.invMap (e a) (e b)))⁻¹ • data.invMap (e a) (e b) := by
    intro a ha b hb x hx hab hxb hax
    have hbx_d := (hdist_of_U b hb x hx).1
    have hbx_lt := (hdist_of_U b hb x hx).2
    have hax_lt : dist a x < data.ε := by rw [hax]; linarith [(hdist_of_U a ha b hb).2]
    let v : E := data.invMap (e b) (e x)
    have hv_lt : ⟪G (e b) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hbδ : e b ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hb.2
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e b) hb.2 v hv_lt.le
    let σ : ℝ → E := fun t => e b + intFun (data.vel (e b, v)) t
    have hσ_eq : ∀ t ∈ Icc (0 : ℝ) 1, σ t = data.geod (e b, v) (projUI t) := fun t ht => by
      have := data.hgeod_eq (e b) hbδ v hvδ (projUI t)
      rw [projUI_of_mem ht] at this; exact this.symm
    have hσ_0 : σ 0 = e b := by simp [σ, intFun]
    have hσ_1 : σ 1 = e x := by
      have hproj1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [hσ_eq 1 (right_mem_Icc.mpr zero_le_one), hproj1, ← data.hexp_eq]
      exact data.hright_inv (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1
    have hσ_c1 : ContDiffOn ℝ 1 σ (Icc 0 1) :=
      (contDiff_one_iff_deriv.mpr
        ⟨fun s => ((hasDerivAt_intFun_real (data.vel (e b, v)) s).const_add (e b)).differentiableAt,
         ((data.vel (e b, v)).continuous.comp continuous_projUI).congr fun s =>
           ((hasDerivAt_intFun_real (data.vel (e b, v)) s).const_add (e b)).deriv.symm⟩).contDiffOn
    have hσ_in_Va : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Vp (e a) ∧ σ t ≠ e a := by
      intro t ht
      have hrad := hrad_dist (e b) hb.2 v hv_lt t ht
      rw [e.left_inv hb.1, ← hσ_eq t ht,
        data.hright_inv (e b) hb.2 (e x) (data.hr_sub_V (e b) hb.2 (e x) hx.2).1,
        e.left_inv hx.1] at hrad
      have hd_bt : dist b (e.symm (σ t)) ≤ dist b x := by
        rw [hbx_d]; exact hrad.1.trans (by nlinarith [ht.2, gNorm_nonneg G (e b) v])
      have hd_at : dist a (e.symm (σ t)) < data.ε :=
        calc dist a (e.symm (σ t)) ≤ dist a b + dist b (e.symm (σ t)) := dist_triangle _ _ _
          _ ≤ dist a b + dist b x := add_le_add_right hd_bt _
          _ = dist a x := hax.symm
          _ < data.ε := hax_lt
      have hmem := hdist_of_lt a ha (e.symm (σ t)) hd_at
      have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e b) hbδ v hvδ (projUI t)
      rw [e.right_inv hσΩ] at hmem
      refine ⟨hmem.2.1, fun h_eq => ?_⟩
      have hd_tc : dist (e.symm (σ t)) x ≤ dist b x := by
        rw [hbx_d]; exact hrad.2.trans (by nlinarith [ht.1, gNorm_nonneg G (e b) v])
      rw [h_eq, e.left_inv ha.1] at hd_tc
      exact hab (dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg))
    have hgi := (curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data ha.2 zero_le_one
      hσ_c1 hσ_in_Va).2
    have hspeed_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
          gNorm G (σ t) (derivWithin σ (Icc 0 1) t) = gNorm G (e b) v := by
        intro t ht; rw [uIcc_of_le zero_le_one] at ht
        rw [(((hasDerivAt_intFun_real (data.vel (e b, v)) t).const_add (e b)).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht), hσ_eq t ht]
        unfold gNorm; rw [data.hspeed (e b) hbδ v hvδ (projUI t)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    have heq_int : ∫ t in (0 : ℝ)..1, gNorm G (σ t) (derivWithin σ (Icc 0 1) t) =
        gNorm G (e a) (data.invMap (e a) (σ 1)) - gNorm G (e a) (data.invMap (e a) (σ 0)) := by
      rw [hspeed_int, hσ_0, hσ_1, ← (hdist_of_U a ha b hb).1, ← (hdist_of_U a ha x hx).1, ← hbx_d, hax]; ring
    have := hgi heq_int; dsimp only at this; rwa [hσ_0, hσ_1] at this
  have hlocal_nonbranching : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, a ≠ b →
      dist b c = dist b d → dist a c = dist a b + dist b c →
      dist a d = dist a b + dist b d → c = d := by
    intro a ha b hb c hc d hd hab hbc_eq hac_eq had_eq
    by_cases hcb : c = b
    · subst hcb; rw [dist_self] at hbc_eq; exact dist_eq_zero.mp hbc_eq.symm
    have hdb : d ≠ b := by intro h; subst h; rw [dist_self] at hbc_eq; exact hcb (dist_eq_zero.mp hbc_eq).symm
    have huc := hsame_ray a ha b hb c hc hab hcb hac_eq
    have hud := hsame_ray a ha b hb d hd hab hdb had_eq
    have hρ_eq : gNorm G (e a) (data.invMap (e a) (e c)) = gNorm G (e a) (data.invMap (e a) (e d)) := by
      rw [← (hdist_of_U a ha c hc).1, ← (hdist_of_U a ha d hd).1, hac_eq, hbc_eq, had_eq]
    have hρ_c_ne : gNorm G (e a) (data.invMap (e a) (e c)) ≠ 0 := by
      intro h0
      have hac0 : dist a c = 0 := by rw [(hdist_of_U a ha c hc).1, h0]
      exact hab (dist_eq_zero.mp (le_antisymm (by linarith [dist_nonneg (x := b) (y := c)]) dist_nonneg))
    have hinv_eq : data.invMap (e a) (e c) = data.invMap (e a) (e d) := by
      have hu_eq : (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e c) =
          (gNorm G (e a) (data.invMap (e a) (e c)))⁻¹ • data.invMap (e a) (e d) := by
        rw [huc, ← hud, hρ_eq]
      exact smul_right_injective E (inv_ne_zero hρ_c_ne) hu_eq
    have hec_eq_ed : e c = e d := by
      rw [← data.hright_inv (e a) ha.2 (e c) (data.hr_sub_V (e a) ha.2 (e c) hc.2).1,
        ← data.hright_inv (e a) ha.2 (e d) (data.hr_sub_V (e a) ha.2 (e d) hd.2).1, hinv_eq]
    exact e.injOn hc.1 hd.1 hec_eq_ed
  have hunique_radial : ∀ {a b : M}, a ∈ U → b ∈ U → a ≠ b →
      ∀ {γ : ℝ → M}, γ 0 = a → γ (dist a b) = b →
        (∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t|) →
        (∀ t ∈ Icc 0 (dist a b), γ t ∈ U) →
        ∀ t ∈ Icc 0 (dist a b),
          γ t = e.symm (data.geod (e a, data.invMap (e a) (e b)) (projUI (t / dist a b))) := by
    intro a b ha hb hab γ hγ0 hγ1 hγd hγU t ht
    set L := dist a b with hL_def
    have hL_pos : 0 < L := dist_pos.mpr hab
    have haδ : e a ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ ha.2
    let v := data.invMap (e a) (e b)
    have hv_lt : ⟪G (e a) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e a) ha.2 v hv_lt.le
    have hgn_v : gNorm G (e a) v = L := (hdist_of_U a ha b hb).1.symm
    have hinv_t : data.invMap (e a) (e (γ t)) = (t / L) • v := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [zero_div, zero_smul, hγ0]
        have := data.hleft_inv (e a) haδ 0 (Metric.mem_ball_self data.hδ)
        rwa [data.hexp_eq, data.hgeod_zero (e a) haδ 1] at this
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [div_self hL_pos.ne', one_smul, hγ1]
      have hat : dist a (γ t) = t := by
        rw [← hγ0, hγd 0 (left_mem_Icc.mpr hL_pos.le) t ht, zero_sub, abs_neg, abs_of_pos ht_pos]
      have htb : dist (γ t) b = L - t := by
        rw [← hγ1, hγd t ht L (right_mem_Icc.mpr hL_pos.le), abs_of_neg (by linarith)]; ring
      have hγt_ne_a : a ≠ γ t := fun h => ht_pos.ne' (by rw [← hat, h, dist_self])
      have hb_ne_γt : b ≠ γ t := fun h => (sub_pos.mpr ht_lt).ne' (by rw [← htb, h, dist_self])
      have hray := hsame_ray a ha (γ t) (hγU t ht) b hb hγt_ne_a hb_ne_γt (by linarith)
      have hgn_t : gNorm G (e a) (data.invMap (e a) (e (γ t))) = t := by
        rw [← (hdist_of_U a ha (γ t) (hγU t ht)).1, hat]
      rw [hgn_v, hgn_t] at hray
      have := congrArg (fun u : E => t • u) hray
      simp only [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul] at this
      exact this.symm.trans (by rw [div_eq_mul_inv])
    have hlam : t / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hL_pos.le, (div_le_one hL_pos).mpr ht.2⟩
    have hexp_t : data.expMap (e a, (t / L) • v) = data.geod (e a, v) (projUI (t / L)) := by
      rw [data.hexp_eq, data.hscale (e a) haδ v hvδ (t / L) hlam 1]
      congr 1; exact Subtype.ext (by simp [projUI_of_mem hlam])
    have hrt := data.hright_inv (e a) ha.2 (e (γ t)) (data.hr_sub_V (e a) ha.2 (e (γ t)) (hγU t ht).2).1
    rw [hinv_t, hexp_t] at hrt
    rw [hrt, e.left_inv (hγU t ht).1]
  have hrev_vel : ∀ {a b : M}, a ∈ U → b ∈ U → a ≠ b →
      let v := data.invMap (e a) (e b)
      let w := data.invMap (e b) (e a)
      data.vel (e b, w) 1 = -v ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        data.geod (e b, w) (projUI t) = data.geod (e a, v) (projUI (1 - t))) := by
    intro a b ha hb hab v w
    have haδ : e a ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ ha.2
    have hbδ : e b ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hb.2
    have hv_lt : ⟪G (e a) v, v⟫ < data.ε ^ 2 :=
      data.hinv_lt (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1
    have hvδ : v ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e a) ha.2 v hv_lt.le
    have hw_lt : ⟪G (e b) w, w⟫ < data.ε ^ 2 :=
      data.hinv_lt (e b) hb.2 (e a) (data.hr_sub_V (e b) hb.2 (e a) ha.2).1
    have hwδ : w ∈ Metric.ball (0 : E) data.δ := data.hball_sub_δ (e b) hb.2 w hw_lt.le
    have hL_pos : 0 < dist a b := dist_pos.mpr hab
    have hgn_v : gNorm G (e a) v = dist a b := (hdist_of_U a ha b hb).1.symm
    have hgn_w : gNorm G (e b) w = dist a b := by rw [dist_comm]; exact (hdist_of_U b hb a ha).1.symm
    let σ : ℝ → E := fun t => e a + intFun (data.vel (e a, v)) (1 - t)
    have hσ_eq : ∀ t ∈ Icc (0 : ℝ) 1, σ t = data.geod (e a, v) (projUI (1 - t)) := fun t ht => by
      have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := data.hgeod_eq (e a) haδ v hvδ (projUI (1 - t))
      rw [projUI_of_mem h1t] at this; exact this.symm
    have hσ_0 : σ 0 = e b := by
      have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
      rw [hσ_eq 0 (left_mem_Icc.mpr zero_le_one), sub_zero, hp1, ← data.hexp_eq]
      exact data.hright_inv (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1
    have hσ_1 : σ 1 = e a := by simp [σ, intFun]
    have hσ_in_Vb : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Vp (e b) ∧ (t ≠ 0 → σ t ≠ e b) := by
      intro t ht
      have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hrad := hrad_dist (e a) ha.2 v hv_lt (1 - t) h1t
      rw [e.left_inv ha.1, ← hσ_eq t ht,
        data.hright_inv (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1,
        e.left_inv hb.1, hgn_v] at hrad
      have hdt_lt : dist b (e.symm (σ t)) < data.ε := by
        rw [dist_comm]
        have h1 : dist (e.symm (σ t)) b ≤ t * dist a b := by linarith [hrad.2]
        calc dist (e.symm (σ t)) b ≤ t * dist a b := h1
          _ ≤ 1 * dist a b := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
          _ = dist a b := one_mul _
          _ < data.ε := (hdist_of_U a ha b hb).2.trans (half_lt_self data.hε)
      have hmem := hdist_of_lt b hb (e.symm (σ t)) hdt_lt
      have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e a) haδ v hvδ (projUI (1 - t))
      rw [e.right_inv hσΩ] at hmem
      refine ⟨hmem.2.1, fun ht0 h_eq => ?_⟩
      have h1 : dist a (e.symm (σ t)) ≤ (1 - t) * dist a b := hrad.1
      rw [h_eq, e.left_inv hb.1] at h1
      have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith
    have hσ_c1 : ContDiffOn ℝ 1 σ (Icc 0 1) := by
      have hsub : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
      have hint : ContDiff ℝ 1 (intFun (data.vel (e a, v))) :=
        contDiff_one_iff_deriv.mpr
          ⟨fun s => (hasDerivAt_intFun_real (data.vel (e a, v)) s).differentiableAt,
           ((data.vel (e a, v)).continuous.comp continuous_projUI).congr fun s =>
             (hasDerivAt_intFun_real (data.vel (e a, v)) s).deriv.symm⟩
      exact (contDiff_const.add (hint.comp hsub)).contDiffOn
    have hσ_inv : ∀ t ∈ Icc (0 : ℝ) 1, data.invMap (e b) (σ t) = t • w := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [zero_smul, hσ_0]
        have := data.hleft_inv (e b) hbδ 0 (Metric.mem_ball_self data.hδ)
        rwa [data.hexp_eq, data.hgeod_zero (e b) hbδ 1] at this
      rcases ht.2.eq_or_lt with rfl | ht_lt
      · rw [one_smul, hσ_1]
      have hσ_sub : ∀ s ∈ Icc t 1, σ s ∈ Vp (e b) ∧ σ s ≠ e b := fun s hs =>
        ⟨(hσ_in_Vb s ⟨ht.1.trans hs.1, hs.2⟩).1,
         (hσ_in_Vb s ⟨ht.1.trans hs.1, hs.2⟩).2 (ht_pos.trans_le hs.1).ne'⟩
      have hgi := (curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data hb.2 ht.2
        (hσ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) hσ_sub).2
      have hsp_int : ∫ s in t..1, gNorm G (σ s) (derivWithin σ (Icc t 1) s) = (1 - t) * dist a b := by
        have hcongr : ∀ s ∈ uIcc t 1, gNorm G (σ s) (derivWithin σ (Icc t 1) s) = dist a b := by
          intro s hs; rw [uIcc_of_le ht.2] at hs
          have hhd : HasDerivAt σ (-data.vel (e a, v) (projUI (1 - s))) s := by
            have h1 := hasDerivAt_intFun_real (data.vel (e a, v)) (1 - s)
            have h2 := h1.scomp s ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
            exact (h2.const_add (e a)).congr_deriv (by simp)
          rw [hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht_lt s hs), hσ_eq s ⟨ht.1.trans hs.1, hs.2⟩]
          unfold gNorm; rw [map_neg, inner_neg_left, inner_neg_right, neg_neg,
            data.hspeed (e a) haδ v hvδ (projUI (1 - s))]
          exact hgn_v
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hdt_le : gNorm G (e b) (data.invMap (e b) (σ t)) ≤ t * dist a b := by
        have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hrad := (hrad_dist (e a) ha.2 v hv_lt (1 - t) h1t).2
        rw [← hσ_eq t ht, data.hright_inv (e a) ha.2 (e b) (data.hr_sub_V (e a) ha.2 (e b) hb.2).1,
          e.left_inv hb.1, hgn_v, dist_comm] at hrad
        have hσΩ : σ t ∈ Ω := by rw [hσ_eq t ht]; exact data.hgeod_mem (e a) haδ v hvδ (projUI (1 - t))
        have hmem := hdist_of_lt b hb (e.symm (σ t)) (by
          calc dist b (e.symm (σ t)) ≤ t * dist a b := by linarith
            _ ≤ 1 * dist a b := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
            _ = dist a b := one_mul _
            _ < data.ε := (hdist_of_U a ha b hb).2.trans (half_lt_self data.hε))
        rw [e.right_inv hσΩ] at hmem
        rw [← hmem.2.2]; linarith
      have hdt_ge : t * dist a b ≤ gNorm G (e b) (data.invMap (e b) (σ t)) := by
        have hgl := curve_gauss_integral hG_smooth.continuousOn hG_pos hG_sym data hb.2 ht.2
          (hσ_c1.mono (Icc_subset_Icc ht.1 le_rfl)) hσ_sub
        have := hgl.1; dsimp only at this; rw [hsp_int, hσ_1, hgn_w] at this; linarith
      have hdt_eq : gNorm G (e b) (data.invMap (e b) (σ t)) = t * dist a b := le_antisymm hdt_le hdt_ge
      have hray := hgi (by dsimp only; rw [hsp_int, hσ_1, hgn_w, hdt_eq]; ring)
      dsimp only at hray; rw [hσ_1, hgn_w, hdt_eq] at hray
      have := congrArg (fun u : E => (t * dist a b) • u) hray
      simp only [smul_smul, mul_inv_cancel₀ (mul_pos ht_pos hL_pos).ne', one_smul] at this
      exact this.symm.trans (by congr 1; field_simp [hL_pos.ne'])
    have hgeod_eq : ∀ t ∈ Icc (0 : ℝ) 1,
        data.geod (e b, w) (projUI t) = data.geod (e a, v) (projUI (1 - t)) := by
      intro t ht
      have hrt := data.hright_inv (e b) hb.2 (σ t) (hσ_in_Vb t ht).1
      rw [hσ_inv t ht, data.hexp_eq, data.hscale (e b) hbδ w hwδ t ht 1] at hrt
      have hproj_eq : (⟨t * ((1 : UI) : ℝ), ⟨mul_nonneg ht.1 zero_le_one, by change t * 1 ≤ 1; linarith [ht.2]⟩⟩ : UI) =
          projUI t := Subtype.ext (by simp [projUI_of_mem ht])
      rw [hproj_eq, hσ_eq t ht] at hrt
      exact hrt
    refine ⟨?_, hgeod_eq⟩
    have h1 : HasDerivWithinAt (fun t : ℝ => e b + intFun (data.vel (e b, w)) t)
        (data.vel (e b, w) 1) (Icc 0 1) 1 :=
      ((hasDerivAt_intFun (data.vel (e b, w)) 1).const_add (e b)).hasDerivWithinAt
    have h2 : HasDerivWithinAt σ (-data.vel (e a, v) 0) (Icc 0 1) 1 := by
      have ha1 := hasDerivAt_intFun_real (data.vel (e a, v)) (1 - (1 : ℝ))
      have ha2 := ha1.scomp (1 : ℝ) ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ)))
      have hp0 : projUI (1 - (1 : ℝ)) = (0 : UI) := Subtype.ext (by simp [projUI])
      rw [hp0] at ha2
      exact ((ha2.const_add (e a)).congr_deriv (by simp)).hasDerivWithinAt
    have heq_on : EqOn (fun t : ℝ => e b + intFun (data.vel (e b, w)) t) σ (Icc 0 1) := by
      intro t ht
      have := data.hgeod_eq (e b) hbδ w hwδ (projUI t)
      rw [projUI_of_mem ht] at this
      exact this.symm.trans ((hgeod_eq t ht).trans (hσ_eq t ht).symm)
    have hdw := (h1.congr heq_on.symm (heq_on.symm (right_mem_Icc.mpr zero_le_one))).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have hdw2 := h2.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
    have hv0 : data.vel (e a, v) 0 = v := by have := data.hvel_eq (e a) haδ v hvδ 0; simpa using this
    exact (hdw.symm.trans hdw2).trans (by rw [hv0])
  obtain ⟨r_m, hr_m, m_lo, hm_lo, M_hi, hM_hi, hcb_m, hbounds⟩ :=
    metricOp_bounds_on_ball hx₀ hΩ hG_smooth.continuousOn hG_pos
  have hexp_joint : ContDiffAt ℝ 1 data.expMap (x₀, 0) :=
    data.hexp_c1_joint x₀ (Metric.mem_ball_self data.hδ) 0 (Metric.mem_ball_self data.hδ)
  have hDF_cont := hexp_joint.continuousAt_fderiv one_ne_zero
  obtain ⟨δ_lip, hδ_lip, hDF_bd⟩ := Metric.continuousAt_iff.mp hDF_cont 1 one_pos
  let K_exp : ℝ := ‖fderiv ℝ data.expMap (x₀, 0)‖ + 1
  have hK_exp_pos : 0 < K_exp := by positivity
  let δ₁ := min (min data.δ δ_lip) (data.ε / 2)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min data.hδ hδ_lip) (half_pos data.hε)
  let r₁ := min (min data.r (min r_m δ₁)) (√m_lo * δ₁ / (4 * √M_hi))
  have hr₁ : 0 < r₁ := lt_min (lt_min data.hr (lt_min hr_m hδ₁)) (by positivity)
  let W : Set M := e.source ∩ e ⁻¹' Metric.ball x₀ r₁
  have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hz_W : z ∈ W := ⟨mem_chart_source E z, Metric.mem_ball_self hr₁⟩
  have hW_sub_U : W ⊆ U := fun y hy =>
    ⟨hy.1, Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy.2⟩
  have hsymm_lip : ∀ x ∈ Metric.ball x₀ r₁, ∀ y ∈ Metric.ball x₀ r₁,
      dist (e.symm x) (e.symm y) ≤ √M_hi * ‖x - y‖ := by
    intro x hx y hy
    let seg : ℝ → E := fun t => x + t • (y - x)
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Metric.ball x₀ r₁ := fun t ht =>
      (convex_ball x₀ r₁).add_smul_sub_mem hx hy ht
    have hseg_Ω : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Ω := fun t ht =>
      hcb_m (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hseg_mem t ht)))
    have hseg_c1 : ContDiffOn ℝ 1 seg (Icc 0 1) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ seg) (Icc 0 1) :=
      (contMDiffOn_extChartAt_symm z).comp (by rwa [contMDiffOn_iff_contDiffOn]) fun t ht =>
        by simpa [extChartAt_target] using hseg_Ω t ht
    have hed : edist (e.symm x) (e.symm y) ≤ ENNReal.ofReal (√M_hi * ‖x - y‖) := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      refine (riemannianEDist_le_pathELength hγ_c1 (by simp [seg]) (by simp [seg]) zero_le_one).trans ?_
      rw [hlen_chart zero_le_one hγ_c1 (fun t ht => e.map_target (hseg_Ω t ht))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
          gNorm G (e ((e.symm ∘ seg) t)) (derivWithin (e ∘ (e.symm ∘ seg)) (Icc 0 1) t) ≤ √M_hi * ‖x - y‖ := by
        intro t ht
        have heq_on : EqOn (e ∘ (e.symm ∘ seg)) seg (Icc 0 1) := fun s hs => e.right_inv (hseg_Ω s hs)
        have hhd : HasDerivAt seg (y - x) t :=
          (((hasDerivAt_id t).smul_const (y - x)).const_add x).congr_deriv (by simp)
        rw [Function.comp_apply, e.right_inv (hseg_Ω t ht), derivWithin_congr heq_on (heq_on ht),
          hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        have hcb_t : seg t ∈ Metric.closedBall x₀ r_m :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball
            ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hseg_mem t ht))
        calc gNorm G (seg t) (y - x) = √⟪G (seg t) (y - x), y - x⟫ := rfl
          _ ≤ √(M_hi * ‖y - x‖ ^ 2) := Real.sqrt_le_sqrt (hbounds (seg t) hcb_t (y - x)).2
          _ = √M_hi * ‖y - x‖ := by rw [Real.sqrt_mul hM_hi.le, Real.sqrt_sq (norm_nonneg _)]
          _ = √M_hi * ‖x - y‖ := by rw [norm_sub_rev]
      have hsp_int : IntervalIntegrable
          (fun t => gNorm G (e ((e.symm ∘ seg) t)) (derivWithin (e ∘ (e.symm ∘ seg)) (Icc 0 1) t))
          volume 0 1 :=
        (continuousOn_speed hG_smooth.continuousOn
          (by rw [← contMDiffOn_iff_contDiffOn]
              exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := z)).comp hγ_c1
                (fun t ht => e.map_target (hseg_Ω t ht)))
          (fun t ht => e.map_source (e.map_target (hseg_Ω t ht))) zero_lt_one).intervalIntegrable_of_Icc zero_le_one
      have hle := intervalIntegral.integral_mono_on zero_le_one hsp_int intervalIntegrable_const hbd
      simpa using hle
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have hchart_lip : ∀ p ∈ W, ∀ q ∈ W,
      ‖e q - e p‖ ≤ (K_exp / √m_lo) * dist p q := by
    intro p hp q hq
    have hpU := hW_sub_U hp; have hqU := hW_sub_U hq
    have hpδ : e p ∈ Metric.ball x₀ data.δ := Metric.ball_subset_ball data.hr_le_δ hpU.2
    have hqV := (data.hr_sub_V (e p) hpU.2 (e q) hqU.2).1
    let v := data.invMap (e p) (e q)
    have hgn : gNorm G (e p) v = dist p q := (hdist_of_U p hpU q hqU).1.symm
    have hdpq : dist p q < 2 * √M_hi * r₁ := by
      have h1 : dist (e.symm (e p)) (e.symm (e q)) ≤ √M_hi * ‖e p - e q‖ := hsymm_lip (e p) hp.2 (e q) hq.2
      rw [e.left_inv hp.1, e.left_inv hq.1] at h1
      have h2 : ‖e p - e q‖ < 2 * r₁ := by
        calc ‖e p - e q‖ = dist (e p) (e q) := (dist_eq_norm _ _).symm
          _ ≤ dist (e p) x₀ + dist x₀ (e q) := dist_triangle _ _ _
          _ = dist (e p) x₀ + dist (e q) x₀ := by rw [dist_comm x₀]
          _ < r₁ + r₁ := add_lt_add (Metric.mem_ball.mp hp.2) (Metric.mem_ball.mp hq.2)
          _ = 2 * r₁ := by ring
      nlinarith [Real.sqrt_pos.mpr hM_hi]
    have hv_norm : ‖v‖ ≤ (√m_lo)⁻¹ * dist p q := by
      have hcb_p : e p ∈ Metric.closedBall x₀ r_m :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball
          ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp.2)
      have hlow := (hbounds (e p) hcb_p v).1
      have hsq : m_lo * ‖v‖ ^ 2 ≤ dist p q ^ 2 := by
        calc m_lo * ‖v‖ ^ 2 ≤ ⟪G (e p) v, v⟫ := hlow
          _ = gNorm G (e p) v ^ 2 := (gNorm_sq (gNorm_nonneg_of_pos (hG_pos (e p) (e.map_source hp.1)) v)).symm
          _ = dist p q ^ 2 := by rw [hgn]
      have h1 : √m_lo * ‖v‖ ≤ dist p q := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_mul hm_lo.le, Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq dist_nonneg] at this
      have hm_pos : 0 < √m_lo := Real.sqrt_pos.mpr hm_lo
      exact (le_inv_mul_iff₀ hm_pos).mpr h1
    have hv_δ1 : ‖v‖ < δ₁ := by
      have hr1_le : r₁ ≤ √m_lo * δ₁ / (4 * √M_hi) := min_le_right _ _
      have h1 : dist p q < √m_lo * δ₁ / 2 := by
        have hM_pos : 0 < √M_hi := Real.sqrt_pos.mpr hM_hi
        have : 2 * √M_hi * r₁ ≤ √m_lo * δ₁ / 2 := by
          have := mul_le_mul_of_nonneg_left hr1_le (show 0 ≤ 2 * √M_hi by positivity)
          field_simp at this
          linarith
        linarith
      have hm_pos : 0 < √m_lo := Real.sqrt_pos.mpr hm_lo
      calc ‖v‖ ≤ (√m_lo)⁻¹ * dist p q := hv_norm
        _ < (√m_lo)⁻¹ * (√m_lo * δ₁ / 2) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hm_pos)
        _ = δ₁ / 2 := by field_simp [hm_pos.ne']
        _ < δ₁ := half_lt_self hδ₁
    have hseg_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ => data.expMap (e p, s • v))
          (fderiv ℝ data.expMap (e p, t • v) (0, v)) (Icc 0 1) t := by
      intro t ht
      have htv : t • v ∈ Metric.ball (0 : E) data.δ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
          _ = ‖v‖ := one_mul _
          _ < δ₁ := hv_δ1
          _ ≤ data.δ := (min_le_left _ _).trans (min_le_left _ _)
      have hfd := ((data.hexp_c1_joint (e p) hpδ (t • v) htv).differentiableAt one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (e p, s • v)) (0, v) t :=
        (hasDerivAt_const t (e p)).prodMk (by simpa using (hasDerivAt_id t).smul_const v)
      exact (hfd.comp_hasDerivAt t hline).hasDerivWithinAt
    have hseg_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ data.expMap (e p, t • v) (0, v)‖ ≤ K_exp * ‖v‖ := by
      intro t ht
      have hdist_pt : dist (e p, t • v) (x₀, (0 : E)) < δ_lip := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · exact (Metric.mem_ball.mp hp.2).trans_le
            (((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans
              ((min_le_left _ _).trans (min_le_right _ _)))
        · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
            _ = ‖v‖ := one_mul _
            _ < δ₁ := hv_δ1
            _ ≤ δ_lip := (min_le_left _ _).trans (min_le_right _ _)
      have hnorm_op : ‖fderiv ℝ data.expMap (e p, t • v)‖ ≤ K_exp := by
        have h1 : dist (fderiv ℝ data.expMap (e p, t • v)) (fderiv ℝ data.expMap (x₀, 0)) < 1 :=
          hDF_bd hdist_pt
        rw [dist_eq_norm] at h1
        have h2 := norm_sub_norm_le (fderiv ℝ data.expMap (e p, t • v)) (fderiv ℝ data.expMap (x₀, 0))
        linarith
      calc ‖fderiv ℝ data.expMap (e p, t • v) (0, v)‖
          ≤ ‖fderiv ℝ data.expMap (e p, t • v)‖ * ‖((0 : E), v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ data.expMap (e p, t • v)‖ * ‖v‖ := by simp [Prod.norm_def]
        _ ≤ K_exp * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg v)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hseg_d hseg_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have heq1 : data.expMap (e p, (1 : ℝ) • v) = e q := by
      rw [one_smul]; exact data.hright_inv (e p) hpU.2 (e q) hqV
    have heq0 : data.expMap (e p, (0 : ℝ) • v) = e p := by
      rw [zero_smul, data.hexp_eq, data.hgeod_zero (e p) hpδ 1]
    rw [heq1, heq0] at hmv
    have hmv' : ‖e q - e p‖ ≤ K_exp * ‖v‖ := by simpa using hmv
    calc ‖e q - e p‖ ≤ K_exp * ‖v‖ := hmv'
      _ ≤ K_exp * ((√m_lo)⁻¹ * dist p q) := mul_le_mul_of_nonneg_left hv_norm hK_exp_pos.le
      _ = (K_exp / √m_lo) * dist p q := by ring
  let C_val : ℝ := max √M_hi (K_exp / √m_lo)
  have hC_val_pos : 0 < C_val := lt_of_lt_of_le (Real.sqrt_pos.mpr hM_hi) (le_max_left _ _)
  let C_lip : ℝ≥0 := ⟨C_val, hC_val_pos.le⟩
  refine ⟨{
    G := G
    hG_smooth := hG_smooth
    hG_sym := hG_sym
    hG_pos := hG_pos
    data := data
    hU_open := hU_open
    hz_U := hz_U
    hnorm_chart := hnorm_chart
    hVp_sub_Ω := hVp_sub_Ω
    hrad_dist := hrad_dist
    hed_of_lt := fun p hp y hlt => by
      obtain ⟨h1, h2, h3⟩ := hdist_of_lt p hp y hlt
      exact ⟨h1, h2, h3⟩
    hdist_of_U := hdist_of_U
    hunique_radial := hunique_radial
    hlocal_nonbranching := hlocal_nonbranching
    hrev_vel := hrev_vel
    W := W
    hW_open := hW_open
    hz_W := hz_W
    hW_sub_U := hW_sub_U
    C_lip := C_lip
    hC_pos := hC_val_pos
    hlip_symm := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      obtain ⟨p, hp, rfl⟩ := hx; obtain ⟨q, hq, rfl⟩ := hy
      calc dist (e.symm (e p)) (e.symm (e q))
          ≤ √M_hi * ‖e p - e q‖ := hsymm_lip (e p) hp.2 (e q) hq.2
        _ ≤ (C_lip : ℝ) * dist (e p) (e q) := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    hlip_chart := LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      rw [dist_eq_norm]
      calc ‖e p - e q‖ = ‖e q - e p‖ := norm_sub_rev _ _
        _ ≤ (K_exp / √m_lo) * dist p q := hchart_lip p hp q hq
        _ ≤ (C_lip : ℝ) * dist p q := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  }⟩

end H3Geometry

section H3Global

open Manifold Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- Existence of an exact metric midpoint in a compact connected Riemannian manifold. -/
lemma exists_midpoint {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] (a b : M) :
    ∃ c : M, dist a c = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let E := EuclideanSpace ℝ (Fin m)
  have happrox : ∀ n : ℕ, ∃ c : M,
      dist a c = dist a b / 2 ∧ dist c b ≤ dist a b / 2 + 1 / (n + 1 : ℝ) := by
    intro n
    have hε : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hlt_e : riemannianEDist 𝓘(ℝ, E) a b < ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := a) (y := b)])).mpr (by linarith)
    obtain ⟨L_e, hLe_gt, hLe_lt⟩ := exists_between hlt_e
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hLe_gt zero_lt_one
    have hlen_lt : pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) :=
      hlen.trans hLe_lt
    have hcont : ContinuousOn (fun t : ℝ => dist a (γ t)) (Icc 0 1) :=
      (continuous_const.dist hγ.continuous).continuousOn
    have hmem : dist a b / 2 ∈ Icc (dist a (γ 0)) (dist a (γ 1)) := by
      rw [hγ0, hγ1, dist_self]; exact ⟨by positivity, by linarith [dist_nonneg (x := a) (y := b)]⟩
    obtain ⟨t₀, ht₀, hdt₀⟩ := intermediate_value_Icc zero_le_one hcont hmem
    have h0t : ENNReal.ofReal (dist a (γ t₀)) ≤ pathELength 𝓘(ℝ, E) γ 0 t₀ := by
      rw [← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht₀.1
    have ht1 : ENNReal.ofReal (dist (γ t₀) b) ≤ pathELength 𝓘(ℝ, E) γ t₀ 1 := by
      rw [← edist_dist, IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
      exact riemannianEDist_le_pathELength hγ.contMDiffOn rfl hγ1 ht₀.2
    have hsum : ENNReal.ofReal (dist a (γ t₀)) + ENNReal.ofReal (dist (γ t₀) b) <
        ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) :=
      calc ENNReal.ofReal (dist a (γ t₀)) + ENNReal.ofReal (dist (γ t₀) b)
          ≤ pathELength 𝓘(ℝ, E) γ 0 t₀ + pathELength 𝓘(ℝ, E) γ t₀ 1 := add_le_add h0t ht1
        _ = pathELength 𝓘(ℝ, E) γ 0 1 := pathELength_add ht₀.1 ht₀.2
        _ < ENNReal.ofReal (dist a b + 1 / (n + 1 : ℝ)) := hlen_lt
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum
    have hreal : dist a (γ t₀) + dist (γ t₀) b < dist a b + 1 / (n + 1 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := a) (y := b)])).mp hsum
    exact ⟨γ t₀, hdt₀, by linarith⟩
  choose seq h1 h2 using happrox
  obtain ⟨c, -, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (seq n))
  have hc1 : dist a c = dist a b / 2 :=
    tendsto_nhds_unique (tendsto_const_nhds.dist hφ_tend)
      (by exact tendsto_const_nhds.congr fun n => (h1 (φ n)).symm)
  have hc2 : dist c b ≤ dist a b / 2 := by
    have hinv : Tendsto (fun k : ℕ => dist a b / 2 + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (dist a b / 2)) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto (hφ_tend.dist tendsto_const_nhds) hinv
      (Eventually.of_forall fun k => h2 (φ k))
  exact ⟨c, hc1, le_antisymm hc2 (by linarith [dist_triangle a c b])⟩

/-- Existence of a unit-speed minimizing curve between any two points of a compact connected Riemannian manifold. -/
lemma exists_min_curve {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] (a b : M) :
    ∃ γ : ℝ → M, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (γ s) (γ t) = |s - t| := by
  by_cases hab : a = b
  · subst hab
    refine ⟨fun _ => a, rfl, rfl, fun s hs t ht => ?_⟩
    rw [dist_self] at hs ht ⊢
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]
  have hd_pos : 0 < dist a b := dist_pos.mpr hab
  let mid : M → M → M := fun x y => (@exists_midpoint m M _ _ _ _ _ _ _ x y).choose
  have hmid_l : ∀ x y, dist x (mid x y) = dist x y / 2 := fun x y => (@exists_midpoint m M _ _ _ _ _ _ _ x y).choose_spec.1
  have hmid_r : ∀ x y, dist (mid x y) y = dist x y / 2 := fun x y => (@exists_midpoint m M _ _ _ _ _ _ _ x y).choose_spec.2
  let f : ℕ → ℕ → M := Nat.rec (fun k => if k = 0 then a else b)
    (fun _ prev k => if k % 2 = 0 then prev (k / 2) else mid (prev (k / 2)) (prev (k / 2 + 1)))
  have hf_even : ∀ n k, f (n + 1) (2 * k) = f n k := fun n k => by
    change (if (2 * k) % 2 = 0 then f n ((2 * k) / 2) else _) = f n k
    simp
  have hf_odd : ∀ n k, f (n + 1) (2 * k + 1) = mid (f n k) (f n (k + 1)) := fun n k => by
    change (if (2 * k + 1) % 2 = 0 then _ else mid (f n ((2 * k + 1) / 2)) (f n ((2 * k + 1) / 2 + 1))) = _
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]
  have hf_zero : ∀ n, f n 0 = a := by
    intro n; induction n with
    | zero => simp [f]
    | succ n ih => simpa using (hf_even n 0).trans ih
  have hf_end : ∀ n, f n (2 ^ n) = b := by
    intro n; induction n with
    | zero => simp [f]
    | succ n ih =>
      rw [pow_succ, mul_comm, hf_even, ih]
  have hf_step : ∀ n k, k < 2 ^ n → dist (f n k) (f n (k + 1)) = dist a b / (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero =>
      intro k hk; have : k = 0 := by omega
      subst this; simp [f]
    | succ n ih =>
      intro k hk
      by_cases he : k % 2 = 0
      · obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero he
        have hq : q < 2 ^ n := by rw [pow_succ] at hk; omega
        rw [hf_even, hf_odd, hmid_l, ih q hq, pow_succ]; ring
      · have hq_eq : k = 2 * (k / 2) + 1 := by omega
        have hq : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
        rw [hq_eq, hf_odd, show 2 * (k / 2) + 1 + 1 = 2 * (k / 2 + 1) by omega,
          hf_even, hmid_r, ih (k / 2) hq, pow_succ]; ring
  have hf_dist_le : ∀ n j k, j ≤ 2 ^ n → k ≤ 2 ^ n →
      dist (f n j) (f n k) ≤ dist a b * |((j : ℝ) - k)| / (2 : ℝ) ^ n := by
    intro n j k hj hk
    have hle_ord : ∀ p q, p ≤ q → q ≤ 2 ^ n →
        dist (f n p) (f n q) ≤ dist a b * ((q : ℝ) - p) / (2 : ℝ) ^ n := by
      intro p q hpq hq
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
      induction r with
      | zero => simp
      | succ r ih =>
        have h1 := ih (by omega) (by omega)
        have h2 := hf_step n (p + r) (by omega)
        calc dist (f n p) (f n (p + (r + 1)))
            ≤ dist (f n p) (f n (p + r)) + dist (f n (p + r)) (f n (p + r + 1)) := by
              simpa [add_assoc] using dist_triangle _ _ _
          _ ≤ dist a b * (((p + r : ℕ) : ℝ) - p) / (2 : ℝ) ^ n + dist a b / (2 : ℝ) ^ n := add_le_add h1 h2.le
          _ = dist a b * (((p + (r + 1) : ℕ) : ℝ) - p) / (2 : ℝ) ^ n := by push_cast; ring
    rcases le_total j k with h | h
    · simpa [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h : (j : ℝ) ≤ k))] using hle_ord j k h hk
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (k : ℝ) ≤ j))]
      exact hle_ord k j h hj
  let idx (n : ℕ) (t : ℝ) : ℕ := min (2 ^ n) ⌊(2 : ℝ) ^ n * t⌋₊
  have hidx_le : ∀ n t, idx n t ≤ 2 ^ n := fun n t => min_le_left _ _
  have hidx_step : ∀ n t, t ∈ Icc (0 : ℝ) 1 →
      dist (f n (idx n t)) (f (n + 1) (idx (n + 1) t)) ≤ dist a b / (2 : ℝ) ^ (n + 1) := by
    intro n t ht
    have hfl_le : ⌊(2 : ℝ) ^ n * t⌋₊ ≤ 2 ^ n := by
      exact Nat.floor_le_of_le (by
        have h1 : (2 : ℝ) ^ n * t ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        simpa using h1)
    have hfl_le' : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ ≤ 2 ^ (n + 1) := by
      exact Nat.floor_le_of_le (by
        have h1 : (2 : ℝ) ^ (n + 1) * t ≤ (2 : ℝ) ^ (n + 1) * 1 :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
        simpa using h1)
    change dist (f n (min (2 ^ n) ⌊(2 : ℝ) ^ n * t⌋₊)) (f (n + 1) (min (2 ^ (n + 1)) ⌊(2 : ℝ) ^ (n + 1) * t⌋₊)) ≤ _
    rw [min_eq_right hfl_le, min_eq_right hfl_le']
    set j := ⌊(2 : ℝ) ^ n * t⌋₊
    set k := ⌊(2 : ℝ) ^ (n + 1) * t⌋₊
    have hmul : (2 : ℝ) ^ (n + 1) * t = 2 * ((2 : ℝ) ^ n * t) := by rw [pow_succ]; ring
    have hj_lo : (j : ℝ) ≤ (2 : ℝ) ^ n * t := Nat.floor_le (mul_nonneg (by positivity) ht.1)
    have hj_hi : (2 : ℝ) ^ n * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lo : (k : ℝ) ≤ 2 * ((2 : ℝ) ^ n * t) := by rw [← hmul]; exact Nat.floor_le (mul_nonneg (by positivity) ht.1)
    have hk_hi : 2 * ((2 : ℝ) ^ n * t) < (k : ℝ) + 1 := by rw [← hmul]; exact Nat.lt_floor_add_one _
    have h2j_le : 2 * j ≤ k := by
      by_contra hlt; push Not at hlt
      have : (k : ℝ) + 1 ≤ 2 * (j : ℝ) := by exact_mod_cast hlt
      linarith
    have hk_le : k ≤ 2 * j + 1 := by
      by_contra hlt; push Not at hlt
      have : 2 * (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    have hdiff : k = 2 * j ∨ k = 2 * j + 1 := by omega
    rcases hdiff with hk_eq | hk_eq
    · rw [hk_eq, hf_even, dist_self]; positivity
    · rw [hk_eq]
      have hj_lt : j < 2 ^ n := by
        by_contra hge; push Not at hge
        have hj_eq : j = 2 ^ n := le_antisymm hfl_le hge
        have : 2 * j + 1 ≤ 2 ^ (n + 1) := hk_eq ▸ hfl_le'
        rw [hj_eq, pow_succ] at this; omega
      rw [hf_odd, hmid_l, hf_step n j hj_lt, pow_succ]; ring_nf; exact le_rfl
  have hcauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (fun n => f n (idx n t)) := fun t ht =>
    cauchySeq_of_dist_le_of_summable (fun n => dist a b / (2 : ℝ) ^ (n + 1))
      (fun n => hidx_step n t ht)
      (by
        have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        exact (hgeom.mul_left (dist a b / 2)).congr fun n => by
          rw [pow_succ, one_div, inv_pow]; ring)
  let gT : ℝ → M := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose else a
  have htend : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n (idx n t)) atTop (𝓝 (gT t)) := fun t ht => by
    simp only [gT, ht, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hcauchy t ht)).choose_spec
  have hgT0 : gT 0 = a := by
    have h1 : ∀ n, f n (idx n 0) = a := fun n => by simp [idx, hf_zero]
    exact tendsto_nhds_unique (htend 0 (left_mem_Icc.mpr zero_le_one))
      (by simp [h1])
  have hgT1 : gT 1 = b := by
    have h1 : ∀ n, f n (idx n 1) = b := fun n => by
      have : idx n 1 = 2 ^ n := by
        have hfl : ⌊(2 : ℝ) ^ n * 1⌋₊ = 2 ^ n := by rw [mul_one, show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
        exact (min_eq_right (le_of_eq hfl)) |>.trans hfl
      rw [this, hf_end]
    exact tendsto_nhds_unique (htend 1 (right_mem_Icc.mpr zero_le_one))
      (by simp [h1])
  have hgT_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (gT s) (gT t) ≤ dist a b * |s - t| := by
    intro s hs t ht
    have hbd : ∀ n : ℕ, dist (f n (idx n s)) (f n (idx n t)) ≤
        dist a b * |s - t| + dist a b / (2 : ℝ) ^ n := by
      intro n
      have hs_fl : ⌊(2 : ℝ) ^ n * s⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_left hs.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n); simpa using this)
      have ht_fl : ⌊(2 : ℝ) ^ n * t⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by
        have := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n); simpa using this)
      have hidx_s : idx n s = ⌊(2 : ℝ) ^ n * s⌋₊ := min_eq_right hs_fl
      have hidx_t : idx n t = ⌊(2 : ℝ) ^ n * t⌋₊ := min_eq_right ht_fl
      have h1 := hf_dist_le n (idx n s) (idx n t) (hidx_le n s) (hidx_le n t)
      have hdiff : |(idx n s : ℝ) - (idx n t : ℝ)| ≤ (2 : ℝ) ^ n * |s - t| + 1 := by
        rw [hidx_s, hidx_t]
        have hs1 : (⌊(2 : ℝ) ^ n * s⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * s := Nat.floor_le (mul_nonneg (by positivity) hs.1)
        have hs2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * s)
        have ht1 : (⌊(2 : ℝ) ^ n * t⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * t := Nat.floor_le (mul_nonneg (by positivity) ht.1)
        have ht2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
        rw [abs_le]
        constructor <;> cases le_total s t with
        | inl h =>
          rw [abs_of_nonpos (sub_nonpos.mpr h)]
          have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          linarith
        | inr h =>
          rw [abs_of_nonneg (sub_nonneg.mpr h)]
          have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          linarith
      calc dist (f n (idx n s)) (f n (idx n t))
          ≤ dist a b * |(idx n s : ℝ) - (idx n t : ℝ)| / (2 : ℝ) ^ n := h1
        _ ≤ dist a b * ((2 : ℝ) ^ n * |s - t| + 1) / (2 : ℝ) ^ n := by gcongr
        _ = dist a b * |s - t| + dist a b / (2 : ℝ) ^ n := by
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2ne]
    have hlim : Tendsto (fun n : ℕ => dist a b * |s - t| + dist a b / (2 : ℝ) ^ n) atTop
        (𝓝 (dist a b * |s - t|)) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have h0' : Tendsto (fun n : ℕ => dist a b / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div, inv_pow, div_eq_mul_inv] using h0.const_mul (dist a b)
      simpa using tendsto_const_nhds.add h0'
    exact le_of_tendsto_of_tendsto ((htend s hs).dist (htend t ht)) hlim (Eventually.of_forall hbd)
  have hgT_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (gT s) (gT t) = dist a b * |s - t| := by
    intro s hs t ht
    have hord : ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, p ≤ q → dist (gT p) (gT q) = dist a b * (q - p) := by
      intro p hp q hq hpq
      have h1 := hgT_le 0 (left_mem_Icc.mpr zero_le_one) p hp
      have h2 := hgT_le p hp q hq
      have h3 := hgT_le q hq 1 (right_mem_Icc.mpr zero_le_one)
      rw [hgT0, zero_sub, abs_neg, abs_of_nonneg hp.1] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr hpq), neg_sub] at h2
      rw [hgT1, abs_of_nonpos (sub_nonpos.mpr hq.2), neg_sub] at h3
      have htri : dist a b ≤ dist a (gT p) + dist (gT p) (gT q) + dist (gT q) b :=
        by linarith [dist_triangle a (gT q) b, dist_triangle a (gT p) (gT q)]
      linarith
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hord s hs t ht h
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hord t ht s hs h
  refine ⟨fun t => gT (t / dist a b), by simp [hgT0], by simp [div_self hd_pos.ne', hgT1], ?_⟩
  intro s hs t ht
  have hs' : s / dist a b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
  have ht' : t / dist a b ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hd_pos.le, (div_le_one hd_pos).mpr ht.2⟩
  rw [hgT_eq _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hd_pos, mul_div_cancel₀ _ hd_pos.ne']

/-- Cantor diagonalization: every sequence of `L`-Lipschitz maps `[0, 1] → M` into a compact metric space
has a subsequence converging pointwise on `[0, 1]` to an `L`-Lipschitz map. -/
lemma exists_subseq_lipschitz {M : Type} [MetricSpace M] [CompactSpace M]
    {L : ℝ} (hL : 0 ≤ L) (γ : ℕ → ℝ → M)
    (hlip : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ n s) (γ n t) ≤ L * |s - t|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ_lim : ℝ → M,
      (∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γ_lim t))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ_lim s) (γ_lim t) ≤ L * |s - t|) := by
  let q : ℕ → ℝ := fun n => projIcc (0 : ℝ) 1 zero_le_one ((Encodable.decode (α := ℚ) n).getD 0 : ℝ)
  have hq_mem : ∀ n, q n ∈ Icc (0 : ℝ) 1 := fun n => (projIcc (0 : ℝ) 1 zero_le_one _).2
  have hq_dense : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ n, |t - q n| < ε := by
    intro t ht ε hε
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show max (0 : ℝ) (t - ε / 2) < min 1 (t + ε / 2) by
      refine max_lt (lt_min zero_lt_one (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith)))
    have hr_mem : (r : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans hr_gt.le, hr_lt.le.trans (min_le_left _ _)⟩
    refine ⟨Encodable.encode r, ?_⟩
    have hqr : q (Encodable.encode r) = (r : ℝ) := by
      simp [q, Encodable.encodek, projIcc_of_mem zero_le_one hr_mem]
    rw [hqr, abs_lt]
    have hlo : t - ε / 2 < (r : ℝ) := (le_max_right 0 (t - ε / 2)).trans_lt hr_gt
    have hhi : (r : ℝ) < t + ε / 2 := hr_lt.trans_le (min_le_right 1 (t + ε / 2))
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ j : ℕ,
      ∃ (ψ' : ℕ → ℕ), StrictMono ψ' ∧ (∃ c : M, Tendsto (fun k => γ (ψ (ψ' k)) (q j)) atTop (𝓝 c)) := by
    intro ψ _ j
    obtain ⟨c, -, ψ', hψ', ht⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (γ (ψ k) (q j)))
    exact ⟨ψ', hψ', c, ht⟩
  classical
  let nextSub (j : ℕ) (ψ : ℕ → ℕ) : ℕ → ℕ :=
    if h : StrictMono ψ then ψ ∘ (hstep ψ h j).choose else id
  let seqSub : ℕ → (ℕ → ℕ) := Nat.rec id nextSub
  have hseq_mono : ∀ j, StrictMono (seqSub j) := by
    intro j; induction j with
    | zero => exact strictMono_id
    | succ j ih =>
      simp only [seqSub, nextSub, ih, ↓reduceDIte]
      exact ih.comp (hstep (seqSub j) ih j).choose_spec.1
  have hseq_conv : ∀ j, ∃ c : M, Tendsto (fun k => γ (seqSub (j + 1) k) (q j)) atTop (𝓝 c) := by
    intro j
    have ih := hseq_mono j
    simp only [seqSub, nextSub, ih, ↓reduceDIte]
    exact (hstep (seqSub j) ih j).choose_spec.2
  have hseq_factor : ∀ i j, i ≤ j → ∃ σ : ℕ → ℕ, StrictMono σ ∧ seqSub j = seqSub i ∘ σ := by
    intro i j hij
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction r with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ r ih =>
      obtain ⟨σ, hσ, hEq⟩ := ih
      have hm := hseq_mono (i + r)
      refine ⟨σ ∘ (hstep (seqSub (i + r)) hm (i + r)).choose,
        hσ.comp (hstep (seqSub (i + r)) hm (i + r)).choose_spec.1, ?_⟩
      change nextSub (i + r) (seqSub (i + r)) = seqSub i ∘ (σ ∘ (hstep (seqSub (i + r)) hm (i + r)).choose)
      ext k
      have hm' : StrictMono (seqSub i ∘ σ) := hEq ▸ hm
      simp only [nextSub, hm, ↓reduceDIte, Function.comp_apply]
      have hheq := congrFun hEq ((hstep (seqSub (i + r)) hm (i + r)).choose k)
      exact hheq
  let φ : ℕ → ℕ := fun k => seqSub k k
  have hseq_step_le : ∀ j k, seqSub j k ≤ seqSub (j + 1) k := by
    intro j k
    have hm := hseq_mono j
    simp only [seqSub, nextSub, hm, ↓reduceDIte, Function.comp_apply]
    exact hm.monotone ((hstep (seqSub j) hm j).choose_spec.1.id_le k)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (hseq_mono k (Nat.lt_succ_self k)) (hseq_step_le k (k + 1))
  have hφ_conv_q : ∀ j, ∃ c : M, Tendsto (fun k => γ (φ k) (q j)) atTop (𝓝 c) := by
    intro j
    obtain ⟨c, hc⟩ := hseq_conv j
    refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc ε hε
    refine ⟨max (j + 1) N, fun k hk => ?_⟩
    have hj_le_k : j + 1 ≤ k := (le_max_left _ _).trans hk
    obtain ⟨σ, hσ, hEq⟩ := hseq_factor (j + 1) k hj_le_k
    have hidx : N ≤ σ k := (le_max_right _ _).trans (hk.trans (hσ.id_le k))
    have h := hN (σ k) hidx
    change dist (γ (seqSub k k) (q j)) c < ε
    rw [hEq]; exact h
  have hφ_cauchy : ∀ t ∈ Icc (0 : ℝ) 1, CauchySeq (fun k => γ (φ k) t) := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * (L + 1)) := by positivity
    obtain ⟨j, hj⟩ := hq_dense t ht (ε / (3 * (L + 1))) hδ
    obtain ⟨c, hc⟩ := hφ_conv_q j
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have h1 := hlip (φ k) t ht (q j) (hq_mem j)
    have h2 := hN k hk l hl
    have h3 := hlip (φ l) (q j) (hq_mem j) t ht
    rw [abs_sub_comm (q j) t] at h3
    have hL_bd : L * |t - q j| < ε / 3 := by
      have hL1 : L < L + 1 := by linarith
      calc L * |t - q j| ≤ (L + 1) * |t - q j| := mul_le_mul_of_nonneg_right hL1.le (abs_nonneg _)
        _ < (L + 1) * (ε / (3 * (L + 1))) := mul_lt_mul_of_pos_left hj (by linarith)
        _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by linarith]
    have htri1 := dist_triangle (γ (φ k) t) (γ (φ k) (q j)) (γ (φ l) t)
    have htri2 := dist_triangle (γ (φ k) (q j)) (γ (φ l) (q j)) (γ (φ l) t)
    linarith
  let γ_lim : ℝ → M := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then (cauchySeq_tendsto_of_complete (hφ_cauchy t ht)).choose else γ 0 0
  have htend : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun k => γ (φ k) t) atTop (𝓝 (γ_lim t)) := fun t ht => by
    simp only [γ_lim, ht, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hφ_cauchy t ht)).choose_spec
  refine ⟨φ, hφ_mono, γ_lim, htend, fun s hs t ht => ?_⟩
  exact le_of_tendsto_of_tendsto ((htend s hs).dist (htend t ht)) tendsto_const_nhds
    (Eventually.of_forall fun k => hlip (φ k) s hs t ht)

/-- Global nonbranching for two unit-speed minimizing curves agreeing on a final subinterval. -/
lemma global_nonbranching {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    {d δ : ℝ} (_hd : 0 < d) (hδ : 0 < δ) (hδd : δ ≤ d)
    {γ η : ℝ → M}
    (hγ : ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (γ s) (γ t) = |s - t|)
    (hη : ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (η s) (η t) = |s - t|)
    (hagree : ∀ r ∈ Icc (d - δ) d, γ r = η r) :
    ∀ r ∈ Icc 0 d, γ r = η r := by
  let S : Set ℝ := {t ∈ Icc 0 d | ∀ r ∈ Icc t d, γ r = η r}
  have hS_ne : S.Nonempty := ⟨d - δ, ⟨by linarith, by linarith⟩, hagree⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hγ_cont : ContinuousOn γ (Icc 0 d) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by
      simp [hγ s hs t ht, Real.dist_eq]).continuousOn
  have hη_cont : ContinuousOn η (Icc 0 d) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by
      simp [hη s hs t ht, Real.dist_eq]).continuousOn
  set t₀ := sInf S with ht₀_def
  have ht₀_mem : t₀ ∈ Icc 0 d :=
    ⟨le_csInf hS_ne fun t ht => ht.1.1,
     (csInf_le hS_bdd (show d - δ ∈ S from ⟨⟨by linarith, by linarith⟩, hagree⟩)).trans (by linarith)⟩
  have ht₀_in_S : t₀ ∈ S := by
    refine ⟨ht₀_mem, fun r hr => ?_⟩
    rcases hr.1.eq_or_lt with rfl | hgt
    · have hcl : ∀ ε > 0, ∃ t ∈ S, t < t₀ + ε := fun ε hε =>
        exists_lt_of_csInf_lt hS_ne (show sInf S < t₀ + ε by rw [← ht₀_def]; linarith)
      have hsub : t₀ < d := lt_of_le_of_lt
        (csInf_le hS_bdd ⟨⟨by linarith, by linarith⟩, hagree⟩) (by linarith)
      have hseq : ∀ n : ℕ, ∃ r_n ∈ Icc t₀ d, r_n < t₀ + 1 / (n + 1 : ℝ) ∧ γ r_n = η r_n := by
        intro n
        obtain ⟨t, ht, hlt⟩ := hcl (1 / (n + 1 : ℝ)) (by positivity)
        have htr : t₀ ≤ t := csInf_le hS_bdd ht
        exact ⟨t, ⟨htr, ht.1.2⟩, hlt, ht.2 t ⟨le_rfl, ht.1.2⟩⟩
      choose rn hrn_mem hrn_lt hrn_eq using hseq
      have hrn_tend : Tendsto rn atTop (𝓝 t₀) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [add_zero] using (tendsto_const_nhds (x := t₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n => (hrn_mem n).1) (fun n => (hrn_lt n).le)
      have h1 : Tendsto (fun n => γ (rn n)) atTop (𝓝 (γ t₀)) :=
        (hγ_cont.continuousWithinAt ht₀_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
            (Eventually.of_forall fun n => ⟨ht₀_mem.1.trans (hrn_mem n).1, (hrn_mem n).2⟩))
      have h2 : Tendsto (fun n => η (rn n)) atTop (𝓝 (η t₀)) :=
        (hη_cont.continuousWithinAt ht₀_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrn_tend
            (Eventually.of_forall fun n => ⟨ht₀_mem.1.trans (hrn_mem n).1, (hrn_mem n).2⟩))
      exact tendsto_nhds_unique h1 (by simpa only [hrn_eq] using h2)
    · obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hS_ne hgt
      exact ht.2 r ⟨hlt.le, hr.2⟩
  have ht₀_zero : t₀ = 0 := by
    by_contra hne
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hne)
    have ht₀_lt_d : t₀ < d :=
      lt_of_le_of_lt (csInf_le hS_bdd ⟨⟨by linarith, by linarith⟩, hagree⟩) (by linarith)
    obtain ⟨P⟩ := exists_chartPkg m M (γ t₀)
    obtain ⟨ρ, hρ, hball_U⟩ := Metric.isOpen_iff.mp P.hU_open (γ t₀) P.hz_U
    let r₀ : ℝ := min (min t₀ (d - t₀)) (ρ / 2)
    have hr₀ : 0 < r₀ := lt_min (lt_min ht₀_pos (sub_pos.mpr ht₀_lt_d)) (half_pos hρ)
    have hnew : t₀ - r₀ ∈ S := by
      refine ⟨⟨by linarith [min_le_left t₀ (d - t₀), min_le_left (min t₀ (d - t₀)) (ρ / 2)],
        by linarith⟩, fun r hr => ?_⟩
      by_cases hge : t₀ ≤ r
      · exact ht₀_in_S.2 r ⟨hge, hr.2⟩
      push Not at hge
      set s := t₀ - r
      have hs_pos : 0 < s := by linarith
      have hs_le : s ≤ r₀ := by linarith [hr.1]
      have hsr : r ∈ Icc 0 d := ⟨by linarith [min_le_left t₀ (d - t₀), min_le_left (min t₀ (d - t₀)) (ρ / 2)], hr.2⟩
      have hta : t₀ + r₀ ∈ Icc 0 d :=
        ⟨by linarith, by linarith [min_le_right t₀ (d - t₀), min_le_left (min t₀ (d - t₀)) (ρ / 2)]⟩
      have ha_eq : γ (t₀ + r₀) = η (t₀ + r₀) := ht₀_in_S.2 (t₀ + r₀) ⟨by linarith, hta.2⟩
      have hb_eq : γ t₀ = η t₀ := ht₀_in_S.2 t₀ ⟨le_rfl, ht₀_mem.2⟩
      have haU : γ (t₀ + r₀) ∈ P.U := hball_U (by
        rw [Metric.mem_ball, dist_comm, hγ t₀ ht₀_mem (t₀ + r₀) hta,
          abs_of_neg (by linarith)]; linarith [min_le_right (min t₀ (d - t₀)) (ρ / 2)])
      have hbU : γ t₀ ∈ P.U := P.hz_U
      have hcU : γ r ∈ P.U := hball_U (by
        rw [Metric.mem_ball, dist_comm, hγ t₀ ht₀_mem r hsr,
          abs_of_pos (by linarith)]; linarith [min_le_right (min t₀ (d - t₀)) (ρ / 2)])
      have hdU : η r ∈ P.U := hball_U (by
        rw [Metric.mem_ball, hb_eq, dist_comm, hη t₀ ht₀_mem r hsr,
          abs_of_pos (by linarith)]; linarith [min_le_right (min t₀ (d - t₀)) (ρ / 2)])
      have hab_ne : γ (t₀ + r₀) ≠ γ t₀ := fun he => hr₀.ne' (by
        have := hγ (t₀ + r₀) hta t₀ ht₀_mem; rw [he, dist_self, abs_of_pos (by linarith)] at this; linarith)
      exact P.hlocal_nonbranching (γ (t₀ + r₀)) haU (γ t₀) hbU (γ r) hcU (η r) hdU hab_ne
        (by rw [hγ t₀ ht₀_mem r hsr, hb_eq, hη t₀ ht₀_mem r hsr])
        (by rw [hγ (t₀ + r₀) hta t₀ ht₀_mem, hγ t₀ ht₀_mem r hsr, hγ (t₀ + r₀) hta r hsr,
              abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
        (by rw [ha_eq, hb_eq, hη (t₀ + r₀) hta t₀ ht₀_mem, hη t₀ ht₀_mem r hsr, hη (t₀ + r₀) hta r hsr,
              abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring)
    linarith [csInf_le hS_bdd hnew]
  rw [ht₀_zero] at ht₀_in_S
  exact ht₀_in_S.2

/-- Finiteness of the `m`-dimensional Hausdorff measure on a compact `m`-manifold. -/
lemma isFiniteMeasure_hausdorff_manifold {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    IsFiniteMeasure (Measure.hausdorffMeasure (m : ℝ) : Measure M) := by
  let E := EuclideanSpace ℝ (Fin m)
  let pkg (z : M) : ChartPkg m M z := (exists_chartPkg m M z).some
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (pkg z).W)
    (fun z => (pkg z).hW_open) (fun z _ => mem_iUnion.mpr ⟨z, (pkg z).hz_W⟩)
  refine ⟨lt_of_le_of_lt (measure_mono hS) ?_⟩
  refine lt_of_le_of_lt (measure_biUnion_finset_le S (fun z => (pkg z).W)) ?_
  refine ENNReal.sum_lt_top.mpr fun z _ => ?_
  let e := chartAt E z
  have hW_eq : (pkg z).W = e.symm '' (e '' (pkg z).W) := by
    ext y; constructor
    · intro hy
      have hyU := (pkg z).hW_sub_U hy
      exact ⟨e y, ⟨y, hy, rfl⟩, e.left_inv hyU.1⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hyU := (pkg z).hW_sub_U hy
      rwa [e.left_inv hyU.1]
  rw [hW_eq]
  have hbd : Measure.hausdorffMeasure (m : ℝ) (e.symm '' (e '' (pkg z).W)) ≤
      ((pkg z).C_lip : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) (e '' (pkg z).W) :=
    (pkg z).hlip_symm.hausdorffMeasure_image_le (Nat.cast_nonneg m)
  refine lt_of_le_of_lt hbd (ENNReal.mul_lt_top ?_ ?_)
  · rw [ENNReal.rpow_natCast]; exact ENNReal.pow_lt_top ENNReal.coe_lt_top
  · have hsub : e '' (pkg z).W ⊆ Metric.closedBall (e z) (2 * (pkg z).data.r) := by
      rintro _ ⟨y, hy, rfl⟩
      have hU := (pkg z).hW_sub_U hy
      have hUb : e y ∈ Metric.ball (e z) (pkg z).data.r := hU.2
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [(pkg z).data.hr]) hUb)
    have hfin : Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) (Metric.closedBall (e z) (2 * (pkg z).data.r)) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    rw [finrank_euclideanSpace_fin] at hfin
    exact lt_of_le_of_lt (measure_mono hsub) hfin

/-- The `m`-Hausdorff measure of the image of a compact subset of `Space k` (`k < m`)
under a locally Lipschitz map into `M` is zero. -/
lemma hausdorffMeasure_image_eq_zero_of_lt {k m : ℕ} (hkm : k < m)
    {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {D : Set (EuclideanSpace ℝ (Fin k))} (_hD : IsOpen D)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K) (hKD : K ⊆ D)
    {f : EuclideanSpace ℝ (Fin k) → M}
    (hf : ∀ x ∈ D, ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, LipschitzOnWith C f U) :
    Measure.hausdorffMeasure (m : ℝ) (f '' K) = 0 := by
  let Ek := EuclideanSpace ℝ (Fin k)
  have hK_zero : Measure.hausdorffMeasure (m : ℝ) K = 0 := by
    have hfin : Measure.hausdorffMeasure (Module.finrank ℝ Ek : ℝ) K < ⊤ := hK.measure_lt_top
    rw [finrank_euclideanSpace_fin] at hfin
    exact (Measure.hausdorffMeasure_zero_or_top (by exact_mod_cast hkm : (k : ℝ) < m) K).resolve_right hfin.ne
  have hcov : ∀ x : K, ∃ U : Set Ek, IsOpen U ∧ (x : Ek) ∈ U ∧ ∃ C : ℝ≥0, LipschitzOnWith C f U := by
    intro ⟨x, hx⟩
    obtain ⟨V, hV_nhds, C, hC⟩ := hf x (hKD hx)
    obtain ⟨U, hUV, hU_open, hxU⟩ := mem_nhds_iff.mp hV_nhds
    exact ⟨U, hU_open, hxU, C, hC.mono hUV⟩
  choose U hU_open hxU C hC using hcov
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU_open (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have himg_sub : f '' K ⊆ ⋃ x ∈ S, f '' (K ∩ U x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxS, hyU⟩ := mem_iUnion₂.mp (hS hy)
    exact mem_iUnion₂.mpr ⟨x, hxS, y, ⟨hy, hyU⟩, rfl⟩
  refine le_antisymm ?_ bot_le
  calc Measure.hausdorffMeasure (m : ℝ) (f '' K)
      ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ x ∈ S, f '' (K ∩ U x)) := measure_mono himg_sub
    _ ≤ ∑ x ∈ S, Measure.hausdorffMeasure (m : ℝ) (f '' (K ∩ U x)) := measure_biUnion_finset_le S _
    _ = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (by
        calc Measure.hausdorffMeasure (m : ℝ) (f '' (K ∩ U x))
            ≤ (C x : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) (K ∩ U x) :=
              ((hC x).mono inter_subset_right).hausdorffMeasure_image_le (Nat.cast_nonneg m)
          _ ≤ (C x : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) K :=
              mul_le_mul_right (measure_mono inter_subset_left) _
          _ = 0 := by rw [hK_zero, mul_zero]) bot_le

end H3Global

section H3Main

open Manifold Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- A `C¹` map between normed spaces is locally Lipschitz. -/
lemma contDiffAt_locally_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ 1 f x) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ≥0, LipschitzOnWith C f U := by
  have hcont : ContinuousAt (fderiv ℝ f) x := hf.continuousAt_fderiv one_ne_zero
  obtain ⟨r₁, hr₁, hbd⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  obtain ⟨r₂, hr₂, hd⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let Kval : ℝ := ‖fderiv ℝ f x‖ + 1
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ⟨Kval, by positivity⟩, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hnorm_bd : ∀ y ∈ Metric.ball x r, ‖fderiv ℝ f y‖ ≤ Kval := by
    intro y hy
    have h1 : ‖fderiv ℝ f y - fderiv ℝ f x‖ < 1 := by
      rw [← dist_eq_norm]
      exact hbd (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    have h2 := norm_sub_norm_le (fderiv ℝ f y) (fderiv ℝ f x)
    linarith
  have hdiff : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ f y := fun y hy =>
    (show ContDiffAt ℝ 1 f y from hd (Metric.ball_subset_ball (min_le_right _ _) hy)).differentiableAt one_ne_zero
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_bd hb ha

/-- Unit-direction predicate for a minimizing geodesic starting at `p₀` with step scale `δ₀`. -/
def MinDir {m : ℕ} {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    (p₀ : M) (P₀ : ChartPkg m M p₀) (δ₀ : ℝ) (x : M) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ≠ p₀ ∧ gNorm P₀.G ((chartAt (EuclideanSpace ℝ (Fin m)) p₀) p₀) u = 1 ∧
    ∃ γ : ℝ → M, γ 0 = p₀ ∧ γ (dist p₀ x) = x ∧
      (∀ s ∈ Icc 0 (dist p₀ x), ∀ t ∈ Icc 0 (dist p₀ x), dist (γ s) (γ t) = |s - t|) ∧
      ∀ t ∈ Icc 0 (min δ₀ (dist p₀ x)),
        γ t = (chartAt (EuclideanSpace ℝ (Fin m)) p₀).symm
          (P₀.data.geod ((chartAt (EuclideanSpace ℝ (Fin m)) p₀) p₀, δ₀ • u) (projUI (t / δ₀)))

/-- Coordinate insertion map `Space (d) → Space (d + 1)` putting `sgn` at coordinate `i`. -/
def insertCoordCM (d : ℕ) (i : Fin (d + 1)) (sgn : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (i.insertNth sgn (fun j => y j))

lemma contDiff_insertCoordCM (d : ℕ) (i : Fin (d + 1)) (sgn : ℝ) :
    ContDiff ℝ 1 (insertCoordCM d i sgn) := by
  have hpi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) =>
      (i.insertNth sgn (fun j => y j) : Fin (d + 1) → ℝ)) := by
    rw [contDiff_pi]
    intro k
    refine i.succAboveCases ?_ ?_ k
    · simpa [Fin.insertNth_apply_same] using contDiff_const (c := sgn)
    · intro j
      have : (fun y : EuclideanSpace ℝ (Fin d) => (Fin.insertNth (α := fun _ => ℝ) i sgn (fun j' => y j') : Fin (d + 1) → ℝ) (i.succAbove j)) = (fun y => y j) := by funext y; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i sgn _ j
      rw [this]; exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.contDiff.comp hpi

/-- Cover the `G`-unit sphere inside a hyperplane `{v | ⟪G v, a⟫ = 0}` by `2(m-1)` smooth face maps
from the compact cube `[-1, 1]^{m-2}`. -/
lemma hyperplane_unit_sphere_covered {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hpos : ∀ v, v ≠ 0 → 0 < ⟪G v, v⟫)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    let E := EuclideanSpace ℝ (Fin m)
    let d := m - 2
    let K_cube : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| ≤ 1}
    IsCompact K_cube ∧
    ∃ face : Fin (d + 1) → Bool → EuclideanSpace ℝ (Fin d) → E,
      (∀ i b, ContDiff ℝ 1 (face i b)) ∧
      (∀ u : E, 0 < ⟪G u, u⟫ → √⟪G u, u⟫ = 1 → ⟪G a, u⟫ = 0 →
        ∃ i b, ∃ y ∈ K_cube, face i b y = u) := by
  intro E d K_cube
  have hK_compact : IsCompact K_cube := by
    have hclosed : IsClosed K_cube := by
      have : K_cube = ⋂ j : Fin d, {y : EuclideanSpace ℝ (Fin d) | |y j| ≤ 1} := by
        ext y; simp [K_cube]
      rw [this]
      exact isClosed_iInter fun j => isClosed_le ((EuclideanSpace.proj j).continuous.abs) continuous_const
    have hsub : K_cube ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (√(d : ℝ)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin d, ‖y j‖ ^ 2
          ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => by
            have := hy j; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (y j)]
        _ = (d : ℝ) := by simp
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hGa_ne : G a ≠ 0 := by
    intro h0; exact (hpos a ha).ne' (by rw [h0, inner_zero_left])
  let φ : E →ₗ[ℝ] ℝ := (innerSL ℝ (G a)).toLinearMap
  have hφ_surj : Function.Surjective φ := fun r =>
    ⟨(r / ⟪G a, G a⟫) • G a, by
      change ⟪G a, (r / ⟪G a, G a⟫) • G a⟫ = r
      rw [inner_smul_right, div_mul_cancel₀ _ (real_inner_self_pos.mpr hGa_ne).ne']⟩
  let H : Submodule ℝ E := LinearMap.ker φ
  have hfin_H : Module.finrank ℝ H = d + 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
    have hE : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
    have hd2 : d + 2 = m := by dsimp [d]; omega
    change Module.finrank ℝ (LinearMap.ker φ) = d + 1
    omega
  have hfin_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Module.finrank ℝ H := by
    rw [finrank_euclideanSpace_fin, hfin_H]
  let L_lin : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ] H := LinearEquiv.ofFinrankEq _ _ hfin_eq
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E :=
    (H.subtype.comp L_lin.toLinearMap).toContinuousLinearMap
  have hL_inj : Function.Injective L := Subtype.val_injective.comp L_lin.injective
  let face (i : Fin (d + 1)) (b : Bool) (y : EuclideanSpace ℝ (Fin d)) : E :=
    let w := L (insertCoordCM d i (if b then 1 else -1) y)
    (√⟪G w, w⟫)⁻¹ • w
  refine ⟨hK_compact, face, ?_, ?_⟩
  · intro i b
    rw [contDiff_iff_contDiffAt]
    have hw_cd : ContDiff ℝ 1 (fun y => L (insertCoordCM d i (if b then 1 else -1) y)) :=
      (L.contDiff.of_le (by norm_cast)).comp (contDiff_insertCoordCM d i _)
    have hw_ne : ∀ y, L (insertCoordCM d i (if b then 1 else -1) y) ≠ 0 := by
      intro y h0
      have hins : insertCoordCM d i (if b then 1 else -1) y = 0 := hL_inj (by simpa using h0)
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) hins
      simp [insertCoordCM, Fin.insertNth_apply_same] at hcoord
      cases b <;> norm_num at hcoord
    intro y
    have hpos_y : 0 < ⟪G (L (insertCoordCM d i (if b then 1 else -1) y)),
        L (insertCoordCM d i (if b then 1 else -1) y)⟫ := hpos _ (hw_ne y)
    have hinner_cd : ContDiffAt ℝ 1 (fun y' =>
        ⟪G (L (insertCoordCM d i (if b then 1 else -1) y')),
         L (insertCoordCM d i (if b then 1 else -1) y')⟫) y :=
      (((G.contDiff.of_le le_top).comp hw_cd).contDiffAt).inner ℝ hw_cd.contDiffAt
    have hsqrt_cd : ContDiffAt ℝ 1 (fun y' =>
        √⟪G (L (insertCoordCM d i (if b then 1 else -1) y')),
          L (insertCoordCM d i (if b then 1 else -1) y')⟫) y :=
      (Real.contDiffAt_sqrt hpos_y.ne').comp y hinner_cd
    exact (hsqrt_cd.inv (Real.sqrt_pos.mpr hpos_y).ne').smul hw_cd.contDiffAt
  · intro u _ hgn_u horth
    have huH : u ∈ H := horth
    let w : EuclideanSpace ℝ (Fin (d + 1)) := L_lin.symm ⟨u, huH⟩
    have hLw : L w = u := by change (L_lin (L_lin.symm ⟨u, huH⟩)).val = u; simp
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, map_zero] at hLw
      rw [← hLw, map_zero, inner_zero_left, Real.sqrt_zero] at hgn_u
      norm_num at hgn_u
    obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
      (fun k => |w k|) ⟨0, Finset.mem_univ 0⟩
    have hwi_pos : 0 < |w i| := by
      by_contra hle; push Not at hle
      apply hw_ne; ext k
      have hk := hi_max k (Finset.mem_univ k)
      exact abs_eq_zero.mp (le_antisymm (hk.trans hle) (abs_nonneg _))
    let b : Bool := decide (0 ≤ w i)
    let y : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => |w i|⁻¹ * w (i.succAbove j))
    refine ⟨i, b, y, ?_, ?_⟩
    · intro j
      change |(|w i|⁻¹ * w (i.succAbove j))| ≤ 1
      rw [abs_mul, abs_inv, abs_abs]
      exact (inv_mul_le_iff₀ hwi_pos).mpr (by simpa using hi_max (i.succAbove j) (Finset.mem_univ _))
    · have hins_eq : insertCoordCM d i (if b then 1 else -1) y = |w i|⁻¹ • w := by
        ext k
        refine i.succAboveCases ?_ ?_ k
        · change (Fin.insertNth (α := fun _ => ℝ) i (if b then 1 else -1) (fun j => |w i|⁻¹ * w (i.succAbove j))) i = |w i|⁻¹ * w i
          rw [Fin.insertNth_apply_same]
          by_cases h0 : 0 ≤ w i
          · simp [b, h0, abs_of_nonneg h0, inv_mul_cancel₀ (by linarith [abs_of_nonneg h0] : w i ≠ 0)]
          · push Not at h0
            simp [b, not_le_of_gt h0, abs_of_neg h0, inv_mul_cancel₀ h0.ne]
        · intro j
          change (Fin.insertNth (α := fun _ => ℝ) i (if b then 1 else -1) (fun j' => |w i|⁻¹ * w (i.succAbove j'))) (i.succAbove j) =
            |w i|⁻¹ * w (i.succAbove j)
          rw [Fin.insertNth_apply_succAbove]
      change (√⟪G (L (insertCoordCM d i (if b then 1 else -1) y)),
        L (insertCoordCM d i (if b then 1 else -1) y)⟫)⁻¹ •
        L (insertCoordCM d i (if b then 1 else -1) y) = u
      rw [hins_eq, map_smul, hLw, map_smul, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have hsq : |w i|⁻¹ * (|w i|⁻¹ * ⟪G u, u⟫) = (|w i|⁻¹) ^ 2 * ⟪G u, u⟫ := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hgn_u, mul_one,
        inv_inv, smul_smul, mul_inv_cancel₀ hwi_pos.ne', one_smul]

def flowFnAux {N : ℕ} {E : Type*} (step : Fin N → E × E → E × E)
    (trans : Fin N → Fin N → E × E → E × E) : Fin N → List (Fin N) → E × E → Fin N × E × E
  | i, [], pv => (i, pv)
  | i, j :: rest, pv => flowFnAux step trans j rest (trans i j (step i pv))

def flowDomAux {N : ℕ} {E : Type*} (step : Fin N → E × E → E × E)
    (trans : Fin N → Fin N → E × E → E × E)
    (okStep : Fin N → E × E → Prop)
    (okTrans : Fin N → Fin N → E × E → Prop) : Fin N → List (Fin N) → E × E → Prop
  | _, [], _ => True
  | i, j :: rest, pv =>
    okStep i pv ∧ okTrans i j (step i pv) ∧
      flowDomAux step trans okStep okTrans j rest (trans i j (step i pv))

set_option maxHeartbeats 800000 in
/-- For a finite cover of compact `M` by chart packages `P i`, every codimension-1 family of
unit-speed minimizing geodesics leaving `p₀` orthogonal to `G₀(a)` (`a ≠ 0`) has zero `m`-Hausdorff measure. -/
lemma null_minDir_hyperplane {m : ℕ} (hm : 2 ≤ m) {M : Type} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      (EuclideanSpace ℝ (Fin m)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (p₀ : M) (P₀ : ChartPkg m M p₀) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀_W : ∀ y : M, dist p₀ y ≤ δ₀ → y ∈ P₀.W)
    (hδ₀_ε : δ₀ < P₀.data.ε / 2)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    Measure.hausdorffMeasure (m : ℝ)
      {x : M | ∃ u : EuclideanSpace ℝ (Fin m),
        MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G ((chartAt (EuclideanSpace ℝ (Fin m)) p₀) p₀) a, u⟫ = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let e₀ := chartAt E p₀
  let x₀ := e₀ p₀
  let pkg (z : M) : ChartPkg m M z := (exists_chartPkg m M z).some
  obtain ⟨S_cov, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (pkg z).W)
    (fun z => (pkg z).hW_open) (fun z _ => mem_iUnion.mpr ⟨z, (pkg z).hz_W⟩)
  let N_cov : ℕ := S_cov.card
  have hN_pos : 0 < N_cov := by
    have hne : S_cov.Nonempty := by
      obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hS_cov (mem_univ p₀))
      exact ⟨z, hz⟩
    exact hne.card_pos
  let z_cov : Fin N_cov → M := fun i => (S_cov.equivFin.symm i).val
  let P (i : Fin N_cov) : ChartPkg m M (z_cov i) := pkg (z_cov i)
  let eC (i : Fin N_cov) := chartAt E (z_cov i)
  have hcov_W : (Set.univ : Set M) ⊆ ⋃ i : Fin N_cov, (P i).W := by
    intro y hy
    obtain ⟨z, hz, hyW⟩ := mem_iUnion₂.mp (hS_cov hy)
    refine mem_iUnion.mpr ⟨S_cov.equivFin ⟨z, hz⟩, ?_⟩
    change y ∈ (pkg (S_cov.equivFin.symm (S_cov.equivFin ⟨z, hz⟩)).val).W
    rw [Equiv.symm_apply_apply]; exact hyW
  obtain ⟨r_leb, hr_leb, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : Fin N_cov => (P i).hW_open) hcov_W
  have hfin_ne : (Finset.univ : Finset (Fin N_cov)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let ε_min : ℝ := (Finset.univ.inf' hfin_ne (fun i => (P i).data.ε))
  have hε_min : 0 < ε_min := (Finset.lt_inf'_iff hfin_ne).mpr fun i _ => (P i).data.hε
  let h : ℝ := min (r_leb / 4) (min (ε_min / 4) (min (P₀.data.ε / 4) (δ₀ / 2)))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith [P₀.data.hε]) (by positivity)))
  have hh_leb : 2 * h < r_leb := by linarith [min_le_left (r_leb / 4) (min (ε_min / 4) (min (P₀.data.ε / 4) (δ₀ / 2)))]
  have hh_ε : ∀ i : Fin N_cov, h < (P i).data.ε / 2 := fun i => by
    have h1 : h ≤ ε_min / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε_min ≤ (P i).data.ε := Finset.inf'_le (fun j => (P j).data.ε) (Finset.mem_univ i)
    linarith [(P i).data.hε]
  have hh_δ0 : h < δ₀ := by
    have : h ≤ δ₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hh_ε0 : h < P₀.data.ε / 2 := by
    have : h ≤ P₀.data.ε / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [P₀.data.hε]
  let K_steps : ℕ := ⌈Metric.diam (Set.univ : Set M) / h⌉₊ + 1
  let stepP (z : M) (Pz : ChartPkg m M z) (pv : E × E) : E × E :=
    (Pz.data.expMap (pv.1, h • pv.2), h⁻¹ • Pz.data.vel (pv.1, h • pv.2) 1)
  let transP (z₁ z₂ : M) (pv : E × E) : E × E :=
    (chartAt E z₂ ((chartAt E z₁).symm pv.1),
     fderiv ℝ (chartAt E z₂ ∘ (chartAt E z₁).symm) pv.1 pv.2)
  have hstepP_cd : ∀ {z : M} (Pz : ChartPkg m M z) {pv : E × E},
      pv.1 ∈ Metric.ball (chartAt E z z) Pz.data.r →
      h • pv.2 ∈ Metric.ball (0 : E) Pz.data.δ →
      ContDiffAt ℝ 1 (stepP z Pz) pv := by
    intro z Pz pv hp hv
    have hpδ := Metric.ball_subset_ball Pz.data.hr_le_δ hp
    have hsm : ContDiffAt ℝ 1 (fun q : E × E => (q.1, h • q.2)) pv :=
      contDiffAt_fst.prodMk (contDiffAt_snd.const_smul h)
    have hexp : ContDiffAt ℝ 1 (fun q : E × E => Pz.data.expMap (q.1, h • q.2)) pv :=
      (Pz.data.hexp_c1_joint pv.1 hpδ (h • pv.2) hv).comp pv hsm
    have hvel1 : ContDiffAt ℝ 1 (fun q : E × E => Pz.data.vel q 1) (pv.1, h • pv.2) :=
      ((evalCM (E := E) (1 : UI)).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp
        (f := Pz.data.vel) (pv.1, h • pv.2) (Pz.data.hvel_c1_joint pv.1 hpδ (h • pv.2) hv)
    have hvel : ContDiffAt ℝ 1 (fun q : E × E => Pz.data.vel (q.1, h • q.2) 1) pv :=
      ContDiffAt.comp (g := fun q : E × E => Pz.data.vel q 1) (f := fun q : E × E => (q.1, h • q.2)) pv hvel1 hsm
    exact hexp.prodMk (hvel.const_smul h⁻¹)
  have htransP_cd : ∀ {z₁ z₂ : M} {pv : E × E},
      pv.1 ∈ (chartAt E z₁).target →
      (chartAt E z₁).symm pv.1 ∈ (chartAt E z₂).source →
      ContDiffAt ℝ 1 (transP z₁ z₂) pv := by
    intro z₁ z₂ pv h1 h2
    have htr : ContDiffAt ℝ 2 (chartAt E z₂ ∘ (chartAt E z₁).symm) pv.1 := by
      have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E z₂ ∘ (chartAt E z₁).symm) pv.1 :=
        (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) h2).comp pv.1
          ((contMDiffOn_extChartAt_symm z₁).contMDiffAt
            (by simpa [extChartAt_target] using (chartAt E z₁).open_target.mem_nhds h1))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hc1 : ContDiffAt ℝ 1 (fun q : E × E => chartAt E z₂ ((chartAt E z₁).symm q.1)) pv :=
      (htr.of_le (by norm_num)).comp pv contDiffAt_fst
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ (chartAt E z₂ ∘ (chartAt E z₁).symm)) pv.1 :=
      htr.fderiv_right (by norm_num)
    have hc2 : ContDiffAt ℝ 1 (fun q : E × E => fderiv ℝ (chartAt E z₂ ∘ (chartAt E z₁).symm) q.1 q.2) pv :=
      (hfd_c1.comp pv contDiffAt_fst).clm_apply contDiffAt_snd
    exact hc1.prodMk hc2
  let stepF (i : Fin N_cov) : E × E → E × E := stepP (z_cov i) (P i)
  let transF (i j : Fin N_cov) : E × E → E × E := transP (z_cov i) (z_cov j)
  let okStepF (i : Fin N_cov) (pv : E × E) : Prop :=
    pv.1 ∈ Metric.ball (eC i (z_cov i)) (P i).data.r ∧ h • pv.2 ∈ Metric.ball (0 : E) (P i).data.δ
  let okTransF (i j : Fin N_cov) (pv : E × E) : Prop :=
    pv.1 ∈ (eC i).target ∧ (eC i).symm pv.1 ∈ (eC j).source
  let flowFn := flowFnAux stepF transF
  let flowDom := flowDomAux stepF transF okStepF okTransF
  have hflow_open : ∀ (i : Fin N_cov) (seq : List (Fin N_cov)), IsOpen {pv | flowDom i seq pv} := by
    intro i seq
    induction seq generalizing i with
    | nil => exact isOpen_univ
    | cons j rest ih =>
      refine isOpen_iff_mem_nhds.mpr fun pv hpv => ?_
      change okStepF i pv ∧ okTransF i j (stepF i pv) ∧ flowDom j rest (transF i j (stepF i pv)) at hpv
      have hst_c : ContinuousAt (stepF i) pv := (hstepP_cd (P i) hpv.1.1 hpv.1.2).continuousAt
      have hst1_c : ContinuousAt (fun q => (stepF i q).1) pv :=
        ContinuousAt.comp (g := Prod.fst) (f := stepF i) continuousAt_fst hst_c
      have hsym_c : ContinuousAt (fun q => (eC i).symm (stepF i q).1) pv :=
        ContinuousAt.comp (g := (eC i).symm) (f := fun q => (stepF i q).1)
          ((eC i).continuousOn_symm.continuousAt ((eC i).open_target.mem_nhds hpv.2.1.1)) hst1_c
      have htr_c : ContinuousAt (fun q => transF i j (stepF i q)) pv :=
        ContinuousAt.comp (g := transF i j) (f := stepF i)
          (htransP_cd hpv.2.1.1 hpv.2.1.2).continuousAt hst_c
      have h1 : ∀ᶠ q in 𝓝 pv, q.1 ∈ Metric.ball (eC i (z_cov i)) (P i).data.r :=
        continuousAt_fst.eventually (Metric.isOpen_ball.mem_nhds hpv.1.1)
      have h2 : ∀ᶠ q in 𝓝 pv, h • q.2 ∈ Metric.ball (0 : E) (P i).data.δ :=
        (continuousAt_snd.const_smul h).eventually (Metric.isOpen_ball.mem_nhds hpv.1.2)
      have h3 : ∀ᶠ q in 𝓝 pv, (stepF i q).1 ∈ (eC i).target :=
        hst1_c.eventually ((eC i).open_target.mem_nhds hpv.2.1.1)
      have h4 : ∀ᶠ q in 𝓝 pv, (eC i).symm (stepF i q).1 ∈ (eC j).source :=
        hsym_c.eventually ((eC j).open_source.mem_nhds hpv.2.1.2)
      have h5 : ∀ᶠ q in 𝓝 pv, flowDom j rest (transF i j (stepF i q)) :=
        htr_c.eventually ((ih j).mem_nhds hpv.2.2)
      filter_upwards [h1, h2, h3, h4, h5] with q a1 a2 a3 a4 a5
      exact ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩
  have hflow_cd : ∀ (i : Fin N_cov) (seq : List (Fin N_cov)) (pv : E × E),
      flowDom i seq pv → ContDiffAt ℝ 1 (fun q => (flowFn i seq q).2) pv := by
    intro i seq
    induction seq generalizing i with
    | nil => intro pv _; exact contDiffAt_id
    | cons j rest ih =>
      intro pv hpv
      change okStepF i pv ∧ okTransF i j (stepF i pv) ∧ flowDom j rest (transF i j (stepF i pv)) at hpv
      have hst := hstepP_cd (P i) hpv.1.1 hpv.1.2
      have htr := (htransP_cd hpv.2.1.1 hpv.2.1.2).comp pv hst
      exact (ih j _ hpv.2.2).comp (f := fun q => transF i j (stepF i q)) pv htr
  have hflow_fst : ∀ (i : Fin N_cov) (seq : List (Fin N_cov)) (pv : E × E),
      (flowFn i seq pv).1 = seq.getLastD i := by
    intro i seq
    induction seq generalizing i with
    | nil => intro pv; rfl
    | cons j rest ih =>
      intro pv
      change (flowFn j rest (transF i j (stepF i pv))).1 = (j :: rest).getLastD i
      rw [ih j]; cases rest <;> rfl
  have hx₀Ω : x₀ ∈ e₀.target := e₀.map_source (mem_chart_source E p₀)
  obtain ⟨hK_compact, face, hface_cd, hface_cov⟩ :=
    hyperplane_unit_sphere_covered hm (P₀.hG_pos x₀ hx₀Ω) ha
  let d := m - 2
  let K_cube : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ j : Fin d, |y j| ≤ 1}
  let K_prod : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {z | (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc) ∈ K_cube ∧
         z (Fin.last d) ∈ Icc 0 h}
  have hsplit_c : Continuous (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc), z (Fin.last d))) := by
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin (d + 1)) => (fun j : Fin d => z j.castSucc)) :=
      continuous_pi fun j => (EuclideanSpace.proj j.castSucc).continuous
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1).prodMk
      (EuclideanSpace.proj (Fin.last d)).continuous
  have hK_prod_compact : IsCompact K_prod := by
    have hclosed : IsClosed K_prod :=
      (hK_compact.isClosed.preimage (continuous_fst.comp hsplit_c)).inter
        (isClosed_Icc.preimage (continuous_snd.comp hsplit_c))
    have hsub : K_prod ⊆ Metric.closedBall 0 (√((d : ℝ) + h ^ 2)) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ j : Fin d, ‖z j.castSucc‖ ^ 2 ≤ (d : ℝ) :=
        calc ∑ j : Fin d, ‖z j.castSucc‖ ^ 2
            ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => by
              have hj : |z j.castSucc| ≤ 1 := hz.1 j; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (z j.castSucc)]
          _ = (d : ℝ) := by simp
      have h2 : ‖z (Fin.last d)‖ ^ 2 ≤ h ^ 2 := by
        have h0 : 0 ≤ z (Fin.last d) := hz.2.1; have h1 : z (Fin.last d) ≤ h := hz.2.2
        rw [Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
      linarith
    exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  have hd_lt : d + 1 < m := by omega
  have hpiece_zero : ∀ (i₀ : Fin N_cov) (seq : List (Fin N_cov)) (i : Fin (d + 1)) (b : Bool),
      let j_last := seq.getLastD i₀
      let param (z : EuclideanSpace ℝ (Fin (d + 1))) : E × ℝ :=
        (face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)), z (Fin.last d))
      let dom (z : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
        let u := (param z).1
        let s := (param z).2
        (x₀, u).1 ∈ Metric.ball x₀ P₀.data.r ∧
        h • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
        (stepP p₀ P₀ (x₀, u)).1 ∈ e₀.target ∧
        e₀.symm (stepP p₀ P₀ (x₀, u)).1 ∈ (eC i₀).source ∧
        flowDom i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u))) ∧
        let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u)))).2
        pv_end.1 ∈ Metric.ball (eC j_last (z_cov j_last)) (P j_last).data.r ∧
        s • pv_end.2 ∈ Metric.ball (0 : E) (P j_last).data.δ ∧
        (P j_last).data.expMap (pv_end.1, s • pv_end.2) ∈ (eC j_last) '' (P j_last).W
      let f_map (z : EuclideanSpace ℝ (Fin (d + 1))) : M :=
        let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z).1)))).2
        (eC j_last).symm ((P j_last).data.expMap (pv_end.1, (param z).2 • pv_end.2))
      Measure.hausdorffMeasure (m : ℝ) (f_map '' {z ∈ K_prod | dom z}) = 0 := by
    intro i₀ seq i b j_last param dom f_map
    have hparam_cd : ContDiff ℝ 1 param := by
      have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
          (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) := by
        refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
        rw [contDiff_pi]; intro j
        exact (EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
      exact ((hface_cd i b).comp h1).prodMk ((EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top))
    have hW_img_open : IsOpen ((eC j_last) '' (P j_last).W) := by
      have hEq : (eC j_last) '' (P j_last).W = (eC j_last).target ∩ (eC j_last).symm ⁻¹' (P j_last).W := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨(eC j_last).map_source ((P j_last).hW_sub_U hy).1, by change (eC j_last).symm ((eC j_last) y) ∈ (P j_last).W; rwa [(eC j_last).left_inv ((P j_last).hW_sub_U hy).1]⟩
        · rintro ⟨hx, hy⟩; exact ⟨(eC j_last).symm x, hy, (eC j_last).right_inv hx⟩
      rw [hEq]
      exact (eC j_last).continuousOn_symm.isOpen_inter_preimage (eC j_last).open_target (P j_last).hW_open
    have hdom_open : IsOpen {z | dom z} := by
      refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
      have hp_c : ContinuousAt param z := hparam_cd.continuous.continuousAt
      have huc : ContinuousAt (fun z' => (x₀, (param z').1)) z :=
        continuousAt_const.prodMk (continuousAt_fst.comp hp_c)
      have hsc : ContinuousAt (fun z' => (param z').2) z := continuousAt_snd.comp hp_c
      have hst_c : ContinuousAt (fun z' => stepP p₀ P₀ (x₀, (param z').1)) z :=
        (hstepP_cd P₀ hz.1 hz.2.1).continuousAt.comp (f := fun z' => (x₀, (param z').1)) huc
      have htr_c : ContinuousAt (fun z' => transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1))) z :=
        (htransP_cd hz.2.2.1 hz.2.2.2.1).continuousAt.comp (f := fun z' => stepP p₀ P₀ (x₀, (param z').1)) hst_c
      have hfl_c : ContinuousAt (fun z' => (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2) z :=
        (hflow_cd i₀ seq _ hz.2.2.2.2.1).continuousAt.comp (f := fun z' => transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1))) htr_c
      have hsm_c : ContinuousAt (fun z' =>
          ((flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.1,
           (param z').2 • (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.2)) z :=
        (continuousAt_fst.comp hfl_c).prodMk (hsc.smul (continuousAt_snd.comp hfl_c))
      have hexp_c : ContinuousAt (fun z' =>
          (P j_last).data.expMap
            ((flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.1,
             (param z').2 • (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2.2)) z :=
        ContinuousAt.comp (g := (P j_last).data.expMap)
          ((P j_last).data.hexp_c1_joint _
            (Metric.ball_subset_ball (P j_last).data.hr_le_δ hz.2.2.2.2.2.1) _ hz.2.2.2.2.2.2.1).continuousAt hsm_c
      have hhu_c : ContinuousAt (fun z' => h • (param z').1) z :=
        (continuousAt_const (y := h)).smul (continuousAt_fst.comp hp_c)
      have ha1 := (continuousAt_fst.comp huc).eventually (Metric.isOpen_ball.mem_nhds hz.1)
      have ha2 := hhu_c.eventually (Metric.isOpen_ball.mem_nhds hz.2.1)
      have ha3 := (continuousAt_fst.comp hst_c).eventually (e₀.open_target.mem_nhds hz.2.2.1)
      have ha4 := ((e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hz.2.2.1)).comp
        (f := fun z' => (stepP p₀ P₀ (x₀, (param z').1)).1) (continuousAt_fst.comp hst_c)).eventually
        ((eC i₀).open_source.mem_nhds hz.2.2.2.1)
      have ha5 := htr_c.eventually ((hflow_open i₀ seq).mem_nhds hz.2.2.2.2.1)
      have ha6 := (continuousAt_fst.comp hfl_c).eventually (Metric.isOpen_ball.mem_nhds hz.2.2.2.2.2.1)
      have ha7 := (hsc.smul (continuousAt_snd.comp hfl_c)).eventually (Metric.isOpen_ball.mem_nhds hz.2.2.2.2.2.2.1)
      have ha8 := hexp_c.eventually (hW_img_open.mem_nhds hz.2.2.2.2.2.2.2)
      filter_upwards [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8] with z' a1 a2 a3 a4 a5 a6 a7 a8
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    have hf_lip : ∀ z ∈ {z | dom z}, ∃ U ∈ 𝓝 z, ∃ C : ℝ≥0, LipschitzOnWith C f_map U := by
      intro z hz
      have huc : ContDiffAt ℝ 1 (fun z' => (x₀, (param z').1)) z :=
        contDiffAt_const.prodMk (contDiffAt_fst.comp z hparam_cd.contDiffAt)
      have hsc : ContDiffAt ℝ 1 (fun z' => (param z').2) z := contDiffAt_snd.comp z hparam_cd.contDiffAt
      have hst := (hstepP_cd P₀ hz.1 hz.2.1).comp z huc
      have htr := (htransP_cd hz.2.2.1 hz.2.2.2.1).comp z hst
      have hfl := (hflow_cd i₀ seq _ hz.2.2.2.2.1).comp z htr
      let g_euc (z' : EuclideanSpace ℝ (Fin (d + 1))) : E :=
        let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z').1)))).2
        (P j_last).data.expMap (pv_end.1, (param z').2 • pv_end.2)
      have hg_cd : ContDiffAt ℝ 1 g_euc z :=
        ((P j_last).data.hexp_c1_joint _
          (Metric.ball_subset_ball (P j_last).data.hr_le_δ hz.2.2.2.2.2.1) _ hz.2.2.2.2.2.2.1).comp z
          ((contDiffAt_fst.comp z hfl).prodMk (hsc.smul (contDiffAt_snd.comp z hfl)))
      obtain ⟨U₁, hU₁, C₁, hC₁⟩ := contDiffAt_locally_lipschitz hg_cd
      have hU₂ : g_euc ⁻¹' ((eC j_last) '' (P j_last).W) ∈ 𝓝 z :=
        hg_cd.continuousAt.preimage_mem_nhds (hW_img_open.mem_nhds hz.2.2.2.2.2.2.2)
      refine ⟨U₁ ∩ g_euc ⁻¹' ((eC j_last) '' (P j_last).W), inter_mem hU₁ hU₂,
        (P j_last).C_lip * C₁, ?_⟩
      exact (P j_last).hlip_symm.comp (hC₁.mono inter_subset_left) inter_subset_right
    let D : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z | dom z}
    let K_n (n : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
      K_prod ∩ {z | (1 / (n + 1 : ℝ)) ≤ Metric.infDist z Dᶜ}
    have hK_n_sub : ∀ n, K_n n ⊆ D := by
      intro n z hz
      by_contra hnot
      have h0 : Metric.infDist z Dᶜ = 0 := Metric.infDist_zero_of_mem hnot
      have : (1 / (n + 1 : ℝ)) ≤ 0 := h0 ▸ hz.2
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hK_n_compact : ∀ n, IsCompact (K_n n) := fun n =>
      hK_prod_compact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Dᶜ))
    by_cases hne : Dᶜ.Nonempty
    · have hcov_n' : {z ∈ K_prod | dom z} ⊆ ⋃ n : ℕ, K_n n := by
        intro z ⟨hzK, hzD⟩
        have hpos : 0 < Metric.infDist z Dᶜ :=
          (hdom_open.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hzD)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact mem_iUnion.mpr ⟨n, hzK, hn.le⟩
      refine le_antisymm ?_ bot_le
      calc Measure.hausdorffMeasure (m : ℝ) (f_map '' {z ∈ K_prod | dom z})
          ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ n : ℕ, f_map '' K_n n) :=
            measure_mono (by rw [← image_iUnion]; exact image_mono hcov_n')
        _ ≤ ∑' n : ℕ, Measure.hausdorffMeasure (m : ℝ) (f_map '' K_n n) := measure_iUnion_le _
        _ = 0 := by simp [fun n => hausdorffMeasure_image_eq_zero_of_lt hd_lt hdom_open (hK_n_compact n) (hK_n_sub n) hf_lip]
    · rw [not_nonempty_iff_eq_empty] at hne
      have hsub : {z ∈ K_prod | dom z} ⊆ K_prod := fun z hz => hz.1
      have hKD : K_prod ⊆ D := fun z _ => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hne) z hnot
      exact le_antisymm ((measure_mono (image_mono hsub)).trans_eq
        (hausdorffMeasure_image_eq_zero_of_lt hd_lt hdom_open hK_prod_compact hKD hf_lip)) bot_le
  have hbase_zero : Measure.hausdorffMeasure (m : ℝ)
      {x : M | dist p₀ x ≤ h ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} = 0 := by
    let g_base (i : Fin (d + 1)) (b : Bool) (z : EuclideanSpace ℝ (Fin (d + 1))) : M :=
      e₀.symm (P₀.data.expMap (x₀, z (Fin.last d) •
        face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))))
    have hcov_base : {x : M | dist p₀ x ≤ h ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ⊆
        ⋃ (i : Fin (d + 1)) (b : Bool), g_base i b '' {z ∈ K_prod |
          let u := face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))
          z (Fin.last d) • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
          P₀.data.expMap (x₀, z (Fin.last d) • u) ∈ e₀ '' P₀.W} := by
      rintro x ⟨hdx, u, hmd, horth⟩
      have hu_pos : 0 < ⟪P₀.G x₀ u, u⟫ := by
        by_contra hle; push Not at hle
        have : gNorm P₀.G x₀ u = 0 := by unfold gNorm; exact Real.sqrt_eq_zero_of_nonpos hle
        linarith [hmd.2.1]
      have hu_sq : ⟪P₀.G x₀ u, u⟫ = 1 := by
        have := gNorm_sq hu_pos.le; rw [hmd.2.1] at this; linarith
      obtain ⟨i, b, y, hyK, hface_eq⟩ := hface_cov u hu_pos hmd.2.1 horth
      let z : EuclideanSpace ℝ (Fin (d + 1)) :=
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun j => y j) (dist p₀ x))
      have hzK : z ∈ K_prod :=
        ⟨fun j => by
          have : ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => z k.castSucc)) j = y j := by
            simp [z, Fin.snoc_castSucc]
          rw [this]; exact hyK j,
         by rw [show z (Fin.last d) = dist p₀ x by simp [z, Fin.snoc_last]]; exact ⟨dist_nonneg, hdx⟩⟩
      have hzu : face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) = u := by
        simpa [z, Fin.snoc_castSucc] using hface_eq
      have hzs : z (Fin.last d) = dist p₀ x := by simp [z, Fin.snoc_last]
      have hδ0u_δ : δ₀ • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hδ₀_ε, P₀.data.hε])
      have hdu_δ : dist p₀ x • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hdx, hh_δ0, hδ₀_ε, P₀.data.hε, dist_nonneg (x := p₀) (y := x)])
      have hlam : dist p₀ x / δ₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg dist_nonneg hδ₀.le, (div_le_one hδ₀).mpr (hdx.trans hh_δ0.le)⟩
      have hexp_eq : P₀.data.expMap (x₀, dist p₀ x • u) =
          P₀.data.geod (x₀, δ₀ • u) (projUI (dist p₀ x / δ₀)) := by
        have hsm : dist p₀ x • u = (dist p₀ x / δ₀) • (δ₀ • u) := by
          rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne']
        rw [hsm, P₀.data.hexp_eq, P₀.data.hscale x₀ (Metric.mem_ball_self P₀.data.hr |> Metric.ball_subset_ball P₀.data.hr_le_δ)
          (δ₀ • u) hδ0u_δ (dist p₀ x / δ₀) hlam 1]
        congr 1; exact Subtype.ext (by simp [projUI_of_mem hlam])
      obtain ⟨γ, _, hγ1, _, hγ_init⟩ := hmd.2.2
      have hgx : e₀.symm (P₀.data.expMap (x₀, dist p₀ x • u)) = x := by
        rw [hexp_eq]
        have := hγ_init (dist p₀ x) ⟨dist_nonneg, le_min (hdx.trans hh_δ0.le) le_rfl⟩
        rw [hγ1] at this; exact this.symm
      have hxW : x ∈ P₀.W := hδ₀_W x (hdx.trans hh_δ0.le)
      have hexp_W : P₀.data.expMap (x₀, dist p₀ x • u) ∈ e₀ '' P₀.W := by
        have hmemΩ : P₀.data.expMap (x₀, dist p₀ x • u) ∈ e₀.target := by
          rw [P₀.data.hexp_eq]
          exact P₀.data.hgeod_mem x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
            (dist p₀ x • u) hdu_δ 1
        refine ⟨x, hxW, ?_⟩
        calc e₀ x
            = e₀ (e₀.symm (P₀.data.expMap (x₀, dist p₀ x • u))) := by rw [hgx]
          _ = P₀.data.expMap (x₀, dist p₀ x • u) := e₀.right_inv hmemΩ
      exact mem_iUnion₂.mpr ⟨i, b, z, ⟨hzK, by dsimp only; rw [hzu, hzs]; exact hdu_δ,
        by dsimp only; rw [hzu, hzs]; exact hexp_W⟩, by dsimp only [g_base]; rw [hzu, hzs]; exact hgx⟩
    have hbase_piece_zero : ∀ (i : Fin (d + 1)) (b : Bool),
        Measure.hausdorffMeasure (m : ℝ) (g_base i b '' {z ∈ K_prod |
          let u := face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))
          z (Fin.last d) • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
          P₀.data.expMap (x₀, z (Fin.last d) • u) ∈ e₀ '' P₀.W}) = 0 := by
      intro i b
      let D : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
        {z | let u := face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))
             z (Fin.last d) • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
             P₀.data.expMap (x₀, z (Fin.last d) • u) ∈ e₀ '' P₀.W}
      have harg_cd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
          z (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc))) := by
        have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (d + 1)) =>
            (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) := by
          refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp ?_
          rw [contDiff_pi]; intro j; exact (EuclideanSpace.proj j.castSucc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((EuclideanSpace.proj (Fin.last d) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).smul ((hface_cd i b).comp h1)
      have hW_img_open : IsOpen (e₀ '' P₀.W) := by
        have hEq : e₀ '' P₀.W = e₀.target ∩ e₀.symm ⁻¹' P₀.W := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨e₀.map_source (P₀.hW_sub_U hw).1, by change e₀.symm (e₀ w) ∈ P₀.W; rwa [e₀.left_inv (P₀.hW_sub_U hw).1]⟩
          · rintro ⟨hy, hw⟩; exact ⟨e₀.symm y, hw, e₀.right_inv hy⟩
        rw [hEq]; exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target P₀.hW_open
      have hD_open : IsOpen D := isOpen_iff_mem_nhds.mpr fun z hz => by
        have hpair_c : ContinuousAt (fun z' => (x₀, z' (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z' j.castSucc)))) z :=
          continuousAt_const.prodMk harg_cd.continuous.continuousAt
        have hexp_c : ContinuousAt (fun z' => P₀.data.expMap (x₀, z' (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z' j.castSucc)))) z :=
          ContinuousAt.comp (g := P₀.data.expMap)
            (P₀.data.hexp_c1_joint x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) _ hz.1).continuousAt hpair_c
        filter_upwards [harg_cd.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hz.1),
          hexp_c.eventually (hW_img_open.mem_nhds hz.2)] with z' a1 a2
        exact ⟨a1, a2⟩
      have hlip_D : ∀ z ∈ D, ∃ U ∈ 𝓝 z, ∃ C : ℝ≥0, LipschitzOnWith C (g_base i b) U := by
        intro z hz
        have hg_cd : ContDiffAt ℝ 1 (fun z' => P₀.data.expMap (x₀,
            z' (Fin.last d) • face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z' j.castSucc)))) z :=
          (P₀.data.hexp_c1_joint x₀
            (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) _ hz.1).comp z
            (contDiffAt_const.prodMk harg_cd.contDiffAt)
        obtain ⟨U₁, hU₁, C₁, hC₁⟩ := contDiffAt_locally_lipschitz hg_cd
        have hU₂ := hg_cd.continuousAt.preimage_mem_nhds (hW_img_open.mem_nhds hz.2)
        exact ⟨U₁ ∩ _, inter_mem hU₁ hU₂, P₀.C_lip * C₁,
          P₀.hlip_symm.comp (hC₁.mono inter_subset_left) inter_subset_right⟩
      by_cases hne : Dᶜ.Nonempty
      · let Kn (n : ℕ) := K_prod ∩ {z | (1 / (n + 1 : ℝ)) ≤ Metric.infDist z Dᶜ}
        have hcov_n : K_prod ∩ D ⊆ ⋃ n : ℕ, Kn n := fun z ⟨hzK, hzD⟩ => by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt
            ((hD_open.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hzD))
          exact mem_iUnion.mpr ⟨n, hzK, hn.le⟩
        have hsub_n : ∀ n, Kn n ⊆ D := fun n z hz => by
          by_contra hnot
          have hmem_c : z ∈ Dᶜ := hnot
          have h0 := Metric.infDist_zero_of_mem hmem_c
          have hle : 1 / (n + 1 : ℝ) ≤ Metric.infDist z Dᶜ := hz.2
          rw [h0] at hle
          linarith [hle, show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        refine le_antisymm ?_ bot_le
        calc Measure.hausdorffMeasure (m : ℝ) (g_base i b '' (K_prod ∩ D))
            ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ n : ℕ, g_base i b '' Kn n) :=
              measure_mono (by rw [← image_iUnion]; exact image_mono hcov_n)
          _ ≤ ∑' n : ℕ, Measure.hausdorffMeasure (m : ℝ) (g_base i b '' Kn n) := measure_iUnion_le _
          _ = 0 := ENNReal.tsum_eq_zero.mpr fun n => hausdorffMeasure_image_eq_zero_of_lt hd_lt hD_open
              (hK_prod_compact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt Dᶜ)))
              (hsub_n n) hlip_D
      · rw [not_nonempty_iff_eq_empty] at hne
        have hKD : K_prod ⊆ D := fun z _ => by by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hne) z hnot
        exact le_antisymm ((measure_mono (image_mono inter_subset_left)).trans_eq
          (hausdorffMeasure_image_eq_zero_of_lt hd_lt hD_open hK_prod_compact hKD hlip_D)) bot_le
    refine le_antisymm ?_ bot_le
    calc Measure.hausdorffMeasure (m : ℝ) _
        ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ i : Fin (d + 1), ⋃ b : Bool, g_base i b '' _) := measure_mono hcov_base
      _ ≤ ∑' i : Fin (d + 1), Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, g_base i b '' _) := measure_iUnion_le _
      _ = 0 := by
          refine ENNReal.tsum_eq_zero.mpr fun i => le_antisymm ?_ bot_le
          calc Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, g_base i b '' _)
              ≤ ∑' b : Bool, Measure.hausdorffMeasure (m : ℝ) (g_base i b '' _) := measure_iUnion_le _
            _ = 0 := ENNReal.tsum_eq_zero.mpr fun b => hbase_piece_zero i b
  have hstep_match : ∀ {z₁ z₂ : M} (P₁ : ChartPkg m M z₁) (P₂ : ChartPkg m M z₂)
      {d t η : ℝ} {γ : ℝ → M},
      (∀ s₁ ∈ Icc 0 d, ∀ s₂ ∈ Icc 0 d, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
      0 ≤ t → t + h ≤ d → 0 < η → η ≤ h → t + h + η ≤ d →
      Metric.ball (γ t) r_leb ⊆ P₁.W → Metric.ball (γ (t + h)) r_leb ⊆ P₂.W →
      h < P₁.data.ε / 2 → h < P₂.data.ε / 2 →
      let e₁ := chartAt E z₁; let e₂ := chartAt E z₂
      let p₁ := e₁ (γ t); let v₁ := h⁻¹ • P₁.data.invMap p₁ (e₁ (γ (t + h)))
      let p₂ := e₂ (γ (t + h)); let v₂ := η⁻¹ • P₂.data.invMap p₂ (e₂ (γ (t + h + η)))
      p₁ ∈ Metric.ball (e₁ z₁) P₁.data.r ∧
      h • v₁ ∈ Metric.ball (0 : E) P₁.data.δ ∧
      (stepP z₁ P₁ (p₁, v₁)).1 = e₁ (γ (t + h)) ∧
      (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₁.target ∧
      e₁.symm (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₂.source ∧
      transP z₁ z₂ (stepP z₁ P₁ (p₁, v₁)) = (p₂, v₂) := by
    intro z₁ z₂ P₁ P₂ d t η γ hγ ht hth hη_pos hη_le hthη hB₁ hB₂ hε₁ hε₂ e₁ e₂ p₁ v₁ p₂ v₂
    have ht_m : t ∈ Icc 0 d := ⟨ht, by linarith⟩
    have hth_m : t + h ∈ Icc 0 d := ⟨by linarith, hth⟩
    have hthη_m : t + h + η ∈ Icc 0 d := ⟨by linarith, hthη⟩
    have hball_U₁ : ∀ r ∈ Icc t (t + h + η), γ r ∈ P₁.U := fun r hr =>
      P₁.hW_sub_U (hB₁ (by
        rw [Metric.mem_ball, dist_comm, hγ t ht_m r ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          abs_of_nonpos (by linarith [hr.1])]; linarith [hr.2]))
    have hball_U₂ : ∀ r ∈ Icc (t + h) (t + h + η), γ r ∈ P₂.U := fun r hr =>
      P₂.hW_sub_U (hB₂ (by
        rw [Metric.mem_ball, dist_comm, hγ (t + h) hth_m r ⟨by linarith [hr.1], by linarith [hr.2]⟩,
          abs_of_nonpos (by linarith [hr.1])]; linarith [hr.2]))
    have haU : γ t ∈ P₁.U := hball_U₁ t ⟨le_rfl, by linarith⟩
    have hbU : γ (t + h) ∈ P₁.U := hball_U₁ (t + h) ⟨by linarith, by linarith⟩
    have hcU : γ (t + h + η) ∈ P₁.U := hball_U₁ (t + h + η) ⟨by linarith, le_rfl⟩
    have hbU₂ : γ (t + h) ∈ P₂.U := hball_U₂ (t + h) ⟨le_rfl, by linarith⟩
    have hcU₂ : γ (t + h + η) ∈ P₂.U := hball_U₂ (t + h + η) ⟨by linarith, le_rfl⟩
    have hp₁δ : p₁ ∈ Metric.ball (e₁ z₁) P₁.data.δ := Metric.ball_subset_ball P₁.data.hr_le_δ haU.2
    have hhv₁ : h • v₁ = P₁.data.invMap p₁ (e₁ (γ (t + h))) := by
      simp [v₁, smul_smul, mul_inv_cancel₀ hh_pos.ne']
    have hhv₁_lt : ⟪P₁.G p₁ (h • v₁), h • v₁⟫ < P₁.data.ε ^ 2 := by
      rw [hhv₁]; exact P₁.data.hinv_lt p₁ haU.2 _ (P₁.data.hr_sub_V p₁ haU.2 _ hbU.2).1
    have hhv₁_δ : h • v₁ ∈ Metric.ball (0 : E) P₁.data.δ := P₁.data.hball_sub_δ p₁ haU.2 _ hhv₁_lt.le
    have hstep1 : (stepP z₁ P₁ (p₁, v₁)).1 = e₁ (γ (t + h)) := by
      change P₁.data.expMap (p₁, h • v₁) = e₁ (γ (t + h))
      rw [hhv₁]; exact P₁.data.hright_inv p₁ haU.2 _ (P₁.data.hr_sub_V p₁ haU.2 _ hbU.2).1
    have hstep1_t : (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₁.target := by rw [hstep1]; exact e₁.map_source hbU.1
    have hstep1_s : e₁.symm (stepP z₁ P₁ (p₁, v₁)).1 ∈ e₂.source := by
      rw [hstep1, e₁.left_inv hbU.1]; exact hbU₂.1
    refine ⟨haU.2, hhv₁_δ, hstep1, hstep1_t, hstep1_s, ?_⟩
    apply Prod.ext
    · change e₂ (e₁.symm (stepP z₁ P₁ (p₁, v₁)).1) = p₂
      rw [hstep1, e₁.left_inv hbU.1]
    · change fderiv ℝ (e₂ ∘ e₁.symm) (stepP z₁ P₁ (p₁, v₁)).1 (stepP z₁ P₁ (p₁, v₁)).2 = v₂
      rw [hstep1]
      have hdist_ac : dist (γ t) (γ (t + h + η)) = h + η := by
        rw [hγ t ht_m (t + h + η) hthη_m, abs_of_neg (by linarith)]; ring
      have hdist_bc : dist (γ (t + h)) (γ (t + h + η)) = η := by
        rw [hγ (t + h) hth_m (t + h + η) hthη_m, abs_of_neg (by linarith)]; ring
      have hdist_ab : dist (γ t) (γ (t + h)) = h := by
        rw [hγ t ht_m (t + h) hth_m, abs_of_neg (by linarith)]; ring
      have hac_ne : γ t ≠ γ (t + h + η) := fun he => by rw [he, dist_self] at hdist_ac; linarith
      have hbc_ne : γ (t + h) ≠ γ (t + h + η) := fun he => by rw [he, dist_self] at hdist_bc; linarith
      let w₁_full : E := P₁.data.invMap p₁ (e₁ (γ (t + h + η)))
      let w₂_full : E := P₂.data.invMap p₂ (e₂ (γ (t + h + η)))
      have hw₁_δ : w₁_full ∈ Metric.ball (0 : E) P₁.data.δ :=
        P₁.data.hball_sub_δ p₁ haU.2 _ (P₁.data.hinv_lt p₁ haU.2 _ (P₁.data.hr_sub_V p₁ haU.2 _ hcU.2).1).le
      have hw₂_δ : w₂_full ∈ Metric.ball (0 : E) P₂.data.δ :=
        P₂.data.hball_sub_δ p₂ hbU₂.2 _ (P₂.data.hinv_lt p₂ hbU₂.2 _ (P₂.data.hr_sub_V p₂ hbU₂.2 _ hcU₂.2).1).le
      have hγ₁_eq : ∀ s ∈ Icc 0 η,
          e₁ (γ (t + h + s)) = P₁.data.geod (p₁, w₁_full) (projUI ((h + s) / (h + η))) := by
        intro s hs
        have hrad := P₁.hunique_radial haU hcU hac_ne (γ := fun r => γ (t + r))
          (by simp) (by rw [hdist_ac]; ring_nf)
          (fun r₁ hr₁ r₂ hr₂ => by
            rw [hdist_ac] at hr₁ hr₂
            rw [hγ (t + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
              (t + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩]; ring_nf)
          (fun r hr => by rw [hdist_ac] at hr; exact hball_U₁ (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          (h + s) ⟨by linarith [hs.1], by rw [hdist_ac]; linarith [hs.2]⟩
        rw [hdist_ac] at hrad
        have hmem := hball_U₁ (t + h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have heq_t : γ (t + (h + s)) = γ (t + h + s) := by ring_nf
        rw [heq_t] at hrad
        rw [hrad, e₁.right_inv (by
          exact P₁.data.hgeod_mem p₁ hp₁δ w₁_full hw₁_δ _)]
      have hγ₂_eq : ∀ s ∈ Icc 0 η,
          e₂ (γ (t + h + s)) = P₂.data.geod (p₂, w₂_full) (projUI (s / η)) := by
        intro s hs
        have hrad := P₂.hunique_radial hbU₂ hcU₂ hbc_ne (γ := fun r => γ (t + h + r))
          (by simp) (by rw [hdist_bc])
          (fun r₁ hr₁ r₂ hr₂ => by
            rw [hdist_bc] at hr₁ hr₂
            rw [hγ (t + h + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
              (t + h + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩]; ring_nf)
          (fun r hr => by rw [hdist_bc] at hr; exact hball_U₂ (t + h + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          s ⟨hs.1, by rw [hdist_bc]; exact hs.2⟩
        rw [hdist_bc] at hrad
        rw [hrad, e₂.right_inv (P₂.data.hgeod_mem p₂ (Metric.ball_subset_ball P₂.data.hr_le_δ hbU₂.2) w₂_full hw₂_δ _)]
      have hd₁ : HasDerivWithinAt (fun s : ℝ => e₁ (γ (t + h + s)))
          ((h + η)⁻¹ • P₁.data.vel (p₁, w₁_full) (projUI (h / (h + η)))) (Icc 0 η) 0 := by
        have hdiv : HasDerivAt (fun s : ℝ => (h + s) / (h + η)) (h + η)⁻¹ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add h).div_const (h + η)
        have hint : HasDerivAt (intFun (P₁.data.vel (p₁, w₁_full)))
            (P₁.data.vel (p₁, w₁_full) (projUI (h / (h + η)))) ((h + 0) / (h + η)) := by
          simpa using hasDerivAt_intFun_real (P₁.data.vel (p₁, w₁_full)) (h / (h + η))
        have hsm := (hint.scomp 0 hdiv).const_add p₁
        have heq_on : EqOn (fun s : ℝ => e₁ (γ (t + h + s)))
            (fun s : ℝ => p₁ + intFun (P₁.data.vel (p₁, w₁_full)) ((h + s) / (h + η))) (Icc 0 η) := by
          intro s hs
          have hm : (h + s) / (h + η) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith [hs.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hs.2])⟩
          dsimp only; rw [hγ₁_eq s hs, P₁.data.hgeod_eq p₁ hp₁δ w₁_full hw₁_δ _, projUI_of_mem hm]; rfl
        exact hsm.hasDerivWithinAt.congr heq_on (heq_on (left_mem_Icc.mpr hη_pos.le))
      have hd₂ : HasDerivWithinAt (fun s : ℝ => e₂ (γ (t + h + s))) v₂ (Icc 0 η) 0 := by
        have hdiv : HasDerivAt (fun s : ℝ => s / η) η⁻¹ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).div_const η
        have hp₂δ := Metric.ball_subset_ball P₂.data.hr_le_δ hbU₂.2
        have hint : HasDerivAt (intFun (P₂.data.vel (p₂, w₂_full)))
            (P₂.data.vel (p₂, w₂_full) 0) (0 / η) := by
          rw [zero_div]; exact hasDerivAt_intFun (P₂.data.vel (p₂, w₂_full)) 0
        have hv0 : P₂.data.vel (p₂, w₂_full) 0 = w₂_full := by
          have := P₂.data.hvel_eq p₂ hp₂δ w₂_full hw₂_δ 0; simpa using this
        rw [hv0] at hint
        have hsm := (hint.scomp 0 hdiv).const_add p₂
        have heq_on : EqOn (fun s : ℝ => e₂ (γ (t + h + s)))
            (fun s : ℝ => p₂ + intFun (P₂.data.vel (p₂, w₂_full)) (s / η)) (Icc 0 η) := by
          intro s hs
          have hm : s / η ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hη_pos.le, (div_le_one hη_pos).mpr hs.2⟩
          dsimp only; rw [hγ₂_eq s hs, P₂.data.hgeod_eq p₂ hp₂δ w₂_full hw₂_δ _, projUI_of_mem hm]; rfl
        exact hsm.hasDerivWithinAt.congr heq_on (heq_on (left_mem_Icc.mpr hη_pos.le))
      have hw₁_eq : (h + η)⁻¹ • P₁.data.vel (p₁, w₁_full) (projUI (h / (h + η))) =
          (stepP z₁ P₁ (p₁, v₁)).2 := by
        have hhv₁_scale : h • v₁ = (h / (h + η)) • w₁_full := by
          have h1 := P₁.hunique_radial haU hcU hac_ne (γ := fun r => γ (t + r))
            (by simp) (by rw [hdist_ac]; ring_nf)
            (fun r₁ hr₁ r₂ hr₂ => by
              rw [hdist_ac] at hr₁ hr₂
              rw [hγ (t + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
                (t + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩]; ring_nf)
            (fun r hr => by rw [hdist_ac] at hr; exact hball_U₁ (t + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            h ⟨hh_pos.le, by rw [hdist_ac]; linarith⟩
          rw [hdist_ac] at h1
          have hlam : h / (h + η) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hh_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          have hexp_s : P₁.data.expMap (p₁, (h / (h + η)) • w₁_full) = e₁ (γ (t + h)) := by
            rw [P₁.data.hexp_eq, P₁.data.hscale p₁ hp₁δ w₁_full hw₁_δ (h / (h + η)) hlam 1]
            have hpeq : (⟨h / (h + η) * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (h / (h + η)) :=
              Subtype.ext (by simp [projUI_of_mem hlam])
            rw [hpeq, ← e₁.right_inv (P₁.data.hgeod_mem p₁ hp₁δ w₁_full hw₁_δ _), ← h1]
          have hsm_δ : (h / (h + η)) • w₁_full ∈ Metric.ball (0 : E) P₁.data.δ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam.1]
            have hw_lt : ‖w₁_full‖ < P₁.data.δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hw₁_δ
            exact (mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)).trans_lt (by simpa using hw_lt)
          rw [hhv₁, ← hexp_s, P₁.data.hleft_inv p₁ hp₁δ _ hsm_δ]
        have hlam : h / (h + η) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hh_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        change _ = h⁻¹ • P₁.data.vel (p₁, h • v₁) 1
        rw [hhv₁_scale, P₁.data.hvel_scale p₁ hp₁δ w₁_full hw₁_δ (h / (h + η)) hlam 1]
        have hpeq : (⟨h / (h + η) * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (h / (h + η)) :=
          Subtype.ext (by simp [projUI_of_mem hlam])
        rw [hpeq, smul_smul]; congr 1; field_simp [hh_pos.ne', (show h + η ≠ 0 by linarith)]
      rw [hw₁_eq] at hd₁
      have htr_d : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ (γ (t + h))) := by
        have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (e₂ ∘ e₁.symm) (e₁ (γ (t + h))) :=
          (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := z₂) (x' := e₁.symm (e₁ (γ (t + h))))
            (by rw [e₁.left_inv hbU.1]; exact hbU₂.1)).comp (e₁ (γ (t + h)))
            ((contMDiffOn_extChartAt_symm z₁).contMDiffAt
              (by simpa [extChartAt_target] using e₁.open_target.mem_nhds (e₁.map_source hbU.1)))
        exact ((contMDiffAt_iff_contDiffAt.mp hmd).of_le
          (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiableAt one_ne_zero
      have hchain : HasDerivWithinAt (fun s : ℝ => (e₂ ∘ e₁.symm) (e₁ (γ (t + h + s))))
          (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (γ (t + h))) (stepP z₁ P₁ (p₁, v₁)).2) (Icc 0 η) 0 := by
        have htr_fd : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (γ (t + h)))) (e₁ (γ (t + h + 0))) := by
          rw [add_zero]; exact htr_d.hasFDerivAt
        exact htr_fd.comp_hasDerivWithinAt 0 hd₁
      have heq_c : EqOn (fun s : ℝ => (e₂ ∘ e₁.symm) (e₁ (γ (t + h + s))))
          (fun s : ℝ => e₂ (γ (t + h + s))) (Icc 0 η) := fun s hs => by
        simp [e₁.left_inv (hball_U₁ (t + h + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).1]
      have h1 := (hchain.congr heq_c.symm (heq_c.symm (left_mem_Icc.mpr hη_pos.le))).derivWithin
        (uniqueDiffOn_Icc hη_pos 0 (left_mem_Icc.mpr hη_pos.le))
      have h2 := hd₂.derivWithin (uniqueDiffOn_Icc hη_pos 0 (left_mem_Icc.mpr hη_pos.le))
      exact h1.symm.trans h2
  have hflow_ind : ∀ (k : ℕ) (i : Fin N_cov) {d t : ℝ} {γ : ℝ → M},
      (∀ s₁ ∈ Icc 0 d, ∀ s₂ ∈ Icc 0 d, dist (γ s₁) (γ s₂) = |s₁ - s₂|) →
      0 ≤ t → t ≤ d → d - t ≤ (k + 1 : ℝ) * h →
      Metric.ball (γ t) r_leb ⊆ (P i).W →
      let η₀ := min h (d - t)
      0 < η₀ →
      let pv := (eC i (γ t), η₀⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + η₀))))
      ∃ seq : List (Fin N_cov), seq.length ≤ k ∧ flowDom i seq pv ∧
        let res := flowFn i seq pv
        let s_end := d - (t + seq.length * h)
        0 ≤ s_end ∧ s_end ≤ h ∧
        res.2.1 ∈ Metric.ball (eC res.1 (z_cov res.1)) (P res.1).data.r ∧
        s_end • res.2.2 ∈ Metric.ball (0 : E) (P res.1).data.δ ∧
        (P res.1).data.expMap (res.2.1, s_end • res.2.2) ∈ eC res.1 '' (P res.1).W ∧
        (eC res.1).symm ((P res.1).data.expMap (res.2.1, s_end • res.2.2)) = γ d := by
    intro k
    induction k with
    | zero =>
      intro i d t γ hγ ht htd hrem hB η₀ hη₀_pos pv
      have hdt_le : d - t ≤ h := by simpa using hrem
      have hη₀_eq : η₀ = d - t := min_eq_right hdt_le
      have h_end_eq : t + η₀ = d := by linarith
      have ht_m : t ∈ Icc 0 d := ⟨ht, htd⟩
      have hd_m : d ∈ Icc 0 d := ⟨by linarith, le_rfl⟩
      have haU : γ t ∈ (P i).U := (P i).hW_sub_U (hB (Metric.mem_ball_self hr_leb))
      have hdW : γ d ∈ (P i).W := hB (by
        rw [Metric.mem_ball, dist_comm, hγ t ht_m d hd_m, abs_of_nonpos (by linarith)]; linarith)
      have hdU : γ d ∈ (P i).U := (P i).hW_sub_U hdW
      have hsm_eq : (d - t) • pv.2 = (P i).data.invMap pv.1 (eC i (γ d)) := by
        dsimp only [pv]; rw [hη₀_eq, show t + (d - t) = d by ring, smul_smul, mul_inv_cancel₀ (by linarith [hη₀_pos] : d - t ≠ 0), one_smul]
      have hsm_lt : ⟪(P i).G pv.1 ((d - t) • pv.2), (d - t) • pv.2⟫ < (P i).data.ε ^ 2 := by
        rw [hsm_eq]; exact (P i).data.hinv_lt pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
      have hsm_δ := (P i).data.hball_sub_δ pv.1 haU.2 _ hsm_lt.le
      have hexp : (P i).data.expMap (pv.1, (d - t) • pv.2) = eC i (γ d) := by
        rw [hsm_eq]; exact (P i).data.hright_inv pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
      refine ⟨[], by simp, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [flowFn, flowFnAux, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      · exact sub_nonneg.mpr htd
      · exact hdt_le
      · exact haU.2
      · exact hsm_δ
      · rw [hexp]; exact mem_image_of_mem (eC i) hdW
      · rw [hexp, (eC i).left_inv hdU.1]
    | succ k ih =>
      intro i d t γ hγ ht htd hrem hB η₀ hη₀_pos pv
      by_cases hle : d - t ≤ h
      · have hη₀_eq : η₀ = d - t := min_eq_right hle
        have h_end_eq : t + η₀ = d := by linarith
        have ht_m : t ∈ Icc 0 d := ⟨ht, htd⟩
        have hd_m : d ∈ Icc 0 d := ⟨by linarith, le_rfl⟩
        have haU : γ t ∈ (P i).U := (P i).hW_sub_U (hB (Metric.mem_ball_self hr_leb))
        have hdW : γ d ∈ (P i).W := hB (by
          rw [Metric.mem_ball, dist_comm, hγ t ht_m d hd_m, abs_of_nonpos (by linarith)]; linarith)
        have hdU : γ d ∈ (P i).U := (P i).hW_sub_U hdW
        have hsm_eq : (d - t) • pv.2 = (P i).data.invMap pv.1 (eC i (γ d)) := by
          dsimp only [pv]; rw [hη₀_eq, show t + (d - t) = d by ring, smul_smul, mul_inv_cancel₀ (by linarith [hη₀_pos] : d - t ≠ 0), one_smul]
        have hsm_lt : ⟪(P i).G pv.1 ((d - t) • pv.2), (d - t) • pv.2⟫ < (P i).data.ε ^ 2 := by
          rw [hsm_eq]; exact (P i).data.hinv_lt pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
        have hsm_δ := (P i).data.hball_sub_δ pv.1 haU.2 _ hsm_lt.le
        have hexp : (P i).data.expMap (pv.1, (d - t) • pv.2) = eC i (γ d) := by
          rw [hsm_eq]; exact (P i).data.hright_inv pv.1 haU.2 _ ((P i).data.hr_sub_V pv.1 haU.2 _ hdU.2).1
        refine ⟨[], by simp, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [flowFn, flowFnAux, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
        · exact sub_nonneg.mpr htd
        · exact hle
        · exact haU.2
        · exact hsm_δ
        · rw [hexp]; exact mem_image_of_mem (eC i) hdW
        · rw [hexp, (eC i).left_inv hdU.1]
      · push Not at hle
        have hη₀_eq : η₀ = h := min_eq_left hle.le
        obtain ⟨j, hjB⟩ := hleb (γ (t + h)) (mem_univ _)
        let η₁ := min h (d - (t + h))
        have hη₁_pos : 0 < η₁ := lt_min hh_pos (by linarith)
        have hsm := hstep_match (P i) (P j) hγ ht (by linarith) hη₁_pos (min_le_left _ _)
          (by linarith [min_le_right h (d - (t + h))]) hB hjB (hh_ε i) (hh_ε j)
        have hrem' : d - (t + h) ≤ (k + 1 : ℝ) * h := by push_cast at hrem; linarith
        obtain ⟨seq, hlen, hdom, hs0, hsh, hr_m, hδ_m, hW_m, heq_m⟩ :=
          ih j hγ (by linarith) (by linarith) hrem' hjB hη₁_pos
        have hpv_eq : pv = (eC i (γ t), h⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + h)))) := by
          simp [pv, hη₀_eq]
        refine ⟨j :: seq, by simpa using Nat.succ_le_succ hlen, ?_, ?_⟩
        · rw [hpv_eq]
          refine ⟨⟨hsm.1, hsm.2.1⟩, ⟨hsm.2.2.2.1, hsm.2.2.2.2.1⟩, ?_⟩
          change flowDom j seq (transP (z_cov i) (z_cov j) (stepP (z_cov i) (P i) _))
          rw [hsm.2.2.2.2.2]; exact hdom
        · rw [hpv_eq]
          have htr_eq : transP (z_cov i) (z_cov j) (stepP (z_cov i) (P i)
              (eC i (γ t), h⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + h))))) =
              (eC j (γ (t + h)), η₁⁻¹ • (P j).data.invMap (eC j (γ (t + h))) (eC j (γ (t + h + η₁)))) := hsm.2.2.2.2.2
          change (let res := flowFn j seq (transP (z_cov i) (z_cov j) (stepP (z_cov i) (P i) (eC i (γ t), h⁻¹ • (P i).data.invMap (eC i (γ t)) (eC i (γ (t + h))))));
            let s_end := d - (t + ((j :: seq).length : ℝ) * h);
            0 ≤ s_end ∧ s_end ≤ h ∧ res.2.1 ∈ Metric.ball (eC res.1 (z_cov res.1)) (P res.1).data.r ∧ s_end • res.2.2 ∈ Metric.ball (0 : E) (P res.1).data.δ ∧ (P res.1).data.expMap (res.2.1, s_end • res.2.2) ∈ eC res.1 '' (P res.1).W ∧ (eC res.1).symm ((P res.1).data.expMap (res.2.1, s_end • res.2.2)) = γ d)
          dsimp only
          rw [htr_eq]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          have hs_eq : d - (t + ((seq.length : ℝ) + 1) * h) = d - (t + h + (seq.length : ℝ) * h) := by ring
          rw [hs_eq]
          exact ⟨hs0, hsh, hr_m, hδ_m, hW_m, heq_m⟩
  let allSeqs : Finset (List (Fin N_cov)) :=
    (Finset.range (K_steps + 1)).biUnion fun len =>
      (Fintype.piFinset fun _ : Fin len => (Finset.univ : Finset (Fin N_cov))).image List.ofFn
  have hmem_allSeqs : ∀ seq : List (Fin N_cov), seq.length ≤ K_steps → seq ∈ allSeqs := by
    intro seq hlen
    refine Finset.mem_biUnion.mpr ⟨seq.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen), ?_⟩
    exact Finset.mem_image.mpr ⟨fun k => seq.get k, Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _,
      List.ofFn_get seq⟩
  have htail_zero : Measure.hausdorffMeasure (m : ℝ)
      {x : M | h < dist p₀ x ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} = 0 := by
    have hcov_tail : {x : M | h < dist p₀ x ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ⊆
        ⋃ (i₀ : Fin N_cov), ⋃ (seq ∈ allSeqs), ⋃ (i : Fin (d + 1)), ⋃ (b : Bool),
          let j_last := seq.getLastD i₀
          let param (z : EuclideanSpace ℝ (Fin (d + 1))) : E × ℝ :=
            (face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)), z (Fin.last d))
          let dom (z : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
            let u := (param z).1; let s := (param z).2
            (x₀, u).1 ∈ Metric.ball x₀ P₀.data.r ∧
            h • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
            (stepP p₀ P₀ (x₀, u)).1 ∈ e₀.target ∧
            e₀.symm (stepP p₀ P₀ (x₀, u)).1 ∈ (eC i₀).source ∧
            flowDom i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u))) ∧
            let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u)))).2
            pv_end.1 ∈ Metric.ball (eC j_last (z_cov j_last)) (P j_last).data.r ∧
            s • pv_end.2 ∈ Metric.ball (0 : E) (P j_last).data.δ ∧
            (P j_last).data.expMap (pv_end.1, s • pv_end.2) ∈ eC j_last '' (P j_last).W
          let f_map (z : EuclideanSpace ℝ (Fin (d + 1))) : M :=
            let pv_end := (flowFn i₀ seq (transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, (param z).1)))).2
            (eC j_last).symm ((P j_last).data.expMap (pv_end.1, (param z).2 • pv_end.2))
          f_map '' {z ∈ K_prod | dom z} := by
      rintro x ⟨hdx, u, hmd, horth⟩
      obtain ⟨γ, hγ0, hγ1, hγd, hγ_init⟩ := hmd.2.2
      have hu_pos : 0 < ⟪P₀.G x₀ u, u⟫ := by
        by_contra hle; push Not at hle
        have : gNorm P₀.G x₀ u = 0 := by unfold gNorm; exact Real.sqrt_eq_zero_of_nonpos hle
        linarith [hmd.2.1]
      have hu_sq : ⟪P₀.G x₀ u, u⟫ = 1 := by
        have := gNorm_sq hu_pos.le; rw [hmd.2.1] at this; linarith
      obtain ⟨i₀, hi₀B⟩ := hleb (γ h) (mem_univ _)
      have hη₀_pos : 0 < min h (dist p₀ x - h) := lt_min hh_pos (by linarith)
      have hδ0u_δ : δ₀ • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hδ₀_ε, P₀.data.hε])
      have hhu_δ : h • u ∈ Metric.ball (0 : E) P₀.data.δ :=
        P₀.data.hball_sub_δ x₀ (Metric.mem_ball_self P₀.data.hr) _ (by
          rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
          rw [hu_sq, mul_one]; nlinarith [hh_δ0, hδ₀_ε, P₀.data.hε])
      have hgh_eq : e₀ (γ h) = P₀.data.expMap (x₀, h • u) := by
        have h1 := hγ_init h ⟨hh_pos.le, le_min hh_δ0.le hdx.le⟩
        have hlam : h / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh_pos.le hδ₀.le, (div_le_one hδ₀).mpr hh_δ0.le⟩
        have hexp : P₀.data.expMap (x₀, h • u) = P₀.data.geod (x₀, δ₀ • u) (projUI (h / δ₀)) := by
          rw [show h • u = (h / δ₀) • (δ₀ • u) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hscale x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
              (δ₀ • u) hδ0u_δ (h / δ₀) hlam 1]
          congr 1; exact Subtype.ext (by simp [projUI_of_mem hlam])
        rw [h1, e₀.right_inv (P₀.data.hgeod_mem x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) (δ₀ • u) hδ0u_δ _), hexp]
      have hinv_h : h⁻¹ • P₀.data.invMap x₀ (e₀ (γ h)) = u := by
        rw [hgh_eq, P₀.data.hleft_inv x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr)) _ hhu_δ,
          smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
      let η₀ := min h (dist p₀ x - h)
      have hstep0_1 : (stepP p₀ P₀ (x₀, u)).1 = e₀ (γ h) := hgh_eq.symm
      have hγh_W0 : γ h ∈ P₀.W := hδ₀_W (γ h) (by
        rw [← hγ0, hγd 0 ⟨le_rfl, dist_nonneg⟩ h ⟨hh_pos.le, hdx.le⟩, zero_sub, abs_neg, abs_of_pos hh_pos]
        exact hh_δ0.le)
      have hstep0_t : (stepP p₀ P₀ (x₀, u)).1 ∈ e₀.target := by rw [hstep0_1]; exact e₀.map_source (P₀.hW_sub_U hγh_W0).1
      have hstep0_s : e₀.symm (stepP p₀ P₀ (x₀, u)).1 ∈ (eC i₀).source := by
        rw [hstep0_1, e₀.left_inv (P₀.hW_sub_U hγh_W0).1]; exact ((P i₀).hW_sub_U (hi₀B (Metric.mem_ball_self hr_leb))).1
      let pv₀ := (eC i₀ (γ h), η₀⁻¹ • (P i₀).data.invMap (eC i₀ (γ h)) (eC i₀ (γ (h + η₀))))
      have htr0_eq : transP p₀ (z_cov i₀) (stepP p₀ P₀ (x₀, u)) = pv₀ := by
        apply Prod.ext
        · change eC i₀ (e₀.symm (stepP p₀ P₀ (x₀, u)).1) = eC i₀ (γ h)
          rw [hstep0_1, e₀.left_inv (P₀.hW_sub_U hγh_W0).1]
        · change fderiv ℝ (eC i₀ ∘ e₀.symm) (stepP p₀ P₀ (x₀, u)).1 (stepP p₀ P₀ (x₀, u)).2 = pv₀.2
          rw [hstep0_1]
          let η' := min (δ₀ - h) η₀
          have hη'_pos : 0 < η' := lt_min (by linarith) hη₀_pos
          have hη'_le : η' ≤ η₀ := min_le_right _ _
          have hd_e0 : HasDerivWithinAt (fun s : ℝ => e₀ (γ (h + s))) (stepP p₀ P₀ (x₀, u)).2 (Icc 0 η') 0 := by
            have heq_on : EqOn (fun s : ℝ => e₀ (γ (h + s)))
                (fun s : ℝ => x₀ + intFun (P₀.data.vel (x₀, δ₀ • u)) ((h + s) / δ₀)) (Icc 0 η') := by
              intro s hs
              have hhs_le : h + s ≤ δ₀ := by linarith [hs.2, min_le_left (δ₀ - h) η₀]
              have hhs_d : h + s ≤ dist p₀ x := by linarith [hs.2, min_le_right h (dist p₀ x - h)]
              have hm : (h + s) / δ₀ ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg (by linarith [hs.1]) hδ₀.le, (div_le_one hδ₀).mpr hhs_le⟩
              dsimp only; rw [hγ_init (h + s) ⟨by linarith [hs.1], le_min hhs_le hhs_d⟩,
                e₀.right_inv (P₀.data.hgeod_mem x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
                  (δ₀ • u) hδ0u_δ _),
                P₀.data.hgeod_eq x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
                  (δ₀ • u) hδ0u_δ _, projUI_of_mem hm]; rfl
            have hdiv : HasDerivAt (fun s : ℝ => (h + s) / δ₀) δ₀⁻¹ 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_add h).div_const δ₀
            have hint : HasDerivAt (intFun (P₀.data.vel (x₀, δ₀ • u))) (P₀.data.vel (x₀, δ₀ • u) (projUI (h / δ₀))) ((h + 0) / δ₀) := by
              simpa using hasDerivAt_intFun_real (P₀.data.vel (x₀, δ₀ • u)) (h / δ₀)
            have hsm := (hint.scomp 0 hdiv).const_add x₀
            have hvel_eq : δ₀⁻¹ • P₀.data.vel (x₀, δ₀ • u) (projUI (h / δ₀)) = (stepP p₀ P₀ (x₀, u)).2 := by
              have hlam : h / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh_pos.le hδ₀.le, (div_le_one hδ₀).mpr hh_δ0.le⟩
              change _ = h⁻¹ • P₀.data.vel (x₀, h • u) 1
              rw [show h • u = (h / δ₀) • (δ₀ • u) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
                P₀.data.hvel_scale x₀ (Metric.ball_subset_ball P₀.data.hr_le_δ (Metric.mem_ball_self P₀.data.hr))
                  (δ₀ • u) hδ0u_δ (h / δ₀) hlam 1]
              have hpeq : (⟨h / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (h / δ₀) :=
                Subtype.ext (by simp [projUI_of_mem hlam])
              rw [hpeq, smul_smul]; congr 1; field_simp [hh_pos.ne', hδ₀.ne']
            rw [hvel_eq] at hsm
            exact (by simpa using hsm.hasDerivWithinAt : HasDerivWithinAt _ _ (Icc 0 η') 0).congr
              heq_on (heq_on (left_mem_Icc.mpr hη'_pos.le))
          have hd_ei : HasDerivWithinAt (fun s : ℝ => eC i₀ (γ (h + s))) pv₀.2 (Icc 0 η') 0 := by
            have hball_U_i : ∀ r ∈ Icc h (h + η₀), γ r ∈ (P i₀).U := fun r hr =>
              (P i₀).hW_sub_U (hi₀B (by
                rw [Metric.mem_ball, dist_comm, hγd h ⟨hh_pos.le, hdx.le⟩ r
                  ⟨by linarith [hr.1], by linarith [hr.2, min_le_right h (dist p₀ x - h)]⟩,
                  abs_of_nonpos (by linarith [hr.1])]; linarith [hr.2, min_le_left h (dist p₀ x - h)]))
            have hbU_i := hball_U_i h ⟨le_rfl, by linarith⟩
            have hcU_i := hball_U_i (h + η₀) ⟨by linarith, le_rfl⟩
            have hdist_bc : dist (γ h) (γ (h + η₀)) = η₀ := by
              rw [hγd h ⟨hh_pos.le, hdx.le⟩ (h + η₀) ⟨by linarith, by linarith [min_le_right h (dist p₀ x - h)]⟩,
                abs_of_neg (by linarith)]; ring
            have hbc_ne : γ h ≠ γ (h + η₀) := fun he => by rw [he, dist_self] at hdist_bc; linarith
            let w_i := (P i₀).data.invMap (eC i₀ (γ h)) (eC i₀ (γ (h + η₀)))
            have hpδ_i := Metric.ball_subset_ball (P i₀).data.hr_le_δ hbU_i.2
            have hwδ_i := (P i₀).data.hball_sub_δ _ hbU_i.2 _
              ((P i₀).data.hinv_lt _ hbU_i.2 _ ((P i₀).data.hr_sub_V _ hbU_i.2 _ hcU_i.2).1).le
            have heq_on : EqOn (fun s : ℝ => eC i₀ (γ (h + s)))
                (fun s : ℝ => eC i₀ (γ h) + intFun ((P i₀).data.vel (eC i₀ (γ h), w_i)) (s / η₀)) (Icc 0 η') := by
              intro s hs
              have hs_m : s ∈ Icc 0 η₀ := ⟨hs.1, hs.2.trans hη'_le⟩
              have hrad := (P i₀).hunique_radial hbU_i hcU_i hbc_ne (γ := fun r => γ (h + r))
                (by simp) (by rw [hdist_bc])
                (fun r₁ hr₁ r₂ hr₂ => by
                  rw [hdist_bc] at hr₁ hr₂
                  rw [hγd (h + r₁) ⟨by linarith [hr₁.1], by linarith [hr₁.2, min_le_right h (dist p₀ x - h)]⟩
                    (h + r₂) ⟨by linarith [hr₂.1], by linarith [hr₂.2, min_le_right h (dist p₀ x - h)]⟩]; ring_nf)
                (fun r hr => by rw [hdist_bc] at hr; exact hball_U_i (h + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
                s ⟨hs_m.1, by rw [hdist_bc]; exact hs_m.2⟩
              rw [hdist_bc] at hrad
              have hm : s / η₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs_m.1 hη₀_pos.le, (div_le_one hη₀_pos).mpr hs_m.2⟩
              dsimp only; rw [hrad, (eC i₀).right_inv ((P i₀).data.hgeod_mem _ hpδ_i w_i hwδ_i _),
                (P i₀).data.hgeod_eq _ hpδ_i w_i hwδ_i _, projUI_of_mem hm]; rfl
            have hdiv : HasDerivAt (fun s : ℝ => s / η₀) η₀⁻¹ 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).div_const η₀
            have hint : HasDerivAt (intFun ((P i₀).data.vel (eC i₀ (γ h), w_i)))
                ((P i₀).data.vel (eC i₀ (γ h), w_i) 0) (0 / η₀) := by
              rw [zero_div]; exact hasDerivAt_intFun _ 0
            have hv0 : (P i₀).data.vel (eC i₀ (γ h), w_i) 0 = w_i := by
              have := (P i₀).data.hvel_eq _ hpδ_i w_i hwδ_i 0; simpa using this
            rw [hv0] at hint
            exact ((hint.scomp 0 hdiv).const_add _).hasDerivWithinAt.congr
              (fun s hs => by simpa [Function.comp_def] using heq_on hs) (by simpa [Function.comp_def] using heq_on (left_mem_Icc.mpr hη'_pos.le))
          have htr_d : DifferentiableAt ℝ (eC i₀ ∘ e₀.symm) (e₀ (γ h)) := by
            have hmd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (eC i₀ ∘ e₀.symm) (e₀ (γ h)) :=
              (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := z_cov i₀) (x' := e₀.symm (e₀ (γ h)))
                (by rw [e₀.left_inv (P₀.hW_sub_U hγh_W0).1]; exact ((P i₀).hW_sub_U (hi₀B (Metric.mem_ball_self hr_leb))).1)).comp (e₀ (γ h))
                ((contMDiffOn_extChartAt_symm p₀).contMDiffAt
                  (by simpa [extChartAt_target] using e₀.open_target.mem_nhds (e₀.map_source (P₀.hW_sub_U hγh_W0).1)))
            exact ((contMDiffAt_iff_contDiffAt.mp hmd).of_le
              (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiableAt one_ne_zero
          have hchain : HasDerivWithinAt (fun s : ℝ => (eC i₀ ∘ e₀.symm) (e₀ (γ (h + s))))
              (fderiv ℝ (eC i₀ ∘ e₀.symm) (e₀ (γ h)) (stepP p₀ P₀ (x₀, u)).2) (Icc 0 η') 0 := by
            have htr_fd : HasFDerivAt (eC i₀ ∘ e₀.symm) (fderiv ℝ (eC i₀ ∘ e₀.symm) (e₀ (γ h))) (e₀ (γ (h + 0))) := by
              rw [add_zero]; exact htr_d.hasFDerivAt
            exact htr_fd.comp_hasDerivWithinAt 0 hd_e0
          have heq_c : EqOn (fun s : ℝ => (eC i₀ ∘ e₀.symm) (e₀ (γ (h + s))))
              (fun s : ℝ => eC i₀ (γ (h + s))) (Icc 0 η') := fun s hs => by
            have hhs_le : h + s ≤ δ₀ := by linarith [hs.2, min_le_left (δ₀ - h) η₀]
            have hhs_d : h + s ≤ dist p₀ x := by linarith [hs.2, min_le_right h (dist p₀ x - h)]
            simp [e₀.left_inv (P₀.hW_sub_U (hδ₀_W (γ (h + s)) (by
              rw [← hγ0, hγd 0 ⟨le_rfl, dist_nonneg⟩ (h + s) ⟨by linarith [hs.1], hhs_d⟩,
                zero_sub, abs_neg, abs_of_pos (by linarith [hs.1])]; exact hhs_le))).1]
          exact ((hchain.congr heq_c.symm (heq_c.symm (left_mem_Icc.mpr hη'_pos.le))).derivWithin
            (uniqueDiffOn_Icc hη'_pos 0 (left_mem_Icc.mpr hη'_pos.le))).symm.trans
            (hd_ei.derivWithin (uniqueDiffOn_Icc hη'_pos 0 (left_mem_Icc.mpr hη'_pos.le)))
      have hrem_K : dist p₀ x - h ≤ (K_steps + 1 : ℝ) * h := by
        have hd_le : dist p₀ x ≤ Metric.diam (Set.univ : Set M) :=
          Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
        have hceil : Metric.diam (Set.univ : Set M) / h ≤ ⌈Metric.diam (Set.univ : Set M) / h⌉₊ := Nat.le_ceil _
        have hmul : Metric.diam (Set.univ : Set M) ≤ (K_steps : ℝ) * h := by
          have := mul_le_mul_of_nonneg_right hceil hh_pos.le
          rw [div_mul_cancel₀ _ hh_pos.ne'] at this
          exact this.trans (by push_cast [K_steps]; linarith)
        linarith
      obtain ⟨seq, hlen, hdom, hs0, hsh, hr_m, hδ_m, hW_m, heq_m⟩ :=
        hflow_ind K_steps i₀ hγd hh_pos.le hdx.le hrem_K hi₀B hη₀_pos
      obtain ⟨i, b, y, hyK, hface_eq⟩ := hface_cov u hu_pos hmd.2.1 horth
      let s_end := dist p₀ x - (h + (seq.length : ℝ) * h)
      let z : EuclideanSpace ℝ (Fin (d + 1)) :=
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm (Fin.snoc (fun j => y j) s_end)
      have hzK : z ∈ K_prod :=
        ⟨fun j => by
          have : ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => z k.castSucc)) j = y j := by
            simp [z, Fin.snoc_castSucc]
          rw [this]; exact hyK j,
         by rw [show z (Fin.last d) = s_end by simp [z, Fin.snoc_last]]; exact ⟨hs0, hsh⟩⟩
      have hzu : face i b ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => z j.castSucc)) = u := by
        simpa [z, Fin.snoc_castSucc] using hface_eq
      have hzs : z (Fin.last d) = s_end := by simp [z, Fin.snoc_last]
      have hfst_eq : (flowFn i₀ seq pv₀).1 = seq.getLastD i₀ := hflow_fst i₀ seq pv₀
      refine mem_iUnion.mpr ⟨i₀, mem_iUnion₂.mpr ⟨seq, hmem_allSeqs seq hlen,
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨b, z, ⟨hzK, ?_⟩, ?_⟩⟩⟩⟩
      · simp only [hzu, hzs, htr0_eq]
        refine ⟨Metric.mem_ball_self P₀.data.hr, hhu_δ, hstep0_t, hstep0_s, hdom, ?_⟩
        rw [← hfst_eq]
        exact ⟨hr_m, hδ_m, hW_m⟩
      · simp only [hzu, hzs, htr0_eq]
        rw [← hfst_eq, heq_m, hγ1]
    refine le_antisymm ?_ bot_le
    calc Measure.hausdorffMeasure (m : ℝ) _
        ≤ Measure.hausdorffMeasure (m : ℝ) (⋃ i₀ : Fin N_cov, ⋃ seq ∈ allSeqs,
            ⋃ i : Fin (d + 1), ⋃ b : Bool, _) := measure_mono hcov_tail
      _ ≤ ∑' i₀ : Fin N_cov, Measure.hausdorffMeasure (m : ℝ) (⋃ seq ∈ allSeqs,
            ⋃ i : Fin (d + 1), ⋃ b : Bool, _) := measure_iUnion_le _
      _ = 0 := ENNReal.tsum_eq_zero.mpr fun i₀ => le_antisymm (by
          calc Measure.hausdorffMeasure (m : ℝ) (⋃ seq ∈ allSeqs, ⋃ i : Fin (d + 1), ⋃ b : Bool, _)
              ≤ ∑ seq ∈ allSeqs, Measure.hausdorffMeasure (m : ℝ) (⋃ i : Fin (d + 1), ⋃ b : Bool, _) :=
                measure_biUnion_finset_le allSeqs _
            _ = 0 := Finset.sum_eq_zero fun seq _ => le_antisymm (by
                calc Measure.hausdorffMeasure (m : ℝ) (⋃ i : Fin (d + 1), ⋃ b : Bool, _)
                    ≤ ∑' i : Fin (d + 1), Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, _) :=
                      measure_iUnion_le _
                  _ = 0 := ENNReal.tsum_eq_zero.mpr fun i => le_antisymm (by
                      calc Measure.hausdorffMeasure (m : ℝ) (⋃ b : Bool, _)
                          ≤ ∑' b : Bool, Measure.hausdorffMeasure (m : ℝ) _ := measure_iUnion_le _
                        _ = 0 := ENNReal.tsum_eq_zero.mpr fun b => hpiece_zero i₀ seq i b) bot_le) bot_le) bot_le
  have hsplit : {x : M | ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ⊆
      {x : M | dist p₀ x ≤ h ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} ∪
      {x : M | h < dist p₀ x ∧ ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪P₀.G x₀ a, u⟫ = 0} := by
    intro x hx; rcases le_or_gt (dist p₀ x) h with h1 | h2
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨h2, hx⟩
  exact le_antisymm ((measure_mono hsplit).trans ((measure_union_le _ _).trans_eq
    (by rw [hbase_zero, htail_zero, add_zero]))) bot_le

end H3Main



section H3Solution

open Manifold Bundle Filter Set Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

/-- Two `G`-orthonormal vectors in `Space m` for `m ≥ 2` and a symmetric positive-definite `G`. -/
lemma exists_g_orthonormal_pair {m : ℕ} (hm : 2 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hsym : ∀ v w, ⟪G v, w⟫ = ⟪G w, v⟫)
    (hpos : ∀ v, v ≠ 0 → 0 < ⟪G v, v⟫) :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin m),
      ⟪G u₁, u₁⟫ = 1 ∧ ⟪G u₂, u₂⟫ = 1 ∧ ⟪G u₁, u₂⟫ = 0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let e0 : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e1 : E := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have he0_ne : e0 ≠ 0 := by
    intro h0; have := congrArg (fun v : E => v ⟨0, by omega⟩) h0; simp [e0] at this
  have hn1_pos : 0 < √⟪G e0, e0⟫ := Real.sqrt_pos.mpr (hpos e0 he0_ne)
  let u₁ : E := (√⟪G e0, e0⟫)⁻¹ • e0
  have hu1_sq : ⟪G u₁, u₁⟫ = 1 := by
    simp only [u₁, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hnn := (hpos e0 he0_ne).le
    rw [show (√⟪G e0, e0⟫)⁻¹ * ((√⟪G e0, e0⟫)⁻¹ * ⟪G e0, e0⟫) =
      ⟪G e0, e0⟫ / (√⟪G e0, e0⟫) ^ 2 by ring, Real.sq_sqrt hnn, div_self (hpos e0 he0_ne).ne']
  let w : E := e1 - ⟪G e1, u₁⟫ • u₁
  have hw_orth : ⟪G u₁, w⟫ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, hu1_sq, mul_one]
    rw [hsym u₁ e1]; ring
  have hw_ne : w ≠ 0 := by
    intro h0
    have he1_eq : e1 = ⟪G e1, u₁⟫ • u₁ := sub_eq_zero.mp h0
    have h1 := congrArg (fun v : E => v ⟨1, by omega⟩) he1_eq
    have h1' : (1 : ℝ) = 0 := by
      have he : e1.ofLp ⟨1, by omega⟩ = 1 := by simp [e1]
      have h0' : u₁.ofLp ⟨1, by omega⟩ = 0 := by
        change (√⟪G e0, e0⟫)⁻¹ * e0.ofLp ⟨1, by omega⟩ = 0
        have : e0.ofLp ⟨1, by omega⟩ = 0 := by simp [e0]
        rw [this, mul_zero]
      rw [he, PiLp.smul_apply, smul_eq_mul, h0', mul_zero] at h1
      exact h1
    norm_num at h1'
  have hn2_pos : 0 < √⟪G w, w⟫ := Real.sqrt_pos.mpr (hpos w hw_ne)
  let u₂ : E := (√⟪G w, w⟫)⁻¹ • w
  have hu2_sq : ⟪G u₂, u₂⟫ = 1 := by
    simp only [u₂, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hnn := (hpos w hw_ne).le
    rw [show (√⟪G w, w⟫)⁻¹ * ((√⟪G w, w⟫)⁻¹ * ⟪G w, w⟫) =
      ⟪G w, w⟫ / (√⟪G w, w⟫) ^ 2 by ring, Real.sq_sqrt hnn, div_self (hpos w hw_ne).ne']
  have hu12 : ⟪G u₁, u₂⟫ = 0 := by simp [u₂, inner_smul_right, hw_orth]
  exact ⟨u₁, u₂, hu1_sq, hu2_sq, hu12⟩

set_option maxHeartbeats 1200000 in
/-- Main proof of `OMA.R_mo_437584_R1.H3`. -/
theorem H3_proof : OMA.R_mo_437584_R1.H3 := by
  intro m M _ _ _ _ _ _ _ _ _ _ hm μ InArc score
  let E := EuclideanSpace ℝ (Fin m)
  have : Nonempty M := inferInstance
  have : IsFiniteMeasure μ := isFiniteMeasure_hausdorff_manifold
  have hμ_sing : ∀ x : M, μ {x} = 0 := fun x =>
    (Measure.hausdorffMeasure_zero_or_top (by positivity : (0 : ℝ) < m) {x}).resolve_right
      (by simp [Measure.hausdorffMeasure_zero_singleton])
  let p₀ : M := Classical.arbitrary M
  let P₀ : ChartPkg m M p₀ := (exists_chartPkg m M p₀).some
  let e₀ := chartAt E p₀
  let x₀ : E := e₀ p₀
  have hx₀Ω : x₀ ∈ e₀.target := e₀.map_source (mem_chart_source E p₀)
  let G₀ : E →L[ℝ] E := P₀.G x₀
  have hG₀_sym : ∀ v w : E, ⟪G₀ v, w⟫ = ⟪G₀ w, v⟫ := P₀.hG_sym x₀ hx₀Ω
  have hG₀_pos : ∀ v : E, v ≠ 0 → 0 < ⟪G₀ v, v⟫ := P₀.hG_pos x₀ hx₀Ω
  obtain ⟨r_w, hr_w, hball_W₀⟩ := Metric.isOpen_iff.mp P₀.hW_open p₀ P₀.hz_W
  let δ₀ : ℝ := min (r_w / 2) (P₀.data.ε / 4)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr_w) (by linarith [P₀.data.hε])
  have hδ₀_W : ∀ y : M, dist p₀ y ≤ δ₀ → y ∈ P₀.W := fun y hy =>
    hball_W₀ (by rw [Metric.mem_ball, dist_comm]; linarith [min_le_left (r_w / 2) (P₀.data.ε / 4)])
  have hδ₀_ε : δ₀ < P₀.data.ε / 2 :=
    (min_le_right _ _).trans_lt (by linarith [P₀.data.hε])
  have hx₀_r : x₀ ∈ Metric.ball x₀ P₀.data.r := Metric.mem_ball_self P₀.data.hr
  have hx₀_δ : x₀ ∈ Metric.ball x₀ P₀.data.δ := Metric.ball_subset_ball P₀.data.hr_le_δ hx₀_r
  have hunit_δ : ∀ u : E, gNorm P₀.G x₀ u ≤ 1 → ∀ t : ℝ, 0 ≤ t → t ≤ δ₀ →
      t • u ∈ Metric.ball (0 : E) P₀.data.δ ∧
      ⟪G₀ (t • u), t • u⟫ < (P₀.data.ε / 2) ^ 2 := by
    intro u hu t ht0 htδ
    have hsq : ⟪G₀ u, u⟫ ≤ 1 := by
      have hnn := gNorm_nonneg_of_pos hG₀_pos u
      have := gNorm_sq hnn; have hg0 := gNorm_nonneg P₀.G x₀ u; nlinarith
    have hlt : ⟪G₀ (t • u), t • u⟫ < (P₀.data.ε / 2) ^ 2 := by
      rw [map_smul, inner_smul_left, inner_smul_right]; simp only [RCLike.conj_to_real]
      have : t * (t * ⟪G₀ u, u⟫) ≤ t ^ 2 := by nlinarith
      nlinarith
    exact ⟨P₀.data.hball_sub_δ x₀ hx₀_r _ (hlt.le.trans (by nlinarith [P₀.data.hε])), hlt⟩
  have hmin_has_dir : ∀ {x : M} (hx : x ≠ p₀) {γ : ℝ → M},
      γ 0 = p₀ → γ (dist p₀ x) = x →
      (∀ s ∈ Icc 0 (dist p₀ x), ∀ t ∈ Icc 0 (dist p₀ x), dist (γ s) (γ t) = |s - t|) →
      ∃ u : E, gNorm P₀.G x₀ u = 1 ∧
        ∀ t ∈ Icc 0 (min δ₀ (dist p₀ x)),
          γ t = e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (t / δ₀))) := by
    intro x hx γ hγ0 hγ1 hγd
    have hd_pos : 0 < dist p₀ x := dist_pos.mpr hx.symm
    let t₁ := min δ₀ (dist p₀ x)
    have ht₁_pos : 0 < t₁ := lt_min hδ₀ hd_pos
    have ht₁_le_d : t₁ ≤ dist p₀ x := min_le_right _ _
    have ht₁_le_δ : t₁ ≤ δ₀ := min_le_left _ _
    have hγ_U : ∀ t ∈ Icc 0 t₁, γ t ∈ P₀.U := fun t ht =>
      P₀.hW_sub_U (hδ₀_W (γ t) (by
        rw [← hγ0, hγd 0 ⟨le_rfl, hd_pos.le⟩ t ⟨ht.1, ht.2.trans ht₁_le_d⟩,
          zero_sub, abs_neg, abs_of_nonneg ht.1]
        exact ht.2.trans ht₁_le_δ))
    have hd_b1 : dist p₀ (γ t₁) = t₁ := by
      rw [← hγ0, hγd 0 ⟨le_rfl, hd_pos.le⟩ t₁ ⟨ht₁_pos.le, ht₁_le_d⟩,
        zero_sub, abs_neg, abs_of_pos ht₁_pos]
    have hb1_ne : p₀ ≠ γ t₁ := fun he => ht₁_pos.ne' (by rw [← hd_b1, he, dist_self])
    let w₁ := P₀.data.invMap x₀ (e₀ (γ t₁))
    have hgn_w1 : gNorm P₀.G x₀ w₁ = t₁ := by
      rw [← hd_b1]; exact (P₀.hdist_of_U p₀ P₀.hz_U (γ t₁) (hγ_U t₁ ⟨ht₁_pos.le, le_rfl⟩)).1.symm
    let u : E := t₁⁻¹ • w₁
    have hgn_u : gNorm P₀.G x₀ u = 1 := by
      simp only [u, gNorm_smul, abs_of_pos (inv_pos.mpr ht₁_pos), hgn_w1, inv_mul_cancel₀ ht₁_pos.ne']
    have hδu_δ := (hunit_δ u hgn_u.le δ₀ hδ₀.le le_rfl).1
    refine ⟨u, hgn_u, fun t ht => ?_⟩
    have hrad := P₀.hunique_radial P₀.hz_U (hγ_U t₁ ⟨ht₁_pos.le, le_rfl⟩) hb1_ne
      hγ0 (by rw [hd_b1])
      (fun s hs r hr => by rw [hd_b1] at hs hr; exact hγd s ⟨hs.1, hs.2.trans ht₁_le_d⟩ r ⟨hr.1, hr.2.trans ht₁_le_d⟩)
      (fun s hs => by rw [hd_b1] at hs; exact hγ_U s hs)
      t (by rw [hd_b1]; exact ht)
    rw [hd_b1] at hrad
    have hlam : t₁ / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₁_pos.le hδ₀.le, (div_le_one hδ₀).mpr ht₁_le_δ⟩
    have hsm : w₁ = (t₁ / δ₀) • (δ₀ • u) := by
      simp only [u, smul_smul, show t₁ / δ₀ * (δ₀ * t₁⁻¹) = 1 by field_simp [hδ₀.ne', ht₁_pos.ne'], one_smul]
    have ht_lam : t / t₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 ht₁_pos.le, (div_le_one ht₁_pos).mpr ht.2⟩
    have ht_δ : t / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hδ₀.le, (div_le_one hδ₀).mpr (ht.2.trans ht₁_le_δ)⟩
    have hgeod_sc : P₀.data.geod (x₀, w₁) (projUI (t / t₁)) = P₀.data.geod (x₀, δ₀ • u) (projUI (t / δ₀)) := by
      rw [hsm, P₀.data.hscale x₀ hx₀_δ (δ₀ • u) hδu_δ (t₁ / δ₀) hlam (projUI (t / t₁))]
      congr 1; exact Subtype.ext (by
        simp [projUI_of_mem ht_lam, projUI_of_mem ht_δ]; field_simp [hδ₀.ne', ht₁_pos.ne'])
    rw [hrad, hgeod_sc]
  have hminDir_closed : ∀ {r : ℝ} (hr : 0 < r) {xn : ℕ → M} {un : ℕ → E} {x : M} {u : E},
      (∀ n, r ≤ dist p₀ (xn n)) → (∀ n, MinDir p₀ P₀ δ₀ (xn n) (un n)) →
      Tendsto xn atTop (𝓝 x) → Tendsto un atTop (𝓝 u) →
      MinDir p₀ P₀ δ₀ x u := by
    intro r hr xn un x u hrx hmd hxn hun
    have hx_ge : r ≤ dist p₀ x :=
      ge_of_tendsto (tendsto_const_nhds.dist hxn) (Eventually.of_forall hrx)
    have hx_ne : x ≠ p₀ := fun he => by rw [he, dist_self] at hx_ge; linarith
    have hd_pos : 0 < dist p₀ x := dist_pos.mpr hx_ne.symm
    have hgn_u : gNorm P₀.G x₀ u = 1 := by
      have hc : Continuous (fun v : E => gNorm P₀.G x₀ v) := by
        unfold gNorm; exact Real.continuous_sqrt.comp ((G₀.continuous).inner continuous_id)
      exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hun)
        (by exact tendsto_const_nhds.congr fun n => ((hmd n).2.1).symm)
    choose γn hγn0 hγn1 hγnd hγni using fun n => (hmd n).2.2
    let L : ℝ := Metric.diam (Set.univ : Set M)
    have hL_nn : 0 ≤ L := Metric.diam_nonneg
    have hdn_le : ∀ n, dist p₀ (xn n) ≤ L := fun n =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    let gT (n : ℕ) (s : ℝ) : M := γn n (s * dist p₀ (xn n))
    have hgT_lip : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (gT n s) (gT n t) ≤ L * |s - t| := by
      intro n s hs t ht
      have hdn := dist_nonneg (x := p₀) (y := xn n)
      have h1 := hγnd n (s * dist p₀ (xn n)) ⟨mul_nonneg hs.1 hdn, by nlinarith [hs.2]⟩
        (t * dist p₀ (xn n)) ⟨mul_nonneg ht.1 hdn, by nlinarith [ht.2]⟩
      rw [h1, ← sub_mul, abs_mul, abs_of_nonneg hdn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hdn_le n) (abs_nonneg _)
    obtain ⟨φ, hφ_mono, gT_lim, hgT_tend, _⟩ := exists_subseq_lipschitz hL_nn gT hgT_lip
    have hdn_tend : Tendsto (fun k => dist p₀ (xn (φ k))) atTop (𝓝 (dist p₀ x)) :=
      (tendsto_const_nhds.dist hxn).comp hφ_mono.tendsto_atTop
    let γ_lim : ℝ → M := fun t => gT_lim (t / dist p₀ x)
    refine ⟨hx_ne, hgn_u, γ_lim, ?_, ?_, ?_, ?_⟩
    · have h0 := hgT_tend 0 (left_mem_Icc.mpr zero_le_one)
      have h0eq : ∀ k, gT (φ k) 0 = p₀ := fun k => by simp [gT, hγn0]
      simpa [γ_lim, zero_div] using tendsto_nhds_unique h0 (tendsto_const_nhds.congr fun k => (h0eq k).symm)
    · have h1 := hgT_tend 1 (right_mem_Icc.mpr zero_le_one)
      have h1eq : ∀ k, gT (φ k) 1 = xn (φ k) := fun k => by simp [gT, hγn1]
      simpa [γ_lim, div_self hd_pos.ne'] using tendsto_nhds_unique h1 ((hxn.comp hφ_mono.tendsto_atTop).congr fun k => (h1eq k).symm)
    · intro s hs t ht
      have hs' : s / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
      have ht' : t / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hd_pos.le, (div_le_one hd_pos).mpr ht.2⟩
      have hlhs := (hgT_tend (s / dist p₀ x) hs').dist (hgT_tend (t / dist p₀ x) ht')
      have hrhs : Tendsto (fun k => dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (t / dist p₀ x)))
          atTop (𝓝 |s - t|) := by
        have hEq : ∀ k, dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (t / dist p₀ x)) =
            |(s - t) / dist p₀ x| * dist p₀ (xn (φ k)) := fun k => by
          have hdn := dist_nonneg (x := p₀) (y := xn (φ k))
          rw [hγnd (φ k) _ ⟨mul_nonneg hs'.1 hdn, by nlinarith [hs'.2]⟩ _ ⟨mul_nonneg ht'.1 hdn, by nlinarith [ht'.2]⟩,
            ← sub_mul, abs_mul, abs_of_nonneg hdn, ← sub_div]
        have hh := hdn_tend.const_mul |(s - t) / dist p₀ x|
        rw [abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne'] at hh
        exact hh.congr fun k => by rw [hEq k, abs_div, abs_of_pos hd_pos]
      exact tendsto_nhds_unique hlhs hrhs
    · intro t ht
      have hδu_δ := (hunit_δ u hgn_u.le δ₀ hδ₀.le le_rfl).1
      have hgeod_cont : ContinuousAt (fun v : E => P₀.data.geod (x₀, v)) (δ₀ • u) := by
        have hvc := (P₀.data.hvel_c1_joint x₀ hx₀_δ (δ₀ • u) hδu_δ).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
        refine Metric.continuousAt_iff.mpr fun ε hε => ?_
        obtain ⟨δv, hδv, hbd⟩ := Metric.continuousAt_iff.mp hvc (ε / 2) (half_pos hε)
        have hrem_δ : 0 < P₀.data.δ - ‖δ₀ • u‖ := by
          have : ‖δ₀ • u‖ < P₀.data.δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hδu_δ
          linarith
        refine ⟨min δv (P₀.data.δ - ‖δ₀ • u‖), lt_min hδv hrem_δ, fun v hv => ?_⟩
        have hv_δ : v ∈ Metric.ball (0 : E) P₀.data.δ := by
          rw [Metric.mem_ball, dist_zero_right]
          have hlt : ‖v - δ₀ • u‖ < P₀.data.δ - ‖δ₀ • u‖ := by
            rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hv).trans_le (min_le_right _ _)
          linarith [norm_sub_norm_le v (δ₀ • u)]
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun τ => ?_) (half_lt_self hε)
        change ‖P₀.data.geod (x₀, v) τ - P₀.data.geod (x₀, δ₀ • u) τ‖ ≤ ε / 2
        rw [P₀.data.hgeod_eq x₀ hx₀_δ v hv_δ τ, P₀.data.hgeod_eq x₀ hx₀_δ (δ₀ • u) hδu_δ τ,
          add_sub_add_left_eq_sub]
        have hsub_i := (intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (τ : ℝ)) (μ := MeasureTheory.volume)
            (f := fun s : ℝ => P₀.data.vel (x₀, v) (projUI s))
            (g := fun s : ℝ => P₀.data.vel (x₀, δ₀ • u) (projUI s))
            ((P₀.data.vel (x₀, v)).continuous.comp continuous_projUI |>.intervalIntegrable _ _)
            ((P₀.data.vel (x₀, δ₀ • u)).continuous.comp continuous_projUI |>.intervalIntegrable _ _)).symm
        rw [hsub_i]
        have hvn : ‖P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)‖ < ε / 2 := by
          rw [← dist_eq_norm]; exact hbd (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
        calc ‖∫ s in (0 : ℝ)..(τ : ℝ), (P₀.data.vel (x₀, v) (projUI s) - P₀.data.vel (x₀, δ₀ • u) (projUI s))‖
            ≤ ‖P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)‖ * |(τ : ℝ) - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
                ContinuousMap.norm_coe_le_norm (P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)) (projUI s)
          _ ≤ ‖P₀.data.vel (x₀, v) - P₀.data.vel (x₀, δ₀ • u)‖ * 1 := by
              gcongr; rw [sub_zero, abs_of_nonneg τ.2.1]; exact τ.2.2
          _ ≤ ε / 2 := by linarith
      have hfor_lt : ∀ s ∈ Ico 0 (min δ₀ (dist p₀ x)),
          γ_lim s = e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀))) := by
        intro s hs
        have hs_lt_d : s < dist p₀ x := hs.2.trans_le (min_le_right _ _)
        have hs_le_δ : s ≤ δ₀ := hs.2.le.trans (min_le_left _ _)
        have h1 := hgT_tend (s / dist p₀ x) ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs_lt_d.le⟩
        have hev_le : ∀ᶠ k in atTop, s ≤ dist p₀ (xn (φ k)) :=
          hdn_tend.eventually (Ici_mem_nhds hs_lt_d)
        have hdiff : Tendsto (fun k => dist (γn (φ k) s) (gT (φ k) (s / dist p₀ x))) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa [div_mul_cancel₀ _ hd_pos.ne'] using ((tendsto_const_nhds (x := s)).sub (hdn_tend.const_mul (s / dist p₀ x))).abs)
            (Eventually.of_forall fun _ => dist_nonneg) ?_
          filter_upwards [hev_le] with k hk
          exact (hγnd (φ k) s ⟨hs.1, hk⟩ _ ⟨mul_nonneg (div_nonneg hs.1 hd_pos.le) dist_nonneg,
            by exact mul_le_of_le_one_left dist_nonneg ((div_le_one hd_pos).mpr hs_lt_d.le)⟩).le
        have hlim_γs : Tendsto (fun k => γn (φ k) s) atTop (𝓝 (γ_lim s)) :=
          tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
            tendsto_const_nhds (by simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp h1))
            (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun k => dist_triangle _ _ _))
        have hlim_rhs : Tendsto (fun k => e₀.symm (P₀.data.geod (x₀, δ₀ • un (φ k)) (projUI (s / δ₀))))
            atTop (𝓝 (e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀))))) := by
          have hev_ev := (evalCM (E := E) (projUI (s / δ₀))).continuous.continuousAt.tendsto.comp
            (hgeod_cont.tendsto.comp ((hun.comp hφ_mono.tendsto_atTop).const_smul δ₀))
          exact (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds
            (P₀.data.hgeod_mem x₀ hx₀_δ (δ₀ • u) hδu_δ _))).tendsto.comp hev_ev
        have heq_ev : (fun k => γn (φ k) s) =ᶠ[atTop]
            (fun k => e₀.symm (P₀.data.geod (x₀, δ₀ • un (φ k)) (projUI (s / δ₀)))) := by
          filter_upwards [hev_le] with k hk
          exact hγni (φ k) s ⟨hs.1, le_min hs_le_δ hk⟩
        exact tendsto_nhds_unique hlim_γs (hlim_rhs.congr' heq_ev.symm)
      rcases ht.2.eq_or_lt with hteq | htlt
      · let tm : ℕ → ℝ := fun k => t * (1 - 1 / ((k : ℝ) + 2))
        have htm_mem : ∀ k, tm k ∈ Ico 0 (min δ₀ (dist p₀ x)) := fun k => by
          have hpos_m : 0 < min δ₀ (dist p₀ x) := lt_min hδ₀ hd_pos
          have hf1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            linarith
          have hf2 : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
          dsimp only [tm]; rw [hteq]
          exact ⟨by nlinarith, by nlinarith⟩
        have htm_tend : Tendsto tm atTop (𝓝 t) := by
          have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
              change 1 / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 2); push_cast; ring
          simpa [tm] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul t
        have hγ_c : ContinuousOn γ_lim (Icc 0 (dist p₀ x)) :=
          (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs r hr => by
            have hs' : s / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
            have hr' : r / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hd_pos.le, (div_le_one hd_pos).mpr hr.2⟩
            have hlhs := (hgT_tend (s / dist p₀ x) hs').dist (hgT_tend (r / dist p₀ x) hr')
            have hrhs : Tendsto (fun k => dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (r / dist p₀ x)))
                atTop (𝓝 |s - r|) := by
              have hEq : ∀ k, dist (gT (φ k) (s / dist p₀ x)) (gT (φ k) (r / dist p₀ x)) =
                  |(s - r) / dist p₀ x| * dist p₀ (xn (φ k)) := fun k => by
                have hdn := dist_nonneg (x := p₀) (y := xn (φ k))
                rw [hγnd (φ k) _ ⟨mul_nonneg hs'.1 hdn, by nlinarith [hs'.2]⟩ _ ⟨mul_nonneg hr'.1 hdn, by nlinarith [hr'.2]⟩,
                  ← sub_mul, abs_mul, abs_of_nonneg hdn, ← sub_div]
              have hh := hdn_tend.const_mul |(s - r) / dist p₀ x|
              rw [abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne'] at hh
              exact hh.congr fun k => by rw [hEq k, abs_div, abs_of_pos hd_pos]
            simp [γ_lim, tendsto_nhds_unique hlhs hrhs, Real.dist_eq]).continuousOn
        have hl := (hγ_c.continuousWithinAt ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htm_tend
            (Eventually.of_forall fun k => ⟨(htm_mem k).1, (htm_mem k).2.le.trans (min_le_right _ _)⟩))
        have hr_c : ContinuousAt (fun s : ℝ => e₀.symm (P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀)))) t :=
          (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds
            (P₀.data.hgeod_mem x₀ hx₀_δ (δ₀ • u) hδu_δ _))).comp
            (f := fun s : ℝ => P₀.data.geod (x₀, δ₀ • u) (projUI (s / δ₀)))
            (((P₀.data.geod (x₀, δ₀ • u)).continuous.comp
              (continuous_projUI.comp (continuous_id.div_const δ₀))).continuousAt)
        exact tendsto_nhds_unique hl ((hr_c.tendsto.comp htm_tend).congr fun k => (hfor_lt (tm k) (htm_mem k)).symm)
      · exact hfor_lt t ⟨ht.1, htlt⟩
  classical
  let U_uniq : Set M := {x : M | x ≠ p₀ ∧ ∃! u : E, MinDir p₀ P₀ δ₀ x u}
  let v₀ : M → E := fun x =>
    if h : x ∈ U_uniq then h.2.choose else 0
  have hv₀_spec : ∀ {x : M}, x ∈ U_uniq → MinDir p₀ P₀ δ₀ x (v₀ x) := fun hx => by
    simp only [v₀, hx, ↓reduceDIte]; exact hx.2.choose_spec.1
  have hv₀_uniq : ∀ {x : M} {u : E}, x ∈ U_uniq → MinDir p₀ P₀ δ₀ x u → u = v₀ x := fun {x} {u} hx hu => by
    simp only [v₀, hx, ↓reduceDIte]; exact hx.2.choose_spec.2 u hu
  have hU_uniq_meas : MeasurableSet U_uniq := by
    let B (n : ℕ) : Set M := {x : M | (1 / (n + 1 : ℝ)) ≤ dist p₀ x ∧
      ∃ u₁ u₂ : E, MinDir p₀ P₀ δ₀ x u₁ ∧ MinDir p₀ P₀ δ₀ x u₂ ∧ (1 / (n + 1 : ℝ)) ≤ ‖u₁ - u₂‖}
    have hB_closed : ∀ n, IsClosed (B n) := by
      intro n
      refine isSeqClosed_iff_isClosed.mp fun xn x hxn hxt => ?_
      have hx_ge : (1 / (n + 1 : ℝ)) ≤ dist p₀ x :=
        ge_of_tendsto (tendsto_const_nhds.dist hxt) (Eventually.of_forall fun k => (hxn k).1)
      choose u1 u2 hmd1 hmd2 hsep using fun k => (hxn k).2
      have hS_compact : IsCompact {u : E | gNorm P₀.G x₀ u = 1} := by
        obtain ⟨r_m, hr_m, m_lo, hm_lo, _, _, hcb_m, hbounds⟩ :=
          metricOp_bounds_on_ball hx₀Ω e₀.open_target P₀.hG_smooth.continuousOn P₀.hG_pos
        have hcl : IsClosed {u : E | gNorm P₀.G x₀ u = 1} :=
          isClosed_eq (Real.continuous_sqrt.comp (G₀.continuous.inner continuous_id)) continuous_const
        have hsub : {u : E | gNorm P₀.G x₀ u = 1} ⊆ Metric.closedBall (0 : E) (√m_lo)⁻¹ := by
          intro u hu
          rw [Metric.mem_closedBall, dist_zero_right]
          have hlow := (hbounds x₀ (Metric.mem_closedBall_self hr_m.le) u).1
          have hsq : ⟪G₀ u, u⟫ = 1 := by
            have := gNorm_sq (gNorm_nonneg_of_pos hG₀_pos u); rw [hu] at this; linarith
          have h1 : m_lo * ‖u‖ ^ 2 ≤ 1 := by have hG_eq : G₀ u = P₀.G x₀ u := rfl; rw [← hG_eq] at hlow; linarith
          have h2 : √m_lo * ‖u‖ ≤ 1 := by
            have := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_mul hm_lo.le, Real.sqrt_sq (norm_nonneg u), Real.sqrt_one] at this
          exact le_of_mul_le_mul_left (by simpa [mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_lo).ne'] using h2) (Real.sqrt_pos.mpr hm_lo)
        exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
      obtain ⟨v1, -, φ1, hφ1, hv1⟩ := hS_compact.tendsto_subseq (fun k => (hmd1 k).2.1)
      obtain ⟨v2, -, φ2, hφ2, hv2⟩ := hS_compact.tendsto_subseq (fun k => (hmd2 (φ1 k)).2.1)
      have hmd1_lim := hminDir_closed (by positivity) (fun k => (hxn (φ1 (φ2 k))).1)
        (fun k => hmd1 (φ1 (φ2 k))) (hxt.comp (hφ1.comp hφ2).tendsto_atTop) (hv1.comp hφ2.tendsto_atTop)
      have hmd2_lim := hminDir_closed (by positivity) (fun k => (hxn (φ1 (φ2 k))).1)
        (fun k => hmd2 (φ1 (φ2 k))) (hxt.comp (hφ1.comp hφ2).tendsto_atTop) hv2
      have hsep_lim : (1 / (n + 1 : ℝ)) ≤ ‖v1 - v2‖ :=
        ge_of_tendsto ((hv1.comp hφ2.tendsto_atTop).sub hv2 |>.norm)
          (Eventually.of_forall fun k => hsep (φ1 (φ2 k)))
      exact ⟨hx_ge, v1, v2, hmd1_lim, hmd2_lim, hsep_lim⟩
    have hEq : U_uniq = {p₀}ᶜ \ ⋃ n : ℕ, B n := by
      ext x; constructor
      · rintro ⟨hxne, u, _, hu_uniq⟩
        refine ⟨hxne, ?_⟩
        simp only [mem_iUnion, B, mem_ofPred_eq, not_exists, not_and, not_le]
        intro n _ u1 u2 h1 h2
        rw [hu_uniq u1 h1, hu_uniq u2 h2, sub_self, norm_zero]; positivity
      · rintro ⟨hxne, hnotB⟩
        refine ⟨hxne, ?_⟩
        obtain ⟨γ, hγ0, hγ1, hγd⟩ := exists_min_curve (m := m) p₀ x
        obtain ⟨u, hgn_u, hinit⟩ := hmin_has_dir hxne hγ0 hγ1 hγd
        refine ⟨u, ⟨hxne, hgn_u, γ, hγ0, hγ1, hγd, hinit⟩, fun u' hu' => ?_⟩
        by_contra hne
        have hpos1 : 0 < dist p₀ x := dist_pos.mpr (Ne.symm hxne)
        have hpos2 : 0 < ‖u' - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hpos1 hpos2)
        apply hnotB
        exact mem_iUnion.mpr ⟨n, (hn.trans_le (min_le_left _ _)).le, u', u, hu',
          ⟨hxne, hgn_u, γ, hγ0, hγ1, hγd, hinit⟩, (hn.trans_le (min_le_right _ _)).le⟩
    rw [hEq]
    exact (isClosed_singleton.measurableSet.compl).diff (MeasurableSet.iUnion fun n => (hB_closed n).measurableSet)
  have hv₀_contOn : ContinuousOn v₀ U_uniq := by
    intro x hx
    rw [ContinuousWithinAt, Filter.tendsto_def]
    intro s hs
    by_contra hnot
    have hseq : ∃ xn : ℕ → M, (∀ n, xn n ∈ U_uniq) ∧ Tendsto xn atTop (𝓝 x) ∧ (∀ n, v₀ (xn n) ∉ s) := by
      have : ∀ n : ℕ, ∃ y ∈ U_uniq, dist y x < 1 / (n + 1 : ℝ) ∧ v₀ y ∉ s := fun n => by
        by_contra h; push Not at h
        apply hnot
        exact mem_nhdsWithin.mpr ⟨Metric.ball x (1 / (n + 1 : ℝ)), Metric.isOpen_ball,
          Metric.mem_ball_self (by positivity), fun y hy => h y hy.2 hy.1⟩
      choose xn hxnU hxnd hxns using this
      exact ⟨xn, hxnU, Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun k hk => (hxnd k).trans_le (by
          have : (N : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
          exact (one_div_le_one_div (by positivity) (by positivity)).mpr this |>.trans hN.le)⟩, hxns⟩
    obtain ⟨xn, hxnU, hxt, hxns⟩ := hseq
    have hS_compact : IsCompact {u : E | gNorm P₀.G x₀ u = 1} := by
      obtain ⟨r_m, hr_m, m_lo, hm_lo, _, _, _, hbounds⟩ :=
        metricOp_bounds_on_ball hx₀Ω e₀.open_target P₀.hG_smooth.continuousOn P₀.hG_pos
      have hcl : IsClosed {u : E | gNorm P₀.G x₀ u = 1} :=
        isClosed_eq (Real.continuous_sqrt.comp (G₀.continuous.inner continuous_id)) continuous_const
      have hsub : {u : E | gNorm P₀.G x₀ u = 1} ⊆ Metric.closedBall (0 : E) (√m_lo)⁻¹ := by
        intro u hu
        rw [Metric.mem_closedBall, dist_zero_right]
        have hlow := (hbounds x₀ (Metric.mem_closedBall_self hr_m.le) u).1
        have hsq : ⟪G₀ u, u⟫ = 1 := by
          have := gNorm_sq (gNorm_nonneg_of_pos hG₀_pos u); rw [hu] at this; linarith
        have h2 : √m_lo * ‖u‖ ≤ 1 := by
          have := Real.sqrt_le_sqrt (show m_lo * ‖u‖ ^ 2 ≤ 1 by have hG_eq : G₀ u = P₀.G x₀ u := rfl; rw [← hG_eq] at hlow; linarith)
          rwa [Real.sqrt_mul hm_lo.le, Real.sqrt_sq (norm_nonneg u), Real.sqrt_one] at this
        exact le_of_mul_le_mul_left (by simpa [mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_lo).ne'] using h2) (Real.sqrt_pos.mpr hm_lo)
      exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
    obtain ⟨u, -, φ, hφ, hu_tend⟩ := hS_compact.tendsto_subseq (fun k => (hv₀_spec (hxnU k)).2.1)
    have hdx_pos : 0 < dist p₀ x := dist_pos.mpr hx.1.symm
    have hev_ge : ∀ᶠ k in atTop, dist p₀ x / 2 ≤ dist p₀ (xn (φ k)) :=
      ((tendsto_const_nhds.dist hxt).comp hφ.tendsto_atTop).eventually
        (Ici_mem_nhds (by linarith))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_ge
    have hmd_u := hminDir_closed (half_pos hdx_pos) (fun k => hK (k + K) (by omega))
      (fun k => hv₀_spec (hxnU (φ (k + K))))
      ((hxt.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat K))
      (hu_tend.comp (tendsto_add_atTop_nat K))
    have hu_eq : u = v₀ x := hv₀_uniq hx hmd_u
    rw [hu_eq] at hu_tend
    obtain ⟨k, hk⟩ := (hu_tend.eventually hs).exists
    exact hxns (φ k) hk
  have hv₀_meas : Measurable v₀ := by
    refine measurable_of_isOpen fun s hs => ?_
    have hsplit : v₀ ⁻¹' s = (U_uniq ∩ v₀ ⁻¹' s) ∪ (U_uniqᶜ ∩ v₀ ⁻¹' s) := by
      ext x; by_cases hx : x ∈ U_uniq <;> simp [hx]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · obtain ⟨O, hO, hEq⟩ := isOpen_induced_iff.mp (hs.preimage (continuousOn_iff_continuous_domRestrict.mp hv₀_contOn))
      have hEq' : U_uniq ∩ v₀ ⁻¹' s = U_uniq ∩ O := by
        ext x; constructor
        · rintro ⟨hx, hxs⟩
          have : (⟨x, hx⟩ : U_uniq) ∈ Subtype.val ⁻¹' O := by rwa [hEq]
          exact ⟨hx, this⟩
        · rintro ⟨hx, hxO⟩
          have : (⟨x, hx⟩ : U_uniq) ∈ (U_uniq.domRestrict v₀) ⁻¹' s := by rw [← hEq]; exact hxO
          exact ⟨hx, this⟩
      rw [hEq']; exact hU_uniq_meas.inter hO.measurableSet
    · by_cases h0 : (0 : E) ∈ s
      · have hEq : U_uniqᶜ ∩ v₀ ⁻¹' s = U_uniqᶜ := by
          ext x; constructor
          · exact And.left
          · intro hx; refine ⟨hx, ?_⟩; change (if h : x ∈ U_uniq then _ else (0 : E)) ∈ s; rw [dif_neg hx]; exact h0
        rw [hEq]; exact hU_uniq_meas.compl
      · have hEq : U_uniqᶜ ∩ v₀ ⁻¹' s = ∅ := by
          ext x; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false]
          rintro ⟨hx, hxs⟩; simp [v₀, hx] at hxs; exact h0 hxs
        rw [hEq]; exact MeasurableSet.empty
  have hμ_U_uniq_compl : μ U_uniqᶜ = 0 := by
    let pkg (z : M) : ChartPkg m M z := (exists_chartPkg m M z).some
    obtain ⟨S_cov, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : M => (pkg z).W)
      (fun z => (pkg z).hW_open) (fun z _ => mem_iUnion.mpr ⟨z, (pkg z).hz_W⟩)
    have hlocal_uniq : ∀ z : M, μ ((pkg z).W ∩ U_uniqᶜ) = 0 := by
      intro z
      let Pz := pkg z
      let ez := chartAt E z
      let g_z : E → ℝ := fun y => dist p₀ (ez.symm y)
      have hlip_g : LipschitzOnWith Pz.C_lip g_z (ez '' Pz.W) :=
        LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
          change |dist p₀ (ez.symm a) - dist p₀ (ez.symm b)| ≤ (Pz.C_lip : ℝ) * dist a b
          have h1 : |dist p₀ (ez.symm a) - dist p₀ (ez.symm b)| ≤ dist (ez.symm a) (ez.symm b) := by
            rw [dist_comm p₀, dist_comm p₀]; exact abs_dist_sub_le _ _ _
          exact h1.trans (Pz.hlip_symm.dist_le_mul a ha b hb)
      obtain ⟨g_ext, hg_ext_lip, hg_ext_eq⟩ := hlip_g.extend_real
      have hdiff_ae : ∀ᵐ y ∂(Measure.hausdorffMeasure (m : ℝ) : Measure E), DifferentiableAt ℝ g_ext y := by
        have hq : ∀ᵐ y ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E),
            DifferentiableAt ℝ g_ext y := hg_ext_lip.ae_differentiableAt
        rwa [finrank_euclideanSpace_fin] at hq
      have hW_img_open : IsOpen (ez '' Pz.W) := by
        have hEq : ez '' Pz.W = ez.target ∩ ez.symm ⁻¹' Pz.W := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨ez.map_source (Pz.hW_sub_U hw).1, by change ez.symm (ez w) ∈ Pz.W; rwa [ez.left_inv (Pz.hW_sub_U hw).1]⟩
          · rintro ⟨hy, hw⟩; exact ⟨ez.symm y, hw, ez.right_inv hy⟩
        rw [hEq]; exact ez.continuousOn_symm.isOpen_inter_preimage ez.open_target Pz.hW_open
      let N_euc : Set E := ez '' Pz.W ∩ {y : E | ¬ DifferentiableAt ℝ g_ext y}
      have hN_zero : Measure.hausdorffMeasure (m : ℝ) N_euc = 0 :=
        le_antisymm ((measure_mono inter_subset_right).trans_eq (ae_iff.mp hdiff_ae)) bot_le
      have hsub : Pz.W ∩ U_uniqᶜ ⊆ {p₀} ∪ ez.symm '' N_euc := by
        intro x ⟨hxW, hxnot⟩
        by_cases hxp : x = p₀
        · exact Or.inl hxp
        right
        refine ⟨ez x, ⟨mem_image_of_mem ez hxW, ?_⟩, ez.left_inv (Pz.hW_sub_U hxW).1⟩
        intro hdiff_ext
        have hxU : x ∈ Pz.U := Pz.hW_sub_U hxW
        have hgz_diff : DifferentiableAt ℝ g_z (ez x) := by
          refine hdiff_ext.congr_of_eventuallyEq ?_
          filter_upwards [hW_img_open.mem_nhds (mem_image_of_mem ez hxW)] with y hy
          exact hg_ext_eq hy
        apply hxnot
        refine ⟨hxp, ?_⟩
        obtain ⟨γ, hγ0, hγ1, hγd⟩ := exists_min_curve (m := m) p₀ x
        obtain ⟨u, hgn_u, hinit⟩ := hmin_has_dir hxp hγ0 hγ1 hγd
        refine ⟨u, ⟨hxp, hgn_u, γ, hγ0, hγ1, hγd, hinit⟩, fun u' hu' => ?_⟩
        obtain ⟨_, hgn_u', η, hη0, hη1, hηd, hηi⟩ := hu'
        have hd_pos : 0 < dist p₀ x := dist_pos.mpr (Ne.symm hxp)
        obtain ⟨ρ_x, hρ_x, hball_x⟩ := Metric.isOpen_iff.mp Pz.hU_open x hxU
        let δ_x : ℝ := min (dist p₀ x / 2) (ρ_x / 2)
        have hδ_x : 0 < δ_x := lt_min (half_pos hd_pos) (half_pos hρ_x)
        have hagree_on : ∀ δ ∈ Ioc (0 : ℝ) δ_x, γ (dist p₀ x - δ) = η (dist p₀ x - δ) := by
          intro δ hδ
          have hδ_lt_d : δ < dist p₀ x := by linarith [hδ.2, min_le_left (dist p₀ x / 2) (ρ_x / 2)]
          let p := γ (dist p₀ x - δ)
          let q := η (dist p₀ x - δ)
          have hpU : p ∈ Pz.U := hball_x (by
            rw [Metric.mem_ball, ← hγ1, hγd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; linarith [hδ.2, min_le_right (dist p₀ x / 2) (ρ_x / 2)])
          have hqU : q ∈ Pz.U := hball_x (by
            rw [Metric.mem_ball, ← hη1, hηd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; linarith [hδ.2, min_le_right (dist p₀ x / 2) (ρ_x / 2)])
          have hpx : dist p x = δ := by
            rw [← hγ1, hγd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; ring
          have hqx : dist q x = δ := by
            rw [← hη1, hηd _ ⟨by linarith, by linarith [hδ.1]⟩ _ ⟨hd_pos.le, le_rfl⟩,
              abs_of_neg (by linarith [hδ.1])]; ring
          have hp_ne : p ≠ x := fun he => hδ.1.ne' (by rw [← hpx, he, dist_self])
          have hq_ne : q ≠ x := fun he => hδ.1.ne' (by rw [← hqx, he, dist_self])
          have hgrad_eq : ∀ {a : M} (haU : a ∈ Pz.U) (hax_ne : a ≠ x) (hax : dist a x = δ),
              dist p₀ a + dist a x = dist p₀ x →
              fderiv ℝ g_z (ez x) =
                innerSL ℝ (Pz.G (ez x) (δ⁻¹ • Pz.data.vel (ez a, Pz.data.invMap (ez a) (ez x)) 1)) := by
            intro a haU hax_ne hax hsum
            let φ_a : E → ℝ := fun y => dist p₀ a + gNorm Pz.G (ez a) (Pz.data.invMap (ez a) y)
            have hle_ev : g_z ≤ᶠ[𝓝 (ez x)] φ_a := by
              filter_upwards [hW_img_open.mem_nhds (mem_image_of_mem ez hxW)] with y hy
              have hyU : ez.symm y ∈ Pz.U := Pz.hW_sub_U (by
                obtain ⟨w, hw, rfl⟩ := hy; rwa [ez.left_inv (Pz.hW_sub_U hw).1])
              have hda := (Pz.hdist_of_U a haU (ez.symm y) hyU).1
              rw [ez.right_inv (by obtain ⟨w, hw, rfl⟩ := hy; exact ez.map_source (Pz.hW_sub_U hw).1)] at hda
              change dist p₀ (ez.symm y) ≤ dist p₀ a + gNorm Pz.G (ez a) (Pz.data.invMap (ez a) y)
              rw [← hda]; exact dist_triangle p₀ a (ez.symm y)
            have heq_x : g_z (ez x) = φ_a (ez x) := by
              change dist p₀ (ez.symm (ez x)) = dist p₀ a + gNorm Pz.G (ez a) (Pz.data.invMap (ez a) (ez x))
              rw [ez.left_inv hxU.1, ← (Pz.hdist_of_U a haU x hxU).1, hsum]
            have hφ_fd : HasFDerivAt φ_a
                (innerSL ℝ (Pz.G (ez x) (δ⁻¹ • Pz.data.vel (ez a, Pz.data.invMap (ez a) (ez x)) 1))) (ez x) := by
              have h1 := hasFDerivAt_gNorm_invMap Pz.hG_pos Pz.hG_sym Pz.data haU.2
                (Pz.data.hr_sub_V (ez a) haU.2 (ez x) hxU.2).1 (fun he => hax_ne (ez.injOn haU.1 hxU.1 he.symm))
              have hgn_a : gNorm Pz.G (ez a) (Pz.data.invMap (ez a) (ez x)) = δ := by
                rw [← (Pz.hdist_of_U a haU x hxU).1, hax]
              rw [hgn_a] at h1
              exact h1.const_add (dist p₀ a)
            have hmin : IsLocalMin (fun y => φ_a y - g_z y) (ez x) := by
              filter_upwards [hle_ev] with y hy
              change φ_a (ez x) - g_z (ez x) ≤ φ_a y - g_z y
              rw [heq_x, sub_self]; linarith
            have h0 := hmin.fderiv_eq_zero
            have hsub_fd := hφ_fd.sub hgz_diff.hasFDerivAt
            change fderiv ℝ (φ_a - g_z) (ez x) = 0 at h0
            rw [hsub_fd.fderiv] at h0
            exact (sub_eq_zero.mp h0).symm
          have hfp := hgrad_eq hpU hp_ne hpx (by
            have h0p := hγd 0 ⟨le_rfl, hd_pos.le⟩ (dist p₀ x - δ) ⟨by linarith, by linarith [hδ.1]⟩
            rw [hγ0, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hδ_lt_d.le)] at h0p
            rw [h0p, hpx]; ring)
          have hfq := hgrad_eq hqU hq_ne hqx (by
            have h0q := hηd 0 ⟨le_rfl, hd_pos.le⟩ (dist p₀ x - δ) ⟨by linarith, by linarith [hδ.1]⟩
            rw [hη0, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hδ_lt_d.le)] at h0q
            rw [h0q, hqx]; ring)
          have hrev_p := (Pz.hrev_vel hxU hpU hp_ne.symm).1
          have hrev_q := (Pz.hrev_vel hxU hqU hq_ne.symm).1
          have hdiff_eq := hfp.symm.trans hfq
          rw [hrev_p, hrev_q] at hdiff_eq
          have hv_eq : Pz.data.invMap (ez x) (ez p) = Pz.data.invMap (ez x) (ez q) := by
            let dv := Pz.data.invMap (ez x) (ez p) - Pz.data.invMap (ez x) (ez q)
            have h0 : ⟪Pz.G (ez x) dv, dv⟫ = 0 := by
              have hval := congrArg (fun L : E →L[ℝ] ℝ => L dv) hdiff_eq
              simp only [map_smul, map_neg] at hval
              have hneg : ⟪Pz.G (ez x) (Pz.data.invMap (ez x) (ez p)), dv⟫ =
                  ⟪Pz.G (ez x) (Pz.data.invMap (ez x) (ez q)), dv⟫ := by
                have := mul_left_cancel₀ (inv_ne_zero hδ.1.ne') (neg_injective (by simpa [neg_mul] using hval))
                exact this
              simp only [dv, map_sub, inner_sub_left]; linarith
            by_contra hne
            exact (Pz.hG_pos (ez x) (ez.map_source hxU.1) dv (sub_ne_zero.mpr hne)).ne' h0
          have hez_eq : ez p = ez q := by
            rw [← Pz.data.hright_inv (ez x) hxU.2 (ez p) (Pz.data.hr_sub_V (ez x) hxU.2 (ez p) hpU.2).1,
              ← Pz.data.hright_inv (ez x) hxU.2 (ez q) (Pz.data.hr_sub_V (ez x) hxU.2 (ez q) hqU.2).1,
              hv_eq]
          exact ez.injOn hpU.1 hqU.1 hez_eq
        have hall_eq : ∀ r ∈ Icc 0 (dist p₀ x), γ r = η r :=
          global_nonbranching (m := m) hd_pos hδ_x (by linarith [min_le_left (dist p₀ x / 2) (ρ_x / 2)]) hγd hηd
            fun r hr => by
              by_cases hre : r = dist p₀ x
              · rw [hre, hγ1, hη1]
              · have := hagree_on (dist p₀ x - r) ⟨by linarith [lt_of_le_of_ne hr.2 hre], by linarith [hr.1]⟩
                simpa [sub_sub_cancel] using this
        have ht₁_pos : 0 < min δ₀ (dist p₀ x) := lt_min hδ₀ hd_pos
        have h1 := hinit (min δ₀ (dist p₀ x)) ⟨ht₁_pos.le, le_rfl⟩
        have h2 := hηi (min δ₀ (dist p₀ x)) ⟨ht₁_pos.le, le_rfl⟩
        rw [hall_eq _ ⟨ht₁_pos.le, min_le_right _ _⟩] at h1
        have hδu_δ := (hunit_δ u hgn_u.le δ₀ hδ₀.le le_rfl).1
        have hδu'_δ := (hunit_δ u' hgn_u'.le δ₀ hδ₀.le le_rfl).1
        have heq_g : P₀.data.geod (x₀, δ₀ • u) (projUI (min δ₀ (dist p₀ x) / δ₀)) =
            P₀.data.geod (x₀, δ₀ • u') (projUI (min δ₀ (dist p₀ x) / δ₀)) :=
          e₀.symm.injOn (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu_δ _) (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu'_δ _)
            (h1.symm.trans h2)
        have hlam : min δ₀ (dist p₀ x) / δ₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ht₁_pos.le hδ₀.le, (div_le_one hδ₀).mpr (min_le_left _ _)⟩
        have hexp_eq : P₀.data.expMap (x₀, min δ₀ (dist p₀ x) • u) =
            P₀.data.expMap (x₀, min δ₀ (dist p₀ x) • u') := by
          rw [show min δ₀ (dist p₀ x) • u = (min δ₀ (dist p₀ x) / δ₀) • (δ₀ • u) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            show min δ₀ (dist p₀ x) • u' = (min δ₀ (dist p₀ x) / δ₀) • (δ₀ • u') by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hexp_eq,
            P₀.data.hscale x₀ hx₀_δ _ hδu_δ _ hlam 1, P₀.data.hscale x₀ hx₀_δ _ hδu'_δ _ hlam 1]
          have hpeq : (⟨min δ₀ (dist p₀ x) / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) =
              projUI (min δ₀ (dist p₀ x) / δ₀) := Subtype.ext (by simp [projUI_of_mem hlam])
          rw [hpeq]; exact heq_g
        have hsm_eq : min δ₀ (dist p₀ x) • u = min δ₀ (dist p₀ x) • u' := by
          have h1' := P₀.data.hleft_inv x₀ hx₀_δ _ (hunit_δ u hgn_u.le _ ht₁_pos.le (min_le_left _ _)).1
          have h2' := P₀.data.hleft_inv x₀ hx₀_δ _ (hunit_δ u' hgn_u'.le _ ht₁_pos.le (min_le_left _ _)).1
          rw [← h1', hexp_eq, h2']
        exact smul_right_injective E ht₁_pos.ne' hsm_eq.symm
      refine le_antisymm ?_ bot_le
      calc μ (Pz.W ∩ U_uniqᶜ)
          ≤ μ ({p₀} ∪ ez.symm '' N_euc) := measure_mono hsub
        _ ≤ μ {p₀} + μ (ez.symm '' N_euc) := measure_union_le _ _
        _ = 0 + μ (ez.symm '' N_euc) := by rw [hμ_sing]
        _ ≤ 0 + (Pz.C_lip : ℝ≥0∞) ^ (m : ℝ) * Measure.hausdorffMeasure (m : ℝ) N_euc :=
            add_le_add_right ((Pz.hlip_symm.mono inter_subset_left).hausdorffMeasure_image_le (Nat.cast_nonneg m)) _
        _ = 0 := by rw [hN_zero, mul_zero, add_zero]
    have hcov : U_uniqᶜ ⊆ ⋃ z ∈ S_cov, (pkg z).W ∩ U_uniqᶜ := fun x hx => by
      obtain ⟨z, hz, hxW⟩ := mem_iUnion₂.mp (hS_cov (mem_univ x))
      exact mem_iUnion₂.mpr ⟨z, hz, hxW, hx⟩
    exact le_antisymm ((measure_mono hcov).trans ((measure_biUnion_finset_le S_cov _).trans_eq
      (Finset.sum_eq_zero fun z _ => hlocal_uniq z))) bot_le
  obtain ⟨u₁, u₂, hu1_sq, hu2_sq, hu12⟩ := exists_g_orthonormal_pair hm hG₀_sym hG₀_pos
  have hu21 : ⟪G₀ u₂, u₁⟫ = 0 := by rw [hG₀_sym]; exact hu12
  let ι : ℂ → E := fun z => z.re • u₁ + z.im • u₂
  have hι_inner : ∀ z w : ℂ, ⟪G₀ (ι z), ι w⟫ = z.re * w.re + z.im * w.im := fun z w => by
    simp only [ι, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hu1_sq, hu2_sq, hu12, hu21]
    ring
  have hι_gnorm : ∀ z : ℂ, gNorm P₀.G x₀ (ι z) = ‖z‖ := fun z => by
    unfold gNorm; rw [hι_inner z z, Complex.norm_eq_sqrt_sq_add_sq]; simp [sq]
  have hι_inj : Function.Injective ι := fun z w h => by
    have hsub : ι (z - w) = 0 := by
      change (z.re - w.re) • u₁ + (z.im - w.im) • u₂ = 0
      rw [sub_smul, sub_smul]
      have : (z.re • u₁ + z.im • u₂) - (w.re • u₁ + w.im • u₂) = 0 := sub_eq_zero.mpr h
      rw [← this]; abel
    have h0 := hι_inner (z - w) (z - w)
    rw [hsub, map_zero, inner_zero_left] at h0
    change 0 = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) at h0
    exact Complex.ext (by nlinarith) (by nlinarith)
  let ρ_d : ℝ := δ₀ / 2
  have hρ_d : 0 < ρ_d := half_pos hδ₀
  let s : ℕ → ℝ := fun k => ρ_d / (k + 1 : ℝ)
  have hs_pos : ∀ k, 0 < s k := fun k => by positivity
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    simpa [s, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ_d)
  let ψ : ℕ → ℂ → E := fun k z => (ρ_d * s k / (ρ_d + s k * ‖z‖)) • ι z
  let e_map : ℕ → ℂ → M := fun k z => e₀.symm (P₀.data.expMap (x₀, ψ k z))
  have hψ_gnorm : ∀ k z, gNorm P₀.G x₀ (ψ k z) < ρ_d := fun k z => by
    have hden : 0 < ρ_d + s k * ‖z‖ := by positivity
    simp only [ψ, gNorm_smul, abs_of_pos (div_pos (mul_pos hρ_d (hs_pos k)) hden), hι_gnorm]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [hs_pos k, norm_nonneg z]
  have hψ_δ : ∀ k z, ψ k z ∈ Metric.ball (0 : E) P₀.data.δ := fun k z => by
    have hgn : gNorm P₀.G x₀ (ψ k z) ≤ ρ_d := (hψ_gnorm k z).le
    have hsm : ψ k z = ρ_d • (ρ_d⁻¹ • ψ k z) := by simp [smul_smul, mul_inv_cancel₀ hρ_d.ne']
    rw [hsm]
    refine (hunit_δ (ρ_d⁻¹ • ψ k z) ?_ ρ_d hρ_d.le (by change δ₀ / 2 ≤ δ₀; linarith)).1
    simp only [gNorm_smul, abs_of_pos (inv_pos.mpr hρ_d)]
    exact (inv_mul_le_iff₀ hρ_d).mpr (by simpa using hgn)
  have he_cont : ∀ k, Continuous (e_map k) := fun k => by
    have hι_c : Continuous ι :=
      (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)
    have hψ_c : Continuous (ψ k) :=
      (continuous_const.div (continuous_const.add (continuous_const.mul continuous_norm))
        fun z => (by positivity : (0 : ℝ) < ρ_d + s k * ‖z‖).ne').smul hι_c
    exact continuous_iff_continuousAt.mpr fun z =>
      (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds
        (by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ (ψ k z) (hψ_δ k z) 1))).comp
        (ContinuousAt.comp (g := fun w => P₀.data.expMap (x₀, w)) (f := ψ k) (by
          exact (P₀.data.hexp_c1 x₀ hx₀_δ (ψ k z) (hψ_δ k z)).continuousAt) hψ_c.continuousAt)
  have he_inj : ∀ k, Function.Injective (e_map k) := fun k z w heq => by
    have h1 := P₀.data.hgeod_mem x₀ hx₀_δ (ψ k z) (hψ_δ k z) 1
    have h2 := P₀.data.hgeod_mem x₀ hx₀_δ (ψ k w) (hψ_δ k w) 1
    have hexp_eq : P₀.data.expMap (x₀, ψ k z) = P₀.data.expMap (x₀, ψ k w) :=
      e₀.symm.injOn (by rw [P₀.data.hexp_eq]; exact h1) (by rw [P₀.data.hexp_eq]; exact h2) heq
    have hψ_eq : ψ k z = ψ k w := by
      have l1 := P₀.data.hleft_inv x₀ hx₀_δ (ψ k z) (hψ_δ k z)
      have l2 := P₀.data.hleft_inv x₀ hx₀_δ (ψ k w) (hψ_δ k w)
      rw [← l1, hexp_eq, l2]
    have hgn_eq : gNorm P₀.G x₀ (ψ k z) = gNorm P₀.G x₀ (ψ k w) := congrArg (gNorm P₀.G x₀) hψ_eq
    have hnorm_eq : ‖z‖ = ‖w‖ := by
      have hd1 : 0 < ρ_d + s k * ‖z‖ := by positivity
      have hd2 : 0 < ρ_d + s k * ‖w‖ := by positivity
      simp only [ψ, gNorm_smul, abs_of_pos (div_pos (mul_pos hρ_d (hs_pos k)) hd1),
        abs_of_pos (div_pos (mul_pos hρ_d (hs_pos k)) hd2), hι_gnorm] at hgn_eq
      have : ρ_d * s k * ‖z‖ * (ρ_d + s k * ‖w‖) = ρ_d * s k * ‖w‖ * (ρ_d + s k * ‖z‖) := by
        have h1 : (ρ_d * s k / (ρ_d + s k * ‖z‖)) * ‖z‖ = ρ_d * s k * ‖z‖ / (ρ_d + s k * ‖z‖) := by ring
        have h2 : (ρ_d * s k / (ρ_d + s k * ‖w‖)) * ‖w‖ = ρ_d * s k * ‖w‖ / (ρ_d + s k * ‖w‖) := by ring
        rw [h1, h2] at hgn_eq
        exact (div_eq_div_iff hd1.ne' hd2.ne').mp (by simpa [mul_div_assoc] using hgn_eq)
      have : ρ_d * s k * ρ_d * (‖z‖ - ‖w‖) = 0 := by linarith
      have hcne : ρ_d * s k * ρ_d ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp this).resolve_left hcne]
    have hc_pos : 0 < ρ_d * s k / (ρ_d + s k * ‖z‖) := by positivity
    rw [show ψ k w = (ρ_d * s k / (ρ_d + s k * ‖z‖)) • ι w by simp [ψ, hnorm_eq]] at hψ_eq
    exact hι_inj (smul_right_injective E hc_pos.ne' hψ_eq)
  have hψ_div_tend : ∀ v : ℂ,
      Tendsto (fun p : ℕ × ℂ => (s p.1)⁻¹ • ψ p.1 p.2) (atTop ×ˢ 𝓝 v) (𝓝 (ι v)) := by
    intro v
    have hsc : Tendsto (fun p : ℕ × ℂ => ρ_d / (ρ_d + s p.1 * ‖p.2‖)) (atTop ×ˢ 𝓝 v) (𝓝 1) := by
      have h0 : Tendsto (fun p : ℕ × ℂ => s p.1 * ‖p.2‖) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
        simpa using (hs_tend.comp tendsto_fst).mul (continuous_norm.continuousAt.tendsto.comp tendsto_snd)
      have ht := (tendsto_const_nhds (x := ρ_d)).div ((tendsto_const_nhds (x := ρ_d)).add h0) (by simpa using hρ_d.ne')
      rw [add_zero, div_self hρ_d.ne'] at ht
      exact ht
    have hι_c : Continuous ι :=
      (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)
    have hιt : Tendsto (fun p : ℕ × ℂ => ι p.2) (atTop ×ˢ 𝓝 v) (𝓝 (ι v)) :=
      hι_c.continuousAt.tendsto.comp tendsto_snd
    refine (by simpa using hsc.smul hιt : Tendsto _ _ (𝓝 (ι v))).congr fun p => ?_
    simp only [ψ, smul_smul]; congr 1
    have hd : ρ_d + s p.1 * ‖p.2‖ ≠ 0 := by positivity
    field_simp [(hs_pos p.1).ne', hd]
  have hfirst_var : ∀ {x : M}, x ∈ U_uniq → ∀ v : ℂ,
      Tendsto (fun p : ℕ × ℂ => (dist x (e_map p.1 p.2) - dist x p₀) / s p.1)
        (atTop ×ˢ 𝓝 v) (𝓝 (-⟪G₀ (v₀ x), ι v⟫)) := by
    intro x hx v
    have hx_ne : x ≠ p₀ := hx.1
    have hd_pos : 0 < dist p₀ x := dist_pos.mpr hx_ne.symm
    obtain ⟨_, hgn_v0, γx, hγx0, hγx1, hγxd, hγxi⟩ := hv₀_spec hx
    let δ_f : ℝ := min (dist p₀ x / 2) (ρ_d / 2)
    have hδ_f : 0 < δ_f := lt_min (half_pos hd_pos) (half_pos hρ_d)
    let p_pt : M := γx δ_f
    let p_e : E := e₀ p_pt
    have hδf_le_d : δ_f ≤ dist p₀ x := by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2), hd_pos]
    have hδf_le_ρ : δ_f ≤ ρ_d / 2 := min_le_right (dist p₀ x / 2) (ρ_d / 2)
    have hρ_def : ρ_d = δ₀ / 2 := rfl
    have hδf_le_δ0 : δ_f ≤ δ₀ := by linarith
    have hp_W : p_pt ∈ P₀.W := hδ₀_W p_pt (by
      have := hγxd 0 ⟨le_rfl, hd_pos.le⟩ δ_f ⟨hδ_f.le, hδf_le_d⟩
      rw [hγx0, zero_sub, abs_neg, abs_of_pos hδ_f] at this; rw [this]; exact hδf_le_δ0)
    have hp_U : p_pt ∈ P₀.U := P₀.hW_sub_U hp_W
    have hp_ne : p_pt ≠ p₀ := fun he => hδ_f.ne' (by
      have := hγxd 0 ⟨le_rfl, hd_pos.le⟩ δ_f ⟨hδ_f.le, hδf_le_d⟩
      rw [hγx0, show γx δ_f = p_pt from rfl, he, dist_self, zero_sub, abs_neg, abs_of_pos hδ_f] at this; exact this.symm)
    have hp_r : p_e ∈ Metric.ball x₀ P₀.data.r := hp_U.2
    have hvel_p_x0 : (gNorm P₀.G p_e (P₀.data.invMap p_e x₀))⁻¹ • P₀.data.vel (p_e, P₀.data.invMap p_e x₀) 1 =
        -(v₀ x) := by
      have hrev := (P₀.hrev_vel P₀.hz_U hp_U hp_ne.symm).1
      have hinv_0p : P₀.data.invMap x₀ p_e = δ_f • v₀ x := by
        have h1 := hγxi δ_f ⟨hδ_f.le, le_min hδf_le_δ0 hδf_le_d⟩
        have hlam : δ_f / δ₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hδ_f.le hδ₀.le, (div_le_one hδ₀).mpr hδf_le_δ0⟩
        have hδu_δ := (hunit_δ (v₀ x) hgn_v0.le δ₀ hδ₀.le le_rfl).1
        have hsm_δ := (hunit_δ (v₀ x) hgn_v0.le δ_f hδ_f.le hδf_le_δ0).1
        have hexp : P₀.data.expMap (x₀, δ_f • v₀ x) = p_e := by
          rw [show δ_f • v₀ x = (δ_f / δ₀) • (δ₀ • v₀ x) by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hscale x₀ hx₀_δ _ hδu_δ _ hlam 1]
          have hpeq : (⟨δ_f / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (δ_f / δ₀) :=
            Subtype.ext (by simp [projUI_of_mem hlam])
          rw [hpeq, ← e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu_δ _), ← h1]
        rw [← hexp, P₀.data.hleft_inv x₀ hx₀_δ _ hsm_δ]
      have hgn_px : gNorm P₀.G p_e (P₀.data.invMap p_e x₀) = δ_f := by
        rw [← (P₀.hdist_of_U p_pt hp_U p₀ P₀.hz_U).1, dist_comm, ← hγx0,
          hγxd 0 ⟨le_rfl, hd_pos.le⟩ δ_f ⟨hδ_f.le, by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]⟩,
          zero_sub, abs_neg, abs_of_pos hδ_f]
      rw [hgn_px, hrev, hinv_0p, smul_neg, smul_smul, inv_mul_cancel₀ hδ_f.ne', one_smul]
    let h_dist (q w : E) : ℝ := gNorm P₀.G q (P₀.data.invMap q (P₀.data.expMap (x₀, w)))
    let grad_h (q w : E) : E →L[ℝ] ℝ :=
      let q_end := P₀.data.expMap (x₀, w)
      let ξ := P₀.data.invMap q q_end
      let uRad := (gNorm P₀.G q ξ)⁻¹ • P₀.data.vel (q, ξ) 1
      (innerSL ℝ (P₀.G q_end uRad)).comp (fderiv ℝ (fun w' => P₀.data.expMap (x₀, w')) w)
    have hgrad_0 : grad_h p_e 0 = -innerSL ℝ (G₀ (v₀ x)) := by
      simp only [grad_h, P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
      rw [show (fun w' => P₀.data.geod (x₀, w') 1) = (fun w' => P₀.data.expMap (x₀, w')) from funext fun w' => (P₀.data.hexp_eq x₀ w').symm,
        P₀.data.hDf_zero x₀ hx₀_δ, ContinuousLinearMap.comp_id, hvel_p_x0, map_neg]
      ext u; simp [innerSL_apply_apply]; rfl
    have hgrad_cont : ContinuousAt (Function.uncurry grad_h) (p_e, (0 : E)) := by
      have hp_V0 := (P₀.data.hr_sub_V p_e hp_r x₀ hx₀_r).1
      have hξ0_lt := P₀.data.hinv_lt p_e hp_r x₀ hp_V0
      have hξ0_δ := P₀.data.hball_sub_δ p_e hp_r _ hξ0_lt.le
      have hqend_c : ContinuousAt (fun qw : E × E => P₀.data.expMap (x₀, qw.2)) (p_e, 0) :=
        (P₀.data.hexp_c1_joint x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt.comp
          (f := fun qw : E × E => (x₀, qw.2)) (continuousAt_const.prodMk continuousAt_snd)
      have hξ_c : ContinuousAt (fun qw : E × E => P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))) (p_e, 0) :=
        ContinuousAt.comp (g := Function.uncurry P₀.data.invMap)
          (f := fun qw : E × E => (qw.1, P₀.data.expMap (x₀, qw.2)))
          (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using (P₀.data.hinv_c1_joint p_e hp_r x₀ hp_V0).continuousAt)
          (continuousAt_fst.prodMk hqend_c)
      have hgn_pos : 0 < gNorm P₀.G p_e (P₀.data.invMap p_e x₀) := by
        rw [← (P₀.hdist_of_U p_pt hp_U p₀ P₀.hz_U).1]; exact dist_pos.mpr hp_ne
      have hgn_c : ContinuousAt (fun qw : E × E =>
          gNorm P₀.G qw.1 (P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2)))) (p_e, 0) :=
        Real.continuous_sqrt.continuousAt.comp
          (((P₀.hG_smooth.continuousOn.continuousAt (e₀.open_target.mem_nhds (e₀.map_source hp_U.1))).comp
            (f := Prod.fst) continuousAt_fst |>.clm_apply hξ_c).inner hξ_c)
      have hvel_c : ContinuousAt (fun qw : E × E =>
          P₀.data.vel (qw.1, P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))) 1) (p_e, 0) :=
        (evalCM (E := E) (1 : UI)).continuous.continuousAt.comp
          (ContinuousAt.comp (g := P₀.data.vel)
            (f := fun qw : E × E => (qw.1, P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))))
            (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using
              (P₀.data.hvel_c1_joint p_e (Metric.ball_subset_ball P₀.data.hr_le_δ hp_r) _ hξ0_δ).continuousAt)
            (continuousAt_fst.prodMk hξ_c))
      have hgn_pos' : gNorm P₀.G (p_e, (0 : E)).1 (P₀.data.invMap (p_e, (0 : E)).1 (P₀.data.expMap (x₀, (p_e, (0 : E)).2))) ≠ 0 := by
        simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using hgn_pos.ne'
      have huRad_c : ContinuousAt (fun qw : E × E =>
          (gNorm P₀.G qw.1 (P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))))⁻¹ •
          P₀.data.vel (qw.1, P₀.data.invMap qw.1 (P₀.data.expMap (x₀, qw.2))) 1) (p_e, 0) :=
        (hgn_c.inv₀ hgn_pos').smul hvel_c
      have hGend_c : ContinuousAt (fun qw : E × E =>
          P₀.G (P₀.data.expMap (x₀, qw.2))) (p_e, 0) :=
        ContinuousAt.comp (g := P₀.G) (f := fun qw : E × E => P₀.data.expMap (x₀, qw.2))
          (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using
            P₀.hG_smooth.continuousOn.continuousAt (e₀.open_target.mem_nhds hx₀Ω)) hqend_c
      have hDexp_c : ContinuousAt (fun qw : E × E =>
          fderiv ℝ (fun w' => P₀.data.expMap (x₀, w')) qw.2) (p_e, 0) :=
        ContinuousAt.comp (g := fun w => fderiv ℝ (fun w' => P₀.data.expMap (x₀, w')) w)
          (f := Prod.snd)
          ((P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt_fderiv one_ne_zero)
          continuousAt_snd
      exact ((innerSL ℝ (E := E)).continuous.continuousAt.comp (hGend_c.clm_apply huRad_c)).clm_comp hDexp_c
    have hdiff_mvt : ∀ {qn : E} {wn : E},
        qn ∈ Metric.ball x₀ P₀.data.r → wn ∈ Metric.ball (0 : E) P₀.data.δ →
        (∀ t ∈ Icc (0 : ℝ) 1,
          P₀.data.expMap (x₀, t • wn) ∈ P₀.data.expMap '' (({qn} : Set E) ×ˢ {v | ⟪P₀.G qn v, v⟫ < P₀.data.ε ^ 2}) ∧
          P₀.data.expMap (x₀, t • wn) ≠ qn) →
        ∃ t ∈ Icc (0 : ℝ) 1, h_dist qn wn - h_dist qn 0 = grad_h qn (t • wn) wn := by
      intro qn wn hqn hwn hseg
      have hder : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => h_dist qn (s • wn)) (grad_h qn (t • wn) wn) t := by
        intro t ht
        have htw : t • wn ∈ Metric.ball (0 : E) P₀.data.δ := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          have hlt : ‖wn‖ < P₀.data.δ := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hwn
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hlt)
        have h1 := hasFDerivAt_gNorm_invMap P₀.hG_pos P₀.hG_sym P₀.data hqn (hseg t ht).1 (hseg t ht).2
        have h2 := ((P₀.data.hexp_c1 x₀ hx₀_δ (t • wn) htw).differentiableAt one_ne_zero).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => s • wn) wn t := by
          simpa using (hasDerivAt_id t).smul_const wn
        simpa [h_dist, grad_h, Function.comp_def] using (h1.comp (t • wn) h2).comp_hasDerivAt t hline
      obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope (fun s : ℝ => h_dist qn (s • wn)) zero_lt_one
        (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hder s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
      rw [(hder t (Ioo_subset_Icc_self ht)).deriv, sub_zero, div_one, one_smul, zero_smul] at heq
      exact heq.symm
    have hupper : ∀ ε > 0, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v,
        (dist x (e_map p.1 p.2) - dist x p₀) / s p.1 < -⟪G₀ (v₀ x), ι v⟫ + ε := by
      intro ε hε
      obtain ⟨δg, hδg, hgrad_bd⟩ := Metric.continuousAt_iff.mp hgrad_cont
        (ε / (2 * (‖ι v‖ + 1))) (by positivity)
      have hψ_small : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v, ‖ψ p.1 p.2‖ < min δg P₀.data.δ ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            P₀.data.expMap (x₀, t • ψ p.1 p.2) ∈ P₀.data.expMap '' (({p_e} : Set E) ×ˢ {w | ⟪P₀.G p_e w, w⟫ < P₀.data.ε ^ 2}) ∧
            P₀.data.expMap (x₀, t • ψ p.1 p.2) ≠ p_e) := by
        have hψ0 : Tendsto (fun p : ℕ × ℂ => ψ p.1 p.2) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
          have := (hs_tend.comp tendsto_fst).smul (hψ_div_tend v)
          rw [zero_smul] at this
          exact this.congr fun p => by simp [smul_smul, mul_inv_cancel₀ (hs_pos p.1).ne']
        have hopen_t : IsOpen (P₀.data.expMap '' (({p_e} : Set E) ×ˢ {w | ⟪P₀.G p_e w, w⟫ < P₀.data.ε ^ 2}) \ {p_e}) :=
          (P₀.data.hopen_V p_e hp_r).sdiff isClosed_singleton
        have hmem0 : x₀ ∈ P₀.data.expMap '' (({p_e} : Set E) ×ˢ {w | ⟪P₀.G p_e w, w⟫ < P₀.data.ε ^ 2}) \ {p_e} :=
          ⟨(P₀.data.hr_sub_V p_e hp_r x₀ hx₀_r).1, fun he => hp_ne (e₀.injOn hp_U.1 (mem_chart_source E p₀) he.symm)⟩
        obtain ⟨δ_o, hδ_o, hball_o⟩ := Metric.isOpen_iff.mp hopen_t x₀ hmem0
        have hexp_c : ContinuousAt (fun w : E => P₀.data.expMap (x₀, w)) 0 :=
          (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt
        have hexp_0 : P₀.data.expMap (x₀, 0) = x₀ := by rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
        obtain ⟨δ_e, hδ_e, hball_e⟩ := Metric.continuousAt_iff.mp hexp_c δ_o hδ_o
        filter_upwards [hψ0.eventually (Metric.ball_mem_nhds 0 (lt_min (lt_min hδg P₀.data.hδ) hδ_e))] with p hp
        have hnorm : ‖ψ p.1 p.2‖ < min (min δg P₀.data.δ) δ_e := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hp
        refine ⟨hnorm.trans_le (min_le_left _ _), fun t ht => ?_⟩
        have htn : dist (t • ψ p.1 p.2) 0 < δ_e := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt
            (by simpa using hnorm.trans_le (min_le_right _ _))
        exact hball_o (by simpa [hexp_0] using hball_e htn)
      have hdiv_close : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v,
          ‖(s p.1)⁻¹ • ψ p.1 p.2 - ι v‖ < min 1 (ε / (2 * (‖grad_h p_e 0‖ + 1))) :=
        (hψ_div_tend v).eventually (Metric.ball_mem_nhds _ (by positivity))
      filter_upwards [hψ_small, hdiv_close] with p ⟨hψn, hseg⟩ hdiv
      obtain ⟨t, ht, hmvt⟩ := hdiff_mvt hp_r (by rw [Metric.mem_ball, dist_zero_right]; exact hψn.trans_le (min_le_right _ _)) hseg
      have htri : dist x (e_map p.1 p.2) - dist x p₀ ≤ h_dist p_e (ψ p.1 p.2) - h_dist p_e 0 := by
        have hxp : dist x p_pt + dist p_pt p₀ = dist x p₀ := by
          rw [dist_comm x p_pt, dist_comm p_pt p₀, dist_comm x p₀, ← hγx0, ← hγx1,
            hγxd _ ⟨hδ_f.le, by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]⟩ _ ⟨hd_pos.le, le_rfl⟩,
            hγxd 0 ⟨le_rfl, hd_pos.le⟩ _ ⟨hδ_f.le, by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]⟩,
            hγxd 0 ⟨le_rfl, hd_pos.le⟩ _ ⟨hd_pos.le, le_rfl⟩,
            abs_of_neg (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]),
            abs_of_neg (by linarith [hδ_f]), abs_of_neg (by linarith [hd_pos])]; ring
        have h0 : dist p_pt p₀ = h_dist p_e 0 := by
          simp only [h_dist, P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
          exact (P₀.hdist_of_U p_pt hp_U p₀ P₀.hz_U).1
        have hw : dist p_pt (e_map p.1 p.2) = h_dist p_e (ψ p.1 p.2) := by
          have hmemV := (hseg 1 (right_mem_Icc.mpr zero_le_one)).1; simp only [one_smul] at hmemV
          have hlt_ε : dist p_pt (e_map p.1 p.2) < P₀.data.ε := by
            have h1 := (P₀.hrad_dist p_e hp_r (P₀.data.invMap p_e (P₀.data.expMap (x₀, ψ p.1 p.2)))
              (P₀.data.hinv_lt p_e hp_r _ hmemV) 1 (right_mem_Icc.mpr zero_le_one)).1
            have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
            rw [e₀.left_inv hp_U.1, hp1, ← P₀.data.hexp_eq, P₀.data.hright_inv p_e hp_r _ hmemV, one_mul] at h1
            have h2 := P₀.data.hinv_lt p_e hp_r _ hmemV
            have h3 : gNorm P₀.G p_e (P₀.data.invMap p_e (P₀.data.expMap (x₀, ψ p.1 p.2))) < P₀.data.ε := by
              rw [← Real.sqrt_sq P₀.data.hε.le]
              exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (P₀.hG_pos p_e (e₀.map_source hp_U.1)) _) h2
            exact h1.trans_lt h3
          have hed := (P₀.hed_of_lt p_pt hp_U (e_map p.1 p.2) hlt_ε).2.2
          have hmemΩ : P₀.data.expMap (x₀, ψ p.1 p.2) ∈ e₀.target := by
            rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ (ψ p.1 p.2) (hψ_δ p.1 p.2) 1
          rw [e₀.right_inv hmemΩ] at hed
          exact hed
        linarith [dist_triangle x p_pt (e_map p.1 p.2)]
      have hquot : (h_dist p_e (ψ p.1 p.2) - h_dist p_e 0) / s p.1 =
          grad_h p_e (t • ψ p.1 p.2) ((s p.1)⁻¹ • ψ p.1 p.2) := by
        rw [hmvt, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
      have hgd : ‖grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0‖ < ε / (2 * (‖ι v‖ + 1)) := by
        have hd_p : dist (p_e, t • ψ p.1 p.2) (p_e, (0 : E)) < δg := by
          rw [Prod.dist_eq, dist_self]
          refine max_lt hδg ?_
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hψn.trans_le (min_le_left _ _))
        have hb := hgrad_bd hd_p
        change dist (grad_h p_e (t • ψ p.1 p.2)) (grad_h p_e 0) < _ at hb
        rwa [dist_eq_norm] at hb
      have hdiv_norm : ‖(s p.1)⁻¹ • ψ p.1 p.2‖ ≤ ‖ι v‖ + 1 := by
        have := norm_sub_norm_le ((s p.1)⁻¹ • ψ p.1 p.2) (ι v)
        linarith [hdiv.trans_le (min_le_left _ _)]
      have herr1 : |grad_h p_e (t • ψ p.1 p.2) ((s p.1)⁻¹ • ψ p.1 p.2) - grad_h p_e 0 ((s p.1)⁻¹ • ψ p.1 p.2)| < ε / 2 := by
        change ‖(grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0) ((s p.1)⁻¹ • ψ p.1 p.2)‖ < ε / 2
        calc ‖(grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0) ((s p.1)⁻¹ • ψ p.1 p.2)‖
            ≤ ‖grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0‖ * ‖(s p.1)⁻¹ • ψ p.1 p.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖grad_h p_e (t • ψ p.1 p.2) - grad_h p_e 0‖ * (‖ι v‖ + 1) :=
              mul_le_mul_of_nonneg_left hdiv_norm (norm_nonneg _)
          _ < (ε / (2 * (‖ι v‖ + 1))) * (‖ι v‖ + 1) :=
              mul_lt_mul_of_pos_right hgd (by positivity)
          _ = ε / 2 := by
              have hne : ‖ι v‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have herr2 : |grad_h p_e 0 ((s p.1)⁻¹ • ψ p.1 p.2) - grad_h p_e 0 (ι v)| < ε / 2 := by
        rw [← map_sub]
        calc ‖grad_h p_e 0 ((s p.1)⁻¹ • ψ p.1 p.2 - ι v)‖
            ≤ ‖grad_h p_e 0‖ * ‖(s p.1)⁻¹ • ψ p.1 p.2 - ι v‖ := ContinuousLinearMap.le_opNorm _ _
          _ < (‖grad_h p_e 0‖ + 1) * (ε / (2 * (‖grad_h p_e 0‖ + 1))) := by
              have hlt1 := hdiv.trans_le (min_le_right _ _)
              nlinarith [norm_nonneg (grad_h p_e 0), norm_nonneg ((s p.1)⁻¹ • ψ p.1 p.2 - ι v)]
          _ = ε / 2 := by
              have hne : ‖grad_h p_e 0‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hval : grad_h p_e 0 (ι v) = -⟪G₀ (v₀ x), ι v⟫ := by rw [hgrad_0]; simp [innerSL_apply_apply]
      have hle_q := div_le_div_of_nonneg_right htri (hs_pos p.1).le
      rw [hquot] at hle_q
      rw [abs_lt] at herr1 herr2
      linarith
    have hlower : ∀ ε > 0, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 v,
        -⟪G₀ (v₀ x), ι v⟫ - ε < (dist x (e_map p.1 p.2) - dist x p₀) / s p.1 := by
      intro ε hε
      by_contra hnot
      have hseq : ∃ (kn : ℕ → ℕ) (zn : ℕ → ℂ),
          Tendsto kn atTop atTop ∧ Tendsto zn atTop (𝓝 v) ∧
          ∀ n, (dist x (e_map (kn n) (zn n)) - dist x p₀) / s (kn n) ≤ -⟪G₀ (v₀ x), ι v⟫ - ε := by
        have hstep : ∀ n : ℕ, ∃ k ≥ n, ∃ z ∈ Metric.ball v (1 / (n + 1 : ℝ)),
            (dist x (e_map k z) - dist x p₀) / s k ≤ -⟪G₀ (v₀ x), ι v⟫ - ε := fun n => by
          by_contra h; push Not at h
          apply hnot
          refine Filter.eventually_iff.mpr (Filter.mem_prod_iff.mpr
            ⟨Ici n, Ici_mem_atTop n, Metric.ball v (1 / (n + 1 : ℝ)), Metric.ball_mem_nhds v (by positivity), ?_⟩)
          rintro ⟨k, z⟩ ⟨hk, hz⟩; exact h k hk z hz
        choose kn hkn zn hzn hle using hstep
        exact ⟨kn, zn, tendsto_atTop_mono hkn tendsto_id,
          Metric.tendsto_atTop.mpr fun r hr => by
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
            exact ⟨N, fun n hn => (hzn n).trans_le (by
              have : (N : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hn
              exact (one_div_le_one_div (by positivity) (by positivity)).mpr this |>.trans hN.le)⟩, hle⟩
      obtain ⟨kn, zn, hkn_t, hzn_t, hle_bad⟩ := hseq
      choose ηn hηn0 hηn1 hηnd using fun n => exists_min_curve (m := m) (e_map (kn n) (zn n)) x
      let L := Metric.diam (Set.univ : Set M)
      let hT (n : ℕ) (t : ℝ) : M := ηn n (t * dist (e_map (kn n) (zn n)) x)
      have hhT_lip : ∀ n, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, dist (hT n t₁) (hT n t₂) ≤ L * |t₁ - t₂| := by
        intro n t₁ ht₁ t₂ ht₂
        have hd_n := dist_nonneg (x := e_map (kn n) (zn n)) (y := x)
        rw [hηnd n _ ⟨mul_nonneg ht₁.1 hd_n, by nlinarith [ht₁.2]⟩ _ ⟨mul_nonneg ht₂.1 hd_n, by nlinarith [ht₂.2]⟩,
          ← sub_mul, abs_mul, abs_of_nonneg hd_n, mul_comm]
        exact mul_le_mul_of_nonneg_right (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)) (abs_nonneg _)
      obtain ⟨φ, hφ_mono, hT_lim, hhT_tend, _⟩ := exists_subseq_lipschitz Metric.diam_nonneg hT hhT_lip
      have hψ_tend0 : Tendsto (fun n => ψ (kn (φ n)) (zn (φ n))) atTop (𝓝 0) := by
        have ht1 := (hψ_div_tend v).comp ((hkn_t.comp hφ_mono.tendsto_atTop).prodMk (hzn_t.comp hφ_mono.tendsto_atTop))
        have ht2 := (hs_tend.comp (hkn_t.comp hφ_mono.tendsto_atTop)).smul ht1
        rw [zero_smul] at ht2
        exact ht2.congr fun n => by simp [smul_smul, mul_inv_cancel₀ (hs_pos _).ne']
      have he_tend0 : Tendsto (fun n => e_map (kn (φ n)) (zn (φ n))) atTop (𝓝 p₀) := by
        have hexp_t : Tendsto (fun n => P₀.data.expMap (x₀, ψ (kn (φ n)) (zn (φ n)))) atTop (𝓝 x₀) := by
          have h0 : P₀.data.expMap (x₀, 0) = x₀ := by rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
          have ht := (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt.tendsto.comp hψ_tend0
          rwa [h0] at ht
        have := (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀Ω)).tendsto.comp hexp_t
        rwa [e₀.left_inv (mem_chart_source E p₀)] at this
      have hdn_tend : Tendsto (fun n => dist (e_map (kn (φ n)) (zn (φ n))) x) atTop (𝓝 (dist p₀ x)) :=
        he_tend0.dist tendsto_const_nhds
      let η_lim : ℝ → M := fun t => hT_lim (t / dist p₀ x)
      have hη0 : η_lim 0 = p₀ := by
        have h1 := hhT_tend 0 (left_mem_Icc.mpr zero_le_one)
        simpa [η_lim, zero_div] using tendsto_nhds_unique h1 (by simpa [hT, hηn0] using he_tend0)
      have hη1 : η_lim (dist p₀ x) = x := by
        have h1 := hhT_tend 1 (right_mem_Icc.mpr zero_le_one)
        simpa [η_lim, div_self hd_pos.ne'] using tendsto_nhds_unique h1 (by simp [hT, hηn1])
      have hηd : ∀ t₁ ∈ Icc 0 (dist p₀ x), ∀ t₂ ∈ Icc 0 (dist p₀ x), dist (η_lim t₁) (η_lim t₂) = |t₁ - t₂| := by
        intro t₁ ht₁ t₂ ht₂
        have ht₁' : t₁ / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₁.1 hd_pos.le, (div_le_one hd_pos).mpr ht₁.2⟩
        have ht₂' : t₂ / dist p₀ x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₂.1 hd_pos.le, (div_le_one hd_pos).mpr ht₂.2⟩
        have hlhs := (hhT_tend _ ht₁').dist (hhT_tend _ ht₂')
        have hrhs := hdn_tend.const_mul |(t₁ - t₂) / dist p₀ x|
        rw [abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne'] at hrhs
        refine tendsto_nhds_unique hlhs (hrhs.congr fun n => ?_)
        have hd_n := dist_nonneg (x := e_map (kn (φ n)) (zn (φ n))) (y := x)
        dsimp only [hT]
        rw [hηnd (φ n) _ ⟨mul_nonneg ht₁'.1 hd_n, mul_le_of_le_one_left hd_n ht₁'.2⟩ _ ⟨mul_nonneg ht₂'.1 hd_n, mul_le_of_le_one_left hd_n ht₂'.2⟩,
          ← sub_mul, ← sub_div, abs_mul, abs_of_nonneg hd_n, abs_div, abs_of_pos hd_pos]
      obtain ⟨u_lim, hgn_ul, hinit_ul⟩ := hmin_has_dir hx_ne hη0 hη1 hηd
      have hul_eq : u_lim = v₀ x := hv₀_uniq hx ⟨hx_ne, hgn_ul, η_lim, hη0, hη1, hηd, hinit_ul⟩
      have hη_p : η_lim δ_f = p_pt := by
        have h1 := hinit_ul δ_f ⟨hδ_f.le, le_min (by linarith [min_le_right (dist p₀ x / 2) (ρ_d / 2)])
          (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)])⟩
        have h2 := hγxi δ_f ⟨hδ_f.le, le_min (by linarith [min_le_right (dist p₀ x / 2) (ρ_d / 2)])
          (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)])⟩
        rw [hul_eq] at h1; exact h1.trans h2.symm
      have hδf_lt_d : δ_f < dist p₀ x := lt_of_le_of_lt (min_le_left (dist p₀ x / 2) (ρ_d / 2)) (half_lt_self hd_pos)
      have hp_n_tend : Tendsto (fun n => ηn (φ n) δ_f) atTop (𝓝 p_pt) := by
        have h1 : Tendsto (fun n => hT (φ n) (δ_f / dist p₀ x)) atTop (𝓝 p_pt) := by
          rw [← hη_p]; exact hhT_tend (δ_f / dist p₀ x) ⟨div_nonneg hδ_f.le hd_pos.le,
            (div_le_one hd_pos).mpr hδf_lt_d.le⟩
        have hev_le : ∀ᶠ n in atTop, δ_f ≤ dist (e_map (kn (φ n)) (zn (φ n))) x :=
          hdn_tend.eventually (Ici_mem_nhds hδf_lt_d)
        have hdiff : Tendsto (fun n => dist (ηn (φ n) δ_f) (hT (φ n) (δ_f / dist p₀ x))) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa [div_mul_cancel₀ _ hd_pos.ne'] using ((tendsto_const_nhds (x := δ_f)).sub (hdn_tend.const_mul (δ_f / dist p₀ x))).abs)
            (Eventually.of_forall fun _ => dist_nonneg) ?_
          filter_upwards [hev_le] with n hn
          exact (hηnd (φ n) δ_f ⟨hδ_f.le, hn⟩ _
            ⟨mul_nonneg (div_nonneg hδ_f.le hd_pos.le) dist_nonneg,
             mul_le_of_le_one_left dist_nonneg ((div_le_one hd_pos).mpr hδf_lt_d.le)⟩).le
        exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (by simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp h1))
          (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun n => dist_triangle _ _ _))
      have hpe_n_tend : Tendsto (fun n => e₀ (ηn (φ n) δ_f)) atTop (𝓝 p_e) :=
        (e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds hp_U.1)).tendsto.comp hp_n_tend
      have hdiv_n := (hψ_div_tend v).comp ((hkn_t.comp hφ_mono.tendsto_atTop).prodMk (hzn_t.comp hφ_mono.tendsto_atTop))
      obtain ⟨δg, hδg, hgrad_bd⟩ := Metric.continuousAt_iff.mp hgrad_cont
        (ε / (2 * (‖ι v‖ + 1))) (by positivity)
      have hopen_V : ∀ᶠ n in atTop,
          ηn (φ n) δ_f ∈ P₀.U ∧
          δ_f ≤ dist (e_map (kn (φ n)) (zn (φ n))) x ∧
          dist (e₀ (ηn (φ n) δ_f)) p_e < δg ∧
          ‖ψ (kn (φ n)) (zn (φ n))‖ < min δg P₀.data.δ ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ∈
              P₀.data.expMap '' (({e₀ (ηn (φ n) δ_f)} : Set E) ×ˢ {w | ⟪P₀.G (e₀ (ηn (φ n) δ_f)) w, w⟫ < P₀.data.ε ^ 2}) ∧
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ≠ e₀ (ηn (φ n) δ_f)) ∧
          ‖(s (kn (φ n)))⁻¹ • ψ (kn (φ n)) (zn (φ n)) - ι v‖ < min 1 (ε / (2 * (‖grad_h p_e 0‖ + 1))) := by
        have h1 : ∀ᶠ n in atTop, ηn (φ n) δ_f ∈ P₀.U := hp_n_tend.eventually (P₀.hU_open.mem_nhds hp_U)
        have h2 : ∀ᶠ n in atTop, δ_f ≤ dist (e_map (kn (φ n)) (zn (φ n))) x :=
          hdn_tend.eventually (Ici_mem_nhds (by linarith [min_le_left (dist p₀ x / 2) (ρ_d / 2)]))
        have h3 : ∀ᶠ n in atTop, dist (e₀ (ηn (φ n) δ_f)) p_e < δg :=
          hpe_n_tend.eventually (Metric.ball_mem_nhds p_e hδg)
        have h4 : ∀ᶠ n in atTop, ‖ψ (kn (φ n)) (zn (φ n))‖ < min δg P₀.data.δ :=
          (hψ_tend0.eventually (Metric.ball_mem_nhds 0 (lt_min hδg P₀.data.hδ))).mono fun _ hw => by simpa [dist_zero_right] using hw
        have h5 : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ∈
              P₀.data.expMap '' (({e₀ (ηn (φ n) δ_f)} : Set E) ×ˢ {w | ⟪P₀.G (e₀ (ηn (φ n) δ_f)) w, w⟫ < P₀.data.ε ^ 2}) ∧
            P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ≠ e₀ (ηn (φ n) δ_f) := by
          have hdist_ev : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
              dist (e_map (kn (φ n)) (zn (φ n))) (ηn (φ n) δ_f) < P₀.data.ε ∧
              dist (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) (ηn (φ n) δ_f) < P₀.data.ε := by
            have hd_pos_p : 0 < dist p₀ p_pt := dist_pos.mpr hp_ne.symm
            have hdp_lt : dist p₀ p_pt < P₀.data.ε / 2 := (P₀.hdist_of_U p₀ P₀.hz_U p_pt hp_U).2
            have hexp_c : ContinuousAt (fun w : E => P₀.data.expMap (x₀, w)) 0 :=
              (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt
            have hsym_c : ContinuousAt (fun w : E => e₀.symm (P₀.data.expMap (x₀, w))) 0 :=
              ContinuousAt.comp (g := e₀.symm) (f := fun w : E => P₀.data.expMap (x₀, w))
                (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀Ω)) hexp_c
            have hm_pos : 0 < min (dist p₀ p_pt / 4) (P₀.data.ε / 4) :=
              lt_min (div_pos hd_pos_p (by norm_num)) (div_pos P₀.data.hε (by norm_num))
            obtain ⟨δs, hδs, hbd_s⟩ := Metric.continuousAt_iff.mp hsym_c (min (dist p₀ p_pt / 4) (P₀.data.ε / 4)) hm_pos
            filter_upwards [hψ_tend0.eventually (Metric.ball_mem_nhds 0 hδs),
              hp_n_tend.eventually (Metric.ball_mem_nhds p_pt hm_pos)] with n hn hpn t ht
            have htn : dist (t • ψ (kn (φ n)) (zn (φ n))) 0 < δs := by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
              exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using Metric.mem_ball.mp hn)
            have h1 := hbd_s htn
            have h0_eq : e₀.symm (P₀.data.expMap (x₀, 0)) = p₀ := by
              rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1, e₀.left_inv (mem_chart_source E p₀)]
            have h1' : dist (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p₀ <
                min (dist p₀ p_pt / 4) (P₀.data.ε / 4) := by rwa [h0_eq] at h1
            have h1_full := hbd_s (Metric.mem_ball.mp hn)
            have h1_full' : dist (e_map (kn (φ n)) (zn (φ n))) p₀ < min (dist p₀ p_pt / 4) (P₀.data.ε / 4) := by
              rwa [h0_eq] at h1_full
            have hpn' : dist (ηn (φ n) δ_f) p_pt < min (dist p₀ p_pt / 4) (P₀.data.ε / 4) := Metric.mem_ball.mp hpn
            have ht1 := dist_triangle (e_map (kn (φ n)) (zn (φ n))) p₀ p_pt
            have ht2 := dist_triangle (e_map (kn (φ n)) (zn (φ n))) p_pt (ηn (φ n) δ_f)
            have ht3 := dist_triangle (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p₀ p_pt
            have ht4 := dist_triangle (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p_pt (ηn (φ n) δ_f)
            rw [dist_comm p_pt] at ht2 ht4
            exact ⟨by linarith [h1_full'.trans_le (min_le_right _ _), hpn'.trans_le (min_le_right _ _)],
                   by linarith [h1'.trans_le (min_le_right _ _), hpn'.trans_le (min_le_right _ _)]⟩
          have hne_ev : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
              e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n)))) ≠ ηn (φ n) δ_f := by
            have hd_pos_p : 0 < dist p₀ p_pt := dist_pos.mpr hp_ne.symm
            have hsym_c : ContinuousAt (fun w : E => e₀.symm (P₀.data.expMap (x₀, w))) 0 :=
              ContinuousAt.comp (g := e₀.symm) (f := fun w : E => P₀.data.expMap (x₀, w))
                (by simpa [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1] using e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds hx₀Ω))
                (P₀.data.hexp_c1 x₀ hx₀_δ 0 (Metric.mem_ball_self P₀.data.hδ)).continuousAt
            have hd4_pos : 0 < dist p₀ p_pt / 4 := div_pos hd_pos_p (by norm_num)
            obtain ⟨δs, hδs, hbd_s⟩ := Metric.continuousAt_iff.mp hsym_c (dist p₀ p_pt / 4) hd4_pos
            filter_upwards [hψ_tend0.eventually (Metric.ball_mem_nhds 0 hδs),
              hp_n_tend.eventually (Metric.ball_mem_nhds p_pt hd4_pos)] with n hn hpn t ht heq
            have htn : dist (t • ψ (kn (φ n)) (zn (φ n))) 0 < δs := by
              rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
              exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using Metric.mem_ball.mp hn)
            have h0_eq : e₀.symm (P₀.data.expMap (x₀, 0)) = p₀ := by
              rw [P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1, e₀.left_inv (mem_chart_source E p₀)]
            have h1 : dist (e₀.symm (P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))))) p₀ < dist p₀ p_pt / 4 := by
              have hb := hbd_s htn; rwa [h0_eq] at hb
            rw [heq] at h1
            have hpn' : dist (ηn (φ n) δ_f) p_pt < dist p₀ p_pt / 4 := Metric.mem_ball.mp hpn
            linarith [dist_triangle p₀ (ηn (φ n) δ_f) p_pt, dist_comm p₀ (ηn (φ n) δ_f)]
          filter_upwards [h1, h4, hdist_ev, hne_ev] with n hnU hψn hdn hnen t ht
          have htw_δ : t • ψ (kn (φ n)) (zn (φ n)) ∈ Metric.ball (0 : E) P₀.data.δ := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
            exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt
              (by simpa using hψn.trans_le (min_le_right _ _))
          have hmemΩ : P₀.data.expMap (x₀, t • ψ (kn (φ n)) (zn (φ n))) ∈ e₀.target := by
            rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ _ htw_δ 1
          have hed := P₀.hed_of_lt (ηn (φ n) δ_f) hnU _ (by rw [dist_comm]; exact (hdn t ht).2)
          rw [e₀.right_inv hmemΩ] at hed
          exact ⟨hed.2.1, fun he => hnen t ht (by rw [he, e₀.left_inv hnU.1])⟩
        have h6 : ∀ᶠ n in atTop, ‖(s (kn (φ n)))⁻¹ • ψ (kn (φ n)) (zn (φ n)) - ι v‖ <
            min 1 (ε / (2 * (‖grad_h p_e 0‖ + 1))) :=
          hdiv_n.eventually (Metric.ball_mem_nhds _ (by positivity))
        filter_upwards [h1, h2, h3, h4, h5, h6] with n a1 a2 a3 a4 a5 a6
        exact ⟨a1, a2, a3, a4, a5, a6⟩
      obtain ⟨n, hnU, hδ_le, hpe_d, hψn, hseg, hdiv⟩ := hopen_V.exists
      let pn := ηn (φ n) δ_f
      let pe_n := e₀ pn
      let wn := ψ (kn (φ n)) (zn (φ n))
      obtain ⟨t, ht, hmvt⟩ := hdiff_mvt hnU.2 (by rw [Metric.mem_ball, dist_zero_right]; exact hψn.trans_le (min_le_right _ _)) hseg
      have htri : h_dist pe_n wn - h_dist pe_n 0 ≤ dist x (e_map (kn (φ n)) (zn (φ n))) - dist x p₀ := by
        have hsplit : dist x (e_map (kn (φ n)) (zn (φ n))) = dist x pn + dist pn (e_map (kn (φ n)) (zn (φ n))) := by
          have hd01 := hηnd (φ n) 0 ⟨le_rfl, dist_nonneg⟩ δ_f ⟨hδ_f.le, hδ_le⟩
          have hd1e := hηnd (φ n) δ_f ⟨hδ_f.le, hδ_le⟩ (dist (e_map (kn (φ n)) (zn (φ n))) x) ⟨dist_nonneg, le_rfl⟩
          have hd0e := hηnd (φ n) 0 ⟨le_rfl, dist_nonneg⟩ (dist (e_map (kn (φ n)) (zn (φ n))) x) ⟨dist_nonneg, le_rfl⟩
          rw [hηn0 (φ n), hηn1 (φ n)] at hd0e; rw [hηn0 (φ n)] at hd01; rw [hηn1 (φ n)] at hd1e
          rw [dist_comm x (e_map (kn (φ n)) (zn (φ n))), dist_comm x pn, dist_comm pn (e_map (kn (φ n)) (zn (φ n))), hd01, hd1e, hd0e,
            abs_of_neg (by linarith [hδ_f]), abs_of_nonpos (by linarith [hδ_le]), abs_of_nonpos (by linarith [dist_nonneg (x := e_map (kn (φ n)) (zn (φ n))) (y := x)])]
          ring
        have hw : dist pn (e_map (kn (φ n)) (zn (φ n))) = h_dist pe_n wn := by
          have hmemV := (hseg 1 (right_mem_Icc.mpr zero_le_one)).1; simp only [one_smul] at hmemV
          have h1 := (P₀.hrad_dist pe_n hnU.2 (P₀.data.invMap pe_n (P₀.data.expMap (x₀, wn)))
            (P₀.data.hinv_lt pe_n hnU.2 _ hmemV) 1 (right_mem_Icc.mpr zero_le_one)).1
          have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
          rw [e₀.left_inv hnU.1, hp1, ← P₀.data.hexp_eq, P₀.data.hright_inv pe_n hnU.2 _ hmemV, one_mul] at h1
          have h3 : gNorm P₀.G pe_n (P₀.data.invMap pe_n (P₀.data.expMap (x₀, wn))) < P₀.data.ε := by
            rw [← Real.sqrt_sq P₀.data.hε.le]
            exact Real.sqrt_lt_sqrt (gNorm_nonneg_of_pos (P₀.hG_pos pe_n (e₀.map_source hnU.1)) _)
              (P₀.data.hinv_lt pe_n hnU.2 _ hmemV)
          have hed := (P₀.hed_of_lt pn hnU (e_map (kn (φ n)) (zn (φ n))) (h1.trans_lt h3)).2.2
          rw [e₀.right_inv (by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ wn (hψ_δ _ _) 1)] at hed
          exact hed
        have h0 : dist pn p₀ = h_dist pe_n 0 := by
          simp only [h_dist, P₀.data.hexp_eq, P₀.data.hgeod_zero x₀ hx₀_δ 1]
          exact (P₀.hdist_of_U pn hnU p₀ P₀.hz_U).1
        linarith [dist_triangle x pn p₀]
      have hquot : (h_dist pe_n wn - h_dist pe_n 0) / s (kn (φ n)) =
          grad_h pe_n (t • wn) ((s (kn (φ n)))⁻¹ • wn) := by
        rw [hmvt, div_eq_inv_mul, ← smul_eq_mul, ← map_smul]
      have hgd : ‖grad_h pe_n (t • wn) - grad_h p_e 0‖ < ε / (2 * (‖ι v‖ + 1)) := by
        have hd_p : dist (pe_n, t • wn) (p_e, (0 : E)) < δg := by
          rw [Prod.dist_eq]
          refine max_lt hpe_d ?_
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hψn.trans_le (min_le_left _ _))
        have hb := hgrad_bd hd_p
        change dist (grad_h pe_n (t • wn)) (grad_h p_e 0) < _ at hb
        rwa [dist_eq_norm] at hb
      have hdiv_norm : ‖(s (kn (φ n)))⁻¹ • wn‖ ≤ ‖ι v‖ + 1 := by
        have := norm_sub_norm_le ((s (kn (φ n)))⁻¹ • wn) (ι v)
        linarith [hdiv.trans_le (min_le_left _ _)]
      have herr1 : |grad_h pe_n (t • wn) ((s (kn (φ n)))⁻¹ • wn) - grad_h p_e 0 ((s (kn (φ n)))⁻¹ • wn)| < ε / 2 := by
        change ‖(grad_h pe_n (t • wn) - grad_h p_e 0) ((s (kn (φ n)))⁻¹ • wn)‖ < ε / 2
        calc ‖(grad_h pe_n (t • wn) - grad_h p_e 0) ((s (kn (φ n)))⁻¹ • wn)‖
            ≤ ‖grad_h pe_n (t • wn) - grad_h p_e 0‖ * ‖(s (kn (φ n)))⁻¹ • wn‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖grad_h pe_n (t • wn) - grad_h p_e 0‖ * (‖ι v‖ + 1) :=
              mul_le_mul_of_nonneg_left hdiv_norm (norm_nonneg _)
          _ < (ε / (2 * (‖ι v‖ + 1))) * (‖ι v‖ + 1) :=
              mul_lt_mul_of_pos_right hgd (by positivity)
          _ = ε / 2 := by
              have hne : ‖ι v‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have herr2 : |grad_h p_e 0 ((s (kn (φ n)))⁻¹ • wn) - grad_h p_e 0 (ι v)| < ε / 2 := by
        rw [← map_sub]
        calc ‖grad_h p_e 0 ((s (kn (φ n)))⁻¹ • wn - ι v)‖
            ≤ ‖grad_h p_e 0‖ * ‖(s (kn (φ n)))⁻¹ • wn - ι v‖ := ContinuousLinearMap.le_opNorm _ _
          _ < (‖grad_h p_e 0‖ + 1) * (ε / (2 * (‖grad_h p_e 0‖ + 1))) := by
              have hlt1 := hdiv.trans_le (min_le_right _ _)
              nlinarith [norm_nonneg (grad_h p_e 0), norm_nonneg ((s (kn (φ n)))⁻¹ • wn - ι v)]
          _ = ε / 2 := by
              have hne : ‖grad_h p_e 0‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hval : grad_h p_e 0 (ι v) = -⟪G₀ (v₀ x), ι v⟫ := by rw [hgrad_0]; simp [innerSL_apply_apply]
      have hle_q := div_le_div_of_nonneg_right htri (hs_pos (kn (φ n))).le
      rw [hquot] at hle_q
      rw [abs_lt] at herr1 herr2
      linarith [hle_bad (φ n)]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hupper ε hε, hlower ε hε] with p hu hl
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  let projP (u : E) : ℂ := ⟨⟪G₀ u, u₁⟫, ⟪G₀ u, u₂⟫⟩
  have hprojP_cont : Continuous projP :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((G₀.continuous).inner continuous_const).prodMk ((G₀.continuous).inner continuous_const))
  let θ : M → ℝ := fun x =>
    if projP (v₀ x) = 0 then 0 else Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))
  have hθ_meas : Measurable θ := by
    have hp_meas : Measurable (fun x => projP (v₀ x)) := hprojP_cont.measurable.comp hv₀_meas
    have hzero : MeasurableSet {x : M | projP (v₀ x) = 0} := hp_meas (measurableSet_singleton 0)
    have harg_meas : Measurable (fun x => Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))) :=
      measurable_fract.comp ((Complex.measurable_arg.comp hp_meas).div_const _)
    have heq_f : Set.piecewise {x : M | projP (v₀ x) = 0}ᶜ (fun x => Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))) (fun _ => 0) = θ := by
      funext x; by_cases h : projP (v₀ x) = 0 <;> simp [Set.piecewise, θ, h]
    rw [← heq_f]; exact harg_meas.piecewise hzero.compl measurable_const
  have hθ_mem : ∀ x : M, θ x ∈ Ico (0 : ℝ) 1 := fun x => by
    by_cases h : projP (v₀ x) = 0
    · simp [θ, h]
    · simp only [θ, h, ↓reduceIte]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hscore_eq : ∀ {x : M} (hpx : projP (v₀ x) ≠ 0) (v : ℂ),
      ⟪G₀ (v₀ x), ι v⟫ = ‖projP (v₀ x)‖ * score (θ x) v := fun {x} hpx v => by
    have hnorm_pos : 0 < ‖projP (v₀ x)‖ := norm_pos_iff.mpr hpx
    have hcos : Real.cos (2 * Real.pi * θ x) = (projP (v₀ x)).re / ‖projP (v₀ x)‖ := by
      simp only [θ, hpx, ↓reduceIte, Int.fract]
      rw [show 2 * Real.pi * (Complex.arg (projP (v₀ x)) / (2 * Real.pi) -
          ⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋) =
          Complex.arg (projP (v₀ x)) + (-⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by
            push_cast; field_simp [Real.pi_ne_zero]; ring,
        Real.cos_add_int_mul_two_pi, Complex.cos_arg hpx]
    have hsin : Real.sin (2 * Real.pi * θ x) = (projP (v₀ x)).im / ‖projP (v₀ x)‖ := by
      simp only [θ, hpx, ↓reduceIte, Int.fract]
      rw [show 2 * Real.pi * (Complex.arg (projP (v₀ x)) / (2 * Real.pi) -
          ⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋) =
          Complex.arg (projP (v₀ x)) + (-⌊Complex.arg (projP (v₀ x)) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) by
            push_cast; field_simp [Real.pi_ne_zero]; ring,
        Real.sin_add_int_mul_two_pi, Complex.sin_arg]
    simp only [score, hcos, hsin, ι, inner_add_right, inner_smul_right]
    change v.re * ⟪G₀ (v₀ x), u₁⟫ + v.im * ⟪G₀ (v₀ x), u₂⟫ =
      ‖projP (v₀ x)‖ * ((projP (v₀ x)).re / ‖projP (v₀ x)‖ * v.re +
        (projP (v₀ x)).im / ‖projP (v₀ x)‖ * v.im)
    field_simp [hnorm_pos.ne']; dsimp only [projP]
  have hray_null : ∀ α : ℝ, μ {x : M | θ x = α} = 0 := by
    intro α
    let a_vec : E := (-Real.sin (2 * Real.pi * α)) • u₁ + Real.cos (2 * Real.pi * α) • u₂
    have ha_ne : a_vec ≠ 0 := by
      intro h0
      have hsq := hι_inner ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩
        ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩
      change ⟪G₀ a_vec, a_vec⟫ = _ at hsq
      rw [h0, map_zero, inner_zero_left] at hsq
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * α)]
    have hnull_hyp := null_minDir_hyperplane hm p₀ P₀ hδ₀ hδ₀_W hδ₀_ε ha_ne
    have hsub : {x : M | θ x = α} ⊆ U_uniqᶜ ∪
        {x : M | ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪G₀ a_vec, u⟫ = 0} := by
      intro x hx
      by_cases hxU : x ∈ U_uniq
      · right; refine ⟨v₀ x, hv₀_spec hxU, ?_⟩
        rw [hG₀_sym]
        by_cases hpx : projP (v₀ x) = 0
        · simp only [a_vec, inner_add_right, inner_smul_right]
          have h1 : ⟪G₀ (v₀ x), u₁⟫ = 0 := by change (projP (v₀ x)).re = 0; rw [hpx]; rfl
          have h2 : ⟪G₀ (v₀ x), u₂⟫ = 0 := by change (projP (v₀ x)).im = 0; rw [hpx]; rfl
          simp [h1, h2]
        · have heq := hscore_eq hpx ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩
          have hα : θ x = α := hx
          rw [hα] at heq
          change ⟪G₀ (v₀ x), a_vec⟫ = ‖projP (v₀ x)‖ * score α ⟨-Real.sin (2 * Real.pi * α), Real.cos (2 * Real.pi * α)⟩ at heq
          rw [heq]; simp only [score]; ring
      · exact Or.inl hxU
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [hμ_U_uniq_compl, hnull_hyp, add_zero]))) bot_le
  have hwedge_pos : ∀ a b : ℝ, a < b → 0 < μ {x : M | InArc (θ x) a b} := by
    intro a b hab
    let t₀ : ℝ := (a + b) / 2
    have ht₀_a : a < t₀ := by dsimp [t₀]; linarith
    have ht₀_b : t₀ < b := by dsimp [t₀]; linarith
    let u₀ : E := (ρ_d / 2) • (Real.cos (2 * Real.pi * t₀) • u₁ + Real.sin (2 * Real.pi * t₀) • u₂)
    have hgn_u0 : gNorm P₀.G x₀ u₀ = ρ_d / 2 := by
      have h1 := hι_gnorm ⟨Real.cos (2 * Real.pi * t₀), Real.sin (2 * Real.pi * t₀)⟩
      have hnorm : ‖(⟨Real.cos (2 * Real.pi * t₀), Real.sin (2 * Real.pi * t₀)⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [Real.cos_sq_add_sin_sq]
      simp only [u₀, gNorm_smul, abs_of_pos (half_pos hρ_d)]
      change (ρ_d / 2) * gNorm P₀.G x₀ (ι ⟨Real.cos (2 * Real.pi * t₀), Real.sin (2 * Real.pi * t₀)⟩) = ρ_d / 2
      rw [h1, hnorm, mul_one]
    have hu0_δ := (hunit_δ ((ρ_d / 2)⁻¹ • u₀) (by
      simp only [gNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hρ_d)), hgn_u0,
        inv_mul_cancel₀ (half_pos hρ_d).ne', le_refl]) (ρ_d / 2) (half_pos hρ_d).le (by change δ₀ / 2 / 2 ≤ δ₀; linarith [hδ₀])).1
    have hu0_δ' : u₀ ∈ Metric.ball (0 : E) P₀.data.δ := by
      rwa [smul_smul, mul_inv_cancel₀ (half_pos hρ_d).ne', one_smul] at hu0_δ
    have hproj_u0 : projP u₀ = ⟨(ρ_d / 2) * Real.cos (2 * Real.pi * t₀), (ρ_d / 2) * Real.sin (2 * Real.pi * t₀)⟩ := by
      apply Complex.ext
      · change ⟪G₀ u₀, u₁⟫ = _
        simp only [u₀, map_smul, map_add, inner_smul_left, inner_add_left, RCLike.conj_to_real, hu1_sq, hu21]
        ring
      · change ⟪G₀ u₀, u₂⟫ = _
        simp only [u₀, map_smul, map_add, inner_smul_left, inner_add_left, RCLike.conj_to_real, hu12, hu2_sq]
        ring
    have hproj_u0_ne : projP u₀ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      rw [hproj_u0] at hre him
      have h1 : Real.cos (2 * Real.pi * t₀) = 0 :=
        (mul_eq_zero.mp (by simpa using hre)).resolve_left (half_pos hρ_d).ne'
      have h2 : Real.sin (2 * Real.pi * t₀) = 0 :=
        (mul_eq_zero.mp (by simpa using him)).resolve_left (half_pos hρ_d).ne'
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t₀)]
    let angOk (w : ℂ) : Prop := w ≠ 0 ∧ ∃ k : ℤ,
      a < Complex.arg w / (2 * Real.pi) + k ∧ Complex.arg w / (2 * Real.pi) + k < b
    have hang_u0 : angOk (projP u₀) := by
      refine ⟨hproj_u0_ne, ?_⟩
      let k : ℤ := round (t₀ - Complex.arg (projP u₀) / (2 * Real.pi))
      have hnorm_u0 : ‖projP u₀‖ = ρ_d / 2 := by
        rw [hproj_u0, Complex.norm_def, Complex.normSq_mk]
        have hsq : (ρ_d / 2 * Real.cos (2 * Real.pi * t₀)) * (ρ_d / 2 * Real.cos (2 * Real.pi * t₀)) +
            (ρ_d / 2 * Real.sin (2 * Real.pi * t₀)) * (ρ_d / 2 * Real.sin (2 * Real.pi * t₀)) = (ρ_d / 2) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t₀)]
        rw [hsq, Real.sqrt_sq (half_pos hρ_d).le]
      have hcos1 : Real.cos (2 * Real.pi * (Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀)) = 1 := by
        rw [show 2 * Real.pi * (Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀) =
            (Complex.arg (projP u₀) - 2 * Real.pi * t₀) + k * (2 * Real.pi) by field_simp [Real.pi_ne_zero]; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_sub, Complex.cos_arg hproj_u0_ne, Complex.sin_arg,
          hnorm_u0, hproj_u0]
        simp only
        have hr_ne : ρ_d / 2 ≠ 0 := (half_pos hρ_d).ne'
        field_simp [hr_ne]; linarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t₀)]
      have hdiff_le : |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀| ≤ 1 / 2 := by
        have := abs_sub_round (t₀ - Complex.arg (projP u₀) / (2 * Real.pi))
        rw [show Complex.arg (projP u₀) / (2 * Real.pi) + (k : ℝ) - t₀ =
          -((t₀ - Complex.arg (projP u₀) / (2 * Real.pi)) - k) by ring, abs_neg]; exact this
      have hzero : Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀ = 0 := by
        by_contra hne
        have hpos_a : 0 < |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀| := abs_pos.mpr hne
        have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
          (by nlinarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi * |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀|)
        rw [Real.cos_zero, show 2 * Real.pi * |Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀| =
          |2 * Real.pi * (Complex.arg (projP u₀) / (2 * Real.pi) + k - t₀)| by
            rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)], Real.cos_abs, hcos1] at hlt
        exact lt_irrefl 1 hlt
      exact ⟨k, by linarith, by linarith⟩
    have hang_open : IsOpen {w : ℂ | angOk w} := by
      refine isOpen_iff_mem_nhds.mpr fun w ⟨hw_ne, k, hk1, hk2⟩ => ?_
      let tz := Complex.arg w / (2 * Real.pi) + k
      let ε_t := min (tz - a) (b - tz) / 2
      have hε_t : 0 < ε_t := half_pos (lt_min (sub_pos.mpr hk1) (sub_pos.mpr hk2))
      let c_vec : ℂ := ⟨Real.cos (2 * Real.pi * tz), Real.sin (2 * Real.pi * tz)⟩
      let cone (z : ℂ) : Prop :=
        z ≠ 0 ∧ Real.cos (2 * Real.pi * min ε_t (1 / 8)) * ‖z‖ < z.re * c_vec.re + z.im * c_vec.im
      have hcone_open : IsOpen {z : ℂ | cone z} :=
        (isOpen_ne.inter (isOpen_lt (continuous_const.mul continuous_norm)
          ((Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const))))
      have hw_cone : w ∈ {z : ℂ | cone z} := by
        refine ⟨hw_ne, ?_⟩
        have hdot : w.re * c_vec.re + w.im * c_vec.im = ‖w‖ := by
          simp only [c_vec, tz,
            show 2 * Real.pi * (Complex.arg w / (2 * Real.pi) + (k : ℝ)) =
              Complex.arg w + k * (2 * Real.pi) by field_simp [Real.pi_ne_zero],
            Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
            Complex.cos_arg hw_ne, Complex.sin_arg]
          have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
          field_simp [norm_ne_zero_iff.mpr hw_ne]; linarith
        rw [hdot]
        have hclt : Real.cos (2 * Real.pi * min ε_t (1 / 8)) < 1 := by
          have hcos_lt : Real.cos (2 * Real.pi * min ε_t (1 / 8)) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨mul_nonneg (by positivity) (lt_min hε_t (by norm_num : (0 : ℝ) < 1 / 8)).le,
               by have := min_le_right ε_t (1 / 8); nlinarith [Real.pi_pos]⟩
              (mul_pos (by positivity) (lt_min hε_t (by norm_num : (0 : ℝ) < 1 / 8)))
          rwa [Real.cos_zero] at hcos_lt
        nlinarith [norm_pos_iff.mpr hw_ne]
      filter_upwards [hcone_open.mem_nhds hw_cone] with z ⟨hz_ne, hz_dot⟩
      refine ⟨hz_ne, ?_⟩
      let α_z := Complex.arg z / (2 * Real.pi)
      have hcos_eq : Real.cos (2 * Real.pi * (α_z - tz)) = (z.re * c_vec.re + z.im * c_vec.im) / ‖z‖ := by
        simp only [c_vec, α_z, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi) - tz) =
            Complex.arg z - 2 * Real.pi * tz by field_simp [Real.pi_ne_zero],
          Real.cos_sub, Complex.cos_arg hz_ne, Complex.sin_arg]; ring
      have hcos_gt : Real.cos (2 * Real.pi * min ε_t (1 / 8)) < Real.cos (2 * Real.pi * (α_z - tz)) := by
        rw [hcos_eq, lt_div_iff₀ (norm_pos_iff.mpr hz_ne)]; exact hz_dot
      let m_z : ℤ := round (tz - α_z)
      have hdiff_le : |(α_z + m_z) - tz| ≤ 1 / 2 := by
        have := abs_sub_round (tz - α_z)
        rw [show (α_z + (m_z : ℝ)) - tz = -((tz - α_z) - m_z) by ring, abs_neg]; exact this
      have hcos_mz : Real.cos (2 * Real.pi * ((α_z + m_z) - tz)) = Real.cos (2 * Real.pi * (α_z - tz)) := by
        rw [show 2 * Real.pi * ((α_z + m_z) - tz) = 2 * Real.pi * (α_z - tz) + m_z * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      rw [← hcos_mz] at hcos_gt
      have habs_lt : |(α_z + m_z) - tz| < min ε_t (1 / 8) := by
        by_contra hge; push Not at hge
        have hpi2 : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
        have hle := Real.strictAntiOn_cos.antitoneOn
          ⟨mul_nonneg hpi2.le (lt_min hε_t (by norm_num : (0 : ℝ) < 1 / 8)).le,
           by have := min_le_right ε_t (1 / 8); nlinarith [Real.pi_pos]⟩
          ⟨mul_nonneg hpi2.le (abs_nonneg ((α_z + m_z) - tz)),
           by nlinarith [hdiff_le, Real.pi_pos]⟩
          (mul_le_mul_of_nonneg_left hge hpi2.le)
        rw [← Real.cos_abs (2 * Real.pi * ((α_z + m_z) - tz)), abs_mul, abs_of_pos hpi2] at hcos_gt
        linarith
      have hlt_εt := habs_lt.trans_le (min_le_left _ _)
      rw [abs_lt] at hlt_εt
      have hε_le1 : ε_t ≤ tz - a := by dsimp only [ε_t]; linarith [min_le_left (tz - a) (b - tz)]
      have hε_le2 : ε_t ≤ b - tz := by dsimp only [ε_t]; linarith [min_le_right (tz - a) (b - tz)]
      exact ⟨m_z, by linarith [hlt_εt.1], by linarith [hlt_εt.2]⟩
    let W_euc : Set E := Metric.ball (0 : E) P₀.data.δ ∩
      {v : E | gNorm P₀.G x₀ v < ρ_d ∧ 0 < gNorm P₀.G x₀ v ∧ angOk (projP v)} ∩
      (fun v => P₀.data.expMap (x₀, v)) ⁻¹' (e₀ '' P₀.W)
    have hW_euc_open : IsOpen W_euc := by
      have hW_img_open : IsOpen (e₀ '' P₀.W) := by
        have hEq : e₀ '' P₀.W = e₀.target ∩ e₀.symm ⁻¹' P₀.W := by
          ext y; constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨e₀.map_source (P₀.hW_sub_U hw).1, by change e₀.symm (e₀ w) ∈ P₀.W; rwa [e₀.left_inv (P₀.hW_sub_U hw).1]⟩
          · rintro ⟨hy, hw⟩; exact ⟨e₀.symm y, hw, e₀.right_inv hy⟩
        rw [hEq]; exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target P₀.hW_open
      refine isOpen_iff_mem_nhds.mpr fun v ⟨⟨hvδ, hv1, hv2, hv3⟩, hv4⟩ => ?_
      have hgn_c : ContinuousAt (fun w : E => gNorm P₀.G x₀ w) v :=
        (Real.continuous_sqrt.comp (G₀.continuous.inner continuous_id)).continuousAt
      have hexp_c := (P₀.data.hexp_c1 x₀ hx₀_δ v hvδ).continuousAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hvδ,
        hgn_c.preimage_mem_nhds (Iio_mem_nhds hv1),
        hgn_c.preimage_mem_nhds (Ioi_mem_nhds hv2),
        hprojP_cont.continuousAt.preimage_mem_nhds (hang_open.mem_nhds hv3),
        hexp_c.preimage_mem_nhds (hW_img_open.mem_nhds hv4)] with w a1 a2 a3 a4 a5
      exact ⟨⟨a1, a2, a3, a4⟩, a5⟩
    have hu0_mem : u₀ ∈ W_euc := by
      refine ⟨⟨hu0_δ', by rw [hgn_u0]; linarith, by rw [hgn_u0]; positivity, hang_u0⟩, ?_⟩
      have hdist_le : dist p₀ (e₀.symm (P₀.data.expMap (x₀, u₀))) ≤ δ₀ := by
        have h1 := (P₀.hrad_dist x₀ hx₀_r u₀ (by
          have := (hunit_δ ((ρ_d / 2)⁻¹ • u₀) (by
            simp only [gNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hρ_d)), hgn_u0,
              inv_mul_cancel₀ (half_pos hρ_d).ne', le_refl]) (ρ_d / 2) (half_pos hρ_d).le (by change δ₀ / 2 / 2 ≤ δ₀; linarith [hδ₀])).2
          have hsq := this.trans (by nlinarith [P₀.data.hε] : (P₀.data.ε / 2) ^ 2 < P₀.data.ε ^ 2)
          have hsm : (ρ_d / 2) • (ρ_d / 2)⁻¹ • u₀ = u₀ := by rw [smul_smul, mul_inv_cancel₀ (half_pos hρ_d).ne', one_smul]
          rw [hsm] at hsq; exact hsq)
          1 (right_mem_Icc.mpr zero_le_one)).1
        have hp1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
        rw [e₀.left_inv (mem_chart_source E p₀), hp1, ← P₀.data.hexp_eq, one_mul, hgn_u0] at h1
        have hρ_def : ρ_d = δ₀ / 2 := rfl; linarith
      refine ⟨e₀.symm (P₀.data.expMap (x₀, u₀)), hδ₀_W _ hdist_le,
        e₀.right_inv (by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ u₀ hu0_δ' 1)⟩
    have hW_sub_wedge : (fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' W_euc ⊆ {x : M | InArc (θ x) a b} := by
      rintro _ ⟨v, ⟨⟨hvδ, hv_lt, hv_pos, hv_ang⟩, hvW⟩, rfl⟩
      let x := e₀.symm (P₀.data.expMap (x₀, v))
      have hmemΩ : P₀.data.expMap (x₀, v) ∈ e₀.target := by rw [P₀.data.hexp_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ v hvδ 1
      have hxW : x ∈ P₀.W := by
        obtain ⟨y, hyW, hy_eq⟩ := hvW
        dsimp only at hy_eq
        have : x = y := by rw [show x = e₀.symm (P₀.data.expMap (x₀, v)) from rfl, ← hy_eq, e₀.left_inv (P₀.hW_sub_U hyW).1]
        rwa [this]
      have hxU : x ∈ P₀.U := P₀.hW_sub_U hxW
      have hv_eq : P₀.data.invMap x₀ (e₀ x) = v := by
        rw [e₀.right_inv hmemΩ, P₀.data.hleft_inv x₀ hx₀_δ v hvδ]
      have hdx : dist p₀ x = gNorm P₀.G x₀ v := by
        rw [(P₀.hdist_of_U p₀ P₀.hz_U x hxU).1, hv_eq]
      have hx_ne : x ≠ p₀ := fun he => hv_pos.ne' (by rw [← hdx, he, dist_self])
      have hmd_v : MinDir p₀ P₀ δ₀ x ((gNorm P₀.G x₀ v)⁻¹ • v) := by
        have hgn1 : gNorm P₀.G x₀ ((gNorm P₀.G x₀ v)⁻¹ • v) = 1 := by
          simp [gNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
        refine ⟨hx_ne, hgn1, fun t => e₀.symm (P₀.data.geod (x₀, v) (projUI (t / gNorm P₀.G x₀ v))),
            ?_, ?_, ?_, ?_⟩
        · dsimp only; rw [zero_div]
          have h0 : projUI 0 = (0 : UI) := Subtype.ext (projUI_of_mem (left_mem_Icc.mpr zero_le_one))
          rw [h0, P₀.data.hgeod_eq x₀ hx₀_δ v hvδ 0]; simp; exact e₀.left_inv (mem_chart_source E p₀)
        · dsimp only; rw [hdx, div_self hv_pos.ne']
          have h1 : projUI 1 = (1 : UI) := Subtype.ext (projUI_of_mem (right_mem_Icc.mpr zero_le_one))
          rw [h1, ← P₀.data.hexp_eq]
        · intro s hs t ht
          rw [hdx] at hs ht
          have hle_ord : ∀ s₁ s₂, s₁ ∈ Icc 0 (gNorm P₀.G x₀ v) → s₂ ∈ Icc 0 (gNorm P₀.G x₀ v) →
              s₁ ≤ s₂ → dist (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
                (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) = s₂ - s₁ := by
            intro s₁ s₂ hs₁ hs₂ hs12
            rcases hs12.eq_or_lt with rfl | hlt
            · simp
            have hv_sq : ⟪G₀ v, v⟫ < P₀.data.ε ^ 2 := by
              have := gNorm_sq (gNorm_nonneg_of_pos hG₀_pos v)
              have hρ_def : ρ_d = δ₀ / 2 := rfl
              nlinarith [P₀.data.hε, hδ₀_ε]
            have h01 := (P₀.hrad_dist x₀ hx₀_r v hv_sq (s₁ / gNorm P₀.G x₀ v)
              ⟨div_nonneg hs₁.1 hv_pos.le, (div_le_one hv_pos).mpr hs₁.2⟩).1
            have h21 := (P₀.hrad_dist x₀ hx₀_r v hv_sq (s₂ / gNorm P₀.G x₀ v)
              ⟨div_nonneg hs₂.1 hv_pos.le, (div_le_one hv_pos).mpr hs₂.2⟩).2
            rw [e₀.left_inv (mem_chart_source E p₀), div_mul_cancel₀ _ hv_pos.ne'] at h01
            rw [show (1 - s₂ / gNorm P₀.G x₀ v) * gNorm P₀.G x₀ v = gNorm P₀.G x₀ v - s₂ by field_simp [hv_pos.ne']] at h21
            have h12_le : dist (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
                (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) ≤ s₂ - s₁ := by
              let γe : ℝ → E := fun r => x₀ + intFun (P₀.data.vel (x₀, v)) r
              have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e₀.symm ∘ γe) (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) :=
                (contMDiffOn_extChartAt_symm p₀).comp (by
                  rw [contMDiffOn_iff_contDiffOn]
                  exact (contDiff_one_iff_deriv.mpr
                    ⟨fun r => ((hasDerivAt_intFun_real (P₀.data.vel (x₀, v)) r).const_add x₀).differentiableAt,
                     ((P₀.data.vel (x₀, v)).continuous.comp continuous_projUI).congr fun r =>
                       ((hasDerivAt_intFun_real (P₀.data.vel (x₀, v)) r).const_add x₀).deriv.symm⟩).contDiffOn)
                  fun r hr => by
                    have hm : r ∈ Icc 0 1 := ⟨(div_nonneg hs₁.1 hv_pos.le).trans hr.1, hr.2.trans ((div_le_one hv_pos).mpr hs₂.2)⟩
                    have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI r); rw [projUI_of_mem hm] at he
                    change γe r ∈ (extChartAt 𝓘(ℝ, E) p₀).target; dsimp only [γe, intFun]; rw [← he]
                    simpa [extChartAt_target] using P₀.data.hgeod_mem x₀ hx₀_δ v hvδ (projUI r)
              have hlen_le : pathELength 𝓘(ℝ, E) (e₀.symm ∘ γe) (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v) ≤
                  ENNReal.ofReal (s₂ - s₁) := by
                rw [pathELength_eq_lintegral_mfderivWithin_Icc]
                have heq_f : ∀ r ∈ Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v),
                    ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀.symm ∘ γe)
                      (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1‖ₑ = ENNReal.ofReal (gNorm P₀.G x₀ v) := by
                  intro r hr
                  have hm : r ∈ Icc 0 1 := ⟨(div_nonneg hs₁.1 hv_pos.le).trans hr.1, hr.2.trans ((div_le_one hv_pos).mpr hs₂.2)⟩
                  have hγr_eq : γe r = P₀.data.geod (x₀, v) (projUI r) := by
                    have := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI r); rw [projUI_of_mem hm] at this; exact this.symm
                  have hmem : γe r ∈ e₀.target := by rw [hγr_eq]; exact P₀.data.hgeod_mem x₀ hx₀_δ v hvδ (projUI r)
                  have hmd_e : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e₀.symm (γe r)) :=
                    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (x := p₀) (e₀.map_target hmem)
                  rw [← ofReal_norm, P₀.hnorm_chart _ (e₀.map_target hmem)]
                  have hd_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e₀.symm (γe r))
                      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀.symm ∘ γe)
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1) = P₀.data.vel (x₀, v) (projUI r) := by
                    have hc := mfderiv_comp_mfderivWithin r hmd_e (hγ_c1.mdifferentiableOn one_ne_zero r hr)
                      (by rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
                          exact uniqueDiffOn_Icc ((div_lt_div_iff_of_pos_right hv_pos).mpr hlt) r hr)
                    have hcomp2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀ ∘ (e₀.symm ∘ γe))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1 =
                        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (e₀.symm (γe r))
                          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀.symm ∘ γe)
                            (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r 1) := congrArg (fun L => L 1) hc
                    rw [← hcomp2]
                    have heq_on : EqOn (e₀ ∘ (e₀.symm ∘ γe)) γe (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) :=
                      fun u hu => e₀.right_inv (by
                        have hmu : u ∈ Icc 0 1 := ⟨(div_nonneg hs₁.1 hv_pos.le).trans hu.1, hu.2.trans ((div_le_one hv_pos).mpr hs₂.2)⟩
                        have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI u); rw [projUI_of_mem hmu] at he
                        dsimp only [γe, intFun]; rw [← he]; exact P₀.data.hgeod_mem x₀ hx₀_δ v hvδ (projUI u))
                    have hd_on : HasDerivWithinAt (e₀ ∘ (e₀.symm ∘ γe)) (P₀.data.vel (x₀, v) (projUI r))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r :=
                      ((hasDerivAt_intFun_real (P₀.data.vel (x₀, v)) r).const_add x₀).hasDerivWithinAt.congr
                        heq_on (heq_on hr)
                    have hud : UniqueDiffWithinAt ℝ (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r :=
                      uniqueDiffOn_Icc ((div_lt_div_iff_of_pos_right hv_pos).mpr hlt) r hr
                    have hfd := hd_on.hasFDerivWithinAt.fderivWithin hud
                    have hmf : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e₀ ∘ (e₀.symm ∘ γe))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r =
                        fderivWithin ℝ (e₀ ∘ (e₀.symm ∘ γe))
                        (Icc (s₁ / gNorm P₀.G x₀ v) (s₂ / gNorm P₀.G x₀ v)) r := mfderivWithin_eq_fderivWithin
                    rw [hmf]
                    exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) hfd).trans (by simp)
                  rw [hd_eq, e₀.right_inv hmem, hγr_eq]
                  unfold gNorm; rw [P₀.data.hspeed x₀ hx₀_δ v hvδ (projUI r)]
                have := MeasureTheory.setLIntegral_congr_fun (μ := MeasureTheory.volume) measurableSet_Icc heq_f
                rw [this, MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
                  ← ENNReal.ofReal_mul (gNorm_nonneg _ _ _)]
                apply le_of_eq; congr 1; field_simp [hv_pos.ne']
              have hed : edist (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
                  (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) ≤ ENNReal.ofReal (s₂ - s₁) := by
                rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E))]
                refine (riemannianEDist_le_pathELength hγ_c1 ?_ ?_ (div_le_div_of_nonneg_right hs12 hv_pos.le)).trans hlen_le
                · change e₀.symm (γe (s₁ / gNorm P₀.G x₀ v)) = _
                  have hm : s₁ / gNorm P₀.G x₀ v ∈ Icc 0 1 := ⟨div_nonneg hs₁.1 hv_pos.le, (div_le_one hv_pos).mpr hs₁.2⟩
                  have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI (s₁ / gNorm P₀.G x₀ v)); rw [projUI_of_mem hm] at he
                  dsimp only [γe, intFun]; rw [← he]
                · change e₀.symm (γe (s₂ / gNorm P₀.G x₀ v)) = _
                  have hm : s₂ / gNorm P₀.G x₀ v ∈ Icc 0 1 := ⟨div_nonneg hs₂.1 hv_pos.le, (div_le_one hv_pos).mpr hs₂.2⟩
                  have he := P₀.data.hgeod_eq x₀ hx₀_δ v hvδ (projUI (s₂ / gNorm P₀.G x₀ v)); rw [projUI_of_mem hm] at he
                  dsimp only [γe, intFun]; rw [← he]
              rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hs12)).mp hed
            have htri1 := dist_triangle p₀ (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₁ / gNorm P₀.G x₀ v))))
              (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v))))
            have htri2 := dist_triangle p₀ (e₀.symm (P₀.data.geod (x₀, v) (projUI (s₂ / gNorm P₀.G x₀ v)))) x
            exact le_antisymm h12_le (by linarith)
          rcases le_total s t with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hle_ord s t hs ht h
          · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle_ord t s ht hs h
        · intro t ht
          have hρ_def : ρ_d = δ₀ / 2 := rfl
          have hlam : gNorm P₀.G x₀ v / δ₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hv_pos.le hδ₀.le, (div_le_one hδ₀).mpr (by linarith)⟩
          have ht1 : t / gNorm P₀.G x₀ v ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hv_pos.le, (div_le_one hv_pos).mpr (by rw [← hdx]; exact ht.2.trans (min_le_right _ _))⟩
          have ht2 : t / δ₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hδ₀.le, (div_le_one hδ₀).mpr (ht.2.trans (min_le_left _ _))⟩
          have hδu_δ := (hunit_δ ((gNorm P₀.G x₀ v)⁻¹ • v) (by
            simp [gNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']) δ₀ hδ₀.le le_rfl).1
          have hsm : v = (gNorm P₀.G x₀ v / δ₀) • (δ₀ • ((gNorm P₀.G x₀ v)⁻¹ • v)) := by
            rw [smul_smul, smul_smul, mul_assoc]
            have : gNorm P₀.G x₀ v / δ₀ * (δ₀ * (gNorm P₀.G x₀ v)⁻¹) = 1 := by field_simp [hδ₀.ne', hv_pos.ne']
            rw [this, one_smul]
          dsimp only
          rw [show P₀.data.geod (x₀, v) = P₀.data.geod (x₀, (gNorm P₀.G x₀ v / δ₀) • (δ₀ • ((gNorm P₀.G x₀ v)⁻¹ • v))) by rw [← hsm],
            P₀.data.hscale x₀ hx₀_δ _ hδu_δ _ hlam (projUI (t / gNorm P₀.G x₀ v))]
          congr 2; exact Subtype.ext (by simp [projUI_of_mem ht1, projUI_of_mem ht2]; field_simp [hδ₀.ne', hv_pos.ne'])
      have hx_uniq : x ∈ U_uniq := by
        refine ⟨hx_ne, (gNorm P₀.G x₀ v)⁻¹ • v, hmd_v, ?_⟩
        intro u' hu'
        obtain ⟨_, hgn_u', γ, hγ0, hγ1, hγd, hγi⟩ := hu'
        have hγ_U : ∀ t ∈ Icc 0 (dist p₀ x), γ t ∈ P₀.U := fun t ht =>
          P₀.hW_sub_U (hδ₀_W (γ t) (by
            rw [← hγ0, hγd 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
            have : ρ_d = δ₀ / 2 := rfl; linarith [ht.2, hdx]))
        have hrad := P₀.hunique_radial P₀.hz_U hxU hx_ne.symm hγ0 hγ1 hγd hγ_U
          (dist p₀ x) ⟨dist_nonneg, le_rfl⟩
        have hρ_def : ρ_d = δ₀ / 2 := rfl
        have hinit_end := hγi (dist p₀ x) ⟨dist_nonneg, le_min (by linarith) le_rfl⟩
        rw [hγ1] at hinit_end
        have hδu'_δ := (hunit_δ u' hgn_u'.le δ₀ hδ₀.le le_rfl).1
        have hlam : dist p₀ x / δ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hδ₀.le, (div_le_one hδ₀).mpr (by linarith)⟩
        have hdu'_δ := (hunit_δ u' hgn_u'.le (dist p₀ x) dist_nonneg (by linarith)).1
        have hexp_eq : P₀.data.expMap (x₀, dist p₀ x • u') = P₀.data.expMap (x₀, v) := by
          rw [show dist p₀ x • u' = (dist p₀ x / δ₀) • (δ₀ • u') by rw [smul_smul, div_mul_cancel₀ _ hδ₀.ne'],
            P₀.data.hexp_eq, P₀.data.hscale x₀ hx₀_δ _ hδu'_δ _ hlam 1]
          have hpeq : (⟨dist p₀ x / δ₀ * ((1 : UI) : ℝ), by simpa using hlam⟩ : UI) = projUI (dist p₀ x / δ₀) :=
            Subtype.ext (by simp [projUI_of_mem hlam])
          rw [hpeq, ← e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ _ hδu'_δ _), ← hinit_end,
            e₀.right_inv hmemΩ]
        have hsm_eq : dist p₀ x • u' = v := by
          have := P₀.data.hleft_inv x₀ hx₀_δ _ hdu'_δ
          rw [hexp_eq, P₀.data.hleft_inv x₀ hx₀_δ v hvδ] at this; exact this.symm
        rw [hdx] at hsm_eq
        exact smul_right_injective E hv_pos.ne' (by
          simpa [smul_smul, mul_inv_cancel₀ hv_pos.ne'] using hsm_eq)
      have hv0_x : v₀ x = (gNorm P₀.G x₀ v)⁻¹ • v := (hv₀_uniq hx_uniq hmd_v).symm
      have hproj_eq : projP (v₀ x) = ((gNorm P₀.G x₀ v)⁻¹ : ℝ) * projP v := by
        rw [hv0_x]; apply Complex.ext <;> simp [projP, map_smul, inner_smul_left]
      have hpx_ne : projP (v₀ x) ≠ 0 := by
        rw [hproj_eq]; exact mul_ne_zero (by exact_mod_cast (inv_pos.mpr hv_pos).ne') hv_ang.1
      have harg_eq : Complex.arg (projP (v₀ x)) = Complex.arg (projP v) := by
        rw [hproj_eq]; exact Complex.arg_real_mul _ (inv_pos.mpr hv_pos)
      obtain ⟨k, hk1, hk2⟩ := hv_ang.2
      have hθ_eq : θ x = Complex.arg (projP v) / (2 * Real.pi) - ⌊Complex.arg (projP v) / (2 * Real.pi)⌋ := by
        change (if projP (v₀ x) = 0 then 0 else Int.fract (Complex.arg (projP (v₀ x)) / (2 * Real.pi))) = _
        rw [if_neg hpx_ne, harg_eq, Int.fract]
      refine ⟨k + ⌊Complex.arg (projP v) / (2 * Real.pi)⌋, ?_, ?_⟩
      · change a < θ x + _; rw [hθ_eq]; push_cast; linarith
      · change θ x + _ < b; rw [hθ_eq]; push_cast; linarith
    have hW_euc_pos : 0 < Measure.hausdorffMeasure (m : ℝ) W_euc := by
      have hfin_pos : 0 < Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) W_euc :=
        hW_euc_open.measure_pos _ ⟨u₀, hu0_mem⟩
      rwa [finrank_euclideanSpace_fin] at hfin_pos
    have hpull : W_euc ⊆ (fun x => P₀.data.invMap x₀ (e₀ x)) ''
        ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' W_euc) := by
      intro v hv
      refine ⟨e₀.symm (P₀.data.expMap (x₀, v)), mem_image_of_mem _ hv, ?_⟩
      dsimp only; rw [P₀.data.hexp_eq, e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ v hv.1.1 1), ← P₀.data.hexp_eq, P₀.data.hleft_inv x₀ hx₀_δ v hv.1.1]
    have hinv_lip_on : ∃ U₀ ∈ 𝓝 u₀, ∃ C₀ : ℝ≥0,
        U₀ ⊆ W_euc ∧ LipschitzOnWith C₀ (fun x => P₀.data.invMap x₀ (e₀ x))
          ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) := by
      have hinv_cd := P₀.data.hinv_c1_V x₀ hx₀_r (P₀.data.expMap (x₀, u₀)) (by
        have hlt := (hunit_δ ((ρ_d / 2)⁻¹ • u₀) (by
          simp only [gNorm_smul, abs_of_pos (inv_pos.mpr (half_pos hρ_d)), hgn_u0,
            inv_mul_cancel₀ (half_pos hρ_d).ne', le_refl]) (ρ_d / 2) (half_pos hρ_d).le (by change δ₀ / 2 / 2 ≤ δ₀; linarith [hδ₀])).2
        exact ⟨(x₀, u₀), ⟨rfl, by
          have hsq := hlt.trans (by nlinarith [P₀.data.hε] : (P₀.data.ε / 2) ^ 2 < P₀.data.ε ^ 2)
          have hsm : (ρ_d / 2) • (ρ_d / 2)⁻¹ • u₀ = u₀ := by rw [smul_smul, mul_inv_cancel₀ (half_pos hρ_d).ne', one_smul]
          rw [hsm] at hsq; exact hsq⟩, rfl⟩)
      obtain ⟨V_inv, hV_inv, C_inv, hC_inv⟩ := contDiffAt_locally_lipschitz hinv_cd
      have hpre := (P₀.data.hexp_c1 x₀ hx₀_δ u₀ hu0_δ').continuousAt.preimage_mem_nhds hV_inv
      obtain ⟨U₀, hU₀_sub, hU₀_open, hu0_U₀⟩ := mem_nhds_iff.mp (inter_mem (hW_euc_open.mem_nhds hu0_mem) hpre)
      refine ⟨U₀, hU₀_open.mem_nhds hu0_U₀, C_inv * P₀.C_lip, fun v hv => (hU₀_sub hv).1, ?_⟩
      refine hC_inv.comp (P₀.hlip_chart.mono ?_) ?_
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨y, hyW, hy_eq⟩ := (hU₀_sub hv).1.2
        dsimp only at hy_eq ⊢
        have : e₀.symm (P₀.data.expMap (x₀, v)) = y := by rw [← hy_eq, e₀.left_inv (P₀.hW_sub_U hyW).1]
        rwa [this]
      · rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [P₀.data.hexp_eq, e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ v (hU₀_sub hv).1.1.1 1), ← P₀.data.hexp_eq]
        exact (hU₀_sub hv).2
    obtain ⟨U₀, hU₀_nhds, C₀, hU₀_sub, hC₀⟩ := hinv_lip_on
    obtain ⟨U₀', hU₀'_sub, hU₀'_open, hu0_U₀'⟩ := mem_nhds_iff.mp hU₀_nhds
    have hU₀'_pos : 0 < Measure.hausdorffMeasure (m : ℝ) U₀' := by
      have := hU₀'_open.measure_pos (μ := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)) ⟨u₀, hu0_U₀'⟩
      rwa [finrank_euclideanSpace_fin] at this
    have hsub_img : U₀' ⊆ (fun x => P₀.data.invMap x₀ (e₀ x)) ''
        ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) := fun v hv =>
      ⟨e₀.symm (P₀.data.expMap (x₀, v)), mem_image_of_mem _ (hU₀'_sub hv), by
        dsimp only; rw [P₀.data.hexp_eq, e₀.right_inv (P₀.data.hgeod_mem x₀ hx₀_δ v (hU₀_sub (hU₀'_sub hv)).1.1 1),
          ← P₀.data.hexp_eq, P₀.data.hleft_inv x₀ hx₀_δ v (hU₀_sub (hU₀'_sub hv)).1.1]⟩
    have hineq : Measure.hausdorffMeasure (m : ℝ) U₀' ≤
        (C₀ : ℝ≥0∞) ^ (m : ℝ) * μ ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) :=
      (measure_mono hsub_img).trans (hC₀.hausdorffMeasure_image_le (Nat.cast_nonneg m))
    have hpos_img : 0 < μ ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) := by
      by_contra hle; push Not at hle
      have h0 : μ ((fun v => e₀.symm (P₀.data.expMap (x₀, v))) '' U₀) = 0 := le_antisymm hle bot_le
      rw [h0, mul_zero] at hineq
      exact hU₀'_pos.ne' (le_antisymm hineq bot_le)
    exact lt_of_lt_of_le hpos_img (measure_mono ((image_mono hU₀_sub).trans hW_sub_wedge))
  let c : ℝ := μ.real Set.univ
  have hc_pos : 0 < c := by
    have h1 := hwedge_pos 0 1 zero_lt_one
    have h2 : 0 < μ Set.univ := lt_of_lt_of_le h1 (measure_mono (subset_univ _))
    exact ENNReal.toReal_pos h2.ne' (measure_ne_top μ Set.univ)
  let F : ℝ → ℝ := fun t => (⌊t⌋ : ℝ) + c⁻¹ * μ.real {x : M | θ x < Int.fract t}
  have hF_period : ∀ t : ℝ, F (t + 1) = F t + 1 := fun t => by
    simp only [F, Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]; ring
  have hF_arc : ∀ a b : ℝ, a < b → b ≤ a + 1 →
      μ.real {x : M | InArc (θ x) a b} = c * (F b - F a) := by
    intro a b hab hba
    have hfl_le : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab.le
    have hfl_hi : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
      have := Int.floor_mono hba; rwa [Int.floor_add_one] at this
    have hrc : ⌊b⌋ = ⌊a⌋ ∨ ⌊b⌋ = ⌊a⌋ + 1 := by omega
    have hlt_meas : ∀ t : ℝ, MeasurableSet {x : M | θ x < t} := fun t => hθ_meas measurableSet_Iio
    rcases hrc with hEq | hSucc
    · have hfab : Int.fract a < Int.fract b := by
        simp only [Int.fract, hEq]; linarith
      have hset : {x : M | InArc (θ x) a b} = {x : M | Int.fract a < θ x ∧ θ x < Int.fract b} := by
        ext x; constructor
        · rintro ⟨k, hk1, hk2⟩
          have hk_eq : k = ⌊a⌋ := by
            have h1 : (⌊a⌋ : ℝ) + Int.fract a < θ x + k := by linarith [Int.floor_add_fract a]
            have h2 : θ x + k < (⌊a⌋ : ℝ) + Int.fract b := by rw [← hEq]; linarith [Int.floor_add_fract b]
            have hθ1 : 0 ≤ θ x := (hθ_mem x).1; have hθ2 : θ x < 1 := (hθ_mem x).2
            have hlow : (-1 : ℝ) < (k : ℝ) - ⌊a⌋ := by linarith [Int.fract_nonneg a]
            have hhigh : (k : ℝ) - ⌊a⌋ < 1 := by linarith [Int.fract_lt_one b]
            have : -1 < k - ⌊a⌋ := by exact_mod_cast hlow
            have : k - ⌊a⌋ < 1 := by exact_mod_cast hhigh
            omega
          subst hk_eq
          exact ⟨by linarith [Int.floor_add_fract a], by rw [← hEq] at hk2; linarith [Int.floor_add_fract b]⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⌊a⌋, by linarith [Int.floor_add_fract a],
            by rw [← hEq]; linarith [Int.floor_add_fract b]⟩
      rw [hset]
      have hdiff_eq : {x : M | Int.fract a < θ x ∧ θ x < Int.fract b} =
          ({x : M | θ x < Int.fract b} \ {x : M | θ x < Int.fract a}) \ {x : M | θ x = Int.fract a} := by
        ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1.le⟩, h1.ne'⟩
        · rintro ⟨⟨h2, h1⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
      have hsub_meas : {x : M | θ x < Int.fract a} ⊆ {x : M | θ x < Int.fract b} :=
        fun x hx => hx.trans hfab
      rw [hdiff_eq, measureReal_sdiff_null (by rw [measureReal_def, hray_null _, ENNReal.toReal_zero]),
        measureReal_def, measure_sdiff hsub_meas (hlt_meas _).nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub_meas) (measure_ne_top μ _)]
      simp only [← measureReal_def]
      simp only [F, hEq]; field_simp [hc_pos.ne']; ring
    · have hfb_le : Int.fract b ≤ Int.fract a := by
        simp only [Int.fract, hSucc, Int.cast_add, Int.cast_one]; linarith
      have hset : {x : M | InArc (θ x) a b} =
          ({x : M | Int.fract a < θ x} ∪ {x : M | θ x < Int.fract b}) := by
        ext x; constructor
        · rintro ⟨k, hk1, hk2⟩
          by_cases h1 : k = ⌊a⌋
          · left; subst h1; change Int.fract a < θ x; linarith [Int.floor_add_fract a]
          · right
            have h2 : k = ⌊b⌋ := by
              have hθ1 : 0 ≤ θ x := (hθ_mem x).1; have hθ2 : θ x < 1 := (hθ_mem x).2
              have ha_f := Int.floor_add_fract a; have hb_f := Int.floor_add_fract b
              have hlow : (-1 : ℝ) < (k : ℝ) - ⌊a⌋ := by linarith [Int.fract_nonneg a]
              have hhigh : (k : ℝ) - ⌊b⌋ < 1 := by linarith [Int.fract_lt_one b]
              have : -1 < k - ⌊a⌋ := by exact_mod_cast hlow
              have : k - ⌊b⌋ < 1 := by exact_mod_cast hhigh
              omega
            subst h2; change θ x < Int.fract b; linarith [Int.floor_add_fract b]
        · rintro (h1 | h2)
          · change Int.fract a < θ x at h1
            have hθ2 : θ x < 1 := (hθ_mem x).2
            exact ⟨⌊a⌋, by linarith [Int.floor_add_fract a],
              by linarith [Int.floor_add_fract b, Int.fract_nonneg b,
                show (⌊b⌋ : ℝ) = ⌊a⌋ + 1 by exact_mod_cast hSucc]⟩
          · change θ x < Int.fract b at h2
            have hθ1 : 0 ≤ θ x := (hθ_mem x).1
            exact ⟨⌊b⌋, by linarith [Int.floor_add_fract a, Int.fract_lt_one a,
                show (⌊b⌋ : ℝ) = ⌊a⌋ + 1 by exact_mod_cast hSucc],
              by linarith [Int.floor_add_fract b]⟩
      have hdisj : Disjoint {x : M | Int.fract a < θ x} {x : M | θ x < Int.fract b} :=
        Set.disjoint_left.mpr fun x h1 h2 => (h2.trans_le hfb_le).not_gt h1
      rw [hset, measureReal_union hdisj (hlt_meas _)]
      have hcomp_eq : {x : M | Int.fract a < θ x} = (Set.univ \ {x : M | θ x < Int.fract a}) \ {x : M | θ x = Int.fract a} := by
        ext x; simp only [Set.mem_sdiff, mem_univ, true_and, mem_ofPred_eq, not_lt]; constructor
        · intro h; exact ⟨h.le, h.ne'⟩
        · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      rw [hcomp_eq, measureReal_sdiff_null (by rw [measureReal_def, hray_null _, ENNReal.toReal_zero]),
        measureReal_def, measure_sdiff (subset_univ _) (hlt_meas _).nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top μ _)]
      simp only [← measureReal_def]
      change c - μ.real {x : M | θ x < Int.fract a} + μ.real {x : M | θ x < Int.fract b} = c * (F b - F a)
      simp only [F, hSucc, Int.cast_add, Int.cast_one]; field_simp [hc_pos.ne']; ring
  have hF_strict : StrictMono F := fun a b hab => by
    by_cases h1 : b ≤ a + 1
    · have hpos := ENNReal.toReal_pos (hwedge_pos a b hab).ne' (measure_ne_top μ _)
      change 0 < μ.real {x : M | InArc (θ x) a b} at hpos
      rw [hF_arc a b hab h1] at hpos
      nlinarith
    · push Not at h1
      have hstep : F a < F (a + 1) := by rw [hF_period]; linarith
      have hle_ind : ∀ n : ℕ, F a < F (a + (n + 1 : ℝ)) := fun n => by
        induction n with
        | zero => simpa using hstep
        | succ n ih =>
          rw [show a + ((n + 1 : ℕ) + 1 : ℝ) = (a + (n + 1 : ℝ)) + 1 by push_cast; ring, hF_period]; linarith
      let n : ℕ := ⌊b - a⌋₊
      have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.lt_floor_add_one (b - a); rw [show ⌊b - a⌋₊ = 0 from h0] at this; push_cast at this; linarith)
      have hlo : a + n ≤ b := by linarith [Nat.floor_le (by linarith : 0 ≤ b - a)]
      have hhi : b ≤ a + n + 1 := by linarith [Nat.lt_floor_add_one (b - a)]
      have hFa_n : F a < F (a + n) := by
        have := hle_ind (n - 1)
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
        rwa [hcast] at this
      rcases hlo.eq_or_lt with hEq | hlt
      · rwa [← hEq]
      · have hpos := ENNReal.toReal_pos (hwedge_pos (a + n) b hlt).ne' (measure_ne_top μ _)
        change 0 < μ.real {x : M | InArc (θ x) (a + n) b} at hpos
        rw [hF_arc (a + n) b hlt hhi] at hpos
        nlinarith
  have hF_cont : Continuous F := by
    have hlt_cont : ∀ t : ℝ,
        Tendsto (fun s : ℝ => μ.real {x : M | θ x < s}) (𝓝 t) (𝓝 (μ.real {x : M | θ x < t})) := by
      intro t
      have hmono : Monotone (fun s : ℝ => μ.real {x : M | θ x < s}) := fun s₁ s₂ h =>
        measureReal_mono (fun x hx => lt_of_lt_of_le hx h)
      have hleft : Tendsto (fun n : ℕ => μ.real {x : M | θ x < t - 1 / (n + 1 : ℝ)}) atTop
          (𝓝 (μ.real {x : M | θ x < t})) := by
        have hU : (⋃ n : ℕ, {x : M | θ x < t - 1 / (n + 1 : ℝ)}) = {x : M | θ x < t} := by
          ext x; simp only [mem_iUnion, mem_ofPred_eq]; constructor
          · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
          · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); exact ⟨n, by linarith⟩
        have hm : Monotone (fun n : ℕ => {x : M | θ x < t - 1 / (n + 1 : ℝ)}) := fun i j hij x hx => by
          have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
          have h2 : θ x < t - 1 / ((i : ℝ) + 1) := hx
          change θ x < t - 1 / ((j : ℝ) + 1); linarith
        have ht1 := tendsto_measure_iUnion_atTop hm (μ := μ)
        rw [hU] at ht1
        exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht1
      have hright : Tendsto (fun n : ℕ => μ.real {x : M | θ x < t + 1 / (n + 1 : ℝ)}) atTop
          (𝓝 (μ.real {x : M | θ x < t})) := by
        have hI : (⋂ n : ℕ, {x : M | θ x < t + 1 / (n + 1 : ℝ)}) = {x : M | θ x ≤ t} := by
          ext x; simp only [mem_iInter, mem_ofPred_eq]; constructor
          · intro h; by_contra hgt; push Not at hgt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt); linarith [h n]
          · intro hx n; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        have ha : Antitone (fun n : ℕ => {x : M | θ x < t + 1 / (n + 1 : ℝ)}) := fun i j hij x hx => by
          have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
          have h2 : θ x < t + 1 / ((j : ℝ) + 1) := hx
          change θ x < t + 1 / ((i : ℝ) + 1); linarith
        have ht1 := tendsto_measure_iInter_atTop (fun n => (hθ_meas measurableSet_Iio).nullMeasurableSet)
          ha ⟨0, measure_ne_top μ _⟩
        change Tendsto (fun n : ℕ => μ {x : M | θ x < t + 1 / (n + 1 : ℝ)}) atTop (𝓝 (μ (⋂ n : ℕ, {x : M | θ x < t + 1 / (n + 1 : ℝ)}))) at ht1
        rw [hI] at ht1
        have heq_m : μ {x : M | θ x ≤ t} = μ {x : M | θ x < t} := by
          have : {x : M | θ x ≤ t} = {x : M | θ x < t} ∪ {x : M | θ x = t} := by
            ext x; simp [le_iff_lt_or_eq]
          rw [this]; exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hray_null t, add_zero])) (measure_mono subset_union_left)
        rw [heq_m] at ht1
        exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht1
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hleft ε hε
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hright ε hε
      let N := max N1 N2
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / (N + 1 : ℝ) by positivity)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      rw [Real.dist_eq, abs_lt]
      have hlo := hmono (show t - 1 / (N + 1 : ℝ) ≤ s by linarith)
      have hhi := hmono (show s ≤ t + 1 / (N + 1 : ℝ) by linarith)
      have hl1 := hN1 N (le_max_left _ _); rw [Real.dist_eq, abs_lt] at hl1
      have hr1 := hN2 N (le_max_right _ _); rw [Real.dist_eq, abs_lt] at hr1
      exact ⟨by linarith, by linarith⟩
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hEq_F : ∀ s : ℝ, s ∈ Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1) →
        F s = (⌊t⌋ : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - ⌊t⌋} := by
      intro s hs
      rcases hs.2.eq_or_lt with hEq | hlt
      · rw [hEq, hF_period]
        simp only [F, Int.floor_intCast, Int.fract_intCast, add_sub_cancel_left]
        have h0 : {x : M | θ x < 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => (hθ_mem x).1.not_gt hx
        have h1 : {x : M | θ x < 1} = Set.univ := Set.eq_univ_of_forall fun x => (hθ_mem x).2
        rw [h0, h1, measureReal_empty, mul_zero, add_zero]
        change (⌊t⌋ : ℝ) + 1 = (⌊t⌋ : ℝ) + c⁻¹ * c
        field_simp [hc_pos.ne']
      · have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨hs.1, hlt⟩
        simp only [F, hfl]; rw [Int.fract, hfl]
    have hshift : ContinuousAt (fun s : ℝ => (⌊t⌋ : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - ⌊t⌋}) t :=
      continuousAt_const.add (continuousAt_const.mul
        ((hlt_cont (t - ⌊t⌋)).comp
          (continuousAt_id.sub continuousAt_const)))
    have hleft_F : ContinuousAt (fun s : ℝ => ((⌊t⌋ - 1 : ℤ) : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - (⌊t⌋ - 1 : ℤ)}) t :=
      continuousAt_const.add (continuousAt_const.mul
        ((hlt_cont (t - (⌊t⌋ - 1 : ℤ))).comp
          (continuousAt_id.sub continuousAt_const)))
    by_cases hInt : t = (⌊t⌋ : ℝ)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hshift ε hε
      obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hleft_F ε hε
      refine ⟨min (min δ1 δ2) (1 / 2), lt_min (lt_min hδ1 hδ2) (by norm_num), fun s hs => ?_⟩
      have hst_half : |s - t| < 1 / 2 := by simpa [Real.dist_eq] using hs.trans_le (min_le_right _ _)
      rw [abs_lt] at hst_half
      by_cases hge : (⌊t⌋ : ℝ) ≤ s
      · have hsm : s ∈ Icc (⌊t⌋ : ℝ) (⌊t⌋ + 1) := ⟨hge, by linarith [hInt, hst_half.2]⟩
        rw [hEq_F s hsm, hEq_F t ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩]
        exact h1 (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      · push Not at hge
        have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hInt, hst_half.1], by push_cast; linarith⟩
        rw [show F s = ((⌊t⌋ - 1 : ℤ) : ℝ) + c⁻¹ * μ.real {x : M | θ x < s - (⌊t⌋ - 1 : ℤ)} by simp only [F, hfl]; rw [Int.fract, hfl]]
        have hFt_eq : F t = ((⌊t⌋ - 1 : ℤ) : ℝ) + c⁻¹ * μ.real {x : M | θ x < t - (⌊t⌋ - 1 : ℤ)} := by
          rw [hInt]; push_cast
          have h1s : {x : M | θ x < 1} = Set.univ := Set.eq_univ_of_forall fun x => (hθ_mem x).2
          have h0s : {x : M | θ x < 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => (hθ_mem x).1.not_gt hx
          simp only [F, Int.floor_intCast, Int.fract_intCast, h0s, h1s, sub_sub_cancel, measureReal_empty, mul_zero, add_zero]
          change (⌊t⌋ : ℝ) = (⌊t⌋ : ℝ) - 1 + c⁻¹ * c
          field_simp [hc_pos.ne']; ring
        rw [hFt_eq]; exact h2 (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    · have hgt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm hInt)
      refine hshift.congr ?_
      filter_upwards [Ioo_mem_nhds hgt (Int.lt_floor_add_one t)] with s hs
      exact (hEq_F s ⟨hs.1.le, hs.2.le⟩).symm
  have hF_surj : Function.Surjective F := fun y => by
    let k : ℤ := ⌊y⌋
    have hF0 : F 0 = 0 := by
      have h0s : {x : M | θ x < 0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => (hθ_mem x).1.not_gt hx
      simp [F, h0s]
    have hF_int : ∀ n : ℤ, F n = n := fun n => by
      induction n using Int.induction_on with
      | zero => simpa using hF0
      | succ i ih => rw [Int.cast_add, Int.cast_one, hF_period, ih]
      | pred i ih =>
        have hp := hF_period (-(i : ℝ) - 1)
        rw [show -(i : ℝ) - 1 + 1 = -(i : ℝ) by ring] at hp
        rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
        rw [Int.cast_neg, Int.cast_natCast] at ih
        linarith
    have hy_mem : y ∈ Icc (F k) (F (k + 1 : ℤ)) := by
      rw [hF_int k, hF_int (k + 1)]
      exact ⟨Int.floor_le y, by push_cast; exact (Int.lt_floor_add_one y).le⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by push_cast; linarith : (k : ℝ) ≤ (k + 1 : ℤ))
      hF_cont.continuousOn hy_mem
    exact ⟨t, ht⟩
  let eF : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F hF_strict hF_surj
  let q : ℝ → ℝ := eF.symm
  have hq_cont : Continuous q := eF.toHomeomorph.symm.continuous
  have hq_strict : StrictMono q := eF.symm.strictMono
  have hq_period : ∀ t : ℝ, q (t + 1) = q t + 1 := fun t => eF.injective (by
    change eF (eF.symm (t + 1)) = F (eF.symm t + 1)
    rw [eF.apply_symm_apply, hF_period, show F (eF.symm t) = eF (eF.symm t) from rfl, eF.apply_symm_apply])
  refine ⟨e_map, he_cont, he_inj, θ, hθ_meas, q, hq_cont, hq_strict, hq_period, c, hc_pos, ?_, ?_⟩
  · intro a b hab hba
    rw [hF_arc (q a) (q b) (hq_strict hab) (by rw [← hq_period]; exact hq_strict.monotone hba)]
    change c * (eF (eF.symm b) - eF (eF.symm a)) = c * (b - a)
    simp
  · intro v w hvw
    let a_vw : E := ι (w - v)
    have ha_vw_ne : a_vw ≠ 0 := by
      intro h0; exact hvw (sub_eq_zero.mp (hι_inj (by simpa [a_vw, ι] using h0))).symm
    have hnull_vw := null_minDir_hyperplane hm p₀ P₀ hδ₀ hδ₀_W hδ₀_ε ha_vw_ne
    have hbad_sub : {x : M | ¬ ∀ᶠ z in (atTop : Filter ℕ) ×ˢ (𝓝 v ×ˢ 𝓝 w),
        dist x (e_map z.1 z.2.1) < dist x (e_map z.1 z.2.2) ↔ score (θ x) w < score (θ x) v} ⊆
        U_uniqᶜ ∪ {x : M | ∃ u : E, MinDir p₀ P₀ δ₀ x u ∧ ⟪G₀ a_vw, u⟫ = 0} := by
      intro x hx
      by_cases hxU : x ∈ U_uniq
      · by_cases horth : ⟪G₀ a_vw, v₀ x⟫ = 0
        · exact Or.inr ⟨v₀ x, hv₀_spec hxU, horth⟩
        exfalso; apply hx
        have hdiff_ne : ⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫ ≠ 0 := by
          rw [← inner_sub_right, show ι w - ι v = a_vw by simp [a_vw, ι, sub_smul]; abel, hG₀_sym]
          exact horth
        have hpx_ne : projP (v₀ x) ≠ 0 := by
          intro h0
          have h1 : ⟪G₀ (v₀ x), u₁⟫ = 0 := by simpa [projP] using congrArg Complex.re h0
          have h2 : ⟪G₀ (v₀ x), u₂⟫ = 0 := by simpa [projP] using congrArg Complex.im h0
          apply hdiff_ne; simp [ι, inner_add_right, inner_smul_right, h1, h2]
        have hf1 : Tendsto (fun z : ℕ × (ℂ × ℂ) => (dist x (e_map z.1 z.2.1) - dist x p₀) / s z.1)
            (atTop ×ˢ (𝓝 v ×ˢ 𝓝 w)) (𝓝 (-⟪G₀ (v₀ x), ι v⟫)) :=
          Filter.Tendsto.comp (g := fun p : ℕ × ℂ => (dist x (e_map p.1 p.2) - dist x p₀) / s p.1)
            (f := Prod.map id Prod.fst) (hfirst_var hxU v)
            (Filter.Tendsto.prodMap tendsto_id tendsto_fst)
        have hf2 : Tendsto (fun z : ℕ × (ℂ × ℂ) => (dist x (e_map z.1 z.2.2) - dist x p₀) / s z.1)
            (atTop ×ˢ (𝓝 v ×ˢ 𝓝 w)) (𝓝 (-⟪G₀ (v₀ x), ι w⟫)) :=
          Filter.Tendsto.comp (g := fun p : ℕ × ℂ => (dist x (e_map p.1 p.2) - dist x p₀) / s p.1)
            (f := Prod.map id Prod.snd) (hfirst_var hxU w)
            (Filter.Tendsto.prodMap tendsto_id tendsto_snd)
        have hsub_t : Tendsto (fun z : ℕ × (ℂ × ℂ) => (dist x (e_map z.1 z.2.1) - dist x (e_map z.1 z.2.2)) / s z.1)
            (atTop ×ˢ (𝓝 v ×ˢ 𝓝 w)) (𝓝 (⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫)) := by
          exact ((hf1.sub hf2).congr fun z => by ring).trans (by rw [show -⟪G₀ (v₀ x), ι v⟫ - -⟪G₀ (v₀ x), ι w⟫ = ⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫ by ring])
        have hlim_eq : ⟪G₀ (v₀ x), ι w⟫ - ⟪G₀ (v₀ x), ι v⟫ = ‖projP (v₀ x)‖ * (score (θ x) w - score (θ x) v) := by
          rw [hscore_eq hpx_ne w, hscore_eq hpx_ne v]; ring
        rw [hlim_eq] at hsub_t
        have hnorm_pos : 0 < ‖projP (v₀ x)‖ := norm_pos_iff.mpr hpx_ne
        rcases lt_or_gt_of_ne (by intro h; exact hdiff_ne (by rw [hlim_eq, h, sub_self, mul_zero]) : score (θ x) w ≠ score (θ x) v) with hlt | hgt
        · filter_upwards [hsub_t.eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg hnorm_pos (sub_neg.mpr hlt)))] with z hz
          have hd_lt : dist x (e_map z.1 z.2.1) < dist x (e_map z.1 z.2.2) := by
            have := (div_neg_iff.mp hz).resolve_left (fun h => (hs_pos z.1).not_gt h.2)
            linarith
          exact iff_of_true hd_lt hlt
        · filter_upwards [hsub_t.eventually (Ioi_mem_nhds (mul_pos hnorm_pos (sub_pos.mpr hgt)))] with z hz
          have hd_gt : dist x (e_map z.1 z.2.2) < dist x (e_map z.1 z.2.1) := by
            have := (div_pos_iff.mp hz).resolve_right (fun h => (hs_pos z.1).not_gt h.2)
            linarith
          exact iff_of_false hd_gt.not_gt hgt.not_gt
      · exact Or.inl hxU
    exact ae_iff.mpr (le_antisymm ((measure_mono hbad_sub).trans ((measure_union_le _ _).trans_eq
      (by rw [hμ_U_uniq_compl, hnull_vw, add_zero]))) bot_le)

end H3Solution

end

end ManifoldH3

theorem OMA.r383_H3 : OMA.R_mo_437584_R1.H3 := H3_proof

end R383_H3

theorem OMA.solution : type_of% @OMA.S_mo_437584.main :=
  OMA.R_mo_437584_R1.main OMA.r383_H1 OMA.r383_H2 OMA.r383_H3 OMA.r383_H4
