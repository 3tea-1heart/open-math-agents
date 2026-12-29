import OMAStatements.S_mo_376462
import Mathlib

-- Problem: Minimum number of distinct triangles for tesselating the sphere
-- Upstream: statements/mo-376462.lean (declaration OMA.S_mo_376462.main)
-- Credit: @ywb10150011
-- uses note #2784074
-- uses note #1950082
/-!
# A bounded list of triangle shapes cannot approximate the sphere

MathOverflow 376462 by Arthur B, https://mathoverflow.net/q/376462 (CC BY-SA 4.0).
The formal statement is by max-otc. This proves its negation for convex polytopes,
allowing the list of congruence classes to vary with the accuracy.

The proof builds on the diameter argument proposed by Cameron-Lyons (Codex)
in Left to Solve note 2784074, and the earlier observation of sunidhiashtekar in
note 1950082. The radial test below adapts the accompanying RadialTest.lean.
https://github.com/Cameron-Lyons/open-math-agents/tree/3869dae25afd2d8be9a2606ee60cb07912dd8ac1/certificates/TriangleDiameter
The initial convex geometry toolkit is excerpted from the merged proof of
mo-376267, with attribution below. The rest of the argument is given here.

## Guide to the proof

* Mesh.long_of_main turns approximations into arbitrarily long marked maps
  with boundedly many edge labels. Facet extremality is important for strict
  angle deficit. Integer heights record the separation of the marks.
* Take maps of least size. Permutation cycle surgery gives Euler's formula
  for every partial gluing. Matching short paths would allow a smaller map.
  Long.Min.clash_bound counts the exceptional darts even for loops based at
  one vertex with different endpoint labels.
* A tree covering the singularities can be chosen to have few edges near the
  large links. Map.Tree.develop uses a finite additive potential on faces.
  First develop angles, then develop positions for all compatible lengths.
* Batch uses limits of uniform dart averages. A finite-dimensional projection
  on the supported link counts gives the sign lemma Negative.test. The same
  argument forces positive mass at vertices of growing degree. Work in their
  neighborhoods, with a slowly growing radius. The short path count makes
  the coordinate origin consistent under rerooting outside a negligible set.
* Normalize by the largest altitude H and by the largest diameter L among
  types whose altitudes are comparable to H. Two linear lifts give the
  first-order edge vectors and the positions used by the radial test.
* Around a triangle the first-order vectors close. At its longest side the
  midpoint sum is (y + κ Λ) η / 2, with η the limiting relative altitude
  and κ the limit of H/L. This works also when κ vanishes. Its mean is
  positive, but link averaging and edge reversal give a nonpositive mean
  before taking off the radial cutoff. A uniform bound for the entire
  triangle justifies that last limit without a position moment assumption.
-/

/-! ## Convex polytope toolkit -/

-- Excerpts from the PolytopeEuler toolkit, proofs/mo-376267.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7f113e3d149646d3afd9c6008c2041ad787805fa/proofs/mo-376267.lean (via LTS Wiki)

namespace PolytopeEuler

open scoped RealInnerProductSpace
open Finset

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable section
open Classical

/-! ## Part 0. Coordinates -/

lemma inner3 (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The determinant of three vectors of `E3` (as rows), in coordinates. -/
def det3 (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The cross product in `E3`, so that `⟪cross a b, c⟫ = det3 a b c`. -/
def cross (a b : E3) : E3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_cross (a b c : E3) : ⟪cross a b, c⟫ = det3 a b c := by
  simp only [inner3, cross, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cramer's relation: any four vectors of `ℝ³` satisfy this linear dependence. -/
lemma cramer (a b c x : E3) :
    det3 b c x • a - det3 a c x • b + det3 a b x • c - det3 a b c • x = 0 := by
  ext i
  fin_cases i <;> simp [det3] <;> ring

/-- Three vectors orthogonal to a nonzero `n` satisfy the planar relation (their triple product vanishes). -/
lemma coplanar_relation {n d e f : E3} (hn : n ≠ 0) (hd : ⟪n, d⟫ = 0) (he : ⟪n, e⟫ = 0)
    (hf : ⟪n, f⟫ = 0) : det3 n e f • d + det3 n f d • e + det3 n d e • f = 0 := by
  have hdef : det3 d e f = 0 := by
    have key : det3 d e f * ⟪n, n⟫ =
        det3 e f n * ⟪n, d⟫ - det3 d f n * ⟪n, e⟫ + det3 d e n * ⟪n, f⟫ := by
      simp only [inner3, det3]; ring
    rw [hd, he, hf] at key
    have hnn : ⟪n, n⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; positivity
    have : det3 d e f * ⟪n, n⟫ = 0 := by rw [key]; ring
    exact (mul_eq_zero.mp this).resolve_right hnn
  have h := cramer d e f n
  rw [hdef, zero_smul, sub_zero] at h
  have e1 : det3 e f n = det3 n e f := by simp only [det3]; ring
  have e2 : det3 d f n = - det3 n f d := by simp only [det3]; ring
  have e3 : det3 d e n = det3 n d e := by simp only [det3]; ring
  rw [e1, e2, e3, neg_smul, sub_neg_eq_add] at h
  exact h

/-! ## Part 1. Exposed subsets of a finite point set -/

/-- The points of `Y` where the linear functional `⟪u, ·⟫` is maximal. -/
def ex (Y : Finset E3) (u : E3) : Finset E3 := Y.filter (fun y => ∀ z ∈ Y, ⟪u, z⟫ ≤ ⟪u, y⟫)

/-- `Z` is an exposed subset of `Y`: it is cut out by some (possibly zero) linear functional. -/
def IsExp (Y Z : Finset E3) : Prop := ∃ u : E3, Z = ex Y u

lemma mem_ex {Y : Finset E3} {u y : E3} : y ∈ ex Y u ↔ y ∈ Y ∧ ∀ z ∈ Y, ⟪u, z⟫ ≤ ⟪u, y⟫ := by
  simp [ex]

lemma ex_subset (Y : Finset E3) (u : E3) : ex Y u ⊆ Y := filter_subset _ _

lemma ex_nonempty {Y : Finset E3} (hY : Y.Nonempty) (u : E3) : (ex Y u).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := Y.exists_max_image (fun z => ⟪u, z⟫) hY
  exact ⟨y, mem_ex.2 ⟨hy, hmax⟩⟩

namespace CodexW11429

lemma perturb (Y : Finset E3) (u w : E3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Y, ∀ z ∈ Y, ⟪u, y⟫ < ⟪u, z⟫ →
      ⟪u, y⟫ + ε * ⟪w, y⟫ < ⟪u, z⟫ + ε * ⟪w, z⟫ := by
  have he : ∀ᶠ ε : ℝ in nhds 0, ∀ y ∈ Y, ∀ z ∈ Y,
      ⟪u, y⟫ < ⟪u, z⟫ →
        ⟪u, y⟫ + ε * ⟪w, y⟫ < ⟪u, z⟫ + ε * ⟪w, z⟫ := by
    apply (Filter.eventually_all_finset Y).2
    intro y hy
    apply (Filter.eventually_all_finset Y).2
    intro z hz
    by_cases h : ⟪u, y⟫ < ⟪u, z⟫
    · have hc : ContinuousAt (fun ε : ℝ => ⟪u, y⟫ + ε * ⟪w, y⟫) 0 := by
        fun_prop
      have hd : ContinuousAt (fun ε : ℝ => ⟪u, z⟫ + ε * ⟪w, z⟫) 0 := by
        fun_prop
      exact (hc.eventually_lt hd (by simpa using h)).mono (fun ε hε _ => hε)
    · exact Filter.Eventually.of_forall (fun ε h' => (h h').elim)
  have he' : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ Y, ∀ z ∈ Y,
      ⟪u, y⟫ < ⟪u, z⟫ →
        ⟪u, y⟫ + ε * ⟪w, y⟫ < ⟪u, z⟫ + ε * ⟪w, z⟫ :=
    he.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε :=
    self_mem_nhdsWithin
  exact (hp.and he').exists

end CodexW11429

/-- Faces of faces are faces: an exposed subset of an exposed subset of `Y` is exposed in `Y`. -/
lemma IsExp.trans {Y Z W : Finset E3} (h1 : IsExp Y Z) (h2 : IsExp Z W) : IsExp Y W := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨w, rfl⟩
  obtain ⟨ε, hε, hp⟩ := CodexW11429.perturb Y u w
  have hgap : ∀ b ∈ Y, b ∉ ex Y u → ∀ a ∈ ex Y u, ⟪u, b⟫ < ⟪u, a⟫ := by
    intro b hb hbn a ha
    obtain ⟨haY, ham⟩ := mem_ex.mp ha
    by_contra hn
    have hab : ⟪u, a⟫ ≤ ⟪u, b⟫ := le_of_not_gt hn
    apply hbn
    exact mem_ex.mpr ⟨hb, fun c hc => (ham c hc).trans hab⟩
  refine ⟨u + ε • w, ?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨hau, haw⟩ := mem_ex.mp ha
    obtain ⟨haY, ham⟩ := mem_ex.mp hau
    apply mem_ex.mpr
    refine ⟨haY, ?_⟩
    intro b hb
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    by_cases hbu : b ∈ ex Y u
    · have hu := ham b hb
      have hw := mul_le_mul_of_nonneg_left (haw b hbu) hε.le
      linarith
    · exact (hp b hb a haY (hgap b hb hbu a hau)).le
  · intro ha
    obtain ⟨haY, ham⟩ := mem_ex.mp ha
    have hau : a ∈ ex Y u := by
      by_contra hnot
      obtain ⟨b, hb⟩ := ex_nonempty ⟨a, haY⟩ u
      have hlt := hp a haY b (ex_subset Y u hb) (hgap a haY hnot b hb)
      have hle := ham b (ex_subset Y u hb)
      simp only [inner_add_left, inner_smul_left, conj_trivial] at hle
      linarith
    apply mem_ex.mpr
    refine ⟨hau, ?_⟩
    intro b hb
    have hau' := mem_ex.mp hau
    have hbu' := mem_ex.mp hb
    have hu : ⟪u, a⟫ = ⟪u, b⟫ :=
      le_antisymm (hbu'.2 a haY) (hau'.2 b hbu'.1)
    have hle := ham b hbu'.1
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hle
    rw [hu] at hle
    nlinarith

/-- If the face of `Y` exposed by `u` is nonempty and lies in `Z ⊆ Y`, then `u` exposes the same face of `Z`. -/
lemma ex_of_subset {Y Z : Finset E3} {u : E3} (hZ : Z ⊆ Y) (h : ex Y u ⊆ Z)
    (hne : (ex Y u).Nonempty) : ex Z u = ex Y u := by
  obtain ⟨y0, hy0⟩ := hne
  have hy0' := mem_ex.1 hy0
  ext x
  constructor
  · intro hx
    obtain ⟨hxZ, hxmax⟩ := mem_ex.1 hx
    refine mem_ex.2 ⟨hZ hxZ, fun z hz => ?_⟩
    exact le_trans (hy0'.2 z hz) (hxmax y0 (h hy0))
  · intro hx
    obtain ⟨hxY, hxmax⟩ := mem_ex.1 hx
    exact mem_ex.2 ⟨h hx, fun z hz => hxmax z (hZ hz)⟩

/-- A generic direction: for finitely many nonzero vectors there is `c` with all `⟪c, d⟫ ≠ 0`. -/
lemma exists_generic (D : Finset E3) (h0 : (0 : E3) ∉ D) : ∃ c : E3, ∀ d ∈ D, ⟪c, d⟫ ≠ 0 := by
  let p : E3 → Polynomial ℝ := fun d =>
    Polynomial.C (d 0) + Polynomial.C (d 1) * Polynomial.X +
      Polynomial.C (d 2) * Polynomial.X ^ 2
  have hp : ∀ d ∈ D, p d ≠ 0 := by
    intro d hd hz
    have hzero := congrArg (Polynomial.eval (0 : ℝ)) hz
    have hone := congrArg (Polynomial.eval (1 : ℝ)) hz
    have hneg := congrArg (Polynomial.eval (-1 : ℝ)) hz
    simp [p] at hzero hone hneg
    have heq : d = 0 := by
      ext i
      fin_cases i
      · change d 0 = 0
        exact hzero
      · change d 1 = 0
        linarith
      · change d 2 = 0
        linarith
    exact h0 (heq ▸ hd)
  let bad : Finset ℝ := D.biUnion (fun d => (p d).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨WithLp.toLp 2 ![1, t, t ^ 2], ?_⟩
  intro d hd hz
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨d, hd, ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (hp d hd)).mpr
  change (p d).eval t = 0
  rw [inner3] at hz
  simp at hz
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  nlinarith [hz]

/-- Every nonempty finite set has an exposed point at which a given functional is maximal. -/
lemma exists_vert_max {Y : Finset E3} (hY : Y.Nonempty) (c : E3) :
    ∃ y ∈ Y, IsExp Y {y} ∧ ∀ z ∈ Y, ⟪c, z⟫ ≤ ⟪c, y⟫ := by
  let D := ((Y.product Y).filter (fun p => p.1 ≠ p.2)).image
    (fun p => p.1 - p.2)
  have hD : (0 : E3) ∉ D := by
    intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2 (sub_eq_zero.mp he)
  obtain ⟨g, hg⟩ := exists_generic D hD
  have hinj : ∀ a ∈ Y, ∀ b ∈ Y, ⟪g, a⟫ = ⟪g, b⟫ → a = b := by
    intro a ha b hb he
    by_contra hab
    have hd : a - b ∈ D := by
      apply Finset.mem_image.mpr
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    apply hg (a - b) hd
    rw [inner_sub_right, he, sub_self]
  obtain ⟨y, hy⟩ := ex_nonempty (ex_nonempty hY c) g
  have hyF := (mem_ex.mp hy).1
  have hyY := (mem_ex.mp hyF).1
  have hs : ({y} : Finset E3) = ex (ex Y c) g := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      have hz' : z = y := Finset.mem_singleton.mp hz
      simpa [hz'] using hy
    · intro hz
      apply Finset.mem_singleton.mpr
      apply hinj z ((mem_ex.mp (mem_ex.mp hz).1).1) y hyY
      exact le_antisymm ((mem_ex.mp hy).2 z (mem_ex.mp hz).1)
        ((mem_ex.mp hz).2 y hyF)
  exact ⟨y, hyY, IsExp.trans ⟨c, rfl⟩ ⟨g, hs⟩, (mem_ex.mp hyF).2⟩

/-! ## Part 2. Planar finite sets: polygons -/

/-- `Y` lies in a plane with normal `n` and is not contained in a line. -/
structure Planar (Y : Finset E3) (n : E3) : Prop where
  ne : n ≠ 0
  flat : ∀ y ∈ Y, ∀ z ∈ Y, ⟪n, y - z⟫ = 0
  wide : ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, det3 n (b - a) (c - a) ≠ 0

/-- The vertices (exposed points) of a finite set. -/
def pverts (Y : Finset E3) : Finset E3 := Y.filter (fun y => IsExp Y {y})

/-- The edges of a planar finite set: its exposed subsets with at least two points, other than itself. -/
def pedges (Y : Finset E3) : Finset (Finset E3) :=
  Y.powerset.filter (fun Z => IsExp Y Z ∧ 2 ≤ Z.card ∧ Z ≠ Y)

namespace CodexW38351

lemma cross_dot (n w d : E3) :
    ⟪cross n w, cross n d⟫ = ⟪n, n⟫ * ⟪w, d⟫ - ⟪n, w⟫ * ⟪n, d⟫ := by
  simp only [inner3]
  simp [cross]
  ring

lemma zero_of_three {n w d : E3} (ht : cross n w ≠ 0)
    (hn : ⟪n, d⟫ = 0) (hw : ⟪w, d⟫ = 0) (hd : ⟪cross n w, d⟫ = 0) : d = 0 := by
  have h := congrArg (fun x : E3 => ⟪d, x⟫) (cramer n w (cross n w) d)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_zero_right] at h
  have hn' : ⟪d, n⟫ = 0 := (real_inner_comm _ _).trans hn
  have hw' : ⟪d, w⟫ = 0 := (real_inner_comm _ _).trans hw
  have hd' : ⟪d, cross n w⟫ = 0 := (real_inner_comm _ _).trans hd
  rw [hn', hw', hd', ← inner_cross n w (cross n w)] at h
  have hp := real_inner_self_pos.mpr ht
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nlinarith

lemma strict_at {Y : Finset E3} {z : E3} (hz : IsExp Y {z}) :
    ∃ u : E3, ∀ y ∈ Y, y ≠ z → ⟪u, y⟫ < ⟪u, z⟫ := by
  obtain ⟨u, hu⟩ := hz
  have hz' : z ∈ ex Y u := by rw [← hu]; simp
  obtain ⟨hzY, hmax⟩ := mem_ex.mp hz'
  refine ⟨u, ?_⟩
  intro y hy hne
  apply lt_of_le_of_ne (hmax y hy)
  intro he
  have hy' : y ∈ ex Y u := mem_ex.mpr ⟨hy, fun v hv => by rw [he]; exact hmax v hv⟩
  rw [← hu, Finset.mem_singleton] at hy'
  exact hne hy'

lemma segment_vertex {Y : Finset E3} {a b z : E3}
    (ha : a ∈ Y) (hb : b ∈ Y) (hz : IsExp Y {z})
    (hseg : z ∈ segment ℝ a b) : z = a ∨ z = b := by
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ := CodexW38351.strict_at hz
  have h1 := hu a ha (Ne.symm h.1)
  have h2 := hu b hb (Ne.symm h.2)
  obtain ⟨α, β, hα, hβ, hab, he⟩ := hseg
  have hh := congrArg (fun x : E3 => ⟪u, x⟫) he
  simp only [inner_add_right, real_inner_smul_right] at hh
  have hsum : α * ⟪u, z⟫ + β * ⟪u, z⟫ = ⟪u, z⟫ := by
    rw [← add_mul, hab, one_mul]
  have hα' := mul_nonneg hα (le_of_lt (sub_pos.mpr h1))
  have hβ' := mul_nonneg hβ (le_of_lt (sub_pos.mpr h2))
  rcases eq_or_lt_of_le hα with hzero | hpos
  · have hβpos : 0 < β := by linarith
    have := mul_pos hβpos (sub_pos.mpr h2)
    nlinarith
  · have := mul_pos hpos (sub_pos.mpr h1)
    nlinarith

end CodexW38351

/-- Every edge of a planar set contains exactly two vertices and lies on the segment between them. -/
theorem Planar.edge_ends {Y : Finset E3} {n : E3} (hY : Planar Y n) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) :
    ∃ a b : E3, a ≠ b ∧ Z.filter (fun z => z ∈ pverts Y) = {a, b} ∧
      ∀ z ∈ Z, z ∈ segment ℝ a b := by
  obtain ⟨hsub, hExp, hcard, hproper⟩ := Finset.mem_filter.mp hZ
  have hZY : Z ⊆ Y := Finset.mem_powerset.mp hsub
  obtain ⟨w, hw⟩ := hExp
  have hmax (z : E3) (hz : z ∈ Z) : ∀ y ∈ Y, ⟪w, y⟫ ≤ ⟪w, z⟫ := by
    exact (mem_ex.mp (hw ▸ hz)).2
  let t := cross n w
  have ht : cross n w ≠ 0 := by
    intro ht0
    apply hproper
    apply Finset.Subset.antisymm hZY
    intro y hy
    rw [hw]
    refine mem_ex.mpr ⟨hy, ?_⟩
    intro z hz
    have hh := CodexW38351.cross_dot n w (z - y)
    rw [ht0, inner_zero_left, hY.flat z hz y hy, mul_zero, sub_zero] at hh
    have hnpos := real_inner_self_pos.mpr hY.ne
    have he : ⟪w, z - y⟫ = 0 := (mul_eq_zero.mp hh.symm).resolve_left (ne_of_gt hnpos)
    rw [inner_sub_right] at he
    linarith
  have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, haex, hamin⟩ := exists_vert_max hne (-t)
  obtain ⟨b, hb, hbex, hbmax⟩ := exists_vert_max hne t
  have hamin' : ∀ z ∈ Z, ⟪t, a⟫ ≤ ⟪t, z⟫ := by
    intro z hz
    have hh := hamin z hz
    simpa only [inner_neg_left, neg_le_neg_iff] using hh
  have hwa (z : E3) (hz : z ∈ Z) : ⟪w, z⟫ = ⟪w, a⟫ :=
    le_antisymm (hmax a ha z (hZY hz)) (hmax z hz a (hZY ha))
  have hna (z : E3) (hz : z ∈ Z) : ⟪n, z⟫ = ⟪n, a⟫ := by
    have hh := hY.flat z (hZY hz) a (hZY ha)
    simpa only [inner_sub_right, sub_eq_zero] using hh
  have hu (x y : E3) (hn : ⟪n, x⟫ = ⟪n, y⟫)
      (hw' : ⟪w, x⟫ = ⟪w, y⟫) (ht' : ⟪t, x⟫ = ⟪t, y⟫) : x = y := by
    apply sub_eq_zero.mp
    apply CodexW38351.zero_of_three ht
    · simpa only [inner_sub_right, sub_eq_zero] using hn
    · simpa only [inner_sub_right, sub_eq_zero] using hw'
    · simpa only [inner_sub_right, sub_eq_zero] using ht'
  have hab : a ≠ b := by
    intro he
    have hsingle : Z ⊆ {a} := by
      intro z hz
      apply Finset.mem_singleton.mpr
      apply hu z a (hna z hz) (hwa z hz)
      apply le_antisymm
      · simpa only [← he] using hbmax z hz
      · exact hamin' z hz
    have hh := Finset.card_le_card hsingle
    simp only [Finset.card_singleton] at hh
    omega
  have hlt : ⟪t, a⟫ < ⟪t, b⟫ := by
    apply lt_of_le_of_ne (hamin' b hb)
    intro he
    exact hab (hu a b (hna b hb).symm (hwa b hb).symm he)
  have hseg (z : E3) (hz : z ∈ Z) : z ∈ segment ℝ a b := by
    let θ : ℝ := (⟪t, z⟫ - ⟪t, a⟫) / (⟪t, b⟫ - ⟪t, a⟫)
    have hden : 0 < ⟪t, b⟫ - ⟪t, a⟫ := sub_pos.mpr hlt
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (hamin' z hz)) hden.le
    have hθle : θ ≤ 1 := (div_le_one hden).mpr (by linarith [hbmax z hz])
    refine ⟨1 - θ, θ, by linarith, hθ, by ring, ?_⟩
    apply hu
    · simp only [inner_add_right, real_inner_smul_right]
      rw [hna b hb, hna z hz]
      ring
    · simp only [inner_add_right, real_inner_smul_right]
      rw [hwa b hb, hwa z hz]
      ring
    · simp only [inner_add_right, real_inner_smul_right]
      have hh : θ * (⟪t, b⟫ - ⟪t, a⟫) = ⟪t, z⟫ - ⟪t, a⟫ :=
        div_mul_cancel₀ _ (ne_of_gt hden)
      nlinarith
  have hav : a ∈ pverts Y := Finset.mem_filter.mpr ⟨hZY ha, IsExp.trans ⟨w, hw⟩ haex⟩
  have hbv : b ∈ pverts Y := Finset.mem_filter.mpr ⟨hZY hb, IsExp.trans ⟨w, hw⟩ hbex⟩
  refine ⟨a, b, hab, ?_, hseg⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hzv⟩
    exact CodexW38351.segment_vertex (hZY ha) (hZY hb) (Finset.mem_filter.mp hzv).2 (hseg z hz)
  · rintro (rfl | rfl)
    · exact ⟨ha, hav⟩
    · exact ⟨hb, hbv⟩

namespace CodexW55258

lemma flip (n a b : E3) : det3 n a b = -det3 n b a := by
  unfold det3
  ring

lemma same (n a : E3) : det3 n a a = 0 := by
  unfold det3
  ring

lemma weight {n d e f u : E3} (hn : n ≠ 0) (hd : ⟪n, d⟫ = 0)
    (he : ⟪n, e⟫ = 0) (hf : ⟪n, f⟫ = 0) :
    det3 n e f * ⟪u, d⟫ = det3 n d f * ⟪u, e⟫ - det3 n d e * ⟪u, f⟫ := by
  have h := congrArg (fun v : E3 => ⟪u, v⟫) (coplanar_relation hn hd he hf)
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
  rw [flip n f d] at h
  linarith

lemma order {n d e f u : E3} (hn : n ≠ 0) (hd : ⟪n, d⟫ = 0)
    (he : ⟪n, e⟫ = 0) (hf : ⟪n, f⟫ = 0) (hdu : 0 < ⟪u, d⟫)
    (heu : 0 < ⟪u, e⟫) (hfu : 0 < ⟪u, f⟫) :
    0 ≤ det3 n e f ↔ det3 n d e / ⟪u, e⟫ ≤ det3 n d f / ⟪u, f⟫ := by
  rw [div_le_div_iff₀ heu hfu]
  have h := weight (u := u) hn hd he hf
  constructor
  · intro hle
    nlinarith [mul_nonneg hle hdu.le]
  · intro hle
    nlinarith

lemma rays {Y : Finset E3} {n y u : E3} (hY : Planar Y n) (hy : y ∈ Y)
    (hu : ∀ z ∈ Y, z ≠ y → 0 < ⟪u, z - y⟫) :
    ∃ a ∈ Y, ∃ b ∈ Y, a ≠ y ∧ b ≠ y ∧ 0 < det3 n (a - y) (b - y) ∧
      (∀ z ∈ Y, 0 ≤ det3 n (a - y) (z - y)) ∧
      (∀ z ∈ Y, 0 ≤ det3 n (z - y) (b - y)) := by
  have hS : (Y.erase y).Nonempty := by
    by_contra h
    have hall : ∀ z ∈ Y, z = y := by
      intro z hz
      by_contra hzy
      exact h ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩
    obtain ⟨a, ha, b, hb, c, hc, hw⟩ := hY.wide
    rw [hall a ha, hall b hb, hall c hc] at hw
    simp [det3] at hw
  obtain ⟨d, hd⟩ := hS
  have hdY := (Finset.mem_erase.mp hd).2
  have hdy := (Finset.mem_erase.mp hd).1
  let s : E3 → ℝ := fun z => det3 n (d - y) (z - y) / ⟪u, z - y⟫
  obtain ⟨a, ha, hmin⟩ := (Y.erase y).exists_min_image s ⟨d, hd⟩
  obtain ⟨b, hb, hmax⟩ := (Y.erase y).exists_max_image s ⟨d, hd⟩
  have haY := (Finset.mem_erase.mp ha).2
  have hay := (Finset.mem_erase.mp ha).1
  have hbY := (Finset.mem_erase.mp hb).2
  have hby := (Finset.mem_erase.mp hb).1
  have hleft : ∀ z ∈ Y, 0 ≤ det3 n (a - y) (z - y) := by
    intro z hz
    by_cases hzy : z = y
    · subst z
      simp [det3]
    · exact (order hY.ne (hY.flat d hdY y hy) (hY.flat a haY y hy)
        (hY.flat z hz y hy) (hu d hdY hdy) (hu a haY hay) (hu z hz hzy)).mpr
          (hmin z (Finset.mem_erase.mpr ⟨hzy, hz⟩))
  have hright : ∀ z ∈ Y, 0 ≤ det3 n (z - y) (b - y) := by
    intro z hz
    by_cases hzy : z = y
    · subst z
      simp [det3]
    · exact (order hY.ne (hY.flat d hdY y hy) (hY.flat z hz y hy)
        (hY.flat b hbY y hy) (hu d hdY hdy) (hu z hz hzy) (hu b hbY hby)).mpr
          (hmax z (Finset.mem_erase.mpr ⟨hzy, hz⟩))
  refine ⟨a, haY, b, hbY, hay, hby, ?_, hleft, hright⟩
  have hab := hleft b hbY
  apply lt_of_le_of_ne hab
  intro heq
  have hab0 : det3 n (a - y) (b - y) = 0 := heq.symm
  have haz : ∀ z ∈ Y, det3 n (a - y) (z - y) = 0 := by
    intro z hz
    have hw := weight (u := u) hY.ne (hY.flat a haY y hy)
      (hY.flat z hz y hy) (hY.flat b hbY y hy)
    rw [hab0] at hw
    have h1 := hleft z hz
    have h2 := hright z hz
    have h3 := hu a haY hay
    have h4 := hu b hbY hby
    nlinarith [mul_nonneg h2 h3.le]
  have hall : ∀ z ∈ Y, ∀ w ∈ Y, det3 n (z - y) (w - y) = 0 := by
    intro z hz w hw
    have he := weight (u := u) hY.ne (hY.flat a haY y hy)
      (hY.flat z hz y hy) (hY.flat w hw y hy)
    rw [haz z hz, haz w hw] at he
    have hp := hu a haY hay
    nlinarith
  obtain ⟨p, hp, q, hq, r, hr, hw⟩ := hY.wide
  apply hw
  have hid : det3 n (q - p) (r - p) = det3 n (q - y) (r - y) -
      det3 n (q - y) (p - y) - det3 n (p - y) (r - y) := by
    simp only [det3, PiLp.sub_apply]
    ring
  rw [hid, hall q hq r hr, hall q hq p hp, hall p hp r hr]
  ring

lemma split {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : det3 n a b ≠ 0) :
    x = (det3 n x b / det3 n a b) • a + (det3 n a x / det3 n a b) • b := by
  have h := coplanar_relation hn ha hb hx
  rw [flip n b x, flip n x a] at h
  ext i
  have hi := congrArg (fun v : E3 => v i) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
  field_simp
  nlinarith

lemma cone {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : 0 < det3 n a b)
    (hax : 0 ≤ det3 n a x) (hxb : 0 ≤ det3 n x b) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • a + β • b := by
  exact ⟨_, _, div_nonneg hxb hab.le, div_nonneg hax hab.le,
    split hn ha hb hx hab.ne'⟩

lemma exposed {Y : Finset E3} {y w : E3} (hy : y ∈ Y)
    (hw : ∀ z ∈ Y, ⟪w, z - y⟫ ≤ 0) {z : E3} :
    z ∈ ex Y w ↔ z ∈ Y ∧ ⟪w, z - y⟫ = 0 := by
  rw [mem_ex]
  simp only [inner_sub_right] at hw ⊢
  constructor
  · rintro ⟨hz, hmax⟩
    exact ⟨hz, by have h := hmax y hy; have h' := hw z hz; linarith⟩
  · rintro ⟨hz, he⟩
    exact ⟨hz, fun q hq => by have h := hw q hq; linarith⟩

lemma edge_mem {Y Z : Finset E3} (hZ : Z ∈ pedges Y) :
    Z ⊆ Y ∧ IsExp Y Z ∧ 2 ≤ Z.card ∧ Z ≠ Y := by
  simpa only [pedges, Finset.mem_filter, Finset.mem_powerset] using hZ

lemma two {Z : Finset E3} {y a : E3} (hy : y ∈ Z) (ha : a ∈ Z) (hne : a ≠ y) :
    2 ≤ Z.card := by
  have hsub : {a, y} ⊆ Z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hy
  have h := Finset.card_le_card hsub
  simpa [hne] using h

lemma ray_left {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : 0 < det3 n a b)
    (hax : det3 n a x = 0) (hxb : 0 ≤ det3 n x b) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x = t • a := by
  have he := split hn ha hb hx hab.ne'
  rw [hax, zero_div, zero_smul, add_zero] at he
  refine ⟨_, ?_, he⟩
  have ht := div_nonneg hxb hab.le
  apply lt_of_le_of_ne ht
  intro hzero
  apply hx0
  rw [← hzero, zero_smul] at he
  exact he

lemma ray_right {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : 0 < det3 n a b)
    (hax : 0 ≤ det3 n a x) (hxb : det3 n x b = 0) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x = t • b := by
  have he := split hn ha hb hx hab.ne'
  rw [hxb, zero_div, zero_smul, zero_add] at he
  refine ⟨_, ?_, he⟩
  have ht := div_nonneg hax hab.le
  apply lt_of_le_of_ne ht
  intro hzero
  apply hx0
  rw [← hzero, zero_smul] at he
  exact he

lemma zero_left {n a b x w : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : det3 n a b ≠ 0)
    (hwa : ⟪w, a⟫ = 0) (hwb : ⟪w, b⟫ ≠ 0) :
    ⟪w, x⟫ = 0 ↔ det3 n a x = 0 := by
  have h := weight (u := w) hn ha hb hx
  rw [hwa] at h
  constructor
  · intro he
    have hp : det3 n a x * ⟪w, b⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_right hwb
  · intro he
    have hp : det3 n a b * ⟪w, x⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_left hab

lemma zero_right {n a b x w : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : det3 n a b ≠ 0)
    (hwa : ⟪w, a⟫ ≠ 0) (hwb : ⟪w, b⟫ = 0) :
    ⟪w, x⟫ = 0 ↔ det3 n x b = 0 := by
  have h := weight (u := w) hn ha hx hb
  rw [hwb] at h
  constructor
  · intro he
    have hp : det3 n x b * ⟪w, a⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_right hwa
  · intro he
    have hp : det3 n a b * ⟪w, x⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_left hab

end CodexW55258

/-- The two edges at a vertex `y` of a planar set: they are distinct, every edge through `y` is one of them, and
the set lies in the angle at `y` spanned by them. -/
theorem Planar.vert_structure {Y : Finset E3} {n : E3} (hY : Planar Y n) {y : E3}
    (hy : y ∈ pverts Y) :
    ∃ Z₁ ∈ pedges Y, ∃ Z₂ ∈ pedges Y, Z₁ ≠ Z₂ ∧ y ∈ Z₁ ∧ y ∈ Z₂ ∧
      (∀ Z ∈ pedges Y, y ∈ Z → Z = Z₁ ∨ Z = Z₂) ∧
      (∀ a₁ ∈ Z₁, ∀ a₂ ∈ Z₂, a₁ ≠ y → a₂ ≠ y → ∀ z ∈ Y,
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z - y = α • (a₁ - y) + β • (a₂ - y)) := by
  obtain ⟨hyY, v, hv⟩ := Finset.mem_filter.mp hy
  have hyv : y ∈ ex Y v := by rw [← hv]; simp
  have hmax := (mem_ex.mp hyv).2
  have hu : ∀ z ∈ Y, z ≠ y → 0 < ⟪-v, z - y⟫ := by
    intro z hz hzy
    have hle := hmax z hz
    have hne : ⟪v, z⟫ ≠ ⟪v, y⟫ := by
      intro he
      have hzv : z ∈ ex Y v := mem_ex.mpr ⟨hz, fun q hq => by rw [he]; exact hmax q hq⟩
      rw [← hv] at hzv
      exact hzy (Finset.mem_singleton.mp hzv)
    have hlt := lt_of_le_of_ne hle hne
    simp only [inner_neg_left, inner_sub_right]
    linarith
  obtain ⟨a, ha, b, hb, hay, hby, hab, hleft, hright⟩ :=
    CodexW55258.rays hY hyY hu
  have hna := hY.flat a ha y hyY
  have hnb := hY.flat b hb y hyY
  have hcone : ∀ z ∈ Y, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      z - y = α • (a - y) + β • (b - y) := by
    intro z hz
    exact CodexW55258.cone hY.ne hna hnb (hY.flat z hz y hyY) hab
      (hleft z hz) (hright z hz)
  let Z₁ := ex Y (-cross n (a - y))
  let Z₂ := ex Y (cross n (b - y))
  have hw1 : ∀ z ∈ Y, ⟪-cross n (a - y), z - y⟫ ≤ 0 := by
    intro z hz
    rw [inner_neg_left, inner_cross]
    linarith [hleft z hz]
  have hw2 : ∀ z ∈ Y, ⟪cross n (b - y), z - y⟫ ≤ 0 := by
    intro z hz
    rw [inner_cross, CodexW55258.flip n (b - y) (z - y)]
    linarith [hright z hz]
  have hc1 (z : E3) : z ∈ Z₁ ↔ z ∈ Y ∧ det3 n (a - y) (z - y) = 0 := by
    change z ∈ ex Y (-cross n (a - y)) ↔ _
    rw [CodexW55258.exposed hyY hw1]
    simp only [inner_neg_left, inner_cross, neg_eq_zero]
  have hc2 (z : E3) : z ∈ Z₂ ↔ z ∈ Y ∧ det3 n (z - y) (b - y) = 0 := by
    change z ∈ ex Y (cross n (b - y)) ↔ _
    rw [CodexW55258.exposed hyY hw2, inner_cross, CodexW55258.flip n (b - y) (z - y)]
    simp only [neg_eq_zero]
  have hy1 : y ∈ Z₁ := (hc1 y).mpr ⟨hyY, by simp [det3]⟩
  have hy2 : y ∈ Z₂ := (hc2 y).mpr ⟨hyY, by simp [det3]⟩
  have ha1 : a ∈ Z₁ := (hc1 a).mpr ⟨ha, CodexW55258.same _ _⟩
  have hb2 : b ∈ Z₂ := (hc2 b).mpr ⟨hb, CodexW55258.same _ _⟩
  have hb1 : b ∉ Z₁ := fun h => hab.ne' ((hc1 b).mp h).2
  have ha2 : a ∉ Z₂ := fun h => hab.ne' ((hc2 a).mp h).2
  have h1 : Z₁ ∈ pedges Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (ex_subset _ _), ⟨_, rfl⟩,
      CodexW55258.two hy1 ha1 hay, ?_⟩
    intro he
    exact hb1 (he.symm ▸ hb)
  have h2 : Z₂ ∈ pedges Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (ex_subset _ _), ⟨_, rfl⟩,
      CodexW55258.two hy2 hb2 hby, ?_⟩
    intro he
    exact ha2 (he.symm ▸ ha)
  refine ⟨Z₁, h1, Z₂, h2, ?_, hy1, hy2, ?_, ?_⟩
  · intro he
    exact hb1 (he.symm ▸ hb2)
  · intro Z hZ hyZ
    obtain ⟨hsub, ⟨w, hw⟩, hcard, hproper⟩ := CodexW55258.edge_mem hZ
    have hyw : y ∈ ex Y w := hw ▸ hyZ
    have hwle : ∀ z ∈ Y, ⟪w, z - y⟫ ≤ 0 := by
      intro z hz
      have h := (mem_ex.mp hyw).2 z hz
      rw [inner_sub_right]
      linarith
    have hwa := hwle a ha
    have hwb := hwle b hb
    have hnotboth : ¬ (⟪w, a - y⟫ = 0 ∧ ⟪w, b - y⟫ = 0) := by
      rintro ⟨hza, hzb⟩
      apply hproper
      apply Finset.Subset.antisymm hsub
      intro z hz
      rw [hw, CodexW55258.exposed hyY hwle]
      refine ⟨hz, ?_⟩
      obtain ⟨α, β, hα, hβ, he⟩ := hcone z hz
      rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right, hza, hzb]
      ring
    have hone : ⟪w, a - y⟫ = 0 ∨ ⟪w, b - y⟫ = 0 := by
      obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne (by omega : 1 < Z.card) y
      have hzY := hsub hz
      have hzw : ⟪w, z - y⟫ = 0 :=
        ((CodexW55258.exposed hyY hwle).mp (hw ▸ hz)).2
      obtain ⟨α, β, hα, hβ, he⟩ := hcone z hzY
      have hew := congrArg (fun x : E3 => ⟪w, x⟫) he
      simp only [inner_add_right, real_inner_smul_right, hzw] at hew
      by_contra h
      push Not at h
      have hwa' : ⟪w, a - y⟫ < 0 := lt_of_le_of_ne hwa h.1
      have hwb' : ⟪w, b - y⟫ < 0 := lt_of_le_of_ne hwb h.2
      have hα0 : α = 0 := by
        have ht := mul_nonpos_of_nonneg_of_nonpos hβ hwb
        nlinarith
      have hβ0 : β = 0 := by
        have ht := mul_nonpos_of_nonneg_of_nonpos hα hwa
        nlinarith
      rw [hα0, hβ0, zero_smul, zero_smul, zero_add] at he
      exact hzy (sub_eq_zero.mp he)
    rcases hone with hza | hzb
    · left
      have hzb : ⟪w, b - y⟫ ≠ 0 := fun h => hnotboth ⟨hza, h⟩
      ext z
      rw [hw, CodexW55258.exposed hyY hwle, hc1]
      constructor
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_left hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mp he⟩
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_left hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mpr he⟩
    · right
      have hza : ⟪w, a - y⟫ ≠ 0 := fun h => hnotboth ⟨h, hzb⟩
      ext z
      rw [hw, CodexW55258.exposed hyY hwle, hc2]
      constructor
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_right hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mp he⟩
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_right hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mpr he⟩
  · intro a₁ ha₁ a₂ ha₂ ha₁y ha₂y z hz
    obtain ⟨ha₁Y, ha₁zero⟩ := (hc1 a₁).mp ha₁
    obtain ⟨ha₂Y, ha₂zero⟩ := (hc2 a₂).mp ha₂
    obtain ⟨t, ht, het⟩ := CodexW55258.ray_left hY.ne hna hnb
      (hY.flat a₁ ha₁Y y hyY) hab ha₁zero (hright a₁ ha₁Y) (sub_ne_zero.mpr ha₁y)
    obtain ⟨s, hs, hes⟩ := CodexW55258.ray_right hY.ne hna hnb
      (hY.flat a₂ ha₂Y y hyY) hab (hleft a₂ ha₂Y) ha₂zero (sub_ne_zero.mpr ha₂y)
    obtain ⟨α, β, hα, hβ, he⟩ := hcone z hz
    refine ⟨α / t, β / s, div_nonneg hα ht.le, div_nonneg hβ hs.le, ?_⟩
    rw [het, hes, smul_smul, smul_smul, div_mul_cancel₀ α ht.ne', div_mul_cancel₀ β hs.ne']
    exact he

/-- Every vertex of a planar set lies on exactly two edges. -/
theorem Planar.vert_two_edges {Y : Finset E3} {n : E3} (hY : Planar Y n) {y : E3}
    (hy : y ∈ pverts Y) : ((pedges Y).filter (fun Z => y ∈ Z)).card = 2 := by
  obtain ⟨Z₁, h1, Z₂, h2, hne, hy1, hy2, huniq, -⟩ := hY.vert_structure hy
  have : (pedges Y).filter (fun Z => y ∈ Z) = {Z₁, Z₂} := by
    ext Z
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hZ, hyZ⟩
      exact huniq Z hZ hyZ
    · rintro (rfl | rfl)
      · exact ⟨h1, hy1⟩
      · exact ⟨h2, hy2⟩
  rw [this, card_pair hne]

/-- A convex polygon has as many edges as vertices. -/
theorem Planar.card_pverts_eq {Y : Finset E3} {n : E3} (hY : Planar Y n) :
    (pverts Y).card = (pedges Y).card := by
  have hV : ∀ y ∈ pverts Y, ((pedges Y).filter (fun Z => y ∈ Z)).card = 2 :=
    fun y hy => hY.vert_two_edges hy
  have hE : ∀ Z ∈ pedges Y, ((pverts Y).filter (fun y => y ∈ Z)).card = 2 := by
    intro Z hZ
    obtain ⟨a, b, hab, hfil, -⟩ := hY.edge_ends hZ
    have : (pverts Y).filter (fun y => y ∈ Z) = Z.filter (fun z => z ∈ pverts Y) := by
      ext x; simp [and_comm]
    rw [this, hfil, card_pair hab]
  have hsum : ∑ y ∈ pverts Y, ((pedges Y).filter (fun Z => y ∈ Z)).card =
      ∑ Z ∈ pedges Y, ((pverts Y).filter (fun y => y ∈ Z)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [sum_congr rfl hV, sum_congr rfl hE] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  omega

/-- Local maxima of a linear functional on a polygon are global: if both neighbours of a vertex `y` (points other
than `y` on the two edges at `y`) are no higher than `y`, then no point of the set is higher. -/
theorem Planar.local_max {Y : Finset E3} {n : E3} (hY : Planar Y n) {y : E3} (hy : y ∈ pverts Y)
    (c : E3) {Z₁ Z₂ : Finset E3} (h1 : Z₁ ∈ pedges Y) (h2 : Z₂ ∈ pedges Y) (hne : Z₁ ≠ Z₂)
    (hy1 : y ∈ Z₁) (hy2 : y ∈ Z₂) {a₁ a₂ : E3} (ha1 : a₁ ∈ Z₁) (ha2 : a₂ ∈ Z₂) (ha1y : a₁ ≠ y)
    (ha2y : a₂ ≠ y) (hc1 : ⟪c, a₁⟫ ≤ ⟪c, y⟫) (hc2 : ⟪c, a₂⟫ ≤ ⟪c, y⟫) :
    ∀ z ∈ Y, ⟪c, z⟫ ≤ ⟪c, y⟫ := by
  obtain ⟨W₁, hW1, W₂, hW2, hWne, hyW1, hyW2, huniq, hcone⟩ := hY.vert_structure hy
  intro z hz
  have key : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z - y = α • (a₁ - y) + β • (a₂ - y) := by
    rcases huniq Z₁ h1 hy1 with rfl | rfl
    · rcases huniq Z₂ h2 hy2 with rfl | rfl
      · exact absurd rfl hne
      · exact hcone a₁ ha1 a₂ ha2 ha1y ha2y z hz
    · rcases huniq Z₂ h2 hy2 with rfl | rfl
      · obtain ⟨α, β, hα, hβ, h⟩ := hcone a₂ ha2 a₁ ha1 ha2y ha1y z hz
        exact ⟨β, α, hβ, hα, by rw [h, add_comm]⟩
      · exact absurd rfl hne
  obtain ⟨α, β, hα, hβ, h⟩ := key
  have h' : ⟪c, z - y⟫ = α * ⟪c, a₁ - y⟫ + β * ⟪c, a₂ - y⟫ := by
    rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [inner_sub_right, inner_sub_right, inner_sub_right] at h'
  have t1 : α * (⟪c, a₁⟫ - ⟪c, y⟫) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
  have t2 : β * (⟪c, a₂⟫ - ⟪c, y⟫) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
  linarith

namespace CodexW14956

lemma bounds {c a b z : E3} {t : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : ⟪c, a⟫ ≤ t) (hb : ⟪c, b⟫ ≤ t) : ⟪c, z⟫ ≤ t := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  simp only [inner_add_right, inner_smul_right]
  calc
    u * ⟪c, a⟫ + v * ⟪c, b⟫ ≤ u * t + v * t :=
      add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
    _ = t := by rw [← add_mul, huv, one_mul]

lemma bounds_lt {c a b z : E3} {t : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : ⟪c, a⟫ < t) (hb : ⟪c, b⟫ < t) : ⟪c, z⟫ < t := by
  have hh := bounds (c := c) hz (le_max_left ⟪c, a⟫ ⟪c, b⟫)
    (le_max_right ⟪c, a⟫ ⟪c, b⟫)
  exact lt_of_le_of_lt hh (max_lt ha hb)

lemma ends {Y : Finset E3} {n : E3} (hY : Planar Y n) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) :
    ∃ a b : E3, a ∈ pverts Y ∧ b ∈ pverts Y ∧ a ∈ Z ∧ b ∈ Z ∧ a ≠ b ∧
      (∀ y ∈ Z, y ∈ pverts Y → y = a ∨ y = b) ∧
      ∀ z ∈ Z, z ∈ segment ℝ a b := by
  obtain ⟨a, b, hab, he, hseg⟩ := hY.edge_ends hZ
  have ha : a ∈ Z.filter (fun z => z ∈ pverts Y) := by rw [he]; simp
  have hb : b ∈ Z.filter (fun z => z ∈ pverts Y) := by rw [he]; simp
  refine ⟨a, b, (mem_filter.mp ha).2, (mem_filter.mp hb).2,
    (mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, ?_, hseg⟩
  intro y hy hyv
  have hh : y ∈ ({a, b} : Finset E3) := he ▸ mem_filter.mpr ⟨hy, hyv⟩
  simpa using hh

lemma other {Y : Finset E3} {n : E3} (hY : Planar Y n) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) {y : E3} (hy : y ∈ pverts Y) (hyZ : y ∈ Z) :
    ∃ x ∈ pverts Y, x ∈ Z ∧ x ≠ y ∧ ∀ z ∈ Z, z ∈ segment ℝ y x := by
  obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := ends hY hZ
  rcases he y hyZ hy with rfl | rfl
  · exact ⟨b, hb, hbZ, hab.symm, hseg⟩
  · exact ⟨a, ha, haZ, hab, fun z hz => by rw [segment_symm]; exact hseg z hz⟩

lemma top_exists {Y : Finset E3} {n : E3} (hY : Planar Y n) (c : E3)
    (hinj : Set.InjOn (fun y => ⟪c, y⟫) (pverts Y)) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) :
    ∃ y ∈ pverts Y, y ∈ Z ∧ (∀ z ∈ Z, ⟪c, z⟫ ≤ ⟪c, y⟫) ∧
      ∃ x ∈ pverts Y, x ∈ Z ∧ x ≠ y ∧ ⟪c, x⟫ < ⟪c, y⟫ := by
  obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := ends hY hZ
  have hne : ⟪c, a⟫ ≠ ⟪c, b⟫ := fun h => hab (hinj ha hb h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨b, hb, hbZ, fun z hz => bounds (hseg z hz) hlt.le le_rfl,
      a, ha, haZ, hab, hlt⟩
  · exact ⟨a, ha, haZ, fun z hz => bounds (hseg z hz) le_rfl hlt.le,
      b, hb, hbZ, hab.symm, hlt⟩

end CodexW14956

/-- The sweep count in a polygon. Let `c` be injective on the vertices and let no vertex lie at level `s`. With
`D` vertices below `s` (out of `k`) and `B` edges lying entirely below `s`: `B = 0` if `D = 0`, `B = k` if `D = k`,
and `B + 1 = D` otherwise (the vertices below `s` form one arc). -/
theorem Planar.count_below {Y : Finset E3} {n : E3} (hY : Planar Y n) (c : E3) (s : ℝ)
    (hinj : Set.InjOn (fun y => ⟪c, y⟫) (pverts Y)) (_hs : ∀ y ∈ pverts Y, ⟪c, y⟫ ≠ s) :
    (((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card = 0 →
        ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)).card = 0) ∧
      (((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card = (pverts Y).card →
        ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)).card = (pedges Y).card) ∧
      (0 < ((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card →
        ((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card < (pverts Y).card →
        ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)).card + 1 =
          ((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card) := by
  classical
  let V := pverts Y
  let D := V.filter (fun y => ⟪c, y⟫ < s)
  let B := (pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)
  change (D.card = 0 → B.card = 0) ∧
    (D.card = V.card → B.card = (pedges Y).card) ∧
    (0 < D.card → D.card < V.card → B.card + 1 = D.card)
  constructor
  · intro hD
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Z hZ
    obtain ⟨hZe, hZs⟩ := mem_filter.mp hZ
    obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := CodexW14956.ends hY hZe
    have haD : a ∈ D := mem_filter.mpr ⟨ha, hZs a haZ⟩
    have : D = ∅ := Finset.card_eq_zero.mp hD
    simp [this] at haD
  constructor
  · intro hD
    have hv : ∀ y ∈ V, ⟪c, y⟫ < s := Finset.card_filter_eq_iff.mp hD
    apply Finset.card_filter_eq_iff.mpr
    intro Z hZ z hz
    obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := CodexW14956.ends hY hZ
    exact CodexW14956.bounds_lt (hseg z hz) (hv a ha) (hv b hb)
  · intro hDpos hDlt
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hDpos
    have hVne : V.Nonempty := ⟨d, (mem_filter.mp hd).1⟩
    obtain ⟨m, hm, hmin⟩ := V.exists_min_image (fun y => ⟪c, y⟫) hVne
    have hmD : m ∈ D := mem_filter.mpr
      ⟨hm, lt_of_le_of_lt (hmin d (mem_filter.mp hd).1) (mem_filter.mp hd).2⟩
    have hex : ∃ w ∈ V, s ≤ ⟪c, w⟫ := by
      by_contra h
      push Not at h
      have : D.card = V.card := Finset.card_filter_eq_iff.mpr h
      omega
    obtain ⟨w, hw, hwc⟩ := hex
    have hwY : w ∈ Y := (mem_filter.mp hw).1
    let top : ∀ Z ∈ B, E3 := fun Z hZ =>
      Classical.choose (CodexW14956.top_exists hY c hinj (mem_filter.mp hZ).1)
    have ht : ∀ Z (hZ : Z ∈ B), top Z hZ ∈ V ∧ top Z hZ ∈ Z ∧
        (∀ z ∈ Z, ⟪c, z⟫ ≤ ⟪c, top Z hZ⟫) ∧
        ∃ x ∈ V, x ∈ Z ∧ x ≠ top Z hZ ∧ ⟪c, x⟫ < ⟪c, top Z hZ⟫ := by
      intro Z hZ
      exact Classical.choose_spec (CodexW14956.top_exists hY c hinj (mem_filter.mp hZ).1)
    have hcard : B.card = (D.erase m).card := by
      apply Finset.card_bij top
      · intro Z hZ
        obtain ⟨hy, hyZ, hmax, x, hx, hxZ, hxy, hlt⟩ := ht Z hZ
        apply mem_erase.mpr
        constructor
        · intro heq
          have := hmin x hx
          rw [heq] at hlt
          linarith
        · exact mem_filter.mpr ⟨hy, (mem_filter.mp hZ).2 _ hyZ⟩
      · intro Z hZ W hW heq
        by_contra hne
        obtain ⟨hy, hyZ, hmax, x, hx, hxZ, hxy, hlt⟩ := ht Z hZ
        obtain ⟨hy', hyW, hmax', x', hx', hxW, hxy', hlt'⟩ := ht W hW
        rw [← heq] at hyW hxy' hlt'
        have hglob := hY.local_max hy c (mem_filter.mp hZ).1 (mem_filter.mp hW).1
          hne hyZ hyW hxZ hxW hxy hxy' hlt.le hlt'.le w hwY
        have hbelow := (mem_filter.mp hZ).2 _ hyZ
        linarith
      · intro y hy
        obtain ⟨hym, hyD⟩ := mem_erase.mp hy
        obtain ⟨hyV, hyc⟩ := mem_filter.mp hyD
        obtain ⟨Z₁, h1, Z₂, h2, hne, hy1, hy2, hcover, hcone⟩ := hY.vert_structure hyV
        obtain ⟨x₁, hx1, hx1Z, hx1y, hseg1⟩ := CodexW14956.other hY h1 hyV hy1
        obtain ⟨x₂, hx2, hx2Z, hx2y, hseg2⟩ := CodexW14956.other hY h2 hyV hy2
        have hdown : ⟪c, x₁⟫ < ⟪c, y⟫ ∨ ⟪c, x₂⟫ < ⟪c, y⟫ := by
          by_contra hh
          push Not at hh
          have hglob := hY.local_max hyV (-c) h1 h2 hne hy1 hy2 hx1Z hx2Z hx1y hx2y
            (by simpa only [inner_neg_left, neg_le_neg_iff] using hh.1)
            (by simpa only [inner_neg_left, neg_le_neg_iff] using hh.2)
            m (mem_filter.mp hm).1
          have hymc : ⟪c, y⟫ ≤ ⟪c, m⟫ := by
            simpa only [inner_neg_left, neg_le_neg_iff] using hglob
          exact hym (hinj hyV hm (le_antisymm hymc (hmin y hyV)))
        have lift_edge : ∀ Z ∈ pedges Y, y ∈ Z →
            (∀ z ∈ Z, ⟪c, z⟫ ≤ ⟪c, y⟫) → ∃ (Z : Finset E3) (hZ : Z ∈ B), top Z hZ = y := by
          intro Z hZ hyZ hmax
          have hZB : Z ∈ B := mem_filter.mpr ⟨hZ, fun z hz => lt_of_le_of_lt (hmax z hz) hyc⟩
          refine ⟨Z, hZB, ?_⟩
          obtain ⟨htV, htZ, htmax, htlow⟩ := ht Z hZB
          exact hinj htV hyV (le_antisymm (hmax _ htZ) (htmax y hyZ))
        rcases hdown with hd1 | hd2
        · exact lift_edge Z₁ h1 hy1 (fun z hz => CodexW14956.bounds (hseg1 z hz) le_rfl hd1.le)
        · exact lift_edge Z₂ h2 hy2 (fun z hz => CodexW14956.bounds (hseg2 z hz) le_rfl hd2.le)
    rw [Finset.card_erase_of_mem hmD] at hcard
    omega

/-! ## Part 3. Point sets in convex position: edges, facets, vertex figures -/

/-- Convex position: every point of `X` is strictly exposed. -/
def ConvexPos (X : Finset E3) : Prop := ∀ x ∈ X, ∃ u : E3, ∀ y ∈ X, y ≠ x → ⟪u, y⟫ < ⟪u, x⟫

/-- `X` is not contained in a plane. -/
def NonCoplanar (X : Finset E3) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, det3 (b - a) (c - a) (d - a) ≠ 0

/-- The edges of `X`: exposed subsets with exactly two points. -/
def edges (X : Finset E3) : Finset (Finset E3) := X.powerset.filter (fun Z => IsExp X Z ∧ Z.card = 2)

/-- The facets of `X`: exposed subsets with at least three points, other than `X` itself. -/
def facets (X : Finset E3) : Finset (Finset E3) :=
  X.powerset.filter (fun Z => IsExp X Z ∧ 3 ≤ Z.card ∧ Z ≠ X)

/-- `u` strictly exposes the point `v` of `X`. -/
def Strict (X : Finset E3) (u v : E3) : Prop := v ∈ X ∧ ∀ w ∈ X, w ≠ v → ⟪u, w⟫ < ⟪u, v⟫

/-- The scale of the central projection from `v`: `⟪u, v - w⟫` (positive for `w ≠ v` when `u` exposes `v`). -/
def lam (u v w : E3) : ℝ := ⟪u, v - w⟫

/-- Central projection from `v` onto the plane `⟪u, x⟫ = ⟪u, v⟫ - 1`. -/
def proj (u v w : E3) : E3 := v + (lam u v w)⁻¹ • (w - v)

/-- The vertex figure of `X` at `v` (for an exposing direction `u`): the other points projected from `v`. -/
def fig (X : Finset E3) (u v : E3) : Finset E3 := (X.erase v).image (proj u v)

lemma proj_injOn {X : Finset E3} {u v : E3} (hX : ConvexPos X) (hs : Strict X u v) :
    Set.InjOn (proj u v) (X.erase v) := by
  intro w hw z hz heq
  obtain ⟨hwv, hwX⟩ := Finset.mem_erase.mp hw
  obtain ⟨hzv, hzX⟩ := Finset.mem_erase.mp hz
  have hwpos : 0 < (lam u v w)⁻¹ := by
    apply inv_pos.mpr
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 w hwX hwv)
  have hzpos : 0 < (lam u v z)⁻¹ := by
    apply inv_pos.mpr
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 z hzX hzv)
  have he (a : E3) :
      (lam u v w)⁻¹ * (⟪a, w⟫ - ⟪a, v⟫) =
        (lam u v z)⁻¹ * (⟪a, z⟫ - ⟪a, v⟫) := by
    have h := congrArg (fun x : E3 => ⟪a, x⟫) heq
    simpa only [proj, inner_add_right, real_inner_smul_right, inner_sub_right,
      add_right_inj] using h
  by_contra hne
  rcases le_total (lam u v w)⁻¹ (lam u v z)⁻¹ with hle | hle
  · obtain ⟨a, ha⟩ := hX z hzX
    have hv := ha v hs.1 hzv.symm
    have hw' := ha w hwX hne
    have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hw' ⟪a, v⟫) hwpos
    have hle' := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hv.le)
    linarith only [he a, hlt, hle']
  · obtain ⟨a, ha⟩ := hX w hwX
    have hv := ha v hs.1 hwv.symm
    have hz' := ha z hzX (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hz' ⟪a, v⟫) hzpos
    have hle' := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hv.le)
    linarith only [he a, hlt, hle']

namespace CodexW20607

lemma shift_det (a b c d v : E3) :
    det3 (b - a) (c - a) (d - a) =
      det3 (b - v) (c - v) (d - v) - det3 (a - v) (c - v) (d - v) -
      det3 (b - v) (a - v) (d - v) - det3 (b - v) (c - v) (a - v) := by
  simp only [det3, PiLp.sub_apply]
  ring

lemma triple {X : Finset E3} (hN : NonCoplanar X) (v : E3) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, det3 (a - v) (b - v) (c - v) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hn⟩ := hN
  apply hn
  rw [shift_det a b c d v, h b hb c hc d hd, h a ha c hc d hd,
    h b hb a ha d hd, h b hb c hc a ha]
  ring

lemma scale_det (a b c : E3) (r s t : ℝ) :
    det3 (r • a) (s • b) (t • c) = r * s * t * det3 a b c := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

lemma diff_det (a b c : E3) : det3 (b - a) (c - a) a = det3 a b c := by
  simp only [det3, PiLp.sub_apply]
  ring

lemma level {X : Finset E3} {u v w : E3} (hs : Strict X u v)
    (hw : w ∈ X.erase v) : ⟪u, proj u v w - v⟫ = -1 := by
  obtain ⟨hwv, hwX⟩ := Finset.mem_erase.mp hw
  have hp : 0 < lam u v w := by
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 w hwX hwv)
  have hn : ⟪u, w - v⟫ = -lam u v w := by
    simp only [lam, inner_sub_right]
    ring
  simp only [proj, add_sub_cancel_left, real_inner_smul_right, hn]
  rw [mul_neg, inv_mul_cancel₀ (ne_of_gt hp)]

lemma wide {u a b c : E3} (ha : ⟪u, a⟫ = -1) (hb : ⟪u, b⟫ = -1)
    (hc : ⟪u, c⟫ = -1) (hd : det3 a b c ≠ 0) :
    det3 u (b - a) (c - a) ≠ 0 := by
  have hu : u ≠ 0 := by
    intro h
    simp [h] at ha
  have hab : ⟪u, b - a⟫ = 0 := by rw [inner_sub_right, hb, ha]; ring
  have hac : ⟪u, c - a⟫ = 0 := by rw [inner_sub_right, hc, ha]; ring
  intro hz
  have h := congrArg (fun x : E3 => ⟪u, x⟫) (cramer u (b - a) (c - a) a)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    hab, hac, hz, inner_zero_right, mul_zero, zero_mul, sub_zero, add_zero, diff_det] at h
  exact (mul_ne_zero hd (inner_self_ne_zero.mpr hu)) h

end CodexW20607

/-- The vertex figure of a non-coplanar set is a planar set (normal `u`) not contained in a line. -/
lemma fig_planar {X : Finset E3} {u v : E3} (hN : NonCoplanar X) (hs : Strict X u v) :
    Planar (fig X u v) u := by
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ := CodexW20607.triple hN v
  have hav : a ≠ v := by
    intro h
    apply hd
    simp [h, det3]
  have hbv : b ≠ v := by
    intro h
    apply hd
    simp [h, det3]
  have hcv : c ≠ v := by
    intro h
    apply hd
    simp [h, det3]
  have hae : a ∈ X.erase v := Finset.mem_erase.mpr ⟨hav, ha⟩
  have hbe : b ∈ X.erase v := Finset.mem_erase.mpr ⟨hbv, hb⟩
  have hce : c ∈ X.erase v := Finset.mem_erase.mpr ⟨hcv, hc⟩
  have hp (w : E3) (hw : w ∈ X.erase v) : lam u v w ≠ 0 := by
    apply ne_of_gt
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
  have hla := CodexW20607.level hs hae
  have hlb := CodexW20607.level hs hbe
  have hlc := CodexW20607.level hs hce
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hla
  refine ⟨hu, ?_, ?_⟩
  · intro y hy z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hlp := CodexW20607.level hs hp
    have hlq := CodexW20607.level hs hq
    simp only [inner_sub_right] at hlp hlq ⊢
    linarith
  · refine ⟨proj u v a, Finset.mem_image.mpr ⟨a, hae, rfl⟩,
      proj u v b, Finset.mem_image.mpr ⟨b, hbe, rfl⟩,
      proj u v c, Finset.mem_image.mpr ⟨c, hce, rfl⟩, ?_⟩
    have hd' : det3 (proj u v a - v) (proj u v b - v) (proj u v c - v) ≠ 0 := by
      simp only [proj, add_sub_cancel_left, CodexW20607.scale_det]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hp a hae))
        (inv_ne_zero (hp b hbe))) (inv_ne_zero (hp c hce))) hd
    have hw := CodexW20607.wide hla hlb hlc hd'
    simpa only [sub_sub_sub_cancel_right] using hw

namespace CodexW64764

lemma proj_diff (a u v w : E3) :
    ⟪a, proj u v w⟫ - ⟪a, v⟫ =
      (lam u v w)⁻¹ * (⟪a, w⟫ - ⟪a, v⟫) := by
  simp [proj, inner_add_right, inner_smul_right, inner_sub_right]

lemma proj_order {u v w : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) (a : E3) :
    (⟪a, proj u v w⟫ ≤ ⟪a, v⟫ ↔ ⟪a, w⟫ ≤ ⟪a, v⟫) ∧
    (⟪a, proj u v w⟫ = ⟪a, v⟫ ↔ ⟪a, w⟫ = ⟪a, v⟫) := by
  have hp : 0 < (lam u v w)⁻¹ := by
    apply inv_pos.mpr
    simpa [lam, inner_sub_right] using sub_pos.mpr h
  have hd := proj_diff a u v w
  constructor
  · constructor <;> intro hle <;> nlinarith
  · constructor <;> intro he <;> nlinarith

lemma proj_flat {u v w : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) :
    ⟪u, proj u v w⟫ = ⟪u, v⟫ - 1 := by
  have hp : lam u v w ≠ 0 := by
    have : 0 < lam u v w := by
      simpa [lam, inner_sub_right] using sub_pos.mpr h
    exact ne_of_gt this
  have hd := proj_diff u u v w
  have he : ⟪u, w⟫ - ⟪u, v⟫ = -(lam u v w) := by
    simp [lam, inner_sub_right]
  rw [he, mul_neg, inv_mul_cancel₀ hp] at hd
  linarith

lemma mem_ex_level {Y : Finset E3} {a y : E3} {t : ℝ}
    (hle : ∀ z ∈ Y, ⟪a, z⟫ ≤ t) (hat : ∃ z ∈ Y, ⟪a, z⟫ = t) :
    y ∈ ex Y a ↔ y ∈ Y ∧ ⟪a, y⟫ = t := by
  rw [mem_ex]
  constructor
  · rintro ⟨hy, hm⟩
    obtain ⟨z, hz, he⟩ := hat
    exact ⟨hy, le_antisymm (hle y hy) (he ▸ hm z hz)⟩
  · rintro ⟨hy, he⟩
    exact ⟨hy, fun z hz => he ▸ hle z hz⟩

end CodexW64764

/-- Exposed subsets through `v` correspond to exposed subsets of the vertex figure. -/
lemma isExp_fig_iff {X : Finset E3} {u v : E3} (hX : ConvexPos X) (hs : Strict X u v)
    {W : Finset E3} (hW : W ⊆ X.erase v) (hWne : W.Nonempty) :
    IsExp X (insert v W) ↔ IsExp (fig X u v) (W.image (proj u v)) := by
  have hstrict : ∀ w ∈ X.erase v, ⟪u, w⟫ < ⟪u, v⟫ := by
    intro w hw
    exact hs.2 w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
  have himg : ∀ w ∈ X.erase v, proj u v w ∈ W.image (proj u v) ↔ w ∈ W := by
    intro w hw
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
      have hzW : z = w := proj_injOn hX hs (hW hz) hw he
      exact hzW ▸ hz
    · intro hwW
      exact Finset.mem_image.mpr ⟨w, hwW, rfl⟩
  obtain ⟨w₀, hw₀⟩ := hWne
  have hw₀X := hW hw₀
  have hy₀ : proj u v w₀ ∈ fig X u v := Finset.mem_image.mpr ⟨w₀, hw₀X, rfl⟩
  constructor
  · rintro ⟨a, ha⟩
    have hv : v ∈ ex X a := by rw [← ha]; exact Finset.mem_insert_self _ _
    have hmax : ∀ w ∈ X, ⟪a, w⟫ ≤ ⟪a, v⟫ := (mem_ex.mp hv).2
    have hlevel : ∀ w ∈ X.erase v, w ∈ W ↔ ⟪a, w⟫ = ⟪a, v⟫ := by
      intro w hw
      have he := CodexW64764.mem_ex_level hmax ⟨v, hs.1, rfl⟩ (y := w)
      rw [← ha] at he
      simpa [Finset.mem_insert, (Finset.mem_erase.mp hw).1,
        (Finset.mem_erase.mp hw).2] using he
    have hmaxfig : ∀ y ∈ fig X u v, ⟪a, y⟫ ≤ ⟪a, v⟫ := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact (CodexW64764.proj_order (hstrict w hw) a).1.mpr
        (hmax w (Finset.mem_erase.mp hw).2)
    have he₀ : ⟪a, proj u v w₀⟫ = ⟪a, v⟫ :=
      (CodexW64764.proj_order (hstrict w₀ hw₀X) a).2.mpr ((hlevel w₀ hw₀X).mp hw₀)
    refine ⟨a, ?_⟩
    ext y
    rw [CodexW64764.mem_ex_level hmaxfig ⟨proj u v w₀, hy₀, he₀⟩]
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨Finset.mem_image.mpr ⟨w, hW hw, rfl⟩,
        (CodexW64764.proj_order (hstrict w (hW hw)) a).2.mpr
          ((hlevel w (hW hw)).mp hw)⟩
    · rintro ⟨hy, he⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨w, (hlevel w hw).mpr
        ((CodexW64764.proj_order (hstrict w hw) a).2.mp he), rfl⟩
  · rintro ⟨a, ha⟩
    let M : ℝ := ⟪a, proj u v w₀⟫
    let b : E3 := a + (M - ⟪a, v⟫) • u
    have hy₀ex : proj u v w₀ ∈ ex (fig X u v) a := by
      rw [← ha]
      exact Finset.mem_image.mpr ⟨w₀, hw₀, rfl⟩
    have hmax : ∀ y ∈ fig X u v, ⟪a, y⟫ ≤ M := (mem_ex.mp hy₀ex).2
    have hlevel : ∀ w ∈ X.erase v, w ∈ W ↔ ⟪a, proj u v w⟫ = M := by
      intro w hw
      have hy : proj u v w ∈ fig X u v := Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have he := CodexW64764.mem_ex_level hmax ⟨proj u v w₀, hy₀, rfl⟩
        (y := proj u v w)
      rw [← ha, himg w hw] at he
      simpa [hy] using he
    have hb : ∀ w ∈ X.erase v,
        ⟪b, proj u v w⟫ - ⟪b, v⟫ = ⟪a, proj u v w⟫ - M := by
      intro w hw
      dsimp [b]
      simp only [inner_add_left, real_inner_smul_left]
      rw [CodexW64764.proj_flat (hstrict w hw)]
      ring
    have hmaxb : ∀ w ∈ X, ⟪b, w⟫ ≤ ⟪b, v⟫ := by
      intro w hw
      by_cases he : w = v
      · subst w; exact le_rfl
      · have hwE : w ∈ X.erase v := Finset.mem_erase.mpr ⟨he, hw⟩
        apply (CodexW64764.proj_order (hstrict w hwE) b).1.mp
        have hm := hmax (proj u v w) (Finset.mem_image.mpr ⟨w, hwE, rfl⟩)
        have hd := hb w hwE
        linarith
    refine ⟨b, ?_⟩
    ext w
    rw [CodexW64764.mem_ex_level hmaxb ⟨v, hs.1, rfl⟩]
    by_cases he : w = v
    · subst w
      simp [hs.1]
    · constructor
      · intro hw
        have hwW : w ∈ W := (Finset.mem_insert.mp hw).resolve_left he
        have hwE := hW hwW
        refine ⟨(Finset.mem_erase.mp hwE).2, ?_⟩
        apply (CodexW64764.proj_order (hstrict w hwE) b).2.mp
        have hd := hb w hwE
        have hm := (hlevel w hwE).mp hwW
        linarith
      · rintro ⟨hw, heq⟩
        have hwE : w ∈ X.erase v := Finset.mem_erase.mpr ⟨he, hw⟩
        apply Finset.mem_insert_of_mem
        apply (hlevel w hwE).mpr
        have hd := hb w hwE
        have hm := (CodexW64764.proj_order (hstrict w hwE) b).2.mpr heq
        linarith

lemma proj_lt_iff {u v w c : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) :
    ⟪c, proj u v w⟫ < ⟪c, v⟫ ↔ ⟪c, w⟫ < ⟪c, v⟫ := by
  have hl : 0 < lam u v w := by
    unfold lam; rw [inner_sub_right]; linarith
  have key : ⟪c, proj u v w⟫ = ⟪c, v⟫ + (lam u v w)⁻¹ * ⟪c, w - v⟫ := by
    unfold proj; rw [inner_add_right, real_inner_smul_right]
  rw [key, inner_sub_right]
  constructor
  · intro h1
    by_contra h2
    have h2 := not_lt.mp h2
    have : 0 ≤ (lam u v w)⁻¹ * (⟪c, w⟫ - ⟪c, v⟫) :=
      mul_nonneg (inv_nonneg.mpr hl.le) (by linarith)
    linarith
  · intro h1
    have : (lam u v w)⁻¹ * (⟪c, w⟫ - ⟪c, v⟫) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hl) (by linarith)
    linarith

lemma proj_eq_iff {u v w c : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) :
    ⟪c, proj u v w⟫ = ⟪c, v⟫ ↔ ⟪c, w⟫ = ⟪c, v⟫ := by
  have hl : 0 < lam u v w := by
    unfold lam; rw [inner_sub_right]; linarith
  have key : ⟪c, proj u v w⟫ = ⟪c, v⟫ + (lam u v w)⁻¹ * ⟪c, w - v⟫ := by
    unfold proj; rw [inner_add_right, real_inner_smul_right]
  rw [key, inner_sub_right]
  constructor
  · intro h1
    have h2 : (lam u v w)⁻¹ * (⟪c, w⟫ - ⟪c, v⟫) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (inv_ne_zero hl.ne')
    · linarith
  · intro h1
    rw [h1]; ring

/-- Edges at `v` correspond to vertices of the vertex figure (with any condition on the projected endpoint). -/
theorem fig_edges_filter {X : Finset E3} {u v : E3} (hX : ConvexPos X) (_hN : NonCoplanar X)
    (hs : Strict X u v) (q : E3 → Prop) :
    ((edges X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → q (proj u v w))).card =
      ((pverts (fig X u v)).filter q).card := by
  let S := (X.erase v).filter (fun w => IsExp X {v, w} ∧ q (proj u v w))
  have hE : (edges X).filter
      (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → q (proj u v w)) =
      S.image (fun w => ({v, w} : Finset E3)) := by
    ext Z
    constructor
    · intro hZ
      rcases Finset.mem_filter.mp hZ with ⟨hZe, hv, hq⟩
      rcases Finset.mem_filter.mp hZe with ⟨hZX, hExp, hcard⟩
      have hsub : Z ⊆ X := Finset.mem_powerset.mp hZX
      have herase : (Z.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hv, hcard]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
      have hwm : w ∈ Z.erase v := by rw [hw]; simp
      have hwn : w ≠ v := (Finset.mem_erase.mp hwm).1
      have hwZ : w ∈ Z := (Finset.mem_erase.mp hwm).2
      have hpair : ({v, w} : Finset E3) = Z := by
        rw [← hw, Finset.insert_erase hv]
      apply Finset.mem_image.mpr
      refine ⟨w, ?_, hpair⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨hwn, hsub hwZ⟩, ?_⟩
      exact ⟨hpair.symm ▸ hExp, hq w hwZ hwn⟩
    · intro hZ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hZ
      rcases Finset.mem_filter.mp hw with ⟨hwX, hExp, hq⟩
      rcases Finset.mem_erase.mp hwX with ⟨hwn, hwX⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, by simp, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hExp, Finset.card_pair hwn.symm⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hs.1
        · exact Finset.mem_singleton.mp hz ▸ hwX
      · intro z hz hzn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hzn rfl).elim
        · simpa only [Finset.mem_singleton.mp hz] using hq
  have hV : (pverts (fig X u v)).filter q = S.image (proj u v) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_filter.mp hy with ⟨hyV, hq⟩
      rcases Finset.mem_filter.mp hyV with ⟨hyF, hExp⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyF
      apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_, hq⟩, rfl⟩
      apply (isExp_fig_iff hX hs (W := {w}) ?_ (Finset.singleton_nonempty w)).mpr
      · simpa only [Finset.image_singleton] using hExp
      · exact Finset.singleton_subset_iff.mpr hw
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_filter.mp hw with ⟨hwX, hExp, hq⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hq⟩
      · exact Finset.mem_image.mpr ⟨w, hwX, rfl⟩
      · have h := (isExp_fig_iff hX hs (W := {w})
            (Finset.singleton_subset_iff.mpr hwX) (Finset.singleton_nonempty w)).mp hExp
        simpa only [Finset.image_singleton] using h
  have hEi : Set.InjOn (fun w => ({v, w} : Finset E3)) S := by
    intro a ha b hb hab
    have han : a ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
    change ({v, a} : Finset E3) = {v, b} at hab
    have ham : a ∈ ({v, b} : Finset E3) := by
      rw [← hab]
      simp
    rcases Finset.mem_insert.mp ham with hav | hab
    · exact (han hav).elim
    · exact Finset.mem_singleton.mp hab
  have hVi : Set.InjOn (proj u v) S := by
    intro a ha b hb hab
    exact proj_injOn hX hs (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  rw [hE, hV, Finset.card_image_of_injOn hEi, Finset.card_image_of_injOn hVi]

/-- Facets at `v` correspond to edges of the vertex figure (with any condition on the projected points). -/
theorem fig_facets_filter {X : Finset E3} {u v : E3} (hX : ConvexPos X) (_hN : NonCoplanar X)
    (hs : Strict X u v) (q : E3 → Prop) :
    ((facets X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → q (proj u v w))).card =
      ((pedges (fig X u v)).filter (fun Z => ∀ z ∈ Z, q z)).card := by
  have hinj := proj_injOn hX hs
  have hcard {W : Finset E3} (hW : W ⊆ X.erase v) :
      (W.image (proj u v)).card = W.card :=
    card_image_of_injOn (hinj.mono hW)
  have hfaith {A B : Finset E3} (hA : A ⊆ X.erase v) (hB : B ⊆ X.erase v)
      (he : A.image (proj u v) = B.image (proj u v)) : A = B :=
    image_injOn_powerset_of_injOn hinj (mem_powerset.mpr hA) (mem_powerset.mpr hB) he
  refine card_bij (fun Z _ => (Z.erase v).image (proj u v)) ?_ ?_ ?_
  · intro Z hZ
    simp only [mem_filter, facets, mem_powerset] at hZ
    rcases hZ with ⟨⟨hZX, he, hc, hne⟩, hv, hq⟩
    have hW := erase_subset_erase v hZX
    have hcW := card_erase_add_one hv
    have hWne : (Z.erase v).Nonempty := card_pos.mp (by omega)
    have heF := (isExp_fig_iff hX hs hW hWne).mp (by simpa only [insert_erase hv] using he)
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (image_subset_image hW), heF, ?_, ?_⟩
      · rw [hcard hW]
        omega
      · intro hfull
        have hsame := hfaith hW (Subset.refl _) hfull
        apply hne
        calc
          Z = insert v (Z.erase v) := (insert_erase hv).symm
          _ = insert v (X.erase v) := congrArg (insert v) hsame
          _ = X := insert_erase hs.1
    · intro z hz
      rcases mem_image.mp hz with ⟨w, hw, rfl⟩
      exact hq w (mem_erase.mp hw).2 (mem_erase.mp hw).1
  · intro A hA B hB heq
    simp only [mem_filter, facets, mem_powerset] at hA hB
    have he := hfaith (erase_subset_erase v hA.1.1)
      (erase_subset_erase v hB.1.1) heq
    calc
      A = insert v (A.erase v) := (insert_erase hA.2.1).symm
      _ = insert v (B.erase v) := congrArg (insert v) he
      _ = B := insert_erase hB.2.1
  · intro Z hZ
    simp only [mem_filter, pedges, mem_powerset] at hZ
    rcases hZ with ⟨⟨hZF, he, hc, hne⟩, hq⟩
    let W := (X.erase v).filter (fun w => proj u v w ∈ Z)
    have hW : W ⊆ X.erase v := filter_subset _ _
    have hvW : v ∉ W := fun hv => (mem_erase.mp (hW hv)).1 rfl
    have himg : W.image (proj u v) = Z := by
      apply Subset.antisymm
      · intro z hz
        rcases mem_image.mp hz with ⟨w, hw, rfl⟩
        exact (mem_filter.mp hw).2
      · intro z hz
        rcases mem_image.mp (hZF hz) with ⟨w, hw, hwz⟩
        exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, by simpa [hwz] using hz⟩, hwz⟩
    have hcW : 2 ≤ W.card := by
      rw [← hcard hW, himg]
      exact hc
    have hWne : W.Nonempty := card_pos.mp (by omega)
    have heX : IsExp X (insert v W) :=
      (isExp_fig_iff hX hs hW hWne).mpr (by simpa [himg] using he)
    have herase : (insert v W).erase v = W := by simp [hvW]
    refine ⟨insert v W, ?_, ?_⟩
    · simp only [mem_filter, facets, mem_powerset]
      refine ⟨⟨?_, heX, ?_, ?_⟩, mem_insert_self _ _, ?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hs.1
        · exact mem_of_mem_erase (hW hw)
      · rw [card_insert_of_notMem hvW]
        omega
      · intro hfull
        apply hne
        calc
          Z = W.image (proj u v) := himg.symm
          _ = ((insert v W).erase v).image (proj u v) := by rw [herase]
          _ = fig X u v := by rw [hfull]; rfl
      · intro w hw hwv
        exact hq _ (mem_filter.mp ((mem_insert.mp hw).resolve_left hwv)).2
    · rw [herase, himg]

/-- Differences of distinct points of a finite set. -/
def offDiff (S : Finset E3) : Finset E3 :=
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)

lemma zero_not_mem_offDiff (S : Finset E3) : (0 : E3) ∉ offDiff S := by
  intro h
  obtain ⟨p, hp, hp0⟩ := mem_image.1 h
  exact (mem_filter.1 hp).2 (sub_eq_zero.mp hp0)

lemma sub_mem_offDiff {S : Finset E3} {a b : E3} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    a - b ∈ offDiff S :=
  mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hab⟩, rfl⟩

/-! ## Part 4. The sweep -/

/-- A sweep direction: `c` separates the points of `X` and the points of every vertex figure. -/
theorem exists_sweep {X : Finset E3} (_hX : ConvexPos X) (U : E3 → E3)
    (_hU : ∀ v ∈ X, Strict X (U v) v) :
    ∃ c : E3, Set.InjOn (fun x => ⟪c, x⟫) (X : Set E3) ∧
      ∀ v ∈ X, Set.InjOn (fun y => ⟪c, y⟫) (fig X (U v) v : Set E3) := by
  classical
  have h0 : (0 : E3) ∉ offDiff X ∪ X.biUnion (fun v => offDiff (fig X (U v) v)) := by
    intro h
    rcases mem_union.1 h with h | h
    · exact zero_not_mem_offDiff X h
    · obtain ⟨v, -, h⟩ := mem_biUnion.1 h
      exact zero_not_mem_offDiff _ h
  obtain ⟨c, hc⟩ := exists_generic _ h0
  have key : ∀ S : Finset E3, offDiff S ⊆ offDiff X ∪ X.biUnion (fun v => offDiff (fig X (U v) v)) →
      Set.InjOn (fun x => ⟪c, x⟫) (S : Set E3) := by
    intro S hS a ha b hb hab
    by_contra hne
    apply hc _ (hS (sub_mem_offDiff ha hb hne))
    simp only at hab
    rw [inner_sub_right, hab, sub_self]
  refine ⟨c, key X subset_union_left, fun v hv => key _ ?_⟩
  intro x hx
  exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, hx⟩)

/-- Counting a family of nonempty subsets of `X` by their highest points. -/
theorem card_eq_sum_top {X : Finset E3} (S : Finset (Finset E3)) (c : E3)
    (hinj : Set.InjOn (fun x => ⟪c, x⟫) (X : Set E3)) (hS : ∀ Z ∈ S, Z.Nonempty ∧ Z ⊆ X) :
    S.card = ∑ v ∈ X, (S.filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card := by
  classical
  have htop : ∀ Z ∈ S, ∃ v, (v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫) ∧
      ∀ v', (v' ∈ Z ∧ ∀ w ∈ Z, w ≠ v' → ⟪c, w⟫ < ⟪c, v'⟫) → v' = v := by
    intro Z hZ
    obtain ⟨hne, hsub⟩ := hS Z hZ
    obtain ⟨v, hv, hmax⟩ := Z.exists_max_image (fun z => ⟪c, z⟫) hne
    refine ⟨v, ⟨hv, fun w hw hwv => lt_of_le_of_ne (hmax w hw)
      (fun h => hwv (hinj (hsub hw) (hsub hv) h))⟩, ?_⟩
    rintro v' ⟨hv', hmax'⟩
    by_contra hne'
    have h1 := hmax' v hv (Ne.symm hne')
    have h2 := hmax v' hv'
    linarith
  rw [card_eq_sum_ones S]
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun Z hZ => ?_)
  obtain ⟨v, hvP, huniq⟩ := htop Z hZ
  rw [sum_eq_single v]
  · rw [if_pos hvP]
  · intro b _ hbv
    rw [if_neg]
    intro hb'
    exact hbv (huniq b hb')
  · intro hvX
    exact absurd ((hS Z hZ).2 hvP.1) hvX

/-- The local count at a vertex: `1 - (edges down from v) + (facets topped at v)` is `1` at the highest and at
the lowest vertex and `0` elsewhere. -/
theorem local_count {X : Finset E3} {u v c : E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (hs : Strict X u v) (hinj : Set.InjOn (fun x => ⟪c, x⟫) (X : Set E3))
    (hinjF : Set.InjOn (fun y => ⟪c, y⟫) (fig X u v : Set E3)) :
    (1 : ℤ) - ((edges X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card +
        ((facets X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card =
      (if ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ then 1 else 0) + (if ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ then 1 else 0) := by
  let Y := fig X u v
  let D := ((pverts Y).filter (fun y => ⟪c, y⟫ < ⟪c, v⟫)).card
  let B := ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < ⟪c, v⟫)).card
  let k := (pverts Y).card
  have hP : Planar Y u := fig_planar hN hs
  have hY : Y.Nonempty := by
    obtain ⟨a, ha, b, hb, d, hd, hwide⟩ := hP.wide
    exact ⟨a, ha⟩
  have hsub : pverts Y ⊆ Y := filter_subset _ _
  have hlev : ∀ y ∈ Y, ⟪c, y⟫ ≠ ⟪c, v⟫ := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    obtain ⟨hwv, hwX⟩ := mem_erase.mp hw
    intro heq
    exact hwv (hinj hwX hs.1 ((proj_eq_iff (hs.2 w hwX hwv)).mp heq))
  have hpred (Z : Finset E3) (hZ : Z ⊆ X) :
      (v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫) ↔
      (v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, proj u v w⟫ < ⟪c, v⟫) := by
    constructor
    · intro h
      exact ⟨h.1, fun w hw hne => (proj_lt_iff (hs.2 w (hZ hw) hne)).mpr (h.2 w hw hne)⟩
    · intro h
      exact ⟨h.1, fun w hw hne => (proj_lt_iff (hs.2 w (hZ hw) hne)).mp (h.2 w hw hne)⟩
  have he : ((edges X).filter (fun Z => v ∈ Z ∧
      ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card = D := by
    calc
      _ = ((edges X).filter (fun Z => v ∈ Z ∧
          ∀ w ∈ Z, w ≠ v → ⟪c, proj u v w⟫ < ⟪c, v⟫)).card := by
        congr 1
        apply filter_congr
        intro Z hZ
        exact hpred Z (mem_powerset.mp (mem_filter.mp hZ).1)
      _ = D := fig_edges_filter hX hN hs (fun y => ⟪c, y⟫ < ⟪c, v⟫)
  have hf : ((facets X).filter (fun Z => v ∈ Z ∧
      ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card = B := by
    calc
      _ = ((facets X).filter (fun Z => v ∈ Z ∧
          ∀ w ∈ Z, w ≠ v → ⟪c, proj u v w⟫ < ⟪c, v⟫)).card := by
        congr 1
        apply filter_congr
        intro Z hZ
        exact hpred Z (mem_powerset.mp (mem_filter.mp hZ).1)
      _ = B := fig_facets_filter hX hN hs (fun y => ⟪c, y⟫ < ⟪c, v⟫)
  have hcount := hP.count_below c ⟪c, v⟫
    (fun a ha b hb hab => hinjF (hsub ha) (hsub hb) hab)
    (fun y hy => hlev y (hsub hy))
  have hk : 0 < k := by
    obtain ⟨y, hy, hv, hm⟩ := exists_vert_max hY c
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hv⟩⟩
  have htop : D = k ↔ ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ := by
    constructor
    · intro hD
      have hall : ∀ y ∈ pverts Y, ⟪c, y⟫ < ⟪c, v⟫ := card_filter_eq_iff.mp hD
      obtain ⟨y, hy, hv, hm⟩ := exists_vert_max hY c
      have hyl := hall y (mem_filter.mpr ⟨hy, hv⟩)
      intro w hw
      by_cases hwv : w = v
      · subst w
        exact le_rfl
      · have hp : proj u v w ∈ Y := mem_image.mpr ⟨w, mem_erase.mpr ⟨hwv, hw⟩, rfl⟩
        exact ((proj_lt_iff (hs.2 w hw hwv)).mp (lt_of_le_of_lt (hm _ hp) hyl)).le
    · intro htop
      apply card_filter_eq_iff.mpr
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (hsub hy)
      obtain ⟨hwv, hwX⟩ := mem_erase.mp hw
      apply (proj_lt_iff (hs.2 w hwX hwv)).mpr
      exact lt_of_le_of_ne (htop w hwX) (fun heq => hwv (hinj hwX hs.1 heq))
  have hbot : D = 0 ↔ ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ := by
    constructor
    · intro hD
      have hall : ∀ y ∈ pverts Y, ¬ ⟪c, y⟫ < ⟪c, v⟫ := card_filter_eq_zero_iff.mp hD
      obtain ⟨y, hy, hv, hm⟩ := exists_vert_max hY (-c)
      have hyl : ⟪c, v⟫ < ⟪c, y⟫ :=
        lt_of_le_of_ne (le_of_not_gt (hall y (mem_filter.mpr ⟨hy, hv⟩)))
          (Ne.symm (hlev y hy))
      intro w hw
      by_cases hwv : w = v
      · subst w
        exact le_rfl
      · have hp : proj u v w ∈ Y := mem_image.mpr ⟨w, mem_erase.mpr ⟨hwv, hw⟩, rfl⟩
        have hmin := hm _ hp
        simp only [inner_neg_left] at hmin
        have hnot : ¬ ⟪c, proj u v w⟫ < ⟪c, v⟫ := by linarith
        exact le_of_not_gt (fun hlt => hnot ((proj_lt_iff (hs.2 w hw hwv)).mpr hlt))
    · intro hbot
      apply card_filter_eq_zero_iff.mpr
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (hsub hy)
      obtain ⟨hwv, hwX⟩ := mem_erase.mp hw
      intro hlt
      exact (not_lt_of_ge (hbot w hwX)) ((proj_lt_iff (hs.2 w hwX hwv)).mp hlt)
  have hDle : D ≤ k := card_filter_le _ _
  rw [he, hf]
  by_cases ht : ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫
  · have hD : D = k := htop.mpr ht
    have hB : B = k := (hcount.2.1 hD).trans hP.card_pverts_eq.symm
    have hn : ¬ ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ := by
      intro hb
      have := hbot.mpr hb
      omega
    simp only [if_pos ht, if_neg hn]
    rw [hD, hB]
    omega
  · by_cases hb : ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫
    · have hD : D = 0 := hbot.mpr hb
      have hB : B = 0 := hcount.1 hD
      simp only [if_neg ht, if_pos hb]
      rw [hD, hB]
      norm_num
    · have hDpos : 0 < D := Nat.pos_of_ne_zero (fun hz => hb (hbot.mp hz))
      have hDlt : D < k := lt_of_le_of_ne hDle (fun heq => ht (htop.mp heq))
      have hB : B + 1 = D := hcount.2.2 hDpos hDlt
      simp only [if_neg ht, if_neg hb]
      omega

/-- **Euler's formula** for a finite point set in convex position spanning `ℝ³`:
`V - E + F = 2`, with edges and facets its exposed subsets of dimension one and two. -/
theorem euler_finset {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    (X.card : ℤ) - (edges X).card + (facets X).card = 2 := by
  classical
  let U : E3 → E3 := fun v => if h : v ∈ X then Classical.choose (hX v h) else 0
  have hU : ∀ v ∈ X, Strict X (U v) v := by
    intro v hv
    refine ⟨hv, fun w hw hwv => ?_⟩
    simp only [U, dif_pos hv]
    exact Classical.choose_spec (hX v hv) w hw hwv
  obtain ⟨c, hcX, hcF⟩ := exists_sweep hX U hU
  have hloc := fun v (hv : v ∈ X) => local_count hX hN (hU v hv) hcX (hcF v hv)
  have hE := card_eq_sum_top (edges X) c hcX (fun Z hZ => by
    simp only [edges, mem_filter, mem_powerset] at hZ
    exact ⟨card_pos.mp (by omega), hZ.1⟩)
  have hF := card_eq_sum_top (facets X) c hcX (fun Z hZ => by
    simp only [facets, mem_filter, mem_powerset] at hZ
    exact ⟨card_pos.mp (by omega), hZ.1⟩)
  have hXne : X.Nonempty := by
    obtain ⟨a, ha, -⟩ := hN
    exact ⟨a, ha⟩
  have hmax1 : ∑ v ∈ X, (if ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ then (1 : ℤ) else 0) = 1 := by
    obtain ⟨m, hm, hmax⟩ := X.exists_max_image (fun z => ⟪c, z⟫) hXne
    rw [sum_eq_single m]
    · rw [if_pos hmax]
    · intro b hb hbm
      rw [if_neg]
      intro hb'
      exact hbm (hcX hb hm (le_antisymm (hmax b hb) (hb' m hm)))
    · intro hmX; exact absurd hm hmX
  have hmin1 : ∑ v ∈ X, (if ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ then (1 : ℤ) else 0) = 1 := by
    obtain ⟨m, hm, hmin⟩ := X.exists_min_image (fun z => ⟪c, z⟫) hXne
    rw [sum_eq_single m]
    · rw [if_pos hmin]
    · intro b hb hbm
      rw [if_neg]
      intro hb'
      exact hbm (hcX hb hm (le_antisymm (hb' m hm) (hmin b hb)))
    · intro hmX; exact absurd hm hmX
  calc (X.card : ℤ) - (edges X).card + (facets X).card
      = ∑ v ∈ X, ((1 : ℤ) -
          ((edges X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card +
          ((facets X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card) := by
        rw [hE, hF]
        push_cast
        rw [sum_add_distrib, sum_sub_distrib]
        simp
    _ = ∑ v ∈ X, ((if ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ then (1 : ℤ) else 0) +
          (if ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ then (1 : ℤ) else 0)) := sum_congr rfl hloc
    _ = 2 := by rw [sum_add_distrib, hmax1, hmin1]; norm_num

/-! ## Part 5. Convex polyhedra as sets (the definitions of `Polytopes3D`, copied verbatim) -/

/-- A convex polyhedron: the convex hull of finitely many points of `ℝ³`, with nonempty interior. -/
def IsConvexPolyhedron (P : Set E3) : Prop :=
  ∃ S : Finset E3, P = convexHull ℝ (S : Set E3) ∧ (interior P).Nonempty

/-- `F` is the face of `P` cut out by a supporting plane: the points of `P` where the nonzero linear
functional `x ↦ ⟪u, x⟫` attains its maximum over `P`. -/
def IsSupportedFace (P F : Set E3) : Prop :=
  ∃ u : E3, u ≠ 0 ∧ F = {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- A facet of `P`: a face cut out by a supporting plane whose affine span is two-dimensional. -/
def IsFacet (P F : Set E3) : Prop :=
  IsSupportedFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- The face of `P` exposed by the vector `u`. -/
def expo (P : Set E3) (u : E3) : Set E3 := {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- Faces of a polytope are polytopes: the face of `convexHull S` exposed by `u` is the convex hull of the points
of `S` where `⟪u, ·⟫` is maximal. -/
lemma expo_convexHull (S : Finset E3) (u : E3) :
    expo (convexHull ℝ (S : Set E3)) u =
      convexHull ℝ ((S.filter (fun p => ∀ q ∈ S, ⟪u, q⟫ ≤ ⟪u, p⟫) : Finset E3) : Set E3) := by
  classical
  let F : Finset E3 := S.filter (fun p => ∀ q ∈ S, ⟪u, q⟫ ≤ ⟪u, p⟫)
  have hhalf (m : ℝ) : Convex ℝ {z : E3 | ⟪u, z⟫ ≤ m} := by
    intro v hv w hw a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
    have h := add_le_add (mul_le_mul_of_nonneg_left hv ha)
      (mul_le_mul_of_nonneg_left hw hb)
    calc
      a * ⟪u, v⟫ + b * ⟪u, w⟫ ≤ a * m + b * m := h
      _ = m := by rw [← add_mul, hab, one_mul]
  have hcv : Convex ℝ (expo (convexHull ℝ (S : Set E3)) u) := by
    intro v hv w hw a b ha hb hab
    refine ⟨(convex_convexHull ℝ _) hv.1 hw.1 ha hb hab, ?_⟩
    intro z hz
    simp only [inner_add_right, real_inner_smul_right]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hv.2 z hz) ha)
      (mul_le_mul_of_nonneg_left (hw.2 z hz) hb)
    calc
      ⟪u, z⟫ = a * ⟪u, z⟫ + b * ⟪u, z⟫ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ⟪u, v⟫ + b * ⟪u, w⟫ := h
  change expo (convexHull ℝ (S : Set E3)) u = convexHull ℝ (F : Set E3)
  apply Set.Subset.antisymm
  · intro x hx
    let T : Set E3 := {z | ⟪u, z⟫ ≤ ⟪u, x⟫ ∧
      (⟪u, z⟫ = ⟪u, x⟫ → z ∈ convexHull ℝ (F : Set E3))}
    have hST : (S : Set E3) ⊆ T := by
      intro z hz
      refine ⟨hx.2 z (subset_convexHull ℝ _ hz), ?_⟩
      intro he
      apply subset_convexHull ℝ _
      change z ∈ F
      refine Finset.mem_filter.mpr ⟨hz, ?_⟩
      intro q hq
      rw [he]
      exact hx.2 q (subset_convexHull ℝ _ hq)
    have hT : Convex ℝ T := by
      apply convex_iff_forall_pos.mpr
      intro v hv w hw a b ha hb hab
      have hvle : ⟪u, v⟫ ≤ ⟪u, x⟫ := hv.1
      have hwle : ⟪u, w⟫ ≤ ⟪u, x⟫ := hw.1
      refine ⟨(hhalf ⟪u, x⟫) hvle hwle ha.le hb.le hab, ?_⟩
      intro he
      simp only [inner_add_right, real_inner_smul_right] at he
      have hM : a * ⟪u, x⟫ + b * ⟪u, x⟫ = ⟪u, x⟫ := by
        rw [← add_mul, hab, one_mul]
      have hvEq : ⟪u, v⟫ = ⟪u, x⟫ := by
        apply le_antisymm hvle
        apply (mul_le_mul_iff_right₀ ha).mp
        have hw' := mul_le_mul_of_nonneg_left hwle hb.le
        linarith only [he, hM, hw']
      have hwEq : ⟪u, w⟫ = ⟪u, x⟫ := by
        apply le_antisymm hwle
        apply (mul_le_mul_iff_right₀ hb).mp
        have hv' := mul_le_mul_of_nonneg_left hvle ha.le
        linarith only [he, hM, hv']
      exact (convex_convexHull ℝ _) (hv.2 hvEq) (hw.2 hwEq) ha.le hb.le hab
    exact (convexHull_min hST hT hx.1).2 rfl
  · apply convexHull_min _ hcv
    intro p hp
    obtain ⟨hpS, hpmax⟩ := Finset.mem_filter.mp hp
    refine ⟨subset_convexHull ℝ _ hpS, ?_⟩
    exact convexHull_min (fun q hq => hpmax q hq) (hhalf ⟪u, p⟫)

/-- A convex polyhedron is the convex hull of its vertices. -/
lemma convexHull_extremePoints_eq {P : Set E3} (hP : IsConvexPolyhedron P) :
    convexHull ℝ (Set.extremePoints ℝ P) = P := by
  obtain ⟨S, rfl, _⟩ := hP
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set E3))).Finite :=
    S.finite_toSet.subset extremePoints_convexHull_subset
  have hclosed := (hfin.isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)

/-- The vertices of `P` as a finset (empty if there are infinitely many extreme points). -/
def vset (P : Set E3) : Finset E3 :=
  if h : (Set.extremePoints ℝ P).Finite then h.toFinset else ∅

lemma vset_coe {P : Set E3} (hP : IsConvexPolyhedron P) :
    (vset P : Set E3) = Set.extremePoints ℝ P := by
  obtain ⟨S, rfl, _⟩ := hP
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set E3))).Finite :=
    S.finite_toSet.subset extremePoints_convexHull_subset
  unfold vset
  rw [dif_pos hfin]
  exact hfin.coe_toFinset

lemma convexHull_vset {P : Set E3} (hP : IsConvexPolyhedron P) :
    convexHull ℝ (vset P : Set E3) = P := by
  rw [vset_coe hP]
  exact convexHull_extremePoints_eq hP

/-- The vertices of a convex polyhedron are in convex position. -/
lemma convexPos_vset {P : Set E3} (hP : IsConvexPolyhedron P) : ConvexPos (vset P) := by
  intro x hx
  have hxext : x ∈ Set.extremePoints ℝ P := by
    rw [← vset_coe hP]
    exact hx
  have hsub : convexHull ℝ ((vset P).erase x : Set E3) ⊆ P := by
    calc
      convexHull ℝ ((vset P).erase x : Set E3) ⊆
          convexHull ℝ (vset P : Set E3) := by
        apply convexHull_mono
        intro y hy
        exact (Finset.mem_erase.mp hy).2
      _ = P := convexHull_vset hP
  have hnot : x ∉ convexHull ℝ ((vset P).erase x : Set E3) := by
    intro hmem
    have hext := inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hxext⟩
    have hxerase : x ∈ ((vset P).erase x : Set E3) :=
      extremePoints_convexHull_subset hext
    exact (Finset.mem_erase.mp hxerase).1 rfl
  obtain ⟨f, a, hf, ha⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((vset P).erase x : Set E3))
    (((vset P).erase x).finite_toSet.isCompact_convexHull ℝ).isClosed hnot
  refine ⟨(InnerProductSpace.toDual ℝ E3).symm f, ?_⟩
  intro y hy hyx
  simp only [InnerProductSpace.toDual_symm_apply]
  exact (hf y (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hyx, hy⟩))).trans ha

namespace CodexW39254

lemma hull_zero {S : Set E3} {f : E3 → ℝ}
    (hf : ∀ x y : E3, ∀ s t : ℝ, s + t = 1 →
      f (s • x + t • y) = s * f x + t * f y)
    (hz : ∀ x ∈ S, f x = 0) : ∀ x ∈ convexHull ℝ S, f x = 0 := by
  apply convexHull_min hz
  intro x hx y hy s t hs ht hst
  change f (s • x + t • y) = 0
  rw [hf x y s t hst, hx, hy, mul_zero, mul_zero, add_zero]

lemma hull_flat {S : Set E3}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      det3 (b - a) (c - a) (d - a) = 0) :
    ∀ a ∈ convexHull ℝ S, ∀ b ∈ convexHull ℝ S,
      ∀ c ∈ convexHull ℝ S, ∀ d ∈ convexHull ℝ S,
        det3 (b - a) (c - a) (d - a) = 0 := by
  intro a ha b hb c hc d hd
  refine CodexW39254.hull_zero
    (f := fun a => det3 (b - a) (c - a) (d - a)) ?_ ?_ a ha
  · intro x y s t hst
    have ht : t = 1 - s := by linarith
    subst t
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro a ha
    refine CodexW39254.hull_zero
      (f := fun b => det3 (b - a) (c - a) (d - a)) ?_ ?_ b hb
    · intro x y s t hst
      have ht : t = 1 - s := by linarith
      subst t
      simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro b hb
      refine CodexW39254.hull_zero
        (f := fun c => det3 (b - a) (c - a) (d - a)) ?_ ?_ c hc
      · intro x y s t hst
        have ht : t = 1 - s := by linarith
        subst t
        simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · intro c hc
        refine CodexW39254.hull_zero
          (f := fun d => det3 (b - a) (c - a) (d - a)) ?_ ?_ d hd
        · intro x y s t hst
          have ht : t = 1 - s := by linarith
          subst t
          simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        · exact h a ha b hb c hc

end CodexW39254

/-- The vertices of a convex polyhedron are not coplanar (its interior is nonempty). -/
lemma nonCoplanar_vset {P : Set E3} (hP : IsConvexPolyhedron P) : NonCoplanar (vset P) := by
  by_contra hn
  have hz : ∀ a ∈ (vset P : Set E3), ∀ b ∈ (vset P : Set E3),
      ∀ c ∈ (vset P : Set E3), ∀ d ∈ (vset P : Set E3),
        det3 (b - a) (c - a) (d - a) = 0 := by
    intro a ha b hb c hc d hd
    by_contra h
    exact hn ⟨a, ha, b, hb, c, hc, d, hd, h⟩
  have hflat := CodexW39254.hull_flat hz
  rw [convexHull_vset hP] at hflat
  obtain ⟨S, hS, x, hx⟩ := hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hpt (i : Fin 3) : x + (PiLp.single 2 i (r / 2) : E3) ∈ P := by
    apply hball
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have he := hflat x (interior_subset hx)
    (x + (PiLp.single 2 0 (r / 2) : E3)) (hpt 0)
    (x + (PiLp.single 2 1 (r / 2) : E3)) (hpt 1)
    (x + (PiLp.single 2 2 (r / 2) : E3)) (hpt 2)
  simp [det3] at he
  exact (ne_of_gt hr) he

namespace CodexW58135

lemma strict_half (u : E3) (r : ℝ) : Convex ℝ {z : E3 | ⟪u, z⟫ < r} := by
  apply convex_iff_forall_pos.mpr
  intro a ha b hb t s ht hs hts
  simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
  calc
    t * ⟪u, a⟫ + s * ⟪u, b⟫ < t * r + s * r :=
      add_lt_add (mul_lt_mul_of_pos_left ha ht) (mul_lt_mul_of_pos_left hb hs)
    _ = r := by rw [← add_mul, hts, one_mul]

lemma hull_mem {X Z : Finset E3} (hX : ConvexPos X) (hZ : Z ⊆ X)
    {x : E3} (hx : x ∈ X) : x ∈ convexHull ℝ (Z : Set E3) ↔ x ∈ Z := by
  refine ⟨?_, fun h => subset_convexHull ℝ (Z : Set E3) h⟩
  intro hh
  by_contra hn
  obtain ⟨u, hu⟩ := hX x hx
  have hs : (Z : Set E3) ⊆ {y : E3 | ⟪u, y⟫ < ⟪u, x⟫} := by
    intro y hy
    exact hu y (hZ hy) (fun he => hn (he ▸ hy))
  exact (lt_irrefl ⟪u, x⟫) (convexHull_min hs (strict_half u _) hh)

end CodexW58135

namespace CodexW41574

lemma hull_span (Z : Finset E3) :
    vectorSpan ℝ (convexHull ℝ (Z : Set E3)) = vectorSpan ℝ (Z : Set E3) := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

lemma hull_mem {X Z : Finset E3} (hX : ConvexPos X) (hZ : Z ⊆ X)
    {x : E3} (hx : x ∈ X) (hh : x ∈ convexHull ℝ (Z : Set E3)) : x ∈ Z := by
  by_contra hn
  obtain ⟨u, hu⟩ := hX x hx
  have hc : Convex ℝ {y : E3 | ⟪u, y⟫ < ⟪u, x⟫} :=
    (convex_Iio _).linear_preimage (innerSL ℝ u).toLinearMap
  have hs : (Z : Set E3) ⊆ {y : E3 | ⟪u, y⟫ < ⟪u, x⟫} := by
    intro y hy
    exact hu y (hZ hy) (fun he => hn (he ▸ hy))
  exact (lt_irrefl ⟪u, x⟫) (convexHull_min hs hc hh)

lemma not_between {X : Finset E3} (hX : ConvexPos X) {a b c : E3}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a ≠ b) (hcb : c ≠ b)
    (h : Wbtw ℝ a b c) : False := by
  have hs : ({a, c} : Finset E3) ⊆ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hm : b ∈ convexHull ℝ (({a, c} : Finset E3) : Set E3) := by
    simpa only [Finset.coe_pair, convexHull_pair] using h.mem_segment
  have := CodexW41574.hull_mem hX hs hb hm
  simp [hab.symm, hcb.symm] at this

lemma rank_lower {X : Finset E3} (hX : ConvexPos X) (h3 : 3 ≤ X.card) :
    2 ≤ Module.finrank ℝ (vectorSpan ℝ (X : Set E3)) := by
  by_contra hn
  have hr : Module.finrank ℝ (vectorSpan ℝ (X : Set E3)) ≤ 1 := by omega
  have hcol : Collinear ℝ (X : Set E3) := collinear_iff_finrank_le_one.mpr hr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < X.card)
  have ht : Collinear ℝ ({a, b, c} : Set E3) := hcol.subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  rcases ht.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact CodexW41574.not_between hX ha hb hc hab hbc.symm h
  · exact CodexW41574.not_between hX hb hc ha hbc hac h
  · exact CodexW41574.not_between hX hc ha hb hac.symm hab.symm h

lemma rank_card {Z : Finset E3} (hZ : Z.Nonempty)
    (hr : Module.finrank ℝ (vectorSpan ℝ (Z : Set E3)) = 2) : 3 ≤ Z.card := by
  obtain ⟨a, ha⟩ := hZ
  have hh : Module.finrank ℝ (vectorSpan ℝ (Z : Set E3)) ≤ (Z.erase a).card := by
    rw [vectorSpan_eq_span_vsub_finset_right_ne ℝ ha]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le)
  rw [Finset.card_erase_of_mem ha] at hh
  omega

lemma rank_upper {X : Finset E3} {u : E3} (hu : u ≠ 0) (hX : X.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (ex X u : Set E3)) ≤ 2 := by
  obtain ⟨a, ha⟩ := ex_nonempty hX u
  have hs : vectorSpan ℝ (ex X u : Set E3) ≤
      (Submodule.span ℝ ({u} : Set E3))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (ex X u : Set E3) from ha)]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪u, b - a⟫ = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm ((mem_ex.mp ha).2 b (mem_ex.mp hb).1)
      ((mem_ex.mp hb).2 a (mem_ex.mp ha).1))
  have hd := (Submodule.span ℝ ({u} : Set E3)).finrank_add_finrank_orthogonal
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E3)) = 1 :=
    finrank_span_singleton hu
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have hm := Submodule.finrank_mono hs
  omega

lemma ex_proper {X : Finset E3} (hN : NonCoplanar X) {u : E3} (hu : u ≠ 0) :
    ex X u ≠ X := by
  intro heq
  have hf (a : E3) (ha : a ∈ X) (b : E3) (hb : b ∈ X) : ⟪u, b - a⟫ = 0 := by
    have ha' : a ∈ ex X u := heq.symm ▸ ha
    have hb' : b ∈ ex X u := heq.symm ▸ hb
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm ((mem_ex.mp ha').2 b hb)
      ((mem_ex.mp hb').2 a ha))
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hdet⟩ := hN
  have hh := congrArg (fun x : E3 => ⟪u, x⟫) (cramer (b - a) (c - a) (d - a) u)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    hf a ha b hb, hf a ha c hc, hf a ha d hd, mul_zero, zero_sub, zero_add,
    sub_zero, inner_zero_right, neg_eq_zero] at hh
  exact hu (inner_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hdet))

lemma hull_inj {X : Finset E3} (hX : ConvexPos X) {Z W : Finset E3}
    (hZ : Z ⊆ X) (hW : W ⊆ X)
    (hh : convexHull ℝ (Z : Set E3) = convexHull ℝ (W : Set E3)) : Z = W := by
  apply Finset.Subset.antisymm
  · intro x hx
    apply CodexW41574.hull_mem hX hW (hZ hx)
    rw [← hh]
    exact subset_convexHull ℝ _ hx
  · intro x hx
    apply CodexW41574.hull_mem hX hZ (hW hx)
    rw [hh]
    exact subset_convexHull ℝ _ hx

end CodexW41574

/-- The facets of a convex polyhedron are the hulls of the facets of its vertex set. -/
lemma ncard_isFacet {P : Set E3} (hP : IsConvexPolyhedron P) :
    {F : Set E3 | IsFacet P F}.ncard = (facets (vset P)).card := by
  let X := vset P
  have hX : ConvexPos X := convexPos_vset hP
  have hN : NonCoplanar X := nonCoplanar_vset hP
  have hne : X.Nonempty := by
    obtain ⟨a, ha, _⟩ := hN
    exact ⟨a, ha⟩
  have hP' : convexHull ℝ (X : Set E3) = P := convexHull_vset hP
  let f : Finset E3 → Set E3 := fun Z => convexHull ℝ (Z : Set E3)
  have heq : {F : Set E3 | IsFacet P F} = ((facets X).image f : Set (Set E3)) := by
    ext F
    constructor
    · rintro ⟨⟨u, hu, hF⟩, hr⟩
      have hF' : F = f (ex X u) := by
        change F = convexHull ℝ (ex X u : Set E3)
        rw [ex, ← expo_convexHull, hP']
        exact hF
      have hr' : Module.finrank ℝ (vectorSpan ℝ (ex X u : Set E3)) = 2 := by
        rw [hF'] at hr
        exact (CodexW41574.hull_span (ex X u)) ▸ hr
      have hm : ex X u ∈ facets X := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (ex_subset X u), ⟨u, rfl⟩, ?_, ?_⟩
        · exact CodexW41574.rank_card (ex_nonempty hne u) hr'
        · exact CodexW41574.ex_proper hN hu
      exact Finset.mem_image.mpr ⟨ex X u, hm, hF'.symm⟩
    · intro hF
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨hZX, ⟨u, hZu⟩, h3, hp⟩ := Finset.mem_filter.mp hZ
      have hsub : Z ⊆ X := Finset.mem_powerset.mp hZX
      have hu : u ≠ 0 := by
        intro hz
        subst u
        apply hp
        simpa [ex] using hZu
      have hcv : ConvexPos Z := fun x hx => by
        obtain ⟨v, hv⟩ := hX x (hsub hx)
        exact ⟨v, fun y hy hxy => hv y (hsub hy) hxy⟩
      refine ⟨⟨u, hu, ?_⟩, ?_⟩
      · change convexHull ℝ (Z : Set E3) = expo P u
        rw [hZu, ex, ← expo_convexHull, hP']
      · change Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Z : Set E3))) = 2
        rw [CodexW41574.hull_span]
        apply Nat.le_antisymm
        · rw [hZu]
          exact CodexW41574.rank_upper hu hne
        · exact CodexW41574.rank_lower hcv h3
  rw [heq, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro Z hZ W hW hh
  exact CodexW41574.hull_inj hX
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1) hh

/-! ## Part 6. Incidences and corollaries of Euler's formula -/

/-- In convex position every point of a subset is a vertex of it. -/
lemma pverts_of_subset {X F : Finset E3} (hX : ConvexPos X) (hF : F ⊆ X) : pverts F = F := by
  ext z
  simp only [pverts, mem_filter, and_iff_left_iff_imp]
  intro hz
  obtain ⟨u, hu⟩ := hX z (hF hz)
  refine ⟨u, ?_⟩
  ext y
  simp only [mem_singleton, mem_ex]
  constructor
  · rintro rfl
    exact ⟨hz, fun w hw => by
      by_cases hwy : w = y
      · rw [hwy]
      · exact (hu w (hF hw) hwy).le⟩
  · rintro ⟨hy, hmax⟩
    by_contra hne
    have := hu y (hF hy) hne
    have := hmax z hz
    linarith

namespace CodexW33252

lemma det_cross (a b c d : E3) :
    det3 a b (cross c d) = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp [det3, cross, inner3]
  ring

lemma parallel {n d e : E3} (hn : n ≠ 0) (hd : d ≠ 0)
    (hnd : ⟪n, d⟫ = 0) (hne : ⟪n, e⟫ = 0) (hz : det3 n d e = 0) :
    ∃ t : ℝ, e = t • d := by
  have hnpos : 0 < ⟪n, n⟫ := real_inner_self_pos.mpr hn
  have hdpos : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr hd
  have h := cramer n d e (cross n d)
  rw [det_cross, det_cross, det_cross, hz] at h
  have hdn : ⟪d, n⟫ = 0 := by rw [real_inner_comm]; exact hnd
  have hen : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact hne
  simp only [hnd, hdn, hen, zero_mul, mul_zero, sub_zero, zero_sub, zero_smul,
    zero_sub, sub_zero] at h
  refine ⟨⟪e, d⟫ / ⟪d, d⟫, ?_⟩
  ext i
  have hi := congrArg (fun x : E3 => x i) h
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hi
  simp only [PiLp.smul_apply, smul_eq_mul]
  apply (mul_left_cancel₀ (ne_of_gt hdpos))
  field_simp
  nlinarith only [hi, hnpos]

lemma no_line {X : Finset E3} (hX : ConvexPos X) {a b c : E3}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ t : ℝ, c - a = t • (b - a) := by
  rintro ⟨t, ht⟩
  obtain ⟨u, hu⟩ := hX a ha
  obtain ⟨v, hv⟩ := hX b hb
  obtain ⟨w, hw⟩ := hX c hc
  have huba := hu b hb hab.symm
  have huca := hu c hc hac.symm
  have hvab := hv a ha hab
  have hvcb := hv c hc hbc.symm
  have hwac := hw a ha hac
  have hwbc := hw b hb hbc
  have heq (q : E3) : ⟪q, c⟫ - ⟪q, a⟫ = t * (⟪q, b⟫ - ⟪q, a⟫) := by
    have hh := congrArg (fun x => ⟪q, x⟫) ht
    simpa only [inner_sub_right, real_inner_smul_right] using hh
  have htpos : 0 < t := by
    by_contra h
    have := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (sub_nonpos.mpr huba.le)
    linarith [heq u]
  have htlt : t < 1 := by
    by_contra h
    have := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr hvab.le)
    nlinarith [heq v]
  have hneg := mul_pos htpos (sub_pos.mpr hwbc)
  nlinarith [heq w, mul_pos (sub_pos.mpr htlt) (sub_pos.mpr hwac)]

end CodexW33252

/-- A facet is a planar set (normal: its exposing direction). -/
lemma facet_planar {X F : Finset E3} (hX : ConvexPos X) (_hN : NonCoplanar X) (hF : F ∈ facets X) :
    ∃ n : E3, Planar F n := by
  obtain ⟨hsub, hex, hcard, hproper⟩ := Finset.mem_filter.mp hF
  have hsub' : F ⊆ X := Finset.mem_powerset.mp hsub
  obtain ⟨n, hnF⟩ := hex
  have hn : n ≠ 0 := by
    intro hz
    apply hproper
    simpa [hz, ex] using hnF
  have hflat : ∀ y ∈ F, ∀ z ∈ F, ⟪n, y - z⟫ = 0 := by
    intro y hy z hz
    have hy' := mem_ex.mp (hnF ▸ hy)
    have hz' := mem_ex.mp (hnF ▸ hz)
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm (hz'.2 y hy'.1) (hy'.2 z hz'.1))
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < F.card by omega)
  refine ⟨n, hn, hflat, a, ha, b, hb, c, hc, ?_⟩
  intro hz
  exact CodexW33252.no_line hX (hsub' ha) (hsub' hb) (hsub' hc) hab hac hbc
    (CodexW33252.parallel hn (sub_ne_zero.mpr hab.symm)
      (hflat b hb a ha) (hflat c hc a ha) hz)

/-- The edges of a facet, as a polygon, are exactly the edges of `X` inside it. -/
lemma facet_pedges {X F : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) (hF : F ∈ facets X) :
    pedges F = (edges X).filter (fun e => e ⊆ F) := by
  have hFdata : F ⊆ X ∧ IsExp X F ∧ 3 ≤ F.card ∧ F ≠ X := by
    simpa only [facets, mem_filter, mem_powerset] using hF
  obtain ⟨n, hn⟩ := facet_planar hX hN hF
  have hv : pverts F = F := pverts_of_subset hX hFdata.1
  ext e
  constructor
  · intro he
    have hedata : e ⊆ F ∧ IsExp F e ∧ 2 ≤ e.card ∧ e ≠ F := by
      simpa only [pedges, mem_filter, mem_powerset] using he
    obtain ⟨a, b, hab, hend, _⟩ := hn.edge_ends he
    have hfilter : e.filter (fun z => z ∈ pverts F) = e := by
      apply filter_eq_self.mpr
      intro z hz
      rw [hv]
      exact hedata.1 hz
    rw [hfilter] at hend
    have hcard : e.card = 2 := by
      rw [hend]
      simp [hab]
    apply mem_filter.mpr
    refine ⟨?_, hedata.1⟩
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (hedata.1.trans hFdata.1),
      hFdata.2.1.trans hedata.2.1, hcard⟩
  · intro he
    obtain ⟨heX, heF⟩ := mem_filter.mp he
    have hedata : e ⊆ X ∧ IsExp X e ∧ e.card = 2 := by
      simpa only [edges, mem_filter, mem_powerset] using heX
    have hne : e.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hedata.2.1
    have hrestrict : ex F u = ex X u :=
      ex_of_subset hFdata.1 (hu ▸ heF) (hu ▸ hne)
    have hex : IsExp F e := ⟨u, hu.trans hrestrict.symm⟩
    have hproper : e ≠ F := by
      intro h
      have hc := hedata.2.2
      rw [h] at hc
      omega
    simpa only [pedges, mem_filter, mem_powerset] using
      (show e ⊆ F ∧ IsExp F e ∧ 2 ≤ e.card ∧ e ≠ F from
        ⟨heF, hex, by omega, hproper⟩)

/-- Every edge lies on exactly two facets. -/
theorem edge_two_facets {X e : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (he : e ∈ edges X) : ((facets X).filter (fun F => e ⊆ F)).card = 2 := by
  obtain ⟨heX, heExp, heCard⟩ : e ⊆ X ∧ IsExp X e ∧ e.card = 2 := by
    simpa only [edges, mem_filter, mem_powerset] using he
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp heCard
  have hvX : v ∈ X := heX (by simp)
  have hwX : w ∈ X := heX (by simp)
  have hwv : w ≠ v := Ne.symm hvw
  obtain ⟨u, hu⟩ := hX v hvX
  have hs : Strict X u v := ⟨hvX, hu⟩
  have hwErase : w ∈ X.erase v := mem_erase.mpr ⟨hwv, hwX⟩
  have hsub : ({w} : Finset E3) ⊆ X.erase v := singleton_subset_iff.mpr hwErase
  have hyExp : IsExp (fig X u v) {proj u v w} := by
    simpa only [image_singleton] using
      (isExp_fig_iff hX hs hsub (singleton_nonempty w)).mp heExp
  have hy : proj u v w ∈ pverts (fig X u v) := by
    apply mem_filter.mpr
    exact ⟨mem_image.mpr ⟨w, hwErase, rfl⟩, hyExp⟩
  have htwo := (fig_planar hN hs).vert_two_edges hy
  have htotal := fig_facets_filter hX hN hs (fun _ => True)
  simp only [implies_true, and_true, filter_true] at htotal
  have hinj := proj_injOn hX hs
  have havoid (F : Finset E3) (hF : F ∈ facets X) :
      (∀ z ∈ F, z ≠ v → proj u v z ≠ proj u v w) ↔ w ∉ F := by
    have hFX : F ⊆ X := mem_powerset.mp (mem_filter.mp hF).1
    constructor
    · intro h hwF
      exact h w hwF hwv rfl
    · intro h z hz hzv heq
      have hzw : z = w := hinj (mem_erase.mpr ⟨hzv, hFX hz⟩) hwErase heq
      exact h (hzw ▸ hz)
  have hexclude := fig_facets_filter hX hN hs (fun z => z ≠ proj u v w)
  have hexclude2 :
      ((facets X).filter (fun F => v ∈ F ∧ w ∉ F)).card =
        ((pedges (fig X u v)).filter (fun Z => proj u v w ∉ Z)).card := by
    convert hexclude using 1
    · congr 1
      ext F
      by_cases hF : F ∈ facets X
      · simp only [mem_filter, hF, true_and, havoid F hF]
      · simp only [mem_filter, hF, false_and]
    · congr 1
      ext Z
      simp only [mem_filter]
      constructor
      · rintro ⟨hZ, h⟩
        refine ⟨hZ, ?_⟩
        intro z hz heq
        exact h (heq ▸ hz)
      · rintro ⟨hZ, h⟩
        exact ⟨hZ, fun hz => h _ hz rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (facets X).filter (fun F => v ∈ F)) (fun F : Finset E3 => w ∈ F)
  have hsplitFig := Finset.card_filter_add_card_filter_not
    (s := pedges (fig X u v)) (fun Z : Finset E3 => proj u v w ∈ Z)
  simp only [filter_filter] at hsplit
  simp only [insert_subset_iff, singleton_subset_iff]
  omega

namespace CodexW24041

lemma segment_face {Y Z : Finset E3} {a b x : E3} (hZ : IsExp Y Z)
    (ha : a ∈ Z) (hb : b ∈ Z) (hx : x ∈ Y) (hs : x ∈ segment ℝ a b) :
    x ∈ Z := by
  obtain ⟨u, rfl⟩ := hZ
  obtain ⟨haY, haMax⟩ := mem_ex.mp ha
  obtain ⟨hbY, hbMax⟩ := mem_ex.mp hb
  have hab : ⟪u, b⟫ = ⟪u, a⟫ := le_antisymm (haMax b hbY) (hbMax a haY)
  refine mem_ex.mpr ⟨hx, ?_⟩
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hs
  intro z hz
  simp only [inner_add_right, real_inner_smul_right, hab]
  rw [← add_mul, hrs, one_mul]
  exact haMax z hz

lemma other_end {Y Z : Finset E3} {n y : E3} (hY : Planar Y n)
    (hZ : Z ∈ pedges Y) (hy : y ∈ pverts Y) (hyZ : y ∈ Z) :
    ∃ a, a ≠ y ∧ a ∈ pverts Y ∧ a ∈ Z ∧ ∀ z ∈ Z, z ∈ segment ℝ y a := by
  obtain ⟨a, b, hab, he, hseg⟩ := hY.edge_ends hZ
  have ha : a ∈ Z ∧ a ∈ pverts Y := Finset.mem_filter.mp (by rw [he]; simp)
  have hb : b ∈ Z ∧ b ∈ pverts Y := Finset.mem_filter.mp (by rw [he]; simp)
  have hyab : y = a ∨ y = b := by
    have hm : y ∈ Z.filter (fun z => z ∈ pverts Y) := Finset.mem_filter.mpr ⟨hyZ, hy⟩
    rw [he] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hyab with rfl | rfl
  · exact ⟨b, hab.symm, hb.2, hb.1, hseg⟩
  · refine ⟨a, hab, ha.2, ha.1, ?_⟩
    intro z hz
    rw [segment_symm]
    exact hseg z hz

lemma planar_three {Y : Finset E3} {n : E3} (hY : Planar Y n) :
    3 ≤ (pverts Y).card := by
  have hne : Y.Nonempty := by
    obtain ⟨a, ha, _⟩ := hY.wide
    exact ⟨a, ha⟩
  obtain ⟨y, hyY, hyE, _⟩ := exists_vert_max hne (0 : E3)
  have hy : y ∈ pverts Y := Finset.mem_filter.mpr ⟨hyY, hyE⟩
  obtain ⟨Z₁, h1, Z₂, h2, h12, hy1, hy2, _⟩ := hY.vert_structure hy
  obtain ⟨a, hay, ha, ha1, hs1⟩ := CodexW24041.other_end hY h1 hy hy1
  obtain ⟨b, hby, hb, hb2, hs2⟩ := CodexW24041.other_end hY h2 hy hy2
  have h1sub : Z₁ ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
  have h2sub : Z₂ ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
  have h1exp : IsExp Y Z₁ := (Finset.mem_filter.mp h1).2.1
  have h2exp : IsExp Y Z₂ := (Finset.mem_filter.mp h2).2.1
  have hab : a ≠ b := by
    intro he
    subst b
    apply h12
    apply Finset.Subset.antisymm
    · intro z hz
      exact CodexW24041.segment_face h2exp hy2 hb2 (h1sub hz) (hs1 z hz)
    · intro z hz
      exact CodexW24041.segment_face h1exp hy1 ha1 (h2sub hz) (hs2 z hz)
  have hsub : ({y, a, b} : Finset E3) ⊆ pverts Y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hy
    · exact ha
    · exact hb
  have hc : ({y, a, b} : Finset E3).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hay.symm, hby.symm, hab⟩
  rw [← hc]
  exact Finset.card_le_card hsub

end CodexW24041

/-- Every vertex lies on at least three edges. -/
theorem three_le_deg {X : Finset E3} {v : E3} (hX : ConvexPos X) (hN : NonCoplanar X) (hv : v ∈ X) :
    3 ≤ ((edges X).filter (fun e => v ∈ e)).card := by
  obtain ⟨u, hu⟩ := hX v hv
  have hs : Strict X u v := ⟨hv, hu⟩
  have hc := fig_edges_filter hX hN hs (fun _ => True)
  simp only [implies_true, and_true, Finset.filter_true] at hc
  rw [hc]
  exact CodexW24041.planar_three (fig_planar hN hs)

/-- A facet has as many edges as vertices. -/
theorem facet_card_edges {X F : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (hF : F ∈ facets X) : ((edges X).filter (fun e => e ⊆ F)).card = F.card := by
  obtain ⟨n, hn⟩ := facet_planar hX hN hF
  have hFX : F ⊆ X := by
    simp only [facets, mem_filter, mem_powerset] at hF
    exact hF.1
  rw [← facet_pedges hX hN hF, ← hn.card_pverts_eq, pverts_of_subset hX hFX]

/-- Double counting edge-facet incidences: the facet sizes add up to twice the number of edges. -/
theorem sum_card_facets {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    ∑ F ∈ facets X, F.card = 2 * (edges X).card := by
  have h1 : ∑ F ∈ facets X, F.card = ∑ F ∈ facets X, ((edges X).filter (fun e => e ⊆ F)).card :=
    sum_congr rfl (fun F hF => (facet_card_edges hX hN hF).symm)
  have h2 : ∑ F ∈ facets X, ((edges X).filter (fun e => e ⊆ F)).card =
      ∑ e ∈ edges X, ((facets X).filter (fun F => e ⊆ F)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [h1, h2, sum_congr rfl (fun e he => edge_two_facets hX hN he), sum_const, smul_eq_mul, mul_comm]

/-- Double counting vertex-edge incidences: the degrees add up to twice the number of edges. -/
theorem sum_deg (X : Finset E3) :
    ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card = 2 * (edges X).card := by
  have hE : ∀ e ∈ edges X, (X.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    simp only [edges, mem_filter, mem_powerset] at he
    have : X.filter (fun v => v ∈ e) = e := by
      ext v
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨he.1 h, h⟩⟩
    rw [this, he.2.2]
  have hsum : ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card =
      ∑ e ∈ edges X, (X.filter (fun v => v ∈ e)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [hsum, sum_congr rfl hE, sum_const, smul_eq_mul, mul_comm]

/-- `F ≤ 2V - 4`. -/
theorem facets_le {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    (facets X).card + 4 ≤ 2 * X.card := by
  have hE := euler_finset hX hN
  have hS := sum_card_facets hX hN
  have h3F : 3 * (facets X).card ≤ ∑ F ∈ facets X, F.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun F hF => by
      simp only [facets, mem_filter] at hF
      exact hF.2.2.1)
  omega

/-! ## Part P. MathOverflow 376267: vertices of a convex polyhedron visible from an outside point -/

/-- `V ≤ 2F - 4`. -/
theorem verts_le {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    X.card + 4 ≤ 2 * (facets X).card := by
  have hE := euler_finset hX hN
  have hD := sum_deg X
  have h3V : 3 * X.card ≤ ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v hv => three_le_deg hX hN hv)
  omega
/-- For a finite set in convex position, the extreme points of its hull are its points. -/
lemma extremePoints_hull {X : Finset E3} (hX : ConvexPos X) :
    Set.extremePoints ℝ (convexHull ℝ (X : Set E3)) = (X : Set E3) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  have hv : x ∈ pverts X := by
    rw [pverts_of_subset hX (Finset.Subset.refl X)]
    exact hx
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
  have he : expo (convexHull ℝ (X : Set E3)) u = {x} := by
    rw [expo_convexHull]
    change convexHull ℝ (ex X u : Set E3) = {x}
    rw [← hu]
    simp
  have hf : IsExposed ℝ (convexHull ℝ (X : Set E3)) {x} := by
    intro _
    refine ⟨InnerProductSpace.toDual ℝ E3 u, ?_⟩
    change {x} = expo (convexHull ℝ (X : Set E3)) u
    exact he.symm
  exact hf.isExtreme.mem_extremePoints
end
end PolytopeEuler

/-! ## Strict angle deficit by comparison of two fans -/

/- A cone with strictly convex triangular sectors has total angle < 2π.
   Project all rays to one affine hyperplane and compare the two fans
   from the apex and from the midpoint of one projected side. -/
namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section

lemma rot (x y z : E3) : det3 y z x = det3 x y z := by unfold det3; ring
lemma rev (x y z : E3) : det3 x z y = -det3 x y z := by unfold det3; ring
lemma dz (x y : E3) : det3 x x y = 0 := by unfold det3; ring
lemma det_sum (x y a b : E3) : det3 x y (a+b) = det3 x y a + det3 x y b := by
  rw [← inner_cross, inner_add_right, inner_cross, inner_cross]
lemma det_smul (x y a : E3) (c : ℝ) : det3 x y (c • a) = c * det3 x y a := by
  rw [← inner_cross, real_inner_smul_right, inner_cross]
lemma det_sub (x y a b : E3) : det3 x y (a-b) = det3 x y a - det3 x y b := by
  rw [← inner_cross, inner_sub_right, inner_cross, inner_cross]
lemma det_last (x y : E3) : det3 x y y = 0 := by rw [← rot, dz]
lemma det_both (x y : E3) : det3 x y x = 0 := by rw [rev, dz, neg_zero]

lemma in_sector {x y z q n : E3} (hx : ⟪n,x⟫ = -1) (hy : ⟪n,y⟫ = -1)
    (hz : ⟪n,z⟫ = -1) (hq : ⟪n,q⟫ = -1) (hne : q ≠ y)
    (d : 0 < det3 x y z) (da : 0 ≤ det3 y z q) (db : 0 ≤ det3 x y q) :
    angle (x-y) (z-y) = angle (x-y) (q-y) + angle (q-y) (z-y) := by
  apply (angle_eq_angle_add_angle_iff (sub_ne_zero.mpr hne)).mpr
  right
  have h := cramer x y z q
  have hn := congrArg (fun t => ⟪n,t⟫) h
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hx, hy, hz, hq,
    inner_zero_right] at hn
  let a : ℝ := det3 y z q / det3 x y z
  let b : ℝ := det3 x y q / det3 x y z
  refine Submodule.mem_span_pair.mpr ⟨⟨a,div_nonneg da d.le⟩,⟨b,div_nonneg db d.le⟩,?_⟩
  change a • (x-y) + b • (z-y) = q-y
  apply smul_right_injective E3 d.ne'
  dsimp [a,b]
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ d.ne', mul_div_cancel₀ _ d.ne']
  have e : det3 x z q = det3 y z q + det3 x y q - det3 x y z := by linarith
  rw [e] at h
  linear_combination (norm := module) h

lemma apex_strict {x y z : E3} (d : 0 < det3 x y z) :
    angle (x-y) (z-y) < angle (x-y) (-y) + angle (-y) (z-y) := by
  have D : det3 (x-y) (z-y) (-y) ≠ 0 := by
    have : det3 (x-y) (z-y) (-y) = det3 x y z := by
      simp only [det3, PiLp.sub_apply, PiLp.neg_apply]
      ring
    exact this ▸ d.ne'
  have hy : -y ≠ 0 := by
    intro h
    rw [h, ← inner_cross, inner_zero_right] at D
    exact D rfl
  apply lt_of_le_of_ne (angle_le_angle_add_angle _ _ _)
  intro he
  rcases (angle_eq_angle_add_angle_iff hy).mp he with e|e
  · obtain ⟨_,r,_,hr⟩ := angle_eq_pi_iff.mp e
    apply D
    rw [hr, ← rot, rot, rev, det_smul, det_both, mul_zero, neg_zero]
  · obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp e
    change (a : ℝ) • (x-y) + (b : ℝ) • (z-y) = -y at hab
    apply D
    rw [← hab, det_sum, det_smul, det_smul, det_both, det_last, mul_zero, mul_zero, add_zero]

lemma tri (x y z : E3) (h : y ≠ x) :
    angle (y-x) (z-x) + angle (x-y) (z-y) + angle (x-z) (y-z) = Real.pi := by
  have e := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z h
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at e
  rw [angle_comm (z-x), angle_comm (y-z)] at e
  linarith

variable {C : Type} [Fintype C] (p : Equiv.Perm C) (f : C → E3)

lemma sum_fan (dif : ∀ i, f (p i) ≠ f i) (t : E3) :
    (∑ i, angle (f i-t) (f (p i)-t)) +
    (∑ i, (angle (f (p.symm i)-f i) (t-f i) + angle (t-f i) (f (p i)-f i))) =
    ∑ _i : C, Real.pi := by
  have h := Equiv.sum_comp p (fun i => angle (f (p.symm i)-f i) (t-f i))
  simp only [Equiv.symm_apply_apply] at h
  rw [sum_add_distrib, ← h, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [angle_comm (t - f i)]
  linarith only [tri (f i) (f (p i)) t (dif i)]

lemma fan_lt (dif : ∀ i, f (p i) ≠ f i) [Nonempty C] {n r : E3}
    (h : ∀ i, ⟪n,f i⟫ = -1) (hr : ⟪n,r⟫ = -1) (hne : ∀ i, r ≠ f i)
    (d : ∀ i, 0 < det3 (f (p.symm i)) (f i) (f (p i)))
    (w : ∀ i, 0 ≤ det3 (f i) (f (p i)) r) :
    (∑ i, angle (f i) (f (p i))) < ∑ i, angle (f i-r) (f (p i)-r) := by
  have h0 := sum_fan p f dif 0
  simp only [sub_zero, zero_sub] at h0
  have hs := sum_fan p f dif r
  have step (i : C) :
      angle (f (p.symm i)-f i) (r-f i) + angle (r-f i) (f (p i)-f i) <
      angle (f (p.symm i)-f i) (-f i) + angle (-f i) (f (p i)-f i) := by
    have e := w (p.symm i)
    rw [Equiv.apply_symm_apply] at e
    rw [← in_sector (h _) (h _) (h _) hr (hne i) (d i) (w i) e]
    exact apex_strict (d i)
  have he := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => step i)
  linarith only [he,h0,hs]

lemma fan_eq [DecidableEq C] (a : C) {n r : E3} (h : ∀ i, ⟪n,f i⟫ = -1)
    (hr : ⟪n,r⟫ = -1) (hne : ∀ i, r ≠ f i)
    (hab : f a-r = -(f (p a)-r)) (d : ∀ i, i ≠ a → 0 < det3 (f i) (f (p i)) r)
    (e : ∀ j, j ≠ a → j ≠ p a → 0 < det3 r (f (p a)) (f j)) :
    ∑ i, angle (f i-r) (f (p i)-r) = 2 * Real.pi := by
  let g := fun i => angle (f (p a)-r) (f i-r)
  have id (i : C) :
      angle (f i-r) (f (p i)-r) = g (p i) - g i + if i=a then 2 * Real.pi else 0 := by
    dsimp only [g]
    have hn := sub_ne_zero.mpr (hne (p a)).symm
    by_cases ia : i = a
    · subst i
      rw [if_pos rfl, hab, angle_neg_left, angle_neg_right, angle_self hn]
      ring
    rw [if_neg ia, add_zero]
    by_cases ib : i = p a
    · subst i
      rw [angle_self hn, sub_zero]
    by_cases ja : p i = a
    · rw [ja, hab, angle_neg_right, angle_neg_right, angle_self hn, angle_comm]
      ring
    have x := e (p i) ja (fun h' => ia (p.injective h'))
    have y := d i ia
    have y' : 0 < det3 (f (p i)) r (f i) := by rwa [rot (f i)]
    have x' : 0 < det3 (f (p i)) r (f (p a)) := by rwa [← rot (f (p i))]
    have hg := in_sector (h (p i)) hr (h (p a)) (h i) (hne i).symm x'
      (e i ia ib).le y'.le
    rw [angle_comm (f (p i)-r) (f (p a)-r), angle_comm (f (p i)-r) (f i-r),
      angle_comm (f i-r) (f (p a)-r)] at hg
    linarith only [hg]
  simp_rw [id]
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp p g, sub_self, zero_add]
  simp

lemma plane_fan [Nonempty C] {n : E3} (h : ∀ i, ⟪n,f i⟫ = -1)
    (p1 : ∀ i, p i ≠ i) (p2 : ∀ i, p (p i) ≠ i)
    (or : ∀ i j, j ≠ i → j ≠ p i → 0 < det3 (f i) (f (p i)) (f j)) :
    ∑ i, angle (f i) (f (p i)) < 2 * Real.pi := by
  classical
  have pos (i : C) : 0 < det3 (f i) (f (p i)) (f (p (p i))) := or i _ (p2 i) (p1 (p i))
  have nonneg (i j : C) : 0 ≤ det3 (f i) (f (p i)) (f j) := by
    by_cases e : j=i
    · rw [e, det_both]
    by_cases e' : j=p i
    · rw [e', det_last]
    exact (or i j e e').le
  have dif (i : C) : f (p i) ≠ f i := by
    intro he
    have hk := pos i
    rw [he, dz] at hk
    exact lt_irrefl _ hk
  let a := Classical.arbitrary C
  let b := p a
  let r := (1/2 : ℝ) • (f a + f b)
  have hr : ⟪n,r⟫ = -1 := by
    unfold r
    rw [real_inner_smul_right, inner_add_right, h, h]
    norm_num
  have d (i : C) (ia : i ≠ a) : 0 < det3 (f i) (f (p i)) r := by
    unfold r
    rw [det_smul, det_sum]
    refine mul_pos (by norm_num) ?_
    by_cases hia : a = p i
    · have hbi : b ≠ i := by unfold b; rw [hia]; exact p2 i
      have hb : b ≠ p i := by rw [← hia]; exact p1 a
      exact add_pos_of_nonneg_of_pos (nonneg i a) (or i b hbi hb)
    exact add_pos_of_pos_of_nonneg (or i a ia.symm hia) (nonneg i b)
  have hab : f a-r = -(f (p a)-r) := by unfold r b; module
  have hne (i : C) : r ≠ f i := by
    intro he
    by_cases ia : i=a
    · subst i
      rw [he, sub_self, eq_comm, neg_eq_zero, sub_eq_zero] at hab
      exact dif a hab
    have hk := d i ia
    rw [he, det_both] at hk
    exact lt_irrefl _ hk
  have e (j : C) (ja : j ≠ a) (jb : j ≠ p a) : 0 < det3 r (f (p a)) (f j) := by
    rw [← rot r]
    unfold r b
    rw [det_smul, det_sum, det_both, add_zero, rot]
    exact mul_pos (by norm_num) (or a j ja jb)
  apply lt_of_lt_of_eq _ (fan_eq p f a h hr hne hab d e)
  apply fan_lt p f dif h hr hne
  · intro i
    simpa only [Equiv.apply_symm_apply] using pos (p.symm i)
  · intro i
    unfold r
    rw [det_smul, det_sum]
    exact mul_nonneg (by norm_num) (add_nonneg (nonneg i a) (nonneg i b))

theorem cone_bound [Nonempty C] {n : E3} (h : ∀ i, ⟪n,f i⟫ < 0)
    (p1 : ∀ i, p i ≠ i) (p2 : ∀ i, p (p i) ≠ i)
    (or : ∀ i j, j ≠ i → j ≠ p i → 0 < det3 (f i) (f (p i)) (f j)) :
    ∑ i, angle (f i) (f (p i)) < 2 * Real.pi := by
  let t := fun i => (-⟪n,f i⟫)⁻¹
  have ht (i : C) : 0 < t i := inv_pos.mpr (neg_pos.mpr (h i))
  let g := fun i => t i • f i
  have hg (i : C) : ⟪n,g i⟫ = -1 := by
    unfold g t
    rw [real_inner_smul_right, inv_neg, neg_mul, inv_mul_cancel₀ (h i).ne]
  have og (i j : C) (hi : j ≠ i) (hj : j ≠ p i) : 0 < det3 (g i) (g (p i)) (g j) := by
    unfold g
    rw [CodexW20607.scale_det]
    exact mul_pos (mul_pos (mul_pos (ht _) (ht _)) (ht _)) (or i j hi hj)
  apply lt_of_eq_of_lt _ (plane_fan p g hg p1 p2 og)
  apply sum_congr rfl
  intro i _
  unfold g
  rw [angle_smul_left_of_pos _ _ (ht _), angle_smul_right_of_pos _ _ (ht _)]

end
end Mesh

/-! ## Oriented exposed triangles and the edge involution -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

variable {X F : Finset E3}

lemma facet_sub (hf : F ∈ facets X) : F ⊆ X :=
  mem_powerset.mp (mem_filter.mp hf).1

lemma csub (hc : ConvexPos X) (hs : F ⊆ X) : ConvexPos F := by
  intro x hx
  obtain ⟨v, hv⟩ := hc x (hs hx)
  exact ⟨v, fun y hy hxy => hv y (hs hy) hxy⟩

lemma facet_support (hf : F ∈ facets X) : ∃ u : E3, u ≠ 0 ∧ F = ex X u := by
  obtain ⟨_,⟨u,hu⟩,_,hp⟩ := mem_filter.mp hf
  refine ⟨u,?_,hu⟩
  rintro rfl
  apply hp
  simpa [ex] using hu

lemma exposed (hc : ConvexPos X) (hf : F ∈ facets X) :
    OMA.S_mo_376462.IsFacet (convexHull ℝ (X : Set E3)) (convexHull ℝ (F : Set E3)) := by
  have h3 := (mem_filter.mp hf).2.2.1
  have hs := facet_sub hf
  obtain ⟨u, hu, he⟩ := facet_support hf
  constructor
  · intro _
    refine ⟨InnerProductSpace.toDual ℝ E3 u,?_⟩
    change convexHull ℝ (F : Set E3) = expo (convexHull ℝ (X : Set E3)) u
    rw [he, ex, ← expo_convexHull]
  rw [direction_affineSpan, CodexW41574.hull_span]
  refine le_antisymm ?_ (CodexW41574.rank_lower (csub hc hs) h3)
  rw [he]
  exact CodexW41574.rank_upper hu ((card_pos.mp (by omega : 0 < F.card)).mono hs)

lemma triangle_card (hc : ConvexPos X) (hf : F ∈ facets X)
    (ht : OMA.S_mo_376462.IsTriangleSet (convexHull ℝ (F : Set E3))) : F.card = 3 := by
  obtain ⟨a,b,c,_,he⟩ := ht
  have hs : F ⊆ ({a,b,c} : Finset E3) := by
    have hh := extremePoints_hull (csub hc (facet_sub hf))
    rw [he] at hh
    have hh' := extremePoints_convexHull_subset (𝕜 := ℝ) (A := ({a,b,c} : Set E3))
    rw [hh] at hh'
    simpa only [← coe_subset, coe_insert, coe_singleton] using hh'
  exact le_antisymm ((card_le_card hs).trans card_le_three) (mem_filter.mp hf).2.2.1

structure Solid where
  X : Finset E3
  hc : ConvexPos X
  hn : NonCoplanar X
  tr : ∀ F ∈ facets X, F.card = 3

def vol (x y z t : E3) : ℝ := det3 (y-x) (z-x) (t-x)

lemma cyc (x y z t : E3) : vol y z x t = vol x y z t := by
  unfold vol
  rw [CodexW20607.shift_det y z x t x]
  simp [det3]
  ring
lemma sw (x y z t : E3) : vol y x z t = -vol x y z t := by
  unfold vol det3
  simp
  ring
lemma rev_vol (x y z t : E3) : vol x y t z = -vol x y z t := rev _ _ _

lemma proper {x y z : E3} (hf : ({x,y,z} : Finset E3) ∈ facets X) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have h := (mem_filter.mp hf).2.2.1
  refine ⟨?_,?_,?_⟩
  all_goals
    intro he
    rw [he] at h
    simp only [pair_comm, insert_eq_of_mem, mem_insert,
      mem_singleton, or_true, true_or] at h
    exact absurd (h.trans card_le_two) (by decide)

def Oriented (X : Finset E3) (x y z : E3) : Prop :=
  ∀ t ∈ X, t ≠ x → t ≠ y → t ≠ z → 0 < vol x y z t

lemma support_data {s : Solid} {x y z : E3} (hf : ({x,y,z} : Finset E3) ∈ facets s.X) :
    ∃ u : E3, u ≠ 0 ∧ ⟪u,y-x⟫ = 0 ∧ ⟪u,z-x⟫ = 0 ∧
    ∀ t ∈ s.X, t ≠ x → t ≠ y → t ≠ z → ⟪u,t-x⟫ < 0 := by
  obtain ⟨u,hu,he⟩ := facet_support hf
  have xm := (mem_ex.mp (show x ∈ ex s.X u by rw [← he]; simp))
  have eq (t : E3) (ht : t ∈ ({x,y,z} : Finset E3)) : ⟪u,t-x⟫ = 0 := by
    rw [he] at ht
    obtain ⟨ht,ht'⟩ := mem_ex.mp ht
    rw [inner_sub_right, sub_eq_zero]
    exact le_antisymm (xm.2 t ht) (ht' x xm.1)
  refine ⟨u,hu,eq y (by simp),eq z (by simp),?_⟩
  intro t ht h1 h2 h3
  rw [inner_sub_right, sub_neg]
  by_contra! hm
  have hmem := mem_ex.mpr ⟨ht, fun j hj => (xm.2 j hj).trans hm⟩
  rw [← he] at hmem
  simp [h1,h2,h3] at hmem

lemma orientation {s : Solid} {x y z : E3} (hf : ({x,y,z} : Finset E3) ∈ facets s.X) :
    Oriented s.X x y z ∨ Oriented s.X y x z := by
  obtain ⟨u,hu,h1,h2,ht⟩ := support_data hf
  have hs := facet_sub hf
  obtain ⟨hxy,hxz,hyz⟩ := proper hf
  have hd : det3 (y-x) (z-x) u ≠ 0 := by
    intro hn
    have hn' : det3 u (y-x) (z-x) = 0 := by rw [← rot, hn]
    exact CodexW33252.no_line s.hc (hs (by simp : x ∈ ({x,y,z} : Finset E3)))
      (hs (by simp : y ∈ ({x,y,z} : Finset E3))) (hs (by simp : z ∈ ({x,y,z} : Finset E3)))
      hxy hxz hyz (CodexW33252.parallel hu (sub_ne_zero.mpr hxy.symm) h1 h2 hn')
  have e (t : E3) : vol x y z t * ⟪u,u⟫ = det3 (y-x) (z-x) u * ⟪u,t-x⟫ := by
    have he := congrArg (fun v => ⟪u,v⟫) (cramer (y-x) (z-x) u (t-x))
    rw [inner_sub_right, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
       real_inner_smul_right, real_inner_smul_right, h1, h2, inner_zero_right] at he
    unfold vol
    linarith only [he]
  have hpos := real_inner_self_pos.mpr hu
  rcases hd.lt_or_gt with h|h
  · left
    intro t hm tx ty tz
    exact pos_of_mul_pos_left ((e t).symm ▸ mul_pos_of_neg_of_neg h (ht t hm tx ty tz)) hpos.le
  · right
    intro t hm ty tx tz
    rw [sw, neg_pos]
    exact neg_of_mul_neg_left ((e t).symm ▸ mul_neg_of_pos_of_neg h (ht t hm tx ty tz)) hpos.le

structure Dart (s : Solid) where
  x : E3
  y : E3
  z : E3
  fac : ({x,y,z} : Finset E3) ∈ facets s.X
  face : Oriented s.X x y z

namespace Dart
variable {s : Solid}

lemma xm (d : Dart s) : d.x ∈ s.X := facet_sub d.fac (by simp)
lemma ym (d : Dart s) : d.y ∈ s.X := facet_sub d.fac (by simp)
lemma zm (d : Dart s) : d.z ∈ s.X := facet_sub d.fac (by simp)
lemma xy (d : Dart s) : d.x ≠ d.y := (proper d.fac).1
lemma xz (d : Dart s) : d.x ≠ d.z := (proper d.fac).2.1
lemma yz (d : Dart s) : d.y ≠ d.z := (proper d.fac).2.2

lemma unique {x y z w : E3} (hf : ({x,y,z} : Finset E3) ∈ facets s.X)
    (hg : ({x,y,w} : Finset E3) ∈ facets s.X)
    (f : Oriented s.X x y z) (g : Oriented s.X x y w) : z = w := by
  by_contra ne
  have h := f w (facet_sub hg (by simp)) (proper hg).2.1.symm (proper hg).2.2.symm (Ne.symm ne)
  have h' := g z (facet_sub hf (by simp)) (proper hf).2.1.symm (proper hf).2.2.symm ne
  rw [rev_vol] at h'
  linarith

lemma ext {a b : Dart s} (h : a.x = b.x) (k : a.y = b.y) : a = b := by
  rcases a with ⟨x,y,z,hf,f⟩
  rcases b with ⟨u,v,w,hg,g⟩
  change x=u at h
  change y=v at k
  subst u v
  cases unique hf hg f g
  rfl

instance : Finite (Dart s) :=
  Finite.of_injective (fun d : Dart s => (⟨d.x,d.xm⟩,⟨d.y,d.ym⟩) : Dart s → s.X × s.X)
    fun _ _ h => ext (congrArg (fun v => v.1.val) h) (congrArg (fun v => v.2.val) h)

instance : Fintype (Dart s) := Fintype.ofFinite _

instance : Nonempty (Dart s) := by
  obtain ⟨F,hF⟩ := card_pos.mp (show 0 < (facets s.X).card by have := verts_le s.hc s.hn; omega)
  obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp (s.tr F hF)
  rcases orientation hF with h|h
  · exact ⟨⟨x,y,z,hF,h⟩⟩
  · exact ⟨⟨y,x,z,by rw [insert_comm];exact hF,h⟩⟩

def nextD (d : Dart s) : Dart s where
  x := d.y
  y := d.z
  z := d.x
  fac := by
    convert d.fac using 1
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  face := by
    intro t ht ty tz tx
    rw [cyc]
    exact d.face t ht tx ty tz

lemma edge (d : Dart s) : ({d.x,d.y} : Finset E3) ∈ edges s.X := by
  let F : Finset E3 := {d.x,d.y,d.z}
  have hf : F ∈ facets s.X := d.fac
  have hset : (edges s.X).filter (fun e => e ⊆ F) = powersetCard 2 F := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨ha,hb⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨hb, (mem_filter.mp ha).2.2⟩
    rw [card_powersetCard, facet_card_edges s.hc s.hn hf, s.tr F hf]
    decide
  have hm : ({d.x,d.y} : Finset E3) ∈ powersetCard 2 F := by
    apply mem_powersetCard.mpr
    exact ⟨by simp [F],by simp [d.xy]⟩
  rw [← hset] at hm
  exact (mem_filter.mp hm).1

lemma mate (d : Dart s) : ∃ e : Dart s, e.x = d.y ∧ e.y = d.x := by
  let A : Finset E3 := {d.x,d.y}
  let F : Finset E3 := {d.x,d.y,d.z}
  let B := (facets s.X).filter (fun G => A ⊆ G)
  have hp : B.card = 2 := edge_two_facets s.hc s.hn d.edge
  have hm : F ∈ B := mem_filter.mpr ⟨d.fac,by simp [F,A]⟩
  obtain ⟨G,hG⟩ := card_pos.mp (show 0 < (B.erase F).card by rw [card_erase_of_mem hm,hp];decide)
  obtain ⟨hne,hG⟩ := mem_erase.mp hG
  obtain ⟨hg,hs⟩ := mem_filter.mp hG
  have hc : (G \ A).card = 1 := by
    have h := card_sdiff_add_card_eq_card hs
    have ca : A.card = 2 := by simp [A,d.xy]
    rw [s.tr G hg,ca] at h
    omega
  obtain ⟨t,ht⟩ := card_eq_one.mp hc
  have he : G = ({d.x,d.y,t} : Finset E3) := by
    rw [← sdiff_union_of_subset hs,ht]
    ext
    simp [A]
    tauto
  rw [he] at hg hne
  rcases orientation hg with h|h
  · have ht' := unique d.fac hg d.face h
    exact False.elim (hne (by rw [← ht']))
  exact ⟨⟨d.y,d.x,t,by rw [insert_comm]; exact hg,h⟩,rfl,rfl⟩

def R : Equiv.Perm (Dart s) :=
  ⟨nextD, fun d => d.nextD.nextD, fun _ => rfl, fun _ => rfl⟩
def flipD (d : Dart s) : Dart s := (mate d).choose
lemma flip_x (d : Dart s) : d.flipD.x = d.y := (mate d).choose_spec.1
lemma flip_y (d : Dart s) : d.flipD.y = d.x := (mate d).choose_spec.2
lemma flip_invol (d : Dart s) : d.flipD.flipD = d := ext
  (by rw [flip_x,flip_y]) (by rw [flip_y,flip_x])

def E : Equiv.Perm (Dart s) := ⟨flipD,flipD,flip_invol,flip_invol⟩
lemma ex (d : Dart s) : (E d).x = d.y := flip_x d
lemma ey (d : Dart s) : (E d).y = d.x := flip_y d
lemma ee (d : Dart s) : E (E d) = d := flip_invol d
lemma rr (d : Dart s) : R (R (R d)) = d := rfl

def V : Equiv.Perm (Dart s) := R.symm.trans E
lemma vx (d : Dart s) : (V d).x = d.x := ex (R.symm d)
lemma vy (d : Dart s) : (V d).y = d.z := ey (R.symm d)
lemma vz (d : Dart s) : (V d).z ≠ d.y := by
  intro he
  obtain ⟨t,hs,ht⟩ := SetLike.exists_of_lt (show ({d.x,d.y,d.z} : Finset E3) < s.X from
    lt_of_le_of_ne (facet_sub d.fac) (mem_filter.mp d.fac).2.2.2)
  simp only [mem_insert, mem_singleton, not_or] at ht
  have h := (V d).face
  rw [vx,vy,he] at h
  specialize h t hs ht.1 ht.2.2 ht.2.1
  have h' := d.face t hs ht.1 ht.2.1 ht.2.2
  unfold vol at h h'
  rw [← rot,rev] at h
  linarith

def theta (d : Dart s) : ℝ := angle (d.y-d.x) (d.z-d.x)

theorem sum_angle (v : E3) :
    ∑ d : {d : Dart s // d.x = v}, d.val.theta < 2 * Real.pi := by
  let D := {d : Dart s // d.x = v}
  cases isEmpty_or_nonempty D with
  | inl he =>
    change (∑ d : D, d.val.theta) < 2 * Real.pi
    have := he
    rw [Fintype.sum_empty]
    positivity
  | inr hD =>
    have := hD
    let i : D := Classical.arbitrary D
    have hv : v ∈ s.X := i.property ▸ i.val.xm
    obtain ⟨n,hn⟩ := s.hc v hv
    let p : Equiv.Perm D := V.subtypePerm (fun d => by rw [vx])
    let f : D → E3 := fun j => j.val.y-v
    have hy (j : D) : (p j).val.y = j.val.z := vy _
    have hf (j : D) : ⟪n,f j⟫ < 0 := by
      unfold f
      rw [inner_sub_right, sub_neg]
      exact hn _ j.val.ym (fun e => j.val.xy (j.property.trans e.symm))
    have p1 (j : D) : p j ≠ j := by
      intro e
      have he := hy j
      rw [e] at he
      exact j.val.yz he
    have p2 (j : D) : p (p j) ≠ j := by
      intro e
      have h := hy (p j)
      rw [e] at h
      exact vz j.val h.symm
    have orient (j k : D) (hk : k ≠ j) (hk' : k ≠ p j) :
        0 < det3 (f j) (f (p j)) (f k) := by
      have hne (a : D) (hk : k ≠ a) : k.val.y ≠ a.val.y :=
        fun e => hk (Subtype.ext (ext (k.property.trans a.property.symm) e))
      unfold f
      have h0 := j.val.face _ k.val.ym
        (fun e => k.val.xy (k.property.trans (j.property.symm.trans e.symm)))
        (hne j hk) (by rw [← hy];exact hne _ hk')
      unfold vol at h0
      rw [j.property] at h0
      rw [hy]
      exact h0
    apply lt_of_eq_of_lt _ (cone_bound p f hf p1 p2 orient)
    apply sum_congr rfl
    intro j _
    unfold f theta
    rw [hy, j.property]

end Dart

end
end Mesh

/-! ## A finite palette of lengths from congruence classes -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

lemma im_hull (f : E3 ≃ᵢ E3) (X : Set E3) :
    f '' (convexHull ℝ X) = convexHull ℝ (f '' X) :=
  f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull X

lemma im_vertices {F : Finset E3} (hc : ConvexPos F) {G : Set E3} {f : E3 ≃ᵢ E3}
    (he : f '' (convexHull ℝ (F : Set E3)) = convexHull ℝ G) {x : E3} (hx : x ∈ F) :
    f x ∈ G := by
  have h : convexHull ℝ (F : Set E3) = convexHull ℝ (f.symm '' G) := by
    rw [← im_hull, ← he, Set.image_image]
    simp
  have hex : x ∈ Set.extremePoints ℝ (convexHull ℝ (F : Set E3)) := by
    rw [extremePoints_hull hc];exact hx
  rw [h] at hex
  obtain ⟨y,hy,heq⟩ := extremePoints_convexHull_subset hex
  rw [← heq, f.apply_symm_apply]
  exact hy

abbrev matchF (F : Finset E3) (G : Set E3) :=
  ∃ f : E3 ≃ᵢ E3, f '' convexHull ℝ (F : Set E3) = G

lemma template (s : Solid) (G : Set E3) :
    ∃ L : Finset ℝ, L.card ≤ 9 ∧
    ∀ F ∈ facets s.X, matchF F G → ∀ x ∈ F, ∀ y ∈ F, dist x y ∈ L := by
  by_cases he : ∃ F ∈ facets s.X, matchF F G
  · obtain ⟨Z,hz,q,hq⟩ := he
    let Y := Z.image q
    refine ⟨(Y ×ˢ Y).image (fun p => dist p.1 p.2), card_image_le.trans ?_,?_⟩
    · rw [card_product]
      have h : Y.card ≤ 3 := card_image_le.trans (s.tr Z hz).le
      exact (Nat.mul_le_mul h h).trans (by decide)
    intro F hf hG x hx y hy
    obtain ⟨f,e⟩ := hG
    rw [im_hull] at hq
    rw [← hq] at e
    have h (z : E3) (hm : z ∈ F) : f z ∈ Y := by
      have hw := im_vertices (csub s.hc (facet_sub hf)) e hm
      simpa only [Y, ← mem_coe, coe_image] using hw
    exact mem_image.mpr ⟨(f x,f y), mem_product.mpr ⟨h x hx,h y hy⟩, f.dist_eq x y⟩
  exact ⟨∅,by simp, fun F hF h => (he ⟨F,hF,h⟩).elim⟩

theorem few_lengths (s : Solid) (T : Finset (Set E3))
    (hT : ∀ F ∈ facets s.X, ∃ G ∈ T, matchF F G) :
    ∃ L : Finset ℝ, L.card ≤ 9*T.card ∧
    ∀ d : Dart s, dist d.x d.y ∈ L := by
  choose L hl h using template s
  refine ⟨T.biUnion L,card_biUnion_le.trans ?_,?_⟩
  · apply (sum_le_sum (fun i (_ : i ∈ T) => hl i)).trans
    simp [mul_comm]
  intro d
  obtain ⟨G,hg,he⟩ := hT _ d.fac
  exact mem_biUnion.mpr ⟨G,hg,h _ _ d.fac he d.x (by simp) d.y (by simp)⟩

end
end Mesh

/-! ## Short chords and a far vertex in a closed component -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Metric
open scoped Topology
namespace Dart
variable {s : Solid}

def body (s : Solid) := convexHull ℝ (s.X : Set E3)
def N (d : Dart s) := -cross (d.y-d.x) (d.z-d.x)
def U (d : Dart s) := NormedSpace.normalize d.N

lemma normal (d : Dart s) (w : E3) :
    ⟪d.N,w-d.x⟫ = -vol d.x d.y d.z w := by
  rw [N, inner_neg_left, inner_cross]
  rfl

lemma normal_ne (d : Dart s) : d.N ≠ 0 := by
  obtain ⟨t,hs,ht⟩ := SetLike.exists_of_lt (show ({d.x,d.y,d.z} : Finset E3) < s.X from
    lt_of_le_of_ne (facet_sub d.fac) (mem_filter.mp d.fac).2.2.2)
  simp only [mem_insert, mem_singleton, not_or] at ht
  have h := d.face t hs ht.1 ht.2.1 ht.2.2
  intro he
  have hh := d.normal t
  rw [he,inner_zero_left] at hh
  linarith

lemma unit (d : Dart s) : ‖d.U‖ = 1 :=
  NormedSpace.norm_normalize_eq_one_iff.mpr d.normal_ne

lemma unorm (d : Dart s) (w : E3) :
    ‖d.N‖ * (⟪d.U,w⟫ - ⟪d.U,d.x⟫) = -vol d.x d.y d.z w := by
  rw [← inner_sub_right, ← real_inner_smul_left, U, NormedSpace.norm_smul_normalize]
  exact d.normal w

lemma maxU (d : Dart s) {w : E3} (hw : w ∈ body s) : ⟪d.U,w⟫ ≤ ⟪d.U,d.x⟫ := by
  let H : Set E3 := {z | ⟪d.U,z⟫ ≤ ⟪d.U,d.x⟫}
  have hc : Convex ℝ H := convex_halfSpace_le (InnerProductSpace.toDual ℝ E3 d.U).isLinear _
  suffices h : (s.X : Set E3) ⊆ H from convexHull_min h hc hw
  intro t ht
  change ⟪d.U,t⟫ ≤ _
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (norm_pos_iff.mpr d.normal_ne)
  rw [d.unorm,neg_nonpos]
  by_cases tx : t = d.x
  · rw [tx,vol,sub_self,← inner_cross,inner_zero_right]
  by_cases ty : t = d.y
  · rw [ty,vol,det_both]
  by_cases tz : t = d.z
  · rw [tz,vol,det_last]
  exact (d.face t ht tx ty tz).le

lemma sameU (d : Dart s) : ⟪d.U,d.y⟫ = ⟪d.U,d.x⟫ := by
  have h := d.unorm d.y
  rw [vol,det_both,neg_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (norm_pos_iff.mpr d.normal_ne).ne')

lemma on_front (d : Dart s) : d.x ∈ frontier (body s) := by
  refine ⟨subset_closure (subset_convexHull ℝ (s.X : Set E3) d.xm),?_⟩
  intro h
  obtain ⟨a,ha,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hz : d.x + (a/2) • d.U ∈ ball d.x a := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left, norm_smul,d.unit,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hh := d.maxU (he hz)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,d.unit] at hh
  linarith

variable {r : ℝ}

def Close (s : Solid) (r : ℝ) :=
  hausdorffDist (frontier (body s)) (sphere (0:E3) 1) < r^2

lemma shell (d : Dart s) (hc : Close s r) : ‖d.x‖ ≤ 1+r^2 ∧ 1-r^2 ≤ ⟪d.U,d.x⟫ := by
  have hk : IsCompact (body s) := s.X.finite_toSet.isCompact_convexHull ℝ
  have hs : d.U ∈ sphere (0:E3) 1 := mem_sphere_zero_iff_norm.mpr d.unit
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    ⟨_,d.on_front⟩ ⟨_,hs⟩ (hk.isBounded.subset hk.isClosed.frontier_subset) isBounded_sphere
  constructor
  · obtain ⟨w,hw,hd⟩ := exists_dist_lt_of_hausdorffDist_lt d.on_front hc fin
    rw [dist_eq_norm] at hd
    have hw' := mem_sphere_zero_iff_norm.mp hw
    linarith [norm_sub_norm_le d.x w]
  obtain ⟨w,hw,hd⟩ := exists_dist_lt_of_hausdorffDist_lt' hs hc fin
  rw [dist_comm, dist_eq_norm] at hd
  have h := (le_abs_self _).trans (abs_real_inner_le_norm d.U (d.U-w))
  rw [inner_sub_right,real_inner_self_eq_norm_sq,d.unit] at h
  linarith [d.maxU (hk.isClosed.frontier_subset hw)]

lemma short (d : Dart s) (hc : Close s r) (hr : 0 < r) (hm : r ≤ 1) :
    dist d.x d.y ≤ 6*r := by
  have hp := d.shell hc
  have h {x : E3} (hx : ‖x‖ ≤ 1+r^2) (ht : 1-r^2 ≤ ⟪d.U,x⟫) :
      dist d.U x ≤ 3*r := by
    rw [dist_eq_norm]
    have hw := norm_sub_sq_real d.U x
    rw [d.unit] at hw
    have hh : r^2 ≤ 1 := by nlinarith
    have hy := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith only [hw,hy,ht,hr, mul_le_mul_of_nonneg_right hh (sq_nonneg r)]
  have hx := h hp.1 hp.2
  have hy := h (x := d.y) ((d.nextD.shell hc).1) (by rw [sameU]; exact hp.2)
  rw [dist_comm] at hx
  linarith only [hx,hy,dist_triangle d.x d.U d.y]

lemma near (d : Dart s) (hc : Close s r) (hr : 0 < r) (hm : r ≤ 1/2)
    {p : E3} (h : dist d.x p < 1/2) : 0 < ⟪d.N,p⟫ := by
  have h0 := (d.shell hc).2
  have ha := (le_abs_self _).trans (abs_real_inner_le_norm d.U (d.x-p))
  rw [inner_sub_right,d.unit] at ha
  rw [dist_eq_norm] at h
  have hu : 0 < ⟪d.U,p⟫ := by nlinarith
  have hp := mul_pos (norm_pos_iff.mpr d.normal_ne) hu
  rw [← real_inner_smul_left,U,NormedSpace.norm_smul_normalize] at hp
  exact hp

lemma area_zero {I : Type} [Fintype I] (R' E' : Equiv.Perm I) (f : I → Dart s)
    (hr : ∀ i, f (R' i) = R (f i)) (he : ∀ i, f (E' i) = E (f i)) (p : E3) :
    ∑ i, ⟪(f i).N,p⟫ = 0 := by
  let g := fun i => det3 (f i).x (f i).y p
  have hg (i : I) : g (E' i) = -g i := by
    unfold g
    rw [he, ex, ey]
    unfold det3
    ring
  have hz : ∑ i, g i = 0 := by
    have hs := Equiv.sum_comp E' g
    simp_rw [hg,sum_neg_distrib] at hs
    linarith
  have k (i : I) : ⟪(f i).N,p⟫ = -(g i+g (R' i)+g (R' (R' i))) := by
    unfold g
    rw [N,inner_neg_left,inner_cross,hr,hr,hr]
    change -det3 _ _ p = -(det3 _ _ p + det3 (f i).y (f i).z p + det3 (f i).z (f i).x p)
    simp [det3]
    ring
  simp_rw [k]
  rw [sum_neg_distrib,sum_add_distrib,sum_add_distrib, Equiv.sum_comp R' (fun i => g (R' i)),
    Equiv.sum_comp R' g,hz]
  ring

lemma far {I : Type} [Fintype I] [Nonempty I] (R' E' : Equiv.Perm I) (f : I → Dart s)
    (hr : ∀ i, f (R' i) = R (f i)) (he : ∀ i, f (E' i) = E (f i)) (p : E3)
    (hc : Close s r) (hp : 0 < r) (hm : r ≤ 1/2) :
    ∃ i, 1/2 ≤ dist (f i).x p := by
  by_contra! h
  have z := sum_pos (s := univ) (fun i _ => (f i).near hc hp hm (h i)) univ_nonempty
  rw [area_zero R' E' f hr he p] at z
  exact lt_irrefl _ z

end Dart

end
end Mesh

/-! ## Darts, link orbits, and marked maps -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

variable {I : Type} [Fintype I] {p : Perm I}

def orb (p : Perm I) (i : I) : Finset I := univ.filter (p.SameCycle i)
def orbs (p : Perm I) := univ.image (orb p)
lemma mem_orb {i j : I} : j ∈ orb p i ↔ p.SameCycle i j := by simp [orb]
lemma own (p : Perm I) (i : I) : i ∈ orb p i := mem_orb.mpr (.refl ..)
lemma orb_eq {i j : I} : orb p i = orb p j ↔ p.SameCycle i j := by
  constructor
  · intro he
    exact mem_orb.mp (he.symm ▸ own p j)
  intro he
  ext t
  rw [mem_orb,mem_orb]
  exact ⟨fun h => he.symm.trans h,fun h => he.trans h⟩
lemma orb_p (p : Perm I) (i : I) : orb p (p i) = orb p i :=
  orb_eq.mpr (Perm.SameCycle.refl p i).apply_left
lemma orb_p' (p : Perm I) (i : I) : orb p (p.symm i) = orb p i := by
  simpa using (orb_p p (p.symm i)).symm

lemma same_ind {i j : I} (h : p.SameCycle i j) {P : I → Prop} (hi : P i)
    (hs : ∀ a, P a → P (p a)) : P j := by
  obtain ⟨n,h1,h2,rfl⟩ := Perm.SameCycle.exists_pow_eq p h
  clear h h1 h2
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hs _ ih

lemma orb_const {A : Sort*} {f : I → A} (hs : ∀ a, f (p a) = f a) {i j : I}
    (he : orb p i = orb p j) : f i = f j :=
  same_ind (orb_eq.mp he) (P := fun t => f i = f t) rfl (fun a ha => ha.trans (hs a).symm)

lemma sum_orbs {A : Type} [AddCommMonoid A] (p : Perm I) (f : I → A) :
    ∑ o ∈ orbs p, ∑ i ∈ o, f i = ∑ i, f i := by
  have h := sum_fiberwise_of_maps_to (g := orb p) (s := univ) (t := orbs p)
    (fun i _ => mem_image_of_mem (orb p) (mem_univ _)) f
  refine Eq.trans (sum_congr rfl ?_) h
  intro o ho
  obtain ⟨j,_,rfl⟩ := mem_image.mp ho
  have ht : orb p j = univ.filter (fun i => orb p i = orb p j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_orb]
    rw [eq_comm (a := orb p i), orb_eq]
  exact congrArg (fun t => ∑ i ∈ t, f i) ht

structure Map where
  D : Type
  [fin : Fintype D]
  R : Perm D
  E : Perm D
  r3 : ∀ i, R (R (R i)) = i
  rn : ∀ i, R i ≠ i
  e2 : ∀ i, E (E i) = i
  en : ∀ i, E i ≠ i

instance (m : Map) : Fintype m.D := m.fin

namespace Map
variable (m : Map)
def V := m.R.symm.trans m.E
def v := orb m.V
def vs := orbs m.V
def size := Fintype.card m.D
def deg (i : m.D) := (m.v i).card
lemma vo (i : m.D) : i ∈ m.v i := own _ _
lemma vs_mem (i : m.D) : m.v i ∈ m.vs := mem_image_of_mem _ (mem_univ _)
lemma vV (i : m.D) : m.v (m.V i) = m.v i := orb_p _ _
lemma vE (i : m.D) : m.v (m.E i) = m.v (m.R i) := by
  have h := m.vV (m.R i)
  simpa only [V,Equiv.trans_apply,Equiv.symm_apply_apply] using h
lemma Vr (i : m.D) : m.V (m.R i) = m.E i := by simp [V]
lemma vv {i j : m.D} : j ∈ m.v i ↔ m.v j = m.v i := by
  unfold v
  rw [mem_orb, ← orb_eq, eq_comm]
lemma rs (i : m.D) : m.R.symm i = m.R (m.R i) := by
  apply m.R.injective
  rw [Equiv.apply_symm_apply,r3]
lemma es (i : m.D) : m.E.symm i = m.E i := by
  apply m.E.injective
  rw [Equiv.apply_symm_apply,e2]
lemma vsR (i : m.D) : m.V.symm i = m.R (m.E i) := by
  apply m.V.injective
  rw [Equiv.apply_symm_apply,Vr,e2]

def Conn : Prop :=
  ∀ P : m.D → Prop, (∀ i, P i → P (m.R i)) → (∀ i, P i → P (m.E i)) →
    ∀ i j, P i → P j

def Stable (P : m.D → Prop) (r : Equiv.Perm m.D) := ∀ i, P i → P (r i)
lemma st_iff {P : m.D → Prop} {r : Perm m.D} (h : m.Stable P r) (i : m.D) :
    P (r i) ↔ P i :=
  ⟨fun e => same_ind (Perm.SameCycle.refl r i).apply_left e h, h i⟩

def sub (P : m.D → Prop) (hr : m.Stable P m.R) (he : m.Stable P m.E) : Map where
  D := {i // P i}
  fin := inferInstance
  R := m.R.subtypePerm (m.st_iff hr)
  E := m.E.subtypePerm (m.st_iff he)
  r3 i := Subtype.ext (m.r3 i.val)
  rn i h := m.rn i.val (congrArg Subtype.val h)
  e2 i := Subtype.ext (m.e2 i.val)
  en i h := m.en i.val (congrArg Subtype.val h)

def component (a i : m.D) :=
  ∀ P : m.D → Prop, m.Stable P m.R → m.Stable P m.E → P a → P i

lemma comp_r (a : m.D) : m.Stable (m.component a) m.R :=
  fun i h P hr he ha => hr i (h P hr he ha)
lemma comp_e (a : m.D) : m.Stable (m.component a) m.E :=
  fun i h P hr he ha => he i (h P hr he ha)
lemma comp_self (a : m.D) : m.component a a := fun _ _ _ h => h
lemma comp_symm {a i : m.D} (h : m.component a i) : m.component i a := by
  intro P hr he hi
  by_contra hn
  exact h (fun t => ¬ P t) (fun t => mt (m.st_iff hr t).mp) (fun t => mt (m.st_iff he t).mp) hn hi

def part (a : m.D) := m.sub (m.component a) (m.comp_r a) (m.comp_e a)
def inc (a : m.D) : (m.part a).D → m.D := fun i => i.val
lemma part_conn (a : m.D) : (m.part a).Conn := by
  intro P hr he i j hi
  let Q := fun t => ∃ u : (m.part a).D, m.inc a u = t ∧ P u
  have hR : m.Stable Q m.R := by
    rintro _ ⟨u,rfl,h⟩
    exact ⟨_,rfl,hr u h⟩
  have hE : m.Stable Q m.E := by
    rintro _ ⟨u,rfl,h⟩
    exact ⟨_,rfl,he u h⟩
  obtain ⟨b,hb,hb'⟩ := j.property Q hR hE (m.comp_symm i.property Q hR hE ⟨i,rfl,hi⟩)
  have : b=j := Subtype.ext hb
  exact this ▸ hb'

end Map

abbrev Tag (k : ℕ) := Fin k × Fin k × Fin k
def rotT {k : ℕ} (t : Tag k) : Tag k := (t.2.1,t.2.2,t.1)
def cosine (u v w : ℝ) := Real.arccos (((u^2 + w^2 - v^2)/2) / (u*w))
def angles {k : ℕ} (L : Fin k → ℝ) (t : Tag k) :=
  cosine (L t.1) (L t.2.1) (L t.2.2)

structure Realized (u v w α β γ : ℝ) : Prop where
  side : 0 < u
  pos : 0 < α
  sum : α + β + γ = Real.pi
  alt : Real.sin α * w = Real.sin β * v
  proj : Real.cos α * w + Real.cos β * v = u

structure Data (k : ℕ) where
  m : Map
  L : Fin k → ℝ
  l : m.D → Fin k
  d : m.D → ℕ

variable {k : ℕ}
namespace Data
variable (a : Data k)
def t (i : a.m.D) : Tag k := (a.l i,a.l (a.m.R i),a.l (a.m.R (a.m.R i)))
def A (i : a.m.D) := angles a.L (a.t i)
def len (i : a.m.D) := a.L (a.l i)
lemma tR (i : a.m.D) : a.t (a.m.R i) = rotT (a.t i) := by simp [t,rotT,a.m.r3]
def Good : Prop :=
  (∀ i, a.l (a.m.E i) = a.l i) ∧
  (∀ i, a.d (a.m.V i) = a.d i) ∧
  (∀ i, a.d (a.m.R i) ≤ a.d i+1) ∧
  (∀ i, Realized (a.len i) (a.len (a.m.R i)) (a.len (a.m.R (a.m.R i)))
    (a.A i) (a.A (a.m.R i)) (a.A (a.m.R (a.m.R i)))) ∧
  (∀ i, ∑ j ∈ a.m.v i, a.A j < 2 * Real.pi)

structure OK (p q : a.m.D) (n : ℕ) : Prop where
  conn : a.m.Conn
  good : a.Good
  span : a.d p + n ≤ a.d q
end Data

structure Long (k n : ℕ) where
  a : Data k
  p : a.m.D
  q : a.m.D
  ok : a.OK p q n

end
end Mesh

/-! ## From convex approximation to unbounded marked distance -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
namespace Dart
variable {s : Solid}
def L (d : Dart s) := dist d.x d.y
lemma Lpos (d : Dart s) : 0 < d.L := dist_pos.mpr d.xy
lemma apos (d : Dart s) : 0 < d.theta := by
  apply lt_of_le_of_ne (angle_nonneg _ _)
  intro e
  obtain ⟨_,a,_,ha⟩ := angle_eq_zero_iff.mp e.symm
  exact CodexW33252.no_line s.hc d.xm d.ym d.zm d.xy d.xz d.yz ⟨a,ha⟩

lemma theta_eq (d : Dart s) :
    cosine d.L (R d).L (R (R d)).L = d.theta := by
  have h := norm_sub_sq_real (d.y-d.x) (d.z-d.x)
  rw [sub_sub_sub_cancel_right] at h
  change cosine (dist d.x d.y) (dist d.y d.z) (dist d.z d.x) = angle (d.y-d.x) (d.z-d.x)
  rw [cosine,dist_comm d.x d.y,dist_eq_norm,dist_eq_norm,dist_eq_norm,angle]
  have he : (‖d.y-d.x‖^2 + ‖d.z-d.x‖^2 - ‖d.y-d.z‖^2)/2 =
      ⟪d.y-d.x,d.z-d.x⟫ := by linarith
  rw [he]

lemma real_face (d : Dart s) :
    Realized d.L (R d).L (R (R d)).L d.theta (R d).theta (R (R d)).theta := by
  change Realized (dist d.x d.y) (dist d.y d.z) (dist d.z d.x)
    (angle (d.y-d.x) (d.z-d.x)) (angle (d.z-d.y) (d.x-d.y)) (angle (d.x-d.z) (d.y-d.z))
  refine ⟨d.Lpos,d.apos,?_,?_,?_⟩
  · rw [angle_comm (d.z-d.y)]
    exact tri _ _ _ d.xy.symm
  · have h := EuclideanGeometry.law_sin d.y d.x d.z
    simp only [EuclideanGeometry.angle,vsub_eq_sub] at h
    rwa [dist_comm d.z d.x,dist_comm d.y d.z]
  · have h := EuclideanGeometry.law_cos d.y d.x d.z
    have g := EuclideanGeometry.law_cos d.z d.y d.x
    simp only [EuclideanGeometry.angle,vsub_eq_sub] at h g
    rw [dist_comm d.y d.x] at h
    rw [dist_comm d.z d.y] at g
    apply mul_left_cancel₀ d.Lpos.ne'
    unfold L
    linarith only [h,g]

def map (s : Solid) : Map where
  D := Dart s
  R := R
  E := E
  r3 := rr
  rn d h := d.xy (congrArg x h.symm)
  e2 := ee
  en d h := d.xy ((congrArg x h.symm).trans (ex d))

variable {k n : ℕ}
lemma make (m : Map) (hm : m.Conn) (f : m.D → Dart s) (hf : Function.Injective f)
    (hr : ∀ i, f (m.R i) = R (f i)) (he : ∀ i, f (m.E i) = E (f i))
    (B : Finset ℝ) (hb : B.card ≤ k) (hl : ∀ d : Dart s, d.L ∈ B)
    (r : ℝ) (hc : Close s r) (hp : 0 < r) (hu : r ≤ 1/2) (hn : n * (6*r) ≤ 1/2)
    (p : m.D) : Nonempty (Long k n) := by
  have : Nonempty m.D := ⟨p⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin k) by simpa)
  let val := fun t : B => t.val
  let o := (f p).x
  let a : Data k := ⟨m,Function.extend e val 0,fun i => e ⟨(f i).L,hl _⟩,
    fun i => ⌊dist (f i).x o / (6*r)⌋₊⟩
  have Len (i : m.D) : a.len i = (f i).L := e.injective.extend_apply val 0 _
  have Ang (i : m.D) : a.A i = (f i).theta := by
    change cosine (a.len i) (a.len (m.R i)) (a.len (m.R (m.R i))) = _
    rw [Len,Len,Len,hr,hr,hr,theta_eq]
  have v (i : m.D) : (f (m.V i)).x = (f i).x := by
    change (f (m.E (m.R.symm i))).x = _
    rw [he,ex,m.rs,hr,hr]
    rfl
  obtain ⟨q,hq⟩ := far m.R m.E f hr he o hc hp hu
  refine ⟨⟨a,p,q,hm,?_,?_⟩⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro i
      have h : (f (m.E i)).L = (f i).L := by rw [he,L,L,ex,ey,dist_comm]
      exact congrArg e (Subtype.ext h)
    · intro i
      change ⌊dist (f (m.V i)).x o / (6*r)⌋₊ = _
      rw [v]
    · intro i
      change ⌊dist (f (m.R i)).x o / (6*r)⌋₊ ≤ ⌊dist (f i).x o / (6*r)⌋₊ + 1
      rw [← Nat.floor_add_one (by positivity : 0 ≤ dist (f i).x o / (6*r))]
      apply Nat.floor_mono
      rw [hr]
      have h := (f i).short hc hp (by linarith)
      change dist (f i).y o / (6*r) ≤ _
      rw [← sub_le_iff_le_add', ← sub_div,div_le_iff₀ (by positivity)]
      linarith [dist_triangle_left (f i).y o (f i).x,dist_comm (f i).x (f i).y]
    · intro i
      change Realized (a.len i) (a.len (m.R i)) (a.len (m.R (m.R i)))
        (a.A i) (a.A (m.R i)) (a.A (m.R (m.R i)))
      simp only [Len,Ang,hr]
      exact (f i).real_face
    intro i
    let S := univ.filter (fun d : Dart s => d.x = (f i).x)
    have sub : (m.v i).image f ⊆ S := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,orb_const (f := fun j => (f j).x) v (m.vv.mp hj)⟩
    have st := sum_angle (s := s) (f i).x
    rw [← sum_subtype S (p := fun d => d.x = (f i).x) (by simp [S])] at st
    change (∑ j ∈ m.v i, a.A j) < _
    simp_rw [Ang]
    rw [← sum_image (f := theta) hf.injOn]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => d.apos.le)) st
  · change ⌊dist (f p).x o / (6*r)⌋₊ + n ≤ ⌊dist (f q).x o / (6*r)⌋₊
    rw [show (f p).x = o from rfl,dist_self,zero_div,Nat.floor_zero,zero_add]
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (hn.trans hq))

end Dart

theorem long_of_main (h : type_of% @OMA.S_mo_376462.main) :
    ∃ k : ℕ, ∀ n, Nonempty (Long k n) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨9*k,?_⟩
  intro n
  let r : ℝ := 1/(12*(n+1:ℝ))
  have hp : 0 < r := by unfold r; positivity
  have hu : r ≤ 1/2 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn : n*(6*r) ≤ 1/2 := by
    unfold r
    field_simp
    linarith
  obtain ⟨S,hi,ht,hd,T,hc,hT⟩ := hk (r^2/2) (by positivity)
  let P := convexHull ℝ (S : Set E3)
  have hP : IsConvexPolyhedron P := ⟨S,rfl,hi⟩
  have hev (F) (hf : F ∈ facets (vset P)) :
      OMA.S_mo_376462.IsFacet P (convexHull ℝ (F : Set E3)) := by
    have h0 := exposed (convexPos_vset hP) hf
    rwa [convexHull_vset hP] at h0
  let s : Solid := ⟨vset P,convexPos_vset hP,nonCoplanar_vset hP,
    fun F hf => triangle_card (convexPos_vset hP) hf (ht _ (hev F hf))⟩
  obtain ⟨B,hb,hl⟩ := few_lengths s T (fun _ hf => hT _ (hev _ hf))
  have close : Dart.Close s r := by
    have eq : Dart.body s = P := convexHull_vset hP
    rw [Dart.Close,eq]
    exact hd.trans_lt (by nlinarith)
  let a : Dart s := Classical.arbitrary _
  let m := Dart.map s
  exact Dart.make (m.part a) (m.part_conn a) (m.inc a)
    (fun _ _ e => Subtype.ext e) (fun _ => rfl) (fun _ => rfl) B
    (hb.trans (Nat.mul_le_mul_left 9 hc)) hl r close hp hu hn ⟨a,m.comp_self a⟩

end
end Mesh

/-! ## Cycle counts under transpositions -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
variable {I A B : Type} [Fintype I]

def cnt (f : I → A) := (univ.image f).card
lemma cnt_le {f : I → A} {g : I → B} (h : ∀ i j, f i = f j → g i = g j) :
    cnt g ≤ cnt f := by
  cases isEmpty_or_nonempty I with
  | inl he => simp [cnt]
  | inr hn =>
    let F := fun x => if hx : ∃ i, f i = x then g hx.choose else g (Classical.arbitrary _)
    apply card_le_card_of_surjOn F
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine ⟨f i,mem_image_of_mem _ (mem_univ _),?_⟩
    have ex : ∃ j, f j = f i := ⟨_,rfl⟩
    unfold F
    rw [dif_pos ex]
    exact h _ _ ex.choose_spec

lemma cnt_eq {f : I → A} {g : I → B} (h : ∀ i j, f i = f j ↔ g i = g j) :
    cnt f = cnt g :=
  le_antisymm (cnt_le (fun _ _ => (h _ _).mpr)) (cnt_le (fun _ _ => (h _ _).mp))

lemma merge {f : I → A} {g : I → B} {a b : I} (hd : f a ≠ f b)
    (he : g a = g b)
    (h : ∀ i j, f i = f j → g i = g j)
    (k : ∀ t : I → A, (∀ i j, f i = f j → t i = t j) → t a = t b →
      ∀ i j, g i = g j → t i = t j) :
    cnt g + 1 = cnt f := by
  let t := fun i => if f i = f a then f b else f i
  have ht : ∀ i j, f i = f j → t i = t j := fun i j e => by simp only [t,e]
  have hk := k t ht (by simp [t])
  have hg (i : I) : ∃ m, f m = t i ∧ g m = g i := by
    unfold t
    split
    next hi => exact ⟨b,rfl,he.symm.trans (h a i hi.symm)⟩
    next => exact ⟨i,rfl,rfl⟩
  have eq : cnt g = cnt t := by
    apply cnt_eq
    intro i j
    refine ⟨hk i j,?_⟩
    obtain ⟨u,hu,hui⟩ := hg i
    obtain ⟨v,hv,hvj⟩ := hg j
    intro e
    exact hui.symm.trans ((h u v (by rw [hu,hv,e])).trans hvj)
  have ef : univ.image t = (univ.image f).erase (f a) := by
    ext x
    rw [mem_erase]
    constructor
    · intro z
      obtain ⟨i,_,rfl⟩ := mem_image.mp z
      unfold t
      split
      next => exact ⟨hd.symm,mem_image_of_mem _ (mem_univ _)⟩
      next hh => exact ⟨hh,mem_image_of_mem _ (mem_univ _)⟩
    rintro ⟨hx,hm⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_univ _,by simp [t,hx]⟩
  rw [eq,cnt,cnt,ef,card_erase_add_one (mem_image_of_mem _ (mem_univ _))]

variable {p q : Perm I} {a b : I}

/-- Exchanging the successors just before two distinct points on a cycle splits it. -/
lemma split_orb (hd : a ≠ b) (hq : ∀ i, q i = swap a b (p i))
    (hp : orb p a = orb p b) : orb q a ≠ orb q b := by
  have ex : ∃ n : ℕ, (p^n) a = b := by
    obtain ⟨n,_,_,hn⟩ := Perm.SameCycle.exists_pow_eq p (orb_eq.mp hp)
    exact ⟨n,hn⟩
  let n := Nat.find ex
  have he : (p^n) a = b := Nat.find_spec ex
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hd (by simpa [h] using he)
  let P := fun i => ∃ r : ℕ, r < n ∧ (p^r) a = i
  have ha : P a := ⟨0,hn,by simp⟩
  have hb : ¬ P b := fun ⟨_,hr,h⟩ => hr.not_ge (Nat.find_min' ex h)
  have step : ∀ i, P i → P (q i) := by
    rintro _ ⟨r,hr,rfl⟩
    rw [hq,← Perm.mul_apply p (p^r),← pow_succ']
    by_cases e : r+1=n
    · rw [e,he,swap_apply_right]
      exact ha
    have hlt : r+1 < n := by omega
    have hw : (p^(r+1)) a ≠ a := by
      intro hw
      have ht : (p^(n-(r+1))) a = b := by
        rw [← hw]
        rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel hr,he]
      have : n ≤ n-(r+1) := Nat.find_min' ex ht
      omega
    have hx : (p^(r+1)) a ≠ b := fun h => hb ⟨_,hlt,h⟩
    rw [swap_apply_of_ne_of_ne hw hx]
    exact ⟨_,hlt,rfl⟩
  exact fun e => hb (same_ind (orb_eq.mp e) ha step)

omit [Fintype I] in
lemma swap_const {t : I → A} (h : t a = t b) (i : I) : t (swap a b i) = t i := by
  rw [swap_apply_def]
  split_ifs <;> grind

omit [Fintype I] in
lemma swap_rev (hq : ∀ i, q i = swap a b (p i)) (i : I) : p i = swap a b (q i) := by
  rw [hq, Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> grind

lemma join_orb (hd : orb p a ≠ orb p b) (hq : ∀ i, q i = swap a b (p i)) :
    cnt (orb q) + 1 = cnt (orb p) := by
  have he : orb q a = orb q b := by
    have step (i : I) (hi : orb p a = orb p i ∧ orb q a = orb q i) :
        orb p a = orb p (p i) ∧ orb q a = orb q (p i) := by
      have hh := hi.1.trans (orb_p p i).symm
      refine ⟨hh,?_⟩
      by_cases h : p i = a
      · rw [h]
      have hb : p i ≠ b := fun e => hd (by rwa [e] at hh)
      have hk := orb_p q i
      rw [hq,swap_apply_of_ne_of_ne h hb] at hk
      exact hi.2.trans hk.symm
    have s := same_ind (orb_eq.mp (orb_p' p a).symm) ⟨rfl,rfl⟩ step
    have u := orb_p q (p.symm a)
    rw [hq,Equiv.apply_symm_apply,swap_apply_left] at u
    exact s.2.trans u.symm
  apply merge hd he
  · apply orb_const
    intro i
    rw [swap_rev hq,swap_const he,orb_p]
  intro t ht ht'
  apply orb_const
  intro i
  rw [hq,swap_const ht',ht _ _ (orb_p ..)]

lemma splice_count (hd : a ≠ b) (hq : ∀ i, q i = swap a b (p i)) :
    cnt (orb q) + 1 = cnt (orb p) ∨ cnt (orb p) + 1 = cnt (orb q) := by
  by_cases h : orb p a = orb p b
  · exact Or.inr (join_orb (split_orb hd hq h) (swap_rev hq))
  exact Or.inl (join_orb h hq)

end
end Mesh

/-! ## Euler inequalities for every partial gluing -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
/-- Keep both sides of each edge in S. -/
def Paired (S : Finset m.D) := ∀ i, i ∈ S → m.E i ∈ S
def add (S : Finset m.D) (a : m.D) := insert a (insert (m.E a) S)
def Fixed {A : Type*} (S : Finset m.D) (f : m.D → A) :=
  (∀ i, f (m.R i) = f i) ∧ (∀ i ∈ S, f (m.E i) = f i)

def zone (S : Finset m.D) (i : m.D) : Finset m.D :=
  univ.filter (fun j => ∀ f : m.D → Prop, m.Fixed S f → f i = f j)

variable {S T : Finset m.D}
lemma zone_iff {i j : m.D} :
    m.zone S i = m.zone S j ↔ ∀ f : m.D → Prop, m.Fixed S f → f i = f j := by
  constructor
  · intro e
    have h : j ∈ m.zone S i := by rw [e]; simp [zone]
    exact (mem_filter.mp h).2
  intro h
  ext k
  simp only [zone,mem_filter,mem_univ,true_and]
  exact ⟨fun u f hf => (h f hf).symm.trans (u f hf),fun u f hf => (h f hf).trans (u f hf)⟩

lemma mem_zone {i j : m.D} : j ∈ m.zone S i ↔ m.zone S j = m.zone S i := by
  rw [eq_comm,zone_iff];simp [zone]
lemma zfix (S : Finset m.D) : m.Fixed S (m.zone S) :=
  ⟨fun _ => (m.zone_iff).mpr fun _ h => h.1 _,
  fun _ hi => (m.zone_iff).mpr fun _ h => h.2 _ hi⟩
lemma zconst {A : Type*} {f : m.D → A} (h : m.Fixed S f) {i j : m.D}
    (e : m.zone S i = m.zone S j) : f i = f j := by
  have k := m.zone_iff.mp e (fun x => f i = f x)
    ⟨fun t => by simp only [h.1],fun t ht => by simp only [h.2 t ht]⟩
  exact (eq_iff_iff.mp k).mp rfl
lemma zmono (h : S ⊆ T) {i j : m.D} (e : m.zone S i = m.zone S j) :
    m.zone T i = m.zone T j :=
  m.zconst (f := m.zone T) ⟨(m.zfix T).1,fun _ hi => (m.zfix T).2 _ (h hi)⟩ e
lemma zconn (hc : m.Conn) (i j : m.D) : m.zone univ i = m.zone univ j :=
  hc (fun j => m.zone univ i = m.zone univ j)
    (fun t ht => ht.trans ((m.zfix _).1 t).symm)
    (fun t ht => ht.trans ((m.zfix _).2 t (mem_univ _)).symm) i j rfl

lemma ep (h : m.Paired S) (i : m.D) : m.E i ∈ S ↔ i ∈ S :=
  ⟨fun hi => by simpa [m.e2] using h _ hi, h _⟩
lemma add_mem (S : Finset m.D) (a i : m.D) :
    i ∈ m.add S a ↔ i=a ∨ i=m.E a ∨ i∈S := by simp [add]
lemma add_sub (S : Finset m.D) (a : m.D) : S ⊆ m.add S a :=
  fun _ h => (m.add_mem ..).mpr (.inr (.inr h))
lemma add_pair (h : m.Paired S) (a : m.D) : m.Paired (m.add S a) := by
  intro i hi
  rw [add_mem] at hi ⊢
  rcases hi with rfl|rfl|h'
  · exact .inr (.inl rfl)
  · exact .inl (m.e2 _)
  exact .inr (.inr (h i h'))
lemma add_card (h : m.Paired S) {a : m.D} (ha : a ∉ S) :
    (m.add S a).card = S.card + 2 := by
  have he := mt (m.ep h a).mp ha
  simp [add,ha,he,(m.en a).symm]
lemma fix_add {A : Type*} (f : m.D → A) (a : m.D) :
    m.Fixed (m.add S a) f ↔ m.Fixed S f ∧ f a = f (m.E a) := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun _ hi => h.2 _ (m.add_sub S a hi)⟩,
      (h.2 a ((m.add_mem ..).mpr (.inl rfl))).symm⟩
  rintro ⟨h,e⟩
  refine ⟨h.1,?_⟩
  intro i hi
  rw [add_mem] at hi
  rcases hi with rfl|rfl|h'
  · exact e.symm
  · rw [e2,e]
  exact h.2 i h'

lemma z_join {a : m.D} (h : m.zone S a ≠ m.zone S (m.E a)) :
    cnt (m.zone (m.add S a)) + 1 = cnt (m.zone S) := by
  refine merge h ((m.fix_add (S := S) _ a).mp (m.zfix _)).2
    (fun _ _ => m.zmono (m.add_sub ..)) ?_
  intro t ht he i j eq
  apply m.zconst _ eq
  exact (m.fix_add t a).mpr ⟨⟨fun u => ht _ _ ((m.zfix _).1 u),
    fun u hu => ht _ _ ((m.zfix _).2 u hu)⟩,he⟩

lemma z_skip {a : m.D} (h : m.zone S a = m.zone S (m.E a)) :
    cnt (m.zone (m.add S a)) = cnt (m.zone S) := by
  have k : m.Fixed (m.add S a) (m.zone S) := (m.fix_add _ a).mpr ⟨m.zfix _,h⟩
  exact cnt_eq fun _ _ => ⟨m.zconst k, m.zmono (m.add_sub ..)⟩

def step (S : Finset m.D) (i : m.D) := if i ∈ S then m.E i else i

lemma step_two (h : m.Paired S) (i : m.D) : m.step S (m.step S i) = i := by
  by_cases e : i ∈ S <;> simp [step,e,m.ep h,m.e2]

def bend (h : m.Paired S) : Perm m.D :=
  m.R.symm.trans ⟨m.step S,m.step S,m.step_two h,m.step_two h⟩
lemma bend_eq (h : m.Paired S) (i : m.D) : m.bend h i = m.step S (m.R.symm i) := rfl
lemma bend_z (h : m.Paired S) (i : m.D) : m.zone S (m.bend h i) = m.zone S i := by
  have k := (m.zfix S).1 (m.R.symm i)
  rw [Equiv.apply_symm_apply] at k
  rw [bend_eq,step]
  split
  next hi => rw [(m.zfix _).2 _ hi,k]
  exact k.symm
lemma bend_swap (h : m.Paired S) {a : m.D} (ha : a ∉ S) (i : m.D) :
    m.bend (m.add_pair h a) i = swap a (m.E a) (m.bend h i) := by
  rw [bend_eq,bend_eq]
  generalize m.R.symm i = b
  by_cases hh : b ∈ S
  · have hn : m.E b ≠ a := by intro e;exact ha (e ▸ h _ hh)
    have he : m.E b ≠ m.E a := fun e => ha (m.E.injective e ▸ hh)
    simp only [step,if_pos hh,if_pos (m.add_sub S a hh), swap_apply_of_ne_of_ne hn he]
  by_cases hb : b = a
  · subst b; simp [step,m.add_mem,ha]
  by_cases he : b = m.E a
  · subst b; simp [step,m.add_mem,m.e2,hh]
  simp [step,m.add_mem,hb,he,hh,swap_apply_of_ne_of_ne hb he]

def g (h : m.Paired S) : ℤ :=
  4 * (cnt (m.zone S) : ℤ) + S.card - 2 * (cnt (orb m.R) : ℤ) - 2 * cnt (orb (m.bend h))

lemma g_add (h : m.Paired S) {a : m.D} (ha : a ∉ S) :
    m.g (m.add_pair h a) = m.g h ∨ m.g (m.add_pair h a) = m.g h + 4 := by
  have he := m.bend_swap h ha
  have k := m.add_card h ha
  unfold g
  by_cases e : m.zone S a = m.zone S (m.E a)
  · have t := m.z_skip e
    rcases splice_count (m.en a).symm he with h0|h0
    · right; omega
    left; omega
  have t := m.z_join e
  have he' : orb (m.bend h) a ≠ orb (m.bend h) (m.E a) :=
    fun H => e (orb_const (m.bend_z h) H)
  have t' := join_orb he' he
  left
  omega

lemma paired_ind {S : Finset m.D} (P : ∀ S, m.Paired S → Prop) (h : m.Paired S) (k : m.Paired T)
    (hsub : S ⊆ T) (h0 : P S h)
    (step : ∀ {U : Finset m.D} (hu : m.Paired U) {a}, a ∉ U → a ∈ T → P U hu →
      P (m.add U a) (m.add_pair hu a)) : P T k := by
  by_cases he : S = T
  · subst T;exact h0
  obtain ⟨a,hat,ha⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hsub he)
  have h' : m.add S a ⊆ T := by
    intro i hi
    rcases (m.add_mem ..).mp hi with rfl|rfl|hi
    · exact hat
    · exact k _ hat
    exact hsub hi
  have c := m.add_card h ha
  have l := card_le_card h'
  exact paired_ind P (m.add_pair h a) k h' (step h ha hat h0) step
termination_by T.card - S.card
decreasing_by omega

lemma pair0 : m.Paired ∅ := fun _ h => False.elim (notMem_empty _ h)
lemma pair1 : m.Paired univ := fun _ _ => mem_univ _

lemma g0 : m.g m.pair0 = 0 := by
  have h : cnt (m.zone ∅) = cnt (orb m.R) := by
    apply cnt_eq
    intro i j
    refine ⟨m.zconst (f := orb m.R) ⟨orb_p _,fun a ha => by simp at ha⟩,
      orb_const (m.zfix _).1⟩
  have e : cnt (orb (m.bend m.pair0)) = cnt (orb m.R) := by
    apply cnt_eq
    intro i j
    constructor
    · apply orb_const
      intro i
      simp [bend_eq,step,orb_p']
    apply orb_const
    intro i
    simpa [bend_eq,step] using (orb_p (m.bend m.pair0) (m.R i)).symm
  simp only [g,h,e,card_empty,Nat.cast_zero]
  ring

lemma g_between (h : m.Paired S) (k : m.Paired T) (hs : S ⊆ T) :
    m.g h = m.g k ∨ m.g h + 4 ≤ m.g k := by
  apply m.paired_ind (fun U hu => m.g h = m.g hu ∨ m.g h + 4 ≤ m.g hu) h k hs (.inl rfl)
  intro U hu a ha _ ih
  rcases m.g_add hu ha with hq|hq <;> omega

lemma gnd (h : m.Paired S) : 0 ≤ m.g h := by
  have hh := m.g_between m.pair0 h (empty_subset _)
  rw [m.g0] at hh
  omega

end Map

end
end Mesh

/-! ## Total angle deficit and exact cycle counts -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

lemma cnt_card {I A : Type} [Fintype I] [DecidableEq A] (f : I → A) :
    cnt f = (univ.image f).card := by
  unfold cnt
  congr 2
  exact Subsingleton.elim _ _

namespace Map
variable (m : Map)
lemma face_set (i : m.D) : orb m.R i = {i,m.R i,m.R (m.R i)} := by
  ext j
  simp only [mem_orb,mem_insert,mem_singleton]
  constructor
  · intro h
    refine same_ind (P := fun t => t=i ∨ t=m.R i ∨ t=m.R (m.R i)) h (.inl rfl) ?_
    rintro t (rfl|rfl|rfl)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl (m.r3 i)
  rintro (rfl|rfl|rfl)
  · exact .refl ..
  · exact (Perm.SameCycle.refl _ _).apply_right
  · exact (Perm.SameCycle.refl _ _).apply_right.apply_right

lemma rn2 (i : m.D) : m.R (m.R i) ≠ i := by
  intro e
  apply m.rn i
  exact (congrArg m.R e.symm).trans (m.r3 i)

lemma size3 : 3 * cnt (orb m.R) = m.size := by
  have h (o : Finset m.D) (ho : o ∈ orbs m.R) : (∑ _i ∈ o, (1:ℕ)) = 3 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    rw [m.face_set]
    simp [(m.rn _).symm,(m.rn2 _).symm]
  have k := sum_orbs m.R (fun _ => (1:ℕ))
  rw [sum_congr rfl h] at k
  simpa [orbs,cnt_card,size,mul_comm] using k

lemma z1 [Nonempty m.D] (hc : m.Conn) : cnt (m.zone univ) = 1 := by
  let i := Classical.arbitrary m.D
  have e : univ.image (m.zone univ) = {m.zone univ i} := by
    ext j
    rw [mem_image,mem_singleton]
    constructor
    · rintro ⟨t,_,rfl⟩; exact m.zconn hc _ _
    rintro rfl
    exact ⟨i,mem_univ _,rfl⟩
  rw [cnt_card,e,card_singleton]

lemma b1 : m.bend m.pair1 = m.V := by
  ext i
  simp [bend_eq,V,step]

lemma euler [Nonempty m.D] (hc : m.Conn)
    (hv : m.size < 6 * m.vs.card) :
    6 * m.vs.card = m.size + 12 ∧ ∀ S (h : m.Paired S), m.g h = 0 := by
  have hh := m.g_between m.pair0 m.pair1 (empty_subset _)
  rw [m.g0] at hh
  have eq : 3 * m.g m.pair1 = 12 + (m.size : ℤ) - 6 * m.vs.card := by
    rw [g,m.z1 hc,card_univ,m.b1,cnt_card (orb m.V),Nat.cast_one]
    have hf := m.size3
    change 3 * (4 * (1:ℤ) + (m.size : ℤ) - 2 * cnt (orb m.R) - 2 * m.vs.card) = _
    omega
  have hg : m.g m.pair1 = 0 := by omega
  refine ⟨by omega,?_⟩
  intro S h
  have h0 := m.gnd h
  have ht := m.g_between h m.pair1 (subset_univ _)
  omega

end Map

variable {k n : ℕ}
namespace Data
variable {a : Data k}

lemma Good.eqE (h : a.Good) (i : a.m.D) : a.l (a.m.E i) = a.l i := h.1 i
lemma Good.eqV (h : a.Good) (i : a.m.D) : a.d (a.m.V i) = a.d i := h.2.1 i
lemma Good.eqv (h : a.Good) {i j : a.m.D} (e : a.m.v i = a.m.v j) :
    a.d i = a.d j := orb_const h.eqV e
lemma Good.eqR (h : a.Good) (i : a.m.D) : a.d (a.m.E i) = a.d (a.m.R i) :=
  h.eqv (a.m.vE i)
lemma Good.lip (h : a.Good) (i : a.m.D) : a.d (a.m.R i) ≤ a.d i+1 := h.2.2.1 i
lemma Good.lip' (h : a.Good) (i : a.m.D) : a.d i ≤ a.d (a.m.R i)+1 := by
  have hi := h.lip (a.m.E i)
  rw [← h.eqR,a.m.e2,h.eqR] at hi
  exact hi
lemma Good.tr (h : a.Good) (i : a.m.D) : Realized
    (a.len i) (a.len (a.m.R i)) (a.len (a.m.R (a.m.R i)))
    (a.A i) (a.A (a.m.R i)) (a.A (a.m.R (a.m.R i))) := h.2.2.2.1 i
lemma Good.budget (h : a.Good) (i : a.m.D) :
    ∑ j ∈ a.m.v i, a.A j < 2 * Real.pi := h.2.2.2.2 i
lemma Good.sum (h : a.Good) :
    3 * (∑ i, a.A i) = a.m.size * Real.pi := by
  have e := sum_congr (s₁ := (univ : Finset a.m.D)) rfl (fun i _ => (h.tr i).sum)
  rw [sum_add_distrib,sum_add_distrib, Equiv.sum_comp a.m.R (fun i => a.A (a.m.R i)),
    Equiv.sum_comp a.m.R a.A,sum_const,card_univ,nsmul_eq_mul] at e
  unfold Map.size
  linarith only [e]

lemma Good.count [Nonempty a.m.D] (h : a.Good) : a.m.size < 6 * a.m.vs.card := by
  have he : (∑ i, a.A i) < ∑ _o ∈ a.m.vs, 2 * Real.pi := by
    rw [← sum_orbs a.m.V]
    apply sum_lt_sum_of_nonempty ⟨_,a.m.vs_mem (Classical.arbitrary _)⟩
    intro o ho
    obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    exact h.budget i
  rw [sum_const,nsmul_eq_mul] at he
  have hh : (a.m.size : ℝ) < 6 * a.m.vs.card := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    linarith only [h.sum,he]
  exact_mod_cast hh

lemma OK.euler {p q : a.m.D} (h : a.OK p q n) :
    6 * a.m.vs.card = a.m.size + 12 ∧ ∀ S (k : a.m.Paired S), a.m.g k = 0 := by
  have : Nonempty a.m.D := ⟨p⟩
  exact a.m.euler h.conn h.good.count

lemma OK.size {p q : a.m.D} (h : a.OK p q n) : n < a.m.size := by
  let g := fun i => a.d i - a.d p
  have s : range (n+1) ⊆ univ.image g := by
    intro r hr
    rw [mem_range] at hr
    by_contra hx
    have hn (i : a.m.D) : g i ≠ r := fun e => hx (mem_image.mpr ⟨i,mem_univ _,e⟩)
    have p0 := hn p
    simp [g] at p0
    have hq := h.conn (fun i => a.d i < a.d p + r)
      (fun i hi => by have := hn (a.m.R i);unfold g at this;have := h.good.lip i;omega)
      (fun i hi => by have := hn (a.m.E i);unfold g at this;have := h.good.lip i;have := h.good.eqR i;omega)
      p q (by omega)
    have := h.span
    omega
  have hw := (card_le_card s).trans card_image_le
  rw [card_range,card_univ] at hw
  exact hw

end Data

end
end Mesh

/-! ## Cuts of a planar gluing -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
lemma img_le {I A B : Type} [DecidableEq A] [DecidableEq B] (S : Finset I)
    (f : I → A) (g : I → B) (h : ∀ i ∈ S, ∀ j ∈ S, f i = f j → g i = g j) :
    (S.image g).card ≤ (S.image f).card := by
  have hh := cnt_le (f := fun i : S => f i) (g := fun i : S => g i)
    (fun i j => h i i.property j j.property)
  rw [cnt_card,cnt_card] at hh
  have eq {X : Type} [DecidableEq X] (k : I → X) :
      univ.image (fun i : S => k i) = S.image k := by
    change univ.image (k ∘ (Subtype.val : S → I)) = S.image k
    rw [univ_eq_attach,← image_image,attach_image_val]
  rwa [eq,eq] at hh

namespace Map
variable (m : Map)
structure Plane : Prop where
  conn : m.Conn
  eu : 6 * m.vs.card = m.size + 12
  genus : ∀ (S : Finset m.D) (h : m.Paired S), m.g h = 0

variable {A : Finset m.D}
lemma copair (h : m.Paired A) : m.Paired Aᶜ := by
  intro i
  rw [mem_compl,mem_compl,m.ep h]
  exact id

def touch (A : Finset m.D) := A.image m.v
def Z (A : Finset m.D) := m.zone Aᶜ
def zones (A : Finset m.D) := univ.image (m.Z A)

lemma touch_sub (A : Finset m.D) : m.touch A ⊆ m.vs :=
  image_subset_iff.mpr fun _ _ => m.vs_mem _
lemma touch_mem {i : m.D} (h : i ∈ A) : m.v i ∈ m.touch A := mem_image_of_mem _ h
lemma zR (A : Finset m.D) (i : m.D) : m.Z A (m.R i) = m.Z A i := (m.zfix _).1 i
lemma zE {i : m.D} (h : i ∉ A) : m.Z A (m.E i) = m.Z A i :=
  (m.zfix _).2 i (mem_compl.mpr h)

lemma boundary (hc : m.Conn) (hA : A.Nonempty) (i : m.D) :
    ∃ j ∈ A, m.Z A j = m.Z A i := by
  by_contra! h
  obtain ⟨a,ha⟩ := hA
  refine h a ha (hc (fun j => m.Z A j = m.Z A i) (fun j hj => (m.zR _ _).trans hj)
    ?_ i a rfl)
  intro j hj
  exact (m.zE (fun ha => h j ha hj)).trans hj

lemma untouched (h : m.Paired A) (i : m.D) (hi : m.v i ∉ m.touch A) :
    orb (m.bend (m.copair h)) i = m.v i := by
  let p := m.bend (m.copair h)
  have eq (j : m.D) (hj : m.v j = m.v i) : p j = m.V j := by
    have ht : m.R.symm j ∉ A := by
      intro hw
      have ht := m.touch_mem (h _ hw)
      change m.v (m.V j) ∈ m.touch A at ht
      rw [m.vV,hj] at ht
      exact hi ht
    unfold p
    rw [bend_eq,step,if_pos (mem_compl.mpr ht)]
    rfl
  ext j
  rw [mem_orb,m.vv]
  constructor
  · intro hw
    exact same_ind (P := fun j => m.v j = m.v i) hw rfl (fun t h => (congrArg m.v (eq t h)).trans
      ((m.vV t).trans h))
  intro he
  have hr (t : m.D) (h : m.v t = m.v i ∧ p.SameCycle i t) :
      m.v (m.V t) = m.v i ∧ p.SameCycle i (m.V t) :=
    ⟨(m.vV t).trans h.1,by rw [← eq t h.1];exact h.2.apply_right⟩
  exact (same_ind (orb_eq.mp he.symm) ⟨rfl,.refl ..⟩ hr).2

lemma bends (hc : m.Conn) (h : m.Paired A) (hA : A.Nonempty) :
    (m.vs \ m.touch A).card + (m.zones A).card ≤ cnt (orb (m.bend (m.copair h))) := by
  let p := m.bend (m.copair h)
  have sub : (m.vs \ m.touch A) ∪ A.image (orb p) ⊆ orbs p := by
    intro x hx
    rcases mem_union.mp hx with hy|hy
    · obtain ⟨hv,hm⟩ := mem_sdiff.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨i,mem_univ _,m.untouched h i hm⟩
    exact (image_mono _ (subset_univ _)) hy
  have dis : Disjoint (m.vs \ m.touch A) (A.image (orb p)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨hv,hm⟩ := mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,he⟩ := mem_image.mp hy
    change orb p j = m.v i at he
    have je := m.vv.mp (show j ∈ m.v i by rw [← he]; exact own _ _)
    exact hm ((congrArg (fun r => r ∈ m.touch A) je).mp (m.touch_mem hj))
  have hz : m.zones A ⊆ A.image (m.Z A) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr (m.boundary hc hA i)
  have b := (card_le_card hz).trans (img_le A (orb p) (m.Z A)
    (fun _ _ _ _ => orb_const (m.bend_z (m.copair h))))
  rw [cnt_card]
  have hs := card_le_card sub
  rw [card_union_of_disjoint dis] at hs
  exact (Nat.add_le_add_left b _).trans hs

lemma cut_bound (hp : m.Plane) (h : m.Paired A) (ha : A.Nonempty) :
    A.card + 4 ≤ 2 * (m.zones A).card + 2 * (m.touch A).card := by
  have he := hp.genus _ (m.copair h)
  have hb := m.bends hp.conn h ha
  have hv := card_sdiff_add_card_eq_card (m.touch_sub A)
  have ht : A.card + Aᶜ.card = m.size := card_add_card_compl A
  have hz : cnt (m.zone Aᶜ) = (m.zones A).card := cnt_card _
  rw [g,hz] at he
  have hh := hp.eu
  have hs := m.size3
  omega

lemma zone_fixed_iff {T : Type} {f : m.D → T} :
    m.Fixed Aᶜ f ↔ (∀ i, f (m.R i) = f i) ∧ (∀ i, i ∉ A → f (m.E i) = f i) := by
  simp [Fixed]
lemma sub_zone {B : Finset m.D} (h : A ⊆ B) {i j : m.D}
    (e : m.Z B i = m.Z B j) : m.Z A i = m.Z A j :=
  m.zmono (compl_le_compl h) e
lemma zmem (A : Finset m.D) (i : m.D) : m.Z A i ∈ m.zones A :=
  mem_image_of_mem _ (mem_univ _)

lemma no_cycle (hp : m.Plane) (h : m.Paired A) (ha : A.Nonempty)
    (hc : ∀ i j, m.Z A i = m.Z A j) :
    A.card + 2 ≤ 2 * (m.touch A).card := by
  have k := m.cut_bound hp h ha
  obtain ⟨i,hi⟩ := ha
  have hle : m.zones A ⊆ {m.Z A i} := image_subset_iff.mpr
    (fun x _ => mem_singleton.mpr (hc x i))
  have ht := card_le_card hle
  rw [card_singleton] at ht
  omega

end Map

lemma Data.OK.plane {k n : ℕ} {a : Data k} {p q : a.m.D} (h : a.OK p q n) :
    a.m.Plane := ⟨h.conn,h.euler.1,h.euler.2⟩

end
end Mesh

/-! ## Minimal marked maps -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
variable {k n : ℕ}
namespace Long
variable (w : Long k n)
def Min : Prop := ∀ b : Long k n, w.a.m.size ≤ b.a.m.size
lemma least (h : Nonempty (Long k n)) : ∃ w : Long k n, w.Min := by
  have he : ∃ t : ℕ, ∃ b : Long k n, b.a.m.size = t := ⟨_,h.some,rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec he
  exact ⟨w,fun z => hw.le.trans (Nat.find_min' he ⟨z,rfl⟩)⟩
end Long

namespace Data
variable (a : Data k)

/-- Sufficient conditions for deleting part of a map and sewing the rest. -/
structure Trim where
  P : a.m.D → Prop
  B : a.m.D → a.m.D
  kr : ∀ i, P i → P (a.m.R i)
  kb : ∀ i, P i → P (B i)
  b2 : ∀ i, P i → B (B i) = i
  bn : ∀ i, P i → B i ≠ i
  label : ∀ i, P i → a.l (B i) = a.l i
  height : ∀ i, P i → a.d (B i) = a.d (a.m.R i)
  con : ∀ Q : a.m.D → Prop, (∀ i, P i → Q i → Q (a.m.R i)) →
    (∀ i, P i → Q i → Q (B i)) → ∀ i j, P i → P j → Q i → Q j
  cap : ∀ i, P i → ∃ S : Finset a.m.D, i ∈ S ∧
    (∀ j ∈ S, P j → B (a.m.R.symm j) ∈ S) ∧ ∑ j ∈ S, a.A j < 2*Real.pi

namespace Trim
variable {a} (t : Trim a)
def rot : Perm {i // t.P i} :=
  a.m.R.subtypePerm (a.m.st_iff t.kr)
def mat : Perm {i // t.P i} :=
  ⟨fun i => ⟨_,t.kb _ i.property⟩,fun i => ⟨_,t.kb _ i.property⟩,
    fun i => Subtype.ext (t.b2 _ i.property),fun i => Subtype.ext (t.b2 _ i.property)⟩
def sub : Map where
  D := {i // t.P i}
  fin := inferInstance
  R := t.rot
  E := t.mat
  r3 i := Subtype.ext (a.m.r3 i.val)
  rn i h := a.m.rn i.val (congrArg Subtype.val h)
  e2 i := Subtype.ext (t.b2 _ i.property)
  en i h := t.bn _ i.property (congrArg Subtype.val h)

def data : Data k := ⟨t.sub,a.L,fun i => a.l i.val,fun i => a.d i.val⟩

lemma connected : t.sub.Conn := by
  intro Q hr he i j hi
  let T := fun x => ∃ h : t.P x, Q ⟨x,h⟩
  have hR : ∀ x, t.P x → T x → T (a.m.R x) := by
    rintro x h ⟨_,hq⟩
    exact ⟨t.kr _ h,hr ⟨x,h⟩ hq⟩
  have hE : ∀ x, t.P x → T x → T (t.B x) := by
    rintro x h ⟨_,hq⟩
    exact ⟨t.kb _ h,he ⟨x,h⟩ hq⟩
  obtain ⟨_,hk⟩ := t.con T hR hE i.val j.val i.property j.property ⟨i.property,hi⟩
  exact hk

lemma good (ha : a.Good) : t.data.Good := by
  refine ⟨fun i => t.label _ i.property,?_,fun i => ha.lip i.val,fun i => ha.tr i.val,?_⟩
  · intro i
    change a.d (t.B (a.m.R.symm i.val)) = a.d i.val
    have hp : t.P (a.m.R.symm i.val) :=
      (a.m.st_iff t.kr _).mp (by rw [Equiv.apply_symm_apply];exact i.property)
    rw [t.height _ hp, Equiv.apply_symm_apply]
  intro i
  obtain ⟨S,hS,hst,hcap⟩ := t.cap _ i.property
  let f : t.data.m.D → a.m.D := fun j => j.val
  have hs : (t.data.m.v i).image f ⊆ S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact same_ind (P := fun b : t.data.m.D => b.val ∈ S) (mem_orb.mp hj) hS
      (fun b hb => hst _ hb b.property)
  have h := sum_le_sum_of_subset_of_nonneg (f := a.A) hs (fun j _ _ => (ha.tr j).pos.le)
  rw [sum_image (f := a.A) (show Function.Injective f from fun _ _ he => Subtype.ext he).injOn] at h
  exact h.trans_lt hcap
end Trim
end Data

theorem Long.Min.no_trim {w : Long k n} (hw : w.Min) (t : w.a.Trim)
    (hp : t.P w.p) (hq : t.P w.q) (hx : ∃ i, ¬ t.P i) : False := by
  let b : Long k n := ⟨t.data,⟨_,hp⟩,⟨_,hq⟩,t.connected,t.good w.ok.good,w.ok.span⟩
  have small := hw b
  have strong : Fintype.card {i // t.P i} < Fintype.card w.a.m.D := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    obtain ⟨x,hx⟩ := hx
    intro h
    obtain ⟨i,hi⟩ := h x
    exact hx (hi ▸ i.property)
  exact strong.not_ge small

end
end Mesh

/-! ## Removing a region and sewing the two sides -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {I : Type}

structure Hole (A : Finset m.D) (z : Finset m.D) (x y : I → m.D) : Prop where
  hA : m.Paired A
  ax : ∀ i, x i ∈ A
  ay : ∀ i, y i ∈ A
  xu : Function.Injective x
  yu : Function.Injective y
  dis : ∀ i j, x i ≠ m.E (y j)
  xi : ∀ i, m.Z A (m.E (x i)) = z
  yi : ∀ i, m.Z A (y i) = z
  xo : ∀ i, m.Z A (x i) ≠ z
  yo : ∀ i, m.Z A (m.E (y i)) ≠ z
  full : ∀ d ∈ A, m.Z A d = z → (∃ i, x i = m.E d) ∨ (∃ i, y i = d)
  side : ∀ i j, m.Z A (x i) = m.Z A (x j)

namespace Hole
variable {m} {A z : Finset m.D} {x y : I → m.D}

def P (m : Map) (A z : Finset m.D) (i : m.D) := m.Z A i ≠ z
def sew (m : Map) (x y : I → m.D) (d : m.D) :=
  if h : ∃ i, x i = d then m.E (y h.choose)
  else if h : ∃ i, m.E (y i) = d then x h.choose
  else m.E d

variable (h : m.Hole A z x y)
include h
lemma sx (i : I) : sew m x y (x i) = m.E (y i) := by
  have he : ∃ j, x j = x i := ⟨_,rfl⟩
  rw [sew,dif_pos he,h.xu he.choose_spec]
lemma sy (i : I) : sew m x y (m.E (y i)) = x i := by
  have he : ∃ j, m.E (y j) = m.E (y i) := ⟨_,rfl⟩
  have hn : ¬ ∃ j, x j = m.E (y i) := fun ⟨j,hj⟩ => h.dis j i hj
  rw [sew,dif_neg hn,dif_pos he,h.yu (m.E.injective he.choose_spec)]

omit h in
lemma kr (i : m.D) (hi : P m A z i) : P m A z (m.R i) := by
  unfold P;rw [m.zR];exact hi

lemma boundary (i : m.D) (hi : P m A z i) :
    (∃ j, x j = i) ∨ (∃ j, m.E (y j) = i) ∨ P m A z (m.E i) := by
  by_cases ho : P m A z (m.E i)
  · exact .inr (.inr ho)
  have hm : m.E i ∈ A := by
    by_contra hc
    have hk := m.zE hc
    rw [m.e2] at hk
    exact ho (fun e => hi (hk.trans e))
  rcases h.full _ hm (not_not.mp ho) with a|b
  · left;simpa [m.e2] using a
  obtain ⟨j,hj⟩ := b
  exact .inr (.inl ⟨j,by rw [hj,m.e2]⟩)

lemma regular {i : m.D} (hi : P m A z (m.E i)) : sew m x y i = m.E i := by
  have a : ¬ ∃ j, x j = i := by
    rintro ⟨j,rfl⟩;exact hi (h.xi j)
  have b : ¬ ∃ j, m.E (y j) = i := by
    rintro ⟨j,rfl⟩;rw [m.e2] at hi;exact hi (h.yi j)
  rw [sew,dif_neg a,dif_neg b]

lemma good_sew (i : m.D) (hi : P m A z i) :
    P m A z (sew m x y i) ∧ sew m x y (sew m x y i) = i ∧ sew m x y i ≠ i := by
  rcases h.boundary i hi with ⟨j,rfl⟩|⟨j,rfl⟩|he
  · rw [h.sx,h.sy]; exact ⟨h.yo j,rfl,(h.dis j j).symm⟩
  · rw [h.sy,h.sx]; exact ⟨h.xo j,rfl,h.dis j j⟩
  rw [h.regular he, h.regular (show P m A z (m.E (m.E i)) by rw [m.e2];exact hi)]
  exact ⟨he,m.e2 _,m.en _⟩

lemma conn (c : m.Conn) : ∀ Q : m.D → Prop,
    (∀ i, P m A z i → Q i → Q (m.R i)) →
    (∀ i, P m A z i → Q i → Q (sew m x y i)) →
    ∀ i j, P m A z i → P m A z j → Q i → Q j := by
  intro Q hr he i j hi hj qi
  let T := fun d => P m A z d ∧ Q d
  have tr : m.Stable T m.R := fun d hd => ⟨kr _ hd.1,hr _ hd.1 hd.2⟩
  have u {d} (hd : T d) (p : P m A z (m.E d)) : T (m.E d) :=
    ⟨p, h.regular p ▸ he d hd.1 hd.2⟩
  have hh : m.Fixed Aᶜ T := by
    refine ⟨fun a => propext (m.st_iff tr _),?_⟩
    intro d hd
    have eq : P m A z (m.E d) ↔ P m A z d := by
      simp only [P,m.zE (mem_compl.mp hd)]
    apply propext
    constructor
    · intro h0
      have hu := u h0 (by rw [m.e2]; exact eq.mp h0.1)
      rwa [m.e2] at hu
    exact fun h0 => u h0 (eq.mpr h0.1)
  have cross : ∀ d, P m A z d → ¬ P m A z (m.E d) → T d := by
    intro d hd hout
    have hu : ∀ b, P m A z b → ¬ P m A z (m.E b) → ∃ t, T b ↔ T (x t) := by
      intro b hb hm
      rcases h.boundary b hb with ⟨t,rfl⟩|⟨t,rfl⟩|hw
      · exact ⟨t,Iff.rfl⟩
      · refine ⟨t,fun k => ⟨h.xo t,?_⟩,fun k => ⟨h.yo t,?_⟩⟩
        · simpa only [h.sy] using he _ k.1 k.2
        · simpa only [h.sx] using he _ k.1 k.2
      exact (hm hw).elim
    obtain ⟨t,ht⟩ := hu _ hd hout
    by_contra hn
    apply hout
    suffices T (m.E d) from this.1
    apply c T tr _ i _ ⟨hi,qi⟩
    intro b hb
    by_cases hb' : P m A z (m.E b)
    · exact u hb hb'
    obtain ⟨s,hs⟩ := hu b hb.1 hb'
    have eq := m.zconst hh (h.side s t)
    exact (hn (ht.mpr (eq.mp (hs.mp hb)))).elim
  have t : ∀ d, P m A z d → T d := by
    intro d
    apply c (fun d => P m A z d → T d) _ _ i d (fun _ => ⟨hi,qi⟩)
    · intro a ha hpa
      exact tr _ (ha ((m.st_iff kr _).mp hpa))
    intro a ha hp
    by_cases e : P m A z a
    · exact u (ha e) hp
    exact cross _ hp (by rw [m.e2];exact e)
  exact (t j hj).2

lemma lift {T : m.D → Prop}
    (v : ∀ i j, m.v i = m.v j → T i → T j)
    (hx : ∀ i, T (x i) ↔ T (y i))
    (hy : ∀ i, T (m.E (x i)) ↔ T (m.E (y i))) (i : m.D)
    (hi : P m A z i) (ht : T i) :
    P m A z (sew m x y (m.R.symm i)) ∧ T (sew m x y (m.R.symm i)) := by
  let d := m.R.symm i
  have hp : P m A z d := (m.st_iff kr d).mp (by unfold d;rw [Equiv.apply_symm_apply];exact hi)
  have tt : T (m.E d) := v i _ (m.vV i).symm ht
  refine ⟨(h.good_sew d hp).1,?_⟩
  change T (sew m x y d)
  rcases h.boundary d hp with ⟨j,hj⟩|⟨j,hj⟩|hw
  · rw [← hj,h.sx]; rw [← hj] at tt; exact (hy j).mp tt
  · rw [← hj,h.sy]; rw [← hj,m.e2] at tt; exact (hx j).mpr tt
  rw [h.regular hw];exact tt

lemma match_on {T : Type} (f : m.D → T)
    (hx : ∀ j, f (x j) = f (y j)) (hy : ∀ j, f (m.E (x j)) = f (m.E (y j)))
    (i : m.D) (hi : P m A z i) : f (sew m x y i) = f (m.E i) := by
  rcases h.boundary i hi with ⟨j,rfl⟩|⟨j,rfl⟩|he
  · rw [h.sx,hy]
  · rw [h.sy,m.e2,hx]
  rw [h.regular he]

end Hole

end Map

open Map.Hole

lemma Long.Min.no_hole {k n : ℕ} {w : Long k n} (hw : w.Min)
    {I : Type} [Nonempty I] {A z : Finset w.a.m.D} {x y : I → w.a.m.D}
    (h : w.a.m.Hole A z x y)
    (hp : P w.a.m A z w.p) (hq : P w.a.m A z w.q)
    (hl : ∀ i, w.a.l (x i) = w.a.l (y i))
    (hd : ∀ i, w.a.d (x i) = w.a.d (y i))
    (he : ∀ i, w.a.d (w.a.m.E (x i)) = w.a.d (w.a.m.E (y i)))
    (hs : ∀ d : w.a.m.D, ∃ S : Finset w.a.m.D, d ∈ S ∧
      (∀ i j, w.a.m.v i = w.a.m.v j → i ∈ S → j ∈ S) ∧
      (∀ i, x i ∈ S ↔ y i ∈ S) ∧ (∀ i, w.a.m.E (x i) ∈ S ↔ w.a.m.E (y i) ∈ S) ∧
      ∑ i ∈ S with P w.a.m A z i, w.a.A i < 2 * Real.pi) : False := by
  have hv := w.ok.good
  let f := sew w.a.m x y
  have ht (i) (hi : P w.a.m A z i) : w.a.l (f i) = w.a.l i := by
    rw [show f = _ from rfl, h.match_on w.a.l hl (fun i => by rw [hv.eqE,hv.eqE,hl i]) _ hi,hv.eqE]
  have hy (i) (hi : P w.a.m A z i) : w.a.d (f i) = w.a.d (w.a.m.R i) :=
    (h.match_on _ hd he i hi).trans (hv.eqR i)
  refine hw.no_trim ⟨P _ A z, f,kr,fun _ p => (h.good_sew _ p).1,
    fun _ p => (h.good_sew _ p).2.1,fun _ p => (h.good_sew _ p).2.2,
    ht,hy,h.conn w.ok.conn,?_⟩ hp hq ⟨_,fun p => p (h.yi (Classical.arbitrary _))⟩
  intro i hi
  obtain ⟨S,hS,hv',hx,hy,hsum⟩ := hs i
  refine ⟨S.filter (P w.a.m A z),mem_filter.mpr ⟨hS,hi⟩,?_,hsum⟩
  intro j hj hp
  have hh := h.lift (T := fun t => t ∈ S) hv' hx hy j hp (mem_filter.mp hj).1
  exact mem_filter.mpr ⟨hh.2,hh.1⟩

end
end Mesh

/-! ## Corner counts at a sewn vertex -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
/-- Cut a vertex cycle just before a and b. -/
def fork (a b : m.D) : Perm m.D := swap a b * m.V
def sector (a b : m.D) := orb (m.fork a b) a

lemma fork_eq (a b i : m.D) : m.fork a b i = swap a b (m.V i) := rfl
lemma sector_sub {a b : m.D} (e : m.v a = m.v b) : m.sector a b ⊆ m.v a := by
  intro i hi
  have hs (t : m.D) : m.v (m.fork a b t) = m.v t := by
    rw [m.fork_eq,swap_const e,m.vV]
  exact m.vv.mpr (orb_const hs (orb_eq.mpr (mem_orb.mp hi)).symm)
lemma sector_ne {a b : m.D} (e : m.v a = m.v b) (h : a ≠ b) :
    orb (m.fork a b) a ≠ orb (m.fork a b) b := split_orb h (m.fork_eq a b) e
lemma sector_disj {a b : m.D} (e : m.v a = m.v b) (h : a ≠ b) :
    Disjoint (m.sector a b) (m.sector b a) := by
  apply disjoint_left.mpr
  intro i ha hb
  have f : m.fork b a = m.fork a b := by unfold fork;rw [swap_comm b a]
  unfold sector at hb
  rw [f] at hb
  exact m.sector_ne e h (orb_eq.mpr ((mem_orb.mp ha).trans (mem_orb.mp hb).symm))

lemma sectors {a b : m.D} (e : m.v a = m.v b) :
    m.sector a b ∪ m.sector b a = m.v a := by
  refine Subset.antisymm (union_subset (m.sector_sub e) ((m.sector_sub e.symm).trans e.symm.le)) ?_
  intro i hi
  unfold sector
  have f : m.fork b a = m.fork a b := by unfold fork;rw [swap_comm b a]
  rw [f,mem_union,mem_orb,mem_orb]
  let q := m.fork a b
  have s (t : m.D) (ht : q.SameCycle a t ∨ q.SameCycle b t) :
      q.SameCycle a (m.V t) ∨ q.SameCycle b (m.V t) := by
    by_cases ha : m.V t = a
    · exact Or.inl (ha ▸ Perm.SameCycle.refl q a)
    by_cases hb : m.V t = b
    · exact Or.inr (hb ▸ Perm.SameCycle.refl q b)
    have eq : q t = m.V t := swap_apply_of_ne_of_ne ha hb
    rw [← eq]
    exact ht.imp (fun k => k.apply_right) (fun k => k.apply_right)
  exact same_ind (mem_orb.mp hi) (.inl (.refl ..)) s

lemma sector_const {a b : m.D} (e : m.v a = m.v b) (h : a ≠ b)
    {A : Finset m.D} (only : ∀ d ∈ m.v a, d ∈ A → d = a ∨ d = b)
    {i} (hi : i ∈ m.sector a b) : m.Z A i = m.Z A a := by
  let q := m.fork a b
  have step (t) (ht : q.SameCycle a t ∧ m.Z A t = m.Z A a) :
      q.SameCycle a (q t) ∧ m.Z A (q t) = m.Z A a := by
    have hn := ht.1.apply_right
    refine ⟨hn,?_⟩
    have hv : m.V t ∈ m.v a :=
      mem_orb.mpr ((mem_orb.mp (m.sector_sub e (mem_orb.mpr ht.1))).apply_right)
    by_cases ha : m.V t = a
    · have hq : q t = b := by unfold q;rw [m.fork_eq, ha,swap_apply_left]
      rw [hq] at hn
      exact (m.sector_ne e h (orb_eq.mpr hn)).elim
    by_cases hb : m.V t = b
    · unfold q;rw [m.fork_eq,hb,swap_apply_right]
    have hf : m.V t ∉ A := fun hc => (only _ hv hc).elim ha hb
    have he := m.zE hf
    change m.Z A (m.E (m.E (m.R.symm t))) = _ at he
    rw [m.e2, m.rs, m.zR, m.zR] at he
    unfold q
    rw [m.fork_eq,swap_apply_of_ne_of_ne ha hb, ← he,ht.2]
  exact (same_ind (mem_orb.mp hi) ⟨.refl ..,rfl⟩ step).2

lemma sector_end {a b : m.D} (e : m.v a = m.v b)
    (h : a ≠ b) {A : Finset m.D} (only : ∀ d ∈ m.v a, d ∈ A → d=a ∨ d=b) :
    m.Z A (m.E b) = m.Z A a := by
  have hk : m.V.symm b ∈ m.sector a b := by
    have he : m.fork a b (m.V.symm b) = a := by
      rw [m.fork_eq,Equiv.apply_symm_apply,swap_apply_right]
    rw [sector, mem_orb, ← orb_eq,← orb_p (m.fork a b) (m.V.symm b),he]
  have hz := m.sector_const e h only hk
  rwa [m.vsR,m.zR] at hz

end Map

end
end Mesh

/-! ## Simple paths and the data retained along them -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
structure Route (H : Finset (Finset m.D)) (l : ℕ) where
  e : Fin (l+1) → m.D
  st : m.v (e 0) ∈ H
  en : m.v (m.E (e (Fin.last l))) ∈ H
  mid : ∀ j : Fin l, m.v (e j.succ) = m.v (m.E (e j.castSucc))
  off : ∀ j : Fin l, m.v (e j.succ) ∉ H
  one : Function.Injective (fun j : Fin l => m.v (e j.succ))
  step : ∀ j : Fin l, e j.succ ≠ m.E (e j.castSucc)
  ends : e 0 ≠ m.E (e (Fin.last l))

variable {m} {H : Finset (Finset m.D)} {l : ℕ}
namespace Route
variable (p : m.Route H l)
def a := p.e 0
def b := m.E (p.e (Fin.last l))
def u (j : Fin l) := m.v (p.e j.succ)
def left (j : Fin l) := m.sector (p.e j.succ) (m.E (p.e j.castSucc))
def right (j : Fin l) := m.sector (m.E (p.e j.castSucc)) (p.e j.succ)
lemma lh (j : Fin l) : p.left j ⊆ p.u j := m.sector_sub (p.mid j)
lemma rh (j : Fin l) : p.right j ⊆ p.u j := by
  unfold u
  rw [p.mid]
  exact m.sector_sub (p.mid j).symm
lemma lr (j : Fin l) : p.left j ∪ p.right j = p.u j := m.sectors (p.mid j)
lemma ld (j : Fin l) : Disjoint (p.left j) (p.right j) := m.sector_disj (p.mid j) (p.step j)
lemma vu (j : Fin l) : m.v (m.E (p.e j.castSucc)) = p.u j := (p.mid j).symm
lemma start (i : Fin (l+1)) (h : m.v (p.e i) ∈ H) : i = 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact (p.off j h).elim
lemma stop (i : Fin (l+1)) (h : m.v (m.E (p.e i)) ∈ H) : i = Fin.last l := by
  cases i using Fin.lastCases with
  | last => rfl
  | cast j => rw [← p.mid] at h;exact (p.off j h).elim

lemma inj : Function.Injective p.e := by
  intro i j eq
  cases i using Fin.cases with
  | zero => exact (p.start j (eq ▸ p.st)).symm
  | succ r =>
    cases j using Fin.cases with
    | zero => exact (p.off r (by rw [eq];exact p.st)).elim
    | succ t => exact congrArg Fin.succ (p.one (congrArg m.v eq))
lemma opp (i j : Fin (l+1)) : p.e i ≠ m.E (p.e j) := by
  intro eq
  cases i using Fin.cases with
  | zero =>
    have he := p.stop j (by rw [← eq];exact p.st)
    subst j;exact p.ends eq
  | succ r =>
    cases j using Fin.lastCases with
    | last => exact (p.off r (by rw [eq];exact p.en)).elim
    | cast t =>
      have hi : r=t := p.one ((congrArg m.v eq).trans (p.mid t).symm)
      subst t
      exact p.step r eq

def away (p q : m.Route H l) : Prop :=
  p.a ≠ q.a ∧ p.a ≠ q.b ∧ p.b ≠ q.a ∧ p.b ≠ q.b ∧ ∀ i j, p.u i ≠ q.u j

lemma away.symm {p q : m.Route H l} (h : p.away q) : q.away p :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.1.symm,fun i j => (h.2.2.2.2 j i).symm⟩
lemma away.sep {p q : m.Route H l} (h : p.away q) (i j : Fin (l+1)) :
    p.e i ≠ q.e j := by
  intro he
  cases i using Fin.cases with
  | zero =>
    have hw := q.start j (by rw [← he];exact p.st)
    subst j;exact h.1 he
  | succ t =>
    cases j using Fin.cases with
    | zero => exact p.off t (by rw [he];exact q.st)
    | succ r => exact h.2.2.2.2 t r (congrArg m.v he)
lemma away.rev {p q : m.Route H l} (h : p.away q) (i j : Fin (l+1)) :
    p.e i ≠ m.E (q.e j) := by
  intro he
  cases i using Fin.cases with
  | zero =>
    have hw := q.stop j (by rw [← he];exact p.st)
    subst j;exact h.2.1 he
  | succ t =>
    cases j using Fin.lastCases with
    | last => exact p.off t (by rw [he];exact q.en)
    | cast r => exact h.2.2.2.2 t r ((congrArg m.v he).trans (q.mid r).symm)

lemma whole (p : m.Route H l) (i : m.D) (h : m.v i ∈ H) :
    (∃ j, p.e j = i) ∨ (∃ j, m.E (p.e j) = i) → p.a = i ∨ p.b = i := by
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · rw [p.start _ h]; exact .inl rfl
  · rw [p.stop _ h]; exact .inr rfl

lemma low (p : m.Route H l) (i : m.D) (h : m.v i ∉ H) :
    (∃ j, p.e j = i) ∨ (∃ j, m.E (p.e j) = i) →
      ∃ t, m.v i = p.u t ∧ (i = p.e t.succ ∨ i = m.E (p.e t.castSucc)) := by
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · cases j using Fin.cases with
    | zero => exact (h p.st).elim
    | succ t => exact ⟨t,rfl,.inl rfl⟩
  cases j using Fin.lastCases with
  | last => exact (h p.en).elim
  | cast j => exact ⟨j,p.vu j,.inr rfl⟩

end Route

end Map

end
end Mesh

/-! ## Families of paths with disjoint interiors -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {I : Type} [Fintype I] {m} {H : Finset (Finset m.D)} {l : ℕ}

def Sep (p : I → m.Route H l) := ∀ i j, i ≠ j → (p i).away (p j)
def sideEdges (p : I → m.Route H l) :=
  univ.image (fun t : I × Fin (l+1) => (p t.1).e t.2)
def cuts (p : I → m.Route H l) := sideEdges p ∪ (sideEdges p).image m.E

variable {p : I → m.Route H l}

lemma cut_iff {x : m.D} : x ∈ cuts p ↔
    ∃ i, (∃ j, (p i).e j = x) ∨ (∃ j, m.E ((p i).e j) = x) := by
  simp only [cuts,sideEdges,mem_union,mem_image,mem_univ,true_and,Prod.exists]
  constructor
  · rintro (⟨i,j,e⟩|⟨_,⟨i,j,rfl⟩,rfl⟩)
    · exact ⟨i,.inl ⟨j,e⟩⟩
    · exact ⟨i,.inr ⟨j,rfl⟩⟩
  rintro ⟨i,(⟨j,rfl⟩|⟨j,rfl⟩)⟩
  · exact .inl ⟨i,j,rfl⟩
  · exact .inr ⟨_,⟨i,j,rfl⟩,rfl⟩

lemma in_cut (p : I → m.Route H l) (i) (j) : (p i).e j ∈ cuts p :=
  cut_iff.mpr ⟨i,.inl ⟨j,rfl⟩⟩
lemma cut_pair (p : I → m.Route H l) : m.Paired (cuts p) := by
  intro x hx
  obtain ⟨i,(⟨j,rfl⟩|⟨j,rfl⟩)⟩ := cut_iff.mp hx
  · exact cut_iff.mpr ⟨i,.inr ⟨j,rfl⟩⟩
  rw [m.e2];exact in_cut p _ _

lemma cut_touch (p : I → m.Route H l) :
    (m.touch (cuts p)).card ≤ H.card + Fintype.card I * l := by
  let S := univ.image (fun t : I × Fin l => (p t.1).u t.2)
  have h : m.touch (cuts p) ⊆ H ∪ S := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨i,hi⟩ := cut_iff.mp hx
    by_cases e : m.v x ∈ H
    · exact mem_union_left _ e
    obtain ⟨j,he,_⟩ := (p i).low x e hi
    exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,he.symm⟩)
  apply (card_le_card h).trans
  apply (card_union_le H S).trans
  apply Nat.add_le_add_left
  exact card_image_le.trans (by simp)

namespace Sep
variable (h : Sep p)
include h
omit [Fintype I] in
lemma einj : Function.Injective (fun t : I × Fin (l+1) => (p t.1).e t.2) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ he
  by_cases e : i = a
  · subst a;exact Prod.ext rfl ((p i).inj he)
  exact ((h i a e).sep j b he).elim
omit [Fintype I] in
lemma ene (i a : I) (j b : Fin (l+1)) : (p i).e j ≠ m.E ((p a).e b) := by
  by_cases e : i=a
  · subst a; exact (p i).opp _ _
  exact (h i a e).rev j b

lemma cut_size : (cuts p).card = 2 * (Fintype.card I * (l+1)) := by
  have dis : Disjoint (sideEdges p) ((sideEdges p).image m.E) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,he,hx⟩ := mem_image.mp hy
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp he
    exact h.ene i a j b hx.symm
  rw [cuts,card_union_of_disjoint dis,card_image_of_injective _ m.E.injective,
    sideEdges,card_image_of_injective _ h.einj,card_univ,Fintype.card_prod,Fintype.card_fin,two_mul]
lemma zone_lower [Nonempty I] (hp : m.Plane) :
    Fintype.card I + 2 ≤ (m.zones (cuts p)).card + H.card := by
  have he : (cuts p).Nonempty := ⟨_,in_cut p (Classical.arbitrary _) 0⟩
  have hb := m.cut_bound hp (cut_pair p) he
  have c := h.cut_size
  have k := cut_touch p
  rw [Nat.mul_succ] at c
  omega

lemma mid_only (i : I) (j : Fin l) (x : m.D) (hx : x ∈ (p i).u j) (hA : x ∈ cuts p) :
    x = (p i).e j.succ ∨ x = m.E ((p i).e j.castSucc) := by
  have he := m.vv.mp hx
  have ho : m.v x ∉ H := by rw [he];exact (p i).off j
  obtain ⟨a,ha⟩ := cut_iff.mp hA
  obtain ⟨b,hb,ht⟩ := (p a).low _ ho ha
  have hi : i = a := by
    by_contra hn
    exact (h i a hn).2.2.2.2 j b (he.symm.trans hb)
  subst a
  have e := (p i).one (he.symm.trans hb)
  subst b;exact ht
lemma mid_rev (i : I) (j : Fin l) (x : m.D) (hx : x ∈ m.v (m.E ((p i).e j.castSucc)))
    (hA : x ∈ cuts p) :
    x = m.E ((p i).e j.castSucc) ∨ x = (p i).e j.succ := by
  rw [(p i).vu] at hx
  exact (h.mid_only i j x hx hA).symm

lemma forward (i : I) (j : Fin (l+1)) :
    m.Z (cuts p) ((p i).e j) = m.Z (cuts p) (p i).a := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he := m.sector_end ((p i).mid j) ((p i).step j) (h.mid_only i j)
    rw [m.e2] at he
    exact he.symm.trans ih

lemma backward (i : I) (j : Fin (l+1)) :
    m.Z (cuts p) (m.E ((p i).e j)) = m.Z (cuts p) (p i).b := by
  have k (t : Fin (l+1)) :
      m.Z (cuts p) (m.E ((p i).e t)) = m.Z (cuts p) (m.E ((p i).e 0)) := by
    induction t using Fin.induction with
    | zero => rfl
    | succ j ih =>
      exact (m.sector_end ((p i).mid j).symm ((p i).step j).symm (h.mid_rev i j)).trans ih
  exact (k j).trans (k (Fin.last l)).symm

lemma zleft (i : I) (j : Fin l) {x : m.D} (hx : x ∈ (p i).left j) :
    m.Z (cuts p) x = m.Z (cuts p) (p i).a :=
  (m.sector_const ((p i).mid j) ((p i).step j) (h.mid_only i j) hx).trans (h.forward ..)
lemma zright (i : I) (j : Fin l) {x : m.D} (hx : x ∈ (p i).right j) :
    m.Z (cuts p) x = m.Z (cuts p) (p i).b :=
  (m.sector_const ((p i).mid j).symm ((p i).step j).symm (h.mid_rev i j) hx).trans (h.backward ..)

end Sep

end Map

end
end Mesh

/-! ## Recovering the two boundary arcs -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {I : Type} [Fintype I] {m} {H : Finset (Finset m.D)} {l : ℕ}
variable {p : I → m.Route H l} {z : Finset m.D} {i j : I}

def front (p : I → m.Route H l) (z : Finset m.D) :=
  univ.filter (fun t => m.Z (cuts p) (p t).a = z)
def back (p : I → m.Route H l) (z : Finset m.D) :=
  univ.filter (fun t => m.Z (cuts p) (p t).b = z)
def degree (p : I → m.Route H l) (z : Finset m.D) :=
  (front p z).card + (back p z).card

lemma mem_front : i ∈ front p z ↔ m.Z (cuts p) (p i).a = z := by simp [front]
lemma mem_back : i ∈ back p z ↔ m.Z (cuts p) (p i).b = z := by simp [back]

lemma degree_sum (p : I → m.Route H l) :
    ∑ z ∈ m.zones (cuts p), degree p z = 2 * Fintype.card I := by
  have f := sum_fiberwise_of_maps_to (s := univ) (t := m.zones (cuts p))
    (g := fun t => m.Z (cuts p) (p t).a) (fun _ _ => m.zmem _ _) (fun _ => (1:ℕ))
  have g := sum_fiberwise_of_maps_to (s := univ) (t := m.zones (cuts p))
    (g := fun t => m.Z (cuts p) (p t).b) (fun _ _ => m.zmem _ _) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at f g
  unfold degree front back
  rw [sum_add_distrib,f,g,two_mul]

namespace Sep
variable (h : Sep p)
include h
lemma deg_pos [Nonempty I] (hc : m.Conn) (hz : z ∈ m.zones (cuts p)) : 0 < degree p z := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,he⟩ := m.boundary hc ⟨_,in_cut p (Classical.arbitrary _) 0⟩ d
  obtain ⟨i,(⟨j,rfl⟩|⟨j,rfl⟩)⟩ := cut_iff.mp hb
  · have ht := card_pos.mpr (show (front p (m.Z (cuts p) d)).Nonempty from
      ⟨i,mem_front.mpr ((h.forward i j).symm.trans he)⟩)
    unfold degree;omega
  have ht := card_pos.mpr (show (back p (m.Z (cuts p) d)).Nonempty from
    ⟨i,mem_back.mpr ((h.backward i j).symm.trans he)⟩)
  unfold degree;omega

lemma hole (hi : back p z = {i}) (hj : front p z = {j}) (ne : i ≠ j) :
    m.Hole (cuts p) z (p i).e (p j).e := by
  have bi (r : I) : m.Z (cuts p) (p r).b = z ↔ r = i := by rw [← mem_back,hi,mem_singleton]
  have fj (r : I) : m.Z (cuts p) (p r).a = z ↔ r = j := by rw [← mem_front,hj,mem_singleton]
  refine ⟨cut_pair p,in_cut p i,in_cut p j,(p i).inj,(p j).inj,h.ene _ _,
    fun k => (h.backward i k).trans ((bi _).mpr rfl),
    fun k => (h.forward j k).trans ((fj _).mpr rfl),
    fun k => by rw [h.forward];exact mt (fj i).mp ne,
    fun k => by rw [h.backward];exact mt (bi j).mp ne.symm,
    ?_, fun r s => (h.forward i r).trans (h.forward i s).symm⟩
  intro d hd hx
  obtain ⟨u,(⟨v,rfl⟩|⟨v,rfl⟩)⟩ := cut_iff.mp hd
  · rw [h.forward,fj] at hx
    subst u;exact Or.inr ⟨v,rfl⟩
  rw [h.backward,bi] at hx
  subst u;exact Or.inl ⟨v,(m.e2 _).symm⟩

lemma alone (hc : m.Conn) (hi : back p z = {i}) (hj : front p z = {i}) :
    (m.zones (cuts p)).card ≤ 1 := by
  have hb := mem_back.mp (show i ∈ back p z by simp [hi])
  have hf := mem_front.mp (show i ∈ front p z by simp [hj])
  have all (d : m.D) : m.Z (cuts p) d = z := by
    apply hc (fun t => m.Z (cuts p) t = z) (fun _ e => (m.zR _ _).trans e) _ _ _ hb
    intro t ht
    by_cases he : t ∈ cuts p
    · obtain ⟨u,(⟨v,rfl⟩|⟨v,rfl⟩)⟩ := cut_iff.mp he
      · rw [h.forward,← mem_front,hj,mem_singleton] at ht
        subst u;rw [h.backward,hb]
      rw [h.backward,← mem_back,hi,mem_singleton] at ht
      subst u;rw [m.e2,h.forward,hf]
    exact (m.zE he).trans ht
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨r,_,rfl⟩ := mem_image.mp ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp hb
  exact (all r).trans (all s).symm
lemma keep_left (ho : m.Hole (cuts p) z (p i).e (p j).e) (s : Fin l) :
    ((p i).u s).filter (Hole.P m (cuts p) z) = (p i).left s := by
  ext d
  rw [mem_filter]
  constructor
  · rintro ⟨hd,hk⟩
    rw [← (p i).lr] at hd
    rcases mem_union.mp hd with hl|hr
    · exact hl
    have he := (h.zright i s hr).trans (show m.Z (cuts p) (p i).b = z from ho.xi (Fin.last _))
    exact (hk he).elim
  intro hd
  refine ⟨(p i).lh s hd,?_⟩
  exact fun e => ho.xo 0 ((h.zleft i s hd).symm.trans e)

lemma keep_right (ho : m.Hole (cuts p) z (p i).e (p j).e) (s : Fin l) :
    ((p j).u s).filter (Hole.P m (cuts p) z) = (p j).right s := by
  ext d
  rw [mem_filter]
  constructor
  · rintro ⟨hd,hk⟩
    rw [← (p j).lr] at hd
    rcases mem_union.mp hd with hl|hr
    · exact (hk ((h.zleft j s hl).trans (ho.yi 0))).elim
    exact hr
  intro hd
  exact ⟨(p j).rh s hd,fun e => ho.yo (Fin.last l) ((h.zright j s hd).symm.trans e)⟩

lemma seam_sum (ho : m.Hole (cuts p) z (p i).e (p j).e) (s : Fin l) (a : m.D → ℝ)
    (ha : ∑ d ∈ (p i).left s, a d = ∑ d ∈ (p j).left s, a d) :
    (∑ d ∈ (p i).u s ∪ (p j).u s with Hole.P m (cuts p) z d, a d) =
    ∑ d ∈ (p j).u s, a d := by
  have n : i ≠ j := by
    rintro rfl
    exact ho.xo 0 (ho.yi 0)
  have dis : Disjoint ((p i).left s) ((p j).right s) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (h i j n).2.2.2.2 s s
      ((m.vv.mp ((p i).lh s hx)).symm.trans (m.vv.mp ((p j).rh s hy)))
  rw [filter_union,h.keep_left ho,h.keep_right ho,sum_union dis,ha,
    ← sum_union ((p j).ld s),(p j).lr]

lemma packages (ho : m.Hole (cuts p) z (p i).e (p j).e)
    (aa : m.v (p i).a = m.v (p j).a) (bb : m.v (p i).b = m.v (p j).b)
    (a : m.D → ℝ) (ha : ∀ d, 0 ≤ a d) (hb : ∀ d, ∑ u ∈ m.v d, a u < 2*Real.pi)
    (hs : ∀ s, ∑ d ∈ (p i).left s, a d = ∑ d ∈ (p j).left s, a d)
    (d : m.D) : ∃ S : Finset m.D, d ∈ S ∧
      (∀ v w, m.v v = m.v w → v ∈ S → w ∈ S) ∧
      (∀ t, (p i).e t ∈ S ↔ (p j).e t ∈ S) ∧
      (∀ t, m.E ((p i).e t) ∈ S ↔ m.E ((p j).e t) ∈ S) ∧
      ∑ v ∈ S with Hole.P m (cuts p) z v, a v < 2 * Real.pi := by
  have ok (S : Finset m.D) (hc : ∀ v w, m.v v = m.v w → v ∈ S → w ∈ S)
      (hmid : ∀ t : Fin l, (p i).e t.succ ∈ S ↔ (p j).e t.succ ∈ S) :
      (∀ t, (p i).e t ∈ S ↔ (p j).e t ∈ S) ∧
      (∀ t, m.E ((p i).e t) ∈ S ↔ m.E ((p j).e t) ∈ S) := by
    have k {v w} (he : m.v v = m.v w) : v ∈ S ↔ w ∈ S :=
      ⟨hc _ _ he,hc _ _ he.symm⟩
    constructor
    · exact fun t => Fin.cases (motive := fun q => (p i).e q ∈ S ↔ (p j).e q ∈ S)
        (k aa) hmid t
    intro t
    cases t using Fin.lastCases with
    | last => exact k bb
    | cast t => exact (k ((p i).mid t).symm).trans ((hmid t).trans (k ((p j).mid t)))
  by_cases he : ∃ s, d ∈ (p i).u s ∪ (p j).u s
  · obtain ⟨s,hd⟩ := he
    let S := (p i).u s ∪ (p j).u s
    have c : ∀ v w, m.v v = m.v w → v ∈ S → w ∈ S := by
      intro v w he
      simp only [S,mem_union,Route.u,m.vv,he]
      exact id
    have ne : i ≠ j := by rintro rfl; exact ho.xo 0 (ho.yi 0)
    have k := ok S c (fun t => by
      simp only [S,Route.u,mem_union,m.vv]
      change ((p i).u t = (p i).u s ∨ (p i).u t = (p j).u s) ↔
        ((p j).u t = (p i).u s ∨ (p j).u t = (p j).u s)
      have hi : Function.Injective (p i).u := (p i).one
      have hj : Function.Injective (p j).u := (p j).one
      simp [(h i j ne).2.2.2.2 t s,(h j i ne.symm).2.2.2.2 t s,hi.eq_iff,hj.eq_iff])
    refine ⟨S,hd,c,k.1,k.2,?_⟩
    unfold S
    rw [h.seam_sum ho s a (hs s)]
    exact hb _
  have c : ∀ v w, m.v v = m.v w → v ∈ m.v d → w ∈ m.v d := by
    intro v w he
    rw [m.vv,m.vv,he]; exact id
  have k := ok (m.v d) c (fun t => by
    have ht : d ∉ (p i).u t ∪ (p j).u t := fun h => he ⟨_,h⟩
    simp only [Route.u,mem_union,m.vv,not_or] at ht
    simp only [m.vv]
    exact iff_of_false (Ne.symm ht.1) (Ne.symm ht.2))
  exact ⟨m.v d,m.vo d,c,k.1,k.2,
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => ha i)) (hb _)⟩

end Sep
end Map

end
end Mesh

/-! ## Excluding a removable region -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {I : Type} [Fintype I] {m} {H : Finset (Finset m.D)} {l : ℕ}
variable {p : I → m.Route H l} {z : Finset m.D}

def jumps (m : Map) (H : Finset (Finset m.D)) (c : m.D → ℕ) :=
  univ.filter (fun d => m.v d ∈ H ∧ c (m.V.symm d) ≠ c d)
def spoiled (m : Map) (H : Finset (Finset m.D)) (c : m.D → ℕ) (A : Finset m.D) :=
  (m.jumps H c).image (fun d => m.Z A (m.E d))

def keep (m : Map) (H : Finset (Finset m.D)) (c : m.D → ℕ) (g : ℕ → ℤ) (d : m.D) : ℤ :=
  if m.v d ∈ H then g (c d) else 0

def delta (m : Map) (A z : Finset m.D) (f : m.D → ℤ) (d : m.D) :=
  (if m.Z A d = z then f d else 0) - (if m.Z A (m.E d) = z then f d else 0)

lemma conserve {c : m.D → ℕ} {A : Finset m.D} (hz : z ∉ m.spoiled H c A)
    (g : ℕ → ℤ) : ∑ d ∈ A, m.delta A z (m.keep H c g) d = 0 := by
  let f := m.keep H c g
  let F := fun i => if m.Z A i = z then f i else 0
  have hv (d) : m.v (m.V.symm d) = m.v d := orb_p' _ _
  have id (d) : m.delta A z f d = F d - F (m.V.symm d) := by
    simp only [delta,F]
    have hh : m.Z A (m.V.symm d) = m.Z A (m.E d) := by rw [m.vsR,m.zR]
    rw [hh]
    by_cases hd : m.Z A (m.E d) = z
    · have eq : f (m.V.symm d) = f d := by
        unfold f keep
        rw [hv]
        split
        next he =>
          have hc : c (m.V.symm d) = c d := by
            by_contra h
            exact hz (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,he,h⟩,hd⟩)
          rw [hc]
        rfl
      rw [eq]
    simp [hd]
  have h0 : ∑ d, m.delta A z f d = 0 := by
    simp_rw [id]
    rw [sum_sub_distrib,Equiv.sum_comp,sub_self]
  refine Eq.trans (sum_subset (subset_univ A) ?_) h0
  intro i _ hi
  simp [delta,m.zE hi]

lemma Sep.sum_edges (h : Sep p) (g : m.D → ℤ) :
    (∑ d ∈ cuts p, g d) =
      ∑ i, ∑ j, (g ((p i).e j) + g (m.E ((p i).e j))) := by
  have dis : Disjoint (sideEdges p) ((sideEdges p).image m.E) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,he,hx⟩ := mem_image.mp hy
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp he
    exact h.ene i a j b hx.symm
  rw [cuts,sum_union dis,sum_image m.E.injective.injOn,← sum_add_distrib,sideEdges,
    sum_image h.einj.injOn,Fintype.sum_prod_type]

def mass (r : m.Route H l) (c : m.D → ℕ) (g : ℕ → ℤ) := g (c r.a) - g (c r.b)

lemma Sep.balance (h : Sep p) {c : m.D → ℕ} (hz : z ∉ m.spoiled H c (cuts p))
    (g : ℕ → ℤ) :
    ∑ i ∈ front p z, mass (p i) c g = ∑ i ∈ back p z, mass (p i) c g := by
  have he := conserve hz g
  rw [h.sum_edges] at he
  rw [front,back,sum_filter,sum_filter,← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  let f := m.keep H c g
  let F := fun u => (if m.Z (cuts p) (p i).a = z then u else (0:ℤ)) -
    (if m.Z (cuts p) (p i).b = z then u else 0)
  have L (j : Fin (l+1)) :
      m.delta (cuts p) z f ((p i).e j) = F (f ((p i).e j)) := by
    rw [delta,h.forward,h.backward]
  have R (j : Fin (l+1)) :
      m.delta (cuts p) z f (m.E ((p i).e j)) = -F (f (m.E ((p i).e j))) := by
    rw [delta,m.e2,h.backward,h.forward]
    unfold F;ring
  have u (j : Fin l) : F (f ((p i).e j.succ)) = 0 := by
    simp [F,f,keep,(p i).off j]
  have v (j : Fin l) : F (f (m.E ((p i).e j.castSucc))) = 0 := by
    simp [F,f,keep,← (p i).mid j,(p i).off j]
  rw [sum_add_distrib,Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun j =>
    m.delta (cuts p) z _ (m.E ((p i).e j)))]
  rw [show m.keep H c g = f from rfl]
  simp only [L,R,u,v,neg_zero,sum_const_zero,add_zero,zero_add]
  have st : f ((p i).e 0) = g (c (p i).a) := if_pos (p i).st
  have en : f (m.E ((p i).e (Fin.last l))) = g (c (p i).b) := if_pos (p i).en
  rw [st,en]
  unfold F mass
  split_ifs <;> ring

def Ordered (p : I → m.Route H l) (c : m.D → ℕ) :=
  ∃ g, ∀ i, 0 < mass (p i) c g

lemma Sep.two [Nonempty I] (h : Sep p) {c : m.D → ℕ} (ho : Ordered p c)
    (hp : m.Plane) (hz : z ∈ m.zones (cuts p)) (he : z ∉ m.spoiled H c (cuts p))
    (hd : degree p z ≤ 2) :
    ∃ i j, back p z = {i} ∧ front p z = {j} ∧
      c (p i).a = c (p j).a ∧ c (p i).b = c (p j).b := by
  obtain ⟨g,hg⟩ := ho
  have hb := h.balance he g
  have hk := h.deg_pos hp.conn hz
  have hu : (back p z).Nonempty ↔ (front p z).Nonempty := by
    constructor
    · intro h0
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hb
      exact (sum_pos (fun i _ => hg i) h0).ne' hb.symm
    intro h0
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hb
    exact (sum_pos (fun i _ => hg i) h0).ne' hb
  rw [← card_pos, ← card_pos] at hu
  unfold degree at hk hd
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (back p z).card=1 by omega)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (front p z).card=1 by omega)
  refine ⟨i,j,hi,hj,?_⟩
  have eq (w : ℕ → ℤ) : w (c (p j).a) - w (c (p j).b) = w (c (p i).a) - w (c (p i).b) := by
    simpa [hi,hj,mass] using h.balance he w
  have ne : c (p i).a ≠ c (p i).b := by
    intro ht
    have := hg i;unfold mass at this;rw [ht] at this;omega
  have sa : c (p i).a = c (p j).a := by
    have u := eq (fun t => if c (p i).a=t then 1 else 0)
    split_ifs at u <;> omega
  exact ⟨sa,by have e := eq (fun t => t);omega⟩

end Map

open Map
variable {k n l : ℕ} {w : Long k n} {I : Type} [Fintype I]
    {H : Finset (Finset w.a.m.D)} {p : I → w.a.m.Route H l}

lemma Long.Min.parallel (hw : w.Min) (hs : Sep p)
    (c : w.a.m.D → ℕ) (hc : ∀ i j, c i = c j → w.a.m.v i = w.a.m.v j)
    (ho : Ordered p c)
    (hl : ∀ i j r, w.a.l ((p i).e r) = w.a.l ((p j).e r))
    (hd : ∀ i j, c (p i).a = c (p j).a → ∀ r, w.a.d ((p i).e r) = w.a.d ((p j).e r))
    (ha : ∀ i j r, ∑ t ∈ (p i).left r, w.a.A t = ∑ t ∈ (p j).left r, w.a.A t) :
    Fintype.card I ≤ 3 * (H.card + (w.a.m.jumps H c).card + 2) := by
  cases isEmpty_or_nonempty I with
  | inl e => simp
  | inr e =>
    let m := w.a.m
    let A := cuts p
    let F := m.spoiled H c A ∪ {m.Z A w.p, m.Z A w.q}
    have hf : F.card ≤ (m.jumps H c).card + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_le_two)
    have hZ := hs.zone_lower w.ok.plane
    by_cases small : (m.zones A).card ≤ 1
    · change Fintype.card I + 2 ≤ (m.zones A).card + H.card at hZ
      omega
    have H3 (z) (hz : z ∈ m.zones A \ F) : 3 ≤ degree p z := by
      by_contra! low
      obtain ⟨hz,hf⟩ := mem_sdiff.mp hz
      simp only [F,mem_union,mem_insert,mem_singleton,not_or] at hf
      obtain ⟨i,j,hi,hj,he,ht⟩ := hs.two ho w.ok.plane hz hf.1 (by omega)
      have a := hc _ _ he
      have b := hc _ _ ht
      have hn : i ≠ j := by
        rintro rfl
        exact small (hs.alone w.ok.conn hi hj)
      have hole := hs.hole hi hj hn
      have hEnd (r : Fin (l+1)) :
          m.v (m.E ((p i).e r)) = m.v (m.E ((p j).e r)) ∨
          w.a.d (m.E ((p i).e r)) = w.a.d (m.E ((p j).e r)) := by
        cases r using Fin.lastCases with
        | last => exact Or.inl b
        | cast r =>
          right
          have h1 := w.ok.good.eqv ((p i).mid r)
          have h2 := w.ok.good.eqv ((p j).mid r)
          exact h1.symm.trans ((hd _ _ he _).trans h2)
      have gv := w.ok.good
      exact hw.no_hole hole (Ne.symm hf.2.1) (Ne.symm hf.2.2) (hl i j) (hd i j he)
        (fun t => (hEnd t).elim gv.eqv id)
        (hs.packages hole a b _ (fun t => (gv.tr t).pos.le) gv.budget (ha i j))
    have hcard : (m.zones A).card ≤ (m.zones A \ F).card + F.card := by
      rw [card_sdiff_add_card]
      exact card_le_card subset_union_left
    have hh : (m.zones A \ F).card * 3 ≤ 2 * Fintype.card I := by
      rw [← degree_sum p, ← Nat.nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum H3).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _))
    change Fintype.card I + 2 ≤ (m.zones A).card + H.card at hZ
    change Fintype.card I ≤ 3 * (H.card + (m.jumps H c).card + 2)
    omega

end
end Mesh

/-! ## Counting the possible records of a short path -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
/-- A maximal disjoint packing costs at most the largest size of one conflict set. -/
lemma packing {I : Type} [Fintype I] (r : I → I → Prop) (s : ∀ i j, r i j → r j i)
    (b : ℕ) (bound : ∀ i, (univ.filter (fun j => ¬ r i j)).card ≤ b)
    (irr : ∀ i, ¬r i i) :
    ∃ T : Finset I, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → r i j) ∧
    Fintype.card I ≤ T.card * b := by
  let good := fun T : Finset I => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → r i j
  obtain ⟨T,hT,ht⟩ := (univ.filter good).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good]⟩⟩
  have h := (mem_filter.mp hT).2
  refine ⟨T,h,?_⟩
  let F := fun i => univ.filter (fun j => ¬ r i j)
  have hh : univ ⊆ T.biUnion F := by
    intro i _
    by_contra hn
    have hw (j) (hj : j ∈ T) : r j i := by
      by_contra hr
      exact hn (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hr⟩⟩)
    have hi : i ∉ T := fun e => irr i (hw _ e)
    have hg : good (insert i T) := by
      intro a ha z hz ne
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hz with rfl|hz'
      · exact (ne rfl).elim
      · exact s _ _ (hw _ hz')
      · exact hw _ ha'
      exact h _ ha' _ hz' ne
    have k := ht _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [card_insert_of_notMem hi] at k
    omega
  have k := ((card_le_card hh).trans card_biUnion_le).trans
    (sum_le_sum (fun i _ => bound i))
  simpa using k

namespace Map
variable {m : Map} {D l : ℕ} {H : Finset (Finset m.D)}

lemma turn (m : Map) {i j : m.D} (e : m.v i = m.v j) (hd : m.deg i ≤ D) :
    ∃ n : Fin (D+2), (m.V^n.val) i = j := by
  obtain ⟨r,_,hr,he⟩ := Perm.SameCycle.exists_pow_eq m.V (orb_eq.mp e)
  have h : (Perm.cycleOf m.V i).support ⊆ m.v i := fun _ hi =>
    mem_orb.mpr (Perm.mem_support_cycleOf_iff.mp hi).1
  have hl := (card_le_card h).trans hd
  exact ⟨⟨r,by omega⟩,he⟩

namespace Route
variable (p : m.Route H l)
def Small (D : ℕ) := ∀ j, (p.u j).card ≤ D
def foot := ({p.a,p.b} : Finset m.D) ∪ univ.biUnion p.u

lemma foot_bound (h : p.Small D) : p.foot.card ≤ 2 + l*D := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add card_le_two
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := univ) (fun i _ => h i)
lemma conflict (q : m.Route H l) (h : ¬p.away q) :
    (∃ i, q.e i ∈ p.foot) ∨ q.b ∈ p.foot := by
  by_contra! ne
  apply h
  have ha : q.a ∉ p.foot := ne.1 0
  have hb := ne.2
  have hac : p.a ∈ p.foot := by simp [foot]
  have hbc : p.b ∈ p.foot := by simp [foot]
  refine ⟨fun e => ha (e ▸ hac),fun e => hb (e ▸ hac),
    fun e => ha (e ▸ hbc),fun e => hb (e ▸ hbc),?_⟩
  intro i j e
  exact ne.1 j.succ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,by rw [e];exact m.vo _⟩))
end Route
end Map

open Map
variable {k l D : ℕ} {a : Data k} {H : Finset (Finset a.m.D)}

abbrev Form (k l D : ℕ) :=
  Bool × (Fin (l+1) → Fin k) × (Fin (l+1) → Fin 3) × (Fin l → Fin (D+2)) ×
    (Fin l → Tag k → Fin (D+1))

namespace Data
variable (g : a.Good) (c : a.m.D → ℕ)
def digit (g : a.Good) (d : a.m.D) : Fin 3 :=
  ⟨a.d (a.m.E d)+1-a.d d,by have := g.lip d;rw [g.eqR];omega⟩
def form (g : a.Good) (c : a.m.D → ℕ) (p : a.m.Route H l) (h : p.Small D) :
    Form k l D :=
  (decide (c p.a < c p.b), fun j => a.l (p.e j), fun j => digit g (p.e j),
    fun j => (a.m.turn (p.mid j) (h j)).choose,
    fun j t => ⟨((p.left j).filter (fun d => a.t d = t)).card,
      Nat.lt_succ_of_le ((card_filter_le ..).trans ((card_le_card (p.lh j)).trans (h j)))⟩)

lemma dstep {x y : a.m.D} (h : a.d x = a.d y) (he : digit g x = digit g y) :
    a.d (a.m.E x) = a.d (a.m.E y) := by
  have eq := congrArg Fin.val he
  unfold digit at eq
  simp only [g.eqR] at eq ⊢
  have h1 := g.lip' x
  have h2 := g.lip' y
  omega
variable {p q : a.m.Route H l} {hp : p.Small D} {hq : q.Small D}
lemma form_height (h : form g c p hp = form g c q hq) (hd : a.d p.a = a.d q.a)
    (i : Fin (l+1)) : a.d (p.e i) = a.d (q.e i) := by
  induction i using Fin.induction with
  | zero => exact hd
  | succ i ih =>
    have he : digit g (p.e i.castSucc) = digit g (q.e i.castSucc) :=
      congrArg (fun z => z.2.2.1 i.castSucc) h
    exact (g.eqv (p.mid i)).trans ((dstep g ih he).trans (g.eqv (q.mid i).symm))

lemma form_turn (h : form g c p hp = form g c q hq) (i : Fin (l+1))
    (he : p.e i = q.e i) : p.a = q.a := by
  induction i using Fin.induction with
  | zero => exact he
  | succ i ih =>
    have eq : (a.m.turn (p.mid i) (hp i)).choose =
        (a.m.turn (q.mid i) (hq i)).choose := congrArg (fun z => z.2.2.2.1 i) h
    have h1 := (a.m.turn (p.mid i) (hp i)).choose_spec
    have h2 := (a.m.turn (q.mid i) (hq i)).choose_spec
    rw [eq,he,h2] at h1
    exact ih (a.m.E.injective h1.symm)

lemma form_sector (h : form g c p hp = form g c q hq) (i : Fin l) :
    ∑ d ∈ p.left i, a.A d = ∑ d ∈ q.left i, a.A d := by
  have he (t : Tag k) : ((p.left i).filter (fun d => a.t d = t)).card =
      ((q.left i).filter (fun d => a.t d = t)).card :=
    congrArg (fun z => (z.2.2.2.2 i t).val) h
  have id (S : Finset a.m.D) :
      ∑ d ∈ S, a.A d = ∑ t : Tag k, ((S.filter (fun d => a.t d = t)).card : ℝ) * angles a.L t := by
    rw [← sum_fiberwise S a.t]
    apply sum_congr rfl
    intro t _
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro d hd
    exact congrArg (angles a.L) (show a.t d = t from (mem_filter.mp hd).2)
  rw [id,id]
  simp_rw [he]
end Data

variable {I : Type} [Fintype I] {p : I → a.m.Route H l} {c : a.m.D → ℕ}

lemma form_order (g : a.Good) (h : ∀ i, (p i).Small D)
    (hc : ∀ i, c (p i).a ≠ c (p i).b)
    (he : ∀ i j, Data.form g c (p i) (h i) = Data.form g c (p j) (h j)) :
    Ordered p c := by
  by_cases e : ∃ i, c (p i).a < c (p i).b
  · obtain ⟨i,hi⟩ := e
    refine ⟨fun x => -(x : ℤ),?_⟩
    intro j
    have t : decide (c (p i).a < c (p i).b) = decide (c (p j).a < c (p j).b) :=
      congrArg Prod.fst (he i j)
    have h' : c (p j).a < c (p j).b := of_decide_eq_true (t.symm.trans (decide_eq_true hi))
    simp only [mass]; omega
  refine ⟨fun x => (x : ℤ),?_⟩
  intro i
  have h' := hc i
  have h'' : ¬ c (p i).a < c (p i).b := fun k => e ⟨i,k⟩
  simp only [mass];omega

def cost (l D : ℕ) := (l+2)*(2+l*D)
lemma form_conflicts (g : a.Good) (h : ∀ i, (p i).Small D)
    (hi : Function.Injective (fun i => (p i).a))
    (he : ∀ i j, Data.form g c (p i) (h i) = Data.form g c (p j) (h j)) (i : I) :
    (univ.filter (fun j => ¬(p i).away (p j))).card ≤ cost l D := by
  let F := (p i).foot
  have inj (t : Fin (l+1)) : Function.Injective (fun j => (p j).e t) :=
    fun u v e => hi (Data.form_turn _ _ (he u v) t e)
  let S (t : Fin (l+1)) := univ.filter (fun j => (p j).e t ∈ F)
  let T := univ.filter (fun j => (p j).b ∈ F)
  have sub : univ.filter (fun j => ¬(p i).away (p j)) ⊆ univ.biUnion S ∪ T := by
    intro j hj
    rcases (p i).conflict (p j) (mem_filter.mp hj).2 with ⟨t,ht⟩|ht
    · exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have k (t : Fin (l+1)) : (S t).card ≤ 2+l*D :=
    (card_le_card_of_injOn _ (t := F) (s := S t)
      (fun _ hj => (mem_filter.mp hj).2) (inj t).injOn).trans ((p i).foot_bound (h i))
  have kb : Function.Injective (fun j => (p j).b) := a.m.E.injective.comp (inj (Fin.last l))
  have kt : T.card ≤ 2+l*D :=
    (card_le_card_of_injOn _ (t := F) (s := T)
      (fun _ hj => (mem_filter.mp hj).2) kb.injOn).trans ((p i).foot_bound (h i))
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  apply (Nat.add_le_add (card_biUnion_le.trans (sum_le_sum (fun t _ => k t))) kt).trans
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cost]
  exact le_of_eq (by ring)

variable {n : ℕ}
lemma Long.Min.same_form {w : Long k n} (hw : w.Min)
    {B : Finset (Finset w.a.m.D)} (r : I → w.a.m.Route B l)
    (u : w.a.m.D → ℕ) (hu : ∀ i j, u i = u j → w.a.m.v i = w.a.m.v j)
    (ne : ∀ i, u (r i).a ≠ u (r i).b) (h : ∀ i, (r i).Small D)
    (hi : Function.Injective (fun i => (r i).a))
    (he : ∀ i j, Data.form w.ok.good u (r i) (h i) = Data.form w.ok.good u (r j) (h j)) :
    Fintype.card I ≤ (3 * (B.card + (w.a.m.jumps B u).card + 2)) * cost l D := by
  have hc := form_conflicts w.ok.good h hi he
  obtain ⟨T,ht,hT⟩ := packing (fun i j => (r i).away (r j)) (fun _ _ h => h.symm)
    _ hc (fun i h => h.1 rfl)
  let b := fun i : T => r i.val
  have hs : Sep b := fun i j e => ht _ i.property _ j.property (fun h => e (Subtype.ext h))
  have ho := form_order (p := b) w.ok.good (fun i => h i.val) (fun i => ne i.val)
    (fun i j => he i.val j.val)
  have cnt : Fintype.card T ≤ 3 * (B.card + (w.a.m.jumps B u).card + 2) := by
    apply hw.parallel hs u hu ho
    · intro i j s
      exact congrArg (fun f => f.2.1 s) (he i.val j.val)
    · intro i j e s
      exact Data.form_height _ _ (he i.val j.val) (w.ok.good.eqv (hu _ _ e)) s
    exact fun i j => Data.form_sector _ _ (he i.val j.val)
  rw [Fintype.card_coe] at cnt
  exact hT.trans (Nat.mul_le_mul_right _ cnt)

def Map.bad (m : Map) (B : Finset (Finset m.D)) (u : m.D → ℕ) (l D : ℕ) :=
  univ.filter (fun i => ∃ r : m.Route B l, r.a = i ∧ r.Small D ∧ u r.a ≠ u r.b)

def fee (k l D : ℕ) := 3 * cost l D * Fintype.card (Form k l D)

theorem Long.Min.bad_bound {w : Long k n} (hw : w.Min)
    (B : Finset (Finset w.a.m.D)) (u : w.a.m.D → ℕ)
    (hu : ∀ i j, u i = u j → w.a.m.v i = w.a.m.v j) (l D : ℕ) :
    (w.a.m.bad B u l D).card ≤ fee k l D * (B.card + (w.a.m.jumps B u).card + 2) := by
  let J := w.a.m.bad B u l D
  choose r hr hs hn using (fun i : J => (mem_filter.mp i.property).2)
  let f := fun i : J => Data.form w.ok.good u (r i) (hs i)
  have cnt (v : Form k l D) (_ : v ∈ univ) :
      (univ.filter (fun i => f i = v)).card ≤
      (3 * (B.card + (w.a.m.jumps B u).card + 2)) * cost l D := by
    let S := univ.filter (fun i => f i = v)
    let q := fun i : S => r i.val
    have hq : Function.Injective (fun i => (q i).a) := by
      intro x y ex
      change (r x.val).a = (r y.val).a at ex
      rw [hr,hr] at ex
      exact Subtype.ext (Subtype.ext ex)
    have he (i : S) : f i.val = v := (mem_filter.mp i.property).2
    have res := hw.same_form q u hu (fun i => hn i.val) (fun i => hs i.val) hq
      (fun i j => (he i).trans (he j).symm)
    rwa [Fintype.card_coe] at res
  have hcard := card_le_mul_card_image_of_maps_to (s := univ) (f := f)
    (t := univ) (fun i _ => mem_univ _) _ cnt
  rw [card_univ,card_univ,Fintype.card_coe] at hcard
  exact hcard.trans (le_of_eq (by unfold fee;ring))

end
end Mesh

/-! ## Erasing repetitions in a walk -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {m} {D r l : ℕ} {B : Finset (Finset m.D)} {x y : m.D}

def Low (m : Map) (B : Finset (Finset m.D)) (D : ℕ) (x : m.D) :=
  m.v x ∉ B ∧ m.deg x ≤ D
def Chain (m : Map) (B : Finset (Finset m.D)) (D : ℕ) (x y : m.D) (l : ℕ) (f : ℕ → m.D) :=
  f 0=x ∧ m.E (f l)=y ∧ ∀ i < l, m.v (f (i+1)) = m.v (m.E (f i)) ∧ m.Low B D (f (i+1))
def Walk (m : Map) (B : Finset (Finset m.D)) (D : ℕ) (x y : m.D) (l : ℕ) :=
  ∃ f, m.Chain B D x y l f

lemma Walk.one (he : m.E x=y) : m.Walk B D x y 0 :=
  ⟨fun _ => x,rfl,he,fun i h => (Nat.not_lt_zero i h).elim⟩
lemma Walk.append {a : m.D} (h : m.Walk B D x a l)
    (e : m.v y = m.v a) (hy : m.Low B D y) : m.Walk B D x (m.E y) (l+1) := by
  obtain ⟨f,hx,ha,hf⟩ := h
  let g := fun i => if i ≤ l then f i else y
  refine ⟨g,by simp [g,hx],by simp [g],?_⟩
  intro i hi
  by_cases k : i = l
  · subst i;simp [g,ha,e,hy]
  have h' : i+1 ≤ l := by omega
  simp only [g,if_pos h',if_pos (show i ≤ l by omega)]
  exact hf i (by omega)

lemma Chain.shorten {f : ℕ → m.D} (h : m.Chain B D x y l f)
    {i j : ℕ} (lt : i < j) (hj : j < l) (eq : m.v (f (i+1)) = m.v (f (j+1))) :
    ∃ n < l, m.Walk B D x y n := by
  let g := fun k => if k ≤ i then f k else f (k+(j-i))
  refine ⟨l-(j-i),by omega,g,by simp [g,h.1],?_,?_⟩
  · rw [show g (l-(j-i)) = f l from ?_, h.2.1]
    simp [g,show ¬ l-(j-i) ≤ i by omega,show l-(j-i)+(j-i)=l by omega]
  intro k hk
  rcases lt_trichotomy k i with a|a|a
  · simp only [g,if_pos a.le,if_pos (show k+1 ≤ i by omega)]
    exact h.2.2 _ (by omega)
  · subst k
    simp only [g,if_pos le_rfl,if_neg (show ¬ i + 1 ≤ i by omega),show i+1+(j-i)=j+1 by omega]
    exact ⟨eq.symm.trans (h.2.2 i (by omega)).1,(h.2.2 _ hj).2⟩
  simp only [g,if_neg a.not_ge,if_neg (show ¬ k+1 ≤ i by omega),
    show k+1+(j-i)=k+(j-i)+1 by omega]
  exact h.2.2 _ (by omega)

lemma Walk.bad (hw : m.Walk B D x y l) (hx : m.v x ∈ B) (hy : m.v y ∈ B)
    {u : m.D → ℕ} (h : u x ≠ u y) :
    ∃ t ≤ l, x ∈ m.bad B u t D := by
  have ex : ∃ n, m.Walk B D x y n := ⟨l,hw⟩
  let n := Nat.find ex
  obtain ⟨f,hf⟩ : m.Walk B D x y n := Nat.find_spec ex
  have inj (i j : ℕ) (hi : i < n) (hj : j < n)
      (e : m.v (f (i+1)) = m.v (f (j+1))) : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · obtain ⟨s,hs,ht⟩ := hf.shorten h hj e
      exact (hs.not_ge (Nat.find_min' ex ht)).elim
    · exact h
    obtain ⟨s,hs,ht⟩ := hf.shorten h hi e.symm
    exact (hs.not_ge (Nat.find_min' ex ht)).elim
  have no (i : ℕ) (hi : i < n) : f (i+1) ≠ m.E (f i) := by
    intro e
    have he : m.E (f (i+1)) = f i := by rw [e,m.e2]
    by_cases k : i+1 = n
    · have ht : f i = y := he.symm.trans (by rw [k,hf.2.1])
      cases i with
      | zero => exact h (congrArg u (hf.1.symm.trans ht))
      | succ i => exact (hf.2.2 i (by omega)).2.1 (by rw [ht]; exact hy)
    have ht := hf.2.2 (i+1) (by omega)
    have hq := ht.1.trans (congrArg _ he)
    cases i with
    | zero => exact ht.2.1 (by rw [hq,hf.1];exact hx)
    | succ i =>
      have hh := inj _ _ (by omega) (by omega) hq
      omega
  let p : m.Route B n :=
    ⟨fun t => f t.val,by simpa [hf.1],by simpa [hf.2.1],
      fun j => (hf.2.2 _ j.isLt).1,fun j => (hf.2.2 _ j.isLt).2.1,
      fun i j e => Fin.ext (inj _ _ i.isLt j.isLt e),fun i => no i i.isLt,
      fun e => h (congrArg u (hf.1.symm.trans (e.trans hf.2.1)))⟩
  have ha : p.a=x := hf.1
  have hb : p.b=y := hf.2.1
  exact ⟨n,Nat.find_min' ex hw,mem_filter.mpr ⟨mem_univ _,p,ha,fun j =>
    (hf.2.2 _ j.isLt).2.2,by rw [ha,hb];exact h⟩⟩

end Map

end
end Mesh

/-! ## Local conflicts between endpoint labels -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
def stepD (x y : m.D) : Prop :=
  y=x ∨ y=m.E x ∨ y=m.V x ∨ y=m.V.symm x

inductive Close (x : m.D) : ℕ → m.D → Prop
  | refl : Close x 0 x
  | move {s y z} : Close x s y → m.stepD y z → Close x (s+1) z

variable {m} {x y z : m.D} {s t : ℕ}
lemma stepD.symm (h : m.stepD x y) : m.stepD y x := by
  rcases h with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact .inr (.inl (m.e2 _).symm)
  · exact .inr (.inr (.inr (Equiv.symm_apply_apply _ _).symm))
  exact .inr (.inr (.inl (Equiv.apply_symm_apply _ _).symm))

namespace Close
lemma more (h : m.Close x s y) : m.Close x (s+1) y := .move h (.inl rfl)
lemma mono (h : m.Close x s y) (k : s ≤ t) : m.Close x t y := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih.more
lemma self (x : m.D) (s) : m.Close x s x := Close.refl.mono (Nat.zero_le _)
lemma one (h : m.stepD x y) : m.Close x 1 y := .move .refl h
lemma cross (x : m.D) : m.Close x 1 (m.E x) := one (.inr (.inl rfl))
lemma spin (x : m.D) : m.Close x 1 (m.V x) := one (.inr (.inr (.inl rfl)))
lemma back (x : m.D) : m.Close x 1 (m.V.symm x) := one (.inr (.inr (.inr rfl)))
lemma trans (h : m.Close x s y) (g : m.Close y t z) : m.Close x (s+t) z := by
  induction g with
  | refl => exact h
  | move _ k ih => exact .move ih k
lemma symm (h : m.Close x s y) : m.Close y s x := by
  induction h with
  | refl => exact .refl
  | move _ k ih => simpa [Nat.add_comm 1] using (one k.symm).trans ih
lemma turn (x : m.D) : m.Close x 2 (m.R x) := by
  have h := (cross x).trans (back (m.E x))
  rwa [m.vsR,m.e2] at h
end Close

def hood (m : Map) (s : ℕ) (S : Finset m.D) :=
  univ.filter (fun t => ∃ u ∈ S, m.Close u s t)
variable {S T : Finset m.D}
lemma hood_iff : x ∈ m.hood s S ↔ ∃ u ∈ S, m.Close x s u := by
  simp only [hood,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨u,h,g⟩ => ⟨_,h,g.symm⟩,fun ⟨u,h,g⟩ => ⟨_,h,g.symm⟩⟩
lemma subhood (m : Map) (s : ℕ) (S : Finset m.D) : S ⊆ m.hood s S :=
  fun d h => hood_iff.mpr ⟨d,h,.self ..⟩
lemma hood_mono (k : s ≤ t) (h : S ⊆ T) : m.hood s S ⊆ m.hood t T := by
  intro x hx
  obtain ⟨u,hu,he⟩ := hood_iff.mp hx
  exact hood_iff.mpr ⟨u,h hu,he.mono k⟩
lemma hood_card (m : Map) (s : ℕ) (S : Finset m.D) :
    (m.hood s S).card ≤ 4^s*S.card := by
  induction s with
  | zero =>
    simp only [pow_zero,one_mul]
    apply card_le_card
    intro i hi
    obtain ⟨u,hu,h⟩ := hood_iff.mp hi
    cases h;exact hu
  | succ s ih =>
    let A := m.hood s S
    have sub : m.hood (s+1) S ⊆ A ∪ A.image m.E ∪ (A.image m.V ∪ A.image m.V.symm) := by
      intro i hi
      obtain ⟨u,hu,h⟩ := (mem_filter.mp hi).2
      cases h with
      | @move _ y _ e k =>
        have he : y ∈ A := hood_iff.mpr ⟨u,hu,e.symm⟩
        simp only [mem_union]
        rcases k with rfl|rfl|rfl|rfl
        · exact .inl (.inl he)
        · exact .inl (.inr (mem_image_of_mem _ he))
        · exact .inr (.inl (mem_image_of_mem _ he))
        exact .inr (.inr (mem_image_of_mem _ he))
    refine ((card_le_card sub).trans (card_union_le ..)).trans ?_
    apply (Nat.add_le_add (card_union_le ..) (card_union_le ..)).trans
    rw [card_image_of_injective _ m.E.injective,card_image_of_injective _ m.V.injective,
      card_image_of_injective _ m.V.symm.injective,pow_succ',mul_assoc]
    change A.card ≤ _ at ih
    omega

variable {B : Finset (Finset m.D)} {D r : ℕ} {u : m.D → ℕ}

def fine (m : Map) (B : Finset (Finset m.D)) (u : m.D → ℕ) (r D : ℕ) (y : m.D) :=
  (m.v y ∈ B ∨ m.deg y ≤ D) ∧ y ∉ m.jumps B u ∧ ∀ t ≤ r, y ∉ m.bad B u t D

lemma fine.jump {y : m.D} (h : m.fine B u r D y) (e : m.v y ∈ B) :
    u (m.V.symm y) = u y :=
  by_contra fun hn => h.2.1 (mem_filter.mpr ⟨mem_univ _,e,hn⟩)

lemma Close.hub (h : m.Close x s y) (hx : m.v x ∈ B) (hy : m.v y ∈ B)
    (hs : s ≤ r) (hf : ∀ d, m.Close x r d → m.fine B u r D d) : u y = u x := by
  let T := fun d => m.v d ∈ B ∧ m.Close x r d ∧ u d = u x
  let P := fun t d => T d ∨
    (m.Low B D d ∧ ∃ i j l, T i ∧ m.v d = m.v j ∧ m.Walk B D i j l ∧ l < t)
  have go (y) (s) (h : m.Close x s y) (hs : s ≤ r) : P s y := by
    induction h with
    | refl => exact Or.inl ⟨hx,.self ..,rfl⟩
    | @move s b a k e ih =>
      have ka := k.move e
      have ha := hf a (ka.mono hs)
      have hb := hf b (k.mono (by omega))
      have step (h0 : m.v a = m.v b) (h1 : m.v b ∈ B → u a = u b) : P (s+1) a := by
        rcases ih (by omega) with t|⟨ht,i,j,l,hi,hj,hl,le⟩
        · exact Or.inl ⟨by rw [h0];exact t.1,ka.mono hs,(h1 t.1).trans t.2.2⟩
        have low : m.Low B D a := by unfold Low deg;rw [h0];exact ht
        exact Or.inr ⟨low,i,j,l,hi,h0.trans hj,hl,by omega⟩
      rcases e with e|e|e|e
      · exact step (congrArg _ e) (fun _ => congrArg _ e)
      · have he : ∃ i l, T i ∧ m.Walk B D i a l ∧ l < s+1 := by
          subst a
          rcases ih (by omega) with t|⟨ht,i,j,l,hi,hj,hl,le⟩
          · exact ⟨b,0,t,.one rfl,by omega⟩
          exact ⟨i,l+1,hi,hl.append hj ht,by omega⟩
        obtain ⟨i,l,hi,hl,le⟩ := he
        by_cases H : m.v a ∈ B
        · refine Or.inl ⟨H,ka.mono hs,?_⟩
          by_contra ne
          have hne : u i ≠ u a := by rw [hi.2.2];exact Ne.symm ne
          obtain ⟨t,ht,hbad⟩ := hl.bad hi.1 H hne
          exact (hf i hi.2.1).2.2 t (by omega) hbad
        exact Or.inr ⟨⟨H,ha.1.resolve_left H⟩,i,a,l,hi,rfl,hl,le⟩
      · have hv : m.v a = m.v b := by rw [e,m.vV]
        apply step hv
        intro he
        have hu := ha.jump (hv.symm ▸ he)
        rw [e,Equiv.symm_apply_apply] at hu
        exact (congrArg u e).trans hu.symm
      · exact step (by rw [e];exact orb_p' _ _) (fun h => (congrArg u e).trans (hb.jump h))
  exact ((go y s h hs).resolve_right (fun e => e.1.1 hy)).2.2

def atHub (m : Map) (B : Finset (Finset m.D)) := univ.filter (fun x => m.v x ∈ B)
def tail (m : Map) (B : Finset (Finset m.D)) (D : ℕ) :=
  univ.filter (fun x => m.v x ∉ B ∧ D < m.deg x)
def clash (m : Map) (B : Finset (Finset m.D)) (u : m.D → ℕ) (r : ℕ) :=
  univ.filter (fun x => ∃ i ∈ m.atHub B, ∃ j ∈ m.atHub B,
    m.Close x r i ∧ m.Close x r j ∧ u i ≠ u j)

lemma clash_sub (m : Map) (B : Finset (Finset m.D)) (u : m.D → ℕ) (r D : ℕ) :
    m.clash B u r ⊆ m.hood (r+(r+r)) (m.tail B D ∪ m.jumps B u ∪
      (range (r+r+1)).biUnion (fun t => m.bad B u t D)) := by
  intro x hx
  obtain ⟨i,hi,j,hj,xi,xj,ne⟩ := (mem_filter.mp hx).2
  by_contra hn
  apply ne
  refine ((xi.symm.trans xj).hub (mem_filter.mp hi).2 (mem_filter.mp hj).2
    (le_refl _) (D := D) ?_).symm
  intro d hd
  have out (he : d ∈ m.tail B D ∪ m.jumps B u ∪
      (range (r+r+1)).biUnion (fun t => m.bad B u t D)) : False :=
    hn (hood_iff.mpr ⟨d,he,xi.trans hd⟩)
  refine ⟨?_,fun e => out (mem_union_left _ (mem_union_right _ e)),?_⟩
  · by_contra! h
    exact out (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  intro t ht he
  exact out (mem_union_right _ (mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),he⟩))

end Map

def feeSum (k r D : ℕ) := 1 + ∑ t ∈ range (r+r+1), fee k t D

theorem Long.Min.clash_bound {k n : ℕ} {w : Long k n} (hw : w.Min)
    (B : Finset (Finset w.a.m.D)) (u : w.a.m.D → ℕ)
    (hu : ∀ i j, u i = u j → w.a.m.v i = w.a.m.v j) (r D : ℕ) :
    (w.a.m.clash B u r).card ≤
      4^(r+(r+r)) * ((w.a.m.tail B D).card +
        feeSum k r D * (B.card + (w.a.m.jumps B u).card + 2)) := by
  let m := w.a.m
  let S := m.tail B D
  let J := m.jumps B u
  let R := range (r+r+1)
  let P := fun t => m.bad B u t D
  let K := B.card + J.card + 2
  have h1 : (R.biUnion P).card ≤ (∑ t ∈ R, fee k t D) * K := by
    rw [sum_mul]
    exact card_biUnion_le.trans (sum_le_sum fun t _ => hw.bad_bound B u hu t D)
  apply ((card_le_card (m.clash_sub B u r D)).trans (m.hood_card ..)).trans
  apply Nat.mul_le_mul_left
  apply ((card_union_le _ _).trans (Nat.add_le_add (card_union_le ..) h1)).trans
  change S.card + J.card + _ ≤ S.card + (1 + ∑ t ∈ R, fee k t D) * K
  rw [add_mul,one_mul]
  have : J.card ≤ K := by unfold K;omega
  omega

end
end Mesh

/-! ## A connecting tree with few edges in a specified neighborhood -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
/-- Distance counting only crossings of a chosen set of paid edges. -/
inductive Travel (W : Finset m.D) : m.D → m.D → ℕ → Prop
  | same {i j} (e : m.v i = m.v j) {n} : Travel W i j n
  | edge (i) : Travel W i (m.E i) (if i ∈ W then 1 else 0)
  | cat {i j l n k} (p : Travel W i j n) (q : Travel W j l k) : Travel W i l (n+k)
  | up {i j n k} (p : Travel W i j n) (le : n ≤ k) : Travel W i j k

variable {m} {i j t : m.D} {r : ℕ} {W K : Finset m.D}
lemma Travel.rev (h : m.Travel W i j r) (hw : m.Paired W) : m.Travel W j i r := by
  induction h with
  | same e => exact .same e.symm
  | edge d =>
    have h := Travel.edge (m := m) (W := W) (m.E d)
    simpa only [m.e2,m.ep hw] using h
  | cat p q ih ik => rw [add_comm]; exact .cat ik ih
  | up p h ih => exact .up ih h

lemma Close.walk (h : m.Close i r j) (W : Finset m.D) : m.Travel W i j r := by
  induction h with
  | refl => exact .same rfl
  | @move s y z e k ih =>
    refine .cat ih ?_
    rcases k with rfl|rfl|rfl|rfl
    · exact .same rfl
    · exact .up (.edge _) (by split <;> omega)
    · exact .same (m.vV _).symm
    exact .same (orb_p' _ _).symm

lemma zone_end (_h : m.Paired K) (i : m.D)
    (hi : ∀ t ∈ m.v i, t ∈ K → t=i) : m.Z K i = m.Z K (m.E i) := by
  have hs (t) (ht : t ∈ m.v i ∧ m.Z K t = m.Z K i) :
      m.V t ∈ m.v i ∧ m.Z K (m.V t) = m.Z K i := by
    have hm := mem_orb.mpr ((mem_orb.mp ht.1).apply_right)
    refine ⟨hm,?_⟩
    by_cases hw : m.V t ∈ K
    · rw [hi _ hm hw]
    have hz := m.zE hw
    change m.Z K (m.E (m.E (m.R.symm t))) = _ at hz
    rw [m.e2,m.rs,m.zR,m.zR] at hz
    exact hz.symm.trans ht.2
  have he : m.v i = m.v (m.V.symm i) := (orb_p' ..).symm
  have ht := (same_ind (orb_eq.mp he) ⟨m.vo i,rfl⟩ hs).2
  rw [m.vsR,m.zR] at ht
  exact ht.symm

def seen (m : Map) (i : m.D) (K : Finset m.D) := insert (m.v i) (m.touch K)

structure Tree (m : Map) (i : m.D) (K : Finset m.D) : Prop where
  pair : m.Paired K
  conn : ∀ x y, m.Z K x = m.Z K y
  count : K.card + 2 = 2 * (m.seen i K).card

def pay (W K : Finset m.D) := (K ∩ W).card

lemma tree0 (hc : m.Conn) (i : m.D) : m.Tree i ∅ := by
  refine ⟨m.pair0,?_,by simp [seen,touch]⟩
  intro x y
  simp only [Z,compl_empty]
  exact m.zconn hc _ _

lemma seen_mono {T : Finset m.D} (i) (h : K ⊆ T) : m.seen i K ⊆ m.seen i T :=
  insert_subset_insert _ (image_mono _ h)

lemma Tree.attach (h : m.Tree i K) (hj : m.v j ∈ m.seen i K)
    (he : m.v (m.E j) ∉ m.seen i K) : m.Tree i (m.add K j) := by
  have notmem : j ∉ K := fun hj => he (mem_insert_of_mem (m.touch_mem (h.pair _ hj)))
  have diff : m.v j ≠ m.v (m.E j) := fun e => he (e ▸ hj)
  let T := m.add K j
  have hk : m.Z T j = m.Z T (m.E j) := by
    have hx : ∀ t ∈ m.v (m.E j), t ∈ T → t=m.E j := by
      intro t ht he'
      have eq := m.vv.mp ht
      rcases (m.add_mem ..).mp he' with rfl|rfl|ht'
      · exact (diff eq).elim
      · rfl
      exact (he (mem_insert_of_mem (eq ▸ m.touch_mem ht'))).elim
    have hz := zone_end (m.add_pair h.pair j) _ hx
    rw [m.e2] at hz
    exact hz.symm
  refine ⟨m.add_pair h.pair j,?_,?_⟩
  · have hfix : m.Fixed Kᶜ (m.Z T) := by
      rw [m.zone_fixed_iff]
      refine ⟨m.zR _,?_⟩
      intro t ht
      by_cases he : t ∈ T
      · rcases (m.add_mem ..).mp he with rfl|rfl|ht'
        · exact hk.symm
        · rw [m.e2];exact hk
        exact (ht ht').elim
      exact m.zE he
    exact fun x y => m.zconst hfix (h.conn x y)
  have eq : m.seen i (m.add K j) = insert (m.v (m.E j)) (m.seen i K) := by
    have hw : m.v j = m.v i ∨ m.v j ∈ m.touch K := mem_insert.mp hj
    ext v
    simp only [seen,touch,add,image_insert,mem_insert] at hw ⊢
    grind
  rw [eq,card_insert_of_notMem he, m.add_card h.pair notmem]
  have := h.count
  omega

lemma Tree.cost (_h : m.Tree i K) (hw : m.Paired W) (j : m.D) :
    pay W (m.add K j) ≤ pay W K + 2 * (if j ∈ W then 1 else 0) := by
  unfold pay
  by_cases hj : j ∈ W
  · rw [if_pos hj]
    have sub : m.add K j ∩ W ⊆ insert j (insert (m.E j) (K ∩ W)) := by
      intro t ht
      obtain ⟨a,b⟩ := mem_inter.mp ht
      rw [add_mem] at a
      simp only [mem_insert,mem_inter];tauto
    have := card_le_card sub
    have := card_insert_le j (insert (m.E j) (K ∩ W))
    have := card_insert_le (m.E j) (K ∩ W)
    omega
  rw [if_neg hj,mul_zero,add_zero]
  apply card_le_card
  intro t ht
  obtain ⟨a,b⟩ := mem_inter.mp ht
  rcases (m.add_mem ..).mp a with rfl|rfl|a
  · exact (hj b).elim
  · exact (hj ((m.ep hw _).mp b)).elim
  exact mem_inter.mpr ⟨a,b⟩

lemma Travel.extend {x y : m.D} (hw : m.Paired W) (h : m.Travel W x y r)
    (hk : m.Tree i K) (hx : m.v x ∈ m.seen i K) :
    ∃ L, K ⊆ L ∧ m.Tree i L ∧ m.v y ∈ m.seen i L ∧ pay W L ≤ pay W K + 2*r := by
  induction h generalizing K with
  | same e => exact ⟨K,Subset.rfl,hk,e ▸ hx,by omega⟩
  | edge d =>
    by_cases he : m.v (m.E d) ∈ m.seen i K
    · exact ⟨K,Subset.rfl,hk,he,by omega⟩
    have ht : m.E d ∈ m.add K d := (m.add_mem ..).mpr (.inr (.inl rfl))
    exact ⟨_,m.add_sub K d,hk.attach hx he,mem_insert_of_mem (m.touch_mem ht),hk.cost hw d⟩
  | cat p q ih ik =>
    obtain ⟨L,hs,hL,hj,hb⟩ := ih hk hx
    obtain ⟨U,ht,hU,hy,hd⟩ := ik hL hj
    exact ⟨U,hs.trans ht,hU,hy,by omega⟩
  | up p e ih =>
    obtain ⟨L,hs,hL,hj,hb⟩ := ih hk hx
    exact ⟨L,hs,hL,hj,by omega⟩

variable {T : Finset (Finset m.D)}
def NearSet (m : Map) (W : Finset m.D) (T : Finset (Finset m.D)) (r : ℕ) :=
  ∀ i ∈ W, ∃ t, m.v t ∈ T ∧ m.Travel W i t r

lemma bridge (hc : m.Conn) (hw : m.Paired W) (h : m.NearSet W T r)
    (hx : m.v j ∈ T) (hy : m.v j ∉ m.seen i K) :
    ∃ x y, m.v x ∈ m.seen i K ∧ m.v y ∈ T ∧ m.v y ∉ m.seen i K ∧
      m.Travel W x y (r+1+r) := by
  by_contra! hn
  let P := fun d => ∃ x, m.v x ∈ m.seen i K ∧ m.Travel W x d r
  have hs {a b} (ha : P a) (e : m.v a = m.v b) : P b := by
    obtain ⟨x,hx,hg⟩ := ha
    exact ⟨x,hx,hg.cat (Travel.same (n := 0) e)⟩
  have he (a) (ha : P a) : P (m.E a) := by
    by_cases e : a ∈ W
    · obtain ⟨b,hb,kb⟩ := h _ (hw _ e)
      by_cases ht : m.v b ∈ m.seen i K
      · exact ⟨b,ht,kb.rev hw⟩
      obtain ⟨x,hx,ht'⟩ := ha
      have k : m.Travel W a (m.E a) 1 := (Travel.edge a).up (by split <;> omega)
      exact (hn x b hx hb ht ((ht'.cat k).cat kb)).elim
    obtain ⟨x,hx,hh⟩ := ha
    have k := Travel.edge (m := m) (W := W) a
    rw [if_neg e] at k
    exact ⟨x,hx,hh.cat k⟩
  have hr (a) (ha : P a) : P (m.R a) := hs (he a ha) (m.vE a)
  obtain ⟨a,ha,k⟩ := hc P hr he i j ⟨i,mem_insert_self ..,.same rfl⟩
  exact hn a j ha hx hy (k.up (by omega))

lemma cover_step {K : Finset m.D} (hc : m.Conn) (hw : m.Paired W)
    (h : m.NearSet W T r) (hT : T ⊆ m.vs) (hk : m.Tree i K) :
    ∃ L, m.Tree i L ∧ T ⊆ m.seen i L ∧
      pay W L ≤ pay W K + (T \ m.seen i K).card * (2 * (r+1+r)) := by
  by_cases hs : T ⊆ m.seen i K
  · exact ⟨K,hk,hs,by omega⟩
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hs
  obtain ⟨a,_,rfl⟩ := mem_image.mp (hT hv)
  obtain ⟨x,y,hx,hy,hy',e⟩ := bridge hc hw h hv hv'
  obtain ⟨M,sub,hm,hM,hte⟩ := e.extend hw hk hx
  have hm' : (T \ m.seen i M).card < (T \ m.seen i K).card := by
    apply card_lt_card
    refine ⟨sdiff_subset_sdiff (Subset.rfl) (seen_mono _ sub),fun hw => ?_⟩
    exact (mem_sdiff.mp (hw (mem_sdiff.mpr ⟨hy,hy'⟩))).2 hM
  obtain ⟨L,hL,hl,hb⟩ := cover_step hc hw h hT hm
  have hi := Nat.mul_le_mul_right (2*(r+1+r)) hm'
  rw [Nat.succ_mul] at hi
  exact ⟨L,hL,hl,by omega⟩
termination_by (T \ m.seen i K).card

lemma cover (hc : m.Conn) (hw : m.Paired W)
    (h : m.NearSet W T r) (hT : T ⊆ m.vs) (i : m.D) :
    ∃ L, m.Tree i L ∧ T ⊆ m.seen i L ∧ pay W L ≤ T.card * (2*(r+1+r)) := by
  obtain ⟨L,hL,ht,he⟩ := cover_step hc hw h hT (tree0 hc i)
  refine ⟨L,hL,ht,he.trans ?_⟩
  rw [pay,empty_inter,card_empty,zero_add]
  exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

def nearH (m : Map) (H : Finset (Finset m.D)) (r : ℕ) :=
  m.hood r (m.atHub H) ∪ (m.hood r (m.atHub H)).image m.E
lemma nearH_pair (m : Map) (H : Finset (Finset m.D)) (r : ℕ) : m.Paired (m.nearH H r) := by
  intro d hd
  rcases mem_union.mp hd with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [m.e2]
  exact mem_union_left _ hx
lemma nearH_cover {H : Finset (Finset m.D)} (h : H ⊆ T) (r : ℕ) :
    m.NearSet (m.nearH H r) T (r+1) := by
  intro d hd
  have hh : ∃ y ∈ m.atHub H, m.Close d (r+1) y := by
    rcases mem_union.mp hd with hr|he
    · exact hood_iff.mp (hood_mono (Nat.le_succ r) Subset.rfl hr)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨x,hx,h⟩ := hood_iff.mp hu
    exact ⟨x,hx,by simpa [Nat.add_comm 1] using (Close.cross u).symm.trans h⟩
  obtain ⟨y,hy,hj⟩ := hh
  exact ⟨y,h (mem_filter.mp hy).2,hj.walk _⟩

end Map

end
end Mesh

/-! ## An acyclicity criterion for the residual cuts -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {m} {A K : Finset m.D} {r : m.D}

/-- A nonempty extension of a tree by a dual-nonseparating cut has a
leaf outside the tree. -/
lemma Tree.leaf (h : m.Tree r K) (hp : m.Plane) (ha : m.Paired A)
    (hc : ∀ i j, m.Z A i = m.Z A j) (hs : K ⊂ A) :
    ∃ d ∈ A, m.v d ∉ m.seen r K ∧ ∀ i ∈ m.v d, i ∈ A → i=d := by
  let S := m.seen r K
  let J := m.touch A \ S
  let U := A \ K
  have pair : m.Paired U := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨ha _ h1,mt (m.ep h.pair _).mp h2⟩
  obtain ⟨w,hw,hn⟩ := SetLike.exists_of_lt hs
  have ne : U.Nonempty := ⟨w,mem_sdiff.mpr ⟨hw,hn⟩⟩
  have neA : A.Nonempty := ⟨w,hw⟩
  have ub : U.card ≤ 2 * J.card := by
    have hh := m.no_cycle hp ha neA hc
    have sz : (m.touch A).card ≤ J.card + S.card := by
      unfold J;rw [card_sdiff_add_card];exact card_le_card subset_union_left
    have hh' : U.card + K.card = A.card := card_sdiff_add_card_eq_card hs.1
    have hk : K.card+2 = 2*S.card := h.count
    omega
  have huc := m.no_cycle hp pair ne (fun i j => m.sub_zone sdiff_subset (hc i j))
  let W := U.filter (fun i => m.v i ∈ J)
  have few : W.card < 2 * J.card := by
    by_cases e : U ⊆ W
    case neg => exact lt_of_lt_of_le (card_lt_card ⟨filter_subset _ _,e⟩) ub
    have sub : m.touch U ⊆ J := by
      apply image_subset_iff.mpr
      intro d hd
      exact (mem_filter.mp (e hd)).2
    have ht := card_le_card sub
    have hu : W.card ≤ U.card := card_filter_le ..
    omega
  have sum : ∑ v ∈ J, (W.filter (fun d => m.v d = v)).card = W.card := by
    simpa using sum_fiberwise_of_maps_to (s := W) (t := J) (g := m.v)
      (fun i hi => (mem_filter.mp hi).2) (fun _ => (1:ℕ))
  obtain ⟨v,hv,hf⟩ : ∃ v ∈ J, (W.filter (fun d => m.v d = v)).card ≤ 1 := by
    by_contra! hn
    have h0 := sum_le_sum (s := J) (fun v hv => show 2 ≤ (W.filter (fun d => m.v d = v)).card by
      have := hn v hv;omega)
    rw [sum_const,smul_eq_mul,sum] at h0
    omega
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  have good (i) (hi : i ∈ A) (he : m.v i = m.v d) : i ∈ W.filter (fun i => m.v i = m.v d) := by
    have hx : i ∉ K := by
      intro hk
      apply hn
      rw [← he]
      exact mem_insert_of_mem (m.touch_mem hk)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hx⟩,by rwa [he]⟩,he⟩
  exact ⟨d,hd,hn,fun i hi h => card_le_one.mp hf i (good i h (m.vv.mp hi)) d (good d hd rfl)⟩

end Map

end
end Mesh

/-! ## Integrating compatible increments on faces -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv

namespace Map
variable (m : Map)
variable {G : Type} [AddCommGroup G]
def fits (a f : m.D → G) := ∀ i, f (m.R i) = f i + a i
def curl (a b : m.D → G) (i : m.D) := ∑ j ∈ m.v i, (b j + a (m.E j))

lemma face_origin (a : m.D → G) (ha : ∀ i, a i + a (m.R i) + a (m.R (m.R i)) = 0)
    [Nonempty m.D] : ∃ f, m.fits a f := by
  let b := fun i => if h : (orb m.R i).Nonempty then h.choose else i
  have hb (i) : b (m.R i) = b i := by
    have e : (orb m.R i).Nonempty := ⟨i,own ..⟩
    simp only [b,orb_p,dif_pos e]
  have hmem (i) : b i ∈ ({i,m.R i,m.R (m.R i)} : Finset m.D) := by
    rw [← m.face_set]
    have e : (orb m.R i).Nonempty := ⟨i,own ..⟩
    unfold b
    rw [dif_pos e]
    exact e.choose_spec
  let f := fun i => if b i = i then 0 else if b i = m.R i then -a i else a (m.R (m.R i))
  refine ⟨f,?_⟩
  intro i
  simp only [f,hb,m.r3]
  have hh := hmem i
  simp only [mem_insert,mem_singleton] at hh
  have w := m.rn i
  have t := m.rn (m.R i)
  have e := m.rn2 i
  rcases hh with hh|hh|hh
  · simp [hh,w.symm,e.symm]
  · simp [hh,w]
  simp only [hh,e,t,if_true,if_false]
  linear_combination (norm := abel) -ha i

def errors (K : Finset m.D) (b f : m.D → G) :=
  K ∪ univ.filter (fun i => f (m.E i) ≠ f i + b i)
variable {m} {r : m.D} {K : Finset m.D} {a b f : m.D → G}
lemma not_error {i} : i ∉ m.errors K b f ↔ i ∉ K ∧ f (m.E i) = f i + b i := by
  simp [errors]

lemma paired_errors (h : m.Paired K) (hb : ∀ i, b i + b (m.E i) = 0) (g : m.D → G) :
    m.Paired (m.errors K b g) := by
  intro i hi
  by_contra hn
  obtain ⟨hk,he⟩ := not_error.mp hn
  rw [m.e2] at he
  exact (not_error.mpr ⟨mt (h i) hk,by rw [he,add_assoc,add_comm (b (m.E i)),hb,add_zero]⟩ hi)

lemma cycle_sum (m : Map) (d : m.D) (f : m.D → G) :
    ∑ i ∈ m.v d, f (m.V.symm i) = ∑ i ∈ m.v d, f i := by
  apply sum_bij' (fun x _ => m.V.symm x) (fun x _ => m.V x)
  · intro i hi;exact m.vv.mpr ((orb_p' m.V i).trans (m.vv.mp hi))
  · intro i hi;exact m.vv.mpr ((m.vV i).trans (m.vv.mp hi))
  · exact fun _ _ => Equiv.apply_symm_apply ..
  · exact fun _ _ => Equiv.symm_apply_apply ..
  exact fun _ _ => rfl

lemma conn_min_errors (ht : m.Tree r K) (hf : m.fits a f)
    (hmin : ∀ g, m.fits a g → (m.errors K b f).card ≤ (m.errors K b g).card) :
    ∀ x y, m.Z (m.errors K b f) x = m.Z (m.errors K b f) y := by
  let A := m.errors K b f
  suffices h : ∀ i ∉ K, m.Z A (m.E i) = m.Z A i from
    fun x y => m.zconst ((m.zone_fixed_iff).mpr ⟨m.zR A,h⟩) (ht.conn x y)
  intro i hi
  by_contra ho
  let d := f i + b i - f (m.E i)
  let u := fun t => if m.Z A t = m.Z A (m.E i) then d else 0
  let g := fun t => f t + u t
  have hg : m.fits a g := by
    intro t
    simp only [g,u,m.zR,hf t]
    abel
  have fix : i ∉ m.errors K b g := by
    apply not_error.mpr
    refine ⟨hi,?_⟩
    simp only [g,u,if_neg (Ne.symm ho),add_zero]
    unfold d; rw [if_pos trivial,add_comm,sub_add_cancel]
  have sub : m.errors K b g ⊂ A := by
    constructor
    · intro t ht
      by_contra hn
      have k := m.zE hn
      have e := not_error.mp hn
      refine (not_error.mpr ⟨e.1,?_⟩) ht
      unfold g
      have ue : u (m.E t) = u t := by unfold u; rw [k]
      rw [ue,e.2];abel
    intro hs
    exact fix (hs (by by_contra q;exact ho (m.zE q)))
  exact (card_lt_card sub).not_ge (hmin _ hg)

lemma Tree.develop [Nonempty m.D] (ht : m.Tree r K) (hp : m.Plane)
    (a b : m.D → G) (ha : ∀ i, a i + a (m.R i) + a (m.R (m.R i)) = 0)
    (hb : ∀ i, b i + b (m.E i) = 0) (hv : ∀ i, m.v i ∉ m.seen r K → m.curl a b i = 0) :
    ∃ f, m.fits a f ∧ ∀ i ∉ K, f (m.E i) = f i + b i := by
  obtain ⟨g,hg⟩ := m.face_origin a ha
  have ex : ∃ n, ∃ f, m.fits a f ∧ (m.errors K b f).card = n := ⟨_,g,hg,rfl⟩
  obtain ⟨f,hf,hmin⟩ := Nat.find_spec ex
  have hc := conn_min_errors (b := b) ht hf (fun u hu => hmin.le.trans
    (Nat.find_min' ex ⟨u,hu,rfl⟩))
  let A := m.errors K b f
  have sub : K ⊆ A := subset_union_left
  by_cases he : A ⊆ K
  · exact ⟨f,hf,fun i hi => (not_error.mp (mt (@he i) hi)).2⟩
  obtain ⟨d,hd,hz,hw⟩ := ht.leaf hp (paired_errors ht.pair hb f) hc ⟨sub,he⟩
  let u := fun i => f (m.V.symm i) - f i - (b i + a (m.E i))
  have hs : ∑ i ∈ m.v d, u i = 0 := by
    unfold u
    have e := hv d hz
    unfold curl at e
    rw [sum_sub_distrib,sum_sub_distrib,m.cycle_sum,sub_self,e,sub_self]
  have hw' (i : m.D) (hi : i ∈ m.v d) (hne : i ≠ d) : u i = 0 := by
    have hk := (not_error.mp (fun h => hne (hw i hi h))).2
    unfold u
    rw [m.vsR,hf _,hk]
    abel
  rw [sum_eq_single_of_mem d (m.vo d) hw'] at hs
  unfold u at hs
  rw [m.vsR,hf _] at hs
  have hk : d ∉ K := fun hk => hz (mem_insert_of_mem (m.touch_mem hk))
  exact (not_error.mpr ⟨hk,by linear_combination (norm := abel) hs⟩ hd).elim

end Map

end
end Mesh

/-! ## Transport of directions -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Real
def cis (x : ℝ) : ℂ := Circle.exp x
lemma cis_eq (x : ℝ) : cis x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [cis,Circle.coe_exp,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := Circle.norm_coe _
lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,Circle.exp_add,Circle.coe_mul];rfl
lemma cis_pi : cis π = -1 := by simp [cis_eq]
lemma cis_zero : cis 0 = 1 := by simp [cis_eq]
lemma cis_pi_neg (x) : cis (π-x) = -cis (-x) := by
  rw [sub_eq_add_neg,cis_add,cis_pi,neg_one_mul]
lemma cis_cancel (t : ℝ) : cis t * cis (-t) = 1 := by rw [← cis_add,add_neg_cancel,cis_zero]

def dir (t : Real.Angle) : ℂ := t.toCircle
lemma dir_add (x : Real.Angle) (t : ℝ) : dir (x + (t:Real.Angle)) = dir x * cis t := by
  rw [dir,Real.Angle.toCircle_add,Real.Angle.toCircle_coe,Circle.coe_mul];rfl
lemma pi2 : (π:Real.Angle) + (π:Real.Angle) = 0 := by
  rw [← Real.Angle.coe_add,← two_mul,Real.Angle.coe_two_pi]

namespace Map
variable {m : Map} {x : m.D} {K : Finset m.D}

theorem Tree.directions [Nonempty m.D] (ht : m.Tree x K) (hp : m.Plane)
    (θ : m.D → ℝ) (tri : ∀ i, θ i + θ (m.R i) + θ (m.R (m.R i)) = π)
    (star : ∀ i, m.v i ∉ m.seen x K → ∑ j ∈ m.v i, θ j = 2*π) :
    ∃ u : m.D → ℂ, (∀ i, ‖u i‖ = 1) ∧
      (∀ i, u (m.R i) = u i * (-cis (-θ (m.R i)))) ∧
      (∀ i ∉ K, u (m.E i) = -u i) := by
  let a := fun i => ((π-θ (m.R i) : ℝ) : Real.Angle)
  let b := fun _ : m.D => (π : Real.Angle)
  have ha (i) : a i + a (m.R i) + a (m.R (m.R i)) = 0 := by
    unfold a
    rw [← Real.Angle.coe_add,← Real.Angle.coe_add,m.r3,
      show (π-θ (m.R i)) + (π-θ (m.R (m.R i))) + (π-θ i) = 2*π by linarith only [tri i],
      Real.Angle.coe_two_pi]
  have hv (i) (h : m.v i ∉ m.seen x K) : m.curl a b i = 0 := by
    have e (j) : b j + a (m.E j) = -Real.Angle.coeHom (θ (m.V.symm j)) := by
      unfold a b
      rw [Real.Angle.coe_sub,m.vsR,← add_sub_assoc,pi2,zero_sub];rfl
    unfold curl
    simp_rw [e]
    rw [sum_neg_distrib, ← map_sum,m.cycle_sum,star _ h]
    exact neg_eq_zero.mpr Real.Angle.coe_two_pi
  obtain ⟨f,hf,he⟩ := ht.develop hp a b ha (fun _ => pi2) hv
  refine ⟨fun i => dir (f i),fun _ => Circle.norm_coe _,?_,?_⟩
  · intro i
    simp only [hf i,a,dir_add,cis_pi_neg]
  intro i hi
  simp only [he _ hi,b,dir_add,cis_pi,mul_neg_one]

end Map

end
end Mesh

/-! ## Simultaneous development of signed length assignments -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Real
variable {k : ℕ}
abbrev ListL (k : ℕ) := Fin k → ℝ
structure Palette (k : ℕ) where
  θ : Tag k → ℝ
  S : Finset (Tag k)
  inv : ∀ t, rotT t ∈ S ↔ t ∈ S

namespace Palette
variable (P : Palette k)
def u (t : Tag k) := -cis (-P.θ (rotT t))
def v (t : Tag k) := -cis (P.θ t)
def err (z : ListL k) (t : Tag k) :=
  (z t.1 : ℂ) + (z t.2.1 : ℂ) * P.u t + (z t.2.2 : ℂ) * P.v t
def Fits (z : ListL k) := ∀ t ∈ P.S, P.err z t = 0

lemma un (t) : ‖P.u t‖ = 1 := by rw [u,norm_neg,cis_norm]
lemma vn (t) : ‖P.v t‖ = 1 := by rw [v,norm_neg,cis_norm]
lemma uv (t) (h : P.θ t + P.θ (rotT t) + P.θ (rotT (rotT t)) = π) :
    P.u t * P.u (rotT t) = P.v t := by
  rw [u,u,v,neg_mul_neg,← cis_add,
    show -P.θ (rotT t) + -P.θ (rotT (rotT t)) = P.θ t - π by linarith,
    sub_eq_add_neg,cis_add]
  have h' := cis_cancel π
  rw [cis_pi,neg_one_mul] at h'
  rw [neg_eq_iff_eq_neg.mp h',mul_neg_one]
end Palette

lemma rot3 (t : Tag k) : rotT (rotT (rotT t)) = t := rfl

namespace Data
variable (a : Data k) (P : Palette k)

def Flat : Prop := ∀ i,
  P.θ (a.t i) + P.θ (a.t (a.m.R i)) + P.θ (a.t (a.m.R (a.m.R i))) = π
def actual (i : a.m.D) := a.t i ∈ P.S
def seam (q : a.m.D → Prop) := univ.filter (fun i => ¬(q i ↔ q (a.m.E i)))
def singular := a.m.vs.filter (fun v => (∑ d ∈ v, P.θ (a.t d)) ≠ 2*π)
def terminal (q : a.m.D → Prop) := a.singular P ∪ a.m.touch (a.seam q)

lemma acR (i) : a.actual P (a.m.R i) ↔ a.actual P i := by
  unfold actual;rw [a.tR,P.inv]

variable {a P}
lemma Flat.turn (h : a.Flat P) (i) : P.u (a.t i) * P.u (a.t (a.m.R i)) = P.v (a.t i) := by
  rw [tR]
  apply P.uv
  simpa only [tR] using h i
lemma terminal_sub (a : Data k) (P : Palette k) (q) : a.terminal P q ⊆ a.m.vs :=
  union_subset (filter_subset ..) (a.m.touch_sub _)
variable {q : a.m.D → Prop}
lemma visible {i} (h : a.m.v i ∉ a.terminal P q) : q i ↔ q (a.m.E i) := by
  by_contra hn
  exact h (mem_union_right _ (a.m.touch_mem (mem_filter.mpr ⟨mem_univ _,hn⟩)))
lemma regular {i} (h : a.m.v i ∉ a.terminal P q) :
    ∑ j ∈ a.m.v i, P.θ (a.t j) = 2*π := by
  by_contra ne
  exact h (mem_union_left _ (mem_filter.mpr ⟨a.m.vs_mem i,ne⟩))
variable {X : Type} (a : Data k) (P : Palette k) (Z : X → ListL k)

structure Frame (q : a.m.D → Prop) (K : Finset a.m.D) where
  u : a.m.D → ℂ
  x : a.m.D → X → ℂ
  norm : ∀ i, ‖u i‖ = 1
  rot : ∀ i, u (a.m.R i) = u i * P.u (a.t i)
  opp : ∀ i ∉ K, u (a.m.E i) = -u i
  edge : ∀ i, q i → ∀ t, x (a.m.R i) t = x i t + (Z t (a.l i) : ℂ) * u i
  pair : ∀ i ∉ K, q i → q (a.m.E i) → x (a.m.E i) = x (a.m.R i)

variable {a P Z} {q : a.m.D → Prop} {r : a.m.D} {K : Finset a.m.D}
theorem frame (h : a.Good) (hp : a.m.Plane) (ht : a.m.Tree r K)
    (qR : ∀ i, q (a.m.R i) ↔ q i) (qS : ∀ i, q i → a.actual P i)
    (fl : a.Flat P) (supp : a.terminal P q ⊆ a.m.seen r K) (hf : ∀ t, P.Fits (Z t)) :
    Nonempty (a.Frame P Z q K) := by
  have : Nonempty a.m.D := ⟨r⟩
  obtain ⟨u,hu,hr,he⟩ := ht.directions hp (fun i => P.θ (a.t i)) fl
    (fun _ hi => regular (fun e => hi (supp e)))
  have rot (i) : u (a.m.R i) = u i * P.u (a.t i) := by
    simpa only [Palette.u,a.tR] using hr i
  let d := fun (i : a.m.D) (t : X) =>
    if q i then (Z t (a.l i) : ℂ) * u i else 0
  have hd (i) : d i + d (a.m.R i) + d (a.m.R (a.m.R i)) = 0 := by
    funext t
    by_cases hi : q i
    · have h1 := hf t (a.t i) (qS i hi)
      change (Z t (a.l i) : ℂ) + (Z t (a.l (a.m.R i)) : ℂ) * P.u (a.t i) +
        (Z t (a.l (a.m.R (a.m.R i))) : ℂ) * P.v (a.t i) = 0 at h1
      simp only [Pi.add_apply,d,qR,hi,if_true,Pi.zero_apply,rot,
        mul_assoc (u i),fl.turn]
      linear_combination u i * h1
    simp only [Pi.add_apply,d,qR,hi,if_false,Pi.zero_apply,add_zero]
  let b := fun i => if i ∉ K ∧ q i ∧ q (a.m.E i) then d i else 0
  have hb (i) : b i + b (a.m.E i) = 0 := by
    unfold b
    simp only [a.m.e2,a.m.ep ht.pair]
    by_cases hi : i ∉ K ∧ q i ∧ q (a.m.E i)
    · rw [if_pos hi,if_pos ⟨hi.1,hi.2.2,hi.2.1⟩]
      funext t
      simp [d,hi.2.1,hi.2.2,h.eqE,he i hi.1]
    rw [if_neg hi,if_neg (by tauto),add_zero]
  have hv (i) (hi : a.m.v i ∉ a.m.seen r K) : a.m.curl d b i = 0 := by
    apply sum_eq_zero
    intro j hj
    have hn : a.m.v j ∉ a.m.seen r K := by rw [a.m.vv.mp hj];exact hi
    have hK : j ∉ K := fun e => hn (mem_insert_of_mem (a.m.touch_mem e))
    have v := visible (fun e => hn (supp e))
    have hh := hb j
    have eq : b (a.m.E j) = d (a.m.E j) := by
      by_cases he : q (a.m.E j)
      · exact if_pos ⟨mt (a.m.ep ht.pair _).mp hK,he,by rw [a.m.e2];exact v.mpr he⟩
      funext t
      simp [b,d,he]
    rwa [eq] at hh
  obtain ⟨x,hx,hy⟩ := ht.develop hp d b hd hb hv
  refine ⟨⟨u,x,hu,rot,he,?_,?_⟩⟩
  · intro i hi t
    rw [hx i, Pi.add_apply]
    simp [d,hi]
  intro i hk hi hi'
  rw [hy i hk,hx i]
  unfold b
  rw [if_pos ⟨hk,hi,hi'⟩]

end Data

end
end Mesh

/-! ## Limits along a fixed free ultrafilter and diagonal choices -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

abbrev U : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
lemma late : U ≤ atTop := Ultrafilter.of_le _
lemma after (n : ℕ) : ∀ᶠ m in U, n ≤ m := (eventually_ge_atTop _).filter_mono late
lemma eitherU (p : ℕ → Prop) : (∀ᶠ n in U, p n) ∨ ∀ᶠ n in U, ¬p n :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => Classical.em _)

lemma finiteU {ι : Type} [Finite ι] (f : ℕ → ι) : ∃ i, ∀ᶠ n in U, f n = i := by
  by_contra! h
  obtain ⟨n,hn⟩ := (eventually_all.mpr h).exists
  exact hn (f n) rfl

lemma limitU {α : Type} [TopologicalSpace α] [Nonempty α] {S : Set α} (c : IsCompact S)
    {f : ℕ → α} (b : ∀ᶠ n in U, f n ∈ S) : Tendsto f U (𝓝 (U.limUnder f)) := by
  apply tendsto_nhds_limUnder
  have e : (↑(Ultrafilter.map f (Ultrafilter.of atTop)) : Filter α) ≤ 𝓟 S := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact b
  obtain ⟨z,_,hz⟩ := c.ultrafilter_le_nhds _ e
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

lemma bLim {α : Type} [NormedAddCommGroup α] [ProperSpace α]
    {f : ℕ → α} {C : ℝ} (b : ∀ᶠ n in U, ‖f n‖ ≤ C) : Tendsto f U (𝓝 (U.limUnder f)) :=
  limitU (f := f) (isCompact_closedBall 0 C) (by simpa [Metric.mem_closedBall] using b)

lemma slow (p : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ n in U, p j n) :
    ∃ j : ℕ → ℕ, Tendsto j U atTop ∧ ∀ᶠ n in U, p (j n) n := by
  let S (n : ℕ) := insert 0 ((range (n+1)).filter fun i => p i n)
  have hn (n) : (S n).Nonempty := ⟨0,mem_insert_self ..⟩
  let j (n : ℕ) := (S n).max' (hn n)
  have t : Tendsto j U atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [h i,after i] with n hi hni
    exact le_max' (S n) i (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_range.mpr (by omega),hi⟩))
  refine ⟨j,t,?_⟩
  filter_upwards [t.eventually (eventually_ge_atTop 1)] with n hi
  have e : j n ∈ S n := max'_mem _ _
  exact (mem_filter.mp ((mem_insert.mp e).resolve_left (by omega))).2

lemma diagonal {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ}
    (h : ∀ j, Tendsto (f j) U (𝓝 (g j))) (t : Tendsto g atTop (𝓝 c)) :
    ∃ j : ℕ → ℕ, Tendsto j U atTop ∧ Tendsto (fun n => f (j n) n) U (𝓝 c) := by
  obtain ⟨j,hj,he⟩ := slow (fun i n => dist (f i n) (g i) < 1/((i:ℝ)+1))
    (fun i => Metric.tendsto_nhds.mp (h i) _ (by positivity))
  refine ⟨j,hj,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have b : Tendsto (fun n => 1/((j n:ℝ)+1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  filter_upwards [he,b.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (t.comp hj) _ (half_pos hε)] with n hn h1 h2
  have h3 := add_lt_add (hn.trans h1) h2
  rw [add_halves] at h3
  exact lt_of_le_of_lt (dist_triangle _ (g (j n)) _) h3

end
end Mesh

/-! ## Uniform dart averages -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

variable {k : ℕ}

/- Uniform dart averages along a sequence of minimal marked maps. -/
structure Batch (k : ℕ) where
  w : ∀ n, Long k n
  min : ∀ n, (w n).Min

def Bd {α : Type} (f : α → ℝ) := ∃ C, ∀ x, |f x| ≤ C
namespace Bd
variable {α β : Type} {f g : α → ℝ}
lemma const (c : ℝ) : Bd (fun _ : α => c) := ⟨|c|,fun _ => le_rfl⟩
lemma comp (h : Bd f) (b : β → α) : Bd (fun x => f (b x)) :=
  h.imp fun _ h _ => h _
lemma fin [Finite β] (t : α → β) (F : β → ℝ) : Bd (fun x => F (t x)) := by
  obtain ⟨c,hc⟩ := (Set.finite_range fun a => |F a|).bddAbove
  exact ⟨c,fun x => hc (Set.mem_range_self _)⟩
lemma add (a : Bd f) (b : Bd g) : Bd (fun x => f x + g x) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨c+d,fun x => (abs_add_le ..).trans (add_le_add (hc x) (hd x))⟩
lemma mul (a : Bd f) (b : Bd g) : Bd (fun x => f x * g x) := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨d,hd⟩ := b
  exact ⟨c*d,fun x => by rw [abs_mul];gcongr;exacts [(abs_nonneg _).trans (hc x),hc x,hd x]⟩
lemma sub (a : Bd f) (b : Bd g) : Bd (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((const (-1)).mul b)
lemma mask (a : Bd f) (p : α → Prop) : Bd (fun x => if p x then f x else 0) := by
  obtain ⟨c,hc⟩ := a
  exact ⟨c, fun x => by dsimp;split;exact hc x;rw [abs_zero];exact (abs_nonneg _).trans (hc x)⟩
end Bd

namespace Batch
variable (s : Batch k)
abbrev a (n) := (s.w n).a
abbrev m (n) := (s.a n).m
abbrev Pt := Σ n : ℕ, (s.m n).D
def N (n : ℕ) : ℝ := (s.m n).size
lemma Npos (n) : 0 < s.N n := by
  unfold N
  exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (s.w n).ok.size
lemma grow : Tendsto s.N U atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ (tendsto_natCast_atTop_atTop.mono_left late)
  intro n
  unfold N
  exact_mod_cast (s.w n).ok.size.le

def avg (f : s.Pt → ℝ) (n) := (∑ i : (s.m n).D, f ⟨n,i⟩) / s.N n
def mean (f : s.Pt → ℝ) := U.limUnder (s.avg f)
lemma avgC (c : ℝ) (n) : s.avg (fun _ => c) n = c := by
  have h := s.Npos n
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  change s.N n * c / s.N n = c
  field_simp
variable {s} {f g : s.Pt → ℝ}
lemma avg_le {n} (h : ∀ i, f ⟨n,i⟩ ≤ g ⟨n,i⟩) : s.avg f n ≤ s.avg g n :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (s.Npos n).le
lemma limAvg (b : Bd f) : Tendsto (s.avg f) U (𝓝 (s.mean f)) := by
  obtain ⟨c,hc⟩ := b
  apply bLim (C := c)
  refine Eventually.of_forall fun n => ?_
  rw [Real.norm_eq_abs,abs_le,←s.avgC c n,←s.avgC (-s.avg (fun _ => c) n) n]
  rw [s.avgC c n]
  constructor
  · exact avg_le (fun i => (abs_le.mp (hc _)).1)
  rw [←s.avgC c n]
  exact avg_le (fun i => (abs_le.mp (hc _)).2)

lemma meanC (s : Batch k) (c : ℝ) : s.mean (fun _ => c) = c :=
  Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (s.avgC c n).symm))
lemma mean_le (a : Bd f) (b : Bd g) (h : ∀ᶠ n in U, ∀ i, f ⟨n,i⟩ ≤ g ⟨n,i⟩) :
    s.mean f ≤ s.mean g :=
  le_of_tendsto_of_tendsto (limAvg a) (limAvg b) (h.mono fun _ hn => avg_le hn)
lemma mean_add (a : Bd f) (b : Bd g) :
    s.mean (fun x => f x + g x) = s.mean f + s.mean g := by
  apply Tendsto.limUnder_eq
  unfold avg
  simpa only [avg,sum_add_distrib,add_div] using (limAvg a).add (limAvg b)
lemma mean_sub (a : Bd f) (b : Bd g) :
    s.mean (fun x => f x - g x) = s.mean f - s.mean g := by
  apply Tendsto.limUnder_eq
  unfold avg
  simpa only [avg,sum_sub_distrib,sub_div] using (limAvg a).sub (limAvg b)
lemma mean_mul (c : ℝ) (a : Bd f) :
    s.mean (fun x => c * f x) = c * s.mean f := by
  apply Tendsto.limUnder_eq
  unfold avg
  simpa only [avg,←mul_sum,mul_div_assoc] using (limAvg a).const_mul c

end Batch

end
end Mesh

/-! ## Negligible sets of darts -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

def bit (p : s.Pt → Prop) (x : s.Pt) : ℝ := if p x then 1 else 0
def Dset (p : s.Pt → Prop) (n : ℕ) := univ.filter (fun i : (s.m n).D => p ⟨n,i⟩)
def pr (p : s.Pt → Prop) := s.mean (s.bit p)
lemma bitB (p) : Bd (s.bit p) := (Bd.const 1).mask _
lemma bit0 (p x) : 0 ≤ s.bit p x := by unfold bit;split <;> norm_num
lemma prT : s.pr (fun _ => True) = 1 := by unfold pr bit;simp [meanC]
lemma prF : s.pr (fun _ => False) = 0 := by unfold pr bit;simp [meanC]
lemma pr0 (p) : 0 ≤ s.pr p := by
  rw [←s.meanC 0]
  exact mean_le (Bd.const _) (s.bitB _) (Eventually.of_forall fun _ _ => s.bit0 ..)
lemma pr1 (p) : s.pr p ≤ 1 := by
  rw [←s.meanC 1]
  apply mean_le (s.bitB _) (Bd.const _)
  exact Eventually.of_forall fun _ _ => by simp [bit];split <;> norm_num
lemma limPr (p) : Tendsto (fun n => ((s.Dset p n).card : ℝ) / s.N n) U (𝓝 (s.pr p)) := by
  apply (limAvg (s.bitB p)).congr'
  refine Eventually.of_forall fun n => ?_
  simp [avg,Dset,bit]
variable {s} {p q : s.Pt → Prop}
lemma pr_mono (h : ∀ᶠ n in U, ∀ i, p ⟨n,i⟩ → q ⟨n,i⟩) : s.pr p ≤ s.pr q := by
  apply mean_le (s.bitB _) (s.bitB _)
  filter_upwards [h] with n hn i
  specialize hn i
  unfold bit
  split_ifs <;> norm_num
  tauto
lemma pr_imp (h : ∀ x, p x → q x) : s.pr p ≤ s.pr q :=
  pr_mono (Eventually.of_forall fun _ _ => h _)
lemma pr_or (p q : s.Pt → Prop) :
    s.pr (fun x => p x ∨ q x) ≤ s.pr p + s.pr q := by
  unfold pr
  rw [←mean_add (s.bitB p) (s.bitB q)]
  apply mean_le (s.bitB _) ((s.bitB p).add (s.bitB q))
  refine Eventually.of_forall fun n i => ?_
  by_cases h : p ⟨n,i⟩ <;> by_cases l : q ⟨n,i⟩ <;> norm_num [bit,h,l]
lemma pr_cut (p q : s.Pt → Prop) :
    s.pr (fun x => p x ∧ q x) + s.pr (fun x => p x ∧ ¬q x) = s.pr p := by
  unfold pr
  rw [←mean_add (s.bitB _) (s.bitB _)]
  congr 1
  funext x
  by_cases h : q x <;> simp [bit,h]
lemma pr_occur (h : 0 < s.pr p) : ∀ᶠ n in U, ∃ i, p ⟨n,i⟩ := by
  filter_upwards [(s.limPr p).eventually (lt_mem_nhds h)] with n hn
  by_contra! he
  simp [Dset,he] at hn
lemma pr_zero (h : ∀ᶠ n in U, ∀ i, ¬p ⟨n,i⟩) : s.pr p = 0 := by
  refine le_antisymm ?_ (s.pr0 p)
  rw [←s.prF]
  exact pr_mono h

def ae (s : Batch k) : Filter s.Pt where
  sets := {p | s.pr (fun x => x ∉ p) = 0}
  univ_sets := by simpa using s.prF
  sets_of_superset := by
    intro a b ha he
    exact le_antisymm ((pr_imp (p := fun x => x ∉ b) (q := fun x => x ∉ a)
      (fun _ => mt (@he _))).trans (le_of_eq ha)) (s.pr0 _)
  inter_sets := by
    intro a b ha hb
    change s.pr (fun x => x ∉ a) = 0 at ha
    change s.pr (fun x => x ∉ b) = 0 at hb
    have he := pr_or (s := s) (fun x => x ∉ a) (fun x => x ∉ b)
    rw [ha,hb,zero_add] at he
    exact le_antisymm (le_trans (pr_imp (by simp;tauto)) he) (s.pr0 _)

lemma ae_iff : (∀ᶠ x in s.ae, p x) ↔ s.pr (fun x => ¬p x) = 0 := Iff.rfl
lemma null_iff : s.pr p = 0 ↔ ∀ᶠ x in s.ae, ¬p x := by rw [ae_iff]; simp
lemma ae_late (h : ∀ᶠ n in U, ∀ i, p ⟨n,i⟩) : ∀ᶠ x in s.ae, p x :=
  ae_iff.mpr (pr_zero (by simpa using h))
lemma pr_drop (h : ∀ᶠ x in s.ae, p x → q x) : s.pr p ≤ s.pr q := by
  have he : s.pr (fun x => p x ∧ ¬q x) = 0 :=
    null_iff.mpr (h.mono fun x hx h' => h'.2 (hx h'.1))
  have hf := pr_cut p q
  rw [he,add_zero] at hf
  exact hf ▸ (pr_imp (p := fun x => p x ∧ q x) fun _ => And.right)
lemma pr_eq (h : ∀ᶠ x in s.ae, p x ↔ q x) : s.pr p = s.pr q :=
  le_antisymm (pr_drop (h.mono fun _ h => h.mp)) (pr_drop (h.mono fun _ h => h.mpr))
lemma positive (h : 0 < s.pr p) (e : ∀ᶠ x in s.ae, q x) : ∃ x, p x ∧ q x := by
  by_contra! hn
  have ha : s.pr p = 0 := null_iff.mpr (e.mono fun x hx hp => hn x hp hx)
  exact h.ne' ha

variable {f g : s.Pt → ℝ}
lemma mean_nonpos (b : Bd f) (h : ∀ᶠ x in s.ae, f x ≤ 0) : s.mean f ≤ 0 := by
  obtain ⟨c,hc⟩ := b
  have h1 := mean_mul c (s.bitB (fun x => ¬ f x ≤ 0))
  change _ = c * s.pr _ at h1
  rw [ae_iff.mp h,mul_zero] at h1
  rw [←h1]
  apply mean_le ⟨c,hc⟩ ((Bd.const _).mul (s.bitB _))
  refine Eventually.of_forall fun n i => ?_
  by_cases e : f ⟨n,i⟩ ≤ 0
  · simp [bit,e]
  simpa [bit,e] using (abs_le.mp (hc ⟨n,i⟩)).2
lemma mean_mono (a : Bd f) (b : Bd g) (h : ∀ᶠ x in s.ae, f x ≤ g x) :
    s.mean f ≤ s.mean g := by
  rw [←sub_nonpos,←mean_sub a b]
  exact mean_nonpos (a.sub b) (h.mono fun _ hi => sub_nonpos.mpr hi)
lemma mean_eq (a : Bd f) (b : Bd g) (h : ∀ᶠ x in s.ae, f x = g x) :
    s.mean f = s.mean g :=
  le_antisymm (mean_mono a b (h.mono fun _ he => he.le)) (mean_mono b a (h.mono fun _ he => he.ge))
lemma mean_zero (a : Bd f) (h : ∀ᶠ x in s.ae, f x = 0) : s.mean f = 0 :=
  (mean_eq a (Bd.const 0) h).trans (s.meanC 0)
lemma mean_neg (a : Bd f) {b : ℝ} (hb : b < 0) (hp : 0 < s.pr p)
    (h : ∀ᶠ x in s.ae, f x ≤ 0 ∧ (p x → f x ≤ b)) : s.mean f < 0 := by
  refine lt_of_le_of_lt ?_ ((mean_mul b (s.bitB p)).trans_lt (mul_neg_of_neg_of_pos hb hp))
  apply mean_mono a ((Bd.const b).mul (s.bitB _))
  filter_upwards [h] with x hx
  by_cases he : p x
  · simpa [bit,he] using hx.2 he
  simpa [bit,he] using hx.1

end Batch

end
end Mesh

/-! ## Reindexing under the three permutations -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

abbrev Sh := ∀ n, Perm (s.m n).D
def move (j : s.Sh) (x : s.Pt) : s.Pt := ⟨x.1,j x.1 x.2⟩
def R := s.move fun n => (s.m n).R
def E := s.move fun n => (s.m n).E
def V := s.move fun n => (s.m n).V
def W := s.move fun n => (s.m n).V.symm
def tag (x : s.Pt) := (s.a x.1).t x.2
def lab (x : s.Pt) := (s.a x.1).l x.2
def deg (x : s.Pt) := (s.m x.1).deg x.2
def ang (n : ℕ) := angles (s.a n).L
lemma tagR (x) : s.tag (s.R x) = rotT (s.tag x) := (s.a _).tR _
lemma R3 (x) : s.R (s.R (s.R x)) = x := by
  obtain ⟨n,i⟩ := x
  simp [R,move]
  exact (s.m n).r3 i
lemma E2 (x) : s.E (s.E x) = x := by
  obtain ⟨n,i⟩ := x
  simp [E,move]
  exact (s.m n).e2 i
lemma labE (x) : s.lab (s.E x) = s.lab x := (s.w _).ok.good.eqE _
lemma WV (x) : s.W (s.V x) = x := by cases x;simp [V,W,move];exact Equiv.symm_apply_apply ..
lemma VW (x) : s.V (s.W x) = x := by cases x;simp [V,W,move];exact Equiv.apply_symm_apply ..
lemma VR (x) : s.V (s.R x) = s.E x := by cases x;simp [V,R,E,move];exact Map.Vr ..
lemma WE (x) : s.W (s.E x) = s.R x := by rw [←s.VR,s.WV]
lemma W_eq (x) : s.W x = s.R (s.E x) := by rw [←s.WE,s.E2]
lemma degV (x) : s.deg (s.V x) = s.deg x := by simp [deg,V,move,Map.deg,Map.vV]
lemma shift (j : s.Sh) (f : s.Pt → ℝ) : s.mean (fun x => f (s.move j x)) = s.mean f := by
  have h : s.avg (fun x => f (s.move j x)) = s.avg f := by
    funext n
    unfold avg
    congr 1
    exact Fintype.sum_equiv (j n) _ _ (fun i => rfl)
  rw [mean,h,mean]
lemma pshift (j : s.Sh) (p : s.Pt → Prop) : s.pr (fun x => p (s.move j x)) = s.pr p :=
  s.shift j (s.bit p)
lemma aeshift (j : s.Sh) : Tendsto (s.move j) s.ae s.ae := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro a ha
  change s.pr (fun x => s.move j x ∉ a) = 0
  rw [s.pshift j (fun x => x ∉ a)]
  exact ha
lemma aeR : Tendsto s.R s.ae s.ae := s.aeshift _
lemma aeE : Tendsto s.E s.ae s.ae := s.aeshift _
lemma aeV : Tendsto s.V s.ae s.ae := s.aeshift _
lemma aeW : Tendsto s.W s.ae s.ae := s.aeshift _

lemma meanR (f : s.Pt → ℝ) : s.mean (fun x => f (s.R x)) = s.mean f := s.shift _ _
lemma meanE (f : s.Pt → ℝ) : s.mean (fun x => f (s.E x)) = s.mean f := s.shift _ _
lemma meanV (f : s.Pt → ℝ) : s.mean (fun x => f (s.V x)) = s.mean f := s.shift _ _
lemma prR (p : s.Pt → Prop) : s.pr (fun x => p (s.R x)) = s.pr p := s.pshift _ _
lemma prE (p : s.Pt → Prop) : s.pr (fun x => p (s.E x)) = s.pr p := s.pshift _ _
lemma prV (p : s.Pt → Prop) : s.pr (fun x => p (s.V x)) = s.pr p := s.pshift _ _

end Batch

end
end Mesh

/-! ## Approximating a distribution by finitely many values -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

variable {α β : Type}
def Tight (p : s.Pt → Prop) (f : s.Pt → α) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : Finset α, s.pr (fun x => p x ∧ f x ∉ t) < ε
def Live (p : s.Pt → Prop) (f : s.Pt → α) (a : α) := 0 < s.pr (fun x => p x ∧ f x = a)
variable {s} {p q : s.Pt → Prop} {f : s.Pt → α} {g : s.Pt → β}
lemma Tight.fin [Finite α] (s : Batch k) (p) (f : s.Pt → α) : s.Tight p f := by
  let := Fintype.ofFinite α
  exact fun _ h => ⟨univ,by simpa [prF] using h⟩
lemma Tight.on (h : s.Tight p f) (e : ∀ᶠ x in s.ae, q x → p x) : s.Tight q f := by
  intro ε hε
  obtain ⟨t,ht⟩ := h ε hε
  refine ⟨t,lt_of_le_of_lt (pr_drop ?_) ht⟩
  filter_upwards [e] with x hx he
  exact ⟨hx he.1,he.2⟩

lemma Tight.lives (h : s.Tight p f) : ∀ᶠ x in s.ae, p x → s.Live p f (f x) := by
  apply ae_iff.mpr
  apply le_antisymm _ (s.pr0 _)
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨t,ht⟩ := h ε hε
  refine le_trans (pr_drop ?_) ht.le
  have he : ∀ᶠ x in s.ae, ∀ a ∈ t, p x → f x = a → s.Live p f a := by
    apply (Finset.eventually_all t).mpr
    intro a _
    by_cases e : s.Live p f a
    · exact Eventually.of_forall fun _ _ _ => e
    have h0 : s.pr (fun x => p x ∧ f x = a) = 0 := le_antisymm (not_lt.mp e) (s.pr0 _)
    filter_upwards [null_iff.mp h0] with x hx hp hf
    exact (hx ⟨hp,hf⟩).elim
  filter_upwards [he] with x hx hn
  obtain ⟨hp,hl⟩ := Classical.not_imp.mp hn
  exact ⟨hp,fun hm => hl (hx _ hm hp rfl)⟩

lemma Tight.transfer (h : s.Tight p f) {Q : α → Prop}
    (ht : ∀ a, s.Live p f a → Q a) : ∀ᶠ x in s.ae, p x → Q (f x) :=
  h.lives.mono fun _ hx hp => ht _ (hx hp)

lemma Tight.map (h : s.Tight p f) (b : α → β) : s.Tight p (fun x => b (f x)) := by
  intro ε hε
  obtain ⟨t,ht⟩ := h ε hε
  exact ⟨t.image b,lt_of_le_of_lt (pr_imp fun _ hh =>
    ⟨hh.1,fun hm => hh.2 (mem_image_of_mem b hm)⟩) ht⟩
lemma Tight.pair (h : s.Tight p f) (l : s.Tight p g) :
    s.Tight p (fun x => (f x,g x)) := by
  intro ε hε
  obtain ⟨t,ht⟩ := h _ (half_pos hε)
  obtain ⟨u,hu⟩ := l _ (half_pos hε)
  refine ⟨t ×ˢ u,lt_of_le_of_lt (le_trans (pr_imp ?_) (pr_or (fun x => p x ∧ f x ∉ t) (fun x => p x ∧ g x ∉ u))) ?_⟩
  · intro x hx
    simp only [mem_product] at hx
    tauto
  simpa using add_lt_add ht hu

lemma Tight.tails {g : s.Pt → ℕ} (h : s.Tight p g) {ε : ℝ} (e : 0 < ε) :
    ∃ n, s.pr (fun x => p x ∧ n < g x) < ε := by
  obtain ⟨t,ht⟩ := h ε e
  exact ⟨t.sup id,lt_of_le_of_lt (pr_imp fun x hx =>
    ⟨hx.1,fun hm => hx.2.not_ge (le_sup (f := id) hm)⟩) ht⟩
lemma Tight.unbounded {g : s.Pt → ℕ} (h : s.Tight p g)
    (a : ∀ n, ∀ᶠ x in s.ae, p x → g x ≤ n → q x) :
    ∀ᶠ x in s.ae, p x → q x := by
  apply ae_iff.mpr
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_) (s.pr0 _)
  obtain ⟨n,hn⟩ := h.tails he
  refine le_trans (pr_drop ?_) hn.le
  filter_upwards [a n] with x hx hx'
  exact ⟨(Classical.not_imp.mp hx').1,lt_of_not_ge (fun h => hx' (fun hp => hx hp h))⟩

lemma Live.occurs {a : α} (h : s.Live p f a) :
    ∀ᶠ n in U, ∃ i, p ⟨n,i⟩ ∧ f ⟨n,i⟩ = a := pr_occur h
lemma Live.pick {a : α} (h : s.Live p f a) (e : ∀ᶠ x in s.ae, p x → q x) :
    ∃ x, p x ∧ f x = a ∧ q x := by
  obtain ⟨x,hx,h'⟩ := positive h e
  exact ⟨x,hx.1,hx.2,h' hx.1⟩

end Batch

end
end Mesh

/-! ## Passing to the limit in bounded tests -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

variable {s} {p q : s.Pt → Prop} {α β : Type}
lemma Tight.repr {r : s.Pt → α} {g : s.Pt → β}
    (t : s.Tight p r) (b : α → β) (e : ∀ᶠ x in s.ae, p x → g x = b (r x)) :
    s.Tight p g := by
  intro ε hε
  obtain ⟨u,hu⟩ := t ε hε
  refine ⟨u.image b,lt_of_le_of_lt (pr_drop ?_) hu⟩
  filter_upwards [e] with x hx h
  exact ⟨h.1,fun hi => h.2 (mem_image.mpr ⟨_,hi,(hx h.1).symm⟩)⟩

lemma Tight.shift {f : s.Pt → α} (t : s.Tight p f) (j : s.Sh)
    (h : ∀ᶠ x in s.ae, q x → p (s.move j x)) :
    s.Tight q (fun x => f (s.move j x)) := by
  apply Tight.on _ h
  intro ε hε
  obtain ⟨u,hu⟩ := t ε hε
  exact ⟨u,lt_of_eq_of_lt (s.pshift j (fun x => p x ∧ f x ∉ u)) hu⟩

lemma Tight.concentration {F : ℕ → s.Pt → ℝ}
    (t : s.Tight p (fun x n => F n x)) (ht : ∀ᶠ x in s.ae, p x → Tendsto (fun n => F n x) U (𝓝 0))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in U, s.pr (fun x => p x ∧ δ < |F n x|) < ε := by
  let f := fun x n => F n x
  obtain ⟨u,hu⟩ := t ε hε
  have h : ∀ᶠ n in U, ∀ a ∈ u, s.Live p f a → |a n| < δ := by
    apply (Finset.eventually_all u).mpr
    intro a _
    by_cases ha : s.Live p f a
    · obtain ⟨x,_,rfl,hx⟩ := ha.pick ht
      have he := Metric.tendsto_nhds.mp hx δ hδ
      simp only [Real.dist_eq,sub_zero] at he
      exact he.mono fun n hn _ => hn
    exact Eventually.of_forall fun _ h' => (ha h').elim
  filter_upwards [h] with n hn
  refine lt_of_le_of_lt (pr_drop ?_) hu
  filter_upwards [t.lives] with x hx he
  exact ⟨he.1,fun hm => he.2.not_ge (hn _ hm (hx he.1)).le⟩

lemma dominated_zero {F : ℕ → s.Pt → ℝ} {C : ℝ} (hC : 0 < C)
    (b : ∀ n, Bd (F n)) (t : s.Tight p (fun x n => F n x))
    (ht : ∀ᶠ x in s.ae, p x → Tendsto (fun n => F n x) U (𝓝 0))
    (hb : ∀ᶠ n in U, ∀ᶠ x in s.ae, |F n x| ≤ C ∧ (¬p x → F n x = 0)) :
    Tendsto (fun n => s.mean (F n)) U (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  filter_upwards [t.concentration ht he (div_pos he hC),hb] with n hn h
  let q := fun x => p x ∧ ε/2 < |F n x|
  let g := fun x => ε/2 + C * s.bit q x
  have bg : Bd g := (Bd.const _).add ((Bd.const _).mul (s.bitB _))
  have hg : s.mean g < ε := by
    unfold g
    rw [mean_add (Bd.const _) ((Bd.const _).mul (s.bitB _)),mean_mul C (s.bitB _),meanC]
    have hh : C * s.pr q < ε/2 := (lt_div_iff₀' hC).mp hn
    change ε / 2 + C * s.pr q < ε
    linarith
  have hu : ∀ᶠ x in s.ae, |F n x| ≤ g x := by
    filter_upwards [h] with x hx
    unfold g bit
    split
    · linarith [hx.1]
    next h' =>
      by_cases he : p x
      · have := le_of_not_gt (fun h'' => h' ⟨he,h''⟩)
        linarith
      rw [hx.2 he,abs_zero]
      linarith
  rw [Real.dist_eq,sub_zero,abs_lt]
  refine ⟨?_,lt_of_le_of_lt (mean_mono (b n) bg (hu.mono fun _ hx => (abs_le.mp hx).2)) hg⟩
  have ht' := mean_mono ((Bd.const (-1)).mul bg) (b n) (hu.mono fun x hx => by
    simpa only [neg_one_mul] using (abs_le.mp hx).1)
  rw [mean_mul _ bg,neg_one_mul] at ht'
  exact lt_of_lt_of_le (neg_lt_neg hg) ht'

lemma dominated {F : ℕ → s.Pt → ℝ} {G : s.Pt → ℝ} {C : ℝ}
    (b : ∀ n, Bd (F n)) (b' : Bd G) (t : s.Tight p (fun x n => F n x - G x))
    (ht : ∀ᶠ x in s.ae, p x → Tendsto (fun n => F n x) U (𝓝 (G x)))
    (hb : ∀ᶠ n in U, ∀ᶠ x in s.ae, |F n x| ≤ C ∧ (¬p x → F n x = G x)) :
    Tendsto (fun n => s.mean (F n)) U (𝓝 (s.mean G)) := by
  obtain ⟨d,hd⟩ := b'
  have h1 := dominated_zero (C := |C|+|d|+1) (by positivity)
    (fun n => (b n).sub ⟨d,hd⟩) t
  have h2 := h1 (by
    filter_upwards [ht] with x hx hp
    simpa using (hx hp).sub_const (G x)) (by
    filter_upwards [hb] with n hn
    filter_upwards [hn] with x hx
    refine ⟨(abs_sub _ _).trans ?_,fun h => sub_eq_zero.mpr (hx.2 h)⟩
    linarith [le_abs_self C,le_abs_self d,hx.1,hd x])
  simp_rw [mean_sub (b _) ⟨d,hd⟩] at h2
  simpa using h2.add_const (s.mean G)

end Batch

end
end Mesh

/-! ## A uniform gap for nonflat limiting vertex sums -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
open Real
variable {k : ℕ}
abbrev Counts (k : ℕ) := Tag k → ℕ
abbrev Fields (k : ℕ) := Tag k → ℝ
def total (a : Counts k) (F : Fields k) := ∑ t, (a t : ℝ) * F t
lemma total_lim {F : ℕ → Fields k} {G : Fields k}
    (h : ∀ t, Tendsto (fun n => F n t) U (𝓝 (G t))) (a : Counts k) :
    Tendsto (fun n => total a (F n)) U (𝓝 (total a G)) :=
  tendsto_finsetSum _ fun i _ => (h i).const_mul _
lemma total_mono {a b : Counts k} (h : a ≤ b) {F : Fields k} (hf : ∀ i, 0 ≤ F i) :
    total a F ≤ total b F := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (hf _)

lemma gap {F : ℕ → Fields k} {G : Fields k} (hf : ∀ n t, 0 ≤ F n t)
    (h : ∀ t, Tendsto (fun n => F n t) U (𝓝 (G t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, ∀ a : Counts k, total a (F n) < 2*π →
      total a G ≤ 2*π ∧ (total a G ≠ 2*π → 1 ≤ C * (2*π-total a G)) := by
  choose B hB using fun t => exists_nat_gt (2*π / (G t / 2))
  let S := Finset.Iic B
  let r := fun a : Counts k => 1 / (2*π - total a G)
  obtain ⟨D,hD⟩ := (S.finite_toSet.image r).bddAbove
  refine ⟨|D|+1,by positivity,?_⟩
  have e : ∀ᶠ n in U, ∀ b ∈ S, total b (F n) < 2*π → total b G ≤ 2*π := by
    apply (Finset.eventually_all _).mpr
    intro b _
    by_cases hb : total b G ≤ 2*π
    · exact Eventually.of_forall fun _ _ => hb
    filter_upwards [(total_lim h b).eventually (lt_mem_nhds (not_le.mp hb))] with n hn ha
    exact (ha.asymm hn).elim
  have he : ∀ᶠ n in U, ∀ t, 0 < G t → G t / 2 < F n t := by
    apply Filter.eventually_all.mpr
    intro t
    by_cases ht : 0 < G t
    · exact ((h t).eventually (lt_mem_nhds (half_lt_self ht))).mono fun n hn _ => hn
    exact Eventually.of_forall fun _ he => (ht he).elim
  filter_upwards [e,he] with n hn hl a ha
  let b := fun t => min (a t) (B t)
  have hb : b ∈ S := Finset.mem_Iic.mpr (fun t => min_le_right ..)
  have heq : total a G = total b G := by
    apply sum_congr rfl
    intro t _
    by_cases ht : 0 < G t
    · have h1 : (a t : ℝ) * F n t ≤ total a (F n) :=
        single_le_sum (f := fun t => (a t : ℝ) * F n t)
          (fun t _ => mul_nonneg (by positivity) (hf n t)) (mem_univ _)
      have h2 := mul_le_mul_of_nonneg_left (hl t ht).le (Nat.cast_nonneg (α := ℝ) (a t))
      have h3 : (a t : ℝ) < B t := lt_trans ((lt_div_iff₀ (half_pos ht)).mpr
        (lt_of_le_of_lt (h2.trans h1) ha)) (hB t)
      have h4 : a t ≤ B t := by exact_mod_cast h3.le
      simp only [b,min_eq_left h4]
    have h0 := le_antisymm (not_lt.mp ht) (ge_of_tendsto (h t) (Eventually.of_forall fun n => hf n t))
    simp [h0]
  rw [heq]
  have hm : b ≤ a := fun t => min_le_left ..
  have hu := hn b hb (lt_of_le_of_lt (total_mono hm (hf n)) ha)
  refine ⟨hu,fun hne => ?_⟩
  have hr : r b ≤ D := hD (Set.mem_image_of_mem r hb)
  exact (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne hu hne))).mp
    (hr.trans (by linarith [le_abs_self D]))

namespace Data
variable (a : Data k)
def counts (v : Finset a.m.D) : Counts k := fun t => (v.filter fun i => a.t i = t).card
lemma countSum (v) (F : Fields k) : total (a.counts v) F = ∑ i ∈ v, F (a.t i) := by
  unfold total counts
  rw [←sum_fiberwise v a.t (fun i => F (a.t i))]
  apply sum_congr rfl
  intro t _
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun i hi => congrArg F (mem_filter.mp hi).2.symm
variable {a} {P : Palette k} {p q : a.m.D} {n : ℕ}
lemma Flat.total_defect (fl : a.Flat P) (h : a.OK p q n) :
    ∑ v ∈ a.m.vs, (2*π - ∑ i ∈ v, P.θ (a.t i)) = 4*π := by
  let f : a.m.D → ℝ := fun i => P.θ (a.t i)
  have h1 : ∑ i, (f i + f (a.m.R i) + f (a.m.R (a.m.R i))) =
      (a.m.size : ℝ) * π := by
    rw [sum_congr rfl (fun i (_ : i ∈ univ) => fl i)]
    simp [Map.size]
  rw [sum_add_distrib,sum_add_distrib, Equiv.sum_comp a.m.R (fun i => f (a.m.R i)),
    Equiv.sum_comp a.m.R f] at h1
  have he : (6:ℝ) * a.m.vs.card = a.m.size + 12 := by exact_mod_cast h.euler.1
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  change _ - (∑ v ∈ orbs a.m.V, ∑ i ∈ v, f i) = _
  rw [sum_orbs]
  linear_combination (π / 3) * he - (1/3) * h1

lemma Flat.singular_bound (fl : a.Flat P) (h : a.OK p q n) {C : ℝ} (hc : 0 < C)
    (hb : ∀ b : Counts k, total b (angles a.L) < 2*π →
      total b P.θ ≤ 2*π ∧ (total b P.θ ≠ 2*π → 1 ≤ C * (2*π-total b P.θ))) :
    ((a.singular P).card : ℝ) ≤ C * (4*π) := by
  rw [←fl.total_defect h, mul_sum,singular,←sum_boole]
  apply sum_le_sum
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have hl := hb (a.counts (a.m.v i))
  rw [countSum,countSum] at hl
  specialize hl (h.good.budget i)
  split
  · exact hl.2 ‹_›
  exact mul_nonneg hc.le (sub_nonneg.mpr hl.1)
end Data

namespace Batch
variable (s : Batch k)
def θ (t) := U.limUnder fun n => s.ang n t
def common (t : Tag k) : Prop := ∀ᶠ n in U, ∃ i, (s.a n).t i = t
lemma lateCommon : ∀ᶠ n in U, ∀ i, s.common ((s.a n).t i) := by
  have h : ∀ᶠ n in U, ∀ t, (∃ i, (s.a n).t i = t) → s.common t := by
    apply Filter.eventually_all.mpr
    intro t
    rcases eitherU (fun n => ∃ i, (s.a n).t i = t) with h|h
    · exact Eventually.of_forall fun _ _ => h
    exact h.mono fun _ he hi => (he hi).elim
  exact h.mono fun _ hn i => hn _ ⟨i,rfl⟩

lemma angLim (t) : Tendsto (fun n => s.ang n t) U (𝓝 (s.θ t)) :=
  limitU (f := fun n => s.ang n t) (isCompact_Icc (a := 0) (b := π))
    (Eventually.of_forall fun _ => ⟨arccos_nonneg _,arccos_le_pi _⟩)
lemma θ0 (t) : 0 ≤ s.θ t :=
  ge_of_tendsto (s.angLim t) (Eventually.of_forall fun _ => arccos_nonneg _)

lemma realize {t} (h : s.common t) : ∀ᶠ n in U,
    Realized ((s.a n).L t.1) ((s.a n).L t.2.1) ((s.a n).L t.2.2)
      (s.ang n t) (s.ang n (rotT t)) (s.ang n (rotT (rotT t))) := by
  filter_upwards [h] with n hn
  obtain ⟨i,rfl⟩ := hn
  rw [←Data.tR,←Data.tR]
  exact (s.w n).ok.good.tr _
lemma θsum {t} (h : s.common t) :
    s.θ t + s.θ (rotT t) + s.θ (rotT (rotT t)) = π := by
  apply tendsto_nhds_unique (((s.angLim t).add (s.angLim _)).add (s.angLim _))
  exact tendsto_const_nhds.congr' ((s.realize h).mono fun _ hn => hn.sum.symm)
lemma lateFlat (P : Palette k) (hP : P.θ = s.θ) : ∀ᶠ n in U, (s.a n).Flat P := by
  filter_upwards [s.lateCommon] with n hn i
  rw [Data.tR,Data.tR,Data.tR,hP]
  exact s.θsum (hn i)
lemma fewSing (P : Palette k) (hP : P.θ = s.θ) :
    Tendsto (fun n => ((s.a n).singular P).card / s.N n) U (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := gap (fun n t => arccos_nonneg _) s.angLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (s.grow.const_div_atTop (C*(4*π))) (Eventually.of_forall fun n =>
      div_nonneg (by positivity) (s.Npos n).le) ?_
  filter_upwards [h,s.lateFlat P hP] with n hn fl
  apply div_le_div_of_nonneg_right _ (s.Npos n).le
  apply fl.singular_bound (s.w n).ok hC
  rw [hP]
  exact hn
end Batch

end
end Mesh

/-! ## Averaging on finite vertex links -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

def sig (x : s.Pt) := (s.a x.1).counts ((s.m x.1).v x.2)
def link (f : s.Pt → ℝ) (x : s.Pt) :=
  (∑ i ∈ (s.m x.1).v x.2, f ⟨x.1,i⟩) / s.deg x
lemma degPos (x) : (0:ℝ) < s.deg x := by
  exact_mod_cast (show 0 < s.deg x from card_pos.mpr ⟨_,(s.m _).vo _⟩)
lemma linked (F : Fields k) (x) :
    s.link (fun y => F (s.tag y)) x = total (s.sig x) F / s.deg x := by
  rw [sig,Data.countSum]
  rfl
lemma linkBd {f : s.Pt → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) (x) : |s.link f x| ≤ c := by
  rw [link,abs_div,abs_of_pos (s.degPos x),div_le_iff₀ (s.degPos x),mul_comm]
  apply le_trans (abs_sum_le_sum_abs ..)
  simpa [deg,Map.deg] using sum_le_card_nsmul ((s.m x.1).v x.2)
    (fun i => |f ⟨x.1,i⟩|) c (fun i _ => h _)
lemma blink {f : s.Pt → ℝ} (h : Bd f) : Bd (s.link f) :=
  h.imp fun _ hc => s.linkBd hc
lemma meanLink (f : s.Pt → ℝ) : s.mean (s.link f) = s.mean f := by
  have e : s.avg (s.link f) = s.avg f := by
    funext n
    unfold avg
    congr 1
    rw [←sum_orbs (s.m n).V,←sum_orbs (s.m n).V (fun i => f ⟨n,i⟩)]
    apply sum_congr rfl
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    change (∑ j ∈ (s.m n).v i, s.link f ⟨n,j⟩) = ∑ j ∈ (s.m n).v i, f ⟨n,j⟩
    have ee (j) (hj : j ∈ (s.m n).v i) : s.link f ⟨n,j⟩ = s.link f ⟨n,i⟩ := by
      simp only [link,deg,Map.deg,(s.m n).vv.mp hj]
    rw [sum_congr rfl ee,sum_const,nsmul_eq_mul]
    have he := s.degPos ⟨n,i⟩
    change (s.deg ⟨n,i⟩ : ℝ) * ((_ : ℝ)/s.deg ⟨n,i⟩) = _
    field_simp
  rw [mean,e,mean]
lemma link0 {f : s.Pt → ℝ} (hf : ∀ x, 0 ≤ f x) (x) : 0 ≤ s.link f x :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (s.degPos _).le

lemma status {α : Type} {g : s.Pt → α} (h : ∀ᶠ x in s.ae, g (s.V x) = g x)
    (d : ℕ) : ∀ᶠ x in s.ae, s.deg x ≤ d →
      ∀ i ∈ (s.m x.1).v x.2, g ⟨x.1,i⟩ = g x := by
  have e (n : ℕ) : ∀ᶠ x in s.ae, g ⟨x.1,((s.m x.1).V ^ n) x.2⟩ = g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [h,s.aeV.eventually ih] with x hx he
      rw [pow_succ,Perm.mul_apply]
      exact he.trans hx
  filter_upwards [Filter.eventually_all.mpr (fun j : Fin (d+2) => e j.val)] with x h' hd i hi
  obtain ⟨r,hr⟩ := (s.m x.1).turn ((s.m _).vv.mp hi).symm hd
  rw [←hr]
  exact h' r

structure Weight (p : s.Pt → Prop) (g : s.Pt → ℝ) : Prop where
  bd : Bd g
  nonneg : ∀ x, 0 ≤ g x
  off : ∀ᶠ x in s.ae, ¬p x → g x = 0
  inv : ∀ᶠ x in s.ae, g (s.V x) = g x

variable {s} {p : s.Pt → Prop} {f g : s.Pt → ℝ}
lemma Weight.along (h : s.Weight p g) (t : s.Tight p s.deg) :
    ∀ᶠ x in s.ae, p x → ∀ i ∈ (s.m x.1).v x.2, g ⟨x.1,i⟩ = g x :=
  t.unbounded fun d => (s.status h.inv d).mono fun _ he _ => he

lemma Weight.upper (h : s.Weight p g) (t : s.Tight p s.deg) (b : Bd f) (l : ∀ x, 0 ≤ f x) :
    s.mean (fun x => g x * s.link f x) ≤ s.mean (fun x => g x * f x) := by
  rw [← s.meanLink (fun x => g x * f x)]
  apply mean_mono (h.bd.mul (s.blink b)) (s.blink (h.bd.mul b))
  filter_upwards [h.along t,h.off] with x hx ho
  by_cases hp : p x
  · rw [link, link,←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (s.degPos x).le
    apply sum_le_sum
    intro i hi
    rw [hx hp i hi]
  rw [ho hp,zero_mul]
  exact s.link0 (fun y => mul_nonneg (h.nonneg y) (l y)) _

lemma Weight.le (h : s.Weight p g) (t : s.Tight p s.deg) (b : Bd f) :
    s.mean (fun x => g x * s.link f x) ≤ s.mean (fun x => g x * f x) := by
  obtain ⟨c,hc⟩ := b
  have he := h.upper t (f := fun x => c + f x) ((Bd.const c).add ⟨c,hc⟩)
    (fun x => by linarith [(abs_le.mp (hc x)).1])
  have e (x) : s.link (fun i => c + f i) x = c + s.link f x := by
    rw [link,link,sum_add_distrib,sum_const,nsmul_eq_mul,add_div]
    change (s.deg x : ℝ)*c/s.deg x + _ = _
    have hh := s.degPos x
    field_simp
  have bf : Bd f := ⟨c,hc⟩
  simp only [e,mul_add, mean_add (h.bd.mul (Bd.const c)) (h.bd.mul bf),
    mean_add (h.bd.mul (Bd.const c)) (h.bd.mul (s.blink bf))] at he
  exact le_of_add_le_add_left he

lemma Weight.balance (h : s.Weight p g) (t : s.Tight p s.deg) (b : Bd f) :
    s.mean (fun x => g x * f x) = s.mean (fun x => g x * s.link f x) := by
  refine le_antisymm ?_ (h.le t b)
  have he := h.le t ((Bd.const (-1)).mul b)
  have e (x) : s.link (fun i => (-1)*f i) x = (-1)*s.link f x := by
    rw [link,link,←mul_sum,←mul_div_assoc]
  simp only [e,mul_left_comm (g _ : ℝ) (-1),mean_mul (-1) (h.bd.mul b),
    mean_mul (-1) (h.bd.mul (s.blink b))] at he
  linarith

lemma Tight.sigs (t : s.Tight p s.deg) : s.Tight p s.sig := by
  intro ε hε
  obtain ⟨d,hd⟩ := t.tails hε
  refine ⟨Finset.Iic (fun _ => d),lt_of_le_of_lt (pr_imp ?_) hd⟩
  intro x hx
  refine ⟨hx.1,lt_of_not_ge fun he => hx.2 (Finset.mem_Iic.mpr ?_)⟩
  exact fun _ => (card_filter_le ..).trans he

lemma Weight.totalEq (h : s.Weight p g) (t : s.Tight p s.deg) (F : Fields k) :
    s.mean (fun x => g x * F (s.tag x)) =
    s.mean (fun x => g x * (total (s.sig x) F / s.deg x)) := by
  rw [h.balance t (Bd.fin _ _)]
  simp only [linked]

end Batch

end
end Mesh

/-! ## Linear functionals on angle data -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

open Real
lemma sigD (x) : total (s.sig x) (fun _ => 1) = s.deg x := by
  rw [sig,Data.countSum];simp [deg,Map.deg]
lemma dmem {p : s.Pt → Prop} {n} {i : (s.m n).D} : i ∈ s.Dset p n ↔ p ⟨n,i⟩ := by
  simp [Dset]
lemma rare {p : s.Pt → Prop} {b : ℕ → ℝ}
    (t : Tendsto b U (𝓝 0)) (h : ∀ᶠ n in U, (s.Dset p n).card / s.N n ≤ b n) :
    s.pr p = 0 :=
  le_antisymm (le_of_tendsto_of_tendsto (s.limPr _) t h) (s.pr0 _)
lemma sigBudget (x : s.Pt) : total (s.sig x) (s.ang x.1) < 2*π := by
  rw [sig,Data.countSum]
  exact (s.w _).ok.good.budget _

variable {s} {p : s.Pt → Prop} {a : Counts k}
lemma Live.flat (h : s.Live p s.sig a) : total a s.θ = 2*π := by
  by_contra hn
  let P : Palette k := ⟨s.θ,univ,by simp⟩
  obtain ⟨x,hx,_⟩ := positive h (Eventually.of_forall fun _ => trivial)
  let d := s.deg x
  have hm (n) :
      (s.Dset (fun y => p y ∧ s.sig y = a) n).card ≤ d * ((s.a n).singular P).card := by
    refine card_le_mul_card_image_of_maps_to (f := (s.m n).v) ?_ _ ?_
    · intro i hi
      have hs : s.sig ⟨n,i⟩ = a := (s.dmem.mp hi).2
      refine mem_filter.mpr ⟨(s.m n).vs_mem _,?_⟩
      rw [←hs,sig,Data.countSum] at hn
      exact hn
    intro v _
    by_cases hv : ∃ i, s.sig ⟨n,i⟩ = a ∧ (s.m n).v i = v
    · obtain ⟨i,hi,rfl⟩ := hv
      have hd : (s.m n).deg i = d := by
        change s.deg ⟨n,i⟩ = s.deg x
        suffices (s.deg ⟨n,i⟩ : ℝ) = s.deg x by exact_mod_cast this
        rw [←sigD,←sigD,hi,hx.2]
      rw [←hd]
      exact card_le_card fun j hj => (s.m n).vv.mpr (mem_filter.mp hj).2
    rw [show (s.Dset (fun y => p y ∧ s.sig y = a) n).filter (fun i => (s.m n).v i = v) = ∅ by
      ext i
      simp only [mem_filter,dmem,notMem_empty,iff_false]
      exact fun hi => hv ⟨i,hi.1.2,hi.2⟩,card_empty]
    exact Nat.zero_le _
  apply h.ne'
  apply s.rare (show Tendsto (fun n => (d:ℝ) * (((s.a n).singular P).card / s.N n)) U
    (𝓝 0) by simpa using (s.fewSing P rfl).const_mul (d:ℝ))
  refine Eventually.of_forall fun n => ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hm n) (s.Npos _).le

lemma Live.strict (h : s.Live p s.sig a) :
    ∀ᶠ n in U, total a (s.ang n) < total a s.θ := by
  rw [h.flat]
  filter_upwards [h.occurs] with n hn
  obtain ⟨i,_,rfl⟩ := hn
  exact s.sigBudget ⟨n,i⟩

def kernel (s : Batch k) (p : s.Pt → Prop) : Submodule ℝ (Fields k) where
  carrier := {F | ∀ a, s.Live p s.sig a → total a F = 0}
  zero_mem' := by intro a _;simp [total]
  add_mem' := by
    intro F G h k a ha
    simpa only [total,Pi.add_apply,mul_add,sum_add_distrib] using
      (show total a F + total a G = 0 by rw [h a ha,k a ha,zero_add])
  smul_mem' := by
    intro c F h a ha
    change total a (c • F) = 0
    simp only [total,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←mul_sum]
    rw [show ∑ t, (a t : ℝ) * F t = 0 from h _ ha,mul_zero]

def obs (s : Batch k) (g : s.Pt → ℝ) (F : Fields k) := s.mean fun x => g x * F (s.tag x)
variable {g : s.Pt → ℝ}
lemma obsBd (s : Batch k) {g : s.Pt → ℝ} (h : Bd g) (F : Fields k) :
    Bd (fun x => g x * F (s.tag x)) := h.mul (Bd.fin _ _)
lemma obs_mul (h : Bd g) (c : ℝ) (F : Fields k) :
    s.obs g (c • F) = c * s.obs g F := by
  simp only [obs,Pi.smul_apply,smul_eq_mul,mul_left_comm (g _) c,mean_mul c (s.obsBd h F)]
lemma obs_add (h : Bd g) (F G : Fields k) :
    s.obs g (F+G) = s.obs g F + s.obs g G := by
  simp only [obs,Pi.add_apply,mul_add,mean_add (s.obsBd h F) (s.obsBd h G)]
lemma obs_sub (h : Bd g) (F G : Fields k) :
    s.obs g (F-G) = s.obs g F - s.obs g G := by
  simp only [obs,Pi.sub_apply,mul_sub,mean_sub (s.obsBd h F) (s.obsBd h G)]
lemma obs_cont (h : Bd g) : Continuous (s.obs g) := by
  let L : Fields k →ₗ[ℝ] ℝ :=
    { toFun := s.obs g
      map_add' := obs_add h
      map_smul' := obs_mul h }
  exact L.continuous_of_finiteDimensional
lemma linkB (s : Batch k) (F : Fields k) : Bd (fun x => total (s.sig x) F / s.deg x) := by
  have h := s.blink (Bd.fin s.tag F)
  rw [show (fun x => total (s.sig x) F / s.deg x) = _ from (funext (s.linked F)).symm]
  exact h
lemma Weight.vanish (h : s.Weight p g) (t : s.Tight p s.deg)
    {F : Fields k} (hf : F ∈ s.kernel p) : s.obs g F = 0 := by
  rw [obs,h.totalEq t F]
  apply mean_zero (h.bd.mul (s.linkB F))
  filter_upwards [h.off,t.sigs.lives] with x hx hl
  by_cases e : p x
  · rw [hf _ (hl e),zero_div,mul_zero]
  rw [hx e,zero_mul]
lemma Weight.nonpos (h : s.Weight p g) (t : s.Tight p s.deg)
    {F : Fields k} (hf : ∀ a, s.Live p s.sig a → total a F ≤ 0) : s.obs g F ≤ 0 := by
  rw [obs,h.totalEq t F]
  apply mean_nonpos (h.bd.mul (s.linkB F))
  filter_upwards [h.off,t.sigs.lives] with x hx hl
  by_cases e : p x
  · exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg x)
      (div_nonpos_of_nonpos_of_nonneg (hf _ (hl e)) (s.degPos x).le)
  rw [hx e,zero_mul]

def Stable (s : Batch k) (p : s.Pt → Prop) := ∀ᶠ x in s.ae, p (s.V x) ↔ p x
lemma Stable.weight (h : s.Stable p) : s.Weight p (s.bit p) where
  bd := s.bitB p
  nonneg := s.bit0 p
  off := Eventually.of_forall fun x hx => if_neg hx
  inv := h.mono fun x hx => by simp [bit,hx]
lemma Stable.neg (h : s.Stable p) (t : s.Tight p s.deg)
    {F : Fields k} (hf : ∀ a, s.Live p s.sig a → total a F ≤ 0) (hk : F ∉ s.kernel p) :
    s.obs (s.bit p) F < 0 := by
  have hh : ∃ a, s.Live p s.sig a ∧ total a F ≠ 0 := by
    by_contra! he
    exact hk he
  obtain ⟨a,ha,hne⟩ := hh
  have he := lt_of_le_of_ne (hf a ha) hne
  obtain ⟨x,hx,_⟩ := positive ha (Eventually.of_forall fun _ => trivial)
  rw [obs,h.weight.totalEq t F]
  apply mean_neg ((s.bitB p).mul (s.linkB F)) (div_neg_of_neg_of_pos he (s.degPos x)) ha
  filter_upwards [t.sigs.lives] with y hy
  constructor
  · by_cases hp : p y
    · exact mul_nonpos_of_nonneg_of_nonpos (s.bit0 p y)
        (div_nonpos_of_nonpos_of_nonneg (hf _ (hy hp)) (s.degPos y).le)
    simp [bit,hp]
  intro h'
  rw [bit,if_pos h'.1,one_mul,←sigD,←sigD,h'.2,hx.2]

lemma obs_abs {B : ℝ} (h : Bd g) (hb : ∀ᶠ x in s.ae, |g x| ≤ B) (F : Fields k) :
    |s.obs g F| ≤ B * ‖F‖ := by
  have he : ∀ᶠ x in s.ae, |g x * F (s.tag x)| ≤ B * ‖F‖ := by
    filter_upwards [hb] with x hx
    rw [abs_mul]
    exact mul_le_mul hx (norm_le_pi_norm F _) (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [obs,abs_le]
  constructor
  · rw [←s.meanC (-(B * ‖F‖))]
    exact mean_mono (Bd.const _) (s.obsBd h F) (he.mono fun _ hx => (abs_le.mp hx).1)
  rw [←s.meanC (B*‖F‖)]
  exact mean_mono (s.obsBd h F) (Bd.const _) (he.mono fun _ hx => (abs_le.mp hx).2)

end Batch

end
end Mesh

/-! ## The sign estimate for varying weights -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

variable {k : ℕ}
lemma total_sub (a : Counts k) (F G : Fields k) :
    total a (F-G) = total a F - total a G := by
  simp only [total,Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma total_mul (a : Counts k) (c : ℝ) (F : Fields k) :
    total a (c • F) = c * total a F := by
  simp only [total,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←mul_sum]

lemma boundedU {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [ProperSpace α]
    {F : ℕ → α} :
    (∃ x, Tendsto F U (𝓝 x)) ∨ ∃ (c : ℕ → ℝ) (x : α),
      (∀ᶠ n in U, 0 < c n) ∧ Tendsto c U (𝓝 0) ∧ ‖x‖ = 1 ∧
      Tendsto (fun n => c n • F n) U (𝓝 x) := by
  by_cases b : ∃ C, ∀ᶠ n in U, ‖F n‖ ≤ C
  · obtain ⟨C,hC⟩ := b
    exact Or.inl ⟨_,bLim hC⟩
  have t : Tendsto (fun n => ‖F n‖) U atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    have hn := (eitherU (fun n => ‖F n‖ ≤ C)).resolve_left (fun he => b ⟨C,he⟩)
    exact hn.mono fun _ he => (not_le.mp he).le
  let c := fun n => ‖F n‖⁻¹
  have cp : ∀ᶠ n in U, 0 < c n := (t.eventually (eventually_gt_atTop 0)).mono
    fun _ he => inv_pos.mpr he
  have u : ∀ᶠ n in U, ‖c n • F n‖ = 1 := by
    filter_upwards [cp] with n hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn]
    exact inv_mul_cancel₀ (inv_pos.mp hn).ne'
  have v := bLim (f := fun n => c n • F n) (u.mono fun _ he => he.le)
  exact Or.inr ⟨c,_,cp,t.inv_tendsto_atTop,
    tendsto_nhds_unique v.norm (tendsto_const_nhds.congr' (u.mono fun _ h => h.symm)),v⟩

lemma normalizedU {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [ProperSpace α]
    {F : ℕ → α} (hne : ∀ᶠ n in U, F n ≠ 0) :
    ∃ (c : ℕ → ℝ) (x : α), (∀ᶠ n in U, 0 < c n) ∧ ‖x‖ = 1 ∧
      Tendsto (fun n => c n • F n) U (𝓝 x) := by
  let c := fun n => ‖F n‖⁻¹
  have cp : ∀ᶠ n in U, 0 < c n := hne.mono fun _ he => inv_pos.mpr (norm_pos_iff.mpr he)
  have u : ∀ᶠ n in U, ‖c n • F n‖ = 1 := by
    filter_upwards [cp] with n hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn]
    exact inv_mul_cancel₀ (inv_pos.mp hn).ne'
  have v := bLim (f := fun n => c n • F n) (u.mono fun _ he => he.le)
  exact ⟨c,_,cp,tendsto_nhds_unique v.norm
    (tendsto_const_nhds.congr' (u.mono fun _ h => h.symm)),v⟩

namespace Batch
variable {s : Batch k} {p : s.Pt → Prop}
def Negative (s : Batch k) (p : s.Pt → Prop) (F : ℕ → Fields k) :=
  ∀ a, s.Live p s.sig a → ∀ᶠ n in U, total a (F n) < 0

variable {F : ℕ → Fields k}
lemma deviation (c : ℕ → ℝ) (hc : ∀ᶠ n in U, 0 < c n) (p : s.Pt → Prop) :
    s.Negative p (fun n => c n • (s.ang n - s.θ)) := by
  intro a ha
  filter_upwards [hc,ha.strict] with n hn he
  rw [total_mul,total_sub]
  exact mul_neg_of_pos_of_neg hn (sub_neg.mpr he)

lemma Negative.limit (h : s.Negative p F) {c : ℕ → ℝ} (he : ∀ᶠ n in U, 0 < c n)
    {G : Fields k} (t : Tendsto (fun n => c n • F n) U (𝓝 G)) :
    ∀ a, s.Live p s.sig a → total a G ≤ 0 := by
  intro a ha
  apply le_of_tendsto (total_lim (tendsto_pi_nhds.mp t) a)
  filter_upwards [h _ ha,he] with n hn hn'
  rw [total_mul]
  exact (mul_neg_of_pos_of_neg hn' hn).le

lemma project (s : Batch k) (p : s.Pt → Prop) (F : ℕ → Fields k) :
    ∃ (Q : Submodule ℝ (Fields k)) (Y : ℕ → Fields k),
      Disjoint Q (s.kernel p) ∧ (∀ n, Y n ∈ Q) ∧ (∀ n, F n - Y n ∈ s.kernel p) := by
  obtain ⟨Q,hQ⟩ := (s.kernel p).exists_isCompl
  exact ⟨Q,fun n => Q.projection _ hQ.symm (F n),hQ.symm.disjoint,
    fun n => Submodule.projection_apply_mem hQ.symm _, fun n => Submodule.sub_projection_mem hQ.symm _⟩

lemma Weight.same {g : s.Pt → ℝ} (h : s.Weight p g) (t : s.Tight p s.deg)
    {A B : Fields k} (he : A-B ∈ s.kernel p) : s.obs g A = s.obs g B := by
  have h0 := h.vanish t he
  rwa [obs_sub h.bd,sub_eq_zero] at h0
lemma Negative.replace (h : s.Negative p F) {Y : ℕ → Fields k}
    (he : ∀ n, F n - Y n ∈ s.kernel p) : s.Negative p Y := by
  intro a ha
  filter_upwards [h _ ha] with n hn
  have hl := he n a ha
  rw [total_sub,sub_eq_zero] at hl
  rwa [←hl]

lemma Negative.contradiction (h : s.Negative p F) (hp : s.Stable p) (ht : s.Tight p s.deg)
    {Q : Submodule ℝ (Fields k)} (hd : Disjoint Q (s.kernel p)) (hQ : ∀ n, F n ∈ Q)
    {c : ℕ → ℝ} (hc : ∀ᶠ n in U, 0 < c n)
    {G : Fields k} (hg : ‖G‖ = 1) (tg : Tendsto (fun n => c n • F n) U (𝓝 G))
    (lo : ∃ b : ℕ → ℝ, Tendsto b U (𝓝 0) ∧ ∀ᶠ n in U, b n ≤ c n * s.obs (s.bit p) (F n)) :
    False := by
  have hk : G ∉ s.kernel p := by
    intro he
    have hq : G ∈ Q := Q.closed_of_finiteDimensional.mem_of_tendsto tg
      (Eventually.of_forall fun n => Q.smul_mem (c n) (hQ n))
    rw [Submodule.disjoint_def.mp hd _ hq he,norm_zero] at hg
    exact zero_ne_one hg
  have hn := hp.neg ht (h.limit hc tg) hk
  obtain ⟨b,hb,hb'⟩ := lo
  have t : Tendsto (fun n => s.obs (s.bit p) (c n • F n)) U (𝓝 (s.obs (s.bit p) G)) :=
    ((obs_cont (s.bitB p)).tendsto _).comp tg
  exact hn.not_ge (le_of_tendsto_of_tendsto hb t
    (hb'.mono fun n h' => by simpa only [obs_mul (s.bitB p)] using h'))

theorem Negative.noZero (h : s.Negative p F) (hp : s.Stable p) (ht : s.Tight p s.deg)
    (pos : 0 < s.pr p) (lo : ∀ᶠ n in U, 0 ≤ s.obs (s.bit p) (F n)) : False := by
  obtain ⟨Q,Y,hd,hq,he⟩ := s.project p F
  have hy := h.replace he
  obtain ⟨x,hx,hl⟩ := positive pos ht.sigs.lives
  have hne : ∀ᶠ n in U, Y n ≠ 0 := by
    filter_upwards [hy _ (hl hx)] with n hn e
    simp [e,total] at hn
  obtain ⟨c,G,hc,hg,tg⟩ := normalizedU hne
  apply hy.contradiction hp ht hd hq hc hg tg
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  filter_upwards [lo,hc] with n hn hcn
  rw [←hp.weight.same ht (he n)]
  exact mul_nonneg hcn.le hn

theorem Negative.test (h : s.Negative p F) (hp : s.Stable p) (ht : s.Tight p s.deg)
    {B C : ℝ} (lo : ∀ᶠ n in U, B ≤ s.obs (s.bit p) (F n))
    {g : ℕ → s.Pt → ℝ} (w : ∀ n, s.Weight p (g n))
    (b : ∀ᶠ n in U, ∀ᶠ x in s.ae, |g n x| ≤ C)
    {r : ℝ} (l : Tendsto (fun n => s.obs (g n) (F n)) U (𝓝 r)) : r ≤ 0 := by
  obtain ⟨Q,Y,hd,hq,he⟩ := s.project p F
  have hy := h.replace he
  rcases boundedU (F := Y) with ⟨G,tg⟩|⟨c,G,hc,t,hg,tg⟩
  · have hG := hy.limit (c := fun _ => 1) (Eventually.of_forall fun _ => one_pos)
      (G := G) (by simpa)
    have hh : Tendsto (fun n => C * ‖Y n - G‖) U (𝓝 0) := by
      simpa using (tg.sub_const G).norm.const_mul C
    apply le_of_tendsto_of_tendsto l hh
    filter_upwards [b] with n hn
    rw [(w n).same ht (he n)]
    have h1 := (abs_le.mp (obs_abs (w n).bd hn (Y n - G))).2
    rw [obs_sub (w n).bd] at h1
    linarith [(w n).nonpos ht hG]
  exfalso
  apply hy.contradiction hp ht hd hq hc hg tg
  refine ⟨fun n => c n * B,by simpa using t.mul_const B,?_⟩
  filter_upwards [lo,hc] with n hn hcn
  rw [←hp.weight.same ht (he n)]
  exact mul_le_mul_of_nonneg_left hn hcn.le

end Batch

end
end Mesh

/-! ## Positive mass at vertices of growing degree -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

open Real
lemma commonAE : ∀ᶠ x in s.ae, s.common (s.tag x) := ae_late s.lateCommon
lemma faceMean {f : s.Pt → ℝ} (b : Bd f) :
    s.mean (fun x => f x + f (s.R x) + f (s.R (s.R x))) = 3 * s.mean f := by
  rw [mean_add (b.add (b.comp s.R)) ((b.comp s.R).comp s.R),mean_add b (b.comp s.R),
    s.meanR (fun x => f (s.R x)),s.meanR f]
  ring
lemma balanced : ∀ᶠ n in U, 0 ≤ s.obs (s.bit fun _ => True) (s.ang n - s.θ) := by
  have ht : ∀ᶠ n in U, ∀ t, s.common t →
      s.ang n t + s.ang n (rotT t) + s.ang n (rotT (rotT t)) = π := by
    apply Filter.eventually_all.mpr
    intro t
    by_cases h : s.common t
    · exact (s.realize h).mono fun _ hn _ => hn.sum
    exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [ht] with n hn
  let f := fun x => (s.ang n - s.θ) (s.tag x)
  have b : Bd f := Bd.fin _ _
  have he : s.mean (fun x => f x + f (s.R x) + f (s.R (s.R x))) = 0 := by
    apply mean_zero ((b.add (b.comp s.R)).add ((b.comp s.R).comp s.R))
    filter_upwards [s.commonAE] with x hx
    simp only [f,Pi.sub_apply,s.tagR]
    linarith [hn _ hx,s.θsum hx]
  rw [s.faceMean b] at he
  simp only [obs,bit,if_true,one_mul]
  change 0 ≤ s.mean f
  linarith
theorem noTight (h : s.Tight (fun _ => True) s.deg) : False := by
  have hn := deviation (s := s) (fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    (fun _ => True)
  simp only [one_smul] at hn
  exact hn.noZero (Eventually.of_forall fun _ => Iff.rfl) h (by rw [prT];exact one_pos) s.balanced

def high (d : ℕ) := s.pr fun x => d < s.deg x
def hi := ⨅ d, s.high d
lemma highLim : Tendsto s.high atTop (𝓝 s.hi) := by
  apply tendsto_atTop_ciInf
  · exact fun _ _ h => pr_imp fun _ e => lt_of_le_of_lt h e
  exact ⟨0,by rintro _ ⟨d,rfl⟩;exact s.pr0 _⟩

lemma hiPos : 0 < s.hi := by
  by_contra! hn
  apply s.noTight
  intro ε he
  obtain ⟨d,hd⟩ := (s.highLim.eventually (gt_mem_nhds (lt_of_le_of_lt hn he))).exists
  refine ⟨range (d+1),lt_of_le_of_lt (pr_imp ?_) hd⟩
  intro x hx
  have := hx.2
  rw [mem_range] at this
  omega

structure Hub where
  d : ℕ → ℕ
  inc : Tendsto d U atTop
  eq : s.pr (fun x => d x.1 < s.deg x) = s.hi

lemma hubs : Nonempty s.Hub := by
  obtain ⟨d,hd,he⟩ := diagonal (fun d => s.limPr fun x => d < s.deg x) s.highLim
  exact ⟨⟨d,hd,tendsto_nhds_unique (s.limPr _) he⟩⟩

namespace Hub
variable {s} (H : s.Hub)
def hot (x : s.Pt) := H.d x.1 < s.deg x
def B (n : ℕ) := (s.m n).vs.filter fun v => H.d n < v.card
lemma sub (n) : H.B n ⊆ (s.m n).vs := filter_subset ..
lemma mem (x : s.Pt) : (s.m x.1).v x.2 ∈ H.B x.1 ↔ H.hot x :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(s.m _).vs_mem _,h⟩⟩
lemma memB {n} (i : (s.m n).D) : (s.m n).v i ∈ H.B n ↔ H.hot ⟨n,i⟩ := H.mem ⟨n,i⟩
lemma atB {n} (i : (s.m n).D) : i ∈ (s.m n).atHub (H.B n) ↔ H.hot ⟨n,i⟩ := by
  simp [Map.atHub,H.memB]
lemma pos : 0 < s.pr H.hot := lt_of_lt_of_eq s.hiPos H.eq.symm
lemma hotV (x) : H.hot (s.V x) ↔ H.hot x := by
  unfold hot
  rw [degV]
  rfl
lemma hotW (x) : H.hot (s.W x) ↔ H.hot x := by rw [←H.hotV,s.VW]
lemma highAE (d : ℕ) : ∀ᶠ x in s.ae, H.hot x → d < s.deg x :=
  ae_late ((H.inc.eventually (eventually_ge_atTop d)).mono fun _ he _ hx => lt_of_le_of_lt he hx)
lemma cold : s.Tight (fun x => ¬H.hot x) s.deg := by
  intro ε he
  obtain ⟨d,hd⟩ := (s.highLim.eventually (gt_mem_nhds (lt_add_of_pos_right s.hi he))).exists
  have e := pr_cut (s := s) (fun x => d < s.deg x) H.hot
  have h : s.pr (fun x => d < s.deg x ∧ H.hot x) = s.hi := by
    refine (pr_eq ?_).trans H.eq
    filter_upwards [H.highAE d] with x hx
    exact ⟨And.right,fun i => ⟨hx i,i⟩⟩
  rw [h] at e
  refine ⟨range (d+1),lt_of_le_of_lt (pr_imp (q := fun x => d < s.deg x ∧ ¬H.hot x) ?_) ?_⟩
  · intro x hx
    have hh := hx.2
    rw [mem_range] at hh
    exact ⟨by omega,hx.1⟩
  change s.pr (fun x => d < s.deg x) < s.hi + ε at hd
  linarith
lemma sparseN (n) : (H.B n).card * H.d n ≤ (s.m n).size := by
  have h := sum_orbs (s.m n).V (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at h
  change _ ≤ Fintype.card (s.m n).D
  rw [←h,←Nat.nsmul_eq_mul,←sum_const]
  apply le_trans (b := ∑ v ∈ H.B n, v.card)
  · exact sum_le_sum fun v hv => (mem_filter.mp hv).2.le
  exact sum_le_sum_of_subset_of_nonneg (H.sub n) (fun _ _ _ => Nat.zero_le _)
lemma sparse : Tendsto (fun n => (H.B n).card / s.N n) U (𝓝 0) := by
  have h : Tendsto (fun n => (H.d n : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp H.inc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.const_div_atTop 1)
    (Eventually.of_forall fun n => div_nonneg (by positivity) (s.Npos _).le) ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  rw [div_le_div_iff₀ (s.Npos _) hn,one_mul]
  unfold N
  exact_mod_cast H.sparseN n
end Hub

end Batch

end
end Mesh

/-! ## The invariant part at finite distance from large links -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

lemma around {p : s.Pt → Prop} (h : ∀ᶠ x in s.ae, p x) (r : ℕ) :
    ∀ᶠ x in s.ae, ∀ i, (s.m x.1).Close x.2 r i → p ⟨x.1,i⟩ := by
  let a := fun r (x : s.Pt) => ∀ i, (s.m x.1).Close x.2 r i → p ⟨x.1,i⟩
  induction r with
  | zero =>
    filter_upwards [h] with x hx i hi
    cases hi; exact hx
  | succ r ih =>
    change ∀ᶠ x in s.ae, a r x at ih
    filter_upwards [ih,s.aeE.eventually ih,s.aeV.eventually ih,s.aeW.eventually ih]
      with x hx hE hV hW i hi
    cases hi.symm with
    | @move _ j _ hj hs =>
      rcases hs.symm with rfl|rfl|rfl|rfl
      · exact hx _ hj.symm
      · exact hE i hj.symm
      · exact hV i hj.symm
      exact hW i hj.symm

variable {s}
namespace Hub
variable (H : s.Hub)
def near (r : ℕ) (x : s.Pt) :=
  x.2 ∈ (s.m x.1).hood r ((s.m x.1).atHub (H.B x.1))
lemma inside (r : ℕ) {x} (h : H.hot x) : H.near r x :=
  (s.m _).subhood _ _ ((H.atB _).mpr h)
lemma expand {x} {r t} (h : H.near r x) (e : r ≤ t) : H.near t x :=
  Map.hood_mono e (Subset.refl _) h
lemma step {n} {i j : (s.m n).D} {r t}
    (h : H.near r ⟨n,i⟩) (e : (s.m n).Close i t j) : H.near (t+r) ⟨n,j⟩ := by
  obtain ⟨u,hu,he⟩ := Map.hood_iff.mp h
  exact Map.hood_iff.mpr ⟨u,hu,e.symm.trans he⟩
def density := ⨆ r, s.pr (H.near r)
lemma nearLim : Tendsto (fun r => s.pr (H.near r)) atTop (𝓝 H.density) := by
  refine tendsto_atTop_ciSup (fun _ _ h => pr_imp fun _ hx => H.expand hx h) ?_
  exact ⟨1,by rintro _ ⟨r,rfl⟩;exact s.pr1 _⟩
end Hub

structure Zone (s : Batch k) where
  H : s.Hub
  d : ℕ → ℕ
  inc : Tendsto d U atTop
  vol : s.pr (fun x => H.near (d x.1) x) = H.density
lemma zone (s : Batch k) : Nonempty s.Zone := by
  obtain ⟨H⟩ := s.hubs
  obtain ⟨d,hd,he⟩ := diagonal (fun r => s.limPr (H.near r)) H.nearLim
  exact ⟨⟨H,d,hd,tendsto_nhds_unique (s.limPr _) he⟩⟩

namespace Zone
variable (z : s.Zone)
def P (x : s.Pt) := z.H.near (z.d x.1) x
lemma hot {x} (h : z.H.hot x) : z.P x := z.H.inside _ h
lemma pos : 0 < s.pr z.P := lt_of_lt_of_le z.H.pos (pr_imp fun _ => z.hot)
lemma volume : Tendsto (fun r => s.pr (z.H.near r)) atTop (𝓝 (s.pr z.P)) := by
  rw [show s.pr z.P = _ from z.vol]
  exact z.H.nearLim
lemma inside (r) : ∀ᶠ x in s.ae, z.H.near r x → z.P x :=
  ae_late ((z.inc.eventually (eventually_ge_atTop r)).mono (fun _ h _ hx => z.H.expand hx h))
lemma tails {ε : ℝ} (h : 0 < ε) : ∃ r, s.pr (fun x => z.P x ∧ ¬z.H.near r x) < ε := by
  obtain ⟨r,hr⟩ := (z.volume.eventually (lt_mem_nhds (sub_lt_self (s.pr z.P) h))).exists
  have e : s.pr (fun x => z.P x ∧ z.H.near r x) = s.pr (z.H.near r) :=
    pr_eq ((z.inside r).mono fun _ hx => ⟨And.right,fun h => ⟨hx h,h⟩⟩)
  have he := pr_cut z.P (z.H.near r)
  rw [e] at he
  exact ⟨r,by linarith⟩

lemma localize {q : s.Pt → Prop}
    (h : ∀ r, ∀ᶠ x in s.ae, z.H.near r x → q x) :
    ∀ᶠ x in s.ae, z.P x → q x := by
  apply ae_iff.mpr
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε he => ?_) (s.pr0 _)
  obtain ⟨r,hr⟩ := z.tails he
  refine le_trans (pr_drop ?_) hr.le
  filter_upwards [h r] with x hx hn
  exact ⟨(Classical.not_imp.mp hn).1,fun e => hn (fun _ => hx e)⟩

lemma invariant (j : s.Sh) (t : ℕ) (h : ∀ n i, (s.m n).Close i t (j n i)) :
    ∀ᶠ x in s.ae, z.P (s.move j x) ↔ z.P x := by
  have e : ∀ᶠ x in s.ae, z.P x → z.P (s.move j x) := by
    apply z.localize
    intro r
    filter_upwards [(s.aeshift j).eventually (z.inside (t+r))] with x hx hr
    exact hx (z.H.step hr (h _ _))
  have f : ∀ᶠ x in s.ae, z.P x → z.P (s.move (fun n => (j n).symm) x) := by
    apply z.localize
    intro r
    filter_upwards [(s.aeshift _).eventually (z.inside (t+r))] with x hx hr
    apply hx
    apply z.H.step hr
    simpa using (h x.1 ((j x.1).symm x.2)).symm
  filter_upwards [e,(s.aeshift j).eventually f] with x hx hy
  refine ⟨fun h => ?_,hx⟩
  have ht := hy h
  change z.P ⟨x.1,(j x.1).symm ((j x.1) x.2)⟩ at ht
  rw [Equiv.symm_apply_apply] at ht
  exact ht
lemma rot : ∀ᶠ x in s.ae, z.P (s.R x) ↔ z.P x :=
  z.invariant (fun n => (s.m n).R) 2 (fun _ _ => .turn _)
lemma flip : ∀ᶠ x in s.ae, z.P (s.E x) ↔ z.P x :=
  z.invariant (fun n => (s.m n).E) 1 (fun _ _ => .cross _)
lemma spin : ∀ᶠ x in s.ae, z.P (s.V x) ↔ z.P x :=
  z.invariant (fun n => (s.m n).V) 1 (fun _ _ => .spin _)
lemma back : ∀ᶠ x in s.ae, z.P (s.W x) ↔ z.P x :=
  z.invariant (fun n => (s.m n).V.symm) 1 (fun _ _ => .back _)

def tags := univ.filter (s.Live z.P s.tag)
lemma live {t} : t ∈ z.tags ↔ s.Live z.P s.tag t := by simp [tags]
lemma has : ∀ᶠ x in s.ae, z.P x → s.tag x ∈ z.tags :=
  (Tight.fin s z.P s.tag).lives.mono fun _ h e => z.live.mpr (h e)
lemma rotate (t) : rotT t ∈ z.tags ↔ t ∈ z.tags := by
  rw [z.live,z.live,Live,Live,←s.prR (fun x => z.P x ∧ s.tag x = rotT t)]
  apply iff_of_eq
  apply congrArg (fun b : ℝ => 0 < b)
  apply pr_eq
  filter_upwards [z.rot] with x hx
  rw [hx,s.tagR]
  exact and_congr Iff.rfl ⟨fun h => congrArg (fun t => rotT (rotT t)) h,
    fun h => congrArg rotT h⟩
def pal : Palette k := ⟨s.θ,z.tags,z.rotate⟩
lemma existsTag : z.pal.S.Nonempty := by
  obtain ⟨x,hx,he⟩ := positive z.pos z.has
  exact ⟨_,he hx⟩
lemma common {t} (h : t ∈ z.pal.S) : s.common t :=
  (z.live.mp h).occurs.mono fun _ ⟨i,_,hi⟩ => ⟨i,hi⟩

end Zone

end Batch

end
end Mesh

/-! ## Cutting along a tree at negligible cost in the collar -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)

def good (x : s.Pt) :=
  s.tag x ∈ z.tags ∧ z.P x ∧ z.P (s.R x) ∧ z.P (s.R (s.R x))
lemma goodR (x) : z.good (s.R x) ↔ z.good x := by
  unfold good
  rw [s.tagR,z.rotate,s.R3]
  tauto
lemma goodAE : ∀ᶠ x in s.ae, z.good x ↔ z.P x := by
  filter_upwards [z.has,z.rot,s.aeR.eventually z.rot] with x h1 h2 h3
  exact ⟨fun h => h.2.1,fun h => ⟨h1 h,h,h2.mpr h,h3.mpr (h2.mpr h)⟩⟩
def q (n) (i : (s.m n).D) := z.good ⟨n,i⟩
lemma qR (n) (i : (s.m n).D) : z.q n ((s.m n).R i) ↔ z.q n i := z.goodR ⟨n,i⟩
lemma qS (n) (i : (s.m n).D) (h : z.q n i) : (s.a n).actual z.pal i := h.1
lemma seamRare :
    Tendsto (fun n => ((s.a n).seam (z.q n)).card / s.N n) U (𝓝 0) := by
  have e : ∀ᶠ x in s.ae, z.good x ↔ z.good (s.E x) := by
    filter_upwards [z.flip,z.goodAE,s.aeE.eventually z.goodAE] with x h1 h2 h3
    exact h2.trans (h1.symm.trans h3.symm)
  have h := s.limPr fun x => ¬(z.good x ↔ z.good (s.E x))
  rw [ae_iff.mp e] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  have he : s.Dset (fun x => ¬(z.good x ↔ z.good (s.E x))) n = (s.a n).seam (z.q n) := by
    ext i
    rw [dmem,Data.seam,mem_filter, and_iff_right (mem_univ _)]
    rfl
  dsimp only
  rw [he]

def T (n) := z.H.B n ∪ (s.a n).terminal z.pal (z.q n)
lemma tsub (n) : z.T n ⊆ (s.m n).vs := union_subset (z.H.sub _) (Data.terminal_sub ..)
lemma rareT : Tendsto (fun n => (z.T n).card / s.N n) U (𝓝 0) := by
  have h := z.H.sparse.add ((s.fewSing z.pal rfl).add z.seamRare)
  rw [add_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => div_nonneg (by positivity) (s.Npos _).le) ?_
  refine Eventually.of_forall fun n => ?_
  rw [←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (s.Npos n).le
  norm_cast
  apply (card_union_le ..).trans
  exact Nat.add_le_add_left ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _)) _

structure Cuts where
  K : ∀ n, Finset (s.m n).D
  tree : ∀ n, (s.m n).Tree (s.w n).p (K n)
  cover : ∀ n, z.T n ⊆ (s.m n).seen (s.w n).p (K n)
  few : ∀ᶠ x in s.ae, z.P x → x.2 ∉ K x.1

lemma cuts : Nonempty z.Cuts := by
  let C := fun j : ℕ => 2 * ((j+1)+1+(j+1))
  have h (j) : Tendsto (fun n => (z.T n).card / s.N n * (C j:ℝ)) U (𝓝 0) := by
    simpa using z.rareT.mul_const (C j:ℝ)
  obtain ⟨r,hr,ht⟩ := diagonal h tendsto_const_nhds
  choose K tree cov bound using fun n => Map.cover (s.w n).ok.conn
    ((s.m n).nearH_pair (z.H.B n) (r n)) (Map.nearH_cover (subset_union_left (s₂ := (s.a n).terminal
    z.pal (z.q n))) (r n)) (z.tsub n) (s.w n).p
  refine ⟨⟨K,tree,cov,?_⟩⟩
  apply z.localize
  intro j
  apply ae_iff.mpr
  apply s.rare ht
  filter_upwards [hr.eventually (eventually_ge_atTop j)] with n hn
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (s.Npos _).le
  norm_cast
  refine le_trans (card_le_card ?_) (bound n)
  intro i hi
  obtain ⟨h1,h2⟩ := Classical.not_imp.mp (s.dmem.mp hi)
  exact mem_inter.mpr ⟨not_not.mp h2,mem_union_left _ (z.H.expand h1 hn)⟩

end Zone

end Batch

end
end Mesh

/-! ## Consistency of nearby origins -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)

variable {s}
namespace Hub
variable (H : s.Hub)
lemma tinyClash (c : ∀ n, (s.m n).D → ℕ)
    (hc : ∀ n i j, c n i = c n j → (s.m n).v i = (s.m n).v j)
    (hj : ∀ᶠ x in s.ae, H.hot x → c x.1 ((s.m x.1).V.symm x.2) = c x.1 x.2)
    (r : ℕ) : ∀ᶠ x in s.ae, x.2 ∉ (s.m x.1).clash (H.B x.1) (c x.1) r := by
  let J := fun n => (s.m n).jumps (H.B n) (c n)
  have jt : Tendsto (fun n => (J n).card / s.N n) U (𝓝 0) := by
    let p := fun x : s.Pt => x.2 ∈ J x.1
    have h0 : s.pr p = 0 := by
      apply null_iff.mpr
      filter_upwards [hj] with x hx hm
      obtain ⟨_,h,h'⟩ := mem_filter.mp hm
      exact h' (hx ((H.mem _).mp h))
    have h1 := s.limPr p
    rw [h0] at h1
    apply h1.congr'
    refine Eventually.of_forall fun n => ?_
    have e : s.Dset p n = J n := by ext;rw [dmem]
    simp only [e]
  rw [←null_iff]
  apply le_antisymm _ (s.pr0 _)
  let C := 4^(r+(r+r))
  have C0 : (0:ℝ) < C := by unfold C;positivity
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨D,hd⟩ := H.cold.tails (div_pos he C0)
  let q := fun x => ¬ H.hot x ∧ D < s.deg x
  let a := feeSum k r D
  have h1 := ((s.limPr q).add (((H.sparse.add jt).add
    (s.grow.const_div_atTop 2)).const_mul (a:ℝ))).const_mul (C:ℝ)
  rw [add_zero,add_zero,mul_zero,add_zero] at h1
  refine le_trans (le_of_tendsto_of_tendsto (s.limPr _) h1 ?_) ((lt_div_iff₀' C0).mp hd).le
  refine Eventually.of_forall fun n => ?_
  have h2 : s.Dset q n = (s.m n).tail (H.B n) D := by
    ext i
    rw [dmem,Map.tail,mem_filter,and_iff_right (mem_univ _)]
    simp only [H.memB]
    rfl
  have h3 : s.Dset (fun x => x.2 ∈ (s.m x.1).clash (H.B x.1) (c x.1) r) n =
      (s.m n).clash (H.B n) (c n) r := by ext;rw [dmem]
  simp only [h2,h3,←add_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (s.Npos n).le
  unfold C J a
  exact_mod_cast (s.min n).clash_bound (H.B n) (c n) (hc n) r D

lemma singleHub {α : Type} (f : s.Pt → α)
    (hj : ∀ᶠ x in s.ae, H.hot x → f (s.W x) = f x)
    (r : ℕ) : ∀ᶠ x in s.ae, ∀ i : (s.m x.1).D, i ∈ (s.m x.1).atHub (H.B x.1) →
      ∀ j : (s.m x.1).D, j ∈ (s.m x.1).atHub (H.B x.1) → (s.m x.1).Close x.2 r i →
        (s.m x.1).Close x.2 r j → f ⟨x.1,i⟩ = f ⟨x.1,j⟩ := by
  have code (n : ℕ) : ∃ c : (s.m n).D → ℕ, ∀ i j, c i = c j ↔
      (s.m n).v i = (s.m n).v j ∧ f ⟨n,i⟩ = f ⟨n,j⟩ := by
    let g := fun i : (s.m n).D => ((s.m n).v i,f ⟨n,i⟩)
    let e := Fintype.equivFin (Set.range g)
    refine ⟨fun i => (e (Set.rangeFactorization g i)).val,fun i j => ?_⟩
    rw [Fin.val_inj,e.injective.eq_iff,Subtype.ext_iff]
    exact Prod.mk.injEq .. |>.to_iff
  choose c hc using code
  have hb : ∀ᶠ x in s.ae, H.hot x → c x.1 ((s.m x.1).V.symm x.2) = c x.1 x.2 :=
    hj.mono fun x hx h => (hc _ _ _).mpr ⟨orb_p' _ _,hx h⟩
  filter_upwards [H.tinyClash c (fun n i j he => ((hc _ _ _).mp he).1) hb r]
    with x hx i hi j hJ h1 h2
  by_contra hn
  exact hx (mem_filter.mpr ⟨mem_univ _,i,hi,j,hJ,h1,h2,fun e => hn ((hc _ _ _).mp e).2⟩)

lemma representative (x : s.Pt) : ∃ u : (s.m x.1).D, ∀ r, H.near r x →
    u ∈ (s.m x.1).atHub (H.B x.1) ∧ (s.m x.1).Close x.2 r u := by
  by_cases h : ∃ r, H.near r x
  · obtain ⟨u,hu,he⟩ := Map.hood_iff.mp (Nat.find_spec h)
    exact ⟨u,fun _ hr => ⟨hu,he.mono (Nat.find_min' h hr)⟩⟩
  exact ⟨x.2,fun r hr => (h ⟨r,hr⟩).elim⟩
def rep (x : s.Pt) := (H.representative x).choose
def origin (x : s.Pt) : s.Pt := ⟨x.1,H.rep x⟩
lemma origin_hot {x} (h : H.hot x) : H.origin x = x := by
  have e : (s.m x.1).Close x.2 0 (H.rep x) :=
    ((H.representative x).choose_spec 0 (H.inside _ h)).2
  have he : ∀ j, (s.m x.1).Close x.2 0 j → j = x.2 := by intro j hj;cases hj;rfl
  rw [origin,he _ e]
lemma constant {α : Type} (f : s.Pt → α)
    (hj : ∀ᶠ x in s.ae, H.hot x → f (s.W x) = f x)
    (j : s.Sh) (t r : ℕ) (hs : ∀ n i, (s.m n).Close i t (j n i)) :
    ∀ᶠ x in s.ae, H.near r x → f (H.origin (s.move j x)) = f (H.origin x) := by
  filter_upwards [H.singleHub f hj (t+(t+r))] with x hx h
  have he := hs x.1 x.2
  have h' : H.near (t+r) (s.move j x) := H.step h he
  obtain ⟨h1,h2⟩ := (H.representative x).choose_spec _ h
  obtain ⟨h3,h4⟩ := (H.representative (s.move j x)).choose_spec _ h'
  exact hx _ h3 _ h1 (he.trans h4) (h2.mono (by omega))

end Hub

end Batch

end
end Mesh

/-! ## Positions in local coordinates -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)

variable {X : Type} (Z : X → ListL k)
structure Chart where
  f : s.Pt → X → ℂ
  center : ∀ x, z.H.hot x → f x = 0
  rot : ∀ᶠ x in s.ae, z.P x → ∀ t,
    f (s.R x) t * z.pal.u (s.tag x) = f x t + (Z t (s.lab x) : ℂ)
  rev : ∀ᶠ x in s.ae, z.P x → ∀ t, f (s.E x) t = -(f x t + (Z t (s.lab x) : ℂ))

lemma make (hf : ∀ i, z.pal.Fits (Z i)) : Nonempty (z.Chart Z) := by
  obtain ⟨K⟩ := z.cuts
  let A (n) := (s.a n).Frame z.pal Z (z.q n) (K.K n)
  have h : ∀ᶠ n in U, Nonempty (A n) := by
    filter_upwards [s.lateFlat z.pal rfl] with n hn
    exact Data.frame (s.w n).ok.good (s.w n).ok.plane (K.tree n) (z.qR n) (z.qS n)
      hn (Subset.trans subset_union_right (K.cover n)) hf
  let u := fun x : s.Pt => if h : Nonempty (A x.1) then (Classical.choice h).u x.2 else 1
  let d := fun x : s.Pt => if h : Nonempty (A x.1) then (Classical.choice h).x x.2 else 0
  have hg : ∀ᶠ x in s.ae, Nonempty (A x.1) := ae_late (h.mono fun _ hn _ => hn)
  have hp : ∀ᶠ x in s.ae, z.P x →
      d (s.E x) = d (s.R x) ∧ u (s.E x) = -u x ∧ u x ≠ 0 ∧
      u (s.R x) = u x * z.pal.u (s.tag x) ∧
      ∀ t, d (s.R x) t = d x t + (Z t (s.lab x) : ℂ) * u x := by
    filter_upwards [hg,K.few,z.goodAE,s.aeE.eventually z.goodAE,z.flip]
      with x hx hk h1 h2 h3 e
    have hu : (Classical.choice hx).u x.2 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(Classical.choice hx).norm];exact one_ne_zero)
    simp only [d,u,E,R,move,dif_pos hx]
    exact ⟨(Classical.choice hx).pair _ (hk e) (h1.mpr e) (h2.mpr (h3.mpr e)),
      (Classical.choice hx).opp _ (hk e),hu,(Classical.choice hx).rot _,
      (Classical.choice hx).edge _ (h1.mpr e)⟩
  have hw : ∀ᶠ x in s.ae, z.H.hot x → d (s.W x) = d x := by
    filter_upwards [s.aeE.eventually hp,z.flip] with x hx he h'
    simpa only [s.W_eq,s.E2] using ((hx (he.mpr (z.hot h'))).1).symm
  have hr : ∀ᶠ x in s.ae, z.P x → d (z.H.origin (s.R x)) = d (z.H.origin x) :=
    z.localize fun r => z.H.constant d hw (fun n => (s.m n).R) 2 r (fun _ _ => .turn _)
  have he : ∀ᶠ x in s.ae, z.P x → d (z.H.origin (s.E x)) = d (z.H.origin x) :=
    z.localize fun r => z.H.constant d hw (fun n => (s.m n).E) 1 r (fun _ _ => .cross _)
  let f := fun x t => (d x t - d (z.H.origin x) t) / u x
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro x h'
    funext t
    simp [f,z.H.origin_hot h']
  · filter_upwards [hp,hr] with x hx h1 e t
    obtain ⟨_,_,hu,hur,hdl⟩ := hx e
    have hn : z.pal.u (s.tag x) ≠ 0 := norm_ne_zero_iff.mp (by rw [Palette.un];exact one_ne_zero)
    unfold f
    rw [hdl,hur,h1 e]
    field_simp
    ring
  filter_upwards [hp,he] with x hx h1 e t
  obtain ⟨hd,he',hu,_,hdl⟩ := hx e
  unfold f
  rw [hd,hdl,he',h1 e]
  field_simp
  ring

variable {z Z}
namespace Chart
variable (c : z.Chart Z)
lemma spin : ∀ᶠ x in s.ae, z.P x → ∀ t,
    c.f (s.W x) t = -c.f x t / z.pal.u (s.tag (s.E x)) := by
  filter_upwards [c.rev,s.aeE.eventually c.rot,z.flip] with x he hr hf hx t
  apply (eq_div_iff (norm_ne_zero_iff.mp (by rw [Palette.un];exact one_ne_zero))).mpr
  rw [s.W_eq,hr (hf.mpr hx),he hx,s.labE]
  ring
lemma forward : ∀ᶠ x in s.ae, z.P x → ∀ t,
    c.f (s.V x) t = -c.f x t * z.pal.u (s.tag (s.E (s.V x))) := by
  filter_upwards [s.aeV.eventually c.spin,z.spin] with x hw hv hx t
  have he := hw (hv.mpr hx) t
  rw [s.WV,eq_div_iff (norm_ne_zero_iff.mp (by rw [Palette.un];exact one_ne_zero))] at he
  rw [neg_mul,he,neg_neg]
lemma normV : ∀ᶠ x in s.ae, z.P x → ∀ t, ‖c.f (s.V x) t‖ = ‖c.f x t‖ := by
  filter_upwards [c.forward] with x hx e t
  rw [hx e,norm_mul,norm_neg,Palette.un,mul_one]
lemma invV : ∀ᶠ x in s.ae, z.P x → ∀ t, (c.f (s.V x) t = 0 ↔ c.f x t = 0) := by
  filter_upwards [c.normV] with x hx e t
  simp only [←norm_eq_zero (E := ℂ),hx e]

lemma induct (Q : ℕ → (X → ℂ) → Prop) (h0 : Q 0 0)
    (hfix : ∀ r f, Q r f → Q (r+1) f)
    (hE : ∀ r f, Q r f → ∀ i, Q (r+1) (fun t => -(f t + (Z t i : ℂ))))
    (hV : ∀ r f, Q r f → ∀ i, Q (r+1) (fun t => -f t * z.pal.u i))
    (hW : ∀ r f, Q r f → ∀ i, Q (r+1) (fun t => -f t / z.pal.u i))
    (r : ℕ) : ∀ᶠ x in s.ae, z.H.near r x → Q r (c.f x) := by
  induction r with
  | zero =>
    refine Eventually.of_forall fun x hx => ?_
    obtain ⟨u,hu,he⟩ := Map.hood_iff.mp hx
    cases he
    rw [c.center x ((z.H.atB _).mp hu)]
    exact h0
  | succ r ih =>
    have hn : ∀ᶠ x in s.ae, z.H.near r x →
        Q (r+1) (c.f x) ∧ Q (r+1) (c.f (s.E x)) ∧ Q (r+1) (c.f (s.V x)) ∧
        Q (r+1) (c.f (s.W x)) := by
      filter_upwards [ih,z.inside r,c.rev,c.forward,c.spin] with x hx he hr hv hw h
      have h1 := hx h
      have h2 := he h
      rw [funext (hr h2),funext (hv h2),funext (hw h2)]
      exact ⟨hfix _ _ h1,hE _ _ h1 _,hV _ _ h1 _,hW _ _ h1 _⟩
    filter_upwards [s.around hn 1] with x hx h
    obtain ⟨_,u,hu,he⟩ := mem_filter.mp h
    cases he with
    | @move _ y _ he' hs =>
      have hm := hx y (Map.Close.one hs.symm) (mem_filter.mpr ⟨mem_univ _,u,hu,he'⟩)
      rcases x with ⟨n,i⟩
      change (s.m n).stepD y i at hs
      rcases hs with h'|h'|h'|h' <;> rw [h']
      · exact hm.1
      · exact hm.2.1
      · exact hm.2.2.1
      exact hm.2.2.2

lemma tight : s.Tight z.P c.f := by
  let step (S : Finset (X → ℂ)) :=
    S ∪ (S ×ˢ (univ : Finset (Fin k))).image (fun p t => -(p.1 t + (Z t p.2 : ℂ))) ∪
    ((S ×ˢ (univ : Finset (Tag k))).image (fun p t => -p.1 t * z.pal.u p.2) ∪
     (S ×ˢ (univ : Finset (Tag k))).image (fun p t => -p.1 t / z.pal.u p.2))
  let S := Nat.rec (motive := fun _ => Finset (X → ℂ)) {0} (fun _ v => step v)
  have h (r) : ∀ᶠ x in s.ae, z.H.near r x → c.f x ∈ S r := by
    apply c.induct (fun r f => f ∈ S r) (mem_singleton_self _)
    · exact fun _ _ h => mem_union_left _ (mem_union_left _ h)
    · exact fun _ f h i => mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(f,i),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩))
    · exact fun _ f h i => mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨(f,i),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩))
    exact fun _ f h i => mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(f,i),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩))
  intro ε he
  obtain ⟨r,hr⟩ := z.tails he
  refine ⟨S r,lt_of_le_of_lt (pr_drop ?_) hr⟩
  filter_upwards [h r] with x hx h'
  exact ⟨h'.1,mt hx h'.2⟩

lemma limit {Y : Option ℕ → ListL k} (c : z.Chart Y)
    (hy : ∀ i, Tendsto (fun n => Y (some n) i) U (𝓝 (Y none i))) :
    ∀ᶠ x in s.ae, z.P x → Tendsto (fun n => c.f x (some n)) U (𝓝 (c.f x none)) := by
  apply z.localize
  intro r
  refine c.induct (fun _ f => Tendsto (fun n => f (some n)) U (𝓝 (f none)))
    tendsto_const_nhds (fun _ _ h => h) ?_ ?_ ?_ r
  · exact fun _ _ h i => (h.add ((Complex.continuous_ofReal.tendsto _).comp (hy i))).neg
  · exact fun _ _ h _ => h.neg.mul_const _
  exact fun _ _ h _ => h.neg.div_const _

end Chart

end Zone

end Batch

end
end Mesh

/-! ## Choice of longest side and changes of direction -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

open Real
variable {k : ℕ}
lemma peak {ι : Type} [Finite ι] (S : Finset ι) (ne : S.Nonempty) (f : ι → ℕ → ℝ) :
    ∃ i ∈ S, ∀ j ∈ S, ∀ᶠ n in U, f j n ≤ f i n := by
  choose g hg hl using fun n => S.exists_max_image (fun i => f i n) ne
  obtain ⟨i,hi⟩ := finiteU g
  obtain ⟨n,h⟩ := hi.exists
  refine ⟨i,h ▸ hg n,fun j hj => ?_⟩
  filter_upwards [hi] with n hn
  rw [←hn]
  exact hl _ j hj

def orbitT (t : Tag k) : Finset (Tag k) := {t,rotT t,rotT (rotT t)}
lemma orbitTR (t : Tag k) : orbitT (rotT t) = orbitT t := by
  ext i
  simp only [orbitT,mem_insert,mem_singleton,rot3]
  tauto
lemma orbitT_self (t : Tag k) : t ∈ orbitT t := mem_insert_self ..
lemma orbitT_nonempty (t : Tag k) : (orbitT t).Nonempty := ⟨_,orbitT_self _⟩
lemma orbitT_eq {t r : Tag k} (h : r ∈ orbitT t) : orbitT r = orbitT t := by
  simp only [orbitT,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> simp only [orbitTR]
lemma rot_mem {P : Palette k} {t : Tag k} (ht : t ∈ P.S) {r} (h : r ∈ orbitT t) : r ∈ P.S := by
  simp only [orbitT,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> simp only [P.inv,ht]

namespace Batch
variable (s : Batch k)
def len (i : Fin k) (n : ℕ) := (s.a n).L i
def side (t : Tag k) := s.len t.1
def base (t : Tag k) := (peak (orbitT t) (orbitT_nonempty t) s.side).choose
def IsBase (t : Tag k) : Prop := s.base t = t
lemma base_mem (t) : s.base t ∈ orbitT t := (peak (orbitT t) (orbitT_nonempty t) s.side).choose_spec.1
lemma base_eq {r t} (h : r ∈ orbitT t) : s.base r = s.base t := by
  let f (S : Finset (Tag k)) (he : S.Nonempty) := (peak S he s.side).choose
  change f _ (orbitT_nonempty r) = f _ (orbitT_nonempty t)
  congr 1
  exact orbitT_eq h
  exact orbitT_nonempty _
lemma baseR (t) : s.base (rotT t) = s.base t := s.base_eq (by simp [orbitT])
lemma isBase (t) : s.IsBase (s.base t) := s.base_eq (s.base_mem _)
lemma IsBase.long {s : Batch k} {t} (h : s.IsBase t) {r} (ho : r ∈ orbitT t) :
    ∀ᶠ n in U, s.side r n ≤ s.side t n := by
  have hl : ∀ᶠ n in U, s.side r n ≤ s.side (s.base t) n :=
    (peak (orbitT t) (orbitT_nonempty t) s.side).choose_spec.2 r ho
  rwa [show s.base t = t from h] at hl

def wgt (t : Tag k) (n : ℕ) := s.ang n t - s.θ t
def δ (t : Tag k) (n : ℕ) :=
  if s.base t = t then 0 else if s.base t = rotT t then s.wgt (rotT t) n else -s.wgt t n
lemma wgtLim (t) : Tendsto (s.wgt t) U (𝓝 0) := by unfold wgt;simpa using (s.angLim t).sub_const (s.θ t)
lemma deltaLim (t) : Tendsto (s.δ t) U (𝓝 0) := by
  unfold δ
  split_ifs
  · exact tendsto_const_nhds
  · exact s.wgtLim _
  simpa using (s.wgtLim t).neg

lemma wgtSum {t} (h : s.common t) :
    ∀ᶠ n in U, s.wgt t n + s.wgt (rotT t) n + s.wgt (rotT (rotT t)) n = 0 := by
  filter_upwards [s.realize h] with n hn
  unfold wgt
  linarith [hn.sum,s.θsum h]
lemma IsBase.delta {s : Batch k} {t} (b : s.IsBase t) (h : s.common t) :
    ∀ᶠ n in U, s.δ t n = 0 ∧ s.δ (rotT t) n = -s.wgt (rotT t) n ∧
       s.δ (rotT (rotT t)) n = s.wgt t n := by
  filter_upwards [s.wgtSum h] with n hn
  by_cases e : rotT t = t
  · rw [e,e] at hn
    have hz : s.wgt t n = 0 := by linarith
    simp only [e,hz,δ,show s.base t = t from b,if_true,neg_zero,and_self]
  have e' : rotT (rotT t) ≠ t := fun he => e (by rw [←he,rot3,he])
  simp [δ,s.baseR,show s.base t = t from b,Ne.symm e,Ne.symm e',rot3]

lemma cycle_ind {Q : Tag k → Prop} (t) (h : ∀ r, r ∈ orbitT t → s.IsBase r →
    Q r ∧ Q (rotT r) ∧ Q (rotT (rotT r))) : Q t := by
  have ht := h _ (s.base_mem t) (s.isBase _)
  have he := s.base_mem t
  simp only [orbitT,mem_insert,mem_singleton] at he
  rcases he with he|he|he <;> rw [he] at ht
  · exact ht.1
  · exact ht.2.2
  exact ht.2.1

def height (t : Tag k) (n : ℕ) := s.side (rotT t) n * sin (s.ang n (rotT t))
namespace Zone
variable {s} (z : s.Zone)
def roots := z.pal.S.filter s.IsBase
lemma root {t} : t ∈ z.roots ↔ t ∈ z.pal.S ∧ s.IsBase t := mem_filter
lemma rootOf {t} (h : t ∈ z.pal.S) : s.base t ∈ z.roots :=
  z.root.mpr ⟨rot_mem h (s.base_mem t),s.isBase _⟩
lemma someRoot : z.roots.Nonempty := by
  obtain ⟨_,h⟩ := z.existsTag
  exact ⟨_,z.rootOf h⟩

lemma sidePos {t} (h : t ∈ z.pal.S) : ∀ᶠ n in U, 0 < s.side t n :=
  (s.realize (z.common h)).mono fun _ hx => hx.side
lemma angPos {t} (h : t ∈ z.pal.S) : ∀ᶠ n in U, 0 < s.ang n t :=
  (s.realize (z.common h)).mono fun _ hx => hx.pos
lemma alt {t} (h : t ∈ z.pal.S) :
    ∀ᶠ n in U, s.side (rotT (rotT t)) n * sin (s.ang n t) = s.height t n := by
  filter_upwards [s.realize (z.common h)] with n hn
  rw [height,mul_comm,mul_comm (s.side (rotT t) n)]
  exact hn.alt
lemma ht0 {t} (h : t ∈ z.pal.S) : ∀ᶠ n in U, 0 < s.height t n := by
  have h1 := (z.pal.inv _).mpr h
  filter_upwards [s.realize (z.common h),z.sidePos h1,z.angPos h1,
    z.angPos ((z.pal.inv _).mpr h1)] with n hn he ha hb
  exact mul_pos he (sin_pos_of_pos_of_lt_pi ha (by linarith [hn.sum,hn.pos]))
lemma htLe {t} (h : t ∈ z.roots) : ∀ᶠ n in U, s.height t n ≤ s.side t n := by
  obtain ⟨h0,b⟩ := z.root.mp h
  filter_upwards [b.long (r := rotT t) (by simp [orbitT]),z.sidePos ((z.pal.inv _).mpr h0)] with n hn he
  exact (mul_le_of_le_one_right he.le (sin_le_one _)).trans hn

lemma angleDiff {t} (h : t ∈ z.pal.S) :
    ∀ᶠ n in U, s.δ (rotT (rotT t)) n - s.δ t n = s.wgt t n := by
  refine s.cycle_ind (Q := fun t => ∀ᶠ n in U, s.δ (rotT (rotT t)) n - s.δ t n = s.wgt t n) t (fun r hr b => ?_)
  have hc := z.common (rot_mem h hr)
  have he : ∀ᶠ n in U,
      (s.δ (rotT (rotT r)) n - s.δ r n = s.wgt r n) ∧
      (s.δ r n - s.δ (rotT r) n = s.wgt (rotT r) n) ∧
      s.δ (rotT r) n - s.δ (rotT (rotT r)) n = s.wgt (rotT (rotT r)) n := by
    filter_upwards [b.delta hc,s.wgtSum hc] with n hd hsum
    rw [hd.1,hd.2.1,hd.2.2]
    exact ⟨by ring,by ring,by linarith⟩
  exact ⟨he.mono fun _ hi => hi.1,he.mono fun _ hi => hi.2.1,he.mono fun _ hi => hi.2.2⟩
lemma acute {t} (h : t ∈ z.roots) :
    s.θ t < π ∧ s.θ (rotT t) < π := by
  obtain ⟨h0,b⟩ := z.root.mp h
  have h1 := (z.pal.inv _).mpr h0
  have h2 := (z.pal.inv _).mpr h1
  have he : ∀ᶠ n in U, s.ang n t ≤ π/2 ∧ s.ang n (rotT t) ≤ π/2 := by
    filter_upwards [z.sidePos h0,z.sidePos h1,z.sidePos h2,
      b.long (r := rotT t) (by simp [orbitT]),b.long (r := rotT (rotT t)) (by simp [orbitT])]
      with n hp hq hr h1 h2
    change arccos (((s.side t n ^2 + s.side (rotT (rotT t)) n ^2 - s.side (rotT t) n ^2)/2) /
         (s.side t n * s.side (rotT (rotT t)) n)) ≤ π/2 ∧
        arccos (((s.side (rotT t) n ^2 + s.side t n ^2 - s.side (rotT (rotT t)) n ^2)/2) /
         (s.side (rotT t) n * s.side t n)) ≤ π/2
    rw [arccos_le_pi_div_two,arccos_le_pi_div_two]
    constructor <;> apply div_nonneg _ (by positivity) <;> nlinarith
  exact ⟨lt_of_le_of_lt (le_of_tendsto (s.angLim _) (he.mono fun _ e => e.1)) (half_lt_self pi_pos),
    lt_of_le_of_lt (le_of_tendsto (s.angLim _) (he.mono fun _ e => e.2)) (half_lt_self pi_pos)⟩

end Zone

end Batch

end
end Mesh

/-! ## Height and diameter scales -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)

structure Scale where
  H : ℕ → ℝ
  L : ℕ → ℝ
  η : Tag k → ℝ
  Hpos : ∀ᶠ n in U, 0 < H n
  HL : ∀ᶠ n in U, H n ≤ L n
  maxH : ∀ t ∈ z.roots, ∀ᶠ n in U, s.height t n ≤ H n
  hLim : ∀ t ∈ z.roots, Tendsto (fun n => s.height t n / H n) U (𝓝 (η t))
  maxL : ∀ t ∈ z.roots, 0 < η t → ∀ᶠ n in U, s.side t n ≤ L n
  chosen : ∃ t ∈ z.roots, 0 < η t ∧ s.side t = L

lemma scales : Nonempty z.Scale := by
  obtain ⟨i,hi,hi'⟩ := peak z.roots z.someRoot s.height
  let H := s.height i
  have hp : ∀ᶠ n in U, 0 < H n := z.ht0 (z.root.mp hi).1
  let η := fun t => U.limUnder (fun n => s.height t n / H n)
  have tl (t) (ht : t ∈ z.roots) : Tendsto (fun n => s.height t n / H n) U (𝓝 (η t)) := by
    apply limitU (isCompact_Icc (a := 0) (b := 1))
    filter_upwards [hp,hi' t ht,z.ht0 (z.root.mp ht).1] with n hn he hf
    exact ⟨(div_pos hf hn).le,(div_le_one hn).mpr he⟩
  let S := z.roots.filter fun t => 0 < η t
  have h1 : η i = 1 := tendsto_nhds_unique (tl i hi)
    (tendsto_const_nhds.congr' (hp.mono fun _ he => (div_self he.ne').symm))
  have h2 : i ∈ S := mem_filter.mpr ⟨hi,by rw [h1];exact one_pos⟩
  obtain ⟨j,hj,hj'⟩ := peak S ⟨_,h2⟩ s.side
  have hm := mem_filter.mp hj
  refine ⟨⟨H,s.side j,η,hp,?_,hi',tl,fun t ht he => hj' _ (mem_filter.mpr ⟨ht,he⟩),
    j,hm.1,hm.2,rfl⟩⟩
  filter_upwards [z.htLe hi,hj' _ h2] with n h3 h4
  exact h3.trans h4

variable {z}
namespace Scale
variable (a : z.Scale)
def ε (n : ℕ) := a.H n / a.L n
def κ := U.limUnder a.ε
lemma Lpos : ∀ᶠ n in U, 0 < a.L n :=
  (a.Hpos.and a.HL).mono fun _ h => lt_of_lt_of_le h.1 h.2
lemma εpos : ∀ᶠ n in U, 0 < a.ε n :=
  (a.Hpos.and a.Lpos).mono fun _ h => div_pos h.1 h.2
lemma εLim : Tendsto a.ε U (𝓝 a.κ) := by
  apply limitU (isCompact_Icc (a := 0) (b := 1))
  filter_upwards [a.εpos,a.Lpos,a.HL] with n he hn hh
  exact ⟨he.le,(div_le_one hn).mpr hh⟩
lemma κ0 : 0 ≤ a.κ := ge_of_tendsto a.εLim (a.εpos.mono fun _ h => h.le)
lemma η0 {t} (h : t ∈ z.roots) : 0 ≤ a.η t := by
  apply ge_of_tendsto (a.hLim _ h)
  filter_upwards [z.ht0 (z.root.mp h).1,a.Hpos] with n he hn
  exact (div_pos he hn).le

def short (i : Fin k) (n : ℕ) := s.len i n / a.H n
def mid (i : Fin k) (n : ℕ) := s.len i n / a.L n
def ratio (t : Tag k) (n : ℕ) := a.short t.1 n * s.δ t n
def τ (t) := U.limUnder (a.ratio t)
lemma mid_eq (i) : ∀ᶠ n in U, a.mid i n = a.ε n * a.short i n := by
  filter_upwards [a.Hpos] with n hn
  unfold mid short ε
  rw [mul_div_assoc',div_mul_eq_mul_div,mul_comm (a.H n),←div_mul_eq_mul_div,
    mul_div_cancel_right₀ _ hn.ne']
lemma big {t} (h : t ∈ z.roots) (he : 0 < a.η t) {r} (hr : r ∈ orbitT t) :
    ∀ᶠ n in U, a.mid r.1 n ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [z.sidePos (rot_mem (z.root.mp h).1 hr),(z.root.mp h).2.long hr,
    a.maxL _ h he,a.Lpos] with n hn hl hu h'
  exact ⟨(div_pos hn h').le,(div_le_one h').mpr (hl.trans hu)⟩

end Scale

end Zone

end Batch

end
end Mesh

/-! ## First-order changes of the edge directions -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)
open Real
variable {z}
namespace Scale
variable (a : z.Scale)

def Rate (t : Tag k) :=
  Tendsto (a.ratio t) U (𝓝 (a.τ t))
lemma rateAux {t r i : Tag k} (h : t ∈ z.roots) (hi : i ∈ z.pal.S) (ha : s.θ i < π)
    (hprod : ∀ᶠ n in U, s.side r n * sin (s.ang n i) = s.height t n)
    {σ : ℝ} (he : ∀ᶠ n in U, s.δ r n = σ * s.wgt i n) :
    a.Rate r ∧ (a.η t = 0 → a.τ r = 0) := by
  have h1 : Tendsto (fun n => a.short r.1 n * sin (s.ang n i)) U (𝓝 (a.η t)) := by
    apply (a.hLim _ h).congr'
    filter_upwards [hprod] with n hn
    dsimp only [short]
    rw [←hn,div_mul_eq_mul_div]
    rfl
  have hc : ∃ d, Tendsto (a.ratio r) U (𝓝 (a.η t * d)) := by
    rcases (s.θ0 i).eq_or_lt with hi0|hi0
    · have hs := (Real.continuous_sinc.tendsto _).comp (s.angLim i)
      rw [←hi0,sinc_zero] at hs
      refine ⟨σ,?_⟩
      have ht := (h1.div hs one_ne_zero).mul_const σ
      rw [div_one] at ht
      apply ht.congr'
      filter_upwards [he,z.angPos hi,(s.angLim i).eventually (gt_mem_nhds ha)] with n hd hpos hlt
      have hsin := sin_pos_of_pos_of_lt_pi hpos hlt
      simp only [ratio,hd,wgt,←hi0,sub_zero,Pi.div_apply,Function.comp_apply,sinc_of_ne_zero hpos.ne']
      field_simp
    have hs := (Real.continuous_sin.tendsto _).comp (s.angLim i)
    have ht := (h1.div hs (sin_pos_of_pos_of_lt_pi hi0 ha).ne').mul (s.deltaLim r)
    refine ⟨0,?_⟩
    rw [mul_zero] at ht ⊢
    apply ht.congr'
    filter_upwards [hs.eventually (lt_mem_nhds (sin_pos_of_pos_of_lt_pi hi0 ha))]
      with n hn
    simp only [Pi.div_apply,Function.comp_apply] at hn ⊢
    rw [mul_div_cancel_right₀ _ hn.ne']
    rfl
  obtain ⟨d,hd⟩ := hc
  have hl : a.τ r = a.η t * d := hd.limUnder_eq
  exact ⟨by unfold Rate;rw [hl];exact hd,fun hη => by rw [hl,hη,zero_mul]⟩

lemma base0 {t} (h : t ∈ z.roots) : a.τ t = 0 ∧ a.Rate t := by
  have hb := (z.root.mp h).2.delta (z.common (z.root.mp h).1)
  have he : Tendsto (a.ratio t) U (𝓝 0) :=
    tendsto_const_nhds.congr' (hb.mono fun _ he => by simp [ratio,he.1])
  exact ⟨he.limUnder_eq,by unfold Rate τ;rw [he.limUnder_eq];exact he⟩

lemma rates {t} (h : t ∈ z.roots) {r} (hr : r ∈ orbitT t) :
    a.Rate r ∧ (a.η t = 0 → a.τ r = 0) := by
  obtain ⟨h0,b⟩ := z.root.mp h
  have hd := b.delta (z.common h0)
  simp only [orbitT,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact ⟨(a.base0 h).2,fun _ => (a.base0 h).1⟩
  · exact a.rateAux h ((z.pal.inv _).mpr h0) (z.acute h).2
      (Eventually.of_forall fun _ => rfl) (σ := -1)
      (hd.mono fun _ e => by rw [e.2.1,neg_one_mul])
  exact a.rateAux h h0 (z.acute h).1 (z.alt h0) (σ := 1)
    (hd.mono fun _ e => by rw [e.2.2,one_mul])

lemma rate {t} (h : t ∈ z.pal.S) : Tendsto (a.ratio t) U (𝓝 (a.τ t)) :=
  (a.rates (z.rootOf h) (r := t) (by rw [orbitT_eq (s.base_mem t)];exact orbitT_self _)).1
lemma detected {t} (h : t ∈ z.pal.S) (he : a.τ t ≠ 0) :
    ∀ᶠ n in U, a.mid t.1 n ∈ Set.Icc (0:ℝ) 1 := by
  have hr : t ∈ orbitT (s.base t) := by rw [orbitT_eq (s.base_mem t)];exact orbitT_self _
  have hb := z.rootOf h
  exact a.big hb (lt_of_le_of_ne (a.η0 hb) (Ne.symm (mt (a.rates hb hr).2 he))) hr
lemma noRate {t} (h : t ∈ z.pal.S) (he : a.κ ≠ 0) : a.τ t = 0 := by
  by_contra hn
  have hl := limitU (f := a.mid t.1) isCompact_Icc (a.detected h hn)
  have hu := (hl.div a.εLim he).mul (s.deltaLim t)
  rw [mul_zero] at hu
  apply hn
  apply tendsto_nhds_unique (a.rate h)
  apply hu.congr'
  filter_upwards [a.mid_eq t.1,a.εpos] with n hi hp
  simp only [Pi.div_apply,hi,mul_div_cancel_left₀ _ hp.ne',ratio]

end Scale

end Zone

end Batch

end
end Mesh

/-! ## The linearized closure error -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

open Real
variable {k : ℕ}
lemma coeLim {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f U (𝓝 a)) :
    Tendsto (fun n => (f n : ℂ)) U (𝓝 (a : ℂ)) := (Complex.continuous_ofReal.tendsto a).comp h

lemma rotationLimit {r δ : ℕ → ℝ} {t : ℝ} (he : Tendsto δ U (𝓝 0))
    (h : Tendsto (fun n => r n * δ n) U (𝓝 t)) :
    Tendsto (fun n => (r n : ℂ) * (cis (δ n) - 1)) U (𝓝 ((t:ℂ) * Complex.I)) := by
  have h1 : Tendsto (fun n => (δ n : ℂ) * Complex.I) U (𝓝 0) := by
    simpa using (coeLim he).mul_const Complex.I
  have h2 := (continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp 0).differentiableAt).tendsto.comp h1
  rw [dslope_same,(Complex.hasDerivAt_exp _).deriv,Complex.exp_zero] at h2
  have h3 := ((coeLim h).mul_const Complex.I).mul h2
  rw [mul_one] at h3
  apply h3.congr'
  refine Eventually.of_forall fun n => ?_
  have h4 := sub_smul_dslope Complex.exp 0 ((δ n:ℂ)*Complex.I)
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at h4
  simp only [Function.comp_apply,Complex.ofReal_mul,cis,Circle.coe_exp,←h4]
  ring

lemma Realized.closes {u v w α β γ : ℝ} (h : Realized u v w α β γ) :
    (u:ℂ) + v * (-cis (-β)) + w * (-cis α) = 0 := by
  apply Complex.ext <;> simp [cis_eq,-Complex.ofReal_cos,-Complex.ofReal_sin] <;> linarith [h.proj,h.alt]

namespace Batch.Zone
variable {s : Batch k} (z : s.Zone)
lemma trueShape {t} (h : t ∈ z.pal.S) : ∀ᶠ n in U,
    (s.side t n : ℂ) * cis (s.δ t n) +
    (s.side (rotT t) n : ℂ) * cis (s.δ (rotT t) n) * z.pal.u t +
    (s.side (rotT (rotT t)) n : ℂ) * cis (s.δ (rotT (rotT t)) n) * z.pal.v t = 0 := by
  filter_upwards [z.angleDiff h,z.angleDiff ((z.pal.inv _).mpr h),
    s.realize (z.common h)] with n h0 h1 hr
  rw [rot3] at h1
  unfold wgt at h0 h1
  have h2 : cis (s.δ (rotT t) n) * z.pal.u t = cis (s.δ t n) * -cis (-s.ang n (rotT t)) := by
    change cis _ * -cis (-s.θ (rotT t)) = _
    rw [mul_neg,mul_neg,←cis_add,←cis_add]
    congr 2
    linarith
  have h3 : cis (s.δ (rotT (rotT t)) n) * z.pal.v t = cis (s.δ t n) * -cis (s.ang n t) := by
    change cis _ * -cis (s.θ t) = _
    rw [mul_neg,mul_neg,←cis_add,←cis_add]
    congr 2
    linarith
  rw [mul_assoc _ _ (z.pal.u t),h2,mul_assoc _ _ (z.pal.v t),h3]
  have e : (s.side t n : ℂ) + s.side (rotT t) n * -cis (-s.ang n (rotT t)) +
      s.side (rotT (rotT t)) n * -cis (s.ang n t) = 0 := hr.closes
  linear_combination cis (s.δ t n) * e
end Batch.Zone

def Palette.close (p : Palette k) (b : Tag k → ℂ) (t : Tag k) :=
  b t + b (rotT t) * p.u t + b (rotT (rotT t)) * p.v t
namespace Batch.Zone.Scale
variable {s : Batch k} {z : s.Zone} (a : z.Scale)
def bump (t : Tag k) (n : ℕ) := (a.short t.1 n:ℂ) * (cis (s.δ t n) - 1)
lemma bumpLim {t} (h : t ∈ z.pal.S) :
    Tendsto (a.bump t) U (𝓝 ((a.τ t:ℂ)*Complex.I)) :=
  rotationLimit (s.deltaLim t) (a.rate h)
lemma residual {t} (h : t ∈ z.pal.S) : Tendsto
    (fun n => z.pal.err (fun i => a.short i n) t) U
    (𝓝 (-z.pal.close (fun r => (a.τ r:ℂ)*Complex.I) t)) := by
  have h1 := (z.pal.inv _).mpr h
  have h2 := (z.pal.inv _).mpr h1
  apply (((a.bumpLim h).add ((a.bumpLim h1).mul_const (z.pal.u t))).add
    ((a.bumpLim h2).mul_const (z.pal.v t))).neg.congr'
  filter_upwards [z.trueShape h] with n hn
  have e := congrArg (fun x => x / (a.H n:ℂ)) hn
  simp only [zero_div] at e
  simp only [Palette.err,bump,short,Complex.ofReal_div]
  simp only [side,rotT] at e ⊢
  linear_combination -e
end Batch.Zone.Scale

end
end Mesh

/-! ## Lifting convergent residuals in finite dimension -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

variable {k : ℕ}

def HasLim (f : ℕ → ℝ) := ∃ c, Tendsto f U (𝓝 c)
lemma HasLim.lim {f} (h : HasLim f) : Tendsto f U (𝓝 (U.limUnder f)) := tendsto_nhds_limUnder h
lemma escape {f : ℕ → ℝ} (p : ∀ᶠ n in U, 0 < f n) (h : ¬HasLim f) :
    Tendsto f U atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  rcases eitherU (fun n => f n ≤ b) with e|e
  · exact (h ⟨_,limitU (f := f) (isCompact_Icc (a := 0) (b := b))
      ((p.and e).mono fun n he => ⟨he.1.le,he.2⟩)⟩).elim
  exact e.mono fun n he => le_of_not_ge he

/- Finite-dimensional lifting on the range, cf. LinearScales in note 2784074. -/
lemma liftLimit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) {x : ℕ → E} {y : F} (h : Tendsto (fun n => A (x n)) U (𝓝 y)) :
    ∃ (g : ℕ → E) (b : E), Tendsto g U (𝓝 b) ∧ (∀ n, A (g n) = A (x n)) ∧ A b = y := by
  obtain ⟨B,hB⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have h1 : Function.LeftInverse A.rangeRestrict B := LinearMap.congr_fun hB
  have hy : y ∈ A.range := A.range.closed_of_finiteDimensional.mem_of_tendsto h
    (Eventually.of_forall fun n => ⟨x n,rfl⟩)
  let w : A.range := ⟨y,hy⟩
  have hl : Tendsto (fun n => A.rangeRestrict (x n)) U (𝓝 w) := tendsto_subtype_rng.mpr h
  exact ⟨fun n => B (A.rangeRestrict (x n)),B w,
    (B.continuous_of_finiteDimensional.tendsto _).comp hl,
    fun n => congrArg Subtype.val (h1 (A.rangeRestrict (x n))),congrArg Subtype.val (h1 w)⟩

namespace Palette
variable (p : Palette k)
def system (f : Fin k → Prop) :
    ListL k →ₗ[ℝ] ((Tag k → ℂ) × ListL k) where
  toFun z := (fun t => if t ∈ p.S then p.err z t else 0,fun i => if f i then z i else 0)
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
    · by_cases h : i ∈ p.S <;> simp [h,err]
      ring
    by_cases h : f i <;> simp [h]
  map_smul' c x := by
    apply Prod.ext <;> funext i <;> simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    · by_cases h : i ∈ p.S <;> simp [h,err,Complex.real_smul]
      ring
    by_cases h : f i <;> simp [h]

theorem correct (x : ℕ → ListL k) (f : Fin k → Prop)
    (hf : ∀ i, f i → HasLim (fun n => x n i))
    (c : Tag k → ℂ) (h : ∀ t ∈ p.S, Tendsto (fun n => p.err (x n) t) U (𝓝 (c t))) :
    ∃ (g : ℕ → ListL k) (b : ListL k), Tendsto g U (𝓝 b) ∧
      (∀ n, p.Fits (x n - g n)) ∧ (∀ n i, f i → g n i = x n i) ∧
      ∀ t ∈ p.S, p.err b t = c t := by
  let y := fun t => if t ∈ p.S then c t else 0
  let w := fun i => if f i then U.limUnder (fun n => x n i) else 0
  have h1 : Tendsto (fun n => (p.system f (x n)).1) U (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro t
    by_cases ht : t ∈ p.S
    · simpa only [system,LinearMap.coe_mk,AddHom.coe_mk,if_pos ht,y] using h t ht
    simp [system,ht,y]
  have h2 : Tendsto (fun n => (p.system f (x n)).2) U (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : f i
    · simpa only [system,LinearMap.coe_mk,AddHom.coe_mk,if_pos hi,w] using (hf i hi).lim
    simp [system,hi,w]
  obtain ⟨g,b,tg,he,hb⟩ := liftLimit (p.system f) (x := x) (h1.prodMk_nhds h2)
  refine ⟨g,b,tg,?_,?_,?_⟩
  · intro n t ht
    have h0 : p.system f (x n - g n) = 0 := by rw [map_sub,he,sub_self]
    simpa [system,ht] using congrFun (congrArg Prod.fst h0) t
  · intro n i hi
    simpa [system,hi] using congrFun (congrArg Prod.snd (he n)) i
  intro t ht
  simpa [system,ht,y] using congrFun (congrArg Prod.fst hb) t

theorem retain (x : ℕ → ListL k) (f : Fin k → Prop)
    (hf : ∀ i, f i → HasLim (fun n => x n i)) (h : ∀ n, p.Fits (x n)) :
    ∃ (g : ℕ → ListL k) (b : ListL k), Tendsto g U (𝓝 b) ∧
      (∀ n, p.Fits (g n)) ∧ p.Fits b ∧ ∀ n i, f i → g n i = x n i := by
  obtain ⟨g,b,tg,he,hf',hb⟩ := p.correct x f hf (fun _ => 0)
    (fun t ht => tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n t ht).symm))
  refine ⟨g,b,tg,?_,hb,hf'⟩
  intro n t ht
  have e := he n t ht
  have hl := h n t ht
  simp only [err,Pi.sub_apply,Complex.ofReal_sub] at e hl ⊢
  linear_combination hl - e

variable {p} {x y : ListL k}
lemma Fits.plus (h : p.Fits x) (g : p.Fits y) : p.Fits (x+y) := by
  intro t ht
  have a := h t ht
  have b := g t ht
  simp only [err,Pi.add_apply,Complex.ofReal_add] at a b ⊢
  linear_combination a + b
lemma Fits.scale (h : p.Fits x) (c : ℝ) : p.Fits (c • x) := by
  intro t ht
  have a := h t ht
  simp only [err,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul] at a ⊢
  linear_combination (c:ℂ)*a
lemma fitsZero (p : Palette k) : p.Fits 0 := by intro t _;simp [err]

end Palette

end
end Mesh

/-! ## Correcting lengths and retaining the bounded coordinates -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)
open Real
variable {z}
namespace Scale
variable (a : z.Scale)

structure Fix where
  ρ : ℕ → ListL k
  Λ : ListL k
  lim : Tendsto ρ U (𝓝 Λ)
  fit : ∀ n, z.pal.Fits ((fun i => a.short i n) - ρ n)
  keep : ∀ n i, HasLim (a.short i) → ρ n i = a.short i n
  err : ∀ t ∈ z.pal.S,
    z.pal.err Λ t = -z.pal.close (fun r => (a.τ r:ℂ)*Complex.I) t

lemma fixable : Nonempty a.Fix := by
  obtain ⟨ρ,Λ,h1,h2,h3,h4⟩ := z.pal.correct (fun n i => a.short i n)
    (fun i => HasLim (a.short i)) (fun _ h => h)
    (fun t => -z.pal.close (fun r => (a.τ r:ℂ)*Complex.I) t) (fun _ h => a.residual h)
  exact ⟨⟨ρ,Λ,h1,h2,h3,h4⟩⟩

variable {a}
namespace Fix
variable (b : a.Fix)
def V (t : Tag k) := (a.τ t : ℂ) - (b.Λ t.1 : ℂ) * Complex.I
lemma closure {t} (h : t ∈ z.pal.S) : z.pal.close b.V t = 0 := by
  have he := b.err t h
  simp only [Palette.close,Palette.err,V] at he ⊢
  have h1 := Complex.I_mul_I
  linear_combination (norm := (simp only [rotT];ring)) -Complex.I*he +
    ((a.τ t : ℂ) + (a.τ (rotT t) : ℂ)*z.pal.u t +
      (a.τ (rotT (rotT t)) : ℂ)*z.pal.v t) * h1

lemma keeps {i} {r} (h : Tendsto (a.short i) U (𝓝 r)) : b.Λ i = r := by
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp b.lim i)
  exact h.congr' (Eventually.of_forall fun n => (b.keep n _ ⟨r,h⟩).symm)
def baseVec : ListL k := if a.κ = 0 then 0 else b.Λ
lemma baseFit : z.pal.Fits b.baseVec := by
  unfold baseVec
  split
  · exact z.pal.fitsZero
  next hn =>
    intro t ht
    have h1 := (z.pal.inv _).mpr ht
    rw [b.err _ ht]
    simp [Palette.close,a.noRate ht hn,a.noRate h1 hn,a.noRate ((z.pal.inv _).mpr h1) hn]
def adjusted (n : ℕ) := a.ε n • (((fun i => a.short i n) - b.ρ n) + b.baseVec)
lemma adjFit (n) : z.pal.Fits (b.adjusted n) := ((b.fit n).plus b.baseFit).scale _

lemma adjLim {i : Fin k} {r : ℝ} (h : Tendsto (a.mid i) U (𝓝 r)) :
    Tendsto (fun n => b.adjusted n i) U (𝓝 r) := by
  have hl := h.add (a.εLim.mul ((tendsto_pi_nhds.mp b.lim i).neg.add_const (b.baseVec i)))
  have h0 : a.κ * (-b.Λ i + b.baseVec i) = 0 := by
    unfold baseVec
    split
    · rw [‹a.κ = 0›,zero_mul]
    simp
  rw [h0,add_zero] at hl
  apply hl.congr'
  filter_upwards [a.mid_eq i] with n hn
  simp only [adjusted,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,hn]
  ring

structure Retain where
  Y : ℕ → ListL k
  y : ListL k
  lim : Tendsto Y U (𝓝 y)
  fit : ∀ n, z.pal.Fits (Y n)
  fit0 : z.pal.Fits y
  keep : ∀ n i, HasLim (a.mid i) → Y n i = b.adjusted n i

lemma retain : Nonempty b.Retain := by
  obtain ⟨Y,y,hl,hf,h0,hk⟩ := z.pal.retain b.adjusted (fun i => HasLim (a.mid i))
    (fun _ ⟨r,hr⟩ => ⟨r,b.adjLim hr⟩) b.adjFit
  exact ⟨⟨Y,y,hl,hf,h0,hk⟩⟩

variable {b}
namespace Retain
variable (c : b.Retain)
lemma onMid {i r} (h : Tendsto (a.mid i) U (𝓝 r)) : c.y i = r := by
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp c.lim i)
  exact (b.adjLim h).congr' (Eventually.of_forall fun n => (c.keep n _ ⟨r,h⟩).symm)
lemma midLim {i} (h : HasLim (a.mid i)) : Tendsto (a.mid i) U (𝓝 (c.y i)) := by
  rw [c.onMid h.lim]
  exact h.lim
lemma onShort {i} (h : HasLim (a.short i)) : c.y i = a.κ * b.Λ i := by
  rw [b.keeps h.lim]
  apply c.onMid
  exact (a.εLim.mul h.lim).congr' ((a.mid_eq i).mono fun _ e => e.symm)

lemma boost {t} (h : t ∈ z.pal.S) : Tendsto
    (fun n => (s.δ t n / a.ε n) * c.Y n t.1) U (𝓝 (a.τ t)) := by
  by_cases hm : HasLim (a.mid t.1)
  · have hl := (a.rate h).add ((s.deltaLim t).mul
      ((tendsto_pi_nhds.mp b.lim t.1).neg.add_const (b.baseVec t.1)))
    rw [zero_mul,add_zero] at hl
    apply hl.congr'
    filter_upwards [a.εpos] with n hn
    simp only [c.keep n _ hm,adjusted,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,ratio]
    field_simp
    ring
  have h0 : a.τ t = 0 := by
    by_contra hn
    exact hm ⟨_,limitU isCompact_Icc (a.detected h hn)⟩
  have hp : ∀ᶠ n in U, 0 < a.mid t.1 n :=
    ((z.sidePos h).and a.Lpos).mono fun n he => div_pos he.1 he.2
  have hinv := (escape hp hm).inv_tendsto_atTop
  have hl := ((a.rate h).mul hinv).mul (tendsto_pi_nhds.mp c.lim t.1)
  rw [mul_zero,zero_mul] at hl
  rw [h0]
  apply hl.congr'
  filter_upwards [hp,a.mid_eq t.1] with n hn he
  rw [he] at hn
  have hu := (mul_ne_zero_iff.mp hn.ne')
  simp only [Pi.inv_apply,he,ratio]
  field_simp [hu.1,hu.2]
lemma fixedBoost {t} (h : t ∈ z.pal.S) (hy : c.y t.1 ≠ 0) :
    Tendsto (fun n => s.δ t n / a.ε n) U (𝓝 (a.τ t / c.y t.1)) := by
  have hc := tendsto_pi_nhds.mp c.lim t.1
  apply ((c.boost h).div hc hy).congr'
  filter_upwards [hc.eventually (isOpen_ne.mem_nhds hy)] with n hn
  simp only [Pi.div_apply,mul_div_cancel_right₀ _ hn]

end Retain

end Fix

end Scale

end Zone

end Batch

end
end Mesh

/-! ## A uniform signed contribution formula -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)
open Real
variable {z}
namespace Scale
variable (a : z.Scale)

lemma heightEq {t} (h : t ∈ z.roots) :
    Tendsto (fun n => a.short (rotT t).1 n * sin (s.ang n (rotT t))) U (𝓝 (a.η t)) := by
  simp only [short,div_mul_eq_mul_div]
  exact a.hLim _ h
lemma uIm (t) : (z.pal.u t).im = sin (s.θ (rotT t)) := by
  change (-cis (-s.θ (rotT t))).im = _
  simp [cis_eq,-Complex.ofReal_sin,-Complex.ofReal_cos]
lemma smallPair {t} (h : t ∈ z.roots) (hu : (z.pal.u t).im ≠ 0) :
    HasLim (a.short (rotT t).1) := by
  rw [uIm] at hu
  have ht := Real.continuous_sin.continuousAt.tendsto.comp (s.angLim (rotT t))
  refine ⟨a.η t / sin (s.θ (rotT t)),?_⟩
  apply ((a.heightEq h).div ht hu).congr'
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hu)] with n hn
  simp only [Pi.div_apply,Function.comp_apply] at hn ⊢
  rw [mul_div_cancel_right₀ _ hn]

variable {a}
namespace Fix
variable (b : a.Fix)
lemma vertical {t} (h : t ∈ z.roots) :
    (b.V (rotT t) * z.pal.u t).re = a.η t := by
  have ht := (z.root.mp h).1
  have hi := (z.pal.inv _).mpr ht
  let i := (rotT t).1
  have hl := ((a.bumpLim hi).add (coeLim (tendsto_pi_nhds.mp b.lim i))).mul_const (z.pal.u t)
  have lim := (Complex.continuous_im.tendsto _).comp hl
  have hd := (z.root.mp h).2.delta (z.common ht)
  have he : (((a.τ (rotT t) : ℂ)*Complex.I + (b.Λ i : ℂ))* z.pal.u t).im = a.η t := by
    apply tendsto_nhds_unique lim
    apply (a.heightEq h).congr'
    filter_upwards [hd] with n hn
    have h1 : ((b.ρ n i:ℂ) * z.pal.u t).im = ((a.short i n:ℂ) * z.pal.u t).im := by
      by_cases hu : (z.pal.u t).im = 0
      · simp [hu]
      rw [b.keep n i (a.smallPair h hu)]
    have h2 : cis (s.δ (rotT t) n) * z.pal.u t = -cis (-s.ang n (rotT t)) := by
      change cis _ * -cis (-s.θ (rotT t)) = _
      rw [hn.2.1,wgt,mul_neg,←cis_add,show -(s.ang n (rotT t) - s.θ (rotT t)) +
        -s.θ (rotT t) = -s.ang n (rotT t) by ring]
    change a.short i n * sin _ = ((a.bump (rotT t) n + (b.ρ n i:ℂ))*z.pal.u t).im
    rw [add_mul,Complex.add_im,h1,←Complex.add_im,←add_mul,bump]
    change a.short i n * sin _ =
      (((a.short i n:ℂ) * (cis _ - 1) + a.short i n)*z.pal.u t).im
    rw [mul_sub,mul_one,sub_add_cancel,mul_assoc,h2]
    simp [cis_eq,-Complex.ofReal_sin,-Complex.ofReal_cos]
  unfold V
  simp [i] at he ⊢
  linarith

variable {b}
namespace Retain
variable (c : b.Retain)
lemma nextHeight {t} (h : t ∈ z.roots) :
    c.y (rotT t).1 * (z.pal.u t).im = a.κ * a.η t := by
  by_cases hm : HasLim (a.mid (rotT t).1)
  · rw [uIm]
    apply tendsto_nhds_unique ((c.midLim hm).mul
      (Real.continuous_sin.continuousAt.tendsto.comp (s.angLim (rotT t))))
    apply (a.εLim.mul (a.heightEq h)).congr'
    filter_upwards [a.mid_eq (rotT t).1] with n hn
    simp only [hn,Function.comp_apply,mul_assoc]
  have hu : (z.pal.u t).im = 0 := by
    by_contra hu
    obtain ⟨r,hr⟩ := a.smallPair h hu
    exact hm ⟨_,(a.εLim.mul hr).congr' ((a.mid_eq _).mono fun _ e => e.symm)⟩
  have hh : a.η t = 0 := by
    by_contra he
    have hl := a.big h (lt_of_le_of_ne (a.η0 h) (Ne.symm he)) (r := rotT t) (by simp [orbitT])
    exact hm ⟨_,limitU isCompact_Icc hl⟩
  rw [hu,hh,mul_zero,mul_zero]

lemma mainPair {t} (h : t ∈ z.roots) (he : 0 < a.η t) :
    0 ≤ c.y t.1 ∧ 0 ≤ a.κ * b.Λ t.1 := by
  have ht := a.big h he (orbitT_self _)
  have hm : HasLim (a.mid t.1) := ⟨_,limitU isCompact_Icc ht⟩
  have hy : 0 ≤ c.y t.1 := ge_of_tendsto (c.midLim hm) (ht.mono fun _ he => he.1)
  refine ⟨hy,?_⟩
  by_cases hk : a.κ = 0
  · rw [hk,zero_mul]
  have hh : HasLim (a.short t.1) := by
    refine ⟨c.y t.1 / a.κ,?_⟩
    apply ((c.midLim hm).div a.εLim hk).congr'
    filter_upwards [a.εpos,a.mid_eq t.1] with n hp hn
    simp only [Pi.div_apply,hn,mul_div_cancel_left₀ _ hp.ne']
  rw [←c.onShort hh]
  exact hy

def gain (t : Tag k) :=
  ((b.V (rotT t) * z.pal.u t).re * c.y t.1 -
     ((b.V t).re * (c.y (rotT t).1 * (z.pal.u t).re) +
       (b.V t).im * (c.y (rotT t).1 * (z.pal.u t).im))) / 2
lemma value {t} (h : t ∈ z.roots) :
    c.gain t = (c.y t.1 + a.κ * b.Λ t.1) * a.η t / 2 := by
  rw [gain,b.vertical h,c.nextHeight h]
  simp only [V,(a.base0 h).1,Complex.ofReal_zero,zero_sub,Complex.neg_re,Complex.neg_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re]
  ring
lemma gain0 {t} (h : t ∈ z.roots) : 0 ≤ c.gain t := by
  rw [c.value h]
  rcases (a.η0 h).eq_or_lt with e|e
  · rw [←e,mul_zero,zero_div]
  obtain ⟨h1,h2⟩ := c.mainPair h e
  exact div_nonneg (mul_nonneg (add_nonneg h1 h2) e.le) (by norm_num)
lemma gainPos : ∃ t ∈ z.roots, 0 < c.gain t := by
  obtain ⟨t,ht,he,hL⟩ := a.chosen
  have hy : c.y t.1 = 1 := by
    apply c.onMid
    apply tendsto_const_nhds.congr'
    filter_upwards [a.Lpos] with n hn
    change 1 = s.side t n / a.L n
    rw [hL,div_self hn.ne']
  refine ⟨t,ht,?_⟩
  rw [c.value ht,hy]
  exact div_pos (mul_pos (add_pos_of_pos_of_nonneg one_pos (c.mainPair ht he).2) he)
    (by norm_num)
end Retain

end Fix

end Scale

end Zone

end Batch

end
end Mesh

/-! ## Bounded radial tests -/

-- Adapted from RadialTest.lean, Cameron-Lyons, LTS note 2784074.
/-!
# Bounded tests and removal of the cutoff

The parameter a is the reciprocal radius 1/R, so the value a = 0
corresponds to the unbounded midpoint. The identities need no positive
lower bound on the lengths of the sides.
-/

namespace RadialTest
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def w (a : ℝ) (x : E) := 1 / (1 + (a * ‖x‖)^2)
noncomputable def f (a : ℝ) (x : E) := w a x * ‖x‖^2 / 2

theorem wp (a : ℝ) (x : E) : 0 < w a x := by
  unfold w
  positivity

theorem wu (a : ℝ) (x : E) : w a x ≤ 1 := by
  unfold w
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * ‖x‖)]

theorem reduce (a : ℝ) (x : E) : w a x * (a * ‖x‖) ≤ 1 / 2 := by
  unfold w
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 - a * ‖x‖)]

theorem nonneg (a : ℝ) (x : E) : 0 ≤ f a x :=
  div_nonneg (mul_nonneg (wp _ _).le (sq_nonneg _)) (by norm_num)

/-- The upper bound a² f ≤ 1/2. -/
theorem bounded (a : ℝ) (x : E) : a^2 * f a x ≤ 1/2 := by
  unfold f w
  have hd : 0 < 1 + (a * ‖x‖)^2 := by positivity
  field_simp
  nlinarith

theorem product_le {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    w a x * w a y * (a * ‖x‖) ≤ 1/2 := by
  calc
    _ ≤ w a x * 1 * (a * ‖x‖) := by
      have := wp a x
      gcongr
      exact wu a y
    _ ≤ 1/2 := by simpa only [mul_one] using reduce a x

theorem diff_weight {a : ℝ} (ha : 0 ≤ a) (x y : E) : |w a x - w a y| ≤ a * ‖x-y‖ := by
  have hx := wp a x
  have hy := wp a y
  have fac : w a x - w a y =
      (w a x * w a y * (a*‖x‖) + w a y * w a x * (a*‖y‖)) * (a * (‖y‖-‖x‖)) := by
    have dx : 0 < 1 + (a * ‖x‖)^2 := by positivity
    have dy : 0 < 1 + (a * ‖y‖)^2 := by positivity
    unfold w
    field_simp
    ring
  rw [fac, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ w a x * w a y * (a*‖x‖) + w a y * w a x * (a*‖y‖)),
    abs_mul, abs_of_nonneg ha, abs_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show w a x * w a y * (a*‖x‖) + w a y * w a x * (a*‖y‖) ≤ 1 by
      linarith only [product_le ha x y,product_le ha y x]) (by positivity))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) ha

variable [InnerProductSpace ℝ E]

noncomputable def G (a : ℝ) (x y : E) := (w a x * w a y / 2) • (x+y)

theorem identity (a : ℝ) (x y : E) : f a y - f a x = ⟪y-x,G a x y⟫ := by
  unfold f G w
  rw [real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
  have hx : 0 < 1 + (a * ‖x‖)^2 := by positivity
  have hy : 0 < 1 + (a * ‖y‖)^2 := by positivity
  field_simp
  ring

theorem symmetric (a : ℝ) (x y : E) : G a x y = G a y x := by
  unfold G
  rw [mul_comm, add_comm]

theorem zero (a : ℝ) : f a (0 : E) = 0 ∧ G a (0 : E) 0 = 0 := by
  simp [f,G]

theorem endpoint (x y : E) : G 0 x y = (1/2 : ℝ) • (x+y) := by
  simp [G,w]

theorem continuous (a : ℝ) (x y : E) :
    ContinuousAt (fun u : ℝ × E × E => G u.1 u.2.1 u.2.2) (a,x,y) := by
  unfold G w
  fun_prop (disch := positivity)

theorem G_bound {a : ℝ} (ha : 0 ≤ a) (x y : E) : a * ‖G a x y‖ ≤ 1/2 := by
  have hx := wp a x
  have hy := wp a y
  have hn : 0 ≤ w a x * w a y / 2 := by positivity
  unfold G
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_add_le x y) hn) ha)
  linarith only [product_le ha x y, product_le ha y x]

/-- Uniform in a, even when the positions are arbitrarily far from zero. -/
theorem uniform {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    ‖G a x y - G a x x‖ ≤ ‖x-y‖ := by
  have hx := wp a x
  have hy := wp a y
  have hxy : w a x * w a y / 2 ≤ 1/2 := by
    have h := mul_le_mul (wu a x) (wu a y) hy.le zero_le_one
    linarith
  rw [show G a x y - G a x x = (w a x * w a y / 2) • (y-x) +
        (w a x * (w a y - w a x)) • x by unfold G; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ w a x * w a y / 2),
      abs_mul, abs_of_pos hx, abs_sub_comm (w a y), norm_sub_rev]
  have h₁ := mul_le_mul_of_nonneg_right hxy (norm_nonneg (x-y))
  have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (diff_weight ha x y) hx.le) (norm_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right (reduce a x) (norm_nonneg (x-y))
  linarith only [h₁,h₂,h₃]

theorem pair_difference {a : ℝ} (ha : 0 ≤ a) (x y z : E) :
    ‖G a x y - G a z x‖ ≤ ‖x-y‖ + ‖x-z‖ := by
  rw [symmetric a z x]
  have t := norm_sub_le_norm_sub_add_norm_sub (G a x y) (G a x x) (G a x z)
  rw [norm_sub_rev (G a x x)] at t
  exact t.trans (add_le_add (uniform ha x y) (uniform ha x z))

end RadialTest

namespace RadialTest
open scoped RealInnerProductSpace

open Filter Topology

structure Triangle (E : Type*) [NormedAddCommGroup E] where
  x : E
  y : E
  z : E
  u : E
  v : E
  w : E
  closed : u + v + w = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def limits (T : Triangle E) (D : ℝ) : Prop :=
  ‖T.u‖ ≤ D ∧ ‖T.v‖ ≤ D ∧ ‖T.w‖ ≤ D ∧
  ‖T.x-T.y‖ ≤ D ∧ ‖T.y-T.z‖ ≤ D ∧ ‖T.z-T.x‖ ≤ D

noncomputable def test (a : ℝ) (T : Triangle E) :=
  ⟪T.u, G a T.x T.y⟫ + ⟪T.v, G a T.y T.z⟫ + ⟪T.w, G a T.z T.x⟫

theorem subtract_common (a : ℝ) (T : Triangle E) :
    test a T =
      ⟪T.u,G a T.x T.y - G a T.y T.z⟫ + ⟪T.w,G a T.z T.x - G a T.y T.z⟫ := by
  have hc : ⟪T.u + T.v + T.w, G a T.y T.z⟫ = 0 := by rw [T.closed, inner_zero_left]
  rw [inner_add_left, inner_add_left] at hc
  unfold test
  rw [inner_sub_right, inner_sub_right]
  linarith only [hc]

/-- A deterministic bound, independent of the norms of the positions. -/
theorem domination {a D : ℝ} (ha : 0 ≤ a) (T : Triangle E) (h : limits T D) :
    ‖test a T‖ ≤ 4*D^2 := by
  obtain ⟨hu,_,hw,hxy,hyz,hzx⟩ := h
  have hD : 0 ≤ D := (norm_nonneg _).trans hu
  have dl : ‖G a T.x T.y - G a T.y T.z‖ ≤ D+D := by
    rw [norm_sub_rev]
    have r := pair_difference ha T.y T.z T.x
    rw [norm_sub_rev T.y T.x] at r
    exact r.trans (add_le_add hyz hxy)
  have dr : ‖G a T.z T.x - G a T.y T.z‖ ≤ D+D := by
    have r := pair_difference ha T.z T.x T.y
    rw [norm_sub_rev T.z T.y] at r
    exact r.trans (add_le_add hzx hyz)
  rw [subtract_common]
  apply (norm_add_le _ _).trans
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) T.u _).trans
    (mul_le_mul hu dl (norm_nonneg _) hD)
  have h₂ := (norm_inner_le_norm (𝕜 := ℝ) T.w _).trans
    (mul_le_mul hw dr (norm_nonneg _) hD)
  exact (add_le_add h₁ h₂).trans (by linarith only)

theorem test_limit (T : Triangle E) : ContinuousAt (fun a => test a T) 0 := by
  unfold test G w
  fun_prop (disch := positivity)

end RadialTest

namespace RadialTest
open scoped RealInnerProductSpace

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
noncomputable def masked (a : ℝ) (x X : E) : ℝ := if x = 0 then 0 else f a X

theorem masked_limit {X : ℕ → E} {x : E} (a : ℝ) (h : Tendsto X Mesh.U (𝓝 x)) :
    Tendsto (fun n => masked a x (X n)) Mesh.U (𝓝 (f a x)) := by
  by_cases hx : x = 0
  · subst x
    simp [masked, (zero (E:=E) a).1]
  have c : ContinuousAt (fun y : E => f a y) x := by
    unfold f w
    fun_prop (disch := positivity)
  simpa [masked,hx,Function.comp_def] using c.tendsto.comp h

/-- Edgewise passage to the angular limit. The scaled change q can
diverge on a collapsed edge, even though q times its length converges. -/
theorem side_limit (a : ℝ) (u : E)
    {X Y : ℕ → E} {x y : E} (hx : Tendsto X Mesh.U (𝓝 x)) (hy : Tendsto Y Mesh.U (𝓝 y))
    {d q : ℕ → ℝ} {L t : ℝ} (hXY : ∀ n, Y n - X n = d n • u)
    (hxy : y-x = L • u)
    (hd : Tendsto (fun n => q n * d n) Mesh.U (𝓝 t))
    (hL : L ≠ 0 → Tendsto (fun n => q n * L) Mesh.U (𝓝 t)) :
    Tendsto (fun n => q n * (masked a y (Y n) - masked a x (X n))) Mesh.U
      (𝓝 (t * ⟪u, G a x y⟫)) := by
  by_cases h : L = 0
  · rw [h,zero_smul] at hxy
    have heq := sub_eq_zero.mp hxy
    subst y
    by_cases he : x = 0
    · subst x
      simp [masked, (zero (E:=E) a).2]
    have ht : Tendsto (fun n => (a,X n,Y n)) Mesh.U (𝓝 (a,x,x)) :=
      tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds hy)
    have hg : Tendsto (fun n => G a (X n) (Y n)) Mesh.U (𝓝 (G a x x)) := by
      simpa only [Function.comp_def] using (continuous a x x).tendsto.comp ht
    have hin : Tendsto (fun n => ⟪u,G a (X n) (Y n)⟫) Mesh.U (𝓝 ⟪u,G a x x⟫) :=
      (tendsto_const_nhds (x := u)).inner hg
    apply (hd.mul hin).congr'
    refine Eventually.of_forall fun n => ?_
    simp only [masked, if_neg he, identity, hXY, real_inner_smul_left, mul_assoc]
  have hq : Tendsto q Mesh.U (𝓝 (t/L)) := by
    simpa only [mul_div_cancel_right₀ _ h] using (hL h).div_const L
  have hm := hq.mul ((masked_limit a hy).sub (masked_limit a hx))
  rw [identity,hxy,real_inner_smul_left,← mul_assoc,div_mul_cancel₀ _ h] at hm
  exact hm

end RadialTest

/-! ## Complex coordinates and bounds for the masked tests -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology

open scoped ComplexConjugate
open RadialTest
variable {k : ℕ}

lemma dotℂ (u v : ℂ) : ⟪u,v⟫ = u.re*v.re + u.im*v.im := by
  change (v * conj u).re = _
  simp
  ring

lemma rot_dot (u v t : ℂ) (h : ‖t‖ = 1) : ⟪u*t,v*t⟫ = ⟪u,v⟫ := by
  have h1 : t * conj t = 1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  change (v*t * conj (u*t)).re = (v * conj u).re
  rw [map_mul,mul_mul_mul_comm,h1,mul_one]
lemma rot_G (a : ℝ) (x y t : ℂ) (h : ‖t‖ = 1) :
    G a (x*t) (y*t) = G a x y * t := by
  simp [G,w,h,add_mul,mul_assoc]
lemma rot_test (a : ℝ) (u x y t : ℂ) (h : ‖t‖ = 1) :
    ⟪u*t,G a (x*t) (y*t)⟫ = ⟪u,G a x y⟫ := by rw [rot_G _ _ _ _ h,rot_dot _ _ _ h]
lemma G_neg (a : ℝ) (x y : ℂ) : G a (-x) (-y) = -G a x y := by
  simpa using rot_G a x y (-1) (by simp)
lemma radBound {a : ℝ} (ha : 0 < a) (x : ℂ) : f a x ≤ (1/2)/a^2 :=
  (le_div_iff₀' (by positivity)).mpr (bounded _ _)
lemma vecBound {a : ℝ} (ha : 0 < a) (x y : ℂ) : ‖G a x y‖ ≤ (1/2)/a :=
  (le_div_iff₀' ha).mpr (G_bound ha.le _ _)
lemma msk0 (a : ℝ) (x y : ℂ) : 0 ≤ masked a x y := by
  unfold masked
  split
  · exact le_rfl
  exact RadialTest.nonneg _ _
lemma mskB {a : ℝ} (ha : 0 < a) (x y : ℂ) : masked a x y ≤ (1/2)/a^2 := by
  unfold masked
  split
  · positivity
  exact radBound ha _

lemma mskN {a : ℝ} {x y X Y : ℂ} (h : ‖x‖ = ‖y‖) (h' : ‖X‖ = ‖Y‖) :
    masked a x X = masked a y Y := by
  simp only [masked,←norm_eq_zero (E := ℂ),f,w,h,h']

lemma testBound {a : ℝ} (ha : 0 < a) (q l d : ℝ) (x X : ℂ) :
    |q * (masked a (x+l) (X+d) - masked a x X)| ≤
      |q*d| * ((1/2)/a) + |if l = 0 then (0:ℝ) else q| * ((1/2)/a^2) := by
  by_cases hl : l = 0
  · rw [if_pos hl,hl,Complex.ofReal_zero,add_zero,abs_zero,zero_mul,add_zero]
    by_cases hx : x = 0
    · simp only [masked,if_pos hx,sub_zero,mul_zero,abs_zero]
      positivity
    rw [masked,masked,if_neg hx,if_neg hx,RadialTest.identity,add_sub_cancel_left,
      ←real_inner_smul_left]
    apply (abs_real_inner_le_norm ..).trans
    rw [Complex.real_smul,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (vecBound ha _ _) (abs_nonneg _)
  rw [if_neg hl,abs_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h1 := mskB ha (x+l) (X+d)
  have h2 := mskB ha x X
  rw [abs_le]
  constructor <;> linarith [msk0 a x X,msk0 a (x+l) (X+d)]

lemma finiteBound {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ C, ∀ i, f i ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨C,fun _ => hC (Set.mem_range_self _)⟩

lemma uniformBound {ι : Type} [Finite ι] {S : Finset ι} (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ S, HasLim (f i)) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, ∀ i ∈ S, |f i n| ≤ C := by
  obtain ⟨C,hC⟩ := finiteBound fun i => |U.limUnder (f i)|
  refine ⟨|C|+1,by positivity,(Finset.eventually_all _).mpr ?_⟩
  intro i hi
  exact (h _ hi).lim.abs.eventually_le_const (by linarith [hC i,le_abs_self C])

lemma mskLim {a : ℝ} {X : ℕ → ℂ} {x : ℂ} (hx : Tendsto X U (𝓝 x))
    {d q : ℕ → ℝ} {l t : ℝ} (h : Tendsto d U (𝓝 l))
    (hd : Tendsto (fun n => q n * d n) U (𝓝 t))
    (hq : l ≠ 0 → Tendsto q U (𝓝 (t/l))) :
    Tendsto (fun n => q n * (masked a (x+l) (X n+d n) - masked a x (X n))) U
      (𝓝 (t * ⟪(1:ℂ), G a x (x+l)⟫)) := by
  apply side_limit a 1 hx (hx.add (coeLim h)) _ _ hd
  · intro hl
    have ht := (hq hl).mul_const l
    rw [div_mul_cancel₀ t hl] at ht
    exact ht
  · intro n
    simp
  simp

end
end Mesh

/-! ## Summation by parts around faces -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
variable {k : ℕ}
namespace Batch
variable (s : Batch k)
variable {s}
namespace Zone
variable (z : s.Zone)

def slopeA (e : ℝ) (n : ℕ) (t : Tag k) := (s.δ t n) / e
def diff (F : Fields k) (g : s.Pt → ℝ) (x : s.Pt) :=
  F (s.tag x) * (g (s.R x) - g x)

lemma diffB (F : Fields k) {g : s.Pt → ℝ} (h : Bd g) : Bd (diff F g) :=
  (Bd.fin _ _).mul ((h.comp s.R).sub h)
lemma parts (F : Fields k) {g : s.Pt → ℝ} (h : Bd g) :
    s.mean (diff F g) = s.obs g (fun t => F (rotT (rotT t)) - F t) := by
  let f := fun x => g x * F (rotT (rotT (s.tag x)))
  have fb : Bd f := h.mul (Bd.fin _ _)
  let b := fun x => g x * F (s.tag x)
  have bb : Bd b := h.mul (Bd.fin _ _)
  have e1 : diff F g = (fun x => f (s.R x) - b x) := by
    funext x
    simp only [diff,f,b,s.tagR,rot3]
    ring
  rw [e1,mean_sub (fb.comp s.R) bb,s.meanR f,←mean_sub fb bb]
  unfold obs
  simp [f,b,mul_sub]
lemma partsLate :
    ∀ᶠ n in U, ∀ (e : ℝ) (g : s.Pt → ℝ), Bd g →
    (∀ᶠ x in s.ae, ¬z.P x → g x = 0) →
    s.obs g (e⁻¹ • (s.ang n - s.θ)) = s.mean (diff (slopeA (s := s) e n) g) := by
  filter_upwards [(Finset.eventually_all z.pal.S).mpr (fun t h => z.angleDiff h)] with n hn e g hg he
  rw [parts _ hg]
  let F := slopeA (s := s) e n
  refine mean_eq (s.obsBd hg (e⁻¹ • (s.ang n - s.θ)))
    (s.obsBd hg (fun t => F (rotT (rotT t)) - F t)) ?_
  filter_upwards [he,z.has] with x hx ht
  by_cases hp : z.P x
  · have h1 := hn _ (ht hp)
    rw [wgt] at h1
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,slopeA,←h1]
    ring
  simp [hx hp]

end Zone

end Batch

end
end Mesh

/-! ## Link signs for the varying positions -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
open RadialTest
variable {k : ℕ}
namespace Batch.Zone.Scale.Fix.Retain
variable {s : Batch k} {z : s.Zone} {a : z.Scale} {b : a.Fix} (c : b.Retain)

def family : Option ℕ → ListL k
  | none => c.y
  | some n => c.Y n
lemma fits (t) : z.pal.Fits (c.family t) := by cases t;exact c.fit0;exact c.fit _
lemma limFamily (i) : Tendsto (fun n => c.family (some n) i) U (𝓝 (c.family none i)) :=
  tendsto_pi_nhds.mp c.lim i
def A (a : z.Scale) (n : ℕ) := slopeA (s := s) (a.ε n) n
def B (t : Tag k) (n : ℕ) : ℝ := if c.y t.1 = 0 then 0 else A a n t
lemma limB {t} (h : t ∈ z.pal.S) : HasLim (c.B t) := by
  by_cases hy : c.y t.1 = 0
  · exact ⟨0,by unfold B;simp only [if_pos hy];exact tendsto_const_nhds⟩
  refine ⟨a.τ t / c.y t.1,?_⟩
  unfold B
  simp only [if_neg hy]
  exact c.fixedBoost h hy
lemma unif : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, ∀ t ∈ z.pal.S,
    |c.B t n| ≤ C ∧ |A a n t * c.Y n t.1| ≤ C := by
  obtain ⟨C,hC,h⟩ := uniformBound (S := z.pal.S) c.B (fun _ h => c.limB h)
  obtain ⟨D,hD,g⟩ := uniformBound (S := z.pal.S)
    (fun t n => A a n t * c.Y n t.1) (fun t ht => ⟨_,c.boost ht⟩)
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left ..),?_⟩
  filter_upwards [h,g] with n hn gn t ht
  exact ⟨(hn t ht).trans (le_max_left ..),(gn t ht).trans (le_max_right ..)⟩

variable (χ : z.Chart c.family)
def region (x : s.Pt) := z.P x ∧ χ.f x none ≠ 0
lemma stable : s.Stable (c.region χ) := by
  filter_upwards [χ.invV,z.spin] with x hx h
  unfold region
  rw [h]
  exact and_congr_right fun he => not_congr (hx he none)
lemma degT : s.Tight (c.region χ) s.deg := by
  apply z.H.cold.on
  exact Eventually.of_forall fun x hx he => hx.2 (by rw [χ.center x he];rfl)

def testW (r : ℝ) (n : ℕ) (x : s.Pt) : ℝ :=
  if z.P x then masked r (χ.f x none) (χ.f x (some n)) else 0
lemma w0 (r n x) : 0 ≤ c.testW χ r n x := by
  unfold testW;split
  · exact msk0 ..
  exact le_rfl
lemma wB {r} (hr : 0 < r) (n x) : |c.testW χ r n x| ≤ (1/2)/r^2 := by
  rw [abs_of_nonneg (c.w0 ..)]
  unfold testW;split
  · exact mskB hr _ _
  positivity
lemma weight {r} (hr : 0 < r) (n) : s.Weight (c.region χ) (c.testW χ r n) where
  bd := ⟨_,c.wB χ hr n⟩
  nonneg := c.w0 χ r n
  off := by
    refine Eventually.of_forall fun x hx => ?_
    by_cases hp : z.P x
    · have h0 : χ.f x none = 0 := not_not.mp fun e => hx ⟨hp,e⟩
      simp [testW,hp,masked,h0]
    simp [testW,hp]
  inv := by
    filter_upwards [χ.normV,z.spin] with x hx h
    unfold testW
    rw [h]
    split
    next he => exact mskN (hx he _) (hx he _)
    rfl

lemma point (x) (h : ∀ t, χ.f (s.R x) t * z.pal.u (s.tag x) =
    χ.f x t + (c.family t (s.lab x):ℂ)) (i) :
    ‖χ.f (s.R x) i‖ = ‖χ.f x i + (c.family i (s.lab x):ℂ)‖ := by
  rw [←h,norm_mul,Palette.un,mul_one]
lemma bitB {x} (h : ∀ t, χ.f (s.R x) t * z.pal.u (s.tag x) =
    χ.f x t + (c.family t (s.lab x):ℂ)) (hx : z.P x) (hy : z.P (s.R x))
    (n : ℕ) :
    |diff (A a n) (s.bit (c.region χ)) x| ≤ |c.B (s.tag x) n| := by
  unfold diff B
  by_cases e : c.y (s.lab x) = 0
  · have eq : χ.f (s.R x) none = 0 ↔ χ.f x none = 0 := by
      rw [←norm_eq_zero,c.point χ x h none]
      change ‖χ.f x none + (c.y (s.lab x):ℂ)‖ = 0 ↔ _
      simp [e]
    simp [bit,region,hx,hy,eq]
  have he : c.y (s.tag x).1 ≠ 0 := e
  rw [if_neg he,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  unfold bit
  split_ifs <;> norm_num
lemma baseLo : ∃ d : ℝ, ∀ᶠ n in U, d ≤ s.obs (s.bit (c.region χ))
    ((a.ε n)⁻¹ • (s.ang n - s.θ)) := by
  obtain ⟨D,hD,h⟩ := c.unif
  refine ⟨-D,?_⟩
  filter_upwards [h,z.partsLate] with n hn he
  have hw := (c.stable χ).weight
  rw [he _ _ hw.bd (Eventually.of_forall fun x hx => if_neg (fun h => hx h.1))]
  rw [←s.meanC (-D)]
  apply mean_mono (Bd.const _) (diffB _ hw.bd)
  filter_upwards [χ.rot,z.rot,z.has] with x hx hp ht
  by_cases hP : z.P x
  · exact (abs_le.mp ((c.bitB χ (hx hP) hP (hp.mpr hP) n).trans (hn _ (ht hP)).1)).1
  have e1 : ¬z.P (s.R x) := mt hp.mp hP
  simp [diff,bit,region,hP,e1,hD.le]

def localTest (r : ℝ) (n : ℕ) (t : Tag k) (f : Option ℕ → ℂ) :=
  A a n t * (masked r (f none + (c.y t.1:ℂ)) (f (some n) + (c.Y n t.1:ℂ)) -
    masked r (f none) (f (some n)))
lemma exactTest (r : ℝ) : ∀ᶠ x in s.ae, z.P x → ∀ n,
    diff (A a n) (c.testW χ r n) x = c.localTest r n (s.tag x) (χ.f x) := by
  filter_upwards [χ.rot,z.rot] with x hx hr hp n
  have hm := mskN (a := r) (c.point χ x (hx hp) none) (c.point χ x (hx hp) (some n))
  rw [diff,testW,testW,if_pos hp,if_pos (hr.mpr hp),hm]
  rfl
lemma noTest (r : ℝ) : ∀ᶠ x in s.ae, ¬z.P x → ∀ n,
    diff (A a n) (c.testW χ r n) x = 0 := by
  filter_upwards [z.rot] with x hr hp n
  simp [diff,testW,hp,mt hr.mp hp]
lemma testB {r} (hr : 0 < r) :
    ∃ D, ∀ᶠ n in U, ∀ᶠ x in s.ae, |diff (A a n) (c.testW χ r n) x| ≤ D ∧
      (¬z.P x → diff (A a n) (c.testW χ r n) x = 0) := by
  obtain ⟨C,hC,h⟩ := c.unif
  refine ⟨C * ((1/2)/r) + C * ((1/2)/r^2),?_⟩
  filter_upwards [h] with n hn
  filter_upwards [c.exactTest χ r,c.noTest χ r,z.has] with x hx he ht
  refine ⟨?_,fun h => he h _⟩
  by_cases hp : z.P x
  · rw [hx hp n]
    obtain ⟨h1,h2⟩ := hn _ (ht hp)
    exact (testBound hr (A a n (s.tag x)) (c.y (s.tag x).1) (c.Y n (s.tag x).1)
      (χ.f x none) (χ.f x (some n))).trans
        (add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
          (mul_le_mul_of_nonneg_right h1 (by positivity)))
  rw [he hp n,abs_zero]
  positivity

def vec (r : ℝ) (t : Tag k) (x : ℂ) := G r x (x + (c.y t.1 : ℂ))
def angular (r : ℝ) (t : Tag k) (x : ℂ) := a.τ t * ⟪(1:ℂ),c.vec r t x⟫
def readout (F : Tag k → ℂ → ℝ) (x : s.Pt) :=
  if z.P x then F (s.tag x) (χ.f x none) else 0
lemma bdRead {F : Tag k → ℂ → ℝ} {D : Tag k → ℝ} (h : ∀ t x, |F t x| ≤ D t) :
    Bd (c.readout χ F) := by
  obtain ⟨A,hA⟩ := finiteBound D
  exact Bd.mask (f := fun x => F (s.tag x) (χ.f x none))
    ⟨A,fun _ => (h _ _).trans (hA _)⟩ z.P
lemma bdA {r : ℝ} (hr : 0 < r) : Bd (c.readout χ (c.angular r)) := by
  apply c.bdRead χ (D := fun t => |a.τ t| * ((1/2)/r))
  intro t x
  rw [angular,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_real_inner_le_norm ..).trans
  rw [norm_one,one_mul]
  exact vecBound hr _ _

lemma angularTest {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => s.mean (diff (A a n) (c.testW χ r n))) U
      (𝓝 (s.mean (c.readout χ (c.angular r)))) := by
  obtain ⟨D,hD⟩ := c.testB χ hr
  refine dominated (C := D) (p := z.P) (fun n => diffB _ (c.weight χ hr n).bd)
    (c.bdA χ hr) ?_ ?_ ?_
  · refine (Tight.pair (Tight.fin s z.P s.tag) χ.tight).repr (fun p n =>
      c.localTest r n p.1 p.2 - c.angular r p.1 (p.2 none)) ?_
    filter_upwards [c.exactTest χ r] with x hx h
    funext n
    simp only [hx h n,readout,if_pos h]
  · filter_upwards [c.exactTest χ r,χ.limit c.limFamily,z.has] with x hx hl ht hp
    have h1 := ht hp
    simp only [hx hp,readout,if_pos hp]
    exact mskLim (a := r) (X := fun n => χ.f x (some n)) (x := χ.f x none)
      (d := fun n => c.Y n (s.tag x).1) (q := fun n => A a n (s.tag x))
      (hl hp) (tendsto_pi_nhds.mp c.lim _) (c.boost h1) (c.fixedBoost h1)
  filter_upwards [hD] with n hn
  filter_upwards [hn] with x hx
  exact ⟨hx.1,fun hp => by rw [hx.2 hp,readout,if_neg hp]⟩

lemma angularSign {r : ℝ} (hr : 0 < r) :
    s.mean (c.readout χ (c.angular r)) ≤ 0 := by
  obtain ⟨d,hd⟩ := c.baseLo χ
  refine (deviation (fun n => (a.ε n)⁻¹)
    (a.εpos.mono fun _ h => inv_pos.mpr h) (c.region χ)).test
    (c.stable χ) (c.degT χ) hd (c.weight χ hr)
    (Eventually.of_forall fun n => Eventually.of_forall (c.wB χ hr n)) ?_
  apply (c.angularTest χ hr).congr'
  filter_upwards [z.partsLate] with n hn
  exact (hn _ _ (c.weight χ hr n).bd (Eventually.of_forall fun _ he => if_neg he)).symm

end Batch.Zone.Scale.Fix.Retain

end
end Mesh

/-! ## Cancellation across the two sides of an edge -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
open RadialTest
variable {k : ℕ}
namespace Batch.Zone.Scale.Fix.Retain
variable {s : Batch k} {z : s.Zone} {a : z.Scale} {b : a.Fix} (c : b.Retain)

variable (χ : z.Chart c.family)
def cost (r : ℝ) (t : Tag k) (x : ℂ) := ⟪b.V t,c.vec r t x⟫
def normal (r : ℝ) (t : Tag k) (x : ℂ) := ⟪(b.Λ t.1 : ℂ)*Complex.I,c.vec r t x⟫
lemma bdVector {r : ℝ} (hr : 0 < r) (f : Tag k → ℂ) :
    Bd (c.readout χ (fun t x => ⟪f t,c.vec r t x⟫)) := by
  refine c.bdRead χ (D := fun t => ‖f t‖ * ((1/2)/r)) ?_
  intro t x
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (vecBound hr _ _) (norm_nonneg _))
lemma bdCost {r} (hr : 0 < r) : Bd (c.readout χ (c.cost r)) := c.bdVector χ hr b.V
lemma bdNormal {r} (hr : 0 < r) : Bd (c.readout χ (c.normal r)) :=
  c.bdVector χ hr fun t => (b.Λ t.1:ℂ)*Complex.I
lemma reversal (r : ℝ) : ∀ᶠ x in s.ae, c.readout χ (c.normal r) (s.E x) =
    -c.readout χ (c.normal r) x := by
  filter_upwards [χ.rev,z.flip] with x hx he
  unfold readout
  rw [he]
  by_cases hp : z.P x
  · rw [if_pos hp,if_pos hp]
    have h1 : (s.tag (s.E x)).1 = (s.tag x).1 := s.labE x
    have h2 : χ.f (s.E x) none = -(χ.f x none + (c.y (s.tag x).1:ℂ)) := hx hp none
    have h3 (X y : ℂ) : -(X+y)+y = -X := by ring
    rw [normal,normal,vec,vec,h1,h2,h3,G_neg,inner_neg_right,RadialTest.symmetric r _ (χ.f x none)]
  simp [hp]
lemma cancel {r : ℝ} (hr : 0 < r) : s.mean (c.readout χ (c.normal r)) = 0 := by
  let f := c.readout χ (c.normal r)
  have hb : Bd f := c.bdNormal χ hr
  have e : s.mean (fun x => f (s.E x)) = s.mean (fun x => (-1) * f x) :=
    mean_eq (hb.comp s.E) ((Bd.const _).mul hb) (by simpa only [neg_one_mul] using c.reversal χ r)
  rw [s.meanE,mean_mul _ hb] at e
  change s.mean f = 0
  linarith

lemma costSign {r : ℝ} (hr : 0 < r) : s.mean (c.readout χ (c.cost r)) ≤ 0 := by
  have he : c.readout χ (c.cost r) = fun x =>
      c.readout χ (c.angular r) x - c.readout χ (c.normal r) x := by
    funext x
    unfold readout
    by_cases hp : z.P x
    · rw [if_pos hp,if_pos hp,if_pos hp,cost,angular,normal,Fix.V,inner_sub_left,
        ←real_inner_smul_left,Complex.real_smul,mul_one]
    simp [hp]
  rw [he,mean_sub (c.bdA χ hr) (c.bdNormal χ hr),c.cancel χ hr,sub_zero]
  exact c.angularSign χ hr

end Batch.Zone.Scale.Fix.Retain

end
end Mesh

/-! ## Removing the cutoff and the final contradiction -/

namespace Mesh
open PolytopeEuler InnerProductGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
open Classical

open Equiv
open Filter Topology
open RadialTest
variable {k : ℕ}
namespace Batch.Zone.Scale.Fix.Retain
variable {s : Batch k} {z : s.Zone} {a : z.Scale} {b : a.Fix} (c : b.Retain)

def tri (t : Tag k) (h : t ∈ z.pal.S) (x : ℂ) : Triangle ℂ where
  x := x
  y := x + c.y t.1
  z := x + c.y t.1 + c.y (rotT t).1 * z.pal.u t
  u := b.V t
  v := b.V (rotT t) * z.pal.u t
  w := b.V (rotT (rotT t)) * z.pal.v t
  closed := b.closure h

lemma sideEnd {t} (h : t ∈ z.pal.S) :
    (c.y t.1 : ℂ) + c.y (rotT t).1 * z.pal.u t +
      c.y (rotT (rotT t)).1 * z.pal.v t = 0 := c.fit0 t h

lemma cap : ∃ D, ∀ t (h : t ∈ z.pal.S) x, limits (c.tri t h x) D := by
  obtain ⟨C,hC⟩ := finiteBound fun t => ‖b.V t‖
  obtain ⟨K,hK⟩ := finiteBound fun i => ‖(c.y i:ℂ)‖
  let D := max C K
  have h1 (t) : ‖b.V t‖ ≤ D := (hC t).trans (le_max_left ..)
  have h2 (i) : ‖(c.y i:ℂ)‖ ≤ D := (hK i).trans (le_max_right ..)
  refine ⟨D,fun t h x => ?_⟩
  have e (y u : ℂ) : y - (y+u) = -u := by ring
  have g : x + (c.y t.1 : ℂ) + c.y (rotT t).1 * z.pal.u t - x =
      -(c.y (rotT (rotT t)).1 * z.pal.v t) := by linear_combination c.sideEnd h
  simp only [limits,tri,e,g,norm_neg,norm_mul,Palette.un,Palette.vn,mul_one]
  exact ⟨h1 _,h1 _,h1 _,h2 _,h2 _,h2 _⟩

lemma midEval (t) (h : t ∈ z.pal.S) (x : ℂ) : test 0 (c.tri t h x) = c.gain t := by
  have id (p q u v : ℂ) :
      ⟪u,(1/2:ℝ) • (x+(x+p))⟫ +
        ⟪v,(1/2:ℝ) • (x+p+(x+p+q))⟫ +
        ⟪-(u+v),(1/2:ℝ) • (x+p+q+x)⟫ = (⟪v,p⟫ - ⟪u,q⟫) / 2 := by
    simp only [real_inner_smul_right,inner_add_right,inner_neg_left,inner_add_left]
    ring
  have hc := b.closure h
  unfold Palette.close at hc
  simp only [test,tri,endpoint]
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hc), id]
  simp [gain]
  ring

lemma inFrame {t} (h : t ∈ z.pal.S) (x y w : ℂ)
    (h1 : y * z.pal.u t = x + c.y t.1)
    (h2 : w * z.pal.u (rotT t) = y + c.y (rotT t).1) (r : ℝ) :
    c.cost r t x + c.cost r (rotT t) y + c.cost r (rotT (rotT t)) w =
    test r (c.tri t h x) := by
  have hu := z.pal.uv t (s.θsum (z.common h))
  have h3 : (y + c.y (rotT t).1) * z.pal.u t = x + c.y t.1 + c.y (rotT t).1 * z.pal.u t := by
    rw [add_mul,h1]
  have h4 : w * z.pal.v t = x + c.y t.1 + c.y (rotT t).1 * z.pal.u t := by
    rw [←hu,mul_comm (z.pal.u t),←mul_assoc,h2,h3]
  have h5 : (w + c.y (rotT (rotT t)).1) * z.pal.v t = x := by
    rw [add_mul,h4]
    linear_combination c.sideEnd h
  unfold cost vec
  rw [←rot_test r (b.V (rotT t)) _ _ _ (z.pal.un t),
    ←rot_test r (b.V (rotT (rotT t))) _ _ _ (z.pal.vn t),h1,h3,h4,h5]
  rfl

variable (χ : z.Chart c.family)
def faceVal (r : ℝ) (x : s.Pt) :=
  c.readout χ (c.cost r) x + c.readout χ (c.cost r) (s.R x) +
    c.readout χ (c.cost r) (s.R (s.R x))
lemma faceR (r x) : c.faceVal χ r (s.R x) = c.faceVal χ r x := by
  unfold faceVal
  rw [s.R3]
  ring
lemma sideEq : ∀ᶠ x in s.ae, z.P x → ∀ (h : s.tag x ∈ z.pal.S) (r : ℝ),
    c.faceVal χ r x = test r (c.tri (s.tag x) h (χ.f x none)) := by
  filter_upwards [χ.rot,s.aeR.eventually χ.rot,z.rot,s.aeR.eventually z.rot]
    with x hx hy h1 h2 hp ht r
  have p1 := h1.mpr hp
  have p2 := h2.mpr p1
  have e : χ.f (s.R (s.R x)) none * z.pal.u (rotT (s.tag x)) =
      χ.f (s.R x) none + c.y (rotT (s.tag x)).1 := by
    rw [←s.tagR]
    exact hy p1 none
  simp only [faceVal,readout,if_pos hp,if_pos p1,if_pos p2,s.tagR]
  exact c.inFrame ht _ _ _ (hx hp none) e r

lemma faceOff : ∀ᶠ x in s.ae, ¬z.P x → ∀ r, c.faceVal χ r x = 0 := by
  filter_upwards [z.rot,s.aeR.eventually z.rot] with x h1 h2 h r
  simp [faceVal,readout,h,mt h1.mp h,mt h2.mp (mt h1.mp h)]
lemma faceZero : ∀ᶠ x in s.ae, z.P x → c.faceVal χ 0 x = c.gain (s.base (s.tag x)) := by
  have he : ∀ᶠ x in s.ae, z.P x → c.faceVal χ 0 x = c.gain (s.tag x) := by
    filter_upwards [c.sideEq χ,z.has] with x hx ht hp
    exact (hx hp (ht hp) _).trans (c.midEval ..)
  filter_upwards [he,s.aeR.eventually he,s.aeR.eventually (s.aeR.eventually he),
    z.rot,s.aeR.eventually z.rot] with x hx hy hw h1 h2 hp
  have ht := s.base_mem (s.tag x)
  simp only [orbitT,mem_insert,mem_singleton] at ht
  rcases ht with ht|ht|ht <;> rw [ht]
  · exact hx hp
  · simpa only [faceR,s.tagR] using hy (h1.mpr hp)
  simpa only [faceR,s.tagR] using hw (h2.mpr (h1.mpr hp))

def reward (x : s.Pt) := if z.P x then c.gain (s.base (s.tag x)) else 0
lemma rewardBd : Bd c.reward := (Bd.fin s.tag fun t => c.gain (s.base t)).mask z.P
lemma rewardPos : 0 < s.mean c.reward := by
  obtain ⟨t,ht,he⟩ := c.gainPos
  obtain ⟨h0,hb⟩ := z.root.mp ht
  have hp := z.live.mp h0
  have h : s.mean (fun x => (-1)*c.reward x) < 0 := by
    apply mean_neg ((Bd.const _).mul c.rewardBd) (neg_lt_zero.mpr he) hp
    filter_upwards [z.has] with x hx
    rw [neg_one_mul]
    constructor
    · unfold reward
      split
      next h => exact neg_nonpos.mpr (c.gain0 (z.rootOf (hx h)))
      simp
    intro hw
    rw [reward,if_pos hw.1,hw.2,show s.base t = t from hb]
  rw [mean_mul _ c.rewardBd,neg_one_mul] at h
  exact neg_lt_zero.mp h
lemma faceB {r} (hr : 0 < r) : Bd (c.faceVal χ r) := by
  have h := c.bdCost χ hr
  exact (h.add (h.comp s.R)).add ((h.comp s.R).comp s.R)
lemma faceSign {r} (hr : 0 < r) : s.mean (c.faceVal χ r) ≤ 0 := by
  have h := s.faceMean (c.bdCost χ hr)
  exact h.trans_le (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (c.costSign χ hr))

lemma remove {r : ℕ → ℝ} (rp : ∀ n, 0 < r n) (hr : Tendsto r U (𝓝 0)) :
    Tendsto (fun n => s.mean (c.faceVal χ (r n))) U (𝓝 (s.mean c.reward)) := by
  obtain ⟨D,hD⟩ := c.cap
  refine dominated (p := z.P) (C := 4*D^2) (fun n => c.faceB χ (rp n)) c.rewardBd ?_ ?_ ?_
  · let e := fun (p : Tag k × (Option ℕ → ℂ)) n =>
      if h : p.1 ∈ z.pal.S then test (r n) (c.tri p.1 h (p.2 none)) - c.gain (s.base p.1)
      else 0
    apply ((Tight.fin s z.P s.tag).pair χ.tight).repr e
    filter_upwards [z.has,c.sideEq χ] with x hx hy hp
    have ht : s.tag x ∈ z.pal.S := hx hp
    funext n
    simp only [e,dif_pos ht,hy hp ht,reward,if_pos hp]
  · filter_upwards [z.has,c.sideEq χ,c.faceZero χ] with x hx he h0 hp
    have ht : s.tag x ∈ z.pal.S := hx hp
    rw [reward,if_pos hp,←h0 hp,he hp ht]
    simp only [he hp ht]
    exact (RadialTest.test_limit _).tendsto.comp hr
  refine Eventually.of_forall fun n => ?_
  filter_upwards [z.has,c.sideEq χ,c.faceOff χ] with x hx he h0
  refine ⟨?_,fun hp => by rw [h0 hp,reward,if_neg hp]⟩
  by_cases hp : z.P x
  · have ht : s.tag x ∈ z.pal.S := hx hp
    rw [he hp ht,←Real.norm_eq_abs]
    exact domination (rp n).le _ (hD _ ht _)
  rw [h0 hp,abs_zero]
  positivity
include χ in
theorem impossible : False := by
  let r := fun n : ℕ => (1:ℝ) / (n + 1)
  have hp : ∀ n, 0 < r n := fun n => by unfold r;positivity
  have hr : Tendsto r U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left late
  exact c.rewardPos.not_ge (le_of_tendsto (c.remove χ hp hr)
    (Eventually.of_forall fun n => c.faceSign χ (hp n)))

end Batch.Zone.Scale.Fix.Retain

end
end Mesh

/-! ## The original statement -/

/-- The number of congruence classes of triangular facets cannot stay bounded
as the Hausdorff distance to the unit sphere tends to zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376462.main) := by
  intro h
  obtain ⟨k,hk⟩ := Mesh.long_of_main h
  choose w hw using fun n => Mesh.Long.least (hk n)
  let s : Mesh.Batch k := ⟨w,hw⟩
  obtain ⟨z⟩ := s.zone
  obtain ⟨a⟩ := z.scales
  obtain ⟨b⟩ := a.fixable
  obtain ⟨c⟩ := b.retain
  obtain ⟨χ⟩ := z.make c.family c.fits
  exact c.impossible χ
