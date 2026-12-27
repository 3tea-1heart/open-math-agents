import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H2_R1
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Surjectivity of the cap with an ordered two-cocycle

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and the two potential reductions by @William7743.
The first part reuses my proof of the injective direction R2.H1.R2.H3
through the local homology and contraction constructions. Earlier sources
of the subdivision and word operators are identified below. Compare
Hatcher, Algebraic Topology, sections 3.3 and 4.G.

Work with the chain model and the given full ordered nerve. Every small
set lies in a coordinate box where cycles two degrees below the top admit
relative fillers. In degree zero we move the augmentation to a point
outside the box. Pairwise differences admit families of local fillers of
top dimension, obtained by lifting a contraction. On triples, the second
difference is a constant multiple of the given orientation. Uniqueness
forces the four-term relation, also on repeated indices.

The new gluing argument preserves the actual transition on an overlap.
It first glues the top fillers over compact subsets and then inducts over
a finite family of closed cores, retaining a transition to each member.
Apply this to the difference between the cycle and the rear-face cap.
This constructs the requested rational filling. No smoothness, de Rham
or holomorphic comparison theorem is used to supply that filling.
-/

section

/-!
The following support, subdivision, and word homotopy arguments
are taken from my proofs of R1.H3.R1.H1.R1.H2 and H3 in the same
branch, with the earlier word construction adapted from @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-/

namespace SmallChainsProof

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

end W863SupportClasses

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

open OMA.S_wp_hodge_conjecture W863SmallChains W863RegisteredSubdivision
end SmallChainsProof

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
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

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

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

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {X U V Y : Set E}

def On (X : Set E) {j : ℕ} (c : Chain j E) : Prop := ChainIn X c

namespace On
open SmallChainsProof.W863SupportClasses
variable {c d : Chain j E}

lemma mem (X : Set E) (c : Chain j E) : c ∈ supportedChains j X ↔ On X c :=
  mem_supportedChains X c

lemma mono (h : On X c) (s : X ⊆ Y) : On Y c :=
  fun t ht x => s (h t ht x)

lemma both (h : On X c) (g : On Y c) : On (X ∩ Y) c :=
  fun s hs x => ⟨h s hs x,g s hs x⟩

lemma zero (X : Set E) : On X (0 : Chain j E) :=
  (mem X 0).mp (zero_mem _)

lemma univ (c : Chain j E) : On Set.univ c := fun _ _ _ => trivial

lemma empty (h : On ∅ c) : c = 0 := by
  ext s
  by_contra hn
  exact h s hn (_root_.stdSimplex.vertex 0)

lemma add (h : On X c) (g : On X d) : On X (c+d) :=
  (mem X _).mp (add_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma sub (h : On X c) (g : On X d) : On X (c-d) :=
  (mem X _).mp (sub_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma neg (h : On X c) : On X (-c) :=
  (mem X _).mp (neg_mem ((mem X c).mpr h))

lemma scale (h : On X c) (r : ℚ) : On X (r • c) :=
  (mem X _).mp ((supportedChains j X).smul_mem r ((mem X c).mpr h))

lemma sum {I : Type} {S : Finset I} {u : I → Chain j E}
    (h : ∀ i ∈ S, On X (u i)) : On X (∑ i ∈ S, u i) :=
  (mem X _).mp (Submodule.sum_mem _ fun i hi => (mem X _).mpr (h i hi))

lemma atom {s : Simplex j E} (r : ℚ) (h : ∀ x, s x ∈ X) :
    On X (Finsupp.single s r) := by
  classical
  intro t ht
  have : t = s := by
    by_contra ne
    exact ht (Finsupp.single_eq_of_ne ne)
  exact this.symm ▸ h

lemma bd {c : Chain (j+1) E} (h : On X c) : On X (boundary j c) := by
  apply WordPrism.carry (boundary j) c (fun s => ∀ t, s t ∈ X)
  intro s hs
  change On X (boundary j (Finsupp.single s 1))
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  exact sum fun _ _ => atom _ fun x => h s hs _

lemma support {s : Simplex j E} (h : On X c) (hs : s ∈ c.support) (x) :
    s x ∈ X := h s (Finsupp.mem_support_iff.mp hs) x

end On

def carrier (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma compact_carrier (c : Chain j E) : IsCompact (carrier c) :=
  c.support.isCompact_biUnion fun s _ => isCompact_range s.continuous

lemma on_carrier (c : Chain j E) : On (carrier c) c :=
  fun s hs t => mem_iUnion.mpr ⟨s,mem_iUnion.mpr
    ⟨Finsupp.mem_support_iff.mpr hs,t,rfl⟩⟩

lemma On.carrier_sub {c : Chain j E} (h : On X c) : carrier c ⊆ X := by
  intro x hx
  obtain ⟨s,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hs,t,rfl⟩ := mem_iUnion.mp hx
  exact h.support hs t

lemma misses {x : E} {c : Chain j E} :
    On {x}ᶜ c ↔ x ∉ carrier c := by
  constructor
  · intro h hx
    exact h.carrier_sub hx rfl
  · intro h
    exact (on_carrier c).mono fun y hy he => h ((show y = x from he) ▸ hy)

lemma On.near [T2Space E] {x : E} {c : Chain j E} (h : On {x}ᶜ c) :
    ∀ᶠ y in 𝓝 x, On {y}ᶜ c :=
  ((compact_carrier c).isClosed.isOpen_compl.eventually_mem (misses.mp h)).mono
    fun _ hy => misses.mpr hy

def Cut (U V : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ u v, On U u ∧ On V v ∧ c = u+v

namespace Cut

lemma of_small {c : Chain j E}
    (h : ∀ s ∈ c.support, (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) : Cut U V c := by
  classical
  let u := c.filter (fun s => ∀ x, s x ∈ U)
  refine ⟨u,c-u,?_,?_,by abel⟩
  · intro s hs
    by_contra hn
    exact hs (by simp only [u,Finsupp.filter_apply,if_neg hn])
  · intro s hs
    by_cases e : ∀ x, s x ∈ U
    · exact False.elim (hs (by simp only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_pos e,sub_self]))
    have a : s ∈ c.support := by
      rw [Finsupp.mem_support_iff]
      simpa only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_neg e,sub_zero] using hs
    exact (h s a).resolve_left e

lemma left {c : Chain j E} (h : On U c) (V : Set E) : Cut U V c :=
  ⟨c,0,h,On.zero V,(add_zero _).symm⟩

lemma zero (U V : Set E) : Cut U V (0 : Chain j E) := left (On.zero U) V

lemma add {c d : Chain j E} (h : Cut U V c) (g : Cut U V d) : Cut U V (c+d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl⟩ := g
  exact ⟨_,_,hu.add hr,hv.add hs,by abel⟩

open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains

lemma corrections {c : Chain j E} (h : Cut U V c) : Cut U V (correction j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,correction_inside _ hu,correction_inside _ hv,map_add _ _ _⟩

lemma subdivide {c : Chain j E} (h : Cut U V c) : Cut U V (subdivision j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,iterate_inside 1 u hu,iterate_inside 1 v hv,map_add _ _ _⟩

lemma descend (N : ℕ) (c : Chain (j+1) E) (hc : On X c)
    (b : Cut U V (boundary j c)) (h : Cut U V (((subdivision (j+1))^[N]) c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  induction N generalizing c with
  | zero => exact ⟨0,On.zero X,by rw [map_zero,sub_zero]; exact h⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply] at h
    have d := b.subdivide
    rw [← boundary_subdivision] at d
    obtain ⟨w,hw,cut⟩ := ih _ (show On X (subdivision (j+1) c) from iterate_inside 1 _ hc) d h
    refine ⟨w+correction (j+1) c,hw.add (correction_inside _ hc),?_⟩
    rw [map_add,boundary_correction_succ]
    convert cut.add b.corrections using 1
    abel

lemma split {A B : Set E} {c : Chain (j+1) E}
    (hc : On X c) (op : IsOpen A) (oq : IsOpen B) (cov : On (A ∪ B) c)
    (l : X ∩ A ⊆ U) (r : X ∩ B ⊆ V) (b : Cut U V (boundary j c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  let O : Bool → Set E := fun u => if u then B else A
  have os (u : Bool) : IsOpen (O u) := by cases u <;> simp [O,op,oq]
  have cv (s : Simplex (j+1) E) (hs : s ∈ c.support) (y) : ∃ i, s y ∈ O i := by
    rcases cov.support hs y with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨N,hN⟩ := eventually_subordinate c O os cv
  apply descend N c hc b
  have hy : On X (((subdivision (j+1))^[N]) c) := iterate_inside _ _ hc
  apply of_small
  intro s hs
  obtain ⟨i,hi⟩ := (mem_small O _).mp (hN N le_rfl) s hs
  cases i
  · exact Or.inl fun y => l ⟨hy.support hs y,hi y⟩
  · exact Or.inr fun y => r ⟨hy.support hs y,hi y⟩

end Cut

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    {X U V : Set E} {Y : Set F} {c d : Chain j E}

/-- Bounds in a set. The right hand side is an equality of actual chains. -/
def Fills (X : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ w : Chain (j+1) E, On X w ∧ boundary j w = c

namespace Fills

lemma mono (h : Fills X c) (g : X ⊆ U) : Fills U c := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw.mono g,rfl⟩

lemma add (h : Fills X c) (g : Fills X d) : Fills X (c+d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.add hv,map_add _ _ _⟩

lemma sub (h : Fills X c) (g : Fills X d) : Fills X (c-d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.sub hv,map_sub _ _ _⟩

lemma zero (X : Set E) : Fills X (0 : Chain j E) := ⟨0,On.zero _,map_zero _⟩

lemma plus (h : Fills X (c-d)) (g : Fills X d) : Fills X c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {w : Chain (j+1) E} (h : On X w) : Fills X (boundary j w) := ⟨w,h,rfl⟩

end Fills

def wt (j : ℕ) : Chain j E →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => 1)

lemma wt_one (s : Simplex j E) : wt j (Finsupp.single s 1) = 1 := by
  rw [wt,Finsupp.linearCombination_single,one_smul]

def parity (j : ℕ) := ∑ i : Fin (j+2), (-1 : ℚ)^i.val

lemma parity_zero : parity 0 = 0 := by simp [parity,Fin.sum_univ_two]

lemma parity_succ (j : ℕ) : parity (j+1) = 1-parity j := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

lemma wt_bd (z : Chain (j+1) E) : wt j (boundary j z) = parity j * wt (j+1) z := by
  let L := (wt j (E:=E)).comp (boundary j)
  have h : L z = (parity j • wt (j+1)) z := by
    apply WordPrism.agree
    intro s _
    unfold L
    rw [LinearMap.comp_apply,LinearMap.smul_apply,wt_one,smul_eq_mul,mul_one]
    rw [boundary,Finsupp.linearCombination_single,one_smul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [wt,Finsupp.linearCombination_single,smul_eq_mul,mul_one]
  exact h

def Closed {j : ℕ} (z : Chain j E) : Prop := IsCycle z ∧ (j = 0 → wt j z = 0)

namespace Closed

lemma bd (w : Chain (j+1) E) : Closed (boundary j w) := by
  refine ⟨WordPrism.edge_cycle j w,?_⟩
  intro h
  subst j
  rw [wt_bd,parity_zero,zero_mul]

lemma sub (h : Closed c) (g : Closed d) : Closed (c-d) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (c-d) = 0
      rw [map_sub,show boundary j c = 0 from h.1,show boundary j d = 0 from g.1,sub_zero]
  · intro e
    rw [map_sub,h.2 e,g.2 e,sub_zero]

lemma scale (h : Closed c) (r : ℚ) : Closed (r • c) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (r • c) = 0
      rw [map_smul,show boundary j c = 0 from h.1,smul_zero]
  · intro e
    rw [map_smul,h.2 e,smul_zero]

lemma pos {c : Chain (j+1) E} (h : boundary j c = 0) : Closed c :=
  ⟨h,fun e => by omega⟩

end Closed

section Transport
variable [Zero F] {f : E → F}

open scoped Classical in
def sendSimplex (f : E → F) (s : Simplex j E) : Simplex j F :=
  if h : Continuous (f ∘ s) then ⟨_,h⟩ else ContinuousMap.const _ 0

def send (f : E → F) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (sendSimplex f)

lemma send_one (f : E → F) (s : Simplex j E) : send f j (Finsupp.single s 1) =
    Finsupp.single (sendSimplex f s) 1 := Finsupp.mapDomain_single

lemma send_eval (df : ContinuousOn f X) {s : Simplex j E} (hs : ∀ z, s z ∈ X)
    (y : BarySimplex j) : sendSimplex f s y = f (s y) := by
  rw [sendSimplex,dif_pos (df.comp_continuous s.continuous hs)]
  rfl

lemma On.send_to (h : On X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    On Y (send f j c) := by
  apply WordPrism.carry (send f j) c (fun t => ∀ y, t y ∈ Y)
  intro s hs
  change On Y (send f j (Finsupp.single s 1))
  rw [send_one]
  exact On.atom _ fun y => (send_eval df (h s hs) y).symm ▸ hf (h s hs y)

lemma On.send_carrier (h : On X c) (df : ContinuousOn f X) {W : Set E}
    (w : On W c) (hf : ∀ x ∈ X, x ∈ W → f x ∈ Y) : On Y (send f j c) :=
  (h.both w).send_to (df.mono inter_subset_left) (fun x hx => hf x hx.1 hx.2)

lemma send_bd {c : Chain (j+1) E} (df : ContinuousOn f X) (h : On X c) :
    boundary j (send f (j+1) c) = send f j (boundary j c) := by
  apply WordPrism.agree ((boundary j).comp (send f (j+1))) ((send f j).comp (boundary j)) c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_one,boundary,boundary,
    Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : simplexFace (sendSimplex f s) i = sendSimplex f (simplexFace s i) := by
    apply ContinuousMap.ext
    intro y
    rw [send_eval df (fun x => h s hs (_root_.stdSimplex.map i.succAbove x))]
    exact send_eval df (h s hs) _
  rw [e]
  exact Finsupp.mapDomain_single.symm

lemma send_back [Zero E] {g : F → E} (df : ContinuousOn f X) (dg : ContinuousOn g Y)
    (hf : MapsTo f X Y) (left : ∀ x ∈ X, g (f x) = x) (h : On X c) :
    send g j (send f j c) = c := by
  apply WordPrism.agree ((send g j).comp (send f j)) LinearMap.id c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.id_apply,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  have ht (x) : sendSimplex f s x ∈ Y := by
    rw [send_eval df (h s hs)]
    exact hf (h s hs x)
  rw [send_eval dg ht,send_eval df (h s hs),left _ (h s hs y)]

lemma Fills.send_to (h : Fills X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    Fills Y (send f j c) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,hb.send_to df hf,send_bd df hb⟩

lemma send_closed (hc : Closed c) (df : ContinuousOn f X) (h : On X c) :
    Closed (send f j c) := by
  cases j with
  | zero =>
    refine ⟨trivial,fun _ => Eq.trans ?_ (hc.2 rfl)⟩
    apply WordPrism.agree ((wt 0).comp (send f 0)) (wt 0) c
    intro s _
    rw [LinearMap.comp_apply,send_one,wt_one,wt_one]
  | succ j =>
    apply Closed.pos
    rw [send_bd df h,show boundary j c = 0 from hc.1,map_zero]

end Transport

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Points
variable {E : Type} [TopologicalSpace E] {X : Set E} {j : ℕ}
    {p : E} {c : Chain j E}

def point (j : ℕ) (p : E) : Chain j E :=
  Finsupp.single (ContinuousMap.const _ p) 1

lemma point_on (hp : p ∈ X) (j : ℕ) : On X (point j p) :=
  On.atom _ fun _ => hp

lemma point_wt (j : ℕ) (p : E) : wt j (point j p) = 1 := wt_one _

lemma point_bd (j : ℕ) (p : E) :
    boundary j (point (j+1) p) = parity j • point j p := by
  rw [point,boundary,Finsupp.linearCombination_single,one_smul,parity,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  rfl

lemma Fills.constant [Zero E] (hc : Closed c) (hp : p ∈ X) :
    Fills X (send (fun _ : E => p) j c) := by
  have eq : send (fun _ : E => p) j c = wt j c • point j p := by
    let g : Chain j E →ₗ[ℚ] Chain j E := (wt j).smulRight (point j p)
    apply WordPrism.agree _ g c
    intro s _
    rw [send_one]
    change _ = wt j (Finsupp.single s 1) • point j p
    rw [wt_one,one_smul]
    unfold point
    congr 1
    apply ContinuousMap.ext
    intro y
    exact send_eval (f:=fun _ : E => p) (s:=s) (X:=Set.univ) continuous_const.continuousOn
      (fun _ => trivial) y
  rw [eq]
  cases j with
  | zero =>
    rw [hc.2 rfl,zero_smul]
    exact Fills.zero _
  | succ j =>
    have he := wt_bd c
    rw [show boundary j c = 0 from hc.1,map_zero] at he
    refine ⟨_,(point_on hp (j+2)).scale (wt (j+1) c),?_⟩
    rw [map_smul,point_bd,smul_smul,parity_succ,mul_sub,mul_one,mul_comm _ (parity j),
      ← he,sub_zero]

end Points

section Segment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} {X : Set E}
    {c : Chain j E} {f : E → E}

def line (f : E → E) (x : E) (r : ℝ) := x + r • (f x - x)

def move (f : E → E) (hf : Continuous f) : WordPrism.Motion E :=
  fun n s =>
    ⟨fun p => line f (s p.1) (p.2.val 1),by
      have h := s.continuous.comp (continuous_fst (Y:=BarySimplex 1))
      have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
        (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      exact h.add (t.smul ((hf.comp h).sub h))⟩

lemma line_fill (hf : Continuous f) (hc : IsCycle c)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1, line f (s x) r ∈ X) :
    Fills X (c - send f j c) := by
  let H := move f hf
  refine ⟨WordPrism.sweep H j c,WordPrism.sweep_inside H ?_,?_⟩
  · exact fun s hs p => good s hs p.1 _ ⟨p.2.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine WordPrism.sweep_bound (fun _ _ => True) H (fun _ => sendSimplex f)
      ?_ ?_ ?_ c hc (fun _ _ => trivial)
    · intro n s _
      apply ContinuousMap.ext
      intro y
      change line f (s y) ((_root_.stdSimplex.vertex (0 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intro n s _
      apply ContinuousMap.ext
      intro y
      rw [send_eval (hf.continuousOn (s:=Set.univ)) (fun _ => trivial)]
      change line f (s y) ((_root_.stdSimplex.vertex (1 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intros
      rfl

lemma line_inside {U : Set E} (hf : Continuous f) (hc : IsCycle c) (h : On U c)
    (good : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1, line f x r ∈ X) :
    Fills X (c - send f j c) :=
  line_fill hf hc fun s hs x => good _ (h s hs x)

lemma cone (hc : Closed c) {p : E} (hp : p ∈ X)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1,
      line (fun _ => p) (s x) r ∈ X) : Fills X c :=
  (line_fill continuous_const hc.1 good).plus (Fills.constant hc hp)

lemma fill_all (hc : Closed c) : Fills Set.univ c :=
  cone hc (p:=(0:E)) trivial fun _ _ _ _ _ => trivial

lemma fill_convex (cv : Convex ℝ X) (ne : X.Nonempty) (h : On X c)
    (hc : Closed c) : Fills X c := by
  obtain ⟨p,hp⟩ := ne
  apply cone hc hp
  intro s hs x r hr
  rw [line,smul_sub,show s x + (r • p - r • s x) = (1-r) • s x + r • p by
    rw [sub_smul,one_smul]; abel]
  exact cv (h s hs x) hp (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

end Segment

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j r : ℕ} {U V X : Set E}

def Acyclic (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → Fills U z

def RankOne (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → ¬ Fills U z →
  ∀ c : Chain j E, On U c → Closed c → ∃ s : ℚ, Fills U (c-s • z)

def Profile (U : Set E) (r : ℕ) : Prop :=
  ∀ j, (j+1 ≠ r → Acyclic U j) ∧ RankOne U j

lemma profile_empty : Profile (∅ : Set E) 0 := by
  have a (j) : Acyclic (∅ : Set E) j := by
    intro z hz _
    rw [hz.empty]
    exact Fills.zero _
  exact fun j => ⟨fun _ => a j,fun z h g nf => (nf (a j z h g)).elim⟩

structure Sides (U V : Set E) (c u v : Chain j E) : Prop where
  left : On U u
  right : On V v
  eqn : Fills (U ∪ V) (c-(u+v))

namespace Sides
variable {c u v z p q : Chain j E}

lemma exist (op : IsOpen U) (oq : IsOpen V) (h : On (U ∪ V) c) (g : Closed c) :
    ∃ u v, Sides U V c u v := by
  cases j with
  | zero =>
    have a : Cut U V c := by
      apply Cut.of_small
      intro s hs
      let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
      rcases h.support hs t with hy|hy
      · exact .inl fun y => by rw [OMA.R_wp_hodge_conjecture_R2.baryZero_eq y t]; exact hy
      · exact .inr fun y => by rw [OMA.R_wp_hodge_conjecture_R2.baryZero_eq y t]; exact hy
    obtain ⟨u,v,hu,hv,rfl⟩ := a
    exact ⟨_,_,hu,hv,by rw [sub_self]; exact Fills.zero _⟩
  | succ j =>
    have b : Cut U V (boundary j c) := by rw [show boundary j c = 0 from g.1]; exact Cut.zero _ _
    obtain ⟨w,hw,u,v,hu,hv,e⟩ :=
      Cut.split h op oq h inter_subset_right inter_subset_right b
    exact ⟨_,_,hu,hv,w,hw,by rw [← e]; abel⟩

lemma diff (a : Sides U V c u v) (b : Sides U V z p q) (s : ℚ) :
    Sides U V (c-s • z) (u-s • p) (v-s • q) := by
  obtain ⟨r,hr,er⟩ := a.eqn
  obtain ⟨w,hw,ew⟩ := b.eqn
  refine ⟨a.left.sub (b.left.scale s),a.right.sub (b.right.scale s),_,hr.sub (hw.scale s),?_⟩
  rw [map_sub,map_smul,er,ew,smul_sub,smul_add]
  abel

lemma close (a : Sides U V c u v) (g : Closed c) : Closed (u+v) := by
  obtain ⟨w,_,e⟩ := a.eqn
  have b := g.sub (Closed.bd w)
  rwa [e,sub_sub_cancel] at b

lemma join (a : Sides U V c u v) {p q : Chain j E}
    (l : Fills U p) (r : Fills V q) (e : p+q = u+v) : Fills (U ∪ V) c := by
  apply a.eqn.plus
  rw [← e]
  exact (l.mono subset_union_left).add (r.mono subset_union_right)

variable (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
include al ar

lemma if_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (zero : wt 0 u = 0) : Fills (U ∪ V) c := by
  have z := (a.close g).2 rfl
  rw [map_add,zero,zero_add] at z
  exact a.join (al _ _ a.left ⟨trivial,fun _ => zero⟩)
    (ar _ _ a.right ⟨trivial,fun _ => z⟩) rfl

lemma at_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (hp : (U ∩ V).Nonempty) : Fills (U ∪ V) c := by
  obtain ⟨x,hx⟩ := hp
  let w := wt 0 u • point 0 x
  have hw : wt 0 w = wt 0 u := by simp [w,point_wt]
  have z := (a.close g).2 rfl
  rw [map_add] at z
  have gl : Closed (u-w) := ⟨trivial,fun _ => by rw [map_sub,hw,sub_self]⟩
  have gr : Closed (w+v) := ⟨trivial,fun _ => by rw [map_add,hw,z]⟩
  exact a.join (al _ _ (a.left.sub ((point_on hx.1 0).scale _)) gl)
    (ar _ _ (((point_on hx.2 0).scale _).add a.right) gr) (by abel)

omit al ar in
lemma balance {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    boundary j v = -boundary j u := by
  have h : boundary j (u+v) = 0 := (a.close g).1
  rw [map_add,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

omit al ar in
lemma cut_on {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    On (U ∩ V) (boundary j u) := by
  have h := a.right.bd.neg
  rw [a.balance g,neg_neg] at h
  exact a.left.bd.both h

lemma at_pos {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c)
    (hf : Fills (U ∩ V) (boundary j u)) : Fills (U ∪ V) c := by
  obtain ⟨w,hw,e⟩ := hf
  have gl : Closed (u-w) := Closed.pos (by rw [map_sub,e,sub_self])
  have gr : Closed (w+v) := Closed.pos (by rw [map_add,e,a.balance g,add_neg_cancel])
  exact a.join (al _ _ (a.left.sub (hw.mono inter_subset_left)) gl)
    (ar _ _ ((hw.mono inter_subset_right).add a.right) gr) (by abel)

end Sides

lemma profile_union (op : IsOpen U) (oq : IsOpen V)
    (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
    (h : Profile (U ∩ V) r) (ne : r ≠ 0 → (U ∩ V).Nonempty) :
    Profile (U ∪ V) (r+1) := by
  intro j
  constructor
  · intro hj c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    cases j with
    | zero => exact a.at_zero al ar gc (ne (by omega))
    | succ j => exact a.at_pos al ar gc ((h j).1 (by omega) _ (a.cut_on gc) (Closed.bd _))
  · intro z hz gz nf c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    obtain ⟨p,q,b⟩ := Sides.exist op oq hz gz
    cases j with
    | zero =>
      have nz : wt 0 p ≠ 0 := fun e => nf (b.if_zero al ar gz e)
      let s := wt 0 u / wt 0 p
      refine ⟨s,(a.diff b s).if_zero al ar (gc.sub (gz.scale s)) ?_⟩
      rw [map_sub,map_smul,smul_eq_mul,show s * wt 0 p = wt 0 u from div_mul_cancel₀ _ nz,sub_self]
    | succ j =>
      have nb : ¬ Fills (U ∩ V) (boundary j p) := fun f => nf (b.at_pos al ar gz f)
      obtain ⟨s,fs⟩ := (h j).2 _ (b.cut_on gz) (Closed.bd _) nb _ (a.cut_on gc) (Closed.bd _)
      refine ⟨s,(a.diff b s).at_pos al ar (gc.sub (gz.scale s)) ?_⟩
      rwa [map_sub,map_smul]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {I : Finset ι} {i : ι} {S : Set ℝ}

def outside (a b : ι → ℝ) (I : Finset ι) : Set (ι → ℝ) :=
  {x | ∃ i ∈ I, x i < a i ∨ b i < x i}

def slab (i : ι) (S : Set ℝ) : Set (ι → ℝ) := {x | x i ∈ S}

omit [Fintype ι] in
lemma outside_open (a b : ι → ℝ) (I : Finset ι) : IsOpen (outside a b I) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨i,hi,e⟩
  refine ⟨(fun y : ι → ℝ => y i) ⁻¹' (Iio (a i) ∪ Ioi (b i)),
    fun y hy => ⟨i,hi,hy⟩,?_,e⟩
  exact (isOpen_Iio.union isOpen_Ioi).preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_open (op : IsOpen S) (i : ι) : IsOpen (slab i S) :=
  op.preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_convex (cs : Convex ℝ S) (i : ι) : Convex ℝ (slab i S) :=
  fun _ hx _ hy _ _ p q e => cs hx hy p q e

lemma spread_coordinate (hi : i ∉ I) (a b : ι → ℝ) (cs : Convex ℝ S) (ne : S.Nonempty)
    (j : ℕ) : Acyclic (outside a b I ∪ slab i S) j := by
  classical
  intro c hc gc
  obtain ⟨t,ht⟩ := ne
  let f : (ι → ℝ) → (ι → ℝ) := fun x => Function.update x i t
  have df : Continuous f := continuous_id.update i continuous_const
  have h : MapsTo f (outside a b I ∪ slab i S) (slab i S) := by
    intro x _
    change Function.update x i t i ∈ S
    simpa only [Function.update_self] using ht
  have g (x) (hx : x ∈ outside a b I ∪ slab i S) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      line f x r ∈ outside a b I ∪ slab i S := by
    rcases hx with ⟨k,hk,e⟩|hx
    · left
      refine ⟨k,hk,?_⟩
      have hki : k ≠ i := by rintro rfl; exact hi hk
      have eq : line f x r k = x k := by simp [line,f,hki]
      rwa [eq]
    · right
      rw [line,smul_sub,show x + (r • f x - r • x) = (1-r) • x + r • f x by
        rw [sub_smul,one_smul]; abel]
      exact slab_convex cs i hx (h (Or.inr hx)) (sub_nonneg.mpr hr.2)
        hr.1 (sub_add_cancel _ _)
  apply (line_inside df gc.1 hc g).plus
  have nt : (slab i S).Nonempty := ⟨fun _ => t,ht⟩
  exact (fill_convex (slab_convex cs i) nt (hc.send_to df.continuousOn h)
    (send_closed gc df.continuousOn hc)).mono subset_union_right

lemma outside_profile (ab : a ≤ b) (I : Finset ι) :
    Profile (outside a b I) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show outside a b ∅ = ∅ by ext; simp [outside],Finset.card_empty]
    exact profile_empty
  | @insert i I hi ih =>
    let D := outside a b I
    let U := D ∪ slab i (Iio (a i))
    let V := D ∪ slab i (Ioi (b i))
    have inter : U ∩ V = D := by
      ext x
      constructor
      · rintro ⟨h|h,g|g⟩
        · exact h
        · exact h
        · exact g
        · exact False.elim ((not_lt.mpr (ab i)) (lt_trans (show b i < x i from g)
            (show x i < a i from h)))
      · exact fun h => ⟨.inl h,.inl h⟩
    have union : outside a b (insert i I) = U ∪ V := by
      ext x
      constructor
      · rintro ⟨k,hk,e⟩
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e.elim (fun m => .inl (.inr m)) (fun m => .inr (.inr m))
        · exact .inl (.inl ⟨k,h,e⟩)
      · have h : x ∈ D → x ∈ outside a b (insert i I) := by
          rintro ⟨k,hk,e⟩
          exact ⟨k,Finset.mem_insert_of_mem hk,e⟩
        rintro ((g|g)|(g|g))
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inl g⟩
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inr g⟩
    rw [union,Finset.card_insert_of_notMem hi]
    have op : IsOpen D := outside_open _ _ _
    refine profile_union (op.union (slab_open isOpen_Iio _))
      (op.union (slab_open isOpen_Ioi _))
      (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio)
      (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi) ?_ ?_
    · rwa [inter]
    · rw [inter]
      intro pos
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
      exact ⟨fun _ => a k - 1,k,hk,.inl (sub_lt_self _ zero_lt_one)⟩

lemma box_profile (ab : a ≤ b) :
    Profile (Icc a b)ᶜ (Fintype.card ι) := by
  have eq : (Icc a b)ᶜ = outside a b Finset.univ := by
    ext x
    change ¬ (a ≤ x ∧ x ≤ b) ↔ ∃ i ∈ (Finset.univ : Finset ι), x i < a i ∨ b i < x i
    constructor
    · intro h
      by_contra hn
      have e (i) : ¬ x i < a i ∧ ¬ b i < x i := not_or.mp (fun g => hn ⟨i,Finset.mem_univ i,g⟩)
      exact h ⟨fun i => le_of_not_gt (e i).1,fun i => le_of_not_gt (e i).2⟩
    · rintro ⟨i,_,h|h⟩ ⟨l,r⟩
      · exact (not_lt.mpr (l i)) h
      · exact (not_lt.mpr (r i)) h
  rw [eq]
  exact outside_profile ab _

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j m : ℕ}
    {X Y A B K L O : Set E} {P Q : Set F}

lemma bd_bd (j : ℕ) (c : Chain (j+2) E) : boundary j (boundary (j+1) c) = 0 :=
  WordPrism.edge_square j c

structure Rel (X K : Set E) (c : Chain (j+1) E) : Prop where
  inside : On X c
  bd : On Kᶜ (boundary j c)

def Van (X K : Set E) (c : Chain j E) : Prop :=
  ∃ w, On X w ∧ On Kᶜ (c-boundary j w)

def TrivAt (X K : Set E) (j : ℕ) : Prop :=
  ∀ c : Chain (j+1) E, Rel X K c → Van X K c

def TopOne (X K : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain (j+1) E, Rel X K z → ¬ Van X K z →
  ∀ c : Chain (j+1) E, Rel X K c → ∃ r : ℚ, Van X K (c-r • z)

structure Facts (m : ℕ) (X K : Set E) : Prop where
  off : ∀ j, j+1 ≠ m → TrivAt X K j
  rank : ∀ j, TopOne X K j
  persist : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel X K c → ∀ x ∈ K, Van X {x} c → Van X K c

namespace Rel
variable {c d : Chain (j+1) E}

lemma restrict (h : Rel X K c) (g : L ⊆ K) : Rel X L c :=
  ⟨h.inside,h.bd.mono (compl_subset_compl.mpr g)⟩

lemma sub (h : Rel X K c) (g : Rel X K d) : Rel X K (c-d) :=
  ⟨h.inside.sub g.inside,by rw [map_sub]; exact h.bd.sub g.bd⟩

lemma add (h : Rel X K c) (g : Rel X K d) : Rel X K (c+d) :=
  ⟨h.inside.add g.inside,by rw [map_add]; exact h.bd.add g.bd⟩

lemma scale (h : Rel X K c) (r : ℚ) : Rel X K (r • c) :=
  ⟨h.inside.scale _,by rw [map_smul]; exact h.bd.scale r⟩

lemma cycle (h : On X c) (g : boundary j c = 0) (K : Set E) : Rel X K c :=
  ⟨h,by rw [g]; exact On.zero _⟩

lemma send_to [Zero F] {f : E → F} (h : Rel X K c) (df : ContinuousOn f X)
    (hf : MapsTo f X P) (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Rel P Q (send f (j+1) c) :=
  ⟨h.inside.send_to df hf,by
    rw [send_bd df h.inside]
    exact h.inside.bd.send_carrier df h.bd hp⟩

end Rel

namespace Van
variable {c d : Chain j E}

lemma mono (h : Van X K c) (s : X ⊆ Y) : Van Y K c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu.mono s,e⟩

lemma restrict (h : Van X K c) (s : L ⊆ K) : Van X L c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu,e.mono (compl_subset_compl.mpr s)⟩

lemma off (h : On Kᶜ c) (X : Set E) : Van X K c :=
  ⟨0,On.zero _,by rw [map_zero,sub_zero]; exact h⟩

lemma zero (X K : Set E) : Van X K (0 : Chain j E) := off (On.zero _) X

lemma empty (X : Set E) (c : Chain j E) : Van X ∅ c :=
  off (by rw [compl_empty]; exact On.univ _) _

lemma sub (h : Van X K c) (g : Van X K d) : Van X K (c-d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.sub hv,?_⟩
  rw [map_sub]
  convert h.sub g using 1
  abel

lemma add (h : Van X K c) (g : Van X K d) : Van X K (c+d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.add hv,?_⟩
  rw [map_add]
  convert h.add g using 1
  abel

lemma scale (h : Van X K c) (r : ℚ) : Van X K (r • c) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu.scale r,by rw [map_smul,← smul_sub]; exact h.scale r⟩

lemma cancel {s : ℚ} (h : Van X K (s • c)) (hs : s ≠ 0) : Van X K c := by
  simpa only [inv_smul_smul₀ hs] using h.scale s⁻¹

lemma plus (h : Van X K (c-d)) (g : Van X K d) : Van X K c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {u : Chain (j+1) E} (h : On X u) (K : Set E) : Van X K (boundary j u) :=
  ⟨_,h,by rw [sub_self]; exact On.zero _⟩

lemma near [T2Space E] {x : E} (h : Van X {x} c) : ∀ᶠ y in 𝓝 x, Van X {y} c := by
  obtain ⟨u,hu,g⟩ := h
  exact g.near.mono fun _ hy => ⟨u,hu,hy⟩

lemma send_to [Zero F] {f : E → F} (v : Van X K c) (h : On X c)
    (df : ContinuousOn f X) (hf : MapsTo f X P)
    (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Van P Q (send f j c) := by
  obtain ⟨u,hu,g⟩ := v
  refine ⟨_,hu.send_to df hf,?_⟩
  rw [send_bd df hu,← map_sub]
  exact (h.sub hu.bd).send_carrier df g hp

lemma fill_bd {z : Chain (j+1) E} (v : Van X K z) : Fills Kᶜ (boundary j z) := by
  obtain ⟨u,_,h⟩ := v
  exact ⟨_,h,by rw [map_sub,bd_bd,sub_zero]⟩

lemma of_fill_bd {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set D}
    {z : Chain (j+1) D} (h : Fills Kᶜ (boundary j z)) : Van Set.univ K z := by
  obtain ⟨u,hu,e⟩ := h
  have g : Closed (z-u) := Closed.pos (by rw [map_sub,e,sub_self])
  obtain ⟨w,hw,b⟩ := fill_all g
  exact ⟨w,hw,by rw [b,sub_sub_cancel]; exact hu⟩

lemma excise (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    (v : Van X K c) (h : On (X ∩ O) c) : Van (X ∩ O) K c := by
  obtain ⟨w,hw,e⟩ := v
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j w) :=
    ⟨c,boundary j w - c,h,(hw.bd.sub (h.mono inter_subset_left)).both
      (by rw [← neg_sub]; exact e.neg),by abel⟩
  have cov : On (O ∪ Kᶜ) w := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨d,_,u,r,hu,hr,eq⟩ := Cut.split hw o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,hu,?_⟩
  have e' := e.add (hr.bd.mono inter_subset_right)
  rw [rel] at e'
  convert e' using 1
  abel

end Van

lemma Rel.localize {c : Chain (j+1) E} (h : Rel X K c)
    (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O) :
    ∃ u, Rel (X ∩ O) K u ∧ Van X K (c-u) := by
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j c) :=
    ⟨0,_,On.zero _,h.inside.bd.both h.bd,(zero_add _).symm⟩
  have cov : On (O ∪ Kᶜ) c := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨w,hw,u,r,hu,hr,eq⟩ :=
    Cut.split h.inside o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,⟨hu,?_⟩,w,hw,?_⟩
  · have e' := h.bd.sub (hr.bd.mono inter_subset_right)
    rw [rel,add_sub_cancel_right] at e'
    exact e'
  · rw [sub_right_comm,eq,add_sub_cancel_left]
    exact hr.mono inter_subset_right

lemma Van.union_of_triv {c : Chain (j+1) E} (ck : IsClosed K) (cl : IsClosed L)
    (tr : TrivAt X (K ∩ L) (j+1)) (hc : On X c) (a : Van X K c) (b : Van X L c) :
    Van X (K ∪ L) c := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨v,hv,g⟩ := b
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary (j+1) (u-v)) :=
    ⟨_,_,((hc.sub hu.bd).both h).neg,(hc.sub hv.bd).both g,by rw [map_sub]; abel⟩
  have r : Rel X (K ∩ L) (u-v) := by
    refine ⟨hu.sub hv,?_⟩
    rw [map_sub]
    have a := g.mono (compl_subset_compl.mpr (show K ∩ L ⊆ L from inter_subset_right))
    have b := h.mono (compl_subset_compl.mpr (show K ∩ L ⊆ K from inter_subset_left))
    convert a.sub b using 1
    abel
  obtain ⟨w,hw,ew⟩ := tr _ r
  rw [compl_inter] at ew
  have cut' : Cut (X ∩ Kᶜ) (X ∩ Lᶜ)
      (boundary (j+1) (u-v-boundary (j+2) w)) := by
    rw [map_sub,bd_bd,sub_zero]
    exact cut
  obtain ⟨d,_,p,q,hp,hq,eq⟩ :=
    Cut.split (r.inside.sub hw.bd) ck.isOpen_compl cl.isOpen_compl ew Subset.rfl Subset.rfl cut'
  have e := congrArg (boundary (j+1)) eq
  simp only [map_sub,map_add,bd_bd,sub_zero] at e
  have e' : boundary (j+1) (u-p) = boundary (j+1) (v+q) := by
    rw [map_sub,map_add]
    exact sub_eq_iff_eq_add.mpr (by rw [← sub_add_cancel (boundary (j+1) u) (boundary (j+1) v),e]; abel)
  refine ⟨_,hu.sub (hp.mono inter_subset_left),?_⟩
  rw [compl_union]
  apply On.both
  · rw [map_sub]
    convert h.add (hp.bd.mono inter_subset_right) using 1
    abel
  · rw [e',map_add]
    convert g.sub (hq.bd.mono inter_subset_right) using 1
    abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Coord
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {m : ℕ}

lemma facts_of_profile (h : Profile Kᶜ m)
    (p : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel univ K c → ∀ x ∈ K,
      Van univ {x} c → Van univ K c) : Facts m univ K := by
  refine ⟨?_,?_,p⟩
  · intro j ne c g
    exact Van.of_fill_bd ((h j).1 ne _ g.bd (Closed.bd _))
  · intro j z hz nz c hc
    obtain ⟨r,u⟩ := (h j).2 _ hz.bd (Closed.bd _) (fun f => nz (Van.of_fill_bd f))
      _ hc.bd (Closed.bd _)
    exact ⟨r,Van.of_fill_bd (by rw [map_sub,map_smul]; exact u)⟩

def dil (p : E) (s : ℝ) (x : E) := x + s • (x-p)

lemma dil_cont (p : E) (s : ℝ) : Continuous (dil p s) :=
  continuous_id.add (continuous_const.smul (continuous_id.sub continuous_const))

lemma dil_far {p : E} {D : Set E} (hD : IsCompact D) (hp : p ∉ D) (hK : IsCompact K) :
    ∃ s : ℝ, 0 ≤ s ∧ MapsTo (dil p s) D Kᶜ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨R,hR,sR⟩ := hK.isBounded.subset_ball_lt 0 p
  let s := R/r
  have hs : 0 ≤ s := le_of_lt (div_pos hR hr)
  refine ⟨s,hs,?_⟩
  intro x hx hk
  have e : dil p s x - p = (1+s) • (x-p) := by
    rw [dil,add_smul,one_smul]
    abel
  have a : r ≤ dist x p := le_of_not_gt (fun g => (sub (Metric.mem_ball.mpr g)) hx)
  have b := Metric.mem_ball.mp (sR hk)
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+s),
    ← dist_eq_norm] at b
  have f : R ≤ s * dist x p := by
    calc
      R = s * r := (div_mul_cancel₀ R hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left a hs
  rw [add_mul,one_mul] at b
  linarith

lemma dil_compl (cv : Convex ℝ K) {p : E} (hp : p ∈ K) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ∉ K) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    line (dil p s) x r ∉ K := by
  intro h
  let t := r*s
  have t0 : 0 ≤ t := mul_nonneg hr.1 hs
  have o : 0 < 1+t := by linarith
  have a : (1+t)⁻¹ + t/(1+t) = 1 := by
    rw [← one_div,← add_div,div_self o.ne']
  have k := cv h hp (inv_nonneg.mpr o.le) (div_nonneg t0 o.le) a
  apply hx
  have e : (1+t)⁻¹ • line (dil p s) x r + (t/(1+t)) • p = x := by
    have el : line (dil p s) x r = (1+t) • x - t • p := by
      rw [line,dil,add_sub_cancel_left,smul_smul,add_smul,one_smul,smul_sub]
      unfold t
      abel
    rw [el,smul_sub,inv_smul_smul₀ o.ne',smul_smul,mul_comm (1+t)⁻¹ t,← div_eq_mul_inv,
      sub_add_cancel]
  rwa [e] at k

lemma persist_convex (cv : Convex ℝ K) (hK : IsCompact K)
    {j : ℕ} {c : Chain (j+1) E} (h : Rel univ K c) (p : E) (hp : p ∈ K)
    (v : Van univ {p} c) : Van univ K c := by
  obtain ⟨u,hu,e⟩ := v.fill_bd
  obtain ⟨s,hs,m⟩ := dil_far (compact_carrier u) (misses.mp hu) hK
  have df := dil_cont p s
  apply Van.of_fill_bd
  apply (line_inside df (WordPrism.edge_cycle j c) h.bd (fun _ hx => dil_compl cv hp hs hx)).plus
  rw [← e]
  exact (Fills.bd (on_carrier u)).send_to df.continuousOn m

end Coord

lemma coord_facts {ι : Type} [Fintype ι] {a b : ι → ℝ} (ab : a ≤ b) :
    Facts (Fintype.card ι) univ (Icc a b) :=
  facts_of_profile (box_profile ab) (persist_convex (convex_Icc _ _) isCompact_Icc)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {X : Set E}

structure Window (X : Set E) (F : Type) [TopologicalSpace F] where
  O : Set E
  op : IsOpen O
  f : E → F
  g : F → E
  df : ContinuousOn f (X ∩ O)
  dg : Continuous g
  hits : ∀ y, g y ∈ X ∩ O
  left : ∀ x ∈ X ∩ O, g (f x) = x
  right : ∀ y, f (g y) = y

namespace Window
variable (w : Window X F) {B : Set F} {j m : ℕ}

def dom := X ∩ w.O

lemma dom_mem (y : F) : w.g y ∈ w.dom := w.hits y

lemma inj : Function.Injective w.g := Function.LeftInverse.injective w.right

lemma image_dom (B : Set F) : w.g '' B ⊆ w.dom := image_subset_iff.mpr fun y _ => w.hits y

lemma image_x (B : Set F) : w.g '' B ⊆ X := (w.image_dom B).trans inter_subset_left

lemma image_o (B : Set F) : w.g '' B ⊆ w.O := (w.image_dom B).trans inter_subset_right

lemma avoid (x : E) (hx : x ∈ w.dom) (h : x ∉ w.g '' B) : w.f x ∉ B :=
  fun m => h ⟨_,m,w.left x hx⟩

lemma avoid_back (y : F) (_ : y ∈ (univ : Set F)) (h : y ∉ B) : w.g y ∉ w.g '' B :=
  by
    rintro ⟨z,hz,e⟩
    exact h (w.inj e ▸ hz)

variable [Zero E] [Zero F]

omit [Zero E] in
lemma transfer_rel {c : Chain (j+1) E} (h : Rel w.dom (w.g '' B) c) :
    Rel univ B (send w.f (j+1) c) :=
  h.send_to w.df (fun _ _ => trivial) w.avoid

lemma transfer_van {c : Chain j E} (h : On w.dom c) :
    Van w.dom (w.g '' B) c ↔ Van univ B (send w.f j c) := by
  constructor
  · intro v
    exact v.send_to h w.df (fun _ _ => trivial) w.avoid
  · intro v
    have k := v.send_to (On.univ _) w.dg.continuousOn
      (show MapsTo w.g univ w.dom from fun y _ => w.hits y) w.avoid_back
    rwa [send_back (Y:=Set.univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left h] at k

lemma local_facts (h : Facts m univ B) :
    Facts m w.dom (w.g '' B) := by
  constructor
  · intro j hj c hc
    exact (w.transfer_van hc.inside).mpr (h.off _ hj _ (w.transfer_rel hc))
  · intro j z hz nz c hc
    obtain ⟨r,hr⟩ := h.rank _ _ (w.transfer_rel hz)
      (fun e => nz ((w.transfer_van hz.inside).mpr e)) _ (w.transfer_rel hc)
    refine ⟨r,(w.transfer_van (hc.sub (hz.scale r)).inside).mpr ?_⟩
    rwa [map_sub,map_smul]
  · intro j c hc x hx v
    obtain ⟨y,hy,rfl⟩ := hx
    apply (w.transfer_van hc.inside).mpr
    apply h.persist (w.transfer_rel hc) y hy
    apply (w.transfer_van hc.inside).mp
    rwa [Set.image_singleton]

end Window

lemma Facts.globalize [T1Space E] {O K : Set E} (op : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    {m : ℕ} (h : Facts m (X ∩ O) K) : Facts m X K := by
  constructor
  · intro j hj c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    exact e.plus ((h.off _ hj _ hd).mono inter_subset_left)
  · intro j z hz nz c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    obtain ⟨u,hu,g⟩ := hz.localize op ck s
    obtain ⟨r,hr⟩ := h.rank _ _ hu (fun v => nz (g.plus (v.mono inter_subset_left))) _ hd
    refine ⟨r,Van.plus (d:=d-r • u) ?_ (hr.mono inter_subset_left)⟩
    have k := e.sub (g.scale r)
    rw [smul_sub] at k
    convert k using 1
    abel
  · intro j c hc x hx v
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    have t := v.sub (e.restrict (singleton_subset_iff.mpr hx))
    rw [sub_sub_cancel] at t
    have u := t.excise op isClosed_singleton (singleton_subset_iff.mpr (s hx)) hd.inside
    exact e.plus ((h.persist hd x hx u).mono inter_subset_left)

lemma Window.facts [T2Space E] [Zero E] [Zero F] (w : Window X F) {B : Set F}
    (hb : IsCompact B) {m : ℕ} (h : Facts m univ B) : Facts m X (w.g '' B) :=
  (w.local_facts h).globalize w.op (hb.image w.dg).isClosed (w.image_o B)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {m j : ℕ} {X K L D : Set E}

lemma compact_fold (h : IsCompact K) (P : Set E → Prop) (e : P ∅)
    (step : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B)) :
    ∃ T, K ⊆ T ∧ P T := by
  let p := fun S : Set E => ∃ B, S ⊆ B ∧ ∀ T, P T → P (T ∪ B)
  have a : p K := by
    refine h.induction_on (p:=p) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,fun T ht => by rw [union_empty]; exact ht⟩
    · rintro U V s ⟨B,t,u⟩
      exact ⟨B,s.trans t,u⟩
    · rintro U V ⟨A,s,u⟩ ⟨B,t,v⟩
      exact ⟨A ∪ B,union_subset_union s t,fun T ht => by rw [← union_assoc]; exact v _ (u _ ht)⟩
    · intro x hx
      obtain ⟨B,g,d⟩ := step x hx
      exact ⟨B,g,B,Subset.rfl,d⟩
  obtain ⟨B,s,g⟩ := a
  exact ⟨B,s,by simpa only [empty_union] using g _ e⟩

def High (m : ℕ) (X K : Set E) : Prop := ∀ j, m < j+1 → TrivAt X K j

lemma high_empty : High m X ∅ := fun _ _ _ _ => Van.empty _ _

lemma Facts.high (h : Facts m X K) : High m X K := fun _ hj => h.off _ hj.ne'

lemma High.union (h : High m X K) (g : High m X L) (f : High m X (K ∩ L))
    (ck : IsClosed K) (cl : IsClosed L) : High m X (K ∪ L) := by
  intro j hj c hc
  refine Van.union_of_triv ck cl (f _ (by omega)) hc.inside
    (h j hj c (hc.restrict subset_union_left)) (g j hj c (hc.restrict subset_union_right))

lemma High.extend [T2Space E]
    (h : IsCompact K) (P : Set E → Prop) (emp : P ∅)
    (step : ∀ (D : Set E), IsOpen D → K ⊆ D →
      ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, IsCompact B ∧ B ⊆ D ∧ High m X B ∧
        ∀ T, IsCompact T → P T → High m X (T ∩ B) ∧ P (T ∪ B)) :
    High m X K := by
  intro j hj c hc
  let D := (carrier (boundary j c))ᶜ
  have op : IsOpen D := (compact_carrier _).isClosed.isOpen_compl
  have ks : K ⊆ D := fun x hx hy => hc.bd.carrier_sub hy hx
  let Q := fun T : Set E => IsCompact T ∧ T ⊆ D ∧ High m X T ∧ P T
  have f (x) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, Q T → Q (T ∪ B) := by
    obtain ⟨B,n,cB,sB,hB,v⟩ := step D op ks x hx
    refine ⟨B,n,?_⟩
    rintro T ⟨cT,sT,hT,pT⟩
    obtain ⟨i,p⟩ := v T cT pT
    exact ⟨cT.union cB,union_subset sT sB,hT.union hB i cT.isClosed cB.isClosed,p⟩
  obtain ⟨B,s,_,d,v,_⟩ := compact_fold h Q ⟨isCompact_empty,empty_subset _,high_empty,emp⟩ f
  exact (v j hj c ⟨hc.inside,(on_carrier _).mono fun x hx hy => d hy hx⟩).restrict s

variable {ι : Type} [Fintype ι]

open Metric in
lemma coord_basis {y : ι → ℝ} {T : Set (ι → ℝ)} (ht : T ∈ 𝓝 y) :
    ∃ a b, a ≤ b ∧ Icc a b ∈ 𝓝 y ∧ Icc a b ⊆ T := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let a := fun i => y i - r
  let b := fun i => y i + r
  have eq : closedBall y r = Icc a b := by
    rw [closedBall_pi y hr.le,← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc,a,b]
  rw [eq] at sub
  exact ⟨a,b,fun i => (sub_le_self (y i) hr.le).trans (le_add_of_nonneg_right hr.le),
    eq ▸ closedBall_mem_nhds y hr,sub⟩

namespace Window
variable (w : Window X (ι → ℝ))

def box (a b : ι → ℝ) := w.g '' Icc a b

omit [Fintype ι] in
lemma box_compact (a b : ι → ℝ) : IsCompact (w.box a b) := isCompact_Icc.image w.dg

omit [Fintype ι] in
lemma box_dom (a b : ι → ℝ) : w.box a b ⊆ w.dom := w.image_dom _

omit [Fintype ι] in
lemma box_inter (a b c d : ι → ℝ) :
    w.box a b ∩ w.box c d = w.box (a ⊔ c) (b ⊓ d) := by
  unfold box
  rw [← image_inter w.inj,Icc_inter_Icc]

lemma basis {x : E} (hx : x ∈ w.dom) (hD : D ∈ 𝓝 x) :
    ∃ a b, a ≤ b ∧ w.box a b ∈ 𝓝[X] x ∧ w.box a b ⊆ D := by
  have h : w.g ⁻¹' D ∈ 𝓝 (w.f x) := (w.dg.tendsto _)
    (show D ∈ 𝓝 (w.g (w.f x)) by rw [w.left x hx]; exact hD)
  obtain ⟨a,b,ab,nb,sub⟩ := coord_basis h
  refine ⟨a,b,ab,?_,image_subset_iff.mpr sub⟩
  rw [nhdsWithin_restrict X hx.2 w.op]
  have df := w.df x hx
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (df.preimage_mem_nhdsWithin nb))
    fun y hy => ⟨w.f y,hy.2,w.left y hy.1⟩

variable [T2Space E] [Zero E]

lemma box_facts {a b : ι → ℝ} (h : a ≤ b) : Facts (Fintype.card ι) X (w.box a b) :=
  w.facts isCompact_Icc (coord_facts h)

lemma box_high (a b : ι → ℝ) : High (Fintype.card ι) X (w.box a b) := by
  by_cases h : a ≤ b
  · exact (w.box_facts h).high
  · rw [box,Icc_eq_empty h,image_empty]; exact high_empty

lemma high (h : IsCompact K) (s : K ⊆ w.dom) : High (Fintype.card ι) X K := by
  let P := fun T : Set E => ∀ a b, High (Fintype.card ι) X (T ∩ w.box a b)
  have emp : P ∅ := fun _ _ => by rw [empty_inter]; exact high_empty
  refine High.extend h P emp ?_
  intro D op kd x hx
  obtain ⟨a,b,ab,nb,sb⟩ := w.basis (s hx) (op.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x (s.trans inter_subset_left) nb,w.box_compact a b,sb,
    w.box_high a b,?_⟩
  intro T cT pT
  refine ⟨pT a b,?_⟩
  intro c d
  rw [union_inter_distrib_right,w.box_inter]
  refine (pT c d).union (w.box_high _ _) ?_
    (cT.isClosed.inter (w.box_compact _ _).isClosed) (w.box_compact _ _).isClosed
  rw [inter_assoc,w.box_inter]
  exact pT _ _

end Window

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X K : Set E} {j m : ℕ}

/-- Only a real topological atlas is used. The charts cover all of affine space
after shrinking and reparametrization. -/
def Atlas (X : Set E) (m : ℕ) :=
  ∀ x ∈ X, ∃ w : Window X (Fin m → ℝ), x ∈ w.dom

variable [T2Space E] [Zero E]

lemma Atlas.box_near (a : Atlas X m) {x : E} (hx : x ∈ X) {D : Set E} (d : D ∈ 𝓝 x) :
    ∃ w : Window X (Fin m → ℝ), ∃ B ∈ 𝓝[X] x, IsCompact B ∧ B ⊆ w.dom ∧
      B ⊆ D ∧ Facts m X B := by
  obtain ⟨w,hw⟩ := a x hx
  obtain ⟨l,u,lu,n,s⟩ := w.basis hw d
  refine ⟨w,_,n,w.box_compact _ _,w.box_dom _ _,s,?_⟩
  simpa only [Fintype.card_fin] using w.box_facts lu

lemma Atlas.high (a : Atlas X m) (h : IsCompact K) (s : K ⊆ X) : High m X K := by
  refine High.extend h (fun _ => True) trivial ?_
  intro D op kd x hx
  obtain ⟨w,B,n,cB,g,sB,f⟩ := a.box_near (s hx) (op.mem_nhds (kd hx))
  refine ⟨B,nhdsWithin_mono x s n,cB,sB,f.high,fun T cT _ => ⟨?_,trivial⟩⟩
  simpa only [Fintype.card_fin] using w.high (cT.inter_right cB.isClosed)
    (inter_subset_right.trans g)

lemma Atlas.point (a : Atlas X m) {x : E} (hx : x ∈ X) : Facts m X {x} := by
  obtain ⟨w,hw⟩ := a x hx
  have u := w.box_facts (le_refl (w.f x))
  simpa only [Fintype.card_fin,Window.box,Icc_self,image_singleton,w.left x hw] using u

lemma Atlas.detect (a : Atlas X (j+1)) (cX : IsCompact X) {z : Chain (j+1) E}
    (hz : On X z) (v : ∀ x ∈ X, Van X {x} z) : Fills X z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ X, ∃ B ∈ 𝓝[X] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := a.box_near hx
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact a.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,u,hu,b⟩ := compact_fold cX P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  refine ⟨u,hu,?_⟩
  have e := (hz.sub hu.bd).both (b.mono (compl_subset_compl.mpr t))
  rw [inter_compl_self] at e
  exact (sub_eq_zero.mp e.empty).symm

lemma Atlas.nonzero (a : Atlas X (j+1)) (cX : IsCompact X) (p : IsPreconnected X)
    {z : Chain (j+1) E} (hz : On X z) (cz : boundary j z = 0) (nz : ¬ Fills X z) :
    ∀ x ∈ X, ¬ Van X {x} z := by
  have l (x) (hx : x ∈ X) : ∀ᶠ y in 𝓝[X] x, Van X {x} z ↔ Van X {y} z := by
    obtain ⟨_,B,n,_,_,_,f⟩ := a.box_near hx univ_mem
    have u := mem_of_mem_nhdsWithin hx n
    have h := Rel.cycle hz cz B
    filter_upwards [n] with y hy
    exact ⟨fun e => (f.persist h x u e).restrict (singleton_subset_iff.mpr hy),
      fun e => (f.persist h y hy e).restrict (singleton_subset_iff.mpr u)⟩
  intro x hx v
  apply nz
  apply a.detect cX hz
  intro y hy
  exact (p.induction₂ (fun u w => Van X {u} z ↔ Van X {w} z) l
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy).mp v

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open OMA.R_wp_hodge_conjecture_R2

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

open Metric

lemma projective_cont {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (h : HolLiftInto X U z) :
    ContinuousOn (fun v => projPt (z v)) U := by
  change ContinuousOn (projPt ∘ z) U
  apply ContinuousOn.comp _ h.2.1.continuousOn (t:={p | p ≠ 0}) (fun y hy => (h.2.2 y hy).1)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' hu)

lemma real_patch {E D F : Type} [TopologicalSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] D) {X V : Set E} {U : Set D} {g : D → E} {h : E → D}
    (ou : IsOpen U) (ov : IsOpen V) (dg : ContinuousOn g U)
    (im : g '' U = X ∩ V) (dh : ContinuousOn h (X ∩ V))
    (left : ∀ y ∈ U, h (g y) = y) (x : E) (hx : x ∈ X ∩ V) :
    ∃ w : Window X F, x ∈ w.dom := by
  have pair (z : E) (hz : z ∈ X ∩ V) : h z ∈ U ∧ g (h z) = z := by
    rw [← im] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [left _ hy]
    exact ⟨hy,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ou (h x) (pair x hx).1
  let B := ball (h x) r
  let P : OpenPartialHomeomorph D D := OpenPartialHomeomorph.univBall (h x) r
  have fP : ∀ z : D, z ∈ P.source := by simp [P]
  have tP : P.target = B := OpenPartialHomeomorph.univBall_target _ hr
  have hit (y : D) : P y ∈ B := tP ▸ P.map_source (fP y)
  have cp : Continuous P := OpenPartialHomeomorph.continuous_univBall _ _
  obtain ⟨S,os,es⟩ := continuousOn_iff'.mp dh B isOpen_ball
  let W := X ∩ (V ∩ S)
  have wh (u : E) (hu : u ∈ X ∩ V) : u ∈ S ↔ h u ∈ B := by
    have a := Set.ext_iff.mp es u
    simpa only [mem_inter_iff,mem_preimage,hu,and_true] using a.symm
  have ww : W ⊆ X ∩ V := fun _ hu => ⟨hu.1,hu.2.1⟩
  have hB (u : E) (hu : u ∈ W) : h u ∈ B := (wh u (ww hu)).mp hu.2.2
  let f := fun z => e.symm (P.symm (h z))
  let l := fun v => g (P (e v))
  have cf : ContinuousOn f W :=
    e.symm.continuous.comp_continuousOn
      (P.symm.continuousOn.comp (dh.mono ww) (by
        intro z hz
        change h z ∈ P.target
        rw [tP]
        exact hB z hz))
  have cl : Continuous l := dg.comp_continuous (cp.comp e.continuous) (fun u => sub (hit _))
  have hi (u : F) : l u ∈ W := by
    have i : P (e u) ∈ U := sub (hit _)
    have a : l u ∈ X ∩ V := im ▸ mem_image_of_mem g i
    refine ⟨a.1,a.2,(wh _ a).mpr ?_⟩
    rw [show l u = g (P (e u)) from rfl,left _ i]
    exact hit _
  have le (u : E) (hu : u ∈ W) : l (f u) = u := by
    have t : h u ∈ P.target := tP.symm ▸ hB _ hu
    unfold l f
    rw [e.apply_symm_apply,P.right_inv t,(pair _ (ww hu)).2]
  have ri (u : F) : f (l u) = u := by
    unfold l f
    rw [left _ (sub (hit _)),P.left_inv (fP _),e.symm_apply_apply]
  refine ⟨⟨V ∩ S,ov.inter os,f,l,cf,cl,hi,le,ri⟩,hx.1,hx.2,?_⟩
  exact (wh _ hx).mpr (mem_ball_self hr)

lemma complex_atlas {n k : ℕ} {X : Set (HSpace n)} (h : SmoothProj n (k+1) X) :
    Atlas X (2*k+2) := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  intro x hx
  obtain ⟨U,V,z,f,hz,ov,xv,im,df,l,_⟩ := h.2.2 x hx
  exact real_patch e hz.1 ov (projective_cont hz) im df l x ⟨hx,xv⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open scoped unitInterval

/-- Local choices with an open agreement relation. The adjustment in
'matchLocal' can be reused at every point where the second choice works. -/
structure Layers (A B : Type) [TopologicalSpace A] where
  ok : A → B → Prop
  eq : A → B → B → Prop
  has : ∀ x, ∃ a, ok x a
  valid : ∀ {x a}, ok x a → ∀ᶠ y in 𝓝 x, ok y a
  refl : ∀ x b, eq x b b
  sym : ∀ {x b c}, eq x b c → eq x c b
  trans : ∀ {x b c d}, eq x b c → eq x c d → eq x b d
  stable : ∀ {x b c}, ok x b → ok x c → ∀ᶠ y in 𝓝 x, eq y b c ↔ eq x b c
  matchLocal : ∀ {x b c}, ok x b → ok x c →
    ∃ d, eq x b d ∧ ∀ y, ok y c → ok y d

namespace Layers
variable {A B : Type} [TopologicalSpace A] (L : Layers A B)
    {H : I × A → A} {x : A} {t u : I} {b : B}

def Path (H : I × A → A) (x : A) (t : I) (f : I → B) :=
  ∀ s ≤ t, L.ok (H (s,x)) (f s) ∧ ∀ᶠ r in 𝓝[Iic t] s, L.eq (H (r,x)) (f s) (f r)

def Reach (H : I × A → A) (b : B) (x : A) (t : I) :=
  ∃ f : I → B, f 0 = b ∧ ∀ᶠ y in 𝓝 x, L.Path H y t f

lemma Path.restrict {L : Layers A B} {f : I → B}
    (p : L.Path H x u f) (h : t ≤ u) : L.Path H x t f :=
  fun s hs => ⟨(p s (hs.trans h)).1,
    (p s (hs.trans h)).2.filter_mono (nhdsWithin_mono _ (Iic_subset_Iic.mpr h))⟩

lemma Reach.restrict {L : Layers A B} (p : L.Reach H b x u) (h : t ≤ u) :
    L.Reach H b x t := by
  obtain ⟨f,ef,g⟩ := p
  exact ⟨f,ef,g.mono fun _ a => a.restrict h⟩

lemma grow_path {f : I → B} (p : L.Path H x t f) {d : B}
    (works : ∀ s ∈ Icc t u, L.ok (H (s,x)) d)
    (link : ∀ᶠ s in 𝓝 t, L.eq (H (s,x)) (f t) d) :
    L.Path H x u (fun s => if s ≤ t then f s else d) := by
  intro s hs
  dsimp only
  by_cases le : s ≤ t
  · rw [if_pos le]
    refine ⟨(p s le).1,?_⟩
    have pre := (eventually_nhdsWithin_iff.mp (p s le).2).filter_mono
      (nhdsWithin_le_nhds (s:=Iic u))
    rcases le.eq_or_lt with rfl|lt
    · filter_upwards [pre,link.filter_mono nhdsWithin_le_nhds] with r h k
      split_ifs with e
      · exact h e
      · exact k
    · filter_upwards [pre,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds lt)] with r h k
      rw [if_pos (show r ≤ t from k)]
      exact h k
  · rw [if_neg le]
    have lt := lt_of_not_ge le
    refine ⟨works _ ⟨lt.le,hs⟩,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lt)] with r h
    rw [if_neg (not_le.mpr (show t < r from h))]
    exact L.refl _ _

lemma grow (hc : Continuous H) (le : t ≤ u) (p : L.Reach H b x t)
    {a : B} (works : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc t u, L.ok (H (s,y)) a) :
    L.Reach H b x u := by
  obtain ⟨f,e,v⟩ := p
  have fa := (v.self_of_nhds t le_rfl).1
  have ca := works.self_of_nhds t ⟨le_rfl,le⟩
  obtain ⟨d,ed,od⟩ := L.matchLocal fa ca
  have near := (hc.tendsto (t,x)).eventually ((L.stable fa (od _ ca)).mono
    fun _ r => r.mpr ed)
  obtain ⟨J,hJ,V,hV,k⟩ := mem_nhds_prod_iff.mp near
  refine ⟨fun s => if s ≤ t then f s else d,by simp only [if_pos (show (0:I) ≤ t from t.property.1),e],?_⟩
  filter_upwards [v,works,hV] with y p w hy
  exact L.grow_path p (fun s h => od _ (w _ h))
    (show ∀ᶠ s in 𝓝 t, L.eq (H (s,y)) (f t) d from
      (show ∀ᶠ s in 𝓝 t, s ∈ J from hJ).mono fun _ h => k ⟨h,hy⟩)

lemma reach_all (hc : Continuous H) (start : ∀ y, L.ok (H (0,y)) b) (x : A) (s : I) :
    L.Reach H b x s := by
  have base : L.Reach H b x 0 :=
    ⟨fun _ => b,rfl,Eventually.of_forall fun y t ht => by
      have e : t = 0 := le_antisymm ht t.property.1
      subst t
      exact ⟨start y,Eventually.of_forall fun _ => L.refl _ _⟩⟩
  have near (t : I) : ∀ᶠ u in 𝓝 t, L.Reach H b x t ↔ L.Reach H b x u := by
    obtain ⟨a,ha⟩ := L.has (H (t,x))
    obtain ⟨J,hJ,V,hV,k⟩ := mem_nhds_prod_iff.mp ((hc.tendsto (t,x)).eventually (L.valid ha))
    have g (r q : I) (le : r ≤ q) (m : Icc r q ⊆ J) :
        L.Reach H b x r ↔ L.Reach H b x q := by
      refine ⟨fun p => L.grow hc le p (a:=a) ?_,fun p => p.restrict le⟩
      filter_upwards [hV] with y hy
      exact fun z hz => k ⟨m hz,hy⟩
    filter_upwards [ordConnectedComponent_mem_nhds.mpr hJ] with u hu
    have sub := mem_ordConnectedComponent.mp hu
    rcases le_total t u with h|h
    · exact g _ _ h (Icc_subset_uIcc.trans sub)
    · rw [uIcc_comm] at sub
      exact (g _ _ h (Icc_subset_uIcc.trans sub)).symm
  have e : L.Reach H b x 0 ↔ L.Reach H b x s :=
    isPreconnected_univ.induction₂ (fun r q => L.Reach H b x r ↔ L.Reach H b x q)
      (fun t _ => (near t).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm)
      (mem_univ 0) (mem_univ s)
  exact e.mp base

end Layers

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open scoped unitInterval

namespace Layers
variable {A B : Type} [TopologicalSpace A] (L : Layers A B)
    {H : I × A → A} {x : A} {t u : I} {b : B}

lemma compare (hc : Continuous H) {f g : I → B}
    (p : L.Path H x 1 f) (q : L.Path H x 1 g) (e : f 0 = g 0) :
    L.eq (H (1,x)) (f 1) (g 1) := by
  let P := fun s => L.eq (H (s,x)) (f s) (g s)
  have localEq (s : I) : ∀ᶠ r in 𝓝 s, P s ↔ P r := by
    obtain ⟨a,i⟩ := p s s.property.2
    obtain ⟨b,j⟩ := q s s.property.2
    have k : Continuous (fun r => H (r,x)) := hc.comp (continuous_id.prodMk continuous_const)
    have h := (k.tendsto s).eventually (L.stable a b)
    have one : Iic (1:I) = univ := eq_univ_of_forall fun r => r.property.2
    rw [one,nhdsWithin_univ] at i j
    filter_upwards [h,i,j] with r eq u v
    exact ⟨fun z => L.trans (L.sym u) (L.trans (eq.mpr z) v),
      fun z => eq.mp (L.trans u (L.trans z (L.sym v)))⟩
  have w : P 0 ↔ P 1 :=
    isPreconnected_univ.induction₂ (fun r s => P r ↔ P s)
      (fun s _ => (localEq s).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ e h => e.trans h) (fun _ _ _ _ e => e.symm)
      (mem_univ 0) (mem_univ 1)
  exact w.mp (show L.eq _ (f 0) (g 0) by rw [e]; exact L.refl _ _)

lemma section_of_homotopy (hc : Continuous H)
    (start : ∀ y, L.ok (H (0,y)) b) (done : ∀ y, H (1,y) = y) :
    ∃ f : A → B, (∀ x, L.ok x (f x)) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, L.eq y (f x) (f y) := by
  have all : ∀ x, ∃ f : I → B, f 0 = b ∧ ∀ᶠ y in 𝓝 x, L.Path H y 1 f :=
    fun x => L.reach_all hc start x 1
  choose f h0 hf using all
  refine ⟨fun x => f x 1,?_,?_⟩
  · intro x
    simpa only [done] using ((hf x).self_of_nhds 1 le_rfl).1
  · intro x
    filter_upwards [hf x] with y h
    simpa only [done] using L.compare hc h (hf y).self_of_nhds ((h0 x).trans (h0 y).symm)

theorem global_section [ContractibleSpace A] :
    ∃ f : A → B, (∀ x, L.ok x (f x)) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, L.eq y (f x) (f y) := by
  obtain ⟨p,⟨h⟩⟩ := id_nullhomotopic A
  obtain ⟨b,hb⟩ := L.has p
  apply L.section_of_homotopy (b:=b) h.symm.continuous
  · intro y
    rw [show h.symm (0,y) = p from h.symm.map_zero_left y]
    exact hb
  · intro y
    exact h.symm.map_one_left y

end Layers

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X U : Set E} {j : ℕ}
    {z : Chain (j+2) E} {x : E}

structure Orientation (X : Set E) (z : Chain (j+2) E) : Prop where
  inside : On X z
  bd : boundary (j+1) z = 0
  nz : ∀ x ∈ X, ¬ Van X {x} z
  one : ∀ x ∈ X, TopOne X {x} (j+1)
  off : ∀ x ∈ X, TrivAt X {x} j

lemma Atlas.orient [T2Space E] [Zero E] (a : Atlas X (j+2))
    (cX : IsCompact X) (p : IsPreconnected X) (hz : On X z)
    (cz : boundary (j+1) z = 0) (nz : ¬ Fills X z) : Orientation X z :=
  ⟨hz,cz,a.nonzero cX p hz cz nz,fun _ h => (a.point h).rank _,
    fun _ h => (a.point h).off _ (by omega)⟩

lemma Van.flip {m : ℕ} {K : Set E} {a b : Chain m E} (v : Van X K (a-b)) :
    Van X K (b-a) := by
  have h := v.scale (-1)
  rwa [neg_one_smul,neg_sub] at h

lemma Van.join {m : ℕ} {K : Set E} {a b c : Chain m E}
    (v : Van X K (a-b)) (w : Van X K (b-c)) : Van X K (a-c) := by
  simpa only [sub_add_sub_cancel] using v.add w

namespace Orientation
variable (o : Orientation X z)
include o

lemma coefficient {c : Chain (j+2) E} (hx : x ∈ X)
    (h : Rel X {x} c) : ∃ s : ℚ, Van X {x} (c-s • z) :=
  o.one x hx z (Rel.cycle o.inside o.bd _) (o.nz x hx) c h

lemma unique {c : Chain (j+2) E} {s t : ℚ} (hx : x ∈ X)
    (h : Van X {x} (c-s • z)) (g : Van X {x} (c-t • z)) : s = t := by
  by_contra hn
  have e : Van X {x} ((s-t) • z) := by
    rw [sub_smul]
    convert g.sub h using 1
    abel
  exact o.nz _ hx (e.cancel (sub_ne_zero.mpr hn))

lemma stops {c : Chain (j+2) E} {s : ℚ} (hx : x ∈ X)
    (h : Van X {x} (c-s • z)) : Van X {x} c ↔ s = 0 := by
  constructor
  · intro v
    exact o.unique hx h (by rw [zero_smul,sub_zero]; exact v)
  · intro e
    rwa [e,zero_smul,sub_zero] at h

lemma stable [T2Space E] {c : Chain (j+2) E} (hx : x ∈ X) (h : Rel X {x} c) :
    ∀ᶠ y in 𝓝[X] x, Van X {y} c ↔ Van X {x} c := by
  obtain ⟨s,hs⟩ := o.coefficient hx h
  filter_upwards [hs.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy yx
  exact (o.stops yx hy).trans (o.stops hx hs).symm

end Orientation

def Filler (X : Set E) (b : Chain (j+1) E) (x : E) (c : Chain (j+2) E) :=
  On X c ∧ On {x}ᶜ (b-boundary (j+1) c)

lemma Filler.sub {b : Chain (j+1) E} {c d : Chain (j+2) E}
    (h : Filler X b x c) (g : Filler X b x d) : Rel X {x} (c-d) := by
  refine ⟨h.1.sub g.1,?_⟩
  rw [map_sub]
  convert g.2.sub h.2 using 1
  abel

def Family (X U : Set E) (b : Chain (j+1) E) (A : E → Chain (j+2) E) : Prop :=
  ∀ x ∈ U, Filler X b x (A x) ∧ ∀ᶠ y in 𝓝[U] x, Van X {y} (A x - A y)

variable [T2Space E] {b : Chain (j+1) E}

theorem Orientation.family (o : Orientation X z) (s : U ⊆ X)
    (cont : U.Nonempty → ContractibleSpace U) (h : ∀ x ∈ U, Rel X {x} b) :
    ∃ A, Family X U b A := by
  classical
  by_cases ne : U.Nonempty
  · let _ : ContractibleSpace U := cont ne
    let L : Layers U (Chain (j+2) E) := {
      ok := fun x c => Filler X b x.val c
      eq := fun x c d => Van X {x.val} (c-d)
      has := fun x => o.off _ (s x.property) _ (h _ x.property)
      valid := by
        intro x c hc
        exact ((continuous_subtype_val.tendsto x).eventually hc.2.near).mono
          fun _ hy => ⟨hc.1,hy⟩
      refl := fun x c => by rw [sub_self]; exact Van.zero _ _
      sym := fun v => v.flip
      trans := fun a b => a.join b
      stable := by
        intro x c d hc hd
        have r : Tendsto (fun y : U => (y:E)) (𝓝 x) (𝓝[X] x.val) :=
          tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto _,
            Eventually.of_forall fun y => s y.property⟩
        exact r.eventually (o.stable (s x.property) (Filler.sub hc hd))
      matchLocal := by
        intro x c d hc hd
        obtain ⟨r,hr⟩ := o.coefficient (s x.property) (Filler.sub hc hd)
        refine ⟨d+r • z,?_,?_⟩
        · rwa [← sub_sub]
        · intro y e
          refine ⟨e.1.add (o.inside.scale r),?_⟩
          rw [map_add,map_smul,o.bd,smul_zero,add_zero]
          exact e.2
    }
    obtain ⟨f,hf,nf⟩ := L.global_section
    let A := fun x => if e : x ∈ U then f ⟨x,e⟩ else 0
    have a (y : U) : A y.val = f y := by simp [A,y.property]
    refine ⟨A,?_⟩
    intro x hx
    let u : U := ⟨x,hx⟩
    change Filler X b u.val (A u.val) ∧ ∀ᶠ y in 𝓝[U] u.val, Van X {y} (A u.val - A y)
    rw [a,nhdsWithin_eq_map_subtype_coe]
    refine ⟨hf u,?_⟩
    rw [eventually_map]
    exact (nf u).mono fun y hy => by rw [a y]; exact hy
  · exact ⟨fun _ => 0,fun x hx => False.elim (ne ⟨x,hx⟩)⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X U : Set E} {j : ℕ}
    {z : Chain (j+2) E} {V : I → Set E} {d : I → I → I → ℚ}
    {B : I → Chain (j+1) E} {Q : I → I → Chain (j+2) E}

structure Gluing (X : Set E) (z : Chain (j+2) E) (V : I → Set E)
    (d : I → I → I → ℚ) (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E) : Prop where
  cycles : ∀ i, ∀ x ∈ V i, Rel X {x} (B i)
  inside : ∀ i k, On X (Q i k)
  overlap : ∀ i k, ∀ x ∈ V i ∩ V k, On {x}ᶜ (B i - B k - boundary (j+1) (Q i k))
  triple : ∀ i k r, ∀ x ∈ V i ∩ V k ∩ V r,
    On {x}ᶜ (Q k r - Q i r + Q i k - d i k r • z)

variable [T2Space E]

lemma Orientation.uniform (o : Orientation X z)
    (s : U ⊆ X) (p : IsPreconnected U) {D : E → Chain (j+2) E}
    (h : ∀ x ∈ U, Rel X {x} (D x))
    (n : ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, Van X {y} (D x - D y)) :
    ∃ r : ℚ, ∀ x ∈ U, Van X {x} (D x - r • z) := by
  by_cases ne : U.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨r,hr⟩ := o.coefficient (s hx) (h _ hx)
    let P := fun u => Van X {u} (D u - r • z)
    have near (u) (hu : u ∈ U) : ∀ᶠ y in 𝓝[U] u, P u ↔ P y := by
      have v := (h u hu).sub ((Rel.cycle o.inside o.bd {u}).scale r)
      filter_upwards [n u hu,(o.stable (s hu) v).filter_mono (nhdsWithin_mono u s)] with y e f
      exact ⟨fun a => e.flip.join (f.mpr a),fun b => f.mp (e.join b)⟩
    refine ⟨r,fun y hy => ?_⟩
    exact (p.induction₂ (fun u w => P u ↔ P w) near
      (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy).mp hr
  · exact ⟨0,fun x hx => False.elim (ne ⟨x,hx⟩)⟩

lemma Gluing.solve (o : Orientation X z) (g : Gluing X z V d B Q)
    (sub : ∀ i, V i ⊆ X) (cont : ∀ i, (V i).Nonempty → ContractibleSpace (V i))
    (pre : ∀ i k, IsPreconnected (V i ∩ V k)) :
    ∃ a : I → I → ℚ, ∀ i k r, ∀ _ ∈ V i ∩ V k ∩ V r,
      d i k r = a k r - a i r + a i k := by
  choose A h using fun i => o.family (sub i) (cont i) (g.cycles i)
  let W := fun i k x => A k x - A i x + Q i k
  have rel (i k) (x) (hx : x ∈ V i ∩ V k) : Rel X {x} (W i k x) := by
    have a := (h i x hx.1).1
    have b := (h k x hx.2).1
    refine ⟨(b.1.sub a.1).add (g.inside _ _),?_⟩
    unfold W
    rw [map_add,map_sub]
    convert (a.2.sub b.2).sub (g.overlap i k x hx) using 1
    abel
  have near (i k) (x) (hx : x ∈ V i ∩ V k) :
      ∀ᶠ y in 𝓝[V i ∩ V k] x, Van X {y} (W i k x - W i k y) := by
    have a := (h i x hx.1).2
    have b := (h k x hx.2).2
    filter_upwards [a.filter_mono (nhdsWithin_mono _ inter_subset_left),
      b.filter_mono (nhdsWithin_mono _ inter_subset_right)] with y e f
    unfold W
    convert f.sub e using 1
    abel
  choose a ha using fun i k =>
    o.uniform (inter_subset_left.trans (sub i)) (pre i k) (rel i k) (near i k)
  refine ⟨a,?_⟩
  intro i k r x hx
  have hi := hx.1.1
  have hk := hx.1.2
  have hr := hx.2
  have b := ((ha k r x ⟨hk,hr⟩).sub (ha i r x ⟨hi,hr⟩)).add (ha i k x hx.1)
  apply o.unique (sub i hi) (Van.off (g.triple i k r x hx) X)
  rw [add_smul,sub_smul]
  unfold W at b
  convert b using 1
  abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {j : ℕ}

def gen (s : Simplex j E) : Chain j E := Finsupp.single s 1

def drop0 (s : Simplex (j+1) E) : Simplex j E := simplexFace s 0

def first (l : E → I) (s : Simplex j E) := l (s (_root_.stdSimplex.vertex 0))

def tailSum (s : Simplex (j+1) E) : Chain j E :=
  ∑ i : Fin (j+1), ((-1:ℚ)^i.val) • gen (simplexFace s i.succ)

lemma gen_bd (s : Simplex (j+1) E) :
    boundary j (gen s) = gen (drop0 s) - tailSum s := by
  have e : boundary j (gen s) =
      ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • gen (simplexFace s i) := by
    simp only [gen,boundary,Finsupp.linearCombination_single,one_smul,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,Fin.sum_univ_succ,sub_eq_add_neg,tailSum,← Finset.sum_neg_distrib]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,drop0]

lemma first_skip (l : E → I) (s : Simplex (j+1) E) (i : Fin (j+1)) :
    first l (simplexFace s i.succ) = first l s := by
  change l (s (_root_.stdSimplex.map i.succ.succAbove (_root_.stdSimplex.vertex 0))) = _
  rw [_root_.stdSimplex.map_vertex,Fin.succ_succAbove_zero]
  rfl

lemma drop_skip (s : Simplex (j+2) E) (i : Fin (j+2)) :
    drop0 (simplexFace s i.succ) = simplexFace (drop0 s) i := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map i.succ.succAbove (_root_.stdSimplex.map Fin.succ x)) =
    s (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.map i.succAbove x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succ_succAbove_succ i)

def cap0 (l : E → I) (a : I → ℚ) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s => a (first l s) • gen s

def cap1 (l : E → I) (a : I → I → ℚ) (j : ℕ) :
    Chain (j+1) E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s => a (first l s) (first l (drop0 s)) • gen (drop0 s)

def cap2 (l : E → I) (a : I → I → I → ℚ) (j : ℕ) :
    Chain (j+2) E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s =>
    a (first l s) (first l (drop0 s)) (first l (drop0 (drop0 s))) • gen (drop0 (drop0 s))

lemma cap0_gen (l : E → I) (a : I → ℚ) (s : Simplex j E) :
    cap0 l a j (gen s) = a (first l s) • gen s := by
  rw [gen,cap0,Finsupp.linearCombination_single,one_smul]
  rfl

lemma cap1_gen (l : E → I) (a : I → I → ℚ) (s : Simplex (j+1) E) :
    cap1 l a j (gen s) = a (first l s) (first l (drop0 s)) • gen (drop0 s) := by
  rw [gen,cap1,Finsupp.linearCombination_single,one_smul]

lemma cap2_gen (l : E → I) (a : I → I → I → ℚ) (s : Simplex (j+2) E) :
    cap2 l a j (gen s) =
      a (first l s) (first l (drop0 s)) (first l (drop0 (drop0 s))) • gen (drop0 (drop0 s)) := by
  rw [gen,cap2,Finsupp.linearCombination_single,one_smul]

lemma cap0_tail (l : E → I) (a : I → ℚ) (s : Simplex (j+1) E) :
    cap0 l a j (tailSum s) = a (first l s) • tailSum s := by
  rw [tailSum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,cap0_gen,first_skip,smul_comm]

lemma cap1_tail (l : E → I) (a : I → I → ℚ) (s : Simplex (j+2) E) :
    cap1 l a j (tailSum s) =
      a (first l s) (first l (drop0 (drop0 s))) • gen (drop0 (drop0 s)) -
      a (first l s) (first l (drop0 s)) • tailSum (drop0 s) := by
  rw [tailSum,map_sum,Fin.sum_univ_succ,tailSum,Finset.smul_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [map_smul,Fin.val_zero,pow_zero,one_smul,cap1_gen,first_skip,drop_skip]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,cap1_gen,first_skip,
      drop_skip,first_skip,smul_comm]

def del0 (a : I → ℚ) : I → I → ℚ := fun i j => a i - a j
def del1 (a : I → I → ℚ) : I → I → I → ℚ :=
  fun i j k => a j k - a i k + a i j

lemma cap0_bd (l : E → I) (a : I → ℚ) (c : Chain (j+1) E) (h : boundary j c = 0) :
    boundary j (cap0 l a (j+1) c) = cap1 l (del0 a) j c := by
  suffices e : boundary j (cap0 l a (j+1) c) - cap0 l a j (boundary j c) = cap1 l (del0 a) j c by
    rwa [h,map_zero,sub_zero] at e
  apply WordPrism.agree (((boundary j).comp (cap0 l a (j+1))) -
    (cap0 l a j).comp (boundary j)) (cap1 l (del0 a) j) c
  intro s _
  change boundary j (cap0 l a (j+1) (gen s)) - cap0 l a j (boundary j (gen s)) =
    cap1 l (del0 a) j (gen s)
  rw [cap0_gen,map_smul,gen_bd,smul_sub,map_sub,cap0_gen,cap0_tail,cap1_gen,
    del0,sub_smul]
  abel

lemma cap1_bd (l : E → I) (a : I → I → ℚ) (c : Chain (j+2) E)
    (h : boundary (j+1) c = 0) :
    boundary j (cap1 l a (j+1) c) = cap2 l (del1 a) j c := by
  suffices e : boundary j (cap1 l a (j+1) c) + cap1 l a j (boundary (j+1) c) =
      cap2 l (del1 a) j c by rwa [h,map_zero,add_zero] at e
  apply WordPrism.agree (((boundary j).comp (cap1 l a (j+1))) +
    (cap1 l a j).comp (boundary (j+1))) (cap2 l (del1 a) j) c
  intro s _
  change boundary j (cap1 l a (j+1) (gen s)) + cap1 l a j (boundary (j+1) (gen s)) =
    cap2 l (del1 a) j (gen s)
  rw [cap1_gen,map_smul,gen_bd,smul_sub,gen_bd,map_sub,cap1_gen,cap1_tail,cap2_gen,
    del1,add_smul,sub_smul]
  abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X : Set E} {j k : ℕ}
    {z : Chain (j+2) E} {V : I → Set E} {d : I → I → I → ℚ} {l : E → I}

lemma On.linear (L : Chain j E →ₗ[ℚ] Chain k E) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → On X (L (gen s))) : On X (L c) :=
  WordPrism.carry L c (fun t => ∀ y, t y ∈ X) h

lemma On.drop {s : Simplex (j+1) E} (h : ∀ y, s y ∈ X) :
    ∀ y, drop0 s y ∈ X := fun y => h (_root_.stdSimplex.map Fin.succ y)

lemma On.cap_one (l : E → I) (a : I → I → ℚ) (h : On X z) :
    On X (cap1 l a (j+1) z) := by
  apply On.linear
  intro s hs
  rw [cap1_gen]
  exact (On.atom _ (On.drop (h _ hs))).scale _

lemma On.cap_zero (l : E → I) (a : I → ℚ) (h : On X z) :
    On X (cap0 l a (j+2) z) := by
  apply On.linear
  intro s hs
  rw [cap0_gen]
  exact (On.atom _ (h _ hs)).scale _

def rear (j : ℕ) : C(BarySimplex j,BarySimplex (j+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val, by omega⟩ : Fin (j+3))),
    _root_.stdSimplex.continuous_map _⟩

lemma drop_rear (s : Simplex (j+2) E) : drop0 (drop0 s) = s.comp (rear j) := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.map Fin.succ x)) =
    s (_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val, by omega⟩ : Fin (j+3))) x)
  rw [_root_.stdSimplex.map_comp_apply]
  congr 2
  funext i
  exact Fin.ext (by simp; omega)

lemma first1 (l : E → I) (s : Simplex (j+2) E) :
    first l (drop0 s) = l (s (_root_.stdSimplex.vertex 1)) := by
  change l (s (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.vertex 0))) = _
  rw [_root_.stdSimplex.map_vertex,Fin.succ_zero_eq_one]

lemma first2 (l : E → I) (s : Simplex (j+2) E) :
    first l (drop0 (drop0 s)) = l (s (_root_.stdSimplex.vertex 2)) := by
  change l (s (_root_.stdSimplex.map Fin.succ
    (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.vertex 0)))) = _
  rw [_root_.stdSimplex.map_vertex,_root_.stdSimplex.map_vertex,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two]

def Marked (V : I → Set E) (l : E → I) (z : Chain (j+2) E) : Prop :=
  ∀ s, z s ≠ 0 → ∀ x i, s x ∈ V (l (s (_root_.stdSimplex.vertex i)))

def Four (V : I → Set E) (d : I → I → I → ℚ) : Prop :=
  ∀ i k p q, ∀ _ ∈ V i ∩ V k ∩ V p ∩ V q, d k p q - d i p q + d i k q - d i k p = 0

lemma Marked.hit (h : Marked V l z) {s : Simplex (j+2) E} (hs : z s ≠ 0) (y) :
    s y ∈ V (first l s) ∩ V (first l (drop0 s)) ∩ V (first l (drop0 (drop0 s))) := by
  rw [first1,first2]
  exact ⟨⟨h _ hs y 0,h _ hs y 1⟩,h _ hs y 2⟩

lemma test_off {x : E} (L : Chain (j+2) E →ₗ[ℚ] Chain k E)
    (h : Marked V l z)
    (zero : ∀ s, x ∈ V (first l s) ∩ V (first l (drop0 s)) ∩ V (first l (drop0 (drop0 s))) →
      L (gen s) = 0)
    (away : ∀ s, (∀ y, s y ∈ ({x}ᶜ : Set E)) → On {x}ᶜ (L (gen s))) :
    On {x}ᶜ (L z) := by
  apply On.linear
  intro s hs
  by_cases e : ∃ y, s y = x
  · obtain ⟨y,rfl⟩ := e
    rw [zero _ (h.hit hs y)]
    exact On.zero _
  · exact away s fun y hy => e ⟨y,hy⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

lemma On.off_point {c : Chain j E} (h : On Kᶜ c) {x : E} (hx : x ∈ K) : On {x}ᶜ c :=
  h.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))

lemma On.all_off {c : Chain j E} (h : ∀ x ∈ K, On {x}ᶜ c) : On Kᶜ c := by
  intro s hs t hx
  exact h (s t) hx s hs t rfl

lemma Van.at_point {c : Chain j E} (h : Van X K c) {x : E} (hx : x ∈ K) :
    Van X {x} c := h.restrict (singleton_subset_iff.mpr hx)

/-- Correct two fillers. The new filler agrees with the first one on K and
the prescribed transition is retained on K ∩ L. The supported correction in
Cut.split is taken in the complement of the overlap. -/
lemma merge_fillers (ck : IsClosed K) (cl : IsClosed L) {c : Chain j E}
    {a b : Chain (j+1) E} {q : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b) (hq : On X q)
    (ea : On Kᶜ (c-boundary j a)) (eb : On Lᶜ (c-boundary j b))
    (eq : On (K ∩ L)ᶜ (a-b-boundary (j+1) q)) :
    ∃ (d : Chain (j+1) E) (t : Chain (j+2) E),
      On X d ∧ On X t ∧ On (K ∪ L)ᶜ (c-boundary j d) ∧
      On Kᶜ (d-a) ∧ On Lᶜ (d-b-boundary (j+1) t) ∧ On (K ∩ L)ᶜ (t-q) := by
  let S := X ∩ (K ∩ L)ᶜ
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary j (a-b-boundary (j+1) q)) :=
    ⟨_,_,((hc.sub ha.bd).both ea).neg,(hc.sub hb.bd).both eb,by
      rw [map_sub,map_sub,bd_bd]; abel⟩
  have onS : On S (a-b-boundary (j+1) q) := ((ha.sub hb).sub hq.bd).both eq
  have e := eq
  rw [compl_inter] at e
  obtain ⟨w,hw,p,r,hp,hr,er⟩ :=
    Cut.split (U := X ∩ Kᶜ) (V := X ∩ Lᶜ) onS ck.isOpen_compl cl.isOpen_compl e
      (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩) cut
  have u : On Kᶜ (a-p-a) := by
    convert (hp.mono inter_subset_right).neg using 1
    abel
  have v : On Lᶜ (a-p-b-boundary (j+1) (q+w)) := by
    rw [map_add]
    convert hr.mono inter_subset_right using 1
    rw [show a - p - b - (boundary (j+1) q + boundary (j+1) w) =
        (a-b-boundary (j+1) q-boundary (j+1) w)-p by abel,er]
    abel
  refine ⟨a-p,q+w,ha.sub (hp.mono inter_subset_left),hq.add (hw.mono inter_subset_left),
    ?_,u,v,?_⟩
  · rw [compl_union]
    apply On.both
    · have f := ea.sub u.bd
      rw [map_sub] at f
      convert f using 1
      abel
    · have f := eb.sub v.bd
      rw [map_sub,map_sub,bd_bd] at f
      convert f using 1
      abel
  · rw [add_sub_cancel_left]
    exact hw.mono inter_subset_right

variable [T2Space E] [Zero E]

lemma Atlas.local_top (atlas : Atlas X (j+1)) (ck : IsCompact K)
    (sk : K ⊆ X) {z : Chain (j+1) E} (hz : On X z)
    (v : ∀ x ∈ K, Van X {x} z) : Van X K z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := atlas.box_near (sk hx)
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,nhdsWithin_mono x sk n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact atlas.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,h⟩ := compact_fold ck P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  exact h.restrict t

/-- Glue top-dimensional fillers which agree modulo local boundaries on the
overlap. Both resulting local classes, and the actual boundary condition,
are retained. -/
lemma Atlas.merge_top (atlas : Atlas X (j+2)) (ck : IsCompact K) (cl : IsCompact L)
    (sk : K ⊆ X) {c : Chain (j+1) E} {a b : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b)
    (ea : On Kᶜ (c-boundary (j+1) a)) (eb : On Lᶜ (c-boundary (j+1) b))
    (agree : ∀ x ∈ K ∩ L, Van X {x} (a-b)) :
    ∃ d : Chain (j+2) E, On X d ∧ On (K ∪ L)ᶜ (c-boundary (j+1) d) ∧
      Van X K (d-a) ∧ Van X L (d-b) := by
  obtain ⟨q,hq,eq⟩ := atlas.local_top (ck.inter_right cl.isClosed)
    (inter_subset_left.trans sk) (ha.sub hb) agree
  obtain ⟨d,t,hd,ht,ed,u,v,_⟩ := merge_fillers ck.isClosed cl.isClosed hc ha hb hq ea eb eq
  exact ⟨d,hd,ed,Van.off u X,t,ht,v⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable [T2Space E] [Zero E]

/-- Turn a section of local relative fillers into one chain on a compact
subset. The values are compared modulo local top-dimensional boundaries. -/
lemma Family.compact (atlas : Atlas X (j+2))
    {b : Chain (j+1) E} {A : E → Chain (j+2) E}
    (fam : Family X U b A) (hb : On X b) (ck : IsCompact K) (sk : K ⊆ X) (su : K ⊆ U) :
    ∃ q, On X q ∧ On Kᶜ (b-boundary (j+1) q) ∧
      ∀ x ∈ K, Van X {x} (q-A x) := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ K ∧
    ∃ q, On X q ∧ On Tᶜ (b-boundary (j+1) q) ∧ ∀ x ∈ T, Van X {x} (q-A x)
  have emp : P ∅ := by
    refine ⟨isCompact_empty,empty_subset _,0,On.zero _,?_,fun _ h => h.elim⟩
    rw [compl_empty]
    exact On.univ _
  have step (x : E) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    obtain ⟨⟨ha,ea⟩,near⟩ := fam x (su hx)
    have good : ∀ᶠ y in 𝓝[U] x, On {y}ᶜ (b-boundary (j+1) (A x)) ∧
        Van X {y} (A x-A y) := (ea.near.filter_mono nhdsWithin_le_nhds).and near
    obtain ⟨D,nD,sD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp good
    obtain ⟨_,B,nB,cB,_,bD,_⟩ := atlas.box_near (sk hx) nD
    have r (y : E) (hy : y ∈ B ∩ K) :
        On {y}ᶜ (b-boundary (j+1) (A x)) ∧ Van X {y} (A x-A y) :=
      sD ⟨bD hy.1,su hy.2⟩
    have c := cB.inter_right ck.isClosed
    refine ⟨B ∩ K,inter_mem (nhdsWithin_mono x sk nB) self_mem_nhdsWithin,?_⟩
    rintro T ⟨cT,sT,q,hq,eq,agree⟩
    obtain ⟨d,hd,ed,l,u⟩ := atlas.merge_top cT c (sT.trans sk) hb hq ha eq
      (On.all_off fun y hy => (r y hy).1)
      (fun y hy => (agree y hy.1).join (r y hy.2).2.flip)
    refine ⟨cT.union c,union_subset sT inter_subset_right,d,hd,ed,?_⟩
    rintro y (hy|hy)
    · exact (l.at_point hy).join (agree y hy)
    · exact (u.at_point hy).join (r y hy).2
  obtain ⟨T,t,_,_,q,hq,eq,h⟩ := compact_fold ck P emp step
  exact ⟨q,hq,eq.mono (compl_subset_compl.mpr t),fun x hx => h x (t hx)⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable {c : Chain j E} {S : I → Set E}
    {B : I → Chain (j+1) E} {Q : I → I → Chain (j+2) E}

/-- Two layers of compatible fillers over compact pieces. -/
structure Descent (X : Set E) (c : Chain j E) (S : I → Set E)
    (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E) : Prop where
  base : On X c
  comp : ∀ i, IsCompact (S i)
  sub : ∀ i, S i ⊆ X
  one : ∀ i, On X (B i)
  fill : ∀ i, On (S i)ᶜ (c-boundary j (B i))
  two : ∀ i k, On X (Q i k)
  pair : ∀ i k, On (S i ∩ S k)ᶜ (B i-B k-boundary (j+1) (Q i k))
  triple : ∀ i k l, ∀ x ∈ S i ∩ S k ∩ S l, Van X {x} (Q k l-Q i l+Q i k)

/-- A compatible filler on the union constructed so far. -/
structure Stage (X : Set E) (c : Chain j E) (S : I → Set E)
    (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E)
    (K : Set E) (u : Chain (j+1) E) (A : I → Chain (j+2) E) : Prop where
  comp : IsCompact K
  sub : K ⊆ X
  one : On X u
  fill : On Kᶜ (c-boundary j u)
  two : ∀ i, On X (A i)
  pair : ∀ i, On (K ∩ S i)ᶜ (u-B i-boundary (j+1) (A i))
  triple : ∀ i k, ∀ x ∈ K ∩ S i ∩ S k, Van X {x} (A i - A k + Q i k)

lemma Stage.empty (X : Set E) (c : Chain j E) (S : I → Set E)
    (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E) :
    Stage X c S B Q ∅ 0 (fun _ => 0) := by
  refine ⟨isCompact_empty,empty_subset _,On.zero _,?_,fun _ => On.zero _,?_,?_⟩
  · rw [compl_empty]; exact On.univ _
  · intro i; rw [empty_inter,compl_empty]; exact On.univ _
  · intro i k x h; exact h.1.1.elim

variable [T2Space E] [Zero E] {u : Chain (j+1) E} {A : I → Chain (j+2) E}

lemma Stage.advance (stage : Stage X c S B Q K u A)
    (D : Descent X c S B Q) (atlas : Atlas X (j+2)) (l : I) :
    ∃ v R, Stage X c S B Q (K ∪ S l) v R := by
  obtain ⟨v,t,hv,ht,ev,old,new,glue⟩ := merge_fillers stage.comp.isClosed
    (D.comp l).isClosed D.base stage.one (D.one l) (stage.two l)
    stage.fill (D.fill l) (stage.pair l)
  have extend (i : I) :
      ∃ w, On X w ∧ On ((K ∪ S l) ∩ S i)ᶜ (v-B i-boundary (j+1) w) ∧
        Van X (K ∩ S i) (w-A i) ∧ Van X (S l ∩ S i) (w-(t+Q l i)) := by
    rw [union_inter_distrib_right]
    refine atlas.merge_top (stage.comp.inter_right (D.comp i).isClosed)
      ((D.comp l).inter_right (D.comp i).isClosed)
      (inter_subset_left.trans stage.sub) (hv.sub (D.one i)) (stage.two i)
      (ht.add (D.two l i)) ?_ ?_ ?_
    · have h := old.mono (compl_subset_compl.mpr (show K ∩ S i ⊆ K from inter_subset_left))
      convert h.add (stage.pair i) using 1
      abel
    · have h := new.mono (compl_subset_compl.mpr (show S l ∩ S i ⊆ S l from inter_subset_left))
      rw [map_add]
      convert h.add (D.pair l i) using 1
      abel
    · intro x hx
      have a := stage.triple l i x ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩
      have b := Van.off (glue.off_point (show x ∈ K ∩ S l from ⟨hx.1.1,hx.2.1⟩)) X
      convert (a.add b).scale (-1) using 1
      rw [neg_one_smul]
      abel
  choose R hR using extend
  refine ⟨v,R,stage.comp.union (D.comp l),union_subset stage.sub (D.sub l),hv,ev,
    fun i => (hR i).1,fun i => (hR i).2.1,?_⟩
  intro i k x hx
  rcases hx.1.1 with h | h
  · have a := ((hR i).2.2.1.at_point ⟨h,hx.1.2⟩).sub ((hR k).2.2.1.at_point ⟨h,hx.2⟩)
    convert a.add (stage.triple i k x ⟨⟨h,hx.1.2⟩,hx.2⟩) using 1
    abel
  · have a := ((hR i).2.2.2.at_point ⟨h,hx.1.2⟩).sub ((hR k).2.2.2.at_point ⟨h,hx.2⟩)
    convert a.add (D.triple l i k x ⟨⟨h,hx.1.2⟩,hx.2⟩) using 1
    abel

lemma Descent.fills [Fintype I] (D : Descent X c S B Q)
    (atlas : Atlas X (j+2)) (cover : X ⊆ ⋃ i, S i) : Fills X c := by
  classical
  have part (s : Finset I) : ∃ u A, Stage X c S B Q (⋃ i ∈ s, S i) u A := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨_,_,Stage.empty _ _ _ _ _⟩
    | @insert i s _ ih =>
      obtain ⟨u,A,h⟩ := ih
      rw [Finset.set_biUnion_insert,union_comm]
      exact h.advance D atlas i
  obtain ⟨b,P,h⟩ := part Finset.univ
  have e : X ⊆ ⋃ i ∈ (Finset.univ : Finset I), S i := by simpa using cover
  have z := (D.base.sub h.one.bd).both (h.fill.mono (compl_subset_compl.mpr e))
  rw [inter_compl_self] at z
  exact ⟨b,h.one,(sub_eq_zero.mp z.empty).symm⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable [T2Space E] {z : Chain (j+2) E} {c : Chain j E}
    {B : I → Chain (j+1) E} {W S : I → Set E}

/-- Differences of first fillers have an ordered family of local top
fillers. The order is B k - B i. -/
lemma Orientation.transitions (o : Orientation X z)
    (sub : ∀ i, W i ⊆ X) (cont : ∀ i k, (W i ∩ W k).Nonempty →
      ContractibleSpace (↥(W i ∩ W k)))
    (hb : ∀ i, On X (B i)) (eb : ∀ i, On (W i)ᶜ (c-boundary j (B i))) :
    ∃ A : I → I → E → Chain (j+2) E, ∀ i k, Family X (W i ∩ W k) (B k-B i) (A i k) := by
  have t (i k : I) (x : E) (hx : x ∈ W i ∩ W k) : Rel X {x} (B k-B i) := by
    refine ⟨(hb k).sub (hb i),?_⟩
    rw [map_sub]
    convert ((eb i).off_point hx.1).sub ((eb k).off_point hx.2) using 1
    abel
  choose A hA using fun i k =>
    o.family (inter_subset_left.trans (sub i)) (cont i k) (t i k)
  exact ⟨A,hA⟩

/-- On each triple the obstruction is a constant multiple of the orientation.
Uniqueness gives the cocycle condition on all ordered quadruples. -/
lemma Orientation.obstruction (o : Orientation X z)
    (sub : ∀ i, W i ⊆ X) (pre : ∀ i k r, IsPreconnected (W i ∩ W k ∩ W r))
    {A : I → I → E → Chain (j+2) E}
    (fam : ∀ i k, Family X (W i ∩ W k) (B k-B i) (A i k)) :
    ∃ d, Four W d ∧ ∀ i k r, ∀ x ∈ W i ∩ W k ∩ W r,
      Van X {x} (A k r x-A i r x+A i k x-d i k r • z) := by
  let C := fun i k r x => A k r x-A i r x+A i k x
  have rel (i k r : I) (x : E) (h : x ∈ W i ∩ W k ∩ W r) :
      Rel X {x} (C i k r x) := by
    have a := (fam k r x ⟨h.1.2,h.2⟩).1
    have b := (fam i r x ⟨h.1.1,h.2⟩).1
    have e := (fam i k x h.1).1
    refine ⟨(a.1.sub b.1).add e.1,?_⟩
    unfold C
    rw [map_add,map_sub]
    convert ((b.2.sub a.2).sub e.2) using 1
    abel
  have near (i k r : I) (x : E) (h : x ∈ W i ∩ W k ∩ W r) :
      ∀ᶠ y in 𝓝[W i ∩ W k ∩ W r] x, Van X {y} (C i k r x-C i k r y) := by
    have a := (fam k r x ⟨h.1.2,h.2⟩).2
    have b := (fam i r x ⟨h.1.1,h.2⟩).2
    have e := (fam i k x h.1).2
    have sa : W i ∩ W k ∩ W r ⊆ W k ∩ W r := fun _ hy => ⟨hy.1.2,hy.2⟩
    have sb : W i ∩ W k ∩ W r ⊆ W i ∩ W r := fun _ hy => ⟨hy.1.1,hy.2⟩
    filter_upwards [a.filter_mono (nhdsWithin_mono _ sa),
      b.filter_mono (nhdsWithin_mono _ sb),e.filter_mono (nhdsWithin_mono _ inter_subset_left)]
      with y f g l
    unfold C
    convert (f.sub g).add l using 1
    abel
  choose d hd using fun i k r =>
    o.uniform (inter_subset_left.trans (inter_subset_left.trans (sub i)))
      (pre i k r) (rel i k r) (near i k r)
  refine ⟨d,?_,hd⟩
  intro i k r a x hx
  have b := hd k r a x ⟨⟨hx.1.1.2,hx.1.2⟩,hx.2⟩
  have g := hd i r a x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩
  have h := hd i k a x ⟨hx.1.1,hx.2⟩
  have e := hd i k r x hx.1
  by_contra hn
  apply o.nz x (sub i hx.1.1.1)
  apply Van.cancel _ hn
  rw [sub_smul,add_smul,sub_smul]
  unfold C at b g h e
  convert ((g.sub b).sub h).add e using 1
  abel

/-- Restrict all the transitions to closed cores without altering the
triple obstruction. -/
lemma Orientation.data [Zero E] (o : Orientation X z) (atlas : Atlas X (j+2))
    (sub : ∀ i, W i ⊆ X) (cont : ∀ i k, (W i ∩ W k).Nonempty →
      ContractibleSpace (↥(W i ∩ W k)))
    (pre : ∀ i k r, IsPreconnected (W i ∩ W k ∩ W r))
    (compact : ∀ i, IsCompact (S i)) (sm : ∀ i, S i ⊆ W i)
    (hb : ∀ i, On X (B i)) (eb : ∀ i, On (W i)ᶜ (c-boundary j (B i))) :
    ∃ (d : I → I → I → ℚ) (Q : I → I → Chain (j+2) E),
      Four W d ∧ (∀ i k, On X (Q i k)) ∧
      (∀ i k, On (S i ∩ S k)ᶜ (B k-B i-boundary (j+1) (Q i k))) ∧
      ∀ i k r, ∀ x ∈ S i ∩ S k ∩ S r, Van X {x} (Q k r-Q i r+Q i k-d i k r • z) := by
  obtain ⟨A,hA⟩ := o.transitions sub cont hb eb
  obtain ⟨d,f,v⟩ := o.obstruction sub pre hA
  choose Q hQ using fun i k => Family.compact atlas (hA i k) ((hb k).sub (hb i))
    ((compact i).inter_right (compact k).isClosed)
    (inter_subset_left.trans ((sm i).trans (sub i))) (inter_subset_inter (sm i) (sm k))
  refine ⟨d,Q,f,fun i k => (hQ i k).1,fun i k => (hQ i k).2.1,?_⟩
  intro i k r x hx
  have a := (hQ k r).2.2 x ⟨hx.1.2,hx.2⟩
  have b := (hQ i r).2.2 x ⟨hx.1.1,hx.2⟩
  have e := (hQ i k).2.2 x hx.1
  have g := v i k r x ⟨⟨sm i hx.1.1,sm k hx.1.2⟩,sm r hx.2⟩
  convert ((a.sub b).add e).add g using 1
  abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X : Set E} {j : ℕ}
    {z : Chain (j+2) E} {V : I → Set E} {d : I → I → I → ℚ} {l : E → I}

lemma cap_layers (cz : boundary (j+1) z = 0)
    (h : Marked V l z) (f : Four V d) :
    (∀ i, ∀ x ∈ V i, On {x}ᶜ (cap2 l d j z-boundary j (cap1 l (d i) (j+1) z))) ∧
    (∀ i k, ∀ x ∈ V i ∩ V k, On {x}ᶜ
      (cap1 l (d k) (j+1) z-cap1 l (d i) (j+1) z-boundary (j+1) (cap0 l (d i k) (j+2) z))) ∧
    (∀ i k r, ∀ x ∈ V i ∩ V k ∩ V r, On {x}ᶜ
      (cap0 l (d k r) (j+2) z-cap0 l (d i r) (j+2) z+cap0 l (d i k) (j+2) z-d i k r • z)) := by
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    rw [cap1_bd _ _ _ cz]
    refine test_off (cap2 l d j - cap2 l (del1 (d i)) j) h ?_ ?_
    · intro s a
      rw [LinearMap.sub_apply,cap2_gen,cap2_gen,← sub_smul]
      have e := f i _ _ _ x ⟨⟨⟨hx,a.1.1⟩,a.1.2⟩,a.2⟩
      unfold del1
      rw [show d (first l s) (first l (drop0 s)) (first l (drop0 (drop0 s))) -
        (d i (first l (drop0 s)) (first l (drop0 (drop0 s))) -
          d i (first l s) (first l (drop0 (drop0 s))) + d i (first l s) (first l (drop0 s))) = 0
        by linarith,zero_smul]
    · intro s a
      rw [LinearMap.sub_apply,cap2_gen,cap2_gen,← sub_smul]
      exact (On.atom _ (On.drop (On.drop a))).scale _
  · intro i k x hx
    rw [cap0_bd _ _ _ cz]
    refine test_off (cap1 l (d k) (j+1)-cap1 l (d i) (j+1)-
      cap1 l (del0 (d i k)) (j+1)) h ?_ ?_
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.sub_apply,cap1_gen,cap1_gen,cap1_gen,
        ← sub_smul,← sub_smul]
      have e := f i k _ _ x ⟨⟨hx,a.1.1⟩,a.1.2⟩
      unfold del0
      rw [show d k (first l s) (first l (drop0 s)) - d i (first l s) (first l (drop0 s)) -
        (d i k (first l s)-d i k (first l (drop0 s))) = 0 by linarith,zero_smul]
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.sub_apply,cap1_gen,cap1_gen,cap1_gen,
        ← sub_smul,← sub_smul]
      exact (On.atom _ (On.drop a)).scale _
  · intro i k r x hx
    refine test_off (cap0 l (d k r) (j+2) - cap0 l (d i r) (j+2) +
      cap0 l (d i k) (j+2) - d i k r • LinearMap.id) h ?_ ?_
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.id_apply,cap0_gen,cap0_gen,cap0_gen,← sub_smul,← add_smul,← sub_smul,
        f i k r _ x ⟨hx,a.1.1⟩,zero_smul]
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.id_apply,cap0_gen,cap0_gen,cap0_gen,← sub_smul,← add_smul,← sub_smul]
      exact (On.atom _ a).scale _

lemma On.cap_two (l : E → I) (d : I → I → I → ℚ) (h : On X z) :
    On X (cap2 l d j z) := by
  apply On.linear
  intro s hs
  rw [cap2_gen]
  exact (On.atom _ (On.drop (On.drop (h _ hs)))).scale _

/-- Subtract the capped cocycle, including its lower cap operators, to kill
the obstruction in degree two. -/
lemma Orientation.onto_cover [T2Space E] [Zero E] [Fintype I]
    (o : Orientation X z) (atlas : Atlas X (j+2))
    (sub : ∀ i, V i ⊆ X) (cont : ∀ i k, (V i ∩ V k).Nonempty →
      ContractibleSpace (↥(V i ∩ V k)))
    (pre : ∀ i k r, IsPreconnected (V i ∩ V k ∩ V r))
    {S : I → Set E} (compact : ∀ i, IsCompact (S i)) (sm : ∀ i, S i ⊆ V i)
    (cov : X ⊆ ⋃ i, S i) (h : Marked V l z)
    {c : Chain j E} (hc : On X c)
    (local_bd : ∀ i, Van X (V i) c) :
    ∃ d, Four V d ∧ Fills X (c-cap2 l d j z) := by
  choose B hb eb using local_bd
  obtain ⟨d,Q,f,hq,eq,tr⟩ := o.data atlas sub cont pre compact sm hb eb
  obtain ⟨ca,pair,triple⟩ := cap_layers o.bd h f
  let a := fun i => B i-cap1 l (d i) (j+1) z
  let P := fun i k => cap0 l (d i k) (j+2) z-Q i k
  have D : Descent X (c-cap2 l d j z) S a P := by
    refine ⟨hc.sub (On.cap_two _ _ o.inside),compact,
      fun i => (sm i).trans (sub i),
      fun i => (hb i).sub (On.cap_one _ _ o.inside),?_,
      fun i k => (On.cap_zero _ _ o.inside).sub (hq i k),?_,?_⟩
    · intro i
      apply On.all_off
      intro x hx
      unfold a
      rw [map_sub]
      convert ((eb i).off_point (sm i hx)).sub (ca i x (sm i hx)) using 1
      abel
    · intro i k
      apply On.all_off
      intro x hx
      have e := pair i k x ⟨sm i hx.1,sm k hx.2⟩
      unfold P a
      rw [map_sub]
      convert e.sub ((eq i k).off_point hx) using 1
      abel
    · intro i k r x hx
      have e := triple i k r x ⟨⟨sm i hx.1.1,sm k hx.1.2⟩,sm r hx.2⟩
      unfold P
      convert (Van.off e X).sub (tr i k r x hx) using 1
      abel
  exact ⟨d,f,D.fills atlas cov⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [MetricSpace E] [Zero E] {X : Set E} {j : ℕ}

lemma Window.vanish_zero (w : Window X (Fin 2 → ℝ)) (a b : Fin 2 → ℝ)
    (c : Chain 0 E) : Van X (w.box a b) c := by
  have he (x y : BarySimplex 0) : x = y := by
    apply Subtype.ext
    funext i
    rw [show i = 0 from Fin.ext (by simp)]
    have a := x.2.2
    have b := y.2.2
    rw [Fin.sum_univ_one] at a b
    exact a.trans b.symm
  have cut : Cut w.dom (w.box a b)ᶜ c := by
    apply Cut.of_small
    intro s hs
    by_cases h : s (_root_.stdSimplex.vertex 0) ∈ w.box a b
    · left
      intro x
      rw [he x (_root_.stdSimplex.vertex 0)]
      exact w.box_dom a b h
    · right
      intro x
      rw [he x (_root_.stdSimplex.vertex 0)]
      exact h
  obtain ⟨u,v,hu,hv,rfl⟩ := cut
  let p : Fin 2 → ℝ := fun i => b i + 1
  have po : w.g p ∉ w.box a b := by
    apply w.avoid_back p trivial
    intro h
    have e := h.2 (0 : Fin 2)
    simp [p] at e
    exact one_pos.not_ge e
  have hp : On w.dom (point 0 (w.g p)) := point_on (w.dom_mem p) _
  let d := u - wt 0 u • point 0 (w.g p)
  have hd : On w.dom d := hu.sub (hp.scale _)
  have cd : Closed d := by
    refine ⟨trivial,fun _ => ?_⟩
    unfold d
    rw [map_sub,map_smul,point_wt,smul_eq_mul,mul_one,sub_self]
  have f := (fill_all (send_closed cd w.df hd)).send_to w.dg.continuousOn
    (show MapsTo w.g univ X from fun y _ => (w.dom_mem y).1)
  rw [send_back (Y:=Set.univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left hd] at f
  obtain ⟨q,hq,eq⟩ := f
  refine ⟨q,hq,?_⟩
  rw [eq]
  unfold d
  convert hv.add ((point_on (show w.g p ∈ (w.box a b)ᶜ from po) 0).scale (wt 0 u)) using 1
  abel

lemma Atlas.tiny (atlas : Atlas X (j+2)) (x : E) (hx : x ∈ X) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ c : Chain j E, On X c → IsCycle c → Van X (X ∩ U) c := by
  obtain ⟨w,hw⟩ := atlas x hx
  obtain ⟨a,b,ab,nb,_⟩ := w.basis hw (D:=Set.univ) univ_mem
  obtain ⟨T,nT,sT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp nb
  obtain ⟨U,uT,op,xu⟩ := mem_nhds_iff.mp nT
  have g : X ∩ U ⊆ w.box a b := fun _ h => sT ⟨uT h.2,h.1⟩
  refine ⟨U,op,xu,?_⟩
  intro c hc cyc
  apply Van.restrict _ g
  cases j with
  | zero => exact w.vanish_zero _ _ c
  | succ k =>
    apply (w.box_facts ab).off k _ c (Rel.cycle hc cyc _)
    rw [Fintype.card_fin]
    omega

lemma Atlas.small (atlas : Atlas X (j+2)) (comp : IsCompact X) :
    ∃ δ > (0:ℝ), ∀ Y : Set E, Y ⊆ X →
      (∀ x ∈ Y, ∀ y ∈ Y, dist x y < δ) →
      ∀ c : Chain j E, On X c → IsCycle c → Van X Y c := by
  choose U op mem tiny using fun x : X => atlas.tiny x.val x.property
  obtain ⟨δ,pos,h⟩ := lebesgue_number_lemma_of_metric comp op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  refine ⟨δ,pos,?_⟩
  intro Y sy dm c hc cc
  by_cases ne : Y.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨i,s⟩ := h x (sy hx)
    exact (tiny i c hc cc).restrict fun y hy => ⟨sy hy,s (dm y hy x hx)⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact Van.empty _ _

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [MetricSpace E] {X : Set E} {j : ℕ}
    {U : I → Set E} {z : Chain (j+2) E}

lemma mark_compact (cx : IsCompact X) (ne : X.Nonempty)
    (op : ∀ i, IsOpen (U i)) (cover : X ⊆ ⋃ i, U i)
    (hz : On X z) (cz : IsCycle z) (nz : ¬ Fills X z) :
    ∃ (S : I → Set E) (l : E → I) (t : Chain (j+2) E),
      (∀ i, IsCompact (S i)) ∧ (∀ i, S i ⊆ X ∩ U i) ∧ (X ⊆ ⋃ i, S i) ∧
      On X t ∧ IsCycle t ∧ (¬ Fills X t) ∧ Marked (fun i => X ∩ U i) l t := by
  classical
  obtain ⟨δ,pos,balls⟩ := lebesgue_number_lemma_of_metric cx op cover
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,_⟩ := balls x hx
  have lab (y : E) : ∃ i, y ∈ X → Metric.ball y δ ⊆ U i := by
    by_cases h : y ∈ X
    · obtain ⟨k,hk⟩ := balls y h
      exact ⟨k,fun _ => hk⟩
    · exact ⟨i,fun he => False.elim (h he)⟩
  choose l hl using lab
  let S := fun i => X ∩ ⋂ y ∈ (U i)ᶜ, (Metric.ball y δ)ᶜ
  have comp (i : I) : IsCompact (S i) :=
    cx.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      Metric.isOpen_ball.isClosed_compl)
  have sub (i : I) : S i ⊆ X ∩ U i := by
    intro y hy
    refine ⟨hy.1,?_⟩
    by_contra e
    exact mem_iInter₂.mp hy.2 y e (Metric.mem_ball_self pos)
  have cov : X ⊆ ⋃ i, S i := by
    intro y hy
    refine mem_iUnion.mpr ⟨l y,hy,mem_iInter₂.mpr ?_⟩
    intro p hp ex
    exact hp (hl y hy (by rw [Metric.mem_ball,dist_comm]; exact ex))
  obtain ⟨N,small⟩ := eventually_diameter z pos
  obtain ⟨ht,ct,f⟩ := iterate_representative N z hz cz
  let t := ((subdivision (j+2))^[N]) z
  have h : On X t := ht
  refine ⟨S,l,t,comp,sub,cov,ht,ct,?_,?_⟩
  · intro v
    exact nz (Fills.plus f v)
  · intro s hs y a
    refine ⟨h s hs y,hl _ (h s hs _) ?_⟩
    exact small N le_rfl s (Finsupp.mem_support_iff.mpr hs) y _

/-- The two kinds of contractibility consequences used in descent. -/
lemma two_three
    (ct : ∀ T : Set I, T.Nonempty → (X ∩ ⋂ i ∈ T, U i).Nonempty →
      ContractibleSpace (↥(X ∩ ⋂ i ∈ T, U i))) :
    (∀ i k, ((X ∩ U i) ∩ (X ∩ U k)).Nonempty →
       ContractibleSpace (↥((X ∩ U i) ∩ (X ∩ U k)))) ∧
    ∀ i k r, IsPreconnected ((X ∩ U i) ∩ (X ∩ U k) ∩ (X ∩ U r)) := by
  classical
  constructor
  · intro i k
    let T : Set I := {i,k}
    have e : (X ∩ U i) ∩ (X ∩ U k) = X ∩ ⋂ l ∈ T, U l := by
      ext x
      simp [T]
      tauto
    rw [e]
    exact ct T ⟨i,by simp [T]⟩
  · intro i k r
    let T : Set I := {i,k,r}
    have e : (X ∩ U i) ∩ (X ∩ U k) ∩ (X ∩ U r) = X ∩ ⋂ l ∈ T, U l := by
      ext x
      simp [T]
      tauto
    rw [e]
    by_cases ne : (X ∩ ⋂ i ∈ T, U i).Nonempty
    · let _ := ct T ⟨i,by simp [T]⟩ ne
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact isPreconnected_empty

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

theorem onto : OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1.H3 := by
  intro n k X h
  have a := complex_atlas h
  have cx := projective_compact h.1
  obtain ⟨δ,pos,small⟩ := a.small cx
  refine ⟨δ,pos,?_⟩
  intro r U op cov ct diam z hz cz nz
  obtain ⟨S,l,t,compact,sm,cover,ht,zt,nt,hit⟩ :=
    mark_compact cx h.2.1.nonempty op cov hz cz nz
  refine ⟨l,t,ht,zt,nt,fun s hs y i => (hit s hs y i).2,?_⟩
  intro c hc zc
  have o := a.orient cx h.2.1.isPreconnected ht zt nt
  obtain ⟨cont,pre⟩ := two_three ct
  have local_bd (i : Fin r) : Van X (X ∩ U i) c :=
    small _ inter_subset_left (diam i) c hc zc
  obtain ⟨d,f,b,hb,eb⟩ := o.onto_cover a (fun _ => inter_subset_left) cont pre
    compact sm cover hit hc local_bd
  refine ⟨d,?_,?_⟩
  · intro i j p q x hx
    have hx' := hx.1.1.1.1
    exact f i j p q x ⟨⟨⟨hx.1.1.1,⟨hx',hx.1.1.2⟩⟩,⟨hx',hx.1.2⟩⟩,⟨hx',hx.2⟩⟩
  · intro face v
    refine ⟨b,hb,?_⟩
    rw [eb,cap2,Finsupp.linearCombination_apply,Finsupp.sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [first1,first2,drop_rear,smul_smul]
    rfl

end LocalCap
end

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H2_R1.H3 := by
  exact LocalCap.onto
