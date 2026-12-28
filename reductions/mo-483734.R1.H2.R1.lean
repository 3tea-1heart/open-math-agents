import OMAReductions.R_mo_483734_R1
import Mathlib

-- Credit: @ckpxgfnksd-max
-- Parent: @para1lel, #251710. Source: https://mathoverflow.net/questions/483734

namespace OMA.R_mo_483734_R1_H2_R1
open OMA.S_mo_483734 Metric Submodule
open scoped RealInnerProductSpace

/- It suffices to force a monochromatic pair at any positive nonunit
distance on a finite set. The colorings themselves need not have any
regularity. Only the Euclidean sphere used to transport the pair does. -/

/-- From the plane to three dimensions. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k + 1 ≤ 16 →
    (∃ s : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ ((unitDistanceGraph 2).induce (s : Set _)).Colorable k) →
    ∃ (t : Finset (EuclideanSpace ℝ (Fin 3))) (x y : ↥t),
      x ≠ y ∧ dist x.val y.val ≠ 1 ∧
        ∀ c : ((unitDistanceGraph 3).induce (t : Set _)).Coloring (Fin (k+1)), c x = c y

/-- All higher-dimensional lifts. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 3 ≤ k → k + 1 ≤ (n + 2)^n →
    (∃ s : Finset (EuclideanSpace ℝ (Fin n)),
      ¬ ((unitDistanceGraph n).induce (s : Set _)).Colorable k) →
    ∃ (t : Finset (EuclideanSpace ℝ (Fin (n+1)))) (x y : ↥t),
      x ≠ y ∧ dist x.val y.val ≠ 1 ∧
        ∀ c : ((unitDistanceGraph (n+1)).induce (t : Set _)).Coloring (Fin (k+1)), c x = c y

variable {d m : ℕ}

lemma adj {x y : EuclideanSpace ℝ (Fin d)} :
    (unitDistanceGraph d).Adj x y ↔ dist x y = 1 := by
  rw [unitDistanceGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id (fun e => (dist_comm _ _).trans e),
    fun e => ⟨fun h => by simp [h] at e, Or.inl e⟩⟩

lemma chord (hd : 1 < d) {u : EuclideanSpace ℝ (Fin d)} (hu : 1 ≤ ‖u‖) :
    ∃ v, ‖v‖ = ‖u‖ ∧ dist u v = 1 := by
  have rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa using hd)
  have a : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ‖u‖ := by simp
  have b : -u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ‖u‖ := by simp
  have diam : dist u (-u) = 2 * ‖u‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    norm_num
  have between : (1:ℝ) ∈ Set.Icc (dist u u) (dist u (-u)) :=
    ⟨by simp, by rw [diam]; linarith⟩
  obtain ⟨v, h, e⟩ := (isPreconnected_sphere rank 0 ‖u‖).intermediate_value a b
    (continuous_const.dist continuous_id).continuousOn between
  exact ⟨v, by simpa using h, e⟩

/-- Every distinct pair can be separated if even one coloring exists. -/
lemma separate (hd : 1 < d) (c : (unitDistanceGraph d).Coloring (Fin m))
    (x y : EuclideanSpace ℝ (Fin d)) (ne : x ≠ y)
    (forced : ∀ f : (unitDistanceGraph d).Coloring (Fin m), f x = f y) : False := by
  let z := y - x
  have pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  -- A reflected and translated copy gives the same constraint in every direction.
  have step (a v : EuclideanSpace ℝ (Fin d)) (h : ‖v‖ = ‖z‖) : c a = c (v + a) := by
    let L := (ℝ ∙ (z - v))ᗮ.reflection
    have move : L z = v := reflection_sub h.symm
    let T := fun p => L (p - x) + a
    have preserve (p q) : dist (T p) (T q) = dist p q := by
      unfold T
      rw [dist_add_right, L.isometry.dist_eq, dist_sub_right]
    let f : (unitDistanceGraph d).Coloring (Fin m) :=
      SimpleGraph.Coloring.mk (fun p => c (T p)) (fun {p q} hpq =>
        c.valid (adj.mpr ((preserve p q).trans (adj.mp hpq))))
    have eq : c (T x) = c (T y) := forced f
    have tx : T x = a := by simp [T]
    have ty : T y = v + a := congrArg (· + a) move
    rwa [tx, ty] at eq
  have repeatStep (v : EuclideanSpace ℝ (Fin d)) (h : ‖v‖ = ‖z‖) (n : ℕ) :
      c 0 = c ((n : ℝ) • v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, add_comm]
      exact ih.trans (step _ _ h)
  -- Repeating gives a sphere large enough for a unit chord.
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖z‖)
  have big := (div_lt_iff₀ pos).mp hn
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  let u := (n : ℝ) • z
  have nu : ‖u‖ = (n : ℝ) * ‖z‖ := by simp [u, norm_smul]
  obtain ⟨v, nv, edge⟩ := chord hd (show 1 ≤ ‖u‖ by rw [nu]; exact big.le)
  have small : ‖(n : ℝ)⁻¹ • v‖ = ‖z‖ := by
    rw [norm_smul, nv, nu, norm_inv, Real.norm_of_nonneg np.le, inv_mul_cancel_left₀ np.ne']
  have same := repeatStep _ small n
  rw [smul_inv_smul₀ np.ne'] at same
  exact c.valid (adj.mpr edge) ((repeatStep z rfl n).symm.trans same)

/-- Two unit triangles on a common edge force the tips to agree
with at most three colors. This also handles the lift from the line. -/
lemma small_palette (n : ℕ) (hn : 1 ≤ n) (hm : m ≤ 3)
    (c : (unitDistanceGraph (n+1)).Coloring (Fin m)) : False := by
  let u : EuclideanSpace ℝ (Fin (n+1)) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨v, hv, h⟩ := chord (d := n+1) (by omega) hu.ge
  let w := u - v
  have hw : ‖w‖ = 1 := by rwa [dist_eq_norm] at h
  have ne : v ≠ w := by
    intro eq
    have doubled : u = (2:ℝ) • v := by
      rw [two_smul]
      exact sub_eq_iff_eq_add.mp eq.symm
    have e := congrArg norm doubled
    rw [norm_smul, hu, hv, hu] at e
    norm_num at e
  apply separate (by omega) c v w ne
  intro f
  have a := f.valid (adj.mpr (show dist 0 u = 1 by simpa using hu))
  have b := f.valid (adj.mpr (show dist 0 v = 1 by simpa [hv] using hu))
  have g := f.valid (adj.mpr h)
  have j := f.valid (adj.mpr (show dist 0 w = 1 by simpa using hw))
  have l := f.valid (adj.mpr (show dist u w = 1 by rw [dist_eq_norm]; simp [w, hv, hu]))
  omega

/-- The pair condition adds no assumption to the lift. A finite
obstruction can always be enlarged by two nonadjacent points. -/
lemma mark (n k : ℕ) (s : Finset (EuclideanSpace ℝ (Fin (n+1))))
    (no : ¬ ((unitDistanceGraph (n+1)).induce (s : Set _)).Colorable (k+1)) :
    ∃ (t : Finset (EuclideanSpace ℝ (Fin (n+1)))) (x y : ↥t),
      x ≠ y ∧ dist x.val y.val ≠ 1 ∧
        ∀ f : ((unitDistanceGraph (n+1)).induce (t : Set _)).Coloring (Fin (k+1)), f x = f y := by
  classical
  let v : EuclideanSpace ℝ (Fin (n+1)) := EuclideanSpace.single 0 2
  have two : dist 0 v = 2 := by simp [v]
  let t := insert 0 (insert v s)
  let a : ↥t := ⟨0, by simp [t]⟩
  let b : ↥t := ⟨v, by simp [t]⟩
  have diff : dist a.val b.val = 2 := two
  refine ⟨t, a, b, fun e => ?_, by linarith, fun f => ?_⟩
  · rw [e, dist_self] at diff
    norm_num at diff
  · exfalso
    apply no
    let j : ↥s → ↥t := fun p => ⟨p.val, Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem p.property)⟩
    exact ⟨SimpleGraph.Coloring.mk (fun p => f (j p)) (fun h => f.valid h)⟩

lemma necessary : OMA.R_mo_483734_R1.H2 → H1 ∧ H2 := by
  intro lift
  constructor
  · intro k _ h bad
    obtain ⟨t, ht⟩ := lift 2 k (by decide) h bad
    exact mark 2 k t ht
  · intro n k hn _ h bad
    obtain ⟨t, ht⟩ := lift n k (by omega) h bad
    exact mark n k t ht

theorem main : H1 → H2 → OMA.R_mo_483734_R1.H2 := by
  classical
  intro plane higher n k hn bound bad
  by_contra! all
  have globalColor : (unitDistanceGraph (n+1)).Colorable (k+1) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro G hG
    let f := Classical.choice (all hG.toFinset)
    have incl : ∀ v ∈ G.verts, v ∈ (hG.toFinset : Set _) := by simp
    exact SimpleGraph.Coloring.mk (fun v => f ⟨v.val, incl _ v.property⟩)
      (fun h => f.valid (G.adj_sub h))
  obtain ⟨c⟩ := globalColor
  by_cases small : k ≤ 2
  · exact small_palette n hn (by omega) c
  have more : 2 ≤ n := by
    by_contra! lt
    have eq : n = 1 := by omega
    subst n
    norm_num at bound
    omega
  have obtainPair : ∃ (t : Finset (EuclideanSpace ℝ (Fin (n+1)))) (x y : ↥t),
      x ≠ y ∧ dist x.val y.val ≠ 1 ∧
        ∀ f : ((unitDistanceGraph (n+1)).induce (t : Set _)).Coloring (Fin (k+1)), f x = f y := by
    by_cases exactTwo : n = 2
    · subst n
      exact plane k (by omega) bound bad
    · exact higher n k (by omega) (by omega) bound bad
  obtain ⟨t, x, y, ne, _, forced⟩ := obtainPair
  apply separate (by omega) c x.val y.val (fun h => ne (Subtype.ext h))
  intro f
  exact forced (SimpleGraph.Coloring.mk (fun v => f v.val) (fun h => f.valid h))

end OMA.R_mo_483734_R1_H2_R1
