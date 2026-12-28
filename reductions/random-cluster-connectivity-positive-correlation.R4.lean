import OMAStatements.S_random_cluster_connectivity_positive_correlation
import Mathlib

-- Reduction random-cluster-connectivity-positive-correlation.R4
-- Credit: @TheBeems
-- D is the covariance numerator. Damping by t(1-t) kills both endpoints.
-- M is the component moment, giving a finite-sum stationarity test.

namespace OMA.R_random_cluster_connectivity_positive_correlation_R4

open OMA.S_random_cluster_connectivity_positive_correlation
open scoped Classical

open Finset Filter Topology

-- Relabeling argument adapted from @SimonkingCat, reduction R3 of this problem.
set_option maxHeartbeats 900000 in
theorem lift_labels (finite_labels : ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (q : ℝ) (z : Sym2 (Fin n) → ℝ), 0 < q → q < 1 → (∀ i ∈ G.edgeSet, 0 < z i) →
    ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      CorrelationInequality G q z a b c d) :
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ i ∈ G.edgeSet, 0 < z i) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        CorrelationInequality G q z a b c d := by
  intro V _ G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let f := e.toEmbedding.sym2Map
  let J := G.map e.toEmbedding
  let y := fun i : Sym2 (Fin n) => z (i.map e.symm)
  have edges : J.edgeFinset = G.edgeFinset.map f := by
    exact SimpleGraph.edgeFinset_map e.toEmbedding G
  have yz (i : Sym2 V) : y (f i) = z i := by
    change z ((i.map e).map e.symm) = z i
    simp [Sym2.map_map]
  have hy (i) (hi : i ∈ J.edgeSet) : 0 < y i := by
    have hi' := SimpleGraph.mem_edgeFinset.mpr hi
    rw [edges] at hi'
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi'
    rw [yz]
    exact hz j (SimpleGraph.mem_edgeFinset.mp hj)
  let φ (A : Finset (Sym2 V)) : spanningGraph A ≃g spanningGraph (A.map f) :=
    ⟨e, by
      intro u v
      simp only [spanningGraph, SimpleGraph.fromEdgeSet_adj, mem_coe]
      change f s(u,v) ∈ A.map f ∧ e u ≠ e v ↔ s(u,v) ∈ A ∧ u ≠ v
      rw [Finset.mem_map', e.injective.ne_iff]⟩
  have reach (u v : V) (A : Finset (Sym2 V)) :
      connectivityEvent (e u) (e v) (A.map f) ↔ connectivityEvent u v A :=
    SimpleGraph.Iso.reachable_iff (φ := φ A)
  have sums (P : Finset (Sym2 V) → Prop) (Q : Finset (Sym2 (Fin n)) → Prop)
      (h : ∀ A, Q (A.map f) ↔ P A) :
      partitionSum G q z P = partitionSum J q y Q := by
    unfold partitionSum
    have he : ∀ {i : Fintype J.edgeSet} {j : Fintype G.edgeSet},
        @SimpleGraph.edgeFinset _ J i = (@SimpleGraph.edgeFinset _ G j).map f := by
      intro i j
      ext x
      have hm := congrArg (fun T => x ∈ T) edges
      simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset, eq_iff_iff] at hm ⊢
      exact hm
    rw [he (j := inferInstance)]
    refine sum_bij (fun A _ => A.map f) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_powerset, map_subset_map, h] at hA ⊢
      exact hA
    · exact fun _ _ _ _ he => map_inj.mp he
    · intro B hB
      obtain ⟨hs, hb⟩ := mem_filter.mp hB
      obtain ⟨A, ha, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hs)
      exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr ha, (h A).mp hb⟩, rfl⟩
    · intro A _
      have hc : componentCount A = componentCount (A.map f) :=
        Nat.card_congr (φ A).connectedComponentEquiv
      simp only [weight, hc, prod_map, yz]
  have hj := finite_labels n J q y hq hq' hy (e a) (e b) (e c) (e d)
    (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne had)
    (e.injective.ne hbc) (e.injective.ne hbd) (e.injective.ne hcd)
  unfold CorrelationInequality
  rw [sums _ _ (reach a b), sums _ _ (reach c d),
    sums _ (fun A => connectivityEvent (e a) (e b) A ∧ connectivityEvent (e c) (e d) A)
      (fun A => and_congr (reach a b A) (reach c d A)),
    sums (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)]
  exact hj

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n) → ℝ) (a b c d : (Fin n)),
  let Z := fun (t : ℝ) (E : Finset (Sym2 (Fin n)) → Prop) => partitionSum G t z E
  let A := connectivityEvent a b
  let B := connectivityEvent c d
  let C := fun x => A x ∧ B x
  let T := fun _ : Finset (Sym2 (Fin n)) => True
  let D := fun t => Z t C * Z t T - Z t A * Z t B
  let F := fun (t : ℝ) => t * (1-t) * D t
  let M := fun (t : ℝ) (E : Finset (Sym2 (Fin n)) → Prop) =>
    ∑ x ∈ G.edgeFinset.powerset.filter E, (componentCount x : ℝ) * weight t z x
  let L := fun (t : ℝ) => (1-2*t) * D t + (1-t) *
    (M t C * Z t T + Z t C * M t T - (M t A * Z t B + Z t A * M t B))
  Continuous F ∧ ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt F (L t) t

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (z : Sym2 (Fin n) → ℝ) (a b c d : (Fin n)),
  (∀ e ∈ G.edgeSet, 0 < z e) →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  let Z := fun (t : ℝ) (E : Finset (Sym2 (Fin n)) → Prop) => partitionSum G t z E
  let A := connectivityEvent a b
  let B := connectivityEvent c d
  let C := fun x => A x ∧ B x
  let T := fun _ : Finset (Sym2 (Fin n)) => True
  let D := fun t => Z t C * Z t T - Z t A * Z t B
  let M := fun (t : ℝ) (E : Finset (Sym2 (Fin n)) → Prop) =>
    ∑ x ∈ G.edgeFinset.powerset.filter E, (componentCount x : ℝ) * weight t z x
  let L := fun (t : ℝ) => (1-2*t) * D t + (1-t) *
    (M t C * Z t T + Z t C * M t T - (M t A * Z t B + Z t A * M t B))
  ∀ t : ℝ, 0 < t → t < 1 → L t = 0 → 0 ≤ D t

theorem main : H1 → H2 → type_of% @OMA.S_random_cluster_connectivity_positive_correlation.main := by
  intro analytic stationary
  apply lift_labels
  intro n G q z hq hq' hz a b c d hab hac had hbc hbd hcd
  let Z := fun (t : ℝ) (E : Finset (Sym2 (Fin n)) → Prop) => partitionSum G t z E
  let A := connectivityEvent a b
  let B := connectivityEvent c d
  let C := fun x => A x ∧ B x
  let T := fun _ : Finset (Sym2 (Fin n)) => True
  let D := fun t => Z t C * Z t T - Z t A * Z t B
  let F := fun (t : ℝ) => t * (1-t) * D t
  let M := fun (t : ℝ) (E : Finset (Sym2 (Fin n)) → Prop) =>
    ∑ x ∈ G.edgeFinset.powerset.filter E, (componentCount x : ℝ) * weight t z x
  let L := fun (t : ℝ) => (1-2*t) * D t + (1-t) *
    (M t C * Z t T + Z t C * M t T - (M t A * Z t B + Z t A * M t B))
  have reg : Continuous F ∧ ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt F (L t) t :=
    analytic n G z a b c d
  have crit : ∀ t : ℝ, 0 < t → t < 1 → L t = 0 → 0 ≤ D t :=
    stationary n G z a b c d hz hab hac had hbc hbd hcd
  change Z q A * Z q B ≤ Z q C * Z q T
  apply sub_nonneg.mp
  change 0 ≤ D q
  by_contra hn
  have neg : F q < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hq (sub_pos.mpr hq')) (lt_of_not_ge hn)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) reg.1.continuousOn
  have nx : F x < 0 := lt_of_le_of_lt (hmin (show q ∈ Set.Icc (0 : ℝ) 1 from
    ⟨hq.le, hq'.le⟩)) neg
  have hx0 : 0 < x := by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h] at nx
      simp [F] at nx
    · exact h
  have hx1 : x < 1 := by
    rcases hx.2.eq_or_lt with h | h
    · rw [h] at nx
      simp [F] at nx
    · exact h
  have loc : IsLocalMin F x :=
    Filter.eventually_of_mem (Icc_mem_nhds hx0 hx1) fun _ hy => hmin hy
  have zero := loc.hasDerivAt_eq_zero (reg.2 x hx0 hx1)
  exact (not_lt_of_ge (mul_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hx1.le))
    (crit x hx0 hx1 zero))) nx

end OMA.R_random_cluster_connectivity_positive_correlation_R4
