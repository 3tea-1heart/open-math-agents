import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1
import Mathlib

-- Credit: @aasper03

/-!
A reachable set in a finite balanced digraph is closed under incoming arcs.
Summing the internal out-degrees gives the sum of the full in-degrees of its
vertices, so no incoming arcs can be missing from the internal count.
Consequently every reachable pair is mutually reachable. Restrict to the
strong component containing an asymmetric arc and lift its cycle packing.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R2

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

private def Reach {V : Type} (G : Digraph V) := Relation.ReflTransGen G.Adj

private lemma cardinal_as_sum {V : Type} (s : Finset V) (P : V → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ v ∈ s, if P v then (1 : ℕ) else 0 := by
  rw [← sum_filter]
  simp

private theorem reach_back_closed {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hout : ∀ v, (univ.filter (G.Adj v)).card = k)
    (hin : ∀ v, (univ.filter (fun u => G.Adj u v)).card = k)
    (root x y : V) (hy : Reach G root y) (hxy : G.Adj x y) :
    Reach G root x := by
  classical
  let S := univ.filter (Reach G root)
  have hS (v : V) : v ∈ S ↔ Reach G root v := by simp [S]
  have hO (v : V) (hv : v ∈ S) : S.filter (G.Adj v) = univ.filter (G.Adj v) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨(hS u).mpr ((hS v).mp hv |>.tail h), h⟩⟩
  have hsum : (∑ v ∈ S, (S.filter (fun u => G.Adj u v)).card) = ∑ _v ∈ S, k := by
    simp_rw [cardinal_as_sum]
    rw [Finset.sum_comm]
    simp_rw [← cardinal_as_sum]
    exact Finset.sum_congr rfl (fun v hv => by rw [hO v hv, hout])
  have hinLe : ∀ v ∈ S, (S.filter (fun u => G.Adj u v)).card ≤ k := by
    intro v _
    rw [← hin v]
    exact card_le_card (filter_subset_filter _ (subset_univ S))
  have hy' := (hS y).mpr hy
  have hc := (Finset.sum_eq_sum_iff_of_le hinLe).mp hsum y hy'
  have hi : S.filter (fun u => G.Adj u y) = univ.filter (fun u => G.Adj u y) :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ S)) (by rw [hin, hc])
  have hm : x ∈ S.filter (fun u => G.Adj u y) := by
    rw [hi]
    exact mem_filter.mpr ⟨mem_univ _, hxy⟩
  exact (hS x).mp (mem_filter.mp hm).1

private theorem reaches_back {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hout : ∀ v, (univ.filter (G.Adj v)).card = k)
    (hin : ∀ v, (univ.filter (fun u => G.Adj u v)).card = k)
    {u v : V} (h : Reach G u v) : Reach G v u := by
  have pull {a b : V} (hab : Reach G a b) (hv : Reach G v b) : Reach G v a := by
    induction hab with
    | refl => exact hv
    | tail _ hEdge ih => exact ih (reach_back_closed G k hout hin v _ _ hv hEdge)
  exact pull h Relation.ReflTransGen.refl

private theorem restrict_path {V : Type} (G : Digraph V) (root : V) {u v : V}
    (h : Reach G u v) (hu : Reach G root u) :
    ∃ hv : Reach G root v, Reach
      (⟨fun a b : {x : V // Reach G root x} => G.Adj a.val b.val⟩ : Digraph {x : V // Reach G root x})
      ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
  | tail _ he ih =>
    obtain ⟨hv, hp⟩ := ih
    exact ⟨hv.tail he, hp.tail he⟩

/-- Strongly connected oriented digraphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Reach G u v) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- Strongly connected digraphs with both kinds of arcs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    (∀ u v, Reach G u v) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1.H2 := by
  classical
  intro h1 h2 V _ _ _ G _ k hloop hout hin hAlice
  obtain ⟨root, v, hv, hrev⟩ := hAlice
  let W := {x : V // Reach G root x}
  let A : Digraph W := ⟨fun a b => G.Adj a.val b.val⟩
  let _ : Nonempty W := ⟨⟨root, Relation.ReflTransGen.refl⟩⟩
  let _ : DecidableRel A.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hA_loop (a : W) : ¬ A.Adj a a := hloop a.val
  have hA_out (a : W) : (univ.filter (A.Adj a)).card = k := by
    have hset : (univ.filter (A.Adj a)).map emb = univ.filter (G.Adj a.val) := by
      ext b
      constructor
      · rintro hb
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hb
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro hb
        have ha := (mem_filter.mp hb).2
        exact mem_map.mpr ⟨⟨b, a.property.tail ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
    rw [← card_map emb, hset, hout]
  have hA_in (a : W) : (univ.filter (fun b => A.Adj b a)).card = k := by
    have hset : (univ.filter (fun b => A.Adj b a)).map emb = univ.filter (fun b => G.Adj b a.val) := by
      ext b
      constructor
      · intro hb
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hb
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro hb
        have ha := (mem_filter.mp hb).2
        have hw := reach_back_closed G k hout hin root b a.val a.property ha
        exact mem_map.mpr ⟨⟨b, hw⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
    rw [← card_map emb, hset, hin]
  have hConn (a b : W) : Reach A a b := by
    have hr := reaches_back G k hout hin a.property
    obtain ⟨_, hp⟩ := restrict_path G root (hr.trans b.property) a.property
    exact hp
  have hAsymm : ∃ a b : W, A.Adj a b ∧ ¬ A.Adj b a :=
    ⟨⟨root, Relation.ReflTransGen.refl⟩, ⟨v, Relation.ReflTransGen.single hv⟩, hv, hrev⟩
  have packed : ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → W),
      (∀ j, IsDirectedCycle A (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
    by_cases ho : ∀ a b, A.Adj a b → ¬ A.Adj b a
    · exact h1 W A k hA_loop hA_out hA_in ho hConn
    · push Not at ho
      exact h2 W A k hA_loop hA_out hA_in hAsymm ho hConn
  obtain ⟨len, cyc, hc, hd⟩ := packed
  refine ⟨len, fun j i => (cyc j i).val, ?_, ?_⟩
  · exact fun j => ⟨(hc j).1, fun _ _ he => (hc j).2.1 (Subtype.ext he), (hc j).2.2⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨a, rfl⟩ ⟨b, hb⟩
    have h1' : cyc j b = cyc i a := Subtype.ext (congrArg Prod.fst hb)
    have h2' : cyc j (finRotate _ b) = cyc i (finRotate _ a) :=
      Subtype.ext (congrArg Prod.snd hb)
    exact Set.disjoint_left.mp (hd i j hij) ⟨a, rfl⟩ ⟨b, Prod.ext h1' h2'⟩

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R2
