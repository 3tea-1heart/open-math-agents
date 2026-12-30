import OMAReductions.R_bondy_small_cycle_double_cover_R2_H1_R1
import Mathlib
/-!
# Small cycle double covers on four to ten vertices

This reduces the imported connected case H1 to two lemmas, both assumed.
The first asks for three cover properties on nine vertices with minimum
degree at least four and at most 25 edges. The second deduces the bound
for all bridgeless graphs of orders one through ten from those properties.

L lists successive unordered pairs of a word and R includes the closing
pair. The predicate cov requires simple cyclic words of length at least
three using graph edges and covering each edge twice. For disjoint edges
e and f, b counts words using both. The last property asks for a path
with a distinct cover index on each segment between consecutive marks.
The three properties may use different covers.

Bondy's small cycle double cover conjecture (1990) stays open.
This Lean text was written by an AI model (GPT-6.3 Astra).
No priority or novelty is claimed for these small orders.
-/
namespace OMA.R_bondy_small_cycle_double_cover_R2_H1_R1_H1_R1

open OMA.S_bondy_small_cycle_double_cover SimpleGraph
open scoped Classical

/-- Covers for pairs, fifth vertices and marked paths on nine vertices with 4 ≤ δ and at most 25 edges. -/
def H1 : Prop :=
  let L := fun {V : Type} (p : List V) => p.zipWith (fun x y => s(x,y)) p.tail
  let R := fun {V : Type} (p : List V) => L (p ++ p.take 1)
  let cov := fun {V : Type} [DecidableEq V] (G : SimpleGraph V) (C : List (List V)) =>
    (∀ w ∈ C, 3 ≤ w.length ∧ w.Nodup ∧ ∀ e ∈ R w, e ∈ G.edgeSet) ∧
    ∀ e ∈ G.edgeSet, (C.flatMap R).count e = 2
  ∀ G : SimpleGraph (Fin 9), (∀ x, 4 ≤ G.degree x) →
    G.edgeFinset.card ≤ 25 →
    let V := Fin 9
    let pair := fun e f => e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ ∀ x ∈ e, x ∉ f
    let b := fun (C : List (List V)) (e f : Sym2 V) =>
      (C.filter fun w => decide (e ∈ R w ∧ f ∈ R w)).length
    (∀ e f, pair e f → ∃ C, cov G C ∧ C.length + b C e f ≤ 9) ∧
    (∀ e f z, pair e f → z ∉ e → z ∉ f → (∀ x, x ≠ z → 5 ≤ G.degree x) →
      ∃ C, cov G C ∧ C.length + b C e f ≤ 8 ∧ ∃ w ∈ C, z ∈ w ∧ (e ∈ R w ∨ f ∈ R w)) ∧
    ∀ S : Finset V, 5 ≤ S.card → (∀ x ∈ S, S.card-1 ≤ G.degree x) →
      (∀ x ∉ S, S.card ≤ G.degree x) →
      (S.card = 5 →
        let I := fun (T : Finset V) (e : Sym2 V) => ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ T
        (∃ a ∈ S, ∀ e, I S e → (e ∉ G.edgeSet ↔ a ∈ e)) ∨
        ∃ T ⊆ S, T.card = 3 ∧ ∀ e, (I S e ∧ e ∉ G.edgeSet) ↔ I T e) →
      ∃ C, cov G C ∧ C.length ≤ 8 ∧ ∃ p : List V, ∃ c : Fin (L p).length → Fin C.length,
        p.Nodup ∧ S ⊆ p.toFinset ∧ (∃ a ∈ S, p.head? = some a) ∧
        (∃ a ∈ S, p.getLast? = some a) ∧ (∀ i, (L p).get i ∈ R (C.get (c i))) ∧
        ∀ i j, i.val < j.val → (c i = c j ↔
          ∀ k : Fin p.length, i.val < k.val → k.val ≤ j.val → p.get k ∉ S)

/-- These cover properties suffice for the bound on all bridgeless graphs of orders one through ten. -/
def H2 : Prop :=
  (let L := fun {V : Type} (p : List V) => p.zipWith (fun x y => s(x,y)) p.tail
  let R := fun {V : Type} (p : List V) => L (p ++ p.take 1)
  let cov := fun {V : Type} [DecidableEq V] (G : SimpleGraph V) (C : List (List V)) =>
    (∀ w ∈ C, 3 ≤ w.length ∧ w.Nodup ∧ ∀ e ∈ R w, e ∈ G.edgeSet) ∧
    ∀ e ∈ G.edgeSet, (C.flatMap R).count e = 2
  ∀ G : SimpleGraph (Fin 9), (∀ x, 4 ≤ G.degree x) →
    G.edgeFinset.card ≤ 25 →
    let V := Fin 9
    let pair := fun e f => e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ ∀ x ∈ e, x ∉ f
    let b := fun (C : List (List V)) (e f : Sym2 V) =>
      (C.filter fun w => decide (e ∈ R w ∧ f ∈ R w)).length
    (∀ e f, pair e f → ∃ C, cov G C ∧ C.length + b C e f ≤ 9) ∧
    (∀ e f z, pair e f → z ∉ e → z ∉ f → (∀ x, x ≠ z → 5 ≤ G.degree x) →
      ∃ C, cov G C ∧ C.length + b C e f ≤ 8 ∧ ∃ w ∈ C, z ∈ w ∧ (e ∈ R w ∨ f ∈ R w)) ∧
    ∀ S : Finset V, 5 ≤ S.card → (∀ x ∈ S, S.card-1 ≤ G.degree x) →
      (∀ x ∉ S, S.card ≤ G.degree x) →
      (S.card = 5 →
        let I := fun (T : Finset V) (e : Sym2 V) => ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ T
        (∃ a ∈ S, ∀ e, I S e → (e ∉ G.edgeSet ↔ a ∈ e)) ∨
        ∃ T ⊆ S, T.card = 3 ∧ ∀ e, (I S e ∧ e ∉ G.edgeSet) ↔ I T e) →
      ∃ C, cov G C ∧ C.length ≤ 8 ∧ ∃ p : List V, ∃ c : Fin (L p).length → Fin C.length,
        p.Nodup ∧ S ⊆ p.toFinset ∧ (∃ a ∈ S, p.head? = some a) ∧
        (∃ a ∈ S, p.getLast? = some a) ∧ (∀ i, (L p).get i ∈ R (C.get (c i))) ∧
        ∀ i j, i.val < j.val → (c i = c j ↔
          ∀ k : Fin p.length, i.val < k.val → k.val ≤ j.val → p.get k ∉ S)) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    1 ≤ Fintype.card V → Fintype.card V ≤ 10 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ∃ m, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

theorem main : H1 → H2 → OMA.R_bondy_small_cycle_double_cover_R2_H1_R1.H1 := by
  intro low bound V _ _ G hn h4 _ _ _ br
  exact bound low V G (by omega) hn br

end OMA.R_bondy_small_cycle_double_cover_R2_H1_R1_H1_R1
