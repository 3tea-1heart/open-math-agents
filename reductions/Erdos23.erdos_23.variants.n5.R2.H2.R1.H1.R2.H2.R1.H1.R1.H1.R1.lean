import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1
-- Credit: @Digital-ZEL
/-!
# A density threshold for the degree-seven pivot

Keep the degree-six branch separate. At degree seven write s(v) for
the degree sum on the neighbors of v. Their independence means that
the number of edges left after deleting v and its neighbors is
half the total degree sum minus s(v). Split at 28 remaining edges.

If no degree-seven pivot leaves at most 28 edges, then all degree-seven
vertices are independent. Indeed, any adjacent pair has disjoint
neighborhoods of size seven. The other eight vertices contribute
at most 56 to the degree sum, contradicting the two strict inequalities.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 6 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 6) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

def H2 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 7 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 7) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∃ v ∈ W, (W.filter (K.Adj v)).card = 7 ∧
       (∑ i ∈ W, (W.filter (K.Adj i)).card) ≤
         56 + 2 * ∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

def H3 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 7 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 7) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∀ v ∈ W, (W.filter (K.Adj v)).card = 7 →
       56 + 2 * (∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card) <
         ∑ i ∈ W, (W.filter (K.Adj i)).card) →
    (∀ x ∈ W, ∀ y ∈ W, (W.filter (K.Adj x)).card = 7 →
       (W.filter (K.Adj y)).card = 7 → ¬ K.Adj x y) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro six small large W n K tri inside maximal low excl mid cap mass pivots
  by_cases high : ∃ v ∈ W, 7 ≤ (W.filter (K.Adj v)).card
  · by_cases hit : ∃ v ∈ W, (W.filter (K.Adj v)).card = 7 ∧
       (∑ i ∈ W, (W.filter (K.Adj i)).card) ≤
         56 + 2 * ∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card
    · exact small W n K tri inside maximal low excl high cap mass pivots hit
    push Not at hit
    apply large W n K tri inside maximal low excl high cap mass pivots hit
    intro x hx y hy dx dy e
    let A := W.filter (K.Adj x)
    let B := W.filter (K.Adj y)
    let d (i : Fin 25) := (W.filter (K.Adj i)).card
    have disj : Disjoint A B := disjoint_left.mpr fun i ha hb => tri _
      (is3Clique_triple_iff.mpr ⟨e,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
    have sub : A ∪ B ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
    have size : (W \ (A ∪ B)).card = 8 := by
      rw [card_sdiff_of_subset sub,card_union_of_disjoint disj,n,
        show A.card = 7 from dx,show B.card = 7 from dy]
    have bound : (∑ i ∈ W \ (A ∪ B), d i) ≤ 56 := by
      have z : (∑ i ∈ W \ (A ∪ B), d i) ≤ ∑ _i ∈ W \ (A ∪ B), 7 :=
        sum_le_sum fun i hi => cap i (mem_sdiff.mp hi).1
      rw [sum_const,smul_eq_mul,size] at z
      exact z
    have part : (∑ i ∈ W \ (A ∪ B), d i) + (∑ i ∈ A ∪ B, d i) = ∑ i ∈ W, d i := sum_sdiff sub
    rw [sum_union disj] at part
    have l : 56 + 2 * (∑ i ∈ A, d i) < ∑ i ∈ W, d i := hit x hx dx
    have r : 56 + 2 * (∑ i ∈ B, d i) < ∑ i ∈ W, d i := hit y hy dy
    omega
  · push Not at high
    exact six W n K tri inside maximal low excl mid (fun i hi => by have := high i hi; omega)
      mass pivots
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
