import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1
-- Credit: @Digital-ZEL
/-!
# Reducing the upper degree branch on 22 vertices

Split by the exact maximum degree. At degree eight, a remainder with
28 edges either has a vertex of degree at most three, or we can remove
an adjacent pair of degree-four vertices and retain 21 edges on eleven
vertices. This avoids constructing a new 12-vertex table at 24 edges.
At degree nine every edge has endpoint sum at most 17, since the parent
would otherwise require two vertices of degree ten. The degree-ten step
retains the full heavy-edge restriction.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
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
    (∃ v ∈ W, 8 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 8) →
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
    (∀ v ∈ W, (W.filter (K.Adj v)).card = 8 →
      let T := (W \ W.filter (K.Adj v)).erase v
      (∑ i ∈ T, (T.filter (K.Adj i)).card) = 56 →
      (∀ i ∈ T, 4 ≤ (T.filter (K.Adj i)).card) →
      ∃ x ∈ T, ∃ y ∈ T, K.Adj x y ∧ (T.filter (K.Adj x)).card = 4 ∧ (T.filter (K.Adj y)).card = 4) →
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
    (∃ v ∈ W, 9 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 9) →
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
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y →
      (W.filter (K.Adj x)).card + (W.filter (K.Adj y)).card ≤ 17) →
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
    (∃ v ∈ W, 10 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 10) →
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
    (∀ x ∈ W, ∀ y ∈ W, K.Adj x y →
      18 ≤ (W.filter (K.Adj x)).card + (W.filter (K.Adj y)).card →
      let U := W \ (W.filter (K.Adj x) ∪ W.filter (K.Adj y))
      (W.filter (K.Adj x)).card + (W.filter (K.Adj y)).card = 18 ∧
        U.card = 4 ∧ 2 ≤ (U.filter (fun z => (W.filter (K.Adj z)).card = 10)).card ∧
        18 ≤ ∑ z ∈ U, (W.filter (K.Adj z)).card / 2) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro a b c W n K tri inside maximal low excl mid cap mass pivots heavy
  by_cases ten : ∃ v ∈ W, 10 ≤ (W.filter (K.Adj v)).card
  · exact c W n K tri inside maximal low excl ten cap mass pivots heavy
  push Not at ten
  by_cases nine : ∃ v ∈ W, 9 ≤ (W.filter (K.Adj v)).card
  · apply b W n K tri inside maximal low excl nine (fun i hi => by have := ten i hi; omega) mass pivots
    intro x hx y hy xy
    by_contra! big
    obtain ⟨_,_,two,_⟩ := heavy x hx y hy xy big
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) two)
    obtain ⟨hu,eq⟩ := mem_filter.mp hi
    have lt := ten i (mem_sdiff.mp hu).1
    omega
  push Not at nine
  apply a W n K tri inside maximal low excl mid (fun i hi => by have := nine i hi; omega)
    mass pivots
  intro v hv dv T massT lo
  have vr : v ∈ W \ W.filter (K.Adj v) := mem_sdiff.mpr ⟨hv,by simp⟩
  have sz : T.card = 13 := by
    unfold T
    rw [card_erase_of_mem vr,card_sdiff_of_subset (filter_subset _ _),n,dv]
  let F := T.filter (fun x => (T.filter (K.Adj x)).card = 4)
  let D (S : Finset (Fin 25)) (x : Fin 25) := (S.filter (K.Adj x)).card
  have sub : F ⊆ T := filter_subset _ _
  have eq : ∑ x ∈ F, D T x = F.card * 4 := by
    rw [sum_congr (show F = F from rfl)
      (fun x h => (show D T x = 4 from (mem_filter.mp h).2)),sum_const,smul_eq_mul]
  have lower (x : Fin 25) (hx : x ∈ T \ F) : 5 ≤ D T x := by
    obtain ⟨h,neg⟩ := mem_sdiff.mp hx
    have k : 4 ≤ D T x := lo x h
    have ne : D T x ≠ 4 := fun e => neg (mem_filter.mpr ⟨h,e⟩)
    omega
  have size := card_sdiff_add_card_eq_card sub
  have k := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at k
  have add : (∑ i ∈ T \ F, D T i) + (∑ i ∈ F, D T i) = 56 :=
    (sum_sdiff sub).trans massT
  have many : 9 ≤ F.card := by omega
  by_contra bad
  have zero : (∑ i ∈ F, D F i) = 0 := by
    apply sum_eq_zero
    intro i hi
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro j hj
    obtain ⟨jf,e⟩ := mem_filter.mp hj
    exact bad ⟨i,sub hi,j,sub jf,e,(mem_filter.mp hi).2,(mem_filter.mp jf).2⟩
  have cross : (∑ i ∈ T \ F, D F i) + (∑ i ∈ F, D F i) = ∑ i ∈ F, D T i := by
    rw [sum_sdiff sub]
    simp only [D,card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [K.adj_comm j i]
  have lim : (∑ i ∈ T \ F, D F i) ≤ ∑ i ∈ T \ F, D T i :=
    sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
  omega
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
