import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H2.R1
-- Credit: @Digital-ZEL
/-!
# Cut by maximum degree on 22 vertices

An independent class of h vertices of maximum degree q has exactly
qh crossing edges. If coloring by degree fails then h is at most seven
for q = 8 and at most eight for q = 9 or 10.

For q = 8, two adjacent maxima have disjoint neighborhoods of size
eight. At most six vertices remain, so at least one of the two
closed neighborhoods leaves at most 24 edges. We also retain the
adjacent degree-four pair at the 28-edge boundary. For q = 9 or 10,
the heavy-edge condition already makes the maximum class independent.
The three exact maximum degree cases are still open hypotheses.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 7000000 in
lemma cut (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) :
    let L := W \ H
    let c : (Fin 25) → Bool := fun i => decide (i ∈ H)
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2 * (∑ i ∈ L, (H.filter (G.Adj i)).card) =
    ∑ i ∈ W, (W.filter (G.Adj i)).card := by
  intro L c
  let F (i j : (Fin 25)) : ℕ := if G.Adj i j ∧ c i = c j then 1 else 0
  have a (i : (Fin 25)) (hi : i ∈ L) :
      (∑ j ∈ W, F i j) + (H.filter (G.Adj i)).card = (W.filter (G.Adj i)).card := by
    have out := (mem_sdiff.mp hi).2
    rw [card_filter,card_filter,← sum_sdiff sub (f := fun j => F i j)]
    have z : (∑ j ∈ H, F i j) = 0 := sum_eq_zero fun j hj => by simp [F,c,out,hj]
    rw [z,add_zero,← sum_sdiff sub (f := fun j => if G.Adj i j then (1:ℕ) else 0)]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by simp [F,c,out,(mem_sdiff.mp hj).2])
  have b (i : (Fin 25)) (hi : i ∈ H) :
      (∑ j ∈ W, F i j) + (L.filter (G.Adj i)).card = (W.filter (G.Adj i)).card := by
    rw [card_filter,card_filter,← sum_sdiff sub (f := fun j => F i j)]
    have z : (∑ j ∈ W \ H, F i j) = 0 := sum_eq_zero fun j hj => by
      simp [F,c,hi,(mem_sdiff.mp hj).2]
    rw [z,zero_add,← sum_sdiff sub (f := fun j => if G.Adj i j then (1:ℕ) else 0),add_comm]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => by simp [F,c,hi,hj])
  have cross : (∑ i ∈ H, (L.filter (G.Adj i)).card) = ∑ i ∈ L, (H.filter (G.Adj i)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]
  have p := sum_congr (show L = L from rfl) a
  have q := sum_congr (show H = H from rfl) b
  rw [sum_add_distrib] at p
  rw [sum_add_distrib,cross] at q
  change (∑ i ∈ W, ∑ j ∈ W, F i j) + 2 * (∑ i ∈ L, (H.filter (G.Adj i)).card) = _
  rw [← sum_sdiff sub (f := fun i => ∑ j ∈ W, F i j),
      ← sum_sdiff sub (f := fun i => (W.filter (G.Adj i)).card)]
  unfold L at *
  omega

set_option maxHeartbeats 7000000 in
lemma independentLimit (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (n : W.card = 22)
    (q : ℕ) (lo : 8 ≤ q) (hi : q ≤ 10)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ q)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = q
    (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
      H.card ≤ (if q = 8 then 7 else 8) := by
  intro H free
  let L := W \ H
  let d (i : (Fin 25)) := (W.filter (G.Adj i)).card
  have sub : H ⊆ W := filter_subset _ _
  have ls : L.card + H.card = 22 := (card_sdiff_add_card_eq_card sub).trans n
  have high (i : (Fin 25)) (hi : i ∈ H) : d i = q := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) : d i ≤ q - 1 := by
    obtain ⟨hw,h⟩ := mem_sdiff.mp hi
    have ne : d i ≠ q := fun h' => h (mem_filter.mpr ⟨hw,h'⟩)
    have ub : d i ≤ q := cap i hw
    omega
  have total : (∑ i ∈ W, d i) ≤ L.card * (q-1) + H.card*q := by
    have ub := sum_le_sum low
    rw [sum_const,smul_eq_mul] at ub
    have h : (∑ i ∈ H, d i) = ∑ _i ∈ H, q := sum_congr rfl high
    rw [sum_const,smul_eq_mul] at h
    have z : (∑ i ∈ L, d i) + (∑ i ∈ H, d i) = ∑ i ∈ W, d i := sum_sdiff sub
    rw [← z,h]
    exact Nat.add_le_add_right ub _
  have cross : (∑ i ∈ L, (H.filter (G.Adj i)).card) = H.card*q := by
    have ex : (∑ i ∈ L, (H.filter (G.Adj i)).card) = ∑ i ∈ H, (L.filter (G.Adj i)).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]
    have each (i : (Fin 25)) (hi : i ∈ H) : (L.filter (G.Adj i)).card = q := by
      have e : L.filter (G.Adj i) = W.filter (G.Adj i) := by
        ext j
        simp only [L,mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hj => free i hi j hj h.2⟩,h.2⟩⟩
      rw [e]
      exact high i hi
    rw [ex,sum_congr (show H = H from rfl) each,sum_const,smul_eq_mul]
  let c (i : (Fin 25)) := decide (i ∈ H)
  let z := (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0)
  have loss : 34 < z := Nat.lt_of_not_ge fun h => hard ⟨c,h⟩
  have eq : z + 2 * (∑ i ∈ L, (H.filter (G.Adj i)).card) = ∑ i ∈ W, d i :=
    cut G W H sub
  rw [cross] at eq
  have price : 34 + 2 * (H.card*q) < L.card * (q-1) + H.card*q := by omega
  clear eq total cross high low cap
  interval_cases q <;> simp <;> omega

set_option maxHeartbeats 7000000 in
lemma eight (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (n : W.card = 22)
    (tri : G.CliqueFree 3) (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 8)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let d := fun i => (W.filter (G.Adj i)).card
    let H := W.filter fun i => d i = 8
    (∃ v ∈ H, (∑ i ∈ W, d i) ≤ 48 + 2 * ∑ i ∈ W.filter (G.Adj v), d i) ∨
    (H.card ≤ 7 ∧ ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) := by
  intro d H
  by_cases small : ∃ v ∈ H, (∑ i ∈ W, d i) ≤ 48 + 2 * ∑ i ∈ W.filter (G.Adj v), d i
  · exact Or.inl small
  push Not at small
  have free (x : (Fin 25)) (hx : x ∈ H) (y : (Fin 25)) (hy : y ∈ H) (e : G.Adj x y) : False := by
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    have disj : Disjoint A B := disjoint_left.mpr fun i ha hb => tri _
      (is3Clique_triple_iff.mpr ⟨e,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
    have sub : A ∪ B ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
    have size : (W \ (A ∪ B)).card = 6 := by
      rw [card_sdiff_of_subset sub,card_union_of_disjoint disj,n,
        show A.card = 8 from (mem_filter.mp hx).2,show B.card = 8 from (mem_filter.mp hy).2]
    have bound : (∑ i ∈ W \ (A ∪ B), d i) ≤ 48 := by
      have z : (∑ i ∈ W \ (A ∪ B), d i) ≤ ∑ _i ∈ W \ (A ∪ B), 8 :=
        sum_le_sum fun i hi => cap i (mem_sdiff.mp hi).1
      rw [sum_const,smul_eq_mul,size] at z
      exact z
    have part : (∑ i ∈ W \ (A ∪ B), d i) + (∑ i ∈ A ∪ B, d i) = ∑ i ∈ W, d i := sum_sdiff sub
    rw [sum_union disj] at part
    have l : 48 + 2 * (∑ i ∈ A, d i) < ∑ i ∈ W, d i := small x hx
    have r : 48 + 2 * (∑ i ∈ B, d i) < ∑ i ∈ W, d i := small y hy
    omega
  exact Or.inr ⟨independentLimit G W n 8 (by decide) (by decide) cap hard free,free⟩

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
    (let d := fun i => (W.filter (K.Adj i)).card
     let H := W.filter fun i => d i = 8
     (∃ v ∈ H, (∑ i ∈ W, d i) ≤ 48 + 2 * ∑ i ∈ W.filter (K.Adj v), d i) ∨
     (H.card ≤ 7 ∧ ∀ i ∈ H, ∀ j ∈ H, ¬ K.Adj i j)) →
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
    ((W.filter fun i => (W.filter (K.Adj i)).card = 9).card ≤ 8) →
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
    ((W.filter fun i => (W.filter (K.Adj i)).card = 10).card ≤ 8) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro a b c W n K tri inside maximal low excl mid cap mass pivots heavy
  by_cases ok : ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34
  · exact ok
  by_cases ten : ∃ v ∈ W, 10 ≤ (W.filter (K.Adj v)).card
  · apply c W n K tri inside maximal low excl ten cap mass pivots heavy
    apply independentLimit K W n 10 (by decide) (by decide) cap ok
    intro i hi j hj edge
    obtain ⟨iw,di⟩ := mem_filter.mp hi
    obtain ⟨jw,dj⟩ := mem_filter.mp hj
    have eq := (heavy i iw j jw edge (by omega)).1
    omega
  push Not at ten
  have cap9 (i : Fin 25) (hi : i ∈ W) : (W.filter (K.Adj i)).card ≤ 9 := by
    have := ten i hi
    omega
  by_cases nine : ∃ v ∈ W, 9 ≤ (W.filter (K.Adj v)).card
  · have limit (x : Fin 25) (hx : x ∈ W) (y : Fin 25) (hy : y ∈ W) (xy : K.Adj x y) :
        (W.filter (K.Adj x)).card + (W.filter (K.Adj y)).card ≤ 17 := by
      by_contra! big
      obtain ⟨_,_,two,_⟩ := heavy x hx y hy xy big
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) two)
      obtain ⟨hu,eq⟩ := mem_filter.mp hi
      have lt := ten i (mem_sdiff.mp hu).1
      omega
    apply b W n K tri inside maximal low excl nine cap9 mass pivots limit
    apply independentLimit K W n 9 (by decide) (by decide) cap9 ok
    intro i hi j hj edge
    obtain ⟨iw,di⟩ := mem_filter.mp hi
    obtain ⟨jw,dj⟩ := mem_filter.mp hj
    have := limit i iw j jw edge
    omega
  push Not at nine
  have cap8 (i : Fin 25) (hi : i ∈ W) : (W.filter (K.Adj i)).card ≤ 8 := by
    have := nine i hi
    omega
  refine a W n K tri inside maximal low excl mid cap8 mass pivots ?_ (eight K W n tri cap8 ok)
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
