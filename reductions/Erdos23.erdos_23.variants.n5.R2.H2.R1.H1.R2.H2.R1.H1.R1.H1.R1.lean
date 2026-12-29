import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1
-- Credit: @Digital-ZEL
/-!
# A degree cut for the exact 28-edge boundary

At a degree-seven vertex the sum of the degrees of its neighbors
counts all edges removed with its closed neighborhood, by triangle
freeness. The test here includes equality at 28 remaining edges.
If every degree-seven vertex leaves at least 28, then each sees at
least half the total deficit from degree seven. Charge that deficit
to its other endpoint. Coloring by degree leaves at most twelve
ordinary edges when there are nine or more high vertices and some
low vertex. With exactly eight high vertices the loss is at most
fourteen. The remaining nonregular case has at most seven high
vertices and they form an independent set. The regular case is
explicitly separate. In that case a nine-set with at most one
internal edge gives a cut with loss at most sixteen. There are
four open hypotheses.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 7000000 in
lemma scalar (h l D P R C Z : ℕ) (size : l+h=22) (many : 9 ≤ h)
    (someLow : 0 < l) (floor : l ≤ D) (lower : h*D ≤ 2*P) (cap : P ≤ 6*D)
    (upper : P+R ≤ 4*D+l*2) (lowvol : R+C+D=l*7) (part : Z+2*C+D=154) :
    Z ≤ 24 := by
  have small : h ≤ 12 := by
    by_contra! bad
    have a := Nat.mul_le_mul_right D bad
    omega
  interval_cases h <;> omega

set_option maxHeartbeats 7000000 in
lemma point (k r q : ℕ) (split : r + k = q) (low : q ≤ 6) :
    k * (7-q) + r ≤ 4 * (7-q) + 2 := by
  interval_cases q <;> simp <;> omega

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

/- At least nine but fewer than 22 degree-seven vertices, with all their
neighbor-degree sums below the indicated threshold, give a cut with loss
at most twelve ordinary edges. No triangle-free assumption is needed. -/
set_option maxHeartbeats 7000000 in
lemma byDegree (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (many : 9 ≤ (W.filter fun i => (W.filter (G.Adj i)).card = 7).card)
    (irreg : (W.filter fun i => (W.filter (G.Adj i)).card = 7).card < 22) :
    let c : (Fin 25) → Bool := fun i => decide (i ∈ W.filter fun j => (W.filter (G.Adj j)).card = 7)
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 24 := by
  intro c
  let q (i : (Fin 25)) := (W.filter (G.Adj i)).card
  let H := W.filter (fun i => q i = 7)
  let L := W \ H
  let f (i : (Fin 25)) := 7-q i
  let k (i : (Fin 25)) := (H.filter (G.Adj i)).card
  let r (i : (Fin 25)) := (L.filter (G.Adj i)).card
  let D := ∑ i ∈ L, f i
  let P := ∑ i ∈ L, k i * f i
  have sub : H ⊆ W := filter_subset _ _
  have sizes : L.card + H.card = 22 := (card_sdiff_add_card_eq_card sub).trans size
  have full (i : (Fin 25)) (hi : i ∈ H) : q i = 7 := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    obtain ⟨hw,h⟩ := mem_sdiff.mp hi
    have ne : q i ≠ 7 := fun h' => h (mem_filter.mpr ⟨hw,h'⟩)
    have ub : q i ≤ 7 := cap i hw
    omega
  have deg (i : (Fin 25)) : r i + k i = q i := by
    simp only [r,k,q,L,card_filter]
    exact sum_sdiff sub
  have floor : L.card ≤ D := by
    have t := sum_le_sum (s := L) fun i hi => show 1 ≤ f i by
      have := low i hi
      unfold f
      omega
    simpa only [sum_const,smul_eq_mul,mul_one] using t
  have ids (U : Finset (Fin 25)) (us : U ⊆ W) :
      (∑ i ∈ U, q i) + (∑ i ∈ U, f i) = U.card*7 := by
    rw [← sum_add_distrib]
    have t := sum_congr (show U = U from rfl) fun i hi =>
      show q i + f i = 7 from Nat.add_sub_of_le (cap i (us hi))
    rw [t,sum_const,smul_eq_mul]
  have whole : (∑ i ∈ W, q i) + D = 154 := by
    have a := ids W (Subset.rfl)
    have b : ∑ i ∈ H, f i = 0 := sum_eq_zero fun i hi => by simp [f,full i hi]
    have z : D = ∑ i ∈ W, f i := by
      have t := sum_sdiff sub (f := f)
      rw [b,add_zero] at t
      exact t
    rw [z,a,size]
  have charge (i : (Fin 25)) (hi : i ∈ H) :
      D ≤ 2 * ∑ j ∈ W.filter (G.Adj i), f j := by
    have a := ids (W.filter (G.Adj i)) (filter_subset _ _)
    have b := score i (sub hi) (full i hi)
    change 56 + 2 * (∑ j ∈ W.filter (G.Adj i), q j) ≤ ∑ j ∈ W, q j at b
    rw [show (W.filter (G.Adj i)).card = 7 from full i hi] at a
    omega
  have exchange : (∑ i ∈ H, ∑ j ∈ W.filter (G.Adj i), f j) = P := by
    have z : ∑ j ∈ H, k j * f j = 0 := sum_eq_zero fun j hj => by simp [f,full j hj]
    have eq : P = ∑ j ∈ W, k j * f j := by
      have t := sum_sdiff sub (f := fun j => k j * f j)
      rw [z,add_zero] at t
      exact t
    rw [eq]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j, ← sum_filter, sum_const, smul_eq_mul]
    rfl
  have lower := sum_le_sum charge
  rw [sum_const,smul_eq_mul,← mul_sum,exchange] at lower
  have upper : P ≤ 6 * D := by
    unfold D
    rw [mul_sum]
    refine sum_le_sum fun i hi => Nat.mul_le_mul_right (f i) ?_
    have := low i hi
    have := deg i
    omega
  have pay := sum_le_sum (s := L) fun i hi => point (k i) (r i) (q i) (deg i) (low i hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at pay
  have rest : (∑ i ∈ L, r i) + (∑ i ∈ L, k i) + D = L.card * 7 := by
    rw [← sum_add_distrib,sum_congr (show L = L from rfl) (fun i _ => deg i)]
    exact ids L sdiff_subset
  have done := cut G W H sub
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
    2 * (∑ i ∈ L, k i) = ∑ i ∈ W, q i at done
  change H.card < 22 at irreg
  exact scalar H.card L.card D P (∑ i ∈ L, r i) (∑ i ∈ L, k i) _ sizes many
    (by omega) floor lower upper pay rest ((congrArg (· + D) done).trans whole)



set_option maxHeartbeats 7000000 in
lemma narrow (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (irreg : (W.filter fun i => (W.filter (G.Adj i)).card = 7).card < 22) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    let c : (Fin 25) → Bool := fun i => decide (i ∈ H)
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 28 ∨
    (H.card ≤ 7 ∧ (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)) := by
  intro H c
  by_cases many : 9 ≤ H.card
  · left
    exact (byDegree G W size cap score many irreg).trans (by decide)
  let q (i : (Fin 25)) := (W.filter (G.Adj i)).card
  have sub : H ⊆ W := filter_subset _ _
  have seven (i : (Fin 25)) (hi : i ∈ H) : q i = 7 := (mem_filter.mp hi).2
  have free (x : (Fin 25)) (hx : x ∈ H) (y : (Fin 25)) (hy : y ∈ H) (edge : G.Adj x y) : False := by
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let R := W \ (A ∪ B)
    have disj : Disjoint A B := disjoint_left.mpr fun i ha hb => tri _
      (is3Clique_triple_iff.mpr ⟨edge,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
    have us : A ∪ B ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
    have rs : R.card = 8 := by
      unfold R
      rw [card_sdiff_of_subset us,card_union_of_disjoint disj,size,
        show A.card = 7 from seven x hx,show B.card = 7 from seven y hy]
    have high : R ⊆ H := by
      intro i hi
      have iw := (mem_sdiff.mp hi).1
      refine mem_filter.mpr ⟨iw,?_⟩
      by_contra ne
      have strict : (∑ j ∈ R, q j) < ∑ _j ∈ R, 7 := by
        apply sum_lt_sum
        · exact fun j hj => cap j (mem_sdiff.mp hj).1
        · exact ⟨i,hi,lt_of_le_of_ne (cap i iw) ne⟩
      rw [sum_const,smul_eq_mul,rs] at strict
      have eq : (∑ j ∈ R, q j) + (∑ j ∈ A ∪ B, q j) = ∑ j ∈ W, q j := sum_sdiff us
      rw [sum_union disj] at eq
      have a : 56 + 2 * (∑ j ∈ A, q j) ≤ ∑ j ∈ W, q j := score x (sub hx) (seven x hx)
      have b : 56 + 2 * (∑ j ∈ B, q j) ≤ ∑ j ∈ W, q j := score y (sub hy) (seven y hy)
      omega
    have out : x ∉ R := fun h => (mem_sdiff.mp h).2
      (mem_union_right A (mem_filter.mpr ⟨sub hx,edge.symm⟩))
    have bound := card_le_card (insert_subset hx high)
    rw [card_insert_of_notMem out,rs] at bound
    omega
  by_cases small : H.card ≤ 7
  · exact Or.inr ⟨small,free⟩
  left
  have hs : H.card = 8 := by omega
  let L := W \ H
  have ls : L.card = 14 := by rw [show L = W \ H from rfl,card_sdiff_of_subset sub,size,hs]
  have low (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    obtain ⟨hw,h⟩ := mem_sdiff.mp hi
    have ne : q i ≠ 7 := fun h' => h (mem_filter.mpr ⟨hw,h'⟩)
    have ub : q i ≤ 7 := cap i hw
    omega
  have total : (∑ i ∈ W, q i) ≤ 140 := by
    have ub := sum_le_sum low
    rw [sum_const,smul_eq_mul,ls] at ub
    have h : (∑ i ∈ H, q i) = ∑ _i ∈ H, 7 := sum_congr rfl seven
    rw [sum_const,smul_eq_mul,hs] at h
    have z : (∑ i ∈ L, q i) + (∑ i ∈ H, q i) = ∑ i ∈ W, q i := sum_sdiff sub
    rw [h] at z
    omega
  have cross : (∑ i ∈ L, (H.filter (G.Adj i)).card) = 56 := by
    have ex : (∑ i ∈ L, (H.filter (G.Adj i)).card) = ∑ i ∈ H, (L.filter (G.Adj i)).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]
    have each (i : (Fin 25)) (hi : i ∈ H) : (L.filter (G.Adj i)).card = 7 := by
      have e : L.filter (G.Adj i) = W.filter (G.Adj i) := by
        ext j
        simp only [L,mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hj => free i hi j hj h.2⟩,h.2⟩⟩
      rw [e]
      exact seven i hi
    rw [ex,sum_congr (show H = H from rfl) each,sum_const,smul_eq_mul,hs]
  have eq := cut G W H sub
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2 * (∑ i ∈ L, (H.filter (G.Adj i)).card) = ∑ i ∈ W, q i at eq
  omega

set_option maxHeartbeats 4000000 in
lemma regularNine (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (n : W.card = 22)
    (reg : (W.filter fun i => (W.filter (G.Adj i)).card = 7).card = 22)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34)
    (S : Finset (Fin 25)) (sub : S ⊆ W) (sz : S.card = 9) :
    4 ≤ ∑ i ∈ S, (S.filter (G.Adj i)).card := by
  let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
  have eq : H = W := eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq (n.trans reg.symm))
  have full (i : (Fin 25)) (hi : i ∈ W) : (W.filter (G.Adj i)).card = 7 :=
    (mem_filter.mp (show i ∈ H from by rw [eq]; exact hi)).2
  have mass : (∑ i ∈ W, (W.filter (G.Adj i)).card) = 154 := by
    rw [sum_congr (show W = W from rfl) full,sum_const,smul_eq_mul,n]
  have target : (∑ i ∈ S, (W.filter (G.Adj i)).card) = 63 := by
    rw [sum_congr (show S = S from rfl) (fun i hi => full i (sub hi)),sum_const,smul_eq_mul,sz]
  have cross : (∑ i ∈ W \ S, (S.filter (G.Adj i)).card) + (∑ i ∈ S, (S.filter (G.Adj i)).card) = 63 := by
    rw [sum_sdiff sub,← target]
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]
  let c (i : (Fin 25)) := decide (i ∈ S)
  let z := ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0
  have bad : 34 < z := Nat.lt_of_not_ge fun h => hard ⟨c,h⟩
  have p : z + 2 * (∑ i ∈ W \ S, (S.filter (G.Adj i)).card) = 154 :=
    (cut G W S sub).trans mass
  omega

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
       (∑ i ∈ W, (W.filter (K.Adj i)).card) <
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
       56 + 2 * (∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card) ≤
         ∑ i ∈ W, (W.filter (K.Adj i)).card) →
    (let H := W.filter fun i => (W.filter (K.Adj i)).card = 7
     H.card ≤ 7 ∧ ∀ x ∈ H, ∀ y ∈ H, ¬ K.Adj x y) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

def H4 : Prop :=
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
    ((W.filter fun i => (W.filter (K.Adj i)).card = 7).card = 22) →
    (∀ S ⊆ W, S.card = 9 → 4 ≤ ∑ i ∈ S, (S.filter (K.Adj i)).card) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro six small sparse regular W n K tri inside maximal low excl mid cap mass pivots
  by_cases high : ∃ v ∈ W, 7 ≤ (W.filter (K.Adj v)).card
  · by_cases hit : ∃ v ∈ W, (W.filter (K.Adj v)).card = 7 ∧
       (∑ i ∈ W, (W.filter (K.Adj i)).card) <
         56 + 2 * ∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card
    · exact small W n K tri inside maximal low excl high cap mass pivots hit
    push Not at hit
    let H := W.filter fun i => (W.filter (K.Adj i)).card = 7
    by_cases irreg : H.card < 22
    · rcases narrow K W n tri cap hit irreg with ok|thin
      · exact ⟨fun i => decide (i ∈ H),ok.trans (by decide)⟩
      exact sparse W n K tri inside maximal low excl high cap mass pivots hit thin
    have b : H.card ≤ W.card := card_le_card (filter_subset _ _)
    have reg : H.card = 22 := by omega
    by_cases easy : ∃ c : (Fin 25) → Bool,
        (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34
    · exact easy
    exact regular W n K tri inside maximal low excl high cap mass pivots reg
      (regularNine K W n reg easy)
  · push Not at high
    exact six W n K tri inside maximal low excl mid (fun i hi => by have := high i hi; omega)
      mass pivots
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
