import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Strengthen the large-union branch of the `4`-coloring case and split it by
edge density and largest color-class size. From `99 * n < 200 * (a 0 + d z)`
and `2 * (a 0 + d z) < n` we get `101 ≤ n`. Fractional cuts on pairs among the
three smaller color classes padded by the third give `n^2 * (n - a 0) < 50 * a 0 * (b 1 2 + b 1 3 + b 2 3)`,
which combines with the `C 0` pair cuts to prove `n^3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e`,
`11813 * n^2 < 100000 * e`, and `25000 * |R| < 13187 * n`. We also record the
complement cut on `V \ (C 0 ∪ N z)` and split on `25 * e < 3 * n^2` and `400 * a 0 < 103 * n`.
-/

open scoped BigOperators
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

private lemma triple_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hABle : 2 * (#A + #B) ≤ Fintype.card V)
    (hABCge : Fintype.card V < 2 * (#A + #B + #C))
    (hCpos : 0 < #C)
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    let n : ℚ := Fintype.card V
    let b (X Y : Finset V) : ℚ := ∑ x ∈ X, (#(Y.filter (G.Adj x)) : ℚ)
    n^2 * (#C : ℚ) < 50 * ((#C : ℚ) * b A B + (n / 2 - #A - #B) * (b A C + b B C)) := by
  intro n b
  have hCq : (0 : ℚ) < #C := by exact_mod_cast hCpos
  have h1 : (2 : ℚ) * (#A + #B) ≤ n := by dsimp [n]; exact_mod_cast hABle
  have h2 : n < 2 * ((#A : ℚ) + #B + #C) := by dsimp [n]; exact_mod_cast hABCge
  let t : ℚ := (n / 2 - #A - #B) / #C
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hCq.le
  have ht1 : t ≤ 1 := (div_le_one hCq).mpr (by linarith)
  have ht : t * #C = n / 2 - #A - #B := div_mul_cancel₀ _ hCq.ne'
  let w : V → ℚ := fun x => if x ∈ A ∨ x ∈ B then 1 else if x ∈ C then t else 0
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ A ∨ x ∈ B
    · simp [w, hx]
    · by_cases hxC : x ∈ C <;> simp [w, hx, hxC, ht0, ht1]
  have hsum : ∑ x, w x = n / 2 := by
    have hAB' : ∀ x, (if x ∈ A ∨ x ∈ B then (1 : ℚ) else 0) =
        (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) := by
      intro x
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
      · exact False.elim (disjoint_left.mp hAB hxA hxB)
      · simp [hxA, hxB]
      · simp [hxA, hxB]
      · simp [hxA, hxB]
    have hC' : ∀ x, w x = (if x ∈ A ∨ x ∈ B then (1 : ℚ) else 0) + (if x ∈ C then t else 0) := by
      intro x
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C
      · exact False.elim (disjoint_left.mp hAC hxA hxC)
      · simp [w, hxA, hxB, hxC]
      · exact False.elim (disjoint_left.mp hAC hxA hxC)
      · simp [w, hxA, hxB, hxC]
      · exact False.elim (disjoint_left.mp hBC hxB hxC)
      · simp [w, hxA, hxB, hxC]
      · simp [w, hxA, hxB, hxC]
      · simp [w, hxA, hxB, hxC]
    simp_rw [hC', hAB', sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hhalf : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    have hn2 : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ n := by
      dsimp [n]
      exact_mod_cast (show 2 * (Fintype.card V / 2) ≤ Fintype.card V by omega)
    linarith
  have hf := hfloor w hw hhalf
  let E (X Y : Finset V) : ℚ := ∑ x ∈ X, (#(Y.filter (G.Adj x)) : ℚ)
  have hEsym (X Y : Finset V) : E X Y = E Y X := by
    simp only [E, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp [G.adj_comm y x]
  have hEzero (X : Finset V) (hX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) : E X X = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [filter_eq_empty_iff.mpr (hX x hx), card_empty, Nat.cast_zero]
  have hrect (X Y : Finset V) (s r : ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ X then s else 0) * (if y ∈ Y then r else 0) else 0) = E X Y * (s * r) := by
    have hx_fn (x : V) : (∑ y : V, if G.Adj x y then
        (if x ∈ X then s else 0) * (if y ∈ Y then r else 0) else 0) =
        if x ∈ X then (#(Y.filter (G.Adj x)) : ℚ) * (s * r) else 0 := by
      by_cases hx : x ∈ X
      · simp only [hx, if_true]
        have hs : (∑ y : V, if y ∈ Y then (if G.Adj x y then s * r else 0) else 0) =
            ∑ y ∈ Y, if G.Adj x y then s * r else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter]
        simp only [Nat.cast_one, one_mul]
        rw [← hs]
        refine sum_congr rfl fun y _ => ?_
        by_cases hY : y ∈ Y <;> by_cases hxy : G.Adj x y <;> simp [hY, hxy]
      · simp [hx]
    simp_rw [hx_fn]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_mul]
  let f1 (x : V) : ℚ := if x ∈ A then 1 else 0
  let f2 (x : V) : ℚ := if x ∈ B then 1 else 0
  let f3 (x : V) : ℚ := if x ∈ C then t else 0
  have hw_eq (x : V) : w x = f1 x + f2 x + f3 x := by
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C
    · exact False.elim (disjoint_left.mp hAB hxA hxB)
    · exact False.elim (disjoint_left.mp hAB hxA hxB)
    · exact False.elim (disjoint_left.mp hAC hxA hxC)
    · simp [w, f1, f2, f3, hxA, hxB, hxC]
    · exact False.elim (disjoint_left.mp hBC hxB hxC)
    · simp [w, f1, f2, f3, hxA, hxB, hxC]
    · simp [w, f1, f2, f3, hxA, hxB, hxC]
    · simp [w, f1, f2, f3, hxA, hxB, hxC]
  have hquad : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      2 * (b A B + t * (b A C + b B C)) := by
    have hsplit (x y : V) : (if G.Adj x y then w x * w y else 0) =
        (if G.Adj x y then f1 x * f1 y else 0) + (if G.Adj x y then f1 x * f2 y else 0) +
        (if G.Adj x y then f1 x * f3 y else 0) + (if G.Adj x y then f2 x * f1 y else 0) +
        (if G.Adj x y then f2 x * f2 y else 0) + (if G.Adj x y then f2 x * f3 y else 0) +
        (if G.Adj x y then f3 x * f1 y else 0) + (if G.Adj x y then f3 x * f2 y else 0) +
        (if G.Adj x y then f3 x * f3 y else 0) := by
      by_cases hxy : G.Adj x y
      · simp only [hxy, if_true, hw_eq]; ring
      · simp [hxy]
    simp_rw [hsplit, sum_add_distrib]
    dsimp only [f1, f2, f3]
    rw [hrect A A 1 1, hrect A B 1 1, hrect A C 1 t, hrect B A 1 1, hrect B B 1 1,
      hrect B C 1 t, hrect C A t 1, hrect C B t 1, hrect C C t t,
      hEzero A hA, hEzero B hB, hEzero C hC, hEsym B A, hEsym C A, hEsym C B]
    change _ = 2 * (E A B + t * (E A C + E B C))
    ring
  rw [hquad] at hf
  have hf' := mul_lt_mul_of_pos_right hf hCq
  have hmul_eq : t * (b A C + b B C) * (#C : ℚ) = (n / 2 - #A - #B) * (b A C + b B C) := by
    calc
      t * (b A C + b B C) * (#C : ℚ) = (t * #C) * (b A C + b B C) := by ring
      _ = (n / 2 - #A - #B) * (b A C + b B C) := by rw [ht]
  change n^2 * #C < _ at hf'
  linarith only [hf', hmul_eq]

private lemma complement_induce_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hS : 2 * #S < Fintype.card V)
    (hfloor : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    Fintype.card V ^ 2 < 50 * (G.induce ((univ \ S : Finset V) : Set V)).edgeSet.ncard := by
  let T : Finset V := univ \ S
  let w : V → ℚ := fun x => if x ∈ T then 1 else 0
  have hw (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by by_cases hx : x ∈ T <;> simp [w, hx]
  have hTcard : Fintype.card V < 2 * #T := by
    have hs : #T = Fintype.card V - #S := by
      simp [T, card_sdiff, card_univ]
    omega
  have hmass : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    have hsum : ∑ x, w x = (#T : ℚ) := by
      simp [w]
    rw [hsum]
    exact_mod_cast (show Fintype.card V / 2 ≤ #T by omega)
  have hf := hfloor w hw hmass
  have hsum : (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) =
      2 * ((G.induce (T : Set V)).edgeSet.ncard : ℚ) := by
    have hrow (x : V) : (∑ y, if G.Adj x y then w x * w y else 0) =
        if x ∈ T then (#(T.filter (G.Adj x)) : ℚ) else 0 := by
      by_cases hx : x ∈ T
      · simp only [w, hx, if_true, mul_ite, mul_one, mul_zero]
        have hs : (∑ y, if y ∈ T then (if G.Adj x y then (1 : ℚ) else 0) else 0) =
            ∑ y ∈ T, if G.Adj x y then (1 : ℚ) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        calc
          (∑ y, if G.Adj x y then if y ∈ T then (1 : ℚ) else 0 else 0) =
              ∑ y, if y ∈ T then if G.Adj x y then (1 : ℚ) else 0 else 0 := by
            refine sum_congr rfl fun y _ => ?_
            by_cases hxy : G.Adj x y <;> by_cases hy : y ∈ T <;> simp [hxy, hy]
          _ = ∑ y ∈ T, if G.Adj x y then (1 : ℚ) else 0 := hs
          _ = (#(T.filter (G.Adj x)) : ℚ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      · simp [w, hx]
    simp_rw [hrow, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact_mod_cast (two_mul_induce_edgeSet_ncard G T).symm
  rw [hsum] at hf
  have hq : (Fintype.card V : ℚ)^2 < 50 * ((G.induce (T : Set V)).edgeSet.ncard : ℚ) := by
    linarith only [hf]
  exact_mod_cast hq

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 101 ≤ n → ¬ G.Colorable 3 →
  11813 * n^2 < 100000 * e → 25 * e < 3 * n^2 → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25000 * R.ncard < 13187 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  n < 4 * a 0 → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  n^2 * (n - a 0) < 50 * a 0 * (b 1 2 + b 1 3 + b 2 3) →
  n^3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e →
  125 * a 0 < 33 * n → (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  (∃ z ∈ C 0, 99 * n < 200 * (a 0 + d z) ∧
    let S := C 0 ∪ univ.filter (G.Adj z)
    187 * n^2 < 10000 * (G.induce (S : Set V)).edgeSet.ncard ∧
    n^2 < 50 * (G.induce ((univ \ S : Finset V) : Set V)).edgeSet.ncard) → False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 101 ≤ n → ¬ G.Colorable 3 → 3 * n^2 ≤ 25 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard ≤ 13 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  n ≤ 4 * a 0 → 400 * a 0 < 103 * n → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  n^2 * (n - a 0) < 50 * a 0 * (b 1 2 + b 1 3 + b 2 3) →
  n^3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e →
  (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  (∃ z ∈ C 0, 99 * n < 200 * (a 0 + d z) ∧
    let S := C 0 ∪ univ.filter (G.Adj z)
    187 * n^2 < 10000 * (G.induce (S : Set V)).edgeSet.ncard ∧
    n^2 < 50 * (G.induce ((univ \ S : Finset V) : Set V)).edgeSet.ncard) → False

def H3 : Prop :=
 ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (u v : V) (p : V → Fin 2 ⊕ Fin 3) (c : G.Coloring (Fin 4)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d := fun x => (N x).ncard; let R := Set.univ \ (N u ∪ N v)
  let r := (G.induce R).edgeSet.ncard
  let C := fun i => univ.filter (c · = i); let a := fun i => #(C i)
  let b := fun i j => ∑ x ∈ C i, #((C j).filter (G.Adj x))
  G.CliqueFree 3 → 101 ≤ n → ¬ G.Colorable 3 → 3 * n^2 ≤ 25 * e → 8 * e ≤ n^2 →
  2 * (∑ x, d x^2) ≤ n * e → 11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
  (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
  (∀ x, 1000 * d x < 312 * n) → (∃ x, 4 * d x ≤ n) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  G.Adj u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard ≤ 13 * n →
  n^2 < 50 * r → 1000 * r < 47 * n^2 → ¬ (G.induce R).Colorable 2 →
  (∀ x, (p x = .inl 0 ↔ G.Adj u x) ∧ (p x = .inl 1 ↔ G.Adj v x)) →
  (∀ x y, G.Adj x y → p x ≠ p y) →
  (∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ G.Adj x y) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → 4 * a 2 ≤ n →
  103 * n ≤ 400 * a 0 → 29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n^2 * a j < 25 * (n - 2 * a 0) * b 0 j) →
  n^2 * (n - a 0) < 50 * a 0 * (b 1 2 + b 1 3 + b 2 3) →
  n^3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e →
  125 * a 0 < 33 * n → (∀ z ∈ C 0, 2 * (a 0 + d z) < n) →
  (∃ z ∈ C 0, 99 * n < 200 * (a 0 + d z) ∧
    let S := C 0 ∪ univ.filter (G.Adj z)
    187 * n^2 < 10000 * (G.induce (S : Set V)).edgeSet.ncard ∧
    n^2 < 50 * (G.induce ((univ \ S : Finset V) : Set V)).edgeSet.ncard) → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro H1' H2' H3' V _ _ G _ u v p c n e N d R r C a b
    hTF hn hnot3 _he29 he8 hD hmom hI hdeg hmin hmax huv hduv h41 h4e
    hsumR hR2 _hR67 hER50 hER47 hRnb hpalette hp hfull hfloor
    h32 h21 h10 hmid h2 hquarter ha3 hpair h264 hcap hex
  obtain ⟨z, hz, hz99, hzedge⟩ := hex
  have hn101 : 101 ≤ n := by
    have hzc := hcap z hz
    omega
  have hcolor (i : Fin 4) : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y :=
    fun _ hx _ hy hxy => c.valid hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hCdis (i j : Fin 4) (hij : i ≠ j) : Disjoint (C i) (C j) :=
    disjoint_left.mpr fun _ hx hy => hij ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hfiber (f : V → ℕ) :
      (∑ x : V, f x) = ∑ i : Fin 4, ∑ x ∈ C i, f x :=
    (sum_fiberwise_of_maps_to (g := fun x => c x) (fun _ _ => mem_univ _) f).symm
  have hcard : a 0 + a 1 + a 2 + a 3 = n := by
    have h := hfiber (fun _ => 1)
    simpa [Fin.sum_univ_four, a, C, n] using h.symm
  have ha3pos : 0 < a 3 := by omega
  have ha2pos : 0 < a 2 := by omega
  have ha1pos : 0 < a 1 := by omega
  have ha0lt : 2 * a 0 < n := by omega
  have hbsym (i j : Fin 4) : b i j = b j i := by
    simp only [b, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    by_cases hxy : G.Adj x y
    · simp [hxy, hxy.symm]
    · simp [hxy, show ¬ G.Adj y x from fun h' => hxy h'.symm]
  have hbzero (i : Fin 4) : b i i = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [filter_eq_empty_iff.mpr (hcolor i x hx), card_empty]
  have hS3 : n^2 * (n - a 0) < 50 * a 0 * (b 1 2 + b 1 3 + b 2 3) := by
    have h123 := triple_cut G (C 1) (C 2) (C 3) (hcolor 1) (hcolor 2) (hcolor 3)
      (hCdis 1 2 (by decide)) (hCdis 1 3 (by decide)) (hCdis 2 3 (by decide))
      hmid (by change n < 2 * (a 1 + a 2 + a 3); omega) ha3pos hfloor
    have h132 := triple_cut G (C 1) (C 3) (C 2) (hcolor 1) (hcolor 3) (hcolor 2)
      (hCdis 1 3 (by decide)) (hCdis 1 2 (by decide)) (hCdis 3 2 (by decide))
      (by change 2 * (a 1 + a 3) ≤ n; omega) (by change n < 2 * (a 1 + a 3 + a 2); omega)
      ha2pos hfloor
    have h231 := triple_cut G (C 2) (C 3) (C 1) (hcolor 2) (hcolor 3) (hcolor 1)
      (hCdis 2 3 (by decide)) (hCdis 2 1 (by decide)) (hCdis 3 1 (by decide))
      (by change 2 * (a 2 + a 3) ≤ n; omega) (by change n < 2 * (a 2 + a 3 + a 1); omega)
      ha1pos hfloor
    dsimp only at h123 h132 h231
    have hb_cast (i j : Fin 4) :
        (∑ x ∈ C i, (#((C j).filter (G.Adj x)) : ℚ)) = (b i j : ℚ) := by
      simp [b]
    simp only [hb_cast] at h123 h132 h231
    have h123' : (n : ℚ)^2 * (a 3 : ℚ) < 50 * ((a 3 : ℚ) * (b 1 2 : ℚ) +
        ((n : ℚ) / 2 - a 1 - a 2) * ((b 1 3 : ℚ) + b 2 3)) := h123
    have h132' : (n : ℚ)^2 * (a 2 : ℚ) < 50 * ((a 2 : ℚ) * (b 1 3 : ℚ) +
        ((n : ℚ) / 2 - a 1 - a 3) * ((b 1 2 : ℚ) + b 3 2)) := h132
    have h231' : (n : ℚ)^2 * (a 1 : ℚ) < 50 * ((a 1 : ℚ) * (b 2 3 : ℚ) +
        ((n : ℚ) / 2 - a 2 - a 3) * ((b 2 1 : ℚ) + b 3 1)) := h231
    rw [show b 3 2 = b 2 3 from hbsym 3 2] at h132'
    rw [show b 2 1 = b 1 2 from hbsym 2 1, show b 3 1 = b 1 3 from hbsym 3 1] at h231'
    have hcardq : (a 0 : ℚ) + a 1 + a 2 + a 3 = n := by exact_mod_cast hcard
    have hsub : ((n - a 0 : ℕ) : ℚ) = (n : ℚ) - a 0 := Nat.cast_sub (by omega)
    have hid :
        ((a 3 : ℚ) * (b 1 2 : ℚ) + ((n : ℚ) / 2 - a 1 - a 2) * ((b 1 3 : ℚ) + b 2 3)) +
        ((a 2 : ℚ) * (b 1 3 : ℚ) + ((n : ℚ) / 2 - a 1 - a 3) * ((b 1 2 : ℚ) + b 2 3)) +
        ((a 1 : ℚ) * (b 2 3 : ℚ) + ((n : ℚ) / 2 - a 2 - a 3) * ((b 1 2 : ℚ) + b 1 3)) =
        (a 0 : ℚ) * ((b 1 2 : ℚ) + b 1 3 + b 2 3) := by
      have h1 : (n : ℚ) / 2 - a 1 - a 2 = a 0 + a 3 - n / 2 := by linarith
      have h2' : (n : ℚ) / 2 - a 1 - a 3 = a 0 + a 2 - n / 2 := by linarith
      have h3' : (n : ℚ) / 2 - a 2 - a 3 = a 0 + a 1 - n / 2 := by linarith
      rw [h1, h2', h3']
      linear_combination ((b 1 2 : ℚ) + b 1 3 + b 2 3) * hcardq
    have hlhs : (n : ℚ)^2 * (a 3 : ℚ) + (n : ℚ)^2 * (a 2 : ℚ) + (n : ℚ)^2 * (a 1 : ℚ) =
        (n : ℚ)^2 * ((n : ℚ) - a 0) := by
      rw [← hcardq]; ring
    have hq : (n : ℚ)^2 * ((n : ℚ) - a 0) < 50 * (a 0 : ℚ) * ((b 1 2 : ℚ) + b 1 3 + b 2 3) := by
      linarith only [h123', h132', h231', hid, hlhs]
    rw [← hsub] at hq
    exact_mod_cast hq
  have hbsum : b 0 1 + b 0 2 + b 0 3 + b 1 2 + b 1 3 + b 2 3 = e := by
    have hrow (x : V) : ∑ j : Fin 4, #((C j).filter (G.Adj x)) = d x := by
      change _ = (G.neighborSet x).ncard
      rw [ncard_neighborSet_eq_card_filter]
      simp only [card_eq_sum_ones, sum_filter]
      exact (hfiber (fun y => if G.Adj x y then 1 else 0)).symm
    have htot : ∑ i : Fin 4, ∑ j : Fin 4, b i j = 2 * e := by
      calc
        ∑ i : Fin 4, ∑ j : Fin 4, b i j =
            ∑ i : Fin 4, ∑ x ∈ C i, ∑ j : Fin 4, #((C j).filter (G.Adj x)) := by
          refine sum_congr rfl fun i _ => ?_
          dsimp only [b]
          exact sum_comm
        _ = ∑ i : Fin 4, ∑ x ∈ C i, d x :=
          sum_congr rfl fun i _ => sum_congr rfl fun x _ => hrow x
        _ = ∑ x : V, d x := (hfiber d).symm
        _ = 2 * e := (two_mul_edgeSet_ncard G).symm
    simp only [Fin.sum_univ_four, hbzero 0, hbzero 1, hbzero 2, hbzero 3,
      hbsym 1 0, hbsym 2 0, hbsym 3 0, hbsym 2 1, hbsym 3 1, hbsym 3 2] at htot
    omega
  have hprod : n^3 * (n - a 0) < 50 * a 0 * (n - 2 * a 0) * e := by
    have hb0 : n^2 * (n - a 0) < 25 * (n - 2 * a 0) * (b 0 1 + b 0 2 + b 0 3) := by
      have hp1 := hpair 1 (by decide)
      have hp2 := hpair 2 (by decide)
      have hp3 := hpair 3 (by decide)
      have hsub : n - a 0 = a 1 + a 2 + a 3 := by omega
      rw [hsub]
      nlinarith only [hp1, hp2, hp3]
    have ha0pos : 0 < a 0 := by omega
    have hdiffpos : 0 < n - 2 * a 0 := by omega
    have hm1 : 2 * a 0 * (n^2 * (n - a 0)) <
        2 * a 0 * (25 * (n - 2 * a 0) * (b 0 1 + b 0 2 + b 0 3)) :=
      Nat.mul_lt_mul_of_pos_left hb0 (by omega)
    have hm2 : (n - 2 * a 0) * (n^2 * (n - a 0)) <
        (n - 2 * a 0) * (50 * a 0 * (b 1 2 + b 1 3 + b 2 3)) :=
      Nat.mul_lt_mul_of_pos_left hS3 hdiffpos
    have hadd := Nat.add_lt_add hm1 hm2
    have hlhs : 2 * a 0 * (n^2 * (n - a 0)) + (n - 2 * a 0) * (n^2 * (n - a 0)) =
        n^3 * (n - a 0) := by
      have h1 : (2 * a 0 + (n - 2 * a 0)) = n := by omega
      calc
        _ = (2 * a 0 + (n - 2 * a 0)) * (n^2 * (n - a 0)) := by ring
        _ = n * (n^2 * (n - a 0)) := by rw [h1]
        _ = n^3 * (n - a 0) := by ring
    have hrhs : 2 * a 0 * (25 * (n - 2 * a 0) * (b 0 1 + b 0 2 + b 0 3)) +
        (n - 2 * a 0) * (50 * a 0 * (b 1 2 + b 1 3 + b 2 3)) =
        50 * a 0 * (n - 2 * a 0) * e := by
      rw [← hbsum]
      ring
    linarith only [hadd, hlhs, hrhs]
  have he11813 : 11813 * n^2 < 100000 * e := by
    let m : ℚ := n
    let x : ℚ := a 0
    let t : ℚ := 33 * m / 125 - x
    have hm : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < n by omega)
    have ht : 0 < t := by
      have hq : 125 * x < 33 * m := by dsimp [x, m]; exact_mod_cast h264
      dsimp [t]; linarith
    have hmx : 0 < m - x := by dsimp [t] at ht; linarith
    have hpoly : 100000 * m * (m - x) - 11813 * (50 * x * (m - 2 * x)) =
        178 * m^2 / 625 + 334618 * m * t / 5 + 1181300 * t^2 := by
      dsimp [t]; ring
    have hpos_poly : 0 ≤ 178 * m^2 / 625 + 334618 * m * t / 5 + 1181300 * t^2 := by positivity
    have hcapq : 11813 * (50 * x * (m - 2 * x)) ≤ 100000 * m * (m - x) := by linarith only [hpoly, hpos_poly]
    have hprodq : m^3 * (m - x) < 50 * x * (m - 2 * x) * e := by
      have hsub1 : ((n - a 0 : ℕ) : ℚ) = m - x := Nat.cast_sub (by omega)
      have hsub2 : ((n - 2 * a 0 : ℕ) : ℚ) = m - 2 * x := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      have hq := (show ((n^3 * (n - a 0) : ℕ) : ℚ) < ((50 * a 0 * (n - 2 * a 0) * e : ℕ) : ℚ)
        by exact_mod_cast hprod)
      push_cast at hq
      rw [hsub1, hsub2] at hq
      exact hq
    have he0 : (0 : ℚ) ≤ e := Nat.cast_nonneg _
    have hmul : 11813 * m^3 * (m - x) < 100000 * m * (m - x) * e := by
      have h1 := mul_le_mul_of_nonneg_right hcapq he0
      nlinarith only [h1, hprodq]
    have hm_mx : 0 < m * (m - x) := mul_pos hm hmx
    have hfin : 11813 * m^2 < 100000 * (e : ℚ) := by
      nlinarith only [hmul, hm_mx]
    dsimp [m] at hfin
    exact_mod_cast hfin
  have hR13187 : 25000 * R.ncard < 13187 * n := by
    have h1 : 4 * (11813 * n^2) < 4 * (100000 * e) := by omega
    have h2' : 400000 * e ≤ 100000 * n * (d u + d v) := by nlinarith only [h4e]
    have h3' : 47252 * n^2 < 100000 * n * (n - R.ncard) := by
      have hd_eq : d u + d v = n - R.ncard := by omega
      rw [← hd_eq]
      omega
    have h4' : 47252 * n < 100000 * (n - R.ncard) := by nlinarith only [h3', hn101]
    omega
  have hcomp : n^2 < 50 * (G.induce ((univ \ (C 0 ∪ univ.filter (G.Adj z)) : Finset V) : Set V)).edgeSet.ncard := by
    let B : Finset V := univ.filter (G.Adj z)
    have hdis : Disjoint (C 0) B := disjoint_left.mpr fun y hy hyB =>
      hcolor 0 z hz y hy (mem_filter.mp hyB).2
    have hB : #B = d z := (ncard_neighborSet_eq_card_filter G z).symm
    have hS : 2 * #(C 0 ∪ B) < n := by
      rw [card_union_of_disjoint hdis, hB]
      exact hcap z hz
    exact complement_induce_cut G (C 0 ∪ B) hS hfloor
  by_cases he3 : 25 * e < 3 * n^2
  · have hn4 : n < 4 * a 0 := by
      by_contra! hle
      have h4eq : n = 4 * a 0 := by omega
      have h1 : n^3 * (n - a 0) = 3 * a 0 * n^3 := by
        have : n - a 0 = 3 * a 0 := by omega
        rw [this]; ring
      have h2' : 50 * a 0 * (n - 2 * a 0) * e = 25 * a 0 * n * e := by
        have : n - 2 * a 0 = 2 * a 0 := by omega
        rw [this, h4eq]; ring
      rw [h1, h2'] at hprod
      have hpos : 0 < a 0 * n := by nlinarith only [hn101, h4eq]
      nlinarith only [hprod, he3, hpos]
    exact H1' V G u v p c hTF hn101 hnot3 he11813 he3 he8 hD hmom hI hdeg hmin hmax
      huv hduv h41 h4e hsumR hR2 hR13187 hER50 hER47 hRnb hpalette hp hfull hfloor
      h32 h21 h10 hmid h2 hn4 ha3 hpair hS3 hprod h264 hcap ⟨z, hz, hz99, hzedge, hcomp⟩
  · have he3' : 3 * n^2 ≤ 25 * e := by omega
    have hR13 : 25 * R.ncard ≤ 13 * n := by
      have h1 : 12 * n^2 ≤ 100 * e := by omega
      have h2' : 100 * e ≤ 25 * n * (d u + d v) := by nlinarith only [h4e]
      have h3' : 12 * n^2 ≤ 25 * n * (n - R.ncard) := by
        have hd_eq : d u + d v = n - R.ncard := by omega
        rw [← hd_eq]
        omega
      have h4' : 12 * n ≤ 25 * (n - R.ncard) := by nlinarith only [h3', hn101]
      omega
    by_cases ha103 : 400 * a 0 < 103 * n
    · exact H2' V G u v p c hTF hn101 hnot3 he3' he8 hD hmom hI hdeg hmin hmax
        huv hduv h41 h4e hsumR hR2 hR13 hER50 hER47 hRnb hpalette hp hfull hfloor
        h32 h21 h10 hmid h2 hquarter ha103 ha3 hpair hS3 hprod hcap ⟨z, hz, hz99, hzedge, hcomp⟩
    · have ha103' : 103 * n ≤ 400 * a 0 := by omega
      exact H3' V G u v p c hTF hn101 hnot3 he3' he8 hD hmom hI hdeg hmin hmax
        huv hduv h41 h4e hsumR hR2 hR13 hER50 hER47 hRnb hpalette hp hfull hfloor
        h32 h21 h10 hmid h2 ha103' ha3 hpair hS3 hprod h264 hcap ⟨z, hz, hz99, hzedge, hcomp⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
