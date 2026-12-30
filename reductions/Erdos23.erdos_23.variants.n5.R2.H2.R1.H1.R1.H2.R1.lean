import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R1.H2.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R1.H2
-- Credit: @Aranduil

/-!
# Eliminating an independent set in the order-22 cut problem

The reference value is the 22nd entry of OEIS A389646, from Brendan McKay's
extremal bipartization catalogue. This reduction uses no catalogue data.

Take a largest independent set A. The Ramsey bound gives at least six vertices.
If its complement B has at most eight vertices, Mantel's bound finishes the cut.
Otherwise encode the coloring by a subset of B. Each vertex of A can now choose
its color independently, so the sum of the cheaper row counts is exact.

In a counterexample every independent set cuts too few edges. Summing this
restriction for neighborhoods leaves at most 99 edges. The remaining searches
are grouped by the size of B, with at most 2^16 subsets for any fixed instance.
All edge costs in the file count both orientations.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

variable {W A : Finset (Fin 25)} {G : SimpleGraph (Fin 25)}

lemma neighborhood_independent (ht : G.CliqueFree 3) (v : Fin 25) :
    ∀ i ∈ W.filter (G.Adj v), ∀ j ∈ W.filter (G.Adj v), ¬ G.Adj i j := by
  intro i hi j hj hij
  exact G.isIndepSet_neighborSet_of_triangleFree ht v
    ((G.mem_neighborSet v i).mpr (mem_filter.mp hi).2)
    ((G.mem_neighborSet v j).mpr (mem_filter.mp hj).2) hij.ne hij

-- Delete a closed neighborhood. Each independent set left over can take the pivot.
lemma ramsey_bound (ht : G.CliqueFree 3) (k : ℕ)
    (bound : ∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) → U.card ≤ k) :
    2 * W.card ≤ k * (k + 3) := by
  induction k generalizing W with
  | zero =>
    by_cases h : W.Nonempty
    · obtain ⟨v,hv⟩ := h
      have := bound {v} (singleton_subset_iff.mpr hv) (by simp)
      simp at this
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ k ih =>
    by_cases h : W.Nonempty
    · obtain ⟨v,hv⟩ := h
      let N := W.filter (G.Adj v)
      have deg : N.card ≤ k + 1 := bound N (filter_subset _ _) (neighborhood_independent ht v)
      have vn : v ∉ N := by simp [N]
      have sub : insert v N ⊆ W := insert_subset hv (filter_subset _ _)
      have rest : 2 * (W \ insert v N).card ≤ k * (k + 3) := by
        apply ih
        intro U hu hU
        have dis (i) (hi : i ∈ U) : i ≠ v ∧ ¬ G.Adj v i := by
          obtain ⟨him, hn⟩ := mem_sdiff.mp (hu hi)
          simp [N, him] at hn
          exact hn
        have out : v ∉ U := fun hh => (dis v hh).1 rfl
        have hh := bound (insert v U)
          (insert_subset hv (hu.trans sdiff_subset)) (by
            intro i hi j hj
            rcases mem_insert.mp hi with rfl | hmi <;> rcases mem_insert.mp hj with rfl | hmj
            · simp
            · exact (dis _ hmj).2
            · exact fun h => (dis _ hmi).2 h.symm
            · exact hU _ hmi _ hmj)
        rw [card_insert_of_notMem out] at hh
        omega
      rw [card_sdiff_of_subset sub, card_insert_of_notMem vn] at rest
      nlinarith [show W.card ≤ W.card - (N.card + 1) + (N.card + 1) by omega]
    · simp [not_nonempty_iff_eq_empty.mp h]

-- Partition a symmetric ordered sum into the outside square and two rectangles.
lemma split_sum (sub : A ⊆ W) (f : Fin 25 → Fin 25 → ℕ)
    (sym : ∀ i j, f i j = f j i) (zero : ∀ i ∈ A, ∀ j ∈ A, f i j = 0) :
    (∑ i ∈ W, ∑ j ∈ W, f i j) =
    (∑ i ∈ W \ A, ∑ j ∈ W \ A, f i j) + 2 * ∑ i ∈ A, ∑ j ∈ W \ A, f i j := by
  have swap : (∑ i ∈ W \ A, ∑ j ∈ A, f i j) = ∑ j ∈ A, ∑ i ∈ W \ A, f j i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sym i j
  have eq (S : Finset (Fin 25)) :
      (∑ i ∈ S, ∑ j ∈ W, f i j) =
      (∑ i ∈ S, ∑ j ∈ W \ A, f i j) + ∑ i ∈ S, ∑ j ∈ A, f i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_sdiff sub).symm
  have z : (∑ i ∈ A, ∑ j ∈ A, f i j) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero (zero i hi)
  rw [← sum_sdiff sub (f := fun i => ∑ j ∈ W, f i j), eq, eq A, swap, z]
  omega

-- Each vertex of A is free to choose its cheaper color independently.
lemma optimal_extension (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (b : Fin 25 → Bool) :
    let B := W \ A
    let count (i : Fin 25) (t : Bool) :=
      ∑ j ∈ B, if G.Adj i j ∧ b j = t then 1 else (0 : ℕ)
    ∃ c : Fin 25 → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else (0 : ℕ)) =
      (∑ i ∈ B, ∑ j ∈ B, if G.Adj i j ∧ b i = b j then 1 else (0 : ℕ)) +
        2 * ∑ i ∈ A, min (count i false) (count i true) := by
  intro B count
  let c (i : Fin 25) : Bool := if i ∈ A then decide (count i true < count i false) else b i
  have outside (i) (hi : i ∈ B) : c i = b i := if_neg (mem_sdiff.mp hi).2
  let f (i j : Fin 25) : ℕ := if G.Adj i j ∧ c i = c j then 1 else 0
  have sym (i j) : f i j = f j i := by
    simp only [f, G.adj_comm i j, eq_comm]
  have z : ∀ i ∈ A, ∀ j ∈ A, f i j = 0 := by
    intro i hi j hj
    simp [f, ind i hi j hj]
  refine ⟨c, (split_sum sub f sym z).trans ?_⟩
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp only [f, outside i hi, outside j hj]
  · apply congrArg (2 * ·)
    refine sum_congr rfl fun i hi => ?_
    have h : (∑ j ∈ B, f i j) = count i (c i) := by
      unfold count
      refine sum_congr rfl fun j hj => ?_
      simp only [f, outside j hj, eq_comm]
    rw [h]
    by_cases hlt : count i true < count i false
    · rw [min_eq_right hlt.le, show c i = true by simp [c, hi, hlt]]
    · rw [min_eq_left (le_of_not_gt hlt), show c i = false by simp [c, hi, hlt]]

-- Adapted to ordered pairs on W and arbitrary independent sets.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R2.H2.R1.H1.R1.lean#L111-L194 (via LTS Wiki)
lemma independent_cut (sub : A ⊆ W) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) :
    let d (i : Fin 25) := (W.filter (G.Adj i)).card
    let c (i : Fin 25) := decide (i ∈ A)
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else (0 : ℕ)) +
      2 * (∑ i ∈ A, d i) = ∑ i ∈ W, d i := by
  intro d c
  let f (i j : Fin 25) : ℕ := if G.Adj i j then 1 else 0
  let g (i j : Fin 25) : ℕ := if G.Adj i j ∧ c i = c j then 1 else 0
  have fd (i) : d i = ∑ j ∈ W, f i j := by simp [d, f]
  have fa (i) (hi : i ∈ A) : (∑ j ∈ W \ A, f i j) = d i := by
    have hz : (∑ j ∈ A, f i j) = 0 := sum_eq_zero fun j hj => by simp [f, ind i hi j hj]
    rw [fd, ← sum_sdiff sub (f := f i), hz, add_zero]
  have outside : (∑ i ∈ W \ A, ∑ j ∈ W \ A, g i j) =
      ∑ i ∈ W \ A, ∑ j ∈ W \ A, f i j := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [g, f, c, (mem_sdiff.mp hi).2, (mem_sdiff.mp hj).2]
  have cross : (∑ i ∈ A, ∑ j ∈ W \ A, g i j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    simp [g, c, hi, (mem_sdiff.mp hj).2]
  have sf := split_sum sub f (fun i j => by simp only [f, G.adj_comm i j])
    (fun i hi j hj => by simp [f, ind i hi j hj])
  have sg := split_sum sub g (fun i j => by simp only [g, G.adj_comm i j, eq_comm])
    (fun i hi j hj => by simp [g, ind i hi j hj])
  rw [cross, outside, mul_zero, add_zero] at sg
  rw [sum_congr rfl fa] at sf
  exact (congrArg (· + 2 * ∑ i ∈ A, d i) sg).trans (sf.symm.trans (sum_congr rfl fun i _ => (fd i).symm))

-- Count each degree d exactly d times by summing over the pivot.
lemma square_budget (G : SimpleGraph (Fin 25)) (m : ℕ)
    (h : ∀ v ∈ W, m + 2 * (∑ i ∈ W.filter (G.Adj v), (W.filter (G.Adj i)).card) ≤
      ∑ i ∈ W, (W.filter (G.Adj i)).card) :
    let d (i : Fin 25) := (W.filter (G.Adj i)).card
    W.card * m + 2 * (∑ i ∈ W, d i * d i) ≤ W.card * (∑ i ∈ W, d i) := by
  intro d
  have squares : (∑ v ∈ W, ∑ i ∈ W.filter (G.Adj v), d i) = ∑ i ∈ W, d i * d i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [show ∀ v, G.Adj v i ↔ G.Adj i v from fun v => G.adj_comm v i]
    rw [← sum_filter, sum_const, smul_eq_mul]
  have upper : (∑ v ∈ W, (m + 2 * (∑ i ∈ W.filter (G.Adj v), d i))) ≤
      ∑ _v ∈ W, ∑ i ∈ W, d i := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, squares, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at upper
  exact upper

-- If no neighborhood cut works, the degree sum is at most 199.
lemma degree_bound (size : W.card = 22) (G : SimpleGraph (Fin 25))
    (h : ∀ v ∈ W, 35 + 2 * (∑ i ∈ W.filter (G.Adj v), (W.filter (G.Adj i)).card) ≤
      ∑ i ∈ W, (W.filter (G.Adj i)).card) :
    (∑ i ∈ W, (W.filter (G.Adj i)).card) ≤ 199 := by
  let d (i : Fin 25) := (W.filter (G.Adj i)).card
  have upper : W.card * 35 + 2 * (∑ i ∈ W, d i * d i) ≤ W.card * (∑ i ∈ W, d i) :=
    square_budget G 35 h
  rw [size] at upper
  have lower : (∑ i ∈ W, 18 * d i) ≤ ∑ i ∈ W, (d i * d i + 81) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg ((d i : ℤ) - 9)]
  rw [← mul_sum, sum_add_distrib, sum_const, size, smul_eq_mul] at lower
  change (∑ i ∈ W, d i) ≤ 199
  omega

-- Mantel's inequality at the other end of the search range.
lemma small_remainder (ht : G.CliqueFree 3) (size : W.card ≤ 8) :
    (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j then 1 else (0 : ℕ)) ≤ 32 := by
  let d (i : Fin 25) := (W.filter (G.Adj i)).card
  have upper : W.card * 0 + 2 * (∑ i ∈ W, d i * d i) ≤ W.card * (∑ i ∈ W, d i) := by
    refine square_budget G 0 ?_
    intro v _
    have cut := independent_cut (W := W) (filter_subset (G.Adj v) W)
      (neighborhood_independent ht v)
    dsimp only at cut
    omega
  have rhs := Nat.mul_le_mul_right (∑ i ∈ W, d i) size
  have lower : (∑ i ∈ W, 8 * d i) ≤ ∑ i ∈ W, (d i * d i + 16) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg ((d i : ℤ) - 4)]
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at lower
  have total : (∑ i ∈ W, d i) ≤ 32 := by omega
  simpa [d] using total

def H1 : Prop :=
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ G : SimpleGraph (Fin 25),
    G.CliqueFree 3 → (∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ K : SimpleGraph (Fin 25), G ≤ K → K.CliqueFree 3 →
      (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) → K = G) →
    let d (i : Fin 25) := (W.filter (G.Adj i)).card
    let D := ∑ i ∈ W, d i
    (∀ i ∈ W, 4 ≤ d i) → D ≤ 199 →
    ∀ A ⊆ W, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
    (∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) →
      U.card ≤ A.card ∧ 35 + 2 * (∑ i ∈ U, d i) ≤ D) →
    let B := W \ A
    9 ≤ B.card → B.card ≤ 12 →
    ∃ S ∈ B.powerset,
      let b (i : Fin 25) := decide (i ∈ S)
      let count (i : Fin 25) (t : Bool) :=
        ∑ j ∈ B, if G.Adj i j ∧ b j = t then 1 else (0 : ℕ)
      (∑ i ∈ B, ∑ j ∈ B, if G.Adj i j ∧ b i = b j then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min (count i false) (count i true)) ≤ 34

def H2 : Prop :=
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ G : SimpleGraph (Fin 25),
    G.CliqueFree 3 → (∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ K : SimpleGraph (Fin 25), G ≤ K → K.CliqueFree 3 →
      (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) → K = G) →
    let d (i : Fin 25) := (W.filter (G.Adj i)).card
    let D := ∑ i ∈ W, d i
    (∀ i ∈ W, 4 ≤ d i) → D ≤ 199 →
    ∀ A ⊆ W, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
    (∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) →
      U.card ≤ A.card ∧ 35 + 2 * (∑ i ∈ U, d i) ≤ D) →
    let B := W \ A
    13 ≤ B.card → B.card ≤ 14 →
    ∃ S ∈ B.powerset,
      let b (i : Fin 25) := decide (i ∈ S)
      let count (i : Fin 25) (t : Bool) :=
        ∑ j ∈ B, if G.Adj i j ∧ b j = t then 1 else (0 : ℕ)
      (∑ i ∈ B, ∑ j ∈ B, if G.Adj i j ∧ b i = b j then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min (count i false) (count i true)) ≤ 34

def H3 : Prop :=
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ G : SimpleGraph (Fin 25),
    G.CliqueFree 3 → (∀ i j, G.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ K : SimpleGraph (Fin 25), G ≤ K → K.CliqueFree 3 →
      (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) → K = G) →
    let d (i : Fin 25) := (W.filter (G.Adj i)).card
    let D := ∑ i ∈ W, d i
    (∀ i ∈ W, 4 ≤ d i) → D ≤ 199 →
    ∀ A ⊆ W, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
    (∀ U ⊆ W, (∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) →
      U.card ≤ A.card ∧ 35 + 2 * (∑ i ∈ U, d i) ≤ D) →
    let B := W \ A
    15 ≤ B.card → B.card ≤ 16 →
    ∃ S ∈ B.powerset,
      let b (i : Fin 25) := decide (i ∈ S)
      let count (i : Fin 25) (t : Bool) :=
        ∑ j ∈ B, if G.Adj i j ∧ b j = t then 1 else (0 : ℕ)
      (∑ i ∈ B, ∑ j ∈ B, if G.Adj i j ∧ b i = b j then 1 else (0 : ℕ)) +
        2 * (∑ i ∈ A, min (count i false) (count i true)) ≤ 34

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1.H2 := by
  intro small middle large W size G ht support maximal mindeg
  by_contra bad
  let d (i : Fin 25) := (W.filter (G.Adj i)).card
  let D := ∑ i ∈ W, d i
  have loss (c : Fin 25 → Bool) :
      35 ≤ (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then 1 else (0 : ℕ)) :=
    Nat.lt_of_not_ge fun h => bad ⟨c, h⟩
  let free (U : Finset (Fin 25)) := ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j
  have weight (U) (sub : U ⊆ W) (hu : free U) :
      35 + 2 * (∑ i ∈ U, d i) ≤ D := by
    exact (Nat.add_le_add_right (loss (fun i => decide (i ∈ U))) _).trans_eq
      (independent_cut sub hu)
  have cap : D ≤ 199 :=
    degree_bound size G fun v _ => weight _ (filter_subset _ _) (neighborhood_independent ht v)
  have seed : (W.powerset.filter free).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset W), by simp [free]⟩⟩
  obtain ⟨A, hA, best⟩ := exists_max_image _ Finset.card seed
  obtain ⟨mem, ind⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp mem
  have biggest (U) (su : U ⊆ W) (hu : free U) : U.card ≤ A.card :=
    best U (mem_filter.mpr ⟨mem_powerset.mpr su, hu⟩)
  have constraints (U) (su : U ⊆ W) (hu : free U) :
      U.card ≤ A.card ∧ 35 + 2 * (∑ i ∈ U, d i) ≤ D :=
    ⟨biggest U su hu, weight U su hu⟩
  have six : 6 ≤ A.card := by
    by_contra! h
    have r := ramsey_bound (W := W) ht 5 fun U su hu =>
      (biggest U su hu).trans (by omega)
    omega
  let B := W \ A
  have upper : B.card ≤ 16 := by
    rw [show B = W \ A from rfl, card_sdiff_of_subset sub, size]
    omega
  have lower : 9 ≤ B.card := by
    by_contra! h
    have few := small_remainder (W := B) ht (by omega)
    obtain ⟨c, hc⟩ := optimal_extension (G := G) sub ind (fun _ => false)
    have tooMany := loss c
    rw [hc] at tooMany
    simp only [Bool.false_eq_true, and_false, if_false, sum_const_zero, Nat.min_zero,
      mul_zero, add_zero, and_true] at tooMany
    exact (by omega : ¬ (35 ≤ 32)) (tooMany.trans few)
  have residual :
      ∃ S ∈ B.powerset,
        let b (i : Fin 25) := decide (i ∈ S)
        let count (i : Fin 25) (t : Bool) :=
          ∑ j ∈ B, if G.Adj i j ∧ b j = t then 1 else (0 : ℕ)
        (∑ i ∈ B, ∑ j ∈ B, if G.Adj i j ∧ b i = b j then 1 else (0 : ℕ)) +
          2 * (∑ i ∈ A, min (count i false) (count i true)) ≤ 34 := by
    by_cases h : B.card ≤ 12
    · exact small W size G ht support maximal mindeg cap A sub ind constraints lower h
    by_cases k : B.card ≤ 14
    · exact middle W size G ht support maximal mindeg cap A sub ind constraints
        (show 13 ≤ B.card by omega) k
    exact large W size G ht support maximal mindeg cap A sub ind constraints
      (show 15 ≤ B.card by omega) upper
  obtain ⟨S, _, hS⟩ := residual
  obtain ⟨c, hc⟩ := optimal_extension (G := G) sub ind (fun i => decide (i ∈ S))
  exact bad ⟨c, hc.trans_le hS⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R1_H2_R1
