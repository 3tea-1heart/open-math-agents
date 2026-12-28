import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1

/-! Count edges and weighted cuts by their two endpoint colors. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ c
  dsimp only
  let B := c.colorClass
  let s (i : Fin 4) := (B i).ncard
  let F (i : Fin 4) := univ.filter fun x : V => c x = i
  let A (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, A x y
  let S (I : Finset (Fin 4)) := univ.filter fun x : V => c x ∈ I
  let R := B 2 ∪ B 3
  have hF (i : Fin 4) : #(F i) = s i := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, B, SimpleGraph.Coloring.colorClass]
  have fib {M : Type} [AddCommMonoid M] (I : Finset (Fin 4)) (f : V → M) :
      (∑ x ∈ S I, f x) = ∑ i ∈ I, ∑ x ∈ F i, f x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (s := S I) (t := I)
      (fun x hx => (mem_filter.mp hx).2) f]
    apply sum_congr rfl
    intro i hi
    congr 1
    ext x
    simp only [S, F, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hx => ⟨hx ▸ hi, hx⟩⟩
  have hall {M : Type} [AddCommMonoid M] (f : V → M) :
      (∑ x, f x) = ∑ i, ∑ x ∈ F i, f x := by
    simpa [S] using fib univ f
  have both {M : Type} [AddCommMonoid M] (I : Finset (Fin 4)) (f : V → V → M) :
      (∑ x ∈ S I, ∑ y ∈ S I, f x y) = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ F i, ∑ y ∈ F j, f x y := by
    rw [fib]
    apply sum_congr rfl
    intro i _
    simp_rw [fib I (fun y => f _ y)]
    exact sum_comm
  have row (x : V) (I : Finset (Fin 4)) :
      (∑ y ∈ S I, A x y) = (G.neighborSet x ∩ {y | c y ∈ I}).ncard := by
    have hset : (↑((S I).filter (G.Adj x)) : Set V) = G.neighborSet x ∩ {y | c y ∈ I} := by
      ext y
      simp [S, SimpleGraph.mem_neighborSet, and_comm]
    rw [← hset, Set.ncard_coe_finset, card_eq_sum_ones]
    exact (sum_filter (s := S I) (p := G.Adj x) (f := fun _ => (1 : ℕ))).symm
  have flip (i j : Fin 4) : p i j = p j i := by
    unfold p
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [A, G.adj_comm x y]
  have edges (I : Finset (Fin 4)) :
      (∑ x ∈ S I, ∑ y ∈ S I, A x y) = 2*(G.induce {x | c x ∈ I}).edgeSet.ncard := by
    classical
    let U : Set V := {x | c x ∈ I}
    have hS : (↑(S I) : Set V) = U := by ext x; simp [S, U]
    let K := G.induce (↑(S I) : Set V)
    change _ = 2*(G.induce U).edgeSet.ncard
    rw [← hS]
    change _ = 2*K.edgeSet.ncard
    rw [← K.coe_edgeFinset, Set.ncard_coe_finset, ← K.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_coe_sort (S I)]
    apply sum_congr rfl
    intro x _
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S I))]
    have he : (K.neighborFinset x).map (Function.Embedding.subtype (· ∈ S I)) =
        (S I).filter (G.Adj x) := by
      ext y
      simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
        Subtype.exists, mem_filter]
      exact ⟨fun ⟨_, hy, hxy, rfl⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ => ⟨y, hy, hxy, rfl⟩⟩
    rw [he, card_eq_sum_ones]
    exact (sum_filter (s := S I) (p := G.Adj x) (f := fun _ => (1 : ℕ))).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, hall, ?_⟩
  · change (∑ i, s i) = Fintype.card V
    simpa only [sum_const, Nat.nsmul_eq_mul, mul_one, card_univ, hF] using (hall fun _ => (1 : ℕ)).symm
  · intro i j
    refine ⟨flip i j, ?_⟩
    have h : (∑ x ∈ F i, ∑ y ∈ F j, A x y) ≤ ∑ x ∈ F i, ∑ y ∈ F j, (1 : ℕ) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => by dsimp only [A]; split <;> decide
    change p i j ≤ s i*s j
    simpa only [p, sum_const, Nat.nsmul_eq_mul, mul_one, hF] using h
  · intro i
    refine ⟨?_, ?_⟩
    · apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      intro y hy
      have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact if_neg fun he => c.valid he hxy
    · change (∑ j, ∑ x ∈ F i, ∑ y ∈ F j, A x y) = _
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      have h : (∑ y, A x y) = (G.neighborSet x).ncard := by
        simpa [S] using row x univ
      exact (hall (A x)).symm.trans h
  · intro I
    exact (both I A).symm.trans (edges I)
  · intro i
    have hSet : {y | c y ∈ ({2,3} : Finset (Fin 4))} = R := by
      ext y
      simp [R, B, SimpleGraph.Coloring.colorClass]
    have h (x : V) :
        (∑ y ∈ F 2, A x y) + (∑ y ∈ F 3, A x y) = (G.neighborSet x ∩ R).ncard := by
      have hh := (fib ({2,3} : Finset (Fin 4)) (A x)).symm.trans (row x {2,3})
      simpa only [sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
        sum_singleton, hSet] using hh
    change (∑ x ∈ F i, ∑ y ∈ F 2, A x y) + (∑ x ∈ F i, ∑ y ∈ F 3, A x y) = _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => h x
  · intro w
    constructor
    · rw [hall]
      apply sum_congr rfl
      intro i _
      change (∑ x ∈ F i, w (c x)) = (s i : ℚ)*w i
      calc
        _ = ∑ _x ∈ F i, w i := sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, hF]
    · let f (x y : V) : ℚ := if G.Adj x y then w (c x)*w (c y) else 0
      change (∑ x, ∑ y, f x y) = ∑ i, ∑ j, (p i j : ℚ)*w i*w j
      have h := both univ f
      simp [S] at h
      rw [h]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [p, Nat.cast_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      have hcX : c x = i := (mem_filter.mp hx).2
      have hcY : c y = j := (mem_filter.mp hy).2
      by_cases hadj : G.Adj x y <;> simp [f, A, hadj, hcX, hcY]
