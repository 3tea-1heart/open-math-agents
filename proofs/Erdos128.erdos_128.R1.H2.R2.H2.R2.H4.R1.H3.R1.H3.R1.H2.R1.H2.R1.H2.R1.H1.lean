import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Sum the common-neighbor counts by their middle vertex. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ m
  dsimp only
  intro pair cap x
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let d (v : V) := (G.neighborSet v).ncard
  let l := (n - 1) / 2
  let B := G.neighborFinset x
  let C := (univ : Finset V) \ B
  let P := ∑ y ∈ B, d y
  let b (y z : V) : ℕ := if G.Adj y z then 1 else 0
  let k (y : V) := (G.neighborSet x ∩ G.neighborSet y).ncard
  change 2*e+(n-d x)*d x≤l*(n-d x)+2*P ∧
    2*e+(n-d x)*d x+2*d x^2≤l*(n-d x)+2*m*d x
  have degree_eq (v : V) : d v = G.degree v := by
    rw [show d v = (G.neighborSet v).ncard from rfl, Set.ncard_eq_toFinset_card',
      Set.toFinset_card, G.card_neighborSet_eq_degree]
  have total : ∑ y, d y = 2*e := by
    simp_rw [degree_eq]
    rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset]
  have sizeB : B.card = d x := by rw [degree_eq, SimpleGraph.degree]
  have sizeC : C.card = n - d x := by
    rw [show C = univ \ B from rfl, card_sdiff, inter_univ, card_univ, sizeB]
  have split : (∑ y ∈ C, d y) + P = 2*e :=
    (sum_sdiff (subset_univ B)).trans total
  have k_eq (y : V) : k y = ∑ z ∈ B, b z y := by
    rw [show k y = (G.neighborSet x ∩ G.neighborSet y).ncard from rfl,
      Set.ncard_eq_toFinset_card']
    have h : (G.neighborSet x ∩ G.neighborSet y).toFinset = B.filter (fun z => G.Adj z y) := by
      ext z
      simp [B, G.adj_comm z y]
    rw [h, card_filter]
  have row (z : V) : ∑ y, b z y = d z := by
    rw [degree_eq, SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have count : ∑ y, k y = P := by
    simp only [k_eq, sum_comm (s := univ) (t := B), row, P]
  have countC : ∑ y ∈ C, k y ≤ P := by
    rw [← count]
    exact sum_le_sum_of_subset (subset_univ C)
  have pairBound (y : V) (hy : y ∈ C) : d x + d y ≤ l + k y := by
    have hy' : ¬ G.Adj x y := by simpa [C, B] using hy
    have h := pair x y hy'
    have hcard := Set.ncard_union_add_ncard_inter (G.neighborSet x) (G.neighborSet y)
    change (G.neighborSet x ∪ G.neighborSet y).ncard + k y = d x + d y at hcard
    change 2*(G.neighborSet x ∪ G.neighborSet y).ncard < n at h
    dsimp [l]
    omega
  have aggregate := sum_le_sum pairBound
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sizeC] at aggregate
  have lower : 2*e+(n-d x)*d x≤l*(n-d x)+2*P := by
    rw [mul_comm l]
    omega
  have upper : d x^2 + P ≤ m*d x := by
    have h := sum_le_sum (s := B) fun y hy => cap x y (by simpa [B] using hy)
    simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sizeB, pow_two,
      mul_comm _ m, P] using h
  refine ⟨lower, ?_⟩
  rw [mul_assoc 2 m]
  omega
