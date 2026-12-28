import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the same nonedge and edge incidences in two orders. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro density S T
  let C (x : V) := univ.filter fun z => ¬ G.Adj x z
  let I (x : V) (f : Sym2 V) : ℕ := if f.toFinset ⊆ C x then 1 else 0
  let B (f : Sym2 V) (S : Finset V) := S.filter fun x => f.toFinset ⊆ C x
  let W (x y : V) := Set.univ \ (G.neighborSet x ∪ G.neighborSet y)
  let L (x y : V) := 2*(Fintype.card V-(G.neighborSet x ∪ G.neighborSet y).ncard)^2+1
  change (∑ x ∈ S, ∑ y ∈ T.filter (fun y => ¬ G.Adj x y), L x y) ≤
    25*(∑ f ∈ G.edgeFinset, ∑ x ∈ B f S, #((B f T).filter fun y => ¬ G.Adj x y))
  have count (x y : V) :
      (G.induce (W x y)).edgeSet.ncard = ∑ f ∈ G.edgeFinset, I x f * I y f := by
    have hW : (↑(C x ∩ C y) : Set V) = W x y := by
      ext z
      simp [C, W]
    rw [← hW, Set.ncard_eq_toFinset_card']
    change (G.induce (↑(C x ∩ C y) : Set V)).edgeFinset.card = _
    rw [← G.card_filter_edgeFinset_toFinset_subset, card_filter]
    apply sum_congr rfl
    intro f _
    by_cases hx : f.toFinset ⊆ C x <;> by_cases hy : f.toFinset ⊆ C y <;> simp [subset_inter_iff, I, hx, hy]
  have point (x y : V) (hxy : ¬ G.Adj x y) :
      L x y ≤ 25*(∑ f ∈ G.edgeFinset, I x f * I y f) := by
    have h := density x y hxy
    change 2*(Fintype.card V-(G.neighborSet x ∪ G.neighborSet y).ncard)^2 <
      25*(G.induce (W x y)).edgeSet.ncard at h
    rw [count] at h
    exact h
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ T.filter (fun y => ¬ G.Adj x y),
        25*(∑ f ∈ G.edgeFinset, I x f * I y f) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y hy => point x y (mem_filter.mp hy).2
    _ = _ := by
      simp only [← mul_sum, Finset.sum_filter]
      congr 1
      calc
        _ = ∑ x ∈ S, ∑ y ∈ T, ∑ f ∈ G.edgeFinset,
            if ¬ G.Adj x y then I x f * I y f else 0 := by
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro y _
          by_cases h : G.Adj x y <;> simp [h]
        _ = ∑ f ∈ G.edgeFinset, ∑ x ∈ S, ∑ y ∈ T,
            if ¬ G.Adj x y then I x f * I y f else 0 := by
          simp only [sum_comm (s := T) (t := G.edgeFinset),
            sum_comm (s := S) (t := G.edgeFinset)]
        _ = _ := by
          apply sum_congr rfl
          intro f _
          simp only [B, card_filter, Finset.sum_filter]
          apply sum_congr rfl
          intro x _
          split_ifs with hx
          · apply sum_congr rfl
            intro y _
            by_cases hy : f.toFinset ⊆ C y <;> by_cases hxy : G.Adj x y <;>
              simp [I, hx, hy, hxy]
          · simp [I, hx]
