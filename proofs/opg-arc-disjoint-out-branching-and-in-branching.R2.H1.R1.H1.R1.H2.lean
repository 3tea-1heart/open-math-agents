import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1

-- Credit: @derek1403
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385962

open Finset

theorem OMA.solution : OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1.H2 := by
  intro I A _ _ L q w hq hrow hcol s
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = ∑ _i ∈ s, q := by simp
    _ ≤ ∑ i ∈ s, ∑ p ∈ s.biUnion L, w i p := sum_le_sum fun i hi =>
      (hrow i).trans (sum_le_sum_of_subset (subset_biUnion_of_mem L hi))
    _ = ∑ p ∈ s.biUnion L, ∑ i ∈ s, w i p := sum_comm
    _ ≤ ∑ _p ∈ s.biUnion L, q := sum_le_sum fun p _ =>
      (sum_le_sum_of_subset (f := fun i => w i p) (subset_univ s)).trans (hcol p)
    _ = _ := by simp
