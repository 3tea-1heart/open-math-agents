import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1

namespace OMA.S_opg_arc_disjoint_out_branching_and_in_branching

theorem _aux_count : OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1.H2 := by
  intro I A _ _ L q w hq hrow hcol s
  have h1 : s.card * q ≤ ∑ i ∈ s, ∑ p ∈ L i, w i p := by
    calc s.card * q = ∑ _i ∈ s, q := by simp
      _ ≤ ∑ i ∈ s, ∑ p ∈ L i, w i p := Finset.sum_le_sum fun i _ => hrow i
  have h2 : ∑ i ∈ s, ∑ p ∈ L i, w i p ≤ ∑ i ∈ s, ∑ p ∈ s.biUnion L, w i p := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact Finset.sum_le_sum_of_subset (fun p hp => Finset.mem_biUnion.mpr ⟨i, hi, hp⟩)
  have h3 : ∑ i ∈ s, ∑ p ∈ s.biUnion L, w i p = ∑ p ∈ s.biUnion L, ∑ i ∈ s, w i p :=
    Finset.sum_comm
  have h4 : ∑ p ∈ s.biUnion L, ∑ i ∈ s, w i p ≤ (s.biUnion L).card * q := by
    calc ∑ p ∈ s.biUnion L, ∑ i ∈ s, w i p
        ≤ ∑ p ∈ s.biUnion L, ∑ i : I, w i p :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ ∑ _p ∈ s.biUnion L, q := Finset.sum_le_sum fun p _ => hcol p
      _ = (s.biUnion L).card * q := by simp
  have htot : s.card * q ≤ (s.biUnion L).card * q :=
    h1.trans (h2.trans (h3.symm ▸ h4))
  exact Nat.le_of_mul_le_mul_right htot hq

end OMA.S_opg_arc_disjoint_out_branching_and_in_branching

theorem OMA.solution : OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2_H1_R1_H1_R1.H2 :=
  OMA.S_opg_arc_disjoint_out_branching_and_in_branching._aux_count
