import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_fractional_hall
open Finset

theorem fractional_hall : ∀ (J E : Type) [Fintype J] [Fintype E]
    (L : J → Finset E) (w : J → E → ℚ),
    (∀ j e, 0 ≤ w j e) →
    (∀ j e, e ∉ L j → w j e = 0) →
    (∀ j, ∑ e : E, w j e = 1) →
    (∀ e, ∑ j : J, w j e ≤ 1) →
    ∃ f : J → E, Function.Injective f ∧ ∀ j, f j ∈ L j := by
  intro J E _ _ L w hnn hz hrow hcol
  classical
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective L).1 ?_
  intro s
  set U := s.biUnion L with hU
  have hsub : ∀ j ∈ s, ∑ e ∈ U, w j e = 1 := by
    intro j hj
    rw [← hrow j]
    refine Finset.sum_subset (Finset.subset_univ U) ?_
    intro e _ he
    exact hz j e (fun hL => he (Finset.mem_biUnion.2 ⟨j, hj, hL⟩))
  have key : ((s.card : ℕ) : ℚ) ≤ ((U.card : ℕ) : ℚ) := by
    calc ((s.card : ℕ) : ℚ) = ∑ j ∈ s, ∑ e ∈ U, w j e := by
          rw [Finset.sum_congr rfl hsub]; simp
      _ = ∑ e ∈ U, ∑ j ∈ s, w j e := Finset.sum_comm
      _ ≤ ∑ e ∈ U, ∑ j : J, w j e := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (fun j _ _ => hnn j e)
      _ ≤ ∑ e ∈ U, (1 : ℚ) := Finset.sum_le_sum (fun e _ => hcol e)
      _ = ((U.card : ℕ) : ℚ) := by simp
  exact_mod_cast key

end OMA.P_fractional_hall

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.P_fractional_hall.fractional_hall
