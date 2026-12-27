import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1
import Mathlib

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph

private lemma dom_top_le_one {U : Type} [Fintype U] :
    dominationNumber (⊤ : SimpleGraph U) ≤ 1 := by
  classical
  by_cases hne : Nonempty U
  · obtain ⟨u0⟩ := hne
    have hdom : IsDominatingSet (⊤ : SimpleGraph U) ((({u0} : Finset U)) : Set U) := by
      intro v
      by_cases hv : v = u0
      · left; simp [hv]
      · right; exact ⟨u0, by simp, hv⟩
    exact le_trans (Nat.sInf_le ⟨{u0}, Finset.card_singleton u0, hdom⟩) le_rfl
  · have hdom : IsDominatingSet (⊤ : SimpleGraph U) ((∅ : Finset U) : Set U) :=
      fun v => False.elim (hne ⟨v⟩)
    exact le_trans (Nat.sInf_le ⟨∅, Finset.card_empty, hdom⟩) (Nat.zero_le 1)

theorem OMA.solution : OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1.H1 := by
  intro V W _ _ G H htop _ _ h4G h4H
  rcases htop with rfl | rfl
  · have hle := dom_top_le_one (U := V)
    omega
  · have hle := dom_top_le_one (U := W)
    omega
