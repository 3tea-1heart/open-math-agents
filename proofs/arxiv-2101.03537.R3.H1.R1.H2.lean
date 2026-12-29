import OMAReductions.R_arxiv_2101_03537_R3_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_arxiv_2101_03537_R3_H1_R1.H2 := by
  intro I W _ P good d h
  classical
  by_contra hcon
  push Not at hcon
  choose U hUgood hUcard hUno using hcon
  have hall : ∀ u ∈ univ.biUnion U, u ∈ good := by
    intro u hu
    rw [mem_biUnion] at hu
    obtain ⟨i, _, hi⟩ := hu
    exact hUgood i u hi
  have hcard : (univ.biUnion U).card ≤ Fintype.card I * d := by
    calc (univ.biUnion U).card ≤ ∑ i, (U i).card := card_biUnion_le
      _ ≤ ∑ _i : I, d := sum_le_sum (fun i _ => hUcard i)
      _ = Fintype.card I * d := by rw [sum_const, card_univ, smul_eq_mul]
  obtain ⟨i, hi⟩ := h _ hall hcard
  exact hUno i _ (subset_biUnion_of_mem U (mem_univ i)) hi
