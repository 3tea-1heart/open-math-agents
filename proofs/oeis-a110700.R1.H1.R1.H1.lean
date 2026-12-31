import OMAReductions.R_oeis_a110700_R1_H1_R1
import Mathlib

open scoped Classical

theorem OMA.solution : OMA.R_oeis_a110700_R1_H1_R1.H1 := by
  intro n hgt hle C₂ _ hno
  have hn : n = 25 := by omega
  subst hn
  have hmem_p : ({1, 16} : Finset ℕ) ∈ (Finset.range (25 + 2)).powersetCard 2 := by decide
  have hmem_c : 2 ^ (25 + 2) - 1 - ∑ j ∈ ({1, 16} : Finset ℕ), (2 : ℕ) ^ j ∈ C₂ :=
    Finset.mem_image_of_mem _ hmem_p
  have hval : 2 ^ (25 + 2) - 1 - ∑ j ∈ ({1, 16} : Finset ℕ), (2 : ℕ) ^ j = 134152189 := by decide
  rw [hval] at hmem_c
  exact False.elim (hno 134152189 hmem_c (by norm_num))
