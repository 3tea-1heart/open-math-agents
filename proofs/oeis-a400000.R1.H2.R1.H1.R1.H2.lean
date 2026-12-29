import OMAReductions.R_oeis_a400000_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Each height counts a subset of the earlier sites. -/

open OMA.S_oeis_a400000

private theorem height_le {a : ℕ → ℕ} (ha : IsCityBuildingSeq a) (n : ℕ) : a n ≤ n := by
  classical
  have h := (ha n).1
  simp only [Set.mem_ofPred_eq] at h
  rw [← h]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem OMA.solution : OMA.R_oeis_a400000_R1_H2_R1_H1_R1.H2 := by
  intro a h ha
  have := height_le ha 0
  omega
