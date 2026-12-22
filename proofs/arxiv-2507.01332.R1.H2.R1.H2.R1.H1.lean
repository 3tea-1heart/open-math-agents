import OMAReductions.R_arxiv_2507_01332_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_arxiv_2507_01332

theorem OMA.solution : OMA.R_arxiv_2507_01332_R1_H2_R1_H2_R1.H1 := by
  intro n hn _ _ M _ hrank _ _
  have h1 : M.eRank ≤ (Set.univ : Set (Fin n)).encard :=
    M.eRank_le_encard_ground.trans (Set.encard_le_encard (Set.subset_univ _))
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  have hle : rankNat M ≤ 4 := (ENat.toNat_le_of_le_natCast h1).trans hn
  omega
