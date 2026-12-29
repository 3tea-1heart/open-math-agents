import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Credit: @damred
open Finset

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  constructor
  · intro A B ha hb
    obtain ⟨a, h⟩ := card_pos.mp ha
    obtain ⟨b, k, e⟩ := exists_mem_ne hb a
    exact ⟨a, h, b, k, e.symm⟩
  intro A B C D ha hb hc hd
  obtain ⟨a, h⟩ := card_pos.mp (lt_trans Nat.zero_lt_one ha)
  obtain ⟨b, k, e⟩ := exists_mem_ne hb a
  by_cases g : a ∈ C
  · obtain ⟨d, l, f⟩ := exists_mem_ne hd a
    exact ⟨a, h, b, k, a, g, d, l, e.symm, e, f.symm, f⟩
  by_cases t : a ∈ D
  · obtain ⟨x, i, u⟩ := exists_mem_ne ha a
    obtain ⟨y, j, v⟩ := exists_mem_ne hb x
    obtain ⟨z, l, w⟩ := exists_mem_ne hc y
    exact ⟨x, i, y, j, z, l, a, t, v.symm, w.symm, fun r => g (r ▸ l), u.symm⟩
  obtain ⟨c, i, v⟩ := exists_mem_ne hc b
  obtain ⟨d, j, w⟩ := exists_mem_ne hd c
  exact ⟨a, h, b, k, c, i, d, j, e.symm, v.symm, w.symm, fun r => t (r ▸ j)⟩
