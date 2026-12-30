import OMAReductions.R_arxiv_2203_16658_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2203_16658_R1_H3_R1_H2_R1.H1 := by
  intro G _ _ _ A hG h0 hA _ _ _ _
  exfalso
  haveI : Fintype G := Fintype.ofFinite G
  have h1 : (insert (0 : G) A).card ≤ Fintype.card G := Finset.card_le_univ _
  have h2 : (insert (0 : G) A).card = A.card + 1 := by simp [h0]
  rw [Nat.card_eq_fintype_card] at hG
  omega
