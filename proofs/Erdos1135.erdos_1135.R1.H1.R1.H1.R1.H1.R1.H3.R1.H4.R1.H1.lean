import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro n _ hn _ hResidue _
  -- 剰余はn以下であり、候補の剰余はすべて301を超える
  have hSmall : n % 262144 ≤ 301 := (Nat.mod_le n 262144).trans hn
  have hAll : ([181019, 181275, 181279, 181319, 181531, 181807, 182043, 182335, 182599,
      183067, 183071, 183111, 183323, 183327, 183599, 183839, 183855, 184091, 184095,
      184351, 196635, 196639, 196655, 196679, 196891] : List ℕ).all
      (fun r => decide (301 < r)) = true := by decide
  have hLarge : 301 < n % 262144 := of_decide_eq_true (List.all_eq_true.mp hAll _ hResidue)
  exact (Nat.not_lt_of_ge hSmall hLarge).elim
