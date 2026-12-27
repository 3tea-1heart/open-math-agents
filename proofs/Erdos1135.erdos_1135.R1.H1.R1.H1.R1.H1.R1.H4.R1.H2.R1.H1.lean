import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1

-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n _ hn _ hResidue _
  -- 剰余はn以下であり、候補の剰余はすべて301を超える
  have hSmall : n % 262144 ≤ 301 := (Nat.mod_le n 262144).trans hn
  have hAll : ([213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299,
      214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095,
      216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859] : List ℕ).all
      (fun r => decide (301 < r)) = true := by decide
  have hLarge : 301 < n % 262144 := of_decide_eq_true (List.all_eq_true.mp hAll _ hResidue)
  exact (Nat.not_lt_of_ge hSmall hLarge).elim
