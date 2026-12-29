import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1

-- Credit: @huurou

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro n _ hn _ hResidue _
  -- 剰余はn以下であり、候補の剰余はすべて301を超える
  have hSmall : n % 262144 ≤ 301 := (Nat.mod_le n 262144).trans hn
  have hAll : ([216863, 229407, 229423, 229439, 229659, 229703, 229935, 230171, 230427,
      230431, 230683, 230959, 231195, 231487, 231743, 231751, 232219, 232255, 232475,
      232479, 232731, 232775, 233007, 233503, 245787, 245791, 245807] : List ℕ).all
      (fun r => decide (301 < r)) = true := by decide
  have hLarge : 301 < n % 262144 := of_decide_eq_true (List.all_eq_true.mp hAll _ hResidue)
  exact (Nat.not_lt_of_ge hSmall hLarge).elim
