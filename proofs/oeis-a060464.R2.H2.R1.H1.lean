import OMAReductions.R_oeis_a060464_R2_H2_R1

-- Step oeis-a060464.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a060464.R2.H2.R1
-- Credit: @SultanovIlnur
-- Finite check: an explicit representation n = x^3 + y^3 + z^3 for each admissible n in (74, 374].
-- Source: the larger representations (n = 110, 143, 172, 173, 227, 268, 290, 367) are taken from the
-- published tables of solutions of x^3 + y^3 + z^3 = n (Guy; Koyama; Lukes; Elsenhans and Jahnel).

theorem OMA.solution : OMA.R_oeis_a060464_R2_H2_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨35, (-33), (-19), by norm_num⟩
  · exact ⟨2, 2, 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨14, (-11), (-11), by norm_num⟩
  · exact ⟨3, (-2), 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, (-4), 3, by norm_num⟩
  · exact ⟨6, 6, (-7), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨3, 0, 4, by norm_num⟩
  · exact ⟨3, 1, 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, (-3), (-1), by norm_num⟩
  · exact ⟨5, (-3), 0, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-6), (-3), by norm_num⟩
  · exact ⟨4, (-3), 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, (-3), 2, by norm_num⟩
  · exact ⟨51, (-48), (-28), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨5, (-2), (-2), by norm_num⟩
  · exact ⟨109938919, 16540290030, (-16540291649), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨11, (-10), (-6), by norm_num⟩
  · exact ⟨5, (-2), (-1), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨3, 3, 4, by norm_num⟩
  · exact ⟨7, (-6), (-2), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, (-1), 0, by norm_num⟩
  · exact ⟨0, 0, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, (-1), 4, by norm_num⟩
  · exact ⟨4, 0, 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨2, 0, 5, by norm_num⟩
  · exact ⟨2, 1, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, 2, 4, by norm_num⟩
  · exact ⟨13, (-11), (-9), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨8, (-7), (-3), by norm_num⟩
  · exact ⟨7023, 84942, (-84958), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨10, (-8), (-7), by norm_num⟩
  · exact ⟨10, (-9), (-5), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨3, (-1), 5, by norm_num⟩
  · exact ⟨3, 0, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-6), 3, by norm_num⟩
  · exact ⟨4, 3, 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨3, 2, 5, by norm_num⟩
  · exact ⟨8, (-7), (-2), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨30, (-26), (-21), by norm_num⟩
  · exact ⟨58, (-47), (-45), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨8, (-7), 0, by norm_num⟩
  · exact ⟨8, (-7), 1, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨15161, 17044, (-20357), by norm_num⟩
  · exact ⟨(-14543), (-30569), 31629, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨15, (-13), (-10), by norm_num⟩
  · exact ⟨3, 3, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, (-2), 5, by norm_num⟩
  · exact ⟨13, 9, (-14), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨56, 27, (-58), by norm_num⟩
  · exact ⟨4, (-1), 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, 1, 5, by norm_num⟩
  · exact ⟨7, (-6), 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨8, (-7), 3, by norm_num⟩
  · exact ⟨4, 2, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨22, 15, (-24), by norm_num⟩
  · exact ⟨6, (-2), (-2), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨21, (-19), (-13), by norm_num⟩
  · exact ⟨11, (-10), (-5), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨6, (-2), 0, by norm_num⟩
  · exact ⟨6, (-2), 1, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨6, (-1), (-1), by norm_num⟩
  · exact ⟨6, (-1), 0, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨1, 0, 6, by norm_num⟩
  · exact ⟨1, 1, 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, (-3), 5, by norm_num⟩
  · exact ⟨2, 0, 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-5), 2, by norm_num⟩
  · exact ⟨24579, 51748, (-53534), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨2, 2, 6, by norm_num⟩
  · exact ⟨8, (-7), 4, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨3, (-2), 6, by norm_num⟩
  · exact ⟨565, (-476), (-417), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨9, 8, (-10), by norm_num⟩
  · exact ⟨5, (-2), 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨3, 1, 6, by norm_num⟩
  · exact ⟨7, (-5), 3, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, 0, 5, by norm_num⟩
  · exact ⟨5, 1, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, 4, 5, by norm_num⟩
  · exact ⟨42, (-41), (-17), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨11, (-9), (-7), by norm_num⟩
  · exact ⟨12, 9, (-13), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨8, (-5), (-5), by norm_num⟩
  · exact ⟨10, (-9), (-2), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5138, 5667, (-6823), by norm_num⟩
  · exact ⟨8, (-6), (-3), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-4), (-2), by norm_num⟩
  · exact ⟨4, (-2), 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, 3, 5, by norm_num⟩
  · exact ⟨7, (-4), (-1), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, 0, 6, by norm_num⟩
  · exact ⟨4, 1, 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨416, 363, (-493), by norm_num⟩
  · exact ⟨7, (-4), 2, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-3), (-3), by norm_num⟩
  · exact ⟨426417007, 2070897315, (-2076906362), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨8, (-6), (-1), by norm_num⟩
  · exact ⟨8, (-6), 0, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨10, (-9), 3, by norm_num⟩
  · exact ⟨307, 208, (-336), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨8, (-6), 2, by norm_num⟩
  · exact ⟨17, (-16), (-8), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨4, 3, 6, by norm_num⟩
  · exact ⟨7, (-3), (-2), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨41, (-36), (-28), by norm_num⟩
  · exact ⟨5, 4, 5, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-3), 0, by norm_num⟩
  · exact ⟨7, (-3), 1, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨9, (-7), (-4), by norm_num⟩
  · exact ⟨8, (-6), 3, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨65, (-59), (-41), by norm_num⟩
  · exact ⟨24, (-23), (-11), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨11, (-10), 0, by norm_num⟩
  · exact ⟨11, (-10), 1, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨7, (-2), (-1), by norm_num⟩
  · exact ⟨7, (-2), 0, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, (-1), 6, by norm_num⟩
  · exact ⟨5, 0, 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨0, 0, 7, by norm_num⟩
  · exact ⟨4, 4, 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨5, 2, 6, by norm_num⟩
  · exact ⟨2, (-1), 7, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨2, 1, 7, by norm_num⟩
  · exact ⟨499, (-479), (-243), by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨11, (-10), 3, by norm_num⟩
  · exact ⟨2, 2, 7, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨76, 33, (-78), by norm_num⟩
  · exact ⟨3, (-2), 7, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact ⟨(-117360), (-857002), 857735, by norm_num⟩
  · exact ⟨5, 3, 6, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact ⟨3, 0, 7, by norm_num⟩
  · exact ⟨3, 1, 7, by norm_num⟩
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h3 (by omega)
