import OMAReductions.R_oeis_a060464_R1_H2_R1_H2_R1

-- Step oeis-a060464.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a060464.R1.H2.R1.H2.R1
-- Credit: @ErwinTxp
-- Source: https://wwwuser.gwdguser.de/~jjahnel/Arbeiten/Liste/threecubes_20070419.txt

/-- The 34 entries of the progression have representations even without
the extra hypotheses of H1. The triples come from the table of
Andreas-Stephan Elsenhans and Jörg Jahnel (19 April 2007). -/
theorem three_cubes_362_to_659 (n : ℕ) (hlo : 360 < n) (hhi : n ≤ 660)
    (hr : n % 9 = 2) : ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ 33 ∧ n = 362 + 9 * i :=
    ⟨n / 9 - 40, by omega, by omega⟩
  interval_cases i
  · exact ⟨7, 3, -2, by decide⟩  -- 362
  · exact ⟨7, 3, 1, by decide⟩  -- 371
  · exact ⟨7, 4, -3, by decide⟩  -- 380
  · exact ⟨12, -2, -11, by decide⟩  -- 389
  · exact ⟨10, 9, -11, by decide⟩  -- 398
  · exact ⟨7, 4, 0, by decide⟩  -- 407
  · exact ⟨487, -383, -390, by decide⟩  -- 416
  · exact ⟨33, -14, -32, by decide⟩  -- 425
  · exact ⟨7, 4, 3, by decide⟩  -- 434
  · exact ⟨78, -26, -77, by decide⟩  -- 443
  · exact ⟨3414300774, -2267462975, -3041790413, by decide⟩  -- 452
  · exact ⟨10, -3, -8, by decide⟩  -- 461
  · exact ⟨7, 7, -6, by decide⟩  -- 470
  · exact ⟨9, -5, -5, by decide⟩  -- 479
  · exact ⟨10, 0, -8, by decide⟩  -- 488
  · exact ⟨25, 21, -29, by decide⟩  -- 497
  · exact ⟨15, -5, -14, by decide⟩  -- 506
  · exact ⟨10, 3, -8, by decide⟩  -- 515
  · exact ⟨19, 18, -23, by decide⟩  -- 524
  · exact ⟨13, 4, -12, by decide⟩  -- 533
  · exact ⟨207895, -47673, -207056, by decide⟩  -- 542
  · exact ⟨7, 6, -2, by decide⟩  -- 551
  · exact ⟨7, 6, 1, by decide⟩  -- 560
  · exact ⟨79, -33, -77, by decide⟩  -- 569
  · exact ⟨181, 166, -219, by decide⟩  -- 578
  · exact ⟨19, 12, -20, by decide⟩  -- 587
  · exact ⟨9, -2, -5, by decide⟩  -- 596
  · exact ⟨9, 1, -5, by decide⟩  -- 605
  · exact ⟨10, 7, -9, by decide⟩  -- 614
  · exact ⟨7, 6, 4, by decide⟩  -- 623
  · exact ⟨15, 1, -14, by decide⟩  -- 632
  · exact ⟨4161, -2312, -3908, by decide⟩  -- 641
  · exact ⟨13, -6, -11, by decide⟩  -- 650
  · exact ⟨7, 7, -3, by decide⟩  -- 659

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hr _ _ _
  exact three_cubes_362_to_659 n hlo hhi hr
