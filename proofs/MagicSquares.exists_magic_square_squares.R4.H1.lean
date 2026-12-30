import OMAReductions.R_MagicSquares_exists_magic_square_squares_R4

theorem OMA.solution : OMA.R_MagicSquares_exists_magic_square_squares_R4.H1 := by
  rintro ⟨r, hinj, hpos, hrow, hcol, hdiag1, hdiag2⟩
  refine ⟨fun i j => (r i j) ^ 2, 3 * (r 1 1) ^ 2, ?_, ?_, hrow, hcol, hdiag1, hdiag2⟩
  · intro i₁ i₂ j₁ j₂ h
    dsimp only at h
    have hsq : r i₁ j₁ = r i₂ j₂ := by nlinarith
    exact hinj hsq
  · intro i j
    exact ⟨sq_pos_of_pos (hpos i j), ⟨r i j, by ring⟩⟩
