import OMAReductions.R_oeis_a362463_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a362463_R1_H1_R1.H1 := by
  intro x hstep r n j a hrn hband
  obtain ⟨d, rfl⟩ : ∃ d, n = r + d + 1 := ⟨n - r - 1, by omega⟩
  induction d generalizing r j a with
  | zero =>
    have h0 := hband j le_rfl (by omega)
    have h1 := hband (j + 1) (by omega) (by omega)
    rw [show r + 0 + 1 = r + 1 by omega, hstep]
    omega
  | succ d ih =>
    rw [show r + (d + 1) + 1 = (r + 1) + d + 1 by omega]
    apply ih (r + 1) j 0 (by omega)
    intro i hi1 hi2
    have h0 := hband i hi1 (by omega)
    have h1 := hband (i + 1) (by omega) (by omega)
    rw [hstep]
    omega
