import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1

/-!
Vacuous branch for `n > 300` and `n ≤ 3` in the split of `H2`.
-/

theorem OMA.solution :
    OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1.H2 := by
  intro n m hgt _ hle _
  omega
