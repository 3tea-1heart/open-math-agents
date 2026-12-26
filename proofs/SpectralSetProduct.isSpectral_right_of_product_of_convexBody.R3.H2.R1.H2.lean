import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1

-- Step SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3.H2.R1.H2: hypothesis H2 of reduction SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3.H2.R1
-- Credit: @leonardofz
-- H2 := ∀ n m : ℕ, 300 < n → 0 < n → n ≤ 3 → 0 < m → spectralProductImpliesRightSpectral n m

theorem OMA.solution : OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1.H2 := by
  intro n m h1 _ h2 _
  omega
