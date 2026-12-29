import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1_H1_R1

open MeasureTheory SpectralSetProduct

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → 0 < n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B →
      MeasurableSet B → isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      tilesByTranslation (A : Set (Fin n → ℝ))

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → 0 < n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B →
      MeasurableSet B → isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      tilesByTranslation (A : Set (Fin n → ℝ))

theorem main : H1 → H2 → OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1.H1 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1_H1_R1
