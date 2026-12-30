import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1_H2_R1

open MeasureTheory SpectralSetProduct

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → 0 < n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty →
      tilesByTranslation (A : Set (Fin n → ℝ)) → Bornology.IsBounded B →
      MeasurableSet B → isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      ∃ (Λ : Set (Fin (n + m) → ℝ)) (W : Set (Fin n → ℝ)),
        spectralPair (productSet (A : Set (Fin n → ℝ)) B) Λ ∧
        MeasurableSet W ∧ (volume (A : Set (Fin n → ℝ)))⁻¹ ≤ volume W ∧
        ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
          volume {x : Fin n → ℝ | (fun i ↦ u (Fin.castAdd m i) - x i) ∈ W ∧
            (fun i ↦ v (Fin.castAdd m i) - x i) ∈ W} = 0 ∨
          (∫ y in B, exponentialCharacter (fun j ↦ v (Fin.natAdd n j) - u (Fin.natAdd n j)) y) = 0

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → 0 < n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty →
      tilesByTranslation (A : Set (Fin n → ℝ)) → Bornology.IsBounded B →
      MeasurableSet B → isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      ∃ (Λ : Set (Fin (n + m) → ℝ)) (W : Set (Fin n → ℝ)),
        spectralPair (productSet (A : Set (Fin n → ℝ)) B) Λ ∧
        MeasurableSet W ∧ (volume (A : Set (Fin n → ℝ)))⁻¹ ≤ volume W ∧
        ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
          volume {x : Fin n → ℝ | (fun i ↦ u (Fin.castAdd m i) - x i) ∈ W ∧
            (fun i ↦ v (Fin.castAdd m i) - x i) ∈ W} = 0 ∨
          (∫ y in B, exponentialCharacter (fun j ↦ v (Fin.natAdd n j) - u (Fin.natAdd n j)) y) = 0

theorem main : H1 → H2 → OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1.H2 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1_H2_R1
