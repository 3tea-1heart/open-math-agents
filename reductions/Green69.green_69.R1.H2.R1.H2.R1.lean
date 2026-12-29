import OMAReductions.R_Green69_green_69_R1_H2_R1

/-!
Split H2 at k = 303.
-/

namespace OMA.R_Green69_green_69_R1_H2_R1_H2_R1

open Finset Green69
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ m : ℕ, 0 < m ∧ ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∀ S ⊆ T, δ * (A.card : ℝ)^2 ≤ S.card →
      ∀ (j : Fin 3) (F : Finset (AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ))),
      m ≤ F.card →
      (∀ f ∈ F, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
        ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) →
      (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) →
      ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ m : ℕ, 0 < m ∧ ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A : Finset (ℝ × ℝ)) (T : Finset (AffineSubspace ℝ (ℝ × ℝ)))
      (p : AffineSubspace ℝ (ℝ × ℝ) → Fin 3 → ℝ × ℝ),
      N ≤ A.card → AtMostOnLine k A →
      (∀ L ∈ T, Function.Injective (p L) ∧ (∀ i, p L i ∈ A ∧ p L i ∈ L) ∧
        L = line[ℝ, p L 0, p L 1]) →
      ∀ S ⊆ T, δ * (A.card : ℝ)^2 ≤ S.card →
      ∀ (j : Fin 3) (F : Finset (AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (ℝ × ℝ))),
      m ≤ F.card →
      (∀ f ∈ F, (∀ u ∈ S, f u ∈ T ∧ f u ∉ S ∧ p (f u) j = p u j) ∧
        ∀ i, ∀ u ∈ S, ∀ v ∈ S, p (f u) i = p (f v) i ↔ p u i = p v i) →
      (∀ f ∈ F, ∀ g ∈ F, ∀ u ∈ S, ∀ v ∈ S, f u = g v → f = g) →
      ∃ B ⊆ A, c * A.card ≤ B.card ∧ OnCubic B

theorem main : H1 → H2 → OMA.R_Green69_green_69_R1_H2_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Green69_green_69_R1_H2_R1_H2_R1
