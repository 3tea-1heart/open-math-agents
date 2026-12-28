import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R2

/-!
Split H2 at ε = 1.
-/

namespace OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2_H2_R1

open SimpleGraph Filter Finset

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ε < 1 → ∀ D : ℕ, 2 ≤ D → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - k/D)) ⊑ G →
      k + k/D < Fintype.card V →
      (Fintype.card V : ℝ) ≤ (1 - ε) ^ k * (diagonalRamsey k : ℝ) →
      (diagonalGraphRamsey G : ℝ) > (1 - ε) ^ k * (diagonalRamsey k : ℝ)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ε < 1 → ∀ D : ℕ, 2 ≤ D → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - k/D)) ⊑ G →
      k + k/D < Fintype.card V →
      (Fintype.card V : ℝ) ≤ (1 - ε) ^ k * (diagonalRamsey k : ℝ) →
      (diagonalGraphRamsey G : ℝ) > (1 - ε) ^ k * (diagonalRamsey k : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2.H2 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2_H2_R1
