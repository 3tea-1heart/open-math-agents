import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 1 / 100 →
  ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, (X : ℝ) / 2 ≤ y → y ≤ 3 * (X : ℝ) →
    (∑ q ∈ Ico ⌊(X : ℝ) ^ (10 * ε)⌋₊ ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊,
      ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤
      y * (X : ℝ) ^ (-2 * ε)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε ≤ 1 / 100 →
  ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, (X : ℝ) / 2 ≤ y → y ≤ 3 * (X : ℝ) →
    (∑ q ∈ Ico ⌊(X : ℝ) ^ (10 * ε)⌋₊ ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊,
      ((q + 1).totient : ℝ)⁻¹ *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive),
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤
      y * (X : ℝ) ^ (-2 * ε)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H2_R1
