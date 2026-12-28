import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1_H2_R1

open Set Filter Erdos424

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ((generatedSet ∩ {a : ℕ | a % 3 = 0}) \
      {m : ℕ | m = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
        a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ K ∧ m + 1 = a * b}).partialDensity univ n < ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
    ((generatedSet ∩ {a : ℕ | a % 3 = 0}) \
      {m : ℕ | m = 3 ∨ ∃ a b : ℕ, a ∈ generatedSet ∧ b ∈ generatedSet ∧
        a % 3 = 2 ∧ b % 3 = 2 ∧ a < b ∧ a ≤ K ∧ m + 1 = a * b}).partialDensity univ n < ε

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R1_H2_R1
