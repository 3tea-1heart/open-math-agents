import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1

/-!
Split H2 at ε = 1.
-/

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε ≤ 1 → ∀ k : ℕ, 4 ≤ k → k < 26 → ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
    C * (B : ℝ) ^ (3 + ε)

def H2 : Prop :=
  ∀ ε > (0 : ℝ), 1 < ε → ∀ k : ℕ, 4 ≤ k → k < 26 → ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
    C * (B : ℝ) ^ (3 + ε)

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1.H2 := by
  intro h1 h2 ε hpos
  rcases le_or_gt ε 1 with hle | hgt
  · exact h1 ε hpos hle
  · exact h2 ε hpos hgt

end OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1_H2_R1
