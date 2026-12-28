import OMAReductions.R_Erdos951_erdos_951_R2_H2_R1_H2_R1

/-!
Split H1 by a 0 ≤ 1 vs 1 < a 0.
-/

namespace OMA.R_Erdos951_erdos_951_R2_H2_R1_H2_R1_H1_R1

open Filter Finset
open scoped Nat.Prime

def H1 : Prop :=
  ∀ (a : ℕ → ℝ), a 0 ≤ 1 → 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    ¬Summable ({p : ℕ | p.Prime ∧ (p:ℝ) ∉ BeurlingIntegers a}.indicator
      fun n : ℕ => (n:ℝ)⁻¹) →
    (∀ i, ∃ k u v : ℕ, 0 < k ∧ 0 < u ∧ 0 < v ∧ a i ^ k = (u:ℝ)/v) →
    ∀ᶠ y : ℚ in atTop,
      (∃ i, a i ≤ (y:ℝ) ∧ ∀ k u v : ℕ, 0 < k → 0 < u → 0 < v → a i ^ k = (u:ℝ)/v →
        ∃ p : ℕ, p.Prime ∧ ⌊(y:ℝ)⌋₊ < p ∧ (p ∣ u ∨ p ∣ v)) →
      {i : ℕ | a i ≤ (y:ℝ)}.ncard ≤ π ⌊(y:ℝ)⌋₊

def H2 : Prop :=
  ∀ (a : ℕ → ℝ), 1 < a 0 → 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    ¬Summable ({p : ℕ | p.Prime ∧ (p:ℝ) ∉ BeurlingIntegers a}.indicator
      fun n : ℕ => (n:ℝ)⁻¹) →
    (∀ i, ∃ k u v : ℕ, 0 < k ∧ 0 < u ∧ 0 < v ∧ a i ^ k = (u:ℝ)/v) →
    ∀ᶠ y : ℚ in atTop,
      (∃ i, a i ≤ (y:ℝ) ∧ ∀ k u v : ℕ, 0 < k → 0 < u → 0 < v → a i ^ k = (u:ℝ)/v →
        ∃ p : ℕ, p.Prime ∧ ⌊(y:ℝ)⌋₊ < p ∧ (p ∣ u ∨ p ∣ v)) →
      {i : ℕ | a i ≤ (y:ℝ)}.ncard ≤ π ⌊(y:ℝ)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos951_erdos_951_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 1
  · exact h1 a h
  · exact h2 a (lt_of_not_ge h)

end OMA.R_Erdos951_erdos_951_R2_H2_R1_H2_R1_H1_R1
