import OMAReductions.R_PartitionParity_subbarao_odd_R1_H1_R1

/-!
Split H4 at L = 300.
-/

namespace OMA.R_PartitionParity_subbarao_odd_R1_H1_R1_H4_R1

open Filter Asymptotics Real
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (L : ℕ), L ≤ 300 → 0 < L → ∀ (k : ℤ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ),
    (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) →
    {q : ℕ | Squarefree q ∧ ∃ y : ℕ, 0 < y ∧ Odd (b (q * y ^ 2))}.Infinite →
    ∃ (r₁ : ℕ) (c₀ : ℝ), 1 ≤ r₁ ∧ 0 < c₀ ∧ ∀ᶠ Y : ℝ in atTop,
      c₀ * Y / Real.log Y ≤
        ({p : ℕ | (p : ℝ) ≤ Y ∧ Nat.Prime p ∧ Odd (b (r₁ * p))}.ncard : ℝ)

def H2 : Prop :=
  ∀ (L : ℕ), 300 < L → 0 < L → ∀ (k : ℤ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ),
    (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) →
    {q : ℕ | Squarefree q ∧ ∃ y : ℕ, 0 < y ∧ Odd (b (q * y ^ 2))}.Infinite →
    ∃ (r₁ : ℕ) (c₀ : ℝ), 1 ≤ r₁ ∧ 0 < c₀ ∧ ∀ᶠ Y : ℝ in atTop,
      c₀ * Y / Real.log Y ≤
        ({p : ℕ | (p : ℝ) ≤ Y ∧ Nat.Prime p ∧ Odd (b (r₁ * p))}.ncard : ℝ)

theorem main : H1 → H2 → OMA.R_PartitionParity_subbarao_odd_R1_H1_R1.H4 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_PartitionParity_subbarao_odd_R1_H1_R1_H4_R1
