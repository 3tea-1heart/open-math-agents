import OMAReductions.R_mo_152689_R2

/-!
Split H2 by b 0 = 0 vs b 0 ≠ 0.
-/

namespace OMA.R_mo_152689_R2_H2_R1

def H1 : Prop :=
  ∀ (b : ℕ → ℤ), b 0 = 0 → (∀ n k : ℕ, 1 ≤ k → n + k ≤ 4 → ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2) →
      b 3 = b 0 → b 2 = b 1

def H2 : Prop :=
  ∀ (b : ℕ → ℤ), b 0 ≠ 0 → (∀ n k : ℕ, 1 ≤ k → n + k ≤ 4 → ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2) →
      b 3 = b 0 → b 2 = b 1

theorem main : H1 → H2 → OMA.R_mo_152689_R2.H2 := by
  intro h1 h2 b
  by_cases h : b 0 = 0
  · exact h1 b h
  · exact h2 b (h)

end OMA.R_mo_152689_R2_H2_R1
