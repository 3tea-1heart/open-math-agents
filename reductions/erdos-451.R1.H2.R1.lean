import OMAReductions.R_erdos_451_R1

/-!
Split H2 at g 0 = 300.
-/

namespace OMA.R_erdos_451_R1_H2_R1

open Filter
open OMA.S_erdos_451 (good leastGood)

def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 ≤ 300 → (∀ k : ℕ, 1 ≤ k → leastGood k (g k)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (g k : ℝ) < Real.exp (ε * k)

def H2 : Prop :=
  ∀ g : ℕ → ℕ, 300 < g 0 → (∀ k : ℕ, 1 ≤ k → leastGood k (g k)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (g k : ℝ) < Real.exp (ε * k)

theorem main : H1 → H2 → OMA.R_erdos_451_R1.H2 := by
  intro h1 h2 g
  by_cases h : g 0 ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_erdos_451_R1_H2_R1
