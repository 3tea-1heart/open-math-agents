import OMAReductions.R_erdos_451_R1

/-!
Split H3 at g 0 = 300.
-/

namespace OMA.R_erdos_451_R1_H3_R1

open Filter
open OMA.S_erdos_451 (good leastGood)

def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 ≤ 300 → (∀ k : ℕ, 1 ≤ k → leastGood k (g k)) →
    ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ d < g k

def H2 : Prop :=
  ∀ g : ℕ → ℕ, 300 < g 0 → (∀ k : ℕ, 1 ≤ k → leastGood k (g k)) →
    ∀ d : ℝ, 0 < d → ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ d < g k

theorem main : H1 → H2 → OMA.R_erdos_451_R1.H3 := by
  intro h1 h2 g
  by_cases h : g 0 ≤ 300
  · exact h1 g h
  · exact h2 g (Nat.lt_of_not_ge h)

end OMA.R_erdos_451_R1_H3_R1
