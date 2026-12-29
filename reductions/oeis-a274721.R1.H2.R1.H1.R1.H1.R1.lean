import OMAReductions.R_oeis_a274721_R1_H2_R1_H1_R1

/-!
Bisect H1 at D = 150.
-/

namespace OMA.R_oeis_a274721_R1_H2_R1_H1_R1_H1_R1

open Pell Pell.Solution₁

def H1 : Prop :=
  ∀ D u v : ℕ, D ≤ 150 → Squarefree D → 1 < D → ¬ 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →
    (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →
      ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 25 ^ h ≤ u

def H2 : Prop :=
  ∀ D u v : ℕ, 150 < D → D ≤ 300 → Squarefree D → 1 < D → ¬ 17 ∣ D → 0 < u → u ^ 2 + 1 = D * v ^ 2 →
    (∀ a b : ℕ, 0 < a → a ^ 2 + 1 = D * b ^ 2 → u ≤ a) →
      ∀ h : ℕ, 7 ≤ h → 17 ^ h ∣ v → 25 ^ h ≤ u

theorem main : H1 → H2 → OMA.R_oeis_a274721_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 D u v hhi
  by_cases h : D ≤ 150
  · exact h1 D u v h
  · exact h2 D u v (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a274721_R1_H2_R1_H1_R1_H1_R1
