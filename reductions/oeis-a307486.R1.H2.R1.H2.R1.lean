import OMAReductions.R_oeis_a307486_R1_H2_R1

/-!
Refine H2 at D = 600.
-/

namespace OMA.R_oeis_a307486_R1_H2_R1_H2_R1

open OMA.S_oeis_a307486

def H1 : Prop :=
  ∀ D : ℕ, 300 < D → D ≤ 600 → ∃ U : ℕ, ∀ u v : ℕ, U ≤ u → v * v ≤ u →
    ¬ ((1 + D * 2 ^ u * 3 ^ v * 2).Prime ∧ (1 + D * 2 ^ u * 3 ^ v * 3).Prime)

def H2 : Prop :=
  ∀ D : ℕ, 600 < D → ∃ U : ℕ, ∀ u v : ℕ, U ≤ u → v * v ≤ u →
    ¬ ((1 + D * 2 ^ u * 3 ^ v * 2).Prime ∧ (1 + D * 2 ^ u * 3 ^ v * 3).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a307486_R1_H2_R1.H2 := by
  intro h1 h2 D hlo
  by_cases h : D ≤ 600
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h)

end OMA.R_oeis_a307486_R1_H2_R1_H2_R1
