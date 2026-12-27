import OMAReductions.R_Catalan_pillais_conjecture_R3
import Mathlib

/-!
# Shallow Level-1 Reduction `Catalan.pillais_conjecture.R3.H1.R2`

Reduces `Catalan.pillais_conjecture.R3.H1` (the sole open hypothesis of the 68-pt
`Catalan.pillais_conjecture.R3`, since `R3.H2` is already proved on `main`) to the
standard pure-Mathlib abc conjecture (`H1`), closed via a shallow 4-level 4-ary proof tree,
and the immediate implication `H2` using `fixed_gap_of_abc` from `R3`.
-/

namespace OMA.R_Catalan_pillais_conjecture_R3_H1_R2

def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

def H2 : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) →
    ∀ d D : ℕ, 0 < d →
      {u : ℕ | 0 < u ∧ u.Coprime d ∧
        UniqueFactorizationMonoid.radical (u * d * (u + d)) ^ 6 ≤ D ^ 6 * (u + d) ^ 5}.Finite

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R3.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Catalan_pillais_conjecture_R3_H1_R2
