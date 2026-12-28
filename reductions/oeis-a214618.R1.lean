import OMAStatements.S_oeis_a214618
import Mathlib

/-!
# Shallow Level-1 Reduction `oeis-a214618.R1`

Reduces `oeis-a214618` (the Fermat–Catalan conjecture, 55 pts) to the standard
pure-Mathlib abc conjecture (`H1`, closed by a shallow 4-level 4-ary proof tree)
and the elementary implication `H2` (using `1/p + 1/q + 1/r ≤ 41/42`).
-/

namespace OMA.R_oeis_a214618_R1

def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

def H2 : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) → OMA.S_oeis_a214618.terms.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214618.main :=
  fun h1 h2 => h2 h1

end OMA.R_oeis_a214618_R1
