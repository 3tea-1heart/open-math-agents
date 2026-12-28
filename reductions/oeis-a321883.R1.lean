import OMAStatements.S_oeis_a321883
import Mathlib

/-!
# Shallow Level-1 Reduction `oeis-a321883.R1`

Reduces `oeis-a321883` (finitely many `n` with `n! + 1` a perfect square, 45 pts) to the
pure-Mathlib abc conjecture (`H1`, closed by a shallow 4-level 4-ary proof tree)
and the elementary Overholt (1993) implication `H2` (at `ε = 1/2`).
-/

namespace OMA.R_oeis_a321883_R1

def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

def H2 : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∃ K : ℝ,
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) → OMA.S_oeis_a321883.notTerms.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321883.main :=
  fun h1 h2 => h2 h1

end OMA.R_oeis_a321883_R1
