import OMAStatements.S_wp_marshall_hall_s_conjecture
import Mathlib

/-!
# Shallow Level-1 Reduction `wp-marshall-hall-s-conjecture.R2`

Reduces weak Marshall Hall's conjecture (74 pts) directly to the standard pure-Mathlib
abc conjecture (`H1`, closed by a shallow 4-level 4-ary proof tree) and an elementary
~35-line gcd-division implication (`H2`).
-/

namespace OMA.R_wp_marshall_hall_s_conjecture_R2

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
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
        c * (|(x : ℝ)|) ^ ((1 : ℝ) / 2 - ε) < |((y : ℝ) ^ 2 - (x : ℝ) ^ 3)|

theorem main : H1 → H2 → type_of% @OMA.S_wp_marshall_hall_s_conjecture.main :=
  fun h1 h2 => h2 h1

end OMA.R_wp_marshall_hall_s_conjecture_R2
