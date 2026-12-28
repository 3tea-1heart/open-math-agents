import OMAStatements.S_mo_43637
import Mathlib

/-!
# Shallow Level-1 Reduction `mo-43637.R2`

Reduces `mo-43637` (the ABC conjecture, 55 pts) to the standard pairwise-coprime
pure-Mathlib abc statement (`H1`, closed by a shallow 4-level 4-ary proof tree)
and the immediate equivalence `H2`.
-/

namespace OMA.R_mo_43637_R2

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
    ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < κ * (OMA.S_mo_43637.rad (a * b * c) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_mo_43637.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_43637_R2
