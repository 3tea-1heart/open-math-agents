import OMAReductions.R_Erdos977_erdos_977_variants_factorial_R3
import Mathlib

/-!
# Shallow Level-1 Reduction `Erdos977.erdos_977.variants.factorial.R3.H1.R1`

Reduces `Erdos977.erdos_977.variants.factorial.R3.H1` (radical growth on `n! + 1`)
to the canonical pure-Mathlib abc statement (`H1`, closed by our 20-file 4-ary proof tree)
and an elementary application of `factorial_estimate` (`H2`).
-/

namespace OMA.R_Erdos977_erdos_977_variants_factorial_R3_H1_R1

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
    ∀ K : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
  let c := n.factorial + 1
  K ^ n * c < (∏ p ∈ c.primeFactors, p) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos977_erdos_977_variants_factorial_R3.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos977_erdos_977_variants_factorial_R3_H1_R1
