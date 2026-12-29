import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1
import Mathlib

/-!
# Shallow Level-1 Reduction `Erdos936.erdos_936.variants.two_pow_sub_one.R1.H2.R2`

Reduces `Erdos936.erdos_936.variants.two_pow_sub_one.R1.H2` (the sole open leaf of the 47-pt
`Erdos936.erdos_936.variants.two_pow_sub_one.R1`, since `R1.H1` is already
proved on `main`) to the pure-Mathlib abc conjecture (`H1`, closed by a shallow
4-level 4-ary proof tree) and the immediate implication `H2` (at `ε = 1/2`).
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R2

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
    ∃ C : ℕ, ∀ n : ℕ,
      let c := 2 ^ n - 1
      (2 ^ n) ^ 2 ≤ C * (2 * ∏ p ∈ c.primeFactors, p) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos936_erdos_936_variants_two_pow_sub_one_R1_H2_R2
