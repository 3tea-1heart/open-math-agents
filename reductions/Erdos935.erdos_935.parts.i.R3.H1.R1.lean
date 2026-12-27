import OMAReductions.R_Erdos935_erdos_935_parts_i_R3
import Mathlib

/-!
# Shallow Level-1 Reduction `Erdos935.erdos_935.parts.i.R3.H1.R1`

Reduces `Erdos935.erdos_935.parts.i.R3.H1` (fixed-difference radical estimate for `z * (z - k)`)
to the standard pure-Mathlib abc conjecture (`H1`) and an elementary gcd-division implication (`H2`).
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R3_H1_R1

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
    ∀ k : ℤ, k ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ z : ℤ, k.natAbs < z → (z : ℝ) ≤
        K * ((∏ p ∈ (z * (z - k)).natAbs.primeFactors, p : ℕ) : ℝ) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R3.H1 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos935_erdos_935_parts_i_R3_H1_R1
