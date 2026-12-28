import OMAReductions.R_Erdos367_erdos_367_parts_i_R3_H2_R1
import Mathlib

/-!
# Shallow Level-1 Reduction `Erdos367.erdos_367.parts.i.R3.H2.R1.H2.R1`

Reduces `Erdos367.erdos_367.parts.i.R3.H2.R1.H2` (window radical bound for `k` consecutive integers)
to the standard pure-Mathlib abc conjecture (`H1`) and a self-contained implication (`H2`) using
the Belyi-polynomial covering certificate of `Erdos935.erdos_935.parts.i.R3` (`@steven-khimba`,
`@GusEllerm`).
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1_H2_R2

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
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (∏ m ∈ Finset.Ico n (n + k), m) ^ (2 * (j + 1)) ≤
        (∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p) ^ (2 * (j + 1)) *
          n ^ (2 * (j + 1) + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1_H2_R2
