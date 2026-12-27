import OMAStatements.S_mo_222130
import Mathlib

/-!
# Shallow Level-1 Reduction `mo-222130.R3`

Reduces `mo-222130` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_mo_222130_R3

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
    ∀ (S : Finset ℕ) (ε : ℝ), (∀ p ∈ S, Nat.Prime p) → 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ |
        0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
        a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
        (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_222130.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_222130_R3
