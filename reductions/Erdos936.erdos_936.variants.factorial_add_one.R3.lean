import FormalConjectures.ErdosProblems.«936»
import Mathlib

/-!
# Shallow Level-1 Reduction `Erdos936.erdos_936.variants.factorial_add_one.R3`

Reduces `Erdos936.erdos_936.variants.factorial_add_one` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3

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
    Erdos936.EventuallyNotPowerful (fun n => n.factorial + 1)

theorem main : H1 → H2 → type_of% @Erdos936.erdos_936.variants.factorial_add_one :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3
