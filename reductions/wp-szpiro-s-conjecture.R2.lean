import OMAStatements.S_wp_szpiro_s_conjecture
import Mathlib

/-!
# Shallow Level-1 Reduction `wp-szpiro-s-conjecture.R2`

Reduces `wp-szpiro-s-conjecture` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_wp_szpiro_s_conjecture_R2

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
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) → (W.Δ.natAbs : ℝ) ≤ C * (OMA.S_wp_szpiro_s_conjecture.N W : ℝ) ^ (6 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_wp_szpiro_s_conjecture.main :=
  fun h1 h2 => h2 h1

end OMA.R_wp_szpiro_s_conjecture_R2
