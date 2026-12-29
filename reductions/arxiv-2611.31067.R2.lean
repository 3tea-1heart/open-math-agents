import OMAStatements.S_arxiv_2611_31067
import Mathlib

/-!
# Mod-6 Parity Split of Ternary Complementary Periodic Autocorrelation Pairs (arxiv-2611.31067)

Splits existence of ternary sequences `A, B : ZMod L → ℂ` with autocorrelation sum `-2`
for `L ≥ 2`, `L ≡ 2 [MOD 3]` into even lengths `L ≡ 2 [MOD 6]` and odd lengths `L ≡ 5 [MOD 6]`.
-/

namespace OMA.R_arxiv_2611_31067_R2

open OMA.S_arxiv_2611_31067

/-- Even lengths `L ≥ 2` with `L ≡ 2 [MOD 6]`. -/
def H1 : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L → L % 6 = 2 →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i) ^ 3 = 1 ∧ (B i) ^ 3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

/-- Odd lengths `L ≥ 5` with `L ≡ 5 [MOD 6]`. -/
def H2 : Prop :=
  ∀ (L : ℕ) [NeZero L], 5 ≤ L → L % 6 = 5 →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i) ^ 3 = 1 ∧ (B i) ^ 3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_31067.main := by
  intro h1 h2 L _ hL hmod3
  rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact h1 (k + k) hL (by omega)
  · exact h2 (2 * k + 1) (by omega) (by omega)

end OMA.R_arxiv_2611_31067_R2
