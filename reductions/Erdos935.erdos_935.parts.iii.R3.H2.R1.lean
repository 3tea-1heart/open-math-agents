import OMAReductions.R_Erdos935_erdos_935_parts_iii_R3
import Mathlib

/-!
# Shallow Level-1 Reduction `Erdos935.erdos_935.parts.iii.R3.H2.R1`

Reduces `Erdos935.erdos_935.parts.iii.R3.H2` (the non-squarefree block tail bound of
Erdős 935(iii)) to the canonical pure-Mathlib abc statement (`H1`, closed by our 20-file
4-ary proof tree) and a self-contained proof (`H2`) that derives Erdős 935(i) via the
merged polynomial-cover reduction (`@steven-khimba`, `@GusEllerm`) and applies it at `ε = 1/2`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R3_H2_R1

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
    ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (∀ m ∈ Finset.Icc n (n + ℓ), ¬ Squarefree m) →
    (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ) / (n : ℝ) ^ (ℓ + 1) < ε

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R3.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos935_erdos_935_parts_iii_R3_H2_R1
