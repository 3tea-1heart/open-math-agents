import OMAReductions.R_Erdos425_erdos_425_parts_ii_R3

/-!
# Pairwise Multiplicative Sidon Split (`r = 2` vs. `3 ≤ r`) for `Erdos425.erdos_425.parts.ii.R3.H2`

Splits the smooth-number multiplicative Sidon estimate `Erdos425.erdos_425.parts.ii.R3.H2` cleanly
between the classical pairwise distinct-products regime `r = 2` (exponent `α = 3/4`) and higher
product orders `3 ≤ r`:
- `H1`: pairwise distinct products (`r = 2`, `α = 3 / 4`);
- `H2`: higher-order distinct `r`-products (`3 ≤ r`).
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R3_H2_R1

open Filter

/-- Pairwise distinct products (`r = 2`, exponent `α = 3 / 4`) on smooth integers. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let α : ℝ := ((2 : ℝ) + 1) / (2 * (2 : ℕ))
    let b : ℕ := ⌊(n : ℝ) ^ (α / 2)⌋₊
    let t := min n (max b (n / (b + 1)))
    ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct 2 B →
      (∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ t) →
      (B.card : ℝ) ≤ (Nat.primeCounting t : ℝ) + C * (n : ℝ) ^ α

/-- Higher-order distinct `r`-products (`3 ≤ r`) on smooth integers. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let α : ℝ := ((r : ℝ) + 1) / (2 * r)
    let b : ℕ := ⌊(n : ℝ) ^ (α / 2)⌋₊
    let t := min n (max b (n / (b + 1)))
    ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r B →
      (∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ t) →
      (B.card : ℝ) ≤ (Nat.primeCounting t : ℝ) + C * (n : ℝ) ^ α

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R3.H2 := by
  intro h2 hge3 r hr
  by_cases hr2 : r = 2
  · subst hr2
    exact h2
  · exact hge3 r (by omega)

end OMA.R_Erdos425_erdos_425_parts_ii_R3_H2_R1
