import OMAReductions.R_opg_the_large_sets_conjecture_R1

/-!
# Color-Monotonicity and Dyadic Reduction for the Large Sets Conjecture (`R1.H2`)

Unconditionally proves color-count monotonicity (`r₁ ≤ r₂ → IsLarge L r₂ → IsLarge L r₁`),
discharging `r = 1` and `r = 2` directly from `IsLarge L 2` and reducing `∀ r > 0, IsLarge L r`
to powers of two `r = 2 ^ m` (`m ≥ 2`). Splits into:
- `H1`: the first doubling step `IsLarge L 4` (covering `r = 3, 4`);
- `H2`: higher dyadic color counts `∀ m ≥ 3, IsLarge L (2 ^ m)`.
-/

namespace OMA.R_opg_the_large_sets_conjecture_R1_H2_R2

open OMA.S_opg_the_large_sets_conjecture

private lemma isLarge_mono {L : Set ℕ} {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (h : IsLarge L r₂) :
    IsLarge L r₁ := by
  intro f m
  obtain ⟨a, d, ha, hd, hmono⟩ := h (fun n => Fin.castLE hle (f n)) m
  refine ⟨a, d, ha, hd, fun i hi => ?_⟩
  exact Fin.castLE_injective hle (hmono i hi)

/-- First doubling step: every 2-large set with no full multiple progression is 4-large. -/
def H1 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) → IsLarge L 2 →
    IsLarge L 4

/-- Higher dyadic color counts: every 2-large set with no full multiple progression is `2^m`-large
for all `m ≥ 3`. -/
def H2 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) → IsLarge L 2 →
    ∀ m : ℕ, 3 ≤ m → IsLarge L (2 ^ m)

theorem main : H1 → H2 → OMA.R_opg_the_large_sets_conjecture_R1.H2 := by
  intro h1 h2 L hL hnomult h2L r hr
  by_cases hr2 : r ≤ 2
  · exact isLarge_mono hr2 h2L
  · by_cases hr4 : r ≤ 4
    · exact isLarge_mono hr4 (h1 L hL hnomult h2L)
    · exact isLarge_mono Nat.lt_two_pow_self.le (h2 L hL hnomult h2L r (by omega))

end OMA.R_opg_the_large_sets_conjecture_R1_H2_R2
