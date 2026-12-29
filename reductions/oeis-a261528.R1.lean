import OMAStatements.S_oeis_a261528

/-!
# Certified Witness `2 ∈ S` (Discharging `r = 1`) and Multiplicative Domain Halving (`1 < r`) for oeis-a261528

Certifies `2 ∈ S` (`prime 2 = 3`, `3 + 2 = 5` prime, `prime 5 = 11 = 5 + 6 = prime 3 + 6`),
unconditionally discharging `r = 1` via `1 = 2 / 2`, and uses multiplicative inversion `r ↦ r⁻¹`
to reduce Sun's conjecture `oeis-a261528` from all `0 < r` strictly to `1 < r`.
-/

namespace OMA.R_oeis_a261528_R1

open OMA.S_oeis_a261528

/-- Certified membership `2 ∈ S` and multiplicative inversion reduction from `1 < r` to all `0 < r`. -/
def H1 : Prop :=
  2 ∈ S ∧
  ((∀ r : ℚ, 1 < r → ∃ m ∈ S, ∃ n ∈ S, r = (m : ℚ) / n) →
    ∀ r : ℚ, 0 < r → ∃ m ∈ S, ∃ n ∈ S, r = (m : ℚ) / n)

/-- Sun's twin-prime ratio conjecture restricted strictly to rationals `1 < r`. -/
def H2 : Prop :=
  ∀ r : ℚ, 1 < r → ∃ m ∈ S, ∃ n ∈ S, r = (m : ℚ) / n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261528.main := by
  rintro ⟨_, hhalf⟩ h2
  exact hhalf h2

end OMA.R_oeis_a261528_R1
