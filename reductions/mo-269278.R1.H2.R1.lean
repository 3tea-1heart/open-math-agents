import OMAReductions.R_mo_269278_R1

/-!
# Strict Area Bounds `0 < area x < 1 / 2` and Hypotenuse Parity for mo-269278.R1.H2

For every rational parameter `1 < x`, `(x - 1)^2 ≠ 2` in `ℚ` implies `(x^2 - 2x - 1)^2 > 0`,
giving `0 < area x` and `2 * area x < 1`. Consequently any witness `(x, y, a, b, c)` to
`mo-269278.R1.H2` also satisfies `2 ≤ a`, `0 < b`, `Odd b`, and `3 ≤ c`.
-/

namespace OMA.R_mo_269278_R1_H2_R1

open OMA.S_mo_269278

/-- Rational right-triangle area bounds `0 < area x ∧ 2 * area x < 1` (`1 < x`) and leg/hypotenuse parity. -/
def H1 : Prop :=
  (∀ x : ℚ, 1 < x → 0 < area x ∧ 2 * area x < 1) ∧
  ∀ a b c : ℕ, 0 < a → a < c ^ 2 → Even a → Odd c → a ^ 2 + b ^ 2 = c ^ 4 →
    2 ≤ a ∧ 0 < b ∧ Odd b ∧ 3 ≤ c

/-- Area-sum search equipped with `0 < area x < 1/2`, `2 ≤ a`, `0 < b`, `Odd b`, and `3 ≤ c`. -/
def H2 : Prop :=
  (∀ x : ℚ, 1 < x → 0 < area x ∧ 2 * area x < 1) →
  ∃ x y : ℚ, 1 < x ∧ 1 < y ∧
    ∃ a b c : ℕ, 2 ≤ a ∧ 0 < b ∧ 3 ≤ c ∧ a < c ^ 2 ∧ a.Coprime c ∧
      Even a ∧ Odd b ∧ Odd c ∧ a ^ 2 + b ^ 2 = c ^ 4 ∧
      2 * (area x + area y) * (c : ℚ) ^ 2 = a

theorem main : H1 → H2 → OMA.R_mo_269278_R1.H2 := by
  rintro ⟨harea, _⟩ h2
  obtain ⟨x, y, hx, hy, a, b, c, ha2, _, _, hlt, hcop, hev, _, hod, heq, hprod⟩ := h2 harea
  exact ⟨x, y, hx, hy, a, b, c, by omega, hlt, hcop, hev, hod, heq, hprod⟩

end OMA.R_mo_269278_R1_H2_R1
