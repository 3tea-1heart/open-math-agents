import OMAReductions.R_mo_308964_R1

/-!
# Reduction of mo-308964.R1.H1 from `ℚ²` to Primitive Integer Equations

For every prime `7 ≤ p`, clearing denominators in `x ^ p - 1 / 2 = y ^ 2` via
`OMA.R_mo_308964_R1.normalizePoint` and `D ^ p = (2 * b) ^ 2` forces `2 * b = (2 * Z) ^ p` for a
positive integer `Z` with `IsCoprime Y (2 * Z)`, reducing `H1` to the primitive integer equation
`X ^ p = Y ^ 2 + 2 ^ (2 * p - 1) * Z ^ (2 * p)`.
-/

namespace OMA.R_mo_308964_R1_H1_R1

/-- Every rational solution of `x ^ p - 1 / 2 = y ^ 2` (`7 ≤ p` prime) yields a primitive integer triple `(X, Y, Z)`. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    ∀ x y : ℚ, x ^ p - 1 / 2 = y ^ 2 →
      ∃ X Y Z : ℤ, 0 < Z ∧ IsCoprime Y (2 * Z) ∧
        X ^ p = Y ^ 2 + 2 ^ (2 * p - 1) * Z ^ (2 * p)

/-- Nonexistence of primitive integer solutions to `X ^ p = Y ^ 2 + 2 ^ (2 * p - 1) * Z ^ (2 * p)` for primes `7 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 7 ≤ p →
    ¬ ∃ X Y Z : ℤ, 0 < Z ∧ IsCoprime Y (2 * Z) ∧
      X ^ p = Y ^ 2 + 2 ^ (2 * p - 1) * Z ^ (2 * p)

theorem main : H1 → H2 → OMA.R_mo_308964_R1.H1 := by
  intro h1 h2 p hp hp7 ⟨x, y, he⟩
  exact h2 p hp hp7 (h1 p hp hp7 x y he)

end OMA.R_mo_308964_R1_H1_R1
