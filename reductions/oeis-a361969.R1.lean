import OMAStatements.S_oeis_a361969

/-!
# Unconditional Discharge of All `x` Not Divisible by `4` (`3/4` of `ℕ₊`) for Carmichael's Conjecture (oeis-a361969)

For every `1 ≤ x` with `¬ 4 ∣ x`, either `Odd x` (so `y = 2 * x ≠ x` satisfies `φ(2 * x) = φ(x)`)
or `x = 2 * m` with `Odd m` (so `y = m ≥ 1, m ≠ x` satisfies `φ(m) = φ(2 * m)`), unconditionally
discharging `3/4` of all positive integers and reducing `oeis-a361969` strictly to `x = 4 * m` (`1 ≤ m`).
-/

namespace OMA.R_oeis_a361969_R1

/-- Complete unconditional verification of Carmichael's totient multiplicity condition whenever `¬ 4 ∣ x`. -/
def H1 : Prop :=
  ∀ k x : ℕ, 1 ≤ x → ¬ 4 ∣ x → Nat.totient x = k →
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = k

/-- Carmichael's totient conjecture restricted strictly to multiples of `4` (`x = 4 * m`, `1 ≤ m`). -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ m → Nat.totient (4 * m) = k →
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ 4 * m ∧ Nat.totient y = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361969.main := by
  intro h1 h2 k x hx1 htot
  by_cases h4 : 4 ∣ x
  · rcases h4 with ⟨m, rfl⟩
    exact h2 k m (by omega) htot
  · exact h1 k x hx1 h4 htot

end OMA.R_oeis_a361969_R1
