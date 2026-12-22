import OMAStatements.S_oeis_a256835

/-!
# Parity and `7`-Divisibility Sieve (`n = 2 * m ∧ ¬ 7 ∣ m`) for `n^2 + 2401` Primes (oeis-a256835)

Since `2401 = 7 ^ 4` is odd and divisible by `7`, every `(n ^ 2 + 2401).Prime` satisfies
`∃ m, n = 2 * m ∧ ¬ 7 ∣ m ∧ 2 ≤ m` (eliminating `8/14` of residue classes modulo `14` and `n = 2`
since `2^2 + 2401 = 2405 = 5 * 481`), certifies `n = 4` (`2417`) and `n = 6` (`2437`), and reduces
`a256835Set.Infinite` to set-free unboundedness.
-/

namespace OMA.R_oeis_a256835_R1

open OMA.S_oeis_a256835

/-- Modulo-`14` characterization `n = 2 * m ∧ ¬ 7 ∣ m ∧ 2 ≤ m`, certified primes `{2417, 2437}`, and unboundedness reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, (n ^ 2 + 2401).Prime → ∃ m : ℕ, n = 2 * m ∧ ¬ 7 ∣ m ∧ 2 ≤ m) ∧
  (2417 ∈ a256835Set ∧ 2437 ∈ a256835Set) ∧
  ((∀ M : ℕ, 3 ≤ M → ∃ m : ℕ, M < m ∧ ¬ 7 ∣ m ∧ (4 * m ^ 2 + 2401).Prime) → a256835Set.Infinite)

/-- Existence of arbitrarily large `m > 3` (`¬ 7 ∣ m`) with `(4 * m ^ 2 + 2401).Prime`. -/
def H2 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ m : ℕ, M < m ∧ ¬ 7 ∣ m ∧ (4 * m ^ 2 + 2401).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256835.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a256835_R1
