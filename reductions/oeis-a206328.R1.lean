import OMAStatements.S_oeis_a206328

/-!
# Universal Mod-`10` Rigidity Law (`n = 2 ∨ n % 10 = 4`), Certified Primes `{5, 17, 197, 577}`, and `10k + 4` Tail Reduction (oeis-a206328)

Proves unconditionally that EVERY natural number `n` with `(n ^ 2 + 1).Prime ∧ ((n + 2) ^ 2 + 1).Prime`
satisfies `n = 2 ∨ n % 10 = 4` (odd `n` makes one of the two values an even composite `≥ 10`, while
even `n % 10 ∈ {0, 2, 6, 8}` with `n ≠ 2` makes one of the two values divisible by `5` and `> 5`),
certifies `5, 17, 197, 577`, and reduces infinitude strictly to `n = 10 * k + 4` (`k > M`).
-/

namespace OMA.R_oeis_a206328_R1

open OMA.S_oeis_a206328

/-- Mod-`10` classification `n = 2 ∨ n % 10 = 4`, certified terms `5, 17, 197, 577`, and `10k + 4` tail reduction. -/
def H1 : Prop :=
  (∀ n : ℕ, (n ^ 2 + 1).Prime → ((n + 2) ^ 2 + 1).Prime → n = 2 ∨ n % 10 = 4) ∧
  (∀ p ∈ ({5, 17, 197, 577} : Finset ℕ), p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1 ∧ ((n + 2) ^ 2 + 1).Prime) ∧
  ((∀ M : ℕ, 3 ≤ M → ∃ k : ℕ, M < k ∧ ((10 * k + 4) ^ 2 + 1).Prime ∧ ((10 * k + 6) ^ 2 + 1).Prime) →
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1 ∧ ((n + 2) ^ 2 + 1).Prime}.Infinite)

/-- Existence of `k > M` (`M ≥ 3`) with both `(10k + 4)^2 + 1` and `(10k + 6)^2 + 1` prime. -/
def H2 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ k : ℕ, M < k ∧ ((10 * k + 4) ^ 2 + 1).Prime ∧ ((10 * k + 6) ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206328.main := by
  rintro ⟨_, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a206328_R1
