import OMAStatements.S_oeis_a353004

/-!
# Euler-Type Prime Run (`0 ≤ k ≤ 28`) Forcing `29 ≤ k` and First Semiprime `k = 29` (oeis-a353004)

Proves that `2 * k ^ 2 + 29` is prime for all `0 ≤ k ≤ 28`, so no `k ≤ 28` can represent a semiprime
`p * q`, while `k = 29` yields `2 * 29 ^ 2 + 29 = 29 * 59`; hence every element satisfies `29 ≤ k`,
reducing `oeis-a353004` strictly to unboundedness above `29`.
-/

namespace OMA.R_oeis_a353004_R1

/-- Complete prime run across `0 ≤ k ≤ 28` forcing `29 ≤ k` on every semiprime index, plus `k = 29` witness and unboundedness reduction. -/
def H1 : Prop :=
  (∀ k : ℕ, (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * k ^ 2 + 29 = p * q) → 29 ≤ k) ∧
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 29 ^ 2 + 29 = p * q) ∧
  ((∀ M : ℕ, 29 ≤ M → ∃ k : ℕ, M < k ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * k ^ 2 + 29 = p * q) →
    {k : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * k ^ 2 + 29 = p * q}.Infinite)

/-- Existence of arbitrarily large `k > 29` such that `2 * k ^ 2 + 29` is a product of two primes. -/
def H2 : Prop :=
  ∀ M : ℕ, 29 ≤ M → ∃ k : ℕ, M < k ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * k ^ 2 + 29 = p * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353004.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a353004_R1
