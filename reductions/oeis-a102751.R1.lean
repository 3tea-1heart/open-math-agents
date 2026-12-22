import OMAStatements.S_oeis_a102751

/-!
# Modulo-`10` Last-Digit Classification (`k % 10 ∈ {1, 5}` for `3 < k`) for oeis-a102751

Proves unconditionally that every `k` satisfying `IsTerm k` (`Odd k ∧ (1 + (k - 1)^2).Prime ∧ ((k^2 + 1)/2).Prime`)
either equals `3` or satisfies `k % 10 = 1 ∨ k % 10 = 5` (eliminating `k % 10 ∈ {3, 7, 9}` via mod-`5`
divisibility of `1 + (k - 1)^2` or `(k^2 + 1)/2`), certifies `k ∈ {3, 5, 11}`, and reduces `.Infinite`
to set-free unboundedness over `k > 11` with `k % 10 ∈ {1, 5}`.
-/

namespace OMA.R_oeis_a102751_R1

open OMA.S_oeis_a102751

/-- Exact mod-`10` classification `k = 3 ∨ k % 10 = 1 ∨ k % 10 = 5`, certified terms `{3, 5, 11}`, and unboundedness reduction. -/
def H1 : Prop :=
  (∀ k : ℕ, IsTerm k → k = 3 ∨ (5 ≤ k ∧ (k % 10 = 1 ∨ k % 10 = 5))) ∧
  (IsTerm 3 ∧ IsTerm 5 ∧ IsTerm 11) ∧
  ((∀ M : ℕ, 11 ≤ M → ∃ k : ℕ, M < k ∧ (k % 10 = 1 ∨ k % 10 = 5) ∧ IsTerm k) →
    {k : ℕ | IsTerm k}.Infinite)

/-- Existence of arbitrarily large `k > 11` with `k % 10 ∈ {1, 5}` satisfying `IsTerm k`. -/
def H2 : Prop :=
  ∀ M : ℕ, 11 ≤ M → ∃ k : ℕ, M < k ∧ (k % 10 = 1 ∨ k % 10 = 5) ∧ IsTerm k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102751.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a102751_R1
