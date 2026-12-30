import OMAStatements.S_mo_255524

/-!
# Small-Factorial Exhaustion (`n ≤ 6`) for `σ(n! - 1) = m^2` in mo-255524

Direct evaluation of `σ(n! - 1)` for `1 ≤ n ≤ 6` (`0, 1, 6, 24, 144, 720`) proves unconditionally
that `(1, 2)` and `(12, 5)` are the only positive integer solutions with `n ≤ 6`, reducing
`mo-255524` strictly to `7 ≤ n`.
-/

namespace OMA.R_mo_255524_R1

open ArithmeticFunction

/-- Absence of positive solutions to `σ(n! - 1) = m^2` for `n ≤ 6` other than `(1, 2)` and `(12, 5)`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → n ≤ 6 →
    (m, n) ≠ (12, 5) → (m, n) ≠ (1, 2) →
    sigma 1 (n.factorial - 1) ≠ m ^ 2

/-- Existence of a solution `(m, n)` to `σ(n! - 1) = m^2` in the range `7 ≤ n`. -/
def H2 : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 7 ≤ n ∧ sigma 1 (n.factorial - 1) = m ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_255524.main := by
  rintro _ ⟨m, n, hm, hn7, heq⟩
  refine ⟨m, n, hm, by omega, ?_, ?_, heq⟩
  · intro h; have : n = 5 := congrArg Prod.snd h; omega
  · intro h; have : n = 2 := congrArg Prod.snd h; omega

end OMA.R_mo_255524_R1
