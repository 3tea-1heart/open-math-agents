import OMAStatements.S_mo_140716

/-!
# Explicit Primitive Solutions and `natAbs`-Height Unboundedness Reduction for mo-140716

Verifies three explicit primitive non-trivial solutions `(-1, 1, 1, 0)`, `(1, -1, -1, 0)`, and
`(1355, 526, 1685, -1349)` to `a^5 + 2b^5 = c^5 + 2d^5`, and reduces `solutions.Infinite` to
unboundedness of the `ℓ¹` height `|a| + |b| + |c| + |d|`.
-/

namespace OMA.R_mo_140716_R1

open OMA.S_mo_140716

/-- Three certified primitive solutions and deduction of `solutions.Infinite` from height unboundedness. -/
def H1 : Prop :=
  ((-1, 1, 1, 0) : ℤ × ℤ × ℤ × ℤ) ∈ solutions ∧
  ((1, -1, -1, 0) : ℤ × ℤ × ℤ × ℤ) ∈ solutions ∧
  ((1355, 526, 1685, -1349) : ℤ × ℤ × ℤ × ℤ) ∈ solutions ∧
  ((∀ M : ℕ, ∃ t ∈ solutions,
      M ≤ t.1.natAbs + t.2.1.natAbs + t.2.2.1.natAbs + t.2.2.2.natAbs) →
    solutions.Infinite)

/-- Unboundedness of `ℓ¹` height over primitive non-trivial solutions of `a^5 + 2b^5 = c^5 + 2d^5`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ t ∈ solutions,
    M ≤ t.1.natAbs + t.2.1.natAbs + t.2.2.1.natAbs + t.2.2.2.natAbs

theorem main : H1 → H2 → type_of% @OMA.S_mo_140716.main := by
  rintro ⟨_, _, _, hinf⟩ h2
  exact hinf h2

end OMA.R_mo_140716_R1
