import OMAReductions.R_DirichletCharacter_simple_prop_lt_R3

/-!
Split H1 at M = 300.
-/

namespace OMA.R_DirichletCharacter_simple_prop_lt_R3_H1_R1

open ZetaZeros Filter Asymptotics Finset

def H1 : Prop :=
  ∀ (M : ℕ), M ≤ 300 → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 →
      0 < z.re → z.re < 1 → z.re = 1 / 2

def H2 : Prop :=
  ∀ (M : ℕ), 300 < M → ∀ [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 →
      0 < z.re → z.re < 1 → z.re = 1 / 2

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R3.H1 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_DirichletCharacter_simple_prop_lt_R3_H1_R1
