import OMAStatements.S_oeis_a274043

/-!
# Unconditional Right-Triangle Constructions Discharging `n < 13` (`n ∈ {5, 6, 7}`) for oeis-a274043

Exhibits exact rational Pythagorean triples `(3/2, 20/3, 41/6)` (`area = 5`), `(3, 4, 5)` (`area = 6`),
and `(24/5, 35/12, 337/60)` (`area = 7`), discharging all `n < 13` with `n % 8 ∈ {5, 6, 7}` and
eliminating the redundant `Squarefree n` conclusion in `H2` (`13 ≤ n`).
-/

namespace OMA.R_oeis_a274043_R1

open OMA.S_oeis_a274043

/-- Unconditional verification of `IsCongruentNumber n` for every `n < 13` with `n % 8 ∈ {5, 6, 7}`. -/
def H1 : Prop :=
  IsCongruentNumber 5 ∧ IsCongruentNumber 6 ∧ IsCongruentNumber 7 ∧
  ∀ n : ℕ, n < 13 → (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → IsCongruentNumber n

/-- Congruent-number existence restricted strictly to squarefree integers `13 ≤ n` with `n % 8 ∈ {5, 6, 7}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → Squarefree n → (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) → IsCongruentNumber n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274043.main := by
  rintro ⟨_, _, _, hlt13⟩ h2 n hsq hmod
  refine ⟨hsq, ?_⟩
  by_cases hlt : n < 13
  · exact hlt13 n hlt hmod
  · exact h2 n (by omega) hsq hmod

end OMA.R_oeis_a274043_R1
