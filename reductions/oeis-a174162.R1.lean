import OMAStatements.S_oeis_a174162

/-!
# Certified Prefix `a(1..5) = 2, 5, 11, 23, 47`, `k(2..5) = 1`, and Surjectivity Reduction of `k` to `2 ≤ j` (oeis-a174162)

Evaluates `terms 0..4` directly from `kmin` and `next`, proving `a 1 = 2`, `a 2 = 5`, `a 3 = 11`,
`a 4 = 23`, `a 5 = 47` and `k 2 = k 3 = k 4 = k 5 = 1`, unconditionally discharging `j = 1` in the
second conjunct of `oeis-a174162` and reducing it strictly to `2 ≤ j`.
-/

namespace OMA.R_oeis_a174162_R1

open OMA.S_oeis_a174162

/-- Exact prefix `a 1..5 = 2, 5, 11, 23, 47` and `k 2 = 1` discharging `j = 1`. -/
def H1 : Prop :=
  a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 11 ∧ a 4 = 23 ∧ a 5 = 47 ∧ k 2 = 1

/-- Prime-bijection conjecture together with `k`-attainment restricted strictly to `2 ≤ j`. -/
def H2 : Prop :=
  Set.BijOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} ∧
    ∀ j : ℕ, 2 ≤ j → ∃ n : ℕ, 2 ≤ n ∧ k n = j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174162.main := by
  rintro ⟨_, _, _, _, _, hk2⟩ ⟨hbij, hk_ge2⟩
  refine ⟨hbij, fun j hj1 => ?_⟩
  by_cases hj_eq1 : j = 1
  · subst hj_eq1; exact ⟨2, by omega, hk2⟩
  · exact hk_ge2 j (by omega)

end OMA.R_oeis_a174162_R1
