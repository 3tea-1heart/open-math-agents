import OMAStatements.S_oeis_a331921_c2

/-!
# Reduction of A331921 by small cyclic group cases

Splits `OMA.S_oeis_a331921_c2.main` into:
* `H1`: `n = 1` and `n = 2` (stabilize at the trivial group `C_1`).
* `H2`: `n = 3, 4, 6` (`Aut(C_n) ≃* C_2`, stabilizing at `C_1`).
* `H3`: all remaining `n >= 1`.
-/

namespace OMA.R_oeis_a331921_c2_R1

open OMA.S_oeis_a331921_c2

/-- `H1`: stabilization for `n = 1` and `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 2) → ∃ m : ℕ, Iso (tower n (m + 1)) (tower n m)

/-- `H2`: stabilization for `n = 3, 4, 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 3 ∨ n = 4 ∨ n = 6) → ∃ m : ℕ, Iso (tower n (m + 1)) (tower n m)

/-- `H3`: stabilization for all remaining `n >= 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ ({1, 2, 3, 4, 6} : Finset ℕ) →
    ∃ m : ℕ, Iso (tower n (m + 1)) (tower n m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a331921_c2.main := by
  intro h1 h2 h3 n hn
  by_cases h12 : n = 1 ∨ n = 2
  · exact h1 n h12
  by_cases h346 : n = 3 ∨ n = 4 ∨ n = 6
  · exact h2 n h346
  apply h3 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end OMA.R_oeis_a331921_c2_R1
