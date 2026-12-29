import OMAStatements.S_oeis_a351413_c2

/-!
# Reduction of A351413 separating orders 1 and 2

Splits `OMA.S_oeis_a351413_c2.main` into:
* `H1`: order `2 ^ 0 = 1`.
* `H2`: order `2 ^ 1 = 2` (maximum number of stable matchings is `2`, achieved by a Latin instance).
* `H3`: orders `2 ^ j` with `j >= 2`.
-/

namespace OMA.R_oeis_a351413_c2_R1

open OMA.S_oeis_a351413_c2

/-- `H1`: the claim holds for `j = 0` (order `1`). -/
def H1 : Prop :=
  ∀ I : Instance (2 ^ 0), ∃ L : Instance (2 ^ 0), IsLatin L ∧ numStable I ≤ numStable L

/-- `H2`: the claim holds for `j = 1` (order `2`). -/
def H2 : Prop :=
  ∀ I : Instance (2 ^ 1), ∃ L : Instance (2 ^ 1), IsLatin L ∧ numStable I ≤ numStable L

/-- `H3`: the claim holds for all `j >= 2`. -/
def H3 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ I : Instance (2 ^ j),
    ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351413_c2.main := by
  intro h1 h2 h3 j I
  match j with
  | 0 => exact h1 I
  | 1 => exact h2 I
  | j + 2 => exact h3 (j + 2) (by omega) I

end OMA.R_oeis_a351413_c2_R1
