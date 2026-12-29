-- corrects: mo-258258
import Mathlib

/-!
# The number of 0/1 matrices with distinct rows and distinct columns

Source: https://mathoverflow.net/questions/258258
Credit: @yhay81

The first question of the source: how many matrices in `{0,1}^{r × c}` have pairwise distinct rows
and pairwise distinct columns? The theorem gives the exact number for all `r` and `c`, as a single
sum and as a double sum. The former edition only listed the values for five small sizes.

The two formulas are the ones recorded by Max Alekseyev in OEIS A181230, the page to which
Brendan McKay's answer refers. There they are written with signed Stirling numbers of the first
kind; here `Nat.stirlingFirst` is unsigned and the sign is written out (`(-1) ^ (r + i)` has the
same value as `(-1) ^ (r - i)`). The formulas also hold for `r = 0` or `c = 0`, so these sizes are
not excluded.

Not treated: the count of classes up to permutation equivalence, the count with the rank
restricted to exactly `m`, and the asymptotic guess `2 ^ (c * m)` for the real field.
-/

namespace OMA.S_mo_258258_c2

/-- The number of `r × c` matrices with entries in `{0,1}` whose rows are pairwise distinct and
whose columns are pairwise distinct. -/
noncomputable def count (r c : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin r) (Fin c) (Fin 2) //
    Function.Injective M.row ∧ Function.Injective M.col}

theorem main : ∀ r c : ℕ,
    (count r c : ℤ) = (c.factorial : ℤ) * ∑ i ∈ Finset.range (r + 1),
        (-1) ^ (r + i) * (r.stirlingFirst i : ℤ) * ((2 ^ i).choose c : ℤ) ∧
    (count r c : ℤ) = ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (c + 1),
        ((-1) ^ (r + i) * (r.stirlingFirst i : ℤ)) *
          ((-1) ^ (c + j) * (c.stirlingFirst j : ℤ)) * 2 ^ (i * j) := by
  sorry

end OMA.S_mo_258258_c2
