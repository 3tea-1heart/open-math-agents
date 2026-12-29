-- corrects: oeis-a395616
import Mathlib

/-!
# A395616: cyclic permutations sigma of Z/2^n with sigma(i+1) in {2 sigma(i), 2 sigma(i) + 1}

Source: https://oeis.org/A395616
Credit: @esracummings31-blip

`a(n)` is the number of permutations `σ` of `ℤ/2^n` that consist of a single cycle of length `2^n`
and satisfy `σ(i+1) ∈ {2σ(i), 2σ(i) + 1}` for all `i`. The question: is `a(n) > 0` for every
`n ≥ 1`?

What changed: the original statement joined this with the second question, whether
`a(n)/A016031(n)` tends to 1. A proof that `a(n) > 0` would not have been enough.

## Conventions

* "A single cycle of length `2^n`" is `σ.IsCycle` together with `σ.support = univ`. The data
  1, 1, 2, 16 for `n = 1, ..., 4` are recovered.

## Not covered

The second question, `a(n)/A016031(n) → 1`.
-/

namespace OMA.S_oeis_a395616_c2

/-- The defining property: `σ` is a cyclic permutation of `ZMod (2^n)` (one cycle through all
`2^n` residues) and `σ (i + 1) ∈ {2 σ(i), 2 σ(i) + 1}` for all `i`. -/
def Good (n : ℕ) (σ : Equiv.Perm (ZMod (2 ^ n))) : Prop :=
  σ.IsCycle ∧ σ.support = Finset.univ ∧
    ∀ i : ZMod (2 ^ n), σ (i + 1) = 2 * σ i ∨ σ (i + 1) = 2 * σ i + 1

/-- A395616. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {σ : Equiv.Perm (ZMod (2 ^ n)) // Good n σ}

/-- For every `n ≥ 1` there is such a permutation. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a395616_c2
