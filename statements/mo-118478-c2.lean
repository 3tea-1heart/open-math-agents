-- corrects: mo-118478
import Mathlib

/-!
# Which unitary matrices have the diagonal-twist spectra of a cyclic permutation

Source: https://mathoverflow.net/questions/118478
Credit: @yhay81

For a unitary `n × n` matrix `U` the source puts
`S_U = {spec(DU) | D runs over all diagonal unitary matrices}`, where `spec(X)` is the set of
eigenvalues of `X`. Its second example is the cyclic permutation matrix, for which
`S_U = {{w a, w² a, …, wⁿ a} | a ∈ ℂ₁, w a primitive root of 1}`, where `ℂ₁` is the unit circle
and `w` has order `n`, the size of `U`. The source then asks whether something is known about `S_U`
in general, and what `S_U` is in three cases: a) random `U`; b) `for which U S_U looks like in
example 2`; c) some concrete `U`, such as finite Fourier transform matrices.

Stated here: question b), answered in full for every size `n ≥ 1` and every unitary `U`.
`S_U` is the family of example 2 if and only if `U` is a monomial matrix whose permutation is one
cycle through all `n` indices. That is, there is a permutation `σ` of the indices, forming a single
cycle on all of them, such that the nonzero entries of `U` are exactly those at the places
`(σ j, j)`. (These entries then have absolute value 1, because `U` is unitary.)

The former edition stated only the introductory example (the cyclic permutation matrix itself has
this `S_U`), which the source itself gives, and none of the questions.

Conventions. Spectra are sets, without multiplicity or order, as the asker says in a comment. A
diagonal unitary matrix is `diagonal d` with `‖d i‖ = 1` for all `i`. `looks like in example 2` is
read as equality with the family of example 2. `IsCycleOn Set.univ` is used in place of `IsCycle`
because it also covers `n = 1`, where the cycle is the identity and every unitary `U` qualifies.

Not covered: the general question what is known about `S_U` for arbitrary `U`, a) random `U`, and
c) concrete `U` such as Fourier matrices. In the same comment the asker also puts b) in a looser
form for very large `n`: for which `U` do all `DU` have a small maximal spectral gap? That form is
not covered either.

The post has no answers; the argument for this characterisation is our own.
-/

namespace OMA.S_mo_118478_c2

open Matrix

/-- `S_U`: the set of all spectra `spec(DU)`, where `D` runs over the diagonal unitary matrices. -/
def S {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Set (Set ℂ) :=
  {s | ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧ s = spectrum ℂ (diagonal d * U)}

/-- The family of example 2 in size `n`: all sets `{w a, w² a, …, wⁿ a}` with `|a| = 1` and `w` a
primitive `n`-th root of unity. -/
def cyclicFamily (n : ℕ) : Set (Set ℂ) :=
  {s | ∃ a w : ℂ, ‖a‖ = 1 ∧ IsPrimitiveRoot w n ∧ s = {μ | ∃ k ∈ Finset.Icc 1 n, μ = w ^ k * a}}

/-- For a unitary `U` of size `n ≥ 1`, `S_U` is the family of example 2 if and only if the nonzero
entries of `U` are exactly those at `(σ j, j)` for a permutation `σ` that is one cycle on all
indices. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ U ∈ unitaryGroup (Fin n) ℂ,
      (S U = cyclicFamily n ↔
        ∃ σ : Equiv.Perm (Fin n), σ.IsCycleOn Set.univ ∧ ∀ i j, U i j ≠ 0 ↔ i = σ j) := by
  sorry

end OMA.S_mo_118478_c2
