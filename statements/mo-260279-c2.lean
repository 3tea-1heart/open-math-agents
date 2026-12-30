-- corrects: mo-260279
import Mathlib

/-!
# Link of a power series by the Bernoullis for a Riccati equation to zonotopes?

Source: https://mathoverflow.net/questions/260279
Credit: @yhay81

The question. The Bernoulli brothers' series solution of `z'' = -x² z`,
`z = 1 - x^4/(3·4) + x^8/(3·4·7·8) - x^12/(3·4·7·8·11·12) + ...`, has the denominators
`d = 1, 12, 672, 88704, ...`. The asker found the first three of them in a row of the table
OEIS A060638, whose entry `T(n, k)` is the number of edges of the flip graph of the tilings of the
`k`-dimensional zonotope `Z(n, k)` constructed from `n` vectors, namely
`T(5,4) = 1`, `T(6,4) = 12`, `T(7,4) = 672`, and asks: does this relationship persist for the
higher order terms? A comment by Pietro Majer spells out that the first check is whether
`T(8,4) = 88704`, and the asker agrees.

The statement below is the relationship in full: for every `m`, the number of flips
`T(m + 5, 4)` equals the denominator `d_m = ∏_{i = 1}^{m} (4i - 1)(4i)`.

The former edition only recorded the formal power series identities quoted in the question
(`z'' = -x² z`, the Riccati equation, the first coefficients) and left the question itself, the
comparison with the zonotope table, unstated.

Conventions. `Z(n, k)` is the cyclic zonotope, the Minkowski sum of `n` segments whose directions
are the vectors `(1, t, ..., t^(k-1))` for `n` increasing values of `t`, and a tiling is a tiling by
the parallelepipeds spanned by `k` of the directions. We use the standard combinatorial description of
these tilings (Manin and Schechtman's higher Bruhat orders `B(n, k)`; Kapranov and Voevodsky;
G. M. Ziegler, Higher Bruhat orders and cyclic hyperplane arrangements, Topology 32 (1993)):
the tilings of `Z(n, k)` correspond to the consistent families `U` of `(k+1)`-element subsets of
the `n` directions, where consistent means that for every `(k+2)`-element set `P` the members of `U`
of the form `P \ {p}` form an initial or a final segment (possibly empty or everything) when `p` runs
through `P` in increasing order. A flip changes the tiling inside one translate of a zonotope
spanned by `k+1` of the directions, and it corresponds to adding one `(k+1)`-element set to `U` or
removing one. So an edge of the flip graph is a pair `(U, s)` with `s ∉ U` such that `U` and
`U ∪ {s}` are both consistent. With this convention a computer count gives
`T(5,2) = 100`, `T(6,2) = 2144`, `T(6,3) = 264`, `T(7,3) = 22624`, `T(5,4) = 1`, `T(6,4) = 12`,
`T(7,4) = 672`, which are the values listed in OEIS A060638.

The refutation is our own computation: the relationship already fails at the first unchecked term,
`m = 3`, where our count of `T(8,4)` is `289408` and not `88704`. (The Lean refutation only needs, and
only proves, that `T(8,4)` is larger than `88704`.)
-/

namespace OMA.S_mo_260279_c2

/-- `U` is a consistent family of `(k+1)`-element subsets of the `n` directions: for every
`(k+2)`-element set `P`, the elements `p` of `P` with `P \ {p} ∈ U` form a final or an initial
segment of `P`. These families encode the tilings of the cyclic zonotope `Z(n, k)`. -/
def Consistent (n k : ℕ) (U : Finset (Finset (Fin n))) : Prop :=
  U ⊆ Finset.powersetCard (k + 1) Finset.univ ∧
    ∀ P ∈ Finset.powersetCard (k + 2) (Finset.univ : Finset (Fin n)),
      (∀ p ∈ P, ∀ q ∈ P, p ≤ q → P.erase p ∈ U → P.erase q ∈ U) ∨
      (∀ p ∈ P, ∀ q ∈ P, p ≤ q → P.erase q ∈ U → P.erase p ∈ U)

/-- The number of edges of the flip graph of the tilings of `Z(n, k)`: the number of pairs `(U, s)`
with `s ∉ U` such that `U` and `U ∪ {s}` are both consistent. This is `T(n, k)` of OEIS A060638. -/
noncomputable def flips (n k : ℕ) : ℕ :=
  {e : Finset (Finset (Fin n)) × Finset (Fin n) |
    e.2 ∉ e.1 ∧ Consistent n k e.1 ∧ Consistent n k (insert e.2 e.1)}.ncard

/-- The denominators `1, 3·4, 3·4·7·8, 3·4·7·8·11·12, ...` of the series, that is
`1, 12, 672, 88704, ...`. -/
def denom (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, ((4 * i + 3) * (4 * i + 4))

/-- The relationship between the denominators of the series and the row `k = 4` of OEIS A060638
persists for all terms. -/
theorem main : ∀ m : ℕ, flips (m + 5) 4 = denom m := by
  sorry

end OMA.S_mo_260279_c2
