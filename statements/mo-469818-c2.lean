-- corrects: mo-469818
import Mathlib

/-!
# Unitary pairs annihilating the generalized Pauli matrices

Source: https://mathoverflow.net/questions/469818
Credit: @yhay81

The question considers the map `φ(P) = U₁† P U₁ + U₂† P U₂`, where `U₁, U₂` are unitary `n × n`
matrices and `P` runs through the generalized Pauli matrices without the identity, and asks to
characterize the `Uᵢ` with `φ(P) = 0`. In the comments the asker makes this precise: the matrices are
meant in the Sylvester (clock and shift) form, and the task is to find the properties that the `Uᵢ`
must have for the map to send *every* non-identity Pauli element to `0`.

Conventions: `X` is the shift matrix `e_j ↦ e_{j+1}` (indices modulo `n`), `Z` is the clock matrix
`e_j ↦ ω^j e_j` with `ω = exp(2πi/n)`, and the Pauli elements are `X^a Z^b` with `0 ≤ a, b < n`; the
identity is `a = b = 0`. Other normalizations multiply `X^a Z^b` by a nonzero scalar; this changes
neither the condition `φ(P) = 0` nor which matrices commute with `P`. The size `n = 1` is excluded,
since then there is no non-identity element.

The theorem settles the stated goal, to characterize these `Uᵢ`, for every `n ≥ 2`, in both readings.

1. All Pauli elements at once (the reading of the asker's comment): no pair of unitary matrices
   satisfies `φ(P) = 0` for every non-identity Pauli element `P`.
2. One fixed Pauli element `P = X^a Z^b ≠ I`: a pair with `φ(P) = 0` exists if and only if
   `n / gcd(a, b, n)` is even.
3. One fixed Pauli element, all solutions: `φ(P) = 0` holds for unitary `U₁, U₂` if and only if
   `U₁ = C X^r Z^s U₂` for some unitary `C` commuting with `P` and some exponents `r, s` with
   `a s - b r ≡ n / 2` modulo `n` (written below without division, as
   `2 (a s - b r) ≡ n` modulo `2 n`). For odd `n` this congruence has no solution, in agreement with
   part 2.

What was wrong with the former edition: it only contained the impossibility for odd `n` and the
impossibility of a simultaneous solution for `n = 2`; it said nothing about even `n ≥ 4`, and gave no
characterization for a single `P`.

Relation to the discussion. A comment under the question, by the author of the posted answer,
already says without proof that `φ(P) = 0` cannot hold for all `P`; this is part 1. The posted answer
observes that `φ(P) = 0` is impossible for odd `n` by comparing determinants, which agrees with
part 2. It also says that for even `n` it is certainly possible, and for `n = 2` it proposes any `U₁`
together with `U₂ = U₁ J`, where `J = [[0, 1], [-1, 0]]`. For all Pauli elements at once this is not
correct, by part 1: for `U₁ = 1` it gives `φ(X) = φ(Z) = 0`, but `φ(X Z) = 2 X Z ≠ 0`, because `J`
commutes with `X Z = [[0, -1], [1, 0]]`. For other `U₁` it can fail already at `X`, for example for
`U₁ = diag(1, i)`; in the order `U₂ = J U₁` it works at `X` and at `Z` for every `U₁`. For a single `P`
part 2 says exactly when a pair exists.

The comments and the answer already reduce `φ(P) = 0` to the statement that a unitary conjugation
sends `P` to `-P`. For part 1: if `φ` vanishes at `X`, `Z` and `X Z`, multiplicativity of conjugation
gives `U₁† X Z U₁ = U₂† X Z U₂`, so `2 U₁† X Z U₁ = 0`, which is absurd. For parts 2
and 3 one uses `Z X = ω X Z` and the fact that a power of `P` with exponent `n / gcd(a, b, n)` is a
nonzero scalar matrix.

Not treated here: the question whether adjoint representations can be added and in which space
`Ad_{g₁*} + Ad_{g₂*}` lives; the two approaches that the asker sketches, through the exponential map
and left-invariant vector fields and through a conjugation representation on `SL(n)`; and sums with
more than two terms, which the asker mentions in a comment under the answer. This edition settles the
stated goal, the characterization of the `Uᵢ` with `φ(P) = 0`.
-/

namespace OMA.S_mo_469818_c2

open Matrix

/-- The primitive `n`-th root of unity `ω = exp(2πi/n)`. -/
noncomputable def omega (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- The Sylvester shift matrix `X : e_j ↦ e_{j+1}`. -/
def shift (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- The Sylvester clock matrix `Z : e_j ↦ ω^j e_j`. -/
noncomputable def clock (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal fun j => omega n ^ j.val

/-- The generalized Pauli matrix `X^a Z^b`. -/
noncomputable def pauli (n : ℕ) [NeZero n] (a b : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  shift n ^ a * clock n ^ b

/-- The map `φ(P) = U₁† P U₁ + U₂† P U₂`. -/
noncomputable def phi {n : ℕ} [NeZero n] (U₁ U₂ P : Matrix (ZMod n) (ZMod n) ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  U₁ᴴ * P * U₁ + U₂ᴴ * P * U₂

/-- Part 1: no unitary pair kills all non-identity Pauli matrices. Part 2: for which single
non-identity Pauli matrices a unitary pair exists. Part 3: all unitary pairs for a single one. -/
theorem main : ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    (¬ ∃ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ unitaryGroup (ZMod n) ℂ,
      ∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) → phi U₁ U₂ (pauli n a b) = 0) ∧
    (∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) →
      ((∃ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∃ U₂ ∈ unitaryGroup (ZMod n) ℂ,
          phi U₁ U₂ (pauli n a b) = 0) ↔
        Even (n / Nat.gcd (Nat.gcd a b) n))) ∧
    (∀ a b : Fin n, ¬ ((a : ℕ) = 0 ∧ (b : ℕ) = 0) →
      ∀ U₁ ∈ unitaryGroup (ZMod n) ℂ, ∀ U₂ ∈ unitaryGroup (ZMod n) ℂ,
        (phi U₁ U₂ (pauli n a b) = 0 ↔
          ∃ r s : ℕ, 2 * ((a : ℤ) * s - (b : ℤ) * r) ≡ n [ZMOD 2 * n] ∧
            ∃ C ∈ unitaryGroup (ZMod n) ℂ, C * pauli n a b = pauli n a b * C ∧
              U₁ = C * pauli n r s * U₂)) := by
  sorry

end OMA.S_mo_469818_c2
