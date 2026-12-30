-- corrects: mo-36260
import Mathlib

/-!
# The number of zeros of a quadratic form over a prime field

Source: https://mathoverflow.net/questions/36260
Credit: @yhay81

The source asks what is known about the roots of a quadratic form in several variables over the
field with `p` elements, and says that the interest is mainly in counting them. This edition states
the exact number of zeros, the zero vector included, of every quadratic form `Q` in `n ≥ 1`
variables, for every prime `p`. The two groups of variables in the source are taken as one list, as
KConrad suggests in a comment.

The former edition stated only that the number of zeros is an average of additive character sums.
That identity holds for every function into the field and does not evaluate the number.

* `p` odd. `Q` has a diagonal form `∑ w i * x i ^ 2` (KConrad recalls this in a comment).
  Let `r` be the number of nonzero `w i` and `d` their product. The number of zeros is
  `p ^ (n - 1)` for `r` odd, and `p ^ (n - 1) + χ ((-1) ^ (r / 2) * d) * (p - 1) * p ^ (n - r / 2 - 1)`
  for `r` even, where `χ` is the quadratic character. This holds for every diagonal form of `Q`.
* `p = 2`. After a linear change of variables `Q` is
  `∑ i, (a i * x i ^ 2 + x i * y i + b i * y i ^ 2) + ∑ j, c j * z j ^ 2`, with `k` pairs `x i, y i`.
  The number of zeros is `2 ^ (n - 1)` if some `c j` is nonzero, and otherwise
  `2 ^ (n - 1) + (-1) ^ s * 2 ^ (n - k - 1)`, where `s` is the number of `i` with `a i * b i ≠ 0`.
  This holds for every such form of `Q`.

KConrad's comments refer to Ireland and Rosen (Chapter 8 Section 7, and Chapter 10 Section 3
Theorem 2) for counts of this kind.

`Q` may be degenerate or zero. For `n ≥ 1` no subtraction in the exponents is truncated.
Not treated: a characterization of the solutions or a relation between them, and the request for an
introductory text on quadratic and modular forms.
-/

namespace OMA.S_mo_36260_c2

/-- The number of zeros of `Q`, the zero vector included. -/
def numZeros {p n : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin n → ZMod p)) : ℕ :=
  Fintype.card {v : Fin n → ZMod p // Q v = 0}

/-- The number of nonzero coefficients of a diagonal form. -/
def diagRank {p n : ℕ} (w : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter fun i => w i ≠ 0).card

/-- The product of the nonzero coefficients of a diagonal form. -/
def diagDisc {p n : ℕ} (w : Fin n → ZMod p) : ZMod p :=
  ∏ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i

/-- A linear change of variables turns `Q` into
`∑ i, (a i * x i ^ 2 + x i * y i + b i * y i ^ 2) + ∑ j, c j * z j ^ 2`. -/
def HasPairForm {p n k m : ℕ} (Q : QuadraticForm (ZMod p) (Fin n → ZMod p))
    (a b : Fin k → ZMod p) (c : Fin m → ZMod p) : Prop :=
  ∃ e : (Fin n → ZMod p) ≃ₗ[ZMod p]
      (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin m → ZMod p),
    ∀ v, Q v =
      ∑ i, (a i * (e v).1 i ^ 2 + (e v).1 i * (e v).2.1 i + b i * (e v).2.1 i ^ 2) +
        ∑ j, c j * (e v).2.2 j ^ 2

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
    ∀ Q : QuadraticForm (ZMod p) (Fin n → ZMod p),
      (p ≠ 2 →
        (∃ w : Fin n → ZMod p,
          QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares (ZMod p) w)) ∧
        ∀ w : Fin n → ZMod p,
          QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares (ZMod p) w) →
          (numZeros Q : ℤ) =
            if Odd (diagRank w) then (p : ℤ) ^ (n - 1)
            else (p : ℤ) ^ (n - 1) +
              quadraticChar (ZMod p) ((-1) ^ (diagRank w / 2) * diagDisc w) *
                ((p : ℤ) - 1) * (p : ℤ) ^ (n - diagRank w / 2 - 1)) ∧
      (p = 2 →
        (∃ (k m : ℕ) (a b : Fin k → ZMod p) (c : Fin m → ZMod p), HasPairForm Q a b c) ∧
        ∀ (k m : ℕ) (a b : Fin k → ZMod p) (c : Fin m → ZMod p), HasPairForm Q a b c →
          (numZeros Q : ℤ) =
            if ∃ j, c j ≠ 0 then (2 : ℤ) ^ (n - 1)
            else (2 : ℤ) ^ (n - 1) +
              (-1) ^ (Finset.univ.filter fun i => a i * b i ≠ 0).card *
                (2 : ℤ) ^ (n - k - 1)) := by
  sorry

end OMA.S_mo_36260_c2
