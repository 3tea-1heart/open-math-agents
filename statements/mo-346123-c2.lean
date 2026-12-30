-- corrects: mo-346123
import Mathlib

/-!
# Smith normal forms of lower triangular matrices with a given diagonal

Source: https://mathoverflow.net/questions/346123
Credit: @yhay81

The source fixes `m`, `n` and `d_1, ..., d_m` in `ℤ/nℤ`, considers all lower triangular `m × m`
matrices with diagonal `d_1, ..., d_m`, and asks which Smith normal forms can arise. Its EDIT looks at
`m = 2`, `n = p ^ 2`, `d_1 = d_2 = p`, observes that the Smith normal form can take any value given
the constraint that the determinant is `p ^ 2`, and asks whether this is true for all dimensions.

The former edition states only the `2 × 2` computation that the source itself gives in the EDIT.
This edition states an answer to both questions, for all dimensions.

1. Over `ℤ/nℤ` with `n ≥ 1`, for every size `m + 1` and every diagonal `d` (zero entries allowed).
   A Smith form is given by divisors `s_0 ∣ s_1 ∣ ... ∣ s_m` of `n` (the divisor `n` stands for the
   entry `0`). It arises from some lower triangular matrix with diagonal `d` if and only if, with
   `e_i = gcd(d_i, n)`,
   * for every set `I` of indices, the product of the first `|I|` of the `s_i` divides the product of
     the `e_i` with `i ∈ I`, and
   * `gcd(e_0 ⋯ e_m, s_0 ⋯ s_(m-1) * n) = s_0 ⋯ s_m`.
   The products are products of natural numbers, not of residues.
2. The question of the EDIT, answered yes. As in the EDIT, the entries are integers and the Smith
   form is the one over `ℤ`. For every `m` and `p ≥ 1` (in particular for a prime `p`), a chain
   `s_0 ∣ s_1 ∣ ...` of `m` natural numbers is the Smith form of a lower triangular matrix with all
   diagonal entries `p` if and only if its product is `p ^ m`. The entries below the diagonal can be
   taken in `{0, ..., p - 1}`, hence in `{0, ..., n - 1}` for every `n ≥ p`.

The source page has no answer, and its comments give no proof of these statements.
Not treated: the question about the distribution, that is, how often each Smith normal form occurs.
-/

namespace OMA.S_mo_346123_c2

/-- `A` is lower triangular with diagonal entries `d i`. -/
def IsLowerWithDiag {R : Type} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (d : Fin m → R) : Prop :=
  (∀ i j, i < j → A i j = 0) ∧ ∀ i, A i i = d i

/-- `A` has the Smith normal form `diag(s 0, s 1, ...)` over `R`: each `s i` divides the next ones,
and `U * A * V` is this diagonal matrix for some invertible `U` and `V`. -/
def HasSmithForm {R : Type} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (s : Fin m → ℕ) : Prop :=
  (∀ i j, i ≤ j → s i ∣ s j) ∧
    ∃ U V : Matrix (Fin m) (Fin m) R, IsUnit U.det ∧ IsUnit V.det ∧
      U * A * V = Matrix.diagonal (fun i => (s i : R))

theorem main :
    (∀ (n m : ℕ), 1 ≤ n → ∀ (d : Fin (m + 1) → ZMod n) (s : Fin (m + 1) → ℕ),
      (∀ i, s i ∣ n) → (∀ i j, i ≤ j → s i ∣ s j) →
      ((∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod n),
          IsLowerWithDiag A d ∧ HasSmithForm A s) ↔
        (∀ I : Finset (Fin (m + 1)),
          (∏ i with i.val < I.card, s i) ∣ ∏ i ∈ I, Nat.gcd (d i).val n) ∧
        Nat.gcd (∏ i, Nat.gcd (d i).val n) ((∏ i : Fin m, s i.castSucc) * n) = ∏ i, s i)) ∧
    (∀ (p m : ℕ), 1 ≤ p → ∀ s : Fin m → ℕ, (∀ i j, i ≤ j → s i ∣ s j) →
      ((∃ A : Matrix (Fin m) (Fin m) ℤ,
          IsLowerWithDiag A (fun _ => (p : ℤ)) ∧
          (∀ i j, j < i → 0 ≤ A i j ∧ A i j < p) ∧ HasSmithForm A s) ↔
        ∏ i, s i = p ^ m)) := by
  sorry

end OMA.S_mo_346123_c2
