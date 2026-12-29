-- corrects: mo-280031
import Mathlib

/-!
# Bounded version of linear and quadratic Hasse--Minkowski theorem

Source: https://mathoverflow.net/questions/280031
Credit: @yhay81

The question states the Hasse--Minkowski theorem for `Q(x) = ∑ a_ij x_i x_j` with integers `a_ij` and
`det (a_ij) ≠ 0`, and asks for bounded versions: `Q = 0` (first question), or at least `L(x) = ∑ a_i x_i = 0`
(second question), has a nontrivial integer solution with every coordinate at most `B` in absolute value
if and only if ... The question leaves open both the criterion and how `B` depends on the coefficients.

The former edition treated only the linear form, with the weak bound `1 + 2 ∑ |a_i|`.
This edition treats both questions, each with an explicit `B`.

* Quadratic forms, with `F = ∑ |a_ij|` and `B = (3 F) ^ ((n - 1) / 2)`, written as `x_i ^ 2 ≤ (3 F) ^ (n - 1)`.
  A nontrivial integer zero bounded by `B` exists if and only if a nontrivial integer zero exists.
  Hence, by the Hasse--Minkowski theorem, it exists if and only if there are nontrivial zeros over the reals
  and over all `p`-adic fields. The question quotes that theorem as known; it is not in Mathlib, so it is an
  explicit hypothesis of this second equivalence, and only there.
* Linear forms with `n ≥ 1` and not all `a_i` zero, with `B = (∑ |a_i|) ^ (1 / (n - 1))` for `n ≥ 2`, written as
  `|x_i| ^ (n - 1) ≤ ∑ |a_i|`. A nontrivial integer zero bounded by `B` exists if and only if `n ≥ 2`
  (for `n = 1` there is no nontrivial zero at all).

As in the question, the matrix `(a_ij)` is not assumed to be symmetric. Solutions over the reals and the
`p`-adic fields are meant to be nontrivial, since `x = 0` always is a solution.

The answer of WKC refers to Cassels for the quadratic case, and the answer of Watson Ladd to Siegel's lemma
for the linear case. The proof follows Cassels' reflection argument and the pigeonhole principle.
-/

namespace OMA.S_mo_280031_c2

/-- The value at `x` of the quadratic form `∑ a_ij x_i x_j`, over any commutative ring. -/
def quad {n : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → R) : R :=
  ∑ i, ∑ j, (A i j : R) * x i * x j

/-- The quadratic form has a nontrivial zero with coordinates in `R`. -/
def HasZero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (R : Type) [CommRing R] : Prop :=
  ∃ x : Fin n → R, x ≠ 0 ∧ quad A x = 0

/-- The quadratic form has a nontrivial zero over the reals and over all `p`-adic fields. -/
def HasLocalZeros {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  HasZero A ℝ ∧ ∀ (p : ℕ) [Fact p.Prime], HasZero A ℚ_[p]

/-- The quadratic form has a nontrivial integer zero with `|x_i| ≤ (3 ∑ |a_ij|) ^ ((n - 1) / 2)`. -/
def HasBoundedZero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ x : Fin n → ℤ, x ≠ 0 ∧ quad A x = 0 ∧ ∀ i, x i ^ 2 ≤ (3 * ∑ k, ∑ l, |A k l|) ^ (n - 1)

/-- The Hasse--Minkowski theorem, as the question states it. -/
def HasseMinkowski : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 → (HasZero A ℤ ↔ HasLocalZeros A)

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      (HasBoundedZero A ↔ HasZero A ℤ) ∧
      (HasseMinkowski → (HasBoundedZero A ↔ HasLocalZeros A))) ∧
    (∀ (n : ℕ) (a : Fin n → ℤ), 1 ≤ n → a ≠ 0 →
      ((∃ x : Fin n → ℤ, x ≠ 0 ∧ ∑ i, a i * x i = 0 ∧ ∀ i, |x i| ^ (n - 1) ≤ ∑ j, |a j|) ↔ 2 ≤ n)) := by
  sorry

end OMA.S_mo_280031_c2
