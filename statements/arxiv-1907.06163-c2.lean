-- corrects: arxiv-1907.06163
import Mathlib

/-!
# Sufficiency of the Rado conditions for nonlinear Diophantine equations

Source: Jordan Mitchell Barrett, Martino Lupini and Joel Moreira, *On Rado conditions for nonlinear
Diophantine equations*, https://arxiv.org/abs/1907.06163v2, Conjecture 2.20, with Definitions 2.2,
2.12, 2.13, 2.16 and 2.17.
Formalization: AI-generated, corrected version.
Credit: the original statement names no author; corrected version by the Left to Solve team.

What changed: the original file states one of the six families of Problem 2.23, namely
`x(x-y) + a(y-z) + bx`. This file states the paper's conjecture itself. (By Remark 2.22 and the text
before Problem 2.23, the original statement is a consequence of it.)

The conjecture. Let `P` be an integer polynomial in `n` variables such that `P(w,…,w)` is a nonzero
homogeneous linear polynomial, and such that `P = 0` has infinitely many solutions in the positive
integers. Then `P` is partition regular if and only if it satisfies the maximal and the minimal Rado
conditions. The direction from left to right is Theorem 2.19 of the paper; the other one is open.

Modelling notes.
* Partition regular means that every finite colouring of the positive integers has infinitely many
  monochromatic solutions, so constant solutions such as `0` or `(1,…,1)` do not count.
* The minimal Rado condition is about the roots `a` of `P(w,…,w)` and the shifted polynomial
  `P(x+a)`. Here `P(w,…,w) = c w` with `c ≠ 0`, so the only root is `0` and the shifted polynomial is
  `P`. The numbers `(1/α!) ∂^α P (0)` are the coefficients of `P`.
* A linear map is given by its values `t i > 0` on the basis vectors. `M i` is its value on the part
  `J i` of the support of `P`. The parts are listed from the lowest value in a lower Rado functional
  and from the highest value in an upper one. The offsets `d i` are from the lowest value `M 0` in
  the first case, and from `M m` in the second, so that `d 0 = 0`, respectively `d m = 0`, is
  automatic.
* If `m` is the last index, the condition on the gap after `M m` is empty.
-/

namespace OMA.S_arxiv_1907_06163_c2

/-- Every finite colouring has infinitely many monochromatic solutions in the positive integers. -/
def PartitionRegular {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ r : ℕ, ∀ color : ℕ → Fin r,
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∀ i j, color (x i) = color (x j)) ∧
      MvPolynomial.eval (fun i => (x i : ℤ)) P = 0}.Infinite

/-- The value at the exponent `α` of the linear map with values `t` on the basis vectors. -/
def weight {n : ℕ} (t : Fin n → ℕ) (α : Fin n →₀ ℕ) : ℕ := ∑ i, t i * α i

/-- The nonempty sets `J i` are the level sets on the support of `P` of the linear map given by `t`,
with values `M i`. -/
def IsLevelPartition {n l : ℕ} (P : MvPolynomial (Fin n) ℤ) (t : Fin n → ℕ)
    (J : Fin (l + 1) → Finset (Fin n →₀ ℕ)) (M : Fin (l + 1) → ℕ) : Prop :=
  (∀ i, (J i).Nonempty) ∧ (∀ i α, α ∈ J i ↔ α ∈ P.support ∧ weight t α = M i) ∧
    ∀ α ∈ P.support, ∃ i, α ∈ J i

/-- Lower Rado functional of order `m` (Definition 2.12). -/
def IsLowerRadoFunctional {n l : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (J : Fin (l + 1) → Finset (Fin n →₀ ℕ)) (m : Fin (l + 1)) (d : Fin (l + 1) → ℕ) : Prop :=
  ∀ r : ℕ, ∀ color : ℕ → Fin r, ∀ N : ℕ,
    {t : Fin n → ℕ | (∀ i, 0 < t i) ∧ (∀ i j, color (t i) = color (t j)) ∧
      ∃ M : Fin (l + 1) → ℕ, StrictMono M ∧ IsLevelPartition P t J M ∧
        (∀ i, i ≤ m → M i = M 0 + d i) ∧
        ∀ i, m < i → M m + N ≤ M i}.Infinite

/-- Upper Rado functional of order `m` (Definition 2.13). -/
def IsUpperRadoFunctional {n l : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (J : Fin (l + 1) → Finset (Fin n →₀ ℕ)) (m : Fin (l + 1)) (d : Fin (l + 1) → ℕ) : Prop :=
  ∀ r : ℕ, ∀ color : ℕ → Fin r, ∀ N : ℕ,
    {t : Fin n → ℕ | (∀ i, 0 < t i) ∧ (∀ i j, color (t i) = color (t j)) ∧
      ∃ M : Fin (l + 1) → ℕ, StrictAnti M ∧ IsLevelPartition P t J M ∧
        (∀ i, i ≤ m → M i = M m + d i) ∧
        ∀ i, m < i → M i + N ≤ M m}.Infinite

/-- The one-variable expression `∑_{i ≤ m} q ^ (d i) ∑_{α ∈ J i} c_α w ^ |α|`. -/
noncomputable def radoSum {R : Type} [CommRing R] {n l : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (J : Fin (l + 1) → Finset (Fin n →₀ ℕ)) (m : Fin (l + 1)) (d : Fin (l + 1) → ℕ)
    (q : ℕ) (w : R) : R :=
  ∑ i ∈ Finset.univ.filter (fun i => i ≤ m),
    (q : R) ^ d i * ∑ α ∈ J i, ((P.coeff α : ℤ) : R) * w ^ (∑ j, α j)

/-- The maximal Rado condition (Definition 2.16). -/
def MaximalRadoCondition {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    ∃ (l : ℕ) (J : Fin (l + 1) → Finset (Fin n →₀ ℕ)) (m : Fin (l + 1)) (d : Fin (l + 1) → ℕ),
      IsUpperRadoFunctional P J m d ∧
        ∃ w : ℝ, 1 ≤ w ∧ w ≤ q ∧ radoSum P J m d q w = 0

/-- The minimal Rado condition (Definition 2.17), when `0` is the only root of `P(w,…,w)`. -/
def MinimalRadoCondition {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (l : ℕ) (J : Fin (l + 1) → Finset (Fin n →₀ ℕ)) (m : Fin (l + 1)) (d : Fin (l + 1) → ℕ),
      IsLowerRadoFunctional P J m d ∧
        ∃ w : ℤ_[p], IsUnit w ∧ radoSum P J m d p w = 0

/-- Conjecture 2.20 of Barrett, Lupini and Moreira. -/
theorem main :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ) (c : ℤ), c ≠ 0 →
      (∀ w : ℤ, MvPolynomial.eval (fun _ => w) P = c * w) →
      {x : Fin n → ℕ | (∀ i, 0 < x i) ∧
        MvPolynomial.eval (fun i => (x i : ℤ)) P = 0}.Infinite →
      (PartitionRegular P ↔ MaximalRadoCondition P ∧ MinimalRadoCondition P) := by
  sorry

end OMA.S_arxiv_1907_06163_c2
