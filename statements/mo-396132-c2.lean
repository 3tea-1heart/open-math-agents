-- corrects: mo-396132
import Mathlib

/-!
# Laurent polynomials of the form p(x) p(1/x): algebraically closed fields and the integers

Source: https://mathoverflow.net/questions/396132 (asked by Adam)
Credit: @yhay81

Let `tau` be the involution `x ↦ 1/x` of `R[x, 1/x]`. The source asks which `tau`-invariant
elements have the form `p * tau p`. It rewrites this, for
`a_n (x^n + x^(-n)) + ... + a_1 (x + 1/x) + a_0`, as the system
`c_0^2 + ... + c_n^2 = a_0`, `c_0 c_1 + ... + c_(n-1) c_n = a_1`, ..., `c_0 c_n = a_n`.
It expects a solution over algebraically closed fields, at least in characteristic different
from 2, and says that the most interesting case is `R = ℤ`: is there a manageable description of
the integers `a_0, ..., a_n` for which the system has a solution in integers?

The former edition states only the case of algebraically closed fields of characteristic
different from 2. This edition adds the case `R = ℤ`.

What is stated:
1. Over an algebraically closed field of any characteristic every `tau`-invariant Laurent
   polynomial is of the form `p * tau p`, and the system is solvable for all `n` and all `a`.
2. A `tau`-invariant `f` in `ℤ[x, 1/x]` is of the form `p * tau p` if and only if `f = 0`, or the
   constant coefficient of `f` is positive and every irreducible `q` of `ℤ[x, 1/x]` for which
   `tau q` is an associate of `q` divides `f` to an even power.
3. The system with given integers `a_0, ..., a_n` has a solution in integers if and only if the
   Laurent polynomial `a_n (x^n + x^(-n)) + ... + a_1 (x + 1/x) + a_0` satisfies the condition
   in 2.

Conventions. The words `manageable description` are not a precise demand; the condition in 2, on
the sign of `a_0` and on the factorization in `ℤ[x, 1/x]`, is the description proposed here.
It is in the
spirit of a comment by Duchamp Gérard H. E., who conjectures a description by roots with even
multiplicities at 1 and -1 and closure under `z ↦ 1/z`. Prime numbers are among the irreducible
elements `q`. `LaurentPolynomial.invert` is `tau`. Only
the values `a 0, ..., a n` and `c 0, ..., c n` of the sequences are used. The source starts from
an arbitrary commutative ring `R`; rings other than `ℤ` and algebraically closed fields are not
treated, and neither is its request for literature.
-/

namespace OMA.S_mo_396132_c2

open LaurentPolynomial

universe u

/-- `f = p * tau p` for some Laurent polynomial `p`, where `tau` is `x ↦ 1/x`. -/
def IsNorm {R : Type u} [CommRing R] (f : R[T;T⁻¹]) : Prop :=
  ∃ p : R[T;T⁻¹], f = p * invert p

/-- `a_0 + a_1 (x + 1/x) + ... + a_n (x^n + x^(-n))`. -/
noncomputable def sym {R : Type u} [CommRing R] (n : ℕ) (a : ℕ → R) : R[T;T⁻¹] :=
  C (a 0) + ∑ j ∈ Finset.Icc 1 n, C (a j) * (T (j : ℤ) + T (-(j : ℤ)))

/-- The system of the source: `∑_{i=0}^{n-j} c_i c_{i+j} = a_j` for `j = 0, ..., n`. -/
def Solvable {R : Type u} [CommRing R] (n : ℕ) (a : ℕ → R) : Prop :=
  ∃ c : ℕ → R, ∀ j ≤ n, ∑ i ∈ Finset.range (n + 1 - j), c i * c (i + j) = a j

/-- The condition over the integers: `f` is zero, or its constant coefficient is positive and
every irreducible `q` associated to `tau q` has even multiplicity in `f`. -/
def IntCondition (f : ℤ[T;T⁻¹]) : Prop :=
  f = 0 ∨ (0 < f.coeff 0 ∧
    ∀ q : ℤ[T;T⁻¹], Irreducible q → Associated (invert q) q → Even (multiplicity q f))

theorem main :
    (∀ (K : Type u) [Field K] [IsAlgClosed K],
      (∀ f : K[T;T⁻¹], invert f = f → IsNorm f) ∧
      (∀ (n : ℕ) (a : ℕ → K), Solvable n a)) ∧
    (∀ f : ℤ[T;T⁻¹], invert f = f → (IsNorm f ↔ IntCondition f)) ∧
    (∀ (n : ℕ) (a : ℕ → ℤ), Solvable n a ↔ IntCondition (sym n a)) := by
  sorry

end OMA.S_mo_396132_c2
