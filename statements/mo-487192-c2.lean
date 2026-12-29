-- corrects: mo-487192
import Mathlib

/-!
# Semisimplicity of the centraliser algebra of a finite poset

Source: https://mathoverflow.net/questions/487192
Credit: @yhay81

This is the first part of Question 1 of the source: for a finite poset `P` with Cartan matrix `C_P`
(entry `1` at `(i, j)` if `i ≤ j`, and `0` otherwise) and a field `K` of characteristic zero, is the
algebra `A_P` of all matrices over `K` commuting with `C_P` and with its transpose semisimple?
The theorem says yes, for every finite poset and every such field.

The former edition joined this question by `and` to a claim about arbitrary invertible matrices
(Question 3), so refuting that claim refutes the whole statement and decides nothing about Question 1.

The matrices are indexed by the elements of `P`. Semisimple is Mathlib's `IsSemisimpleRing`.

Not treated: whether `A_P` has another interpretation (rest of Question 1), the dimension and the
Wedderburn decomposition for products of chains (Question 2; its semisimplicity part is a special case
of the theorem), and Question 3 (arbitrary invertible matrices, or extra conditions on the matrix).

A positive answer is sketched by Benjamin Steinberg in the comments: over the complex numbers the
algebra is closed under the Hermitian adjoint, hence semisimple.
-/

namespace OMA.S_mo_487192_c2

open scoped Classical in
/-- The Cartan matrix of `P`: the entry at `(i, j)` is `1` if `i ≤ j` and `0` otherwise. -/
noncomputable def cartan (K : Type*) [Field K] (P : Type*) [PartialOrder P] : Matrix P P K :=
  Matrix.of fun i j => if i ≤ j then 1 else 0

/-- The algebra `A_P` of all matrices that commute with the Cartan matrix and with its transpose. -/
noncomputable def centraliserAlgebra (K : Type*) [Field K] (P : Type*) [PartialOrder P]
    [Fintype P] [DecidableEq P] : Subalgebra K (Matrix P P K) :=
  Subalgebra.centralizer K {cartan K P, (cartan K P).transpose}

theorem main : ∀ (K : Type*) [Field K] [CharZero K] (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P], IsSemisimpleRing (centraliserAlgebra K P) := by
  sorry

end OMA.S_mo_487192_c2
