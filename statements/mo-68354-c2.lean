-- corrects: mo-68354
import Mathlib

/-!
# Hermitian and positive semidefinite operators in polynomial dimension with the same inner products

Source: https://mathoverflow.net/questions/68354
Credit: @yhay81

First question of the source: given `n` hermitian (positive-semidefinite) operators `Q_1, ..., Q_n` on
a finite dimensional Hilbert space, whose dimension can be very large, are there hermitian
(positive-semidefinite) operators `P_1, ..., P_n` on a space of dimension poly(n) with
`⟨P_i, P_j⟩ = ⟨Q_i, Q_j⟩` for all `i, j`? In a comment the asker defines the inner product as the trace
of the product.

The statement answers this question for both classes of operators:
* Hermitian: yes, there is a polynomial bound. In a comment the asker notes that dimension `n` is enough.
* Positive semidefinite: no, there is no polynomial bound. In the same comment the asker calls this the
  more interesting case.

Conventions: operators are complex `d × d` matrices, `d` is arbitrary, and the bound is a polynomial `p`
with natural coefficients that depends on `n` only, not on `d` or on the `Q_i`.

The former edition treats only `n = 2` and one-dimensional operators, so no dimension is reduced.

Not treated here: the further question of the source, how to decide whether given numbers `c_ij` are
the inner products of such operators, and what the minimum dimension then is.

Related literature: A. Prakash, J. Sikora, A. Varvitsiotis and Z. Wei, Completely positive semidefinite
rank, arXiv:1604.07199, give Gram matrices of positive semidefinite matrices, of size `2n`, that need
dimension `2^Ω(√n)`.
-/

namespace OMA.S_mo_68354_c2

open Matrix
open scoped ComplexOrder

/-- `Q` and `P` have the same pairwise inner products `⟨A, B⟩ = tr (A B)`. -/
def SameInner {n d e : ℕ} (Q : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (P : Fin n → Matrix (Fin e) (Fin e) ℂ) : Prop :=
  ∀ i j, (P i * P j).trace = (Q i * Q j).trace

theorem main :
    (∃ p : Polynomial ℕ, ∀ (n d : ℕ) (Q : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (Q i).IsHermitian) →
        ∃ e ≤ p.eval n, ∃ P : Fin n → Matrix (Fin e) (Fin e) ℂ,
          (∀ i, (P i).IsHermitian) ∧ SameInner Q P) ∧
    ¬ (∃ p : Polynomial ℕ, ∀ (n d : ℕ) (Q : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (Q i).PosSemidef) →
        ∃ e ≤ p.eval n, ∃ P : Fin n → Matrix (Fin e) (Fin e) ℂ,
          (∀ i, (P i).PosSemidef) ∧ SameInner Q P) := by
  sorry

end OMA.S_mo_68354_c2
