-- corrects: mo-394858
import Mathlib

/-!
# Schmidt's simultaneous approximation corollary from the Subspace theorem

Source: https://mathoverflow.net/questions/394858
Credit: @yhay81

The source quotes a corollary of W. M. Schmidt on simultaneous approximation of real algebraic
numbers `a_1, ..., a_n` by rationals `p_1/q, ..., p_n/q`, and asks whether it can be proved easily
by using Schmidt's Subspace theorem. The statement below is that deduction: the Subspace theorem,
written out as the proposition `SubspaceTheorem`, implies the corollary for every `n ≥ 1`. The word
`easily` has no formal counterpart. The Subspace theorem is a hypothesis; it is not proved here.

The former edition stated the corollary alone, without the Subspace theorem, and took
`a_1, ..., a_n` linearly independent over `ℚ` without adjoining `1`, as in the wording of the
question. With that hypothesis the corollary fails, for example for `n = 2`,
`(a_1, a_2) = (1, √2)` and `ε = 1/4`, as the community review of the former edition points out. Here `1, a_1, ..., a_n` are linearly independent over `ℚ`,
which is the hypothesis of Schmidt's theorem according to the same review.

Conventions: `q` is a positive integer, and finiteness is that of the set of tuples
`(p_1/q, ..., p_n/q)`. The Subspace theorem is stated for `N ≥ 2` linear forms in `N` variables with
complex algebraic coefficients and with the maximum norm on `ℤ^N`; `N = 1` is left out because
there the only proper subspace is zero.

The linear forms `q` and `q a_i - p_i` used in the proof are those named by Oleg Eroshkin in a
comment under the question.
-/

namespace OMA.S_mo_394858_c2

/-- Schmidt's Subspace theorem: if `L_1, ..., L_N` are linearly independent linear forms in `N ≥ 2`
variables with algebraic coefficients and `δ > 0`, then the nonzero integer points `x` with
`|L_1(x) ⋯ L_N(x)| < ‖x‖ ^ (-δ)` lie in finitely many proper subspaces of `ℚ^N`. -/
def SubspaceTheorem : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ L : Fin N → Fin N → ℂ, LinearIndependent ℂ L →
    (∀ i j, IsAlgebraic ℚ (L i j)) → ∀ δ : ℝ, 0 < δ →
    ∃ S : Set (Submodule ℚ (Fin N → ℚ)), S.Finite ∧ (∀ T ∈ S, T ≠ ⊤) ∧
      ∀ x : Fin N → ℤ, x ≠ 0 →
        ‖∏ i, ∑ j, L i j * (x j : ℂ)‖ < ‖x‖ ^ (-δ) →
        ∃ T ∈ S, (fun j => (x j : ℚ)) ∈ T

/-- The Subspace theorem implies: if `a_1, ..., a_n` are real algebraic numbers such that
`1, a_1, ..., a_n` are linearly independent over `ℚ`, and `ε > 0`, then only finitely many rational
tuples `(p_1/q, ..., p_n/q)` satisfy `|a_i - p_i/q| ≤ 1 / q ^ (1 + 1/n + ε)` for all `i`. -/
theorem main : SubspaceTheorem →
    ∀ n : ℕ, 0 < n → ∀ a : Fin n → ℝ, (∀ i, IsAlgebraic ℚ (a i)) →
      LinearIndependent ℚ (Fin.cons 1 a : Fin (n + 1) → ℝ) →
      ∀ ε : ℝ, 0 < ε →
        {r : Fin n → ℚ | ∃ (q : ℕ) (p : Fin n → ℤ), 0 < q ∧
          (∀ i, r i = (p i : ℚ) / (q : ℚ)) ∧
          ∀ i, |a i - (p i : ℝ) / (q : ℝ)| ≤
            1 / (q : ℝ) ^ (1 + 1 / (n : ℝ) + ε)}.Finite := by
  sorry

end OMA.S_mo_394858_c2
