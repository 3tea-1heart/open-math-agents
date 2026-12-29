-- corrects: mo-337658
import Mathlib

/-!
# Writing a symmetric multilinear form with zero diagonal as a weighted sum of powers

Source: https://mathoverflow.net/questions/337658
Credit: @yhay81

`A` is a real symmetric `k`-tensor of dimension `n × ... × n` whose entries with a repeated index are
zero, and `Q(x) = ∑ A_{i_1,...,i_k} x_{i_1} ... x_{i_k}`. The source asks whether `Q(x)` can be written as
`∑_{j=1}^n a_j y_j^m` for some `m`, where `y` is a transformed vector obtained from `x`.

The transformation is read as a linear one, `y = L x` (with arbitrary functions of `x` allowed, `y_1 = Q(x)`
and `m = 1` would do). The theorem has two parts.

* With `n` summands, as in the displayed formula of the source, and `m`, the weights and `L` all allowed to
  depend on `A`: for `k ≥ 1`, every such tensor has a decomposition exactly when `k ≤ 2` or `n < k` (for
  `n < k` the form is zero). So the answer is no for all `3 ≤ k ≤ n`.
* If the number `N` of summands is not prescribed, a decomposition always exists, with `m = k`.

In a comment Zach Teitler names the exponent `m = k`, says that such decompositions (power sum or Waring
decompositions) exist, and suggests decomposing each monomial separately; this is the second part.

The former edition also allowed `n = k = 0`, where the form is the constant `c ∅` and the sum over `j` is
empty, so it could be refuted by that degenerate case alone. Here `k ≥ 1` in the first part.

Convention: symmetry means invariance under permutations of the `k` positions (the source writes a
permutation of `{1, ..., n}`, which we take to be a slip). The counterexample in our proof, `A = 1` at all
tuples of distinct indices and `0` elsewhere, is symmetric in either sense.

Not treated: the version of the question for functions `f` on `[0,1]^k` and integrals.
-/

namespace OMA.S_mo_337658_c2

open Matrix

/-- `A` is symmetric and vanishes whenever two of its indices coincide. -/
def IsSymmZeroDiag {n k : ℕ} (A : (Fin k → Fin n) → ℝ) : Prop :=
  (∀ (i : Fin k → Fin n) (π : Equiv.Perm (Fin k)), A (i ∘ π) = A i) ∧
    ∀ (i : Fin k → Fin n) (s t : Fin k), s < t → i s = i t → A i = 0

/-- `Q(x) = ∑ A_{i_1,...,i_k} x_{i_1} ... x_{i_k}`, the sum over all `k`-tuples of indices. -/
def Q {n k : ℕ} (A : (Fin k → Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin k → Fin n, A i * ∏ s, x (i s)

/-- `Q(x) = ∑_{j=1}^N a_j y_j^m` for all `x`, where `y = L x`. -/
def IsPowerSum {n k : ℕ} (A : (Fin k → Fin n) → ℝ) (N m : ℕ) (a : Fin N → ℝ)
    (L : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, Q A x = ∑ j, a j * (L *ᵥ x) j ^ m

theorem main :
    (∀ n k : ℕ, 1 ≤ k →
      ((∀ A : (Fin k → Fin n) → ℝ, IsSymmZeroDiag A →
          ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L) ↔
        (k ≤ 2 ∨ n < k))) ∧
    (∀ (n k : ℕ) (A : (Fin k → Fin n) → ℝ), IsSymmZeroDiag A →
      ∃ (N : ℕ) (a : Fin N → ℝ) (L : Matrix (Fin N) (Fin n) ℝ), IsPowerSum A N k a L) := by
  sorry

end OMA.S_mo_337658_c2
