-- corrects: mo-219488
import Mathlib

/-!
# Integral of a parametrized commutator

Source: https://mathoverflow.net/questions/219488
Credit: @yhay81

For a symmetric positive definite real matrix `A` with all `|a_ij| ≤ 1` and the all-ones matrix `J`,
the source asks for the integral over `b` from `-1` to `1` of `‖[t_b(A), J]‖_F ^ 2`, where `t_b`
replaces every entry below `b` by `0`. A note at its end gives a second formulation, with `t_b(A)`
replaced by the Hadamard power `A^{∘p}` and the integral by the sum over `p ≥ 1`.

The former edition states only the value of the squared norm `‖[B, J]‖_F ^ 2` for a symmetric
2 × 2 matrix `B`; neither the integral nor the sum occurs in it.

This edition evaluates both, each separately, for every finite size `n`. Put
`E φ A = 2 n ∑_{i,k,l} φ(a_ik, a_il) - 2 ∑_{i,j,k,l} φ(a_ik, a_jl)`.
* The integral equals `E φ A` with `φ(x, y) = x y (1 + min(x, y))`.
* With `φ(x, y) = x y / (1 - x y)`, the sum equals `E φ A` if all diagonal entries are below `1`, and
  `E φ (A - 1)` (`1` the identity matrix) if all of them equal `1`. It diverges in the remaining case,
  when some diagonal entries equal `1` and others do not.

Conventions: the source leaves `t_b` open at `a_ij = b`; here the entry becomes `0`, which concerns
only finitely many `b` and does not change the integral. The index `p : ℕ` below stands for the
exponent `p + 1`. The norm is the Frobenius norm of Mathlib.

Not treated: the variants with the zero norm or the one norm, which the source mentions in brackets.
-/

namespace OMA.S_mo_219488_c2

open scoped Matrix.Norms.Frobenius

/-- The entrywise threshold `t_b(A)`: entries above `b` are kept, the others become `0`. -/
noncomputable def threshold {n : Type} (b : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A.map fun x => if b < x then x else 0

/-- The Hadamard (entrywise) power `A^{∘p}`. -/
def hadamardPow {n : Type} (A : Matrix n n ℝ) (p : ℕ) : Matrix n n ℝ :=
  A.map fun x => x ^ p

/-- The all-ones matrix. -/
def J (n : Type) : Matrix n n ℝ := Matrix.of fun _ _ => 1

/-- `2 n ∑_{i,k,l} φ(a_ik, a_il) - 2 ∑_{i,j,k,l} φ(a_ik, a_jl)`. -/
def E {n : Type} [Fintype n] (φ : ℝ → ℝ → ℝ) (A : Matrix n n ℝ) : ℝ :=
  2 * (Fintype.card n : ℝ) * (∑ i, ∑ k, ∑ l, φ (A i k) (A i l))
    - 2 * ∑ i, ∑ j, ∑ k, ∑ l, φ (A i k) (A j l)

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
    A.PosDef → (∀ i j, |A i j| ≤ 1) →
    (IntervalIntegrable (fun b : ℝ => ‖⁅threshold b A, J n⁆‖ ^ 2) MeasureTheory.volume (-1) 1 ∧
      ∫ b in (-1 : ℝ)..1, ‖⁅threshold b A, J n⁆‖ ^ 2 = E (fun x y => x * y * (1 + min x y)) A) ∧
    ((∀ i, A i i < 1) →
      HasSum (fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2)
        (E (fun x y => x * y / (1 - x * y)) A)) ∧
    ((∀ i, A i i = 1) →
      HasSum (fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2)
        (E (fun x y => x * y / (1 - x * y)) (A - 1))) ∧
    ((∃ i, A i i = 1) → (∃ i, A i i < 1) →
      ¬ Summable fun p : ℕ => ‖⁅hadamardPow A (p + 1), J n⁆‖ ^ 2) := by
  sorry

end OMA.S_mo_219488_c2
