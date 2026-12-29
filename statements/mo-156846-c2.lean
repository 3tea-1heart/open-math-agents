-- corrects: mo-156846
import Mathlib

/-!
# Closed form for the solution of a singular linear system (a Poisson equation of a Markov chain)

Source: https://mathoverflow.net/questions/156846
Credit: @yhay81

The question. Let `P` be the `n × n` matrix whose row `i` (`i = 1, ..., n`) has the entry `1/i` in its
last `i` places and `0` elsewhere, and let `π = (1, 2, ..., n)`. The source asks for closed-form
expressions, not in terms of matrix inverses, for the entries of the vector `w` that solves
`(I - P) w = a`, `π w = 0`, where `a_i = 1/(i+1) - C`.

The constant. In a comment the asker derives `C = 2/(n(n+1)) * ∑_{i=1}^n i/(i+1)` and says that this
equals the expression printed in the question, `2(n+1-∑_{j=1}^n 1/j)/(n(n+1))`. The two differ: the
harmonic sum has to run to `n+1`. We use the first expression. The theorem also shows that this is
the only constant for which the system has a solution.

The former edition kept the printed constant and asked only whether a solution exists; it did not
address the closed form.

The answer. With `H p m = ∑_{j=1}^m 1/j^p`, the solution is unique and is given by `closedForm`, an
expression in `n`, `i`, `C` and the numbers `H 1`, `H 2` at `i`, `n - i` and `n`. The theorem says:
for every `n ≥ 1`, every real `c` and every `w`, the system with the constant `c` holds if and only
if `c = C n` and `w = closedForm n`.

Convention: `Fin n` starts at `0`, so the index `i : Fin n` stands for the index `i + 1` of the source.
-/

namespace OMA.S_mo_156846_c2

open Matrix

/-- The matrix `P` of the source: row `i` has `1/i` in its last `i` places. -/
noncomputable def P (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if n ≤ (i : ℕ) + (j : ℕ) + 1 then 1 / ((i : ℝ) + 1) else 0

/-- The vector `π = (1, 2, ..., n)`. -/
def weight (n : ℕ) : Fin n → ℝ := fun i => (i : ℝ) + 1

/-- The right-hand side `a_i = 1/(i+1) - c`. -/
noncomputable def rhs (n : ℕ) (c : ℝ) : Fin n → ℝ := fun i => 1 / (((i : ℝ) + 1) + 1) - c

/-- The constant `C = 2/(n(n+1)) * ∑_{i=1}^n i/(i+1)`. -/
noncomputable def C (n : ℕ) : ℝ :=
  2 / ((n : ℝ) * ((n : ℝ) + 1)) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) / ((i : ℝ) + 1)

/-- The harmonic numbers `H p m = ∑_{j=1}^m 1/j^p`. -/
noncomputable def H (p m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ p

/-- The part of the closed form that does not depend on `i`. -/
noncomputable def shift (n : ℕ) : ℝ :=
  C n * (H 1 n - (2 * (n : ℝ) + 1) / ((n : ℝ) + 1))
    + 2 * (H 1 n * (2 + 1 / (n : ℝ) + 1 / ((n : ℝ) + 1)) - H 2 n) / ((n : ℝ) * ((n : ℝ) + 1))
    - 2 / ((n : ℝ) + 1) ^ 2

/-- The entry `w_i` of the solution, for `1 ≤ i ≤ n`. -/
noncomputable def entry (n i : ℕ) : ℝ :=
  1 / ((i : ℝ) + 1) - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 - (i : ℝ)))
    - (H 1 n + H 1 i - H 1 (n - i)) / ((n : ℝ) * (i : ℝ))
    - C n / 2 * (H 1 i + H 1 (n - i))
    + ((H 1 i - H 1 (n - i)) ^ 2 + H 2 i + H 2 (n - i)) / (2 * (n : ℝ) * ((n : ℝ) + 1))
    + shift n

/-- The closed form of the vector `w`. -/
noncomputable def closedForm (n : ℕ) : Fin n → ℝ := fun i => entry n ((i : ℕ) + 1)

/-- For `n ≥ 1` the system `(I - P) w = a`, `π w = 0` with the constant `c` in `a` holds exactly
when `c = C n` and `w` is the closed form. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ (c : ℝ) (w : Fin n → ℝ),
    ((1 - P n) *ᵥ w = rhs n c ∧ weight n ⬝ᵥ w = 0) ↔ (c = C n ∧ w = closedForm n) := by
  sorry

end OMA.S_mo_156846_c2
