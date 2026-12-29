-- corrects: mo-42134
import Mathlib

/-!
# Is the set of matrices with `s₁ = ⋯ = s_{n-1} = 1` a submanifold of dimension `n² - n + 1`?

Source: https://mathoverflow.net/questions/42134
Credit: @yhay81

For a real `n × n` matrix `M` let `s₁(M) ≥ ⋯ ≥ s_n(M) ≥ 0` be its singular values, and let `V_n` be
the set defined by `s₁(M) = ⋯ = s_{n-1}(M) = 1`. The source asks two questions: whether `V_n` is a
submanifold of dimension `n² - n + 1`, and whether `SO_n(ℝ)` and `O_n^-(ℝ)` are linked in `V_n`.
This edition answers the first question for every `n ≥ 1`. The second one is not treated, and neither
are the changed definitions of `V_n` that are discussed in the comments below the answer.

The former edition contained matrix identities and a comparison of the numbers `n(n+1)/2` and
`n² - n + 1`; its theorem used no notion of submanifold or of dimension. Here `V_n` is defined with
Mathlib's singular values (numbered from `0`) and submanifolds are defined by slice charts.

The answer, with `d = n² - n + 1`:
* `V_n` is a `C¹` submanifold of dimension `d` exactly when `n = 1`.
* `V_n` is a submanifold of dimension `d` in the weaker sense of bi-Lipschitz slice charts exactly
  when `n ≤ 2`. For `n = 2` it is the unit sphere of the operator norm.
* For `n ≥ 3` there is no point of `V_n` near which it is a submanifold of dimension `d`, even in
  the bi-Lipschitz sense. (A `C¹` slice chart is bi-Lipschitz after shrinking its domain.)

Slice charts that are only homeomorphisms are not considered. For `n = 1` the defining condition is
empty and `V_1` is the whole line.

For `n ≥ 3` the reason is the bound `dim V_n ≤ n(n-1)/2 + n`, given in the answer of David E Speyer.
-/

namespace OMA.S_mo_42134_c2

open scoped Matrix.Norms.L2Operator NNReal

/-- The `i`-th singular value of a real square matrix, in decreasing order, numbered from `0`. -/
noncomputable def singularValue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues i

/-- The set `V_n`: all singular values except possibly the smallest one are equal to `1`. -/
def V (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∀ i : ℕ, i < n - 1 → singularValue M i = 1}

/-- `S` is, near the point `x`, a `C¹` submanifold of dimension `d`: there is a `C¹` diffeomorphism
`φ` from an open set containing `x` onto an open set which carries `S` to a linear subspace of
dimension `d`. -/
def IsC1SubmanifoldAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (d : ℕ) (x : E) : Prop :=
  ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph E E),
    Module.finrank ℝ L = d ∧ x ∈ φ.source ∧
    ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
    φ '' (S ∩ φ.source) = (L : Set E) ∩ φ.target

/-- The same notion with a bi-Lipschitz homeomorphism `φ` in place of a `C¹` diffeomorphism. -/
def IsLipschitzSubmanifoldAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (d : ℕ) (x : E) : Prop :=
  ∃ (L : Submodule ℝ E) (φ : OpenPartialHomeomorph E E) (K : ℝ≥0),
    Module.finrank ℝ L = d ∧ x ∈ φ.source ∧
    LipschitzOnWith K φ φ.source ∧ LipschitzOnWith K φ.symm φ.target ∧
    φ '' (S ∩ φ.source) = (L : Set E) ∩ φ.target

/-- For which `n` is `V_n` a submanifold of dimension `n² - n + 1`? -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∀ M ∈ V n, IsC1SubmanifoldAt (V n) (n ^ 2 - n + 1) M) ↔ n = 1) ∧
    ((∀ M ∈ V n, IsLipschitzSubmanifoldAt (V n) (n ^ 2 - n + 1) M) ↔ n ≤ 2) ∧
    (3 ≤ n → ∀ M ∈ V n, ¬ IsLipschitzSubmanifoldAt (V n) (n ^ 2 - n + 1) M) := by
  sorry

end OMA.S_mo_42134_c2
