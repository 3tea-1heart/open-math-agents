-- corrects: mo-316450
import Mathlib

/-!
# The best constants in the Hanson-Wright inequality for a bilinear form

Source: https://mathoverflow.net/questions/316450
Credit: @yhay81

Question. For iid mean-zero subgaussian random vectors `x, y` with parameter `k` and a matrix `Q`, the
Hanson-Wright inequality bounds `P(|xᵀ Q y| ≥ t)` by
`2 exp(-c min(t² / (k⁴ ‖Q‖_F²), t / (k² ‖Q‖₂)))`. The asker wants an actual value of `c`, preferably a
tight one, possibly different for the two sides of the `min`.

Answer stated here. With one constant for both sides, the largest valid value is
`c = a + (1/2) log a` with `a = (√5 - 1)/2`, about `0.377`. With constants `c₁, c₂ > 0` for the two sides,
the bound holds in general exactly when `c₂² ≤ l c₂ + (c₁/2) log(1 - l²)` for some `0 < l < 1`.
Both sentences are about constants that work for all dimensions `n`, all `Q ≠ 0`, all `k > 0` and all `t ≥ 0`.

Conventions. The source does not define its parameter `k`. Here it is the moment generating function
parameter, `E exp(s Z) ≤ exp(k² s² / 2)` for all real `s` (Mathlib's `HasSubgaussianMGF Z (k^2)`), which
forces mean zero. Other normalisations of `k`, such as the `ψ₂` norm, give other constants. Two readings
of the hypotheses are treated, and the answer is the same for both.
* `WideBound`: `x, y` independent, every marginal along a unit vector has parameter `k`, `Q` any square matrix.
* `NarrowBound`: `x, y` iid with independent coordinates of parameter `k`, `Q` symmetric.

Argument. Comments by Josiah Park and LSK21 point to a paper of S. Zhou on sparse matrices; it is not used
here. The upper bound compares the moment generating function with that of Gaussian vectors and applies
Chernoff's bound. That no better constants work is seen on standard Gaussian vectors with `Q` the identity
matrix and `n → ∞`, by the tilting argument of Cramér's theorem.

The former edition only counted the four sign pairs in the scalar Rademacher case and deduced `c ≤ log 2`
there; it stated no inequality for random vectors. The request for a paper is not something a formal
statement can express; only the value of the constants is treated.
-/

namespace OMA.S_mo_316450_c2

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

/-- The right side of the inequality, with a constant for each side of the `min`:
`2 exp(-min(c₁ t² / (k⁴ ‖Q‖_F²), c₂ t / (k² ‖Q‖₂)))`. The sum is the squared Frobenius norm, and the
norm of `Q` as an operator on Euclidean space is the spectral norm. -/
noncomputable def hwBound {n : ℕ} (c₁ c₂ k : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  2 * Real.exp (-min (c₁ * (t ^ 2 / (k ^ 4 * ∑ i, ∑ j, Q i j ^ 2)))
    (c₂ * (t / (k ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖))))

/-- The inequality holds with `c₁, c₂` for all independent subgaussian random vectors and all `Q ≠ 0`. -/
def WideBound (c₁ c₂ : ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (n : ℕ) (x y : Ω → Fin n → ℝ) (k : ℝ≥0) (Q : Matrix (Fin n) (Fin n) ℝ),
    AEMeasurable x P → AEMeasurable y P → IndepFun x y P → 0 < k → Q ≠ 0 →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianMGF (fun ω => u ⬝ᵥ x ω) (k ^ 2) P) →
    (∀ u : Fin n → ℝ, u ⬝ᵥ u = 1 → HasSubgaussianMGF (fun ω => u ⬝ᵥ y ω) (k ^ 2) P) →
    ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ |x ω ⬝ᵥ (Q *ᵥ y ω)|} ≤ hwBound c₁ c₂ k Q t

/-- The inequality holds with `c₁, c₂` for all iid random vectors with independent subgaussian
coordinates and all symmetric `Q ≠ 0`. -/
def NarrowBound (c₁ c₂ : ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (n : ℕ) (x y : Ω → Fin n → ℝ) (k : ℝ≥0) (Q : Matrix (Fin n) (Fin n) ℝ),
    IndepFun x y P → IdentDistrib x y P P → 0 < k → Q ≠ 0 → Q.IsSymm →
    iIndepFun (fun i ω => x ω i) P → iIndepFun (fun i ω => y ω i) P →
    (∀ i, HasSubgaussianMGF (fun ω => x ω i) (k ^ 2) P) →
    (∀ i, HasSubgaussianMGF (fun ω => y ω i) (k ^ 2) P) →
    ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ |x ω ⬝ᵥ (Q *ᵥ y ω)|} ≤ hwBound c₁ c₂ k Q t

theorem main :
    (IsGreatest {c : ℝ | 0 < c ∧ WideBound c c}
        ((√5 - 1) / 2 + 1 / 2 * Real.log ((√5 - 1) / 2)) ∧
      IsGreatest {c : ℝ | 0 < c ∧ NarrowBound c c}
        ((√5 - 1) / 2 + 1 / 2 * Real.log ((√5 - 1) / 2))) ∧
    ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      (WideBound c₁ c₂ ↔
        ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2)) ∧
      (NarrowBound c₁ c₂ ↔
        ∃ l : ℝ, 0 < l ∧ l < 1 ∧ c₂ ^ 2 ≤ l * c₂ + c₁ / 2 * Real.log (1 - l ^ 2)) := by
  sorry

end OMA.S_mo_316450_c2
