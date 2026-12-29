-- corrects: mo-116611
import Mathlib

/-!
# Least squares for two differential operators with periodic data

Source: https://mathoverflow.net/questions/116611
Credit: @yhay81

The source takes functions `r₁, r₂` with a common period and linear differential operators `D₁, D₂`
with constant coefficients whose null-spaces do not intersect, and minimizes
`|D₁ s - r₁|² + |D₂ s - r₂|²` in the `L²` norm over the period, without boundary conditions.
Question 1: is there a unique solution? Question 2: is the solution periodic?
The theorem answers both: yes to Question 1, no to Question 2.

Conventions. Functions and coefficients are real. `D₁, D₂` are given by polynomials `P, Q` in `d/dx`.
The function `s` ranges over the Sobolev space `Hⁿ(0,T)`, where `n` is the larger of the two orders, as
in the answer by Alexandre Eremenko (who takes operators of a common order `n`). Two solutions count
as the same when they agree almost everywhere on `[0,T]`. The norms only see one period, so
`periodic` in Question 2 means that the solution is the restriction to `[0,T]` of a function on the
line with period `T`. In that part both operators have positive order, so that solutions are
continuous on `[0,T]` and their values at the end points have a meaning.

The former edition asserted that minimizers are not unique, but it compared functions on the whole
line, while the loss depends only on one period. So it did not express Question 1.

The argument for Question 1 (nearest point in a closed subspace) is the one of that answer. The example
used in the proof for Question 2 is `D₁ = 3 d/dx`, `D₂ = 4 d/dx + 5`, `r₁ = cos`, `r₂ = sin`, `T = 2π`.
The discrete problem on convolutional codes, which the source describes as background, is not treated.
-/

open MeasureTheory Set Polynomial

namespace OMA.S_mo_116611_c2

/-- The operator `s ↦ ∑ aᵢ s⁽ⁱ⁾` with constant coefficients `aᵢ = P.coeff i`, on the interval `I`. -/
noncomputable def diffOp (P : ℝ[X]) (I : Set ℝ) (s : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * iteratedDerivWithin i s I x

/-- The null-spaces of the two operators on the real line have only `0` in common. -/
def NullSpacesDisjoint (P Q : ℝ[X]) : Prop :=
  ∀ s : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) s →
    (∀ x, diffOp P univ s x = 0) → (∀ x, diffOp Q univ s x = 0) → ∀ x, s x = 0

/-- `s` belongs to the Sobolev space `Hⁿ(0,T)`: the derivatives of order below `n` are absolutely
continuous on `[0,T]`, and the derivative of order `n` is square integrable. -/
def InSobolev (n : ℕ) (T : ℝ) (s : ℝ → ℝ) : Prop :=
  (∀ i < n, AbsolutelyContinuousOnInterval (iteratedDerivWithin i s (Icc 0 T)) 0 T) ∧
    MemLp (iteratedDerivWithin n s (Icc 0 T)) 2 (volume.restrict (Icc 0 T))

/-- `|D₁ s - r₁|² + |D₂ s - r₂|²`, with the `L²` norm over the period `[0,T]`. -/
noncomputable def loss (P Q : ℝ[X]) (T : ℝ) (r₁ r₂ s : ℝ → ℝ) : ℝ :=
  (∫ x in Icc 0 T, (diffOp P (Icc 0 T) s x - r₁ x) ^ 2) +
    ∫ x in Icc 0 T, (diffOp Q (Icc 0 T) s x - r₂ x) ^ 2

/-- `s` solves the optimization problem. -/
def IsSolution (P Q : ℝ[X]) (T : ℝ) (r₁ r₂ s : ℝ → ℝ) : Prop :=
  InSobolev (max P.natDegree Q.natDegree) T s ∧
    ∀ u, InSobolev (max P.natDegree Q.natDegree) T u → loss P Q T r₁ r₂ s ≤ loss P Q T r₁ r₂ u

/-- The data of the problem: period `T`, operators with disjoint null-spaces, and `r₁, r₂` of period
`T` and square integrable over the period. -/
def Admissible (P Q : ℝ[X]) (T : ℝ) (r₁ r₂ : ℝ → ℝ) : Prop :=
  0 < T ∧ NullSpacesDisjoint P Q ∧ Function.Periodic r₁ T ∧ Function.Periodic r₂ T ∧
    MemLp r₁ 2 (volume.restrict (Icc 0 T)) ∧ MemLp r₂ 2 (volume.restrict (Icc 0 T))

/-- Question 1 (first part): the solution always exists and is unique. Question 2 (second part): there
are data for which the solution is not periodic. -/
theorem main :
    (∀ (P Q : ℝ[X]) (T : ℝ) (r₁ r₂ : ℝ → ℝ), Admissible P Q T r₁ r₂ →
      ∃ s, IsSolution P Q T r₁ r₂ s ∧
        ∀ u, IsSolution P Q T r₁ r₂ u → u =ᵐ[volume.restrict (Icc 0 T)] s) ∧
    (∃ (P Q : ℝ[X]) (T : ℝ) (r₁ r₂ : ℝ → ℝ), Admissible P Q T r₁ r₂ ∧
      0 < P.natDegree ∧ 0 < Q.natDegree ∧ ∃ s, IsSolution P Q T r₁ r₂ s ∧
        ¬ ∃ v : ℝ → ℝ, Function.Periodic v T ∧ EqOn v s (Icc 0 T)) := by
  sorry

end OMA.S_mo_116611_c2
