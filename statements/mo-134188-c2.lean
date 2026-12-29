-- corrects: mo-134188
import Mathlib

/-!
# Simultaneous Linear System

Source: https://mathoverflow.net/questions/134188
Credit: @yhay81

The question: given an `n × n` matrix `φ` and a vector `X`, solve for the vectors `Φ`, `Ω` with
`Φ i = ∑ l, φ i l * X l / Ω l` and `Ω j = ∑ l, φ l j * X l / Φ l`.

The former edition rewrote the system as an equivalent polynomial system and did not solve it.

Range treated here: `φ` has nonnegative entries, `X` has positive entries, and the solutions sought
have positive entries. The source states no sign conditions; the asker says in comments that the
system comes from economics, that the method he looks for seems to use an iterative process, and
that it probably needs an additional assumption. Matrices with negative entries, vectors `X` with
zero or negative entries, and solutions with negative entries are not treated.

The statement:
1. a solution exists exactly when some nonnegative matrix with the same positive positions as `φ`
   has row sums `X` and column sums `X`;
2. if a solution exists, then applying the two equations in turn, from any positive start `Ω₀`,
   converges to a solution;
3. given one solution `(Φ, Ω)`, the others are the positive pairs with the same products
   `Φ i * Ω j` at all positions where `φ i j` is positive;
4. if all entries of `φ` are positive, a solution exists and it is unique up to the scaling
   `(t⁻¹ Φ, t Ω)`, `t > 0`. That this scaling preserves solutions is noted in the answer by
   Bob Terrell.

With `u = X / Ω` and `v = X / Φ` the system says that the matrix `v i * φ i j * u j` has row sums `X`
and column sums `X`, so this is a matrix scaling problem.
-/

namespace OMA.S_mo_134188_c2

open Filter Topology

/-- The right-hand side of the first equation, as a function of `Ω`. -/
noncomputable def rowUpdate {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (X Ω : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => ∑ l, φ i l * X l / Ω l

/-- The right-hand side of the second equation, as a function of `Φ`. -/
noncomputable def colUpdate {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (X Φ : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => ∑ l, φ l j * X l / Φ l

/-- `(Φ, Ω)` is a solution of the system with positive coordinates. -/
def IsPosSolution {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (X Φ Ω : Fin n → ℝ) : Prop :=
  (∀ i, 0 < Φ i) ∧ (∀ j, 0 < Ω j) ∧
    (∀ i, Φ i = ∑ l, φ i l * X l / Ω l) ∧ (∀ j, Ω j = ∑ l, φ l j * X l / Φ l)

/-- The iteration that starts at `Ω₀` and applies the two equations in turn. -/
noncomputable def iter {n : ℕ} (φ : Matrix (Fin n) (Fin n) ℝ) (X Ω₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => Ω₀
  | k + 1 => colUpdate φ X (rowUpdate φ X (iter φ X Ω₀ k))

theorem main : ∀ (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ),
    (∀ i j, 0 ≤ φ i j) → (∀ i, 0 < X i) →
    -- (1) when the system can be solved
    ((∃ Φ Ω, IsPosSolution φ X Φ Ω) ↔
      ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ B i j) ∧ (∀ i j, 0 < B i j ↔ 0 < φ i j) ∧
        (∀ i, ∑ j, B i j = X i) ∧ (∀ j, ∑ i, B i j = X j)) ∧
    -- (2) the iteration solves it
    ((∃ Φ Ω, IsPosSolution φ X Φ Ω) → ∀ Ω₀ : Fin n → ℝ, (∀ j, 0 < Ω₀ j) →
      ∃ Φ Ω, IsPosSolution φ X Φ Ω ∧
        Tendsto (fun k => rowUpdate φ X (iter φ X Ω₀ k)) atTop (𝓝 Φ) ∧
        Tendsto (iter φ X Ω₀) atTop (𝓝 Ω)) ∧
    -- (3) all solutions, given one of them
    (∀ Φ Ω, IsPosSolution φ X Φ Ω → ∀ Φ' Ω' : Fin n → ℝ, (∀ i, 0 < Φ' i) → (∀ j, 0 < Ω' j) →
      (IsPosSolution φ X Φ' Ω' ↔ ∀ i j, 0 < φ i j → Φ' i * Ω' j = Φ i * Ω j)) ∧
    -- (4) positive entries give existence, and uniqueness up to scaling
    ((∀ i j, 0 < φ i j) → (∃ Φ Ω, IsPosSolution φ X Φ Ω) ∧
      ∀ Φ Ω, IsPosSolution φ X Φ Ω → ∀ Φ' Ω' : Fin n → ℝ,
        (IsPosSolution φ X Φ' Ω' ↔ ∃ t : ℝ, 0 < t ∧ Φ' = t⁻¹ • Φ ∧ Ω' = t • Ω)) := by
  sorry

end OMA.S_mo_134188_c2
