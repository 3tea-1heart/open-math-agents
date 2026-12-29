-- corrects: arxiv-2606.01764
import Mathlib

/-!
# Dynamic stepsizes alone accelerate the last iterate of Extragradient (biaffine min-max problems)

Source: https://arxiv.org/abs/2606.01764 (Yue Wu, Weiqiang Zheng, Yang Cai, Haipeng Luo,
Accelerating Min-Max Optimization via Power-Law Stepsizes)
Credit: @yhay81

The question of the paper: can the last-iterate convergence of the Extragradient method (EG) on
unconstrained biaffine min-max problems be accelerated by the choice of the stepsizes alone? The
paper answers it positively, and this edition states that answer.

EG with extrapolation stepsizes `γ t` and update stepsizes `η t` is `eg`; the error of the last
iterate is the gradient norm `gradNorm`. The theorem has three parts.

1. Baseline: with constant stepsizes `γ` and `η`, equal or not, no better rate than `T ^ (-1/2)`
   is possible: for each `T ≥ 1` some `L`-smooth problem has error at least `c L R T ^ (-1/2)`.
   (The paper quotes this bound for equal constant stepsizes.)
2. One stepsize (`γ t = η t`): for every `ε > 0` there is a schedule with error at most
   `C L R T ^ (-2/3 + ε)`.
3. Two stepsizes: for every `ε > 0` there is a schedule with error at most `C L R T ^ (-1 + ε)`.

In 2 and 3 the schedule is deterministic and positive, depends only on `ε` and `L`, and serves all
dimensions, all `L`-smooth biaffine problems with a saddle point, all starting points and all
`T ≥ 1` at once; `C` depends only on `ε`, and `R` is the distance from the start to the saddle point.

Parts 2 and 3 are the deterministic bounds of the two upper-bound theorems of the paper, stated as
existence of a schedule; the paper gives explicit ones (for small `ε`).

The former edition stated five auxiliary real-analysis lemmas of Appendix A, not this question.
Not treated here: the paper's lower bound for schedules with one stepsize, its randomized
schedules, its results on linear rates and on Optimistic Gradient, and the questions its conclusion
leaves open (convex-concave problems, monotone variational inequalities, other algorithms such as
Optimistic Gradient).
-/

namespace OMA.S_arxiv_2606_01764_c2

open scoped RealInnerProductSpace

/-- The Euclidean space `ℝ ^ n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ}

/-- The Euclidean norm of a pair `z = (x, y)`. -/
noncomputable def pairNorm (z : E n × E m) : ℝ := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

/-- The gradient operator `G z = (∇ₓ ℓ (x, y), -∇ᵧ ℓ (x, y))` of a min-max problem. -/
noncomputable def G (l : E n → E m → ℝ) (z : E n × E m) : E n × E m :=
  (gradient (fun x => l x z.2) z.1, -gradient (fun y => l z.1 y) z.2)

/-- The gradient norm, which measures the error of a point. -/
noncomputable def gradNorm (l : E n → E m → ℝ) (z : E n × E m) : ℝ := pairNorm (G l z)

/-- The iterates of Extragradient: an extrapolation step with stepsize `γ t`, then an update step
with stepsize `η t`. -/
noncomputable def eg (l : E n → E m → ℝ) (γ η : ℕ → ℝ) (z₀ : E n × E m) : ℕ → E n × E m
  | 0 => z₀
  | t + 1 => eg l γ η z₀ t - η t • G l (eg l γ η z₀ t - γ t • G l (eg l γ η z₀ t))

/-- `ℓ (x, y) = xᵀ A y + pᵀ y + xᵀ q + c`. -/
def IsBiaffine (l : E n → E m → ℝ) : Prop :=
  ∃ (A : E m →L[ℝ] E n) (p : E m) (q : E n) (c : ℝ),
    ∀ x y, l x y = ⟪x, A y⟫ + ⟪p, y⟫ + ⟪x, q⟫ + c

/-- `ℓ` is `L`-smooth: its gradient operator is `L`-Lipschitz. -/
def IsSmooth (l : E n → E m → ℝ) (L : ℝ) : Prop :=
  ∀ z w, pairNorm (G l z - G l w) ≤ L * pairNorm (z - w)

/-- `z` is a saddle point of `min_x max_y ℓ (x, y)`. -/
def IsSaddle (l : E n → E m → ℝ) (z : E n × E m) : Prop :=
  ∀ x y, l z.1 y ≤ l z.1 z.2 ∧ l z.1 z.2 ≤ l x z.2

/-- With the schedule `γ, η`, the last iterate of EG has error at most `C L R T ^ (-r)` for every
`T ≥ 1`, on every `L`-smooth biaffine problem with a saddle point, in all dimensions. -/
def HasRate (γ η : ℕ → ℝ) (L C r : ℝ) : Prop :=
  ∀ (n m : ℕ) (l : E n → E m → ℝ), IsBiaffine l → IsSmooth l L →
    ∀ zs, IsSaddle l zs → ∀ z₀, ∀ T : ℕ, 1 ≤ T →
      gradNorm l (eg l γ η z₀ T) ≤ C * L * pairNorm (z₀ - zs) * (T : ℝ) ^ (-r)

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∀ γ η R : ℝ, 0 < R → ∀ T : ℕ, 1 ≤ T →
      ∃ l : E 1 → E 1 → ℝ, IsBiaffine l ∧ IsSmooth l L ∧ ∃ zs z₀, IsSaddle l zs ∧
        pairNorm (z₀ - zs) = R ∧
        c * L * R * (T : ℝ) ^ (-(1 / 2) : ℝ) ≤
          gradNorm l (eg l (fun _ => γ) (fun _ => η) z₀ T)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∃ η : ℕ → ℝ, (∀ t, 0 < η t) ∧
      HasRate η η L C (2 / 3 - ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∃ γ η : ℕ → ℝ,
      (∀ t, 0 < γ t ∧ 0 < η t) ∧ HasRate γ η L C (1 - ε)) := by
  sorry

end OMA.S_arxiv_2606_01764_c2
