-- corrects: mo-378708
import Mathlib

/-!
# Bounds for a weighted sum over the integral points of an ellipse

Source: https://mathoverflow.net/questions/378708
Credit: @yhay81

For `q ^ 2 - 4 * p * r < 0` the source takes the set `Z` of integral points of the ellipse
`p x^2 + q x y + r y^2 + s x + t y + u = 0`, puts `M = ∑ (α X + β Y)` over `(X, Y)` in `Z` with
nonnegative integers `α`, `β`, and asks: are there bounds on `M` using `p, q, r, s, t, u, |Z|, α, β`?

The statement answers yes with an explicit two-sided bound. Write `D = 4 p r - q^2` and
`N(a, b) = r a^2 - q a b + p b^2`. Then `Z` is finite and `M` differs from `|Z|` times the value of
`α x + β y` at the centre of the ellipse by at most
`|Z| * √(4 * N(α, β) * (N(s, t) - u * D)) / D`.
The last part says that equality occurs for an ellipse with integer coefficients, positive
radicand and exactly one integral point, so the constant 4 cannot be lowered.

The former edition had no linear terms `s x + t y` and no condition on `q ^ 2 - 4 * p * r`; its sum
is zero by symmetry. Here all six coefficients are present. They are real numbers, since the source
does not say that they are integers.

Not treated: the general question whether there are tools to bound `M`, and the conjecture that a
formula parameterized by four non-cyclic integral points of the ellipse gives the exact value of
`M` (the source does not say what counts as a formula).
-/

namespace OMA.S_mo_378708_c2

/-- The integral points of `p x^2 + q x y + r y^2 + s x + t y + u = 0`. -/
def Z (p q r s t u : ℝ) : Set (ℤ × ℤ) :=
  {v | p * (v.1 : ℝ) ^ 2 + q * v.1 * v.2 + r * (v.2 : ℝ) ^ 2 + s * v.1 + t * v.2 + u = 0}

/-- The sum of `α X + β Y` over the integral points `(X, Y)`. -/
noncomputable def M (p q r s t u : ℝ) (α β : ℕ) : ℝ :=
  ∑ᶠ v ∈ Z p q r s t u, ((α : ℝ) * (v.1 : ℝ) + (β : ℝ) * (v.2 : ℝ))

/-- `D = 4 p r - q^2`, positive for an ellipse. -/
def D (p q r : ℝ) : ℝ := 4 * p * r - q ^ 2

/-- The quadratic form `N(a, b) = r a^2 - q a b + p b^2`. -/
def N (p q r a b : ℝ) : ℝ := r * a ^ 2 - q * a * b + p * b ^ 2

/-- The value of `α x + β y` at the centre of the ellipse. -/
noncomputable def centre (p q r s t : ℝ) (α β : ℕ) : ℝ :=
  α * ((q * t - 2 * r * s) / D p q r) + β * ((q * s - 2 * p * t) / D p q r)

/-- The bound for the distance between `α X + β Y` and its value at the centre. -/
noncomputable def radius (p q r s t u : ℝ) (α β : ℕ) : ℝ :=
  √(4 * N p q r α β * (N p q r s t - u * D p q r)) / D p q r

theorem main :
    (∀ p q r s t u : ℝ, q ^ 2 - 4 * p * r < 0 → ∀ α β : ℕ,
      (Z p q r s t u).Finite ∧
      |M p q r s t u α β - (Z p q r s t u).ncard * centre p q r s t α β|
        ≤ (Z p q r s t u).ncard * radius p q r s t u α β) ∧
    (∃ p q r s t u : ℤ, ∃ α β : ℕ, q ^ 2 - 4 * p * r < 0 ∧
      (Z p q r s t u).ncard = 1 ∧ 0 < radius p q r s t u α β ∧
      |M p q r s t u α β - (Z p q r s t u).ncard * centre p q r s t α β|
        = (Z p q r s t u).ncard * radius p q r s t u α β) := by
  sorry

end OMA.S_mo_378708_c2
