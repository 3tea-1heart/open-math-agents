-- corrects: mo-73705
import Mathlib

/-!
# Uniqueness of the solution of `z^N - ln z - 1/N - ln N / N = 2πik/n`, and injectivity of `e^(z^N)/z`

Source: https://mathoverflow.net/questions/73705
Credit: @yhay81

The source fixes positive integers `N`, `n`, takes the logarithm with imaginary part in `(0, 2π)`, and asks
whether for each `1 ≤ k ≤ n` the equation (1) `z^N - ln z - 1/N - ln N / N = 2πik/n` has exactly one solution
in `U_N(ε)` for all small `ε`, where `U_N(ε)` is the ball `B(0, N^(1/N))` without `0` and without the balls
`B(w_j, ε)`, `w_j = N^(-1/N) e^(2πij/N)`, `1 ≤ j ≤ N`. The title asks whether a function is injective; the
text proposes to get the uniqueness in (1) from the injectivity of `g(z) = e^(z^N)/z` on `U_N(ε)`.

The former edition states the question for (1) and all `N`, `n`, `k` at once, so that the single case
`N = n = k = 1` refutes it. This edition answers the question for every pair `N`, `n`:

1. Equation (1) as written has exactly one solution for every `1 ≤ k ≤ n` exactly when `N = 7` and `n = 1`.
2. Equation (1) modulo `2πi`, that is `g(z) = e^(1/N + ln N / N + 2πik/n)`, where the branch of the logarithm
   and the sign of the right side play no role: uniqueness always fails for `k = n`, and it holds for all
   `1 ≤ k < n` exactly when `N = 1` or `n = 1` (for `n = 1` there is no such `k`).
3. `g` is injective on `U_N(ε)` for all small `ε` exactly when `N = 1`.
4. If the radius `N^(1/N)` of the large ball is replaced by a real number `ρ`, then `g` is injective for all
   small `ε` exactly when `ρ ≤ N^(-1/N)`.

Convention: the removed balls are open. The source also mentions the Jacobian conjecture and a lower bound for
`|g'|` as a possible method; these remarks are not treated.
-/

namespace OMA.S_mo_73705_c2

/-- The radius `N^(1/N)` of the large ball. -/
noncomputable def radius (N : ℕ) : ℝ := (N : ℝ) ^ (1 / (N : ℝ))

/-- The points `w_j = N^(-1/N) e^(2πij/N)`. -/
noncomputable def w (N j : ℕ) : ℂ :=
  1 / (radius N : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / N)

/-- `B(0, ρ)` without the balls `B(w_j, ε)`, `1 ≤ j ≤ N`, and without `0`.
The set `U_N(ε)` of the source is `U N (radius N) ε`. -/
def U (N : ℕ) (ρ ε : ℝ) : Set ℂ :=
  (Metric.ball 0 ρ \ ⋃ j ∈ Finset.Icc 1 N, Metric.ball (w N j) ε) \ {0}

/-- The function `g(z) = e^(z^N)/z`. -/
noncomputable def g (N : ℕ) (z : ℂ) : ℂ := Complex.exp (z ^ N) / z

/-- Equation (1); `l` is the logarithm of `z` with imaginary part in `(0, 2π)`. -/
def Equation (N n k : ℕ) (z : ℂ) : Prop :=
  ∃ l : ℂ, Complex.exp l = z ∧ 0 < l.im ∧ l.im < 2 * Real.pi ∧
    z ^ N - l - 1 / N - (Real.log N : ℂ) / N = 2 * Real.pi * Complex.I * k / n

/-- Equation (1) modulo `2πi`, written with `g`. -/
def EquationMod (N n k : ℕ) (z : ℂ) : Prop :=
  g N z = Complex.exp (1 / N + (Real.log N : ℂ) / N + 2 * Real.pi * Complex.I * k / n)

/-- For all small `ε > 0` there is exactly one `z` in `U_N(ε)` with the property `E`. -/
def UniqueSolution (N : ℕ) (E : ℂ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∃! z : ℂ, z ∈ U N (radius N) ε ∧ E z

theorem main :
    (∀ N n : ℕ, 0 < N → 0 < n →
      ((∀ k : ℕ, 1 ≤ k → k ≤ n → UniqueSolution N (Equation N n k)) ↔ N = 7 ∧ n = 1)) ∧
    (∀ N n : ℕ, 0 < N → 0 < n →
      ¬ UniqueSolution N (EquationMod N n n) ∧
      ((∀ k : ℕ, 1 ≤ k → k < n → UniqueSolution N (EquationMod N n k)) ↔ N = 1 ∨ n = 1)) ∧
    (∀ N : ℕ, 0 < N →
      ((∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Set.InjOn (g N) (U N (radius N) ε)) ↔ N = 1)) ∧
    (∀ N : ℕ, 0 < N → ∀ ρ : ℝ,
      ((∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Set.InjOn (g N) (U N ρ ε)) ↔
        ρ ≤ 1 / radius N)) := by
  sorry

end OMA.S_mo_73705_c2
