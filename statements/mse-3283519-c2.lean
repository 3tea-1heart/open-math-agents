-- corrects: mse-3283519
import Mathlib

/-!
# Conjectured formula for the Fabius function

Source: https://math.stackexchange.com/questions/3283519/conjectured-formula-for-the-fabius-function
Credit: @yhay81

Question (Vladimir Reshetnikov): is `F (m / 2 ^ n) = calF m n` for all non-negative integers
`m`, `n`, where `F` is the Fabius function and `calF m n` is the explicit double sum of the source?

What is corrected: the former edition quantified over every `F : ℝ → [-1, 1]` with
`F x = ∫ t in 0..2x, F t` and `F 1 = 1`. The source calls the Fabius function the unique such
function, but the refutation of the former edition used a different function with these two
properties, so it says nothing about the Fabius function itself.

Here the Fabius function is fixed by these two conditions together with two of its properties that
the source also mentions: it is `0` for `x ≤ 0`, and it has the rotation symmetry
`F (1 - x) = 1 - F x` on `[0, 1]` (listed there at the points `m / 2 ^ n`). The first part of `main`
says that exactly one function satisfies all of this; the second part is the conjectured identity.

Conventions: as in the source, `m / 2 ^ n` need not be reduced and `m > 2 ^ n` is allowed. The sum
over `ℓ` from `0` to `2 ^ k * m - 1` is empty for `m = 0`. All quantities are real numbers.

Not stated separately: the weaker properties of `calF` that the source proposes as a fallback, and
the limit formula for all `x` in `[0, 1]` that it derives from the conjecture.

Proof idea: the Taylor expansion of `F` at dyadic points expresses the inner sums by values of `F`,
and the q-binomial theorem evaluates the outer sum. The answer by Iosif Pinelis gives a different
formula and leaves the conjecture unconfirmed. A comment by the asker links to a Lean development of
the theory of the Fabius function; it was not consulted here.
-/

namespace OMA.S_mse_3283519_c2

/-- The Fabius function on the real line. -/
structure IsFabius (F : ℝ → ℝ) : Prop where
  mem_Icc : ∀ x, F x ∈ Set.Icc (-1 : ℝ) 1
  integral_eq : ∀ x, F x = ∫ t in (0 : ℝ)..(2 * x), F t
  map_one : F 1 = 1
  eq_zero : ∀ x ≤ 0, F x = 0
  symm : ∀ x ∈ Set.Icc (0 : ℝ) 1, F (1 - x) = 1 - F x

/-- The q-Pochhammer symbol `(a; q)_n`. -/
noncomputable def qPoch (a q : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - a * q ^ j)

/-- The q-binomial coefficient, used for `k ≤ n` only. -/
noncomputable def qBinom (q : ℝ) (n k : ℕ) : ℝ :=
  qPoch q q n / (qPoch q q k * qPoch q q (n - k))

/-- The sum of the binary digits. -/
def s2 (l : ℕ) : ℕ := (Nat.digits 2 l).sum

/-- The conjectured value at `m / 2 ^ n`. -/
noncomputable def calF (m n : ℕ) : ℝ :=
  1 / (2 ^ (n ^ 2) * qPoch (1 / 2) (1 / 2) n) *
    ∑ k ∈ Finset.range (n + 1),
      qBinom (1 / 2) n k / (2 ^ (k * (k - 1)) * ((n + k).factorial : ℝ)) *
        ∑ l ∈ Finset.range (2 ^ k * m),
          (-1 : ℝ) ^ s2 l * ((l : ℝ) - 2 ^ k * (m : ℝ) + 1 / 2) ^ (n + k)

/-- There is exactly one Fabius function, and its value at `m / 2 ^ n` is `calF m n`. -/
theorem main : (∃! F : ℝ → ℝ, IsFabius F) ∧
    ∀ F : ℝ → ℝ, IsFabius F → ∀ m n : ℕ, F ((m : ℝ) / 2 ^ n) = calF m n := by
  sorry

end OMA.S_mse_3283519_c2
