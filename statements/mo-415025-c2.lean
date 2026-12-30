-- corrects: mo-415025
import Mathlib

/-!
# Evaluating ∑ n^k n! in p-adics, and its connection to the summation of divergent series

Source: https://mathoverflow.net/questions/415025
Credit: @yhay81

The question recalls that `∑_{n≥1} n · n! = -1` in the `p`-adic numbers and that the same value
comes out in the reals by a method for divergent series: `∑_{n≥0} n! x^n` is replaced by the
integral `∫_0^∞ e^(-t) / (1 - x t) dt`, where the singularity at `t = 1/x` is removed by a gap
`(1/x - ε, 1/x + ε)`, and each factor `n` is produced by the operator `x d/dx`, evaluated at
`x = 1`. As a second test it notes `∑_{n≥1} n² · n! = -∑_{n≥1} n!` on both sides (the integral
minus `1` stands for the series that starts at `n = 1`). It then asks: `Can it be shown that the
sum ∑_{n≥1} n^k · n! in the p-adics agrees with the divergent series summation in the real
numbers?`

Stated here: yes, for every `k ≥ 0`, in the sense of the two tests of the asker. A `p`-adic number
and a real number cannot be compared directly, so `agree` means that both sides obey the same
evaluation. There are integers `a k`, `b k`, depending on `k` only, with

  `∑_{n≥1} n^k n! = a k + b k · ∑_{n≥1} n!`

in `ℚ_[p]` for every prime `p`, and also for the real regularised values. The integers are given by
the recurrences in the statement, which determine them; the first pairs `(a k, b k)` are `(0, 1)`,
`(-1, 0)`, `(0, -1)`, `(2, 1)`, `(-3, 2)`. The pairs for `k = 1` and `k = 2` are the two tests.

For `k = 0` the identity is trivial. The statement does not compare the `p`-adic number `∑_{n≥1} n!`
with the real value `F 1 - 1`: the asker wonders about this too, but, as a comment by KConrad says,
it is unclear what checking such an agreement means. All other sums are expressed relative to these
two values.

The real side in detail. `F x` is the limit, as `ε → 0` from the right, of the integral with the
symmetric gap (this determines `F` on `x > 0`, and the existence of the limit is part of the
statement). `F` is infinitely differentiable on `x > 0`. The real value of `∑_{n≥1} n^k n!` is
`(x d/dx)^k (F - 1)` at `x = 1`; for `k ≥ 1` the constant `1` has no effect. (The source writes
`d/dx x d/dx` for `k = 2`; at `x = 1` this has the same value as `(x d/dx)^2`.)

Conventions. The series over `n ≥ 1` is indexed by `n + 1` with `n : ℕ`. The statement includes that
the `p`-adic series are summable, so that `∑'` is their true sum.

What was wrong with the former edition: it stated only the two telescoping sums `∑ n · n! = -1` and
`∑ n! (n² + 1) = 1` in `ℚ_[p]`, without general `k` and without the real regularisation.

Not covered: the open-ended follow-up questions, whether there is a reason for the connection and
whether there is a more general agreement under certain conditions.

The post has no answers. A comment by Fedor Petrov notes that the two tests telescope. That the
`p`-adic sums have the form `a k + b k · ∑_{n≥1} n!` with integers `a k`, `b k` is known: M. Ram Murty
and S. Sumner, On the p-adic series ∑ n^k n!, CRM Proc. Lecture Notes 36 (2004), 219-227, who refer
to earlier work of B. Dragovich. The proof here shows that both sides satisfy the same recurrence in
`k`: on the `p`-adic side by telescoping `(n+1)^k (n+1)! - n^k n!`, on the real side because
`F = 1 + x (x d/dx + 1) F`.
-/

namespace OMA.S_mo_415025_c2

open Filter Topology MeasureTheory
open scoped ContDiff

/-- The integral of `e^(-t) / (1 - x t)` over `t > 0` without the symmetric gap
`(1/x - ε, 1/x + ε)` around the singularity `t = 1/x`. -/
noncomputable def cutIntegral (x ε : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(1 / x - ε), Real.exp (-t) / (1 - x * t)) +
    ∫ t in Set.Ioi (1 / x + ε), Real.exp (-t) / (1 - x * t)

/-- The operator `x d/dx`. -/
noncomputable def xDeriv (f : ℝ → ℝ) : ℝ → ℝ := fun x => x * deriv f x

/-- The `p`-adic sums `∑_{n≥1} n^k n!` and their real regularisations `(x d/dx)^k (F - 1)` at
`x = 1` are given by the same integers `a k`, `b k` in terms of the case `k = 0`. -/
theorem main :
    ∃ F : ℝ → ℝ,
      (∀ x : ℝ, 0 < x → Tendsto (cutIntegral x) (𝓝[>] 0) (𝓝 (F x))) ∧
      ContDiffOn ℝ ∞ F (Set.Ioi 0) ∧
      ∃ a b : ℕ → ℤ,
        (a 0 = 0 ∧ ∀ k, a (k + 1) = a k - ∑ j ∈ Finset.range (k + 1), (k + 1).choose j * a j - 1) ∧
        (b 0 = 1 ∧ ∀ k, b (k + 1) = b k - ∑ j ∈ Finset.range (k + 1), (k + 1).choose j * b j) ∧
        ∀ k : ℕ,
          (∀ (p : ℕ) [Fact p.Prime],
            Summable (fun n : ℕ => ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p])) ∧
            ∑' n : ℕ, ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]) =
              a k + b k * ∑' n : ℕ, ((n + 1).factorial : ℚ_[p])) ∧
          xDeriv^[k] (fun x => F x - 1) 1 = a k + b k * (F 1 - 1) := by
  sorry

end OMA.S_mo_415025_c2
