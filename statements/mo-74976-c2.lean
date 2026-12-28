-- corrects: mo-74976
import Mathlib

/-!
# Acceleration via smoothing: asymptotics of f(n) - γ and F(n)/n - γ

Source: https://mathoverflow.net/questions/74976
Credit: @yhay81

The source sets f(t) = (sum over 1 <= n <= t of 1/n) - ln t and F(t) = integral of f over [0, t].
Its question (1) asks for asymptotic estimates for f(n) - γ and F(n)/n - γ, where γ is Euler's
constant and n = 1, 2, 3, ...

The former edition stated only the closed formula for F(t) that the source notes on the way.
This edition states an answer to question (1): F(n)/n = f(n) for every n >= 1, and for every K >= 0
both f(n) - γ and F(n)/n - γ are equal to
  1/(2n) - (sum over 1 <= k <= K of B_{2k} / (2k n^{2k})) + O(1/n^{2K+2})   as n → ∞,
where B_{2k} are the Bernoulli numbers. For K = 0 this reads 1/(2n) + O(1/n^2). In particular
F(n)/n does not converge to γ faster than f(n), contrary to what the source reports as appearing
empirically.

The identity F(n) = n f(n) was pointed out by Andrew in a comment and confirmed by the asker,
James Propp, in his answer; the leading term 1/(2n) was given by Will Sawin in a comment.

Conventions: t is real, the sum runs up to the floor of t, and Real.log 0 = 0 in Lean, which
changes f at one point only and so does not affect the integral. The implied constant may depend on K.

Not treated: question (2) (whether the method is in the literature), question (3) (the optimal
amount of smoothing), and the closing question on the relation to Cesaro summation.
-/

namespace OMA.S_mo_74976_c2

open Filter Asymptotics

/-- f(t) = (sum over 1 <= n <= t of 1/n) - ln t. -/
noncomputable def f (t : ℝ) : ℝ := (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) / n) - Real.log t

/-- F(t) = integral of f over [0, t]. -/
noncomputable def F (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, f s

/-- The partial expansion 1/(2n) - (sum over 1 <= k <= K of B_{2k} / (2k n^{2k})). -/
noncomputable def expansion (K n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ)) -
    ∑ k ∈ Finset.Icc 1 K, (bernoulli (2 * k) : ℝ) / (2 * (k : ℝ) * (n : ℝ) ^ (2 * k))

theorem main :
    (∀ n : ℕ, 1 ≤ n → F n / n = f n) ∧
    ∀ K : ℕ,
      ((fun n : ℕ => f n - Real.eulerMascheroniConstant - expansion K n)
        =O[atTop] fun n : ℕ => 1 / (n : ℝ) ^ (2 * K + 2)) ∧
      ((fun n : ℕ => F n / n - Real.eulerMascheroniConstant - expansion K n)
        =O[atTop] fun n : ℕ => 1 / (n : ℝ) ^ (2 * K + 2)) := by
  sorry

end OMA.S_mo_74976_c2
