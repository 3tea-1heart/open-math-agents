-- corrects: mo-208877
import Mathlib

/-!
# How likely is a random sign vector to have a flat discrete Fourier transform?

Source: https://mathoverflow.net/questions/208877
Credit: @yhay81

The source takes the `n`-dimensional discrete Fourier transform `D_{s,t} = ω^{st}`,
`ω = exp(-2πi/n)`, and a vector `x` chosen uniformly at random from `{±1}^n`. After the general
question how `‖Dx‖_∞` is distributed, it asks precisely:

"Is it known, for instance, the probability that `‖Dx‖_∞ ≤ 5√n`? We know that this probability is
at least `2^{-n}`, but is this the correct estimate? Should it be closer to `n^c/2^n`, higher, or
lower?"

The statement below answers this question: the probability is higher. For every real constant `c`,
the quotient of `P(‖Dx‖_∞ ≤ 5√n)` by `n^c/2^n` tends to infinity as `n → ∞` (over all `n`, not
only along special values). In particular (`c = 0`) the bound `2^{-n}` is not the correct
estimate, and no estimate of the form `n^c/2^n` is.

What was wrong with the former edition: it stated only the three deterministic facts which the
source recalls as background (`D` is `√n` times a unitary, `‖Dx‖_∞ ≥ ‖x‖₂`, and `‖Dx‖_∞ ≥ √n`
for sign vectors), and nothing about a random sign vector.

Conventions: indices `s, t` run over `0, …, n-1`; a sign vector is a function `Fin n → ℤˣ` (the
units of `ℤ` are `1` and `-1`); the probability is the number of sign vectors with the property
divided by `2^n`; `‖Dx‖_∞ ≤ K√n` says that every entry of `Dx` has absolute value at most `K√n`.

Not stated here: the open-ended question about the whole distribution of `‖Dx‖_∞`, and the exact
rate of the probability at `5√n`.

The argument is our own: a truncated Rudin-Shapiro sequence has `‖Dx‖_∞ ≤ (2 + √2)√n` for every
`n`, and changing any `k` of its signs moves each entry of `Dx` by at most `2k`, so for fixed `k`
and large `n` there are at least `n.choose k` sign vectors with `‖Dx‖_∞ ≤ 5√n`.
-/

namespace OMA.S_mo_208877_c2

open Finset

/-- `(Dx)_s = ∑_t ω^{st} x_t` with `ω = exp(-2πi/n)`, for a sign vector `x`. -/
noncomputable def dft (n : ℕ) (x : Fin n → ℤˣ) (s : Fin n) : ℂ :=
  ∑ t : Fin n, Complex.exp (-2 * Real.pi * Complex.I / n) ^ ((s : ℕ) * (t : ℕ)) * ((x t : ℤ) : ℂ)

open Classical in
/-- The probability that `‖Dx‖_∞ ≤ K√n` for `x` uniformly distributed on `{±1}^n`. -/
noncomputable def prob (n : ℕ) (K : ℝ) : ℝ :=
  (#{x : Fin n → ℤˣ | ∀ s, ‖dft n x s‖ ≤ K * √n} : ℝ) / 2 ^ n

/-- `P(‖Dx‖_∞ ≤ 5√n)` is of larger order than `n^c/2^n`, for every constant `c`. -/
theorem main : ∀ c : ℝ,
    Filter.Tendsto (fun n : ℕ => prob n 5 / ((n : ℝ) ^ c / 2 ^ n)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_208877_c2
