-- corrects: mo-224713
import Mathlib

/-!
# Zeros of the series `φ(s, a) = ∑_{n ≥ 0} e^{-an} (n+1)^{-s}`

Source: https://mathoverflow.net/questions/224713
Credit: @yhay81

For real `a > 0` and complex `s` let `φ(s, a) = ∑_{n ≥ 0} e^{-an} (n+1)^{-s}`. The source remarks
that `φ(s, a) ≠ 0` for `Re s > 0` when `a` is very large, asks how to analyze `φ(s, a)` for small
`a`, and conjectures that `φ(s, a) ≠ 0` for any `a > 0`.

The former edition stated only the remark about large `a`. This edition settles the conjecture,
in the negative, both as written (`s` any complex number) and with the restriction `Re s > 0`:

* for every `a > 0` the function `φ(·, a)` has a zero in `ℂ`, so the conjecture with `s` ranging
  over `ℂ` fails for every single `a`;
* for all sufficiently small `a > 0` it has a zero with `Re s > 0`, so the conjecture also fails
  when `s` is restricted to the half-plane of the remark about large `a`.

In a comment under the answers the asker says that the restriction `Re s > 0` was forgotten in the
conjecture, so the second bullet is the intended form. One of the answers points to a paper of
Garunkštis and Grigutis on the zeros of the polylogarithm `Li_s` (here `φ(s, a) = e^a Li_s(e^{-a})`);
in another comment the asker gives thanks for the paper and calls the conjecture quite wrong.

The question whether there is a known method to analyze `φ(s, a)` for small `a` has no precise
formal answer and is not stated here; the second bullet is a result about small `a`.

Conventions: `(n+1)^{-s}` is the principal power, `exp (-s log (n+1))`. For `a > 0` the series
converges absolutely for every complex `s`, so the `tsum` below is its ordinary sum.

The other answer to the question derives the existence of zeros for every `a > 0` from the Hadamard
product formula.
-/

namespace OMA.S_mo_224713_c2

open Filter Topology

/-- `φ(s, a) = ∑_{n ≥ 0} e^{-an} (n+1)^{-s}`. -/
noncomputable def phi (s : ℂ) (a : ℝ) : ℂ :=
  ∑' n : ℕ, (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)

/-- For every `a > 0` the function `φ(·, a)` has a complex zero, and for all sufficiently small
`a > 0` it has a zero in the half-plane `Re s > 0`. -/
theorem main :
    (∀ a : ℝ, 0 < a → ∃ s : ℂ, phi s a = 0) ∧
    (∀ᶠ a : ℝ in 𝓝[>] 0, ∃ s : ℂ, 0 < s.re ∧ phi s a = 0) := by
  sorry

end OMA.S_mo_224713_c2
