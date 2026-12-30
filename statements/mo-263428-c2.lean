-- corrects: mo-263428
import Mathlib

/-!
# The modulus of the lower incomplete gamma function on a vertical line

Source: https://mathoverflow.net/questions/263428
Credit: @yhay81

The question: for fixed real `a, c, d` with `c > 0`, find `f` such that
`|γ(a + ib, c + id)| ∼ f(a, b, c, d)` as `|b| → ∞`, where `γ` is the lower incomplete gamma function.

The answer stated here, for all real `a, c, d` with `c > 0`:
`f(a, b, c, d) = |c + id| ^ a * exp (-c - b * arctan (d / c)) / |b|`.

The former edition stated Stirling's formula for `n!` and did not mention the incomplete gamma
function.

Conventions. Powers `z ^ s` use the principal branch. For `Re s > 0`, `γ(s, z)` is the integral of
`t ^ (s - 1) * exp (-t)` from `0` to `z`. Since the question allows every real `a`, `γ` is defined
here by the power series `z ^ s * ∑ (-z) ^ k / (k! * (s + k))`, which also makes sense for
`Re s ≤ 0`, except at the poles `s = 0, -1, -2, ...`; these play no role for `b ≠ 0`. The first part
of the theorem says that this series is the integral along the segment from `0` to `z` when
`Re s > 0` and `Re z > 0`. The second part is the asymptotic formula; the filter `cocompact ℝ` is
`|b| → ∞`, so both signs of `b` are covered.

In a comment, Johannes Trost pointed to the known expansions for a large first parameter
(DLMF 8.11(ii) and the Wolfram functions site) and suggested inserting `a + ib` there.
The asker also mentions an unsuccessful search for an infinite product; that is not treated here.
-/

namespace OMA.S_mo_263428_c2

/-- The lower incomplete gamma function `γ(s, z)`, by its power series in `z`. -/
noncomputable def lowerGamma (s z : ℂ) : ℂ :=
  z ^ s * ∑' k : ℕ, (-z) ^ k / ((k.factorial : ℂ) * (s + k))

theorem main :
    (∀ s z : ℂ, 0 < s.re → 0 < z.re →
      lowerGamma s z =
        ∫ t in (0 : ℝ)..1, ((t : ℂ) * z) ^ (s - 1) * Complex.exp (-((t : ℂ) * z)) * z) ∧
    ∀ a c d : ℝ, 0 < c →
      Asymptotics.IsEquivalent (Filter.cocompact ℝ)
        (fun b : ℝ => ‖lowerGamma (a + b * Complex.I) (c + d * Complex.I)‖)
        (fun b : ℝ => ‖(c + d * Complex.I : ℂ)‖ ^ a *
          Real.exp (-c - b * Real.arctan (d / c)) / |b|) := by
  sorry

end OMA.S_mo_263428_c2
