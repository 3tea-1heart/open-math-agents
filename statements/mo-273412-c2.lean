-- corrects: mo-273412
import Mathlib

/-!
# Does Karatsuba's strong conjecture follow from the Lindelöf Hypothesis?

Source: https://mathoverflow.net/questions/273412
Credit: Sudharsan Rajendiran

Let `F(T, Δ)` be the maximum of `|ζ(1/2 + it)|` for `t` in `[T, T + Δ]`. Karatsuba's strong
conjecture says that there is a constant `A > 0` such that `F(T, 1 / log T) ≥ T^(-A)`. The question:
does it follow from the Lindelöf Hypothesis?

What changed: the original statement was Karatsuba's conjecture without the Lindelöf Hypothesis. The
question asks for the implication, so the hypothesis is added.

## Conventions

* `Lindelof`: for every `ε > 0`, `|ζ(1/2 + it)| ≤ C |t|^ε` for all real `t` with `|t| ≥ 1`, where
  `C` depends on `ε`.
* The inequality on `F` is meant for large `T`, that is, for `T ≥ T₀`.
* Since `|ζ(1/2 + it)|` is continuous in `t`, the maximum is at least `T^(-A)` if and only if this
  holds for some `t` in the interval.
-/

namespace OMA.S_mo_273412_c2

/-- The Lindelöf Hypothesis: `ζ(1/2 + it) = O_ε(|t|^ε)` for every `ε > 0`. -/
def Lindelof : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ |t| →
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ ε

/-- The Lindelöf Hypothesis implies Karatsuba's strong conjecture. -/
theorem main : Lindelof →
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  sorry

end OMA.S_mo_273412_c2
