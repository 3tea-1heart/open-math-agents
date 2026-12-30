-- corrects: mo-350643
import Mathlib

/-!
# Decay of the exponential of an operator with negative spectral abscissa

Source: https://mathoverflow.net/questions/350643
Credit: @yhay81

The source takes a compact operator `A` on a complex Banach space `X` and puts
`L = sup {Re z : z in spectrum of A}`. It recalls that in finite dimension `L < 0` implies
`‖exp(tA)‖ → 0` as `t → ∞`, and asks whether this is also true in the general case. This is its only
question.

The former edition assumed `A` compact and `X` infinite-dimensional. Then `0` lies in the spectrum,
so `L < 0` is impossible and that statement holds vacuously.

This edition states the implication for every bounded operator `A` on every complex Banach space `X`.
It contains the case asked about (compact `A`, any `X`) and is not vacuous in infinite dimension
(take `A = -1`). Jochen Glueck's comment under the question says that the implication holds in this
generality and names the spectral mapping theorem as a way to prove it.

Conventions: `spectrum ℂ A` is taken in the algebra `X →L[ℂ] X` of bounded operators; `L` is the real
`sSup` of the real parts. The norm is the operator norm and `t` is real. For `X = 0` the
spectrum is empty and `sSup ∅ = 0`, so the hypothesis fails and nothing is claimed.
-/

namespace OMA.S_mo_350643_c2

theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : X →L[ℂ] X),
    sSup (Complex.re '' spectrum ℂ A) < 0 →
    Filter.Tendsto (fun t : ℝ => ‖NormedSpace.exp ((t : ℂ) • A)‖) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_350643_c2
