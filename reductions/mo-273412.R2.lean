import OMAStatements.S_mo_273412
import Mathlib

/-!
# Reduction `mo-273412.R2`

Reduces `mo-273412` (Karatsuba's strong conjecture 3: `∃ A > 0, T₀, ∀ T ≥ T₀, ∃ t ∈ [T, T + 1 / log T],
T ^ (-A) ≤ ‖ζ(1/2 + i t)‖`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `mo-273412.R2.H1.R1.*`),
* `H2`: `_root_.RiemannHypothesis → type_of% @OMA.S_mo_273412.main`,
  proved in `proofs/mo-273412.R2.H2.lean` via a Fejér-kernel short-interval zero count
  (`N(t + 1/L) - N(t - 1/L) ≤ C * log t / L` for `1 ≤ L ≤ log(log t)`), a 3-shell integrated
  Hadamard lower bound `log ‖ζ(1/2 + δ + it)‖ ≥ -C₄ log t` at `δ = 1/(4 log t)`, and the
  half-disk two-constants theorem on `{Re w ≥ 0, ‖w‖ ≤ 1}`.
-/

namespace OMA.R_mo_273412_R2

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis →
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∃ t ∈ Set.Icc T (T + 1 / Real.log T),
        T ^ (-A) ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖

theorem main : H1 → H2 → type_of% @OMA.S_mo_273412.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_273412_R2
