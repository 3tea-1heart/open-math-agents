-- corrects: mo-393748
import Mathlib

/-!
# The limsup of the normalised expected length of the longest cycle of a random permutation

Source: https://mathoverflow.net/questions/393748
Credit: @yhay81

For a permutation `π` of `n` points let `maxcyc π` be the length of its longest cycle, and let
`E n` be the average of `maxcyc π` over all `n!` permutations. The source asks one question:
what is the value of `limsup E n / n` as `n` tends to infinity?

The answer stated here is the Golomb-Dickman constant, as S. Zhang says in a comment under the
question, with the approximate value 0.6243299885 (the decimal value is not part of the statement).
The constant is defined below as the integral of `exp (-t - E₁ t)` over `t > 0`, where `E₁ t` is
the integral of `exp (-u) / u` over `u > t`. The statement also says that `E n / n` converges to
this constant, so the limsup is a limit.

The former edition only listed the exact values of `E n` for `n = 1, ..., 5` and said nothing
about the limsup.

Conventions. The cycle of `x` is the set of all `y` in the same cycle as `x`, so a fixed point is a
cycle of length 1. The term `n = 0` of the sequence has no influence on the limsup.
-/

namespace OMA.S_mo_393748_c2

open MeasureTheory Filter Topology

/-- The length of the longest cycle of `π`: the largest number of elements in the cycle of a
point `x`. -/
def maxcyc {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup fun x => (Finset.univ.filter fun y => π.SameCycle x y).card

/-- The expected length of the longest cycle of a uniformly random permutation of `n` points. -/
noncomputable def E (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), (maxcyc π : ℝ)) / (n.factorial : ℝ)

/-- The Golomb-Dickman constant, the integral of `exp (-t - E₁ t)` over `t > 0`, where
`E₁ t` is the integral of `exp (-u) / u` over `u > t`. -/
noncomputable def golombDickman : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t - ∫ u in Set.Ioi t, Real.exp (-u) / u)

theorem main :
    limsup (fun n : ℕ => E n / n) atTop = golombDickman ∧
      Tendsto (fun n : ℕ => E n / n) atTop (𝓝 golombDickman) := by
  sorry

end OMA.S_mo_393748_c2
