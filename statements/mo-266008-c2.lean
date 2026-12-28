-- corrects: mo-266008
import Mathlib

/-!
# Maximization of a product over primes

Source: https://mathoverflow.net/questions/266008
Credit: @yhay81

Question: `f` is a real function on the primes with values in `(0,1)`, `Y` is a given (large)
number and `∏_p (1 - f(p))⁻¹ ≤ Y`. What is the maximal possible value of `∏_p (1 - f(p) p⁻¹)⁻¹`,
and which `f` is optimal?

Answer stated here, for every real `Y > 1`: there is exactly one `K > 1` with
`∏_{p < K + 1} K / (p - 1) = Y`, and the maximal value is
`∏_{p < K + 1} (p / (p - 1)) * (K / (K + 1))`. The only optimal function is
`f(p) = 1 - (p - 1) / K` for `p < K + 1` and `f(p) = 0` for all other primes.

Range of `f`: the source writes `(0,1)`, but its own example takes the value `0`. Both readings are
treated. With values in `[0,1)` the number above is a maximum and the maximizer is unique; with
values in `(0,1)` it is the supremum and it is not attained.

Conventions: the products run over all primes. The constraint means that the infinite product
converges and is at most `Y`; convergence of the second product is part of the conclusion.
For `Y < 1` no such `f` exists, and for `Y = 1` only `f = 0`, so `Y > 1` is assumed.

The former edition stated only that, for finite products under the same constraint, the second
product is at most `Y`, and said itself that it does not determine the optimum. The remaining question of the source, whether there
is a systematic approach, has no formal counterpart here.
-/

namespace OMA.S_mo_266008_c2

/-- The constraint: `∏_p (1 - f(p))⁻¹` converges and is at most `Y`. -/
def Feasible (Y : ℝ) (f : Nat.Primes → ℝ) : Prop :=
  Multipliable (fun p : Nat.Primes => (1 - f p)⁻¹) ∧ ∏' p : Nat.Primes, (1 - f p)⁻¹ ≤ Y

/-- The factor `(1 - f(p) p⁻¹)⁻¹` of the product to be maximized. -/
noncomputable def factor (f : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  (1 - f p * ((p : ℕ) : ℝ)⁻¹)⁻¹

/-- The finite set of primes `p` with `p < K + 1`. -/
noncomputable def primesUpTo (K : ℝ) : Finset ℕ :=
  (Finset.range ⌈K + 1⌉₊).filter Nat.Prime

/-- `K > 1` and `∏_{p < K + 1} K / (p - 1) = Y`. -/
def IsLevel (Y K : ℝ) : Prop :=
  1 < K ∧ ∏ p ∈ primesUpTo K, K / ((p : ℝ) - 1) = Y

/-- The function `1 - (p - 1) / K` for `p < K + 1`, and `0` for all other primes. -/
noncomputable def optimal (K : ℝ) (p : Nat.Primes) : ℝ :=
  if ((p : ℕ) : ℝ) < K + 1 then 1 - (((p : ℕ) : ℝ) - 1) / K else 0

/-- The value `∏_{p < K + 1} (p / (p - 1)) * (K / (K + 1))`. -/
noncomputable def maxValue (K : ℝ) : ℝ :=
  ∏ p ∈ primesUpTo K, ((p : ℝ) / ((p : ℝ) - 1)) * (K / (K + 1))

theorem main : ∀ Y : ℝ, 1 < Y →
    (∃! K : ℝ, IsLevel Y K) ∧
    ∀ K : ℝ, IsLevel Y K →
      -- the function `optimal K` is admissible and has the value `maxValue K`
      ((∀ p, optimal K p ∈ Set.Ico (0 : ℝ) 1) ∧ Feasible Y (optimal K) ∧
        ∏' p, factor (optimal K) p = maxValue K) ∧
      -- no admissible function does better, and no other one does equally well
      (∀ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ico (0 : ℝ) 1) → Feasible Y f →
        Multipliable (factor f) ∧ ∏' p, factor f p ≤ maxValue K ∧
        (∏' p, factor f p = maxValue K → f = optimal K)) ∧
      -- with values in the open interval the same number is the supremum, not attained
      (IsLUB {v : ℝ | ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
          v = ∏' p, factor f p} (maxValue K) ∧
        ¬ ∃ f : Nat.Primes → ℝ, (∀ p, f p ∈ Set.Ioo (0 : ℝ) 1) ∧ Feasible Y f ∧
          ∏' p, factor f p = maxValue K) := by
  sorry

end OMA.S_mo_266008_c2
