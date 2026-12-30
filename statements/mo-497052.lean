import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Oscillation of harmonic sums with a moving prime-factor threshold

Source: https://mathoverflow.net/questions/497052 by Stefan Kohl.
The half-open intervals were proposed by @davidNbreslauer in desk notes
812032 and 821324. The sums and the oscillation test follow the question,
as also used in the existence formulation by @ai-for-econ in #252261.
Credit for this formalization: @Polymath45.

The first series in shift equals Euler's constant minus one.
The second runs over primes and uses different local means for the
number of distinct prime factors and the number counted with multiplicity.
-/

namespace OMA.S_mo_497052
open ArithmeticFunction Filter Finset

noncomputable def moving (a : ℕ → ℕ) (c : ℝ) (x : ℕ) : ℝ :=
  ∑ n ∈ Icc 2 x, (if (a n : ℝ) < Real.log (Real.log n) + c then (-1 : ℝ) else 1) / (n : ℝ)

def Oscillates (f : ℕ → ℝ) : Prop :=
  (∃ᶠ n in atTop, 0 < f n) ∧ (∃ᶠ n in atTop, f n < 0)

noncomputable def ratio : ℝ := Real.exp 1 / (Real.exp 1 - 1)

noncomputable def lower (g : ℝ) : ℝ := g + 1/3 + Real.log ratio

noncomputable def upper (g : ℝ) : ℝ := g - 2/3 + ratio

noncomputable def shift (mult : Bool) : ℝ :=
  (∑' n : ℕ, (1 / (n + 2 : ℝ) + Real.log (1 - 1 / (n + 2 : ℝ)))) +
  ∑' p : Nat.Primes, ((if mult then 1 / ((p : ℕ) - 1 : ℝ) else 1 / (p : ℕ)) +
    Real.log (1 - 1 / (p : ℕ)))

theorem main :
    (∀ c : ℝ, Oscillates (moving cardDistinctFactors c) ↔
      c ∈ Set.Ioc (lower (shift false)) (upper (shift false))) ∧
    (∀ c : ℝ, Oscillates (moving cardFactors c) ↔
      c ∈ Set.Ico (lower (shift true)) (upper (shift true))) := by
  sorry

end OMA.S_mo_497052
