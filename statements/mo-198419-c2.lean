-- corrects: mo-198419
import Mathlib

/-!
# A subseries of the harmonic series that grows like `ln ln ln n`

Source: https://mathoverflow.net/questions/198419
Credit: @yhay81

The source recalls that `∑_{k ≤ n} 1/k - ln n` and `∑_{p ≤ n} 1/p - ln ln n` (`p` prime) converge. It
asks whether one can indicate a subseries of the harmonic series whose sum is `infinitely times less`
than the sum of the reciprocals of the primes and for which `∑ 1/k - ln ln ln n` converges, the sum
running over the `k ≤ n` that satisfy some condition.

The condition stated here is the one proposed by alpoge in a comment under the question: `k` is of
the form `⌊m * ln m * ln ln m⌋`. We take `m ≥ 3`, so that `ln ln m > 0`, and `k ≥ 1`. Each such `k`
is counted once. The theorem says that this subseries satisfies both requirements:
* `∑_{k ≤ n} 1/k - ln ln ln n`, over these `k`, converges to a real number, which is the limit
  displayed in the source;
* the quotient of `∑_{k ≤ n} 1/k`, over these `k`, by `∑_{p ≤ n} 1/p` tends to `0`.

The former edition stated only that the harmonic series diverges. The conditions on primes suggested
in the other comments are not treated.
-/

namespace OMA.S_mo_198419_c2

/-- The positive integers of the form `⌊m * ln m * ln ln m⌋` with `m ≥ 3`. -/
def A : Set ℕ :=
  {k | 1 ≤ k ∧ ∃ m : ℕ, 3 ≤ m ∧ k = ⌊(m : ℝ) * Real.log m * Real.log (Real.log m)⌋₊}

open Classical in
/-- The sum of `1/k` over the `k ≤ n` that belong to `A`. -/
noncomputable def partialSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n with k ∈ A, 1 / (k : ℝ)

/-- The sum of `1/p` over the primes `p ≤ n`. -/
noncomputable def primeSum (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n with p.Prime, 1 / (p : ℝ)

theorem main :
    (∃ γ : ℝ, Filter.Tendsto
      (fun n : ℕ => partialSum n - Real.log (Real.log (Real.log n))) Filter.atTop (nhds γ)) ∧
    Filter.Tendsto (fun n : ℕ => partialSum n / primeSum n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_198419_c2
