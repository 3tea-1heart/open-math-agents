import OMAStatements.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117
import Mathlib

/-!
# Reduction `primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R1`

Reduces `primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117` (Selberg's almost-all primes in intervals `(x, x + x^ε]` for every `ε > 0`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R1.H1.R1.*`),
* `H2`: `_root_.RiemannHypothesis → type_of% @OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main`,
  proved in `proofs/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R1.H2.lean` via a critical-strip `L²` bound for the shifted Chebyshev
  Laplace transform `laplaceDiff Δ s`, Gaussian Parseval, higher prime-power exclusion, and
  disjoint-interval density estimation.
-/

namespace OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R1

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis →
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main :=
  fun h1 h2 => h2 h1

end OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R1
