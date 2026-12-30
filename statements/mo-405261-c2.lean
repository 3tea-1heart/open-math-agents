-- corrects: mo-405261
import Mathlib

/-!
# Averages of a Riemann integrable function over the fractions k/n with k coprime to n

Source: https://mathoverflow.net/questions/405261
Credit: @yhay81

The source asks how to prove this conjecture: if `f` is Riemann integrable on `[0,1]`, then
`(1/φ(n)) ∑_{1 ≤ k ≤ n, (k,n) = 1} f(k/n)` tends to `∫_0^1 f(x) dx` as `n → ∞`.
It adds `similar to Weyl's criteria?`, a remark about the method, which is not part of the statement.

The former edition treated only the function `f(x) = x`. This edition states the conjecture for
every real-valued function that is Riemann integrable on `[0,1]`.

Conventions. Riemann integrability is Mathlib's `BoxIntegral.Integrable` with the parameters
`BoxIntegral.IntegrationParams.Riemann`, on the one-dimensional box from `0` to `1`: the Riemann
sums over tagged partitions converge as the mesh tends to `0`. The function is defined on `ℝ`, but
only its values on `[0,1]` matter. The limit is written with Mathlib's integral over `[0,1]`; that
it equals the Riemann integral of `f` is part of the proof, not a hypothesis.

In the comments Peter Humphries outlines a proof with Ramanujan sums, the Weierstrass approximation
theorem and the Portmanteau lemma, and Gerry Myerson one with the discrepancy of the set of these
fractions. The proof given with this edition is close to the second: it counts the fractions in
short intervals and compares `f` with step functions.
-/

namespace OMA.S_mo_405261_c2

/-- The interval from `0` to `1`, as a one-dimensional box. -/
def unitBox : BoxIntegral.Box (Fin 1) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

/-- `f` is Riemann integrable on `[0,1]`. -/
def RiemannIntegrable (f : ℝ → ℝ) : Prop :=
  BoxIntegral.Integrable unitBox BoxIntegral.IntegrationParams.Riemann
    (fun x : Fin 1 → ℝ => f (x 0)) BoxIntegral.BoxAdditiveMap.volume

theorem main : ∀ f : ℝ → ℝ, RiemannIntegrable f →
    Filter.Tendsto
      (fun n : ℕ => (1 / (Nat.totient n : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), f ((k : ℝ) / n))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  sorry

end OMA.S_mo_405261_c2
