import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1

/-!
Splits `SatoTateConjecture.satoTate_conjecture.R1.H1.R1.H2` (vanishing of all symmetric-power
Chebyshev character averages for non-CM elliptic curves over `ℚ`) into:
- `H1`: `m = 1` (first moment / `Sym^1`, linear Frobenius-trace cancellation),
- `H2`: `m = 2` (second moment / `Sym^2`, symmetric-square `L`-function non-vanishing),
- `H3`: `3 ≤ m` (higher symmetric powers `Sym^m`).
-/

open Real Filter SatoTateConjecture MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Classical BigOperators Topology

namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1_H2_R1

/-- Vanishing of the `m = 1` Chebyshev average (`Sym^1`) for non-CM elliptic curves over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N,
      (U ℝ (1 : ℤ)).eval (normalisedAp E p)) / ((Nat.primesBelow N).card : ℝ))
      atTop (𝓝 0)

/-- Vanishing of the `m = 2` Chebyshev average (`Sym^2`) for non-CM elliptic curves over `ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N,
      (U ℝ (2 : ℤ)).eval (normalisedAp E p)) / ((Nat.primesBelow N).card : ℝ))
      atTop (𝓝 0)

/-- Vanishing of higher symmetric-power Chebyshev averages (`3 ≤ m`) for non-CM elliptic curves. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∀ m : ℕ, 3 ≤ m →
      Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N,
        (U ℝ (m : ℤ)).eval (normalisedAp E p)) / ((Nat.primesBelow N).card : ℝ))
        atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 h3 E _ hcm m hm
  by_cases hm1 : m = 1
  · subst hm1; exact h1 E hcm
  · by_cases hm2 : m = 2
    · subst hm2; exact h2 E hcm
    · exact h3 E hcm m (by omega)

end OMA.R_SatoTateConjecture_satoTate_conjecture_R1_H1_R1_H2_R1
