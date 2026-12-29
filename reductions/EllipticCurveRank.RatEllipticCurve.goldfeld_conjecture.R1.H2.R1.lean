import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1
import Mathlib

/-!
# Separation of Modularity (Meromorphic Continuation) from the BSD Parity Conjecture for Quadratic Twists

Refines `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.R1.H2` by separating the two
conceptually distinct ingredients for quadratic twists `E.quadraticTwist d` (`d ≠ 0`):
1. `H1` (Modularity / Meromorphic Continuation): every quadratic twist admits a meromorphic
   continuation `L : ℂ → ℂ` agreeing with `(E.quadraticTwist d).LSeries` on `Re(s) > 3/2` with
   nonnegative integer vanishing order `a : ℕ` at `s = 1`.
2. `H2` (Parity Conjecture): for every such meromorphic continuation and vanishing order `a : ℕ`
   at `s = 1`, `a % 2 = E.twistRank d % 2`.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1

/-- Modularity / analytic continuation of quadratic twists with nonnegative vanishing order at `s = 1`. -/
def H1 : Prop :=
  ∀ (E : EllipticCurveRank.RatEllipticCurve) (d : ℤ), d ≠ 0 →
    ∃ (L : ℂ → ℂ) (a : ℕ),
      (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) ∧
      meromorphicOrderAt L 1 = a

/-- Analytic parity conjecture for quadratic twists at `s = 1`. -/
def H2 : Prop :=
  ∀ (E : EllipticCurveRank.RatEllipticCurve) (d : ℤ), d ≠ 0 →
    ∀ (L : ℂ → ℂ) (a : ℕ),
      Meromorphic L →
      (∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) →
      meromorphicOrderAt L 1 = a →
      a % 2 = E.twistRank d % 2

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.H2 := by
  intro h1 h2 E d hd
  obtain ⟨L, a, ⟨hmero, hdir⟩, hord⟩ := h1 E d hd
  exact ⟨L, a, ⟨hmero, hdir⟩, hord, h2 E d hd L a hmero hdir hord⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H2_R1
