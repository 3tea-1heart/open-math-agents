import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1

/-!
Splits `RiemannHypothesis.li_criterion_rhs.R1.H1.R1.H2` (non-vanishing of `riemannZeta` in the
right half of the upper critical strip `1/2 < Re(s) < 1`, `0 < Im(s)`) into the low-height
strip `0 < Im(s) ≤ 14` (below the first nontrivial zero `γ₁ ≈ 14.1347`, verifiable numerically)
and the asymptotic upper critical strip `14 < Im(s)`.
-/

namespace OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R2

/-- Low-height non-vanishing of `riemannZeta` in `(1/2, 1) × (0, 14]`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

/-- High-height non-vanishing of `riemannZeta` in `(1/2, 1) × (14, ∞)`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 14 < s.im → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H2 := by
  intro h1 h2 s hre1 hre2 him
  by_cases hle : s.im ≤ 14
  · exact h1 s hre1 hre2 him hle
  · exact h2 s hre1 hre2 (lt_of_not_ge hle)

end OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1_H2_R2
