import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

/-!
# Split of `RiemannZetaMoments.moment_isEquiv.R1.H3` (`3 ≤ k`) into Sixth (`k = 3`), Eighth (`k = 4`), and Higher (`5 ≤ k`) Moments

Decomposes `RiemannZetaMoments.moment_isEquiv.R1.H3` into the sixth moment (`k = 3`), the eighth
moment (`k = 4`), and higher integer moments (`5 ≤ k`).
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R4

/-- Sixth moment asymptotic (`k = 3`, `c * (log T)^9`). -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 3) (fun T ↦ c * Real.log T ^ (3 ^ 2))

/-- Eighth moment asymptotic (`k = 4`, `c * (log T)^16`). -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 4) (fun T ↦ c * Real.log T ^ (4 ^ 2))

/-- Higher integer moment asymptotics (`5 ≤ k`). -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment k) (fun T ↦ c * Real.log T ^ (k ^ 2))

theorem main : H1 → H2 → H3 → OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H3 := by
  intro h1 h2 h3 k hk
  by_cases hk3 : k = 3
  · subst hk3; exact h1
  · by_cases hk4 : k = 4
    · subst hk4; exact h2
    · exact h3 k (by omega)

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R4
