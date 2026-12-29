import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1

/-!
Split H1 at s.re = 0.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1

open Filter Topology Complex Real

def H1 : Prop :=
  ∀ s : ℂ, s.re ≤ 0 → 1 / 2 < s.re → s.re < 1 → 1 / 3 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

def H2 : Prop :=
  ∀ s : ℂ, 0 < s.re → 1 / 2 < s.re → s.re < 1 → 1 / 3 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 s
  rcases le_or_gt s.re 0 with hle | hgt
  · exact h1 s hle
  · exact h2 s hgt

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1_H1_R1
