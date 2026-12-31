import OMAReductions.R_mo_154661_R1

/-!
# Reflection Symmetry of Critical-Strip Multiple Zeros in mo-154661.R1.H2

Differentiating the functional equation `ζ(1 - z) = 2 (2π)^(-z) Γ(z) cos(πz/2) ζ(z)` inside the
open critical strip `0 < re s < 1` shows that whenever `ζ(s) = 0` and `ζ'(s) = 0`, the reflected
point `1 - s` also lies in the open critical strip and satisfies `ζ(1 - s) = 0` and
`ζ'(1 - s) = 0`.
-/

namespace OMA.R_mo_154661_R1_H2_R1

/-- Reflection invariance of vanishing order `≥ 2` for `riemannZeta` in `0 < re s < 1`. -/
def H1 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → deriv riemannZeta s = 0 →
    0 < (1 - s).re ∧ (1 - s).re < 1 ∧
      riemannZeta (1 - s) = 0 ∧ deriv riemannZeta (1 - s) = 0

/-- Third-derivative nonvanishing at critical-strip double zeros equipped with reflected double-zero data. -/
def H2 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    0 < (1 - s).re → (1 - s).re < 1 →
    riemannZeta s = 0 → deriv riemannZeta s = 0 →
    riemannZeta (1 - s) = 0 → deriv riemannZeta (1 - s) = 0 →
    deriv (deriv riemannZeta) s ≠ 0 → deriv (deriv (deriv riemannZeta)) s ≠ 0

theorem main : H1 → H2 → OMA.R_mo_154661_R1.H2 := by
  intro h1 h2 s hlo hhi hz hd hdd
  obtain ⟨hr1, hr2, hzr, hdr⟩ := h1 s hlo hhi hz hd
  exact h2 s hlo hhi hr1 hr2 hz hd hzr hdr hdd

end OMA.R_mo_154661_R1_H2_R1
