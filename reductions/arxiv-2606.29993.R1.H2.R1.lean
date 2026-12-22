import OMAReductions.R_arxiv_2606_29993_R1

/-!
# Strict Exponent Bounds `1 < p` and `1 < p.toReal` for arxiv-2606.29993.R1.H2

Whenever `2 ≤ d`, `((d : ℝ≥0∞) + 1) / d < p`, and `p ≠ ∞`, one has `(1 : ℝ≥0∞) < p` and
`1 < p.toReal`.
-/

namespace OMA.R_arxiv_2606_29993_R1_H2_R1

open MeasureTheory OMA.S_arxiv_2606_29993
open scoped ENNReal

/-- Strict exponent bounds `(1 : ℝ≥0∞) < p` and `1 < p.toReal` in the higher-dimensional finite-`p` regime. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞), 2 ≤ d → ((d : ℝ≥0∞) + 1) / d < p → p ≠ ∞ →
    (1 : ℝ≥0∞) < p ∧ 1 < p.toReal

/-- Higher-dimensional finite-`p` velocity-averaging estimate equipped with `1 < p` and `1 < p.toReal`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞), 2 ≤ d → ((d : ℝ≥0∞) + 1) / d < p → p ≠ ∞ →
    (1 : ℝ≥0∞) < p → 1 < p.toReal →
    let a : ℝ≥0∞ := (1 - ((d : ℝ≥0∞) * p)⁻¹)⁻¹
    let b : ℝ≥0∞ := (d : ℝ≥0∞) * p / ((d : ℝ≥0∞) + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d × Space d → ℝ≥0∞,
      Measurable f → positiveLp p (velocityAverage f) volume ≤
        ENNReal.ofReal C * mixedNorm a b f

theorem main : H1 → H2 → OMA.R_arxiv_2606_29993_R1.H2 := by
  intro h1 h2 d p hd hp htop
  obtain ⟨h1p, htr⟩ := h1 d p hd hp htop
  exact h2 d p hd hp htop h1p htr

end OMA.R_arxiv_2606_29993_R1_H2_R1
