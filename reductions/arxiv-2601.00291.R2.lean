import OMAStatements.S_arxiv_2601_00291
import Mathlib

/-!
# Phase-Regime Split for 2D Percolation Two-Point Monotonicity (arxiv-2601.00291)

Separates axial monotonicity of two-point connectivity in planar Bernoulli bond percolation
into the degenerate boundary (`p = 0` or `p = 1`), the subcritical phase (`0 < p < 1/2`),
and the critical/supercritical phase (`1/2 ≤ p < 1`).
-/

namespace OMA.R_arxiv_2601_00291_R2

open MeasureTheory ProbabilityTheory OMA.S_arxiv_2601_00291

/-- Degenerate boundary regime `p = 0` or `p = 1`. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    (p = 0 ∨ p = 1) →
    (∀ i, Measurable (C i)) →
    iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ,
      μ {ω | Connected (fun i => C i ω) (0, (n : ℤ) + 1)} ≤
        μ {ω | Connected (fun i => C i ω) (0, (n : ℤ))}

/-- Subcritical regime `0 < p < 1/2`. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    0 < p → p < 1 / 2 →
    (∀ i, Measurable (C i)) →
    iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ,
      μ {ω | Connected (fun i => C i ω) (0, (n : ℤ) + 1)} ≤
        μ {ω | Connected (fun i => C i ω) (0, (n : ℤ))}

/-- Critical and supercritical regime `1/2 ≤ p < 1`. -/
def H3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (C : (ℤ × ℤ) × Fin 2 → Ω → Bool),
    1 / 2 ≤ p → p < 1 →
    (∀ i, Measurable (C i)) →
    iIndepFun C μ →
    (∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) →
    ∀ n : ℕ,
      μ {ω | Connected (fun i => C i ω) (0, (n : ℤ) + 1)} ≤
        μ {ω | Connected (fun i => C i ω) (0, (n : ℤ))}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2601_00291.main := by
  intro h1 h2 h3 Ω _ μ _ p C hp0 hp1 hmeas hind hprob n
  rcases eq_or_lt_of_le hp0 with rfl | hpos
  · exact h1 Ω μ 0 C (Or.inl rfl) hmeas hind hprob n
  · rcases eq_or_lt_of_le hp1 with rfl | hlt1
    · exact h1 Ω μ 1 C (Or.inr rfl) hmeas hind hprob n
    · rcases lt_or_ge p (1 / 2) with hsub | hsup
      · exact h2 Ω μ p C hpos hsub hmeas hind hprob n
      · exact h3 Ω μ p C hsup hlt1 hmeas hind hprob n

end OMA.R_arxiv_2601_00291_R2
