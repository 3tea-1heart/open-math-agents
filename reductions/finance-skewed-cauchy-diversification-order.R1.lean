import OMAStatements.S_finance_skewed_cauchy_diversification_order

-- Reduction finance-skewed-cauchy-diversification-order.R1 of Skewed index-one stable losses: does concentrating weights always lower the absolute loss in stochastic order?
-- Credit: @JasonZhu314
-- Source: https://arxiv.org/abs/2505.01739 (Section 4)
-- Source: https://arxiv.org/abs/2612.06573 (Sections 1 and 5)
-- The two-weight derivative in H2 also appears in @Harry-Jing's note 3081735.
-- For the candidate analytic proof see the problem notes 3244615, 3244740,
-- 3244862, 3244944 and 3244977. The numerical certificate is outside Lean.

namespace OMA.R_finance_skewed_cauchy_diversification_order_R1

open MeasureTheory OMA.S_finance_skewed_cauchy_diversification_order

/-- Distribution-free majorization step. Normalize just the two weights being
averaged and condition on the rest. The input only compares positive thresholds. -/
def H1 : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    (∀ s : ℝ, 0 < s → MonotoneOn
      (fun p : ℝ => (μ.prod μ).real {x | p * |x.1| + (1-p) * |x.2| ≤ s})
      (Set.Icc (1/2 : ℝ) 1)) →
    ∀ n : ℕ, 2 ≤ n → ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      Majorizes a b → ∀ s : ℝ,
        Measure.pi (fun _ => μ) {x | ∑ i, b i * |x i| ≤ s} ≤
          Measure.pi (fun _ => μ) {x | ∑ i, a i * |x i| ≤ s}

/-- Fourier inversion and differentiation after splitting at the smaller
absolute observation. This step has no stochastic comparison as an assumption. -/
def H2 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → β ≠ 0 → ∀ μ : Measure ℝ,
    IsProbabilityMeasure μ → (∀ t, charFun μ t = stableChar β t) →
    ∀ s : ℝ, 0 < s → ∃ f A : ℝ → ℝ,
      (∀ y : ℝ, f y = (2 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
          Real.cos ((2*β / Real.pi)*t*Real.log t)) ∧
      (∀ r : ℝ, 0 < r → A r =
        ∫ x in (0 : ℝ)..s, (s-x) * f x * f (x + (s-x)/r) / r^2) ∧
      ContinuousOn (fun p : ℝ => (μ.prod μ).real {x | p * |x.1| + (1-p) * |x.2| ≤ s})
        (Set.Icc (1/2 : ℝ) 1) ∧
      ∀ p ∈ Set.Ioo (1/2 : ℝ) 1,
        HasDerivAt (fun p : ℝ => (μ.prod μ).real {x | p * |x.1| + (1-p) * |x.2| ≤ s})
          (A (1-p) - A p) p

/-- For large thresholds use the averaged logarithmic bound on the density
derivative. For small thresholds with s/(1-p) > 8 compare the integrands. -/
def H3 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ s : ℝ, 0 < s → ∀ f A : ℝ → ℝ,
      (∀ y : ℝ, f y = (2 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
          Real.cos ((2*β / Real.pi)*t*Real.log t)) →
      (∀ r : ℝ, 0 < r → A r =
        ∫ x in (0 : ℝ)..s, (s-x) * f x * f (x + (s-x)/r) / r^2) →
      ∀ p ∈ Set.Ioo (1/2 : ℝ) 1, (2 ≤ s ∨ 8*(1-p) < s) → A p ≤ A (1-p)

/-- Bounded region. The sign of the one-sided derivative follows from an
integral over z in [0,1], with x = s*z and y = x + (s/r)*(1-z). -/
def H4 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ s : ℝ, 0 < s → s ≤ 2 → ∀ f A : ℝ → ℝ,
      (∀ y : ℝ, f y = (2 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
          Real.cos ((2*β / Real.pi)*t*Real.log t)) →
      (∀ r : ℝ, 0 < r → A r =
        ∫ x in (0 : ℝ)..s, (s-x) * f x * f (x + (s-x)/r) / r^2) →
      ∀ r : ℝ, 0 < r → r < 1 → s ≤ 8*r →
        ∃ d : ℝ, HasDerivAt A d r ∧ d ≤ 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_finance_skewed_cauchy_diversification_order.main := by
  intro lift density outer inner β hβ hb μ hμ hchar
  apply lift μ hμ
  intro s hs
  obtain ⟨f, A, hf, hA, hc, hd⟩ := density β hβ hb μ hμ hchar s hs
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    intro p hp
    exact (hd p hp).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro p hp
  rw [(hd p hp).deriv, sub_nonneg]
  by_cases far : 2 ≤ s ∨ 8*(1-p) < s
  · exact outer β hβ s hs f A hf hA p hp far
  have hsmall := not_or.mp far
  have hle : s ≤ 8*(1-p) := le_of_not_gt hsmall.2
  have lo := hp.1
  have hi := hp.2
  have hlocal : ∀ r ∈ Set.Icc (1-p) p, ∃ d : ℝ, HasDerivAt A d r ∧ d ≤ 0 := by
    intro r hr
    obtain ⟨hrl, hru⟩ := hr
    exact inner β hβ s hs (le_of_not_ge hsmall.1) f A hf hA r
      (by linarith) (by linarith) (by linarith)
  have decreasing : AntitoneOn A (Set.Icc (1-p) p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro r hr
      obtain ⟨d, h, _⟩ := hlocal r hr
      exact h.continuousAt.continuousWithinAt
    · intro r hr
      obtain ⟨d, h, _⟩ := hlocal r (interior_subset hr)
      exact h.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨d, h, hsign⟩ := hlocal r (interior_subset hr)
      rwa [h.deriv]
  have horder : 1-p ≤ p := by linarith
  exact decreasing ⟨le_rfl, horder⟩ ⟨horder, le_rfl⟩ horder

end OMA.R_finance_skewed_cauchy_diversification_order_R1
