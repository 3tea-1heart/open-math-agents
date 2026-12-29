import FormalConjectures.Wikipedia.EllipticCurveRank

/-!
# Rank-1 vs. Higher-Rank (`2 ≤ r ≤ 20`) Split for `EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R2`

Splits the PPVW rank-height count asymptotic (`1 ≤ r ≤ 20`) into:
- `H1`: positive rank `r = 1` (exponent `5 / 6`),
- `H2`: higher ranks `2 ≤ r ≤ 20`.
-/

open Filter Topology EllipticCurveRank.RatEllipticCurve

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2

/-- Positive-rank (`r = 1`) height-count asymptotic with leading exponent `5 / 6`. -/
def H1 : Prop :=
  ∃ f : ℕ → ℝ, atTop.Tendsto f (𝓝 0) ∧
    ∀ᶠ H : ℕ in atTop,
      {E ∈ heightLE H | 1 ≤ E.rank}.ncard = (H : ℝ) ^ ((5 : ℝ) / 6 + f H)

/-- Higher-rank (`2 ≤ r ≤ 20`) height-count asymptotic. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 20 →
    ∃ f : ℕ → ℝ, atTop.Tendsto f (𝓝 0) ∧
      ∀ᶠ H : ℕ in atTop,
        {E ∈ heightLE H | r ≤ E.rank}.ncard = (H : ℝ) ^ ((21 - r) / 24 + f H)

theorem main : H1 → H2 →
    type_of% @EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic := by
  intro h1 h2 r hr1 hr20
  by_cases hreq1 : r = 1
  · subst hreq1
    rcases h1 with ⟨f, hf, hev⟩
    refine ⟨f, hf, ?_⟩
    have hexp : ((21 - ((1 : ℕ) : ℝ)) / 24) = (5 : ℝ) / 6 := by norm_num
    filter_upwards [hev] with H hH
    simpa only [hexp] using hH
  · exact h2 r (by omega) hr20

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R2
