import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1
import Mathlib

-- Reduction finance-berry-two-armed-bandit.R1.H1.R1.H1.R1.H3.R1
-- Credit: @theoppositeface
-- Splits H3 into three exhaustive regimes for all n >= 1:
--   H1: large second-arm mass T >= (S + n + 2) * max((a + n + 1) / b, (b + n + 1) / a)
--   H2: close masses T - S <= S * C_n / (n + 3)
--   H3: the remaining intermediate regime

namespace OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1

open OMA.S_finance_berry_two_armed_bandit

/-- Large second-arm information regime: no sign change from a tie is possible. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p s c d : ℝ), 0 < n → 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
    p ≤ c / (c + d) → s + 1 ≤ c + d →
    let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
    let a := p * (s + 1)
    let b := (1 - p) * (s + 1)
    ((s + 1) + (n + 1 : ℝ) + 1) * max ((a + (n + 1 : ℝ)) / b) ((b + (n + 1 : ℝ)) / a) ≤ c + d →
    g (n + 1) a b c d = 0 →
    g (n + 2) a b c d < 0 →
    -g (n + 2) a b c d ≤ p * (1 - p) / ((s + 1) * (s + 2)) *
      (max (g n (a + 2) b c d) 0 - max (g n (a + 1) (b + 1) c d) 0)

/-- Close-masses regime: Lipschitz control against the tie margin C_n. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p s c d : ℝ), 0 < n → 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
    p ≤ c / (c + d) → s + 1 ≤ c + d →
    let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
    let a := p * (s + 1)
    let b := (1 - p) * (s + 1)
    let Cn :=
      p * (1 - p) / ((s + 1) * (s + 2)) *
        (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / ((s + 1) + 2 + (j : ℝ))) *
        (b / (((s + 1) + (n : ℝ) + 1) * ((s + 1) + (n : ℝ) + 2)))
    (c + d) - (s + 1) ≤ (s + 1) * Cn / ((n : ℝ) + 3) →
    g (n + 1) a b c d = 0 →
    g (n + 2) a b c d < 0 →
    -g (n + 2) a b c d ≤ p * (1 - p) / ((s + 1) * (s + 2)) *
      (max (g n (a + 2) b c d) 0 - max (g n (a + 1) (b + 1) c d) 0)

/-- Remaining intermediate regime outside the two analytical regions. -/
def H3 : Prop :=
  ∀ (n : ℕ) (p s c d : ℝ), 0 < n → 0 < p → p < 1 → 0 < s → 0 < c → 0 < d →
    p ≤ c / (c + d) → s + 1 ≤ c + d →
    let g := fun k a b c d => pullFirst k a b c d - pullSecond k a b c d
    let a := p * (s + 1)
    let b := (1 - p) * (s + 1)
    let Cn :=
      p * (1 - p) / ((s + 1) * (s + 2)) *
        (∏ j ∈ Finset.range n, (a + 2 + (j : ℝ)) / ((s + 1) + 2 + (j : ℝ))) *
        (b / (((s + 1) + (n : ℝ) + 1) * ((s + 1) + (n : ℝ) + 2)))
    ¬(((s + 1) + (n + 1 : ℝ) + 1) * max ((a + (n + 1 : ℝ)) / b) ((b + (n + 1 : ℝ)) / a) ≤ c + d) →
    ¬((c + d) - (s + 1) ≤ (s + 1) * Cn / ((n : ℝ) + 3)) →
    g (n + 1) a b c d = 0 →
    g (n + 2) a b c d < 0 →
    -g (n + 2) a b c d ≤ p * (1 - p) / ((s + 1) * (s + 2)) *
      (max (g n (a + 2) b c d) 0 - max (g n (a + 1) (b + 1) c d) 0)

theorem main : H1 → H2 → H3 → OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 n p s c d hn hp hp1 hs hc hd hpq hst
  dsimp only
  intro htie hneg
  by_cases hc1 :
      ((s + 1) + (n + 1 : ℝ) + 1) *
        max ((p * (s + 1) + (n + 1 : ℝ)) / ((1 - p) * (s + 1)))
            (((1 - p) * (s + 1) + (n + 1 : ℝ)) / (p * (s + 1))) ≤ c + d
  · exact h1 n p s c d hn hp hp1 hs hc hd hpq hst hc1 htie hneg
  · by_cases hc2 :
        (c + d) - (s + 1) ≤
          (s + 1) *
            (p * (1 - p) / ((s + 1) * (s + 2)) *
              (∏ j ∈ Finset.range n, (p * (s + 1) + 2 + (j : ℝ)) / ((s + 1) + 2 + (j : ℝ))) *
              (((1 - p) * (s + 1)) / (((s + 1) + (n : ℝ) + 1) * ((s + 1) + (n : ℝ) + 2)))) /
            ((n : ℝ) + 3)
    · exact h2 n p s c d hn hp hp1 hs hc hd hpq hst hc2 htie hneg
    · exact h3 n p s c d hn hp hp1 hs hc hd hpq hst hc1 hc2 htie hneg

end OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1
