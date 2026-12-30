-- corrects: arxiv-2403.19237
import Mathlib

/-!
# Nearest-neighbour prediction from one sample of each class: worse than chance, and not optimal

Source: https://arxiv.org/abs/2403.19237 (Kevin Bleakley, Extreme change-point detection)
Credit: @yhay81

Question. Independent points `x` and `z` are drawn from unknown distributions `P` and `Q` on the real
line, and `y` is drawn from the mixture `P / 2 + Q / 2`. The nearest-neighbour rule predicts that `y`
came from `P` if `|x - y| < |z - y|`, and that it came from `Q` otherwise. The general conjecture of
the paper says, for arbitrary distributions `f`, `g` that differ in the sense `∫ |f - g| > 0`, that
(i) this rule is correct more than half the time, and (ii) no other rule does better.

Both parts fail, and this is the statement below.
* Part (i): there are two different densities for which the nearest-neighbour rule is correct with
  probability less than `1 / 2`.
* Part (ii): there is one fixed measurable rule, which does not depend on `P` and `Q`, that is correct
  with probability greater than `1 / 2` for every pair of different Borel probability measures.
  By the first part the nearest-neighbour rule has no such guarantee.

Reading of (ii). The paper does not define optimality formally; the abstract speaks of the case in
which the distributions are not known. For a known pair a rule can be tailored to that pair, so a rule
is judged here by what it guarantees for all pairs of different distributions.
The former edition compared the nearest-neighbour rule with rules tailored to one fixed pair.

Conventions. A rule is the set of triples `(x, y, z)` for which it predicts `P`. A tie
`|x - y| = |z - y|` has probability zero when `P` and `Q` have densities, so its treatment is
irrelevant in the first part.

Not treated: the separate conjecture of the paper that the rule is optimal for two Gaussian
distributions with the same variance; the conjectured integral inequality for densities is not stated
separately. The arXiv source of the paper says that its conjectures were resolved in
https://arxiv.org/abs/2609.20897 (Bleakley and Ramdas), whose abstract announces both facts stated here.
-/

namespace OMA.S_arxiv_2403_19237_c2

open MeasureTheory

/-- `f` is a probability density on the real line. -/
def IsDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t) ∧ ∫⁻ t, ENNReal.ofReal (f t) = 1

/-- The distribution with density `f`. -/
noncomputable def law (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (f t)

/-- The probability that a rule is correct. The rule predicts `P` for `(x, y, z)` in `R` and `Q`
otherwise; `x` has law `P`, `z` has law `Q`, and `y` has law `P` or `Q` with probability `1 / 2` each,
all independent. -/
noncomputable def accuracy (P Q : Measure ℝ) (R : Set (ℝ × ℝ × ℝ)) : ℝ :=
  1 / 2 * (P.prod (P.prod Q)).real R + 1 / 2 * (P.prod (Q.prod Q)).real Rᶜ

/-- The nearest-neighbour rule: predict `P` when `y` is closer to `x` than to `z`. -/
def nearestNeighbour : Set (ℝ × ℝ × ℝ) :=
  {t | |t.1 - t.2.1| < |t.2.2 - t.2.1|}

theorem main :
    (∃ f g : ℝ → ℝ, IsDensity f ∧ IsDensity g ∧ 0 < ∫ w, |f w - g w| ∧
      accuracy (law f) (law g) nearestNeighbour < 1 / 2) ∧
    (∃ R : Set (ℝ × ℝ × ℝ), MeasurableSet R ∧
      ∀ P Q : Measure ℝ, IsProbabilityMeasure P → IsProbabilityMeasure Q → P ≠ Q →
        1 / 2 < accuracy P Q R) := by
  sorry

end OMA.S_arxiv_2403_19237_c2
