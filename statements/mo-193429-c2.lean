-- corrects: mo-193429
import Mathlib

/-!
# Averages of independent bounded variables with a non degenerate limit law: no rate better than 1/2

Source: https://mathoverflow.net/questions/193429
Credit: @yhay81

The source considers independent random variables X_1, X_2, ... with values in [-1, 1], not
necessarily identically distributed, their averages A_n = (X_1 + ... + X_n) / n, and three
properties:
1) A_n converges to 0 in probability;
2) for some p, the distribution of n^p A_n converges to something non degenerate;
3) the distribution of X_n converges to something non degenerate.
Question 2 asks whether 1), 2) and 3) can hold together with p bigger than 1/2.

What is stated: the answer to Question 2 is no. If 1) and 3) hold and p > 1/2, then the
distribution of n^p A_n does not converge to any probability distribution on the real line.
(Remark 2 of the source says that the answer seems to be yes.)

Conventions:
* The variables X_1, X_2, ... of the source are `X 0, X 1, ...`; `avg X n` is A_n (the value at
  n = 0 plays no role in a limit).
* In 3), non degenerate means that the limit law is not a Dirac measure at any point.
* In 2), the source and its comments also discuss limits that are a Dirac measure away from the
  origin. The statement excludes every limit law, so it does not depend on what non degenerate
  means in 2). In particular it applies to the example of Remark 2 of the source, suggested by
  Martin Hairer, once it is scaled into [-1, 1]: X_n = c (Y_n + n^(-a)) with 0 < a < 1/2, Y_n
  i.i.d., bounded, of mean 0 and not almost surely constant, and c > 0 small. The distribution of
  n^(1-a) A_n then has no limit.

Idea of the proof: by 3) the variances of the X_n are bounded below from some index on, so the
characteristic functions of n^q A_n tend to 0 at the point 1 for every q in (1/2, 1).

The former edition states a positive answer to Question 1 (properties 1) and 2) only), for which
Remark 1 of the source already gives an example. Question 1 is not treated here.
-/

namespace OMA.S_mo_193429_c2

open MeasureTheory ProbabilityTheory Filter

/-- The average `A_n = (X_1 + ... + X_n) / n`, where the `X_k` of the source is `X (k - 1)`. -/
noncomputable def avg {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

theorem main : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : ℕ → Ω → ℝ),
    (∀ n, Measurable (X n)) → iIndepFun X P → (∀ n ω, X n ω ∈ Set.Icc (-1 : ℝ) 1) →
    -- property 1)
    TendstoInMeasure P (avg X) atTop (fun _ => 0) →
    -- property 3)
    (∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (Y : Ω₁ → ℝ), TendstoInDistribution X atTop Y (fun _ => P) P₁ ∧
        ∀ c : ℝ, P₁.map Y ≠ Measure.dirac c) →
    -- property 2) fails for every `p > 1/2`, whatever the limit law
    ∀ p : ℝ, 1 / 2 < p →
      ¬ ∃ (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂)
        (Z : Ω₂ → ℝ),
        TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ p * avg X n ω) atTop Z
          (fun _ => P) P₂ := by
  sorry

end OMA.S_mo_193429_c2
