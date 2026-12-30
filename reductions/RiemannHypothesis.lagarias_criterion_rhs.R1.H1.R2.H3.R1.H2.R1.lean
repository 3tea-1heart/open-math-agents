import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R2_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R2_H3_R1_H2_R1

open OAI.NumberTheory.ExtendedRiemannHypothesis

def H1 : Prop := Mask.Law
def H2 : Prop := Mask.Law → LocalData.EnvelopeLaw
def H3 : Prop :=
  Price.HeightInput → ∀ (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A],
    ∃ H : ColdPrice A, H.ProductFormula

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R2_H3_R1.H2 :=
  fun h1 h2 h3 => ⟨h1, h2 h1, h3⟩

end OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H1_R2_H3_R1_H2_R1
