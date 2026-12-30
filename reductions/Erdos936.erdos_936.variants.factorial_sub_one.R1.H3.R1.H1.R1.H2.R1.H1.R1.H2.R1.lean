import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
public def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T
public def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)
public def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

namespace OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K] (H : OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice K),
    H.height → H.tpUpper → H.ProductFormulaAt (RingHom.id K)

def H2 : Prop :=
  (∀ (K : Subfield ℂ) [NumberField K] (H : OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice K),
    H.height → H.tpUpper → H.ProductFormulaAt (RingHom.id K)) →
  (OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction →
    OAI.NumberTheory.ABC.HeightPrice.HasPrice)

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
