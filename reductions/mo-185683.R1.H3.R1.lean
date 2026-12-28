import OMAReductions.R_mo_185683_R1
import Mathlib
-- Credit: @jdehorty. Zero location, uniform counting, and field bounds.
namespace OMA.R_mo_185683_R1_H3_R1
open Filter NumberField Polynomial Module
open scoped Classical
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K],
    ∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

def H2 : Prop :=
    ∀ᶠ N : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K],
      (∀ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2) → ∀ L : ℝ, 2 ≤ L → Real.log N ≤ L →
      Real.log |(NumberField.discr K:ℝ)| ≤ 2*(finrank ℚ K:ℝ)*L →
      ((finrank ℚ K:ℝ)*L^3)^2 ≤ N →
      (∑ p ∈ Nat.primesLE N, Nat.card {P : (Ideal.span {(p:ℤ)}).primesOver (𝓞 K) // P.val.absNorm = p}) ≤ N

def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ l t : ℕ, l.Prime → Odd l → 1 < t → t < 2^l →
    (l^2*t*(Nat.log 2 N+1)^3)^2 ≤ N →
    let K := (cyclotomic (Nat.lcm l t) ℚ * (Polynomial.X^l - C (t:ℚ))).SplittingField
    let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    ∃ L : ℝ, 2 ≤ L ∧ Real.log N ≤ L ∧
      Real.log |(NumberField.discr K:ℝ)| ≤ 2*(finrank ℚ K:ℝ)*L ∧
      ((finrank ℚ K:ℝ)*L^3)^2 ≤ N

theorem main : H1 → H2 → H3 → OMA.R_mo_185683_R1.H3 := by
  intro zeros count bounds
  unfold H2 at count
  unfold H3 at bounds
  unfold OMA.R_mo_185683_R1.H3
  filter_upwards [count,bounds] with N c b
  intro l t hl ho ht htl hr
  let K := (cyclotomic (Nat.lcm l t) ℚ * (Polynomial.X^l - C (t:ℚ))).SplittingField
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := b l t hl ho ht htl hr
  exact c K (zeros K) L h₁ h₂ h₃ h₄
end OMA.R_mo_185683_R1_H3_R1
