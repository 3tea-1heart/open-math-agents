import OMAReductions.R_DirichletCharacter_simple_prop_lt_R4_H1_R1
import Mathlib

/-! 将无限和的矩阵估计转为稍宽区间内的有限和估计。 -/
namespace OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1

open Real Filter ZetaZeros
open scoped Matrix ComplexConjugate ArithmeticFunction

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2*T):ℝ) - T/(2*π)*(log (q*T/(2*π))+2*log 2-1)| ≤ C*log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t+1):ℝ) ≤ A*log (|t|+3))) →
  (∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    let L := 1*log (T/(2*π))
    let d := ⌊L*T/(2*π)⌋₊
    let w (u : ℝ) := √(cos (√2*1*(u/L))) * smoothTransition ((L/2-|u|)/1)
    let g (u : ℝ) := w (L/2-1*((L/2-|u|)/1))
    let a := L⁻¹ * ∫ u, g u ^ 2
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ)*Complex.exp (Complex.I*z*u)
    let t (k : Fin d) : ℝ := T + (k.val:ℤ)*(2*π/L)
    let r (z : ℂ) := (z-1/2)/Complex.I
    let V (i j : Fin d) (z : ℂ) := (analyticOrderNatAt f z:ℂ)*F (r z-t i)*F (r z-t j)
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let G : Matrix (Fin d) (Fin d) ℂ := fun i j => ∑' z : S, V i j z
    let B := ((a*L^2:ℝ)⁻¹:ℂ) • G
    (1-δ)*(N f T (2*T):ℝ) ≤ B.trace.re ∧
    (Bᴴ*B).trace.re ≤ (montgomeryTaylorConst⁻¹+δ)*(N f T (2*T):ℝ))

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2*T):ℝ) - T/(2*π)*(log (q*T/(2*π))+2*log 2-1)| ≤ C*log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t+1):ℝ) ≤ A*log (|t|+3))) →
  (∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ in atTop,
    let L := 1*log (T/(2*π))
    let d := ⌊L*T/(2*π)⌋₊
    let w (u : ℝ) := √(cos (√2*1*(u/L))) * smoothTransition ((L/2-|u|)/1)
    let g (u : ℝ) := w (L/2-1*((L/2-|u|)/1))
    let a := L⁻¹ * ∫ u, g u ^ 2
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ)*Complex.exp (Complex.I*z*u)
    let t (k : Fin d) : ℝ := T + (k.val:ℤ)*(2*π/L)
    let r (z : ℂ) := (z-1/2)/Complex.I
    let V (i j : Fin d) (z : ℂ) := (analyticOrderNatAt f z:ℂ)*F (r z-t i)*F (r z-t j)
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let G : Matrix (Fin d) (Fin d) ℂ := fun i j => ∑' z : S, V i j z
    let B := ((a*L^2:ℝ)⁻¹:ℂ) • G
    (1-δ)*(N f T (2*T):ℝ) ≤ B.trace.re ∧
    (Bᴴ*B).trace.re ≤ (montgomeryTaylorConst⁻¹+δ)*(N f T (2*T):ℝ)) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    let L := 1*log (T/(2*π))
    let d := ⌊L*T/(2*π)⌋₊
    let w (u : ℝ) := √(cos (√2*1*(u/L))) * smoothTransition ((L/2-|u|)/1)
    let g (u : ℝ) := w (L/2-1*((L/2-|u|)/1))
    let a := L⁻¹ * ∫ u, g u ^ 2
    let F (z : ℂ) := ∫ u : ℝ, (g u : ℂ)*Complex.exp (Complex.I*z*u)
    let t (k : Fin d) : ℝ := T + (k.val:ℤ)*(2*π/L)
    let r (z : ℂ) := (z-1/2)/Complex.I
    let V (i j : Fin d) (z : ℂ) := (analyticOrderNatAt f z:ℂ)*F (r z-t i)*F (r z-t j)
    let S := nontrivialZeros f (T-√T) (2*T+√T)
    let B : Matrix (Fin d) (Fin d) ℂ := fun i j => ∑ᶠ z ∈ S, V i j z
    let A := ((a*L^2:ℝ)⁻¹:ℂ) • B
    (2-montgomeryTaylorConst⁻¹-ε)*N f T (2*T) ≤
      4*A.trace.re - (Aᴴ*A).trace.re - 3*(N f (T-√T) (2*T+√T):ℝ) + (N f T (2*T):ℝ))

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1.H2 := by
  intro h₁ h₂ q _ χ hχ f hr
  exact h₂ q χ hχ hr (h₁ q χ hχ hr)

end OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1
