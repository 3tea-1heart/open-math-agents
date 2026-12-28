import OMAReductions.R_DirichletCharacter_simple_prop_lt_R4
import Mathlib

/-! 将零点计数、有限矩阵的迹估计与三点不等式分开。 -/
namespace OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1

open Real Filter ZetaZeros
open scoped Matrix ComplexConjugate ArithmeticFunction

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2*T):ℝ) - T/(2*π)*(log (q*T/(2*π))+2*log 2-1)| ≤ C*log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t+1):ℝ) ≤ A*log (|t|+3)))

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2*T):ℝ) - T/(2*π)*(log (q*T/(2*π))+2*log 2-1)| ≤ C*log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t+1):ℝ) ≤ A*log (|t|+3))) →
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

def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  ((∃ C b : ℝ, ∀ T ≥ b, |(N f T (2*T):ℝ) - T/(2*π)*(log (q*T/(2*π))+2*log 2-1)| ≤ C*log T) ∧
   (∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, (N f t (t+1):ℝ) ≤ A*log (|t|+3))) →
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
      4*A.trace.re - (Aᴴ*A).trace.re - 3*(N f (T-√T) (2*T+√T):ℝ) + (N f T (2*T):ℝ)) →
  let a := (√2)⁻¹
  let K (x : ℝ) := (sinc (π*x-a)+sinc (π*x+a))/(2*sinc a)
  ∀ (p : ℕ) (c : ℝ), 0 < p → 0 < c → c ≤ 1 →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → c ≤ (x+y)/p + K x ^ 2 + K y ^ 2 + 2*K (x+y) ^ 2) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (2-montgomeryTaylorConst⁻¹-4/((p:ℝ)*3)-ε)*N f T (2*T) ≤ (1-c/3)*Ns f T (2*T)

theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_simple_prop_lt_R4.H1 := by
  intro h₁ h₂ h₃ q _ χ hχ
  have h := h₁ q χ hχ
  exact h₃ q χ hχ h (h₂ q χ hχ h)

end OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1
