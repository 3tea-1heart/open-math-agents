import OMAReductions.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1_H1_R1
import Mathlib

/-! 先对任意紧支撑的二次连续可微函数证明显式公式，再代入窗口函数的卷积。 -/
namespace OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1_H1_R1_H3_R1

open Real Filter ZetaZeros
open scoped Classical Matrix ComplexConjugate ArithmeticFunction

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  1 < q →
(∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let h (z : ℂ) := ∫ u : ℝ, k u*Complex.exp (Complex.I*z*u)
    let w (z : S) := (analyticOrderNatAt f z:ℂ)*h ((z.val-1/2)/Complex.I)
    let κ : ℕ := if χ.Even then 0 else 1
    let c (n : ℕ) := χ (n:ZMod q)
    Summable w ∧ ∑' z, w z = -
      (∑' n : ℕ, ((Λ n/√n:ℝ):ℂ)*(c n*k (log n)+conj (c n)*k (-log n))) +
      (1/(2*π):ℂ)*∫ r : ℝ, h r*(((Complex.digamma (1/4+(κ:ℂ)/2+Complex.I*r/2)).re+log (q/π):ℝ):ℂ))

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  1 < q →
(∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    let S := {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < 1}
    let h (z : ℂ) := ∫ u : ℝ, k u*Complex.exp (Complex.I*z*u)
    let w (z : S) := (analyticOrderNatAt f z:ℂ)*h ((z.val-1/2)/Complex.I)
    let κ : ℕ := if χ.Even then 0 else 1
    let c (n : ℕ) := χ (n:ZMod q)
    Summable w ∧ ∑' z, w z = -
      (∑' n : ℕ, ((Λ n/√n:ℝ):ℂ)*(c n*k (log n)+conj (c n)*k (-log n))) +
      (1/(2*π):ℂ)*∫ r : ℝ, h r*(((Complex.digamma (1/4+(κ:ℂ)/2+Complex.I*r/2)).re+log (q/π):ℝ):ℂ)) →
  (∀ᶠ T : ℝ in atTop,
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
    let κ : ℕ := if χ.Even then 0 else 1
    let μ (r : ℝ) := 1/(2*π)*(log (q/π)+(Complex.digamma (1/4+(κ:ℂ)/2+Complex.I*r/2)).re)
    let P (r : ℝ) := -(1/π)*(∑ n ∈ Finset.Ioc 0 ⌊exp L⌋₊,
        (Λ n:ℂ)*χ (n:ZMod q)*(n:ℂ)^(-(1/2:ℂ)-Complex.I*r)).re
    let ν (r : ℝ) := μ r+P r
    let R (i : Fin d) (r : ℝ) := (F (r-t i:ℝ)).re
    let D : Matrix (Fin d) (Fin d) ℂ := fun i j => ↑(∫ r, R i r*R j r*ν r)
    G = D)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1_H1_R1.H3 := by
  intro h₁ h₂ q _ χ hχ f h
  exact h₂ q χ hχ h (h₁ q χ hχ h)

end OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1_H1_R1_H3_R1
