import OMAReductions.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1
import Mathlib

/-! 分别在模数为一和大于一的情形，将显式公式与素数侧的迹估计结合。 -/
namespace OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1_H1_R1

open Real Filter ZetaZeros
open scoped Classical Matrix ComplexConjugate ArithmeticFunction

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  q = 1 →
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
    let μ (r : ℝ) := 1/(2*π)*(Complex.digamma (1/4+Complex.I*r/2)).re-log π/(2*π)
    let U (r : ℝ) := let s : ℂ := 1/2+Complex.I*r
                     1/(2*π*(1/4+r^2))+1/π*(((exp L:ℂ)^s-1)/s).re
    let P (r : ℝ) := -(1/π)*∑ n ∈ Finset.Ioc 0 ⌊exp L⌋₊, Λ n/√n*cos (r*log n)
    let ν (r : ℝ) := μ r+U r+P r
    let R (i : Fin d) (r : ℝ) := (F (r-t i:ℝ)).re
    let D : Matrix (Fin d) (Fin d) ℂ := fun i j => ↑(∫ r, R i r*R j r*ν r)
    G = D)

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  q = 1 →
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
    let μ (r : ℝ) := 1/(2*π)*(Complex.digamma (1/4+Complex.I*r/2)).re-log π/(2*π)
    let U (r : ℝ) := let s : ℂ := 1/2+Complex.I*r
                     1/(2*π*(1/4+r^2))+1/π*(((exp L:ℂ)^s-1)/s).re
    let P (r : ℝ) := -(1/π)*∑ n ∈ Finset.Ioc 0 ⌊exp L⌋₊, Λ n/√n*cos (r*log n)
    let ν (r : ℝ) := μ r+U r+P r
    let R (i : Fin d) (r : ℝ) := (F (r-t i:ℝ)).re
    let D : Matrix (Fin d) (Fin d) ℂ := fun i j => ↑(∫ r, R i r*R j r*ν r)
    let B := ((a*L^2:ℝ)⁻¹:ℂ) • D
    (1-δ)*(N f T (2*T):ℝ) ≤ B.trace.re ∧
    (Bᴴ*B).trace.re ≤ (montgomeryTaylorConst⁻¹+δ)*(N f T (2*T):ℝ))

def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  1 < q →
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

def H4 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  let f := χ.LFunction
  1 < q →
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
    let κ : ℕ := if χ.Even then 0 else 1
    let μ (r : ℝ) := 1/(2*π)*(log (q/π)+(Complex.digamma (1/4+(κ:ℂ)/2+Complex.I*r/2)).re)
    let P (r : ℝ) := -(1/π)*(∑ n ∈ Finset.Ioc 0 ⌊exp L⌋₊,
        (Λ n:ℂ)*χ (n:ZMod q)*(n:ℂ)^(-(1/2:ℂ)-Complex.I*r)).re
    let ν (r : ℝ) := μ r+P r
    let R (i : Fin d) (r : ℝ) := (F (r-t i:ℝ)).re
    let D : Matrix (Fin d) (Fin d) ℂ := fun i j => ↑(∫ r, R i r*R j r*ν r)
    let B := ((a*L^2:ℝ)⁻¹:ℂ) • D
    (1-δ)*(N f T (2*T):ℝ) ≤ B.trace.re ∧
    (Bᴴ*B).trace.re ≤ (montgomeryTaylorConst⁻¹+δ)*(N f T (2*T):ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ q _ χ hχ f hr δ hδ
  rcases Nat.eq_or_lt_of_le (NeZero.pos q) with h|h
  · filter_upwards [h₁ q χ hχ h.symm,h₂ q χ hχ h.symm hr δ hδ] with T he ht
    dsimp only at he ht ⊢
    rw [he]
    exact ht
  · filter_upwards [h₃ q χ hχ h,h₄ q χ hχ h hr δ hδ] with T he ht
    dsimp only at he ht ⊢
    rw [he]
    exact ht

end OMA.R_DirichletCharacter_simple_prop_lt_R4_H1_R1_H2_R1_H1_R1
