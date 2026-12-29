import OMAReductions.R_mo_185683_R1_H3_R1
import Mathlib
-- Credit: @jdehorty, Number Rosette approach to MO 185683.
-- Source: https://mathoverflow.net/questions/185683 (Seva, formalized by @petepp2).
/- A decomposition of the zero-location input used in the uniform estimate.
Adapted from OpenAI's Extended Riemann Hypothesis and Tensor.Diagonal
formalizations, openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache-2.0, via Mark Vladimir Prizmic's artin-lean port.
The comparison needs the obstruction to approximating a crossing of
two wires, and analytic continuations for weighted Frobenius sums.
These facts can be stated directly with finite tables and prime ideals. -/
namespace OMA.R_mo_185683_R1_H3_R1_H1_R1
open Filter NumberField Module IsDedekindDomain
open scoped Classical Topology

def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    let B := fun n : ℕ => Fin (2^n)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, B w → B (u i) → B (v i) → ℤ),
      r ≤ 2^(w/D) ∧ (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C*w : ℕ) ∧
        ∀ x a b, |f i x a b| ≤ 2^(C*w) ∧ |g i x a b| ≤ 2^(C*w) ∧
          |h i x a b| ≤ 2^(C*w) ∧ |k i x a b| ≤ 2^(C*w)) ∧
      ∀ x y z t : B w, ∃ l : ℤ,
        |(if x=z ∧ y=t then (1:ℝ) else 0) -
          (∑ i, (2:ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d)) -
          2^(A*w)*l| ≤ (2^(A*w))⁻¹

def H2 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ))
      (V : Nat.Primes → Finset (HeightOneSpectrum (𝓞 K))),
    (∀ p v, v ∈ V p ↔ let I := v.asIdeal
      (I.under ℤ).absNorm = p.val ∧ I.ramificationIdx ℤ = 1 ∧
      ∀ x : 𝓞 K, g • x - x ^ p.val ∈ I) →
    let d := finrank ℚ K
    let w : Nat.Primes → ℝ := fun p =>
      (∑ v ∈ V p, ((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) / d) *
      (((p.val:ℝ)-1) / p.val^2 * Real.log p.val)
    ∃ r F : ℂ → ℂ,
      (∀ z : ℂ, 1/2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s-z)) z) ∧
      (∀ z : ℂ, 1 < z.re → r z = 0 ∧ HasSum (fun p => (w p:ℂ) *
        Complex.exp ((1-z) * ↑(Real.log p.val))) (F z)) ∧
      (∀ z : ℂ, z.re = 1 → r z = if z=1 then 1/(d:ℂ) else 0) ∧
      ∀ p, 0 ≤ w p ∧ w p ≤ Real.log p.val / p.val

def H3 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    let B := fun n : ℕ => Fin (2^n)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, B w → B (u i) → B (v i) → ℤ),
      r ≤ 2^(w/D) ∧ (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C*w : ℕ) ∧
        ∀ x a b, |f i x a b| ≤ 2^(C*w) ∧ |g i x a b| ≤ 2^(C*w) ∧
          |h i x a b| ≤ 2^(C*w) ∧ |k i x a b| ≤ 2^(C*w)) ∧
      ∀ x y z t : B w, ∃ l : ℤ,
        |(if x=z ∧ y=t then (1:ℝ) else 0) -
          (∑ i, (2:ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d)) -
          2^(A*w)*l| ≤ (2^(A*w))⁻¹) →
    (∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] (g : Gal(K/ℚ))
      (V : Nat.Primes → Finset (HeightOneSpectrum (𝓞 K))),
    (∀ p v, v ∈ V p ↔ let I := v.asIdeal
      (I.under ℤ).absNorm = p.val ∧ I.ramificationIdx ℤ = 1 ∧
      ∀ x : 𝓞 K, g • x - x ^ p.val ∈ I) →
    let d := finrank ℚ K
    let w : Nat.Primes → ℝ := fun p =>
      (∑ v ∈ V p, ((v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ : ℕ) : ℝ) / d) *
      (((p.val:ℝ)-1) / p.val^2 * Real.log p.val)
    ∃ r F : ℂ → ℂ,
      (∀ z : ℂ, 1/2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s-z)) z) ∧
      (∀ z : ℂ, 1 < z.re → r z = 0 ∧ HasSum (fun p => (w p:ℂ) *
        Complex.exp ((1-z) * ↑(Real.log p.val))) (F z)) ∧
      (∀ z : ℂ, z.re = 1 → r z = if z=1 then 1/(d:ℂ) else 0) ∧
      ∀ p, 0 ≤ w p ∧ w p ≤ Real.log p.val / p.val) →
    ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s-1)*NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1/2

theorem main : H1 → H2 → H3 → OMA.R_mo_185683_R1_H3_R1.H1 := by
  intro h1 h2 h3 K _ _ Z hZ s h0 h1s hs
  obtain ⟨g,hg,_,heq,hline⟩ := h3 h1 h2 K
  have hEq : Set.EqOn (fun z => (z - 1) * Z z) g {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (((differentiableOn_id.sub (differentiableOn_const (1 : ℂ))).mul hZ.1).analyticOnNhd
        isOpen_compl_singleton) (fun z _ => hg.analyticAt z)
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    have h : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h] with z hz
    simp only [hZ.2 z hz, heq z hz]
  have hne : s ≠ 1 := by rintro rfl; simp at h1s
  apply hline s h0 h1s
  rw [← hEq hne]
  simp [hs]
end OMA.R_mo_185683_R1_H3_R1_H1_R1
