import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1
import Mathlib
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1

def H1 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  (∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
    ∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
    (∀ T:Finset (ℂ × ℂ)→ℝ→Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→
      (∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
      (∀ A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
    let W:=E∩P.offDiag
    L P.card*P.card^3*exp (-(60000000*t))<
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))→
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℂ) (K : Subfield ℂ) [NumberField K],
    ready P K t → ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ (400*exp (-d*t))*P.card ∧
      ((V-V).card:ℝ) ≤ P.card * (32 * exp (exp (0.000000000005*t))^4)

def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ t : ℝ in atTop,
    400*exp (-d*t) ≤ exp (-(d/2)*t)

def H3 : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ t : ℝ in atTop,
    32*exp (exp ((b/2)*t))^4 ≤ exp (exp (b*t))

theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1.H3 := by
  intro hx hl hb hs hrct
  obtain ⟨d, hd, hx⟩ := hx hs hrct
  refine ⟨d/2, by positivity, ?_⟩
  filter_upwards [hx, hl d hd, hb 0.00000000001 (by norm_num)]
    with t hx hl hb
  intro P K inst hready
  obtain ⟨V, hV, hlose, hdiff⟩ := hx P K hready
  refine ⟨V, hV, hlose.trans ?_, hdiff.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  · rw [show (0.00000000001:ℝ)/2 = 0.000000000005 by norm_num] at hb
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1
