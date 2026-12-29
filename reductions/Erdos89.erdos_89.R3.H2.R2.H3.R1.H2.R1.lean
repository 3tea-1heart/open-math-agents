import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1
import Mathlib

open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1

/-- 校准尺度和嵌入计数界推出下一尺度的次数界。 -/
def H1 : Prop :=
  ∀ (t q d : ℝ) (m : ℕ), (10:ℝ)^22 ≤ t →
    0 ≤ q → q ≤ 2000000*t → (m:ℝ) ≤ 2*(100*q)^2 →
    d ≤ 16*(m:ℝ) → d ≤ (t/2)^3

/-- 构造校准尺度及控制数域次数的计数见证。 -/
def H2 : Prop :=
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
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))∧
  ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℂ) (K : Subfield ℂ) [NumberField K],
    ready P K t → ∃ (q : ℝ) (m : ℕ),
      0 ≤ q ∧ q ≤ 2000000*t ∧ (m:ℝ) ≤ 2*(100*q)^2 ∧
      (Module.finrank ℚ K:ℝ) ≤ 16*(m:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1.H2 := by
  intro hn hg hs
  refine ⟨(hg hs).1,?_⟩
  filter_upwards [(hg hs).2, eventually_ge_atTop ((10:ℝ)^22)] with t h ht
  intro P K nf hr
  obtain ⟨q,m,hq,hu,hm,hd⟩ := h P K hr
  exact hn t q (Module.finrank ℚ K:ℝ) m ht hq hu hm hd

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1
