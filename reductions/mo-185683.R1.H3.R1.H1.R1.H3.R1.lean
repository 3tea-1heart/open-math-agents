import OMAReductions.R_mo_185683_R1_H3_R1_H1_R1
import Mathlib
-- Credit: @jdehorty. Derived from OpenAI's ERH and SpectralBooks,
-- Apache 2.0, via Mark Vladimir Prizmic's artin-lean port.
-- H1 determines a Euclidean price from its elementary metric laws.
-- H2 uses that law in the geometric side of the finite comparison.
namespace OMA.R_mo_185683_R1_H3_R1_H1_R1_H3_R1
open Filter NumberField Module IsDedekindDomain ProbabilityTheory MeasureTheory
open scoped Classical RealInnerProductSpace

def H1 : Prop :=
 ∀ (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 (C:Set E) (d:Finset E→ℝ),Convex ℝ C → Monotone d →
 (∀ ⦃A B:Finset E⦄,(A∩B).Nonempty → d (A∪B)+d (A∩B)≤d A+d B) →
 (∀ P:Finset (E×E),P.Nonempty → (∀ p∈P,p.1∈C ∧ p.2∈C) →
 ∀ a b:ℝ,0≤a → 0≤b → a+b=1 → d (P.image fun p=>a • p.1+b • p.2)≤a*d (P.image Prod.fst)+b*d (P.image Prod.snd)) →
 (∀ x∈C,∀ y∈C,d {x,y}=dist x y) →
 (∀ x∈C,∀ y∈C,∀ z∈C,d {x,y,z}≤(dist x y+dist y z+dist z x)/2) →
 ∀ (S:Finset E) (h:S.Nonempty),(S:Set E)⊆C →
 d S=Real.sqrt (2*Real.pi)*∫ u,S.sup' h (fun x=>⟪u,x⟫) ∂stdGaussian E

def H2 : Prop :=
 (∀ (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 (C:Set E) (d:Finset E→ℝ),Convex ℝ C → Monotone d →
 (∀ ⦃A B:Finset E⦄,(A∩B).Nonempty → d (A∪B)+d (A∩B)≤d A+d B) →
 (∀ P:Finset (E×E),P.Nonempty → (∀ p∈P,p.1∈C ∧ p.2∈C) →
 ∀ a b:ℝ,0≤a → 0≤b → a+b=1 → d (P.image fun p=>a • p.1+b • p.2)≤a*d (P.image Prod.fst)+b*d (P.image Prod.snd)) →
 (∀ x∈C,∀ y∈C,d {x,y}=dist x y) →
 (∀ x∈C,∀ y∈C,∀ z∈C,d {x,y,z}≤(dist x y+dist y z+dist z x)/2) →
 ∀ (S:Finset E) (h:S.Nonempty),(S:Set E)⊆C →
 d S=Real.sqrt (2*Real.pi)*∫ u,S.sup' h (fun x=>⟪u,x⟫) ∂stdGaussian E) →
 (¬∀ A D:ℕ,0<D → ∃ C:ℕ,∀ᶠ w:ℕ in atTop,
 let B:=fun n:ℕ=>Fin (2^n)
 ∃ (r:ℕ) (u v:Fin r→ℕ) (e:Fin r→ℤ)
 (f g h k:∀ i,B w→B (u i)→B (v i)→ℤ),
 r≤2^(w/D) ∧ (∀ i,u i+v i≤w) ∧
 (∀ i,|e i|≤(C*w:ℕ) ∧ ∀ x a b,|f i x a b|≤2^(C*w) ∧ |g i x a b|≤2^(C*w) ∧
 |h i x a b|≤2^(C*w) ∧ |k i x a b|≤2^(C*w)) ∧ ∀ x y z t:B w,∃ l:ℤ,
 |(if x=z ∧ y=t then (1:ℝ) else 0)-
 (∑ i,(2:ℝ)^e i*↑(∑ a,∑ b,∑ c,∑ d,f i x a d*g i y a c*h i z b c*k i t b d))-2^(A*w)*l|≤(2^(A*w))⁻¹) →
 (∀ (K:IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K] (g:Gal(K/ℚ))
 (V:Nat.Primes→Finset (HeightOneSpectrum (𝓞 K))),
 (∀ p v,v∈V p ↔ let I:=v.asIdeal; (I.under ℤ).absNorm=p.val ∧ I.ramificationIdx ℤ=1 ∧ ∀ x:𝓞 K,g • x-x^p.val∈I) →
 let d:=finrank ℚ K
 let w:Nat.Primes→ℝ:=fun p=>(∑ v∈V p,((v.asIdeal.ramificationIdx ℤ*v.asIdeal.inertiaDeg ℤ:ℕ):ℝ)/d)*
   (((p.val:ℝ)-1)/p.val^2*Real.log p.val)
 ∃ r F:ℂ→ℂ,(∀ z:ℂ,1/2<z.re → AnalyticAt ℂ (fun s=>F s-r z/(s-z)) z) ∧
 (∀ z:ℂ,1<z.re → r z=0 ∧ HasSum (fun p=>(w p:ℂ)*Complex.exp ((1-z)*↑(Real.log p.val))) (F z)) ∧
 (∀ z:ℂ,z.re=1 → r z=if z=1 then 1/(d:ℂ) else 0) ∧ ∀ p,0≤w p ∧ w p≤Real.log p.val/p.val) →
 ∀ (K:Type) [Field K] [NumberField K],∃ g:ℂ→ℂ,Differentiable ℂ g ∧ g 1≠0 ∧
 (∀ s:ℂ,1<s.re → g s=(s-1)*dedekindZeta K s) ∧ ∀ s:ℂ,0<s.re → s.re<1 → g s=0 → s.re=1/2

theorem main : H1 → H2 → OMA.R_mo_185683_R1_H3_R1_H1_R1.H3 := by
  intro width comparison crossing continuation
  exact comparison width crossing continuation

end OMA.R_mo_185683_R1_H3_R1_H1_R1_H3_R1
