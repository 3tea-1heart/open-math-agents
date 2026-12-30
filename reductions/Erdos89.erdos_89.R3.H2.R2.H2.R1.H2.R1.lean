import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1
import Mathlib
/-!
首次差集界。按剩余特征分开有限素位，只取未共轭的坐标。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1

/-- 大素位上，固定长度的赋值向量数受控。 -/
def H1 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ γ:ℝ,0<γ→γ≤0.001→∃ A:ℝ,1≤ A∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤100*W n^3→
    ∀ u v:ℂ,u≠0→∀ f:ℂ→ K,(∀ x∈P,(f x:ℂ)=u*x+v)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,exp (A*W n)≤(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ))→
    ∃ D⊆P.offDiag,((P ×ˢ P\D).card:ℝ)≤ exp (-0.0005*W n)*(n:ℝ)^2∧
    ∀ S⊆D,∀ a:ℝ,(∀ s∈S,dist s.1 s.2=a)→
      ((S.image fun s i => (i:I).val.valuation K (f s.2-f s.1)).card:ℝ)≤ exp (exp (6*γ*W n))

/-- 小素位上，除少量例外外各条边使用同一组基准赋值。 -/
def H2 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  ∀ A γ:ℝ,1≤ A→0<γ→∃ e:ℝ,0<e∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤100*W n^3→
    ∀ u v:ℂ,u≠0→∀ f:ℂ→ K,(∀ x∈P,(f x:ℂ)=u*x+v)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ)≤ exp (A*W n))→
    ∃ D⊆P.offDiag,((P.offDiag\D).card:ℝ)≤ exp (-e*W n)*(n:ℝ)^2∧
    ∃ l:HeightOneSpectrum (𝓞 K)→ WithZero (Multiplicative ℤ),∀ s∈D,
      ∃ J⊆I,(J.card:ℝ)≤ exp (2*γ*W n)∧∀ i∈I,i∉J→ i.valuation K (f s.2-f s.1)=l i

/-- 合并两组赋值信息，从向量数估计得到小差集。 -/
def H3 : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ))
  let W (n:ℕ):=log (L n)
  let r (P:Finset ℂ):=(distinctDistances P:ℝ)*√(L P.card)/P.card
  (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
    (∀ g∈G,‖g.1‖=1)→
    (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
    (G.card:ℝ)*t^2≤ C*N*E.card)→
  (∀ γ:ℝ,0<γ→γ≤0.001→∃ A:ℝ,1≤ A∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤100*W n^3→
    ∀ u v:ℂ,u≠0→∀ f:ℂ→ K,(∀ x∈P,(f x:ℂ)=u*x+v)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,exp (A*W n)≤(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ))→
    ∃ D⊆P.offDiag,((P ×ˢ P\D).card:ℝ)≤ exp (-0.0005*W n)*(n:ℝ)^2∧
    ∀ S⊆D,∀ a:ℝ,(∀ s∈S,dist s.1 s.2=a)→
      ((S.image fun s i => (i:I).val.valuation K (f s.2-f s.1)).card:ℝ)≤ exp (exp (6*γ*W n)))→
  (∀ A γ:ℝ,1≤ A→0<γ→∃ e:ℝ,0<e∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
    ∀ (K:Subfield ℂ) [NumberField K],(∀ z∈K,conj z∈K)→(Module.finrank ℚ K:ℝ)≤100*W n^3→
    ∀ u v:ℂ,u≠0→∀ f:ℂ→ K,(∀ x∈P,(f x:ℂ)=u*x+v)→
    ∀ I:Finset (HeightOneSpectrum (𝓞 K)),(∀ i∈I,(ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring):ℝ)≤ exp (A*W n))→
    ∃ D⊆P.offDiag,((P.offDiag\D).card:ℝ)≤ exp (-e*W n)*(n:ℝ)^2∧
    ∃ l:HeightOneSpectrum (𝓞 K)→ WithZero (Multiplicative ℤ),∀ s∈D,
      ∃ J⊆I,(J.card:ℝ)≤ exp (2*γ*W n)∧∀ i∈I,i∉J→ i.valuation K (f s.2-f s.1)=l i)→
  ∀ b:ℝ,0<b→∃ d:ℝ,0<d∧∀ᶠ n:ℕ in atTop,∀ P:Finset ℂ,P.card=n→ r P≤1→
  (∃ K:Subfield ℂ,NumberField K∧(∀ z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤100*W n^3∧
    ∃ u v:ℂ,u≠0∧∀ z∈P,u*z+v∈K)→
  ∃ V⊆P,((P\V).card:ℝ)≤ exp (-d*W n)*n∧((V-V).card:ℝ)≤ n*exp (exp (b*W n))

theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1.H2 := by
  intro hl hs hm hc
  exact hm hc (hl hc) (hs hc)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1
