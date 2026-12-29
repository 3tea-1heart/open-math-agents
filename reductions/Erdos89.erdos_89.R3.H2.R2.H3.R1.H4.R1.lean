import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1
import Mathlib
/-!
小差集重装盒子前的整数坐标。改编自 Liam Price 的证明。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Apache-2.0
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1

def H1 : Prop :=
  ∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ) (n:ℕ),0<P.card→n≤2*P.card→ ((P-P).card:ℝ)≤n*exp (exp (0.00000000001*t))→let Y:=exp (0.000000001*t); ∃ (k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→Fin r→ℤ), let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0<k∧P.Nonempty∧((P-P).card:ℝ)≤exp k*P.card∧ (k:ℝ)≤Y∧(r:ℝ)≤Y∧(∀ i,0<M i)∧B.image v=U∧B.card=U.card∧ U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧ (∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧ (A.card:ℝ)≤exp Y∧(P.card:ℝ)≤exp Y*U.card∧(U.card:ℝ)≤exp Y*P.card

def H2 : Prop :=
  let l (P:Finset ℂ) (t:ℝ):=(let Y:=exp (0.000000001*t); ∃ (k r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ) (f:ℂ→ℂ) (g:ℂ→Fin r→ℤ), let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ); let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i; 0<k∧P.Nonempty∧((P-P).card:ℝ)≤exp k*P.card∧ (k:ℝ)≤Y∧(r:ℝ)≤Y∧(∀ i,0<M i)∧B.image v=U∧B.card=U.card∧ U⊆4 • P-4 • P∧A⊆P∧(∀ p∈P,f p∈A)∧ (∀ p∈P,∀ i,|(g p i:ℝ)|≤2*M i)∧(∀ p∈P,p=f p+v (g p))∧ (A.card:ℝ)≤exp Y∧(P.card:ℝ)≤exp Y*U.card∧(U.card:ℝ)≤exp Y*P.card); let L (n:ℕ):=log (2*(n:ℝ)); let a (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):= let d:ℝ:=Module.finrank ℚ K; let H:=exp (3*t); (∀ z∈K,conj z∈K)∧(∃ z∈K,conj z≠ z)∧ d≤ t^3∧ 2≤ P.card∧ exp (1000000000000*t)≤ L P.card∧ (distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧ log |(discr K:ℝ)| ≤ H∧ (∀ x∈P,∃ m:ℕ,0< m∧(m:ℝ)≤ exp H∧ IsIntegral ℤ ((m:ℂ)*x))∧ ∀ x∈P,∃ z:K,(z:ℂ)=x∧∀ σ:K →+* ℂ,‖σ z‖≤ exp (H+L P.card/d); let b:=fun (P:Finset ℂ) (T d:ℝ)=> ∃ (K:Subfield ℂ) (_:NumberField K),(∀ z∈K,conj z∈K)∧ (Module.finrank ℚ K:ℝ)≤ d∧∃ (u v:ℂ) (_:u≠0) (h:∀ z∈P,u*z+v∈K) (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K →+* ℂ)→ℝ), I≠0∧(∀ σ,0<R σ)∧(∀ σ τ,(∀ z,τ z=conj (σ z))→ R σ=R τ)∧ log |(discr K:ℝ)| ≤ T∧ (∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧ (∀ z (hz:z∈P) (σ:K →+* ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧ (∀ z (hz:z∈P),∃ m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧ (m:K)*(⟨u*z+v,h z hz⟩:K)∈I); (∃ C:ℝ,1≤ C∧∀ P:Finset ℂ,∀ E⊆P ×ˢ P, ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→ (∀ g∈G,‖g.1‖=1)→ (∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→ (G.card:ℝ)*t^2≤ C*N*E.card)→ ∀ᶠ t:ℝ in atTop,∀ (V:Finset ℂ) (K:Subfield ℂ) [NumberField K], a V K t→(Module.finrank ℚ K:ℝ)≤(t/2)^3→ l V t→ ∃ Q⊆V,(1-exp (-(0.000003*t)))*V.card≤(Q.card:ℝ)∧ b Q (exp (t/2)) ((t/2)^3)

theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1.H4 := by
  intro hl hr hs
  filter_upwards [hl,hr hs] with t hl hr V K nf n ha hd hn hv
  exact hr V K ha hd (hl V n (by have := ha.2.2.2.1; omega) hn hv)

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H4_R1
