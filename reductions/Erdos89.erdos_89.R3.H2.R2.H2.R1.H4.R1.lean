import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1
import Mathlib
/-!
整数网格覆盖与数域盒子。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
open Filter Finset Real EuclideanGeometry NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1

/-- 小差集的点集由有限整数网格的少量平移覆盖。 -/
def H1 : Prop :=
  ∀ (P:Finset ℂ) (k:ℕ),0<k→ P.Nonempty→((P-P).card:ℝ)≤ exp k*P.card→
    let R:ℕ:=262144*(512*k)^4
    let E:=64*(↑R:ℝ)^2
    ∃ (r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ),
    let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ)
    let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i
    r≤ R∧(∀ i,0<M i)∧ B.image v=U∧ B.card=U.card∧ U⊆4 • P-4 • P∧ A⊆P∧ P⊆A+(U-U)∧
    (P.card:ℝ)≤ exp E*U.card∧(A.card:ℝ)≤ exp (9*(k:ℝ)+E)

/-- 对任意函数，限制图上重合点数的仿射变换满足二阶矩界。 -/
def H2 : Prop :=
  ∀ (P:Finset ℂ) (g:ℂ→ℂ) (t m:ℕ) (U:Finset (ℂ × ℂ)),
    let c (u:ℂ × ℂ):=(P.filter fun x=>u.1*x+u.2=g x).card
    P.Nonempty→0<t→(∀ u∈U,8*t≤ c u)→(∀ u∈U,c u≤ m)→
    (∑ u∈U,(c u:ℝ)^2)≤192*P.card^2/t+m*((P.card:ℝ)*t)

/-- 结合覆盖与点集上的计数估计构造分式理想盒子。 -/
def H3 : Prop :=
  (∀(P:Finset ℂ) (k:ℕ),0<k→ P.Nonempty→((P-P).card:ℝ)≤ exp k*P.card→
  let R:ℕ:=262144*(512*k)^4
  let E:=64*(↑R:ℝ)^2
  ∃(r:ℕ) (β:Fin r→ℂ) (M:Fin r→ℕ) (U A:Finset ℂ),
  let B:=Fintype.piFinset fun i=>Icc (-(M i:ℤ)) (M i:ℤ)
  let v (u:Fin r→ℤ):=∑ i,(u i:ℂ)*β i
  r≤ R∧(∀i,0<M i)∧ B.image v=U∧ B.card=U.card∧ U⊆4 • P-4 • P∧ A⊆P∧ P⊆A+(U-U)∧
  (P.card:ℝ)≤ exp E*U.card∧(A.card:ℝ)≤ exp (9*(k:ℝ)+E))→
  (∀(P:Finset ℂ) (g:ℂ→ℂ) (t m:ℕ) (U:Finset (ℂ × ℂ)),
  let c (u:ℂ × ℂ):=(P.filter fun x=>u.1*x+u.2=g x).card
  P.Nonempty→0<t→(∀u∈U,8*t≤ c u)→(∀u∈U,c u≤ m)→
  (∑ u∈U,(c u:ℝ)^2)≤192*P.card^2/t+m*((P.card:ℝ)*t))→
  let L:=fun n:ℕ=>log (2*(n:ℝ))
  let W:=fun n:ℕ=>log (L n)
  let r:=fun P:Finset ℂ=>(distinctDistances P:ℝ)*√(L P.card)/P.card
  let b:=fun (P:Finset ℂ) (T d:ℝ)=>
    ∃(K:Subfield ℂ) (_:NumberField K),(∀z∈K,conj z∈K)∧
  (Module.finrank ℚ K:ℝ)≤ d∧∃(u v:ℂ) (_:u≠0) (h:∀z∈P,u*z+v∈K)
  (I:FractionalIdeal (𝓞 K)⁰ K) (R:(K →+* ℂ)→ℝ),
  I≠0∧(∀σ,0<R σ)∧(∀σ τ,(∀z,τ z=conj (σ z))→ R σ=R τ)∧
  log |(discr K:ℝ)| ≤ T∧
  (∏ σ,R σ)≤(P.card:ℝ)*exp T*(FractionalIdeal.absNorm I:ℝ)∧
  (∀z (hz:z∈P) (σ:K →+* ℂ),‖σ ⟨u*z+v,h z hz⟩‖≤ R σ)∧
  (∀z (hz:z∈P),∃m:ℕ,1≤ m∧(m:ℝ)≤ exp T∧
  (m:K)*(⟨u*z+v,h z hz⟩:K)∈I)
  (∃C:ℝ,1≤ C∧∀P:Finset ℂ,∀E⊆P ×ˢ P,
  ∀(G:Finset (ℂ × ℂ)) (t N:ℝ),2≤ t→ t≤ N→ P.card≤ N*t→ E.card≤ N^2→
  (∀g∈G,‖g.1‖=1)→
  (∀g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:ℝ))→
  (G.card:ℝ)*t^2≤ C*N*E.card)→
  (∀b ρ:ℝ,0<b→ b<0.001→200*b<ρ→∀ᶠ n:ℕ in atTop,
  ∀P:Finset ℂ,P.card=n→ r P≤1/4→
  ∃Q⊆P,n≤4*Q.card∧ r Q≤4*r P∧
  ((Q-Q).card:ℝ)≤ n*exp (exp (b*W n))∧
    ∃(K:Subfield ℂ) (_:NumberField K) (u v:ℂ),u≠0∧
  (∀z∈K,conj z∈K)∧(Module.finrank ℚ K:ℝ)≤100*W Q.card^2∧
  (∀E:Subfield ℂ,(∃a c:ℂ,a≠0∧∀x∈Q,a*x+c∈E)→ K≤ E)∧
  ∀x∈Q,IsIntegral ℤ (u*x+v)∧∃z:K,(z:ℂ)=u*x+v∧
  ∀σ:K →+* ℂ,‖σ z‖≤ exp (exp (exp (ρ*W n))))→
  ∀δ:ℝ,0<δ→δ≤0.01→∀ᶠ n:ℕ in atTop,
  ∀P:Finset ℂ,P.card=n→ r P≤1/4→
  ∃Q⊆P,(1/80:ℝ)*n≤ Q.card∧ b Q (exp (δ*W n)) (100*W n^2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1.H4 := by
  intro hc hr h
  exact h hc hr

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H4_R1
