import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
open Real renaming eulerMascheroniConstant → γ
open Real renaming log → ℓ
open Real renaming exp → ξ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open _root_.Nat renaming primeFactors → pf
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

open _root_.Nat renaming divisors → dv

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (let d:ℝ:=1/2000000000
  let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let h(q n:ℕ):ℝ:=if n%q=2%q then 1 else 0
  ∀ {η:ℝ},0<η→∀ A:ℕ,∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,
  ∀ {ν L:ℝ}{i:ℕ}{B S:Finset ℕ}{v g:ℕ→ℝ},
  d≤ν→ν≤1/2→4*L+256*(d/16)≤1-ν→5*L+ν+256*(d/16)≤2*(1-ν)→
  (B⊆Ioc ⌊x^ν⌋₊ ⌊2*x^ν⌋₊∧∀ n∈B,∀ p∈pf n,x^η≤(p:ℝ))→
  (∀ r∈S,0< r∧(r:ℝ)≤x^L∧O 2 r∧∀ p∈pf r,x^η≤(p:ℝ))→
  (∀ r∈S,Nat.log 2 r=i)→S.Nonempty→
  (∀ n∈B,|v n|≤1)→(∀ r∈S,|g r|≤1)→
  let M:=x^(1-ν);let J:=⌊x^(ν-7*d/8)⌋₊+1
  (∑ c∈range (⌊2*x^(7*d/8)⌋₊+1),∑ q∈(Icc 1 ⌊x^(ν-d)⌋₊).filter (fun q=>O 2 q),
  (q:ℝ)*∑ m∈Icc 0 ⌈3*M⌉₊,(w (m/M):ℝ)*(∑ n∈B,∑ r∈S,
  (if n/J=c then v n else 0)*g r*(h (q*r) (m*n)-(if n.Coprime r then 1/(r:ℝ) else 0)*h q (m*n)))^2)
  ≤K*(x*x^(ν-7*d/8))/(ℓ x)^A)

def H2 : Prop :=
 (let d:ℝ:=1/2000000000
 let w:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 let h(q n:ℕ):ℝ:=if n%q=2%q then 1 else 0
 ∀{η:ℝ},0<η→∀A:ℕ,∃K>(0:ℝ),∀ᶠ x:ℝ in atTop,
 ∀{ν L:ℝ}{i:ℕ}{B S:Finset ℕ}{v g:ℕ→ℝ},
 d≤ν→ν≤1/2→4*L+256*(d/16)≤1-ν→5*L+ν+256*(d/16)≤2*(1-ν)→
 (B⊆Ioc ⌊x^ν⌋₊ ⌊2*x^ν⌋₊∧∀n∈B,∀p∈pf n,x^η≤(p:ℝ))→
 (∀r∈S,0<r∧(r:ℝ)≤x^L∧O 2 r∧∀p∈pf r,x^η≤(p:ℝ))→
 (∀r∈S,Nat.log 2 r=i)→S.Nonempty→
 (∀n∈B,|v n|≤1)→(∀r∈S,|g r|≤1)→
 let M:=x^(1-ν);let J:=⌊x^(ν-7*d/8)⌋₊+1
 (∑c∈range (⌊2*x^(7*d/8)⌋₊+1),∑q∈(Icc 1 ⌊x^(ν-d)⌋₊).filter (fun q=>O 2 q),
 (q:ℝ)*∑m∈Icc 0 ⌈3*M⌉₊,(w (m/M):ℝ)*(∑n∈B,∑r∈S,
 (if n/J=c then v n else 0)*g r*(h (q*r) (m*n)-(if n.Coprime r then 1/(r:ℝ) else 0)*h q (m*n)))^2)
 ≤K*(x*x^(ν-7*d/8))/(ℓ x)^A)→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,|({p:ℕ|Pr p∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(pc ⌊x⌋₊:ℝ)/φ q|)≤c*x/(ℓ x)^A)→∀a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→
 let d:=4/7-1/50000-b;let θ:ℝ:=6099979/10500000
 let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Pr
 let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
 let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀S p R,T=S++(p::R)→2*p.2≤L S
 let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
 let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑q∈Q x,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
 ∀T,A T → ∀s S e δ:ℝ,9/4 ≤ s → s ≤ S → S ≤ 4 → 0<e → e<1/8 → 0<δ → ∀ᶠ x:ℝ in atTop,
 let R:=B (x^(L T/s))\B (x^(L T/S));let Z:=Ioc ⌊x⌋₊ ⌊2*x⌋₊
 let V(n:ℕ):=(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈pf k,b≤p)∧d*(a*b*c*k)-2∈Z)
 let N:ℕ×ℕ×ℕ×ℕ×ℕ→ℕ:=fun ⟨d,a,b,c,k⟩=>d*(a*b*c*k)
 let A(W:ArithmeticFunction ℝ)(Q:ℝ):=(∀n,|W n|≤1)∧∀n,W n≠0→↑n≤Q
 let D:=x^θ
 ∀W,A W D→(∀Q R:ℝ,1≤Q→1≤R→R≤Q→Q*R=D→∃f g,A f Q∧A g R∧W=f*g∧
 (∀n,g n≠0→∀p∈pf n,(D^((1+e+e^9)⁻¹))^(e^2)≤↑p))→
 |F T x fun n=>∑q∈((B (x^(θ/3))).prod id).divisors,W q*((∑i∈V n,if N i≡2 [MOD q] then (1:ℝ) else 0)-↑((V n).filter fun a=>O (N a) q).card/φ q)|≤δ*x/(ℓ x)^2

set_option maxRecDepth 16000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro energy pay hRows
  exact pay (fun {η} => @energy hRows η)
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
