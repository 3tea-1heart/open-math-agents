import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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

open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
(∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=pf S.prodPrimes
∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤↑p∧↑p<y),(1-S.nu p)⁻¹)≤ℓ y/ℓ x*(1+K/ℓ x))→∀ D z:ℝ,1<z→z≤D→(∀ p∈P,↑p<z)→let t:=ℓ ↑⌈D⌉₊;let s:=t/ℓ z
2≤ s→s^13≤t→ξ 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=ξ (sqrt K)*t^(-(1/3:ℝ))
|(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
v.card%2=(if b then 1 else 0)→↑(v.prod id)*↑p^2<D)
then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E)))→(∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),(∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,|({p:ℕ|Pr p∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(pc ⌊x⌋₊:ℝ)/φ q|)≤c*x/(ℓ x)^A)→∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
let J(x y:ℝ):=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter Pr;let P x:=J x (2*x);let Q x:=J (x^a) (x^b)
let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
let C:ℝ:=∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1;let M (T:List (ℝ×ℝ))(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
∀ T,∀ s S e:ℝ,A T → 9 / 4 ≤ s → s ≤ S → S ≤ 4 → 0 < e→∀ t>0,∀ᶠ x:ℝ in atTop,let R:=B (x^(L T/s))\B (x^(L T/S))
let K(J:Finset ℕ):=F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈J).card
K (P x)≤K (Ioc ⌊x⌋₊ ⌊2*x⌋₊)*((4*C+t)/((6099979/10500000:ℝ)*ℓ x))+e*M T x

def H2 : Prop :=
  let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
(let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
(∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,let P:=pf S.prodPrimes
∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→(∏ p∈P.filter (fun p:ℕ=>x≤↑p∧↑p<y),(1-S.nu p)⁻¹)≤ℓ y/ℓ x*(1+K/ℓ x))→∀ D z:ℝ,1<z→z≤D→(∀ p∈P,↑p<z)→let t:=ℓ ↑⌈D⌉₊;let s:=t/ℓ z
2≤ s→s^13≤t→ξ 1≤t→∀ b:Bool,let V:=∏ p∈P,(1-S.nu p);let E:=ξ (sqrt K)*t^(-(1/3:ℝ))
|(∑ u∈P.powerset,(if ↑(u.prod id)<D∧(∀ p∈u,let v:=u.filter (p≤·);
v.card%2=(if b then 1 else 0)→↑(v.prod id)*↑p^2<D)
then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E)))→∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
let J(x y:ℝ):=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter Pr;let P x:=J x (2*x);let Q x:=J (x^a) (x^b)
let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
let C:ℝ:=∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1;let M (T:List (ℝ×ℝ))(x:ℝ):=4*C*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
let V(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ false t/t)
∀ T,∀ s S e:ℝ,A T → 9 / 4 ≤ s → s ≤ S → S ≤ 4 → 0 < e→∃ t>0,∀ᶠ x:ℝ in atTop,let G (i:ℕ):=1+(S/s-1)*i/32
let R:=B (x^(L T/s))\B (x^(L T/S))
let K(J:Finset ℕ):=F T x fun n=>(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈k.primeFactors,b≤p)∧d*(a*b*c*k)-2∈J).card
K (Ioc ⌊x⌋₊ ⌊2*x⌋₊)*((4*C+t)/((6099979/10500000:ℝ)*ℓ x))≤(S/(6099979/10500000:ℝ)*(∑ i∈range 32,V (9999/10000*((5/2*s-1)*(S/s)/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ ((S/s)/v)/v^2))+e)*M T x
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro paid angle hRows
  specialize paid hRows
  intro A₀ U ros bv a b ha hab hb hn d J P Q L A B F M V T s S e hT hs hss hS he
  obtain ⟨t,ht,hA⟩ := angle ros a b ha hab hb hn T s S e hT hs hss hS he
  have hP := paid ros bv a b ha hab hb hn T s S e hT hs hss hS he t ht
  filter_upwards [hA,hP] with x hx hx'
  calc
    _ ≤ _ := hx'
    _ ≤ _ := add_le_add_left hx _
    _ = _ := by ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
