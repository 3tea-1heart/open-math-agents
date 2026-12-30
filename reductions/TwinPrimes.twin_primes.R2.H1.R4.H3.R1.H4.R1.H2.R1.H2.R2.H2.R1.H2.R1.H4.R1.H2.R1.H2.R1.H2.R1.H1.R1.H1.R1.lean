import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  (let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ;let U:ℕ → Bool → ℝ → ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1));let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s;(∀ b s,1 ≤ s → 0 ≤ G b s) ∧ ∃ C>0,∀ S:BoundingSieve, let P : Finset ℕ := pf S.prodPrimes;∀ K:ℝ,2 ≤ K → (∀ x y:ℝ,2 ≤ x → x ≤ y → (∏p∈P.filter (fun p:ℕ=>x ≤ ↑p ∧ ↑p<y),(1-S.nu p)⁻¹) ≤ ℓ y/ℓ x*(1+K/ℓ x)) → ∀ D z:ℝ,1<z → z ≤ D → (∀ p ∈ P, (p : ℝ) < z) → let t:=ℓ ↑⌈D⌉₊;let s:=t/ℓ z;2 ≤ s → s^13 ≤ t → ξ 1 ≤ t → ∀ b:Bool, let V:=∏p∈P,(1-S.nu p);let E:=ξ (sqrt K)*t^(-(1/3:ℝ));|(∑u∈P.powerset, (if ↑(u.prod id)<D ∧ (∀ p∈u,let v:=u.filter (p ≤ ·); v.card%2=(if b then 1 else 0) → ↑(v.prod id)*(p:ℝ)^2<D) then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V| ≤ V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E))) → (∃ M K:ℝ,0<K ∧ ∀ n:ℕ,2 ≤ n → let P:=(Ioc 0 n).filter Pr;|(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)| ≤ K/ℓ n ∧ ∃ E:ℝ,|E| ≤ K/ℓ n ∧ (∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n) → let C:ℝ:=(∏' p:ℕ,if Pr p ∧ 2<p then (1:ℝ)-1/(↑p-1)^2 else 1);let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p ∧ 2<p ∧ ↑p<z;let θ:ℝ:=6099979/10500000;let D:=ℕ×ℕ×ℕ×ℕ×ℕ;let A(W:ArithmeticFunction ℝ)(q:ℝ):=(∀ n,|W n| ≤ 1) ∧ ∀ n,W n≠0 → ↑n ≤ q;∀ t>(0:ℝ),∀ b>(0:ℝ),∃ e>(0:ℝ),e<1/8 ∧ e<b ∧ ∀ᶠ x:ℝ in atTop,let Q:=x^θ;let P:=B (x^(θ/3));let E:=ξ (8*(e⁻¹)^3);∃ T:Finset (List ℕ),∃ w:List ℕ → ArithmeticFunction ℝ,↑T.card<E ∧ (∀ u∈T,let W:=w u;A W Q ∧ ∀ L M:ℝ,1 ≤ L → 1 ≤ M → L*M=Q → ∃ g h:ArithmeticFunction ℝ,A g L ∧ A h M ∧ W=g*h ∧ (M ≤ L → ∀ n,h n≠0 → ∀ p∈pf n,(Q^((1+e+e^9)⁻¹))^(e^2) ≤ ↑p)) ∧ ∀ I:Finset D,∀ n:D → ℕ,(∀ i∈I,2 ≤ n i) → ∀ Y H:ℝ,1<Y → 0 ≤ H → (∀ a∈I,(∀ p∈pf (n a),Y ≤ ↑p) ∧ ↑(pf (n a)).card ≤ H) → (∑i∈I,if O (n i-2) (P.prod id) then (1:ℝ) else 0) ≤ I.card*((4*C+t)/(θ*ℓ x))+(∑u∈T,∑d∈dv (P.prod id),w u d*((∑i∈I,if n i≡2 [MOD d] then (1:ℝ) else 0)-((I.filter fun a=>O (n a) d).card:ℝ)/↑(φ d)))+E*(I.card*(H*((1+ℓ ↑⌊Q⌋₊)^2/(Y-1))))


def H2 : Prop :=
  ∃M K:ℝ,0<K∧∀n:ℕ,2≤n→let P:=(Ioc 0 n).filter Pr;|(∑p∈P,(1:ℝ)/p)-(ℓ (ℓ n)+M)|≤K/ℓ n∧∃E:ℝ,|E|≤K/ℓ n∧(∏p∈P,(1-(1:ℝ)/p))=ξ (-γ)*ξ E/ℓ n


def H3 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),(∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,|({p:ℕ|Pr p∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(pc ⌊x⌋₊:ℝ)/φ q|)≤c*x/(ℓ x)^A)→∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→
  let d:=4/7-1/50000-b;let θ:ℝ:=6099979/10500000
  let Q(x:ℝ):=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Pr
  let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
  let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
  let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  ∀ T,A T → ∀ s S e δ:ℝ,9/4 ≤ s → s ≤ S → S ≤ 4 → 0<e → e<1/8 → 0<δ → ∀ᶠ x:ℝ in atTop,
  let R:=B (x^(L T/s))\B (x^(L T/S));let Z:=Ioc ⌊x⌋₊ ⌊2*x⌋₊
  let V(n:ℕ):=(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈pf k,b≤p)∧d*(a*b*c*k)-2∈Z)
  let N:ℕ×ℕ×ℕ×ℕ×ℕ→ℕ:=fun ⟨d,a,b,c,k⟩=>d*(a*b*c*k)
  let A(W:ArithmeticFunction ℝ)(Q:ℝ):=(∀n,|W n|≤1)∧∀n,W n≠0→↑n≤Q
  let D:=x^θ
  ∀W,A W D→(∀Q R:ℝ,1≤Q→1≤R→R≤Q→Q*R=D→∃f g:ArithmeticFunction ℝ,A f Q∧A g R∧W=f*g∧
  (∀n,g n≠0→∀p∈pf n,(D^((1+e+e^9)⁻¹))^(e^2)≤↑p))→
  |F T x fun n=>∑q∈((B (x^(θ/3))).prod id).divisors,W q*((∑i∈V n,if N i≡2 [MOD q] then (1:ℝ) else 0)-↑((V n).filter fun a=>O (N a) q).card/φ q)|≤δ*x/(ℓ x)^2


def H4 : Prop :=
  ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
  let J(x y:ℝ):=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter Pr;let P x:=J x (2*x);let Q x:=J (x^a) (x^b)
  let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
  let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀ p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀ S p R,T=S++(p::R)→2*p.2≤L S
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
  let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑ q∈Q x,T.foldr (fun p g n=>∑ r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
  ∀ T,A T → ∀ s S E t:ℝ,9/4 ≤ s → s ≤ S → S ≤ 4 → 0 ≤ E → 0<t → ∃ u : ℝ, 0 < u ∧ ∀ᶠ x:ℝ in atTop,
  let θ:ℝ:=6099979/10500000;let R:=B (x^(L T/s))\B (x^(L T/S));let Z:=Ioc ⌊x⌋₊ ⌊2*x⌋₊
  let D:=ℕ×ℕ×ℕ×ℕ×ℕ;let N:D→ℕ:=fun ⟨n,a,b,c,k⟩=>n*(a*b*c*k)
  let V(n:ℕ)(H:Finset ℕ):=(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter fun ⟨v,a,b,c,k⟩=>a<b∧b<c∧(∀p∈pf k,b≤p)∧v*(a*b*c*k)-2∈H)
  ∀ c:ℝ,∀ I:Finset (List ℕ),∀ G:List ℕ→Finset D→ℝ,
  (∀ J:Finset D,(∀ i∈J,2≤N i∧(∀p∈pf (N i),x^u≤(p:ℝ))∧↑(pf (N i)).card≤(2/u:ℝ))→
  (∑i∈J,if O (N i-2) ((B (x^(θ/3))).prod id) then (1:ℝ) else 0)≤J.card*c+(∑ i∈I,G i J)+E*(J.card*((2/u)*((1+ℓ ↑⌊x^θ⌋₊)^2/(x^u-1)))))→
  F T x (fun n=>(V n (P x)).card)≤F T x (fun n=>(V n Z).card)*(c+t/(θ*ℓ x))+(∑i∈I,F T x (fun n=>G i (V n Z)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro cover mertens signed geometry hRows
  specialize signed hRows
  intro A₀ U rr bv a b ha hab hb hn d J P Q L A B F C T s S e hT hs hsS hS he t ht
  let θ:ℝ:=6099979/10500000
  obtain ⟨ε,hε,hε8,_,hcover⟩:=cover rr mertens (t/2) (half_pos ht) 1 zero_lt_one
  let E:ℝ:=exp (8*(ε⁻¹)^3)
  have hE:0<E:=exp_pos _
  obtain ⟨u,hu,hgeo⟩:=geometry a b ha hab hb hn T hT s S E (t/2) hs hsS hS hE.le (half_pos ht)
  have hpaid:=signed bv a b ha hab hb hn T hT s S ε (e/E) hs hsS hS hε hε8 (div_pos he hE)
  have hPow : Tendsto (fun x : ℝ => x ^ u) atTop atTop := tendsto_rpow_atTop hu
  filter_upwards [hcover, hpaid, hgeo, eventually_gt_atTop (1 : ℝ),
    hPow.eventually_gt_atTop 1] with x hCov hPay hGeo hx hY
  let Z:=Ioc ⌊x⌋₊ ⌊2*x⌋₊
  let R:=B (x^(L T/s))\B (x^(L T/S))
  let D:=ℕ×ℕ×ℕ×ℕ×ℕ
  let N:D→ℕ:=fun ⟨m,a,b,c,k⟩=>m*(a*b*c*k)
  let V(n:ℕ)(J:Finset ℕ):Finset D:=(({n}×ˢ(R×ˢ(R×ˢ(R×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter
    fun ⟨d,a,b,c,k⟩=>a<b∧b<c∧(∀p∈pf k,b≤p)∧d*(a*b*c*k)-2∈J)
  let P₀:=B (x^(θ/3))
  let c:ℝ:=(4*C+t/2)/(θ*ℓ x)
  obtain ⟨tags,W,hcard,hW,hrows⟩:=hCov
  let G(i:List ℕ)(I:Finset D):ℝ:=∑ q∈(P₀.prod id).divisors,W i q*
    ((∑ v∈I,if N v≡2 [MOD q] then (1:ℝ) else 0)-((I.filter fun v=>O (N v) q).card:ℝ)/φ q)
  have hp (i:List ℕ)(hi:i∈tags) :
      |F T x (fun n=>G i (V n Z))|≤(e/E)*x/(ℓ x)^2 := by
    obtain ⟨hnorm,hfac⟩:=hW i hi
    apply hPay (W i) hnorm
    intro l r hl hr hrl hmul
    obtain ⟨f,g,hf,hg,hw,hrough⟩:=hfac l r hl hr hmul
    exact ⟨f,g,hf,hg,hw,hrough hrl⟩
  have hpoint (I:Finset D)
      (hI:∀ j∈I,2≤N j ∧ (∀p∈pf (N j),x^u≤(p:ℝ)) ∧ ↑(pf (N j)).card≤(2/u:ℝ)) :
      (∑ j∈I,if O (N j-2) (P₀.prod id) then (1:ℝ) else 0)≤
        I.card*c+(∑ i∈tags,G i I)+E*(I.card*((2/u)*((1+ℓ ↑⌊x^θ⌋₊)^2/(x^u-1)))) := by
    exact hrows I N (fun j hj=>(hI j hj).1) (x^u) (2/u) hY (div_nonneg (by norm_num) hu.le)
      (fun j hj=>(hI j hj).2)
  have hsieve:=hGeo c tags G hpoint
  have hcoef:c+(t/2)/(θ*ℓ x)=(4*C+t)/(θ*ℓ x):=by dsimp only [c]; ring
  change F T x (fun n=>(V n (P x)).card)≤F T x (fun n=>(V n Z).card)*(c+(t/2)/(θ*ℓ x))+
    ∑ i∈tags,F T x (fun n=>G i (V n Z)) at hsieve
  rw [hcoef] at hsieve
  have hsum : (∑ i∈tags,F T x (fun n=>G i (V n Z)))≤e*(x/(ℓ x)^2) :=calc
    _ ≤ ∑ _∈tags,(e/E)*x/(ℓ x)^2 :=
      sum_le_sum (fun i hi=>(le_abs_self _).trans (hp i hi))
    _ = (tags.card:ℝ)*((e/E)*x/(ℓ x)^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ E*((e/E)*x/(ℓ x)^2) := mul_le_mul_of_nonneg_right hcard.le
      (div_nonneg (mul_nonneg (div_nonneg he.le hE.le) (zero_lt_one.trans hx).le) (sq_nonneg _))
    _ = e*(x/(ℓ x)^2) := by field_simp [hE.ne',(log_pos hx).ne'] <;> ring
  exact hsieve.trans (add_le_add_right hsum _)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
