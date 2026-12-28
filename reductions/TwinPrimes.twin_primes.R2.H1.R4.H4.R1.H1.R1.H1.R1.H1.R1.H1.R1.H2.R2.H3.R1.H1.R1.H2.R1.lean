import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1
import Mathlib
noncomputable section
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open Set renaming Icc → Jx
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1
def H1 : Prop :=
(∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  (v≤1-(2-t)/3-d)→((4*((2-t)/3)-2-3*(κ/10)+6*(κ/1000)≤v/2∨4/11≤t)∨(t<4/11∧v≤4/9-κ/2))→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K' (m*n)|≤C*x/(log x)^N

def H2 : Prop :=
(∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→ 4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→ ∀ (V U:Finset ℕ)(f g:ℕ→ℝ), (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→ (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→ (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ), (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→ (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:=A.zipWith (fun (g:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then g n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K' (m*n)|≤C*x/(log x)^N

def H3 : Prop :=
let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀ j:ℕ,
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j);
  let R:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2);
  let κ:ℝ:=1/2000000;let d:=κ/500;
  (Q.Nonempty)→∀ v:ℝ,a'-κ/1000≤v→v≤1/2→
  ∃ (t L:ℝ)(V U:Finset ℕ)(f g:ℕ→ℝ),
  1/3≤t∧t≤2/5-1/100000000∧t+19*κ/1000≤v∧0≤L∧L≤(2-t)/3-κ-v+d∧
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-(if v≤1-(2-t)/3-d then d else d/2)))∧(∀ r∈U,0<r∧(r:ℝ)≤x^L)∧
  (∀ q∈V,|f q|≤1)∧(∀ r∈U,|g r|≤1)∧
  (¬(v≤1-(2-t)/3-d)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ)))∧
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K(k:ℕ):=∑ q∈Q,∑ r∈R,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
  (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0));
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ n,K n=K' n

def H4 : Prop :=
∃ E>0,∀ᶠ x:ℝ in atTop,∀ (Q R:Finset ℕ)(g:ℕ→ℝ),
  (∀ q∈Q,q.Prime∧(q:ℝ)^5≤x^2∧2*x<(q:ℝ)^3)→(∀ q∈Q,∀ r∈R,((q*r:ℕ):ℝ)≤4*x)→(∀ r∈R,0<r∧|g r|≤1)→
  let K(k:ℕ):=∑ q∈Q,∑ r∈R,g r*((if q*r∣k+2 then (1:ℝ) else 0)-
  (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0));
  ∀ o:Fin 6,∀ a' y C:ℝ,1/3≤a'→a'≤2/5→y∈Set.Icc x (2*x)→0≤C→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  (∀ v:ℝ,a'-(1/2000000:ℝ)/1000≤v→v≤1/2→
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K (m*n)|≤C*x/(log x)^(3+12*(6+(12+8)*2+2^76-1+3):ℕ))→
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let H(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  let B(k:ℕ):=∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(H k L).Nonempty),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*(A.zipWith (fun (f:ArithmeticFunction ℝ) p=>f p) L).prod;
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤(20*5^12*C+E)*x/(log x)^3

section

private theorem signed_balanced_inner :
(  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀ j:ℕ,
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j);
  let R:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2);
  let κ:ℝ:=1/2000000;let d:=κ/500;
  (Q.Nonempty)→∀ v:ℝ,a'-κ/1000≤v→v≤1/2→
  ∃ (t L:ℝ)(V U:Finset ℕ)(f g:ℕ→ℝ),
  1/3≤t∧t≤2/5-1/100000000∧t+19*κ/1000≤v∧0≤L∧L≤(2-t)/3-κ-v+d∧
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-(if v≤1-(2-t)/3-d then d else d/2)))∧(∀ r∈U,0<r∧(r:ℝ)≤x^L)∧
  (∀ q∈V,|f q|≤1)∧(∀ r∈U,|g r|≤1)∧
  (¬(v≤1-(2-t)/3-d)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ)))∧
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K(k:ℕ):=∑ q∈Q,∑ r∈R,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
  (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0));
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ n,K n=K' n) →
(  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  (v≤1-(2-t)/3-d)→((4*((2-t)/3)-2-3*(κ/10)+6*(κ/1000)≤v/2∨4/11≤t)∨(t<4/11∧v≤4/9-κ/2))→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K' (m*n)|≤C*x/(log x)^N) →
(  ∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→ 4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→ ∀ (V U:Finset ℕ)(f g:ℕ→ℝ), (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→ (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→ (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ), (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→ (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:=A.zipWith (fun (g:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then g n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K' (m*n)|≤C*x/(log x)^N) →
  let AF:=ArithmeticFunction ℝ;
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→ ∀ η:ℝ,0<η→∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:AF)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:AF,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→ (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→ (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧ (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→ ∀ j:ℕ,
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j);
  let U:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2);
  let K(k:ℕ):=∑ q∈Q,∑ r∈U,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
    (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0));
  ∀ o:Fin 6, ∀ v:ℝ,a'-(1/2000000:ℝ)/1000≤v→v≤1/2→ ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ), (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→ (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:=A.zipWith (fun (g:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then g n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K (m*n)|≤C*x/(log x)^(3+12*(6+(12+8)*2+2^76-1+3):ℕ) := by
  intro hProfile hCovered hUpper
  dsimp only
  intro a b ha hab he hn η hη
  let N : ℕ := 3+12*(6+(12+8)*2+2^76-1+3)
  obtain ⟨C,hC,hCovered⟩ := hCovered N
  obtain ⟨E,hE,hUpper⟩ := hUpper η hη N
  refine ⟨C+E,by positivity,?_⟩
  filter_upwards [hProfile a b ha hab he hn η hη,hCovered,hUpper,
      eventually_ge_atTop (1:ℝ)] with x hProfile hCovered hUpper hx
  intro w hw ho hSplit hRich j o v hv hv' b₀ lab T hb hl hT
  let l := (2-4*a)/3-1/1000000
  let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j)
  let R:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2)
  let κ:ℝ:=1/2000000;let d:=κ/500
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let K(k:ℕ):=∑ q∈Q,∑ r∈R,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
    (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0))
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b₀
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let W₀ (H : Finset ℕ) (k : ℕ → ℝ) := ∑ m∈T,∑ n∈H,f true m*f false n*k (m*n)
  change |W₀ J K| ≤ (C+E)*x/(log x)^N
  have weaken {M : ℝ} (hM : M ≤ C+E) : M*x/(log x)^N ≤ (C+E)*x/(log x)^N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM (zero_le_one.trans hx))
      (pow_nonneg (log_nonneg hx) _)
  by_cases hQ : Q.Nonempty
  · obtain ⟨t,L,V,U,F,g,ht,ht',htv,hL,hLex,hV,hU,hF,hg,hRough,hK⟩ :=
      hProfile w hw ho hSplit hRich j hQ v hv hv'
    let D (q n : ℕ) : ℝ :=
      (if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
    let K' (k : ℕ) := ∑ q∈V,∑ r∈U,F q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) k else 0)
    have heq : K = K' := funext hK
    rw [heq]
    by_cases hWidth : v≤1-(2-t)/3-d
    · dsimp only [d,κ] at hWidth
      have hMargin : (4*((2-t)/3)-2-3*(κ/10)+6*(κ/1000)≤v/2∨4/11≤t)∨(t<4/11∧v≤4/9-κ/2) := by
        by_cases hs : (4*((2-t)/3)-2-3*(κ/10)+6*(κ/1000)≤v/2∨4/11≤t)
        · exact Or.inl hs
        · obtain ⟨hs',ht''⟩ := not_or.mp hs
          exact Or.inr ⟨lt_of_not_ge ht'',by dsimp only [κ] at hs' ⊢; linarith only [hs',ht]⟩
      have hp := hCovered t v L ht ht' htv hL hLex hv' hWidth hMargin V U F g
        (by simpa only [if_pos hWidth] using hV) hU hF hg o b₀ lab T hb hl hT
      exact hp.trans (weaken (by linarith only [hE]))
    · dsimp only [d,κ] at hWidth
      have hLow : 4/9-κ/2≤v := by
        have hn := lt_of_not_ge hWidth
        dsimp only [d,κ] at hn ⊢
        linarith only [hn,ht]
      have hV' : ∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2) := by simpa only [d,κ,if_neg hWidth] using hV
      have hp := hUpper t v L ht ht' htv hL hLex hv' hLow hWidth V U F g
        hV' hU hF hg (hRough hWidth) o b₀ lab T hb hl hT
      exact hp.trans (weaken (by linarith only [hC]))
  · have hem := not_nonempty_iff_eq_empty.mp hQ
    have hzero (k : ℕ) : K k = 0 := by simp only [K,hem,sum_empty]
    simp only [W₀,hzero,mul_zero,sum_const_zero,abs_zero]
    exact div_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hx)) (pow_nonneg (log_nonneg hx) _)


private theorem unsigned_inputs_to_signed_order (hReturn : H4) :
(let AF:=ArithmeticFunction ℝ;
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→ ∀ η:ℝ,0<η→∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:AF)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:AF,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→ (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→ (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧ (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→ ∀ j:ℕ,
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j);
  let U:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2);
  let K(k:ℕ):=∑ q∈Q,∑ r∈U,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
    (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0));
  ∀ o:Fin 6, ∀ v:ℝ,a'-(1/2000000:ℝ)/1000≤v→v≤1/2→ ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ), (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→ (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:=A.zipWith (fun (g:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then g n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J,f true m*f false n*K (m*n)|≤C*x/(log x)^(3+12*(6+(12+8)*2+2^76-1+3):ℕ)) →
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∀ o:Fin 6,∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀ j:ℕ,∀ y∈Set.Icc x (2*x),let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Q(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  let U(k:ℕ)(L:List ℕ):=∃ i∈range L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!;
  let B(k:ℕ):=∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(Q k L).Nonempty),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3 := by
  intro hBox c a b ha hab he hn η hη o
  obtain ⟨C,hC,hBox⟩ := hBox a b ha hab he hn η hη
  obtain ⟨E,hE,hReturn⟩ := hReturn
  refine ⟨20*5^12*C+E, by positivity,?_⟩
  filter_upwards [hBox,hReturn,eventually_gt_atTop (1:ℝ)] with x hBox hReturn hx
  dsimp only
  intro w hw ho hSplit hRich j y hy
  let l := (2-4*a)/3-1/1000000
  let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)
  let Q:=S.filter (fun q=>Nat.log 2 (q-1)=j)
  let R:=(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let K(k:ℕ):=∑ q∈Q,∑ r∈R,w r*((if q*r∣k+2 then (1:ℝ) else 0)-
    (if k.Coprime (q*r) then ((q*r).totient:ℝ)⁻¹ else 0))
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let H(k:ℕ)(L:List ℕ):=(range L.length).powerset.filter (fun I=>
    ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊)
  let B(k:ℕ):=∑ L∈(T (2*(o.val+1)) k).filter (fun L=>(H k L).Nonempty),
    (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*(A.zipWith (fun (f:ArithmeticFunction ℝ) p=>f p) L).prod
  have hs (q : ℕ) (hq : q ∈ Q) :
      q.Prime ∧ (q:ℝ)^5≤x^2 ∧ 2*x<(q:ℝ)^3 ∧ log (q:ℝ)/log x≤b := by
    have h := (mem_filter.mp (mem_filter.mp hq).1).2
    exact ⟨h.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2⟩
  have hmod (q : ℕ) (hq : q ∈ Q) (r : ℕ) (hr : r ∈ R) :
      ((q*r:ℕ):ℝ) ≤ 4*x := by
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (hs q hq).1.pos
    have hqB : (q:ℝ) ≤ x^b := by
      rw [Real.rpow_def_of_pos hx₀,← exp_log hq₀]
      exact exp_le_exp.mpr (by
        rw [mul_comm]
        exact (div_le_iff₀ (log_pos hx)).mp (hs q hq).2.2.2)
    have hl : 0 ≤ x^l := rpow_nonneg hx₀.le _
    have hrB : (r:ℝ) ≤ x^l :=
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hr).1).2).trans (Nat.floor_le hl)
    rw [Nat.cast_mul]
    calc
      _ ≤ x^b*x^l := mul_le_mul hqB hrB (Nat.cast_nonneg _) (rpow_nonneg hx₀.le _)
      _ = x^(b+l) := (rpow_add hx₀ _ _).symm
      _ ≤ x^1 := rpow_le_rpow_of_exponent_le hx.le (by dsimp only [l]; linarith)
      _ ≤ _ := by rw [rpow_one]; linarith
  have hr (r : ℕ) (hr : r ∈ R) : 0<r ∧ |w r|≤1 :=
    ⟨(mem_Icc.mp (mem_filter.mp hr).1).1, hw.1 r⟩
  have hA₁ : (1:ℝ)/3≤a' := by
    dsimp only [a']
    have h0 : (1:ℝ)/3 ≤ min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x)) :=
      le_min (by norm_num) (le_max_left _ _)
    exact le_min (by norm_num) (by linarith)
  have hA₂ : a'≤(2:ℝ)/5 := min_le_left _ _
  have hRect := hBox w hw ho hSplit hRich j o
  have hh := hReturn Q R (fun r => w r)
    (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1,(hs q hq).2.2.1⟩)
    hmod hr o a' y C hA₁ hA₂ hy hC.le hRect
  let M := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P)
  change |∑ k∈M,B k*K k| ≤ _ at hh
  have hGate (k : ℕ) (hk : k ∈ M) (q : ℕ) (hq : q ∈ Q) : q^5≤k^2 ∧ k<q^3 := by
    have hx₀ : 0 ≤ x := zero_le_one.trans hx.le
    have hxk : x < (k:ℝ) :=
      (Nat.floor_lt (a := x) (n := k) hx₀).mp
        (mem_Ioc.mp (mem_filter.mp hk).1).1
    have hky : (k:ℝ) ≤ y :=
      (Nat.le_floor_iff (hx₀.trans hy.1)).mp (mem_Ioc.mp (mem_filter.mp hk).1).2
    have hg₁ := (hs q hq).2.1.trans (pow_le_pow_left₀ hx₀ hxk.le 2)
    have hg₂ := (hky.trans hy.2).trans_lt (hs q hq).2.2.1
    exact ⟨by exact_mod_cast hg₁,by exact_mod_cast hg₂⟩
  let K'(k:ℕ) := ∑ q∈Q,if q^5≤k^2∧k<q^3 then
    ∑ d∈R,w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
    else 0
  change |∑ k∈M,B k*K' k| ≤ _
  have hSum : (∑ k∈M,B k*K' k) = ∑ k∈M,B k*K k := by
    refine sum_congr rfl fun k hk => congrArg (fun t : ℝ => B k*t) ?_
    unfold K' K
    exact sum_congr rfl fun q hq => if_pos (hGate k hk q hq)
  rwa [hSum]

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro covered upper profile rectangles hRows
  specialize upper hRows
  try dsimp only
  classical
  intro hprime a b ha hab hb hn η hη
  have inner := signed_balanced_inner profile (covered hprime) (upper hprime)
  have fixed := unsigned_inputs_to_signed_order rectangles inner
  choose C hp he using fun o:Fin 6=>fixed a b ha hab hb hn η hη o
  let M:=∑o:Fin 6,C o
  have hle (o:Fin 6):C o≤M := single_le_sum (fun i _=>(hp i).le) (mem_univ o)
  refine ⟨M,(hp 0).trans_le (hle 0),?_⟩
  filter_upwards [(eventually_all_finset (univ:Finset (Fin 6))).2 (fun o _=>he o),eventually_ge_atTop (2:ℝ)] with x hh hx
  intro w hw hodd hconv hrough j _ y hy o _
  have est:=hh o (mem_univ o) w hw hodd hconv hrough j y hy
  exact est.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hle o) (by linarith : 0≤x))
    (pow_nonneg (Real.log_nonneg (by linarith : 1≤x)) 3))
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1
end
