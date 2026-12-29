import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1
import Mathlib
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open ArithmeticFunction (vonMangoldt)
open Set renaming Icc → Jx
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ x a:ℝ,32≤x→1/3≤a→a≤2/5→∀ k:ℕ,x<(k:ℝ)→
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (cons p.1)));
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  ∀ L∈T 2 k,((rg L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a)⌋₊)).Nonempty→
  (([G,al]:List (ArithmeticFunction ℝ)).zipWith (fun (f:ArithmeticFunction ℝ) n=>f n) L).prod=0

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,1/3≤a→a<b→b≤2/5-1/100000000→b-a≤1/100000000→
  ∀ η:ℝ,0<η→∃ C>0,∀ᶠ x:ℝ in atTop,
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let r:ℝ:=q; q.Prime∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  ∀ j≤nl 2 (⌊2*x+2⌋₊-1),∀ y∈Jx x (2*x),let z:=x^(1/log (log x));
  let P:=((rg (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let K(k:ℕ):=∑ q∈S.filter (fun q=>nl 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0;
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Q(k:ℕ)(L:List ℕ):=(rg L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊);
  ∀ o:Fin 6,o≠0→
  let B(k:ℕ):=∑ L∈(T (2*(o.1+1)) k).filter (fun L=>(Q k L).Nonempty),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((rp (o.1+1) G++rp o.1 (ζ:ArithmeticFunction ℝ)++[al]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  |∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),B k*K k|≤C*x/(log x)^3

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1.H1 := by
  classical
  intro first higher hRows
  specialize higher hRows
  intro hprime
  try dsimp only
  intro a b ha hab hb hn η hη
  obtain ⟨C,hC,he⟩:=higher hprime a b ha hab hb hn η hη
  refine ⟨6*C,mul_pos (by norm_num) hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (32:ℝ)] with x hh hx
  intro w hw hodd hconv hrough j hj y hy
  let l:=(2-4*a)/3-1/1000000
  let S:=(Icc 0 ⌊2*x+2⌋₊).filter fun q:ℕ=>let r:ℝ:=q; q.Prime∧x<r^3∧r^5≤(2*x)^2∧2*x<r^3∧r^5≤x^2∧a<log r/log x∧log r/log x≤b
  let z:=x^(1/log (log x))
  let P:=((rg (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let K(k:ℕ):=∑ q∈S.filter (fun q=>nl 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
  ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
  w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
  else 0
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (cons p.1)))
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let Q(k:ℕ)(L:List ℕ):=(rg L.length).powerset.filter (fun I=>
  ⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤⌊(k:ℝ)^(1-a')⌋₊)
  let U(k:ℕ)(L:List ℕ):=∃ i∈rg L.length,⌊(k:ℝ)^(1-a')⌋₊<L[i]!
  let B(o:Fin 6)(k:ℕ):=∑ L∈(T (2*(o.1+1)) k).filter (fun L=>(Q k L).Nonempty),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((rp (o.1+1) G++rp o.1 (ζ:ArithmeticFunction ℝ)++[al]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod
  let J:=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P)
  have ha₀:(1/3:ℝ)≤a' := by
    dsimp only [a']
    apply le_min (by norm_num)
    have h : (1 / 3 : ℝ) ≤ min (2 / 5) (max (1 / 3) (log ((2 ^ j : ℕ) : ℝ) / log x)) :=
      le_min (by norm_num) (le_max_left _ _)
    linarith
  have hb₀:a'≤2/5:=min_le_left _ _
  have hx1:1≤x:=by linarith
  have cost0:0≤C*x/(log x)^3:=div_nonneg (mul_nonneg hC.le (by linarith)) (pow_nonneg (Real.log_nonneg hx1) _)
  have hz (k:ℕ) (hk:k∈J):B 0 k=0 := by
    have hkn:x<(k:ℝ) := (Nat.floor_lt (by linarith:0≤x)).1 (mem_Ioc.mp (mem_filter.mp hk).1).1
    apply sum_eq_zero
    intro L hL
    obtain ⟨hL,hbal⟩:=mem_filter.mp hL
    have h:=first x a' hx ha₀ hb₀ k hkn L hL hbal
    exact mul_eq_zero.mpr (Or.inr h)
  have bounds (o:Fin 6):|∑k∈J,B o k*K k|≤C*x/(log x)^3 := by
    by_cases h:o=0
    · subst o
      have zsum:(∑k∈J,B 0 k*K k)=0:=sum_eq_zero (fun k hk=>by rw [hz k hk,zero_mul])
      simpa only [zsum,abs_zero] using cost0
    · exact hh w hw hodd hconv hrough j hj y hy o h
  have exch : (∑k∈J,(∑o:Fin 6,B o k)*K k)=∑o:Fin 6,∑k∈J,B o k*K k := by
    simp only [sum_mul];rw [sum_comm]
  change |∑k∈J,(∑o:Fin 6,B o k)*K k|≤_
  rw [exch]
  calc
    _ ≤ ∑o:Fin 6,|∑k∈J,B o k*K k| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (univ:Finset (Fin 6)) (fun o=>∑k∈J,B o k*K k)
    _ ≤ ∑_o:Fin 6,C*x/(log x)^3 := sum_le_sum (fun o _=>bounds o)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1
