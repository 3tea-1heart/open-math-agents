import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
def H1 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥(0:ℝ),∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=(1:ℝ)*(K:ℝ)^(2*e);
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i;
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let c(r n j:ℕ):ℝ:=let R:ℝ:=2^r;let N:ℝ:=2^n;let P:ℝ:=2^j;
    let x:=sqrt (P*N/R)/C;let s:=D*P/C;let u:=C*(R+N)*(C+D*R);
    let h:=C^2*D*sqrt ((R+N)*R)*(1+D*R/C)^(1/6:ℝ);
    ((max 1 s)^2/(1+s^2)^2)*((1+|log x|)^2*(sqrt (8*u)+sqrt (4*(P*(R+P))^e*(u+h)))+F*sqrt (sqrt (C^3*N^5/(D^3*R))));
  ∀ r∈range (Nat.log 2 R+1),∀ n∈range (Nat.log 2 N+1),∀ j∈range (Nat.log 2 J+1),
  sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C<1/32→∀ (τ:Bool)(b:ℤ×ℕ→ℂ),
  ‖∑ z∈d R r,∑ m∈d N n,b (sg τ m,z)*∑ v∈d J j,f (sg τ m,z) (v:ℤ)‖≤
  L*c r n j*sqrt (∑ z∈d R r,∑ m∈d N n,‖b (sg τ m,z)‖^2)
def H2 : Prop :=
  ∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=(1:ℝ)*(K:ℝ)^(2*e);
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let c(r n j:ℕ):ℝ:=let R:ℝ:=2^r;let N:ℝ:=2^n;let P:ℝ:=2^j;
    let x:=sqrt (P*N/R)/C;let s:=D*P/C;let u:=C*(R+N)*(C+D*R);
    let h:=C^2*D*sqrt ((R+N)*R)*(1+D*R/C)^(1/6:ℝ);
    ((max 1 s)^2/(1+s^2)^2)*((1+|log x|)^2*(sqrt (8*u)+sqrt (4*(P*(R+P))^e*(u+h)))+F*sqrt (sqrt (C^3*N^5/(D^3*R))));
  ∀ (f:(ℤ×ℕ)→ℤ→ℂ),(∀ (z:ℕ)(m s:ℤ),f (m,z) (-s)=conj (f (-m,z) s))→∀ L:ℝ,0≤L→
  (∀ r∈range (Nat.log 2 R+1),∀ n∈range (Nat.log 2 N+1),∀ j∈range (Nat.log 2 J+1),
  sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C<1/32→∀ (τ:Bool)(b:ℤ×ℕ→ℂ),
  ‖∑ z∈d R r,∑ m∈d N n,b (sg τ m,z)*∑ v∈d J j,f (sg τ m,z) (v:ℤ)‖≤
  L*c r n j*sqrt (∑ z∈d R r,∑ m∈d N n,‖b (sg τ m,z)‖^2))→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let y(r n j:ℕ):ℂ:=∑ σ:Bool,∑ τ:Bool,∑ z∈d R r,∑ m∈d N n,
    (if (sg τ m,z)∈T then a (sg τ m,z) else 0)*∑ u∈d J j,f (sg τ m,z) (sg σ u);
  ‖∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),if 1 / 32 ≤ sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C then 0 else y r n j‖≤(4*L)*V*sqrt (∑ p∈T,‖a p‖^2)
def H3 : Prop :=
  ∀ (w:ℝ→ℝ)(C D:ℝ)(K:ℕ),
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i;
  ∀ (z:ℕ)(m s:ℤ),f (m,z) (-s)=conj (f (-m,z) s)
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hpos hbill hsym w hw hws
  obtain ⟨L,hL,hl⟩ := hpos w hw hws
  refine ⟨4*L,by positivity,?_⟩
  intro C D hC hD R N J hR hN hJ T a hT K e F j₀ u h b V bump k f d sg y
  have pos := hl C D hC hD R N J hR hN hJ
  exact hbill C D hC hD R N J hR hN hJ f (hsym w C D K) L hL pos T a hT
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
end
