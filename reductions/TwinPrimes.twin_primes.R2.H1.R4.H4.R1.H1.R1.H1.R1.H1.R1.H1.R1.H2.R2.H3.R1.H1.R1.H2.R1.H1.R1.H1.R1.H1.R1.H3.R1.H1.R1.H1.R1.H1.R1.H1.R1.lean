import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥(0:ℝ),∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=(1:ℝ)*(K:ℝ)^(2*e);
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i;
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let y(r n j:ℕ):ℂ:=∑ σ:Bool,∑ τ:Bool,∑ z∈d R r,∑ m∈d N n,
    (if (sg τ m,z)∈T then a (sg τ m,z) else 0)*∑ u∈d J j,f (sg τ m,z) (sg σ u);
  ‖∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),if 1 / 32 ≤ sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C then y r n j else 0‖≤L*V*sqrt (∑ p∈T,‖a p‖^2)
def H2 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥(0:ℝ),∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=(1:ℝ)*(K:ℝ)^(2*e);
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i;
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let y(r n j:ℕ):ℂ:=∑ σ:Bool,∑ τ:Bool,∑ z∈d R r,∑ m∈d N n,
    (if (sg τ m,z)∈T then a (sg τ m,z) else 0)*∑ u∈d J j,f (sg τ m,z) (sg σ u);
  ‖∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),if 1 / 32 ≤ sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C then 0 else y r n j‖≤L*V*sqrt (∑ p∈T,‖a p‖^2)
def H3 : Prop :=
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ)(R N J:ℕ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  ∀ f:(ℤ×ℕ)→ℤ→ℂ,
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let y(r n j:ℕ):ℂ:=∑ σ:Bool,∑ τ:Bool,∑ z∈d R r,∑ m∈d N n,
    (if (sg τ m,z)∈T then a (sg τ m,z) else 0)*∑ u∈d J j,f (sg τ m,z) (sg σ u);
  (∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,f p s)=∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),y r n j
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro big small part w hw hws
  obtain ⟨L,hL,hbig⟩ := big w hw hws
  obtain ⟨M,hM,hsmall⟩ := small w hw hws
  refine ⟨L+M,add_nonneg hL hM,1,le_rfl,?_⟩
  intro C D hC hD R N J hR hN hJ T a hT K e F j u h b V bump k
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l)
  let sg(t:Bool)(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ)
  let y(r n j:ℕ):ℂ:=∑ σ:Bool,∑ τ:Bool,∑ z∈d R r,∑ m∈d N n,
    (if (sg τ m,z)∈T then a (sg τ m,z) else 0)*∑ u∈d J j,f (sg τ m,z) (sg σ u)
  let hi(r n j:ℕ):Prop:=1 / 32 ≤ sqrt ((2:ℝ)^j*(2:ℝ)^n/(2:ℝ)^r)/C
  let X:ℂ:=∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),if hi r n j then y r n j else 0
  let Z:ℂ:=∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),if hi r n j then 0 else y r n j
  let E:=sqrt (∑ p∈T,‖a p‖^2)
  have xh : ‖X‖≤L*V*E := hbig C D hC hD R N J hR hN hJ T a hT
  have zh : ‖Z‖≤M*V*E := hsmall C D hC hD R N J hR hN hJ T a hT
  have eqp : (∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,f p s)=∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),y r n j :=
    part T a R N J hT f
  have cut : (∑ r∈range (Nat.log 2 R+1),∑ n∈range (Nat.log 2 N+1),∑ j∈range (Nat.log 2 J+1),y r n j)=X+Z := by
    dsimp only [X,Z]
    simp only [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro l _
    by_cases hcut : hi r n l <;> simp [hcut]
  change ‖∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,f p s‖≤(L+M)*V*E
  rw [eqp,cut]
  calc
    _≤‖X‖+‖Z‖ := norm_add_le _ _
    _≤L*V*E+M*V*E := add_le_add xh zh
    _=_ := by ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
end
