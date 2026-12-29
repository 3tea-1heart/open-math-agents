import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥(0:ℝ),∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ)(g:ℂ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    g*∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
    (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  let f(p:ℤ×ℕ)(s:ℤ):ℂ:=∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i
    ((w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s)));
  ∀ r∈range (Nat.log 2 R+1),∀ n∈range (Nat.log 2 N+1),∀ j∈range (Nat.log 2 J+1),
  let q:ℝ:=2^r;let v:ℝ:=2^n;let p:ℝ:=2^j;let x:=sqrt (p*v/q)/C;let s:=D*p/C;
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let S:=d R r;let T:=d N n;let I:=d J j;let Z:=min K ⌊2*(C*x)⌋₊;
  let u:=((max 1 s)^2/(1+s^2)^2);x<1/32→∀ t:Bool,
  let g(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let E(a:ℤ×ℕ→ℂ):=sqrt (∑ z∈S,∑ m∈T,‖a (g m,z)‖^2);
  let G(h:ℕ→ℕ→ℕ→ℕ→ℂ)(a:ℤ×ℕ→ℂ):ℂ:=(D*sqrt (2*q)*x/(1+s^2)^2) •
    ∑ z∈S,∑ m∈T,a (g m,z)*∑ i∈(Icc 1 Z).filter (fun i=>z.Coprime i),
      ((i:ℝ)*sqrt z)⁻¹ • ∑ l∈I,k (g m,z) l i (h z m i l);
  let A:=C*(q+v)*(C+D*q);
  let B:=C^2*D*sqrt ((q+v)*q)*(1+D*q/C)^(1/6:ℝ);
  let U:=(1+|log x|)^2*(sqrt (8*A)+sqrt (4*(p*(q+p))^(1/1000000:ℝ)*(A+B)));
  ∃ h:ℕ→ℕ→ℕ→ℕ→ℂ,(∀ z m i l,‖h z m i l‖≤L)∧∀ a:ℤ×ℕ→ℂ,
  ‖(∑ z∈S,∑ m∈T,a (g m,z)*∑ l∈I,f (g m,z) l)+G h a‖≤L*u*U*E a
def H2 : Prop :=
  ∃ B≥(0:ℝ),∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ)(g:ℂ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    g*∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
    (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  ∀ r∈range (Nat.log 2 R+1),∀ n∈range (Nat.log 2 N+1),∀ j∈range (Nat.log 2 J+1),
  let q:ℝ:=2^r;let v:ℝ:=2^n;let p:ℝ:=2^j;let x:=sqrt (p*v/q)/C;let s:=D*p/C;
  let d(U l:ℕ):=(Icc 1 U).filter (fun m=>Nat.log 2 m=l);
  let S:=d R r;let T:=d N n;let I:=d J j;let Z:=min K ⌊2*(C*x)⌋₊;
  let u:=((max 1 s)^2/(1+s^2)^2);x<1/32→∀ t:Bool,
  let g(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ);
  let E(a:ℤ×ℕ→ℂ):=sqrt (∑ z∈S,∑ m∈T,‖a (g m,z)‖^2);
  let G(h:ℕ→ℕ→ℕ→ℕ→ℂ)(a:ℤ×ℕ→ℂ):ℂ:=(D*sqrt (2*q)*x/(1+s^2)^2) •
    ∑ z∈S,∑ m∈T,a (g m,z)*∑ i∈(Icc 1 Z).filter (fun i=>z.Coprime i),
      ((i:ℝ)*sqrt z)⁻¹ • ∑ l∈I,k (g m,z) l i (h z m i l);
  ∀ L:ℝ,0≤L→∀ h:ℕ→ℕ→ℕ→ℕ→ℂ,(∀ z m i l,‖h z m i l‖≤L)→∀ a:ℤ×ℕ→ℂ,
  ‖G h a‖≤B*L*u*((1:ℝ)*(K:ℝ)^(2*(1/1000000:ℝ))*sqrt (sqrt (C^3*v^5/(D^3*q))))*E a
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro hspec hshort w hw hws
  obtain ⟨L,hL,hspec⟩ := hspec w hw hws
  obtain ⟨B,hB,hshort⟩ := hshort
  refine ⟨L+B*L,by positivity,?_⟩
  intro C D hC hD R N J hR hN hJ K e F bump k f d sg c r hr n hn j hj hx t a
  let q:ℝ:=2^r
  let v:ℝ:=2^n
  let p:ℝ:=2^j
  let x:=sqrt (p*v/q)/C
  let s:=D*p/C
  let u:=((max 1 s)^2/(1+s^2)^2)
  let S:=d R r
  let T:=d N n
  let I:=d J j
  let Z:=min K ⌊2*(C*x)⌋₊
  let g(m:ℕ):ℤ:=if t then (m:ℤ) else -(m:ℤ)
  let E(a:ℤ×ℕ→ℂ):=sqrt (∑ z∈S,∑ m∈T,‖a (g m,z)‖^2)
  let kf(p:ℤ×ℕ)(s:ℤ)(i:ℕ)(g:ℂ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    g*∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
    (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0))
  let G(h:ℕ→ℕ→ℕ→ℕ→ℂ)(a:ℤ×ℕ→ℂ):ℂ:=(D*sqrt (2*q)*x/(1+s^2)^2) •
    ∑ z∈S,∑ m∈T,a (g m,z)*∑ i∈(Icc 1 Z).filter (fun i=>z.Coprime i),
      ((i:ℝ)*sqrt z)⁻¹ • ∑ l∈I,kf (g m,z) l i (h z m i l)
  let A:=C*(q+v)*(C+D*q)
  let A':=C^2*D*sqrt ((q+v)*q)*(1+D*q/C)^(1/6:ℝ)
  let U:=(1+|log x|)^2*(sqrt (8*A)+sqrt (4*(p*(q+p))^(1/1000000:ℝ)*(A+A')))
  let W:=sqrt (sqrt (C^3*v^5/(D^3*q)))
  let row:ℂ:=∑ z∈S,∑ m∈T,a (g m,z)*∑ l∈I,f (g m,z) l
  obtain ⟨h,hh,hm⟩ := hspec C D hC hD R N J hR hN hJ r hr n hn j hj hx t
  have main : ‖row+G h a‖≤L*u*U*E a := hm a
  have err : ‖G h a‖≤B*L*u*(F*W)*E a := hshort C D hC hD R N J hR hN hJ
    r hr n hn j hj hx t L hL h hh a
  have hu : 0≤u := by dsimp only [u]; positivity
  have hU : 0≤U := by dsimp only [U]; positivity
  have hW : 0≤F*W := by dsimp only [F,W]; positivity
  have hE : 0≤E a := sqrt_nonneg _
  have hl : L≤L+B*L := le_add_of_nonneg_right (mul_nonneg hB hL)
  have hb : B*L≤L+B*L := le_add_of_nonneg_left hL
  change ‖row‖≤(L+B*L)*(u*(U+F*W))*E a
  calc
    ‖row‖=‖(row+G h a)-G h a‖ := by rw [add_sub_cancel_right]
    _≤_ := norm_sub_le _ _
    _≤L*u*U*E a+B*L*u*(F*W)*E a := add_le_add main err
    _≤(L+B*L)*u*U*E a+(L+B*L)*u*(F*W)*E a :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hu) hU) hE)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hu) hW) hE)
    _=_ := by ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
end
