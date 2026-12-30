import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
def H1 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥0,∃ B≥1,∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=B*(K:ℝ)^(2*e);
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
  ‖∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i‖≤L*V*sqrt (∑ p∈T,‖a p‖^2)
def H2 : Prop :=
  ∃ z≥(0:ℝ),∃ A≥(0:ℝ),∀ w:ℝ→ℝ,(∀ u∈Set.Icc (1/2:ℝ) 3,|w u|≤1)→
  (∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→∀ B:ℝ,1≤B→∀ C D:ℝ,1≤C→1≤D→∀ R N J K:ℕ,
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(i j z:ℕ)(y:ℤ):ℂ:=(
  if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
  if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
  ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
  else 0));
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(b x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0));
  ‖(∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
  ((w ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1))-(∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i)‖≤(z*(B*(N:ℝ)^(1/1000000:ℝ))*(D*sqrt ((R:ℝ)*N))+A*((C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N))))*sqrt (∑ p∈T,‖a p‖^2)
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro middle errors w hw hw₁ hws
  obtain ⟨L,hL,B,hB,hm⟩ := middle w hw hws
  obtain ⟨z,hz,A,hA,he⟩ := errors
  refine ⟨L+A+1,by linarith,B,hB,z,hz,?_⟩
  intro C D hC hD R N J hR hN hJ T a hT K e F G j u h b V Z E bump φ
  let k(p:ℤ×ℕ)(s:ℤ)(i:ℕ):ℂ:=if hi:i=0 then 0 else (letI : NeZero i:=⟨hi⟩;
    (w ((i:ℝ)/C):ℂ)*((D/i) • (𝓕 (fun x:ℝ=>(bump x:ℂ))) ((D/i)*s))*
    ∑ v:ZMod i,ZMod.stdAddChar (((s:ZMod i)*(p.2:ZMod i)⁻¹)*v)*
       (if IsUnit v then ZMod.stdAddChar ((p.1:ZMod i)*v⁻¹) else 0))
  let M:ℂ:=∑ p∈T,a p*∑ s∈(Icc (-(J:ℤ)) (J:ℤ)).erase 0,∑ i∈(Icc 1 K).filter (fun i=>p.2.Coprime i),k p s i
  let U:ℂ:=∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
  ((w ((i:ℝ)/C)*(bump ((j:ℝ)/D):ℝ):ℝ):ℂ)*φ i j p.2 p.1)
  let S:=sqrt (∑ p∈T,‖a p‖^2)
  have hm' : ‖M‖≤L*V*S := hm C D hC hD R N J hR hN hJ T a hT
  have he' : ‖U-M‖≤(Z+A*E)*S := he w hw₁ hws B hB C D hC hD R N J K T a hT
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hZ : 0≤Z := by dsimp only [Z,G]; positivity
  have hV : 0≤V := by dsimp only [V,b,F]; positivity
  have hE : 0≤E := by dsimp only [E]; positivity
  change ‖U‖≤(L+A+1)*(Z+V+E)*S
  calc
    ‖U‖=‖U-M+M‖ := by rw [sub_add_cancel]
    _≤‖U-M‖+‖M‖ := norm_add_le _ _
    _≤(Z+A*E)*S+L*V*S := add_le_add he' hm'
    _=(Z+A*E+L*V)*S := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      nlinarith only [hE, hV, mul_nonneg hL hZ, mul_nonneg hA hZ,
        mul_nonneg hA hV, mul_nonneg hL hE]
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
end
