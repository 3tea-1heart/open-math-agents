import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
theorem eventually_bfi_log_fifth_le_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (1+log x)^5 ≤ 32*x^η := by
  have h := (isLittleO_log_rpow_rpow_atTop 5 hη).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [h,tendsto_log_atTop.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℝ)] with x hx hlog hx₁
  have h' : (log x)^5 ≤ x^η := by
    simpa only [Real.norm_eq_abs,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,rpow_natCast,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hlog) _),abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx₁) _),one_mul] using hx
  calc
    _ ≤ (2*log x)^5 := pow_le_pow_left₀ (by positivity) (by linarith only [hlog]) 5
    _ = 32*(log x)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by norm_num)

def H1 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→
  (∀ u∈Set.Icc (1/2:ℝ) 3,|w u|≤1)→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥0,∃ B≥1,∃ z≥0,∀ C D:ℝ,1≤C→1≤D→∀ R N J:ℕ,0<R→0<N→0<J→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=B*(K:ℝ)^(2*e);let G:=B*(N:ℝ)^e;
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let Z:=z*G*(D*sqrt ((R:ℝ)*N));
  let E:=(C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N));
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(i j z:ℕ)(y:ℤ):ℂ:=(
  if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
  if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
  ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
  else 0));
  ‖∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
  ((w ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1)‖≤L*(Z+V+E)*sqrt (∑ p∈T,‖a p‖^2)
def H2 : Prop :=
  ∀ z:ℝ,0≤z→∃ A>0,∀ x C D B c d r ℓ:ℝ,2≤x→1≤C→1≤D→1≤B→
  c∈Set.Icc 0 2→d∈Set.Icc 0 2 → r∈Set.Icc 0 2→ℓ∈Set.Icc 0 2→
  C≤x^c→D≤x^d→∀ R N:ℕ,0<R→0<N→(R:ℝ)≤x^r→(N:ℝ)≤x^ℓ→
  let J:=⌈x^4⌉₊;
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let e:ℝ:=1/1000000;
  let F:=B*(K:ℝ)^(2*e);let G:=B*(N:ℝ)^e;
  let j:=Nat.log 2 ⌈C⌉₊+1;
  let u:=C*((R:ℝ)+N)*(C+D*R);
  let h:=C^2*D*sqrt (((R:ℝ)+N)*R)*(1+D*R/C)^(1/6:ℝ);
  let b:=(1+log (C*(1+(J:ℝ)*N+R)))^2*(sqrt (8*u)+sqrt (4*((J:ℝ)*((R:ℝ)+J))^e*(u+h)))+F*sqrt (sqrt (C^3*(N:ℝ)^5));
  let V:=((Nat.log 2 R+1:ℕ):ℝ)*((Nat.log 2 N+1:ℕ):ℝ)*((j:ℝ)+4/3)*b;
  let Z:=z*G*(D*sqrt ((R:ℝ)*N));
  let E:=(C^2/(1+(D/(3*C))*(J:ℝ))^8)*sqrt (2*((R:ℝ)*N));
  let ν:=max (max ((c+max r ℓ+max c (d+r))/2)
  ((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4));
  Z+V+E≤A*B*(1+log x)^5*x^(ν+80*e)
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  classical
  intro scale budget w hw hw₁ hws
  let ε:ℝ:=1/1000000
  let η:ℝ:=1/10000
  obtain ⟨L,hL,B,hB,z,hz,hOff⟩ := scale w hw hw₁ hws
  obtain ⟨A,hA,hCosts⟩ := budget z hz
  refine ⟨32*L*A*B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_bfi_log_fifth_le_rpow (show 0<η by norm_num [η])]
    with x hx hLog C D c d r ℓ hC hD hc hd hr hℓ hCx hDx R N hR hN hRx hNx T a hT J K b F ν'
  have hx₁ : 1≤x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hJ : 0<J := by
    have h : 0<(J:ℝ) := (pow_pos hx₀ 4).trans_le (Nat.le_ceil _)
    exact_mod_cast h
  have h := hOff C D hC hD R N J hR hN hJ T a hT
  have hcst := hCosts x C D B c d r ℓ hx hC hD hB hc hd hr hℓ hCx hDx R N hR hN hRx hNx
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcst hL) (sqrt_nonneg _) |>.trans ?_)
  let ν : ℝ := max (max ((c+max r ℓ+max c (d+r))/2) ((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4))
  let S := sqrt (∑ p ∈ T,‖a p‖^2)
  change L*(A*B*(1+log x)^5*x^(ν+80*ε))*S ≤ _
  calc
    _ ≤ L*(A*B*(32*x^η)*x^(ν+80*ε))*S := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by positivity)) (by positivity)) hL) (sqrt_nonneg _)
    _ = (32*L*A*B)*x^(η+(ν+80*ε))*S := by
      rw [rpow_add hx₀ η (ν+80*ε)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx₁ (by norm_num [ε,η] <;> linarith)) (by positivity)) (sqrt_nonneg _)
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
end
