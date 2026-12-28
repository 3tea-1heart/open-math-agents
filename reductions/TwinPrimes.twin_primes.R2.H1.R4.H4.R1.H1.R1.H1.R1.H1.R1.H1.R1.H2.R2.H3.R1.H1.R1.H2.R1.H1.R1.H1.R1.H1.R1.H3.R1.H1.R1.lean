import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
def H1 : Prop :=
  ∀ w:ℝ→ℝ,ContDiff ℝ ∞ w→
  (∀ u∈Set.Icc (1/2:ℝ) 3,|w u|≤1)→(∀ u∉Set.Icc (1/2:ℝ) 3,w u=0)→
  ∃ L≥0,∀ᶠ x:ℝ in atTop,∀ C D c d r ℓ:ℝ,1≤C→1≤D→
  (c∈Set.Icc 0 2)→(d∈Set.Icc 0 2)→(r∈Set.Icc 0 2)→(ℓ∈Set.Icc 0 2)→
  C≤x^c→D≤x^d→∀ R N:ℕ,0<R→0<N→(R:ℝ)≤x^r→(N:ℝ)≤x^ℓ→
  ∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
  (∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
  let J:=⌈x^4⌉₊;
  let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(i j z:ℕ)(y:ℤ):ℂ:=(
  if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
  if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
  ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
  else 0));
  let ν:=max (max ((c+max r ℓ+max c (d+r))/2)
  ((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4));
  ‖∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
  ((w ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1)‖≤
  L*x^(ν+1/5000)*sqrt (∑ p∈T,‖a p‖^2)
def H2 : Prop :=
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
(∃ L≥0,∀ᶠ x:ℝ in atTop,∀ C D c d r ℓ:ℝ,1≤C→1≤D→
(c∈Set.Icc 0 2)→(d∈Set.Icc 0 2)→(r∈Set.Icc 0 2)→(ℓ∈Set.Icc 0 2)→
C≤x^c→D≤x^d→∀ R N:ℕ,0<R→0<N→(R:ℝ)≤x^r→(N:ℝ)≤x^ℓ→
∀ (T:Finset (ℤ×ℕ))(a:ℤ×ℕ→ℂ),
(∀ p∈T,p.1≠0∧p.1.natAbs≤N∧0<p.2∧p.2≤R)→
let J:=⌈x^4⌉₊;
let K:=⌈8388608*((J:ℝ)+N)^2*C*R⌉₊;
let F(i j z:ℕ)(y:ℤ):ℂ:=(
if hi:i=0 then 0 else (letI : NeZero i := ⟨hi⟩;
if i.Coprime z then (if IsUnit ((j:ℤ):ZMod i) then
ZMod.stdAddChar (((y*i.gcdB z:ℤ):ZMod i)*(((j:ℤ):ZMod i)⁻¹)) else 0)
else 0));
let ν:=max (max ((c+max r ℓ+max c (d+r))/2)
((2*c+d+(max r ℓ+r)/2+max 0 (d+r-c)/6)/2)) (max (d+(r+ℓ)/2) ((3*c+5*ℓ)/4));
‖∑ p∈T,a p*(∑ i∈Icc 1 K,∑ j∈Icc 0 ⌈3*D⌉₊,
((b ((i:ℝ)/C)*(b ((j:ℝ)/D):ℝ):ℝ):ℂ)*F i j p.2 p.1)‖≤
L*x^(ν+1/5000)*sqrt (∑ p∈T,‖a p‖^2))→
∃ K>0,∀ᶠ x:ℝ in atTop,
let κ:ℝ:=1/20000000;
∀ t v r s:ℝ,1/3≤t→t≤v→v≤4/9-1/4000000→0 ≤ s→
r≤(2-t)/3-κ-v+2*(κ/100)→s≤v-2*(κ/100)→
∀ (P U V:Finset ℕ),
(∀ n∈P,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n)→
(∀ j∈U,x^r/2≤(j:ℝ)∧(j:ℝ)≤x^r)→(∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s)→
∀ (w:ℝ)(β f:ℕ→ℝ),0≤w→(∀ n∈P,|β n|≤w)→(∀ j∈U,|f j|≤1)→
∀ m:ℕ,(∀ c∈Icc 1 ⌊2*x^v*x^r⌋₊,c.divisors.card ≤ m) →
let M:=x^(1-v);
let γ(g:ℕ):ℝ:=log g/log x;
let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+κ/100)⌋₊;
let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
let F(d e n k:ℕ)(h:ℤ):ℂ:=(
let D:ℝ:=d.lcm e;
if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
∀ g∈Icc 1 ⌊x^r⌋₊,let z:ℤ:=H g;
‖∑ q∈V,∑ i∈U,∑ j∈U,if i.gcd j=g then
(∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
(β n:ℂ)*conj (β k:ℂ)*(f i:ℂ)*conj (f j:ℂ)*∑ h∈Icc (-z) z,F (q*i) (q*j) n k h else 0) else 0‖≤
∑ L∈Icc 1 ⌊2*x^v⌋₊,4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*w^2*sqrt ((m:ℝ)*K*x^(-κ/2)))
def H3 : Prop :=
  ∀ (U V G:Finset ℕ)(E:ℕ→ℕ→ℕ→ℕ→ℂ)(B:ℕ→ℝ),
  (∀ i∈U,∀ j∈U,i.gcd j∈G)→
  (∀ g∈G,‖∑ q∈V,∑ i∈U,∑ j∈U,if i.gcd j=g then E q i j g else 0‖≤B g)→
  ‖∑ q∈V,∑ i∈U,∑ j∈U,E q i j (i.gcd j)‖≤∑ g∈G,B g
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  classical
  intro hspec htransfer hpartition
  let b₀ : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hs (u:ℝ) (hu:u∉Set.Icc (1/2:ℝ) 3) : b₀ u=0 := by
    by_contra hn
    have hm : u ∈ tsupport (b₀:ℝ→ℝ) := subset_closure hn
    rw [b₀.tsupport_eq] at hm
    change |u-3/2|≤1 at hm
    have h := abs_le.mp hm
    exact hu ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have h := hspec (b₀:ℝ→ℝ) b₀.contDiff
    (fun u _ => by
      rw [abs_of_nonneg (b₀.nonneg (x := u))]
      exact b₀.le_one) hs
  obtain ⟨A,hA,ha⟩ := htransfer h
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_gt_atTop (1:ℝ)] with x ha hx
  intro κ t v r s ht htv hv hs₀ hr hsep P U V hP hU hV w β f hw hβ hf m hm M γ H R c hc b F J
  have hb := ha t v r s ht htv hv hs₀ hr hsep P U V hP hU hV w β f hw hβ hf m hm c hc
  let G := Icc 1 ⌊x^r⌋₊
  let stop (g:ℕ) : Prop := 4*((2-t)/3)-2-3*κ+6*(κ/100)≤v/2+3*γ g
  let W (g:ℕ) : ℤ := if stop g then 0 else H g
  let E(q i j g:ℕ) : ℂ := ∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
    (β n:ℂ)*conj (β k:ℂ)*(f i:ℂ)*conj (f j:ℂ)*∑ h∈Icc (-(W g)) (W g),F (q*i) (q*j) n k h else 0
  let B(g:ℕ) := ∑ L∈Icc 1 ⌊2*x^v⌋₊,4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*w^2*sqrt ((m:ℝ)*A*x^(-κ/2)))
  have hG (i:ℕ) (hi:i∈U) (j:ℕ) (_:j∈U) : i.gcd j∈G := by
    have hpos := rpow_pos_of_pos (zero_lt_one.trans hx) r
    have hip : 0 < i := Nat.cast_pos.mp ((div_pos hpos (by norm_num : (0:ℝ)<2)).trans_le (hU i hi).1)
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left j hip,
      (Nat.le_of_dvd hip (Nat.gcd_dvd_left i j)).trans (Nat.le_floor (hU i hi).2)⟩
  have hB (g:ℕ) (hg:g∈G) : ‖∑ q∈V,∑ i∈U,∑ j∈U,if i.gcd j=g then E q i j g else 0‖≤B g := by
    by_cases hstop : stop g
    · have hzero (q i j:ℕ) : E q i j g=0 := by simp [E,W,hstop,F]
      simp only [hzero,ite_self,sum_const_zero,norm_zero]
      dsimp only [B]
      have hx' : 0<x := zero_lt_one.trans hx
      have hM : 0≤M := (rpow_pos_of_pos hx' _).le
      exact sum_nonneg fun L _ => by positivity
    · simpa only [E,W,if_neg hstop,B] using hb g hg
  exact hpartition U V G E B hG hB
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
end
