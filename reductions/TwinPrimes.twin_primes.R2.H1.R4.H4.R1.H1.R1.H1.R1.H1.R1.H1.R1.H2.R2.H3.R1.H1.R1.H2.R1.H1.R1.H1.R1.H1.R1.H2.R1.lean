import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
private theorem second_margin_cutoff {x t v r s γ ε : ℝ} (hx : 1<x)
    (hr : r≤(2-t)/3-ε-v+2*(ε/100)) (hs : s≤t+193*ε/100+2*γ)
    (hWidth : 1-(2-t)/3+γ-2*(ε/100)<v) :
    ⌊x^(v+2*r+s-γ-1+ε/100)⌋₊=0 := by
  apply Nat.floor_eq_zero.mpr
  have hp : v+2*r+s-γ-1+ε/100<0 := by linarith only [hr,hs,hWidth]
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hx hp




def H1 : Prop :=
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ t v r s:ℝ,1/3≤t→t≤v→v≤1/2→0≤r→0 ≤ s→(r≤(2-t)/3-ε-v+2*(ε/100))→
  (s≤v-2*(ε/100))→v+r+s≤1-2*(ε/100)→
  (v≤1-(2-t)/3-2*(ε/100)∨s≤t+193*ε/100)→
  ∀ (V U T B:Finset ℕ)(f g a β:ℕ→ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  (∀ i∈U,x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r∧i.Coprime 2)→
  (∀ i∈U,|g i|≤1)→
  let M:=x^(1-v);
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧|β n|≤w)→
  let γ(g:ℕ):ℝ:=log g/log x;
  let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+ε/100)⌋₊;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e;
  if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
  fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
  let J(i j:ℕ):ℤ:=(H (i.gcd j):ℤ);
  let m:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let Z:=∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β n*β k*z₀ (q*i) (q*j) n k;
  (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n)))^2≤
  ((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(C*w^2*x^(1+v-s)/(log x)^A+Z+(∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈B,∑ k∈B,if n≠k∧R (q*i) (q*j) n k then
  (β n:ℂ)*conj (β k:ℂ)*(g i:ℂ)*conj (g j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0).re)

def H2 : Prop :=
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ t v r s:ℝ,1/3≤t→t≤v→v≤1/2→0≤r→0 ≤ s → r≤(2-t)/3-ε-v+2*(ε/100)→
  s≤v-2*(ε/100)→v+r+s≤1-2*(ε/100)→
  ∀ (V U B:Finset ℕ)(g β:ℕ→ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s)→
  (∀ i∈U,x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r)→
  (∀ i∈U,|g i|≤1)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧|β n|≤w)→
  let M:=x^(1-v);
  let γ(g:ℕ):ℝ:=log g/log x;
  let H(g:ℕ):ℕ:=⌊x^(v+2*r+s-γ g-1+ε/100)⌋₊;
  let R(d e n k:ℕ):Prop:=n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k;
  ∀ c:ℕ→ℕ→ℕ→ℕ→ℤ,(∀ d e n k,R d e n k→Int.ModEq d (c d e n k*n) (-2)∧Int.ModEq e (c d e n k*k) (-2))→
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e;
  if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
  fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
  let S(j:ℕ):Prop:=v≤1-(2-t)/3+γ j-2*(ε/100)∧4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2+3*γ j;
  let J(i j:ℕ):ℤ:=if S (i.gcd j) then (H (i.gcd j):ℤ) else 0;
  ‖∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈B,∑ k∈B,if n≠k∧R (q*i) (q*j) n k then
  (β n:ℂ)*conj (β k:ℂ)*(g i:ℂ)*conj (g j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0‖≤
  C*w^2*x^(1+v-s)/(log x)^A

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2]
  intro hAll hGood ε hε A
  obtain ⟨C,hC,hFull⟩ := hAll ε hε A
  obtain ⟨G,hG,hSmall⟩ := hGood ε hε A
  refine ⟨C+G,add_pos hC hG,?_⟩
  filter_upwards [hFull,hSmall,eventually_gt_atTop (1:ℝ)] with x hFull hSmall hx
  intro t v r s ht htv hv hr hs hInner hSep hTotal hWidth V U T B f g a β w hw hV hU hg hT hB c hc
  let M : ℝ := x ^ (1 - v)
  let γ (j : ℕ) : ℝ := log j / log x
  let H (j : ℕ) : ℕ := ⌊x ^ (v + 2*r + s - γ j - 1 + ε/100)⌋₊
  let R (d e n k : ℕ) : Prop := n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k
  let b : ContDiffBump (3/2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let F (d e n k : ℕ) (h : ℤ) : ℂ :=
    let D : ℝ := d.lcm e
    if h = 0 then 0 else (M/D : ℝ) • (𝓕 (fun u : ℝ => (b u : ℂ))) (M/D*h) *
      fourier h ((((c d e n k : ℤ) : ℝ) / D) : UnitAddCircle)
  let J (i j : ℕ) : ℤ :=
    if 4*((2-t)/3) - 2 - 3*ε + 6*(ε/100) ≤ v/2 + 3*γ (i.gcd j) then 0 else H (i.gcd j)
  let m := ((𝓕 (fun u : ℝ => (b u : ℂ))) (0 : ℝ)).re
  let z₀ (d e n k : ℕ) : ℝ := if n.Coprime d ∧ k.Coprime e then
    (M*m/(d.lcm e : ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0) - 1/((d.gcd e).totient : ℝ))
    else 0
  let D (q n : ℕ) : ℝ :=
    (if q ∣ n+2 then 1 else 0) - (if n.Coprime q then (q.totient : ℝ)⁻¹ else 0)
  let Z := ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, g i * g j * ∑ n ∈ B, ∑ k ∈ B, β n * β k * z₀ (q*i) (q*j) n k
  have hall := hFull t v r s ht htv hv hr hs hInner hSep hTotal hWidth V U T B f g a β w hw hV hU hg hT hB c hc
  have hsmall := hSmall t v r s ht htv hv hr hs hInner hSep hTotal V U B g β w hw
    (fun q hq => ⟨(hV q hq).1,(hV q hq).2.1⟩)
    (fun i hi => ⟨(hU i hi).1,(hU i hi).2.1⟩) hg hB c hc
  let S(j:ℕ):Prop:=v≤1-(2-t)/3+γ j-2*(ε/100)∧4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2+3*γ j
  let Jall(i j:ℕ):ℤ:=H (i.gcd j)
  let Jgood(i j:ℕ):ℤ:=if S (i.gcd j) then H (i.gcd j) else 0
  let Jbad(i j:ℕ):ℤ:=if S (i.gcd j) then 0 else H (i.gcd j)
  let E(J₀:ℕ→ℕ→ℤ):ℂ:=∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈B,∑ k∈B,
    if n≠k∧R (q*i) (q*j) n k then
      (β n:ℂ)*conj (β k:ℂ)*(g i:ℂ)*conj (g j:ℂ)*
        ∑ h∈Icc (-J₀ i j) (J₀ i j),F (q*i) (q*j) n k h
    else 0
  have hGcd (j:ℕ) : 0≤γ j := by
    cases j with
    | zero => simp [γ]
    | succ j =>
        exact div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_pos j)) (log_pos hx).le
  have hCut : Jbad = J := by
    funext i j
    let d:=i.gcd j
    have hγ := hGcd d
    dsimp only [Jbad,J]
    by_cases h₁ : v≤1-(2-t)/3+γ d-2*(ε/100)
    · change (if S d then (0:ℤ) else H d) =
        if 4*((2-t)/3)-2-3*ε+6*(ε/100)≤ v/2+3*γ d then (0 : ℤ) else (H d : ℤ)
      simp only [S,h₁,true_and]
    · rcases hWidth with hL | hR
      · exact False.elim (h₁ (by linarith only [hL,hγ]))
      · have hz : H d=0 := second_margin_cutoff hx hInner
          (show s≤t+193*ε/100+2*γ d by linarith only [hR,hγ]) (lt_of_not_ge h₁)
        change (if S d then (0:ℤ) else H d) =
          if 4*((2-t)/3)-2-3*ε+6*(ε/100)≤ v/2+3*γ d then (0 : ℤ) else (H d : ℤ)
        simp only [hz, Nat.cast_zero, ite_self]
  have hzero : ∀ d e n k, F d e n k 0=0 := by
    intro d e n k
    simp [F]
  have hSplit : E Jall = E Jgood + E Jbad := by
    dsimp only [E]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun k _ => ?_
    by_cases h : S (i.gcd j) <;> by_cases hd : n≠k∧R (q*i) (q*j) n k <;>
      simp [Jall,Jgood,Jbad,h,hd,hzero]
  rw [hCut] at hSplit
  let nrm:=(∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2)
  let value:=(∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n)))^2
  change value ≤ nrm*(C*w^2*x^(1+v-s)/(log x)^A+Z+(E Jall).re) at hall
  change ‖E Jgood‖ ≤ G*w^2*x^(1+v-s)/(log x)^A at hsmall
  change value ≤ nrm*((C+G)*w^2*x^(1+v-s)/(log x)^A+Z+(E J).re)
  have hnrm : 0≤nrm := by dsimp [nrm]; positivity
  refine hall.trans (mul_le_mul_of_nonneg_left ?_ hnrm)
  rw [hSplit, Complex.add_re]
  have hg' := (Complex.re_le_norm (E Jgood)).trans hsmall
  calc
    _ ≤ C*w^2*x^(1+v-s)/(log x)^A+Z+(G*w^2*x^(1+v-s)/(log x)^A+(E J).re) :=
      add_le_add (le_refl _) (add_le_add hg' (le_refl _))
    _ = _ := by ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
end
