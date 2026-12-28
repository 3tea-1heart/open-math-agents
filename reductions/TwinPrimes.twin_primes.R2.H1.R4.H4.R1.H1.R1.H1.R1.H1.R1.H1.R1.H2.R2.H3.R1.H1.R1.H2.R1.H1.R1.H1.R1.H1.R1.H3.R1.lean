import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
def H1 : Prop :=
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
  let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F(d e n k:ℕ)(h:ℤ):ℂ:=(
  let D:ℝ:=d.lcm e;
  if h=0 then 0 else (M/D:ℝ) • (𝓕 (fun u:ℝ=>(b u:ℂ))) (M/D*h)*
  fourier h ((((c d e n k:ℤ):ℝ)/D):UnitAddCircle));
  let J(i j:ℕ):ℤ:=
  if 4*((2-t)/3)-2-3*κ+6*(κ/100)≤v/2+3*γ (i.gcd j) then 0 else H (i.gcd j);
  ‖∑ q∈V,∑ i∈U,∑ j∈U,∑ n∈P,∑ k∈P,if n≠k∧R (q*i) (q*j) n k then
  (β n:ℂ)*conj (β k:ℂ)*(f i:ℂ)*conj (f j:ℂ)*∑ h∈Icc (-J i j) (J i j),F (q*i) (q*j) n k h else 0‖≤
  ∑ g∈Icc 1 ⌊x^r⌋₊,∑ L∈Icc 1 ⌊2*x^v⌋₊,
  4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*w^2*sqrt ((m:ℝ)*K*x^(-κ/2)))
def H2 : Prop :=
  ∀ κ A B:ℝ,0<κ→0<A→0<B→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ v r s:ℝ,1<x→v≤1 → r≤1→∀ W:ℝ,∀ m:ℕ,(m:ℝ)≤B*x^(κ/100)→
  let M:=x^(1-v);
  (∑ g∈Icc 1 ⌊x^r⌋₊,∑ L∈Icc 1 ⌊2*x^v⌋₊,
  4*((24*M*(x^v)^2/(x^s*((g:ℝ)*sqrt g)*L))*W^2*sqrt ((m:ℝ)*A*x^(-κ/2))))≤
  C*W^2*x^(1+v-s-κ/100)
def H3 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ B : ℝ, 0 < B ∧ ∀ x v r : ℝ, 1 < x → v+r ≤ 1 →
  ∃ m : ℕ, (m:ℝ) ≤ B*x^(κ/100) ∧ (∀ c ∈ Icc 1 ⌊2*x^v*x^r⌋₊, c.divisors.card ≤ m)
theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro htr hprice hdiv N
  let k:ℝ:=1/20000000
  have hk : 0<k := by norm_num [k]
  obtain ⟨A,hA,ha⟩ := htr
  obtain ⟨B,hB,hd⟩ := hdiv k hk
  obtain ⟨C,hC,hp⟩ := hprice k A B hk hA hB
  have hs := (isLittleO_log_rpow_rpow_atTop (N:ℝ) (show 0<k/100 by positivity)).bound (show (0:ℝ)<1 by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [ha,hp,hs,eventually_gt_atTop (1:ℝ)] with x ha hp hs hx
  try dsimp only
  intro t v r s ht htv hv hs₀ hr hsep P U V hP hU hV w β f hw hβ hf c hc
  have hr' : v+r≤1 := by dsimp [k] at hk; linarith only [hr,ht,hk]
  obtain ⟨m,hm,hD⟩ := hd x v r hx hr'
  have hcell := ha t v r s ht htv hv hs₀ hr hsep P U V hP hU hV w β f hw hβ hf m hD c hc
  have hcost := hp v r s hx (by linarith only [hv]) (by linarith only [hr',ht,htv]) w m hm
  have hx₀ := zero_lt_one.trans hx
  have hlog := log_pos hx
  have hpow : (log x)^N ≤ x^(k/100) := by
    simpa only [one_mul,Real.norm_eq_abs,rpow_natCast,abs_of_nonneg (pow_nonneg hlog.le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] using hs
  refine (Complex.re_le_norm _).trans (hcell.trans (hcost.trans ?_))
  rw [rpow_sub hx₀ (1+v-s),← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
end
