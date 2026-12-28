import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Reduce the arithmetic orbital bound to a Poincare Gram estimate and its finite expansion. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open scoped NNReal ENNReal
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1


private theorem cutoff_zero {x : ℝ} (hx : x ∉ Set.Icc (1/4096:ℝ) 64) (t : ℝ) :
    smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120=0 := by
  by_cases hl : x < 1/4096
  · simp only [smoothTransition.zero_of_nonpos (by linarith only [hl] : 2048*x-1≤0),zero_mul,zero_div]
  · have hu : 64 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hl,h⟩
    simp only [smoothTransition.zero_of_nonpos (by linarith only [hu] : 2-x/24≤0),mul_zero,zero_mul,zero_div]

private theorem reference_zero {x : ℝ} (hx : x ∉ Set.Icc (1/4096:ℝ) 64) :
    x*smoothTransition (x-2)*smoothTransition (3-x) /
      (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t)) = 0 := by
  by_cases hl : x < 1/4096
  · simp only [smoothTransition.zero_of_nonpos (by linarith only [hl] : x-2≤0),mul_zero,zero_mul,zero_div]
  · have hu : 64 < x := lt_of_not_ge fun h => hx ⟨le_of_not_gt hl,h⟩
    simp only [smoothTransition.zero_of_nonpos (by linarith only [hu] : 3-x≤0),mul_zero,zero_mul,zero_div]

private theorem diagonal_sum (A : ℤ) (I : ℕ) (d : ℂ) :
    (∑ i ∈ range I,∑ j ∈ range I,if A+(i:ℤ)=A+(j:ℤ) then d else 0) = (I:ℂ)*d := by
  have h (i j : ℕ) : (A+(i:ℤ)=A+(j:ℤ)) ↔ i=j := by omega
  simp_rw [h]
  calc
    _ = ∑ i ∈ range I,d := sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp [nsmul_eq_mul]

private theorem cutoff_continuous (t : ℝ) :
    Continuous (fun x : ℝ=>smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120) := by
  have h₀ : Continuous (smoothTransition : ℝ → ℝ) := (show ContDiff ℝ 1 (smoothTransition : ℝ→ℝ) from smoothTransition.contDiff).continuous
  exact (((h₀.comp (by fun_prop : Continuous fun x : ℝ => 2048*x-1)).mul
    (h₀.comp (by fun_prop : Continuous fun x : ℝ => 2-x/24))).mul
    (((continuous_id.sub continuous_const).max continuous_const).pow 5)).div_const _

private theorem reference_continuous :
    Continuous (fun x : ℝ=>x*smoothTransition (x-2)*smoothTransition (3-x) /
      (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))) := by
  have h₀ : Continuous (smoothTransition : ℝ → ℝ) := (show ContDiff ℝ 1 (smoothTransition : ℝ→ℝ) from smoothTransition.contDiff).continuous
  exact ((continuous_id.mul (h₀.comp (continuous_id.sub continuous_const))).mul
    (h₀.comp (continuous_const.sub continuous_id))).div_const _

def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let R (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(Y:ℝ)(z:ℍ):=F q (-n) (fun x=>f (Y*x)/sqrt Y) z
 let gram (q:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):=∫ z,R q n f Y z*conj (R q j g Y z) ∂μ q
 let d (f g:ℝ→ℝ):ℂ:=∫ x in Set.Ioi (0:ℝ),(f x*g x/x^2:ℝ)
 let ρ (x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let h (x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let M (Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,‖∑ i∈range I,∑ j∈range I,gram q (A+i) (A+j) Y ρ ρ‖
 ∃ C≥(0:ℝ),∀ (P L Y V Z E F:ℝ)(Q:Finset ℕ)(A B:ℤ)(I J:ℕ),
 0<P→P≤L→1≤Y→Y≤V→1≤Z→Z≤V→0≤E→0≤F→(∀ q∈Q,L≤(q:ℝ))→(Q.card:ℝ)≤2*L→
 (I:ℝ)≤2*P→(J:ℝ)≤2*P→
 (∀ i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→
 (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→
 M Z Q A I≤E→M Z Q B J≤F→∀ t s:ℝ,t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q,‖∑ i∈range I,∑ j∈range J,
 (gram q (A+i) (B+j) Y (fun x=>h x t) (fun x=>h x s)-
 (if A+(i:ℤ)=B+(j:ℤ) then d (fun x=>h x t) (fun x=>h x s) else 0))‖)
 ≤C*(1+log V)^2*(L*P+sqrt ((V/Z)*E*F))

def H2 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let k (q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
 ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
 (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
 let O (c:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):ℂ:=
 let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
 let r:=z^2+(w*x/N)^2
 (N/(x^2*sqrt (N*M))) • ((f (Y*x)/sqrt Y:ℝ)*(g (Y*(M*x/N/r))/sqrt Y:ℝ)*
 Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
 let cap (P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊

 let R (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(Y:ℝ)(z:ℍ):=F q (-n) (fun x=>f (Y*x)/sqrt Y) z
 let gram (q:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):=∫ z,R q n f Y z*conj (R q j g Y z) ∂μ q
 let d (f g:ℝ→ℝ):ℂ:=∫ x in Set.Ioi (0:ℝ),(f x*g x/x^2:ℝ)

 ∀ (q:ℕ)(j n:ℤ)(P Y:ℝ)(K:ℕ)(f g:ℝ→ℝ),0<P→0<Y→cap P Y≤K→
 ((n.natAbs:ℝ)∈Set.Icc P (2*P))→((j.natAbs:ℝ)∈Set.Icc P (2*P))→
 Continuous f→ Continuous g→(∀ x∉Set.Icc (1/4096:ℝ) 64,f x=0)→(∀ x∉Set.Icc (1/4096:ℝ) 64,g x=0)→
 gram q j n Y f g=(if j=n then d f g else 0)+∑ c∈(Icc 1 K).filter (fun c=>q∣c),O c j n Y f g

set_option maxRecDepth 3500 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hAnalytic hGram
  unfold H1 at hAnalytic
  unfold H2 at hGram
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
  intro k ρ G cap M h
  obtain ⟨C,hC,hBound⟩ := hAnalytic
  refine ⟨C,hC,?_⟩
  intro P L Y V Z E F Q A B I J K hP hPL hY hYV hZ hZV hE hF hL hQ hI hJ hIS hJS hME hMF hK t s ht hs
  have hYp := zero_lt_one.trans_le hY
  have hZp := zero_lt_one.trans_le hZ
  let act:=MulAction.toPermHom (SL(2,ℤ)) ℍ
  let Gam (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map act.rangeRestrict
  let μ (q:ℕ):=volume.restrict (⋃ i:act.range⧸Gam q,i.out⁻¹ • fdo)
  let U (q:ℕ):Subgroup (Gam q):=Subgroup.closure {g|(g:act.range)=act.rangeRestrict ModularGroup.T}
  let period (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:Gam q⧸U q,let w:ℍ:=i.out⁻¹ • z;
    (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
  let R (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(Y:ℝ)(z:ℍ):=period q (-n) (fun x=>f (Y*x)/sqrt Y) z
  let gram (q:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):=∫ z,R q n f Y z*conj (R q j g Y z) ∂μ q
  let d : ℂ := ∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
  have hρ : Continuous ρ := reference_continuous
  have hρ₀ : ∀ x ∉ Set.Icc (1/4096:ℝ) 64,ρ x=0 := fun x hx => reference_zero hx
  have hSupp (t : ℝ) : ∀ x ∉ Set.Icc (1/4096:ℝ) 64,h x t=0 := fun x hx => cutoff_zero hx t
  have hLens (a : ℤ) (N : ℕ) (ha : ∀ i ∈ range N,((a+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P)) :
      (∑ q∈Q,‖∑ i∈range N,∑ j∈range N,gram q (a+i) (a+j) Z ρ ρ‖) = M P Z Q a N := by
    unfold M
    refine sum_congr rfl (fun q hq => ?_)
    apply congrArg norm
    have hh (i j : ℕ) (hi : i∈range N) (hj : j∈range N) :=
      hGram q (a+i) (a+j) P Z (cap P Z) ρ ρ hP hZp le_rfl (ha j hj) (ha i hi) hρ hρ hρ₀ hρ₀
    dsimp only at hh
    have hd : (∫ x in Set.Ioi (0:ℝ),((ρ x*ρ x/x^2:ℝ):ℂ)) = d := by simp only [d,pow_two]
    calc
      _ = (∑ i∈range N,∑ j∈range N, ((if a+(i:ℤ)=a+(j:ℤ) then d else 0)+
           ∑ c∈(Icc 1 (cap P Z)).filter (fun c=>q∣c),G c (a+i) (a+j) Z ρ ρ)) :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
          simpa only [hd] using hh i j hi hj
      _ = _ := by simp only [sum_add_distrib, diagonal_sum, d]
  have hE' := (hLens A I hIS).le.trans hME
  have hF' := (hLens B J hJS).le.trans hMF
  have hb := hBound P L Y V Z E F Q A B I J hP hPL hY hYV hZ hZV hE hF hL hQ hI hJ hIS hJS hE' hF' t s ht hs
  refine (le_of_eq ?_).trans hb
  refine sum_congr rfl (fun q hq => congrArg norm ?_)
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  have he := hGram q (A+i) (B+j) P Y K (fun x=>h x t) (fun x=>h x s)
    hP hYp hK (hJS j hj) (hIS i hi) (cutoff_continuous t) (cutoff_continuous s) (hSupp t) (hSupp s)
  dsimp only at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he.symm)

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
