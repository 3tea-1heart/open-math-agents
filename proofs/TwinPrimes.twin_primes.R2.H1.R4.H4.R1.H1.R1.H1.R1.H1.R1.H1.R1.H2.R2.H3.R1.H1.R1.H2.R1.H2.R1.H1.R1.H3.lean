import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace TailSharedZero
noncomputable section

open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
private def Interval185: Prop:=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)

namespace bF93

private def ZeroMode: Prop:=
  ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A

end bF93

namespace bF1.LargeSieve
end bF1.LargeSieve
namespace bF1.Mertens
end bF1.Mertens
namespace bF0.LargeSieve
end bF0.LargeSieve
namespace bF0.bF6
end bF0.bF6
namespace bF0.bF39
end bF0.bF39
namespace bF0.bF40
end bF0.bF40
namespace H1LowTail
end H1LowTail
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.bF1.LargeSieve.bF3
end MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.bF96
end TwinH2.bF96
namespace TwinH2.bF23
end TwinH2.bF23
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.bF25
end TwinH2.bF25

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k:ℕ): ArithmeticFunction ℕ:= ArithmeticFunction.zeta^ k

@[simp] theorem bF471 (k:ℕ): fouvryTau k 0=0:=
  ArithmeticFunction.map_zero

theorem bF58 (k:ℕ): (fouvryTau k).IsMultiplicative:=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem bF476 (k:ℕ): fouvryTau k 1=1:=
  (bF58 k).map_one

theorem bF94 {n:ℕ} (hn: n≠0): fouvryTau 1 n=1:= by
  simp [fouvryTau,ArithmeticFunction.zeta_apply,hn]

theorem bF195 (k n:ℕ):
    fouvryTau (k+1) n= ∑ d∈ n.divisors,fouvryTau k d:= by
  exact ArithmeticFunction.coe_mul_zeta_apply (f:= fouvryTau k)

theorem bF117 (n:ℕ): fouvryTau 2 n= n.divisors.card:= by
  rw [show 2=1+1 from rfl,bF195]
  trans ∑ _d∈ n.divisors,1
  · exact sum_congr rfl (fun d hd => bF94 (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem bF231 {p:ℕ} (hp: p.Prime) (k a:ℕ):
    fouvryTau k (p^ a)= k.multichoose a:= by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau,hp.ne_one]
  | succ k ih =>
    rw [bF195,Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose,Nat.multichoose_eq]
    rw [show k+1+ a - 1= a+ k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem bF319 (k a:ℕ):
    k.multichoose (a+1)*(a+1)= k.multichoose a*(k+ a):= by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k+1+(a+1) - 1= k+ a+1 by omega,
      show k+1+ a - 1= k+ a by omega,
      show k+1+ a= k+ a+1 by omega]
    exact (Nat.add_one_mul_choose_eq (k+ a) a).symm.trans (Nat.mul_comm _ _)

private theorem bF445 (k l a:ℕ):
    k.multichoose a* l.multichoose a≤(k* l).multichoose a:= by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep:= bF319 (k+1) a
      have hstep':= bF319 (l+1) a
      have hstep'':= bF319 ((k+1)*(l+1)) a
      have hratio: (k+1+ a)*(l+1+ a)≤
          ((k+1)*(l+1)+ a)*(a+1):= by
        nlinarith [Nat.zero_le (a* k* l)]
      apply le_of_mul_le_mul_right (a:=(a+1)^2) _ (by positivity)
      calc
        (k+1).multichoose (a+1)*(l+1).multichoose (a+1)*(a+1)^2=
            ((k+1).multichoose a*(l+1).multichoose a)*
              ((k+1+ a)*(l+1+ a)):= by
              calc
                _=((k+1).multichoose (a+1)*(a+1))*
                    ((l+1).multichoose (a+1)*(a+1)):= by ring
                _= _:= by rw [hstep,hstep']; ring
        _≤((k+1)*(l+1)).multichoose a*
            (((k+1)*(l+1)+ a)*(a+1)):= Nat.mul_le_mul ih hratio
        _=((k+1)*(l+1)).multichoose (a+1)*(a+1)^2:= by
              rw [← mul_assoc, ← hstep'']
              ring
        _≤ _:= le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem bF460 (k l n:ℕ):
    fouvryTau k n* fouvryTau l n≤ fouvryTau (k* l) n:= by
  obtain rfl | hn:= eq_or_ne n 0
  · simp
  rw [(bF58 k).multiplicative_factorization _ hn,
    (bF58 l).multiplicative_factorization _ hn,
    (bF58 (k* l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod,Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [bF231 (Nat.prime_of_mem_primeFactors hp)]
  exact bF445 _ _ _

/- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
/- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem bF106 (n:ℕ):
    n≤ n.totient* fouvryTau 2 n:= by
  obtain rfl | hn:= eq_or_ne n 0
  · simp
  calc
    n= ∑ d∈ n.divisors,d.totient:=(Nat.sum_totient n).symm
    _≤ ∑ _d∈ n.divisors,n.totient:= by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _= n.totient* fouvryTau 2 n:= by simp [bF117,Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem bF374 (k n:ℕ):
    (fouvryTau k n:ℝ)/ n.totient≤(fouvryTau (2* k) n:ℝ)/ n:= by
  obtain rfl | hn:= eq_or_ne n 0
  · simp
  have hnpos: (0:ℝ)< n:= by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos: (0:ℝ)< n.totient:= by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound: (n:ℝ)≤(n.totient:ℝ)* fouvryTau 2 n:= by
    exact_mod_cast bF106 n
  have hprod: (fouvryTau 2 n:ℝ)* fouvryTau k n≤ fouvryTau (2* k) n:= by
    exact_mod_cast bF460 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n:ℝ)* n≤
        (fouvryTau k n:ℝ)*(n.totient*(fouvryTau 2 n:ℝ)):=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _=((fouvryTau 2 n:ℝ)* fouvryTau k n)* n.totient:= by ring
    _≤ _:= mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def bF191 (N:ℕ):ℝ:=
  ∑ d∈ Ioc 0 N,(d:ℝ)⁻¹

private theorem bF307 (N:ℕ): 0≤ bF191 N:=
  Finset.sum_nonneg (fun _ _ => by positivity)

private noncomputable def bF157 (k:ℕ): ArithmeticFunction ℝ where
  toFun n:=(fouvryTau k n:ℝ)/ n
  map_zero':= by simp

private theorem bF448 (k:ℕ):
    bF157 (k+1)= bF157 k* bF157 1:= by
  ext n
  change (fouvryTau (k+1) n:ℝ)/ n= _
  rw [show fouvryTau (k+1)= fouvryTau k* fouvryTau 1 by
    change ArithmeticFunction.zeta^(k+1)=
      ArithmeticFunction.zeta^ k* ArithmeticFunction.zeta^1
    rw [pow_one,pow_succ]]
  rw [ArithmeticFunction.mul_apply,Nat.cast_sum,sum_div,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq: (n:ℝ)=(d.1:ℝ)* d.2:= by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1* fouvryTau 1 d.2:ℕ):ℝ)/ n=
    ((fouvryTau k d.1:ℝ)/ d.1)*((fouvryTau 1 d.2:ℝ)/ d.2)
  rw [heq,Nat.cast_mul,div_mul_div_comm]

private theorem bF428 (k N:ℕ):
    (∑ n∈ Ioc 0 N,bF157 k n)≤ bF191 N^ k:= by
  induction k with
  | zero =>
    simp only [bF157,fouvryTau,pow_zero,ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [bF448,ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _≤ ∑ d∈ Ioc 0 N ×ˢ Ioc 0 N,bF157 k d.1* bF157 1 d.2:=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0≤((fouvryTau k d.1:ℝ)/ d.1)*
              ((fouvryTau 1 d.2:ℝ)/ d.2)
            positivity)
      _=(∑ d∈ Ioc 0 N,bF157 k d)* bF191 N:= by
        rw [sum_product,bF191,sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _*((fouvryTau 1 e:ℝ)/ e)= _*(e:ℝ)⁻¹
        rw [bF94 (mem_Ioc.mp he).1.ne',Nat.cast_one,one_div]
      _≤ bF191 N^(k+1):= by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (bF307 _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem bF365 (k:ℕ) {x:ℝ} (hx: 1≤ x):
    (∑ n∈ Ioc 0 ⌊x⌋₊,(fouvryTau k n:ℝ)/ n)≤(1+ Real.log x)^ k:= by
  have heq: bF191 ⌊x⌋₊=(harmonic ⌊x⌋₊:ℝ):= by
    have hI: Ioc 0 ⌊x⌋₊= Icc 1 ⌊x⌋₊:= by
      ext; simp only [mem_Ioc,mem_Icc]; omega
    simp [bF191,harmonic_eq_sum_Icc,hI]
  exact (bF428 k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (bF307 _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem bF235 (k:ℕ) {x:ℝ} (hx: 1≤ x):
    (∑ n∈ Ioc 0 ⌊x⌋₊,(fouvryTau k n:ℝ)/ n.totient)≤
      (1+ Real.log x)^(2* k):= by
  calc
    _≤ ∑ n∈ Ioc 0 ⌊x⌋₊,(fouvryTau (2* k) n:ℝ)/ n:=
      sum_le_sum (fun n _ => bF374 k n)
    _≤ _:= bF365 _ hx
end MathlibNt.bF1.LargeSieve.bF3
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.bF1.LargeSieve.bF3
private def dyadicBump: ContDiffBump (3/2:ℝ) where
  rIn:=1/2
  rOut:=1
  rIn_pos:= by norm_num
  rIn_lt_rOut:= by norm_num
private def bF69 (x:ℝ):ℝ:= dyadicBump x
theorem bF132: ContDiff ℝ ∞ bF69:=
  dyadicBump.contDiff
theorem bF91: HasCompactSupport bF69:=
  dyadicBump.hasCompactSupport
private def bF26: 𝓢(ℝ,ℂ):=
  (bF91.comp_left
    (g:= Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp bF132)
theorem bF85 (x:ℝ):
    bF26 x=(bF69 x:ℂ):= rfl
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
private def coprimeMass (N: Finset ℕ) (β:ℕ→ ℝ) (q:ℕ):ℝ:=
  ∑ n∈ N,if n.Coprime q then β n else 0
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.bF1.LargeSieve.bF3
private def bF4:ℝ:=((𝓕 bF26) 0).re
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.LargeSieve
theorem bF410 {q: Nat} [NeZero q] (x: ZMod q):
    star (ZMod.stdAddChar x)= ZMod.stdAddChar (-x):= by
  have hq: 0< ringChar (ZMod q):= by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def,AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ:= ZMod.stdAddChar) x)
theorem bF392 {q: Nat} [NeZero q] (x y: ZMod q):
    (∑ a: ZMod q,
        star (ZMod.stdAddChar (x* a))* ZMod.stdAddChar (y* a))=
      if x= y then (q: Complex) else 0:= by
  have rearrange (a: ZMod q): -(x* a)+ y* a= a*(y - x):= by
    ring
  simp_rw [bF410, ← AddChar.map_add_eq_mul,rearrange]
  simpa [sub_eq_zero,eq_comm] using
    (AddChar.sum_mulShift (R:= ZMod q) (R':= Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
private def bF124 {q: Nat} [NeZero q] (f: ZMod q -> Complex)
    (a: ZMod q): Complex:=
  ∑ x,f x* ZMod.stdAddChar (x* a)
theorem bF458 {q: Nat} [NeZero q] (f: ZMod q -> Complex):
    (∑ a: ZMod q,star (bF124 f a)* bF124 f a)=
      (q: Complex)* ∑ x,star (f x)* f x:= by
  classical
  unfold bF124
  simp_rw [star_sum,star_mul,Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,x]
    rw [Finset.sum_comm]
  have rearrange (a x y: ZMod q):
      star (ZMod.stdAddChar (x* a))* star (f x)*
          (f y* ZMod.stdAddChar (y* a))=
        (star (f x)* f y)*
          (star (ZMod.stdAddChar (x* a))* ZMod.stdAddChar (y* a)):= by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [bF392]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end bF0.LargeSieve
end
end

section
namespace bF1.Mertens
open Finset Real
private def primesUpTo (x:ℕ): Finset ℕ:=
  (range (x+1)).filter Nat.Prime
@[simp]
theorem bF196 {p x:ℕ}: p∈ primesUpTo x↔ p.Prime∧ p≤ x:= by
  simp [primesUpTo,and_comm]
end bF1.Mertens
end

section
namespace bF1.LargeSieve
open scoped BigOperators
noncomputable section
theorem bF416 {ι: Type*} (s: Finset ι) (x y: ι→ ℂ):
    ‖∑ i∈ s,x i* star (y i)‖ ≤
      Real.sqrt (∑ i∈ s, ‖x i‖ ^2)* Real.sqrt (∑ i∈ s, ‖y i‖ ^2):= by
  calc
    ‖∑ i∈ s,x i* star (y i)‖ ≤ ∑ i∈ s, ‖x i* star (y i)‖ :=
      norm_sum_le s _
    _= ∑ i∈ s, ‖x i‖ * ‖y i‖ := by simp only [norm_mul,norm_star]
    _≤ Real.sqrt (∑ i∈ s, ‖x i‖ ^2)* Real.sqrt (∑ i∈ s, ‖y i‖ ^2):=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)
theorem bF145 {ι κ: Type*}
    (s: Finset ι) (t: Finset κ) (A: ι→ κ→ ℂ) {C:ℝ} (hC: 0≤ C)
    (hPrimal: ∀ a: κ→ ℂ,
      ∑ i∈ s, ‖∑ j∈ t,A i j* a j‖ ^2≤ C* ∑ j∈ t, ‖a j‖ ^2):
    ∀ b: ι→ ℂ,
      ∑ j∈ t, ‖∑ i∈ s,star (A i j)* b i‖ ^2≤ C* ∑ i∈ s, ‖b i‖ ^2:= by
  intro b
  let bStar: κ→ ℂ:= fun j => ∑ i∈ s,star (A i j)* b i
  let AAb: ι→ ℂ:= fun i => ∑ j∈ t,A i j* bStar j
  have hsquare: (∑ j∈ t, ‖bStar j‖ ^2)=
      ‖∑ i∈ s,b i* star (AAb i)‖ := by
    have hnonneg: 0≤(∑ j∈ t, ‖bStar j‖ ^2:ℝ):=
      Finset.sum_nonneg (fun j hj => sq_nonneg _)
    symm
    calc
      ‖∑ i∈ s,b i* star (AAb i)‖
          = ‖∑ i∈ s, ∑ j∈ t,b i* star (A i j)* star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            calc
              b i* star (∑ j∈ t,A i j* bStar j)
                  = b i*(∑ j∈ t,star (A i j)* star (bStar j)):= by
                    congr 1
                    exact (map_sum (starRingEnd ℂ) (fun j => A i j* bStar j) t).trans
                      (Finset.sum_congr rfl (fun j hj =>
                        map_mul (starRingEnd ℂ) (A i j) (bStar j)))
              _= ∑ j∈ t,b i*(star (A i j)* star (bStar j)):= by
                    rw [Finset.mul_sum]
              _= ∑ j∈ t,b i* star (A i j)* star (bStar j):= by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← mul_assoc]
      _= ‖∑ j∈ t, ∑ i∈ s,b i* star (A i j)* star (bStar j)‖ := by
            congr 1
            rw [Finset.sum_comm]
      _= ‖∑ j∈ t,(∑ i∈ s,b i* star (A i j))* star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _= ‖∑ j∈ t,(∑ i∈ s,star (A i j)* b i)* star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [mul_comm]
      _= ‖∑ j∈ t,bStar j* star (bStar j)‖ := rfl
      _= ‖((∑ j∈ t, ‖bStar j‖ ^2:ℝ):ℂ)‖ := by
            congr 1
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j hj
            exact (Complex.mul_conj (bStar j)).trans (by rw [Complex.normSq_eq_norm_sq])
      _= ∑ j∈ t, ‖bStar j‖ ^2:= by
            rw [Complex.norm_real,Real.norm_of_nonneg hnonneg]
  have hcs: ‖∑ i∈ s,b i* star (AAb i)‖ ≤
      Real.sqrt (∑ i∈ s, ‖b i‖ ^2)* Real.sqrt (∑ i∈ s, ‖AAb i‖ ^2):= by
    exact bF416 s b AAb
  have hnorm: (∑ i∈ s, ‖AAb i‖ ^2)≤ C* ∑ j∈ t, ‖bStar j‖ ^2:= by
    simpa [AAb] using hPrimal bStar
  have hchain: (∑ j∈ t, ‖bStar j‖ ^2)≤
      Real.sqrt (∑ i∈ s, ‖b i‖ ^2)* Real.sqrt (C* ∑ j∈ t, ‖bStar j‖ ^2):= by
    calc
      (∑ j∈ t, ‖bStar j‖ ^2)= ‖∑ i∈ s,b i* star (AAb i)‖ := hsquare
      _≤
          Real.sqrt (∑ i∈ s, ‖b i‖ ^2)* Real.sqrt (∑ i∈ s, ‖AAb i‖ ^2):= hcs
      _≤ Real.sqrt (∑ i∈ s, ‖b i‖ ^2)* Real.sqrt (C* ∑ j∈ t, ‖bStar j‖ ^2):= by
            apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt hnorm
  by_cases hD0: (∑ j∈ t, ‖bStar j‖ ^2)=0
  · rw [hD0]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  · have hDpos: 0<(∑ j∈ t, ‖bStar j‖ ^2):=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j hj => sq_nonneg _)) (Ne.symm hD0)
    have hS: 0≤ ∑ i∈ s, ‖b i‖ ^2:= Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hCD: 0≤ C* ∑ j∈ t, ‖bStar j‖ ^2:=
      mul_nonneg hC (Finset.sum_nonneg (fun j hj => sq_nonneg _))
    have hsq2:= pow_le_pow_left₀ hDpos.le hchain 2
    rw [mul_pow,Real.sq_sqrt hS,Real.sq_sqrt hCD] at hsq2
    nlinarith
theorem bF455 {ι κ: Type*}
    (s: Finset ι) (t: Finset κ) (A: ι→ κ→ ℂ) {C:ℝ} (hC: 0≤ C):
    (∀ a: κ→ ℂ, ∑ i∈ s, ‖∑ j∈ t,A i j* a j‖ ^2≤ C* ∑ j∈ t, ‖a j‖ ^2)↔
      (∀ b: ι→ ℂ, ∑ j∈ t, ‖∑ i∈ s,star (A i j)* b i‖ ^2≤ C* ∑ i∈ s, ‖b i‖ ^2):= by
  constructor
  · exact bF145 s t A hC
  · intro hDual a
    have hPrim:= bF145 (s:= t) (t:= s)
      (A:= fun j i => star (A i j)) hC hDual
    simpa [star_star] using hPrim a
end
end bF1.LargeSieve
end

section
namespace bF1.LargeSieve
open scoped BigOperators
noncomputable section
theorem fract_nonneg (x:ℝ): 0≤ Int.fract x:=
  Int.fract_nonneg x
theorem fract_lt_one (x:ℝ): Int.fract x<1:=
  Int.fract_lt_one x
private noncomputable def distToInt (x:ℝ):ℝ:= min (Int.fract x) (1 - Int.fract x)
theorem bF386 (x:ℝ): distToInt x≤1/2:= by
  dsimp [distToInt]
  by_cases h: Int.fract x≤1/2
  · exact le_trans (min_le_left _ _) h
  · have h': 1 - Int.fract x≤1/2:= by linarith
    exact le_trans (min_le_right _ _) h'
private noncomputable def charReal (x:ℝ):ℂ:=
  Complex.exp ((2* Real.pi*(x:ℂ))* Complex.I)
private lemma bF359 (x:ℝ): ‖charReal x‖ =1:= by
  dsimp [charReal]
  simpa using Complex.norm_exp_ofReal_mul_I (2* Real.pi* x)
theorem bF400 (n:ℕ) (x:ℝ): charReal (n* x)=(charReal x)^ n:= by
  dsimp [charReal]
  rw [show (2* Real.pi*((n* x:ℝ):ℂ))* Complex.I=
      n • ((2* Real.pi*(x:ℂ))* Complex.I) by
        rw [nsmul_eq_mul]
        norm_num [Complex.ofReal_mul]
        ring]
  rw [Complex.exp_nsmul]
theorem bF430 (a b:ℝ): charReal (a+ b)= charReal a* charReal b:= by
  dsimp [charReal]
  rw [show (2* Real.pi*((a+ b:ℝ):ℂ))* Complex.I=
      (2* Real.pi*(a:ℂ))* Complex.I+(2* Real.pi*(b:ℂ))* Complex.I by
        rw [Complex.ofReal_add]
        ring]
  rw [Complex.exp_add]
theorem bF462 (c:ℂ):
    (2* Real.pi* c)* Complex.I= c*(2* Real.pi* Complex.I):= by
  ring
theorem bF193 (x:ℝ): charReal x= charReal (Int.fract x):= by
  have hx: x= Int.fract x+(⌊x⌋ :ℝ):=(Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [bF430]
  have he: charReal ((⌊x⌋ :ℝ))=1:= by
    dsimp [charReal]
    rw [show (2* Real.pi*(⌊x⌋ :ℂ))* Complex.I=
        (⌊x⌋ :ℂ)*(2* Real.pi* Complex.I) by
          exact bF462 (⌊x⌋ :ℂ)]
    rw [Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
  rw [he,mul_one]
theorem bF357 (N:ℕ) {x:ℝ} (hz: charReal x≠1):
    (∑ n∈ Finset.range N,charReal (n* x))=(charReal (N* x) - 1)/(charReal x - 1):= by
  rw [Finset.sum_congr rfl (fun n hn => bF400 n x)]
  rw [bF400 N x]
  exact geom_sum_eq hz N
theorem bF356 (N:ℕ) (x:ℝ):
    ‖∑ n∈ Finset.range N,charReal (n* x)‖ ≤ N:= by
  calc
    ‖∑ n∈ Finset.range N,charReal (n* x)‖ ≤ ∑ n∈ Finset.range N, ‖charReal (n* x)‖ :=
      norm_sum_le _ _
    _= N:= by simp only [bF359,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
theorem bF303 (x:ℝ):
    ‖charReal x - 1‖ =2* |Real.sin (Real.pi* x)| := by
  have h1: charReal x=(Complex.exp (Real.pi*(x:ℂ)* Complex.I))^2:= by
    dsimp [charReal]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have h2: (1:ℂ)= Complex.exp (Real.pi*(x:ℂ)* Complex.I)*
      Complex.exp (-(Real.pi*(x:ℂ)* Complex.I)):= by
    rw [← Complex.exp_add]
    simp
  have hsq: charReal x - 1= Complex.exp (Real.pi*(x:ℂ)* Complex.I)*
      (Complex.exp (Real.pi*(x:ℂ)* Complex.I) -
        Complex.exp (-(Real.pi*(x:ℂ)* Complex.I))):= by
    rw [h1,h2]
    ring
  have hsub: Complex.exp (Real.pi*(x:ℂ)* Complex.I) -
      Complex.exp (-(Real.pi*(x:ℂ)* Complex.I))=
      2* Complex.I* Complex.sin (Real.pi*(x:ℂ)):= by
    rw [Complex.exp_mul_I]
    rw [show -(Real.pi*(x:ℂ)* Complex.I)= -(Real.pi*(x:ℂ))* Complex.I by ring]
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  calc
    ‖charReal x - 1‖ = ‖Complex.exp (Real.pi*(x:ℂ)* Complex.I)*
        (Complex.exp (Real.pi*(x:ℂ)* Complex.I) -
          Complex.exp (-(Real.pi*(x:ℂ)* Complex.I)))‖ := by rw [hsq]
    _= ‖Complex.exp (Real.pi*(x:ℂ)* Complex.I)‖ *
          ‖Complex.exp (Real.pi*(x:ℂ)* Complex.I) -
            Complex.exp (-(Real.pi*(x:ℂ)* Complex.I))‖ := by rw [norm_mul]
    _=1* ‖2* Complex.I* Complex.sin (Real.pi*(x:ℂ))‖ := by
          rw [hsub]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (Real.pi* x)
    _=2* |Real.sin (Real.pi* x)| := by
          have hsin: Complex.sin (Real.pi*(x:ℂ))=(Real.sin (Real.pi* x):ℂ):= by
            have harg: Real.pi*(x:ℂ)=((Real.pi* x:ℝ):ℂ):= by
              rw [Complex.ofReal_mul]
            rw [harg, ← Complex.ofReal_sin]
          rw [norm_mul,norm_mul,Complex.norm_I,hsin,Complex.norm_real]
          norm_num
theorem bF346 (t:ℝ) (ht0: 0≤ t) (ht1: t≤1):
    2* min t (1 - t)≤ |Real.sin (Real.pi* t)| := by
  have hsmall (u:ℝ) (hu0: 0≤ u) (hu1: u≤1/2):
      2* u≤ Real.sin (Real.pi* u):= by
    have hangle0: 0≤ Real.pi* u:= mul_nonneg Real.pi_pos.le hu0
    have hangle1: Real.pi* u≤ Real.pi/2:= by nlinarith [Real.pi_pos]
    have hsin:= Real.mul_le_sin hangle0 hangle1
    field_simp [Real.pi_ne_zero] at hsin ⊢
    exact hsin
  by_cases ht: t≤1/2
  · rw [min_eq_left (by linarith: t≤1 - t)]
    exact (hsmall t ht0 ht).trans (le_abs_self _)
  · rw [min_eq_right (by linarith: 1 - t≤ t)]
    have hreflect: Real.sin (Real.pi* t)= Real.sin (Real.pi*(1 - t)):= by
      rw [show Real.pi* t= Real.pi - Real.pi*(1 - t) by ring,Real.sin_pi_sub]
    rw [hreflect]
    exact (hsmall (1 - t) (sub_nonneg.mpr ht1) (by linarith)).trans (le_abs_self _)
theorem bF330 {x:ℝ} (hx: ¬ ∃ k:ℤ,(k:ℝ)= x):
    charReal x≠1:= by
  have hx': Int.fract x≠0:= Int.fract_ne_zero_iff.mpr hx
  have hpos: 0< ‖charReal x - 1‖ := by
    rw [bF193,bF303]
    have ht0: 0< Int.fract x:= lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx')
    have hs: 0< Real.sin (Real.pi* Int.fract x):=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (by nlinarith [fract_lt_one x,Real.pi_pos])
    have hsinabs: 0< |Real.sin (Real.pi* Int.fract x)| := abs_pos.mpr (ne_of_gt hs)
    nlinarith [hsinabs]
  intro h
  have hzero: ‖charReal x - 1‖ =0:= by simp [h]
  exact (ne_of_gt hpos) hzero
theorem bF408 (N:ℕ) {x:ℝ} (hx: ¬ ∃ k:ℤ,(k:ℝ)= x):
    ‖∑ n∈ Finset.range N,charReal (n* x)‖ ≤1/(2* distToInt x):= by
  have hz: charReal x≠1:= bF330 hx
  have hx': Int.fract x≠0:= Int.fract_ne_zero_iff.mpr hx
  have hd: 0<2* distToInt x:= by
    have hd0: 0< distToInt x:= by
      dsimp [distToInt]
      exact lt_min (lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx'))
        (by linarith [fract_lt_one x])
    nlinarith
  have hsin: 2* distToInt x≤ |Real.sin (Real.pi* Int.fract x)| := by
    dsimp [distToInt]
    exact bF346 (Int.fract x) (fract_nonneg x) (le_of_lt (fract_lt_one x))
  have hs: 0< |Real.sin (Real.pi* Int.fract x)| := hd.trans_le hsin
  calc
    ‖∑ n∈ Finset.range N,charReal (n* x)‖
        = ‖(charReal (N* x) - 1)/(charReal x - 1)‖ := by
          rw [bF357 N hz]
    _= ‖charReal (N* x) - 1‖ / ‖charReal x - 1‖ := by rw [norm_div]
    _≤2/ ‖charReal x - 1‖ := by
          have htop: ‖charReal (N* x) - 1‖ ≤2:= by
            simpa only [bF359,norm_one,one_add_one_eq_two] using
              norm_sub_le (charReal (N* x)) (1:ℂ)
          exact div_le_div_of_nonneg_right htop (norm_nonneg _)
    _=1/ |Real.sin (Real.pi* Int.fract x)| := by
          have hz1': ‖charReal x - 1‖ =2* |Real.sin (Real.pi* Int.fract x)| := by
            rw [bF193 x,bF303]
          rw [hz1']
          field_simp [hs]
    _≤1/(2* distToInt x):= by
          exact one_div_le_one_div_of_le hd hsin
theorem bF466 (x:ℝ): charReal (-x)= star (charReal x):= by
  dsimp [charReal]
  rw [show (2* Real.pi*((-x:ℝ):ℂ))* Complex.I=
      -((2* Real.pi*(x:ℂ))* Complex.I) by
        rw [Complex.ofReal_neg]
        ring]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [Complex.conj_ofNat]
  rw [Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
  ring
theorem bF477 (a b:ℝ): charReal (a - b)= charReal a* star (charReal b):= by
  rw [sub_eq_add_neg,bF430,bF466]
private noncomputable def bF24 (M:ℤ) (N:ℕ) (x:ℝ):ℂ:=
  ∑ n∈ Finset.Icc (M+1) (M+ N),charReal ((n:ℝ)* x)
lemma bF429 (M:ℤ) (N:ℕ) (x:ℝ):
    bF24 M (N+1) x=
      bF24 M N x+ charReal (((M+ N+1:ℤ):ℝ)* x):= by
  dsimp [bF24]
  have hIcc: Finset.Icc (M+1) (M+(N+1):ℤ)=
      insert (M+ N+1) (Finset.Icc (M+1) (M+ N)):= by
    ext n
    simp [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hmem: M+ N+1∉ Finset.Icc (M+1) (M+ N):= by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc,Finset.sum_insert hmem]
  simp [add_comm]
theorem bF148 (M:ℤ) (N:ℕ) (x:ℝ):
    bF24 M N x=
      charReal (((M+1:ℤ):ℝ)* x)* ∑ k∈ Finset.range N,charReal ((k:ℝ)* x):= by
  induction N with
  | zero =>
      dsimp [bF24]
      simp
  | succ N ih =>
      rw [bF429,ih]
      rw [Finset.sum_range_succ]
      have htop: charReal (((M+ N+1:ℤ):ℝ)* x)=
          charReal (((M+1:ℤ):ℝ)* x)* charReal ((N:ℝ)* x):= by
        have hz: (((M+ N+1:ℤ):ℝ)* x)=
            (((M+1:ℤ):ℝ)* x)+((N:ℝ)* x):= by
          have hzℤ: (M+ N+1:ℤ)=(M+1)+(N:ℤ):= by omega
          rw [hzℤ]
          push_cast
          ring
        rw [hz,bF430]
      rw [htop]
      ring
theorem bF278 (M:ℤ) (N:ℕ) (x:ℝ):
    ‖bF24 M N x‖ ≤ N:= by
  rw [bF148,norm_mul,bF359,one_mul]
  exact bF356 N x
theorem bF355 (M:ℤ) (N:ℕ) {x:ℝ}
    (hx: ¬ ∃ k:ℤ,(k:ℝ)= x):
    ‖bF24 M N x‖ ≤1/(2* distToInt x):= by
  rw [bF148,norm_mul,bF359,one_mul]
  exact bF408 N hx
theorem bF407 (M:ℤ) (N:ℕ) (x:ℝ):
    ‖bF24 M N x‖ ≤ N∧
      ((¬ ∃ k:ℤ,(k:ℝ)= x)→
        ‖bF24 M N x‖ ≤1/(2* distToInt x)):= by
  constructor
  · exact bF278 M N x
  · intro hx
    exact bF355 M N hx
end
end bF1.LargeSieve
end

section
namespace bF1.LargeSieve
open scoped BigOperators
noncomputable section
theorem bF337 {ι: Type*} (s: Finset ι) (c: ι→ ℂ):
    (‖∑ x∈ s,c x‖ :ℂ)^2= ∑ x∈ s, ∑ y∈ s,c x* star (c y):= by
  have hcast: (‖∑ x∈ s,c x‖ :ℂ)^2=((‖∑ x∈ s,c x‖ ^2:ℝ):ℂ):=
    (map_pow (algebraMap ℝ ℂ) (‖∑ x∈ s,c x‖) 2).symm
  rw [hcast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x∈ s,c x)* star (∑ x∈ s,c x)= _
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
theorem bF475 {ι κ: Type*} (s: Finset ι) (t: Finset κ)
    (φ: ι→ κ→ ℂ) (b: κ→ ℂ):
    (∑ n∈ s, ‖∑ x∈ t,star (φ n x)* b x‖ ^2)=
      ∑ x∈ t, ∑ y∈ t,b x* star (b y)*(∑ n∈ s,star (φ n x)* φ n y):= by
  let f: ι→ κ→ κ→ ℂ:= fun n x y => b x* star (b y)*(star (φ n x)* φ n y)
  calc
    (∑ n∈ s, ‖∑ x∈ t,star (φ n x)* b x‖ ^2)
        = ∑ n∈ s, ∑ x∈ t, ∑ y∈ t,(star (φ n x)* b x)* star (star (φ n y)* b y):= by
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [bF337]
    _= ∑ n∈ s, ∑ x∈ t, ∑ y∈ t,f n x y:= by
          apply Finset.sum_congr rfl; intro n hn
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          have hst: star (star (φ n y)* b y)= star (b y)* φ n y:= by
            rw [star_mul,star_star]
          rw [hst]
          simp [f]
          ring
    _= ∑ x∈ t, ∑ y∈ t, ∑ n∈ s,f n x y:= by
          calc
            (∑ n∈ s, ∑ x∈ t, ∑ y∈ t,f n x y)
                = ∑ x∈ t, ∑ n∈ s, ∑ y∈ t,f n x y:= by
                  rw [Finset.sum_comm]
            _= ∑ x∈ t, ∑ y∈ t, ∑ n∈ s,f n x y:= by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_comm]
    _= ∑ x∈ t, ∑ y∈ t,b x* star (b y)*(∑ n∈ s,star (φ n x)* φ n y):= by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          simp [f]
          rw [← Finset.mul_sum]
theorem bF470 (n:ℤ) (x y:ℝ):
    star (charReal ((n:ℝ)* x))* charReal ((n:ℝ)* y)=
      star (charReal ((n:ℝ)*(x - y))):= by
  rw [mul_sub,bF477,star_mul,star_star,mul_comm]
theorem bF405 (s: Finset ℤ) (t: Finset ℝ) (b:ℝ→ ℂ):
    (∑ n∈ s, ‖∑ x∈ t,star (charReal ((n:ℝ)* x))* b x‖ ^2)=
      ∑ x∈ t, ∑ y∈ t,b x* star (b y)*
        (∑ n∈ s,star (charReal ((n:ℝ)*(x - y)))):= by
  simpa only [bF470] using
    bF475 s t (fun n x => charReal ((n:ℝ)* x)) b
theorem bF354 (M:ℤ) (N:ℕ) (t: Finset ℝ) (b:ℝ→ ℂ):
    (∑ n∈ Finset.Icc (M+1) (M+ N),
        ‖∑ x∈ t,star (charReal ((n:ℝ)* x))* b x‖ ^2)=
      ∑ x∈ t, ∑ y∈ t,b x* star (b y)*
        (∑ n∈ Finset.Icc (M+1) (M+ N),star (charReal ((n:ℝ)*(x - y)))):=
  bF405 (Finset.Icc (M+1) (M+ N)) t b
end
end bF1.LargeSieve
end

section
namespace bF1.LargeSieve
open scoped BigOperators
noncomputable section
private def bF163 (X: Finset ℝ) (δ:ℝ): Prop:=
  ∀ ⦃x:ℝ⦄,x∈ X→ ∀ ⦃y:ℝ⦄,y∈ X→ x≠ y→ δ≤ distToInt (x - y)
theorem bF459 (z:ℝ) (k:ℤ): distToInt z≤ |z - (k:ℝ)| := by
  dsimp [distToInt]
  by_cases hk: (k:ℝ)≤ ⌊z⌋
  · have hnonneg: 0≤ z - (k:ℝ):= by
      have hz: (k:ℝ)≤ z:= le_trans hk (Int.floor_le z)
      linarith
    have hz: z - (k:ℝ)= Int.fract z+((⌊z⌋ :ℝ) - (k:ℝ)):= by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_of_nonneg hnonneg,hz]
    have h1: Int.fract z≤ Int.fract z+((⌊z⌋ :ℝ) - (k:ℝ)):= by linarith
    exact le_trans (min_le_left _ _) h1
  · have hklt: ⌊z⌋ <(k:ℝ):= lt_of_not_ge hk
    have hkz: ⌊z⌋ < k:= by exact_mod_cast hklt
    have hk1: ⌊z⌋ +1≤ k:= by omega
    have hk1r: (⌊z⌋ :ℝ)+1≤(k:ℝ):= by exact_mod_cast hk1
    have hnonneg: 0≤(k:ℝ) - z:= by
      have hzlt: z<(k:ℝ):= lt_of_lt_of_le (Int.lt_floor_add_one z) hk1r
      linarith
    have hz: (k:ℝ) - z=((k:ℝ) - (⌊z⌋ :ℝ)) - Int.fract z:= by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_sub_comm,abs_of_nonneg hnonneg,hz]
    have h1: 1 - Int.fract z≤((k:ℝ) - (⌊z⌋ :ℝ)) - Int.fract z:= by
      have hkdiff: 1≤(k:ℝ) - (⌊z⌋ :ℝ):= by linarith
      linarith [Int.fract_lt_one z]
    exact le_trans (min_le_right _ _) h1
theorem bF443 (a b:ℝ):
    distToInt (a - b)≤ |Int.fract a - Int.fract b| := by
  have hsub: a - b - ((⌊a⌋ :ℝ) - (⌊b⌋ :ℝ))= Int.fract a - Int.fract b:= by
    rw [← Int.self_sub_floor a, ← Int.self_sub_floor b]
    ring
  have hd:= bF459 (a - b) (⌊a⌋ - ⌊b⌋)
  simpa [hsub] using hd
theorem bF453 (w:ℝ): distToInt (-w)= distToInt w:= by
  unfold distToInt
  by_cases hw: Int.fract w=0
  · rw [Int.fract_neg_eq_zero.mpr hw,hw]
  · rw [Int.fract_neg hw,sub_sub_cancel,min_comm]
theorem bF369 (a b:ℝ): distToInt (a - b)= distToInt (b - a):= by
  simpa only [neg_sub] using bF453 (b - a)
theorem bF404 (z:ℝ): distToInt z=0↔ ∃ k:ℤ,(k:ℝ)= z:= by
  have hfract: distToInt z=0↔ Int.fract z=0:= by
    unfold distToInt
    rw [min_eq_iff]
    have hright: 0<1 - Int.fract z:= sub_pos.mpr (Int.fract_lt_one z)
    constructor
    · rintro (⟨h,_⟩ | ⟨h,_⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h,h.le.trans hright.le⟩
  exact hfract.trans Int.fract_eq_zero_iff
theorem bF342 (a L:ℝ) {δ:ℝ} (hδ: 0< δ) (hL: 0≤ L)
    (S: Finset ℝ)
    (hS: ∀ x∈ S,a≤ x∧ x≤ a+ L)
    (hsep: ∀ ⦃x:ℝ⦄,x∈ S→ ∀ ⦃y:ℝ⦄,y∈ S→ x≠ y→ δ≤ |x - y|):
    (S.card:ℝ)≤ L/ δ+1:= by
  have hmain: ∀ n:ℕ, ∀ S: Finset ℝ,S.card= n→
      ∀ L:ℝ,0≤ L→(∀ x∈ S,a≤ x∧ x≤ a+ L)→
      (∀ ⦃x:ℝ⦄,x∈ S→ ∀ ⦃y:ℝ⦄,y∈ S→ x≠ y→ δ≤ |x - y|)→
      (S.card:ℝ)≤ L/ δ+1:= by
    intro n
    induction n with
    | zero =>
        intro S hcard L' hL' hS' hsep'
        have h0: (S.card:ℝ)=0:= by simp [hcard]
        rw [h0]
        have h1: 0≤ L'/ δ:= div_nonneg hL' (le_of_lt hδ)
        nlinarith
    | succ n ih =>
        intro S hcard L' hL' hS' hsep'
        have hne: S.Nonempty:= Finset.card_pos.mp (by omega)
        let m:ℝ:= S.max' hne
        let S': Finset ℝ:= S.erase m
        have hm: m∈ S:= S.max'_mem hne
        have hcard': S'.card+1= S.card:= by
          dsimp [S']
          exact Finset.card_erase_add_one hm
        have hcardS': S'.card= n:= by omega
        have hS'': ∀ x∈ S',a≤ x∧ x≤ m - δ:= by
          intro x hx
          have hxS: x∈ S:=(Finset.erase_subset m S) hx
          have hxm: x≤ m:= by
            dsimp [m]
            exact S.le_max' x hxS
          have hxne: x≠ m:=(Finset.mem_erase.mp hx).1
          have hδx: δ≤ m - x:= by
            simpa only [abs_of_nonneg (sub_nonneg.mpr hxm)] using hsep' hm hxS hxne.symm
          exact ⟨(hS' x hxS).1,by linarith⟩
        have hsep'': ∀ ⦃x:ℝ⦄,x∈ S'→ ∀ ⦃y:ℝ⦄,y∈ S'→ x≠ y→ δ≤ |x - y| := by
          intro x hx y hy hxy
          exact hsep' (Finset.erase_subset m S hx) (Finset.erase_subset m S hy) hxy
        by_cases hS'empty: S'= ∅
        · have hS'card0: S'.card=0:= by
            simpa using congrArg Finset.card hS'empty
          have hcardS: S.card=1:= by omega
          have hc1: (S.card:ℝ)=1:= by exact_mod_cast hcardS
          rw [hc1]
          have h1: 0≤ L'/ δ:= div_nonneg hL' (le_of_lt hδ)
          nlinarith
        · have hS'ne: S'.Nonempty:= Finset.nonempty_iff_ne_empty.mpr hS'empty
          rcases hS'ne with ⟨w,hw⟩
          have hw1: a≤ w:=(hS'' w hw).1
          have hw2: w≤ m - δ:=(hS'' w hw).2
          have hL'': 0≤ m - δ - a:= by linarith
          have hIH:= ih S' hcardS' (m - δ - a) hL''
            (by
              intro x hx
              have hx':= hS'' x hx
              exact ⟨hx'.1,by linarith [hx'.2]⟩) hsep''
          have hmle: m≤ a+ L':=(hS' m hm).2
          calc
            (S.card:ℝ)=(S'.card:ℝ)+1:= by
              exact_mod_cast hcard'.symm
            _≤((m - δ - a)/ δ+1)+1:= by linarith [hIH]
            _=(m - a)/ δ+1:= by
              field_simp [hδ.ne']
              ring
            _≤ L'/ δ+1:= by
              have hma: m - a≤ L':= by linarith
              have hd: (m - a)/ δ≤ L'/ δ:= div_le_div_of_nonneg_right hma (le_of_lt hδ)
              linarith
  exact hmain S.card S rfl L hL hS hsep
private lemma bF84 (x y z:ℝ):
    distToInt (y - z)≤ |Int.fract (x - y) - Int.fract (x - z)| := by
  have h:= bF443 (x - y) (x - z)
  rw [show (x - y) - (x - z)= -(y - z) by ring,bF453] at h
  exact h
theorem bF290 (X: Finset ℝ) {δ:ℝ} (hδ: 0< δ)
    (hws: bF163 X δ) (x:ℝ) {r:ℝ} (hr: 0≤ r):
    ((X.filter fun y => Int.fract (x - y)≤ r).card:ℝ)≤ r/ δ+1:= by
  let S: Finset ℝ:= X.filter fun y => Int.fract (x - y)≤ r
  let T: Finset ℝ:= S.image fun y => Int.fract (x - y)
  have hcard: T.card= S.card:= by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX: y∈ X:=(Finset.mem_filter.mp hy).1
    have hzX: z∈ X:=(Finset.mem_filter.mp hz).1
    have hδyz: δ≤ distToInt (y - z):= hws hyX hzX hyz
    have hle:= bF84 x y z
    have hdiff: |Int.fract (x - y) - Int.fract (x - z)| =0:= by
      have hfz': Int.fract (x - y)= Int.fract (x - z):= by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT: ∀ t∈ T,0≤ t∧ t≤ r:= by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y,hy,rfl⟩
    exact ⟨Int.fract_nonneg (x - y),(Finset.mem_filter.mp hy).2⟩
  have hTsep: ∀ ⦃t:ℝ⦄,t∈ T→ ∀ ⦃u:ℝ⦄,u∈ T→ t≠ u→ δ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y,hy,rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z,hz,rfl⟩
    have hyX: y∈ X:=(Finset.mem_filter.mp hy).1
    have hzX: z∈ X:=(Finset.mem_filter.mp hz).1
    have hyz: y≠ z:= by
      intro hyz
      apply htu
      congr
    have hδyz: δ≤ distToInt (y - z):= hws hyX hzX hyz
    have hle:= bF84 x y z
    linarith
  have hcardT: (T.card:ℝ)≤ r/ δ+1:=
    bF342 0 r hδ hr T (by simpa using hT) hTsep
  change (S.card:ℝ)≤ r/ δ+1
  rw [← hcard]
  exact hcardT
theorem bF271 (X: Finset ℝ) {δ:ℝ} (hδ: 0< δ)
    (hws: bF163 X δ) (x:ℝ) {r:ℝ} (hr: 0≤ r):
    ((X.filter fun y =>1 - Int.fract (x - y)≤ r).card:ℝ)≤ r/ δ+1:= by
  let S: Finset ℝ:= X.filter fun y =>1 - Int.fract (x - y)≤ r
  let T: Finset ℝ:= S.image fun y => Int.fract (x - y)
  have hcard: T.card= S.card:= by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX: y∈ X:=(Finset.mem_filter.mp hy).1
    have hzX: z∈ X:=(Finset.mem_filter.mp hz).1
    have hδyz: δ≤ distToInt (y - z):= hws hyX hzX hyz
    have hle:= bF84 x y z
    have hdiff: |Int.fract (x - y) - Int.fract (x - z)| =0:= by
      have hfz': Int.fract (x - y)= Int.fract (x - z):= by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT: ∀ t∈ T,1 - r≤ t∧ t≤1:= by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y,hy,rfl⟩
    have hyr: 1 - Int.fract (x - y)≤ r:=(Finset.mem_filter.mp hy).2
    exact ⟨by linarith,le_of_lt (Int.fract_lt_one (x - y))⟩
  have hTsep: ∀ ⦃t:ℝ⦄,t∈ T→ ∀ ⦃u:ℝ⦄,u∈ T→ t≠ u→ δ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y,hy,rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z,hz,rfl⟩
    have hyX: y∈ X:=(Finset.mem_filter.mp hy).1
    have hzX: z∈ X:=(Finset.mem_filter.mp hz).1
    have hyz: y≠ z:= by
      intro hyz
      apply htu
      congr
    have hδyz: δ≤ distToInt (y - z):= hws hyX hzX hyz
    have hle:= bF84 x y z
    linarith
  have hcardT: (T.card:ℝ)≤ r/ δ+1:=
    bF342 (1 - r) r hδ hr T (by simpa [sub_add_cancel] using hT) hTsep
  change (S.card:ℝ)≤ r/ δ+1
  rw [← hcard]
  exact hcardT
theorem bF393 (X: Finset ℝ) {δ:ℝ} (hδ: 0< δ)
    (hws: bF163 X δ) (x:ℝ) {r:ℝ} (hr0: 0≤ r) (_hr1: r≤1/2):
    ((X.filter fun y => distToInt (x - y)≤ r).card:ℝ)≤2* r/ δ+2:= by
  let B: Finset ℝ:= X.filter fun y => distToInt (x - y)≤ r
  let L: Finset ℝ:= X.filter fun y => Int.fract (x - y)≤ r
  let R: Finset ℝ:= X.filter fun y =>1 - Int.fract (x - y)≤ r
  have hsub: B⊆ L ∪ R:= by
    intro y hy
    have hyX: y∈ X:=(Finset.mem_filter.mp hy).1
    have hyB: distToInt (x - y)≤ r:=(Finset.mem_filter.mp hy).2
    have hmin: min (Int.fract (x - y)) (1 - Int.fract (x - y))≤ r:= by
      dsimp [distToInt] at hyB
      exact hyB
    rcases (min_le_iff.mp hmin) with hf | hf
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hyX,hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyX,hf⟩))
  have hB: B.card≤ L.card+ R.card:= by
    have h1: B.card≤(L ∪ R).card:= Finset.card_le_card hsub
    exact le_trans h1 (Finset.card_union_le L R)
  have hL: (L.card:ℝ)≤ r/ δ+1:= bF290 X hδ hws x hr0
  have hR: (R.card:ℝ)≤ r/ δ+1:= bF271 X hδ hws x hr0
  calc
    (B.card:ℝ)≤(L.card:ℝ)+(R.card:ℝ):= by exact_mod_cast hB
    _≤(r/ δ+1)+(r/ δ+1):= by linarith
    _=2* r/ δ+2:= by ring
theorem bF474: charReal 0=1:= by
  dsimp [charReal]
  simp
theorem bF329 (M:ℤ) (N:ℕ): bF24 M N 0=(N:ℂ):= by
  simp [bF148,bF474]
theorem bF442 (M:ℤ) (N:ℕ) (z:ℝ):
    bF24 M N (-z)= star (bF24 M N z):= by
  simp only [bF24,mul_neg,bF466,star_sum]
theorem bF382 (M:ℤ) (N:ℕ) (x y:ℝ):
    ‖bF24 M N (x - y)‖ = ‖bF24 M N (y - x)‖ := by
  rw [show y - x= -(x - y) from (neg_sub x y).symm,bF442,norm_star]
theorem bF463 {ρ:ℝ} (hρ0: 0< ρ) (hρ: ρ≤1/2) {J:ℕ}
    (hJ: (1/2:ℝ)^ J< ρ):
    1/(2* ρ)≤
      ∑ j∈ Finset.Icc 2 J,
        (2:ℝ)^(j - 1)* if ρ≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
  let p:ℕ→ Prop:= fun j =>(1/2:ℝ)^ j< ρ
  have hp: ∃ j,p j:=⟨J,hJ⟩
  let k:ℕ:= Nat.find hp
  have hk: p k:= Nat.find_spec hp
  have hkmin: ∀ j< k, ¬p j:= by
    intro j hj hj'
    have hle: Nat.find hp≤ j:= Nat.find_min' hp hj'
    omega
  have hk2: 2≤ k:= by
    by_contra h
    have hk01: k=0∨ k=1:= by omega
    rcases hk01 with hk0 | hk1
    · have: (1:ℝ)< ρ:= by simpa [p,hk0] using hk
      linarith
    · have: (1/2:ℝ)< ρ:= by simpa [p,hk1] using hk
      linarith
  have hkJ: k≤ J:= by
    by_contra h
    have hJk: J< k:= lt_of_not_ge h
    have hnp: ¬p J:= hkmin J hJk
    exact hnp hJ
  have hρk: (1/2:ℝ)^ k< ρ:= hk
  have h2ρ: (1/2:ℝ)^(k - 1)<2* ρ:= by
    have hmul: 2*((1/2:ℝ)^ k)<2* ρ:= by
      exact mul_lt_mul_of_pos_left hρk (by norm_num: 0<(2:ℝ))
    have hred: 2*((1/2:ℝ)^ k)=(1/2:ℝ)^(k - 1):= by
      have hkform: k=(k - 1)+1:= by omega
      nth_rewrite 1 [hkform]
      rw [pow_succ']
      ring_nf
    rwa [hred] at hmul
  have hbound: 1/(2* ρ)<(2:ℝ)^(k - 1):= by
    have hpos1: 0<(1/2:ℝ)^(k - 1):= pow_pos (by norm_num) (k - 1)
    have hpos2: 0<2* ρ:= by nlinarith [hρ0]
    have h1: 1/(2* ρ)<1/((1/2:ℝ)^(k - 1)):=
      one_div_lt_one_div_of_lt hpos1 h2ρ
    have h2: 1/((1/2:ℝ)^(k - 1))=(2:ℝ)^(k - 1):= by
      rw [one_div_pow]
      field_simp
    simpa [h2] using h1
  have hind: ∀ j∈ Finset.Icc 2 k,ρ≤(1/2:ℝ)^(j - 1):= by
    intro j hj
    have hj': 2≤ j∧ j≤ k:= Finset.mem_Icc.mp hj
    have hj1: j - 1< k:= by omega
    have hnp: ¬p (j - 1):= hkmin (j - 1) hj1
    dsimp [p] at hnp
    exact le_of_not_gt hnp
  have hcong: (∑ j∈ Finset.Icc 2 k,(2:ℝ)^(j - 1))=
      ∑ j∈ Finset.Icc 2 k,
        (2:ℝ)^(j - 1)* if ρ≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (hind j hj)]
    ring
  have hsub: Finset.Icc 2 k⊆ Finset.Icc 2 J:= Finset.Icc_subset_Icc (by norm_num) hkJ
  have hnonneg: ∀ j∈ Finset.Icc 2 J,j∉ Finset.Icc 2 k→
      0≤(2:ℝ)^(j - 1)* if ρ≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
    intro j hj hjn
    by_cases hc: ρ≤(1/2:ℝ)^(j - 1)
    · rw [if_pos hc]
      positivity
    · rw [if_neg hc]
      positivity
  have hsum_low: (∑ j∈ Finset.Icc 2 k,(2:ℝ)^(j - 1))≤
      ∑ j∈ Finset.Icc 2 J,
        (2:ℝ)^(j - 1)* if ρ≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
    calc
      (∑ j∈ Finset.Icc 2 k,(2:ℝ)^(j - 1))
          = ∑ j∈ Finset.Icc 2 k,
              (2:ℝ)^(j - 1)* if ρ≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= hcong
      _≤ ∑ j∈ Finset.Icc 2 J,
              (2:ℝ)^(j - 1)* if ρ≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hlast: (2:ℝ)^(k - 1)≤ ∑ j∈ Finset.Icc 2 k,(2:ℝ)^(j - 1):= by
    have hnon: ∀ j∈ Finset.Icc 2 k,0≤(2:ℝ)^(j - 1):= by
      intro j hj
      positivity
    have hk2mem: k∈ Finset.Icc 2 k:= Finset.mem_Icc.mpr ⟨hk2,le_rfl⟩
    exact Finset.single_le_sum hnon hk2mem
  exact le_of_lt (lt_of_lt_of_le hbound (le_trans hlast hsum_low))
theorem bF421 (m:ℕ): (1/2:ℝ)^ m*(2:ℝ)^ m=1:= by
  rw [one_div_pow]
  exact div_mul_cancel₀ (1:ℝ) (pow_ne_zero m (by norm_num))
theorem bF461 {m:ℕ} (hm: 1≤ m): (1/2:ℝ)^ m≤1/2:= by
  rw [one_div_pow]
  have h2m: 2≤(2:ℝ)^ m:= by
    have hpow1: (2:ℝ)^1≤(2:ℝ)^ m:= pow_le_pow_right₀ (by norm_num) hm
    simpa using hpow1
  have hpos: 0<(2:ℝ)^ m:= pow_pos (by norm_num) m
  exact one_div_le_one_div_of_le (by norm_num: 0<(2:ℝ)) h2m
private noncomputable def bF48 (N:ℕ) (δ:ℝ):ℝ:=
  (N:ℝ)+(2*(Nat.ceil (Real.log (1/ δ)/ Real.log 2):ℝ)+12)/ δ
theorem bF255 (N:ℕ) {δ:ℝ} (hδ: 0< δ):
    0≤ bF48 N δ:= by
  unfold bF48
  positivity
theorem bF456 {δ:ℝ} (hδ: 0< δ) (_hδ1: δ≤1):
    (1/2:ℝ)^(Nat.ceil (Real.log (1/ δ)/ Real.log 2)+1)< δ:= by
  have hlog2: 0< Real.log 2:= Real.log_pos (by norm_num)
  have hceil: Real.log (1/ δ)/ Real.log 2<
      (Nat.ceil (Real.log (1/ δ)/ Real.log 2):ℝ)+1:= by
    have hle:= Nat.le_ceil (Real.log (1/ δ)/ Real.log 2)
    linarith
  have hlog:=(div_lt_iff₀ hlog2).mp hceil
  apply (Real.log_lt_log_iff (pow_pos (by norm_num) _) hδ).mp
  rw [Real.log_pow]
  simp only [Nat.cast_add,Nat.cast_one,one_div,Real.log_inv] at hlog ⊢
  nlinarith
theorem bF422 {δ:ℝ} (hδ: 0< δ) (hδ1: δ≤1):
    (2:ℝ)^ Nat.ceil (Real.log (1/ δ)/ Real.log 2)<2/ δ:= by
  let a:ℝ:= Real.log (1/ δ)/ Real.log 2
  let K:ℕ:= Nat.ceil a
  have hlog2pos: 0< Real.log 2:= Real.log_pos (by norm_num: 1<(2:ℝ))
  have ha0: 0≤ a:= by
    dsimp [a]
    have h1d: 1≤1/ δ:= one_le_one_div hδ hδ1
    have hlog: 0≤ Real.log (1/ δ):= Real.log_nonneg h1d
    exact div_nonneg hlog (le_of_lt hlog2pos)
  have hK: (K:ℝ)< a+1:= by
    dsimp [K]
    exact Nat.ceil_lt_add_one ha0
  have hmono: (2:ℝ)^(K:ℝ)<(2:ℝ)^(a+1):=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num: (1:ℝ)<2) hK
  have hmono': (2:ℝ)^ K<(2:ℝ)^(a+1):= by
    simpa [Real.rpow_natCast] using hmono
  have h2a: (2:ℝ)^ a=1/ δ:= by
    dsimp [a]
    rw [Real.rpow_def_of_pos (by norm_num: 0<(2:ℝ))]
    have harg: Real.log 2*(Real.log (1/ δ)/ Real.log 2)= Real.log (1/ δ):= by
      field_simp [hlog2pos.ne']
    have hpos: 0<1/ δ:= by positivity
    calc
      Real.exp (Real.log 2*(Real.log (1/ δ)/ Real.log 2))
          = Real.exp (Real.log (1/ δ)):= by rw [harg]
      _=1/ δ:= Real.exp_log hpos
  have h2: (2:ℝ)^(a+1)=2/ δ:= by
    calc
      (2:ℝ)^(a+1)=(2:ℝ)^ a*(2:ℝ)^1:= Real.rpow_add (by norm_num) a 1
      _=(1/ δ)*2:= by
        rw [h2a]
        norm_num
      _=2/ δ:= by ring
  exact lt_of_lt_of_eq hmono' h2
theorem bF465 (M:ℤ) (N:ℕ) {δ:ℝ} (hδ: 0< δ) (X: Finset ℝ)
    (hws: bF163 X δ) (x:ℝ) (hx: x∈ X):
    (∑ y∈ X, ‖bF24 M N (x - y)‖)≤ bF48 N δ:= by
  by_cases hδhalf: δ≤1/2
  · let K:ℕ:= Nat.ceil (Real.log (1/ δ)/ Real.log 2)
    let J:ℕ:= K+1
    have hδle1: δ≤1:= le_trans hδhalf (by norm_num)
    have hJδ: (1/2:ℝ)^ J< δ:= by
      dsimp [J,K]
      exact bF456 hδ hδle1
    have hsplit: (∑ y∈ X, ‖bF24 M N (x - y)‖)=
        (N:ℝ)+ ∑ y∈ X.erase x, ‖bF24 M N (x - y)‖ := by
      calc
        (∑ y∈ X, ‖bF24 M N (x - y)‖)
            = ∑ y∈ X.erase x, ‖bF24 M N (x - y)‖ + ‖bF24 M N (x - x)‖ := by
              exact (Finset.sum_erase_add X (fun y => ‖bF24 M N (x - y)‖) hx).symm
        _= ‖bF24 M N (x - x)‖ + ∑ y∈ X.erase x, ‖bF24 M N (x - y)‖ := by
              rw [add_comm]
        _=(N:ℝ)+ ∑ y∈ X.erase x, ‖bF24 M N (x - y)‖ := by
              have hz: bF24 M N 0=(N:ℂ):= bF329 M N
              rw [show x - x=0 by ring,hz]
              norm_num
    have hfar: (∑ y∈ X.erase x, ‖bF24 M N (x - y)‖)≤
        ∑ y∈ X.erase x,1/(2* distToInt (x - y)):= by
      apply Finset.sum_le_sum
      intro y hy
      have hyX: y∈ X:=(Finset.erase_subset x X) hy
      have hyx: y≠ x:=(Finset.mem_erase.mp hy).1
      have hδy0: δ≤ distToInt (y - x):= hws hyX hx hyx
      have hδy: δ≤ distToInt (x - y):= by
        rwa [bF369 y x] at hδy0
      have hnotint: ¬ ∃ k:ℤ,(k:ℝ)= x - y:= by
        intro hk
        have h0: distToInt (x - y)=0:=(bF404 (x - y)).mpr hk
        linarith
      exact (bF407 M N (x - y)).2 hnotint
    have hpt: ∀ y∈ X.erase x,
        1/(2* distToInt (x - y))≤
          ∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*
            if distToInt (x - y)≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
      intro y hy
      have hyX: y∈ X:=(Finset.erase_subset x X) hy
      have hyx: y≠ x:=(Finset.mem_erase.mp hy).1
      have hδy0: δ≤ distToInt (y - x):= hws hyX hx hyx
      have hδy: δ≤ distToInt (x - y):= by
        rwa [bF369 y x] at hδy0
      have hρ0: 0< distToInt (x - y):= lt_of_lt_of_le hδ hδy
      have hρ: distToInt (x - y)≤1/2:= bF386 (x - y)
      have hJρ: (1/2:ℝ)^ J< distToInt (x - y):= lt_of_lt_of_le hJδ hδy
      exact bF463 hρ0 hρ hJρ
    have hshell: (∑ y∈ X.erase x,1/(2* distToInt (x - y)))≤
        ∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*
          ((X.filter fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)).card:ℝ):= by
      calc
        (∑ y∈ X.erase x,1/(2* distToInt (x - y)))
            ≤ ∑ y∈ X.erase x,
                ∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*
                  if distToInt (x - y)≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
                  exact Finset.sum_le_sum hpt
        _= ∑ j∈ Finset.Icc 2 J,
                ∑ y∈ X.erase x,(2:ℝ)^(j - 1)*
                  if distToInt (x - y)≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0:= by
                  rw [Finset.sum_comm]
        _≤ ∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*
              ((X.filter fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)).card:ℝ):= by
              apply Finset.sum_le_sum
              intro j hj
              have hle: (∑ y∈ X.erase x,(2:ℝ)^(j - 1)*
                    if distToInt (x - y)≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0)≤
                  (∑ y∈ X,(2:ℝ)^(j - 1)*
                    if distToInt (x - y)≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0):= by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x X)
                  (by intro y hy hyneg; positivity)
              have hb: (∑ y∈ X,(2:ℝ)^(j - 1)*
                    if distToInt (x - y)≤(1/2:ℝ)^(j - 1) then (1:ℝ) else 0)=
                  (2:ℝ)^(j - 1)*
                    ((X.filter fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)).card:ℝ):= by
                rw [← Finset.mul_sum]
                congr 1
                exact Finset.sum_boole (fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)) X
              rw [← hb]
              exact hle
    have hballs: ∀ j∈ Finset.Icc 2 J,
        ((X.filter fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)).card:ℝ)≤
          2*(1/2:ℝ)^(j - 1)/ δ+2:= by
      intro j hj
      have hj2: 2≤ j:=(Finset.mem_Icc.mp hj).1
      have hjm1: 1≤ j - 1:= by omega
      have hjr: (1/2:ℝ)^(j - 1)≤1/2:= bF461 hjm1
      have hjr0: 0≤(1/2:ℝ)^(j - 1):= by positivity
      exact bF393 X hδ hws x hjr0 hjr
    have hshell2: (∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*
          ((X.filter fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)).card:ℝ))≤
        ∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ+2):= by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hballs j hj) (pow_nonneg (by norm_num) (j - 1))
    have hterm: ∀ j∈ Finset.Icc 2 J,
        (2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ+2)=
          (2:ℝ)/ δ+(2:ℝ)^ j:= by
      intro j hj
      have hcancel: (1/2:ℝ)^(j - 1)*(2:ℝ)^(j - 1)=1:=
        bF421 (j - 1)
      have h1: (2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ)=(2:ℝ)/ δ:= by
        calc
          (2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ)
              =(2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1))/ δ:= by ring
          _=2*((1/2:ℝ)^(j - 1)*(2:ℝ)^(j - 1))/ δ:= by ring
          _=2/ δ:= by rw [hcancel]; ring
      have h2: (2:ℝ)^(j - 1)*2=(2:ℝ)^ j:= by
        have hj': 2≤ j∧ j≤ J:= Finset.mem_Icc.mp hj
        have hjj: j - 1+1= j:= by omega
        nth_rewrite 2 [← hjj]
        rw [pow_succ]
      calc
        (2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ+2)
            =(2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ)+(2:ℝ)^(j - 1)*2:= by ring
        _=(2:ℝ)/ δ+(2:ℝ)^ j:= by rw [h1,h2]
    have hshell3: (∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ+2))=
        (∑ j∈ Finset.Icc 2 J,(2:ℝ)/ δ)+(∑ j∈ Finset.Icc 2 J,(2:ℝ)^ j):= by
      have hcong: (∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ+2))=
          ∑ j∈ Finset.Icc 2 J,((2:ℝ)/ δ+(2:ℝ)^ j):= by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j hj
      rw [hcong,Finset.sum_add_distrib]
    have hcardJ: ((Finset.Icc 2 J).card:ℝ)≤(J:ℝ)+1:= by
      have hsub: Finset.Icc 2 J⊆ Finset.range (J+1):= by
        intro j hj
        have hj': 2≤ j∧ j≤ J:= Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hc: (Finset.Icc 2 J).card≤(Finset.range (J+1)).card:= Finset.card_le_card hsub
      have hcr: (Finset.range (J+1)).card= J+1:= by simp
      have hc': (Finset.Icc 2 J).card≤ J+1:= by
        rw [hcr] at hc
        exact hc
      exact_mod_cast hc'
    have hsum2: (∑ j∈ Finset.Icc 2 J,(2:ℝ)/ δ)≤(2*(K:ℝ)+4)/ δ:= by
      have hsc: (∑ j∈ Finset.Icc 2 J,(2:ℝ)/ δ)=
          (2/ δ)*((Finset.Icc 2 J).card:ℝ):= by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
        ring
      rw [hsc]
      have hpos: 0≤2/ δ:= by positivity
      have hm: (2/ δ)*((Finset.Icc 2 J).card:ℝ)≤(2/ δ)*((J:ℝ)+1):=
        mul_le_mul_of_nonneg_left hcardJ hpos
      have hcalc: (2/ δ)*((J:ℝ)+1)=(2*(K:ℝ)+4)/ δ:= by
        have hJ: (J:ℝ)=(K:ℝ)+1:= by
          simp [J]
        rw [hJ]
        ring
      exact le_trans hm (le_of_eq hcalc)
    have hsumj: (∑ j∈ Finset.Icc 2 J,(2:ℝ)^ j)≤(2:ℝ)^(J+1):= by
      have hsub: Finset.Icc 2 J⊆ Finset.range (J+1):= by
        intro j hj
        have hj': 2≤ j∧ j≤ J:= Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hle: (∑ j∈ Finset.Icc 2 J,(2:ℝ)^ j)≤
          ∑ j∈ Finset.range (J+1),(2:ℝ)^ j:=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => by positivity)
      have hgeom: (∑ j∈ Finset.range (J+1),(2:ℝ)^ j)=(2:ℝ)^(J+1) - 1:= by
        have hg:= geom_sum_mul (2:ℝ) (J+1)
        have htwo: (2:ℝ) - 1=1:= by norm_num
        rw [htwo] at hg
        simpa using hg
      calc
        (∑ j∈ Finset.Icc 2 J,(2:ℝ)^ j)≤ ∑ j∈ Finset.range (J+1),(2:ℝ)^ j:= hle
        _=(2:ℝ)^(J+1) - 1:= hgeom
        _≤(2:ℝ)^(J+1):= by linarith
    have hpowK: (2:ℝ)^(K+2)≤8/ δ:= by
      have hK: (2:ℝ)^ K<2/ δ:= bF422 hδ hδle1
      calc
        (2:ℝ)^(K+2)=(2:ℝ)^ K*(2:ℝ)^2:= by
          rw [pow_add]
        _≤(2/ δ)*4:= by nlinarith [hK]
        _=8/ δ:= by ring
    have hpowJ: (2:ℝ)^(J+1)≤8/ δ:= by
      dsimp [J]
      simpa [Nat.add_assoc] using hpowK
    calc
      (∑ y∈ X, ‖bF24 M N (x - y)‖)
          =(N:ℝ)+ ∑ y∈ X.erase x, ‖bF24 M N (x - y)‖ := hsplit
      _≤(N:ℝ)+ ∑ y∈ X.erase x,1/(2* distToInt (x - y)):= by
            exact add_le_add (le_rfl: (N:ℝ)≤(N:ℝ)) hfar
      _≤(N:ℝ)+(∑ j∈ Finset.Icc 2 J,(2:ℝ)^(j - 1)*
            ((X.filter fun y => distToInt (x - y)≤(1/2:ℝ)^(j - 1)).card:ℝ)):= by
            exact add_le_add (le_rfl: (N:ℝ)≤(N:ℝ)) hshell
      _≤(N:ℝ)+(∑ j∈ Finset.Icc 2 J,
            (2:ℝ)^(j - 1)*(2*(1/2:ℝ)^(j - 1)/ δ+2)):= by
            exact add_le_add (le_rfl: (N:ℝ)≤(N:ℝ)) hshell2
      _=(N:ℝ)+((∑ j∈ Finset.Icc 2 J,(2:ℝ)/ δ)+(∑ j∈ Finset.Icc 2 J,(2:ℝ)^ j)):= by
            rw [hshell3]
      _≤(N:ℝ)+((2*(K:ℝ)+4)/ δ+(2:ℝ)^(J+1)):= by
            exact add_le_add (le_rfl: (N:ℝ)≤(N:ℝ)) (add_le_add hsum2 hsumj)
      _≤(N:ℝ)+(2*(K:ℝ)+12)/ δ:= by
            have h1: (2*(K:ℝ)+4)/ δ+(2:ℝ)^(J+1)≤(2*(K:ℝ)+4)/ δ+8/ δ:= by
              exact add_le_add (le_rfl: (2*(K:ℝ)+4)/ δ≤(2*(K:ℝ)+4)/ δ) hpowJ
            have h2: (2*(K:ℝ)+4)/ δ+8/ δ=(2*(K:ℝ)+12)/ δ:= by ring
            linarith
      _= bF48 N δ:= by
            dsimp [bF48,K]
  ·
    have hX: X= {x}:= by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, ?_⟩
      intro y hy
      by_contra hyx
      have hsep:= hws hy hx hyx
      have hhalf:= bF386 (y - x)
      linarith
    have hbound: (N:ℝ)≤ bF48 N δ:= by
      unfold bF48
      exact le_add_of_nonneg_right (by positivity)
    simpa [hX,bF329] using hbound
theorem bF447 {ι: Type*} (s: Finset ι) (K: ι→ ι→ ℂ) (b: ι→ ℂ)
    {C:ℝ} (hC: 0≤ C)
    (hsym: ∀ x∈ s, ∀ y∈ s, ‖K x y‖ = ‖K y x‖)
    (hrow: ∀ x∈ s,(∑ y∈ s, ‖K x y‖)≤ C):
    ‖(∑ x∈ s, ∑ y∈ s,b x* star (b y)* K x y:ℂ)‖ ≤ C* ∑ x∈ s, ‖b x‖ ^2:= by
  let u: ι × ι→ ℝ:= fun p => ‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)
  let v: ι × ι→ ℝ:= fun p => ‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)
  have htri: ‖∑ x∈ s, ∑ y∈ s,b x* star (b y)* K x y‖ ≤
      ∑ x∈ s, ∑ y∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
    calc
      ‖∑ x∈ s, ∑ y∈ s,b x* star (b y)* K x y‖
          ≤ ∑ x∈ s, ‖∑ y∈ s,b x* star (b y)* K x y‖ :=
            norm_sum_le s (fun x => ∑ y∈ s,b x* star (b y)* K x y)
      _≤ ∑ x∈ s, ∑ y∈ s, ‖b x* star (b y)* K x y‖ := by
            apply Finset.sum_le_sum
            intro x hx
            exact norm_sum_le s (fun y => b x* star (b y)* K x y)
      _= ∑ x∈ s, ∑ y∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [norm_mul,norm_mul,norm_star]
  have hsumU: (∑ p∈ s ×ˢ s,u p^2)≤ C*(∑ x∈ s, ‖b x‖ ^2):= by
    calc
      (∑ p∈ s ×ˢ s,(‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖))^2)
          = ∑ x∈ s, ∑ y∈ s, ‖b x‖ ^2* ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
      _= ∑ x∈ s, ‖b x‖ ^2*(∑ y∈ s, ‖K x y‖):= by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
      _≤ ∑ x∈ s, ‖b x‖ ^2* C:= by
            apply Finset.sum_le_sum
            intro x hx
            exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _= C*(∑ x∈ s, ‖b x‖ ^2):= by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hsumV: (∑ p∈ s ×ˢ s,v p^2)≤ C*(∑ x∈ s, ‖b x‖ ^2):= by
    calc
      (∑ p∈ s ×ˢ s,(‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖))^2)
          = ∑ x∈ s, ∑ y∈ s, ‖b y‖ ^2* ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
      _= ∑ y∈ s, ‖b y‖ ^2*(∑ x∈ s, ‖K x y‖):= by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
      _≤ ∑ y∈ s, ‖b y‖ ^2* C:= by
            apply Finset.sum_le_sum
            intro y hy
            have hxy: (∑ x∈ s, ‖K x y‖)= ∑ x∈ s, ‖K y x‖ := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsym x hx y hy
            have hle: (∑ x∈ s, ‖K y x‖)≤ C:= hrow y hy
            rw [hxy]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _= C*(∑ x∈ s, ‖b x‖ ^2):= by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hcs: (∑ p∈ s ×ˢ s,u p* v p)≤
      Real.sqrt (∑ p∈ s ×ˢ s,u p^2)* Real.sqrt (∑ p∈ s ×ˢ s,v p^2):=
    Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s) u v
  have htri2: ‖∑ x∈ s, ∑ y∈ s,b x* star (b y)* K x y‖ ≤
      ∑ p∈ s ×ˢ s,u p* v p:= by
    calc
      ‖∑ x∈ s, ∑ y∈ s,b x* star (b y)* K x y‖
          ≤ ∑ x∈ s, ∑ y∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := htri
      _= ∑ p∈ s ×ˢ s, ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖ := by
            rw [Finset.sum_product]
      _= ∑ p∈ s ×ˢ s,u p* v p:= by
            apply Finset.sum_congr rfl
            intro p hp
            dsimp [u,v]
            have hsq: Real.sqrt (‖K p.1 p.2‖)* Real.sqrt (‖K p.1 p.2‖)= ‖K p.1 p.2‖ := by
              rw [← pow_two,Real.sq_sqrt (norm_nonneg _)]
            calc
              ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖
                  =(‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖))*
                      (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)):= by
                    conv_lhs =>
                      rw [hsq.symm]
                    ring
              _= u p* v p:= rfl
  have hS: 0≤ ∑ x∈ s, ‖b x‖ ^2:= Finset.sum_nonneg (fun x hx => sq_nonneg _)
  have hCS: 0≤ C*(∑ x∈ s, ‖b x‖ ^2):= mul_nonneg hC hS
  calc
    ‖(∑ x∈ s, ∑ y∈ s,b x* star (b y)* K x y:ℂ)‖
        ≤ ∑ p∈ s ×ˢ s,u p* v p:= htri2
    _≤ Real.sqrt (∑ p∈ s ×ˢ s,u p^2)* Real.sqrt (∑ p∈ s ×ˢ s,v p^2):= hcs
    _≤ C*(∑ x∈ s, ‖b x‖ ^2):= by
          have hU: Real.sqrt (∑ p∈ s ×ˢ s,u p^2)≤
              Real.sqrt (C* ∑ x∈ s, ‖b x‖ ^2):=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumU
          have hV: Real.sqrt (∑ p∈ s ×ˢ s,v p^2)≤
              Real.sqrt (C* ∑ x∈ s, ‖b x‖ ^2):=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumV
          calc
            Real.sqrt (∑ p∈ s ×ˢ s,u p^2)* Real.sqrt (∑ p∈ s ×ˢ s,v p^2)
                ≤ Real.sqrt (C* ∑ x∈ s, ‖b x‖ ^2)* Real.sqrt (C* ∑ x∈ s, ‖b x‖ ^2):=
                  mul_le_mul hU hV (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _= C*(∑ x∈ s, ‖b x‖ ^2):= by
                  rw [← pow_two,Real.sq_sqrt hCS]
theorem bF358 (M:ℤ) (N:ℕ) {δ:ℝ} (hδ: 0< δ)
    (X: Finset ℝ) (hws: bF163 X δ) (b:ℝ→ ℂ):
    (∑ n∈ Finset.Icc (M+1) (M+ N),
        ‖∑ x∈ X,star (charReal ((n:ℝ)* x))* b x‖ ^2)
      ≤ bF48 N δ*(∑ x∈ X, ‖b x‖ ^2):= by
  let S:ℝ:= ∑ n∈ Finset.Icc (M+1) (M+ N),
    ‖∑ x∈ X,star (charReal ((n:ℝ)* x))* b x‖ ^2
  have hS: 0≤ S:= by
    dsimp [S]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hnorm: S= ‖(S:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg hS]
  have hdq:= bF354 M N X b
  have hinner: ∀ x y:ℝ,
      (∑ n∈ Finset.Icc (M+1) (M+ N),star (charReal ((n:ℝ)*(x - y))))=
        star (bF24 M N (x - y)):= by
    intro x y
    have hm1:= star_sum (s:= Finset.Icc (M+1) (M+ N))
      (fun n:ℤ => charReal ((n:ℝ)*(x - y)))
    exact hm1.symm
  have hqb:= bF447 X (fun x y => star (bF24 M N (x - y))) b
    (bF255 N hδ)
    (by
      intro x hx y hy
      rw [norm_star,norm_star,bF382])
    (by
      intro x hx
      simpa [norm_star] using bF465 M N hδ X hws x hx)
  have hchain: (↑(∑ n∈ Finset.Icc (M+1) (M+ N),
        ‖∑ x∈ X,star (charReal ((n:ℝ)* x))* b x‖ ^2:ℝ):ℂ)=
      ∑ x∈ X, ∑ y∈ X,b x* star (b y)* star (bF24 M N (x - y)):= by
    rw [hdq]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hinner x y]
  calc
    S= ‖(S:ℂ)‖ := hnorm
    _= ‖(∑ x∈ X, ∑ y∈ X,b x* star (b y)* star (bF24 M N (x - y)):ℂ)‖ := by
          rw [hchain]
    _≤ bF48 N δ*(∑ x∈ X, ‖b x‖ ^2):= hqb
theorem bF314 (M:ℤ) (N:ℕ) {δ:ℝ} (hδ: 0< δ)
    (X: Finset ℝ) (hws: bF163 X δ) (a:ℤ→ ℂ):
    (∑ x∈ X, ‖∑ n∈ Finset.Icc (M+1) (M+ N),(charReal ((n:ℝ)* x):ℂ)* a n‖ ^2)
      ≤ bF48 N δ*(∑ n∈ Finset.Icc (M+1) (M+ N), ‖a n‖ ^2):= by
  have hdual:= bF358 M N hδ X hws
  exact (bF455 (s:= X) (t:= Finset.Icc (M+1) (M+ N))
    (A:= fun x n =>(charReal ((n:ℝ)* x):ℂ)) (bF255 N hδ)).2 hdual a
end
end bF1.LargeSieve
end

section
namespace TwinH2.bF25
end TwinH2.bF25
end

section
section
open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev
open Classical in
private noncomputable def pi (x:ℝ):ℝ:=
  Nat.primeCounting ⌊x⌋₊
end
end

section
section
private noncomputable def bF452 (x:ℝ) (q:ℕ) (a: ZMod q):ℕ:=
  {p:ℕ | p.Prime∧ (p: ZMod q)= a∧ p≤ x}.ncard
namespace bF0
private noncomputable def primeCounting (x:ℝ):ℝ:=
  pi x
end bF0
end
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
section
open Finset _root_.Nat Real
private def BVStatement: Prop:=
  ∀ theta<(1/2:ℝ), ∀ A≥(1:ℝ), ∃ c>(0:ℝ), ∀ x≥(3:ℝ),
    ∑ q∈ Icc (1:ℕ) ⌊x^ theta⌋₊,
      ⨆ a: (ZMod q)ˣ,
        |((bF452 x q a:ℝ) - pi x/ q.totient:ℝ)| ≤
          c* x/ x.log^ A
namespace bF0
private def Statement: Prop:=
  TailSharedZero.BVStatement
end bF0
end
end

section
open Filter Finset
open bF0.bF6
namespace TwinH2.bF25
theorem bF315 (A:ℝ) {δ:ℝ} (hδ: 0< δ):
    ∀ᶠ x:ℝ in atTop,(Real.log x)^ A≤ x^ δ:= by
  have h:=(isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num: (0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith: 0≤ x) δ),one_mul] using hb
end TwinH2.bF25
end

section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.bF25
private noncomputable def classDefect (q r p:ℕ):ℝ:=
  (if p % q= r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0)/(q.totient:ℝ)
theorem bF395 {q:ℕ} (hq: 0< q) (r p:ℕ):
    |classDefect q r p| ≤1:= by
  have hnat: 1≤ q.totient:= Nat.totient_pos.mpr hq
  have hφ: (1:ℝ)≤(q.totient:ℝ):= by exact_mod_cast hnat
  have hpos: (0:ℝ)<(q.totient:ℝ):= by linarith
  have hlo: 0≤(1:ℝ)/(q.totient:ℝ):= by positivity
  have hhi: (1:ℝ)/(q.totient:ℝ)≤1:=(div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;>(try simp only [zero_div]) <;> linarith
theorem bF424 (s: Finset ℕ) (hs: ∀ p∈ s,p.Prime) {d:ℕ}
    (hd: d≠0) (f:ℕ→ ℝ) (hf: ∀ p∈ s, |f p| ≤1):
    |(∑ p∈ s.filter (fun p => p.Coprime d),f p) - ∑ p∈ s,f p| ≤
      (d.primeFactors.card:ℝ):= by
  classical
  let bad:= s.filter (fun p => ¬p.Coprime d)
  have hsub: bad⊆ d.primeFactors:= by
    intro p hp
    obtain ⟨hps,hnc⟩ := Finset.mem_filter.mp hp
    have hpprime:= hs p hps
    have hdvd: p∣ d:= by
      by_contra hn
      exact hnc (hpprime.coprime_iff_not_dvd.mpr hn)
    exact Nat.mem_primeFactors.mpr ⟨hpprime,hdvd,hd⟩
  have hpart:= Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime d) f
  have he: (∑ p∈ s.filter (fun p => p.Coprime d),f p) - ∑ p∈ s,f p=
      -(∑ p∈ bad,f p):= by
    rw [← hpart]
    dsimp only [bad]
    abel
  rw [he,abs_neg]
  calc
    _≤ ∑ p∈ bad, |f p| := by simpa only [Real.norm_eq_abs] using (norm_sum_le bad f)
    _≤ ∑ _∈ bad,(1:ℝ):= Finset.sum_le_sum (fun p hp => hf p (Finset.mem_filter.mp hp).1)
    _=(bad.card:ℝ):= by simp
    _≤ _:= by exact_mod_cast (Finset.card_le_card hsub)
theorem bF391 (s: Finset ℕ) (hs: ∀ p∈ s,p.Prime)
    {q d:ℕ} (hq: 0< q) (hd: d≠0) (r:ℕ):
    |∑ p∈ s.filter (fun p => p.Coprime d),classDefect q r p| ≤
      |∑ p∈ s,classDefect q r p| +(d.primeFactors.card:ℝ):= by
  have h:= bF424 s hs hd (classDefect q r)
    (fun p _ => bF395 hq r p)
  let u:= ∑ p∈ s.filter (fun p => p.Coprime d),classDefect q r p
  let v:= ∑ p∈ s,classDefect q r p
  change |u - v| ≤ _ at h
  change |u| ≤ |v| + _
  calc
    |u| = |(u-v)+ v| := by rw [sub_add_cancel]
    _≤ |u-v| + |v| := abs_add_le _ _
    _≤ _:= by linarith
end TwinH2.bF25
end

section
open Finset Real
open scoped BigOperators
namespace TwinH2.bF25
end TwinH2.bF25
end

section
open Filter Finset
open scoped BigOperators
open bF0.bF6
namespace TwinH2.bF25
private noncomputable def bF241 (x:ℝ): Finset ℕ:=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
private noncomputable def bF19 (u v:ℝ): Finset ℕ:=
  bF241 v \ bF241 u
theorem bF419 {x:ℝ} {p:ℕ} (hp: p∈ bF241 x): p.Prime:=
  (mem_filter.mp hp).2
theorem bF187 {x:ℝ} (hx: 0≤ x) (p:ℕ):
    p∈ bF241 x↔ p.Prime∧ (p:ℝ)≤ x:= by
  constructor
  · intro hp
    obtain ⟨hI,hP⟩ := mem_filter.mp hp
    exact ⟨hP,(Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP,hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le,Nat.le_floor hpx⟩,hP⟩
theorem bF123 {u v:ℝ} (hu: 0≤ u) (huv: u≤ v) (p:ℕ):
    p∈ bF19 u v↔ p.Prime∧ u<(p:ℝ)∧ (p:ℝ)≤ v:= by
  constructor
  · intro hp
    obtain ⟨hpv,hpu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP,hv⟩ :=(bF187 (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_,hv⟩
    exact lt_of_not_ge (fun h => hpu ((bF187 hu p).mpr ⟨hP,h⟩))
  · rintro ⟨hP,hpu,hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(bF187 (hu.trans huv) p).mpr ⟨hP,hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((bF187 hu p).mp h).2
theorem bF221 {d:ℕ} (hd: d≠0):
    d.primeFactors.card≤ d.divisors.card:= by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1,hd⟩
theorem bF454 {d:ℕ} (hd: d≠0): 0< d.divisors.card:= by
  apply card_pos.mpr
  exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hd⟩⟩
end TwinH2.bF25
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.LargeSieve
private def bF9 (q: Nat): Finset (DirichletCharacter Complex q):= by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
private def bF27 (a: Int -> Complex) (M: Int) (N q: Nat)
    (chi: DirichletCharacter Complex q): Complex:=
  ∑ n∈ Ioc M (M+(N: Int)),a n* chi (n: ZMod q)
private def bF51 {q: Nat} (a: (ZMod q)ˣ -> Complex)
    (chi: DirichletCharacter Complex q): Complex:= by
  letI: Fintype (ZMod q)ˣ:= Fintype.ofFinite _
  exact ∑ x,a x* chi (x: ZMod q)
end bF0.LargeSieve
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.bF40
open bF0.LargeSieve
private def bF62 (a: Nat -> Complex) (n: Int): Complex:=
  a n.toNat
private def bF43 (a: Nat -> Complex) (M q: Nat)
    (chi: DirichletCharacter Complex q): Complex:=
  bF27 (bF62 a) 0 M q chi
private def bF44 (a b: Nat -> Complex) (M N q: Nat)
    (chi: DirichletCharacter Complex q): Complex:=
  bF43 a M q chi* bF43 b N q chi
end bF0.bF40
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.LargeSieve
noncomputable local instance unitFintype (q: Nat): Fintype (ZMod q)ˣ:=
  Fintype.ofFinite _
theorem bF213 {q: Nat} (chi: DirichletCharacter Complex q)
    (x: (ZMod q)ˣ):
    star (chi (x: ZMod q))= chi ((x: ZMod q)⁻¹):= by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
theorem bF272 {q: Nat} [NeZero q]
    (x y: (ZMod q)ˣ):
    (∑ chi: DirichletCharacter Complex q,
        star (chi (x: ZMod q))* chi (y: ZMod q))=
      if x= y then (q.totient: Complex) else 0:= by
  simp_rw [bF213]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R:= Complex)
      x.isUnit (y: ZMod q))
theorem bF450 {q: Nat} [NeZero q]
    (a: (ZMod q)ˣ -> Complex):
    (∑ chi: DirichletCharacter Complex q,
        star (bF51 a chi)* bF51 a chi)=
      (q.totient: Complex)* ∑ x,star (a x)* a x:= by
  classical
  unfold bF51
  simp_rw [star_sum,star_mul,Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [Finset.sum_comm]
  have rearrange (chi: DirichletCharacter Complex q) (x y: (ZMod q)ˣ):
      star (chi (x: ZMod q))* star (a x)*
          (a y* chi (y: ZMod q))=
        (star (a x)* a y)*
          (star (chi (x: ZMod q))* chi (y: ZMod q)):= by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [bF272]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
theorem bF371 {q: Nat} [NeZero q]
    (a: (ZMod q)ˣ -> Complex):
    (∑ chi: DirichletCharacter Complex q, ‖bF51 a chi‖ ^2)=
      (q.totient: Real)* ∑ x, ‖a x‖ ^2:= by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self,RCLike.star_def] using
    (bF450 a)
theorem bF437 (q: Nat) (f: DirichletCharacter Complex q -> Real)
    (hf: ∀ chi,0 <= f chi):
    ∑ chi∈ bF9 q,f chi <= ∑ chi,f chi:= by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s:= bF9 q) hf

theorem bF283 {q: Nat} [NeZero q]
    (a: (ZMod q)ˣ -> Complex):
    ∑ chi∈ bF9 q, ‖bF51 a chi‖ ^2 <=
      (q.totient: Real)* ∑ x, ‖a x‖ ^2:= by
  calc
    _ <= ∑ chi: DirichletCharacter Complex q,
        ‖bF51 a chi‖ ^2:=
      bF437 q _ (fun chi => sq_nonneg ‖bF51 a chi‖)
    _= _:= bF371 a
end bF0.LargeSieve
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.LargeSieve
theorem bF224 {q: Nat} [NeZero q]
    (chi: DirichletCharacter Complex q):
    (∑ x: ZMod q,star (chi x)* chi x)=(q.totient: Complex):= by
  calc
    _= ∑ x: ZMod q,(star chi* chi) x:= by
      simp only [MulChar.star_apply,MulChar.mul_apply]
    _= ∑ x: ZMod q,(1: DirichletCharacter Complex q) x:= by
      rw [MulChar.star_eq_inv]
      simp
    _= _:= by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem bF406 {q: Nat} [NeZero q]
    (chi: DirichletCharacter Complex q):
    (∑ a: ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a))*
          gaussSum chi ((ZMod.stdAddChar).mulShift a))=
      (q: Complex)*(q.totient: Complex):= by
  calc
    _= ∑ a: ZMod q,
        star (bF124 (fun x => chi x) a)*
          bF124 (fun x => chi x) a:= by
      simp only [bF124,gaussSum,AddChar.mulShift_apply,mul_comm]
    _=(q: Complex)* ∑ x: ZMod q,star (chi x)* chi x:=
      bF458 (fun x => chi x)
    _= _:= by rw [bF224]
theorem bF217 {q: Nat} [NeZero q]
    {chi: DirichletCharacter Complex q} (hchi: DirichletCharacter.IsPrimitive chi):
    (∑ a: ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a))*
          gaussSum chi ((ZMod.stdAddChar).mulShift a))=
      (q.totient: Complex)*
        (star (gaussSum chi ZMod.stdAddChar)* gaussSum chi ZMod.stdAddChar):= by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a: ZMod q):
      star (gaussSum chi ZMod.stdAddChar)* star (chi⁻¹ a)*
          (chi⁻¹ a* gaussSum chi ZMod.stdAddChar)=
        (star (chi⁻¹ a)* chi⁻¹ a)*
          (star (gaussSum chi ZMod.stdAddChar)* gaussSum chi ZMod.stdAddChar):= by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [bF224 (chi:= chi⁻¹)]
theorem bF189 {q: Nat} [NeZero q]
    {chi: DirichletCharacter Complex q} (hchi: DirichletCharacter.IsPrimitive chi):
    star (gaussSum chi ZMod.stdAddChar)* gaussSum chi ZMod.stdAddChar=
      (q: Complex):= by
  have htotient: (q.totient: Complex)≠0:= by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient: Complex)*
        (star (gaussSum chi ZMod.stdAddChar)* gaussSum chi ZMod.stdAddChar)=
      ∑ a: ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a))*
          gaussSum chi ((ZMod.stdAddChar).mulShift a):=
      (bF217 hchi).symm
    _=(q: Complex)*(q.totient: Complex):= bF406 chi
    _=(q.totient: Complex)*(q: Complex):= by ring
theorem bF336 {q: Nat} [NeZero q]
    {chi: DirichletCharacter Complex q} (hchi: DirichletCharacter.IsPrimitive chi):
    Complex.normSq (gaussSum chi ZMod.stdAddChar)=(q: Real):= by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using bF189 hchi
end bF0.LargeSieve
end
end

section
namespace bF0.LargeSieve
private def bF110 {q: Nat} (a: (ZMod q)ˣ): Rat:=
  (a.val.val: Rat)/(q: Rat)
theorem bF308 {q: Nat} [NeZero q] (a: (ZMod q)ˣ):
    Nat.Coprime a.val.val q:= by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit

theorem bF464 {q: Nat} [NeZero q] (a: (ZMod q)ˣ):
    (bF110 a).den= q:= by
  have hqInt: (0: Int)< q:= by exact_mod_cast NeZero.pos q
  have hcInt: Nat.Coprime (a.val.val: Int).natAbs (q: Int).natAbs:= by
    change Nat.Coprime a.val.val q
    exact bF308 a
  have hden: ((bF110 a).den: Int)=(q: Int):= by
    simpa [bF110] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
theorem bF401 {q: Nat} [NeZero q] (a: (ZMod q)ˣ):
    (bF110 a).num=(a.val.val: Int):= by
  have hqInt: (0: Int)< q:= by exact_mod_cast NeZero.pos q
  have hcInt: Nat.Coprime (a.val.val: Int).natAbs (q: Int).natAbs:= by
    change Nat.Coprime a.val.val q
    exact bF308 a
  simpa [bF110] using Rat.num_div_eq_of_coprime hqInt hcInt
private def fareyValue {Q: Nat} (i: (Sigma fun q: {q: Nat // q∈ Finset.Icc 1 Q} =>(ZMod q.1)ˣ)): Rat:=
  bF110 i.2
theorem bF441 {Q: Nat} (i: (Sigma fun q: {q: Nat // q∈ Finset.Icc 1 Q} =>(ZMod q.1)ˣ)):
    (fareyValue i).den= i.1.1:= by
  let _: NeZero i.1.1:=⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact bF464 i.2

theorem bF420 (Q: Nat):
    Function.Injective (fareyValue (Q:= Q)):= by
  intro x y hxy
  have hxpos: 0< x.1.1:=(Finset.mem_Icc.mp x.1.2).1
  have hypos: 0< y.1.1:=(Finset.mem_Icc.mp y.1.2).1
  let _: NeZero x.1.1:=⟨hxpos.ne'⟩
  let _: NeZero y.1.1:=⟨hypos.ne'⟩
  have hq: x.1.1= y.1.1:= by
    calc
      x.1.1=(fareyValue x).den:=(bF441 x).symm
      _=(fareyValue y).den:= congrArg Rat.den hxy
      _= y.1.1:= bF441 y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr: q= r:= Subtype.ext hq
          subst r
          have hnum: (a.val.val: Int)=(b.val.val: Int):= by
            calc
              (a.val.val: Int)=(bF110 a).num:=(bF401 a).symm
              _=(bF110 b).num:= congrArg Rat.num hxy
              _=(b.val.val: Int):= bF401 b
          have habNat: a.val.val= b.val.val:= Int.ofNat_inj.mp hnum
          have habZMod: a.val= b.val:= ZMod.val_injective q.1 habNat
          have hab: a= b:= Units.ext habZMod
          subst b
          rfl
end bF0.LargeSieve
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace bF0.LargeSieve
private def bF347 (x: Real): Complex:=
  circleMap 0 1 (2* Real.pi* x)
end bF0.LargeSieve
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators
namespace bF0.LargeSieve
private def bF435 (Q: Nat): Finset ((Sigma fun q: {q: Nat // q∈ Finset.Icc 1 Q} =>(ZMod q.1)ˣ)):=
  (Icc 1 Q).attach.sigma fun q => by
    letI: Fintype (ZMod q.1)ˣ:= Fintype.ofFinite _
    exact Finset.univ
end bF0.LargeSieve
end
end

section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace bF0.LargeSieve
noncomputable local instance characterReductionUnitFintype
    (q: Nat): Fintype (ZMod q)ˣ:=
  Fintype.ofFinite _
theorem bF256 {q: Nat} [NeZero q]
    (n: Int) (u: (ZMod q)ˣ):
    bF347 ((n: Real)*(bF110 u: Real))=
      ZMod.stdAddChar ((n: ZMod q)*(u: ZMod q)):= by
  rw [show (n: ZMod q)*(u: ZMod q)=
    (n* u.val.val: Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [bF347,circleMap_zero]
  unfold bF110
  push_cast
  field_simp [NeZero.ne q]
theorem bF366 {q: Nat} [NeZero q]
    (chi: DirichletCharacter Complex q) (f: ZMod q -> Complex):
    ∑ u: (ZMod q)ˣ,chi (u: ZMod q)* f u=
      ∑ x: ZMod q,chi x* f x:= by
  classical
  let s: Finset (ZMod q):= Finset.univ.filter IsUnit
  have hunits: (∑ u: (ZMod q)ˣ,chi (u: ZMod q)* f u)=
      ∑ x∈ s,chi x* f x:= by
    apply Finset.sum_bij (s:=(Finset.univ: Finset (ZMod q)ˣ))
      (t:= s) (fun u hu =>(u: ZMod q))
    · intro u hu
      simp [s,u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit: IsUnit x:= by simpa [s] using hx
      exact ⟨hxunit.unit,Finset.mem_univ _,hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit: ¬IsUnit x:= by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit,zero_mul]
private def bF38 (a: Int -> Complex) (M: Int) (N q: Nat)
    [NeZero q] (u: (ZMod q)ˣ): Complex:=
  ∑ n∈ Ioc M (M+(N: Int)),
    a n* ZMod.stdAddChar ((n: ZMod q)*(u: ZMod q))
theorem bF259 {q: Nat} [NeZero q]
    {chi: DirichletCharacter Complex q} (hchi: DirichletCharacter.IsPrimitive chi)
    (a: Int -> Complex) (M: Int) (N: Nat):
    gaussSum chi⁻¹ ZMod.stdAddChar* bF27 a M N q chi=
      bF51 (bF38 a M N q) chi⁻¹:= by
  classical
  have hchiInv: DirichletCharacter.IsPrimitive chi⁻¹:= by
    rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n: Int):
      ∑ u: (ZMod q)ˣ,
          chi⁻¹ (u: ZMod q)*
            ZMod.stdAddChar ((n: ZMod q)*(u: ZMod q))=
        chi (n: ZMod q)* gaussSum chi⁻¹ ZMod.stdAddChar:= by
    calc
      _= ∑ x: ZMod q,
          chi⁻¹ x* ZMod.stdAddChar ((n: ZMod q)* x):=
        bF366 chi⁻¹ _
      _= gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n: ZMod q)):= by
        simp only [gaussSum,AddChar.mulShift_apply]
      _= _:= by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n: ZMod q))
  unfold bF27 bF51 bF38
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar*(a n* chi (n: ZMod q))=
        a n*(chi (n: ZMod q)* gaussSum chi⁻¹ ZMod.stdAddChar):= by ring
    _= a n* ∑ u: (ZMod q)ˣ,
        chi⁻¹ (u: ZMod q)* ZMod.stdAddChar ((n: ZMod q)*(u: ZMod q)):= by
      rw [hshift n]
    _= ∑ u: (ZMod q)ˣ,
        a n*(chi⁻¹ (u: ZMod q)*
          ZMod.stdAddChar ((n: ZMod q)*(u: ZMod q))):= by
      rw [Finset.mul_sum]
    _= ∑ u: (ZMod q)ˣ,
        a n* ZMod.stdAddChar ((n: ZMod q)*(u: ZMod q))*
          chi⁻¹ (u: ZMod q):= by
      apply Finset.sum_congr rfl
      intro u hu
      ring
theorem bF320 {q: Nat} [NeZero q]
    {chi: DirichletCharacter Complex q} (hchi: DirichletCharacter.IsPrimitive chi):
    ‖gaussSum chi ZMod.stdAddChar‖ ^2=(q: Real):= by
  rw [← Complex.normSq_eq_norm_sq]
  exact bF336 hchi

theorem bF222 {q: Nat} [NeZero q]
    {chi: DirichletCharacter Complex q} (hchi: DirichletCharacter.IsPrimitive chi)
    (a: Int -> Complex) (M: Int) (N: Nat):
    (q: Real)* ‖bF27 a M N q chi‖ ^2=
      ‖bF51 (bF38 a M N q) chi⁻¹‖ ^2:= by
  have hchiInv: DirichletCharacter.IsPrimitive chi⁻¹:= by
    rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q: Real)* ‖bF27 a M N q chi‖ ^2=
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^2*
          ‖bF27 a M N q chi‖ ^2:= by
      rw [bF320 hchiInv]
    _= ‖gaussSum chi⁻¹ ZMod.stdAddChar* bF27 a M N q chi‖ ^2:= by
      rw [norm_mul]
      ring
    _= _:= by
      rw [bF259 hchi a M N]
theorem bF457 (q: Nat) (f: DirichletCharacter Complex q -> Real):
    ∑ chi∈ bF9 q,f chi⁻¹=
      ∑ chi∈ bF9 q,f chi:= by
  classical
  apply Finset.sum_bij (s:= bF9 q) (t:= bF9 q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive: DirichletCharacter.IsPrimitive chi:= by
      simpa [bF9] using hchi
    have hinv: DirichletCharacter.IsPrimitive chi⁻¹:= by
      rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [bF9] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive: DirichletCharacter.IsPrimitive psi:= by
        simpa [bF9] using hpsi
      have hinv: DirichletCharacter.IsPrimitive psi⁻¹:= by
        rw [DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [bF9] using hinv
    · simp
  · intro chi hchi
    rfl
theorem bF162 {q: Nat} [NeZero q]
    (a: Int -> Complex) (M: Int) (N: Nat):
    ((q: Real)/(q.totient: Real))*
        ∑ chi∈ bF9 q,
          ‖bF27 a M N q chi‖ ^2 <=
      ∑ u: (ZMod q)ˣ, ‖bF38 a M N q u‖ ^2:= by
  classical
  let b: (ZMod q)ˣ -> Complex:= bF38 a M N q
  let S: Real:= ∑ chi∈ bF9 q,
    ‖bF27 a M N q chi‖ ^2
  let E: Real:= ∑ u: (ZMod q)ˣ, ‖b u‖ ^2
  have hscaled: (q: Real)* S=
      ∑ chi∈ bF9 q, ‖bF51 b chi⁻¹‖ ^2:= by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive: DirichletCharacter.IsPrimitive chi:= by
      simpa [bF9] using hchi
    exact bF222 hprimitive a M N
  have hinv:
      (∑ chi∈ bF9 q, ‖bF51 b chi⁻¹‖ ^2)=
        ∑ chi∈ bF9 q, ‖bF51 b chi‖ ^2:= by
    exact bF457 q (fun chi => ‖bF51 b chi‖ ^2)
  have hparseval:
      ∑ chi∈ bF9 q, ‖bF51 b chi‖ ^2 <=
        (q.totient: Real)* E:= by
    simpa [E] using bF283 b
  have hcore: (q: Real)* S <=(q.totient: Real)* E:= by
    rw [hscaled,hinv]
    exact hparseval
  have hphi: 0<(q.totient: Real):= by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q: Real)/(q.totient: Real))* S <= E
  calc
    ((q: Real)/(q.totient: Real))* S=
        ((q: Real)* S)/(q.totient: Real):= by ring
    _ <=((q.totient: Real)* E)/(q.totient: Real):= by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _= E:= by field_simp
theorem bF269 {Q: Nat} (f: (Sigma fun q: {q: Nat // q∈ Finset.Icc 1 Q} =>(ZMod q.1)ˣ) -> Real):
    ∑ i∈ bF435 Q,f i=
      ∑ q∈(Icc 1 Q).attach, ∑ u: (ZMod q.1)ˣ,f ⟨q,u⟩ := by
  unfold bF435
  rw [Finset.sum_sigma]
private def bF101 (a: Int -> Complex) (M: Int) (N q: Nat): Real:=
  if hq: q=0 then 0 else
    letI: NeZero q:=⟨hq⟩
    ∑ u: (ZMod q)ˣ, ‖bF38 a M N q u‖ ^2
theorem bF225 {q: Nat} [NeZero q]
    (a: Int -> Complex) (M: Int) (N: Nat):
    bF101 a M N q=
      ∑ u: (ZMod q)ˣ, ‖bF38 a M N q u‖ ^2:= by
  simp [bF101,NeZero.ne q]
end bF0.LargeSieve
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.bF39
open ArithmeticFunction
private def truncateLE {R: Type*} [Zero R] (a: ArithmeticFunction R)
    (cutoff: Nat): ArithmeticFunction R:=
  ⟨fun n => if n <= cutoff then a n else 0,by simp⟩
@[simp]
theorem bF137 {R: Type*} [Zero R]
    (a: ArithmeticFunction R) (cutoff n: Nat):
    truncateLE a cutoff n= if n <= cutoff then a n else 0:= rfl
private def moebiusHead (v: Nat): ArithmeticFunction Real:=
  truncateLE (ArithmeticFunction.moebius: ArithmeticFunction Real) v
end bF0.bF39
end
end

section
open scoped Classical
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF40
end bF0.bF40
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.bF402
end bF0.bF402
end
end

section
open Finset
namespace bF0
theorem bF214 {N:ℕ} [NeZero N]
    (chi: DirichletCharacter ℂ N) (hchi: chi≠1):
    ∑ n∈ range N,chi n=0:= by
  calc
    ∑ n∈ range N,chi n= ∑ a: ZMod N,chi a:= by
      refine Finset.sum_bij (s:= range N) (t:= univ)
        (f:= fun n:ℕ => chi n) (g:= fun a: ZMod N => chi a)
        (fun n _hn =>(n: ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval:= congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val,mem_range.mpr a.val_lt,a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _=0:= chi.sum_eq_zero_of_ne_one hchi
end bF0
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.DirichletCharacter
theorem bF207 {N: Nat} [NeZero N]
    (chi: _root_.DirichletCharacter Complex N) (hchi: chi≠1):
    chi.primitiveCharacter≠1:= by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter,hprimitive]
  simp
end bF0.DirichletCharacter
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0
end bF0
end

section
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
namespace bF0.bF40
end bF0.bF40
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF40
end bF0.bF40
end

section
namespace bF0.bF402
section
end
end bF0.bF402
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF40
end bF0.bF40
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
open scoped Classical
namespace bF0.DirichletCharacter
theorem bF200 {N: Nat} [NeZero N]:
    (Finset.univ.erase (1: _root_.DirichletCharacter Complex N)).card+1= N.totient:= by
  have hCard:= Finset.card_erase_add_one
    (Finset.mem_univ (1: _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard
end bF0.DirichletCharacter
end

section
open scoped Classical
namespace bF0.DirichletCharacter
theorem bF176 {N: Nat} [NeZero N]:
    ((LargeSieve.bF9 N).erase 1).card <= N.totient:= by
  calc
    ((LargeSieve.bF9 N).erase 1).card <=
        (Finset.univ.erase (1: _root_.DirichletCharacter Complex N)).card:=
      Finset.card_le_card (Finset.erase_subset_erase 1
        (Finset.subset_univ (LargeSieve.bF9 N)))
    _ <=(Finset.univ.erase (1: _root_.DirichletCharacter Complex N)).card+1:=
      Nat.le_succ _
    _= N.totient:= bF200
end bF0.DirichletCharacter
end

section
universe u
namespace bF0.bF11
end bF0.bF11
end

section
open scoped Classical
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0
end bF0
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.DirichletCharacter
theorem bF156 {d e N: Nat} [NeZero N]
    (hd: Dvd.dvd d N) (he: Dvd.dvd e N)
    (chi: _root_.DirichletCharacter Complex d) (psi: _root_.DirichletCharacter Complex e)
    (hchi: chi.IsPrimitive) (hpsi: psi.IsPrimitive)
    (h: _root_.DirichletCharacter.changeLevel hd chi=
      _root_.DirichletCharacter.changeLevel he psi):
    (Sigma.mk d chi: Sigma (fun q: Nat => _root_.DirichletCharacter Complex q))=
      Sigma.mk e psi:= by
  have hConductor:= congrArg
    (fun eta: _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar:= _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem bF175 {d N: Nat} [NeZero N]
    (hd: Dvd.dvd d N) (chi: _root_.DirichletCharacter Complex d)
    (hchi: chi.IsPrimitive):
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter:
        Sigma (fun q: Nat => _root_.DirichletCharacter Complex q))= Sigma.mk d chi:= by
  exact bF156
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
end bF0.DirichletCharacter
end

section
open scoped Classical
namespace bF0.DirichletCharacter
theorem bF136 {N: Nat} [NeZero N]
    (F: (q: Nat) -> _root_.DirichletCharacter Complex q -> Real):
    Finset.sum (Finset.univ.erase (1: _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter)=
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.bF9 q).erase 1) (F q)):= by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar:=(Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact bF156 _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (bF207 chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z: Sigma (fun q: Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (bF175
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end bF0.DirichletCharacter
end

section
namespace bF0.bF40
end bF0.bF40
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
open scoped Classical
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
open scoped Classical
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
namespace bF0.DirichletCharacter
theorem bF264 (N n: Nat):
    (1: _root_.DirichletCharacter Complex N) (n: ZMod N)=
      if Nat.Coprime n N then 1 else 0:= by
  by_cases h: Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1: _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
end bF0.DirichletCharacter
end

section
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
namespace bF0.DirichletCharacter
end bF0.DirichletCharacter
end

section
namespace bF0.bF11
end bF0.bF11
end

section
open scoped Classical
namespace bF0.bF2
end bF0.bF2
end

section
open scoped Classical
namespace bF0.bF2
end bF0.bF2
end

section
open scoped Classical
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
end bF0.bF2
end

section
namespace bF0.bF2
section
end
end bF0.bF2
end

section
namespace bF0.bF11
end bF0.bF11
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
end bF0.bF6
end

section
namespace bF0.bF6
section
end
end bF0.bF6
end

section
namespace bF0
section
end
end bF0
end

section
open Finset Real
open scoped BigOperators
namespace TwinH2.bF25
section
end
end TwinH2.bF25
end

section
open Filter Finset
open scoped BigOperators
namespace TwinH2.bF25
section
end
section
end
section

private theorem bF267 (u v:ℝ):
    bF19 u v=(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime:= by
  classical
  ext p
  simp only [bF19,bF241,Finset.mem_sdiff,mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,hv⟩,hprime⟩,hu⟩
    exact ⟨⟨lt_of_not_ge (fun h => hu ⟨⟨hp,h⟩,hprime⟩),hv⟩,hprime⟩
  · rintro ⟨⟨hu,hv⟩,hprime⟩
    exact ⟨⟨⟨hprime.pos,hv⟩,hprime⟩,fun h =>(not_le_of_gt hu) h.1.2⟩

/-- The actually available uniform centered prime interval, with the original
    order of the residue and positivity quantifiers. No effective SW is inferred. -/
private theorem bF248 (hInput: TailSharedZero.Interval185)
    {A:ℝ} (hA: 1≤ A):
    ∃ C:ℝ,0< C∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T≤ u→ u≤ v→ v≤2*T→
      ∀ q:ℕ,0< q→ ∀ r:ℕ,r.Coprime q→
      |∑ p∈ bF19 u v,classDefect q r p| ≤ C*T/(Real.log T)^A:= by
  obtain ⟨C,hC,h⟩ := hInput A hA
  refine ⟨C,hC,h.mono ?_⟩
  intro T hT u v hTu huv hvT q hq r hr
  rw [bF267]
  simpa only [classDefect] using hT u v hTu huv hvT q r hq hr

theorem bF299 (hInput: TailSharedZero.Interval185) {A:ℝ} (hA: 1≤ A):
    ∃ C:ℝ,0< C∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T≤ u→ u≤ v→ v≤2*T→
      ∀ q d:ℕ,0< q→0< d→ ∀ r:ℕ,r.Coprime q→
      |∑ p∈(bF19 u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:= by
  obtain ⟨C,hC,hinterval⟩ :=(bF248 hInput) hA
  refine ⟨C+1,by linarith, ?_⟩
  filter_upwards [hinterval,eventually_ge_atTop (3:ℝ),
    bF315 A (by norm_num: (0:ℝ)<1)] with T hT hT3 hlog
  intro u v hTu huv hvT q d hq hd r hr
  have hlogT: 0<(Real.log T)^A:=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hbase: 1≤ T/(Real.log T)^A:= by
    apply (le_div_iff₀ hlogT).2
    simpa only [one_mul,Real.rpow_one] using hlog
  have hτ: (1:ℝ)≤ d.divisors.card:= by exact_mod_cast bF454 hd.ne'
  have hω: (d.primeFactors.card:ℝ)≤ d.divisors.card:= by
    exact_mod_cast bF221 hd.ne'
  have he:= bF391 (bF19 u v)
    (fun p hp => bF419 (Finset.mem_sdiff.mp hp).1) hq hd.ne' r
  have hc:= hT u v hTu huv hvT q hq r hr
  calc
    _≤ |∑ p∈ bF19 u v,classDefect q r p| + d.primeFactors.card:= he
    _≤ C*T/(Real.log T)^A+(d.divisors.card:ℝ):= add_le_add hc hω
    _≤ C*(T/(Real.log T)^A)*(d.divisors.card:ℝ)+
        (T/(Real.log T)^A)*(d.divisors.card:ℝ):= by
      apply add_le_add
      · have hmul:= mul_le_mul_of_nonneg_left hτ
          (mul_nonneg hC.le (by linarith: 0≤ T/(Real.log T)^A))
        simpa only [mul_one,mul_div_assoc] using hmul
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase
          (Nat.cast_nonneg d.divisors.card)
    _=(C+1)*T*(d.divisors.card:ℝ)/(Real.log T)^A:= by ring
end
section
theorem bF181 (hInput: TailSharedZero.Interval185) (A:ℝ):
    ∃ C:ℝ,0< C∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T≤ u→ u≤ v→ v≤2*T→
      ∀ q d:ℕ,0< q→0< d→ ∀ r:ℕ,r.Coprime q→
      |∑ p∈(bF19 u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:= by
  obtain ⟨C,hC,h⟩ :=bF299 hInput (A:= max 1 A) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (3:ℝ)] with T hT hlog hT3
  intro u v hTu huv hvT q d hq hd r hr
  have hp: (Real.log T)^A≤(Real.log T)^(max 1 A):=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  exact (hT u v hTu huv hvT q d hq hd r hr).trans
    (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith: 0< Real.log T) A) hp)
end
section
theorem bF202 (hInput: TailSharedZero.Interval185) (A:ℝ):
    ∃ C:ℝ,0< C∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T≤ u→ u≤ v→ v≤2*T→
      ∀ q d:ℕ,0< q→0< d→ ∀ r:ℕ,r.Coprime q→
      ‖∑ p∈(bF19 u v).filter (fun p => p.Coprime d),
          (classDefect q r p:ℂ)‖ ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:= by
  obtain ⟨C,hC,h⟩ :=(bF181 hInput) A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro u v hTu huv hvT q d hq hd r hr
  simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using
    hT u v hTu huv hvT q d hq hd r hr
end
end TwinH2.bF25
end

section
open Filter Finset
open scoped BigOperators
namespace TwinH2.bF25
theorem bF312 (s: Finset ℕ) {q:ℕ} (hq: 0< q)
    (χ: DirichletCharacter ℂ q) (hχ: χ≠1):
    (∑ p∈ s,χ (p: ZMod q))=
      ∑ r∈ range q,χ (r: ZMod q)*
        ∑ p∈ s,(classDefect q r p:ℂ):= by
  classical
  letI: NeZero q:=⟨hq.ne'⟩
  have hz: (∑ r∈ range q,χ (r: ZMod q))=0:=
    bF0.bF214 χ hχ
  have he (p:ℕ):
      (∑ r∈ range q,χ (r: ZMod q)*
        (classDefect q r p:ℂ))= χ (p: ZMod q):= by
    have hi:
        (∑ r∈ range q,χ (r: ZMod q)*
          (if p % q= r % q then (1:ℂ) else 0))= χ (p: ZMod q):= by
      calc
        _= ∑ r∈ range q,if r= p % q then χ (r: ZMod q) else 0:= by
          apply sum_congr rfl
          intro r hr
          have hrmod: r % q= r:= Nat.mod_eq_of_lt (mem_range.mp hr)
          rw [hrmod]
          by_cases hp: r= p % q
          · simp [hp]
          · simp [hp,Ne.symm hp]
        _= χ ((p % q:ℕ): ZMod q):= by
          simp [Nat.mod_lt _ hq]
        _= χ (p: ZMod q):= by simp
    simp only [classDefect,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_natCast,apply_ite,Complex.ofReal_one,
      Complex.ofReal_zero]
    simp_rw [mul_sub]
    rw [sum_sub_distrib,hi, ← sum_mul,hz,zero_mul,sub_zero]
  calc
    _= ∑ p∈ s, ∑ r∈ range q,
        χ (r: ZMod q)*(classDefect q r p:ℂ):= by
      apply sum_congr rfl
      intro p _
      exact (he p).symm
    _= ∑ r∈ range q, ∑ p∈ s,
        χ (r: ZMod q)*(classDefect q r p:ℂ):= sum_comm
    _= _:= by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
theorem bF249 (s: Finset ℕ) {q:ℕ} (hq: 0< q)
    (χ: DirichletCharacter ℂ q) (hχ: χ≠1) {K:ℝ} (hK: 0≤ K)
    (hres: ∀ r:ℕ,r.Coprime q→
      ‖∑ p∈ s,(classDefect q r p:ℂ)‖ ≤ K):
    ‖∑ p∈ s,χ (p: ZMod q)‖ ≤(q:ℝ)*K:= by
  classical
  rw [bF312 s hq χ hχ]
  calc
    _≤ ∑ r∈ range q, ‖χ (r: ZMod q)*
        ∑ p∈ s,(classDefect q r p:ℂ)‖ := norm_sum_le _ _
    _≤ ∑ _r∈ range q,K:= by
      apply sum_le_sum
      intro r _
      by_cases hr: r.Coprime q
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hres r hr)
      · have hzero: χ (r: ZMod q)=0:=
          χ.map_nonunit (fun hu => hr ((ZMod.isUnit_iff_coprime r q).mp hu))
        simpa only [hzero,zero_mul,norm_zero] using hK
    _= _:= by simp
section
theorem bF174 (hInput: TailSharedZero.Interval185) (A B:ℝ):
    ∃ C:ℝ,0< C∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T≤ u→ u≤ v→ v≤2*T→
      ∀ q d:ℕ,0< q→0< d→(q:ℝ)≤(Real.log T)^B→
      ∀ χ: DirichletCharacter ℂ q,χ≠1→
      ‖∑ p∈(bF19 u v).filter (fun p => p.Coprime d),
          χ (p: ZMod q)‖ ≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^A:= by
  obtain ⟨C,hC,he⟩ :=(bF202 hInput) (A+B)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with T hT hT3
  intro u v hTu huv hvT q d hq hd hqB χ hχ
  have hTpos: 0< T:= by linarith
  have hlog: 0< Real.log T:= Real.log_pos (by linarith)
  have hA: 0<(Real.log T)^A:= Real.rpow_pos_of_pos hlog _
  have hB: 0<(Real.log T)^B:= Real.rpow_pos_of_pos hlog _
  have hK: 0≤ C*T*(d.divisors.card:ℝ)/(Real.log T)^(A+B):= by positivity
  calc
    _≤(q:ℝ)*(C*T*(d.divisors.card:ℝ)/(Real.log T)^(A+B)):=
      bF249 _ hq χ hχ hK
        (fun r hr => hT u v hTu huv hvT q d hq hd r hr)
    _≤(Real.log T)^B*
        (C*T*(d.divisors.card:ℝ)/(Real.log T)^(A+B)):=
      mul_le_mul_of_nonneg_right hqB hK
    _= _:= by
      rw [Real.rpow_add hlog]
      field_simp
end
section
theorem bF282 (hInput: TailSharedZero.Interval185) (A B:ℝ):
    ∃ C:ℝ,0< C∧ ∀ᶠ T:ℝ in atTop,
      ∀ u v:ℝ,T≤ u→ u≤ v→ v≤2*T→
      ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log T)^B→
      ∀ χ: DirichletCharacter ℂ q,χ≠1→
      ‖∑ p∈ bF19 u v,χ (p: ZMod q)‖ ≤
        C*T/(Real.log T)^A:= by
  obtain ⟨C,hC,he⟩ :=(bF174 hInput) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with T hT
  intro u v hTu huv hvT q hq hqB χ hχ
  simpa using hT u v hTu huv hvT q 1 hq (by norm_num) hqB χ hχ
end
end TwinH2.bF25
end

section
noncomputable section
open Finset Real
open scoped BigOperators
open bF0.LargeSieve
open bF0.bF40
namespace TwinH2.bF96
private def coprimeMask (a:ℕ→ ℂ) (k:ℕ) (n:ℕ):ℂ:=
  if n.Coprime k then a n else 0
end TwinH2.bF96
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open bF0.LargeSieve
open bF0.bF40
namespace TwinH2.bF96
theorem bF413 (q k n:ℕ) (chi: DirichletCharacter ℂ q):
    DirichletCharacter.changeLevel (dvd_mul_right q k) chi (n: ZMod (q* k))=
      if n.Coprime k then chi (n: ZMod q) else 0:= by
  by_cases hnk: n.Coprime k
  · rw [if_pos hnk]
    by_cases hnq: n.Coprime q
    · have hh:= DirichletCharacter.changeLevel_eq_cast_of_dvd' chi
        (dvd_mul_right q k) (Nat.isCoprime_iff_coprime.mpr (hnq.mul_right hnk))
      simpa only [Int.cast_natCast] using hh
    · have hqzero: chi (n: ZMod q)=0:=
        chi.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
      have hfull: ¬ n.Coprime (q* k):= fun h => hnq (h.of_dvd_right (dvd_mul_right q k))
      rw [hqzero]
      exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
        (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
  · rw [if_neg hnk]
    have hfull: ¬ n.Coprime (q* k):= fun h => hnk (h.of_dvd_right (dvd_mul_left k q))
    exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
theorem bF155 (a:ℕ→ ℂ) (M q k:ℕ)
    (chi: DirichletCharacter ℂ q):
    bF43 a M (q* k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi)=
      bF43 (coprimeMask a k) M q chi:= by
  unfold bF43 bF27 bF62
  apply sum_congr rfl
  intro n hn
  have hn0: 0≤ n:= le_of_lt (mem_Ioc.mp hn).1
  have hcast (d:ℕ): (n.toNat: ZMod d)=(n: ZMod d):= by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn0]
  rw [← hcast (q* k), ← hcast q,bF413]
  unfold coprimeMask
  split_ifs <;> simp
theorem bF348 (a b:ℕ→ ℂ) (M N q k:ℕ)
    (chi: DirichletCharacter ℂ q):
    bF44 a b M N (q* k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi)=
      bF44 (coprimeMask a k) (coprimeMask b k) M N q chi:= by
  unfold bF44
  rw [bF155,bF155]
theorem bF236 (a b:ℕ→ ℂ) (M N:ℕ)
    {d q:ℕ} (hd: d∣ q) (hq: 0< q) (chi: DirichletCharacter ℂ d):
    bF44 a b M N q (DirichletCharacter.changeLevel hd chi)=
      bF44 (coprimeMask a (q/ d)) (coprimeMask b (q/ d))
        M N d chi:= by
  have hdpos: 0< d:= Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨k,rfl⟩ := hd
  simpa only [Nat.mul_div_cancel_left _ hdpos] using
    bF348 a b M N d k chi
theorem bF219 (a b:ℕ→ ℂ) (M N q:ℕ)
    (hq: 0< q):
    (∑ chi∈(univ: Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bF44 a b M N q chi‖)=
      ∑ d∈ q.divisors, ∑ chi∈(bF9 d).erase 1,
        ‖bF44 (coprimeMask a (q/ d)) (coprimeMask b (q/ d))
          M N d chi‖ := by
  letI: NeZero q:=⟨hq.ne'⟩
  let F:= fun (d:ℕ) (chi: DirichletCharacter ℂ d) =>
    ‖bF44 (coprimeMask a (q/ d)) (coprimeMask b (q/ d))
      M N d chi‖
  calc
    _= ∑ chi∈(univ: Finset (DirichletCharacter ℂ q)).erase 1,
        F chi.conductor chi.primitiveCharacter:= by
      refine sum_congr ?_ ?_
      · ext chi
        simp only [mem_erase]
      intro chi hchi
      dsimp only [F]
      rw [← bF236 a b M N chi.conductor_dvd_level hq,
        chi.changeLevel_primitiveCharacter]
    _= _:= bF0.DirichletCharacter.bF136 F
end TwinH2.bF96
end
end

section
noncomputable section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
private def WCompatible (q r n₁ n₂:ℕ): Prop:=
  n₁.Coprime q∧ n₂.Coprime r∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂:ℕ): Decidable (WCompatible q r n₁ n₂):=
  inferInstanceAs (Decidable (n₁.Coprime q∧ n₂.Coprime r∧ Nat.ModEq (q.gcd r) n₁ n₂))
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
private def bF15 (δ:ℕ): Finset ℕ:=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)
theorem bF138 (δ:ℕ):
    (bF15 δ).card= δ.totient:= by
  simp only [bF15,Nat.totient_eq_card_coprime,Nat.coprime_comm]
private def bF18 (N: Finset ℕ) (β:ℕ→ ℝ) (q δ b:ℕ):ℝ:=
  ∑ n∈ N,if n.Coprime q∧ Nat.ModEq δ n b then β n else 0
theorem bF55 {δ n:ℕ}
    (hδ: 0< δ) (hn: n.Coprime δ) (z:ℝ):
    (∑ b∈ bF15 δ,if Nat.ModEq δ n b then z else 0)= z:= by
  have hm: n % δ∈ bF15 δ:= by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ=1
    rw [(Nat.mod_modEq n δ).gcd_eq,hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb':= Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he': n % δ= b:= by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim
theorem bF60 (N: Finset ℕ) (β:ℕ→ ℝ)
    {q δ:ℕ} (hδ: 0< δ) (hdq: δ∣ q):
    (∑ b∈ bF15 δ,bF18 N β q δ b)=
      coprimeMass N β q:= by
  unfold bF18 coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn: n.Coprime q
  · have hn':= hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn,true_and,if_true]
    exact bF55 hδ (hn'.of_dvd_right hdq) _
  · simp [hn]
theorem bF228 {q r n₁ n₂:ℕ}
    (hq: 0< q) (z₁ z₂:ℝ):
    (∑ b∈ bF15 (q.gcd r),
      (if n₁.Coprime q∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0)*
      (if n₂.Coprime r∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0))=
        if WCompatible q r n₁ n₂ then z₁* z₂ else 0:= by
  classical
  by_cases h₁: n₁.Coprime q
  · by_cases h₂: n₂.Coprime r
    · have h₁':= h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible,Nat.Coprime,h₁,h₂,true_and]
      by_cases hc: Nat.ModEq (q.gcd r) n₁ n₂
      · rw [if_pos hc]
        have he (b:ℕ):
            Nat.ModEq (q.gcd r) n₁ b↔ Nat.ModEq (q.gcd r) n₂ b:=
          ⟨fun h ↦ hc.symm.trans h,fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite,mul_zero]
        exact bF55 (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb: Nat.ModEq (q.gcd r) n₁ b
        · have hb': ¬Nat.ModEq (q.gcd r) n₂ b:=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂,WCompatible]
  · simp [h₁,WCompatible]
theorem bF53
    (N: Finset ℕ) (β:ℕ→ ℝ) {q r:ℕ} (hq: 0< q):
    (∑ n₁∈ N, ∑ n₂∈ N,
      if WCompatible q r n₁ n₂ then β n₁* β n₂ else 0)=
        ∑ b∈ bF15 (q.gcd r),
          bF18 N β q (q.gcd r) b*
          bF18 N β r (q.gcd r) b:= by
  classical
  simp only [bF18,Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (bF228 hq (β n₁) (β n₂)).symm
private def bF20 (N: Finset ℕ) (β:ℕ→ ℝ) (q r:ℕ):ℝ:=
  ∑ b∈ bF15 (q.gcd r),
    (bF18 N β q (q.gcd r) b -
      coprimeMass N β q/((q.gcd r).totient:ℝ))*
    (bF18 N β r (q.gcd r) b -
      coprimeMass N β r/((q.gcd r).totient:ℝ))
theorem bF73
    (N: Finset ℕ) (β:ℕ→ ℝ) {q r:ℕ} (hq: 0< q):
    (∑ b∈ bF15 (q.gcd r),
      bF18 N β q (q.gcd r) b*
      bF18 N β r (q.gcd r) b) -
        coprimeMass N β q* coprimeMass N β r/((q.gcd r).totient:ℝ)=
      bF20 N β q r:= by
  have hδ:= Nat.gcd_pos_of_pos_left r hq
  have hφ: ((q.gcd r).totient:ℝ)≠0:=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold bF20
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,bF138,
    bF60 N β hδ (Nat.gcd_dvd_left q r),
    bF60 N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.bF25 TwinH2.Dispersion
open MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.Linnik
private def bF116 (M:ℝ) (d1 d2 n1 n2:ℕ):ℝ:=
  (M*bF4/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
private def bF12 (M:ℝ) (d1 d2 n1 n2:ℕ):ℝ:=
  if n1.Coprime d1∧ n2.Coprime d2 then bF116 M d1 d2 n1 n2 else 0
end TwinH2.Linnik
end
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open bF0.LargeSieve
open bF1.LargeSieve
private theorem bF389 (z δ:ℝ)
    (h: ∀ k:ℤ,δ≤ |z-(k:ℝ)|): δ≤ distToInt z:= by
  unfold distToInt
  apply le_min
  · have he: z-(⌊z⌋:ℝ)= Int.fract z:= rfl
    simpa only [he,abs_of_nonneg (Int.fract_nonneg z)] using h ⌊z⌋
  · have he: z-((⌊z⌋+1:ℤ):ℝ)= -(1-Int.fract z):= by
      push_cast
      unfold Int.fract
      ring
    simpa only [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one z).le)]
      using h (⌊z⌋+1)
theorem bF384 {u V v₁ v₂ a₁ a₂:ℕ}
    (hu: 0< u) (hV: 0< V) (hv₁: 0< v₁) (hv₂: 0< v₂)
    (hv₁V: v₁≤ V) (hv₂V: v₂≤ V)
    (ha₁: a₁< u*v₁) (ha₂: a₂< u*v₂)
    (hne: (a₁:ℝ)/((u:ℝ)*v₁)≠(a₂:ℝ)/((u:ℝ)*v₂)):
    1/((u:ℝ)*(V:ℝ)^2)≤
      distToInt ((a₁:ℝ)/((u:ℝ)*v₁)-(a₂:ℝ)/((u:ℝ)*v₂)):= by
  have huR: 0<(u:ℝ):= by exact_mod_cast hu
  have hVR: 0<(V:ℝ):= by exact_mod_cast hV
  have hv₁R: 0<(v₁:ℝ):= by exact_mod_cast hv₁
  have hv₂R: 0<(v₂:ℝ):= by exact_mod_cast hv₂
  let x:ℝ:=(a₁:ℝ)/((u:ℝ)*v₁)
  let y:ℝ:=(a₂:ℝ)/((u:ℝ)*v₂)
  have hx0: 0≤ x:= by dsimp [x]; positivity
  have hy0: 0≤ y:= by dsimp [y]; positivity
  have hx1: x<1:= by
    apply (div_lt_one (mul_pos huR hv₁R)).2
    exact_mod_cast ha₁
  have hy1: y<1:= by
    apply (div_lt_one (mul_pos huR hv₂R)).2
    exact_mod_cast ha₂
  change 1/((u:ℝ)*(V:ℝ)^2)≤ distToInt (x-y)
  apply bF389
  intro k
  let z:ℤ:=(a₁:ℤ)*v₂-(a₂:ℤ)*v₁-k*u*v₁*v₂
  have he: (x-y-(k:ℝ))*((u:ℝ)*v₁*v₂)=(z:ℝ):= by
    dsimp [x,y,z]
    push_cast
    field_simp [huR.ne',hv₁R.ne',hv₂R.ne'] <;> ring
  have hz: z≠0:= by
    intro hz
    have hxyk: x-y=(k:ℝ):= by
      rw [hz,Int.cast_zero] at he
      have hd: (u:ℝ)*v₁*v₂≠0:= by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    have hklo: (-1:ℝ)<(k:ℝ):= by linarith
    have hkhi: (k:ℝ)<1:= by linarith
    have hkloI: (-1:ℤ)< k:= by exact_mod_cast hklo
    have hkhiI: k<(1:ℤ):= by exact_mod_cast hkhi
    have hk: k=0:= by omega
    apply hne
    change x= y
    rw [hk,Int.cast_zero] at hxyk
    exact sub_eq_zero.mp hxyk
  have hzabs: (1:ℝ)≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hd: 0<(u:ℝ)*v₁*v₂:= by positivity
  have hden: (u:ℝ)*v₁*v₂≤(u:ℝ)*(V:ℝ)^2:= by
    have hh₁: (v₁:ℝ)≤ V:= by exact_mod_cast hv₁V
    have hh₂: (v₂:ℝ)≤ V:= by exact_mod_cast hv₂V
    calc
      _=(u:ℝ)*((v₁:ℝ)*v₂):= by ring
      _≤(u:ℝ)*((V:ℝ)*V):= mul_le_mul_of_nonneg_left
        (mul_le_mul hh₁ hh₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) huR.le
      _= _:= by ring
  calc
    _≤1/((u:ℝ)*v₁*v₂):= one_div_le_one_div_of_le hd hden
    _≤ |x-y-(k:ℝ)| := by
      apply (div_le_iff₀ hd).2
      rw [← abs_of_pos hd,← abs_mul,he]
      exact hzabs
private noncomputable def bF274 (u V:ℕ): Finset ((Sigma fun q: {q: Nat // q∈ Finset.Icc 1 (u*V)} =>(ZMod q.1)ˣ)):=
  (bF435 (u*V)).filter (fun i => u∣ i.1.1)
private noncomputable def bF394 (u V:ℕ): Finset ℝ:=
  (bF274 u V).image (fun i =>(fareyValue i:ℝ))
theorem bF383 {u V:ℕ} (hu: 0< u) (hV: 0< V):
    bF163 (bF394 u V) (1/((u:ℝ)*(V:ℝ)^2)):= by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨v₁,hv₁⟩ :=(mem_filter.mp hi).2
  obtain ⟨v₂,hv₂⟩ :=(mem_filter.mp hj).2
  have hipos: 0< i.1.1:=(mem_Icc.mp i.1.2).1
  have hjpos: 0< j.1.1:=(mem_Icc.mp j.1.2).1
  letI: NeZero i.1.1:=⟨hipos.ne'⟩
  letI: NeZero j.1.1:=⟨hjpos.ne'⟩
  have hv₁pos: 0< v₁:= by
    have h:= hipos
    rw [hv₁] at h
    by_contra! hn
    have hz: v₁=0:= by omega
    simp [hz] at h
  have hv₂pos: 0< v₂:= by
    have h:= hjpos
    rw [hv₂] at h
    by_contra! hn
    have hz: v₂=0:= by omega
    simp [hz] at h
  have hv₁V: v₁≤ V:= by
    by_contra! h
    have hh:= Nat.mul_lt_mul_of_pos_left h hu
    have hiV:=(mem_Icc.mp i.1.2).2
    rw [hv₁] at hiV
    omega
  have hv₂V: v₂≤ V:= by
    by_contra! h
    have hh:= Nat.mul_lt_mul_of_pos_left h hu
    have hjV:=(mem_Icc.mp j.1.2).2
    rw [hv₂] at hjV
    omega
  have hiEq: (fareyValue i:ℝ)=(i.2.val.val:ℝ)/((u:ℝ)*v₁):= by
    unfold fareyValue bF110
    push_cast
    congr 1
    exact_mod_cast hv₁
  have hjEq: (fareyValue j:ℝ)=(j.2.val.val:ℝ)/((u:ℝ)*v₂):= by
    unfold fareyValue bF110
    push_cast
    congr 1
    exact_mod_cast hv₂
  have hai: i.2.val.val< u*v₁:= by rw [← hv₁]; exact ZMod.val_lt _
  have haj: j.2.val.val< u*v₂:= by rw [← hv₂]; exact ZMod.val_lt _
  rw [hiEq,hjEq] at hxy ⊢
  exact bF384 hu hV hv₁pos hv₂pos hv₁V hv₂V hai haj hxy
theorem bF313 {u V:ℕ} (hu: 0< u) (hV: 0< V)
    (M:ℤ) (N:ℕ) (a:ℤ→ ℂ):
    (∑ x∈ bF394 u V,
      ‖∑ n∈ Icc (M+1) (M+N),charReal ((n:ℝ)*x)*a n‖^2)≤
      bF48 N (1/((u:ℝ)*(V:ℝ)^2))*
        ∑ n∈ Icc (M+1) (M+N), ‖a n‖^2:= by
  apply bF314 M N (by positivity)
  exact bF383 hu hV
end TwinH2.bF23
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open bF0.LargeSieve
open bF1.LargeSieve
theorem bF237 (x:ℝ):
    charReal x= bF347 x:= by
  simp only [charReal,bF347,circleMap_zero,one_mul]
    <;> congr 1 <;> push_cast <;> ring
private noncomputable def bF108 (a:ℤ→ ℂ) (M:ℤ) (N:ℕ)
    {Q:ℕ} (i: (Sigma fun q: {q: Nat // q∈ Finset.Icc 1 Q} =>(ZMod q.1)ˣ)):ℂ:=
  ∑ n∈ Ioc M (M+N),charReal ((n:ℝ)*(fareyValue i:ℝ))*a n
theorem bF232 {Q q:ℕ} [NeZero q]
    (hq: q∈ Icc 1 Q) (a:ℤ→ ℂ) (M:ℤ) (N:ℕ) (z: (ZMod q)ˣ):
    bF38 a M N q z=
      bF108 a M N (⟨⟨q,hq⟩,z⟩ : (Sigma fun q: {q: Nat // q∈ Finset.Icc 1 Q} =>(ZMod q.1)ˣ)):= by
  unfold bF38 bF108 fareyValue
  apply sum_congr rfl
  intro n hn
  rw [← bF256 n z,← bF237]
  ring
theorem bF372 (u V:ℕ) (a:ℤ→ ℂ) (M:ℤ) (N:ℕ):
    (∑ q∈(Icc 1 (u*V)).filter (fun q => u∣ q),bF101 a M N q)=
      ∑ i∈ bF274 u V, ‖bF108 a M N i‖^2:= by
  simp only [bF274,sum_filter]
  rw [bF269]
  rw [← Finset.sum_attach (Icc 1 (u*V))
    (fun q => if u∣ q then bF101 a M N q else 0)]
  apply sum_congr rfl
  intro q hq
  letI: NeZero q.1:=⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  by_cases hd: u∣ q.1
  · simp only [hd,if_true]
    rw [bF225]
    apply sum_congr rfl
    intro z hz
    rw [bF232 q.2 a M N z]
  · simp [hd]
theorem bF292 {u V:ℕ} (hu: 0< u) (hV: 0< V)
    (a:ℤ→ ℂ) (M:ℤ) (N:ℕ):
    (∑ i∈ bF274 u V, ‖bF108 a M N i‖^2)≤
      bF48 N (1/((u:ℝ)*(V:ℝ)^2))*
        ∑ n∈ Ioc M (M+N), ‖a n‖^2:= by
  have h:= bF313 hu hV M N a
  have hi: Icc (M+1) (M+(N:ℤ))= Ioc M (M+(N:ℤ)):= by
    ext n
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hi] at h
  have he:
      (∑ x∈ bF394 u V,
        ‖∑ n∈ Ioc M (M+N),charReal ((n:ℝ)*x)*a n‖^2)=
      ∑ i∈ bF274 u V, ‖bF108 a M N i‖^2:= by
    unfold bF394 bF108
    apply Finset.sum_image
    intro i hi j hj hij
    apply bF420 (u*V)
    have hij': (fareyValue i:ℝ)=(fareyValue j:ℝ):= hij
    exact_mod_cast hij'
  rwa [he] at h
theorem bF293 {u V:ℕ} (hu: 0< u) (hV: 0< V)
    (a:ℤ→ ℂ) (M:ℤ) (N:ℕ):
    (∑ q∈(Icc 1 (u*V)).filter (fun q => u∣ q),
      ((q:ℝ)/(q.totient:ℝ))*
        ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2)≤
      bF48 N (1/((u:ℝ)*(V:ℝ)^2))*
        ∑ n∈ Ioc M (M+N), ‖a n‖^2:= by
  calc
    _≤ ∑ q∈(Icc 1 (u*V)).filter (fun q => u∣ q),
        bF101 a M N q:= by
      apply sum_le_sum
      intro q hq
      letI: NeZero q:=⟨Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1⟩
      rw [bF225]
      exact bF162 a M N
    _= _:= bF372 u V a M N
    _≤ _:= bF292 hu hV a M N
theorem bF275 {u V:ℕ} (hu: 0< u) (hV: 0< V)
    (a:ℤ→ ℂ) (M:ℤ) (N:ℕ):
    (∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
      (1/(q.totient:ℝ))*
        ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2)≤
      (1/((u:ℝ)*V))*(bF48 N (1/((u:ℝ)*(2*(V:ℝ))^2))*
        ∑ n∈ Ioc M (M+N), ‖a n‖^2):= by
  have huV: 0<(u:ℝ)*V:= by exact_mod_cast Nat.mul_pos hu hV
  have hsub: (Icc (u*V) (u*(2*V))).filter (fun q => u∣ q)⊆
      (Icc 1 (u*(2*V))).filter (fun q => u∣ q):= by
    intro q hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hu hV).ne').trans (mem_Icc.mp hq).1,
        (mem_Icc.mp hq).2⟩,hdiv⟩
  have hmajor (q:ℕ)
      (hq: q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q)):
      1/(q.totient:ℝ)≤(1/((u:ℝ)*V))*((q:ℝ)/(q.totient:ℝ)):= by
    have hlo: (u:ℝ)*V≤(q:ℝ):= by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    have hone: (1:ℝ)≤(q:ℝ)/((u:ℝ)*V):=
      (le_div_iff₀ huV).2 (by simpa using hlo)
    calc
      _≤((q:ℝ)/((u:ℝ)*V))/(q.totient:ℝ):=
        div_le_div_of_nonneg_right hone (Nat.cast_nonneg _)
      _= _:= by ring
  calc
    _≤ ∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
        (1/((u:ℝ)*V))*(((q:ℝ)/(q.totient:ℝ))*
          ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2):= by
      apply sum_le_sum
      intro q hq
      exact (mul_le_mul_of_nonneg_right (hmajor q hq) (by positivity)).trans_eq (by ring)
    _=(1/((u:ℝ)*V))*
        ∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
          ((q:ℝ)/(q.totient:ℝ))*
            ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2:=
      (mul_sum _ _ _).symm
    _≤(1/((u:ℝ)*V))*
        ∑ q∈(Icc 1 (u*(2*V))).filter (fun q => u∣ q),
          ((q:ℝ)/(q.totient:ℝ))*
            ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2:= by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _≤ _:= by
      have h:= bF293 hu (show 0<2*V by omega) a M N
      have hh:= mul_le_mul_of_nonneg_left h (by positivity: 0≤1/((u:ℝ)*V))
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
end TwinH2.bF23
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open bF0.LargeSieve
open bF1.LargeSieve
theorem bF262 (N:ℕ) {T:ℝ} (hT: 1≤ T):
    bF48 N (1/T)≤
      (N:ℝ)+(2*(Real.log T/Real.log 2)+14)*T:= by
  have hT0: 0< T:= lt_of_lt_of_le (by norm_num) hT
  have hlog: 0≤ Real.log T/Real.log 2:=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hc:=(Nat.ceil_lt_add_one hlog).le
  rw [bF48,one_div_one_div,div_div_eq_mul_div,div_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hT0.le)
theorem bF229 {u V:ℕ} (hu: 0< u) (hV: 0< V)
    (a:ℤ→ ℂ) (M:ℤ) (N:ℕ):
    (∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
      (1/(q.totient:ℝ))*
        ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2)≤
      ((N:ℝ)/((u:ℝ)*V)+
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14))*
        ∑ n∈ Ioc M (M+N), ‖a n‖^2:= by
  have huR: 0<(u:ℝ):= by exact_mod_cast hu
  have hVR: 0<(V:ℝ):= by exact_mod_cast hV
  have hu1: 1≤(u:ℝ):= by exact_mod_cast hu
  have hV1: 1≤(V:ℝ):= by exact_mod_cast hV
  have hT: 1≤(u:ℝ)*(2*(V:ℝ))^2:= by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hbound:= bF262 N hT
  calc
    _≤(1/((u:ℝ)*V))*
        (bF48 N (1/((u:ℝ)*(2*(V:ℝ))^2))*
          ∑ n∈ Ioc M (M+N), ‖a n‖^2):=
      bF275 hu hV a M N
    _≤(1/((u:ℝ)*V))*
        (((N:ℝ)+(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)*
          ((u:ℝ)*(2*(V:ℝ))^2))*
          ∑ n∈ Ioc M (M+N), ‖a n‖^2):= by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
    _= _:= by
      field_simp [huR.ne',hVR.ne']
      <;> ring
theorem bF216 {u V:ℕ} (hu: 0< u) (hV: 0< V)
    (a:ℤ→ ℂ) (M:ℤ) (N:ℕ)
    (ha: ∀ n∈ Ioc M (M+N), ‖a n‖ ≤1):
    (∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
      (1/(q.totient:ℝ))*
        ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2)≤
      (N:ℝ)^2/((u:ℝ)*V)+
        4*(N:ℝ)*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14):= by
  have huR: 0<(u:ℝ):= by exact_mod_cast hu
  have hVR: 0<(V:ℝ):= by exact_mod_cast hV
  have hu1: 1≤(u:ℝ):= by exact_mod_cast hu
  have hV1: 1≤(V:ℝ):= by exact_mod_cast hV
  have hT: 1≤(u:ℝ)*(2*(V:ℝ))^2:= by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hlog: 0≤ Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2:=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hmass: (∑ n∈ Ioc M (M+N), ‖a n‖^2)≤(N:ℝ):= by
    calc
      _≤ ∑ n∈ Ioc M (M+N),(1:ℝ):= by
        apply sum_le_sum
        intro n hn
        nlinarith [ha n hn,norm_nonneg (a n)]
      _= _:= by simp
  calc
    _≤((N:ℝ)/((u:ℝ)*V)+
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14))*
        ∑ n∈ Ioc M (M+N), ‖a n‖^2:=
      bF229 hu hV a M N
    _≤((N:ℝ)/((u:ℝ)*V)+
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14))*(N:ℝ):=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _= _:= by ring
end TwinH2.bF23
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
theorem bF206 (R:ℕ) (hR: 1≤ R):
    (∑ t∈ Icc 1 R,1/(t.totient:ℝ))≤(1+Real.log R)^2:= by
  have h:= bF235 1 (x:=(R:ℝ))
    (by exact_mod_cast hR)
  have hi: Ioc 0 R= Icc 1 R:= by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [Nat.floor_natCast,hi] at h
  have he: (∑ t∈ Icc 1 R,(fouvryTau 1 t:ℝ)/(t.totient:ℝ))=
      ∑ t∈ Icc 1 R,1/(t.totient:ℝ):= by
    apply sum_congr rfl
    intro t ht
    rw [bF94 (Nat.ne_of_gt (mem_Icc.mp ht).1),Nat.cast_one]
  simpa only [he,Nat.mul_one] using h
end TwinH2.bF23
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
private noncomputable def bF64 (R k:ℕ): Finset ℕ:=
  (Icc 1 R).filter (fun v => Nat.log2 v= k)
theorem bF431 {R v:ℕ} (hv: v∈ Icc 1 R):
    Nat.log2 v< Nat.log2 R+1:= by
  have h:= Nat.log_mono_right (b:=2) (mem_Icc.mp hv).2
  simp only [← Nat.log2_eq_log_two] at h
  omega
theorem bF305 {R k v:ℕ} (hv: v∈ bF64 R k):
    2^k≤ v∧ v≤2*(2^k)∧ 2^k≤ R:= by
  obtain ⟨hv,hk⟩ := mem_filter.mp hv
  have hv0: 0< v:=(mem_Icc.mp hv).1
  have hlo: 2^k≤ v:= by rw [← hk]; exact Nat.log2_self_le hv0.ne'
  have hhi: v<2^(k+1):= by rw [← hk]; exact Nat.lt_log2_self
  have he: 2^(k+1)=2*(2^k):= by ring
  rw [he] at hhi
  exact ⟨hlo,hhi.le,hlo.trans (mem_Icc.mp hv).2⟩
theorem bF415 (R:ℕ) (F:ℕ→ ℝ):
    (∑ k∈ range (Nat.log2 R+1), ∑ v∈ bF64 R k,F v)=
      ∑ v∈ Icc 1 R,F v:= by
  simp_rw [bF64,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hidx:= bF431 hv
  simp only [sum_ite_eq,mem_range,if_pos hidx]
theorem bF331 {u R k:ℕ} (hu: 0< u):
    (bF64 R k).image (fun v => u*v)⊆
      (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u∣ q):= by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  obtain ⟨hlo,hhi,hR⟩ := bF305 hv
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_le_mul_left u hlo,Nat.mul_le_mul_left u hhi⟩,dvd_mul_right u v⟩
theorem bF403 (u R k:ℕ) (hu: 0< u)
    (F:ℕ→ ℝ) (hF: ∀ q,0≤ F q):
    (∑ v∈ bF64 R k,F (u*v))≤
      ∑ q∈(Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u∣ q),F q:= by
  have hi: ∀ v∈ bF64 R k, ∀ w∈ bF64 R k,
      u*v= u*w→ v= w:=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hu he
  calc
    _= ∑ q∈(bF64 R k).image (fun v => u*v),F q:=
      (sum_image hi).symm
    _≤ _:= sum_le_sum_of_subset_of_nonneg (bF331 hu)
      (fun q _ _ => hF q)
private noncomputable def bF67 (u R:ℕ):ℝ:=
  2*(Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2)+14
theorem bF144 {u R:ℕ} (hu: 0< u) (hR: 0< R):
    0≤ bF67 u R:= by
  have ht: 1≤(u:ℝ)*(2*(R:ℝ))^2:= by
    exact_mod_cast (Nat.mul_pos hu (pow_pos (by omega: 0<2*R) 2))
  have hl: 0≤ Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2:=
    div_nonneg (Real.log_nonneg ht) (Real.log_pos (by norm_num)).le
  unfold bF67
  positivity
theorem bF368 {u U v V:ℕ}
    (hu: 0< u) (hv: 0< v) (huU: u≤ U) (hvV: v≤ V):
    bF67 u v≤ bF67 U V:= by
  have hmul: (u:ℝ)*(2*(v:ℝ))^2≤(U:ℝ)*(2*(V:ℝ))^2:= by
    exact_mod_cast Nat.mul_le_mul huU
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hvV) 2)
  have hl:= Real.log_le_log (by positivity: 0<(u:ℝ)*(2*(v:ℝ))^2) hmul
  have hd:= div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num: (1:ℝ)<2)).le
  unfold bF67
  linarith
end TwinH2.bF23
end

section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.bF1.LargeSieve.bF3
open TwinH2.bF25 TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
theorem bF449 {t j s:ℕ} (ht: 0<t):
    (t*j).gcd (t*s)=t↔ j.Coprime s:= by
  rw [Nat.gcd_mul_left]
  change t*(j.gcd s)=t↔ j.gcd s=1
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ht (h.trans (Nat.mul_one t).symm),
    fun h => by rw [h,Nat.mul_one]⟩
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
private def bF52 (t:ℕ) (U: Finset ℕ): Finset ℕ:=
  (U.filter (t∣ ·)).image (·/t)
theorem bF370 {t j:ℕ} (ht: 0<t) (U: Finset ℕ):
    j∈bF52 t U↔ t*j∈U:= by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨t*j,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left j ht⟩
theorem bF285 {t S:ℕ} (ht: 0<t) {U: Finset ℕ}
    (hU: U⊆Icc 1 S): bF52 t U⊆ Icc 1 (S/t):= by
  intro j hj
  obtain ⟨hl,hh⟩ := mem_Icc.mp (hU ((bF370 ht U).mp hj))
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,(Nat.le_div_iff_mul_le ht).mpr
    ((Nat.mul_comm j t).le.trans hh)⟩
theorem bF411 (t:ℕ) (_ht: 0<t) (U: Finset ℕ) (f:ℕ→ ℂ):
    (∑ i∈ U,if t∣i then f i else 0)= ∑ j∈ bF52 t U,f (t*j):= by
  let T:= U.filter (t∣·)
  have hinj: Set.InjOn (fun i:ℕ => i/t) T:= by
    intro i hi b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (t*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  unfold bF52
  rw [sum_image hinj,← sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]
theorem bF412 (t:ℕ) (ht: 0<t) (U: Finset ℕ) (F:ℕ→ ℕ→ ℂ):
    (∑ i∈ U, ∑ b∈ U,if i.gcd b=t then F i b else 0)=
    ∑ j∈ bF52 t U, ∑ s∈ bF52 t U,
      if j.Coprime s then F (t*j) (t*s) else 0:= by
  calc
    _= ∑ i∈ U,if t∣i then
        ∑ b∈ U,if t∣b then (if i.gcd b=t then F i b else 0) else 0 else 0:= by
      apply sum_congr rfl
      intro i _
      by_cases hi: t∣i
      · rw [if_pos hi]
        apply sum_congr rfl
        intro b _
        by_cases hb: t∣b
        · rw [if_pos hb]
        · have hne: i.gcd b≠ t:= fun he => hb (he ▸ Nat.gcd_dvd_right i b)
          rw [if_neg hb,if_neg hne]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro b _
        have hne: i.gcd b≠ t:= fun he => hi (he ▸ Nat.gcd_dvd_left i b)
        rw [if_neg hne]
    _= _:= by
      simp_rw [bF411 t ht U,bF449 ht]
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.Linnik
theorem bF381 (x e1 e2:ℝ):
    |(x-e1)*(x-e2)| ≤2*x^2+e1^2+e2^2:= by
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg (x+e1),sq_nonneg (x+e2),
      sq_nonneg ((x-e1)+(x-e2)),sq_nonneg ((x-e1)-(x-e2))]
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open bF0.LargeSieve
open MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.Linnik
theorem bF243 {q:ℕ} [NeZero q] (n1 n2:ℕ):
    (∑ χ: DirichletCharacter ℂ q,
      star (χ (n1: ZMod q))* χ (n2: ZMod q))=
      if WCompatible q q n1 n2 then (q.totient:ℂ) else 0:= by
  by_cases hn1: n1.Coprime q
  · let u: (ZMod q)ˣ:= ZMod.unitOfCoprime n1 hn1
    have hu: (u: ZMod q)=(n1: ZMod q):= rfl
    have hs (χ: DirichletCharacter ℂ q):
        star (χ (n1: ZMod q))= χ ((n1: ZMod q)⁻¹):= by
      simpa only [hu] using bF213 χ u
    simp_rw [hs]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R:= ℂ)
      ((ZMod.isUnit_iff_coprime n1 q).mpr hn1)]
    have he: WCompatible q q n1 n2↔ (n1: ZMod q)=(n2: ZMod q):= by
      constructor
      · intro h
        apply (ZMod.natCast_eq_natCast_iff n1 n2 q).mpr
        simpa only [Nat.gcd_self] using h.2.2
      · intro h
        have hn2: n2.Coprime q:=(ZMod.isUnit_iff_coprime n2 q).mp
          (h ▸ (ZMod.isUnit_iff_coprime n1 q).mpr hn1)
        exact ⟨hn1,hn2,by
          simpa only [Nat.gcd_self] using (ZMod.natCast_eq_natCast_iff n1 n2 q).mp h⟩
    simp only [he]
  · have hz (χ: DirichletCharacter ℂ q): χ (n1: ZMod q)=0:=
      χ.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hn1)
    have hc: ¬WCompatible q q n1 n2:= fun h => hn1 h.1
    simp only [hz,star_zero,zero_mul,sum_const_zero,if_neg hc]
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.Linnik
theorem bF80 (M:ℝ) (d1 d2 n1 n2:ℕ):
    bF12 M d1 d2 n1 n2=
      (M*bF4/(d1.lcm d2:ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1:ℝ) else 0) -
       (if n1.Coprime d1 then (1:ℝ) else 0)*
         (if n2.Coprime d2 then (1:ℝ) else 0)/((d1.gcd d2).totient:ℝ)):= by
  unfold bF12 bF116 WCompatible
  by_cases h1: n1.Coprime d1 <;> by_cases h2: n2.Coprime d2 <;>
    by_cases h3: Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]
end TwinH2.Linnik
end
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open bF0.LargeSieve
private noncomputable def bF75 (a:ℤ→ ℂ) (M:ℤ) (N q:ℕ):ℝ:=
  ∑ χ∈ bF9 q, ‖bF27 a M N q χ‖^2
theorem bF170 (a:ℤ→ ℂ) (M:ℤ) (N q:ℕ):
    0≤ bF75 a M N q:= by
  unfold bF75
  positivity
private noncomputable def bF22 (H:ℝ)
    (a:ℤ→ ℂ) (M:ℤ) (N q:ℕ):ℝ:=
  if H<(q:ℝ) then bF75 a M N q else 0
theorem bF81 (H:ℝ)
    (a:ℤ→ ℂ) (M:ℤ) (N q:ℕ):
    0≤ bF22 H a M N q:= by
  unfold bF22
  split_ifs
  · exact bF170 a M N q
  · rfl
private noncomputable def bF42 (u R N:ℕ) (H:ℝ):ℝ:=
  2*(N:ℝ)^2/H+4*(N:ℝ)*(R:ℝ)*bF67 u R
theorem bF74 {u R N:ℕ} {H:ℝ}
    (hu: 0< u) (hR: 0< R) (hH: 0< H):
    0≤ bF42 u R N H:= by
  have hlog:= bF144 hu hR
  unfold bF42
  positivity
theorem bF385 {u R:ℕ} (hu: 0< u) (hR: 0< R)
    (H:ℝ) (hH: 0< H) (a:ℤ→ ℂ) (M:ℤ) (N k:ℕ)
    (ha: ∀ n∈ Ioc M (M+N), ‖a n‖ ≤1):
    (∑ v∈ bF64 R k,
      bF22 H a M N (u*v)/((u*v).totient:ℝ))≤
      bF42 u R N H:= by
  let V:ℕ:=2^k
  have hV: 0< V:= pow_pos (by norm_num) _
  have huR: 0<(u:ℝ):= by exact_mod_cast hu
  have hVR: 0<(V:ℝ):= by exact_mod_cast hV
  by_cases hhas: ∃ v∈ bF64 R k,H<((u*v:ℕ):ℝ)
  · obtain ⟨v,hv,hHv⟩ := hhas
    have hb:= bF305 hv
    have hVleR: V≤ R:= hb.2.2
    have hVleRR: (V:ℝ)≤ R:= by exact_mod_cast hVleR
    have hvupper: (v:ℝ)≤2*(V:ℝ):= by exact_mod_cast hb.2.1
    have hHden: H≤2*((u:ℝ)*V):= by
      have hmul:= mul_le_mul_of_nonneg_left hvupper huR.le
      push_cast at hHv
      nlinarith
    have hfirst: (N:ℝ)^2/((u:ℝ)*V)≤2*(N:ℝ)^2/H:= by
      apply (div_le_div_iff₀ (mul_pos huR hVR) hH).2
      nlinarith [mul_le_mul_of_nonneg_left hHden (sq_nonneg (N:ℝ))]
    have hlog:= bF368 hu hV le_rfl hVleR
    have hlog0:= bF144 hu hV
    have hsecond: 4*(N:ℝ)*(V:ℝ)*bF67 u V≤
        4*(N:ℝ)*(R:ℝ)*bF67 u R:=
      mul_le_mul (mul_le_mul_of_nonneg_left hVleRR (by positivity))
        hlog hlog0 (by positivity)
    calc
      _≤ ∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
          bF22 H a M N q/(q.totient:ℝ):=
        bF403 u R k hu
          (fun q => bF22 H a M N q/(q.totient:ℝ))
          (fun q => div_nonneg (bF81 H a M N q)
            (Nat.cast_nonneg _))
      _≤ ∑ q∈(Icc (u*V) (u*(2*V))).filter (fun q => u∣ q),
          (1/(q.totient:ℝ))*bF75 a M N q:= by
        apply sum_le_sum
        intro q hq
        unfold bF22
        split_ifs
        · exact le_of_eq (by ring)
        · simp only [zero_div]
          exact mul_nonneg (by positivity) (bF170 a M N q)
      _≤(N:ℝ)^2/((u:ℝ)*V)+4*(N:ℝ)*(V:ℝ)*bF67 u V:= by
        simpa only [bF75,bF67] using
          bF216 hu hV a M N ha
      _≤ _:= by
        unfold bF42
        exact add_le_add hfirst hsecond
  · have hzero: (∑ v∈ bF64 R k,
        bF22 H a M N (u*v)/((u*v).totient:ℝ))=0:= by
      apply sum_eq_zero
      intro v hv
      have hn: ¬ H<((u*v:ℕ):ℝ):= fun h => hhas ⟨v,hv,h⟩
      simp only [bF22,if_neg hn,zero_div]
    rw [hzero]
    exact bF74 hu hR hH
theorem bF188 {u R:ℕ}
    (hu: 0< u) (hR: 0< R) (H:ℝ) (hH: 0< H)
    (a:ℤ→ ℂ) (M:ℤ) (N:ℕ)
    (ha: ∀ n∈ Ioc M (M+N), ‖a n‖ ≤1):
    (∑ v∈ Icc 1 R,
      bF22 H a M N (u*v)/((u*v).totient:ℝ))≤
      ((Nat.log2 R+1:ℕ):ℝ)*bF42 u R N H:= by
  rw [← bF415 R
    (fun v => bF22 H a M N (u*v)/((u*v).totient:ℝ))]
  calc
    _≤ ∑ k∈ range (Nat.log2 R+1),bF42 u R N H:=
      sum_le_sum (fun k hk => bF385 hu hR H hH a M N k ha)
    _= _:= by simp
end TwinH2.bF23
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open bF0.LargeSieve
open TwinH2.Linnik
private noncomputable def bF414 (H:ℝ) (E:ℕ→ ℝ) (d:ℕ):ℝ:=
  if (d:ℝ)≤ H then E d else 0
theorem bF350 (G:ℕ) {H K:ℝ} (hH: 0≤ H) (hK: 0≤ K)
    (E:ℕ→ ℝ) (hE: ∀ d,0≤ E d)
    (hpoint: ∀ d:ℕ,0< d→(d:ℝ)≤ H→ E d≤(d:ℝ)*K):
    (∑ d∈ G.divisors,bF414 H E d)≤ H^2*K:= by
  have hsub: G.divisors.filter (fun d:ℕ =>(d:ℝ)≤ H)⊆ Icc 1 ⌊H⌋₊:= by
    intro d hd
    obtain ⟨hd,hHd⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hHd⟩
  calc
    _= ∑ d∈ G.divisors.filter (fun d:ℕ =>(d:ℝ)≤ H),E d:= by
      rw [sum_filter]
      rfl
    _≤ ∑ d∈ Icc 1 ⌊H⌋₊,E d:=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hE d)
    _≤ ∑ _d∈ Icc 1 ⌊H⌋₊,H*K:= by
      apply sum_le_sum
      intro d hd
      have hdH: (d:ℝ)≤ H:=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hH)
      exact (hpoint d (mem_Icc.mp hd).1 hdH).trans
        (mul_le_mul_of_nonneg_right hdH hK)
    _=(⌊H⌋₊:ℝ)*(H*K):= by simp
    _≤ H*(H*K):= mul_le_mul_of_nonneg_right (Nat.floor_le hH) (mul_nonneg hH hK)
    _= _:= by ring
theorem bF90 (S:ℕ):
    (∑ h∈ Icc 1 S,1/(h:ℝ))≤1+Real.log S:= by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
end TwinH2.bF23
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF66 (P: Finset ℕ) (β:ℕ→ ℝ) (M:ℝ)
    {q r:ℕ} (hq: 0< q):
    (∑ n₁∈ P, ∑ n₂∈ P,β n₁* β n₂* bF12 M q r n₁ n₂)=
      (M*bF4/(q.lcm r:ℝ))* bF20 P β q r:= by
  let L:= M*bF4/(q.lcm r:ℝ)
  let h:=((q.gcd r).totient:ℝ)
  let U:ℕ→ ℝ:= fun n => if n.Coprime q then β n else 0
  let V:ℕ→ ℝ:= fun n => if n.Coprime r then β n else 0
  let C:ℕ→ ℕ→ ℝ:= fun n₁ n₂ => if WCompatible q r n₁ n₂ then β n₁* β n₂ else 0
  have hpoint (n₁ n₂:ℕ):
      β n₁* β n₂* bF12 M q r n₁ n₂=
        L*(C n₁ n₂ - U n₁* V n₂/ h):= by
    rw [bF80]
    unfold L C U V h
    split_ifs <;> ring
  simp_rw [hpoint]
  calc
    _= L*((∑ n₁∈ P, ∑ n₂∈ P,C n₁ n₂) -
          (∑ n₁∈ P,U n₁)*(∑ n₂∈ P,V n₂)/h):= by
      simp only [← mul_sum,sum_sub_distrib, ← sum_div, ← sum_mul]
    _= _:= by
      unfold C U V h
      rw [bF53 P β (r:= r) hq]
      exact congrArg (fun z:ℝ => L*z) (bF73 P β (r:= r) hq)
end H1LowTail
end
end

section
noncomputable section
open Finset Filter
open bF1.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
private def bF10 (x:ℝ):ℝ:=
  x^(1/ Real.log (Real.log x))
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset Filter
open bF1.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.bF1.LargeSieve.bF3
open scoped Topology
namespace H1Tail.TypeIII
private def bF8 (z:ℝ):ℕ:=
  ∏ p∈(primesUpTo ⌊z⌋₊).filter (fun p:ℕ =>(p:ℝ)< z),p
theorem bF57 (z:ℝ):
    (bF8 z).primeFactors=
      (primesUpTo ⌊z⌋₊).filter (fun p:ℕ =>(p:ℝ)< z):= by
  exact Nat.primeFactors_prod fun p hp =>(bF196.mp (mem_filter.mp hp).1).1
theorem bF208 (z:ℝ):
    Squarefree (bF8 z):= by
  have hsf (S: Finset ℕ) (hS: ∀ p∈ S,p.Prime): Squarefree (∏ p∈ S,p):= by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hpP:= hS p (mem_insert_self _ _)
      have hSP: ∀ q∈ S,q.Prime:= fun q hq => hS q (mem_insert_of_mem hq)
      have hSq:= ih hSP
      rw [prod_insert hp]
      refine Nat.squarefree_mul_iff.mpr ⟨hpP.coprime_iff_not_dvd.mpr ?_,hpP.squarefree,hSq⟩
      intro hd
      have hmem:= Nat.mem_primeFactors.mpr ⟨hpP,hd,hSq.ne_zero⟩
      exact hp (Nat.primeFactors_prod hSP ▸ hmem)
  exact hsf _ (fun p hp =>(bF196.mp (mem_filter.mp hp).1).1)
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction bF0.bF39
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def bF34:ℕ→ ℕ→ Finset (List ℕ)
  | 0,n => if n=1 then {[]} else ∅
  | j+1,n => n.divisorsAntidiagonal.biUnion
      (fun ab =>(bF34 j ab.2).image (List.cons ab.1))
theorem bF72 {j n:ℕ} {a: List ℕ}:
    a∈ bF34 j n↔ n≠0∧ a.length= j∧ a.prod= n:= by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn: n=1
          · simp [bF34,hn]
          · have h₁: (1:ℕ)≠ n:= Ne.symm hn
            simp [bF34,hn,h₁]
      | cons a A =>
          by_cases hn: n=1 <;> simp [bF34,hn]
  | succ j ih =>
      cases a with
      | nil => simp [bF34,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [bF34] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA: a*A.prod= n:= hprod
            have hA: A.prod≠0:= by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen': A.length= j:= by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail: A∈ bF34 j A.prod:= ih.mpr ⟨hA,hlen',rfl⟩
            rw [bF34]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
private def bF251 (fs: List (ArithmeticFunction ℝ)) (a: List ℕ):ℝ:=
  (List.zipWith (fun f n => f n) fs a).prod
private theorem bF190 (j n:ℕ):
    (↑n.divisorsAntidiagonal: Set (ℕ × ℕ)).PairwiseDisjoint
      (fun ab =>(bF34 j ab.2).image (List.cons ab.1)):= by
  intro ab hab cd hcd hne
  apply Finset.disjoint_left.mpr
  intro l hl hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  obtain ⟨u,hu,he⟩ := mem_image.mp hl'
  obtain ⟨he₁,he₂⟩ := List.cons.inj he
  have hp₁:=(bF72.mp hv).2.2
  have hp₂:=(bF72.mp hu).2.2
  have hp₂': v.prod= cd.2:= by simpa only [he₂] using hp₂
  exact hne (Prod.ext he₁.symm (hp₁.symm.trans hp₂'))

theorem bF260 (fs: List (ArithmeticFunction ℝ)) (n:ℕ):
    fs.prod n=
      ∑ a∈ bF34 fs.length n,bF251 fs a:= by
  induction fs generalizing n with
  | nil =>
      by_cases hn: n=1 <;> simp [List.prod_nil,bF34,bF251,hn]
  | cons f fs ih =>
      rw [List.prod_cons,mul_apply,List.length_cons,bF34,
        sum_biUnion (bF190 fs.length n)]
      apply sum_congr rfl
      intro ab hab
      rw [ih ab.2,mul_sum,sum_image]
      · apply sum_congr rfl
        intro a ha
        rfl
      · intro a ha b hb he
        exact (List.cons.inj he).2
private def bF14 (y:ℕ) (j: Fin 6): List (ArithmeticFunction ℝ):=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ: ArithmeticFunction ℝ) ++[ArithmeticFunction.log]
theorem bF100 (y:ℕ) (j: Fin 6):
    (bF14 y j).length=2*(j.val+1):= by
  simp only [bF14,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem bF218 (fs: List (ArithmeticFunction ℝ))
    {n:ℕ} (hn: 0< n):
    fs.prod n=
      ∑ w∈(Fintype.piFinset (fun _: Fin fs.length => n.divisors)).filter
        (fun w =>(∏ i,w i)= n),
        ∏ i: Fin fs.length,fs[i.val] (w i):= by
  let T:=(Fintype.piFinset (fun _: Fin fs.length => n.divisors)).filter
    (fun w =>(∏ i,w i)= n)
  have hT (w: Fin fs.length→ ℕ): w∈ T↔ (∏ i,w i)= n:= by
    refine ⟨fun hw =>(mem_filter.mp hw).2,fun hw => ?_⟩
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩),hw⟩
    rw [← hw]
    exact dvd_prod_of_mem w (mem_univ i)
  have hset: T.image List.ofFn= bF34 fs.length n:= by
    ext a
    refine ⟨fun ha => ?_,fun ha => ?_⟩
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      exact bF72.mpr
        ⟨hn.ne',List.length_ofFn,List.prod_ofFn.trans ((hT w).mp hw)⟩
    · obtain ⟨_,hlen,hprod⟩ := bF72.mp ha
      let w (i: Fin fs.length):ℕ:= a[i.val]'(by simpa only [hlen] using i.isLt)
      have hw: List.ofFn w= a:= by
        apply List.ext_getElem (by simp only [List.length_ofFn,hlen])
        intro i hi hj
        simp only [List.getElem_ofFn,w]
      refine mem_image.mpr ⟨w,(hT w).mpr ?_,hw⟩
      rw [← List.prod_ofFn,hw,hprod]
  rw [bF260, ← hset,sum_image List.ofFn_injective.injOn]
  apply sum_congr rfl
  intro w _
  have hw: List.zipWith (fun (f: ArithmeticFunction ℝ) (m:ℕ) => f m) fs (List.ofFn w)=
      List.ofFn (fun i: Fin fs.length => fs[i.val] (w i)):= by
    apply List.ext_getElem (by simp only [List.length_zipWith,List.length_ofFn,min_self])
    intro i hi hj
    simp only [List.getElem_zipWith,List.getElem_ofFn]
  rw [bF251,hw,List.prod_ofFn]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction bF0.bF39
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem bF87
    (fs: List (ArithmeticFunction ℝ)) {m:ℕ} (hm: 0< m)
    {L:ℝ} (hL: 0≤ L) (hfs: ∀ f∈ fs, ∀ d:ℕ,d∣ m→ ‖f d‖ ≤ L):
    ‖fs.prod m‖ ≤(L*(m.divisors.card:ℝ))^fs.length:= by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil,List.length_nil,pow_zero,ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard: m.divisorsAntidiagonal.card= m.divisors.card:= by
        rw [← Nat.map_div_right_divisors,card_map]
      rw [List.prod_cons,ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _≤ ∑ _v∈ m.divisorsAntidiagonal,L*(L*(m.divisors.card:ℝ))^fs.length:= by
          apply sum_le_sum
          intro v hv
          have hleft:=(Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright:=(Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr: 0< v.2:= Nat.pos_of_dvd_of_pos hright hm
          have hsub: v.2.divisors⊆ m.divisors:= Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow: (L*(v.2.divisors.card:ℝ))^fs.length≤
              (L*(m.divisors.card:ℝ))^fs.length:=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound:= ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _= _:= by
          rw [sum_const,nsmul_eq_mul,hcard,List.length_cons,pow_succ]
          ring
theorem bF99 (y:ℕ) (j: Fin 6)
    {f: ArithmeticFunction ℝ} (hf: f∈ bF14 y j)
    {X:ℝ} (hX: 1≤ X) {d:ℕ} (hd: 0< d) (hdX: (d:ℝ)≤ X):
    ‖f d‖ ≤1+ Real.log X:= by
  have hL: 1≤1+ Real.log X:= by linarith [Real.log_nonneg hX]
  simp only [bF14,List.mem_append,List.mem_replicate,
    List.mem_singleton,or_assoc] at hf
  rcases hf with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead,bF137]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply,Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:= d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one,norm_one] using hL
  · rw [ArithmeticFunction.log_apply,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem bF37 {z:ℝ} {n p:ℕ}
    (hn: n.Coprime (bF8 z)) (hp: p.Prime) (hd: p∣ n):
    z≤(p:ℝ):= by
  by_contra! h
  have hmem: p∈(bF8 z).primeFactors:= by
    rw [bF57]
    exact mem_filter.mpr
      ⟨bF1.Mertens.bF196.mpr ⟨hp,Nat.le_floor h.le⟩,h⟩
  have hg:= Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
  rw [show n.gcd (bF8 z)=1 from hn] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)
theorem bF128 (P: Finset ℕ) (f:ℕ→ ℕ) (a:ℝ):
    (∏ p∈ P,((f p:ℕ):ℝ)^a)=((∏ p∈ P,f p:ℕ):ℝ)^a:= by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]
theorem bF88 {x:ℝ} (hx: 2≤ x) (hlog: 1< Real.log x)
    {n:ℕ} (hn: n≠0) (hnx: (n:ℝ)≤2*x)
    (hrough: ∀ p∈ n.primeFactors,bF10 x≤(p:ℝ)):
    (n.divisors.card:ℝ)≤(Real.log x)^2:= by
  let a:= Real.log (Real.log x)/ Real.log x
  have hx₀: 0< x:= by linarith
  have hlog₀: 0< Real.log x:= zero_lt_one.trans hlog
  have hll₀: 0< Real.log (Real.log x):= Real.log_pos hlog
  have ha: 0≤ a:= div_nonneg hll₀.le hlog₀.le
  have hz: (bF10 x)^a= Real.exp 1:= by
    rw [bF10,Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow: x^a= Real.log x:= by
    have heq: Real.log x* a= Real.log (Real.log x):= by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀,heq,Real.exp_log hlog₀]
  have hlocal (p:ℕ) (hp: p∈ n.primeFactors):
      ((n.factorization p:ℕ):ℝ)+1≤((p^n.factorization p:ℕ):ℝ)^a:= by
    have hp₂: (2:ℝ)≤(p:ℝ)^a:= calc
      _≤ Real.exp 1:= by simpa only [add_comm,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
      _≤ _:= hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m:= n.factorization p
    change (m:ℝ)+1≤((p^m:ℕ):ℝ)^a
    have htwo (k:ℕ): (k:ℝ)+1≤(2:ℝ)^k:= by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith [Nat.cast_nonneg (α:= ℝ) k]
    calc
      _≤(2:ℝ)^m:= htwo m
      _≤((p:ℝ)^a)^m:= pow_le_pow_left₀ (by norm_num) hp₂ m
      _= _:= by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a,Real.rpow_mul (Nat.cast_nonneg p),Real.rpow_natCast]
  have hprod: (∏ p∈ n.primeFactors,p^n.factorization p)= n:= by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _= ∏ p∈ n.primeFactors,(((n.factorization p:ℕ):ℝ)+1):= by
      rw [Nat.card_divisors hn,Nat.cast_prod]
      simp only [Nat.cast_add,Nat.cast_one]
    _≤ ∏ p∈ n.primeFactors,((p^n.factorization p:ℕ):ℝ)^a:=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _=(n:ℝ)^a:= by rw [bF128,hprod]
    _≤(x*x)^a:=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _= _:= by rw [Real.mul_rpow hx₀.le hx₀.le,hxpow,pow_two]
end H1Tail.TypeIII
end
end

section
open Finset
open scoped BigOperators
namespace H1LowTail
private theorem bF440 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (factor: ι→ ℕ) {p:ℕ} (hp: p.Prime)
    (hs: Squarefree (∏ i,factor i)) (hd: p∣ ∏ i,factor i):
    ∃! i,p∣ factor i:= by
  obtain ⟨i,_,hi⟩ :=((Nat.prime_iff.mp hp).dvd_finsetProd_iff factor).mp hd
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hij
  have hpairs:= prod_dvd_prod_of_subset ({j,i}: Finset ι) univ factor (subset_univ _)
  rw [prod_pair hij] at hpairs
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) ((mul_dvd_mul hj hi).trans hpairs)
theorem bF185 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (factor: ι→ ℕ) {p:ℕ} (hp: p.Prime)
    (hs: Squarefree (∏ i,factor i)) (hd: p∣ ∏ i,factor i)
    (hmax: ∀ r:ℕ,r.Prime→ r∣ (∏ i,factor i)→ r≤ p):
    ∃! z: ι × (ι→ ℕ),
      factor= Function.update z.2 z.1 (z.2 z.1*p)∧
      (∏ i,factor i)=(∏ i,z.2 i)*p∧
      ∀ r:ℕ,r.Prime→ r∣ (∏ i,z.2 i)→ r< p:= by
  obtain ⟨i,hi,hunique⟩ := bF440 factor hp hs hd
  let m:= Function.update factor i (factor i/ p)
  have hm: m i*p= factor i:= by
    simpa only [m,Function.update_self] using Nat.div_mul_cancel hi
  have hmi: ∀ j,j≠ i→ m j= factor j:=
    fun j hj => Function.update_of_ne hj _ _
  have h0: factor= Function.update m i (m i*p):= by
    funext j
    by_cases hj: j= i
    · subst j
      simpa only [Function.update_self] using hm.symm
    · rw [Function.update_of_ne hj,hmi j hj]
  have hprod: (∏ j,factor j)=(∏ j,m j)*p:= by
    have he: (∏ j∈(univ: Finset ι).erase i,m j)=
        ∏ j∈(univ: Finset ι).erase i,factor j:= by
      exact prod_congr rfl (fun j hj => hmi j (mem_erase.mp hj).1)
    calc
      _=(∏ j∈(univ: Finset ι).erase i,factor j)*factor i:=
        (prod_erase_mul _ _ (mem_univ i)).symm
      _=((∏ j∈(univ: Finset ι).erase i,m j)*m i)*p:= by
        rw [he,mul_assoc,hm]
      _= _:= by rw [prod_erase_mul _ _ (mem_univ i)]
  have hn: ¬ p∣ ∏ j,m j:= by
    rintro ⟨k,hk⟩
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    refine ⟨k,?_⟩
    rw [hprod,hk]
    ac_rfl
  have hlt (r:ℕ) (hr: r.Prime) (hrm: r∣ ∏ j,m j): r< p:= by
    have hdiv: r∣ ∏ j,factor j:= by
      rw [hprod]
      exact hrm.trans (dvd_mul_right _ p)
    have hle:= hmax r hr hdiv
    exact lt_of_le_of_ne hle (fun e => hn (e ▸ hrm))
  refine ⟨(i,m),⟨h0,hprod,hlt⟩,?_⟩
  rintro ⟨j,a⟩ ⟨ha,_,_⟩
  have ha': factor j= a j*p:= by
    simpa only [Function.update_self] using congrFun ha j
  have hj: j= i:= hunique j (by
    change p∣ factor j
    rw [ha']
    exact dvd_mul_left p (a j))
  subst j
  have hae: a= m:= by
    funext k
    by_cases hk: k= i
    · subst k
      exact Nat.eq_of_mul_eq_mul_right hp.pos (ha'.symm.trans hm.symm)
    · have h:= congrFun ha k
      change factor k= Function.update a i (a i*p) k at h
      rw [Function.update_of_ne hk] at h
      exact h.symm.trans (hmi k hk).symm
  exact congrArg (fun g =>(i,g)) hae
end H1LowTail
end

section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
private def bF7 {ι: Type*} [DecidableEq ι]
    (z: (ι × (ι→ ℕ)) × ℕ): ι→ ℕ:=
  Function.update z.1.2 z.1.1 (z.1.2 z.1.1*z.2)
theorem bF33 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (z: (ι × (ι→ ℕ)) × ℕ):
    (∏ j,bF7 z j)=(∏ j,z.1.2 j)*z.2:= by
  unfold bF7
  rw [prod_update_of_mem (mem_univ z.1.1),sdiff_singleton_eq_erase,
    ← mul_prod_erase univ z.1.2 (mem_univ z.1.1)]
  ac_rfl
private theorem bF226 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (z: (ι × (ι→ ℕ)) × ℕ) (hp: z.2.Prime)
    (hrest: ∀ r:ℕ,r.Prime→ r∣ (∏ i,z.1.2 i)→ r< z.2):
    ∀ r:ℕ,r.Prime→ r∣ (∏ i,bF7 z i)→ r≤ z.2:= by
  intro r hr hd
  rw [bF33] at hd
  rcases hr.dvd_mul.mp hd with hm | hp'
  · exact (hrest r hr hm).le
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hp').le
theorem bF204 {ι A: Type*} [Fintype ι]
    [DecidableEq ι] [AddCommMonoid A] (T: Finset (ι→ ℕ))
    (hs: ∀ w∈ T,Squarefree (∏ j,w j)) (hgt: ∀ w∈ T,1<(∏ j,w j))
    (F: (ι→ ℕ)→ A):
    ∃ S: Finset ((ι × (ι→ ℕ)) × ℕ),
      (∀ z,z∈ S↔ bF7 z∈ T∧ z.2.Prime∧
        ∀ r:ℕ,r.Prime→ r∣ (∏ i,z.1.2 i)→ r< z.2)∧
      (∑ w∈ T,F w)= ∑ z∈ S,F (bF7 z):= by
  have hextract (w: {w // w∈ T}):
      ∃ z: (ι × (ι→ ℕ)) × ℕ,bF7 z= w.val∧ z.2.Prime∧
        ∀ r:ℕ,r.Prime→ r∣ (∏ i,z.1.2 i)→ r< z.2:= by
    let n:= ∏ i,w.val i
    have hne: n.primeFactors.Nonempty:= Nat.nonempty_primeFactors.mpr (hgt w.val w.property)
    let p:= n.primeFactors.max' hne
    obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp (max'_mem n.primeFactors hne)
    have hmax (r:ℕ) (hr: r.Prime) (hrn: r∣ n): r≤ p:=
      le_max' n.primeFactors r (Nat.mem_primeFactors.mpr ⟨hr,hrn,hn0⟩)
    obtain ⟨z,⟨hz,_,hrest⟩,_⟩ := bF185 w.val hp
      (hs w.val w.property) hd hmax
    exact ⟨(z,p),hz.symm,hp,hrest⟩
  choose extract hex using hextract
  let S:= T.attach.image extract
  have hmem (z: (ι × (ι→ ℕ)) × ℕ): z∈ S↔ bF7 z∈ T∧
      z.2.Prime∧ ∀ r:ℕ,r.Prime→ r∣ (∏ i,z.1.2 i)→ r< z.2:= by
    constructor
    · intro hz
      obtain ⟨w,_,rfl⟩ := mem_image.mp hz
      exact ⟨(hex w).1.symm ▸ w.property,(hex w).2⟩
    · rintro ⟨hz,hp,hrest⟩
      let w: {w // w∈ T}:=⟨bF7 z,hz⟩
      let y:= extract w
      have hy: bF7 y= w.val:=(hex w).1
      have hpy: y.2.Prime:=(hex w).2.1
      have hdy: y.2∣ (∏ i,w.val i):= by
        rw [← hy,bF33]
        exact dvd_mul_left _ _
      have hdz: z.2∣ (∏ i,w.val i):= by
        change z.2∣ (∏ i,bF7 z i)
        rw [bF33]
        exact dvd_mul_left _ _
      have hmz: ∀ r:ℕ,r.Prime→ r∣ (∏ i,w.val i)→ r≤ z.2:=
        bF226 z hp hrest
      have hmy: ∀ r:ℕ,r.Prime→ r∣ (∏ i,w.val i)→ r≤ y.2:= by
        rw [← hy]
        exact bF226 y hpy (hex w).2.2
      have he: y.2= z.2:= le_antisymm (hmz _ hpy hdy) (hmy _ hp hdz)
      let good (t: ι × (ι→ ℕ)): Prop:=
        w.val= bF7 (t,z.2)∧
        (∏ i,w.val i)=(∏ i,t.2 i)*z.2∧
        ∀ r:ℕ,r.Prime→ r∣ (∏ i,t.2 i)→ r< z.2
      have huniq: ∃! t,good t:=
        bF185 w.val hp (hs w.val w.property) hdz hmz
      have hgZ: good z.1:= by
        change (bF7 z= bF7 (z.1,z.2))∧
          (∏ i,bF7 z i)=(∏ i,z.1.2 i)*z.2∧ _
        exact ⟨rfl,bF33 z,hrest⟩
      have hgY: good y.1:= by
        unfold good
        rw [← he]
        exact ⟨hy.symm,by rw [← hy,bF33],(hex w).2.2⟩
      obtain ⟨t,_,ht⟩ := huniq
      have hc: y.1= z.1:=(ht y.1 hgY).trans (ht z.1 hgZ).symm
      exact mem_image.mpr ⟨w,by simp,Prod.ext hc he⟩
  refine ⟨S,hmem,?_⟩
  have hinj: Set.InjOn extract (T.attach: Set {w // w∈ T}):= by
    intro w _ w' _ he
    apply Subtype.ext
    exact (hex w).1.symm.trans ((congrArg bF7 he).trans (hex w').1)
  calc
    _= ∑ w∈ T.attach,F w.val:=(sum_attach T F).symm
    _= ∑ w∈ T.attach,F (bF7 (extract w)):=
      sum_congr rfl (fun w _ => congrArg F (hex w).1.symm)
    _= _:= by
      unfold S
      rw [sum_image hinj]
end H1LowTail
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace H1LowTail
private inductive bF16
  | constant
  | moebius
  | logarithm
private def bF16.eval: bF16→ ℕ→ ℝ
  | .constant,_ =>1
  | .moebius,n => ArithmeticFunction.moebius n
  | .logarithm,n => Real.log (n:ℝ)
private def bF17 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (weights: ι→ bF16) (i: ι) (m: ι→ ℕ):ℝ × ℝ:=
  let c:= ∏ j∈(univ: Finset ι).erase i,(weights j).eval (m j)
  match weights i with
  | .constant =>(c,0)
  | .moebius =>(-((ArithmeticFunction.moebius (m i):ℤ):ℝ)*c,0)
  | .logarithm =>(Real.log (m i:ℝ)*c,c)
theorem bF178 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (weights: ι→ bF16) (i: ι) (m: ι→ ℕ) (p:ℕ)
    (hm: 0< m i) (hp: p.Prime)
    (hrest: ∀ r:ℕ,r.Prime→ r∣ (∏ j,m j)→ r< p):
    (∏ j,(weights j).eval (bF7 ((i,m),p) j))=
      (bF17 weights i m).1+
        (bF17 weights i m).2* Real.log (p:ℝ):= by
  have ht: (fun j =>(weights j).eval (bF7 ((i,m),p) j))=
      Function.update (fun j =>(weights j).eval (m j)) i ((weights i).eval (m i*p)):= by
    funext j
    by_cases hj: j= i
    · subst j
      simp only [bF7,Function.update_self]
    · simp only [bF7,Function.update_of_ne hj]
  have hnd: ¬ p∣ m i:= fun h =>
    (lt_irrefl p) (hrest p hp (h.trans (dvd_prod_of_mem m (mem_univ i))))
  have hμ: (ArithmeticFunction.moebius (m i*p):ℝ)=
      -(ArithmeticFunction.moebius (m i):ℝ):= by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hnd).symm,ArithmeticFunction.moebius_apply_prime hp]
    simp
  have hlog: Real.log ((m i*p:ℕ):ℝ)= Real.log (m i:ℝ)+Real.log (p:ℝ):= by
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [ht,prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase]
  cases h: weights i <;> simp only [bF17,bF16.eval,h,hμ,hlog] <;> ring
end H1LowTail
end
end

section
noncomputable section
open Finset ArithmeticFunction bF0.bF39 H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def bF135 (P:ℕ) (F: ArithmeticFunction ℝ) (B: Finset ℕ):
    ArithmeticFunction ℝ:=
  ⟨fun n => if n∈ B∧ n.Coprime P then F n else 0,by
    split_ifs <;> simp⟩
private def bF32 (P:ℕ) (fs: List (ArithmeticFunction ℝ)) (boxes: List (Finset ℕ)):
    List (ArithmeticFunction ℝ):= fs.zipWith (bF135 P) boxes
private def bF118 (fs: List (ArithmeticFunction ℝ)) (labels: List Bool) (b: Bool):
    ArithmeticFunction ℝ:=(((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
theorem bF122 (P:ℕ) (F: ArithmeticFunction ℝ)
    (fs: List (ArithmeticFunction ℝ)) (boxes: List (Finset ℕ))
    (hF: F∈ bF32 P fs boxes):
    ∃ f∈ fs, ∃ B∈ boxes,F= bF135 P f B:= by
  change F∈ fs.zipWith (bF135 P) boxes at hF
  induction fs generalizing boxes with
  | nil => simp at hF
  | cons f fs ih =>
    cases boxes with
    | nil => simp at hF
    | cons B boxes =>
      simp only [List.zipWith_cons_cons,List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact ⟨f,List.mem_cons_self,B,List.mem_cons_self,rfl⟩
      · obtain ⟨g,hg,C,hC,hFC⟩ := ih boxes hF
        exact ⟨g,List.mem_cons_of_mem _ hg,C,List.mem_cons_of_mem _ hC,hFC⟩
private theorem bF111 {fs: List (ArithmeticFunction ℝ)} {labels: List Bool}
    {b: Bool} {F: ArithmeticFunction ℝ}
    (hF: F∈((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst): F∈ fs:= by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
  exact (List.of_mem_zip (List.mem_of_mem_filter hp)).1
theorem bF134 {x:ℝ} (hx: 2≤ x) (hlog: 1< Real.log x)
    (y:ℕ) (j: Fin 6) (boxes: List (Finset ℕ)) (labels: List Bool) (b: Bool)
    {n:ℕ} (hn: 0< n) (hnx: (n:ℝ)≤2*x)
    (hrough: n.Coprime (bF8 (bF10 x))):
    ‖bF118 (bF32 (bF8 (bF10 x))
        (bF14 y j) boxes) labels b n‖ ≤
      ((1+Real.log (2*x))*(Real.log x)^2)^12:= by
  let P:= bF8 (bF10 x)
  let fs:= bF14 y j
  let gs:= bF32 P fs boxes
  let axis:=((gs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
  let L:=1+Real.log (2*x)
  have hL: 1≤ L:= by dsimp only [L]; linarith [Real.log_nonneg (show 1≤2*x by linarith)]
  have hdiv: (n.divisors.card:ℝ)≤(Real.log x)^2:=
    bF88 hx hlog hn.ne' hnx (fun p hp =>
      bF37 hrough (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
  have hlen: axis.length≤12:= by
    have hs: axis.length≤ gs.length:= by
      dsimp only [axis]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)
    have ht: gs.length≤ fs.length:= by
      simp only [gs,bF32,List.length_zipWith]
      exact min_le_left _ _
    exact hs.trans (ht.trans (by
      dsimp only [fs]
      rw [bF100]
      have hj:= j.isLt
      omega))
  have hf (F: ArithmeticFunction ℝ) (hF: F∈ axis) (d:ℕ) (hd: d∣ n): ‖F d‖ ≤ L:= by
    obtain ⟨f,hf,B,_,rfl⟩ := bF122 P F fs boxes (bF111 hF)
    have hd₀:= Nat.pos_of_dvd_of_pos hd hn
    have hdX: (d:ℝ)≤2*x:=(Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    change ‖if d∈ B∧ d.Coprime P then f d else 0‖ ≤ L
    split_ifs
    · exact bF99 y j hf (by linarith) hd₀ hdX
    · simpa only [norm_zero] using (zero_le_one.trans hL)
  change ‖axis.prod n‖ ≤(L*(Real.log x)^2)^12
  calc
    _≤(L*(n.divisors.card:ℝ))^axis.length:=
      bF87 axis hn (zero_le_one.trans hL) hf
    _≤(L*(Real.log x)^2)^axis.length:=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv (zero_le_one.trans hL)) _
    _≤ _:= pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL
      (one_le_pow₀ hlog.le)) hlen
theorem bF409 (P y:ℕ) (j: Fin 6) (boxes: List (Finset ℕ))
    (labels: List Bool) (b: Bool) (hBoxes: ∀ B∈ boxes, ∃ a c:ℕ,B= Ioc a c):
    let fs:= bF32 P (bF14 y j) boxes
    let axis:=((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
    ∃ lo hi: Fin axis.length→ ℕ, ∃ kind: Fin axis.length→ bF16,
      ∀ (i: Fin axis.length) (n:ℕ),0< n→
        axis[i.val] n=
          if lo i< n∧ n≤ hi i∧ n.Coprime P then (kind i).eval n else 0:= by
  intro fs axis
  have hfactor (i: Fin axis.length):
      ∃ lo hi:ℕ, ∃ kind: bF16, ∀ n:ℕ,0< n→
        axis[i.val] n= if lo< n∧ n≤ hi∧ n.Coprime P then kind.eval n else 0:= by
    have hmem: axis[i.val]∈ fs:= bF111 (List.getElem_mem _)
    obtain ⟨f,hf,B,hB,hEq⟩ := bF122 P _ _ boxes hmem
    obtain ⟨lo,hi,rfl⟩ := hBoxes _ hB
    simp only [bF14,List.mem_append,List.mem_replicate,List.mem_singleton,or_assoc] at hf
    rcases hf with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
    · refine ⟨lo,min hi y,.moebius,fun n _ => ?_⟩
      rw [hEq]
      change (if (n∈ Ioc lo hi∧ n.Coprime P) then moebiusHead y n else 0)= _
      rw [moebiusHead,bF137]
      simp only [mem_Ioc,le_min_iff,bF16.eval,ArithmeticFunction.intCoe_apply]
      split_ifs <;> simp_all
    · refine ⟨lo,hi,.constant,fun n hn => ?_⟩
      rw [hEq]
      change (if (n∈ Ioc lo hi∧ n.Coprime P) then (ζ: ArithmeticFunction ℝ) n else 0)= _
      simp only [mem_Ioc,bF16.eval,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hn.ne',Nat.cast_one,and_assoc]
    · refine ⟨lo,hi,.logarithm,fun n _ => ?_⟩
      rw [hEq]
      change (if (n∈ Ioc lo hi∧ n.Coprime P) then ArithmeticFunction.log n else 0)= _
      simp only [mem_Ioc,bF16.eval,ArithmeticFunction.log_apply,and_assoc]
  choose lo hi kind hKind using hfactor
  exact ⟨lo,hi,kind,hKind⟩
end H1Tail.TypeIII
end
end

section
open Finset
open scoped BigOperators
namespace H1LowTail
theorem bF280 {ι: Type*} [Fintype ι] [DecidableEq ι] {q:ℕ}
    (T: Finset (ι→ ℕ)) (kind: ι→ bF16) (χ: DirichletCharacter ℂ q)
    (hs: ∀ w∈ T,Squarefree (∏ j,w j)) (hgt: ∀ w∈ T,1<(∏ j,w j)):
    ∃ (I: Finset (ι × (ι→ ℕ))) (P: (ι × (ι→ ℕ))→ Finset ℕ),
      (∀ b,b∈ I↔ (P b).Nonempty)∧
      (∀ b p,p∈ P b↔ bF7 (b,p)∈ T∧ p.Prime∧
        ∀ r:ℕ,r.Prime→ r∣ (∏ i,b.2 i)→ r< p)∧
      (∑ w∈ T,(((∏ j,(kind j).eval (w j)):ℝ):ℂ)* χ (((∏ j,w j):ℕ):ZMod q))=
        ∑ b∈ I,
          ((((bF17 kind b.1 b.2).1:ℝ):ℂ)*
            (∑ p∈ P b,χ ((((∏ j,b.2 j)*p):ℕ):ZMod q))+
          (((bF17 kind b.1 b.2).2:ℝ):ℂ)*
            (∑ p∈ P b,Real.log (p:ℝ) • χ ((((∏ j,b.2 j)*p):ℕ):ZMod q))):= by
  classical
  let F (w: ι→ ℕ):ℂ:=
    (((∏ j,(kind j).eval (w j)):ℝ):ℂ)* χ (((∏ j,w j):ℕ):ZMod q)
  obtain ⟨S,hS,hSum⟩ := bF204 T hs hgt F
  let I:= S.image Prod.fst
  let P (b: ι × (ι→ ℕ)):=(S.filter (fun z => z.1= b)).image Prod.snd
  let K (b: ι × (ι→ ℕ)) (p:ℕ):ℂ:=
    (((bF17 kind b.1 b.2).1:ℝ):ℂ)* χ ((((∏ j,b.2 j)*p):ℕ):ZMod q)+
      (((bF17 kind b.1 b.2).2:ℝ):ℂ)*
        (Real.log (p:ℝ) • χ ((((∏ j,b.2 j)*p):ℕ):ZMod q))
  have hp (b: ι × (ι→ ℕ)) (p:ℕ): p∈ P b↔ (b,p)∈ S:= by
    constructor
    · intro h
      obtain ⟨z,hz,hzp⟩ := mem_image.mp h
      obtain ⟨hzS,hzb⟩ := mem_filter.mp hz
      have hzpair: z=(b,p):= Prod.ext hzb hzp
      simpa only [hzpair] using hzS
    · intro h
      exact mem_image.mpr ⟨(b,p),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hI (b: ι × (ι→ ℕ)): b∈ I↔ (P b).Nonempty:= by
    constructor
    · intro hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact ⟨z.2,(hp z.1 z.2).mpr hz⟩
    · rintro ⟨p,hp'⟩
      exact mem_image.mpr ⟨(b,p),(hp b p).mp hp',rfl⟩
  have hpoint (z: (ι × (ι→ ℕ)) × ℕ) (hz: z∈ S):
      F (bF7 z)= K z.1 z.2:= by
    rcases z with ⟨⟨i,m⟩,p⟩
    obtain ⟨hw,hprime,hmax⟩ :=(hS ((i,m),p)).mp hz
    have hpos: 0< m i:= by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hd:= dvd_prod_of_mem (bF7 ((i,m),p)) (mem_univ i)
      have haxis: bF7 ((i,m),p) i=0:= by
        simp only [bF7,Function.update_self,hzero,zero_mul]
      rw [haxis] at hd
      obtain ⟨d,hd⟩ := hd
      have hproduct: (∏ j,bF7 ((i,m),p) j)=0:= by
        simpa only [zero_mul] using hd
      exact (Nat.zero_lt_one.trans (hgt _ hw)).ne' hproduct
    unfold F K
    rw [bF33,bF178 kind i m p hpos hprime hmax]
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.real_smul]
    ring
  refine ⟨I,P,hI,(fun b p =>(hp b p).trans (hS (b,p))),hSum.trans ?_⟩
  calc
    _= ∑ z∈ S,K z.1 z.2:= sum_congr rfl hpoint
    _= ∑ b∈ I, ∑ z∈ S.filter (fun z => z.1= b),K z.1 z.2:=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem Prod.fst hz) (fun z => K z.1 z.2)).symm
    _= ∑ b∈ I, ∑ p∈ P b,K b p:= by
      apply sum_congr rfl
      intro b _
      unfold P
      rw [sum_image]
      · exact sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2])
      · intro z hz w hw he
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
    _= _:= by simp only [K,sum_add_distrib,← mul_sum]
end H1LowTail
end

section
open Finset
open scoped BigOperators
namespace H1LowTail
theorem bF399 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (i: ι) (m: ι→ ℕ) (lo hi: ι→ ℝ) (N Z R:ℝ)
    (hm: 0< m i) (hM: 0<(∏ j,m j))
    (hother: ∀ j,j≠ i→ lo j<(m j:ℝ)∧ (m j:ℝ)≤ hi j) (p:ℕ):
    ((∀ j,lo j<(bF7 ((i,m),p) j:ℝ)∧
      (bF7 ((i,m),p) j:ℝ)≤ hi j)∧
      N<((∏ j,bF7 ((i,m),p) j:ℕ):ℝ)∧
      ((∏ j,bF7 ((i,m),p) j:ℕ):ℝ)≤2*N∧
      Z<(p:ℝ)∧ R<(p:ℝ))↔
    max (max (lo i/(m i:ℝ)) (N/((∏ j,m j:ℕ):ℝ))) (max Z R)<(p:ℝ)∧
      (p:ℝ)≤ min (hi i/(m i:ℝ)) (2*N/((∏ j,m j:ℕ):ℝ)):= by
  have haxis: (∀ j,lo j<(bF7 ((i,m),p) j:ℝ)∧
      (bF7 ((i,m),p) j:ℝ)≤ hi j)↔
        lo i<(m i:ℝ)*(p:ℝ)∧ (m i:ℝ)*(p:ℝ)≤ hi i:= by
    constructor
    · intro h
      simpa only [bF7,Function.update_self,Nat.cast_mul] using h i
    · intro h j
      by_cases hj: j= i
      · subst j
        simpa only [bF7,Function.update_self,Nat.cast_mul] using h
      · simpa only [bF7,Function.update_of_ne hj] using hother j hj
  have hmr: (0:ℝ)< m i:= by exact_mod_cast hm
  have hMr: (0:ℝ)<(∏ j,m j:ℕ):= by exact_mod_cast hM
  have h₁: lo i<(m i:ℝ)*(p:ℝ)↔ lo i/(m i:ℝ)< p:= by
    rw [div_lt_iff₀ hmr,mul_comm (p:ℝ)]
  have h₂: (m i:ℝ)*(p:ℝ)≤ hi i↔ (p:ℝ)≤ hi i/(m i:ℝ):= by
    rw [le_div_iff₀ hmr,mul_comm (p:ℝ)]
  have h₃: N<((∏ j,m j:ℕ):ℝ)*(p:ℝ)↔ N/((∏ j,m j:ℕ):ℝ)< p:= by
    rw [div_lt_iff₀ hMr,mul_comm (p:ℝ)]
  have h₄: ((∏ j,m j:ℕ):ℝ)*(p:ℝ)≤2*N↔ (p:ℝ)≤2*N/((∏ j,m j:ℕ):ℝ):= by
    rw [le_div_iff₀ hMr,mul_comm (p:ℝ)]
  rw [haxis,bF33,Nat.cast_mul,h₁,h₂,h₃,h₄]
  simp only [max_lt_iff,le_min_iff]
  tauto
end H1LowTail
end

section
open Finset
open scoped BigOperators
open TwinH2.bF25
namespace H1LowTail
theorem bF279 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (T: Finset (ι→ ℕ)) (lo hi: ι→ ℝ) (N Z:ℝ)
    (hN: 0< N) (hZ: 2* Real.exp (Real.sqrt (Real.log N))≤ Z)
    (hT: ∀ w,w∈ T↔
      (∀ j,lo j<(w j:ℝ)∧ (w j:ℝ)≤ hi j)∧
      N<((∏ j,w j:ℕ):ℝ)∧ ((∏ j,w j:ℕ):ℝ)≤2*N∧
      Squarefree (∏ j,w j)∧ ∀ r:ℕ,r.Prime→ r∣ (∏ j,w j)→ Z<(r:ℝ))
    (i: ι) (m: ι→ ℕ) (P: Finset ℕ) (hne: P.Nonempty)
    (hP: ∀ p,p∈ P↔ bF7 ((i,m),p)∈ T∧ p.Prime∧
      ∀ r:ℕ,r.Prime→ r∣ (∏ j,m j)→ r< p):
    ∃ u v:ℝ,0<(∏ j,m j)∧
      Real.exp (Real.sqrt (Real.log N))≤ N/((∏ j,m j:ℕ):ℝ)∧
      N/((∏ j,m j:ℕ):ℝ)≤ u∧ u≤ v∧ v≤2*N/((∏ j,m j:ℕ):ℝ)∧
      P= bF19 u v:= by
  classical
  let c:ℕ:= ∏ j,m j
  obtain ⟨p₀,hp₀⟩ := hne
  obtain ⟨ht₀,hprime₀,_⟩ :=(hP p₀).mp hp₀
  obtain ⟨hbox₀,hsize₀,_,hsq₀,hrough₀⟩ :=(hT _).mp ht₀
  rw [bF33] at hsize₀ hsq₀ hrough₀
  have hc: 0< c:= by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hsize: N<((c*p₀:ℕ):ℝ):= hsize₀
    simp [hzero] at hsize
    linarith
  have hmi: 0< m i:= by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hdvd: m i∣ c:= dvd_prod_of_mem m (mem_univ i)
    rw [hzero] at hdvd
    obtain ⟨b,hb⟩ := hdvd
    exact hc.ne' (by simpa only [zero_mul] using hb)
  have hcofactorSquarefree: Squarefree c:=
    hsq₀.squarefree_of_dvd (show c∣ c*p₀ from ⟨p₀,rfl⟩)
  have hcofactorRough (r:ℕ) (hr: r.Prime) (hd: r∣ c): Z<(r:ℝ):=
    hrough₀ r hr (hd.trans (show c∣ c*p₀ from ⟨p₀,rfl⟩))
  have hother (j: ι) (hj: j≠ i): lo j<(m j:ℝ)∧ (m j:ℝ)≤ hi j:= by
    simpa only [bF7,Function.update_of_ne hj] using hbox₀ j
  let R:ℕ:= c.primeFactors.sup id
  have hmax (p:ℕ) (hp: p.Prime):
      (∀ r:ℕ,r.Prime→ r∣ c→ r< p)↔ (R:ℝ)<(p:ℝ):= by
    constructor
    · intro h
      have hle: R≤ p-1:= Finset.sup_le_iff.mpr (fun r hr => by
        obtain ⟨hrP,hrc,_⟩ := Nat.mem_primeFactors.mp hr
        have hlt:= h r hrP hrc
        change r≤ p-1
        omega)
      have hp0:= hp.pos
      have hlt: R< p:= by omega
      exact_mod_cast hlt
    · intro h r hr hd
      have hpR: R< p:= by exact_mod_cast h
      have hrR: r≤ R:= Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hr,hd,hc.ne'⟩)
      exact hrR.trans_lt hpR
  let u:= max (max (lo i/(m i:ℝ)) (N/(c:ℝ))) (max Z (R:ℝ))
  let v:= min (hi i/(m i:ℝ)) (2*N/(c:ℝ))
  have hinterval (p:ℕ) (hp: p.Prime): p∈ P↔ u<(p:ℝ)∧ (p:ℝ)≤ v:= by
    have hbox:= bF399 i m lo hi N Z (R:ℝ) hmi hc hother p
    constructor
    · intro hpP
      obtain ⟨hT',_,hmax'⟩ :=(hP p).mp hpP
      obtain ⟨haxis,hsize,hupper,_,hrough⟩ :=(hT _).mp hT'
      have hpdiv: p∣ ∏ j,bF7 ((i,m),p) j:= by
        rw [bF33]
        exact ⟨c,Nat.mul_comm c p⟩
      exact hbox.mp ⟨haxis,hsize,hupper,hrough p hp hpdiv,(hmax p hp).mp hmax'⟩
    · intro hpI
      obtain ⟨haxis,hsize,hupper,hroughP,hpR⟩ := hbox.mpr hpI
      have hmax':=(hmax p hp).mpr hpR
      have hnd: ¬p∣ c:= fun h =>(lt_irrefl p) (hmax' p hp h)
      have hcop: c.Coprime p:=(hp.coprime_iff_not_dvd.mpr hnd).symm
      have hsq: Squarefree (∏ j,bF7 ((i,m),p) j):= by
        rw [bF33]
        exact (Nat.squarefree_mul hcop).mpr ⟨hcofactorSquarefree,hp.squarefree⟩
      have hrough (r:ℕ) (hr: r.Prime) (hd: r∣ ∏ j,bF7 ((i,m),p) j):
          Z<(r:ℝ):= by
        rw [bF33] at hd
        rcases hr.dvd_mul.mp hd with hd | hd
        · exact hcofactorRough r hr hd
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
          exact hroughP
      exact (hP p).mpr ⟨(hT _).mpr ⟨haxis,hsize,hupper,hsq,hrough⟩,hp,hmax'⟩
  obtain ⟨hu₀,hv₀⟩ :=(hinterval p₀ hprime₀).mp hp₀
  have huv: u≤ v:= hu₀.le.trans hv₀
  have hu: N/(c:ℝ)≤ u:= le_trans (le_max_right _ _) (le_max_left _ _)
  have hv: v≤2*N/(c:ℝ):= min_le_right _ _
  have hu0: 0≤ u:=(div_nonneg hN.le (Nat.cast_nonneg c)).trans hu
  have hpZ: Z<(p₀:ℝ):= hrough₀ p₀ hprime₀ ⟨c,Nat.mul_comm c p₀⟩
  have hscale: Real.exp (Real.sqrt (Real.log N))≤ N/(c:ℝ):= by
    have hpSize:= hv₀.trans hv
    rw [mul_div_assoc] at hpSize
    linarith
  refine ⟨u,v,hc,hscale,hu,huv,hv,?_⟩
  ext p
  rw [bF123 hu0 huv]
  exact ⟨fun h => let hp:=((hP p).mp h).2.1; ⟨hp,(hinterval p hp).mp h⟩,
    fun ⟨hp,h⟩ =>(hinterval p hp).mpr h⟩
end H1LowTail
end

section
open Finset
open scoped BigOperators
namespace H1LowTail
private theorem bF318 (w:ℕ→ ℝ) (a:ℕ→ ℂ) (L:ℕ)
    (hw: Monotone w) (h₀: 0≤ w 0) {K:ℝ} (hK: 0≤ K)
    (hpartial: ∀ k≤ L, ‖∑ i∈ range (k+1),a i‖ ≤ K):
    ‖∑ i∈ range (L+1),w i • a i‖ ≤2*w L*K:= by
  let S (k:ℕ):= ∑ i∈ range (k+1),a i
  have hsum (k:ℕ): (∑ i∈ range k,(w (i+1)-w i))= w k-w 0:= by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [sum_range_succ,ih]
        ring
  have hLw: 0≤ w L:= h₀.trans (hw (Nat.zero_le L))
  have hb: (∑ i∈ range (L+1),w i • a i)=
      w L • S L - ∑ i∈ range L,(w (i+1)-w i) • S i:= by
    simpa only [S,Nat.add_sub_cancel] using sum_range_by_parts w a (n:= L+1)
  rw [hb]
  calc
    _≤ ‖w L • S L‖ + ‖∑ i∈ range L,(w (i+1)-w i) • S i‖ := norm_sub_le _ _
    _≤ w L*K+ ∑ i∈ range L,(w (i+1)-w i)*K:= by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hLw]
        exact mul_le_mul_of_nonneg_left (hpartial L le_rfl) hLw
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        have hn: 0≤ w (i+1)-w i:= sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hpartial i (mem_range.mp hi).le) hn
    _= w L*K+(w L-w 0)*K:= by rw [← sum_mul,hsum L]
    _=2*w L*K - w 0*K:= by ring
    _≤ _:= sub_le_self _ (mul_nonneg h₀ hK)
theorem bF242 (P: Finset ℕ) (L:ℕ)
    (hP: P⊆ range (L+1)) (w:ℕ→ ℝ) (a:ℕ→ ℂ)
    (hw: Monotone w) (h₀: 0≤ w 0) {K:ℝ} (hK: 0≤ K)
    (hpartial: ∀ k≤ L, ‖∑ i∈ P.filter (fun n => n≤ k),a i‖ ≤ K):
    ‖∑ i∈ P,w i • a i‖ ≤2*w L*K:= by
  let f (n:ℕ):= if n∈ P then a n else 0
  have hmain: (∑ i∈ P,w i • a i)= ∑ i∈ range (L+1),w i • f i:= by
    calc
      _= ∑ i∈ P,w i • f i:= by
        exact sum_congr rfl (fun n hn => by simp only [f,if_pos hn])
      _= _:= sum_subset hP (fun n _ hn => by simp only [f,if_neg hn,smul_zero])
  rw [hmain]
  apply bF318 w f L hw h₀ hK
  intro k hk
  have he: (range (k+1)).filter (fun n => n∈ P)= P.filter (fun n => n≤ k):= by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff,and_comm]
  have hs: (∑ i∈ range (k+1),f i)= ∑ i∈ P.filter (fun n => n≤ k),a i:= by
    rw [← he,sum_filter]
  rw [hs]
  exact hpartial k hk
theorem bF324 (P: Finset ℕ) (L:ℕ) (hL: 1≤ L)
    (hP: P⊆ range (L+1)) (hpos: ∀ n∈ P,0< n) (a:ℕ→ ℂ)
    {K:ℝ} (hK: 0≤ K)
    (hpartial: ∀ k≤ L, ‖∑ i∈ P.filter (fun n => n≤ k),a i‖ ≤ K):
    ‖∑ i∈ P,Real.log (i:ℝ) • a i‖ ≤2*Real.log (L:ℝ)*K:= by
  let w (n:ℕ):= Real.log ((max 1 n:ℕ):ℝ)
  have hw: Monotone w:= by
    intro i j hij
    apply Real.log_le_log
    · exact_mod_cast lt_of_lt_of_le (by decide: (0:ℕ)<1) (le_max_left 1 i)
    · exact_mod_cast max_le_max_left 1 hij
  have he: (∑ i∈ P,Real.log (i:ℝ) • a i)= ∑ i∈ P,w i • a i:= by
    exact sum_congr rfl (fun n hn => by
      simp only [w,max_eq_right (Nat.one_le_of_lt (hpos n hn))])
  rw [he]
  simpa only [w,max_eq_right hL] using
    bF242 P L hP w a hw (by simp [w]) hK hpartial
end H1LowTail
end

section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.bF25
namespace H1LowTail
section
theorem bF149 (hInput: TailSharedZero.Interval185) {A B:ℝ} (hA: 0≤ A) (hB: 0≤ B):
    ∃ C:ℝ,0< C∧ ∀ᶠ N:ℝ in atTop,
      ∀ (m:ℕ) (u v:ℝ),0< m→
        Real.exp (Real.sqrt (Real.log N))≤ N/(m:ℝ)→
        N/(m:ℝ)≤ u→ u≤ v→ v≤2*(N/(m:ℝ))→
        ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log N)^B→
        ∀ χ: DirichletCharacter ℂ q,χ≠1→
        ‖∑ p∈ bF19 u v,χ ((m*p:ℕ): ZMod q)‖ ≤
            C*(N/(m:ℝ))/(Real.log N)^A∧
          ‖∑ p∈ bF19 u v,Real.log (p:ℝ) • χ ((m*p:ℕ): ZMod q)‖ ≤
            2*Real.log (2*N)*(C*(N/(m:ℝ))/(Real.log N)^A):= by
  obtain ⟨C,hC,hSW⟩ :=(bF282 hInput) (2*A) (2*B)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hSW
  let T₁:= max T₀ 3
  have hT₁: 1< T₁:=(by norm_num: (1:ℝ)<3).trans_le (le_max_right _ _)
  have hlogT₁:= Real.log_pos hT₁
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log T₁)^2)] with N hN hlogN
  intro m u v hm hscale hTu huv hvT q hq hqB χ hχ
  letI: NeZero q:=⟨hq.ne'⟩
  let T:= N/(m:ℝ)
  let K:= C*T/(Real.log N)^A
  let P:= bF19 u v
  let a:ℕ→ ℂ:= fun p => χ ((m*p:ℕ): ZMod q)
  have hNpos: 0< N:= by linarith
  have hlogNpos: 0< Real.log N:= Real.log_pos (by linarith)
  have hTpos: 0< T:=(Real.exp_pos _).trans_le hscale
  have hlogT: Real.sqrt (Real.log N)≤ Real.log T:= by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hscale
  have hT₁exp: T₁≤ Real.exp (Real.sqrt (Real.log N)):= by
    rw [← Real.exp_log (zero_lt_one.trans hT₁)]
    exact Real.exp_le_exp.2 ((Real.le_sqrt hlogT₁.le hlogNpos.le).2 hlogN)
  have hT₀T: T₀≤ T:=((le_max_left _ _).trans hT₁exp).trans hscale
  have hpow2: Real.log N≤(Real.log T)^2:= by
    have hb:= pow_le_pow_left₀ (Real.sqrt_nonneg (Real.log N)) hlogT 2
    rwa [Real.sq_sqrt hlogNpos.le] at hb
  have hpow (D:ℝ) (hD: 0≤ D): (Real.log N)^D≤(Real.log T)^(2*D):= by
    calc
      _≤((Real.log T)^2)^D:= Real.rpow_le_rpow hlogNpos.le hpow2 hD
      _= _:= by rw [Real.rpow_mul ((Real.sqrt_nonneg (Real.log N)).trans hlogT),Real.rpow_two]
  have hK: 0≤ K:= by
    exact div_nonneg (mul_nonneg hC.le hTpos.le) (Real.rpow_pos_of_pos hlogNpos _).le
  have hsub (b:ℝ) (hub: u≤ b) (hbv: b≤ v):
      ‖∑ p∈ bF19 u b,a p‖ ≤ K:= by
    have h:= hT₀ T hT₀T u b hTu hub (hbv.trans hvT) q hq
      (hqB.trans (hpow B hB)) χ hχ
    have hp: ‖∑ p∈ bF19 u b,χ (p: ZMod q)‖ ≤ K:=
      h.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hTpos.le)
        (Real.rpow_pos_of_pos hlogNpos _) (hpow A hA))
    simp only [a,Nat.cast_mul,map_mul,← mul_sum,norm_mul]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hp)
  have hu0: 0≤ u:= hTpos.le.trans hTu
  have hvN: v≤2*N:= hvT.trans (mul_le_mul_of_nonneg_left
    (div_le_self hNpos.le (by exact_mod_cast (show 1≤ m from hm))) (by norm_num))
  let L:= ⌊2*N⌋₊
  have hTwo: (1:ℝ)≤2*N:= by linarith
  have hL: 1≤ L:= Nat.le_floor (by simpa only [Nat.cast_one] using hTwo)
  have hpP {p:ℕ} (hp: p∈ P): p.Prime∧ u<(p:ℝ)∧ (p:ℝ)≤ v:=
    (bF123 hu0 huv p).mp hp
  have hP: P⊆ range (L+1):=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((hpP hp).2.2.trans hvN)))
  have hpos: ∀ p∈ P,0< p:= fun p hp =>(hpP hp).1.pos
  have hprefix (k:ℕ) (_: k≤ L): ‖∑ p∈ P.filter (fun n => n≤ k),a p‖ ≤ K:= by
    by_cases huk: u≤(k:ℝ)
    · have hub: u≤ min v (k:ℝ):= le_min huv huk
      have he: P.filter (fun n => n≤ k)= bF19 u (min v (k:ℝ)):= by
        ext p
        simp only [P,mem_filter,bF123 hu0 huv,
          bF123 hu0 hub,le_min_iff,Nat.cast_le]
        tauto
      rw [he]
      exact hsub (min v (k:ℝ)) hub (min_le_left _ _)
    · have he: P.filter (fun n => n≤ k)= ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,hpk⟩ := mem_filter.mp hp
        exact huk ((hpP hp).2.1.le.trans (Nat.cast_le.mpr hpk))
      rw [he,sum_empty,norm_zero]
      exact hK
  refine ⟨hsub v huv le_rfl,?_⟩
  calc
    _≤2*Real.log (L:ℝ)*K:= bF324 P L hL hP hpos a hK hprefix
    _≤2*Real.log (2*N)*K:= by
      have hLp: (0:ℝ)< L:= by exact_mod_cast (show 0< L from hL)
      have hLN: (L:ℝ)≤2*N:= Nat.floor_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hLp hLN) (by norm_num)) hK
end
end H1LowTail
end

section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.bF25
namespace H1LowTail
section
theorem bF302 (hInput: TailSharedZero.Interval185) {ι: Type*} {A B:ℝ}
    (hA: 0≤ A) (hB: 0≤ B):
    ∃ C:ℝ,0< C∧ ∀ᶠ N:ℝ in atTop,
      ∀ (I: Finset ι) (m: ι→ ℕ) (u v: ι→ ℝ) (α γ: ι→ ℂ),
        (∀ i∈ I,0< m i∧ Real.exp (Real.sqrt (Real.log N))≤ N/(m i:ℝ)∧
          N/(m i:ℝ)≤ u i∧ u i≤ v i∧ v i≤2*(N/(m i:ℝ)))→
        ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log N)^B→
        ∀ χ: DirichletCharacter ℂ q,χ≠1→
        ‖∑ i∈ I,(α i*(∑ p∈ bF19 (u i) (v i),χ ((m i*p:ℕ): ZMod q))+
            γ i* ∑ p∈ bF19 (u i) (v i),
              Real.log (p:ℝ) • χ ((m i*p:ℕ): ZMod q))‖ ≤
          (C*N/(Real.log N)^A)*
            ∑ i∈ I,((‖α i‖+2*Real.log (2*N)*‖γ i‖)/(m i:ℝ)):= by
  obtain ⟨C,hC,hSW⟩ :=(bF149 hInput) hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW] with N hN
  intro I m u v α γ hI q hq hqB χ hχ
  let X (i: ι):= ∑ p∈ bF19 (u i) (v i),χ ((m i*p:ℕ): ZMod q)
  let Y (i: ι):= ∑ p∈ bF19 (u i) (v i),
    Real.log (p:ℝ) • χ ((m i*p:ℕ): ZMod q)
  change ‖∑ i∈ I,(α i*X i+γ i*Y i)‖ ≤ _
  calc
    _≤ ∑ i∈ I, ‖α i*X i+γ i*Y i‖ := norm_sum_le _ _
    _≤ ∑ i∈ I,
        (C*N/(Real.log N)^A)*((‖α i‖+2*Real.log (2*N)*‖γ i‖)/(m i:ℝ)):= by
      apply sum_le_sum
      intro i hi
      obtain ⟨hm,hscale,hTu,huv,hvT⟩ := hI i hi
      obtain ⟨hX,hY⟩ := hN (m i) (u i) (v i) hm hscale hTu huv hvT q hq hqB χ hχ
      calc
        _≤ ‖α i‖*‖X i‖ + ‖γ i‖*‖Y i‖ := by simpa only [norm_mul] using norm_add_le (α i*X i) (γ i*Y i)
        _≤ ‖α i‖*(C*(N/(m i:ℝ))/(Real.log N)^A)+
              ‖γ i‖*(2*Real.log (2*N)*(C*(N/(m i:ℝ))/(Real.log N)^A)):=
          add_le_add (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
        _= _:= by ring
    _= _:=(mul_sum _ _ _).symm
end
end H1LowTail
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
theorem bF364 {ι K: Type*} [Fintype ι] [Fintype K]
    (P: Finset (K × (ι→ ℕ))) (N:ℕ)
    (hP: ∀ z∈ P, ∀ j,z.2 j∈ Icc 1 N):
    (∑ z∈ P,1/((∏ j,z.2 j:ℕ):ℝ))≤
      (Fintype.card K:ℝ)*(∑ n∈ Icc 1 N,1/(n:ℝ))^(Fintype.card ι):= by
  let I:= Icc 1 N
  let grid:= Fintype.piFinset (fun _: ι => I)
  have hsub: P⊆ (univ: Finset K) ×ˢ grid:= by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (hP z hz)⟩
  have hinv (m: ι→ ℕ): 1/((∏ j,m j:ℕ):ℝ)= ∏ j,1/(m j:ℝ):= by
    simp only [Nat.cast_prod,one_div,prod_inv_distrib]
  have hgrid: (∑ m∈ grid, ∏ j,1/(m j:ℝ))=
      (∑ n∈ I,1/(n:ℝ))^(Fintype.card ι):= by
    unfold grid
    rw [← prod_univ_sum (fun _: ι => I) (fun _ n =>1/(n:ℝ))]
    simp
  calc
    _= ∑ z∈ P, ∏ j,1/(z.2 j:ℝ):= sum_congr rfl (fun z _ => hinv z.2)
    _≤ ∑ z∈(univ: Finset K) ×ˢ grid, ∏ j,1/(z.2 j:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ =>
        prod_nonneg (fun j _ => div_nonneg zero_le_one (Nat.cast_nonneg (z.2 j))))
    _= _:= by
      rw [sum_product]
      simp only [hgrid,sum_const,nsmul_eq_mul,card_univ,I]
end H1LowTail
end
end

section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.bF25
namespace H1LowTail
theorem bF173 {ι: Type*} [Fintype ι] {q:ℕ}
    (T: Finset (ι→ ℕ)) (kind: ι→ bF16) (N:ℕ) (β:ℕ→ ℝ)
    (χ: DirichletCharacter ℂ q)
    (hT: ∀ w∈ T,(∏ j,w j)∈ Icc 1 N)
    (hβ: ∀ n∈ Icc 1 N,β n=
      ∑ w∈ T.filter (fun w =>(∏ j,w j)= n), ∏ j,(kind j).eval (w j)):
    (∑ n∈ Icc 1 N,(β n:ℂ)*χ (n:ZMod q))=
      ∑ w∈ T,(((∏ j,(kind j).eval (w j)):ℝ):ℂ)* χ (((∏ j,w j):ℕ):ZMod q):= by
  classical
  let product (w: ι→ ℕ):= ∏ j,w j
  let weight (w: ι→ ℕ):ℝ:= ∏ j,(kind j).eval (w j)
  calc
    _= ∑ n∈ Icc 1 N, ∑ w∈ T.filter (fun w => product w= n),
          (weight w:ℂ)*χ (n:ZMod q):= by
      refine sum_congr rfl (fun n hn => ?_)
      rw [hβ n hn,Complex.ofReal_sum,sum_mul]
    _= ∑ n∈ Icc 1 N, ∑ w∈ T.filter (fun w => product w= n),
          (weight w:ℂ)*χ (product w:ZMod q):= by
      refine sum_congr rfl (fun _ _ => sum_congr rfl (fun w hw => ?_))
      rw [(mem_filter.mp hw).2]
    _= _:= sum_fiberwise_of_maps_to hT (fun w =>(weight w:ℂ)*χ (product w:ZMod q))
section
theorem bF147 (hInput: TailSharedZero.Interval185) {ι: Type*} [Fintype ι] [DecidableEq ι]
    {A B:ℝ} (hA: 0≤ A) (hB: 0≤ B):
    ∃ C:ℝ,0< C∧ ∀ᶠ N:ℝ in atTop,
      ∀ (T: Finset (ι→ ℕ)) (lo hi: ι→ ℝ) (Z:ℝ) (kind: ι→ bF16),
      2* Real.exp (Real.sqrt (Real.log N))≤ Z→
      (∀ w,w∈ T↔
        (∀ j,lo j<(w j:ℝ)∧ (w j:ℝ)≤ hi j)∧
        N<((∏ j,w j:ℕ):ℝ)∧ ((∏ j,w j:ℕ):ℝ)≤2*N∧
        Squarefree (∏ j,w j)∧ ∀ r:ℕ,r.Prime→ r∣ (∏ j,w j)→ Z<(r:ℝ))→
      ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log N)^B→
      ∀ χ: DirichletCharacter ℂ q,χ≠1→
      ∃ I: Finset (ι × (ι→ ℕ)),
        (∀ b∈ I, ∀ j,b.2 j∈ Icc 1 ⌊2*N⌋₊)∧
        ‖∑ w∈ T,(((∏ j,(kind j).eval (w j)):ℝ):ℂ)* χ (((∏ j,w j):ℕ):ZMod q)‖ ≤
          (C*N/(Real.log N)^A)* ∑ b∈ I,
            ((|(bF17 kind b.1 b.2).1| +
              2*Real.log (2*N)*|(bF17 kind b.1 b.2).2|)/
              ((∏ j,b.2 j:ℕ):ℝ)):= by
  classical
  obtain ⟨C,hC,hSW⟩ :=bF302 hInput (ι:=ι × (ι→ ℕ)) hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW,eventually_ge_atTop (1:ℝ)] with N hN hN₀
  intro T lo hi Z kind hZ hT q hq hqB χ hχ
  have hn: 0< N:= lt_of_lt_of_le (by norm_num) hN₀
  have hs (w: ι→ ℕ) (hw: w∈ T): Squarefree (∏ j,w j):=((hT w).mp hw).2.2.2.1
  have hgt (w: ι→ ℕ) (hw: w∈ T): 1<(∏ j,w j):= by
    have h:= hN₀.trans_lt ((hT w).mp hw).2.1
    exact_mod_cast h
  obtain ⟨I,P,hI,hP,hSum⟩ := bF280 T kind χ hs hgt
  let c (b: ι × (ι→ ℕ)):ℕ:= ∏ j,b.2 j
  let α (b: ι × (ι→ ℕ)):ℂ:=(bF17 kind b.1 b.2).1
  let γ (b: ι × (ι→ ℕ)):ℂ:=(bF17 kind b.1 b.2).2
  have hFiber (b: ι × (ι→ ℕ)) (hb: b∈ I):
      ∃ u v:ℝ,0< c b∧ Real.exp (Real.sqrt (Real.log N))≤ N/(c b:ℝ)∧
        N/(c b:ℝ)≤ u∧ u≤ v∧ v≤2*N/(c b:ℝ)∧ P b= bF19 u v:=
    bF279 T lo hi N Z hn hZ hT b.1 b.2 (P b) ((hI b).mp hb) (hP b)
  choose! u v hInterval using hFiber
  have hScale (b: ι × (ι→ ℕ)) (hb: b∈ I):
      0< c b∧ Real.exp (Real.sqrt (Real.log N))≤ N/(c b:ℝ)∧
        N/(c b:ℝ)≤ u b∧ u b≤ v b∧ v b≤2*(N/(c b:ℝ)):= by
    obtain ⟨hp,hscale,hl,hlu,hh,_⟩ := hInterval b hb
    exact ⟨hp,hscale,hl,hlu,by simpa only [mul_div_assoc] using hh⟩
  have hBound:= hN I c u v α γ hScale q hq hqB χ hχ
  have hsumIntervals:
      (∑ w∈ T,(((∏ j,(kind j).eval (w j)):ℝ):ℂ)* χ (((∏ j,w j):ℕ):ZMod q))=
        ∑ b∈ I,
          (α b*(∑ p∈ bF19 (u b) (v b),χ ((c b*p:ℕ):ZMod q))+
          γ b*(∑ p∈ bF19 (u b) (v b),Real.log (p:ℝ) • χ ((c b*p:ℕ):ZMod q))):= by
    rw [hSum]
    refine sum_congr rfl ?_
    intro b hb
    rw [(hInterval b hb).2.2.2.2.2]
  refine ⟨I, ?_, ?_⟩
  · intro b hb j
    obtain ⟨p,hp⟩ :=(hI b).mp hb
    obtain ⟨hw,hprime,_⟩ :=(hP b p).mp hp
    have hN₂:=((hT _).mp hw).2.2.1
    rw [bF33] at hN₂
    have hc: 0< c b:=(hScale b hb).1
    have hdvd: b.2 j∣ c b:= dvd_prod_of_mem b.2 (mem_univ j)
    have hjpos: 0< b.2 j:= by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he] at hdvd
      obtain ⟨r,hr⟩ := hdvd
      exact hc.ne' (by simpa only [zero_mul] using hr)
    have hc_le: c b≤ c b*p:= calc
      c b= c b*1:=(Nat.mul_one _).symm
      _≤ _:= Nat.mul_le_mul_left (c b) (show 1≤ p from hprime.pos)
    have hj_le:=(Nat.le_of_dvd hc hdvd).trans hc_le
    have hjR: (b.2 j:ℝ)≤((c b*p:ℕ):ℝ):= by exact_mod_cast hj_le
    exact mem_Icc.mpr ⟨hjpos,Nat.le_floor (hjR.trans hN₂)⟩
  · rw [hsumIntervals]
    simpa only [α,γ,c,Complex.norm_real,Real.norm_eq_abs] using hBound
end
private theorem bF281 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (kind: ι→ bF16) (i: ι) (m: ι→ ℕ) {H:ℝ} (hH: 1≤ H)
    (hlog: ∀ j,0≤ Real.log (m j:ℝ)∧ Real.log (m j:ℝ)≤ H):
    |(bF17 kind i m).1| ≤ H^(Fintype.card ι)∧
      |(bF17 kind i m).2| ≤ H^((univ.erase i).card):= by
  let s:=(univ: Finset ι).erase i
  let w:= ∏ j∈ s,(kind j).eval (m j)
  have hH₀: 0≤ H:=(by norm_num: (0:ℝ)≤1).trans hH
  have hμ (j: ι): |(ArithmeticFunction.moebius (m j):ℝ)| ≤1:= by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m j))
  have hweight (j: ι): |(kind j).eval (m j)| ≤ H:= by
    cases hj: kind j with
    | constant => simpa only [hj,bF16.eval,abs_one] using hH
    | moebius =>
      simpa only [hj,bF16.eval] using (hμ j).trans hH
    | logarithm =>
      simpa only [hj,bF16.eval,abs_of_nonneg (hlog j).1] using (hlog j).2
  have hw: |w| ≤ H^s.card:= by
    change |∏ j∈ s,(kind j).eval (m j)| ≤ H^s.card
    rw [Finset.abs_prod]
    calc
      _≤ ∏ _j∈ s,H:= prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hweight j)
      _= _:= by simp
  have hpows: H^s.card*H= H^(Fintype.card ι):= by
    rw [← pow_succ]
    congr 1
    simpa only [s,card_univ] using card_erase_add_one (mem_univ i)
  have hwsmall: |w| ≤ H^(Fintype.card ι):=
    hw.trans (by rw [← hpows]; exact le_mul_of_one_le_right (pow_nonneg hH₀ _) hH)
  cases hi: kind i with
  | constant =>
    simpa only [bF17,hi,abs_zero] using
      And.intro hwsmall (pow_nonneg hH₀ s.card)
  | moebius =>
    have habs: |-(ArithmeticFunction.moebius (m i):ℝ)*w| ≤ H^(Fintype.card ι):= by
      rw [abs_mul,abs_neg]
      calc
        _≤1*|w| := mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
        _≤ _:= by simpa only [one_mul] using hwsmall
    simpa only [bF17,hi,abs_zero] using
      And.intro habs (pow_nonneg hH₀ s.card)
  | logarithm =>
    have habs: |Real.log (m i:ℝ)*w| ≤ H^(Fintype.card ι):= by
      rw [abs_mul,abs_of_nonneg (hlog i).1,← hpows,mul_comm (H^s.card) H]
      exact mul_le_mul (hlog i).2 hw (abs_nonneg _) hH₀
    simpa only [bF17,hi] using And.intro habs hw
theorem bF261 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (kind: ι→ bF16) {N:ℝ} (hN: 1≤ N) (I: Finset (ι × (ι→ ℕ)))
    (hI: ∀ b∈ I, ∀ j,b.2 j∈ Icc 1 ⌊2*N⌋₊):
    let H:= max 1 (Real.log (2*N))
    (∑ b∈ I,((|(bF17 kind b.1 b.2).1| +
      2*Real.log (2*N)*|(bF17 kind b.1 b.2).2|)/((∏ j,b.2 j:ℕ):ℝ)))≤
      (3*H^(Fintype.card ι))*((Fintype.card ι:ℝ)*
        (∑ j∈ Icc 1 ⌊2*N⌋₊,1/(j:ℝ))^(Fintype.card ι)):= by
  classical
  let H:= max 1 (Real.log (2*N))
  have hH: 1≤ H:= le_max_left _ _
  have hH₀: 0≤ H:=(by norm_num: (0:ℝ)≤1).trans hH
  have hterm (b: ι × (ι→ ℕ)) (hb: b∈ I):
      |(bF17 kind b.1 b.2).1| +
        2*Real.log (2*N)*|(bF17 kind b.1 b.2).2| ≤3*H^(Fintype.card ι):= by
    have hm (j: ι):= mem_Icc.mp (hI b hb j)
    have hlog (j: ι): 0≤ Real.log (b.2 j:ℝ)∧ Real.log (b.2 j:ℝ)≤ H:= by
      have hj: (1:ℝ)≤ b.2 j:= by exact_mod_cast (hm j).1
      have hjFloor: (b.2 j:ℝ)≤(⌊2*N⌋₊:ℝ):= by exact_mod_cast (hm j).2
      have hj₂: (b.2 j:ℝ)≤2*N:= hjFloor.trans (Nat.floor_le (by linarith))
      exact ⟨Real.log_nonneg hj,(Real.log_le_log (by linarith) hj₂).trans (le_max_right _ _)⟩
    obtain ⟨hα,hγ⟩ := bF281 kind b.1 b.2 hH hlog
    have hpow: H^((univ.erase b.1).card)*H= H^(Fintype.card ι):= by
      rw [← pow_succ]
      congr 1
      simpa only [card_univ] using card_erase_add_one (mem_univ b.1)
    calc
      _≤ H^(Fintype.card ι)+(2*H)*H^((univ.erase b.1).card):= by
        apply add_le_add hα
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          hγ (abs_nonneg _) (by positivity)
      _=3*H^(Fintype.card ι):= by rw [← hpow]; ring
  dsimp only
  calc
    _≤ ∑ b∈ I,(3*H^(Fintype.card ι))*(1/((∏ j,b.2 j:ℕ):ℝ)):= by
      apply sum_le_sum
      intro b hb
      simpa only [div_eq_mul_inv,one_mul] using
        (mul_le_mul_of_nonneg_right (hterm b hb) (by positivity:
          0≤(((∏ j,b.2 j:ℕ):ℝ))⁻¹))
    _=(3*H^(Fintype.card ι))*(∑ b∈ I,1/((∏ j,b.2 j:ℕ):ℝ)):=
      (mul_sum _ _ _).symm
    _≤ _:= mul_le_mul_of_nonneg_left (bF364 I ⌊2*N⌋₊ hI) (by positivity)
end H1LowTail
end

section
noncomputable section
open Filter Finset TwinH2.bF23
open scoped BigOperators Topology Classical
namespace H1LowTail
section
theorem bF86 (hInput: TailSharedZero.Interval185)
    {ι: Type*} [Fintype ι] [DecidableEq ι] (A B:ℕ):
    ∃ C>(0:ℝ), ∀ᶠ N:ℝ in atTop,
      ∀ (T: Finset (ι→ ℕ)) (lo hi: ι→ ℝ) (Z:ℝ) (kind: ι→ bF16),
      2*Real.exp (Real.sqrt (Real.log N))≤ Z→
      (∀ w,w∈ T↔
        (∀ j,lo j<(w j:ℝ)∧ (w j:ℝ)≤ hi j)∧
        N<((∏ j,w j:ℕ):ℝ)∧ ((∏ j,w j:ℕ):ℝ)≤2*N∧
        Squarefree (∏ j,w j)∧ ∀ p:ℕ,p.Prime→ p∣ (∏ j,w j)→ Z<(p:ℝ))→
      ∀ β:ℕ→ ℝ,
      (∀ n∈ Icc 1 ⌊2*N⌋₊,β n=
        ∑ w∈ T.filter (fun w =>(∏ j,w j)= n), ∏ j,(kind j).eval (w j))→
      ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log N)^B→
      ∀ χ: DirichletCharacter ℂ q,χ≠1→
      ‖∑ n∈ Icc 1 ⌊2*N⌋₊,(β n:ℂ)*χ (n: ZMod q)‖ ≤ C*N/(Real.log N)^A:= by
  let k:= Fintype.card ι
  obtain ⟨C,hC,hSW⟩ :=bF147 hInput (ι:= ι)
    (A:=((A+2*k:ℕ):ℝ)) (B:=(B:ℝ)) (by positivity) (by positivity)
  let K:=(3:ℝ)*(k:ℝ)*(6:ℝ)^k
  refine ⟨C*K+1,by dsimp only [K]; positivity, ?_⟩
  filter_upwards [hSW,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with N hAt hN hL
  let L:= Real.log N
  have hL₀: 0< L:= zero_lt_one.trans_le hL
  have hN₀: 0< N:= by linarith
  intro T lo hi Z kind hZ hT β hβ q hq hqB χ hχ
  have hP (w: ι→ ℕ) (hw: w∈ T): (∏ j,w j)∈ Icc 1 ⌊2*N⌋₊:= by
    obtain ⟨_,hlow,hhigh,_,_⟩ :=(hT w).mp hw
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (hN₀.trans hlow),Nat.le_floor hhigh⟩
  rw [bF173 T kind _ β χ hP hβ]
  obtain ⟨I,hI,hBound⟩ := hAt T lo hi Z kind hZ hT q hq
    (by simpa only [Real.rpow_natCast] using hqB) χ hχ
  rw [Real.rpow_natCast] at hBound
  have hlog: Real.log (2*N)≤2*L:= by
    rw [Real.log_mul (by norm_num) hN₀.ne']
    linarith only [Real.log_le_log (by norm_num: (0:ℝ)<2) hN]
  have hH: max 1 (Real.log (2*N))≤2*L:= max_le (by linarith only [hL]) hlog
  have hfloor: (1:ℝ)≤(⌊2*N⌋₊:ℕ):= by
    have h: (1:ℕ)≤ ⌊2*N⌋₊:= Nat.le_floor (show ((1:ℕ):ℝ)≤2*N by push_cast; linarith)
    exact_mod_cast h
  have hfloor_log: Real.log (⌊2*N⌋₊:ℕ)≤ Real.log (2*N):=
    Real.log_le_log (zero_lt_one.trans_le hfloor) (Nat.floor_le (by positivity))
  have hHarmonic: (∑ j∈ Icc 1 ⌊2*N⌋₊,1/(j:ℝ))≤3*L:=
    (bF90 _).trans (by linarith only [hfloor_log,hlog,hL])
  have hMass:= bF261 kind (show 1≤ N by linarith) I hI
  dsimp only at hMass
  calc
    _≤(C*N/L^(A+2*k))*((3*(max 1 (Real.log (2*N)))^k)*
        ((k:ℝ)*(∑ j∈ Icc 1 ⌊2*N⌋₊,1/(j:ℝ))^k)):=
      hBound.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
    _≤(C*N/L^(A+2*k))*((3*(2*L)^k)*((k:ℝ)*(3*L)^k)):= by
      gcongr
    _=(C*K)*N/L^A:= by
      dsimp only [K]
      rw [show (6:ℝ)=2*3 by norm_num]
      rw [pow_add,pow_mul]
      simp only [mul_pow]
      field_simp [hL₀.ne']
      ring
    _≤ _:= by gcongr; linarith
end
end H1LowTail
end
end

section
noncomputable section
open Filter
open scoped Topology
namespace H1Tail.TypeIII
theorem bF97 (B:ℕ):
    ∀ᶠ x:ℝ in atTop,
      let z:= ⌈bF10 x⌉₊-1
      1≤ z∧ (Real.log x)^B≤(z:ℝ)∧
      (∀ N:ℝ,1≤ N→ N≤ x→2*Real.exp (Real.sqrt (Real.log N))≤(z:ℝ))∧
      ∀ p:ℕ,z< p↔ bF10 x≤(p:ℝ):= by
  have hlarge: Tendsto (fun x:ℝ =>(Real.log x)^(1/4:ℝ)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num: (0:ℝ)<1/4)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop (1:ℝ),
    hlarge.eventually_ge_atTop (4*((B:ℝ)+4))] with x hx hL hu
  let L:= Real.log x
  let u:= L^(1/4:ℝ)
  let Z:= bF10 x
  let z:= ⌈Z⌉₊-1
  have hx₀: 0< x:= by linarith
  have hL₀: 0< L:= by positivity
  have hu₀: 0< u:= by dsimp only [u]; positivity
  have hBu: 4*(B:ℝ)+16≤ u:= by linarith only [hu]
  have hu₁: 1≤ u:= by linarith [Nat.cast_nonneg (α:= ℝ) B]
  have hlogL: Real.log L≤4*u:= by
    have h:= Real.log_le_sub_one_of_pos hu₀
    dsimp only [u] at h
    rw [Real.log_rpow hL₀] at h
    linarith
  have hu₂: u^2= Real.sqrt L:= by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hu₄: u^4= L:= by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hlogZ: Real.log Z= L/Real.log L:= by
    dsimp only [Z,bF10,L]
    rw [Real.log_rpow hx₀]
    ring
  have hroot: 2*u^2≤ Real.log Z:= by
    rw [hlogZ,le_div_iff₀ (Real.log_pos hL), ← hu₄]
    calc
      _≤2*u^2*(4*u):= mul_le_mul_of_nonneg_left hlogL (by positivity)
      _= u^3*8:= by ring
      _≤ u^3*u:= by
        refine mul_le_mul_of_nonneg_left (show 8≤ u by linarith [Nat.cast_nonneg (α:= ℝ) B])
          (by positivity)
      _= _:= by ring
  have hBlog: (B:ℝ)*Real.log L≤ u^2:= calc
    _≤(B:ℝ)*(4*u):= mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)
    _=(4*(B:ℝ))*u:= by ring
    _≤ u*u:= mul_le_mul_of_nonneg_right (by linarith only [hBu]) hu₀.le
    _= _:= by ring
  have h4: Real.log 4≤ u^2:= by
    have h:= Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    have hu₄': 4≤ u:= by linarith [Nat.cast_nonneg (α:= ℝ) B]
    nlinarith only [h,hu₄',mul_nonneg hu₀.le (sub_nonneg.mpr hu₁)]
  have hZ₀: 0< Z:= Real.rpow_pos_of_pos hx₀ _
  have hlogCut: 2*L^B≤ Z:= by
    apply (Real.log_le_log_iff (by positivity) hZ₀).mp
    rw [Real.log_mul (by norm_num) (pow_pos hL₀ _).ne',Real.log_pow]
    have h2:= Real.log_le_log (show (0:ℝ)<2 by norm_num) (show (2:ℝ)≤4 by norm_num)
    linarith only [hroot,hBlog,h4,h2]
  have hZ2: 2≤ Z:= by nlinarith only [hlogCut,one_le_pow₀ hL.le (n:= B)]
  have hceil: Z≤(⌈Z⌉₊:ℝ):= Nat.le_ceil _
  have hceil₁: 1≤ ⌈Z⌉₊:= by
    exact_mod_cast (show (1:ℝ)≤(⌈Z⌉₊:ℝ) by linarith)
  have hz: Z/2≤(z:ℝ):= by
    dsimp only [z]
    rw [Nat.cast_sub hceil₁,Nat.cast_one]
    linarith
  refine ⟨?_,by linarith only [hlogCut,hz],?_,?_⟩
  · exact_mod_cast (show (1:ℝ)≤(z:ℝ) by linarith)
  · intro N hN hNx
    have hNs: Real.sqrt (Real.log N)≤ u^2:= by
      rw [hu₂]
      exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hNx)
    have hExp: 4*Real.exp (Real.sqrt (Real.log N))≤ Z:= by
      apply (Real.log_le_log_iff (by positivity) hZ₀).mp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      linarith only [hroot,hNs,h4]
    linarith only [hExp,hz]
  · intro p
    change ⌈Z⌉₊-1< p↔ Z≤(p:ℝ)
    rw [← Nat.ceil_le]
    omega
end H1Tail.TypeIII
end
end

section
noncomputable section
open Filter Finset ArithmeticFunction H1LowTail
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
private theorem bF253 (z:ℝ) (n:ℕ):
    n.Coprime (bF8 z)↔
      ∀ p:ℕ,p.Prime→ p∣ n→ z≤(p:ℝ):= by
  refine ⟨fun h _ hp hd => bF37 h hp hd,fun h => ?_⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n.gcd (bF8 z)≠1 from hn)
  have hpP: p∈(bF8 z).primeFactors:= Nat.mem_primeFactors.mpr
    ⟨hp,hd.trans (Nat.gcd_dvd_right _ _),(bF208 z).ne_zero⟩
  rw [bF57] at hpP
  exact (mem_filter.mp hpP).2.not_ge (h p hp (hd.trans (Nat.gcd_dvd_left _ _)))
theorem bF152
    (fs: List (ArithmeticFunction ℝ)) (P:ℕ) (z:ℕ) (N:ℝ)
    (lo hi: Fin fs.length→ ℕ) (kind: Fin fs.length→ bF16)
    (hP: ∀ n:ℕ,n.Coprime P↔ ∀ p:ℕ,p.Prime→ p∣ n→ z< p)
    (hF: ∀ (i: Fin fs.length) (n:ℕ),0< n→
      fs[i.val] n= if lo i< n∧ n≤ hi i∧ n.Coprime P then (kind i).eval n else 0):
    let T:=(Fintype.piFinset (fun i => Ioc (lo i) (hi i))).filter
      (fun w => N<((∏ i,w i:ℕ):ℝ)∧ ((∏ i,w i:ℕ):ℝ)≤2*N∧
        Squarefree (∏ i,w i)∧ ∀ p:ℕ,p.Prime→ p∣ (∏ i,w i:ℕ)→ z< p)
    ∀ n:ℕ,0< n→
      (if N<(n:ℝ)∧ (n:ℝ)≤2*N∧ Squarefree n∧ n.Coprime P then fs.prod n else 0)=
        ∑ w∈ T.filter (fun w =>(∏ i,w i)= n), ∏ i,(kind i).eval (w i):= by
  intro T n hn
  let isInBand (m:ℕ):= N<(m:ℝ)∧ (m:ℝ)≤2*N∧ Squarefree m∧ m.Coprime P
  let U:=(Fintype.piFinset (fun _: Fin fs.length => n.divisors)).filter
    (fun w =>(∏ i,w i)= n)
  have hU (w: Fin fs.length→ ℕ) (hw: w∈ U):
      (∏ i,w i)= n∧ ∀ i,0< w i∧ w i∣ n:= by
    refine ⟨(mem_filter.mp hw).2,fun i => ?_⟩
    have hd:= Fintype.mem_piFinset.mp (mem_filter.mp hw).1 i
    exact ⟨Nat.pos_of_mem_divisors hd,Nat.dvd_of_mem_divisors hd⟩
  have hT (w: Fin fs.length→ ℕ):
      w∈ T.filter (fun w =>(∏ i,w i)= n)↔
        (∀ i,lo i< w i∧ w i≤ hi i)∧ (∏ i,w i)= n∧ isInBand n:= by
    change w∈ _↔ _
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_Ioc,isInBand,hP]
    constructor
    · rintro ⟨⟨hbox,hband⟩,he⟩
      exact ⟨hbox,he,he ▸ hband⟩
    · rintro ⟨hbox,he,hband⟩
      exact ⟨⟨hbox,he.symm ▸ hband⟩,he⟩
  change (if isInBand n then fs.prod n else 0)= _
  by_cases hband: isInBand n
  · rw [if_pos hband,bF218 fs hn]
    have hsub: T.filter (fun w =>(∏ i,w i)= n)⊆ U:= by
      intro w hw
      have he:=((hT w).mp hw).2.1
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩),he⟩
      rw [← he]
      exact dvd_prod_of_mem w (mem_univ i)
    have hcop (w: Fin fs.length→ ℕ) (hw: w∈ U) (i: Fin fs.length):
        (w i).Coprime P:= by
      apply (hP _).mpr
      intro p hp hd
      exact (hP n).mp hband.2.2.2 p hp (hd.trans ((hU w hw).2 i).2)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro w hw
      apply prod_congr rfl
      intro i _
      have hb:=((hT w).mp hw).1 i
      rw [hF i (w i) ((hU w (hsub hw)).2 i).1,if_pos ⟨hb.1,hb.2,hcop w (hsub hw) i⟩]
    · intro w hw hnot
      have hnbox: ¬ ∀ i,lo i< w i∧ w i≤ hi i:=
        fun hb => hnot ((hT w).mpr ⟨hb,(hU w hw).1,hband⟩)
      obtain ⟨i,hi'⟩ := not_forall.mp hnbox
      apply prod_eq_zero (mem_univ i)
      rw [hF i (w i) ((hU w hw).2 i).1]
      exact if_neg (fun h => hi' ⟨h.1,h.2.1⟩)
  · rw [if_neg hband]
    exact (sum_eq_zero (fun w hw =>(hband ((hT w).mp hw).2.2).elim)).symm
section
theorem bF92 (hInput: TailSharedZero.Interval185) (k A B:ℕ):
    ∃ C>(0:ℝ), ∀ᶠ N:ℝ in atTop,
      ∀ (P z y:ℕ) (j: Fin 6) (boxes: List (Finset ℕ)) (labels: List Bool) (b: Bool),
      let fs:= bF32 P (bF14 y j) boxes
      let axis:=((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      axis.length= k→
      (∀ B₀∈ boxes, ∃ lo hi:ℕ,B₀= Ioc lo hi)→
      (∀ n:ℕ,n.Coprime P↔ ∀ p:ℕ,p.Prime→ p∣ n→ z< p)→
      2*Real.exp (Real.sqrt (Real.log N))≤(z:ℝ)→
      ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log N)^B→ ∀ χ: DirichletCharacter ℂ q,χ≠1→
      ‖∑ n∈ Icc 1 ⌊2*N⌋₊,
        ((if N<(n:ℝ)∧ (n:ℝ)≤2*N∧ Squarefree n∧ n.Coprime P then
            bF118 fs labels b n else 0:ℝ):ℂ)*χ (n: ZMod q)‖ ≤
        C*N/(Real.log N)^A:= by
  obtain ⟨C,hC,hSW⟩ :=bF86 hInput (ι:= Fin k) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW] with N hAt
  intro P z y j boxes labels b fs axis hk hBoxes hP hZ q hq hqB χ hχ
  obtain ⟨lo,hi,kind,hF⟩ := bF409 P y j boxes labels b hBoxes
  subst k
  let T:=(Fintype.piFinset (fun i => Ioc (lo i) (hi i))).filter
    (fun w => N<((∏ i,w i:ℕ):ℝ)∧ ((∏ i,w i:ℕ):ℝ)≤2*N∧
      Squarefree (∏ i,w i)∧ ∀ p:ℕ,p.Prime→ p∣ (∏ i,w i:ℕ)→ z< p)
  refine hAt T (fun i => lo i) (fun i => hi i) z kind hZ ?_ _ ?_ q hq hqB χ hχ
  · intro w
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_Ioc,Nat.cast_lt,Nat.cast_le]
    rfl
  · intro n hn
    exact bF152 axis P z N lo hi kind hP hF n (mem_Icc.mp hn).1
end
section
theorem bF76 (hInput: TailSharedZero.Interval185)
    (k A B:ℕ) {η:ℝ} (hη: 0< η):
    ∃ C>(0:ℝ), ∀ᶠ x:ℝ in atTop,
      ∀ (N:ℝ),x^η≤ N→ N≤ x→
      ∀ (y:ℕ) (j: Fin 6) (boxes: List (Finset ℕ)) (labels: List Bool) (b: Bool),
      let P:= bF8 (bF10 x)
      let fs:= bF32 P (bF14 y j) boxes
      let axis:=((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      axis.length= k→
      (∀ B₀∈ boxes, ∃ lo hi:ℕ,B₀= Ioc lo hi)→
      ∀ q:ℕ,0< q→(q:ℝ)≤(Real.log N)^B→ ∀ χ: DirichletCharacter ℂ q,χ≠1→
      ‖∑ n∈ Icc 1 ⌊2*N⌋₊,
        ((if N<(n:ℝ)∧ (n:ℝ)≤2*N∧ Squarefree n∧ n.Coprime P then
            bF118 fs labels b n else 0:ℝ):ℂ)*χ (n: ZMod q)‖ ≤
        C*N/(Real.log N)^A:= by
  obtain ⟨C,hC,hSW⟩ :=(bF92 hInput) k A B
  obtain ⟨N₀,hAt⟩ := eventually_atTop.1 hSW
  refine ⟨C,hC,?_⟩
  filter_upwards [bF97 0,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 1 N₀)] with x hZ hx
  intro N hxN hNx y j boxes labels b P fs axis hk hBoxes
  let z:= ⌈bF10 x⌉₊-1
  have hNP: N₀≤ N:=(le_max_right 1 N₀).trans (hx.trans hxN)
  have hN: 1≤ N:=(le_max_left 1 N₀).trans (hx.trans hxN)
  have hP (n:ℕ): n.Coprime P↔ ∀ p:ℕ,p.Prime→ p∣ n→ z< p:=
    (bF253 _ n).trans
      (forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ =>(hZ.2.2.2 p).symm)
  exact hAt N hNP P z y j boxes labels b hk hBoxes hP (hZ.2.2.1 N hN hNx)
end
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private theorem bF425 (N q b:ℕ):
    ((Icc 1 N).filter fun n => n.Coprime q∧ Nat.ModEq q n b).card≤ N/q+1:= by
  let F:=(Icc 1 N).filter fun n => n.Coprime q∧ Nat.ModEq q n b
  have hm: Set.MapsTo (fun n:ℕ => n/q) (F: Set ℕ) (range (N/q+1): Set ℕ):= by
    intro n hn
    have hn': n∈ F:= hn
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn').1).2))
  have hi: (F: Set ℕ).InjOn (fun n:ℕ => n/q):= by
    intro n hn m hm heq
    change n/q= m/q at heq
    have hn': n∈ F:= hn
    have hm': m∈ F:= hm
    have hmod: n % q= m % q:=
      (mem_filter.mp hn').2.2.trans (mem_filter.mp hm').2.2.symm
    calc
      n= n % q+ q*(n/q):=(Nat.mod_add_div n q).symm
      _= m % q+ q*(m/q):= by rw [hmod,heq]
      _= m:= Nat.mod_add_div m q
  simpa only [card_range] using card_le_card_of_injOn (fun n:ℕ => n/q) hm hi
theorem bF212 (N q:ℕ) (β:ℕ→ ℝ):
    0≤ bF20 (Icc 1 N) β q q:= by
  unfold bF20
  exact sum_nonneg (fun b _ => mul_self_nonneg _)
theorem bF199 (N q:ℕ) (hq: 0< q) (β:ℕ→ ℝ):
    bF20 (Icc 1 N) β q q≤
      (((N/q:ℕ):ℝ)+1)* coprimeMass (Icc 1 N) (fun n =>(β n)^2) q:= by
  have hme:=
    bF73 (Icc 1 N) β (q:= q) (r:= q) hq
  simp only [Nat.gcd_self, ← pow_two] at hme
  rw [← hme]
  calc
    _≤ ∑ b∈ bF15 q,(bF18 (Icc 1 N) β q q b)^2:=
      sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _≤ ∑ b∈ bF15 q,
        (((N/q:ℕ):ℝ)+1)* bF18 (Icc 1 N) (fun n =>(β n)^2) q q b:= by
      apply sum_le_sum
      intro b _
      let F:=(Icc 1 N).filter fun n => n.Coprime q∧ Nat.ModEq q n b
      have hF: (F.card:ℝ)≤((N/q:ℕ):ℝ)+1:= by
        exact_mod_cast bF425 N q b
      have hcs: (∑ n∈ F,β n)^2≤(F.card:ℝ)* ∑ n∈ F,(β n)^2:= by
        simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
          (sum_mul_sq_le_sq_mul_sq F (fun _ =>(1:ℝ)) β)
      simp only [bF18, ← sum_filter]
      exact hcs.trans (mul_le_mul_of_nonneg_right hF (sum_nonneg (fun _ _ => sq_nonneg _)))
    _= _:= by
      rw [← mul_sum,bF60 _ _ hq (dvd_refl q)]
theorem bF223 (N q:ℕ) (hq: 0< q) (β:ℕ→ ℝ) {B:ℝ}
    (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B):
    bF20 (Icc 1 N) β q q≤(((N/q:ℕ):ℝ)+1)*(N:ℝ)*B^2:= by
  calc
    _≤(((N/q:ℕ):ℝ)+1)* coprimeMass (Icc 1 N) (fun n =>(β n)^2) q:=
      bF199 N q hq β
    _≤(((N/q:ℕ):ℝ)+1)*((N:ℝ)*B^2):= by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold coprimeMass
      calc
        _≤ ∑ n∈ Icc 1 N,B^2:= by
          apply sum_le_sum
          intro n hn
          split_ifs
          · change (β n)^2≤ B^2
            rw [← sq_abs (β n)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hβ n hn) 2
          · exact sq_nonneg _
        _= _:= by simp
    _= _:= by ring
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF141 {j Q:ℕ} (hj: 0< j) (hjQ: j≤ Q):
    j.primeFactors.card≤ Q.log2:= by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc
    2^j.primeFactors.card= ∏ p∈ j.primeFactors,(2:ℕ):= by simp
    _≤ ∏ p∈ j.primeFactors,p:=
      prod_le_prod' (fun p hp =>(Nat.mem_primeFactors.mp hp).1.two_le)
    _≤ j:= Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
    _≤ Q:= hjQ
private def bF31 (β:ℕ→ ℝ) (j n:ℕ):ℝ:=
  if n.Coprime j then 0 else β n
theorem bF172 (P: Finset ℕ) (β:ℕ→ ℝ) (S j b:ℕ):
    bF18 P β S S b - bF18 P β (S*j) S b=
      bF18 P (bF31 β j) S S b:= by
  unfold bF18
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [bF31,Nat.coprime_mul_iff_right]
  simp only [Nat.Coprime]
  by_cases h1: n.gcd S=1 <;> by_cases h2: n.gcd j=1 <;> by_cases h3: Nat.ModEq S n b <;>
    simp [h1,h2,h3]
private theorem bF438 (N Z j:ℕ) (hZ: 0< Z) (hj: j≠0) (P: Finset ℕ)
    (hP: P⊆ Icc 1 N) (hrough: ∀ n∈ P, ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p):
    (P.filter fun n => ¬ n.Coprime j).card≤ j.primeFactors.card*(N/Z):= by
  let J:= j.primeFactors.filter (fun p => Z≤ p)
  let multiples:= fun p:ℕ =>(range (N+1)).filter (fun n => n≠0∧ p∣ n)
  have hsub: P.filter (fun n => ¬ n.Coprime j)⊆ J.biUnion multiples:= by
    intro n hn
    obtain ⟨hnP,hnj⟩ := mem_filter.mp hn
    have hnN:= mem_Icc.mp (hP hnP)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n.gcd j≠1 from hnj)
    have hpn:= hpd.trans (Nat.gcd_dvd_left n j)
    have hpj:= hpd.trans (Nat.gcd_dvd_right n j)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpj,hj⟩,
      hrough n hnP p hp hpn⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnN.2),
        Nat.ne_of_gt hnN.1,hpn⟩⟩
  calc
    _≤(J.biUnion multiples).card:= card_le_card hsub
    _≤ J.card*(N/Z):= by
      apply card_biUnion_le_card_mul
      intro p hp
      rw [show (multiples p).card= N/p from Nat.card_multiples' N p]
      exact Nat.div_le_div_left (mem_filter.mp hp).2 hZ
    _≤ _:= Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
theorem bF227 (N Z j:ℕ) (hZ: 0< Z) (hj: j≠0)
    (P: Finset ℕ)
    (hP: P⊆ Icc 1 N) (hrough: ∀ n∈ P, ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    (β:ℕ→ ℝ) {B:ℝ} (hB: 0≤ B) (hβ: ∀ n∈ P, |β n| ≤ B):
    (∑ n∈ P,if n.Coprime j then 0 else |β n|)≤
      B*(j.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ):= by
  have hf:
      (∑ n∈ P,if n.Coprime j then 0 else |β n|)=
        ∑ n∈ P.filter (fun n => ¬ n.Coprime j), |β n| := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h: n.Coprime j <;> simp [h]
  rw [hf]
  calc
    _≤ ∑ n∈ P.filter (fun n => ¬ n.Coprime j),B:=
      sum_le_sum (fun n hn => hβ n (mem_filter.mp hn).1)
    _=((P.filter (fun n => ¬ n.Coprime j)).card:ℝ)*B:= by simp
    _≤((j.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ))*B:= by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast bF438 N Z j hZ hj P hP hrough
    _= _:= by ring
theorem bF300 (N Z j:ℕ) (hZ: 0< Z) (hj: j≠0) (P: Finset ℕ)
    (hP: P⊆ Icc 1 N) (hrough: ∀ n∈ P, ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    (β:ℕ→ ℝ) {B:ℝ} (hB: 0≤ B) (hβ: ∀ n∈ P, |β n| ≤ B)
    {q:ℕ} [NeZero q] (χ: DirichletCharacter ℂ q):
    ‖(∑ n∈ P,(β n:ℂ)*χ (n: ZMod q)) -
      ∑ n∈ P.filter (fun n => n.Coprime j),(β n:ℂ)*χ (n: ZMod q)‖ ≤
      B*(j.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ):= by
  rw [sum_filter, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum ?_).trans (bF227 N Z j hZ hj P hP hrough β hB hβ)
  intro n _
  by_cases hnj: n.Coprime j
  · simp only [if_pos hnj,sub_self,norm_zero,le_rfl]
  · simp only [if_neg hnj,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (χ.norm_le_one (n: ZMod q)) (abs_nonneg (β n))
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private theorem bF304 (P: Finset ℕ) (β:ℕ→ ℝ)
    {S:ℕ} (hS: 0< S) (j b:ℕ):
    bF18 P β (S*j) S b - coprimeMass P β (S*j)/(S.totient:ℝ)=
      (bF18 P β S S b - coprimeMass P β S/(S.totient:ℝ)) -
        (bF18 P (bF31 β j) S S b -
          coprimeMass P (bF31 β j) S/(S.totient:ℝ)):= by
  have ht: coprimeMass P β S - coprimeMass P β (S*j)=
      coprimeMass P (bF31 β j) S:= by
    rw [← bF60 P β hS (dvd_refl S),
      ← bF60 P β hS (dvd_mul_right S j),
      ← bF60 P (bF31 β j) hS (dvd_refl S),
      ← sum_sub_distrib]
    exact sum_congr rfl (fun u _ => bF172 P β S j u)
  rw [← bF172 P β S j b, ← ht]
  ring
theorem bF234 (P: Finset ℕ) (β:ℕ→ ℝ)
    {S j₁ j₂:ℕ} (hS: 0< S) (hj: j₁.Coprime j₂):
    |bF20 P β (S*j₁) (S*j₂)| ≤2*bF20 P β S S+
      bF20 P (bF31 β j₁) S S+
      bF20 P (bF31 β j₂) S S:= by
  let X (b:ℕ):= bF18 P β S S b - coprimeMass P β S/(S.totient:ℝ)
  let E (j b:ℕ):= bF18 P (bF31 β j) S S b -
    coprimeMass P (bF31 β j) S/(S.totient:ℝ)
  have hG: (S*j₁).gcd (S*j₂)= S:= by rw [Nat.gcd_mul_left,hj.gcd_eq_one,mul_one]
  have hC: bF20 P β (S*j₁) (S*j₂)=
      ∑ b∈ bF15 S,(X b - E j₁ b)*(X b - E j₂ b):= by
    simp only [bF20,hG,X,E,bF304 P β hS j₁,bF304 P β hS j₂]
  rw [hC]
  calc
    _≤ ∑ b∈ bF15 S, |(X b - E j₁ b)*(X b - E j₂ b)| :=
      abs_sum_le_sum_abs _ _
    _≤ ∑ b∈ bF15 S,(2*(X b)^2+(E j₁ b)^2+(E j₂ b)^2):=
      sum_le_sum (fun b _ => bF381 (X b) (E j₁ b) (E j₂ b))
    _= _:= by
      simp only [X,E,bF20,Nat.gcd_self,pow_two,sum_add_distrib,mul_sum]
private theorem bF245 (N Z j S:ℕ) (β:ℕ→ ℝ)
    (hZ: 0< Z) (hj: j≠0) (hS: 0< S) {B:ℝ}
    (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p):
    bF20 (Icc 1 N) (bF31 β j) S S≤
      (((N/S:ℕ):ℝ)+1)*(B^2*(j.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ)):= by
  let I:= Icc 1 N
  let P:= I.filter (fun n => β n≠0)
  let f:ℕ→ ℝ:= fun n => if n.Coprime j then 0 else |(β n)^2|
  have hP: P⊆ I:= filter_subset _ _
  have he: (∑ n∈ P,f n)= ∑ n∈ I,f n:= by
    apply sum_subset hP
    intro n hn hnp
    have hz: β n=0:= by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hn,h⟩)
    simp [f,hz]
  have hm: coprimeMass I (fun n =>(bF31 β j n)^2) S≤
      ∑ n∈ I,f n:= by
    unfold coprimeMass
    apply sum_le_sum
    intro n _
    simp only [bF31,f,Nat.Coprime]
    by_cases h1: n.gcd S=1 <;> by_cases h2: n.gcd j=1 <;>
      simp [h1,h2,sq_nonneg]
  have hf:= bF227 N Z j hZ hj P hP
    (fun n hn => hrough n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    (fun n =>(β n)^2) (sq_nonneg B)
    (fun n hn => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (β n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ n (hP hn)) 2)
  change (∑ n∈ P,f n)≤ _ at hf
  rw [he] at hf
  exact (bF199 N S hS (bF31 β j)).trans
    (mul_le_mul_of_nonneg_left (hm.trans hf) (by positivity))
theorem bF182 (N Z S j₁ j₂:ℕ) (β:ℕ→ ℝ)
    (hZ: 0< Z) (hS: 0< S) (h₁: j₁≠0) (h₂: j₂≠0)
    (hj: j₁.Coprime j₂) {B:ℝ} (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p):
    |bF20 (Icc 1 N) β (S*j₁) (S*j₂)| ≤
      2*bF20 (Icc 1 N) β S S+
      (((N/S:ℕ):ℝ)+1)*(B^2*((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))*((N/Z:ℕ):ℝ)):= by
  refine (bF234 (Icc 1 N) β hS hj).trans ?_
  have hh1:= bF245 N Z j₁ S β hZ h₁ hS hβ hrough
  have hh2:= bF245 N Z j₂ S β hZ h₂ hS hβ hrough
  calc
    _≤2*bF20 (Icc 1 N) β S S+ _+ _:=
      add_le_add (add_le_add le_rfl hh1) hh2
    _= _:= by ring
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF380 (N Z S j₁ j₂:ℕ) (β:ℕ→ ℝ) (M:ℝ)
    (hZ: 0< Z) (hS: 0< S) (h₁: 0< j₁) (h₂: 0< j₂)
    (hj: j₁.Coprime j₂) {B:ℝ} (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p):
    |∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
      β n₁*β n₂*bF12 M (S*j₁) (S*j₂) n₁ n₂| ≤
      |M*bF4/((S*j₁).lcm (S*j₂):ℝ)| *
        (2*bF20 (Icc 1 N) β S S+
          (((N/S:ℕ):ℝ)+1)*(B^2*((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))*((N/Z:ℕ):ℝ))):= by
  rw [bF66 (Icc 1 N) β M (Nat.mul_pos hS h₁),abs_mul]
  exact mul_le_mul_of_nonneg_left
    (bF182 N Z S j₁ j₂ β hZ hS h₁.ne' h₂.ne' hj hβ hrough)
    (abs_nonneg _)
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF254 (N Z S Q:ℕ) (β:ℕ→ ℝ) (M:ℝ)
    (hZ: 0< Z) (hS: 0< S) (J₁ J₂: Finset ℕ)
    (hJ₁: J₁⊆ Icc 1 Q) (hJ₂: J₂⊆ Icc 1 Q)
    (weight₁ weight₂:ℕ→ ℝ) (hweight₁: ∀ j∈ J₁, |weight₁ j| ≤1) (hweight₂: ∀ j∈ J₂, |weight₂ j| ≤1)
    {B:ℝ} (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p):
    (∑ j₁∈ J₁, ∑ j₂∈ J₂.filter (fun j => j₁.Coprime j),
      |weight₁ j₁*weight₂ j₂*(∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
        β n₁*β n₂*bF12 M (S*j₁) (S*j₂) n₁ n₂)|)≤
      (1+Real.log Q)^2*(|M*bF4|/(S:ℝ)*
        (2*bF20 (Icc 1 N) β S S+
          (((N/S:ℕ):ℝ)+1)*(B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))):= by
  classical
  let V:= bF20 (Icc 1 N) β S S
  let L:= |M*bF4|
  let E (x:ℝ):=(((N/S:ℕ):ℝ)+1)*(B^2*x*((N/Z:ℕ):ℝ))
  let D:= L/(S:ℝ)*(2*V+E (2*(Nat.log2 Q:ℝ)))
  let row (j₁ j₂:ℕ):= ∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
    β n₁*β n₂*bF12 M (S*j₁) (S*j₂) n₁ n₂
  have hV: 0≤ V:= bF212 N S β
  have hD: 0≤ D:= by positivity
  have hE {x y:ℝ} (h: x≤ y): E x≤ E y:= by
    unfold E
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg B))
        (Nat.cast_nonneg _)) (by positivity)
  have hrow (j₁ j₂:ℕ) (h₁: j₁∈ J₁) (h₂: j₂∈ J₂.filter (fun j => j₁.Coprime j)):
      |weight₁ j₁*weight₂ j₂*row j₁ j₂| ≤((1/(j₁:ℝ))*(1/(j₂:ℝ)))*D:= by
    obtain ⟨h₂J,hcop⟩ := mem_filter.mp h₂
    have ha:= mem_Icc.mp (hJ₁ h₁)
    have hb:= mem_Icc.mp (hJ₂ h₂J)
    have hsumcard: (j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ)≤
        2*(Nat.log2 Q:ℝ):= by
      have h₁c: (j₁.primeFactors.card:ℝ)≤(Nat.log2 Q:ℝ):= by
        exact_mod_cast bF141 ha.1 ha.2
      have h₂c: (j₂.primeFactors.card:ℝ)≤(Nat.log2 Q:ℝ):= by
        exact_mod_cast bF141 hb.1 hb.2
      linarith
    have hlcm: (S*j₁).lcm (S*j₂)= S*(j₁*j₂):= by
      apply Nat.eq_of_mul_eq_mul_left hS
      calc
        _=(S*j₁)*(S*j₂):= by
          simpa only [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one] using
            Nat.gcd_mul_lcm (S*j₁) (S*j₂)
        _= _:= by ac_rfl
    have hcov:= bF380 N Z S j₁ j₂ β M hZ hS ha.1 hb.1 hcop hβ hrough
    change |row j₁ j₂| ≤ |M*bF4/((S*j₁).lcm (S*j₂):ℝ)| *
      (2*V+E ((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))) at hcov
    have habs: |((S*(j₁*j₂):ℕ):ℝ)| =((S*(j₁*j₂):ℕ):ℝ):=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hlcm,abs_div,habs] at hcov
    calc
      _= |weight₁ j₁| * |weight₂ j₂| * |row j₁ j₂| := by rw [abs_mul,abs_mul]
      _≤1* |row j₁ j₂| := mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using
          mul_le_mul (hweight₁ j₁ h₁) (hweight₂ j₂ h₂J) (abs_nonneg _) (by norm_num)) (abs_nonneg _)
      _= |row j₁ j₂| := one_mul _
      _≤(L/((S*(j₁*j₂):ℕ):ℝ))*(2*V+E (2*(Nat.log2 Q:ℝ))):=
        hcov.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hE hsumcard)) (by positivity))
      _= _:= by
        simp only [D,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
        ring
  let F (j:ℕ):=1/(j:ℝ)
  let I:= Icc 1 Q
  have hF (j:ℕ): 0≤ F j:= by positivity
  calc
    _≤ ∑ j₁∈ J₁, ∑ j₂∈ J₂.filter (fun j => j₁.Coprime j),(F j₁*F j₂)*D:=
      sum_le_sum (fun j₁ hj₁ => sum_le_sum (fun j₂ hj₂ => hrow j₁ j₂ hj₁ hj₂))
    _≤ ∑ j₁∈ J₁, ∑ j₂∈ I,(F j₁*F j₂)*D:= by
      apply sum_le_sum
      intro j₁ _
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hJ₂)
        (fun j₂ _ _ => mul_nonneg (mul_nonneg (hF j₁) (hF j₂)) hD)
    _≤ ∑ j₁∈ I, ∑ j₂∈ I,(F j₁*F j₂)*D:=
      sum_le_sum_of_subset_of_nonneg hJ₁ (fun j₁ _ _ =>
        sum_nonneg (fun j₂ _ => mul_nonneg (mul_nonneg (hF j₁) (hF j₂)) hD))
    _=(∑ j∈ I,F j)^2*D:= by
      calc
        _= ∑ j₁∈ I,(F j₁*(∑ j∈ I,F j))* D:= by
          refine sum_congr rfl ?_
          intro j _
          rw [← sum_mul, ← mul_sum]
        _=((∑ j₁∈ I,F j₁)*(∑ j∈ I,F j))* D:= by
          rw [← sum_mul, ← sum_mul]
        _= _:= by rw [pow_two]
    _≤ _:= mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun j _ => hF j)) (bF90 Q) 2) hD
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF211 (β:ℕ→ ℝ) (N R Q G:ℕ)
    (hR: 1≤ R) (hG: 1≤ G) {B U:ℝ}
    (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (hU: (∑ q∈ Icc 1 (2*R*G),bF20 (Icc 1 N) β q q)≤ U):
    (∑ g∈ Icc 1 Q,(1/(g:ℝ))*
      ∑ s∈ Icc R (2*R),bF20 (Icc 1 N) β (s*g) (s*g))≤
      (1+Real.log G)*U+(1+Real.log Q)*
        ((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)*B^2)):= by
  classical
  let F (q:ℕ):= bF20 (Icc 1 N) β q q
  let S:= Icc R (2*R)
  let I:= Icc 1 Q
  let D:=((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)*B^2
  have hF (q:ℕ): 0≤ F q:= bF212 N q β
  have hU0: 0≤ U:=(sum_nonneg (fun q _ => hF q)).trans hU
  have hD: 0≤ D:= by positivity
  have hsmall (g:ℕ) (hg: 0< g) (hgG: g≤ G): (∑ s∈ S,F (s*g))≤ U:= by
    have hinj: Set.InjOn (fun s:ℕ => s*g) (S: Set ℕ):=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hg h
    have hsub: S.image (fun s => s*g)⊆ Icc 1 (2*R*G):= by
      intro q hq
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
      have hS:= mem_Icc.mp hs
      exact mem_Icc.mpr ⟨Nat.mul_pos (hR.trans hS.1) hg,Nat.mul_le_mul hS.2 hgG⟩
    have hi: (∑ s∈ S,F (s*g))= ∑ q∈ S.image (fun s => s*g),F q:= by
      rw [sum_image hinj]
    exact hi.le.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hF q)).trans hU)
  have hcard: (S.card:ℝ)≤2*(R:ℝ):= by
    have hn: S.card≤2*R:= by
      unfold S
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hn
  have hRr: 0<(R:ℝ):= by exact_mod_cast (show 0< R from hR)
  have hGr: 0<(G:ℝ):= by exact_mod_cast (show 0< G from hG)
  have hbig (g:ℕ) (hgG: G≤ g): (∑ s∈ S,F (s*g))≤(2*(R:ℝ))*D:= by
    calc
      _≤ ∑ _s∈ S,D:= by
        apply sum_le_sum
        intro s hs
        have hsPos: 0< s:= hR.trans (mem_Icc.mp hs).1
        have hgPos: 0< g:= hG.trans hgG
        have hprod: (R:ℝ)*G≤((s*g:ℕ):ℝ):= by
          exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hs).1 hgG
        have hdiv: ((N/(s*g):ℕ):ℝ)≤(N:ℝ)/((R:ℝ)*G):= by
          refine Nat.cast_div_le.trans ?_
          simpa only [Nat.cast_mul] using
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hRr hGr) hprod
        refine (bF223 N (s*g) (Nat.mul_pos hsPos hgPos) β hβ).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (Nat.cast_nonneg N)) (sq_nonneg B)
      _=(S.card:ℝ)*D:= by simp
      _≤ _:= mul_le_mul_of_nonneg_right hcard hD
  let W (g:ℕ):=(1/(g:ℝ))*∑ s∈ S,F (s*g)
  have hsplit: (∑ g∈ I,W g)=
      (∑ g∈ I.filter (fun g => g≤G),W g)+
        ∑ g∈ I.filter (fun g => ¬g≤G),W g:= by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg: g≤G <;> simp [hg]
  have hfirst: (∑ g∈ I.filter (fun g => g≤G),W g)≤(1+Real.log G)*U:= by
    have hsub: I.filter (fun g => g≤G)⊆ Icc 1 G:= by
      intro g hg
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩
    calc
      _≤ ∑ g∈ I.filter (fun g => g≤G),(1/(g:ℝ))*U:= by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (hsmall g (mem_Icc.mp (hsub hg)).1 (mem_filter.mp hg).2)
          (by positivity)
      _≤ ∑ g∈ Icc 1 G,(1/(g:ℝ))*U:=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (by positivity) hU0)
      _=(∑ g∈ Icc 1 G,1/(g:ℝ))*U:=(sum_mul _ _ _).symm
      _≤ _:= mul_le_mul_of_nonneg_right (bF90 G) hU0
  have hsecond: (∑ g∈ I.filter (fun g => ¬g≤G),W g)≤(1+Real.log Q)*((2*(R:ℝ))*D):= by
    have hD': 0≤(2*(R:ℝ))*D:= by positivity
    calc
      _≤ ∑ g∈ I.filter (fun g => ¬g≤G),(1/(g:ℝ))*((2*(R:ℝ))*D):= by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (hbig g (le_of_lt (lt_of_not_ge (mem_filter.mp hg).2)))
          (by positivity)
      _≤ ∑ g∈ I,(1/(g:ℝ))*((2*(R:ℝ))*D):=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hD')
      _=(∑ g∈ I,1/(g:ℝ))*((2*(R:ℝ))*D):=(sum_mul _ _ _).symm
      _≤ _:= mul_le_mul_of_nonneg_right (bF90 Q) hD'
  change (∑ g∈ I,W g)≤ _
  rw [hsplit]
  exact add_le_add hfirst hsecond
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
open TwinH2.Linnik
private def bF54 (P: Finset ℕ) (β:ℕ→ ℝ) (q:ℕ)
    (χ: DirichletCharacter ℂ q):ℂ:=
  ∑ n∈ P,(β n:ℂ)* χ (n: ZMod q)
theorem bF323 (P: Finset ℕ) (β:ℕ→ ℝ) (q:ℕ):
    bF54 P β q 1=(coprimeMass P β q:ℂ):= by
  unfold bF54 coprimeMass
  push_cast
  apply sum_congr rfl
  intro n _
  rw [bF0.DirichletCharacter.bF264]
  split_ifs <;> simp
theorem bF343 (P: Finset ℕ) (β:ℕ→ ℝ) {q:ℕ} [NeZero q]:
    (∑ χ: DirichletCharacter ℂ q, ‖bF54 P β q χ‖^2)=
      (q.totient:ℝ)* ∑ b∈ bF15 q,(bF18 P β q q b)^2:= by
  have hC:
      (∑ χ: DirichletCharacter ℂ q,
        star (bF54 P β q χ)* bF54 P β q χ)=
      (q.totient:ℂ)* ∑ b∈ bF15 q,(bF18 P β q q b:ℂ)^2:= by
    calc
      _= ∑ n₁∈ P, ∑ n₂∈ P,(β n₁:ℂ)*(β n₂:ℂ)*
          ∑ χ: DirichletCharacter ℂ q,star (χ (n₁: ZMod q))* χ (n₂: ZMod q):= by
        simp only [bF54,star_sum,sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro n₁ _
        rw [sum_comm]
        apply sum_congr rfl
        intro n₂ _
        rw [mul_sum]
        apply sum_congr rfl
        intro χ _
        simp only [star_mul,RCLike.star_def,Complex.conj_ofReal]
        ring
      _=(q.totient:ℂ)* ∑ n₁∈ P, ∑ n₂∈ P,
          if WCompatible q q n₁ n₂ then (β n₁:ℂ)*(β n₂:ℂ) else 0:= by
        simp_rw [bF243,mul_sum]
        apply sum_congr rfl
        intro n₁ _
        apply sum_congr rfl
        intro n₂ _
        split_ifs <;> ring
      _= _:= by
        congr 1
        have hr:= bF53 P β (q:= q) (r:= q) (NeZero.pos q)
        have hrC:= congrArg Complex.ofReal hr
        push_cast at hrC
        simpa only [Nat.gcd_self,pow_two,apply_ite,Complex.ofReal_zero,
          Complex.ofReal_mul] using hrC
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self,RCLike.star_def] using hC
theorem bF287 (P: Finset ℕ) (β:ℕ→ ℝ)
    {q:ℕ} [NeZero q]:
    bF20 P β q q=(∑ χ∈(univ: Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bF54 P β q χ‖^2)/(q.totient:ℝ):= by
  have h₁: ‖bF54 P β q 1‖^2=(coprimeMass P β q)^2:= by
    rw [bF323,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hs:= sum_erase_add (univ: Finset (DirichletCharacter ℂ q))
    (fun χ => ‖bF54 P β q χ‖^2) (mem_univ (1: DirichletCharacter ℂ q))
  rw [h₁,bF343] at hs
  have hid:= bF73 P β (q:= q) (r:= q) (NeZero.pos q)
  simp only [Nat.gcd_self, ← pow_two] at hid
  have hφ: (q.totient:ℝ)≠0:= by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [← hid]
  apply (eq_div_iff hφ).mpr
  field_simp
  simpa only [mul_comm] using (eq_sub_of_add_eq hs).symm
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.bF23
namespace H1LowTail
private theorem bF311 {A: Type*} [AddCommMonoid A]
    (Q:ℕ) (F:ℕ→ ℕ→ A):
    (∑ q∈ Icc 1 Q, ∑ d∈ q.divisors,F (q/d) d)=
      ∑ k∈ Icc 1 Q, ∑ d∈ Icc 1 (Q/k),F k d:= by
  let I:= Icc 1 Q
  let pairs:= I ×ˢ I
  have hanti (q:ℕ) (hq: q∈ I): q.divisorsAntidiagonal=
      pairs.filter (fun e:ℕ × ℕ => e.1* e.2= q):= by
    ext ⟨k,d⟩
    have hq': 1≤ q∧ q≤ Q:= mem_Icc.mp hq
    simp only [pairs,I,Nat.mem_divisorsAntidiagonal,mem_filter,mem_product,mem_Icc]
    constructor
    · rintro ⟨h,hq0⟩
      have hk: 0< k:= Nat.pos_of_ne_zero (fun he => hq0 (by simpa only [he,zero_mul] using h.symm))
      have hd: 0< d:= Nat.pos_of_ne_zero (fun he => hq0 (by simpa only [he,mul_zero] using h.symm))
      have hkQ: k≤ Q:=(Nat.le_of_dvd hq'.1 ⟨d,h.symm⟩).trans hq'.2
      have hdQ: d≤ Q:=(Nat.le_of_dvd hq'.1 ⟨k,by simpa only [Nat.mul_comm] using h.symm⟩).trans hq'.2
      exact ⟨⟨⟨hk,hkQ⟩,⟨hd,hdQ⟩⟩,h⟩
    · rintro ⟨_,h⟩
      exact ⟨h,Nat.ne_of_gt hq'.1⟩
  have hinner (k:ℕ) (hk: k∈ I):
      I.filter (fun d => k*d∈ I)= Icc 1 (Q/k):= by
    have hk0: 0< k:=(mem_Icc.mp hk).1
    ext d
    simp only [I,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,_,hprod⟩
      exact ⟨hd,(Nat.le_div_iff_mul_le hk0).mpr (by simpa only [Nat.mul_comm] using hprod)⟩
    · rintro ⟨hd,hdQ⟩
      have hprod: k*d≤ Q:= by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk0).mp hdQ
      have hdle: d≤ k*d:= by
        have hk1: 1≤ k:= hk0
        simpa only [one_mul] using Nat.mul_le_mul_right d hk1
      exact ⟨⟨hd,hdle.trans hprod⟩,Nat.mul_pos hk0 hd,hprod⟩
  change (∑ q∈ I, ∑ d∈ q.divisors,F (q/d) d)= ∑ k∈ I, ∑ d∈ Icc 1 (Q/k),F k d
  calc
    _= ∑ q∈ I, ∑ e∈ pairs,if e.1* e.2= q then F e.1 e.2 else 0:= by
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter, ← hanti q hq, ← Nat.map_div_left_divisors,sum_map]
      rfl
    _= ∑ e∈ pairs,if e.1* e.2∈ I then F e.1 e.2 else 0:= by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp only [sum_ite_eq]
    _= _:= by
      rw [show pairs= I ×ˢ I from rfl,sum_product]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter,hinner k hk]
theorem bF376 (a:ℕ→ ℤ→ ℂ) (M:ℤ) (N Q:ℕ)
    (hQ: 1≤ Q) {T:ℝ} (hT: 0< T)
    (ha: ∀ k∈ Icc 1 Q, ∀ n∈ Ioc M (M+N), ‖a k n‖ ≤1):
    (∑ q∈ Icc 1 Q, ∑ d∈ q.divisors,
      bF22 T (a (q/d)) M N d/(q.totient:ℝ))≤
      (1+Real.log Q)^2*((Nat.log2 Q+1:ℕ):ℝ)* bF42 1 Q N T:= by
  let E (k d:ℕ):= bF22 T (a k) M N d
  let B:=((Nat.log2 Q+1:ℕ):ℝ)* bF42 1 Q N T
  have hE (k d:ℕ): 0≤ E k d:= bF81 T (a k) M N d
  have hB: 0≤ B:= mul_nonneg (Nat.cast_nonneg _) (bF74 (by norm_num) hQ hT)
  have hbound (k:ℕ) (hk: k∈ Icc 1 Q):
      (∑ d∈ Icc 1 (Q/k),E k d/(d.totient:ℝ))≤ B:= by
    have hk':= mem_Icc.mp hk
    have hR: 0< Q/k:= Nat.div_pos hk'.2 hk'.1
    have hRQ: Q/k≤ Q:= Nat.div_le_self Q k
    have hlog: ((Nat.log2 (Q/k)+1:ℕ):ℝ)≤((Nat.log2 Q+1:ℕ):ℝ):= by
      exact_mod_cast Nat.add_le_add_right (by
        simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) hRQ)) 1
    have hcost: bF42 1 (Q/k) N T≤ bF42 1 Q N T:= by
      unfold bF42
      have hL:= bF368 (u:=1) (U:=1) (v:= Q/k) (V:= Q)
        (by norm_num) hR le_rfl hRQ
      have hL0:= bF144 (u:=1) (R:= Q/k) (by norm_num) hR
      gcongr
    calc
      _≤((Nat.log2 (Q/k)+1:ℕ):ℝ)* bF42 1 (Q/k) N T:= by
        simpa only [one_mul,E] using
          bF188 (u:=1) (by norm_num) hR T hT (a k) M N (ha k hk)
      _≤ B:= mul_le_mul hlog hcost (bF74 (by norm_num) hR hT) (Nat.cast_nonneg _)
  change (∑ q∈ Icc 1 Q, ∑ d∈ q.divisors,E (q/d) d/(q.totient:ℝ))≤ _
  calc
    _= ∑ k∈ Icc 1 Q, ∑ d∈ Icc 1 (Q/k),E k d/((d*k).totient:ℝ):= by
      rw [← bF311 Q (fun k d => E k d/((d*k).totient:ℝ))]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _≤ ∑ k∈ Icc 1 Q,(1/(k.totient:ℝ))*B:= by
      apply sum_le_sum
      intro k hk
      calc
        _≤ ∑ d∈ Icc 1 (Q/k),(1/(k.totient:ℝ))*(E k d/(d.totient:ℝ)):= by
          apply sum_le_sum
          intro d hd
          have hdφ: 0<(d.totient:ℝ):= by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
          have hkφ: 0<(k.totient:ℝ):= by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1
          have hsuper: (d.totient:ℝ)*k.totient≤((d*k).totient:ℝ):= by
            exact_mod_cast Nat.totient_super_multiplicative d k
          have hφ: 1/((d*k).totient:ℝ)≤(1/(d.totient:ℝ))*(1/(k.totient:ℝ)):= by
            calc
              _≤1/((d.totient:ℝ)*(k.totient:ℝ)):=
                one_div_le_one_div_of_le (mul_pos hdφ hkφ) hsuper
              _= _:= by ring
          calc
            _= E k d*(1/((d*k).totient:ℝ)):= by ring
            _≤ E k d*((1/(d.totient:ℝ))*(1/(k.totient:ℝ))):=
              mul_le_mul_of_nonneg_left hφ (hE k d)
            _= _:= by ring
        _≤ _:= by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hbound k hk) (by positivity)
    _=(∑ k∈ Icc 1 Q,1/(k.totient:ℝ))*B:=(sum_mul _ _ _).symm
    _≤ _:= by
      simpa only [B,mul_assoc] using mul_le_mul_of_nonneg_right (bF206 Q hQ) hB
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
open bF0.LargeSieve bF0.bF40
open TwinH2.bF96 TwinH2.bF23
namespace H1LowTail
theorem bF286 (β:ℕ→ ℝ) (N q:ℕ) (χ: DirichletCharacter ℂ q):
    bF54 (Icc 1 N) β q χ= bF43 (fun n =>(β n:ℂ)) N q χ:= by
  unfold bF54 bF43 bF27
  refine sum_bij (fun n _ =>(n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn':= mem_Icc.mp hn
    apply mem_Ioc.mpr
    constructor
    · exact_mod_cast hn'.1
    · simpa only [zero_add] using (Int.ofNat_le.mpr hn'.2)
  · intro n _ m _ h
    exact_mod_cast h
  · intro n hn
    have hn':= mem_Ioc.mp hn
    have hn0: 0≤ n:= le_of_lt hn'.1
    refine ⟨n.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hn0⟩
    · have hncast: (n.toNat:ℤ)= n:= Int.toNat_of_nonneg hn0
      omega
    · exact Int.toNat_le.mpr (by simpa only [zero_add] using hn'.2)
  · intro n _
    simp [bF62]
private def bF46 (a:ℕ→ ℂ) (N k d:ℕ):ℝ:=
  ∑ χ∈(bF9 d).erase 1, ‖bF43 (coprimeMask a k) N d χ‖^2
theorem bF246 (β:ℕ→ ℝ) (N q:ℕ) [NeZero q]:
    bF20 (Icc 1 N) β q q=
      (∑ d∈ q.divisors,bF46 (fun n =>(β n:ℂ)) N (q/d) d)/
        (q.totient:ℝ):= by
  rw [bF287]
  simp_rw [bF286]
  have he:= bF219 (fun n =>(β n:ℂ)) (fun n =>(β n:ℂ))
    N N q (NeZero.pos q)
  have herase: @Finset.erase (DirichletCharacter ℂ q)
      (fun a b => Classical.propDecidable (a= b)) univ 1=
      (univ: Finset (DirichletCharacter ℂ q)).erase 1:= by
    ext χ
    simp only [mem_erase]
  simp only [bF44, ← pow_two,norm_pow,herase] at he
  simpa only [bF46] using congrArg (fun z:ℝ => z/(q.totient:ℝ)) he
private theorem bF377 (a:ℕ→ ℂ) (N q:ℕ) (hq: q≠0)
    {T U:ℝ} (hT: 0< T)
    (hSW: ∀ d∈ q.divisors,(d:ℝ)≤ T→ ∀ χ∈(bF9 d).erase 1,
      ‖bF43 (coprimeMask a (q/d)) N d χ‖ ≤ U):
    (∑ d∈ q.divisors,if (d:ℝ)≤ T then bF46 a N (q/d) d else 0)≤ T^2*U^2:= by
  let E (d:ℕ):= if d∣ q then bF46 a N (q/d) d else 0
  have hE (d:ℕ): 0≤ E d:= by
    unfold E bF46
    split_ifs <;> positivity
  have hpoint (d:ℕ) (hd: 0< d) (hdT: (d:ℝ)≤ T): E d≤(d:ℝ)*U^2:= by
    by_cases hdq: d∈ q.divisors
    · have hc: (((bF9 d).erase 1).card:ℝ)≤ d:= by
        have hcard: ((bF9 d).erase 1).card≤ d:= by
          letI: NeZero d:=⟨hd.ne'⟩
          have h:=(bF0.DirichletCharacter.bF176
            (N:=d)).trans (Nat.totient_le d)
          convert h using 2 <;> congr <;> exact Subsingleton.elim _ _
        exact_mod_cast hcard
      rw [show E d= bF46 a N (q/d) d from if_pos (Nat.dvd_of_mem_divisors hdq)]
      calc
        _≤ ∑ χ∈(bF9 d).erase 1,U^2:=
          sum_le_sum (fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (hSW d hdq hdT χ hχ) 2)
        _=(((bF9 d).erase 1).card:ℝ)*U^2:= by simp
        _≤ _:= mul_le_mul_of_nonneg_right hc (sq_nonneg U)
    · have hnot: ¬ d∣ q:= fun hm => hdq (Nat.mem_divisors.mpr ⟨hm,hq⟩)
      simp only [E,if_neg hnot]
      positivity
  have hb:= bF350 q hT.le (sq_nonneg U) E hE hpoint
  refine le_trans (le_of_eq ?_) hb
  apply sum_congr rfl
  intro d hd
  simp only [bF414,E,if_pos (Nat.dvd_of_mem_divisors hd)]
theorem bF426 (β:ℕ→ ℝ) (N Q:ℕ) (hQ: 1≤ Q)
    (levels: Finset ℕ) (hlevels: levels⊆ Icc 1 Q)
    (hβ: ∀ n, |β n| ≤1) {T U:ℝ} (hT: 0< T)
    (hSW: ∀ q∈ levels, ∀ d∈ q.divisors,(d:ℝ)≤ T→
      ∀ χ∈(bF9 d).erase 1,
        ‖bF43 (coprimeMask (fun n =>(β n:ℂ)) (q/d)) N d χ‖ ≤ U):
    (∑ q∈ levels,bF20 (Icc 1 N) β q q)≤
      (1+Real.log Q)^2*(((Nat.log2 Q+1:ℕ):ℝ)*bF42 1 Q N T+ T^2*U^2):= by
  let a:ℕ→ ℂ:= fun n =>(β n:ℂ)
  let A:ℕ→ ℤ→ ℂ:= fun k => bF62 (coprimeMask a k)
  let F (q d:ℕ):= bF22 T (A (q/d)) 0 N d
  have hA (k:ℕ) (_: k∈ Icc 1 Q) (n:ℤ) (_: n∈ Ioc (0:ℤ) (0+(N:ℤ))): ‖A k n‖ ≤1:= by
    unfold A bF62 coprimeMask
    split_ifs
    · simpa only [a,Complex.norm_real,Real.norm_eq_abs] using hβ n.toNat
    · simp
  have hterm (q:ℕ) (hq: q∈ levels): bF20 (Icc 1 N) β q q≤
      (∑ d∈ q.divisors,F q d/(q.totient:ℝ))+ T^2*U^2/(q.totient:ℝ):= by
    letI: NeZero q:=⟨Nat.ne_of_gt (mem_Icc.mp (hlevels hq)).1⟩
    rw [bF246, ← sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _≤ ∑ d∈ q.divisors,
          (F q d+(if (d:ℝ)≤ T then bF46 a N (q/d) d else 0)):= by
        apply sum_le_sum
        intro d _
        by_cases hd: (d:ℝ)≤ T
        · simp only [F,bF22,if_neg (not_lt.mpr hd),if_pos hd,zero_add,a] <;>
            exact le_rfl
        · simp only [F,bF22,if_pos (lt_of_not_ge hd),if_neg hd,add_zero]
          unfold bF75 bF46
          apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
          intro χ _ _
          exact sq_nonneg _
      _≤ _:= by
        rw [sum_add_distrib]
        exact add_le_add le_rfl (bF377 a N q (NeZero.ne q) hT (hSW q hq))
  calc
    _≤ ∑ q∈ levels,((∑ d∈ q.divisors,F q d/(q.totient:ℝ))+ T^2*U^2/(q.totient:ℝ)):=
      sum_le_sum hterm
    _=(∑ q∈ levels, ∑ d∈ q.divisors,F q d/(q.totient:ℝ))+
          T^2*U^2*(∑ q∈ levels,1/(q.totient:ℝ)):= by
      rw [sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro q _
      ring
    _≤(1+Real.log Q)^2*((Nat.log2 Q+1:ℕ):ℝ)* bF42 1 Q N T+
          T^2*U^2*((1+Real.log Q)^2):= by
      apply add_le_add
      · refine (sum_le_sum_of_subset_of_nonneg hlevels (fun q _ _ => sum_nonneg (fun d _ => ?_))).trans
          (bF376 A 0 N Q hQ hT hA)
        exact div_nonneg (bF81 T (A (q/d)) 0 N d) (Nat.cast_nonneg _)
      · have hm:= sum_le_sum_of_subset_of_nonneg hlevels (f:= fun q =>1/(q.totient:ℝ))
          (fun _ _ _ => by positivity)
        exact mul_le_mul_of_nonneg_left (hm.trans (bF206 Q hQ)) (by positivity)
    _= _:= by ring
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.bF96 TwinH2.bF25 TwinH2.bF23
open bF0.bF40
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private theorem bF201 (β:ℕ→ ℝ) (N k q:ℕ)
    (χ: DirichletCharacter ℂ q):
    bF43 (coprimeMask (fun n =>(β n:ℂ)) k) N q χ=
       ∑ n∈(Icc 1 N).filter (fun n => n.Coprime k),(β n:ℂ)*χ (n: ZMod q):= by
  let B:ℕ→ ℝ:= fun n => if n.Coprime k then β n else 0
  have hB: (fun n =>(B n:ℂ))= coprimeMask (fun n =>(β n:ℂ)) k:= by
    funext n
    unfold B coprimeMask
    split_ifs <;> simp
  have hch: bF54 (Icc 1 N) B q χ=
      ∑ n∈(Icc 1 N).filter (fun n => n.Coprime k),(β n:ℂ)*χ (n: ZMod q):= by
    unfold bF54
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold B
    split_ifs <;> simp
  rw [← hB, ← bF286 B N q χ,hch]
theorem bF317 (β:ℕ→ ℝ) (N Z k q:ℕ)
    (hZ: 0< Z) (hk: 0< k) (hq: 0< q)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    {B:ℝ} (hB: 0≤ B) (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (χ: DirichletCharacter ℂ q) {U:ℝ}
    (hun: ‖∑ n∈ Icc 1 N,(β n:ℂ)*χ (n: ZMod q)‖ ≤ U):
    ‖bF43 (coprimeMask (fun n =>(β n:ℂ)) k) N q χ‖ ≤
      U+ B*(k.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ):= by
  letI: NeZero q:=⟨hq.ne'⟩
  let I:= Icc 1 N
  let P:= I.filter (fun n => β n≠0)
  let f:ℕ→ ℂ:= fun n =>(β n:ℂ)*χ (n: ZMod q)
  have hP: P⊆ I:= filter_subset _ _
  have hunmasked: (∑ n∈ P,f n)= ∑ n∈ I,f n:= by
    apply sum_subset hP
    intro n hn hnp
    have hz: β n=0:= by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hn,h⟩)
    simp [f,hz]
  have hm: P.filter (fun n => n.Coprime k)⊆ I.filter (fun n => n.Coprime k):= by
    intro n hn
    exact mem_filter.mpr ⟨hP (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hmasked: (∑ n∈ P.filter (fun n => n.Coprime k),f n)=
      ∑ n∈ I.filter (fun n => n.Coprime k),f n:= by
    apply sum_subset hm
    intro n hn hnp
    have hz: β n=0:= by
      by_contra h
      exact hnp (mem_filter.mpr
        ⟨mem_filter.mpr ⟨(mem_filter.mp hn).1,h⟩,(mem_filter.mp hn).2⟩)
    simp [f,hz]
  have hd:= bF300 N Z k hZ hk.ne' P hP
    (fun n hn => hrough n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    β hB (fun n hn => hβ n (hP hn)) χ
  change ‖(∑ n∈ P,f n) - ∑ n∈ P.filter (fun n => n.Coprime k),f n‖ ≤ _ at hd
  rw [hunmasked,hmasked] at hd
  have hu: ‖∑ n∈ I,f n‖ ≤ U:= hun
  rw [bF201]
  change ‖∑ n∈ I.filter (fun n => n.Coprime k),f n‖ ≤ _
  calc
    _= ‖(∑ n∈ I,f n) - ((∑ n∈ I,f n) - ∑ n∈ I.filter (fun n => n.Coprime k),f n)‖ := by
      rw [sub_sub_cancel]
    _≤ ‖∑ n∈ I,f n‖ +
        ‖(∑ n∈ I,f n) - ∑ n∈ I.filter (fun n => n.Coprime k),f n‖ := norm_sub_le _ _
    _≤ _:= add_le_add hu hd
theorem bF167 (β:ℕ→ ℝ) (N Z Q:ℕ)
    (hZ: 0< Z) (hQ: 1≤ Q) (levels: Finset ℕ) (hlevels: levels⊆ Icc 1 Q)
    (hβ: ∀ n, |β n| ≤1)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    {T U:ℝ} (hT: 0< T)
    (hChar: ∀ d:ℕ,0< d→(d:ℝ)≤ T→ ∀ χ: DirichletCharacter ℂ d,χ≠1→
      ‖∑ n∈ Icc 1 N,(β n:ℂ)* χ (n: ZMod d)‖ ≤ U):
    (∑ q∈ levels,bF20 (Icc 1 N) β q q)≤
      (1+Real.log Q)^2*(((Nat.log2 Q+1:ℕ):ℝ)*bF42 1 Q N T+
        T^2*(U+(Nat.log2 Q:ℝ)*((N/Z:ℕ):ℝ))^2):= by
  apply bF426 β N Q hQ levels hlevels hβ hT
  intro q hq d hd hdT χ hχ
  have hq':= mem_Icc.mp (hlevels hq)
  have hd0: 0< d:= Nat.pos_of_mem_divisors hd
  have hdvd:= Nat.dvd_of_mem_divisors hd
  have hk: 0< q/d:= Nat.div_pos (Nat.le_of_dvd hq'.1 hdvd) hd0
  have hkQ: q/d≤ Q:=(Nat.div_le_self q d).trans hq'.2
  have hχ':=(mem_erase.mp hχ).1
  refine (bF317 β N Z (q/d) d hZ hk hd0 hrough
    (by norm_num) (fun n _ => hβ n) χ (hChar d hd0 hdT χ hχ')).trans ?_
  have hcard: ((q/d).primeFactors.card:ℝ)≤(Nat.log2 Q:ℝ):= by
    exact_mod_cast bF141 hk hkQ
  exact add_le_add le_rfl (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) (N/Z)))
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF205 (N Z R Q:ℕ) (β:ℕ→ ℝ) (M:ℝ)
    (hZ: 0< Z) (hR: 1≤ R) (J₁ J₂:ℕ→ ℕ→ Finset ℕ)
    (weight₁ weight₂:ℕ→ ℕ→ ℕ→ ℝ)
    (hJ₁: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R),J₁ g s⊆ Icc 1 Q)
    (hJ₂: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R),J₂ g s⊆ Icc 1 Q)
    (hweight₁: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R), ∀ j∈ J₁ g s, |weight₁ g s j| ≤1)
    (hweight₂: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R), ∀ j∈ J₂ g s, |weight₂ g s j| ≤1)
    {B U:ℝ} (hβ: ∀ n∈ Icc 1 N, |β n| ≤ B)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    (hVAvg: (∑ g∈ Icc 1 Q,(1/(g:ℝ))*
      ∑ s∈ Icc R (2*R),bF20 (Icc 1 N) β (s*g) (s*g))≤ U):
    (∑ g∈ Icc 1 Q, ∑ s∈ Icc R (2*R),
      ∑ j₁∈ J₁ g s, ∑ j₂∈(J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
        β n₁*β n₂*bF12 M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|)≤
      ((1+Real.log Q)^2*(|M*bF4|/(R:ℝ)))*
        (2*U+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*(B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*(1+Real.log Q)):= by
  classical
  let I:= Icc 1 Q
  let S:= Icc R (2*R)
  let V (s g:ℕ):= bF20 (Icc 1 N) β (s*g) (s*g)
  let F (g:ℕ):=1/(g:ℝ)
  let H:=(1+Real.log Q)^2*(|M*bF4|/(R:ℝ))
  let L:= B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)
  let E:=((N:ℝ)/(R:ℝ)+1)*L
  let Row (g s:ℕ):= ∑ j₁∈ J₁ g s, ∑ j₂∈(J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
        β n₁*β n₂*bF12 M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|
  have hH: 0≤ H:= by positivity
  have hE: 0≤ E:= by positivity
  have hcard: (S.card:ℝ)≤2*(R:ℝ):= by
    have hNcard: S.card≤2*R:= by
      unfold S
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hNcard
  have hrow (g:ℕ) (hg: g∈ I) (s:ℕ) (hs: s∈ S):
      Row g s≤ H*F g*(2*V s g+E):= by
    have hg0: 0< g:=(mem_Icc.mp hg).1
    have hs0: 0< s:= hR.trans (mem_Icc.mp hs).1
    have hRr: 0<(R:ℝ):= by exact_mod_cast (show 0< R from hR)
    have hgr: 0<(g:ℝ):= by exact_mod_cast hg0
    have hV: 0≤ V s g:= bF212 N (s*g) β
    have hsg: (R:ℝ)*(g:ℝ)≤((s*g:ℕ):ℝ):= by
      exact_mod_cast Nat.mul_le_mul_right g (mem_Icc.mp hs).1
    have hrsg: (R:ℝ)≤((s*g:ℕ):ℝ):= by
      have h: R*1≤ s*g:= Nat.mul_le_mul (mem_Icc.mp hs).1 (mem_Icc.mp hg).1
      exact_mod_cast (show R≤ s*g by simpa only [mul_one] using h)
    have hdiv: ((N/(s*g):ℕ):ℝ)≤(N:ℝ)/(R:ℝ):=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hRr hrsg)
    have hEsg: (((N/(s*g):ℕ):ℝ)+1)*L≤ E:=
      mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (by positivity)
    have hscale: |M*bF4|/((s*g:ℕ):ℝ)≤
        |M*bF4|/((R:ℝ)*(g:ℝ)):=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hRr hgr) hsg
    have h:= bF254 N Z (s*g) Q β M hZ (Nat.mul_pos hs0 hg0)
      (J₁ g s) (J₂ g s) (hJ₁ g hg s hs) (hJ₂ g hg s hs)
      (weight₁ g s) (weight₂ g s) (hweight₁ g hg s hs) (hweight₂ g hg s hs) hβ hrough
    change Row g s≤(1+Real.log Q)^2*
      (|M*bF4|/((s*g:ℕ):ℝ)*(2*V s g+(((N/(s*g):ℕ):ℝ)+1)*L)) at h
    calc
      _≤ _:= h
      _≤(1+Real.log Q)^2*(|M*bF4|/((R:ℝ)*(g:ℝ))*(2*V s g+E)):= by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul hscale (add_le_add le_rfl hEsg) (by positivity) (by positivity)
      _= _:= by
        simp only [H,F,div_eq_mul_inv,mul_inv_rev]
        ring
  have hSsum (g:ℕ):
      (∑ s∈ S,H*F g*(2*V s g+E))=
        H*F g*(2*(∑ s∈ S,V s g)+(S.card:ℝ)*E):= by
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    simp
  have hGsum: (∑ g∈ I, ∑ s∈ S,H*F g*(2*V s g+E))=
      H*(2*(∑ g∈ I,F g*(∑ s∈ S,V s g))+
        ((S.card:ℝ)*E)*(∑ g∈ I,F g)):= by
    calc
      _= ∑ g∈ I,H*(F g*(2*(∑ s∈ S,V s g)+(S.card:ℝ)*E)):= by
        exact sum_congr rfl (fun g _ => by simpa only [mul_assoc] using hSsum g)
      _= H*(∑ g∈ I,F g*(2*(∑ s∈ S,V s g)+(S.card:ℝ)*E)):=(mul_sum _ _ _).symm
      _= _:= by
        congr 1
        simp only [mul_add,sum_add_distrib]
        congr 1
        · calc
            _= ∑ g∈ I,(2:ℝ)*(F g*(∑ s∈ S,V s g)):=
              sum_congr rfl (fun _ _ => by ring)
            _= _:=(mul_sum _ _ _).symm
        · calc
            _= ∑ g∈ I,((S.card:ℝ)*E)* F g:=
              sum_congr rfl (fun _ _ => by ring)
            _= _:=(mul_sum _ _ _).symm
  have hsumF: 0≤ ∑ g∈ I,F g:= sum_nonneg (fun _ _ => by positivity)
  have hrowcount: ((S.card:ℝ)*E)*(∑ g∈ I,F g)≤(2*(R:ℝ))*E*(1+Real.log Q):=
    mul_le_mul (mul_le_mul_of_nonneg_right hcard hE) (bF90 Q)
      hsumF (by positivity)
  change (∑ g∈ I, ∑ s∈ S,Row g s)≤ _
  calc
    _≤ ∑ g∈ I, ∑ s∈ S,H*F g*(2*V s g+E):=
      sum_le_sum (fun g hg => sum_le_sum (hrow g hg))
    _= _:= hGsum
    _≤ _:= mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hVAvg (by norm_num)) hrowcount) hH
theorem bF107
    (N Z R Q G:ℕ) (β:ℕ→ ℝ) (M:ℝ)
    (hZ: 0< Z) (hR: 1≤ R) (hG: 1≤ G) (J₁ J₂:ℕ→ ℕ→ Finset ℕ)
    (weight₁ weight₂:ℕ→ ℕ→ ℕ→ ℝ)
    (hJ₁: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R),J₁ g s⊆ Icc 1 Q)
    (hJ₂: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R),J₂ g s⊆ Icc 1 Q)
    (hweight₁: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R), ∀ j∈ J₁ g s, |weight₁ g s j| ≤1)
    (hweight₂: ∀ g∈ Icc 1 Q, ∀ s∈ Icc R (2*R), ∀ j∈ J₂ g s, |weight₂ g s j| ≤1)
    (hβ: ∀ n, |β n| ≤1)
    (hrough: ∀ n∈ Icc 1 N,β n≠0→ ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    {T U:ℝ} (hT: 0< T)
    (hChar: ∀ d:ℕ,0< d→(d:ℝ)≤ T→ ∀ χ: DirichletCharacter ℂ d,χ≠1→
      ‖∑ n∈ Icc 1 N,(β n:ℂ)*χ (n:ZMod d)‖ ≤ U):
    (∑ g∈ Icc 1 Q, ∑ s∈ Icc R (2*R),
      ∑ j₁∈ J₁ g s, ∑ j₂∈(J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
        β n₁*β n₂*bF12 M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|)≤
      (let D:=2*R*G
       let V:=(1+Real.log D)^2*(((Nat.log2 D+1:ℕ):ℝ)*bF42 1 D N T+
         T^2*(U+(Nat.log2 D:ℝ)*((N/Z:ℕ):ℝ))^2)
       let W:=(1+Real.log G)*V+
         (1+Real.log Q)*((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)))
       ((1+Real.log Q)^2*(|M*bF4|/(R:ℝ)))*
         (2*W+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*((2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*
           (1+Real.log Q))):= by
  let D:=2*R*G
  have hD: 1≤ D:= Nat.mul_pos (Nat.mul_pos (by decide) hR) hG
  have hVar:= bF167 β N Z D hZ hD (Icc 1 D)
    (fun _ hm => hm) hβ hrough hT hChar
  have hAverage:= bF211 β N R Q G hR hG
    (fun n _ => hβ n) hVar
  simpa only [one_pow,one_mul,mul_one] using
    bF205 N Z R Q β M hZ hR J₁ J₂ weight₁ weight₂
      hJ₁ hJ₂ hweight₁ hweight₂ (fun n _ => hβ n) hrough hAverage
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik
open scoped BigOperators Classical
namespace H1LowTail
private theorem bF339 (g:ℕ) (hg: 0< g) (U: Finset ℕ)
    (F:ℕ→ ℕ→ ℝ):
    (∑ i∈ U, ∑ j∈ U,if i.gcd j= g then F i j else 0)=
      ∑ a∈ bF52 g U, ∑ b∈(bF52 g U).filter (fun j => a.Coprime j),
        F (g*a) (g*b):= by
  simp only [sum_filter]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero] using
    bF412 g hg U (fun i j =>(F i j:ℂ))
private theorem bF288 {Q:ℕ} {U: Finset ℕ}
    (hU: U⊆ Icc 1 Q) (F:ℕ→ ℕ→ ℝ):
    (∑ i∈ U, ∑ j∈ U,F i j)=
      ∑ g∈ Icc 1 Q, ∑ a∈ bF52 g U,
        ∑ b∈(bF52 g U).filter (fun j => a.Coprime j),F (g*a) (g*b):= by
  let gcdOf (p:ℕ × ℕ):= p.1.gcd p.2
  have hMaps (p:ℕ × ℕ) (hp: p∈ U ×ˢ U): gcdOf p∈ Icc 1 Q:= by
    have hi:= mem_Icc.mp (hU (mem_product.mp hp).1)
    have hi₀: 0< p.1:= hi.1
    have hg₀: 0< gcdOf p:= Nat.gcd_pos_of_pos_left p.2 hi₀
    have hgQ: gcdOf p≤ Q:=(Nat.le_of_dvd hi₀ (Nat.gcd_dvd_left _ _)).trans hi.2
    exact mem_Icc.mpr ⟨hg₀,hgQ⟩
  calc
    _= ∑ p∈ U ×ˢ U,F p.1 p.2:=(sum_product _ _ _).symm
    _= ∑ g∈ Icc 1 Q, ∑ p∈(U ×ˢ U).filter (fun p => gcdOf p= g),F p.1 p.2:=
      (sum_fiberwise_of_maps_to hMaps (fun p => F p.1 p.2)).symm
    _= ∑ g∈ Icc 1 Q, ∑ i∈ U, ∑ j∈ U,if i.gcd j= g then F i j else 0:=
      sum_congr rfl (fun _ _ => by rw [sum_filter,sum_product])
    _= _:= sum_congr rfl
      (fun g hg => bF339 g (mem_Icc.mp hg).1 U F)
theorem bF233 (M:ℝ) (N R Q:ℕ) (P U V: Finset ℕ)
    (hP: P⊆ Icc 1 N) (hU: U⊆ Icc 1 Q) (hV: V⊆ Icc R (2*R))
    (β f:ℕ→ ℝ):
    let padded (n:ℕ):= if n∈ P then β n else 0
    (∑ s∈ V, ∑ i∈ U, ∑ j∈ U,f i*f j*
      (∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M (s*i) (s*j) n₁ n₂))≤
    ∑ g∈ Icc 1 Q, ∑ s∈ Icc R (2*R),
      ∑ a∈ bF52 g U, ∑ b∈(bF52 g U).filter (fun j => a.Coprime j),
        |f (g*a)*f (g*b)*(∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
          padded n₁*padded n₂*bF12 M ((s*g)*a) ((s*g)*b) n₁ n₂)| := by
  let padded (n:ℕ):ℝ:= if n∈ P then β n else 0
  let Z (q r:ℕ):= ∑ n₁∈ Icc 1 N, ∑ n₂∈ Icc 1 N,
    padded n₁*padded n₂*bF12 M q r n₁ n₂
  have hpad (q r:ℕ):
      (∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M q r n₁ n₂)= Z q r:= by
    calc
      _= ∑ n₁∈ P, ∑ n₂∈ P,
          padded n₁*padded n₂*bF12 M q r n₁ n₂:=
        sum_congr rfl (fun n₁ h₁ => sum_congr rfl (fun n₂ h₂ => by simp only [padded,h₁,h₂,if_pos]))
      _= ∑ n₁∈ P, ∑ n₂∈ Icc 1 N,
          padded n₁*padded n₂*bF12 M q r n₁ n₂:=
        sum_congr rfl (fun n₁ _ => sum_subset hP (fun n₂ _ hn₂ => by simp [padded,hn₂]))
      _= Z q r:= sum_subset hP (fun n₁ _ hn₁ => by simp [padded,hn₁])
  let Row (g s:ℕ):= ∑ a∈ bF52 g U,
      ∑ b∈(bF52 g U).filter (fun j => a.Coprime j),
        |f (g*a)*f (g*b)*Z ((s*g)*a) ((s*g)*b)|
  simp_rw [hpad]
  calc
    _≤ ∑ s∈ V, ∑ g∈ Icc 1 Q,Row g s:= by
      refine sum_le_sum (fun s _ => ?_)
      rw [bF288 hU (fun i j => f i*f j*Z (s*i) (s*j))]
      exact sum_le_sum (fun g _ => sum_le_sum (fun a _ => sum_le_sum (fun b _ => by
        simpa only [Row,mul_assoc] using le_abs_self (f (g*a)*f (g*b)*Z ((s*g)*a) ((s*g)*b)))))
    _= ∑ g∈ Icc 1 Q, ∑ s∈ V,Row g s:= sum_comm
    _≤ _:= sum_le_sum (fun g _ => sum_le_sum_of_subset_of_nonneg hV (fun s _ _ =>
      sum_nonneg (fun a _ => sum_nonneg (fun b _ => abs_nonneg _))))
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.Linnik TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
open scoped BigOperators Classical
namespace H1LowTail
private def bF98 (N R Q G Z:ℕ) (M T S:ℝ):ℝ:=
  let D:=2*R*G
  let V:=(1+Real.log D)^2*(((Nat.log2 D+1:ℕ):ℝ)*bF42 1 D N T+
    T^2*(S+(Nat.log2 D:ℝ)*((N/Z:ℕ):ℝ))^2)
  let A:=(1+Real.log G)*V+
    (1+Real.log Q)*((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)))
  ((1+Real.log Q)^2*(|M*bF4|/(R:ℝ)))*
    (2*A+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*((2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*
      (1+Real.log Q))
theorem bF220
    (M:ℝ) (N R Q G Z:ℕ) (hR: 1≤ R) (hG: 1≤ G) (hZ: 0< Z)
    (P U V: Finset ℕ) (hP: P⊆ Icc 1 N) (hU: U⊆ Icc 1 Q) (hV: V⊆ Icc R (2*R))
    (β f:ℕ→ ℝ) {W T S:ℝ} (hW: 0< W) (hT: 0< T)
    (hβ: ∀ n∈ P, |β n| ≤ W) (hf: ∀ i∈ U, |f i| ≤1)
    (hrough: ∀ n∈ P, ∀ p:ℕ,p.Prime→ p∣ n→ Z≤ p)
    (hChar: ∀ d:ℕ,0< d→(d:ℝ)≤ T→ ∀ χ: DirichletCharacter ℂ d,χ≠1→
      ‖∑ n∈ P,(β n:ℂ)*χ (n: ZMod d)‖ ≤ W*S):
    (∑ q∈ V, ∑ i∈ U, ∑ j∈ U,f i*f j*
      ∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M (q*i) (q*j) n₁ n₂)≤
      W^2* bF98 N R Q G Z M T S:= by
  let b (n:ℕ):ℝ:= if n∈ P then β n/W else 0
  have hb (n:ℕ): |b n| ≤1:= by
    by_cases hn: n∈ P
    · change |if n∈ P then β n/W else 0| ≤1
      rw [if_pos hn,abs_div,abs_of_pos hW,div_le_iff₀ hW,one_mul]
      exact hβ n hn
    · simp [b,hn]
  have hbmem {n:ℕ} (hn: b n≠0): n∈ P:= by
    by_contra h
    exact hn (by simp [b,h])
  have hbc {n:ℕ} (hn: n∈ P): β n= W*b n:= by
    simp only [b,if_pos hn]
    field_simp
  have hpad (n:ℕ): (if n∈ P then b n else 0)= b n:= by
    by_cases hn: n∈ P <;> simp [b,hn]
  have hCharB (d:ℕ) (hd: 0< d) (hdT: (d:ℝ)≤ T)
      (χ: DirichletCharacter ℂ d) (hχ: χ≠1):
      ‖∑ n∈ Icc 1 N,(b n:ℂ)*χ (n: ZMod d)‖ ≤ S:= by
    have heq: (∑ n∈ Icc 1 N,(b n:ℂ)*χ (n: ZMod d))=
        (∑ n∈ P,(β n:ℂ)*χ (n: ZMod d))/(W:ℂ):= by
      calc
        _= ∑ n∈ P,(b n:ℂ)*χ (n: ZMod d):=
          (sum_subset hP (fun n _ hn => by simp [b,hn])).symm
        _= _:= by
          rw [sum_div]
          apply sum_congr rfl
          intro n hn
          simp only [b,if_pos hn,Complex.ofReal_div]
          ring
    rw [heq,norm_div,Complex.norm_real,Real.norm_of_nonneg hW.le,div_le_iff₀ hW,mul_comm]
    exact hChar d hd hdT χ hχ
  have hAxis {g:ℕ} (hg: g∈ Icc 1 Q): bF52 g U⊆ Icc 1 Q:=
    (bF285 (mem_Icc.mp hg).1 hU).trans
      (Icc_subset_Icc_right (Nat.div_le_self Q g))
  have hWeight {g i:ℕ} (hg: g∈ Icc 1 Q) (hi: i∈ bF52 g U):
      |f (g*i)| ≤1:=
    hf _ ((bF370 (mem_Icc.mp hg).1 U).mp hi)
  have hrows:= bF107
    N Z R Q G b M hZ hR hG (fun g _ => bF52 g U) (fun g _ => bF52 g U)
    (fun g _ i => f (g*i)) (fun g _ i => f (g*i))
    (fun _ hg _ _ => hAxis hg) (fun _ hg _ _ => hAxis hg)
    (fun _ hg _ _ _ hi => hWeight hg hi) (fun _ hg _ _ _ hi => hWeight hg hi) hb
    (fun n _ hn => hrough n (hbmem hn)) hT hCharB
  have hsum:= bF233 M N R Q P U V hP hU hV b f
  dsimp only at hsum
  simp_rw [hpad] at hsum
  have hnorm:= hsum.trans (show _≤ bF98 N R Q G Z M T S by
    simpa only [bF98] using hrows)
  have hscale (q i j:ℕ):
      (∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M (q*i) (q*j) n₁ n₂)=
      W^2* ∑ n₁∈ P, ∑ n₂∈ P,b n₁*b n₂*bF12 M (q*i) (q*j) n₁ n₂:= by
    rw [mul_sum]
    apply sum_congr rfl
    intro n₁ hn₁
    rw [mul_sum]
    apply sum_congr rfl
    intro n₂ hn₂
    rw [hbc hn₁,hbc hn₂]
    ring
  calc
    _= W^2*(∑ q∈ V, ∑ i∈ U, ∑ j∈ U,f i*f j*
          ∑ n₁∈ P, ∑ n₂∈ P,b n₁*b n₂*bF12 M (q*i) (q*j) n₁ n₂):= by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hscale]
      ring
    _≤ _:= mul_le_mul_of_nonneg_left hnorm (sq_nonneg W)
end H1LowTail
end
end

section
noncomputable section
open TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF375 (N R Q G Z:ℕ) (M T S E J:ℝ)
    (hR: 1≤ R) (hQ: 1≤ Q) (hE: 1≤ E) (hJ: 1≤ J)
    (hT: J≤ T) (hG: J≤(G:ℝ)) (hZ: T*E*J≤ Z)
    (hS: 0≤ S) (hSmall: T*S≤(N:ℝ)/J)
    (hLogQ: 1+Real.log Q≤ E) (hLog₂Q: (Nat.log2 Q:ℝ)≤ E)
    (hLogG: 1+Real.log G≤ E):
    let D:=2*R*G
    (D:ℝ)*J≤ N→1+Real.log D≤ E→((Nat.log2 D+1:ℕ):ℝ)≤ E→
    bF67 1 D≤ E→
    bF98 N R Q G Z M T S≤
      36*E^7*(|M*bF4|/(R:ℝ))*((N:ℝ)^2/J):= by
  intro D hD hLogD hLog₂D hCost
  have hE₀: 0< E:= zero_lt_one.trans_le hE
  have hJ₀: 0< J:= zero_lt_one.trans_le hJ
  have hT₀: 0< T:= hJ₀.trans_le hT
  have hR₀: 0<(R:ℝ):= by exact_mod_cast (zero_lt_one.trans_le hR)
  have hG₁: (1:ℝ)≤ G:= hJ.trans hG
  have hG₀: 0<(G:ℝ):= zero_lt_one.trans_le hG₁
  have hD₁: 1≤ D:= Nat.mul_pos (Nat.mul_pos (by decide) (zero_lt_one.trans_le hR))
    (Nat.cast_pos.mp hG₀)
  have hLogD₀: 0≤1+Real.log D:= by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hD₁)]
  have hLogQ₀: 0≤1+Real.log Q:= by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hQ)]
  have hLog₂D': (Nat.log2 D:ℝ)≤ E:=(by exact_mod_cast Nat.le_succ (Nat.log2 D):
    (Nat.log2 D:ℝ)≤((Nat.log2 D+1:ℕ):ℝ)).trans hLog₂D
  have hDcut: (D:ℝ)≤(N:ℝ)/J:=(le_div_iff₀ hJ₀).2 hD
  have hRcut: (R:ℝ)≤(N:ℝ)/J:= by
    apply le_trans _ hDcut
    dsimp only [D]
    push_cast
    nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hG₁)]
  have hRN: (R:ℝ)≤ N:= hRcut.trans (div_le_self (Nat.cast_nonneg N) hJ)
  let K:ℝ:=(N:ℝ)^2/J
  let F:ℝ:=((N/Z:ℕ):ℝ)
  have hK: 0≤ K:= by dsimp only [K]; positivity
  have hF: 0≤ F:= Nat.cast_nonneg _
  have hTE: 1≤ T*E:= one_le_mul_of_one_le_of_one_le (hJ.trans hT) hE
  have hTJ: 0< T*E*J:= by positivity
  have hFcut: F≤(N:ℝ)/(T*E*J):=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTJ hZ)
  have hFJ: F≤(N:ℝ)/J:= hFcut.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hJ₀ (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hTE hJ₀.le))
  have hConductor: T*(S+(Nat.log2 D:ℝ)*F)≤2*((N:ℝ)/J):= by
    have hMask: T*((Nat.log2 D:ℝ)*F)≤(N:ℝ)/J:= calc
      _≤ T*(E*((N:ℝ)/(T*E*J))):= by gcongr
      _= _:= by field_simp [hT₀.ne',hE₀.ne']
    rw [mul_add]
    linarith only [hSmall,hMask]
  have hSmallCost: T^2*(S+(Nat.log2 D:ℝ)*F)^2≤4*K:= calc
    _=(T*(S+(Nat.log2 D:ℝ)*F))^2:= by ring
    _≤(2*((N:ℝ)/J))^2:= pow_le_pow_left₀ (by positivity) hConductor 2
    _=4*(K/J):= by dsimp only [K]; ring
    _≤ _:= mul_le_mul_of_nonneg_left (div_le_self hK hJ) (by norm_num)
  have hHigh: bF42 1 D N T≤6*E*K:= by
    unfold bF42
    have h₁: 2*(N:ℝ)^2/T≤2*K:= by
      dsimp only [K]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hJ₀ hT)
        (by norm_num)
    have h₂: 4*(N:ℝ)*(D:ℝ)*bF67 1 D≤4*E*K:= calc
      _≤4*(N:ℝ)*((N:ℝ)/J)*E:= by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hDcut (by positivity)) hCost
          (bF144 (by decide) hD₁) (by positivity)
      _= _:= by dsimp only [K]; ring
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hE) hK]
  have hV: (1+Real.log D)^2*(((Nat.log2 D+1:ℕ):ℝ)*bF42 1 D N T+
      T^2*(S+(Nat.log2 D:ℝ)*F)^2)≤10*E^4*K:= calc
    _≤ E^2*(E*(6*E*K)+4*K):= by
      have hHigh₀:= bF74 (u:=1) (N:= N) (by decide) hD₁ hT₀
      gcongr
    _=6*E^4*K+4*E^2*K:= by ring
    _≤ _:= by
      have hp: E^2≤ E^4:= pow_le_pow_right₀ hE (by decide)
      linarith [mul_le_mul_of_nonneg_right hp hK]
  have hLargeG: 2*(R:ℝ)*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ))≤4*K:= calc
    _=2*((N:ℝ)^2/G)+2*(R:ℝ)*(N:ℝ):= by field_simp [hR₀.ne',hG₀.ne']
    _≤2*K+2*((N:ℝ)/J)*(N:ℝ):= add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hJ₀ hG) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRcut (by norm_num)) (by positivity))
    _= _:= by dsimp only [K]; ring
  have hA: (1+Real.log G)*
        ((1+Real.log D)^2*(((Nat.log2 D+1:ℕ):ℝ)*bF42 1 D N T+
          T^2*(S+(Nat.log2 D:ℝ)*F)^2))+
      (1+Real.log Q)*(2*(R:ℝ)*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)))≤14*E^5*K:= calc
    _≤ E*(10*E^4*K)+ E*(4*K):= by
      apply add_le_add
      · have hHigh₀:= bF74 (u:=1) (N:= N) (by decide) hD₁ hT₀
        exact mul_le_mul hLogG hV (by positivity) hE₀.le
      · exact mul_le_mul hLogQ hLargeG (by positivity) hE₀.le
    _≤ _:= by
      have hp: E^1≤ E^5:= pow_le_pow_right₀ hE (by decide)
      rw [pow_one] at hp
      nlinarith only [mul_le_mul_of_nonneg_right hp hK]
  have hMask: (2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*
      ((2*(Nat.log2 Q:ℝ))*F))*(1+Real.log Q)≤8*E^2*K:= calc
    _=(2*((N:ℝ)+R))*((2*(Nat.log2 Q:ℝ))*F)*(1+Real.log Q):= by field_simp [hR₀.ne']
    _≤(4*(N:ℝ))*(2*E*((N:ℝ)/J))*E:= by
      have h: 2*((N:ℝ)+R)≤4*(N:ℝ):= by linarith
      gcongr
    _= _:= by dsimp only [K]; ring
  calc
    _≤ E^2*(|M*bF4|/(R:ℝ))*(2*(14*E^5*K)+8*E^2*K):= by
      dsimp only [bF98]
      have hHigh₀:= bF74 (u:=1) (N:= N) (by decide) hD₁ hT₀
      gcongr
    _≤ E^2*(|M*bF4|/(R:ℝ))*(36*E^5*K):= by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp: E^2≤ E^5:= pow_le_pow_right₀ hE (by decide)
      linarith [mul_le_mul_of_nonneg_right hp hK]
    _= _:= by dsimp only [K]; ring
end H1LowTail
end
end

section
noncomputable section
open Filter Real
open scoped Topology
namespace H1LowTail
theorem bF230 (B:ℕ) {η:ℝ} (hη: 0< η):
    ∀ᶠ x:ℝ in atTop, ∀ (v s:ℝ) (N R:ℕ),
      s+η≤ v→(R:ℝ)≤ x^s→ x^v≤(N:ℝ)→
      let J:=(Real.log x)^B
      let G:= ⌈J⌉₊
      1≤ J∧ J≤(G:ℝ)∧ ((2*R*G:ℕ):ℝ)*J≤(N:ℝ):= by
  let cost (x:ℝ):=4*(Real.log x)^(2*B)/x^η
  have hsmall: Tendsto cost atTop (𝓝 0):= by
    simpa only [cost,Real.rpow_natCast,mul_div_assoc,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((2*B:ℕ):ℝ) hη).tendsto_div_nhds_zero).const_mul 4
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with x hx hL hcost
  intro v s N R hvs hR hN
  let J:=(Real.log x)^B
  let G:= ⌈J⌉₊
  have hx₀: 0< x:= by linarith
  have hJ: 1≤ J:= one_le_pow₀ hL
  have hG: (G:ℝ)≤2*J:=(Nat.ceil_lt_add_one (zero_le_one.trans hJ)).le.trans (by linarith)
  have hcost': 4*J^2≤ x^η:= by
    have h:=(div_lt_iff₀ (Real.rpow_pos_of_pos hx₀ η)).mp hcost
    change 4*(Real.log x)^(2*B)<1*x^η at h
    rw [one_mul,Nat.mul_comm 2 B,pow_mul] at h
    exact h.le
  refine ⟨hJ,Nat.le_ceil _,?_⟩
  change ((2*R*G:ℕ):ℝ)*J≤(N:ℝ)
  push_cast
  calc
    _≤(2*x^s*(2*J))*J:=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hG (Nat.cast_nonneg _) (by positivity))
        (zero_le_one.trans hJ)
    _= x^s*(4*J^2):= by ring
    _≤ x^s*x^η:= mul_le_mul_of_nonneg_left hcost' (by positivity)
    _= x^(s+η):=(Real.rpow_add hx₀ _ _).symm
    _≤ _:=(Real.rpow_le_rpow_of_exponent_le hx.le hvs).trans hN
end H1LowTail
end
end

section
noncomputable section
open Filter Finset TwinH2.Linnik TwinH2.bF23 H1Tail.TypeIII
open MathlibNt.bF1.LargeSieve.bF3
open scoped BigOperators Classical Topology
namespace H1LowTail
private theorem bF151 {x K:ℝ} (hx: 2≤ x) (hlog: 1≤ Real.log x)
    (hK: K=20+12/Real.log 2) {m:ℕ} (hm: 1≤ m) (hmX: (m:ℝ)≤2*x):
    1+Real.log m≤ K*Real.log x∧
      ((Nat.log2 m+1:ℕ):ℝ)≤ K*Real.log x∧ bF67 1 m≤ K*Real.log x:= by
  have h₂: 0< Real.log 2:= Real.log_pos (by norm_num)
  have hK₀: 20≤ K:= by rw [hK]; linarith [div_nonneg (by norm_num: (0:ℝ)≤12) h₂.le]
  have hm₀: 0<(m:ℝ):= Nat.cast_pos.mpr (zero_lt_one.trans_le hm)
  have hx₀: 0< x:= by linarith
  have hlog₂x:= Real.log_le_log (by norm_num: (0:ℝ)<2) hx
  have hmLog: Real.log m≤2*Real.log x:= calc
    _≤ Real.log (2*x):= Real.log_le_log hm₀ hmX
    _= Real.log 2+Real.log x:= Real.log_mul (by norm_num) hx₀.ne'
    _≤ _:= by linarith only [hlog₂x]
  have hlog2m: (Nat.log2 m:ℝ)*Real.log 2≤2*Real.log x:= by
    have hpow: (2:ℝ)^(Nat.log2 m)≤(m:ℝ):= by
      have h: 2^Nat.log2 m≤ m:= by
        rw [Nat.log2_eq_log_two]
        exact Nat.pow_log_le_self 2 (zero_lt_one.trans_le hm).ne'
      exact_mod_cast h
    have h:= Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    exact h.trans hmLog
  have hLog₂Div:=(le_div_iff₀ h₂).2 hlog2m
  refine ⟨?_,?_,?_⟩
  · have h:= mul_le_mul_of_nonneg_right hK₀ (show 0≤ Real.log x by linarith)
    linarith only [hmLog,hlog,h]
  · rw [Nat.cast_add,Nat.cast_one,hK]
    have hDiv: 2*Real.log x/Real.log 2≤(12/Real.log 2)*Real.log x:= calc
      _≤(12*Real.log x)/Real.log 2:= div_le_div_of_nonneg_right (by linarith) h₂.le
      _= _:= by ring
    linarith only [hLog₂Div,hDiv,hlog]
  · rw [bF67,hK]
    simp only [Nat.cast_one,one_mul]
    rw [Real.log_pow,Real.log_mul (by norm_num) hm₀.ne']
    have hDiv: (2:ℝ)*(2*(Real.log 2+Real.log m)/ Real.log 2)≤
        (12/Real.log 2)*Real.log x:= calc
      _=(4*(Real.log 2+Real.log m))/Real.log 2:= by ring
      _≤(12*Real.log x)/Real.log 2:=
        div_le_div_of_nonneg_right (by linarith only [hlog₂x,hmLog]) h₂.le
      _= _:= by ring
    linarith only [hDiv,hlog]
section
theorem bF139 (hInput: TailSharedZero.Interval185)
    (k A:ℕ) {η δ:ℝ} (hη: 0< η) (hδ: 0< δ):
    ∃ C>(0:ℝ), ∀ᶠ x:ℝ in atTop,
      ∀ (v s:ℝ) (R Q y:ℕ) (j: Fin 6) (boxes: List (Finset ℕ))
        (labels: List Bool) (b: Bool) (U V: Finset ℕ) (M:ℝ) (f:ℕ→ ℝ),
      η≤ v→ v≤1→ s+δ≤ v→1≤ R→1≤ Q→(R:ℝ)≤ x^s→(Q:ℝ)≤2*x→
      U⊆ Icc 1 Q→ V⊆ Icc R (2*R)→(∀ i∈ U, |f i| ≤1)→
      (∀ B₀∈ boxes, ∃ lo hi:ℕ,B₀= Ioc lo hi)→
      let P₀:= bF8 (bF10 x)
      let fs:= bF32 P₀ (bF14 y j) boxes
      let axis:=((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      let β:= bF118 fs labels b
      let Y:= x^v
      let P:=(Icc (1:ℕ) ⌊2*Y⌋₊).filter (fun n:ℕ =>
        Y<(n:ℝ)∧ (n:ℝ)≤2*Y∧ Squarefree n∧ n.Coprime P₀)
      let W:=((1+Real.log (2*x))*(Real.log x)^2)^12
      axis.length= k→
      (∑ q∈ V, ∑ i∈ U, ∑ j'∈ U,f i*f j'*
        ∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M (q*i) (q*j') n₁ n₂)≤
        C*W^2*(|M*bF4|/(R:ℝ))*Y^2/(Real.log x)^A:= by
  let B:= A+7
  let K:=20+12/Real.log 2
  have hK: 20≤ K:= by
    dsimp only [K]
    linarith [div_nonneg (by norm_num: (0:ℝ)≤12)
      (Real.log_nonneg (by norm_num: (1:ℝ)≤2))]
  have hK₀: 0< K:= by linarith
  obtain ⟨C₀,hC₀,hChar⟩ :=(bF76 hInput)
    k (2*B+1) B hη
  refine ⟨144*K^7/η^B,by positivity,?_⟩
  filter_upwards [hChar,bF230 B hδ,
    bF97 (2*B+2),
    eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max K (max 2 (max 1 C₀/η))),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (1:ℝ)]
    with x hAt hSep hZ hx hlog hpow
  intro v s R Q y j boxes labels b U V M f hηv hv hs hR hQ hRx hQx hU hV hf hBoxes
    P₀ fs axis β Y P W hk
  let L:= Real.log x
  let E:= K*L
  let J:=(Real.log Y)^B
  let G:= ⌈J⌉₊
  let N:= ⌊2*Y⌋₊
  let D:=2*R*G
  let z:= ⌈bF10 x⌉₊-1
  let S:= C₀*Y/(Real.log Y)^(2*B+1)
  have hY: 1≤ Y:= hpow.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hηv)
  have hYx: Y≤ x:=(Real.rpow_le_rpow_of_exponent_le (by linarith) hv).trans_eq (Real.rpow_one _)
  have hY₀: 0< Y:= zero_lt_one.trans_le hY
  have hL2: (2:ℝ)≤ L:=((le_max_left 2 _).trans (le_max_right K _)).trans hlog
  have hL₁: 1< L:= by linarith only [hL2]
  have hL₀: 0< L:= zero_lt_one.trans hL₁
  have hLE: K≤ L:=(le_max_left _ _).trans hlog
  have hLsmall: max 1 C₀/η≤ L:=((le_max_right 2 _).trans (le_max_right K _)).trans hlog
  have hYL: η*L≤ Real.log Y:= by
    have h:= Real.log_le_log (Real.rpow_pos_of_pos (by linarith) η)
      (Real.rpow_le_rpow_of_exponent_le (by linarith: 1≤ x) hηv)
    rw [Real.log_rpow (by linarith: 0< x)] at h
    simpa only [L,Y,mul_comm] using h
  have hYLog₀: 0< Real.log Y:=(mul_pos hη hL₀).trans_le hYL
  have hYLogMax: max 1 C₀≤ Real.log Y:=
    ((div_le_iff₀ hη).mp hLsmall).trans (by simpa only [mul_comm] using hYL)
  have hYLog: 1≤ Real.log Y:=(le_max_left 1 C₀).trans hYLogMax
  have hJ: 1≤ J:= one_le_pow₀ hYLog
  have hJ₀: 0< J:= zero_lt_one.trans_le hJ
  have hG: J≤(G:ℝ):= Nat.le_ceil _
  have hG₁: 1≤ G:= by exact_mod_cast hJ.trans hG
  have hYFloor: Y≤(N:ℝ):= by
    have hh:= Nat.lt_floor_add_one (2*Y)
    dsimp only [N]
    linarith
  have hN: (N:ℝ)≤2*Y:= Nat.floor_le (by positivity)
  have hJx: J≤ L^B:= pow_le_pow_left₀ hYLog₀.le (Real.log_le_log hY₀ hYx) _
  have hGx: G≤ ⌈L^B⌉₊:= Nat.ceil_mono hJx
  have hD: (D:ℝ)*J≤(N:ℝ):=
    (mul_le_mul (Nat.cast_le.mpr (Nat.mul_le_mul_left (2*R) hGx)) hJx hJ₀.le
      (Nat.cast_nonneg _)).trans (hSep v s N R hs hRx hYFloor).2.2
  have hDx: (D:ℝ)≤2*x:=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hJ).trans (hD.trans
      (hN.trans (mul_le_mul_of_nonneg_left hYx (by norm_num))))
  have hD₁: 1≤ D:= Nat.mul_pos (Nat.mul_pos (by decide) hR) hG₁
  have hGx': (G:ℝ)≤2*x:=
    (Nat.cast_le.mpr (by simpa only [one_mul] using (Nat.mul_le_mul_right G (show 1≤2*R by omega)))).trans hDx
  obtain ⟨hLogD,hLog₂D,hCost⟩ := bF151 hx hL₁.le rfl hD₁ hDx
  obtain ⟨hLogQ,hLog₂Q',_⟩ := bF151 hx hL₁.le rfl hQ hQx
  obtain ⟨hLogG,_,_⟩ := bF151 hx hL₁.le rfl hG₁ hGx'
  have hLog₂Q: (Nat.log2 Q:ℝ)≤ E:= by push_cast at hLog₂Q'; linarith
  have hE: 1≤ E:= one_le_mul_of_one_le_of_one_le (by linarith) hL₁.le
  have hZcut: J*E*J≤(z:ℝ):= calc
    _≤ L^B*(L*L)*L^B:= by dsimp only [E]; gcongr
    _= L^(2*B+2):= by
      rw [show 2*B+2= B*2+2 by omega,pow_add L (B*2) 2,pow_mul L B 2]
      ring
    _≤ _:= hZ.2.1
  have hSmall: J*S≤(N:ℝ)/J:= by
    have hC: C₀≤ Real.log Y:=(le_max_right 1 C₀).trans hYLogMax
    apply (le_div_iff₀ hJ₀).2
    have hdenom: (Real.log Y)^(2*B+1)= J^2*Real.log Y:= by
      rw [show 2*B+1= B*2+1 by omega,pow_add (Real.log Y) (B*2) 1,
        pow_mul (Real.log Y) B 2,pow_one]
    have he: J*S*J= C₀*Y/Real.log Y:= by
      dsimp only [S]
      rw [hdenom]
      field_simp [hYLog₀.ne',hJ₀.ne']
    rw [he]
    have h: C₀*Y/Real.log Y≤ Y:=(div_le_iff₀ hYLog₀).2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hC hY₀.le)
    exact h.trans hYFloor
  have hW: 1≤ W:= one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith [Real.log_nonneg (show 1≤2*x by linarith)]) (one_le_pow₀ hL₁.le))
  have hP: P⊆ Icc (1:ℕ) N:= filter_subset _ _
  have hβPoint (n:ℕ) (hn: n∈ P): |β n| ≤ W:= by
    have hb:=(mem_filter.mp hn).2
    simpa only [Real.norm_eq_abs] using bF134 hx hL₁ y j boxes labels b
      (mem_Icc.mp (hP hn)).1 (hb.2.1.trans (by linarith)) hb.2.2.2
  have hRough (n:ℕ) (hn: n∈ P) (p:ℕ) (hp: p.Prime) (hd: p∣ n): z≤ p:=
    ((hZ.2.2.2 p).mpr (bF37
      (mem_filter.mp hn).2.2.2.2 hp hd)).le
  have hShort (d:ℕ) (hd: 0< d) (hdJ: (d:ℝ)≤ J)
      (χ: DirichletCharacter ℂ d) (hχ: χ≠1):
      ‖∑ n∈ P,(β n:ℂ)*χ (n: ZMod d)‖ ≤ W*S:= by
    have hh:= hAt Y (Real.rpow_le_rpow_of_exponent_le (by linarith) hηv)
      hYx y j boxes labels b hk hBoxes d hd hdJ χ hχ
    have h': ‖∑ n∈ P,(β n:ℂ)*χ (n: ZMod d)‖ ≤ S:= by
      change _≤ C₀*Y/(Real.log Y)^(2*B+1)
      simpa only [P,sum_filter,apply_ite (fun z:ℝ =>(z:ℂ)),Complex.ofReal_zero,
        ite_mul,zero_mul] using hh
    exact h'.trans (le_mul_of_one_le_left (by positivity) hW)
  have hb:= bF220 M N R Q G z hR hG₁ hZ.1
    P U V hP hU hV β f (zero_lt_one.trans_le hW) hJ₀ hβPoint hf hRough hShort
  have hc:= bF375 N R Q G z M J S E J hR hQ hE hJ le_rfl hG hZcut
    (by positivity) hSmall hLogQ hLog₂Q hLogG hD hLogD hLog₂D hCost
  refine hb.trans ((mul_le_mul_of_nonneg_left hc (sq_nonneg W)).trans ?_)
  have hJlower: (η*L)^B≤ J:= pow_le_pow_left₀ (by positivity) hYL _
  have hJlower₀: 0<(η*L)^B:= pow_pos (mul_pos hη hL₀) _
  calc
    _≤ W^2*(36*E^7*(|M*bF4|/(R:ℝ))*((2*Y)^2/(η*L)^B)):= by
      gcongr
    _= _:= by
      dsimp only [E,B,L]
      simp only [mul_pow,pow_add]
      field_simp [hη.ne',show Real.log x≠0 from hL₀.ne']
      ring
end
end H1LowTail
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open H1Tail.TypeIII H1LowTail TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace bF93

theorem bF166 (x:ℝ):
    bF8 (bF10 x)= let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P:= by
  unfold bF8 bF10 bF1.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter]
  tauto
theorem bF306 (x:ℝ) (y:ℕ) (o: Fin 6)
    (boxes: List (Finset ℕ)) (lab: List Bool) (b: Bool):
    ((bF32 (bF8 (bF10 x))
        (bF14 y o) boxes).zip lab |>.filter (fun p=>p.2==b)).map Prod.fst=
      let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F:= by
  have hf (P:ℕ) (fs: List (ArithmeticFunction ℝ)): bF32 P fs boxes=
      fs.zipWith (fun (f: ArithmeticFunction ℝ) (B: Finset ℕ) =>⟨fun n =>
        if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes:= rfl
  have hμ: bF0.bF39.moebiusHead y=
      (⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩ : ArithmeticFunction ℝ):= by
    ext n
    simp only [bF0.bF39.moebiusHead,
      bF0.bF39.bF137,ArithmeticFunction.coe_mk] <;> split_ifs <;> rfl
  simp only [bF14,hf,hμ,bF166]
end bF93
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open H1Tail.TypeIII H1LowTail TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace bF93

theorem checked (hInput: TailSharedZero.Interval185): ZeroMode:= by
  intro k A η δ hη hδ
  obtain ⟨C,hC,hMode⟩ :=(bF139 hInput) k A hη hδ
  refine ⟨C,hC,hMode.mono ?_⟩
  intro x hMode
  dsimp only
  intro v s R Q y o boxes lab b U V M f hv hv' hs hR hQ hRs hQx hU hV hf hb hLen
  have hp:= bF93.bF166 x
  have hA:= bF93.bF306 x y o boxes lab b
  have h:= hMode v s R Q y o boxes lab b U V M f hv hv' hs hR hQ hRs hQx hU hV hf hb
    (by rw [hA]; exact hLen)
  have hBump: (⇑bF26:ℝ→ℂ)=
      fun u =>((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ):= by
    funext u
    simp only [bF85,bF69,dyadicBump]
  have hMass: bF4=
       ((𝓕 (fun u:ℝ=>((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ))) (0:ℝ)).re:= by
    simp only [bF4,SchwartzMap.fourier_coe,hBump]
  simp only [bF118, hA] at h
  simpa only [hp,hMass,bF12,bF116] using h

end bF93
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open ArithmeticFunction (vonMangoldt)
open Finset Real
theorem checkedCenteredCovariance185:
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A:= by
  intro h
  exact bF93.checked h
end
end TailSharedZero



namespace bF169
noncomputable section
/-!
Bound the nonzero Fourier terms in the covered range.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate

namespace bF0.LargeSieve
end bF0.LargeSieve
namespace MathlibNt.bF1.LargeSieve.bF3
end MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.bF23
end TwinH2.bF23
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.bF25
end TwinH2.bF25
/-!
Bound the nonzero contribution when the inner modulus is one.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

namespace MathlibNt.bF1.LargeSieve.bF3
end MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.bF25
end TwinH2.bF25

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k:ℕ): ArithmeticFunction ℕ:= ArithmeticFunction.zeta^ k

@[simp] theorem bF471 (k:ℕ): fouvryTau k 0=0:=
  ArithmeticFunction.map_zero

theorem bF58 (k:ℕ): (fouvryTau k).IsMultiplicative:=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem bF476 (k:ℕ): fouvryTau k 1=1:=
  (bF58 k).map_one

theorem bF94 {n:ℕ} (hn: n≠0): fouvryTau 1 n=1:= by
  simp [fouvryTau,ArithmeticFunction.zeta_apply,hn]

theorem bF195 (k n:ℕ):
    fouvryTau (k+1) n= ∑ d∈ n.divisors,fouvryTau k d:= by
  exact ArithmeticFunction.coe_mul_zeta_apply (f:= fouvryTau k)

theorem bF117 (n:ℕ): fouvryTau 2 n= n.divisors.card:= by
  rw [show 2=1+1 from rfl,bF195]
  trans ∑ _d∈ n.divisors,1
  · exact sum_congr rfl (fun d hd => bF94 (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem bF231 {p:ℕ} (hp: p.Prime) (k a:ℕ):
    fouvryTau k (p^ a)= k.multichoose a:= by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau,hp.ne_one]
  | succ k ih =>
    rw [bF195,Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose,Nat.multichoose_eq]
    rw [show k+1+ a - 1= a+ k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

/- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
/- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
/- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem bF106 (n:ℕ):
    n≤ n.totient* fouvryTau 2 n:= by
  obtain rfl | hn:= eq_or_ne n 0
  · simp
  calc
    n= ∑ d∈ n.divisors,d.totient:=(Nat.sum_totient n).symm
    _≤ ∑ _d∈ n.divisors,n.totient:= by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _= n.totient* fouvryTau 2 n:= by simp [bF117,Nat.mul_comm]

/- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
end MathlibNt.bF1.LargeSieve.bF3
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.bF1.LargeSieve.bF3
private def dyadicBump: ContDiffBump (3/2:ℝ) where
  rIn:=1/2
  rOut:=1
  rIn_pos:= by norm_num
  rIn_lt_rOut:= by norm_num
private def bF69 (x:ℝ):ℝ:= dyadicBump x
theorem bF132: ContDiff ℝ ∞ bF69:=
  dyadicBump.contDiff
theorem bF434 (x:ℝ): 0≤ bF69 x:=
  dyadicBump.nonneg
theorem bF433 (x:ℝ): bF69 x≤1:=
  dyadicBump.le_one
theorem bF432 {x:ℝ} (hx: x∈ Set.Icc (1:ℝ) 2):
    bF69 x=1:= by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3/2| ≤1/2
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]
theorem bF296:
    tsupport bF69⊆ Icc (1/2:ℝ) 3:= by
  change tsupport (dyadicBump:ℝ→ ℝ)⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3/2| ≤1 at hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem bF91: HasCompactSupport bF69:=
  dyadicBump.hasCompactSupport
private def bF5 (M x:ℝ):ℝ:= bF69 (x/ M)
theorem bF322 (M:ℝ):
    ContDiff ℝ ∞ (bF5 M):=
  bF132.comp (contDiff_id.div_const M)
theorem bF209 (M x:ℝ): 0≤ bF5 M x:=
  bF434 _
theorem bF363 (M x:ℝ): bF5 M x≤1:=
  bF433 _
theorem bF362 {M x:ℝ} (hM: 0< M)
    (hx: x∈ Set.Icc M (2* M)): bF5 M x=1:= by
  apply bF432
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem bF120 {M:ℝ} (hM: 0< M):
    tsupport (bF5 M)⊆ Icc (M/2) (3* M):= by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx': x/ M∈ tsupport bF69:=
    subset_closure (show x/ M∈ Function.support bF69 from hx)
  obtain ⟨h₁,h₂⟩ := bF296 hx'
  constructor
  · have:=(le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem bF203 {M:ℝ} (hM: 0< M):
    HasCompactSupport (bF5 M):=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (bF120 hM)
private def bF26: 𝓢(ℝ,ℂ):=
  (bF91.comp_left
    (g:= Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp bF132)
theorem bF85 (x:ℝ):
    bF26 x=(bF69 x:ℂ):= rfl
private def bF198 (M:ℝ) (hM: 0< M): 𝓢(ℝ,ℂ):=
  ((bF203 hM).comp_left
    (g:= Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (bF322 M))
theorem bF244
    (M:ℝ) (hM: 0< M) (x:ℝ):
    bF198 M hM x=(bF5 M x:ℂ):= rfl
theorem bF341 {M:ℝ} (hM: 0< M) (w:ℝ):
    𝓕 (fun x ↦ (bF5 M x:ℂ)) w=
      M • (𝓕 bF26) (M* w):= by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq,Real.fourier_real_eq]
  have hphase (x:ℝ): x/ M*(M* w)= x* w:= by
    field_simp
  calc
    _= ∫ x:ℝ,Real.fourierChar (-(x/ M*(M* w))) •
        bF26 (x/ M):= by
      simp only [hphase,bF85,bF5]
    _= |M| • ∫ x:ℝ,Real.fourierChar (-(x*(M* w))) •
        bF26 x:=
      MeasureTheory.Measure.integral_comp_div
        (fun x:ℝ ↦ Real.fourierChar (-(x*(M* w))) • bF26 x) M
    _= _:= by rw [abs_of_pos hM]
theorem bF184 (f: 𝓢(ℝ,ℂ)) (k:ℕ):
    ∃ C:ℝ,0< C∧ ∀ x:ℝ, ‖f x‖ ≤ C/(1+ |x|)^ k:= by
  let B:ℝ:=2^ k*
    (Finset.Iic (k,0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB: 0≤ B:= by dsimp [B]; positivity
  refine ⟨B+1,by linarith,fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h:= SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜:= ℝ) (m:=(k,0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  change (1+ |x|)^ k* ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.bF1.LargeSieve.bF3
theorem bF210 {M D:ℝ} (hM: 0< M) (hD: 0< D)
    (b:ℝ):
    (∑' z:ℤ,(bF5 M (b+ D* z):ℂ))=
      ∑' h:ℤ,(M/ D) • (𝓕 bF26) ((M/ D)* h)*
        fourier h (b/ D: UnitAddCircle):= by
  have hMD: 0< M/ D:= div_pos hM hD
  have hscale (z:ℤ):
      (b/ D+(z:ℝ))/(M/ D)=(b+ D* z)/ M:= by
    field_simp
  convert (bF198 (M/ D) hMD).tsum_eq_tsum_fourier (b/ D)
      using 1
  · apply tsum_congr
    intro z
    simp only [bF244,bF5,hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v:ℂ ↦ v* fourier h (b/ D: UnitAddCircle))
      (bF341 hMD h).symm
/-- A telescoping majorant that remains bounded when the mesh tends to zero. -/
theorem bF446 {t:ℝ} (ht: 0< t) (n:ℕ):
    t/(1+ t*(n+1))^2≤
      1/(1+ t* n) - 1/(1+ t*(n+1)):= by
  have hA: 0<1+ t*(n:ℝ):= by positivity
  have hB: 0<1+ t*((n:ℝ)+1):= by positivity
  calc
    _≤ t/((1+ t* n)*(1+ t*(n+1))):= by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _= _:= by field_simp; ring

theorem bF197 {t:ℝ} (ht: 0< t) (N:ℕ):
    (∑ n∈ Finset.range N,t/(1+ t*((n:ℝ)+1))^2)≤1:= by
  calc
    _≤ ∑ n∈ Finset.range N,
        (1/(1+ t*(n:ℝ)) - 1/(1+ t*((n:ℝ)+1))):=
      Finset.sum_le_sum (fun n _ ↦ bF446 ht n)
    _=1 - 1/(1+ t*(N:ℝ)):= by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,add_zero,div_one]
        using Finset.sum_range_sub' (fun n:ℕ ↦ 1/(1+ t*(n:ℝ))) N
    _≤1:= sub_le_self _ (by positivity)

theorem bF338 {t:ℝ} (ht: 0< t):
    Summable (fun n:ℕ ↦ t/(1+ t*((n:ℝ)+1))^2):=
  summable_of_sum_range_le (fun _ ↦ by positivity) (bF197 ht)

theorem bF360 {t:ℝ} (ht: 0< t):
    (∑' n:ℕ,t/(1+ t*((n:ℝ)+1))^2)≤1:=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (bF197 ht)

/-- The decay majorant with the main (zero-frequency) term removed. -/
def bF29 (t:ℝ) (h:ℤ):ℝ:=
  if h=0 then 0 else t/(1+ |t* h|)^2

/-- Both halves of the nonzero integer lattice have mass at most one. -/
theorem bF105 {t:ℝ} (ht: 0< t):
    Summable (bF29 t)∧ (∑' h:ℤ,bF29 t h)≤2:= by
  let a:ℕ→ ℝ:= fun n ↦ t/(1+ t*((n:ℝ)+1))^2
  have ha: Summable a:= bF338 ht
  have hbound: (∑' n:ℕ,a n)≤1:= bF360 ht
  have hnat (n:ℕ): bF29 t ((n:ℤ)+1)= a n:= by
    have hn: (n:ℤ)+1≠0:= by omega
    simp [bF29,hn,abs_mul,abs_of_pos ht,
      abs_of_nonneg (by positivity: 0≤(n:ℝ)+1),a]
  have hneg (n:ℕ): bF29 t (-((n:ℤ)+1))= a n:= by
    simpa only [bF29,neg_eq_zero,Int.cast_neg,mul_neg,abs_neg]
      using hnat n
  have hpos: Summable (fun n:ℕ ↦ bF29 t (n:ℤ)):= by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add,Nat.cast_one,hnat] using ha
  have hminus: Summable (fun n:ℕ ↦ bF29 t (-((n:ℤ)+1))):= by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus,tsum_eq_zero_add']
  · simp only [Nat.cast_zero,show bF29 t 0=0 from rfl,
      zero_add,Nat.cast_add,Nat.cast_one,hnat,hneg]
    linarith
  · simpa only [Nat.cast_add,Nat.cast_one,hnat] using ha
private def bF28 (t x:ℝ) (h:ℤ):ℂ:=
  if h=0 then 0 else
    t • (𝓕 bF26) (t* h)* fourier h (x: UnitAddCircle)
theorem bF104:
    ∃ C:ℝ,0< C∧ ∀ t:ℝ,0< t→ ∀ x:ℝ,
      Summable (fun h:ℤ ↦ ‖bF28 t x h‖)∧
        ‖∑' h:ℤ,bF28 t x h‖ ≤ C:= by
  obtain ⟨C,hC,hdecay⟩ :=
    bF184 (𝓕 bF26) 2
  refine ⟨2* C,by positivity,fun t ht x ↦ ?_⟩
  obtain ⟨hmajor,hsum⟩ := bF105 ht
  have hpoint (h:ℤ):
      ‖bF28 t x h‖ ≤ C* bF29 t h:= by
    by_cases hh: h=0
    · simp [bF28,bF29,hh]
    · simp only [bF28,bF29,if_neg hh,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
        fourier_apply,Circle.norm_coe,mul_one]
      calc
        _≤ t*(C/(1+ |t* h|)^2):=
          mul_le_mul_of_nonneg_left (hdecay (t* h)) ht.le
        _= _:= by ring
  have hnorm: Summable (fun h:ℤ ↦ ‖bF28 t x h‖):=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm,(norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _≤ ∑' h:ℤ,C* bF29 t h:=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _= C* ∑' h:ℤ,bF29 t h:= tsum_mul_left
    _≤ C*2:= mul_le_mul_of_nonneg_left hsum hC.le
    _=2* C:= by ring
theorem bF113 {M D:ℝ} (hM: 0< M) (hD: 0< D)
    (b:ℝ):
    (∑' z:ℤ,(bF5 M (b+ D* z):ℂ)) -
        (M/ D) • (𝓕 bF26) 0=
      ∑' h:ℤ,bF28 (M/ D) (b/ D) h:= by
  obtain ⟨C,_,hbound⟩ := bF104
  have hr:=(hbound (M/ D) (div_pos hM hD) (b/ D)).1.of_norm
  let f:ℤ→ ℂ:= fun h ↦
    (M/ D) • (𝓕 bF26) ((M/ D)* h)*
      fourier h (b/ D: UnitAddCircle)
  have hs: Summable (Function.update f 0 0):= by
    apply hr.congr
    intro h
    by_cases hh: h=0 <;>
      simp [f,bF28,hh]
  have heq:= Summable.tsum_eq_add_tsum_ite' (f:= f) 0 hs
  rw [bF210 hM hD]
  change (∑' h:ℤ,f h) - _= _
  rw [heq]
  simp only [f,Int.cast_zero,mul_zero,fourier_zero,mul_one,
    add_sub_cancel_left,bF28]
theorem bF168:
    ∃ C:ℝ,0< C∧ ∀ M D:ℝ,0< M→0< D→ ∀ b:ℝ,
      ‖(∑' z:ℤ,(bF5 M (b+ D* z):ℂ)) -
          (M/ D) • (𝓕 bF26) 0‖ ≤ C:= by
  obtain ⟨C,hC,hbound⟩ := bF104
  refine ⟨C,hC,fun M D hM hD b ↦ ?_⟩
  rw [bF113 hM hD]
  exact (hbound (M/ D) (div_pos hM hD) (b/ D)).2
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
private def bF79 (N: Finset ℕ) (β:ℕ→ ℝ) (a:ℤ) (q m:ℕ):ℝ:=
  ∑ n∈ N,if Int.ModEq q ((m:ℤ)* n) a then β n else 0
private def coprimeMass (N: Finset ℕ) (β:ℕ→ ℝ) (q:ℕ):ℝ:=
  ∑ n∈ N,if n.Coprime q then β n else 0
private def bF125 (M N: Finset ℕ) (α β:ℕ→ ℝ) (a:ℤ) (q:ℕ):ℝ:=
  (∑ m∈ M, ∑ n∈ N,
      if Int.ModEq q ((m:ℤ)* n) a then α m* β n else 0) -
    (∑ m∈ M, ∑ n∈ N,if (m* n).Coprime q then α m* β n else 0)/
      (q.totient:ℝ)
private def bF21 (Q: Finset ℕ) (a:ℤ): Finset ℕ:=
  Q.filter (fun q => Int.gcd a q=1)
private def signedError (M N Q: Finset ℕ) (α β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ q∈ bF21 Q a,c q* bF125 M N α β a q
private def bF112 (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ) (m:ℕ):ℝ:=
  ∑ q∈ bF21 Q a,
    if m.Coprime q then c q* bF79 N β a q m else 0
private def bF165 (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ) (m:ℕ):ℝ:=
  ∑ q∈ bF21 Q a,
    if m.Coprime q then c q* coprimeMass N β q/(q.totient:ℝ) else 0
theorem bF47 {a:ℤ} {q m n:ℕ}
    (ha: Int.gcd a q=1) (h: Int.ModEq q ((m:ℤ)* n) a):
    m.Coprime q∧ n.Coprime q:= by
  have hg: Int.gcd ((m:ℤ)* n) q=1:= by
    rw [← Int.gcd_emod ((m:ℤ)* n) q,h.eq,Int.gcd_emod,ha]
  have hmn: (m* n).Coprime q:= by
    simpa [Int.gcd,Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
theorem bF65
    (N: Finset ℕ) (β:ℕ→ ℝ) {a:ℤ} {q m:ℕ}
    (ha: Int.gcd a q=1) (hm: ¬m.Coprime q):
    bF79 N β a q m=0:= by
  apply Finset.sum_eq_zero
  intro n _
  exact if_neg (fun h => hm (bF47 ha h).1)
theorem bF344 (N: Finset ℕ) (α β:ℕ→ ℝ) (m q:ℕ):
    (∑ n∈ N,if (m* n).Coprime q then α m* β n else 0)=
      if m.Coprime q then α m* coprimeMass N β q else 0:= by
  by_cases hm: m.Coprime q
  · simp only [Nat.coprime_mul_iff_left,Nat.Coprime,hm,true_and,ite_true,
      coprimeMass,Finset.mul_sum,mul_ite,mul_zero]
  · simp [Nat.coprime_mul_iff_left,hm]
theorem bF310
    (M N: Finset ℕ) (α β:ℕ→ ℝ) {a:ℤ} {q:ℕ}
    (ha: Int.gcd a q=1):
    bF125 M N α β a q=
      ∑ m∈ M,α m*(if m.Coprime q then
        bF79 N β a q m - coprimeMass N β q/(q.totient:ℝ)
        else 0):= by
  have hp (m:ℕ):
      (∑ n∈ N,if Int.ModEq q ((m:ℤ)* n) a then α m* β n else 0)=
        α m* bF79 N β a q m:= by
    simp [bF79,Finset.mul_sum,mul_ite]
  simp_rw [bF125,hp,bF344]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm: m.Coprime q
  · simp only [if_pos hm]
    ring
  · simp [hm,bF65 N β ha hm]
theorem bF439
    (M N Q: Finset ℕ) (α β c:ℕ→ ℝ) (a:ℤ):
    signedError M N Q α β c a=
      ∑ m∈ M,α m*(bF112 N Q β c a m - bF165 N Q β c a m):= by
  calc
    _= ∑ q∈ bF21 Q a, ∑ m∈ M,α m*
        (if m.Coprime q then c q*
          (bF79 N β a q m - coprimeMass N β q/(q.totient:ℝ))
          else 0):= by
      apply Finset.sum_congr rfl
      intro q hq
      rw [bF310 M N α β (Finset.mem_filter.mp hq).2,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm: m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm,mul_zero]
    _= _:= by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold bF112 bF165
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hm: m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm,sub_self]
private def dispersionW (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ m∈ S,w m* bF112 N Q β c a m^2
private def dispersionV (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ m∈ S,w m* bF112 N Q β c a m* bF165 N Q β c a m
private def dispersionU (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ m∈ S,w m* bF165 N Q β c a m^2
theorem bF126
    (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):
    (∑ m∈ S,w m*(bF112 N Q β c a m - bF165 N Q β c a m)^2)=
      dispersionW S N Q w β c a - 2* dispersionV S N Q w β c a+
        dispersionU S N Q w β c a:= by
  unfold dispersionW dispersionV dispersionU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring
theorem bF301
    (M N Q: Finset ℕ) (α β c:ℕ→ ℝ) (a:ℤ):
    signedError M N Q α β c a^2≤
      (∑ m∈ M,α m^2)*
        (dispersionW M N Q (fun _ =>1) β c a -
          2* dispersionV M N Q (fun _ =>1) β c a+
          dispersionU M N Q (fun _ =>1) β c a):= by
  rw [bF439, ← bF126]
  simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq M α
    (fun m => bF112 N Q β c a m - bF165 N Q β c a m)
theorem bF192
    (M S N Q: Finset ℕ) (α β c w:ℕ→ ℝ) (a:ℤ)
    (hMS: M⊆ S) (hw: ∀ m∈ S,0≤ w m) (hmajor: ∀ m∈ M,1≤ w m):
    signedError M N Q α β c a^2≤
      (∑ m∈ M,α m^2)*
        (dispersionW S N Q w β c a - 2* dispersionV S N Q w β c a+
          dispersionU S N Q w β c a):= by
  apply (bF301 M N Q α β c a).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← bF126, ← bF126]
  apply (Finset.sum_le_sum (s:= M) (fun m hm =>
    mul_le_mul_of_nonneg_right (hmajor m hm) (sq_nonneg _))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg hMS
    (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
theorem bF427 (n:ℕ):
    (∑ d∈ n.divisors,(ArithmeticFunction.moebius d:ℝ))=
      if n=1 then 1 else 0:= by
  have h:= congrArg (fun f: ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:= ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply,ArithmeticFunction.one_apply] using h
theorem bF295 {q:ℕ} (hq: q≠0) (m:ℕ):
    (if m.Coprime q then (1:ℝ) else 0)=
      ∑ d∈ q.divisors,if d∣ m then (ArithmeticFunction.moebius d:ℝ) else 0:= by
  have hg: m.gcd q≠0:=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd: q.divisors.filter (fun d => d∣ m)=(m.gcd q).divisors:= by
    ext d
    simp [Nat.mem_divisors,hq,hg,Nat.dvd_gcd_iff,and_comm]
  rw [← Finset.sum_filter,hd,bF427]
theorem bF131
    (S: Finset ℕ) (w:ℕ→ ℝ) {q:ℕ} (hq: q≠0):
    (∑ m∈ S,if m.Coprime q then w m else 0)=
      ∑ d∈ q.divisors,(ArithmeticFunction.moebius d:ℝ)*
        ∑ m∈ S,if d∣ m then w m else 0:= by
  calc
    _= ∑ m∈ S,
        (∑ d∈ q.divisors,if d∣ m then (ArithmeticFunction.moebius d:ℝ) else 0)*
          w m:= by
      apply Finset.sum_congr rfl
      intro m _
      rw [← bF295 hq]
      split_ifs <;> simp
    _= _:= by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
private theorem bF309
    (S Q: Finset ℕ) (w:ℕ→ ℝ) (F G:ℕ→ ℕ→ ℝ):
    (∑ m∈ S,w m*(∑ q∈ Q,F q m)*(∑ r∈ Q,G r m))=
      ∑ q∈ Q, ∑ r∈ Q, ∑ m∈ S,w m* F q m* G r m:= by
  simp_rw [mul_assoc,Finset.sum_mul_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem bF352
    (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):
    dispersionU S N Q w β c a=
      ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
        (c q* c r/((q.totient:ℝ)*(r.totient:ℝ)))*
          coprimeMass N β q* coprimeMass N β r*
            ∑ m∈ S,if m.Coprime (q* r) then w m else 0:= by
  unfold dispersionU bF165
  simp_rw [pow_two, ← mul_assoc]
  rw [bF309]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Nat.coprime_mul_iff_right]
  by_cases hq: m.Coprime q <;> by_cases hr: m.Coprime r
  all_goals
    simp only [Nat.Coprime] at hq hr ⊢
    simp [hq,hr,div_eq_mul_inv,mul_inv_rev]
    <;> ring
theorem bF257
    (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):
    dispersionV S N Q w β c a=
      ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
        (c q* c r/(r.totient:ℝ))* coprimeMass N β r*
          ∑ n∈ N,β n* ∑ m∈ S,
            if n.Coprime q∧ m.Coprime r∧ Int.ModEq q ((m:ℤ)* n) a
              then w m else 0:= by
  unfold dispersionV bF112 bF165
  rw [bF309]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  have ha: Int.gcd a q=1:=(Finset.mem_filter.mp hq).2
  calc
    _= ∑ m∈ S, ∑ n∈ N,
        (c q* c r/(r.totient:ℝ))* coprimeMass N β r*
          (β n*(if n.Coprime q∧ m.Coprime r∧
              Int.ModEq q ((m:ℤ)* n) a then w m else 0)):= by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm: m.Coprime q
      · rw [if_pos hm]
        unfold bF79
        simp_rw [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hmn: Int.ModEq q ((m:ℤ)* n) a
        · have hn: n.Coprime q:=(bF47 ha hmn).2
          by_cases hr: m.Coprime r
          · have hc: n.Coprime q∧ m.Coprime r∧
                Int.ModEq q ((m:ℤ)* n) a:=⟨hn,hr,hmn⟩
            simp only [if_pos hmn,if_pos hr,if_pos hc]
            ring
          · have hc: ¬(n.Coprime q∧ m.Coprime r∧
                Int.ModEq q ((m:ℤ)* n) a):= fun h => hr h.2.1
            simp only [if_pos hmn,if_neg hr,if_neg hc,mul_zero]
        · have hc: ¬(n.Coprime q∧ m.Coprime r∧
              Int.ModEq q ((m:ℤ)* n) a):= fun h => hmn h.2.2
          simp only [if_neg hmn,if_neg hc,mul_zero,zero_mul]
      · rw [if_neg hm,mul_zero,zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro n _
        have hc: ¬(n.Coprime q∧ m.Coprime r∧
            Int.ModEq q ((m:ℤ)* n) a):=
          fun h => hm (bF47 ha h.2.2).1
        simp only [if_neg hc,mul_zero]
    _= _:= by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum,Finset.mul_sum]
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
private def bF351 (H q:ℕ):ℝ:=
  ∑ m∈ Ioc 0 H,if m.Coprime q then 1 else 0
theorem bF294 (H:ℕ) {q:ℕ} (hq: q≠0):
    bF351 H q=
      ∑ d∈ q.divisors,(ArithmeticFunction.moebius d:ℝ)*(H/ d:ℕ):= by
  rw [bF351,bF131 (Ioc 0 H) (fun _ =>1) hq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]
theorem bF417 (q:ℕ):
    bF351 q q=(q.totient:ℝ):= by
  have hI: Ioc 0 q= Ico 1 (1+ q):= by
    ext m
    simp only [Finset.mem_Ioc,Finset.mem_Ico]
    omega
  unfold bF351
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter,hI]
  simp [Nat.filter_coprime_Ico_eq_totient]
theorem bF423 {q:ℕ} (hq: q≠0):
    (∑ d∈ q.divisors,(ArithmeticFunction.moebius d:ℝ)/(d:ℝ))=
      (q.totient:ℝ)/(q:ℝ):= by
  rw [← bF417,bF294 q hq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hqR: (q:ℝ)≠0:= Nat.cast_ne_zero.mpr hq
  field_simp
private def bF56 (N: Finset ℕ) (β c:ℕ→ ℝ) (q r:ℕ):ℝ:=
  (c q* c r/((q.totient:ℝ)*(r.totient:ℝ)))*
    coprimeMass N β q* coprimeMass N β r
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.bF1.LargeSieve.bF3
private def bF13 (M:ℝ): Finset ℕ:=
  Finset.Icc 0 (Nat.ceil (3* M))
theorem bF103 {M x:ℝ} (hM: 0< M)
    (hx: bF5 M x≠0): x∈ Set.Icc (M/2) (3* M):=
  bF120 hM (subset_closure hx)
theorem bF77 {M:ℝ} (hM: 0< M) (m:ℕ)
    (hm: bF5 M m≠0): m∈ bF13 M:= by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h:=(bF103 hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3* M))

/-- The actual finite natural arithmetic progression equals the complete affine
integer lattice, even for negative representatives of the residue class. -/
theorem bF68
    {M:ℝ} (hM: 0< M) (S: Finset ℕ)
    (hS: ∀ m:ℕ,bF5 M m≠0→ m∈ S)
    {q:ℕ} (hq: 0< q) (a:ℤ):
    (∑ m∈ S,if Int.ModEq q (m:ℤ) a
      then (bF5 M m:ℂ) else 0)=
        ∑' z:ℤ,(bF5 M ((a:ℝ)+ q* z):ℂ):= by
  classical
  let f:ℕ→ ℂ:= fun m ↦
    if Int.ModEq q (m:ℤ) a then (bF5 M m:ℂ) else 0
  let g:ℤ→ ℂ:= fun z ↦ (bF5 M ((a:ℝ)+ q* z):ℂ)
  have hnonneg (z: Function.support g): 0≤ a+(q:ℤ)* z.val:= by
    have hz: bF5 M ((a:ℝ)+ q* z.val)≠0:= by
      simpa only [g,Function.mem_support,ne_eq,Complex.ofReal_eq_zero] using z.property
    have hp:=(bF103 hM hz).1
    have hp': (0:ℝ)≤ a+(q:ℝ)* z.val:= by linarith
    exact_mod_cast hp'
  let i: Function.support g→ ℕ:= fun z ↦ (a+(q:ℤ)* z.val).toNat
  have hcast (z: Function.support g): (i z:ℤ)= a+(q:ℤ)* z.val:=
    Int.toNat_of_nonneg (hnonneg z)
  have hi: Function.Injective i:= by
    intro z z' h
    have he:= congrArg (fun n:ℕ ↦ (n:ℤ)) h
    rw [hcast,hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf: Function.support f⊆ Set.range i:= by
    intro m hm
    have hm': Int.ModEq q (m:ℤ) a∧ bF5 M m≠0:= by
      simpa only [f,Function.mem_support,ne_eq,ite_eq_right_iff,
        Complex.ofReal_eq_zero,Classical.not_imp] using hm
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he: a+(q:ℤ)* z= m:= by linarith
    have heR: (a:ℝ)+(q:ℝ)* z= m:= by exact_mod_cast he
    have hg: z∈ Function.support g:= by
      simpa only [Function.mem_support,g,heR,ne_eq,Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z,hg⟩, ?_⟩
    simp only [i,he,Int.toNat_natCast]
  have hfg (z: Function.support g): f (i z)= g z:= by
    have hc: Int.ModEq q (i z:ℤ) a:= by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val,by ring⟩
    have hr: (i z:ℝ)=(a:ℝ)+(q:ℝ)* z.val:= by
      exact_mod_cast hcast z
    simp only [f,hc,if_pos,hr,g]
  calc
    _= ∑' m:ℕ,f m:= by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw: bF5 M m=0:= by
        by_contra hw
        exact hm (hS m hw)
      simp [f,hw]
    _= _:= tsum_eq_tsum_of_ne_zero_bij i hi hf hfg

theorem bF183
    {M:ℝ} (hM: 0< M) {q:ℕ} (hq: 0< q) (a:ℤ):
    (∑ m∈ bF13 M,if Int.ModEq q (m:ℤ) a
      then (bF5 M m:ℂ) else 0)=
        ∑' z:ℤ,(bF5 M ((a:ℝ)+ q* z):ℂ):=
  bF68 hM _
    (bF77 hM) hq a
private def bF4:ℝ:=((𝓕 bF26) 0).re
theorem bF63:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ q:ℕ,0< q→ ∀ a:ℤ,
      |(∑ m∈ S,if Int.ModEq q (m:ℤ) a then bF5 M m else 0) -
          (M/ q)* bF4| ≤ C:= by
  classical
  obtain ⟨C,hC,hbound⟩ := bF168
  refine ⟨C,hC,fun M hM S hS q hq a ↦ ?_⟩
  have h:= hbound M q hM (by exact_mod_cast hq) a
  rw [← bF68 hM S hS hq a] at h
  apply (Complex.abs_re_le_norm _).trans h |>.trans_eq'
  congr 1
  simp only [Complex.sub_re,Complex.re_sum,apply_ite,Complex.ofReal_re,
    Complex.zero_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,bF4]
theorem bF119:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ d:ℕ,0< d→
      |(∑ m∈ S,if d∣ m then bF5 M m else 0) -
          (M/ d)* bF4| ≤ C:= by
  obtain ⟨C,hC,hbound⟩ := bF63
  refine ⟨C,hC,fun M hM S hS d hd ↦ ?_⟩
  simpa only [Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast]
    using hbound M hM S hS d hd 0
theorem bF129:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ q:ℕ,q≠0→
      |(∑ m∈ S,if m.Coprime q then bF5 M m else 0) -
          (M* bF4)*(q.totient:ℝ)/ q| ≤ C* q.divisors.card:= by
  obtain ⟨C,hC,hbound⟩ := bF119
  refine ⟨C,hC,fun M hM S hS q hq ↦ ?_⟩
  calc
    _= |∑ d∈ q.divisors,(ArithmeticFunction.moebius d:ℝ)*
        ((∑ m∈ S,if d∣ m then bF5 M m else 0) -
          (M/ d)* bF4)| := by
      rw [bF131 S _ hq,mul_div_assoc, ← bF423 hq,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _≤ ∑ d∈ q.divisors, |(ArithmeticFunction.moebius d:ℝ)*
        ((∑ m∈ S,if d∣ m then bF5 M m else 0) -
          (M/ d)* bF4)| := Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ _d∈ q.divisors,C:= by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu: |(ArithmeticFunction.moebius d:ℝ)| ≤1:= by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:= d))
      simpa using mul_le_mul hmu (hbound M hM S hS d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num: (0:ℝ)≤1)
    _= _:= by simp [mul_comm]
theorem bF150 {q d n:ℕ}
    (hd: d.Coprime q) (hn: n.Coprime q) (a:ℤ):
    ∃ b:ℤ, ∀ m:ℕ,
      (d∣ m∧ Int.ModEq q ((m:ℤ)* n) a)↔ Int.ModEq (q* d:ℕ) (m:ℤ) b:= by
  obtain ⟨y,hy⟩ := Int.mod_coprime (Nat.coprime_mul_iff_left.mpr ⟨hd,hn⟩)
  obtain ⟨v,hv⟩ := Int.mod_coprime hn
  let b:ℤ:= d* y* a
  have hb: Int.ModEq q (b* n) a:= by
    simpa only [b,Nat.cast_mul,one_mul,mul_one,mul_assoc,mul_comm,mul_left_comm]
      using hy.mul_right a
  have hb0: Int.ModEq d b 0:= Int.modEq_zero_iff_dvd.mpr ⟨y* a,by dsimp [b]; ring⟩
  refine ⟨b,fun m ↦ ?_⟩
  have hc: Int.ModEq q ((m:ℤ)* n) a↔ Int.ModEq q (m:ℤ) b:= by
    constructor
    · intro h
      have h':=(h.trans hb.symm).mul_right v
      have hm': Int.ModEq q ((m:ℤ)* n* v) m:= by
        simpa only [mul_assoc,mul_one] using hv.mul_left (m:ℤ)
      have hb': Int.ModEq q (b* n* v) b:= by
        simpa only [mul_assoc,mul_one] using hv.mul_left b
      exact hm'.symm.trans (h'.trans hb')
    · intro h
      exact (h.mul_right n).trans hb
  have hd': d∣ m↔ Int.ModEq d (m:ℤ) b:= by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hb0.symm,fun h ↦ h.trans hb0⟩
  rw [hc,hd',and_comm]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hd.symm)
theorem bF83:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ q d n:ℕ,0< q→0< d→ d.Coprime q→ n.Coprime q→ ∀ a:ℤ,
      |(∑ m∈ S,
          if d∣ m∧ Int.ModEq q ((m:ℤ)* n) a then bF5 M m else 0) -
        (M* bF4/ q)/ d| ≤ C:= by
  obtain ⟨C,hC,hbound⟩ := bF63
  refine ⟨C,hC,fun M hM S hS q d n hq hd hdq hn a ↦ ?_⟩
  obtain ⟨b,hb⟩ := bF150 hdq hn a
  have h:= hbound M hM S hS (q* d) (Nat.mul_pos hq hd) b
  simp_rw [← hb] at h
  have he: (M* bF4/ q)/ d= M/(q* d:ℕ)* bF4:= by
    push_cast
    ring
  rw [he]
  exact h
theorem bF130
    (S: Finset ℕ) (w:ℕ→ ℝ) {q r n:ℕ} (hr: r≠0)
    {a:ℤ} (ha: Int.gcd a q=1):
    (∑ m∈ S,if m.Coprime r∧ Int.ModEq q ((m:ℤ)* n) a then w m else 0)=
      ∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),(ArithmeticFunction.moebius d:ℝ)*
        ∑ m∈ S,if d∣ m∧ Int.ModEq q ((m:ℤ)* n) a then w m else 0:= by
  classical
  calc
    _= ∑ d∈ r.divisors,(ArithmeticFunction.moebius d:ℝ)*
        ∑ m∈ S,if d∣ m∧ Int.ModEq q ((m:ℤ)* n) a then w m else 0:= by
      simp only [ite_and]
      exact bF131 S
        (fun m ↦ if Int.ModEq q ((m:ℤ)* n) a then w m else 0) hr
    _= _:= by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdq: d.Coprime q
      · simp only [if_pos hdq]
      · rw [if_neg hdq]
        have hz: (∑ m∈ S,
            if d∣ m∧ Int.ModEq q ((m:ℤ)* n) a then w m else 0)=0:= by
          apply Finset.sum_eq_zero
          intro m _
          apply if_neg
          intro hm
          exact hdq (Nat.Coprime.of_dvd_left hm.1 (bF47 ha hm.2).1)
        rw [hz,mul_zero]
theorem bF82:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ q r n:ℕ,0< q→ r≠0→ n.Coprime q→ ∀ a:ℤ,Int.gcd a q=1→
      |(∑ m∈ S,if m.Coprime r∧ Int.ModEq q ((m:ℤ)* n) a
          then bF5 M m else 0) -
        (M* bF4/ q)*
          ∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d:ℝ)/ d| ≤ C* r.divisors.card:= by
  classical
  obtain ⟨C,hC,hbound⟩ := bF83
  refine ⟨C,hC,fun M hM S hS q r n hq hr hn a ha ↦ ?_⟩
  calc
    _= |∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d:ℝ)*
          ((∑ m∈ S,if d∣ m∧ Int.ModEq q ((m:ℤ)* n) a
            then bF5 M m else 0) - (M* bF4/ q)/ d)| := by
      rw [bF130 S _ hr ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _≤ ∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
        |(ArithmeticFunction.moebius d:ℝ)*
          ((∑ m∈ S,if d∣ m∧ Int.ModEq q ((m:ℤ)* n) a
            then bF5 M m else 0) - (M* bF4/ q)/ d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ _d∈ r.divisors.filter (fun d ↦ d.Coprime q),C:= by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr,hdq⟩ := Finset.mem_filter.mp hd
      rw [abs_mul]
      have hmu: |(ArithmeticFunction.moebius d:ℝ)| ≤1:= by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:= d))
      simpa using mul_le_mul hmu
        (hbound M hM S hS q d n hq (Nat.pos_of_mem_divisors hdr) hdq hn a)
        (abs_nonneg _) (by norm_num: (0:ℝ)≤1)
    _= C*(r.divisors.filter (fun d ↦ d.Coprime q)).card:= by simp [mul_comm]
    _≤ _:= mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le r.divisors (fun d ↦ d.Coprime q)) hC.le
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
namespace MathlibNt.SieveTheory.bF115.bF345
open Finset
open scoped BigOperators
private noncomputable def harmonicSum (T:ℕ):ℝ:=
  ∑ n∈ Icc 1 T,(n:ℝ)⁻¹
theorem bF335 (T:ℕ):
    harmonicSum T≤1+ Real.log T:= by
  simpa only [harmonicSum,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log T
end MathlibNt.SieveTheory.bF115.bF345
end

section
noncomputable section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
theorem bF171 {q n:ℕ} (hn: n.Coprime q)
    {a b m:ℤ} (hb: Int.ModEq q (b* n) a):
    Int.ModEq q (m* n) a↔ Int.ModEq q m b:= by
  obtain ⟨v,hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm': Int.ModEq q (m* n* v) m:= by
      simpa only [mul_assoc,mul_one] using hv.mul_left m
    have hb': Int.ModEq q (b* n* v) b:= by
      simpa only [mul_assoc,mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem bF265 {q r n₁ n₂:ℕ} (hq: 0< q)
    {a m:ℤ} (ha: Int.gcd a q=1)
    (h₁: Int.ModEq q (m* n₁) a) (h₂: Int.ModEq r (m* n₂) a):
    Nat.ModEq (q.gcd r) n₁ n₂:= by
  have hdq: (q.gcd r:ℤ)∣ q:= by exact_mod_cast Nat.gcd_dvd_left q r
  have hdr: (q.gcd r:ℤ)∣ r:= by exact_mod_cast Nat.gcd_dvd_right q r
  have hag: Int.gcd a (q.gcd r)=1:=
    Nat.dvd_one.mp (ha ▸ Int.gcd_dvd_gcd_of_dvd_right a hdq)
  have hcross: Int.ModEq (q.gcd r) (a* n₁) (a* n₂):= by
    have hleft:=(h₂.of_dvd hdr).mul_right (n₁:ℤ)
    have hright:=(h₁.of_dvd hdq).mul_right (n₂:ℤ)
    exact hleft.symm.trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using hright)
  have hgpos: (0:ℤ)< q.gcd r:= by
    exact_mod_cast Nat.gcd_pos_of_pos_left r hq
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.gcd_comm (q.gcd r:ℤ) a,hag,Nat.cast_one,Int.ediv_one]
    using hcross.cancel_left_div_gcd hgpos
theorem bF194 {q r n₁ n₂:ℕ}
    (h₁: n₁.Coprime q) (h₂: n₂.Coprime r)
    (hc: Nat.ModEq (q.gcd r) n₁ n₂) (a:ℤ):
    ∃ b:ℤ,Int.ModEq q (b* n₁) a∧ Int.ModEq r (b* n₂) a∧
      ∀ m:ℤ,(Int.ModEq q (m* n₁) a∧ Int.ModEq r (m* n₂) a)↔
        Int.ModEq (q.lcm r) m b:= by
  let t:= Nat.chineseRemainder' hc
  have htq: t.val.Coprime q:= by
    change t.val.gcd q=1
    rw [t.property.1.gcd_eq,h₁.gcd_eq_one]
  have htr: t.val.Coprime r:= by
    change t.val.gcd r=1
    rw [t.property.2.gcd_eq,h₂.gcd_eq_one]
  obtain ⟨v,hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b:ℤ:= a* v
  have hb: Int.ModEq (q.lcm r) (b* t.val) a:= by
    simpa only [b,mul_assoc,mul_comm,mul_left_comm,mul_one,one_mul]
      using hv.mul_left a
  have hbq: Int.ModEq q (b* n₁) a:=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr: Int.ModEq r (b* n₂) a:=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b,hbq,hbr,fun m ↦ ?_⟩
  rw [bF171 h₁ hbq,bF171 h₂ hbr]
  simpa only [Int.lcm,Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a:= m) (b:= b) (m:= q) (n:= r))
private def bF45 (S: Finset ℕ) (w:ℕ→ ℝ) (a:ℤ)
    (q r n₁ n₂:ℕ):ℝ:=
  ∑ m∈ S,if Int.ModEq q ((m:ℤ)* n₁) a∧
    Int.ModEq r ((m:ℤ)* n₂) a then w m else 0

theorem bF121
    (S: Finset ℕ) (w:ℕ→ ℝ) {q r n₁ n₂:ℕ} (hq: 0< q)
    {a:ℤ} (ha: Int.gcd a q=1) (hc: ¬Nat.ModEq (q.gcd r) n₁ n₂):
    bF45 S w a q r n₁ n₂=0:= by
  apply Finset.sum_eq_zero
  intro m _
  exact if_neg fun h ↦ hc (bF265 hq ha h.1 h.2)

private theorem bF266 (N Q: Finset ℕ)
    (β c:ℕ→ ℝ) (a:ℤ) (m:ℕ):
    bF112 N Q β c a m=
      ∑ q∈ bF21 Q a,c q* bF79 N β a q m:= by
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hm: m.Coprime q
  · simp only [if_pos hm]
  · rw [if_neg hm,bF65 N β
      (Finset.mem_filter.mp hq).2 hm,mul_zero]

/-- Literal expansion of the actual signed dispersion W, before gcd pruning
or frequency truncation. Both necessary multiplier coprimalities are retained. -/
theorem bF177
    (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ):
    dispersionW S N Q w β c a=
      ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
        ∑ n₁∈ N, ∑ n₂∈ N,
          if n₁.Coprime q∧ n₂.Coprime r then
            (c q* c r* β n₁* β n₂)* bF45 S w a q r n₁ n₂
          else 0:= by
  unfold dispersionW
  simp_rw [bF266,pow_two,Finset.sum_mul_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [bF79,mul_assoc,Finset.mul_sum,Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hn: n₁.Coprime q∧ n₂.Coprime r
  · rw [if_pos hn]
    unfold bF45
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
    ring
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro m _
    have hc: ¬(Int.ModEq q ((m:ℤ)* n₁) a∧
        Int.ModEq r ((m:ℤ)* n₂) a):= fun h ↦ hn
      ⟨(bF47 (Finset.mem_filter.mp hq).2 h.1).2,
        (bF47 (Finset.mem_filter.mp hr).2 h.2).2⟩
    split_ifs <;> simp_all
private def WCompatible (q r n₁ n₂:ℕ): Prop:=
  n₁.Coprime q∧ n₂.Coprime r∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂:ℕ): Decidable (WCompatible q r n₁ n₂):=
  inferInstanceAs (Decidable (n₁.Coprime q∧ n₂.Coprime r∧ Nat.ModEq (q.gcd r) n₁ n₂))
private def bF102 (q r n₁ n₂:ℕ) (a:ℤ):ℤ:=
  if h: WCompatible q r n₁ n₂ then
    Classical.choose (bF194 h.1 h.2.1 h.2.2 a)
  else 0
theorem bF398 {q r n₁ n₂:ℕ} (a:ℤ)
    (hc: WCompatible q r n₁ n₂):
    Int.ModEq q (bF102 q r n₁ n₂ a* n₁) a∧
      Int.ModEq r (bF102 q r n₁ n₂ a* n₂) a∧
      ∀ m:ℤ,(Int.ModEq q (m* n₁) a∧ Int.ModEq r (m* n₂) a)↔
        Int.ModEq (q.lcm r) m (bF102 q r n₁ n₂ a):= by
  simpa only [bF102,dif_pos hc] using
    Classical.choose_spec (bF194 hc.1 hc.2.1 hc.2.2 a)
theorem bF142
    (S: Finset ℕ) (w:ℕ→ ℝ) (a:ℤ) {q r n₁ n₂:ℕ}
    (hc: WCompatible q r n₁ n₂):
    bF45 S w a q r n₁ n₂=
      ∑ m∈ S,if Int.ModEq (q.lcm r) (m:ℤ) (bF102 q r n₁ n₂ a)
        then w m else 0:= by
  unfold bF45
  simp_rw [(bF398 a hc).2.2]
theorem bF276
    (S N Q: Finset ℕ) (w β c:ℕ→ ℝ) (a:ℤ)
    (hQ: ∀ q∈ Q,q≠0):
    dispersionW S N Q w β c a=
      ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
        ∑ n₁∈ N, ∑ n₂∈ N,
          if WCompatible q r n₁ n₂ then
            (c q* c r* β n₁* β n₂)* bF45 S w a q r n₁ n₂
          else 0:= by
  classical
  rw [bF177]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc: Nat.ModEq (q.gcd r) n₁ n₂
  · simp only [WCompatible,hc,and_true]
  · rw [bF121 S w
      (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
      (Finset.mem_filter.mp hq).2 hc]
    simp [WCompatible,hc]
theorem bF114
    {M:ℝ} (hM: 0< M) {q:ℕ} (hq: 0< q) (b:ℤ):
    (∑ m∈ bF13 M,
      if Int.ModEq q (m:ℤ) b then bF5 M m else 0)=
        (M/ q)* bF4+
          (∑' h:ℤ,bF28 (M/ q) ((b:ℝ)/ q) h).re:= by
  have he:= congrArg Complex.re
    (bF113 (D:=(q:ℝ)) hM
      (by exact_mod_cast hq) (b:ℝ))
  rw [← bF183 hM hq b] at he
  simp only [Complex.sub_re,Complex.re_sum,apply_ite,Complex.ofReal_re,
    Complex.zero_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
private def bF59 (M:ℝ) (a:ℤ) (q r n₁ n₂:ℕ) (h:ℤ):ℂ:=
  bF28 (M/(q.lcm r))
    ((bF102 q r n₁ n₂ a:ℝ)/(q.lcm r)) h
theorem bF71
    {M:ℝ} (hM: 0< M) (a:ℤ) {q r n₁ n₂:ℕ}
    (hq: q≠0) (hr: r≠0) (hc: WCompatible q r n₁ n₂):
    bF45 (bF13 M)
        (fun m ↦ bF5 M m) a q r n₁ n₂=
      (M/(q.lcm r))* bF4+
        (∑' h:ℤ,bF59 M a q r n₁ n₂ h).re:= by
  rw [bF142 _ _ a hc]
  exact bF114 hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
private def smoothWMain (M:ℝ) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  (M* bF4)*
    ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
      (c q* c r/(q.lcm r:ℝ))*
        ∑ n₁∈ N, ∑ n₂∈ N,
          if WCompatible q r n₁ n₂ then β n₁* β n₂ else 0
private def bF109 (M:ℝ) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
    ∑ n₁∈ N, ∑ n₂∈ N,
      if WCompatible q r n₁ n₂ then
        (c q* c r* β n₁* β n₂)*(∑' h:ℤ,bF59 M a q r n₁ n₂ h).re
      else 0
theorem bF159
    (M:ℝ) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):
    smoothWMain M N Q β c a=
      ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
        ∑ n₁∈ N, ∑ n₂∈ N,
          if WCompatible q r n₁ n₂ then
            (c q* c r* β n₁* β n₂)*((M/(q.lcm r))* bF4)
          else 0:= by
  classical
  unfold smoothWMain
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  split_ifs <;> ring
theorem bF146
    {M:ℝ} (hM: 0< M) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ)
    (hQ: ∀ q∈ Q,q≠0):
    dispersionW (bF13 M) N Q
        (fun m ↦ bF5 M m) β c a=
      smoothWMain M N Q β c a+ bF109 M N Q β c a:= by
  classical
  rw [bF276 _ _ _ _ _ _ _ hQ,
    bF159]
  unfold bF109
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc: WCompatible q r n₁ n₂
  · simp only [if_pos hc]
    rw [bF71 hM a
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1) hc]
    ring
  · simp only [if_neg hc,add_zero]
end MathlibNt.bF1.LargeSieve.bF3
end
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
private theorem bF289 (n:ℕ):
    (n.totient:ℝ)= n* ∏ p∈ n.primeFactors,(1 - (p:ℝ)⁻¹):= by
  have h:= congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_natCast,map_mul,map_sub,map_one,map_inv₀,map_prod] using h
theorem bF252 (q:ℕ) {r:ℕ} (hr: r≠0):
    (∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d:ℝ)/ d)=
        ∏ p∈ r.primeFactors.filter (fun p ↦ p.Coprime q),(1 - (p:ℝ)⁻¹):= by
  let t:= r.primeFactors.filter (fun p ↦ p.Coprime q)
  let k:= ∏ p∈ t,p
  have ht: ∀ p∈ t,p.Prime:= fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hk: k≠0:= Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hkr: k∣ r:=
    (Finset.prod_dvd_prod_of_subset t r.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r)
  have hkq: k.Coprime q:=
    Nat.Coprime.prod_left fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub: k.divisors⊆ r.divisors.filter (fun d ↦ d.Coprime q):= by
    intro d hd
    have hdk:= Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdk.trans hkr,hr⟩,hkq.of_dvd_left hdk⟩
  have hsum:
      (∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d:ℝ)/ d)=
      ∑ d∈ k.divisors,(ArithmeticFunction.moebius d:ℝ)/ d:= by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdk
    have hsf: ¬Squarefree d:= by
      intro hsf
      apply hdk
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hk⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpd:= Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            hpd.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1),hr⟩,
          (Finset.mem_filter.mp hd).2.of_dvd_left hpd⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum,bF423 hk,bF289,Nat.primeFactors_prod ht]
  have hkR: (k:ℝ)≠0:= Nat.cast_ne_zero.mpr hk
  exact mul_div_cancel_left₀ _ hkR
theorem bF340 {q r:ℕ} (hq: q≠0) (hr: r≠0):
    (∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d:ℝ)/ d)/ q=
        ((q* r).totient:ℝ)/((q.totient:ℝ)*(q* r:ℕ)):= by
  have hfilter: r.primeFactors.filter (fun p ↦ p.Coprime q)=
      r.primeFactors \ q.primeFactors:= by
    ext p
    by_cases hp: p∈ r.primeFactors
    · simp only [Finset.mem_filter,Finset.mem_sdiff,hp,true_and,
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd,
        Nat.mem_primeFactors_of_ne_zero hq,Nat.prime_of_mem_primeFactors hp]
    · simp [hp]
  have hprod:
      (∏ p∈ q.primeFactors,(1 - (p:ℝ)⁻¹))*
          (∏ p∈ r.primeFactors \ q.primeFactors,(1 - (p:ℝ)⁻¹))=
        ∏ p∈(q* r).primeFactors,(1 - (p:ℝ)⁻¹):= by
    rw [Nat.primeFactors_mul hq hr, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd ↦ (Finset.mem_sdiff.mp hpd).2 hp),
      Finset.union_sdiff_self_eq_union]
  have hqR: (q:ℝ)≠0:= Nat.cast_ne_zero.mpr hq
  have hqrR: ((q* r:ℕ):ℝ)≠0:= Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hphi: (q.totient:ℝ)≠0:=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  rw [bF252 q hr,hfilter]
  apply (div_eq_div_iff hqR (mul_ne_zero hphi hqrR)).mpr
  rw [bF289 q,bF289 (q* r)]
  calc
    _=((q:ℝ)*(q* r:ℕ))*
        ((∏ p∈ q.primeFactors,(1 - (p:ℝ)⁻¹))*
          ∏ p∈ r.primeFactors \ q.primeFactors,(1 - (p:ℝ)⁻¹)):= by ring
    _= _:= by rw [hprod]; ring
private def smoothUMain (M:ℝ) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
    bF56 N β c q r*
      ((M* bF4)*((q* r).totient:ℝ)/(q* r:ℕ))
private def bF61 (N: Finset ℕ) (β c:ℕ→ ℝ) (q r:ℕ):ℝ:=
  (c q* c r/(r.totient:ℝ))* coprimeMass N β r
private def bF468 (M:ℝ) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
    bF61 N β c q r*
      (coprimeMass N β q*((M* bF4/ q)*
        ∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
          (ArithmeticFunction.moebius d:ℝ)/ d))
theorem bF268
    (M:ℝ) (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ)
    (hQ: ∀ q∈ Q,q≠0):
    bF468 M N Q β c a= smoothUMain M N Q β c a:= by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have hd:
      (M* bF4/ q)*
          (∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d:ℝ)/ d)=
        (M* bF4)*
          (((q* r).totient:ℝ)/((q.totient:ℝ)*(q* r:ℕ))):= by
    rw [div_mul_eq_mul_div,mul_div_assoc,bF340
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1)]
  rw [hd]
  simp only [bF61,bF56,div_eq_mul_inv,mul_inv_rev]
  ring
private def bF49 (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
    |bF56 N β c q r| *((q* r).divisors.card:ℝ)
private def bF50 (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
    |bF61 N β c q r| *
      coprimeMass N (fun n ↦ |β n|) q*(r.divisors.card:ℝ)
theorem bF325
    (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):
    0≤ bF49 N Q β c a:= by
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
theorem bF326
    (N Q: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):
    0≤ bF50 N Q β c a:= by
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
theorem bF239:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ N Q: Finset ℕ, ∀ β c:ℕ→ ℝ, ∀ a:ℤ,
      (∀ q∈ Q,q≠0)→
      |dispersionU S N Q (fun m ↦ bF5 M m) β c a -
          smoothUMain M N Q β c a| ≤ C* bF49 N Q β c a:= by
  obtain ⟨C,hC,hbound⟩ := bF129
  refine ⟨C,hC,fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [bF352]
  change |(∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
      bF56 N β c q r*
        ∑ m∈ S,if m.Coprime (q* r) then bF5 M m else 0) -
    (∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
      bF56 N β c q r*
        ((M* bF4)*((q* r).totient:ℝ)/(q* r:ℕ)))| ≤ _
  conv_rhs => simp only [bF49,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub,abs_mul]
  calc
    _≤ |bF56 N β c q r| *(C*((q* r).divisors.card:ℝ)):=
      mul_le_mul_of_nonneg_left
        (hbound M hM S hS (q* r)
          (mul_ne_zero (hQ q (Finset.mem_filter.mp hq).1)
            (hQ r (Finset.mem_filter.mp hr).1))) (abs_nonneg _)
    _= _:= by ring
theorem bF240:
    ∃ C:ℝ,0< C∧ ∀ M:ℝ,0< M→ ∀ S: Finset ℕ,
      (∀ m:ℕ,bF5 M m≠0→ m∈ S)→
      ∀ N Q: Finset ℕ, ∀ β c:ℕ→ ℝ, ∀ a:ℤ,
      (∀ q∈ Q,q≠0)→
      |dispersionV S N Q (fun m ↦ bF5 M m) β c a -
          smoothUMain M N Q β c a| ≤ C* bF50 N Q β c a:= by
  obtain ⟨C,hC,hbound⟩ := bF82
  refine ⟨C,hC,fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [bF257, ← bF268 M N Q β c a hQ]
  change |(∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
      bF61 N β c q r*
        ∑ n∈ N,β n* ∑ m∈ S,
          if n.Coprime q∧ m.Coprime r∧ Int.ModEq q ((m:ℤ)* n) a
            then bF5 M m else 0) -
    (∑ q∈ bF21 Q a, ∑ r∈ bF21 Q a,
      bF61 N β c q r*
        (coprimeMass N β q*((M* bF4/ q)*
          ∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d:ℝ)/ d)))| ≤ _
  conv_rhs => simp only [bF50,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub,abs_mul]
  let z:=(M* bF4/ q)*
    ∑ d∈ r.divisors.filter (fun d ↦ d.Coprime q),(ArithmeticFunction.moebius d:ℝ)/ d
  have hinner:
      |(∑ n∈ N,β n* ∑ m∈ S,
          if n.Coprime q∧ m.Coprime r∧ Int.ModEq q ((m:ℤ)* n) a
            then bF5 M m else 0) - coprimeMass N β q* z| ≤
        C* coprimeMass N (fun n ↦ |β n|) q*(r.divisors.card:ℝ):= by
    unfold coprimeMass
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _≤ ∑ n∈ N, |β n*
          (∑ m∈ S,if n.Coprime q∧ m.Coprime r∧ Int.ModEq q ((m:ℤ)* n) a
            then bF5 M m else 0) - (if n.Coprime q then β n else 0)* z| :=
        Finset.abs_sum_le_sum_abs _ _
      _≤ ∑ n∈ N,C*(if n.Coprime q then |β n| else 0)*(r.divisors.card:ℝ):= by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn: n.Coprime q
        · simp only [Nat.Coprime] at hn ⊢
          simp only [hn,true_and,if_true]
          rw [← mul_sub,abs_mul]
          calc
            _≤ |β n| *(C*(r.divisors.card:ℝ)):=
              mul_le_mul_of_nonneg_left
                (hbound M hM S hS q r n
                  (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
                  (hQ r (Finset.mem_filter.mp hr).1) hn a (Finset.mem_filter.mp hq).2)
                (abs_nonneg _)
            _= _:= by ring
        · simp only [Nat.Coprime] at hn ⊢
          simp [hn]
      _= _:= by rw [Finset.mul_sum,Finset.sum_mul]
  calc
    _≤ |bF61 N β c q r| *
        (C* coprimeMass N (fun n ↦ |β n|) q*(r.divisors.card:ℝ)):=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _= _:= by ring
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
namespace MathlibNt.bF1.LargeSieve.bF3
open Finset
noncomputable section
def bF15 (δ:ℕ): Finset ℕ:=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)

theorem bF138 (δ:ℕ):
    (bF15 δ).card= δ.totient:= by
  simp only [bF15,Nat.totient_eq_card_coprime,Nat.coprime_comm]

/-- The original coprime sieve is retained, even when the progression modulus
is only a divisor of the sieving modulus. -/
def bF18 (N: Finset ℕ) (β:ℕ→ ℝ) (q δ b:ℕ):ℝ:=
  ∑ n∈ N,if n.Coprime q∧ Nat.ModEq δ n b then β n else 0

private theorem bF55 {δ n:ℕ}
    (hδ: 0< δ) (hn: n.Coprime δ) (z:ℝ):
    (∑ b∈ bF15 δ,if Nat.ModEq δ n b then z else 0)= z:= by
  have hm: n % δ∈ bF15 δ:= by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ=1
    rw [(Nat.mod_modEq n δ).gcd_eq,hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb':= Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he': n % δ= b:= by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim

/-- Partition of the actual signed coprime mass over reduced classes.
This applies to either modulus in a pair since their gcd divides both. -/
theorem bF60 (N: Finset ℕ) (β:ℕ→ ℝ)
    {q δ:ℕ} (hδ: 0< δ) (hdq: δ∣ q):
    (∑ b∈ bF15 δ,bF18 N β q δ b)=
      coprimeMass N β q:= by
  unfold bF18 coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn: n.Coprime q
  · have hn':= hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn,true_and,if_true]
    exact bF55 hδ (hn'.of_dvd_right hdq) _
  · simp [hn]

private theorem bF228 {q r n₁ n₂:ℕ}
    (hq: 0< q) (z₁ z₂:ℝ):
    (∑ b∈ bF15 (q.gcd r),
      (if n₁.Coprime q∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0)*
      (if n₂.Coprime r∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0))=
        if WCompatible q r n₁ n₂ then z₁* z₂ else 0:= by
  classical
  by_cases h₁: n₁.Coprime q
  · by_cases h₂: n₂.Coprime r
    · have h₁':= h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible,Nat.Coprime,h₁,h₂,true_and]
      by_cases hc: Nat.ModEq (q.gcd r) n₁ n₂
      · rw [if_pos hc]
        have he (b:ℕ):
            Nat.ModEq (q.gcd r) n₁ b↔ Nat.ModEq (q.gcd r) n₂ b:=
          ⟨fun h ↦ hc.symm.trans h,fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite,mul_zero]
        exact bF55 (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb: Nat.ModEq (q.gcd r) n₁ b
        · have hb': ¬Nat.ModEq (q.gcd r) n₂ b:=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂,WCompatible]
  · simp [h₁,WCompatible]

/-- The compatibility sum in `smoothWMain` is precisely a sum of products
of beta masses in the same reduced residue class. -/
theorem bF53
    (N: Finset ℕ) (β:ℕ→ ℝ) {q r:ℕ} (hq: 0< q):
    (∑ n₁∈ N, ∑ n₂∈ N,
      if WCompatible q r n₁ n₂ then β n₁* β n₂ else 0)=
        ∑ b∈ bF15 (q.gcd r),
          bF18 N β q (q.gcd r) b*
          bF18 N β r (q.gcd r) b:= by
  classical
  simp only [bF18,Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (bF228 hq (β n₁) (β n₂)).symm

/-- Centered beta covariance on the reduced classes modulo the gcd. -/
def bF20 (N: Finset ℕ) (β:ℕ→ ℝ) (q r:ℕ):ℝ:=
  ∑ b∈ bF15 (q.gcd r),
    (bF18 N β q (q.gcd r) b -
      coprimeMass N β q/((q.gcd r).totient:ℝ))*
    (bF18 N β r (q.gcd r) b -
      coprimeMass N β r/((q.gcd r).totient:ℝ))

/-- F84 p. 242, the unnumbered identity following (9.2). Both centering
identities are proved from the actual coprime masses, not assumed. -/
theorem bF73
    (N: Finset ℕ) (β:ℕ→ ℝ) {q r:ℕ} (hq: 0< q):
    (∑ b∈ bF15 (q.gcd r),
      bF18 N β q (q.gcd r) b*
      bF18 N β r (q.gcd r) b) -
        coprimeMass N β q* coprimeMass N β r/((q.gcd r).totient:ℝ)=
      bF20 N β q r:= by
  have hδ:= Nat.gcd_pos_of_pos_left r hq
  have hφ: ((q.gcd r).totient:ℝ)≠0:=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold bF20
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,bF138,
    bF60 N β hδ (Nat.gcd_dvd_left q r),
    bF60 N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring

theorem bF327 {q r:ℕ} (hq: q≠0) (hr: r≠0):
    ((q* r).totient:ℝ)/
        ((q.totient:ℝ)*(r.totient:ℝ)*(q* r:ℕ))=
      1/((q.lcm r:ℝ)*((q.gcd r).totient:ℝ)):= by
  have hφq: (q.totient:ℝ)≠0:=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr: (r.totient:ℝ)≠0:=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)).ne'
  have hqr: ((q* r:ℕ):ℝ)≠0:= Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hl: (q.lcm r:ℝ)≠0:= Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr)
  have hφδ: ((q.gcd r).totient:ℝ)≠0:=
    Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hq))).ne'
  have ht: ((q.gcd r).totient:ℝ)*((q* r).totient:ℝ)=
      (q.totient:ℝ)*(r.totient:ℝ)*(q.gcd r:ℝ):= by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q r
  have hlcm: (q.gcd r:ℝ)*(q.lcm r:ℝ)=(q* r:ℕ):= by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hφq hφr) hqr)
    (mul_ne_zero hl hφδ)).mpr
  calc
    _=(((q.gcd r).totient:ℝ)*((q* r).totient:ℝ))*(q.lcm r:ℝ):= by ring
    _= _:= by rw [ht,mul_assoc _ (q.gcd r:ℝ),hlcm,one_mul]
end
end MathlibNt.bF1.LargeSieve.bF3
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.bF25 TwinH2.Dispersion
open MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.Linnik
private def bF284 (M:ℝ) (d1 d2:ℕ):ℝ:=
  (M*bF4)/((d1.lcm d2:ℝ)*((d1.gcd d2).totient:ℝ))
private def bF116 (M:ℝ) (d1 d2 n1 n2:ℕ):ℝ:=
  (M*bF4/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
theorem bF418 {d1 d2:ℕ} (hd1: 0< d1) (hd2: 0< d2) (M:ℝ):
    ((M*bF4)*((d1*d2).totient:ℝ)/(d1*d2:ℕ))/
      ((d1.totient:ℝ)*(d2.totient:ℝ))= bF284 M d1 d2:= by
  calc
    _=(M*bF4)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))):= by ring
    _= _:= by rw [bF327 hd1.ne' hd2.ne']; unfold bF284; ring
private def bF12 (M:ℝ) (d1 d2 n1 n2:ℕ):ℝ:=
  if n1.Coprime d1∧ n2.Coprime d2 then bF116 M d1 d2 n1 n2 else 0
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private def bfiCellSum (P U V: Finset ℕ) (F: (ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℂ)):ℂ:=
  ∑ r∈ V, ∑ i∈ U, ∑ j∈ U, ∑ p∈ P, ∑ n∈ P,F r i j p n
theorem bF469 (P U V: Finset ℕ) (F G: (ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℂ)):
    bfiCellSum P U V F - bfiCellSum P U V G=
      bfiCellSum P U V (fun r i j p n => F r i j p n-G r i j p n):= by
  simp only [bfiCellSum,sum_sub_distrib]
private theorem bF186 {ι: Type*} (S: Finset ι) (F: ι→ ℂ) (B:ℝ)
    (h: ∀ i∈ S, ‖F i‖ ≤ B): ‖∑ i∈ S,F i‖ ≤ S.card*B:= by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
theorem bF467 (P U V: Finset ℕ) (F: (ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℂ)) {B:ℝ}
    (h: ∀ r∈ V, ∀ i∈ U, ∀ j∈ U, ∀ p∈ P, ∀ n∈ P, ‖F r i j p n‖ ≤ B):
    ‖bfiCellSum P U V F‖ ≤(V.card:ℝ)*U.card^2*P.card^2*B:= by
  unfold bfiCellSum
  apply (bF186 _ _ _ (fun r hr =>
    bF186 _ _ _ (fun i hi =>
      bF186 _ _ _ (fun j hj =>
        bF186 _ _ _ (fun p hp =>
          bF186 _ _ B (h r hr i hi j hj p hp)))))).trans_eq
  ring
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace TwinH2.Linnik
theorem bF80 (M:ℝ) (d1 d2 n1 n2:ℕ):
    bF12 M d1 d2 n1 n2=
      (M*bF4/(d1.lcm d2:ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1:ℝ) else 0) -
       (if n1.Coprime d1 then (1:ℝ) else 0)*
         (if n2.Coprime d2 then (1:ℝ) else 0)/((d1.gcd d2).totient:ℝ)):= by
  unfold bF12 bF116 WCompatible
  by_cases h1: n1.Coprime d1 <;> by_cases h2: n2.Coprime d2 <;>
    by_cases h3: Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private def bF41 (S:ℕ):ℝ:= ∑ r∈ Icc 1 S,1/(r:ℝ)
theorem bF273 (S:ℕ): 0≤ bF41 S:= by
  exact sum_nonneg (fun _ _ => by positivity)
theorem bF378 (S h:ℕ) (hh: 0< h):
    (∑ r∈ Icc 1 S,if h∣ r then 1/(r:ℝ) else 0)=
      bF41 (S/h)/(h:ℝ):= by
  rw [← sum_filter]
  symm
  rw [bF41,sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter,mem_Icc]
    have hk':= mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter,mem_Icc] at hr
    refine ⟨r/h, ?_,Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
theorem bF379 (S h:ℕ) (hh: 0< h):
    (∑ r∈ Icc 1 S,if h∣ r then 1/(r:ℝ) else 0)≤
      bF41 S/(h:ℝ):= by
  rw [bF378 S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold bF41
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
theorem bF451 {q r1 r2:ℕ}
    (hq: 0< q) (hr1: 0< r1) (hr2: 0< r2):
    (q:ℝ)/((q*r1).lcm (q*r2):ℝ)=
      (r1.gcd r2:ℝ)/((r1:ℝ)*r2):= by
  have hq0: (q:ℝ)≠0:= by positivity
  have hr10: (r1:ℝ)≠0:= by positivity
  have hr20: (r2:ℝ)≠0:= by positivity
  have hl0: (r1.lcm r2:ℝ)≠0:= by
    exact_mod_cast Nat.lcm_ne_zero hr1.ne' hr2.ne'
  have hm: (r1.gcd r2:ℝ)*(r1.lcm r2:ℝ)=(r1:ℝ)*r2:= by
    exact_mod_cast Nat.gcd_mul_lcm r1 r2
  rw [Nat.lcm_mul_left]
  push_cast
  field_simp
  nlinarith [hm]
theorem bF349 (q S:ℕ) (hq: 0< q)
    (E:ℕ→ ℝ) (hE: ∀ n,0≤ E n):
    (∑ r1∈ Icc 1 S, ∑ r2∈ Icc 1 S,
      ((q:ℝ)/((q*r1).lcm (q*r2):ℝ))*E ((q*r1).gcd (q*r2)))≤
      (bF41 S)^2* ∑ h∈ Icc 1 S,E (q*h)/(h:ℝ):= by
  have hpoint (r1 r2:ℕ) (hr1: r1∈ Icc 1 S) (hr2: r2∈ Icc 1 S):
      ((q:ℝ)/((q*r1).lcm (q*r2):ℝ))*E ((q*r1).gcd (q*r2))≤
      ∑ h∈ Icc 1 S,if h∣ r1∧ h∣ r2 then
        (h:ℝ)*E (q*h)/((r1:ℝ)*r2) else 0:= by
    have hp1: 0< r1:=(mem_Icc.mp hr1).1
    have hp2: 0< r2:=(mem_Icc.mp hr2).1
    have hg: r1.gcd r2∈ Icc 1 S:= mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left r2 hp1,
        (Nat.gcd_le_left r2 hp1).trans (mem_Icc.mp hr1).2⟩
    have hs:= single_le_sum (s:= Icc 1 S)
      (f:= fun h => if h∣ r1∧ h∣ r2 then
        (h:ℝ)*E (q*h)/((r1:ℝ)*r2) else 0)
      (fun h hh => by have he:= hE (q*h); split_ifs <;> positivity) hg
    rw [if_pos ⟨Nat.gcd_dvd_left r1 r2,Nat.gcd_dvd_right r1 r2⟩] at hs
    rw [bF451 hq hp1 hp2,Nat.gcd_mul_left]
    calc
      _=(r1.gcd r2:ℝ)*E (q*(r1.gcd r2))/((r1:ℝ)*r2):= by ring
      _≤ _:= hs
  calc
    _≤ ∑ r1∈ Icc 1 S, ∑ r2∈ Icc 1 S, ∑ h∈ Icc 1 S,
        if h∣ r1∧ h∣ r2 then (h:ℝ)*E (q*h)/((r1:ℝ)*r2) else 0:= by
      exact sum_le_sum (fun r1 hr1 => sum_le_sum (fun r2 hr2 => hpoint r1 r2 hr1 hr2))
    _= ∑ h∈ Icc 1 S, ∑ r1∈ Icc 1 S, ∑ r2∈ Icc 1 S,
        if h∣ r1∧ h∣ r2 then (h:ℝ)*E (q*h)/((r1:ℝ)*r2) else 0:= by
      calc
        _= ∑ r1∈ Icc 1 S, ∑ h∈ Icc 1 S, ∑ r2∈ Icc 1 S,
            if h∣ r1∧ h∣ r2 then (h:ℝ)*E (q*h)/((r1:ℝ)*r2) else 0:= by
          apply sum_congr rfl
          intro r1 hr1
          exact sum_comm
        _= _:= sum_comm
    _= ∑ h∈ Icc 1 S,(h:ℝ)*E (q*h)*
        (∑ r∈ Icc 1 S,if h∣ r then 1/(r:ℝ) else 0)^2:= by
      apply sum_congr rfl
      intro h hh
      rw [pow_two,sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro r1 hr1
      apply sum_congr rfl
      intro r2 hr2
      by_cases h1: h∣ r1 <;> by_cases h2: h∣ r2 <;>
        simp only [h1,h2,true_and,false_and,and_false,if_true,if_false,
          mul_zero,zero_mul,div_eq_mul_inv,mul_inv_rev] <;> ring
    _≤ ∑ h∈ Icc 1 S,(h:ℝ)*E (q*h)*(bF41 S/(h:ℝ))^2:= by
      apply sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (hE _))
      have hnon: 0≤ ∑ r∈ Icc 1 S,if h∣ r then 1/(r:ℝ) else 0:= by
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      simpa only [pow_two] using mul_self_le_mul_self hnon
        (bF379 S h (mem_Icc.mp hh).1)
    _= _:= by
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      have hh0: (h:ℝ)≠0:= by
        have hp: 0< h:=(mem_Icc.mp hh).1
        exact_mod_cast hp.ne'
      field_simp <;> ring
end TwinH2.Linnik
end
end

section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.bF23
open bF0.LargeSieve
open TwinH2.Linnik
end TwinH2.bF23
end

section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik TwinH2.MaynardW4
open scoped BigOperators FourierTransform
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private def bF89 (t:ℝ) (φ:ℤ→ ℂ) (h:ℤ):ℂ:=
  if h=0 then 0 else (t • (𝓕 bF26) (t*h))* φ h
private theorem bF367 (k:ℕ):
    ∃ C:ℝ,0< C∧ ∀ t:ℝ,0< t→ ∀ (φ:ℤ→ ℂ),(∀ h, ‖φ h‖ ≤1)→ ∀ H:ℕ,
      ‖(∑' h:ℤ,bF89 t φ h) -
        ∑ h∈ Icc (-(H:ℤ)) H,bF89 t φ h‖ ≤ C/(1+t*((H:ℝ)+1))^k:= by
  obtain ⟨C,hC,hdecay⟩ := bF184 (𝓕 bF26) (k+2)
  refine ⟨2*C,by positivity, ?_⟩
  intro t ht φ hφ H
  obtain ⟨hs,hb⟩ := bF105 ht
  let G (h:ℤ):= if h.natAbs≤ H then 0 else bF89 t φ h
  let A:ℝ:= C/(1+t*((H:ℝ)+1))^k
  have hA: 0≤ A:= by dsimp [A]; positivity
  have hG (h:ℤ): ‖G h‖ ≤ A* bF29 t h:= by
    by_cases hh: h.natAbs≤ H
    · simp only [G,if_pos hh,norm_zero]
      unfold bF29
      split_ifs <;> positivity
    · have hne: h≠0:= by intro hz; subst h; simp at hh
      have hH: (H:ℝ)+1≤ |(h:ℝ)| := by
        have hi: (H:ℤ)+1≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.succ_le_iff.mpr (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase: 1+t*((H:ℝ)+1)≤1+|t*(h:ℝ)| := by
        rw [abs_mul,abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow: (1+t*((H:ℝ)+1))^k≤(1+|t*(h:ℝ)|)^k:=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [G,if_neg hh,bF89,if_neg hne,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,bF29]
      calc
        _≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)):=
          (mul_le_of_le_one_right (by positivity) (hφ h)).trans
            (mul_le_mul_of_nonneg_left (hdecay (t*h)) ht.le)
        _=(C*t/(1+|t*(h:ℝ)|)^2)/(1+|t*(h:ℝ)|)^k:= by
          simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
          ring
        _≤(C*t/(1+|t*(h:ℝ)|)^2)/(1+t*((H:ℝ)+1))^k:=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _= _:= by dsimp only [A]; ring
  have hnorm: Summable (fun h:ℤ => ‖G h‖):=
    (hs.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hG
  have htail: ‖∑' h:ℤ,G h‖ ≤2*C/(1+t*((H:ℝ)+1))^k:= by
    apply (norm_tsum_le_tsum_norm hnorm).trans
    calc
      _≤ ∑' h:ℤ,A* bF29 t h:= hnorm.tsum_le_tsum hG (hs.mul_left A)
      _= A* ∑' h:ℤ,bF29 t h:= tsum_mul_left
      _≤ A*2:= mul_le_mul_of_nonneg_left hb hA
      _= _:= by dsimp only [A]; ring
  let P:= Icc (-(H:ℤ)) H
  let F (h:ℤ):= if h∈ P then bF89 t φ h else 0
  have hP (h:ℤ): h∈ P↔ h.natAbs≤ H:= by
    change h∈ Icc (-(H:ℤ)) (H:ℤ)↔ h.natAbs≤ H
    rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl: h.natAbs≤ H↔ h.natAbs≤ H)
  have hF: Summable F:= summable_of_ne_finset_zero (s:= P) (fun h hh => by simp [F,hh])
  have hsum: (∑' h:ℤ,bF89 t φ h)=
      (∑ h∈ P,bF89 t φ h)+ ∑' h:ℤ,G h:= by
    calc
      _= ∑' h:ℤ,(F h+ G h):= by
        apply tsum_congr
        intro h
        by_cases hh: h.natAbs≤ H <;> simp [F,G,hP,hh]
      _=(∑' h:ℤ,F h)+ ∑' h:ℤ,G h:= hF.tsum_add hnorm.of_norm
      _= _:= by
        rw [tsum_eq_sum (s:= P) (fun h hh => by simp [F,hh])]
        congr 1
        exact sum_congr rfl (fun h hh => by simp [F,hh])
  rw [hsum,add_sub_cancel_left]
  exact htail
theorem bF436 {X M B z e:ℝ} (hX: 0< X) (hM: 0< M) (hB: 0< B)
    (hsize: B≤2*M*X^z):
    X^e/2≤(M/B)*((⌊X^(z+e)⌋₊:ℝ)+1):= by
  have hb: 1/2≤(M/B)*X^z:= by
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hB).mpr
    linarith only [hsize]
  calc
    _=(1/2)*X^e:= by ring
    _≤((M/B)*X^z)*X^e:= mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hX.le _)
    _=(M/B)*X^(z+e):= by rw [Real.rpow_add hX,mul_assoc]
    _≤ _:= mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
theorem bF161 (k:ℕ):
    ∃ C:ℝ,0< C∧ ∀ (M:ℝ),0< M→ ∀ (a:ℤ) (d₁ d₂ n₁ n₂ H:ℕ),
      0< d₁→0< d₂→
      ‖(∑' h:ℤ,bF59 M a d₁ d₂ n₁ n₂ h) -
        ∑ h∈ Icc (-(H:ℤ)) H,bF59 M a d₁ d₂ n₁ n₂ h‖ ≤
        C/(1+(M/(d₁.lcm d₂:ℝ))*((H:ℝ)+1))^k:= by
  obtain ⟨C,hC,hbound⟩ := bF367 k
  refine ⟨C,hC,?_⟩
  intro M hM a d₁ d₂ n₁ n₂ H hd₁ hd₂
  have hB: (0:ℝ)< d₁.lcm d₂:= Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne'))
  let x:=(MathlibNt.bF1.LargeSieve.bF3.bF102
    d₁ d₂ n₁ n₂ a:ℝ)/(d₁.lcm d₂:ℝ)
  let φ:= fun h:ℤ => fourier h (x: UnitAddCircle)
  have hφ: ∀ h:ℤ, ‖φ h‖ ≤1:= by
    intro h
    simp only [φ,fourier_apply,Circle.norm_coe,le_refl]
  exact hbound (M/(d₁.lcm d₂:ℝ)) (div_pos hM hB) φ hφ H
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private def bF35 (M:ℝ) (β f:ℕ→ ℂ) (H:ℕ→ ℕ): (ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℂ):=
  fun s i j n₁ n₂ =>
    if n₁≠ n₂∧ WCompatible (s*i) (s*j) n₁ n₂ then
      β n₁*conj (β n₂)*f i*conj (f j)*
        ∑ h∈ Icc (-(H (i.gcd j):ℤ)) (H (i.gcd j):ℤ),
          bF59 M (-2) (s*i) (s*j) n₁ n₂ h
    else 0
end H1LowTail
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ComplexConjugate
open H1LowTail TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3


section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
end H1LowTail
end
end

section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF66 (P: Finset ℕ) (β:ℕ→ ℝ) (M:ℝ)
    {q r:ℕ} (hq: 0< q):
    (∑ n₁∈ P, ∑ n₂∈ P,β n₁* β n₂* bF12 M q r n₁ n₂)=
      (M*bF4/(q.lcm r:ℝ))* bF20 P β q r:= by
  let L:= M*bF4/(q.lcm r:ℝ)
  let h:=((q.gcd r).totient:ℝ)
  let U:ℕ→ ℝ:= fun n => if n.Coprime q then β n else 0
  let V:ℕ→ ℝ:= fun n => if n.Coprime r then β n else 0
  let C:ℕ→ ℕ→ ℝ:= fun n₁ n₂ => if WCompatible q r n₁ n₂ then β n₁* β n₂ else 0
  have hpoint (n₁ n₂:ℕ):
      β n₁* β n₂* bF12 M q r n₁ n₂=
        L*(C n₁ n₂ - U n₁* V n₂/ h):= by
    rw [bF80]
    unfold L C U V h
    split_ifs <;> ring
  simp_rw [hpoint]
  calc
    _= L*((∑ n₁∈ P, ∑ n₂∈ P,C n₁ n₂) -
          (∑ n₁∈ P,U n₁)*(∑ n₂∈ P,V n₂)/h):= by
      simp only [← mul_sum,sum_sub_distrib, ← sum_div, ← sum_mul]
    _= _:= by
      unfold C U V h
      rw [bF53 P β (r:= r) hq]
      exact congrArg (fun z:ℝ => L*z) (bF73 P β (r:= r) hq)
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private def bF78 (M:ℝ) (P D: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ d₁∈ bF21 D a, ∑ d₂∈ bF21 D a,
    c d₁*c d₂*((M*bF4/(d₁.lcm d₂:ℝ))*bF20 P β d₁ d₂)
theorem bF160 (M:ℝ) (P D: Finset ℕ)
    (β c:ℕ→ ℝ) (a:ℤ) (hD: ∀ d∈ D,0< d):
    smoothWMain M P D β c a - smoothUMain M P D β c a=
      bF78 M P D β c a:= by
  rw [bF159]
  unfold smoothUMain bF78
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro d₁ hd₁
  apply sum_congr rfl
  intro d₂ hd₂
  have h₁:= hD d₁ (mem_filter.mp hd₁).1
  have h₂:= hD d₂ (mem_filter.mp hd₂).1
  rw [← bF66 P β M h₁,mul_sum]
  simp only [mul_sum]
  let A:= c d₁*c d₂
  let B:= M*bF4/(d₁.lcm d₂:ℝ)
  let φ:=((d₁.gcd d₂).totient:ℝ)
  have hPrincipal: bF56 P β c d₁ d₂*
        ((M*bF4)*((d₁*d₂).totient:ℝ)/(d₁*d₂:ℕ))=
      A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ):= calc
    _= A*coprimeMass P β d₁*coprimeMass P β d₂*
        (((M*bF4)*((d₁*d₂).totient:ℝ)/(d₁*d₂:ℕ))/
          ((d₁.totient:ℝ)*(d₂.totient:ℝ))):= by
      unfold A bF56
      ring
    _= _:= by
      rw [bF418 h₁ h₂ M]
      unfold B φ bF284
      ring
  have hMass: A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ)=
      ∑ n₁∈ P, ∑ n₂∈ P,A*B*
        ((if n₁.Coprime d₁ then β n₁ else 0)*(if n₂.Coprime d₂ then β n₂ else 0)/φ):= by
    unfold coprimeMass
    rw [sum_mul_sum]
    simp only [sum_div,mul_sum]
  rw [hPrincipal,hMass]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  rw [bF80]
  unfold A B φ
  split_ifs <;> ring
private def bF95 (M:ℝ) (P D: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ):ℝ:=
  ∑ m∈ bF13 M,bF5 M m*
    (bF112 P D β c a m - bF165 P D β c a m)^2
theorem bF154 {M:ℝ} (hM: 0< M)
    (P D: Finset ℕ) (β c:ℕ→ ℝ) (a:ℤ) (hD: ∀ d∈ D,0< d):
    let T:= bF13 M
    let w:= fun m:ℕ => bF5 M m
    let U₀:= smoothUMain M P D β c a
    bF95 M P D β c a=
      bF109 M P D β c a+ bF78 M P D β c a+
        (dispersionU T P D w β c a - U₀) - 2*(dispersionV T P D w β c a - U₀):= by
  dsimp only
  rw [bF95,bF126,
    bF146 hM P D β c a (fun d hd =>(hD d hd).ne'),
    ← bF160 M P D β c a hD]
  ring
theorem bF140 (M:ℝ)
    (V T P U: Finset ℕ) (ρ α β f:ℕ→ ℝ) (a:ℤ)
    (hT: T⊆ bF13 M)
    (hW: ∀ m∈ bF13 M,0≤ bF5 M m)
    (hmajor: ∀ m∈ T,1≤ bF5 M m):
    (∑ s∈ V,ρ s* signedError T P (U.image (s*·)) α β (fun d => f (d/s)) a)^2≤
      ((∑ s∈ V,(ρ s)^2)*(∑ m∈ T,(α m)^2))*
        ∑ s∈ V,bF95 M P (U.image (s*·)) β (fun d => f (d/s)) a:= by
  apply (sum_mul_sq_le_sq_mul_sq V ρ _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  have h:= bF192 T (bF13 M)
    P (U.image (s*·)) α β (fun d => f (d/s)) (fun m => bF5 M m) a hT hW hmajor
  rw [← bF126] at h
  simpa only [bF95] using h
private theorem bF158 (U: Finset ℕ) (s:ℕ) (a:ℤ)
    (h: ∀ j∈ U,Int.gcd a (s*j)=1):
    bF21 (U.image (s*·)) a= U.image (s*·):= by
  apply filter_eq_self.mpr
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  exact h j hj
theorem bF164 (M:ℝ) (P U V: Finset ℕ)
    (β f:ℕ→ ℝ) (a:ℤ) (hV: ∀ s∈ V,0< s)
    (ha: ∀ s∈ V, ∀ j∈ U,Int.gcd a (s*j)=1):
    (∑ s∈ V,bF109 M P (U.image (s*·)) β (fun d => f (d/s)) a)=
      (bfiCellSum P U V fun s i j n₁ n₂ =>
        if WCompatible (s*i) (s*j) n₁ n₂ then
          (β n₁:ℂ)*conj (β n₂:ℂ)*(f i:ℂ)*conj (f j:ℂ)*
            ∑' h:ℤ,bF59 M a (s*i) (s*j) n₁ n₂ h
        else 0).re:= by
  simp only [bfiCellSum,Complex.re_sum]
  apply sum_congr rfl
  intro s hs
  have hred:= bF158 U s a (ha s hs)
  have hinj: Function.Injective (s*·):= fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i:ℕ): (s*i)/s= i:= Nat.mul_div_cancel_left i (hV s hs)
  simp only [bF109,hred,sum_image hinj.injOn,hdiv]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  by_cases h: WCompatible (s*i) (s*j) n₁ n₂
  · simp only [if_pos h,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    <;> ring
  · simp only [if_neg h,Complex.zero_re]
theorem bF180 (M:ℝ) (P U V: Finset ℕ)
    (β f:ℕ→ ℝ) (a:ℤ) (hV: ∀ s∈ V,0< s) (hU: ∀ j∈ U,0< j)
    (ha: ∀ s∈ V, ∀ j∈ U,Int.gcd a (s*j)=1):
    (∑ s∈ V,bF78 M P (U.image (s*·)) β (fun d => f (d/s)) a)=
      ∑ s∈ V, ∑ i∈ U, ∑ j∈ U,f i*f j*
        ∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M (s*i) (s*j) n₁ n₂:= by
  apply sum_congr rfl
  intro s hs
  have hred:= bF158 U s a (ha s hs)
  have hinj: Function.Injective (s*·):= fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i:ℕ): (s*i)/s= i:= Nat.mul_div_cancel_left i (hV s hs)
  simp only [bF78,hred,sum_image hinj.injOn,hdiv]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  rw [bF66 P β M (r:= s*j) (Nat.mul_pos (hV s hs) (hU i hi))]
theorem bF153:
    ∃ C:ℝ,0< C∧ ∀ (M:ℝ),0< M→ ∀ (P U V: Finset ℕ) (β f:ℕ→ ℝ) (a:ℤ),
      (∀ s∈ V,0< s)→(∀ j∈ U,0< j)→
      (∀ s∈ V, ∀ j∈ U,Int.gcd a (s*j)=1)→
      (∑ s∈ V,bF95 M P (U.image (s*·)) β (fun d => f (d/s)) a)≤
        (bfiCellSum P U V fun s i j n₁ n₂ =>
          if WCompatible (s*i) (s*j) n₁ n₂ then
            (β n₁:ℂ)*conj (β n₂:ℂ)*(f i:ℂ)*conj (f j:ℂ)*
              ∑' h:ℤ,bF59 M a (s*i) (s*j) n₁ n₂ h
          else 0).re+
        (∑ s∈ V, ∑ i∈ U, ∑ j∈ U,f i*f j*
          ∑ n₁∈ P, ∑ n₂∈ P,β n₁*β n₂*bF12 M (s*i) (s*j) n₁ n₂)+
        C*(∑ s∈ V,(bF49 P (U.image (s*·)) β (fun d => f (d/s)) a+
          2*bF50 P (U.image (s*·)) β (fun d => f (d/s)) a)):= by
  obtain ⟨CU,hCU,hUE⟩ := bF239
  obtain ⟨CV,hCV,hVE⟩ := bF240
  refine ⟨CU+CV,add_pos hCU hCV, ?_⟩
  intro M hM P U V β f a hV hU ha
  rw [← bF164 M P U V β f a hV ha,
    ← bF180 M P U V β f a hV hU ha,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  let D:= U.image (s*·)
  let c:ℕ→ ℝ:= fun d => f (d/s)
  have hD (d:ℕ) (hd: d∈ D): 0< d:= by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    exact Nat.mul_pos (hV s hs) (hU j hj)
  let T:= bF13 M
  let w:ℕ→ ℝ:= fun m => bF5 M m
  let u:= dispersionU T P D w β c a - smoothUMain M P D β c a
  let v:= dispersionV T P D w β c a - smoothUMain M P D β c a
  let eu:= bF49 P D β c a
  let ev:= bF50 P D β c a
  have hu: u≤ CU*eu:=(le_abs_self _).trans
    (hUE M hM T (bF77 hM) P D β c a (fun d hd =>(hD d hd).ne'))
  have hv: -v≤ CV*ev:=(neg_le_abs _).trans
    (hVE M hM T (bF77 hM) P D β c a (fun d hd =>(hD d hd).ne'))
  have hu': CU*eu≤(CU+CV)*eu:= mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV.le)
    (bF325 P D β c a)
  have hv': CV*ev≤(CU+CV)*ev:= mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le)
    (bF326 P D β c a)
  change bF95 M P D β c a≤
    bF109 M P D β c a+ bF78 M P D β c a+(CU+CV)*(eu+2*ev)
  rw [bF154 hM P D β c a hD]
  change _+ _+ u - 2*v≤ _+ _+(CU+CV)*(eu+2*ev)
  rw [show (CU+CV)*(eu+2*ev)=(CU+CV)*eu+2*((CU+CV)*ev) by ring]
  linarith only [hu,hv,hu',hv']
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private def bF36 (M:ℝ) (β f:ℕ→ ℝ): (ℕ→ ℕ→ ℕ→ ℕ→ ℕ→ ℂ):=
  fun q i j n₁ n₂ =>
    if WCompatible (q*i) (q*j) n₁ n₂ then
      (β n₁:ℂ)*conj (β n₂:ℂ)*(f i:ℂ)*conj (f j:ℂ)*
        ∑' h:ℤ,bF59 M (-2) (q*i) (q*j) n₁ n₂ h
    else 0
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private theorem bF247
    {X M v r s e:ℝ} (hX: 1< X) (hM: M= X^(1-v))
    {q i j:ℕ} (hq: 0< q) (hi: 0< i) (hj: 0< j)
    (hq': (q:ℝ)≤2*X^s) (hi': (i:ℝ)≤ X^r) (hj': (j:ℝ)≤ X^r):
    let γ:= Real.log ((i.gcd j:ℕ):ℝ)/Real.log X
    let H:= ⌊X^(v+2*(r-γ)+(s+γ)-1+e)⌋₊
    X^e/2≤(M/((q*i).lcm (q*j):ℝ))*((H:ℝ)+1):= by
  let g:= i.gcd j
  let γ:= Real.log (g:ℝ)/Real.log X
  let z:= v+2*(r-γ)+(s+γ)-1
  let B:=((q*i).lcm (q*j):ℝ)
  have hX': 0< X:= zero_lt_one.trans hX
  have hM': 0< M:= by rw [hM]; exact Real.rpow_pos_of_pos hX' _
  have hLog:= Real.log_pos hX
  have hg: 0< g:= Nat.gcd_pos_of_pos_left j hi
  have hgR: 0<(g:ℝ):= Nat.cast_pos.mpr hg
  have hB: 0< B:= Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (mul_ne_zero hq.ne' hi.ne') (mul_ne_zero hq.ne' hj.ne')))
  have hgX: (g:ℝ)= X^γ:= by
    rw [Real.rpow_def_of_pos hX',show Real.log X*γ= Real.log (g:ℝ) by
      dsimp [γ]; field_simp [hLog.ne'],Real.exp_log hgR]
  have hBmul: (q*i).lcm (q*j)*g= q*i*j:= calc
    _= q*(i.gcd j*i.lcm j):= by rw [Nat.lcm_mul_left]; dsimp [g]; ring
    _= _:= by rw [Nat.gcd_mul_lcm,mul_assoc]
  have hBRmul: B*(g:ℝ)=(q:ℝ)*i*j:= by
    dsimp only [B]
    exact_mod_cast hBmul
  have hScale: 2*M*X^z*(g:ℝ)=(2*X^s)*X^r*X^r:= calc
    _=2*(M*X^z*(g:ℝ)):= by ring
    _=2*X^((1-v)+z+γ):= by rw [hM,hgX,Real.rpow_add hX',Real.rpow_add hX']
    _=2*X^(s+r+r):= by rw [show (1-v)+z+γ= s+r+r by dsimp [z]; ring]
    _= _:= by rw [Real.rpow_add hX',Real.rpow_add hX'] <;> ring
  have hsize: B≤2*M*X^z:= by
    have hmul: B*(g:ℝ)≤(2*M*X^z)*(g:ℝ):= by
      rw [hBRmul,hScale]
      exact mul_le_mul (mul_le_mul hq' hi' (Nat.cast_nonneg _) (by positivity)) hj'
        (Nat.cast_nonneg _) (by positivity)
    by_contra! h
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right h hgR)
  exact bF436 hX' hM' hB hsize
theorem bF179 (k:ℕ):
    ∃ C:ℝ,0< C∧ ∀ (X M v r s e:ℝ),1< X→ M= X^(1-v)→
      ∀ (P U V: Finset ℕ) (W₀:ℝ),0≤ W₀→ ∀ (β f:ℕ→ ℝ),
      (∀ n∈ P, |β n| ≤ W₀)→
      (∀ j∈ U,0< j∧ (j:ℝ)≤ X^r∧ |f j| ≤1)→
      (∀ q∈ V,0< q∧ (q:ℝ)≤2*X^s)→
      let γ:= fun g:ℕ => Real.log (g:ℝ)/Real.log X
      let H:= fun g:ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+e)⌋₊
      let F:= bF36 M β f
      let G:= bF35 M (fun n =>(β n:ℂ)) (fun j =>(f j:ℂ)) H
      ‖bfiCellSum P U V (fun q i j n₁ n₂ => F q i j n₁ n₂-G q i j n₁ n₂) -
        bfiCellSum P U V (fun q i j n₁ n₂ => if n₁= n₂ then F q i j n₁ n₂ else 0)‖ ≤
        (V.card:ℝ)*U.card^2*P.card^2*(W₀^2*(C/(1+X^e/2)^k)):= by
  obtain ⟨C,hC,hTail⟩ := bF161 k
  refine ⟨C,hC,?_⟩
  intro X M v r s e hX hM P U V W₀ hW₀ β f hβ hU hV
  let γ (g:ℕ):= Real.log (g:ℝ)/Real.log X
  let H (g:ℕ):= ⌊X^(v+2*(r-γ g)+(s+γ g)-1+e)⌋₊
  let F:= bF36 M β f
  let G:= bF35 M (fun n =>(β n:ℂ)) (fun j =>(f j:ℂ)) H
  have hX': 0< X:= zero_lt_one.trans hX
  have hM': 0< M:= by rw [hM]; exact Real.rpow_pos_of_pos hX' _
  have hβC (n:ℕ) (hn: n∈ P): ‖(β n:ℂ)‖ ≤ W₀:= by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hβ n hn
  have hfC (j:ℕ) (hj: j∈ U): ‖(f j:ℂ)‖ ≤1:= by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (hU j hj).2.2
  dsimp only
  rw [bF469]
  apply bF467
  intro q hq i hi j hj n₁ hn₁ n₂ hn₂
  change ‖F q i j n₁ n₂-G q i j n₁ n₂-(if n₁= n₂ then F q i j n₁ n₂ else 0)‖ ≤ _
  by_cases hd: n₁= n₂
  · subst n₂
    simp [G,bF35] <;> positivity
  simp only [if_neg hd,sub_zero]
  by_cases hc: WCompatible (q*i) (q*j) n₁ n₂
  · have ht: n₁≠ n₂∧ WCompatible (q*i) (q*j) n₁ n₂:=⟨hd,hc⟩
    simp only [F,G,bF36,bF35,if_pos hc,if_pos ht,
      ← mul_sub,norm_mul,Complex.norm_conj]
    have hW: ‖(β n₁:ℂ)‖*‖(β n₂:ℂ)‖*‖(f i:ℂ)‖*‖(f j:ℂ)‖ ≤ W₀^2:= by
      calc
        _≤ W₀*W₀*1*1:= mul_le_mul
          (mul_le_mul (mul_le_mul (hβC n₁ hn₁) (hβC n₂ hn₂) (norm_nonneg _) hW₀)
            (hfC i hi) (norm_nonneg _) (by positivity)) (hfC j hj) (norm_nonneg _) (by positivity)
        _= _:= by ring
    apply mul_le_mul hW _ (norm_nonneg _) (sq_nonneg _)
    have hPrice:= bF247 (e:= e) hX hM (hV q hq).1 (hU i hi).1 (hU j hj).1
      (hV q hq).2 (hU i hi).2.1 (hU j hj).2.1
    change X^e/2≤(M/((q*i).lcm (q*j):ℝ))*((H (i.gcd j):ℝ)+1) at hPrice
    apply (hTail M hM' (-2) (q*i) (q*j) n₁ n₂ (H (i.gcd j))
      (Nat.mul_pos (hV q hq).1 (hU i hi).1) (Nat.mul_pos (hV q hq).1 (hU j hj).1)).trans
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) hPrice) k)
  · have ht: ¬(n₁≠ n₂∧ WCompatible (q*i) (q*j) n₁ n₂):= fun h => hc h.2
    simp only [F,G,bF36,bF35,
      if_neg hc,if_neg ht,sub_zero,norm_zero]
    positivity
end H1LowTail
end
end

section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
private theorem bF143 (A: Finset ℕ) {y:ℕ} (hy: y≠0):
    (∑ d∈ A,if d∣ y then (1:ℝ) else 0)≤(y.divisors.card:ℝ):= by
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  exact card_le_card (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hy⟩)
theorem bF316 (U V: Finset ℕ) (m n:ℕ):
    (∑ q∈ V, ∑ i∈ U, ∑ j∈ U,
      if Int.ModEq (q*i:ℕ) ((m:ℤ)*n) (-2)∧ Int.ModEq (q*j:ℕ) ((m:ℤ)*n) (-2)
      then (1:ℝ) else 0)≤((m*n+2).divisors.card:ℝ)^3:= by
  let y:= m*n+2
  have hy: y≠0:= by dsimp [y]; omega
  let I (d:ℕ):ℝ:= if d∣ y then 1 else 0
  have hI (d:ℕ): 0≤ I d:= by dsimp [I]; split_ifs <;> norm_num
  calc
    _≤ ∑ q∈ V, ∑ i∈ U, ∑ j∈ U,I q*I i*I j:= by
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      split_ifs with h
      · have hi: q*i∣ y:= by
          dsimp [y]
          exact_mod_cast (show (q:ℤ)*i∣ (m:ℤ)*n+2 from by
            simpa only [Nat.cast_mul,sub_neg_eq_add] using Int.modEq_iff_dvd.mp h.1.symm)
        have hj: q*j∣ y:= by
          dsimp [y]
          exact_mod_cast (show (q:ℤ)*j∣ (m:ℤ)*n+2 from by
            simpa only [Nat.cast_mul,sub_neg_eq_add] using Int.modEq_iff_dvd.mp h.2.symm)
        simp only [I,if_pos ((dvd_mul_right q i).trans hi),
          if_pos ((dvd_mul_left i q).trans hi),if_pos ((dvd_mul_left j q).trans hj),mul_one,le_refl]
      · exact mul_nonneg (mul_nonneg (hI q) (hI i)) (hI j)
    _=(∑ q∈ V,I q)*(∑ i∈ U,I i)*(∑ j∈ U,I j):= by
      simp only [← mul_sum, ← sum_mul]
    _≤(y.divisors.card:ℝ)*(y.divisors.card:ℝ)*(y.divisors.card:ℝ):= by
      exact mul_le_mul (mul_le_mul (bF143 V hy) (bF143 U hy)
        (sum_nonneg fun _ _ => hI _) (Nat.cast_nonneg _)) (bF143 U hy)
        (sum_nonneg fun _ _ => hI _) (by positivity)
    _= _:= by dsimp [y]; ring
private def bF30 (M:ℝ) (q i j n:ℕ):ℝ:=
  bF45 (bF13 M) (fun m => bF5 M m)
    (-2) (q*i) (q*j) n n
private theorem bF127 (M:ℝ) (q i j n:ℕ):
    0≤ bF30 M q i j n:= by
  unfold bF30 bF45
  apply sum_nonneg
  intro m _
  split_ifs
  · exact bF209 M m
  · exact le_rfl
private theorem bF263 (M K:ℝ) (U V: Finset ℕ) (n:ℕ)
    (hτ: ∀ m∈ bF13 M,((m*n+2).divisors.card:ℝ)^3≤ K):
    (∑ q∈ V, ∑ i∈ U, ∑ j∈ U,bF30 M q i j n)≤
      ((bF13 M).card:ℝ)*K:= by
  let T:= bF13 M
  let F (m q i j:ℕ):ℝ:=
    if Int.ModEq (q*i:ℕ) ((m:ℤ)*n) (-2)∧ Int.ModEq (q*j:ℕ) ((m:ℤ)*n) (-2)
    then bF5 M m else 0
  calc
    _= ∑ q∈ V, ∑ i∈ U, ∑ j∈ U, ∑ m∈ T,F m q i j:= rfl
    _= ∑ q∈ V, ∑ i∈ U, ∑ m∈ T, ∑ j∈ U,F m q i j:=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _= ∑ q∈ V, ∑ m∈ T, ∑ i∈ U, ∑ j∈ U,F m q i j:=
      sum_congr rfl fun _ _ => sum_comm
    _= ∑ m∈ T, ∑ q∈ V, ∑ i∈ U, ∑ j∈ U,F m q i j:= sum_comm
    _≤ ∑ _∈ T,K:= by
      apply sum_le_sum
      intro m hm
      apply le_trans _ ((bF316 U V m n).trans (hτ m hm))
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      unfold F
      split_ifs
      · exact bF363 M m
      · exact le_rfl
    _= _:= by simp only [sum_const,nsmul_eq_mul,T]
private theorem bF397 (U V: Finset ℕ) (S:ℕ)
    (hU: U⊆ Icc 1 S) (hV: ∀ q∈ V,0< q):
    (∑ q∈ V, ∑ i∈ U, ∑ j∈ U,1/((q*i).lcm (q*j):ℝ))≤
      (∑ q∈ V,1/(q:ℝ))*(bF41 S)^3:= by
  calc
    _≤ ∑ q∈ V,(1/(q:ℝ))*(bF41 S)^3:= by
      apply sum_le_sum
      intro q hq
      have hqR: (q:ℝ)≠0:= Nat.cast_ne_zero.mpr (hV q hq).ne'
      have hWeight:= bF349 q S (hV q hq) (fun _ =>1) (fun _ => by norm_num)
      simp only [mul_one] at hWeight
      change _≤(bF41 S)^2* bF41 S at hWeight
      calc
        _≤ ∑ i∈ U, ∑ j∈ Icc 1 S,1/((q*i).lcm (q*j):ℝ):=
          sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => by positivity)
        _≤ ∑ i∈ Icc 1 S, ∑ j∈ Icc 1 S,1/((q*i).lcm (q*j):ℝ):=
          sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
        _=(1/(q:ℝ))*(∑ i∈ Icc 1 S, ∑ j∈ Icc 1 S,(q:ℝ)/((q*i).lcm (q*j):ℝ)):= by
          simp only [mul_sum]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          rw [← mul_div_assoc,div_mul_cancel₀ _ hqR]
        _≤ _:= mul_le_mul_of_nonneg_left (by simpa only [pow_succ] using hWeight) (by positivity)
    _= _:= by rw [sum_mul]
theorem bF298 {M K:ℝ} (hM: 0< M)
    (P U V: Finset ℕ) (S:ℕ) (hU: U⊆ Icc 1 S) (hV: ∀ q∈ V,0< q)
    (W₀:ℝ) (hW₀: 0≤ W₀) (β f:ℕ→ ℝ)
    (hβ: ∀ n∈ P, |β n| ≤ W₀) (hf: ∀ j∈ U, |f j| ≤1)
    (hτ: ∀ n∈ P, ∀ m∈ bF13 M,((m*n+2).divisors.card:ℝ)^3≤ K):
    (bfiCellSum P U V (fun q i j n₁ n₂ =>
      if n₁= n₂ then bF36 M β f q i j n₁ n₂ else 0)).re≤
      W₀^2*((P.card:ℝ)*((bF13 M).card:ℝ)*K+
        (P.card:ℝ)*(M*|bF4|)*((∑ q∈ V,1/(q:ℝ))*(bF41 S)^3)):= by
  let Z (q i j:ℕ):=(M*|bF4|)/((q*i).lcm (q*j):ℝ)
  let F:= bF36 M β f
  have hterm (q:ℕ) (hq: q∈ V) (i:ℕ) (hi: i∈ U) (j:ℕ) (hj: j∈ U)
      (n:ℕ) (hn: n∈ P):
      (F q i j n n).re≤ W₀^2*(bF30 M q i j n+Z q i j):= by
    have hpos: 0≤ bF30 M q i j n+Z q i j:= by
      exact add_nonneg (bF127 M q i j n) (by dsimp [Z]; positivity)
    by_cases hc: WCompatible (q*i) (q*j) n n
    · have hq₁:=(Nat.mul_pos (hV q hq) (mem_Icc.mp (hU hi)).1).ne'
      have hq₂:=(Nat.mul_pos (hV q hq) (mem_Icc.mp (hU hj)).1).ne'
      let L:=((q*i).lcm (q*j):ℝ)
      let R:=(∑' h:ℤ,bF59 M (-2) (q*i) (q*j) n n h).re
      have hPoisson: bF30 M q i j n=(M/L)*bF4+R:=
        bF71 hM (-2) hq₁ hq₂ hc
      have hR: |R| ≤ bF30 M q i j n+Z q i j:= by
        rw [show R= bF30 M q i j n-(M/L)*bF4 by linarith only [hPoisson]]
        apply (abs_sub _ _).trans_eq
        rw [abs_of_nonneg (bF127 M q i j n),abs_mul,
          abs_of_nonneg (by dsimp [L]; positivity: 0≤ M/L)]
        dsimp [Z,L]
        ring
      have hW: |β n*β n*f i*f j| ≤ W₀^2:= by
        simp only [abs_mul]
        calc
          _≤ W₀*W₀*1*1:= mul_le_mul
            (mul_le_mul (mul_le_mul (hβ n hn) (hβ n hn) (abs_nonneg _) hW₀)
              (hf i hi) (abs_nonneg _) (by positivity)) (hf j hj) (abs_nonneg _) (by positivity)
          _= _:= by ring
      simp only [F,bF36,if_pos hc,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      change (β n*β n*f i*f j)*R≤ _
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul hW hR (abs_nonneg _) (sq_nonneg _)
    · simp only [F,bF36,if_neg hc,Complex.zero_re]
      exact mul_nonneg (sq_nonneg _) hpos
  have hcollapsed: (bfiCellSum P U V (fun q i j n₁ n₂ =>
      if n₁= n₂ then F q i j n₁ n₂ else 0)).re=
      ∑ q∈ V, ∑ i∈ U, ∑ j∈ U, ∑ n∈ P,(F q i j n n).re:= by
    simp only [bfiCellSum,Complex.re_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro n hn
    rw [sum_eq_single_of_mem n hn]
    · simp only [if_true]
    · intro m _ hm
      simp only [if_neg (Ne.symm hm),Complex.zero_re]
  change (bfiCellSum P U V (fun q i j n₁ n₂ => if n₁= n₂ then F q i j n₁ n₂ else 0)).re≤ _
  rw [hcollapsed]
  apply le_trans (sum_le_sum fun q hq => sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun n hn => hterm q hq i hi j hj n hn)
  simp only [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hrotate: (∑ q∈ V, ∑ i∈ U, ∑ j∈ U,
      ∑ n∈ P,(bF30 M q i j n+Z q i j))=
      ∑ n∈ P, ∑ q∈ V, ∑ i∈ U, ∑ j∈ U,(bF30 M q i j n+Z q i j):= by
    calc
      _= ∑ q∈ V, ∑ i∈ U, ∑ n∈ P, ∑ j∈ U,(bF30 M q i j n+Z q i j):=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _= ∑ q∈ V, ∑ n∈ P, ∑ i∈ U, ∑ j∈ U,(bF30 M q i j n+Z q i j):=
        sum_congr rfl fun _ _ => sum_comm
      _= _:= sum_comm
  rw [hrotate]
  calc
    _≤ ∑ _n∈ P,(((bF13 M).card:ℝ)*K+
        (M*|bF4|)*((∑ q∈ V,1/(q:ℝ))*(bF41 S)^3)):= by
      apply sum_le_sum
      intro n hn
      simp only [sum_add_distrib]
      apply add_le_add (bF263 M K U V n (hτ n hn))
      have hZ: (∑ q∈ V, ∑ i∈ U, ∑ j∈ U,Z q i j)=
          (M*|bF4|)*(∑ q∈ V, ∑ i∈ U, ∑ j∈ U,1/((q*i).lcm (q*j):ℝ)):= by
        simp only [Z,mul_sum,mul_one_div]
      rw [hZ]
      exact mul_le_mul_of_nonneg_left (bF397 U V S hU hV) (by positivity)
    _= _:= by simp only [sum_const,nsmul_eq_mul]; ring
theorem bF297 (k:ℕ):
    ∃ C:ℝ,0< C∧ ∀ (X M v r s e:ℝ),1< X→ M= X^(1-v)→
      ∀ (P U V: Finset ℕ) (K W₀:ℝ),0≤ W₀→ ∀ (β f:ℕ→ ℝ),
      (∀ n∈ P, |β n| ≤ W₀)→
      (∀ j∈ U,0< j∧ (j:ℝ)≤ X^r∧ |f j| ≤1)→
      (∀ q∈ V,0< q∧ (q:ℝ)≤2*X^s)→
      (∀ n∈ P, ∀ m∈ bF13 M,((m*n+2).divisors.card:ℝ)^3≤ K)→
      let γ:= fun g:ℕ => Real.log (g:ℝ)/Real.log X
      let H:= fun g:ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+e)⌋₊
      let F:= bF36 M β f
      let G:= bF35 M (fun n =>(β n:ℂ)) (fun j =>(f j:ℂ)) H
      (bfiCellSum P U V (fun q i j n₁ n₂ => F q i j n₁ n₂-G q i j n₁ n₂)).re≤
        W₀^2*((P.card:ℝ)*((bF13 M).card:ℝ)*K+
          (P.card:ℝ)*(M*|bF4|)*
            ((∑ q∈ V,1/(q:ℝ))*(bF41 ⌊X^r⌋₊)^3))+
        (V.card:ℝ)*U.card^2*P.card^2*(W₀^2*(C/(1+X^e/2)^k)):= by
  obtain ⟨C,hC,hTail⟩ := bF179 k
  refine ⟨C,hC,?_⟩
  intro X M v r s e hX hM P U V K W₀ hW₀ β f hβ hU hV hτ
  have hM': 0< M:= by rw [hM]; exact Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hU': U⊆ Icc 1 ⌊X^r⌋₊:= fun j hj =>
    mem_Icc.mpr ⟨(hU j hj).1,Nat.le_floor (hU j hj).2.1⟩
  have hDiag:= bF298 hM' P U V _ hU' (fun q hq =>(hV q hq).1)
    W₀ hW₀ β f hβ (fun j hj =>(hU j hj).2.2) hτ
  have hTail':=(Complex.re_le_norm _).trans (hTail X M v r s e hX hM P U V W₀ hW₀ β f hβ hU hV)
  rw [Complex.sub_re] at hTail'
  dsimp only
  linarith only [hDiag,hTail']
end H1LowTail
end
end

section
noncomputable section
namespace H1Tail.TypeIII
theorem bF321 {σ:ℝ} (hσ: 0< σ) (A C:ℕ):
    ∃ K:ℝ,0< K∧ ∀ {x:ℝ},1≤ x→
      x^(1-σ)*(1+Real.log x)^C≤ K*x/(1+Real.log x)^A:= by
  let n:= A+C
  let d:ℝ:= σ/((n:ℝ)+1)
  let K:ℝ:=(1+d⁻¹)^n
  have hd: 0< d:= by dsimp only [d]; positivity
  have hK: 0< K:= by dsimp only [K]; positivity
  refine ⟨K,hK, ?_⟩
  intro x hx
  have hx₀: 0< x:= zero_lt_one.trans_le hx
  have hx₁: (1:ℝ)≤ x^d:= Real.one_le_rpow hx hd.le
  have hl:= Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog: Real.log x≤ x^d/d:=(le_div_iff₀ hd).mpr (by linarith)
  have hL: 0<1+Real.log x:= by linarith [Real.log_nonneg hx]
  have hbase: 1+Real.log x≤(1+d⁻¹)*x^d:= by
    simpa only [add_mul,one_mul,div_eq_mul_inv,mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg: d*(n:ℝ)≤ σ:= by
    change (σ/((n:ℝ)+1))*(n:ℝ)≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon: (x^d)^n≤ x^σ:= by
    have he: (x^d)^n= x^(d*(n:ℝ)):= by
      rw [Real.rpow_mul hx₀.le,Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow: (1+Real.log x)^n≤ K*x^σ:= by
    calc
      _≤((1+d⁻¹)*x^d)^n:= pow_le_pow_left₀ hL.le hbase n
      _= K*(x^d)^n:= by rw [mul_pow]
      _≤ _:= mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _= x^(1-σ)*(1+Real.log x)^n:= by
      simp only [n,pow_add]; ring
    _≤ x^(1-σ)*(K*x^σ):= mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _= K*x:= by
      have hp: x^(1-σ)*x^σ= x:= by
        rw [← Real.rpow_add hx₀,sub_add_cancel,Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)),hp]
end H1Tail.TypeIII
end
end

section
open Finset
open MathlibNt.bF1.LargeSieve.bF3
noncomputable section
namespace H1Tail.TypeIII
private theorem bF215 (e:ℕ): e+1≤(2:ℕ)^e:= by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
theorem bF333 {δ:ℝ} (hδ: 0< δ)
    {L:ℕ} (hL: 0< L) (hLinv: δ⁻¹≤(L:ℝ))
    {p:ℕ} (hp: 2≤ p) (e:ℕ):
    (e:ℝ)+1≤(L:ℝ)*((p^e:ℕ):ℝ)^δ:= by
  have hL₀: 0≤(L:ℝ):= Nat.cast_nonneg _
  have he: ((e/L:ℕ):ℝ)≤ δ*(e:ℝ):= by
    have hq: δ⁻¹*((e/L:ℕ):ℝ)≤(e:ℝ):= calc
      _≤(L:ℝ)*((e/L:ℕ):ℝ):=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _≤ _:= by exact_mod_cast
        (show L*(e/L)≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _= δ*(δ⁻¹*((e/L:ℕ):ℝ)):= by
        rw [← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul]
      _≤ _:= mul_le_mul_of_nonneg_left hq hδ.le
  have hh: e+1≤ L*(e/L+1):= Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2: ((e/L:ℕ):ℝ)+1≤(2:ℝ)^(e/L):= by
    exact_mod_cast bF215 (e/L)
  have hp': (2:ℝ)≤ p:= by exact_mod_cast hp
  calc
    _≤(L:ℝ)*(((e/L:ℕ):ℝ)+1):= by exact_mod_cast hh
    _≤(L:ℝ)*(2:ℝ)^(e/L):= mul_le_mul_of_nonneg_left h2 hL₀
    _=(L:ℝ)*(2:ℝ)^((e/L:ℕ):ℝ):= by rw [Real.rpow_natCast]
    _≤(L:ℝ)*(2:ℝ)^((e:ℝ)*δ):= mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _≤(L:ℝ)*(p:ℝ)^((e:ℝ)*δ):= mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _= _:= by rw [Real.rpow_mul (Nat.cast_nonneg p),Real.rpow_natCast,Nat.cast_pow]
theorem bF332 {δ:ℝ} {p:ℕ}
    (hp: (2:ℝ)≤(p:ℝ)^δ) (e:ℕ):
    (e:ℝ)+1≤((p^e:ℕ):ℝ)^δ:= by
  calc
    _≤(2:ℝ)^e:= by exact_mod_cast bF215 e
    _≤((p:ℝ)^δ)^e:= pow_le_pow_left₀ (by norm_num) hp e
    _= _:= by rw [Real.rpow_pow_comm (Nat.cast_nonneg p),Nat.cast_pow]
theorem bF353 (S: Finset ℕ) (f:ℕ→ ℕ) (δ:ℝ):
    (∏ p∈ S,(f p:ℝ)^δ)=((∏ p∈ S,f p:ℕ):ℝ)^δ:= by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]
theorem bF396 {δ:ℝ} (hδ: 0< δ):
    ∃ C:ℝ,0< C∧ ∀ n:ℕ,0< n→
      (fouvryTau 2 n:ℝ)≤ C*(n:ℝ)^δ:= by
  classical
  let L:ℕ:= ⌈δ⁻¹⌉₊
  let T:ℕ:= ⌈(2:ℝ)^δ⁻¹⌉₊
  have hLinv: δ⁻¹≤(L:ℝ):= Nat.le_ceil _
  have hL: 0< L:= Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁: (1:ℝ)≤(L:ℝ):= by exact_mod_cast (show 1≤ L from hL)
  have hT: (2:ℝ)≤(T:ℝ)^δ:= by
    have hceil: (2:ℝ)^δ⁻¹≤(T:ℝ):= Nat.le_ceil _
    calc
      (2:ℝ)=((2:ℝ)^δ⁻¹)^δ:= by
        rw [← Real.rpow_mul (by norm_num: (0:ℝ)≤2),
          inv_mul_cancel₀ hδ.ne',Real.rpow_one]
      _≤ _:= Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L:ℝ)^T,pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p:ℕ):= n.factorization p
  let w (p:ℕ):ℝ:= if p< T then (L:ℝ) else 1
  have hTau: (fouvryTau 2 n:ℝ)= ∏ p∈ n.primeFactors,((e p:ℝ)+1):= by
    rw [(bF58 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [bF231 (Nat.prime_of_mem_primeFactors hp),Nat.multichoose_eq]
    rw [show 2+n.factorization p-1= n.factorization p+1 by omega,
      Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one]
  have hsmallCard: (n.primeFactors.filter fun p => p< T).card≤ T:= by
    have hsub: (n.primeFactors.filter fun p => p< T)⊆ range T:=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall: (∏ p∈ n.primeFactors,w p)≤(L:ℝ)^T:= by
    dsimp only [w]
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p:ℕ) (hp: p∈ n.primeFactors):
      (e p:ℝ)+1≤ w p*((p^e p:ℕ):ℝ)^δ:= by
    by_cases hpT: p< T
    · simp only [w,if_pos hpT]
      exact bF333 hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w,if_neg hpT,one_mul]
      have hTp: (T:ℝ)≤(p:ℝ):= by exact_mod_cast (le_of_not_gt hpT: T≤ p)
      exact bF332
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod: (∏ p∈ n.primeFactors,p^e p)= n:= by
    simpa only [e,Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _= ∏ p∈ n.primeFactors,((e p:ℝ)+1):= hTau
    _≤ ∏ p∈ n.primeFactors,w p*((p^e p:ℕ):ℝ)^δ:=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _=(∏ p∈ n.primeFactors,w p)*(∏ p∈ n.primeFactors,((p^e p:ℕ):ℝ)^δ):= by
      rw [prod_mul_distrib]
    _≤(L:ℝ)^T*(∏ p∈ n.primeFactors,((p^e p:ℕ):ℝ)^δ):=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _= _:= by rw [bF353 n.primeFactors (fun p => p^e p) δ,hprod]
theorem bF250 (k:ℕ) {n:ℕ} (hn: n≠0):
    fouvryTau (k+1) n≤(fouvryTau 2 n)^k:= by
  induction k generalizing n with
  | zero => simp [bF94 hn]
  | succ k ih =>
    have hmono (d:ℕ) (hd: d∈ n.divisors): fouvryTau 2 d≤ fouvryTau 2 n:= by
      rw [bF117,bF117]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd),hn⟩
    rw [bF195]
    calc
      _≤ ∑ _d∈ n.divisors,(fouvryTau 2 n)^k:= by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _= n.divisors.card*(fouvryTau 2 n)^k:= by simp [nsmul_eq_mul]
      _= _:= by rw [← bF117,pow_succ,mul_comm]
theorem bF444 (k:ℕ) {δ:ℝ} (hδ: 0< δ):
    ∃ C:ℝ,0< C∧ ∀ n:ℕ,0< n→
      (fouvryTau k n:ℝ)≤ C*(n:ℝ)^δ:= by
  cases k with
  | zero =>
    refine ⟨1,zero_lt_one, ?_⟩
    intro n hn
    have hτ: fouvryTau 0 n≤1:= by
      rw [fouvryTau,pow_zero,ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁: (1:ℝ)≤(n:ℝ):= by exact_mod_cast (show 1≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n:ℝ)≤1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ:ℝ:= δ/((k:ℝ)+1)
    have hρ: 0< ρ:= by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := bF396 hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁: (1:ℝ)≤(n:ℝ):= by exact_mod_cast (show 1≤ n from hn)
    have hn₀: 0≤(n:ℝ):= Nat.cast_nonneg _
    have hρk: ρ*(k:ℝ)≤ δ:= by
      change (δ/((k:ℝ)+1))*(k:ℝ)≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0<(k:ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _≤(fouvryTau 2 n:ℝ)^k:= by exact_mod_cast bF250 k hn.ne'
      _≤(C*(n:ℝ)^ρ)^k:= pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _= C^k*(n:ℝ)^(ρ*(k:ℝ)):= by
        rw [mul_pow,Real.rpow_mul hn₀,Real.rpow_natCast]
      _≤ _:= mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem bF387 (k:ℕ) {A ε:ℝ} (hA: 0< A) (hε: 0< ε):
    ∃ C:ℝ,0< C∧ ∀ n:ℕ,0< n→
      (fouvryTau k n:ℝ)^A≤ C*(n:ℝ)^ε:= by
  obtain ⟨C,hC,hτ⟩ := bF444 k (div_pos hε hA)
  refine ⟨C^A,Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _≤(C*(n:ℝ)^(ε/A))^A:=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _= _:= by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n),div_mul_cancel₀ ε hA.ne']
theorem bF373 (B:ℕ) {δ:ℝ} (hδ: 0< δ):
    ∃ C:ℝ,0< C∧ ∀ {x:ℝ},1≤ x→(1+Real.log x)^B≤ C*x^δ:= by
  obtain ⟨C,hC,hbound⟩ := bF321 hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀: 0< x:= zero_lt_one.trans_le hx
  have hpow: x^(1-δ)*(C*x^δ)= C*x:= calc
    _= C*(x^(1-δ)*x^δ):= by ring
    _= _:= by rw [← Real.rpow_add hx₀,show 1-δ+δ=1 by ring,Real.rpow_one]
  have hb: x^(1-δ)*(1+Real.log x)^B≤ C*x:= by
    simpa only [pow_zero,div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem bF133 (k B:ℕ) {A ε K d:ℝ}
    (hA: 0< A) (hε: 0< ε) (hK: 0< K) (hd: 0≤ d):
    ∃ C:ℝ,0< C∧ ∀ {x:ℝ} (hx: 1≤ x) {n:ℕ} (hn: 0< n)
      (hcap: (n:ℝ)≤ K*x^d),
      (fouvryTau k n:ℝ)^A*(1+Real.log x)^B≤ C*x^ε:= by
  let δ:= ε/(d+1)
  have hδ: 0< δ:= div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩ := bF387 k hA hδ
  obtain ⟨L,hL,hlog⟩ := bF373 B hδ
  refine ⟨(C*K^δ)*L,by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀: 0< x:= zero_lt_one.trans_le hx
  have hbound: (fouvryTau k n:ℝ)^A≤(C*K^δ)*x^(d*δ):= calc
    _≤ C*(n:ℝ)^δ:= hτ n hn
    _≤ C*(K*x^d)^δ:=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _= _:= by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le,mul_assoc]
  have htotal: d*δ+δ= ε:= calc
    _= δ*(d+1):= by ring
    _= ε:= div_mul_cancel₀ _ (show d+1≠0 by linarith)
  have hln: 0≤(1+Real.log x)^B:= pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _≤((C*K^δ)*x^(d*δ))*(L*x^δ):= mul_le_mul hbound (hlog hx) hln (by positivity)
    _=((C*K^δ)*L)*(x^(d*δ)*x^δ):= by ring
    _= _:= by rw [← Real.rpow_add hx₀,htotal]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical
open MathlibNt.bF1.LargeSieve.bF3
namespace H1LowTail
theorem bF70 (S: Finset ℕ) {b:ℝ} (hb: 0≤ b)
    (h: ∀ n∈ S,0< n∧ (n:ℝ)≤ b): (S.card:ℝ)≤ b:= by
  have hSub: S⊆ Icc 1 ⌊b⌋₊:= fun n hn =>
    mem_Icc.mpr ⟨(h n hn).1,Nat.le_floor (h n hn).2⟩
  have hc: (S.card:ℝ)≤(⌊b⌋₊:ℕ):= by
    exact_mod_cast (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
  exact hc.trans (Nat.floor_le hb)
private theorem bF291 {X r:ℝ} (hX: 1< X) (hr: r≤1):
    bF41 ⌊X^r⌋₊≤1+ Real.log X:= by
  let S:= ⌊X^r⌋₊
  have hs:= MathlibNt.SieveTheory.bF115.bF345.bF335 S
  have hS: (S:ℝ)≤ X:=(Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans hX).le _)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le hr)
  change bF41 S≤ _
  have hlog: Real.log (S:ℝ)≤ Real.log X:= by
    by_cases hsz: S=0
    · simp only [hsz,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg hX.le
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsz)) hS
  exact (show bF41 S≤1+ Real.log (S:ℝ) from by
    simpa only [MathlibNt.SieveTheory.bF115.bF345.harmonicSum,bF41,
      one_div] using hs).trans (add_le_add (le_refl 1) hlog)
theorem bF258 {κ:ℝ} (hκ: 0< κ):
    ∃ B>0, ∀ (X M v r s:ℝ),1< X→ M= X^(1-v)→(0≤ v∧ v≤1/2)→
      0≤ s→ r+s≤5/9→ s≤ v-2*(κ/100)→
      ∀ (P U V: Finset ℕ) (W₀:ℝ),0≤ W₀→ ∀ (β f:ℕ→ ℝ),
      (∀ n∈ P,0< n∧ (n:ℝ)≤2*X^v∧ |β n| ≤ W₀)→
      (∀ j∈ U,0< j∧ (j:ℝ)≤ X^r∧ |f j| ≤1)→
      (∀ q∈ V,X^s≤(q:ℝ)∧ (q:ℝ)≤2*X^s)→
      let γ:= fun g:ℕ => Real.log (g:ℝ)/Real.log X
      let H:= fun g:ℕ => ⌊X^(v+2*(r-γ g)+(s+γ g)-1+κ/100)⌋₊
      let F:= bF36 M β f
      let G:= bF35 M (fun n =>(β n:ℂ)) (fun j =>(f j:ℂ)) H
      (bfiCellSum P U V (fun q i j n₁ n₂ => F q i j n₁ n₂-G q i j n₁ n₂)).re≤
        B*W₀^2*X^(1+v-s-κ/100):= by
  let e:= κ/100
  have he: 0< e:= by dsimp [e]; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (4/e)
  have hk': 4≤ e*(k:ℝ):= by
    linarith only [(div_le_iff₀ he).mp hk]
  obtain ⟨C,hC,hResidual⟩ := bF297 k
  obtain ⟨Cτ,hCτ,hTau⟩ := H1Tail.TypeIII.bF133 2 0 (A:=3) (ε:= e)
    (K:=10) (d:=1) (by norm_num) he (by norm_num) zero_le_one
  obtain ⟨CL,hCL,hLog⟩ := H1Tail.TypeIII.bF133 2 3 (A:=1) (ε:= e)
    (K:=1) (d:=0) (by norm_num) he (by norm_num) le_rfl
  let D:=10*Cτ+4*|bF4| * CL
  let E:=8*C*2^k
  have hD: 0< D:= by dsimp [D]; positivity
  have hE: 0< E:= by dsimp [E]; positivity
  refine ⟨D+E,add_pos hD hE, ?_⟩
  intro X M v r s hX hM hv hs hlevel hsep P U V W₀ hW₀ β f hP hU hV
  have hx: 0< X:= zero_lt_one.trans hX
  have hm: 1≤ M:= by
    rw [hM]
    exact Real.one_le_rpow hX.le (by linarith only [hv.2])
  have hXM: X^v*M= X:= by rw [hM, ← Real.rpow_add hx,show v+(1-v)=1 by ring,Real.rpow_one]
  have hXP: (P.card:ℝ)≤2*X^v:= bF70 P (by positivity)
    (fun n hn =>⟨(hP n hn).1,(hP n hn).2.1⟩)
  have hXU: (U.card:ℝ)≤ X^r:= bF70 U (by positivity)
    (fun j hj =>⟨(hU j hj).1,(hU j hj).2.1⟩)
  have hVpos (q:ℕ) (hq: q∈ V): 0< q:=
    Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx s).trans_le (hV q hq).1)
  have hXV: (V.card:ℝ)≤2*X^s:= bF70 V (by positivity)
    (fun q hq =>⟨hVpos q hq,(hV q hq).2⟩)
  have hMT: ((bF13 M).card:ℝ)≤5*M:= by
    simp only [bF13,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0≤3*M by positivity),hm]
  have hDiv (n:ℕ) (hn: n∈ P) (m:ℕ) (hmem: m∈ bF13 M):
      ((m*n+2).divisors.card:ℝ)^3≤ Cτ*X^e:= by
    have hmn: ((m*n+2:ℕ):ℝ)≤10*X:= by
      have hmb: (m:ℝ)≤4*M:= by
        have hceil:=(mem_Icc.mp hmem).2
        linarith only [(Nat.cast_le.mpr hceil: (m:ℝ)≤ ⌈3*M⌉₊),
          Nat.ceil_lt_add_one (show 0≤3*M by positivity),hm]
      push_cast
      calc
        _≤(4*M)*(2*X^v)+2:= add_le_add
          (mul_le_mul hmb (hP n hn).2.1 (Nat.cast_nonneg _) (by positivity)) (le_refl 2)
        _=8*(X^v*M)+2:= by ring
        _=8*X+2:= by rw [hXM]
        _≤ _:= by linarith only [hX]
    simpa only [bF117,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,pow_zero,mul_one] using
      hTau hX.le (show 0< m*n+2 by omega) (by simpa only [Real.rpow_one] using hmn)
  have hHarm: (bF41 ⌊X^r⌋₊)^3≤ CL*X^e:= by
    have hLogX: (1+Real.log X)^3≤ CL*X^e:= by
      simpa only [bF117,Nat.divisors_one,card_singleton,Nat.cast_one,Real.one_rpow,one_mul]
        using hLog hX.le Nat.one_pos (by simp)
    exact (pow_le_pow_left₀ (bF273 _)
      (bF291 hX (by linarith only [hlevel,hs])) _).trans hLogX
  have hInv: ∑ q∈ V,1/(q:ℝ)≤2:= calc
    _≤ ∑ _q∈ V,1/X^s:= sum_le_sum fun q hq =>
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx s) (hV q hq).1
    _=(V.card:ℝ)/X^s:= by simp only [sum_const,nsmul_eq_mul,mul_one_div]
    _≤ _:= by
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx s)).mpr hXV
  have hHarm₀: 0≤(bF41 ⌊X^r⌋₊)^3:= pow_nonneg (bF273 _) _
  have hDiag: (P.card:ℝ)*((bF13 M).card:ℝ)*(Cτ*X^e)+
      (P.card:ℝ)*(M*|bF4|)*
        ((∑ q∈ V,1/(q:ℝ))*(bF41 ⌊X^r⌋₊)^3)≤ D*X^(1+e):= by
    calc
      _≤(2*X^v)*(5*M)*(Cτ*X^e)+
          (2*X^v)*(M*|bF4|)*(2*(CL*X^e)):= by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul hXP hMT (Nat.cast_nonneg _) (by positivity)) (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hXP (by positivity))
            (mul_le_mul hInv hHarm hHarm₀ (by norm_num))
            (mul_nonneg (sum_nonneg fun _ _ => by positivity) hHarm₀) (by positivity)
      _= D*((X^v*M)*X^e):= by dsimp [D]; ring
      _= _:= by rw [hXM,Real.rpow_add hx,Real.rpow_one]
  have hBoxes: (V.card:ℝ)*U.card^2*P.card^2≤8*X^(3:ℝ):= by
    calc
      _≤(2*X^s)*(X^r)^2*(2*X^v)^2:= by gcongr
      _=8*X^(s+r+r+v+v):= by rw [pow_two,pow_two]; simp only [Real.rpow_add hx]; ring
      _≤ _:= mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX.le (by linarith only [hlevel,hs,hv.2])) (by norm_num)
  have hDenom: X^(4:ℝ)≤(1+X^e/2)^k*(2:ℝ)^k:= calc
    _≤ X^(e*(k:ℝ)):= Real.rpow_le_rpow_of_exponent_le hX.le hk'
    _=(X^e)^k:= by rw [Real.rpow_mul hx.le,Real.rpow_natCast]
    _≤ _:= by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hFreq: C/(1+X^e/2)^k≤(C*2^k)/X^(4:ℝ):= by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left hDenom hC.le).trans_eq (by ring)
  have hOmitted: (V.card:ℝ)*U.card^2*P.card^2*(W₀^2*(C/(1+X^e/2)^k))≤ E*W₀^2:= by
    calc
      _≤(8*X^(3:ℝ))*(W₀^2*((C*2^k)/X^(4:ℝ))):= by gcongr
      _≤(8*X^(4:ℝ))*(W₀^2*((C*2^k)/X^(4:ℝ))):= by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX.le (show (3:ℝ)≤4 by norm_num)) (by norm_num))
          (by positivity)
      _= _:= by dsimp [E]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (4:ℝ))] <;> ring
  have hBase: 1+e≤1+v-s-e:= by dsimp [e]; linarith only [hsep]
  have hOne: 1≤ X^(1+e):= Real.one_le_rpow hX.le (by linarith only [he])
  dsimp only
  apply (hResidual X M v r s e hX hM P U V (Cτ*X^e) W₀ hW₀ β f
    (fun n hn =>(hP n hn).2.2) hU (fun q hq =>⟨hVpos q hq,(hV q hq).2⟩) hDiv).trans
  calc
    _≤ W₀^2*(D*X^(1+e))+ E*W₀^2:=
      add_le_add (mul_le_mul_of_nonneg_left hDiag (sq_nonneg _)) hOmitted
    _≤ W₀^2*(D*X^(1+e))+(E*W₀^2)*X^(1+e):=
      add_le_add (le_refl _) (le_mul_of_one_le_right (by positivity) hOne)
    _=(D+E)*W₀^2*X^(1+e):= by ring
    _≤ _:= mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX.le hBase) (by positivity)
private theorem bF238 (P: Finset ℕ) (β:ℕ→ ℝ) (d:ℕ)
    {W:ℝ} (hW: 0≤ W) (hβ: ∀ n∈ P, |β n| ≤ W):
    |coprimeMass P β d| ≤(P.card:ℝ)*W:= by
  unfold coprimeMass
  calc
    _≤ ∑ n∈ P, |if n.Coprime d then β n else 0| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le P (fun n => if n.Coprime d then β n else 0)
    _≤ ∑ _n∈ P,W:= by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact hβ n hn
      · simpa only [abs_zero] using hW
    _= _:= by simp only [sum_const,nsmul_eq_mul]
theorem bF361 (P D: Finset ℕ) (β f:ℕ→ ℝ) (a:ℤ)
    {W I K:ℝ} (hW: 0≤ W) (hI: 0≤ I) (hK: 0≤ K)
    (hβ: ∀ n∈ P, |β n| ≤ W)
    (hD: ∀ d∈ D,0< d∧ |f d| ≤1∧ 1/(d.totient:ℝ)≤ I∧ (d.divisors.card:ℝ)≤ K)
    (hτ: ∀ d∈ D, ∀ j∈ D,((d*j).divisors.card:ℝ)≤ K):
    bF49 P D β f a+2*bF50 P D β f a≤
      (D.card:ℝ)^2*(3*((P.card:ℝ)*W)^2*I*K):= by
  let A:=(P.card:ℝ)*W
  have hA: 0≤ A:= by dsimp [A]; positivity
  have hMass (d:ℕ): |coprimeMass P β d| ≤ A:= bF238 P β d hW hβ
  have hMass' (d:ℕ): coprimeMass P (fun n => |β n|) d≤ A:=
    (le_abs_self _).trans (bF238 P (fun n => |β n|) d hW
      (fun n hn => by simpa only [abs_abs] using hβ n hn))
  let D':= bF21 D a
  have hSub: D'⊆ D:= filter_subset _ _
  have hTerm (d:ℕ) (hd: d∈ D') (j:ℕ) (hj: j∈ D'):
      |bF56 P β f d j| *((d*j).divisors.card:ℝ)+
        2*(|bF61 P β f d j| * coprimeMass P (fun n => |β n|) d*
          (j.divisors.card:ℝ))≤3*A^2*I*K:= by
    obtain ⟨hdp,hfd,_,_⟩ := hD d (hSub hd)
    obtain ⟨hjp,hfj,hφj,hτj⟩ := hD j (hSub hj)
    have hφd: 1/(d.totient:ℝ)≤1:= by
      apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hdp)).mpr
      simpa only [one_mul] using (show (1:ℝ)≤ d.totient by
        exact_mod_cast Nat.totient_pos.mpr hdp)
    have hτdj:= hτ d (hSub hd) j (hSub hj)
    have hPosMass: 0≤ coprimeMass P (fun n => |β n|) d:= by
      unfold coprimeMass
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hInvAbs (u:ℕ): |((u.totient:ℝ)⁻¹)| =(u.totient:ℝ)⁻¹:=
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hu: |bF56 P β f d j| ≤ I*A*A:= calc
      _=(|f d| * |f j| *(1/(d.totient:ℝ))*(1/(j.totient:ℝ)))*
          |coprimeMass P β d| * |coprimeMass P β j| := by
        simp only [bF56,div_eq_mul_inv,mul_inv,abs_mul,hInvAbs,one_mul] <;> ring
      _≤(1*1*1*I)*A*A:= by gcongr <;> first | assumption | exact hMass _
      _= _:= by ring
    have hv: |bF61 P β f d j| ≤ I*A:= calc
      _=(|f d| * |f j| *(1/(j.totient:ℝ)))* |coprimeMass P β j| := by
        simp only [bF61,div_eq_mul_inv,abs_mul,hInvAbs,one_mul]
      _≤(1*1*I)*A:= by gcongr <;> first | assumption | exact hMass _
      _= _:= by ring
    calc
      _≤(I*A*A)*K+2*((I*A)*A*K):= by
        apply add_le_add (mul_le_mul hu hτdj (Nat.cast_nonneg _) (by positivity))
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul hv (hMass' d) hPosMass (by positivity))
          hτj (Nat.cast_nonneg _) (by positivity)
      _= _:= by ring
  change bF49 P D β f a+2*bF50 P D β f a≤ _
  simp only [bF49,bF50,mul_sum, ← sum_add_distrib]
  calc
    _≤ ∑ _d∈ D', ∑ _j∈ D',3*A^2*I*K:=
      sum_le_sum fun d hd => sum_le_sum fun j hj => hTerm d hd j hj
    _=(D'.card:ℝ)^2*(3*A^2*I*K):= by simp only [sum_const,nsmul_eq_mul]; ring
    _≤ _:= mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hSub) 2) (by positivity)
theorem bF334 {κ:ℝ} (hκ: 0< κ):
    ∃ C>0, ∀ (X v r s:ℝ),1< X→ r+s≤5/9→ v+r+s≤1-2*(κ/100)→
      ∀ (P U V: Finset ℕ) (W:ℝ),0≤ W→ ∀ (β f:ℕ→ ℝ),
      (∀ n∈ P,0< n∧ (n:ℝ)≤2*X^v∧ |β n| ≤ W)→
      (∀ i∈ U,X^r/2≤(i:ℝ)∧ (i:ℝ)≤ X^r∧ |f i| ≤1)→
      (∀ q∈ V,X^s≤(q:ℝ)∧ (q:ℝ)≤2*X^s)→
      (∑ q∈ V,(bF49 P (U.image (q*·)) β (fun d => f (d/q)) (-2)+
        2*bF50 P (U.image (q*·)) β (fun d => f (d/q)) (-2)))≤
        C*W^2*X^(1+v-s-κ/100):= by
  let e:= κ/100
  let p:= e/2
  have hp: 0< p:= by dsimp [e,p]; positivity
  obtain ⟨K,hK,hTau⟩ := H1Tail.TypeIII.bF133 2 0 (A:=1) (ε:= p)
    (K:=4) (d:=2) (by norm_num) hp (by norm_num) (by norm_num)
  refine ⟨48*K^2,by positivity,?_⟩
  intro X v r s hX hLevel hWidth P U V W hW β f hP hU hV
  have hx: 0< X:= zero_lt_one.trans hX
  let I:=2*K*X^p/X^(r+s)
  let L:= K*X^p
  have hI: 0≤ I:= by dsimp [I]; positivity
  have hL: 0≤ L:= by dsimp [L]; positivity
  have hTau' (d:ℕ) (hd: 0< d) (hcap: (d:ℝ)≤4*X^2):
      (d.divisors.card:ℝ)≤ L:= by
    simpa only [L,bF117,Real.rpow_one,Real.rpow_two,pow_zero,mul_one] using
      hTau hX.le hd (by simpa only [Real.rpow_two] using hcap)
  have hBound {d:ℕ} (hd: (d:ℝ)≤2*X^(r+s)): (d:ℝ)≤2*X:= by
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX.le (show r+s≤1 by linarith only [hLevel])
  have hPcard: (P.card:ℝ)≤2*X^v:= bF70 P (by positivity)
    (fun n hn =>⟨(hP n hn).1,(hP n hn).2.1⟩)
  have hUcard: (U.card:ℝ)≤ X^r:= bF70 U (by positivity)
    (fun i hi =>⟨Nat.cast_pos.mp ((by positivity: 0< X^r/2).trans_le (hU i hi).1),(hU i hi).2.1⟩)
  have hVcard: (V.card:ℝ)≤2*X^s:= bF70 V (by positivity)
    (fun q hq =>⟨Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx s).trans_le (hV q hq).1),(hV q hq).2⟩)
  have hRow (q:ℕ) (hq: q∈ V):
      bF49 P (U.image (q*·)) β (fun d => f (d/q)) (-2)+
        2*bF50 P (U.image (q*·)) β (fun d => f (d/q)) (-2)≤
        (X^r)^2*(3*((2*X^v)*W)^2*I*L):= by
    let D:= U.image (q*·)
    have hqp: 0< q:= Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx s).trans_le (hV q hq).1)
    have hD (d:ℕ) (hd: d∈ D):
        0< d∧ X^(r+s)/2≤(d:ℝ)∧ (d:ℝ)≤2*X:= by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have hip:= Nat.cast_pos.mp ((by positivity: 0< X^r/2).trans_le (hU i hi).1)
      refine ⟨Nat.mul_pos hqp hip,?_,hBound ?_⟩
      · rw [Real.rpow_add hx,Nat.cast_mul]
        calc
          X^r*X^s/2= X^s*(X^r/2):= by ring
          _≤ _:= mul_le_mul (hV q hq).1 (hU i hi).1 (by positivity) (Nat.cast_nonneg _)
      · rw [Real.rpow_add hx,Nat.cast_mul]
        calc
          _≤(2*X^s)*X^r:= mul_le_mul (hV q hq).2 (hU i hi).2.1 (Nat.cast_nonneg _) (by positivity)
          _= _:= by ring
    have hCard: (D.card:ℝ)≤ X^r:=(Nat.cast_le.mpr card_image_le).trans hUcard
    apply (bF361 P D β (fun d => f (d/q)) (-2) hW hI hL
      (fun n hn =>(hP n hn).2.2) ?_ ?_).trans
    · have hMass: (P.card:ℝ)*W≤(2*X^v)*W:= mul_le_mul_of_nonneg_right hPcard hW
      gcongr
    · intro d hd
      obtain ⟨hdp,hdlo,hdhi⟩ := hD d hd
      have hτ: (d.divisors.card:ℝ)≤ L:= hTau' d hdp (hdhi.trans (by nlinarith [sq_nonneg (X-1)]))
      refine ⟨hdp,?_,?_,hτ⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        simpa only [Nat.mul_div_cancel_left i hqp] using (hU i hi).2.2
      · have hφ: (d:ℝ)≤(d.totient:ℝ)*(d.divisors.card:ℝ):= by
          exact_mod_cast (show d≤ d.totient*d.divisors.card from by
            simpa only [bF117] using bF106 d)
        calc
          _≤(d.divisors.card:ℝ)/d:=
            (div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hdp) (by exact_mod_cast hdp)).mpr
              (by simpa only [one_mul,mul_one,mul_comm] using hφ)
          _≤ L/d:= div_le_div_of_nonneg_right hτ (Nat.cast_nonneg _)
          _≤ L/(X^(r+s)/2):= div_le_div_of_nonneg_left hL (by positivity) hdlo
          _= I:= by dsimp [I,L]; ring
    · intro d hd j hj
      apply hTau' _ (Nat.mul_pos (hD d hd).1 (hD j hj).1)
      rw [Nat.cast_mul]
      exact (mul_le_mul (hD d hd).2.2 (hD j hj).2.2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _≤ ∑ _q∈ V,(X^r)^2*(3*((2*X^v)*W)^2*I*L):= sum_le_sum hRow
    _=(V.card:ℝ)*((X^r)^2*(3*((2*X^v)*W)^2*I*L)):= by simp only [sum_const,nsmul_eq_mul]
    _≤(2*X^s)*((X^r)^2*(3*((2*X^v)*W)^2*I*L)):= mul_le_mul_of_nonneg_right hVcard (by positivity)
    _=(48*K^2)*W^2*X^(2*v+r+e):= by
      dsimp [I,L]
      have hexp: 2*v+r+e=(v+v+r+r+s+p+p)-(r+s):= by dsimp [p]; ring
      rw [hexp,Real.rpow_sub hx]
      simp only [Real.rpow_add hx]
      ring
    _≤ _:= mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX.le
      (by dsimp [e]; linarith only [hWidth])) (by positivity)
end H1LowTail
end
end


section
noncomputable section
open Finset TwinH2.bF23
open MathlibNt.bF1.LargeSieve.bF3
open scoped BigOperators Classical
namespace H1LowTail
end H1LowTail
end
end
namespace OuterBand

open Filter Finset Real H1LowTail TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
open scoped Classical Topology BigOperators FourierTransform
private theorem bF390 (T B U V: Finset ℕ) (f g a β:ℕ→ℝ)
    (hV: ∀ q∈V,0<q) (hOdd: ∀ q∈V,∀ i∈U,Int.gcd (-2) (q*i:ℕ)=1):
    let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
    (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n)))=
      ∑ q∈V,f q*signedError T B (U.image (q*·)) a β (fun d=>g (d/q)) (-2):= by
  classical
  intro D
  have hCong (m n d:ℕ): Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2)↔ d∣m*n+2:= by
    constructor
    · intro h
      have h': (d:ℤ)∣((m*n+2:ℕ):ℤ):= by
        simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
          dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
      exact_mod_cast h'
    · intro h
      have h': (d:ℤ)∣((m*n+2:ℕ):ℤ):= by exact_mod_cast h
      apply Int.modEq_iff_dvd.mpr
      apply dvd_neg.mp
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
  have hD (d:ℕ): (∑ m∈T,∑ n∈B,a m*β n*D d (m*n))=
      bF125 T B a β (-2) d:= by
    have hAtom (m n:ℕ): a m*β n*D d (m*n)=
        (if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then a m*β n else 0) -
          (if (m*n).Coprime d then a m*β n else 0)/(d.totient:ℝ):= by
      simp only [D,hCong,div_eq_mul_inv]
      split_ifs <;> ring
    unfold bF125
    simp_rw [hAtom,sum_sub_distrib,← sum_div]
  let F (mn qi:ℕ×ℕ):= a mn.1*β mn.2*(f qi.1*g qi.2*D (qi.1*qi.2) (mn.1*mn.2))
  calc
    _= ∑ mn∈T×ˢB,∑ qi∈V×ˢU,F mn qi:= by simp only [F,sum_product,mul_sum]
    _= ∑ qi∈V×ˢU,∑ mn∈T×ˢB,F mn qi:= sum_comm
    _= _:= by
      rw [sum_product]
      refine sum_congr rfl fun q hq => ?_
      have hFilter: bF21 (U.image (q*·)) (-2)= U.image (q*·):=
        filter_eq_self.mpr fun _ hd => by
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
          exact hOdd q hq i hi
      rw [signedError,hFilter,mul_sum,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (hV q hq) he)]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_div_cancel_left i (hV q hq),← hD]
      simp only [F,sum_product,mul_sum]
      exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring

private theorem cutoff_mass:
    bF4=
      ((𝓕 (fun u:ℝ=>((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ))) (0:ℝ)).re:= by
  have hb: (⇑bF26:ℝ→ℂ)=
      fun u =>((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ):= by
    funext u
    simp only [bF85,bF69,dyadicBump]
  simp only [bF4,SchwartzMap.fourier_coe,hb]

theorem outer:
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ v s:ℝ,0≤v→ v≤1/2→0≤ s→ s≤v-2*(ε/100)→
  ∀ (V T B:Finset ℕ)(f a β:ℕ→ ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  let M:=x^(1-v);
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧|β n|≤w)→
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let Z:=∑ q∈V,∑ n∈B,∑ k∈B,β n*β k*z₀ q q n k;
  (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,f q*D q (m*n)))^2≤
  ((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(C*w^2*x^(1+v-s)/(log x)^A+Z):= by
  intro ε hε A
  let δ:ℝ:= ε/100
  have hε₀: 0< ε/100:= div_pos hε (by norm_num)
  have hδ: 0< δ:= hε₀
  obtain ⟨J,hJ,hSquare⟩ := bF153
  obtain ⟨B₀,hB₀,hTail⟩ := bF258 hε
  obtain ⟨P₀,hP₀,hPrincipal⟩ := bF334 hε
  have hLog:=(isLittleO_log_rpow_rpow_atTop (A:ℝ) hδ).bound (show (0:ℝ)<1 by norm_num)
  refine ⟨B₀+J*P₀,by positivity,?_⟩
  filter_upwards [hLog,eventually_ge_atTop (16:ℝ)] with x hLog hx
  dsimp only
  intro v s hv₀ hv hs hSep V T B f a β w hw hV hT hB
  have hx₁: 1<x:= by linarith only [hx]
  have hx₀:= zero_lt_one.trans hx₁
  let M:= x^(1-v)
  have hM: 0<M:= by dsimp [M]; positivity
  have hLevel: 0+s≤5/9:= by linarith only [hSep,hv,hε₀]
  have hWidth: v+0+s≤1-2*(ε/100):= by linarith only [hSep,hv]
  let U: Finset ℕ:= {1}
  let g:ℕ→ ℝ:= fun _ =>1
  have hVs (q:ℕ) (hq: q∈V): x^s≤(q:ℝ)∧ (q:ℝ)≤2*x^s:=
    ⟨(hV q hq).1,(hV q hq).2.1⟩
  have hVpos (q:ℕ) (hq: q∈V): 0<q:=
    Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ s).trans_le (hV q hq).1)
  have hOdd (q:ℕ) (hq: q∈V) (i:ℕ) (hi: i∈U): Int.gcd (-2) (q*i:ℕ)=1:= by
    obtain rfl: i=1:= mem_singleton.mp hi
    rw [mul_one]
    change (2:ℕ).Coprime q
    exact (hV q hq).2.2.symm
  have hBn (n:ℕ) (hn: n∈B): 0<n∧ (n:ℝ)≤2*x^v∧ |β n|≤w:=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ v).trans_le (hB n hn).1),(hB n hn).2⟩
  have hSu: T⊆ bF13 M:= by
    intro m hm
    refine mem_Icc.mpr ⟨Nat.zero_le _,?_⟩
    exact Nat.cast_le.mp ((hT m hm).2.trans ((by linarith only [hM]: 2*M≤3*M).trans (Nat.le_ceil _)))
  have hMaj (m:ℕ) (hm: m∈T): 1≤ bF5 M m:=
    (bF362 hM (hT m hm)).ge
  have hCauchy:= bF140 M V T B U f a β g (-2)
    hSu (fun m _ => bF209 M m) hMaj
  have hSmooth:= hSquare M hM B U V β g (-2) hVpos
    (by simp [U]) hOdd
  have hPrin:= hPrincipal x v 0 s hx₁ hLevel hWidth B U V w hw β g hBn
    (by norm_num [U,g,rpow_zero]) hVs
  let γ (d:ℕ):= log (d:ℝ)/log x
  let H (d:ℕ):= ⌊x^(v+2*(0-γ d)+(s+γ d)-1+ε/100)⌋₊
  have hHead: H 1=0:= by
    apply Nat.floor_eq_zero.mpr
    apply rpow_lt_one_of_one_lt_of_neg hx₁
    simp only [γ,Nat.cast_one,log_one,zero_div,sub_zero,mul_zero,add_zero]
    linarith only [hWidth,hε₀]
  have hFreqZero (q n k:ℕ): bF59 M (-2) (q*1) (q*1) n k 0=0:= by
    simp [bF59,bF28]
  let F:= bF36 M β g
  let G:= bF35 M (fun n =>(β n:ℂ)) (fun u =>(g u:ℂ)) H
  have hG (q n k:ℕ): G q 1 1 n k=0:= by
    simp only [G,bF35,Nat.gcd_self,hHead,Nat.cast_zero,neg_zero,
      Icc_self,sum_singleton,hFreqZero,mul_zero,ite_self]
  have hP: (bfiCellSum B U V F).re≤ B₀*w^2*x^(1+v-s-δ):= by
    have hBound:= hTail x M v 0 s hx₁ rfl ⟨hv₀,hv⟩ hs hLevel hSep B U V w hw β g hBn
      (by simp [U,g,rpow_zero]) hVs
    change (bfiCellSum B U V (fun q i j n k => F q i j n k - G q i j n k)).re≤ _ at hBound
    simpa only [bfiCellSum,U,sum_singleton,hG,sub_zero] using hBound
  let Z:= ∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β n*β k*bF12 M (q*i) (q*j) n k
  let E:= ∑ q∈V,(bF49 B (U.image (q*·)) β (fun d => g (d/q)) (-2)+
    2*bF50 B (U.image (q*·)) β (fun d => g (d/q)) (-2))
  change _≤(bfiCellSum B U V F).re+ Z+ J*E at hSmooth
  change E≤ P₀*w^2*x^(1+v-s-δ) at hPrin
  have hLog': (log x)^A≤x^δ:= by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx₁).le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _),one_mul] using hLog
  have hScale: (B₀+J*P₀)*w^2*x^(1+v-s-δ)≤(B₀+J*P₀)*w^2*x^(1+v-s)/(log x)^A:= by
    rw [rpow_sub hx₀,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (rpow_nonneg hx₀.le (1+v-s)) (pow_pos (log_pos hx₁) _) hLog')
      (show 0≤(B₀+J*P₀)*w^2 by positivity)
  have hEstimate:= hCauchy.trans (mul_le_mul_of_nonneg_left hSmooth (by positivity))
  have hc: (bfiCellSum B U V F).re+ Z+ J*E≤(B₀+J*P₀)*w^2*x^(1+v-s)/(log x)^A+ Z:= by
    calc
      _≤ B₀*w^2*x^(1+v-s-δ)+ Z+ J*(P₀*w^2*x^(1+v-s-δ)):=
        add_le_add (add_le_add hP (le_refl Z)) (mul_le_mul_of_nonneg_left hPrin hJ.le)
      _=(B₀+J*P₀)*w^2*x^(1+v-s-δ)+ Z:= by ring
      _≤ _:= add_le_add hScale (le_refl Z)
  have hh:= hEstimate.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [← bF390 T B U V f g a β hVpos hOdd] at hh
  simpa only [U,g,Z,M,sum_singleton,mul_one,one_mul,bF12,bF116,cutoff_mass]
    using hh

end OuterBand

end
end bF169

section
open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform

/- Complete true outer-only bound, exact old #206.H2; no conditional dispersion input. -/
theorem outerOnlyA3:
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ v s:ℝ,0≤v→ v≤1/2→0≤ s→ s≤v-2*(ε/100)→
  ∀ (V T B:Finset ℕ)(f a β:ℕ→ ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  let M:=x^(1-v);
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧|β n|≤w)→
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let Z:=∑ q∈V,∑ n∈B,∑ k∈B,β n*β k*z₀ q q n k;
  (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,f q*D q (m*n)))^2≤
  ((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(C*w^2*x^(1+v-s)/(log x)^A+Z):=
  bF169.OuterBand.outer


end



/-!
Use the two dispersion estimates with inner modulus one.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace bF1.Mertens
end bF1.Mertens
namespace bF0.bF39
end bF0.bF39
namespace H1LowTail
end H1LowTail
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.bF1.LargeSieve.bF3
end MathlibNt.bF1.LargeSieve.bF3
namespace MathlibNt.SieveTheory.bF115
end MathlibNt.SieveTheory.bF115
namespace TwinH2.Linnik
end TwinH2.Linnik

section
namespace bF1.Mertens
open Finset Real
private def primesUpTo (x:ℕ): Finset ℕ:=
  (range (x+1)).filter Nat.Prime
@[simp]
theorem bF196 {p x:ℕ}: p∈ primesUpTo x↔ p.Prime∧ p≤ x:= by
  simp [primesUpTo,and_comm]
end bF1.Mertens
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace bF0.bF39
open ArithmeticFunction
private def truncateLE {R: Type*} [Zero R] (a: ArithmeticFunction R)
    (cutoff: Nat): ArithmeticFunction R:=
  ⟨fun n => if n <= cutoff then a n else 0,by simp⟩
@[simp]
theorem bF137 {R: Type*} [Zero R]
    (a: ArithmeticFunction R) (cutoff n: Nat):
    truncateLE a cutoff n= if n <= cutoff then a n else 0:= rfl
private def moebiusHead (v: Nat): ArithmeticFunction Real:=
  truncateLE (ArithmeticFunction.moebius: ArithmeticFunction Real) v
end bF0.bF39
end
end

section
noncomputable section
open Finset Filter
open bF1.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
private def bF10 (x:ℝ):ℝ:=
  x^(1/ Real.log (Real.log x))
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset Filter
open bF1.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.bF1.LargeSieve.bF3
open scoped Topology
namespace H1Tail.TypeIII
private def bF8 (z:ℝ):ℕ:=
  ∏ p∈(primesUpTo ⌊z⌋₊).filter (fun p:ℕ =>(p:ℝ)< z),p
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction bF0.bF39
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def bF14 (y:ℕ) (j: Fin 6): List (ArithmeticFunction ℝ):=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ: ArithmeticFunction ℝ) ++[ArithmeticFunction.log]

theorem bF100 (y:ℕ) (j: Fin 6):
    (bF14 y j).length=2*(j.val+1):= by
  simp only [bF14,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction bF0.bF39
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII

theorem bF87
    (fs: List (ArithmeticFunction ℝ)) {m:ℕ} (hm: 0< m)
    {L:ℝ} (hL: 0≤ L) (hfs: ∀ f∈ fs, ∀ d:ℕ,d∣ m→ ‖f d‖ ≤ L):
    ‖fs.prod m‖ ≤(L*(m.divisors.card:ℝ))^fs.length:= by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil,List.length_nil,pow_zero,ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard: m.divisorsAntidiagonal.card= m.divisors.card:= by
        rw [← Nat.map_div_right_divisors,card_map]
      rw [List.prod_cons,ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _≤ ∑ _v∈ m.divisorsAntidiagonal,L*(L*(m.divisors.card:ℝ))^fs.length:= by
          apply sum_le_sum
          intro v hv
          have hleft:=(Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright:=(Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr: 0< v.2:= Nat.pos_of_dvd_of_pos hright hm
          have hsub: v.2.divisors⊆ m.divisors:= Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow: (L*(v.2.divisors.card:ℝ))^fs.length≤
              (L*(m.divisors.card:ℝ))^fs.length:=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound:= ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _= _:= by
          rw [sum_const,nsmul_eq_mul,hcard,List.length_cons,pow_succ]
          ring

theorem bF99 (y:ℕ) (j: Fin 6)
    {f: ArithmeticFunction ℝ} (hf: f∈ bF14 y j)
    {X:ℝ} (hX: 1≤ X) {d:ℕ} (hd: 0< d) (hdX: (d:ℝ)≤ X):
    ‖f d‖ ≤1+ Real.log X:= by
  have hL: 1≤1+ Real.log X:= by linarith [Real.log_nonneg hX]
  simp only [bF14,List.mem_append,List.mem_replicate,
    List.mem_singleton,or_assoc] at hf
  rcases hf with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead,bF137]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply,Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:= d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one,norm_one] using hL
  · rw [ArithmeticFunction.log_apply,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII

theorem bF57 (z:ℝ):
    (bF8 z).primeFactors=
      (bF1.Mertens.primesUpTo ⌊z⌋₊).filter (fun p:ℕ =>(p:ℝ)< z):= by
  exact Nat.primeFactors_prod fun p hp =>(bF1.Mertens.bF196.mp (mem_filter.mp hp).1).1

theorem bF37 {z:ℝ} {n p:ℕ}
    (hn: n.Coprime (bF8 z)) (hp: p.Prime) (hd: p∣ n):
    z≤(p:ℝ):= by
  by_contra! h
  have hmem: p∈(bF8 z).primeFactors:= by
    rw [bF57]
    exact mem_filter.mpr
      ⟨bF1.Mertens.bF196.mpr ⟨hp,Nat.le_floor h.le⟩,h⟩
  have hg:= Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
  rw [show n.gcd (bF8 z)=1 from hn] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

private theorem bF128 (P: Finset ℕ) (f:ℕ→ ℕ) (a:ℝ):
    (∏ p∈ P,((f p:ℕ):ℝ)^a)=((∏ p∈ P,f p:ℕ):ℝ)^a:= by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]

theorem bF88 {x:ℝ} (hx: 2≤ x) (hlog: 1< Real.log x)
    {n:ℕ} (hn: n≠0) (hnx: (n:ℝ)≤2*x)
    (hrough: ∀ p∈ n.primeFactors,bF10 x≤(p:ℝ)):
    (n.divisors.card:ℝ)≤(Real.log x)^2:= by
  let a:= Real.log (Real.log x)/ Real.log x
  have hx₀: 0< x:= by linarith
  have hlog₀: 0< Real.log x:= zero_lt_one.trans hlog
  have hll₀: 0< Real.log (Real.log x):= Real.log_pos hlog
  have ha: 0≤ a:= div_nonneg hll₀.le hlog₀.le
  have hz: (bF10 x)^a= Real.exp 1:= by
    rw [bF10,Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow: x^a= Real.log x:= by
    have heq: Real.log x* a= Real.log (Real.log x):= by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀,heq,Real.exp_log hlog₀]
  have hlocal (p:ℕ) (hp: p∈ n.primeFactors):
      ((n.factorization p:ℕ):ℝ)+1≤((p^n.factorization p:ℕ):ℝ)^a:= by
    have hp₂: (2:ℝ)≤(p:ℝ)^a:= calc
      _≤ Real.exp 1:= by simpa only [add_comm,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
      _≤ _:= hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m:= n.factorization p
    change (m:ℝ)+1≤((p^m:ℕ):ℝ)^a
    have htwo (k:ℕ): (k:ℝ)+1≤(2:ℝ)^k:= by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith [Nat.cast_nonneg (α:= ℝ) k]
    calc
      _≤(2:ℝ)^m:= htwo m
      _≤((p:ℝ)^a)^m:= pow_le_pow_left₀ (by norm_num) hp₂ m
      _= _:= by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a,Real.rpow_mul (Nat.cast_nonneg p),Real.rpow_natCast]
  have hprod: (∏ p∈ n.primeFactors,p^n.factorization p)= n:= by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _= ∏ p∈ n.primeFactors,(((n.factorization p:ℕ):ℝ)+1):= by
      rw [Nat.card_divisors hn,Nat.cast_prod]
      simp only [Nat.cast_add,Nat.cast_one]
    _≤ ∏ p∈ n.primeFactors,((p^n.factorization p:ℕ):ℝ)^a:=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _=(n:ℝ)^a:= by rw [bF128,hprod]
    _≤(x*x)^a:=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _= _:= by rw [Real.mul_rpow hx₀.le hx₀.le,hxpow,pow_two]
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset ArithmeticFunction bF0.bF39 H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def bF135 (P:ℕ) (F: ArithmeticFunction ℝ) (B: Finset ℕ):
    ArithmeticFunction ℝ:=
  ⟨fun n => if n∈ B∧ n.Coprime P then F n else 0,by
    split_ifs <;> simp⟩
private def bF32 (P:ℕ) (fs: List (ArithmeticFunction ℝ)) (boxes: List (Finset ℕ)):
    List (ArithmeticFunction ℝ):= fs.zipWith (bF135 P) boxes
private def bF118 (fs: List (ArithmeticFunction ℝ)) (labels: List Bool) (b: Bool):
    ArithmeticFunction ℝ:=(((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod

private theorem bF122 (P:ℕ) (F: ArithmeticFunction ℝ)
    (fs: List (ArithmeticFunction ℝ)) (boxes: List (Finset ℕ))
    (hF: F∈ bF32 P fs boxes):
    ∃ f∈ fs, ∃ B∈ boxes,F= bF135 P f B:= by
  change F∈ fs.zipWith (bF135 P) boxes at hF
  induction fs generalizing boxes with
  | nil => simp at hF
  | cons f fs ih =>
    cases boxes with
    | nil => simp at hF
    | cons B boxes =>
      simp only [List.zipWith_cons_cons,List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact ⟨f,List.mem_cons_self,B,List.mem_cons_self,rfl⟩
      · obtain ⟨g,hg,C,hC,hFC⟩ := ih boxes hF
        exact ⟨g,List.mem_cons_of_mem _ hg,C,List.mem_cons_of_mem _ hC,hFC⟩

private theorem bF111 {fs: List (ArithmeticFunction ℝ)} {labels: List Bool}
    {b: Bool} {F: ArithmeticFunction ℝ}
    (hF: F∈((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst): F∈ fs:= by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
  exact (List.of_mem_zip (List.mem_of_mem_filter hp)).1

theorem bF134 {x:ℝ} (hx: 2≤ x) (hlog: 1< Real.log x)
    (y:ℕ) (j: Fin 6) (boxes: List (Finset ℕ)) (labels: List Bool) (b: Bool)
    {n:ℕ} (hn: 0< n) (hnx: (n:ℝ)≤2*x)
    (hrough: n.Coprime (bF8 (bF10 x))):
    ‖bF118 (bF32 (bF8 (bF10 x))
        (bF14 y j) boxes) labels b n‖ ≤
      ((1+Real.log (2*x))*(Real.log x)^2)^12:= by
  let P:= bF8 (bF10 x)
  let fs:= bF14 y j
  let gs:= bF32 P fs boxes
  let axis:=((gs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
  let L:=1+Real.log (2*x)
  have hL: 1≤ L:= by dsimp only [L]; linarith [Real.log_nonneg (show 1≤2*x by linarith)]
  have hdiv: (n.divisors.card:ℝ)≤(Real.log x)^2:=
    bF88 hx hlog hn.ne' hnx (fun p hp =>
      bF37 hrough (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
  have hlen: axis.length≤12:= by
    have hs: axis.length≤ gs.length:= by
      dsimp only [axis]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)
    have ht: gs.length≤ fs.length:= by
      simp only [gs,bF32,List.length_zipWith]
      exact min_le_left _ _
    exact hs.trans (ht.trans (by
      dsimp only [fs]
      rw [bF100]
      have hj:= j.isLt
      omega))
  have hf (F: ArithmeticFunction ℝ) (hF: F∈ axis) (d:ℕ) (hd: d∣ n): ‖F d‖ ≤ L:= by
    obtain ⟨f,hf,B,_,rfl⟩ := bF122 P F fs boxes (bF111 hF)
    have hd₀:= Nat.pos_of_dvd_of_pos hd hn
    have hdX: (d:ℝ)≤2*x:=(Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    change ‖if d∈ B∧ d.Coprime P then f d else 0‖ ≤ L
    split_ifs
    · exact bF99 y j hf (by linarith) hd₀ hdX
    · simpa only [norm_zero] using (zero_le_one.trans hL)
  change ‖axis.prod n‖ ≤(L*(Real.log x)^2)^12
  calc
    _≤(L*(n.divisors.card:ℝ))^axis.length:=
      bF87 axis hn (zero_le_one.trans hL) hf
    _≤(L*(Real.log x)^2)^axis.length:=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv (zero_le_one.trans hL)) _
    _≤ _:= pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL
      (one_le_pow₀ hlog.le)) hlen
end H1Tail.TypeIII
end
end

section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.bF1.LargeSieve.bF3
open scoped BigOperators Classical Topology
namespace H1LowTail
private def bF388 (x:ℝ):ℝ:=
  ((1+Real.log (2*x))*(Real.log x)^2)^12
end H1LowTail
end
end

section
noncomputable section
open Finset Filter H1Transfer H1LowTail
open MathlibNt.SieveTheory.bF115
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
theorem bF277 {x:ℝ} (hx: 1< x) (hlog: 1≤ Real.log x):
    bF388 x≤(3:ℝ)^12*(Real.log x)^36:= by
  have hTwo: Real.log 2≤1:= by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num: 0<(2:ℝ))
  have hBase: 1+Real.log (2*x)≤3*Real.log x:= by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hx).ne']
    linarith only [hTwo,hlog]
  have hBase₀: 0≤1+Real.log (2*x):=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx]))
  unfold bF388
  calc
    _≤((3*Real.log x)*(Real.log x)^2)^12:=
      pow_le_pow_left₀ (mul_nonneg hBase₀ (sq_nonneg _)) (mul_le_mul_of_nonneg_right hBase (sq_nonneg _)) _
    _= _:= by ring
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.bF1.LargeSieve.bF3
open MathlibNt.SieveTheory.bF115
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S: Finset ℕ} {Z:ℝ} (hZ: 0≤ Z)
    (hS: ∀ m∈ S,0< m∧ (m:ℝ)≤ Z): (S.card:ℝ)≤ Z:= by
  have hsub: S⊆ Icc 1 ⌊Z⌋₊:= fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs: S.card≤ ⌊Z⌋₊:=(card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open H1Tail.TypeIII H1LowTail TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace TailCovered


theorem bF166 (x:ℝ):
    bF8 (bF10 x)= let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P:= by
  unfold bF8 bF10 bF1.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter]
  tauto

theorem bF306 (x:ℝ) (y:ℕ) (o: Fin 6)
    (boxes: List (Finset ℕ)) (lab: List Bool) (b: Bool):
    ((bF32 (bF8 (bF10 x))
        (bF14 y o) boxes).zip lab |>.filter (fun p=>p.2==b)).map Prod.fst=
      let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F:= by
  have hf (P:ℕ) (fs: List (ArithmeticFunction ℝ)): bF32 P fs boxes=
      fs.zipWith (fun (f: ArithmeticFunction ℝ) (B: Finset ℕ) =>⟨fun n =>
        if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes:= rfl
  have hμ: bF0.bF39.moebiusHead y=
      (⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩ : ArithmeticFunction ℝ):= by
    ext n
    simp only [bF0.bF39.moebiusHead,
      bF0.bF39.bF137,ArithmeticFunction.coe_mk] <;> split_ifs <;> rfl
  simp only [bF14,hf,hμ,bF166]
private theorem weight_le {x:ℝ} (hx: 1<x) (hl: 1≤log x):
    ((1+log (2*x))*(log x)^2)^12≤3^12*(log x)^36:=
  H1Tail.TypeIII.bF277 hx hl

private theorem sqrt_bound {x v s E w F A T:ℝ} {N:ℕ}
    (hx: 0<x) (hLog: 0<log x) (hE: 0≤E) (hw: 0≤w)
    (hW: w≤3^12*(log x)^36) (hF₀: 0≤F) (hA₀: 0≤A)
    (hF: F≤2*x^s) (hA: A≤2*x^(1-v)*w^2)
    (bound: T^2≤(F*A)*(E*w^2*x^(1+v-s)/(log x)^(2*N+144))):
    abs T≤ sqrt (4*3^48*E)*x/(log x)^N:= by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply bound.trans
  let K:=3^12*(log x)^36
  let M:= x^(1-v)
  have hK: w≤K:= hW
  have hA': A≤2*M*K^2:= hA.trans (by gcongr)
  calc
    _≤((2*x^s)*(2*M*K^2))*(E*K^2*x^(1+v-s)/(log x)^(2*N+144)):= by
      gcongr
    _= _:= by
      rw [div_pow,mul_pow (sqrt (4*3^48*E)) x 2,Real.sq_sqrt (by positivity)]
      have hP: x^s*M*x^(1+v-s)=x^2:= by
        unfold M
        rw [← rpow_add hx,← rpow_add hx,show s+(1-v)+(1+v-s)=2 by ring,rpow_two]
      rw [pow_add (log x) (2*N) 144,Nat.mul_comm 2 N,pow_mul (log x) N 2]
      unfold K
      calc
        _=(4*3^48*E)*(x^s*M*x^(1+v-s))*((log x)^144/(((log x)^N)^2*(log x)^144)):= by ring
        _= _:= by rw [hP]; field_simp [hLog.ne']

end TailCovered
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open H1Tail.TypeIII H1LowTail TwinH2.Linnik
open MathlibNt.bF1.LargeSieve.bF3
namespace TailOuter
private theorem log_card {x:ℝ} (hx: 1<x) (hl: 1≤log x):
    ((range (Nat.log 2 ⌊x⌋₊+1)).card:ℝ)≤(1+2/log 2)*log x:= by
  let n:= ⌊x⌋₊
  have hn: 0<n:= Nat.le_floor (by simpa only [Nat.cast_one] using hx.le)
  have hp₀: (2:ℝ)^(Nat.log 2 n)≤(n:ℝ):= by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hp: (2:ℝ)^(Nat.log 2 n)≤ x:= hp₀.trans (Nat.floor_le (zero_le_one.trans hx.le))
  have h:= log_le_log (by positivity) hp
  rw [log_pow] at h
  have hs:=(le_div_iff₀ (log_pos (by norm_num: (1:ℝ)<2))).mpr h
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hL: 0≤log x/log 2:= by positivity
  unfold n at hs
  rw [add_mul,one_mul,show 2/log 2*log x=2*(log x/log 2) by ring]
  linarith only [hs,hl,hL]
end TailOuter
namespace OuterA3

open ArithmeticFunction (vonMangoldt)
open Finset Real
private def Target: Prop:=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ v:ℝ,4/9-κ/2≤v→v≤1/2→∀ (V:Finset ℕ)(w:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2)∧(2:ℕ).Coprime q)→(∀ q∈V,|w q|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J.filter Squarefree,f true m*f false n*(∑ q∈V,w q*D q (m*n))|≤C*x/(log x)^N

private def H1: Prop:=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ ℝ),
  η≤v→ v≤1→ s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→ V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A

def H2: Prop:=
  ∀ ε>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ v s:ℝ,0≤v→ v≤1/2→0≤ s→ s≤v-2*(ε/100)→
  ∀ (V T B:Finset ℕ)(f a β:ℕ→ ℝ)(w:ℝ),0≤w→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  let M:=x^(1-v);
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→
  (∀ n∈B,x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧|β n|≤w)→
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let Z:=∑ q∈V,∑ n∈B,∑ k∈B,β n*β k*z₀ q q n k;
  (∑ m∈T,∑ n∈B,a m*β n*(∑ q∈V,f q*D q (m*n)))^2≤
  ((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(C*w^2*x^(1+v-s)/(log x)^A+Z)


section


private theorem bF478: H1→ H2→(∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→(∀ ε>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ t v r s:ℝ,1/3≤t→ t≤v→ v≤1/2→0≤r→0≤ s→ r≤(2-t)/3-ε-v+2*(ε/100)→ s≤v-2*(ε/100)→ v+r+s≤1-2*(ε/100)→(v≤1-(2-t)/3-2*(ε/100)∨s≤t+193*ε/100)→4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2→
  ∀ (R:ℕ),(R:ℝ)=x^s→
  ∀ (V U T:Finset ℕ)(f g a:ℕ→ ℝ),
  U={1}→ g=(fun _=>1)→
  (∀ q∈V,x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2)→
  (∀ i∈U,x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r∧i.Coprime 2)→
  (∀ q∈V,|f q|≤1)→(∀ i∈U,|g i|≤1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v))→
  let W₀:ℝ:=((1+log (2*x))*(log x)^2)^12;
  (∀ m∈T,|a m|≤W₀)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool),(∀ B∈b,∃ l h:ℕ,B=Ioc l h)→ lab.length=2*(o.val+1)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J.filter Squarefree,a m*β false n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n))|≤C*x/(log x)^N):= by
  intro hZero hDisp siegel ε hε N
  have hZero:= hZero siegel
  let A:=2*N+144
  choose C hC hZero using fun k:ℕ => hZero k A ((1:ℝ)/3) (ε/50) (by norm_num) (by positivity)
  let K:= ∑ k∈range 13,C k
  have hK₁ {k:ℕ} (hk: k∈range 13): C k≤K:= single_le_sum (fun i _ =>(hC i).le) hk
  have hK: 0<K:=(hC 0).trans_le (hK₁ (by decide))
  obtain ⟨D₀,hD₀,hDisp⟩ := hDisp ε hε A
  let b₀: ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
  let m₀:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re
  let E:= D₀+K*|m₀|
  have hE: 0<E:= add_pos_of_pos_of_nonneg hD₀ (mul_nonneg hK.le (abs_nonneg _))
  refine ⟨sqrt (4*3^48*E),by positivity,?_⟩
  filter_upwards [(eventually_all_finset (range 13)).2 (fun k _ => hZero k),
    hDisp,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1] with x hAll hDisp hx hLog
  dsimp only
  intro t v r s ht htv hv hr hs hInner hSep hTotal hWidth hMargin' R hRs V U T f g a hUeq hgeq hV hU hf hg hT
  intro hA o boxes lab hb hLen
  have hx₁: 1<x:= by linarith only [hx]
  have hx₀:= zero_lt_one.trans hx₁
  have hLog₀:= log_pos hx₁
  have hV₀:= ht.trans htv
  let M:= x^(1-v)
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let W₀:ℝ:=((1+log (2*x))*(log x)^2)^12
  let B:= J.filter Squarefree
  let F:=((W.zip lab).filter (fun p=>p.2==false)).map Prod.fst
  have hF: F.length∈range 13:= by
    rw [mem_range]
    have hU: F.length≤lab.length:= by
      unfold F
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_right _ _)
    have ho:= o.isLt
    omega
  have hSl (n:ℕ) (hn: n∈B): x^v≤(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧|β false n|≤W₀:= by
    obtain ⟨hJ,hsq⟩ := mem_filter.mp hn
    obtain ⟨hI,hlo,hhi,hcop⟩ := mem_filter.mp hJ
    have hLe: x^v≤x:= by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le (show v≤1 by linarith)
    have hp: n.Coprime (bF8 (bF10 x)):= by
      rw [TailCovered.bF166]
      exact hcop
    have heq: (((bF32 (bF8 (bF10 x))
        (bF14 ⌊(2*x)^(1/6:ℝ)⌋₊ o) boxes).zip lab).filter (fun p=>p.2==false)).map Prod.fst= F:=
      TailCovered.bF306 x _ _ _ _ _
    refine ⟨hlo.le,hhi,hsq,?_⟩
    have hB:= bF134 hx hLog ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false (mem_Icc.mp hI).1
      (hhi.trans (mul_le_mul_of_nonneg_left hLe (by norm_num))) hp
    simpa only [bF118,Real.norm_eq_abs,heq,β,W₀] using hB
  have hW: 0≤W₀:= by unfold W₀; positivity
  have hs₀: 1≤x^s:= one_le_rpow hx₁.le hs
  let Q:= ⌊x^r⌋₊
  have hR: 1≤R:= by
    have h: (1:ℝ)≤(R:ℝ):= by rwa [hRs]
    exact_mod_cast h
  have hQ: 1≤Q:= Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow hx₁.le hr)
  have hrOne: r≤1:= by linarith only [hTotal,hs,hV₀,hε]
  have hrx: x^r≤x:= by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le hrOne
  have hQx: (Q:ℝ)≤2*x:=
    (Nat.floor_le (by positivity: 0≤x^r)).trans (hrx.trans (by linarith only [hx₀]))
  have hV': V⊆Icc R (2*R):= by
    intro q hq
    have h:= hV q hq
    rw [← hRs] at h
    exact mem_Icc.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1⟩
  have hU': U⊆Icc 1 Q:= fun i hi => mem_Icc.mpr
    ⟨Nat.cast_pos.mp ((by positivity: 0<x^r/2).trans_le (hU i hi).1),Nat.le_floor (hU i hi).2.1⟩
  have hB': B=(Icc 1 ⌊2*x^v⌋₊).filter
      (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P):= by
    ext n
    simp only [B,J,mem_filter]
    tauto
  have hz:= hAll F.length hF v s R Q ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab false U V M g
    hV₀ (by linarith only [hv]) (by linarith only [hSep,hε]) hR hQ hRs.le hQx hU' hV' hg hb rfl
  let z₀ (d e n k:ℕ):ℝ:= if n.Coprime d∧k.Coprime e then
    (M*m₀/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ)) else 0
  let Z:= ∑ q∈V,∑ i∈U,∑ j∈U,g i*g j*∑ n∈B,∑ k∈B,β false n*β false k*z₀ (q*i) (q*j) n k
  have hz': Z≤C F.length*W₀^2*(|M*m₀|/(R:ℝ))*(x^v)^2/(log x)^A:= by
    simpa only [Z,z₀,m₀,b₀,F,β,W₀,hB'] using hz
  have hM: 0<M:= by unfold M; positivity
  have hZ: Z≤K*|m₀| *W₀^2*x^(1+v-s)/(log x)^A:= hz'.trans (by
    rw [abs_mul,abs_of_pos hM,hRs,show 1+v-s=(1-v)+v+v-s by ring]
    rw [rpow_sub hx₀ ((1-v)+v+v) s,rpow_add hx₀ ((1-v)+v) v,rpow_add hx₀ (1-v) v]
    unfold M
    have hc:= hK₁ hF
    calc
      _≤ K*W₀^2*(x^(1-v)*|m₀|/x^s)*(x^v*x^v)/log x^A:= by
        gcongr <;> rw [pow_two]
      _= _:= by ring)
  let T₀:= ∑ m∈T,∑ n∈B,a m*β false n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n))
  have hDispBound:= hDisp v s (by linarith only [hV₀]) hv hs hSep V T B f a (β false) W₀ hW hV hT
    (fun n hn =>⟨(hSl n hn).1,(hSl n hn).2.1,(hSl n hn).2.2.2⟩)
  have hd: T₀^2≤((∑ q∈V,(f q)^2)*(∑ m∈T,(a m)^2))*(D₀*W₀^2*x^(1+v-s)/(log x)^A+Z):= by
    simpa only [T₀,Z,hUeq,hgeq,sum_singleton,Nat.mul_one,one_mul,mul_one] using hDispBound
  have hm (m:ℕ) (hm: m∈T): 0< m∧ (m:ℝ)≤2*M:=
    ⟨Nat.cast_pos.mp (hM.trans_le (hT m hm).1),(hT m hm).2⟩
  have hq (q:ℕ) (hq: q∈V): 0<q∧ (q:ℝ)≤2*x^s:=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ s).trans_le (hV q hq).1),(hV q hq).2.1⟩
  have hCa:= H1Tail.Flow.PrimeBox.Two.card_scale (by positivity: 0≤2*M) hm
  have hCv:= H1Tail.Flow.PrimeBox.Two.card_scale (by positivity: 0≤2*x^s) hq
  have hA₀: (∑ m∈T,(a m)^2)≤(T.card:ℝ)*W₀^2:= by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun m hm => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA m hm) 2
  have hF₀: (∑ q∈V,(f q)^2)≤(V.card:ℝ):= by
    rw [← mul_one (V.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => by
      rw [← sq_abs,← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf q hq) 2
  have hWeight:= TailCovered.weight_le hx₁ hLog.le
  have hRen: D₀*W₀^2*x^(1+v-s)/(log x)^A+Z≤E*W₀^2*x^(1+v-s)/(log x)^A:= by
    exact (add_le_add le_rfl hZ).trans_eq (by unfold E; ring)
  change abs T₀≤ sqrt (4*3^48*E)*x/(log x)^N
  exact TailCovered.sqrt_bound hx₀ hLog₀ hE.le hW hWeight (by positivity) (by positivity)
    (hF₀.trans hCv) (hA₀.trans (by gcongr))
    (hd.trans (mul_le_mul_of_nonneg_left hRen (by positivity)))



theorem main: H1→ H2→ Target:= by
  dsimp only [Target]
  intro hZero hDisp siegel N
  let ε:ℝ:=1/20000000000
  have hε: 0<ε:= by unfold ε; norm_num
  obtain ⟨C,hC,hDyad⟩ := bF478 hZero hDisp siegel ε hε (N+1)
  let D₀:ℝ:=1+2/log 2
  have hD₀: 0<D₀:= by unfold D₀; positivity
  refine ⟨D₀*C,mul_pos hD₀ hC,?_⟩
  filter_upwards [hDyad,eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually_gt_atTop 1]
    with x hDyad hx hLog
  try dsimp only
  intro v hv₀ hv V w hV hw o boxes lab T hb hLen hT
  have hx₁: 1<x:= by linarith only [hx]
  have hx₀:= zero_lt_one.trans hx₁
  have hlog:= log_pos hx₁
  let t:= v-3*ε
  have ht: 1/3≤t:= by unfold t ε; linarith only [hv₀]
  have htv: t≤v:= by unfold t; linarith only [hε]
  have hLevel: 0≤(2-t)/3-ε-v+2*(ε/100):= by unfold t; linarith only [hv,hε]
  have hMargin: 4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2:= by unfold t ε; linarith only [hv₀]
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let W₀:ℝ:=((1+log (2*x))*(log x)^2)^12
  let B:= J.filter Squarefree
  have hA (m:ℕ) (hm: m∈T): |β true m|≤W₀:= by
    have hM: (m:ℝ)≤2*x:= by
      refine (hT m hm).2.1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le (show 1-v≤1 by linarith only [hv₀])
    have hP (m:ℕ) (hm: m∈T): m.Coprime (bF8 (bF10 x)):= by
      rw [TailCovered.bF166]
      exact (hT m hm).2.2
    have hM₀: 0< m:= Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hT m hm).1)
    have hB:= bF134 (show 2≤x by linarith only [hx]) hLog
      ⌊(2*x)^(1/6:ℝ)⌋₊ o boxes lab true hM₀ hM (hP m hm)
    rw [bF118,show (((bF32 (bF8 (bF10 x))
        (bF14 ⌊(2*x)^(1/6:ℝ)⌋₊ o) boxes).zip lab).filter (fun p=>p.2==true)).map Prod.fst=
        ((W.zip lab).filter (fun p=>p.2==true)).map Prod.fst from TailCovered.bF306 x _ _ _ _ _]
      at hB
    simpa only [bF118,Real.norm_eq_abs,β,W₀] using hB
  let F (q:ℕ):= ∑ m∈T,∑ n∈B,β true m*β false n*(w q*D q (m*n))
  have he: (∑ m∈T,∑ n∈B,β true m*β false n*(∑ q∈V,w q*D q (m*n)))=∑ q∈V,F q:= by
    let G (p:ℕ×ℕ) (q:ℕ):= β true p.1*β false p.2*(w q*D q (p.1*p.2))
    calc
      _= ∑ p∈T×ˢB,∑ q∈V,G p q:= by simp only [sum_product,G,mul_sum]
      _= ∑ q∈V,∑ p∈T×ˢB,G p q:= sum_comm
      _= _:= by simp only [sum_product,G,F]
  let I:= range (Nat.log 2 ⌊x⌋₊+1)
  let Vd (i:ℕ):= V.filter (fun q=>Nat.log 2 q=i)
  have hfV (q:ℕ) (hq: q∈V): (q:ℝ)≤x:= by
    refine (hV q hq).2.1.trans ?_
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le
      (show v-((1:ℝ)/2000000/500)/2≤1 by linarith only [hv])
  have hMaps (q:ℕ) (hq: q∈V): Nat.log 2 q∈I:=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hfV q hq))))
  have hPiece (i:ℕ): |∑ q∈Vd i,F q|≤C*x/(log x)^(N+1):= by
    rcases (Vd i).eq_empty_or_nonempty with hNil|⟨q₀,hq₀⟩
    · rw [hNil,sum_empty,abs_zero]; positivity
    let R:ℕ:=2^i
    let s:= log (R:ℝ)/log x
    have hR₀: 0<R:= by unfold R; positivity
    have hR: (R:ℝ)=x^s:= by
      unfold s
      rw [rpow_def_of_pos hx₀,show log x*(log (R:ℝ)/log x)=log (R:ℝ) by field_simp [hlog.ne'],
        exp_log (Nat.cast_pos.mpr hR₀)]
    have hs: 0≤ s:= div_nonneg (log_nonneg (Nat.one_le_cast.mpr hR₀)) hlog.le
    have hVd (q:ℕ) (hq: q∈Vd i): x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2:= by
      obtain ⟨hq,hi⟩ := mem_filter.mp hq
      rw [← hR]
      have hl: R≤q:= by simpa only [R,hi] using Nat.pow_log_le_self 2 (hV q hq).1.ne'
      have hu: q≤2*R:= by simpa only [R,hi,pow_succ,Nat.mul_comm] using
        (Nat.lt_pow_succ_log_self (x:=q) (b:=2) (by decide)).le
      exact ⟨by exact_mod_cast hl,by exact_mod_cast hu,(hV q hq).2.2.symm⟩
    have hVcut: s≤v-((1:ℝ)/2000000/500)/2:=(rpow_le_rpow_left_iff hx₁).mp
      ((hVd q₀ hq₀).1.trans (hV q₀ (mem_filter.mp hq₀).1).2.1)
    have hSep: s≤v-2*(ε/100):= by unfold ε; linarith only [hVcut]
    have hTotal: v+0+s≤1-2*(ε/100):= by linarith only [hSep,hv]
    have hWidth: s≤t+193*ε/100:= by unfold t ε; linarith only [hVcut]
    have hbnd:= hDyad t v 0 s ht htv hv le_rfl hs hLevel hSep hTotal (Or.inr hWidth) hMargin R hR
      (Vd i) {1} T w (fun _=>1) (β true) rfl rfl hVd
      (by norm_num [rpow_zero]) (fun q hq=>hw q (mem_filter.mp hq).1) (by simp)
      (fun m hm=>⟨(hT m hm).1,(hT m hm).2.1⟩) hA o boxes lab hb hLen
    have hSwap: (∑ q∈Vd i,F q)=
        ∑ m∈T,∑ n∈B,β true m*β false n*(∑ q∈Vd i,w q*D q (m*n)):= by
      let G (p:ℕ×ℕ) (q:ℕ):= β true p.1*β false p.2*(w q*D q (p.1*p.2))
      calc
        _= ∑ q∈Vd i,∑ p∈T×ˢB,G p q:= by simp only [sum_product,G,F]
        _= ∑ p∈T×ˢB,∑ q∈Vd i,G p q:= sum_comm
        _= _:= by simp only [sum_product,G,mul_sum]
    rw [hSwap]
    simpa only [B,β,sum_singleton,mul_one,mul_assoc] using hbnd
  have hSize: (I.card:ℝ)≤D₀*log x:= by
    have hh:= TailOuter.log_card hx₁ hLog.le
    exact hh
  change |∑ m∈T,∑ n∈B,β true m*β false n*(∑ q∈V,w q*D q (m*n))|≤_
  rw [he,← sum_fiberwise_of_maps_to hMaps F]
  calc
    _≤ ∑ i∈I,|∑ q∈Vd i,F q| := abs_sum_le_sum_abs _ _
    _≤ ∑ _i∈I,C*x/(log x)^(N+1):= sum_le_sum fun i _=>hPiece i
    _=(I.card:ℝ)*(C*x/(log x)^(N+1)):= by rw [sum_const,nsmul_eq_mul]
    _≤(D₀*log x)*(C*x/(log x)^(N+1)):= mul_le_mul_of_nonneg_right hSize (by positivity)
    _= _:= by rw [pow_succ]; field_simp [hlog.ne']

end
end OuterA3



/-! The outer-modulus saving and the harmonic mass of the inner weight. -/
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace bF328

open ArithmeticFunction (vonMangoldt)
open Finset Real
private def Target: Prop:=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q k/(r:ℝ) else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N

private def H1: Prop:=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ v:ℝ,4/9-κ/2≤v→v≤1/2→∀ (V:Finset ℕ)(w:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2)∧(2:ℕ).Coprime q)→(∀ q∈V,|w q|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J.filter Squarefree,f true m*f false n*(∑ q∈V,w q*D q (m*n))|≤C*x/(log x)^N

def H2: Prop:=
  ∃ B>0,∀ᶠ x:ℝ in atTop,∀ (U:Finset ℕ)(g:ℕ→ℝ),
  (∀ r∈U,0<r∧(r:ℝ)≤x)→(∀ r∈U,|g r|≤1)→|∑ r∈U,g r/(r:ℝ)|≤B*log x

section


theorem main: H1→ H2→ Target:= by
  dsimp only [Target]
  intro hOuter hMass siegel N
  have hOuter:= hOuter siegel
  obtain ⟨C,hC,hOuter⟩ := hOuter (N+1)
  obtain ⟨B,hB,hMass⟩ := hMass
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [hOuter,hMass,eventually_gt_atTop (1:ℝ)] with x hOuter hMass hx
  intro t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg o b lab T hb hl hT
  let Q:= V.filter (fun q =>(2:ℕ).Coprime q)
  let R:= U.filter (fun r =>(2:ℕ).Coprime r)
  have hQ (q:ℕ) (hq: q∈Q):
      0<q∧ (q:ℝ)≤x^(v-((1:ℝ)/2000000/500)/2)∧ (2:ℕ).Coprime q:=
    ⟨(hV q (mem_filter.mp hq).1).1,(hV q (mem_filter.mp hq).1).2,(mem_filter.mp hq).2⟩
  have hR (r:ℕ) (hr: r∈R): 0<r∧ (r:ℝ)≤x:= by
    obtain ⟨h₁,h₂⟩ := hU r (mem_filter.mp hr).1
    have hLx: x^L≤x^((1:ℝ)):=
      rpow_le_rpow_of_exponent_le hx.le (by linarith only [ht,hLow,hLex])
    exact ⟨h₁,h₂.trans (hLx.trans_eq (rpow_one x))⟩
  have hO:= hOuter v hLow hv Q w hQ (fun q hq => hw q (mem_filter.mp hq).1)
    o b lab T hb hl hT
  have hM:= hMass R g hR (fun r hr => hg r (mem_filter.mp hr).1)
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let P':= J.filter Squarefree
  let V₀ (n:ℕ):= ∑ q∈Q,w q*D q n
  let U₀:= ∑ r∈R,g r/(r:ℝ)
  have he (n:ℕ):
      (∑ q∈V,∑ r∈U,w q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q n/(r:ℝ) else 0))= V₀ n*U₀:= by
    unfold V₀ U₀ Q R
    rw [sum_mul_sum,sum_filter]
    refine sum_congr rfl fun q _ => ?_
    have hc (r:ℕ): Int.gcd (-2) ((q*r:ℕ):ℤ)=1↔ (2:ℕ).Coprime q∧ (2:ℕ).Coprime r:=
      Nat.coprime_mul_iff_right
    by_cases hq: (2:ℕ).Coprime q
    · rw [if_pos hq,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr: (2:ℕ).Coprime r
      · rw [if_pos ((hc r).mpr ⟨hq,hr⟩),if_pos hr]
        ring
      · rw [if_neg (fun h => hr ((hc r).mp h).2),if_neg hr,mul_zero]
    · rw [if_neg hq]
      exact sum_eq_zero fun r _ => by rw [if_neg (fun h => hq ((hc r).mp h).1),mul_zero]
  change |∑ m∈T,∑ n∈P',f true m*f false n*
    (∑ q∈V,∑ r∈U,w q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q (m*n)/(r:ℝ) else 0))|≤_
  change |∑ m∈T,∑ n∈P',f true m*f false n*V₀ (m*n)|≤_ at hO
  have hFactor: (∑ m∈T,∑ n∈P',f true m*f false n*(V₀ (m*n)*U₀))=
      (∑ m∈T,∑ n∈P',f true m*f false n*V₀ (m*n))*U₀:= by
    simp only [sum_mul,mul_assoc]
  simp only [he,hFactor,abs_mul]
  have hBase: 0≤C*x/(log x)^(N+1):=
    div_nonneg (mul_nonneg hC.le (zero_lt_one.trans hx).le) (pow_nonneg (log_pos hx).le _)
  refine (mul_le_mul hO hM (abs_nonneg _) hBase).trans_eq ?_
  rw [pow_succ]
  field_simp [(log_pos hx).ne']
end
end bF328

/-!
Bound the harmonic mass of the inner modulus.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1LowTail
end H1LowTail
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace MathlibNt.bF1.LargeSieve.bF3
end MathlibNt.bF1.LargeSieve.bF3
namespace MathlibNt.SieveTheory.bF115
end MathlibNt.SieveTheory.bF115

section
namespace bF0.bF11
theorem bF270 (Q: Nat):
    Finset.sum (Finset.Icc 1 Q) (fun n: Nat =>1/(n: Real)) <=
      1+ Real.log (Q: Real):= by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n: Nat =>1/(n: Real))=(harmonic Q: Real):= by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast,one_div]
    _ <=1+ Real.log (Q: Real):= harmonic_le_one_add_log Q
end bF0.bF11
end

section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.bF1.LargeSieve.bF3
open MathlibNt.SieveTheory.bF115
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem bF473 {x:ℝ} (hx: 1< x) (hl: 1≤ log x)
    {U: Finset ℕ} {g:ℕ→ ℝ} (hU: ∀ r∈ U,0< r∧ (r:ℝ)≤ x)
    (hg: ∀ r∈ U, |g r| ≤1):
    |∑ r∈ U,g r/(r:ℝ)| ≤2*log x:= by
  have hX: 1≤ ⌊x⌋₊:= Nat.le_floor (by simpa using hx.le)
  have hX': (1:ℝ)≤ ⌊x⌋₊:= by exact_mod_cast hX
  have hs: U⊆ Icc 1 ⌊x⌋₊:= fun r hr => mem_Icc.mpr ⟨(hU r hr).1,Nat.le_floor (hU r hr).2⟩
  calc
    _≤ ∑ r∈ U,1/(r:ℝ):= by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg r: (0:ℝ)≤ r)]
      exact div_le_div_of_nonneg_right (hg _ hr) (Nat.cast_nonneg _)
    _≤ ∑ r∈ Icc 1 ⌊x⌋₊,1/(r:ℝ):= sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _≤1+log ⌊x⌋₊:= bF0.bF11.bF270 _
    _≤ _:= by linarith only [hl,log_le_log (zero_lt_one.trans_le hX') (Nat.floor_le (zero_lt_one.trans hx).le)]
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators

theorem bF472:
  ∃ B>0,∀ᶠ x:ℝ in atTop,∀ (U:Finset ℕ)(g:ℕ→ℝ),
  (∀ r∈U,0<r∧(r:ℝ)≤x)→(∀ r∈U,|g r|≤1)→|∑ r∈U,g r/(r:ℝ)|≤B*log x:= by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hl
  intro U g hU hg
  exact H1Tail.Flow.PrimeBox.Two.bF473 hx hl hU hg

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open ArithmeticFunction (vonMangoldt)

/- Exact old #161.H2 given only the shared, explicitly stated covariance theorem.
   No nonzero/spectral estimate is assumed by this composition. -/
theorem upperOuterFromCovarianceA3:
  ((∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ ℝ),
  η≤v→ v≤1→ s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→ V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A)→
  ((∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)→
  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q k/(r:ℝ) else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N):= by
  intro hCov
  exact bF328.main
    (OuterA3.main hCov outerOnlyA3) bF472

end

section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
/-- The actual harmonic part of the rough upper rectangle. Its kernel is
    D_q(m*n)/r, not D_(q*r)(m*n). The only antecedent is the centered interval. -/
theorem centeredOuterHarmonic186 :
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q k/(r:ℝ) else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N := by
  exact upperOuterFromCovarianceA3 TailSharedZero.checkedCenteredCovariance185
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := centeredOuterHarmonic186
