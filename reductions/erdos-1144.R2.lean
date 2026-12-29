import OMAStatements.S_erdos_1144
/-!
-- Source: https://github.com/PalomarArchive/saasom--Erdos1144--564cda7eec9d (commit 697b6ac, Apache-2.0)
-- Credit: saasom (Erdos #1144 Harper-prime-law Lean 4.35.0 formalization), @laurilehtinen (Lean 4.33.1 port, lint adaptation, and statement bridge)

Closed 8-reduction chain proving `OMA.S_erdos_1144.main` via
`Erdos.Problem1144.transfer_prime_law Erdos.Problem1144.erdos1144`.
Modifications from upstream: stripped Lean 4.35 `module`/`@[expose]`/`public` headers,
resolved 16 colliding private names across modules, fixed Lean 4.33.1 Mathlib renames
(`Measurable.of_eval`, `AEMeasurable.of_eval`, `eLpNorm_indicator_le`,
`eLpNorm_one_eq_lintegral_enorm`, `Measure.infinitePi_map_eval`,
`tendstoInMeasure_of_tendsto_eLpNorm`, `Finset.prod_sdiff`, `mgf_gaussianReal`),
and compacted whitespace/operators to fit `<=512 KiB` per file.
-/
section -- Erdos.Problem1144.Model
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem1144
public abbrev Omega:=ℕ -> Bool
public noncomputable def coin:Measure Bool :=
  (1 / 2:ℝ≥0∞) • Measure.dirac false +
    (1 / 2:ℝ≥0∞) • Measure.dirac true
public instance coin_isProbabilityMeasure:IsProbabilityMeasure coin where
  measure_univ:=by
    simp [coin,ENNReal.inv_two_add_inv_two]
public noncomputable def mu:Measure Omega :=
  Measure.infinitePi fun _:ℕ => coin
public instance mu_isProbabilityMeasure:IsProbabilityMeasure mu:=by
  dsimp [mu]
  infer_instance
theorem iIndepFun_coordinates :
    iIndepFun (fun p (omega:Omega) => omega p) mu:=by
  simpa [mu] using!
    (iIndepFun_infinitePi
      (P:=fun _:ℕ => coin)
      (X:=fun _:ℕ => id)
      (by fun_prop))
theorem map_eval_mu (p:ℕ) :
    mu.map (fun omega:Omega => omega p)=coin:=by
  simpa [mu] using!
    (Measure.infinitePi_map_eval (fun _:ℕ => coin) p)
public def eps (omega:Omega) (p:ℕ):ℝ :=
  if omega p then 1 else -1
public noncomputable def boolSign (b:Bool):ℝ :=
  if b then 1 else -1
theorem eps_eq_boolSign (omega:Omega) (p:ℕ) :
    eps omega p=boolSign (omega p):=rfl
theorem integrable_boolSign_pow (k:ℕ) :
    Integrable (fun b:Bool => boolSign b ^ k) coin:=by
  refine
    Integrable.of_bound
      (by
        exact
          (measurable_of_finite fun b:Bool => boolSign b ^ k).aestronglyMeasurable)
      1 ?_
  exact ae_of_all _ fun b => by
    cases b <;> simp [boolSign]
theorem integral_boolSign_pow (k:ℕ) :
    ∫ b:Bool,boolSign b ^ k ∂ coin=if Even k then 1 else 0:=by
  rw [integral_fintype (integrable_boolSign_pow k)]
  by_cases hk:Even k
  . rw [if_pos hk]
    simp [boolSign,coin,measureReal_def,ENNReal.toReal_inv,hk.neg_one_pow]
    norm_num
  . rw [if_neg hk]
    have hok:Odd k:=Nat.not_even_iff_odd.mp hk
    simp [boolSign,coin,measureReal_def,ENNReal.toReal_inv,hok.neg_one_pow]
theorem integral_boolSign :
    ∫ b:Bool,boolSign b ∂ coin=0:=by
  simpa using! integral_boolSign_pow 1
theorem measurable_eps (p:ℕ) :
    Measurable fun omega:Omega => eps omega p:=by
  exact
    (measurable_of_finite boolSign).comp
      (measurable_pi_apply p)
@[simp] theorem eps_mul_self (omega:Omega) (p:ℕ) :
    eps omega p*eps omega p=1:=by
  unfold eps
  by_cases h:omega p <;> simp [h]
@[simp] theorem eps_sq (omega:Omega) (p:ℕ) :
    eps omega p ^ 2=1:=by
  rw [pow_two,eps_mul_self]
public noncomputable def sfKernel (n:ℕ):Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p % 2=1
public noncomputable def f (omega:Omega) (n:ℕ):ℝ :=
  ∏ p ∈ sfKernel n,eps omega p
theorem measurable_f (n:ℕ) :
    Measurable fun omega:Omega => f omega n:=by
  unfold f
  exact Finset.measurable_prod _ fun p _ => measurable_eps p
@[simp] theorem f_one (omega:Omega):f omega 1=1:=by
  simp [f,sfKernel]
@[simp] theorem f_mul_self (omega:Omega) (n:ℕ) :
    f omega n*f omega n=1:=by
  rw [f,<- Finset.prod_mul_distrib]
  simp
@[simp] theorem f_sq (omega:Omega) (n:ℕ) :
    f omega n ^ 2=1:=by
  rw [pow_two,f_mul_self]
@[simp] theorem abs_f (omega:Omega) (n:ℕ) :
    |f omega n|=1:=by
  rw [<- Real.norm_eq_abs]
  rw [f,norm_prod]
  apply Finset.prod_eq_one
  intro p hp
  unfold eps
  by_cases h:omega p <;> simp [h]
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.Statistics
open scoped BigOperators
namespace Erdos
namespace Problem1144
public noncomputable def S (omega:Omega) (N:ℕ):ℝ :=
  ∑ n ∈ Finset.Icc 1 N,f omega n
theorem measurable_S (N:ℕ) :
    Measurable fun omega:Omega => S omega N:=by
  unfold S
  exact Finset.measurable_sum _ fun n _ => measurable_f n
theorem abs_S_le_card (omega:Omega) (N:ℕ) :
    |S omega N| <= ((Finset.Icc 1 N).card:ℝ):=by
  unfold S
  calc
    |∑ n ∈ Finset.Icc 1 N,f omega n|
        ≤ ∑ n ∈ Finset.Icc 1 N,|f omega n| :=
          Finset.abs_sum_le_sum_abs _ _
    _=((Finset.Icc 1 N).card:ℝ):=by
          simp [abs_f]
theorem abs_S_le (omega:Omega) (N:ℕ) :
    |S omega N| <= (N:ℝ):=by
  have h:=abs_S_le_card omega N
  simpa [Nat.card_Icc] using! h
public noncomputable def Y (omega:Omega) (r:ℕ):ℝ :=
  S omega ((r+1) ^ 2) / (((r+1:ℕ):ℝ))
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.Orthogonality
open MeasureTheory
open scoped BigOperators
namespace Erdos
namespace Problem1144
public noncomputable def squareIndicator (n:ℕ):ℝ:=by
  classical
  exact if IsSquare n then 1 else 0
@[simp] theorem squareIndicator_nonneg (n:ℕ) :
    0 <= squareIndicator n:=by
  unfold squareIndicator
  by_cases hsq:IsSquare n <;> simp [hsq]
public noncomputable def coordChar (P:Finset ℕ) (k:ℕ -> ℕ) (omega:Omega):ℝ :=
  ∏ p ∈ P,eps omega p ^ k p
theorem integral_boolSign_pi_char (P:Finset ℕ) (k:ℕ -> ℕ) :
    ∫ x:(p:P) -> Bool,(∏ p:P,boolSign (x p) ^ k p)
        ∂ Measure.pi (fun _:P => coin)
      =
    ∏ p:P,(if Even (k p) then (1:ℝ) else 0):=by
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f:=fun (p:P) (b:Bool) => boolSign b ^ k p)
    (μ:=fun _:P => coin)]
  exact Finset.prod_congr rfl fun p _ => by
    simpa using! integral_boolSign_pow (k p)
theorem integral_coordChar (P:Finset ℕ) (k:ℕ -> ℕ) :
    ∫ omega,coordChar P k omega ∂ mu
      =
    ∏ p:P,(if Even (k p) then (1:ℝ) else 0):=by
  let F:((p:P) -> Bool) -> ℝ :=
    fun x => ∏ p:P,boolSign (x p) ^ k p
  have hF :
      AEStronglyMeasurable F (Measure.pi (fun _:P => coin)):=by
    exact (measurable_of_finite F).aestronglyMeasurable
  have hrestrict :=
    integral_restrict_infinitePi
      (μ:=fun _:ℕ => coin)
      (s:=P)
      (f:=F)
      hF
  have hleft :
      (fun omega:Omega => F (P.restrict omega))
        =
      (fun omega:Omega => coordChar P k omega):=by
    funext omega
    change
      (∏ x ∈ P.attach,boolSign (omega ↑x) ^ k ↑x)
        =
      (∏ x ∈ P,boolSign (omega x) ^ k x)
    exact Finset.prod_attach P fun p => boolSign (omega p) ^ k p
  rw [<- hleft]
  simpa [mu,F] using! hrestrict.trans (integral_boolSign_pi_char P k)
public noncomputable def prodFPrimeMultiset {α:Type*}
    (I:Finset α) (n:α -> ℕ):Multiset ℕ :=
  I.val.bind fun i => (sfKernel (n i)).val
public noncomputable def prodFSupport {α:Type*}
    (I:Finset α) (n:α -> ℕ):Finset ℕ :=
  (prodFPrimeMultiset I n).toFinset
public noncomputable def prodFExponent {α:Type*}
    (I:Finset α) (n:α -> ℕ) (p:ℕ):ℕ :=
  (prodFPrimeMultiset I n).count p
theorem prodFExponent_eq_card_filter
    {α:Type*} (I:Finset α) (n:α -> ℕ) (p:ℕ) :
    prodFExponent I n p
      =
    (I.filter fun i => p ∈ sfKernel (n i)).card:=by
  classical
  have hcount :
      ∀ i,Multiset.count p (sfKernel (n i)).val =
        if p ∈ sfKernel (n i) then 1 else 0:=fun i =>
    Multiset.count_eq_of_nodup (sfKernel (n i)).nodup
  simp [prodFExponent,prodFPrimeMultiset,Multiset.count_bind,hcount]
theorem mem_prodFSupport_iff
    {α:Type*} (I:Finset α) (n:α -> ℕ) (p:ℕ) :
    p ∈ prodFSupport I n <-> 0 < prodFExponent I n p:=by
  classical
  rw [prodFSupport,prodFExponent,Multiset.mem_toFinset]
  exact (Multiset.count_pos (a:=p) (s:=prodFPrimeMultiset I n)).symm
theorem factorization_prod_apply
    {α:Type*} (I:Finset α) (n:α -> ℕ)
    (hpos:∀ i,i ∈ I -> 0 < n i) (p:ℕ) :
    (∏ i ∈ I,n i).factorization p
      =
    ∑ i ∈ I,(n i).factorization p:=by
  classical
  have hne:∀ i ∈ I,n i ≠ 0:=fun i hi => (hpos i hi).ne'
  have h:=congrArg (fun q:ℕ →₀ ℕ => q p)
    (Nat.factorization_prod (S:=I) (g:=n) hne)
  simpa using! h
theorem factorization_even_of_isSquare
    {n:ℕ} (hn:n ≠ 0) (hsq:IsSquare n) (p:ℕ) :
    Even (n.factorization p):=by
  rcases hsq with ⟨r,hr⟩
  have hr_ne:r ≠ 0:=by
    intro h0
    apply hn
    rw [hr,h0,zero_mul]
  rw [hr]
  have hfac:(r*r).factorization p=(r.factorization+r.factorization) p:=by
    simpa using!
      (congrArg (fun q:ℕ →₀ ℕ => q p)
        (Nat.factorization_mul hr_ne hr_ne))
  rw [hfac]
  simp [Finsupp.add_apply]
theorem isSquare_of_forall_factorization_even
    {n:ℕ} (hn:n ≠ 0) (heven:∀ p,Even (n.factorization p)) :
    IsSquare n:=by
  let half:ℕ →₀ ℕ:=n.factorization.mapRange (fun k => k / 2) (by simp)
  let r:ℕ:=half.prod fun p e => p ^ e
  have hhalf_support:∀ p ∈ half.support,Nat.Prime p:=by
    intro p hp
    have hp':p ∈ n.factorization.support:=by
      exact Finsupp.support_mapRange hp
    rw [Nat.support_factorization] at hp'
    exact Nat.prime_of_mem_primeFactors hp'
  have hrfac:r.factorization=half:=by
    dsimp [r]
    rw [Finsupp.prod,Nat.factorization_prod (fun p hp => pow_ne_zero _ (hhalf_support p hp).ne_zero)]
    ext p
    rw [Finsupp.finset_sum_apply]
    by_cases hp:p ∈ half.support
    . rw [Finset.sum_eq_single p]
      . rw [(hhalf_support p hp).factorization_pow,Finsupp.single_eq_same]
      . intro q hq hqp;rw [(hhalf_support q hq).factorization_pow];exact Finsupp.single_eq_of_ne hqp.symm
      . intro h;exact absurd hp h
    . rw [Finset.sum_eq_zero]
      . exact (Finsupp.notMem_support_iff.mp hp).symm
      . intro q hq;simp [(hhalf_support q hq).factorization_pow,show q ≠ p from fun h => hp (h ▸ hq)]
  have hr_ne:r ≠ 0:=by
    dsimp [r]
    exact half.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hhalf_support p hp).ne_zero
  have hrrfac:(r*r).factorization=n.factorization:=by
    rw [Nat.factorization_mul hr_ne hr_ne,hrfac]
    ext p
    simp [half,Finsupp.mapRange_apply]
    simpa [two_mul] using! Nat.two_mul_div_two_of_even (heven p)
  have hEq:r*r=n :=
    Nat.eq_of_factorization_eq (mul_ne_zero hr_ne hr_ne) hn fun p => by
      exact congrFun (congrArg DFunLike.coe hrrfac) p
  exact ⟨r,hEq.symm⟩
theorem mem_sfKernel_iff_odd_factorization (n p:ℕ) :
    p ∈ sfKernel n <-> Odd (n.factorization p):=by
  constructor
  . intro hp
    rw [sfKernel,Finset.mem_filter] at hp
    exact Nat.not_even_iff_odd.mp (Nat.not_even_iff.mpr hp.2)
  . intro hp
    have hne:n.factorization p ≠ 0:=by
      intro hzero
      rw [hzero] at hp
      exact Nat.not_odd_zero hp
    have hmem:p ∈ n.factorization.support:=Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hmem
    rw [sfKernel,Finset.mem_filter]
    exact ⟨hmem,Nat.not_even_iff.mp (Nat.not_even_iff_odd.mpr hp)⟩
theorem even_prodFExponent_iff_even_factorization_sum
    {α:Type*} (I:Finset α) (n:α -> ℕ) (p:ℕ) :
    Even (prodFExponent I n p)
      <->
    Even (∑ i ∈ I,(n i).factorization p):=by
  classical
  rw [prodFExponent_eq_card_filter]
  have hfilter :
      (I.filter fun i => p ∈ sfKernel (n i))
        =
      (I.filter fun i => Odd ((n i).factorization p)):=by
    ext i
    simp [mem_sfKernel_iff_odd_factorization]
  rw [hfilter]
  exact (Finset.even_sum_iff_even_card_odd
    (s:=I) (f:=fun i => (n i).factorization p)).symm
theorem prod_f_eq_coordChar
    {α:Type*} (I:Finset α) (n:α -> ℕ) (omega:Omega) :
    (∏ i ∈ I,f omega (n i))
      =
    coordChar (prodFSupport I n) (prodFExponent I n) omega:=by
  classical
  let m:Multiset ℕ:=prodFPrimeMultiset I n
  calc
    (∏ i ∈ I,f omega (n i))
        = (m.map fun p => eps omega p).prod:=by
          simp [m,prodFPrimeMultiset,f,Multiset.map_bind,Multiset.prod_bind]
    _=∏ p ∈ m.toFinset,eps omega p ^ m.count p:=by
          rw [Finset.prod_multiset_map_count]
    _=coordChar (prodFSupport I n) (prodFExponent I n) omega:=by
          simp [coordChar,prodFSupport,prodFExponent,m]
theorem prod_parity_indicator (P:Finset ℕ) (k:ℕ -> ℕ) :
    (∏ p:P,(if Even (k p) then (1:ℝ) else 0))
      =
    if (∀ p,p ∈ P -> Even (k p)) then 1 else 0:=by
  by_cases hpar:∀ p,p ∈ P -> Even (k p)
  . rw [if_pos hpar]
    exact Finset.prod_eq_one fun p _ => by
      simp [hpar p p.property]
  . rw [if_neg hpar]
    push Not at hpar
    rcases hpar with ⟨p,hp,hp_odd_exp⟩
    exact
      Finset.prod_eq_zero
        (s:=Finset.univ)
        (i:=⟨p,hp⟩)
        (by simp)
        (by simp [hp_odd_exp])
theorem isSquare_prod_iff_prodFParity
  {α:Type*}
  (I:Finset α)
  (n:α -> ℕ)
  (hpos:∀ i,i ∈ I -> 0 < n i) :
  IsSquare (∏ i ∈ I,n i)
    <->
  ∀ p,p ∈ prodFSupport I n -> Even (prodFExponent I n p):=by
  classical
  have hprod_ne:(∏ i ∈ I,n i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (hpos i hi).ne'
  constructor
  . intro hsq p _hp
    have hval:=factorization_even_of_isSquare hprod_ne hsq p
    rw [factorization_prod_apply I n hpos p] at hval
    exact (even_prodFExponent_iff_even_factorization_sum I n p).mpr hval
  . intro hpar
    refine isSquare_of_forall_factorization_even hprod_ne fun p => ?_
    rw [factorization_prod_apply I n hpos p]
    refine (even_prodFExponent_iff_even_factorization_sum I n p).mp ?_
    by_cases hp:p ∈ prodFSupport I n
    . exact hpar p hp
    . have hnot_pos:¬ 0 < prodFExponent I n p:=by
        intro hpos_exp
        exact hp ((mem_prodFSupport_iff I n p).mpr hpos_exp)
      have hzero:prodFExponent I n p=0:=Nat.eq_zero_of_not_pos hnot_pos
      rw [hzero]
      exact Even.zero
theorem squareIndicator_eq_prodFParity
  {α:Type*}
  (I:Finset α)
  (n:α -> ℕ)
  (hpos:∀ i,i ∈ I -> 0 < n i) :
  squareIndicator (∏ i ∈ I,n i)
    =
  if (∀ p,p ∈ prodFSupport I n -> Even (prodFExponent I n p)) then 1 else 0
    := by
  classical
  have hiff:=isSquare_prod_iff_prodFParity I n hpos
  by_cases hsq:IsSquare (∏ i ∈ I,n i)
  . rw [squareIndicator,if_pos hsq,if_pos (hiff.mp hsq)]
  . have hnot :
        ¬ ∀ p,p ∈ prodFSupport I n -> Even (prodFExponent I n p):=by
      intro hpar
      exact hsq (hiff.mpr hpar)
    rw [squareIndicator,if_neg hsq,if_neg hnot]
theorem integral_prod_f_indexed
  {α:Type*}
  (I:Finset α)
  (n:α -> ℕ)
  (hpos:∀ i,i ∈ I -> 0 < n i) :
  ∫ omega,(∏ i ∈ I,f omega (n i)) ∂ mu =
    squareIndicator (∏ i ∈ I,n i):=by
  have hfun :
      (fun omega:Omega => ∏ i ∈ I,f omega (n i))
        =
      fun omega:Omega => coordChar (prodFSupport I n) (prodFExponent I n) omega:=by
    funext omega
    exact prod_f_eq_coordChar I n omega
  rw [hfun,integral_coordChar,squareIndicator_eq_prodFParity I n hpos,
    prod_parity_indicator]
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.Multiplicativity
open scoped BigOperators
namespace Erdos
namespace Problem1144
theorem sfKernel_prime_mul_of_not_dvd
    {p m:ℕ} (hp:p.Prime) (hm:0 < m) (hpm:¬ p ∣ m) :
    sfKernel (p*m)=insert p (sfKernel m):=by
  ext q
  by_cases hq:q=p
  . subst q
    have hodd:Odd ((p*m).factorization p):=by
      rw [Nat.factorization_mul hp.ne_zero hm.ne']
      simp [hp.factorization,Nat.factorization_eq_zero_of_not_dvd hpm]
    rw [Finset.mem_insert,mem_sfKernel_iff_odd_factorization]
    constructor
    . intro _
      exact Or.inl rfl
    . intro _
      exact hodd
  . have hfac:(p*m).factorization q=m.factorization q:=by
      rw [Nat.factorization_mul hp.ne_zero hm.ne',hp.factorization]
      simp [hq]
    rw [Finset.mem_insert,mem_sfKernel_iff_odd_factorization,
      mem_sfKernel_iff_odd_factorization,hfac]
    simp [hq]
theorem not_mem_sfKernel_of_not_dvd
    {p m:ℕ} (hpm:¬ p ∣ m) :
    p ∉ sfKernel m:=by
  intro hp_mem
  have hodd:Odd (m.factorization p) :=
    (mem_sfKernel_iff_odd_factorization m p).mp hp_mem
  have hzero:m.factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd hpm
  rw [hzero] at hodd
  exact Nat.not_odd_zero hodd
theorem f_prime_mul_of_not_dvd
    (omega:Omega) {p m:ℕ}
    (hp:p.Prime) (hm:0 < m) (hpm:¬ p ∣ m) :
    f omega (p*m)=eps omega p*f omega m:=by
  have hnotmem:p ∉ sfKernel m:=not_mem_sfKernel_of_not_dvd hpm
  rw [f,sfKernel_prime_mul_of_not_dvd hp hm hpm]
  rw [Finset.prod_insert hnotmem]
  rfl
theorem f_mul_prime_of_not_dvd
    (omega:Omega) {p m:ℕ}
    (hp:p.Prime) (hm:0 < m) (hpm:¬ p ∣ m) :
    f omega (m*p)=f omega m*eps omega p:=by
  rw [mul_comm m p,f_prime_mul_of_not_dvd omega hp hm hpm,mul_comm]
theorem sfKernel_prime_mul
    {p m:ℕ} (hp:p.Prime) (hm:0 < m) :
    sfKernel (p*m) =
      if p ∈ sfKernel m then (sfKernel m).erase p
      else insert p (sfKernel m):=by
  classical
  by_cases hpmem:p ∈ sfKernel m
  . rw [if_pos hpmem]
    have hpodd:Odd (m.factorization p) :=
      (mem_sfKernel_iff_odd_factorization m p).mp hpmem
    ext q
    have hfac :
        (p*m).factorization q=p.factorization q+m.factorization q:=by
      simpa [Finsupp.add_apply] using! congrFun
        (congrArg DFunLike.coe
          (Nat.factorization_mul hp.ne_zero hm.ne')) q
    rw [Finset.mem_erase,mem_sfKernel_iff_odd_factorization,
      mem_sfKernel_iff_odd_factorization,hfac,hp.factorization]
    by_cases hqp:q=p
    . subst q
      simp [hpodd]
    . simp [hqp]
  . rw [if_neg hpmem]
    have hpnotodd:¬ Odd (m.factorization p):=by
      simpa [mem_sfKernel_iff_odd_factorization] using! hpmem
    ext q
    have hfac :
        (p*m).factorization q=p.factorization q+m.factorization q:=by
      simpa [Finsupp.add_apply] using! congrFun
        (congrArg DFunLike.coe
          (Nat.factorization_mul hp.ne_zero hm.ne')) q
    rw [Finset.mem_insert,mem_sfKernel_iff_odd_factorization,
      mem_sfKernel_iff_odd_factorization,hfac,hp.factorization]
    by_cases hqp:q=p
    . subst q
      have heven:Even (m.factorization p) :=
        Nat.not_odd_iff_even.mp hpnotodd
      have hodd:Odd (1+m.factorization p):=by
        simpa [add_comm] using! heven.add_one
      simp [hodd]
    . simp [hqp]
theorem f_prime_mul
    (omega:Omega) {p m:ℕ} (hp:p.Prime) (hm:0 < m) :
    f omega (p*m)=eps omega p*f omega m:=by
  classical
  rw [f,sfKernel_prime_mul hp hm]
  by_cases hpmem:p ∈ sfKernel m
  . rw [if_pos hpmem]
    change (∏ q ∈ (sfKernel m).erase p,eps omega q) =
      eps omega p*∏ q ∈ sfKernel m,eps omega q
    rw [<- Finset.mul_prod_erase (sfKernel m) (eps omega) hpmem]
    rw [<- mul_assoc,eps_mul_self,one_mul]
  . rw [if_neg hpmem,Finset.prod_insert hpmem]
    rfl
theorem f_mul_prime
    (omega:Omega) {p m:ℕ} (hp:p.Prime) (hm:0 < m) :
    f omega (m*p)=f omega m*eps omega p:=by
  rw [mul_comm m p,f_prime_mul omega hp hm,mul_comm]
theorem f_mul_of_pos
    (omega:Omega) {m n:ℕ} (hm:0 < m) (hn:0 < n) :
    f omega (m*n)=f omega m*f omega n:=by
  let motive:ℕ -> Prop:=fun a ↦
    a=0 \/ ∀ b:ℕ,0 < b -> f omega (a*b)=f omega a*f omega b
  have hall:∀ a:ℕ,motive a:=by
    apply induction_on_primes
    . exact Or.inl rfl
    . exact Or.inr (by intro b hb;simp)
    . intro p a hp ih
      by_cases ha:a=0
      . exact Or.inl (by simp [ha])
      . have haPos:0 < a:=Nat.pos_of_ne_zero ha
        have ihMul:∀ b:ℕ,0 < b ->
            f omega (a*b)=f omega a*f omega b :=
          ih.resolve_left ha
        refine Or.inr ?_
        intro b hb
        calc
          f omega ((p*a)*b)=f omega (p*(a*b)):=by
            rw [mul_assoc]
          _=eps omega p*f omega (a*b) :=
            f_prime_mul omega hp (Nat.mul_pos haPos hb)
          _=eps omega p*(f omega a*f omega b):=by
            rw [ihMul b hb]
          _=(eps omega p*f omega a)*f omega b:=by ring
          _=f omega (p*a)*f omega b:=by
            rw [f_prime_mul omega hp haPos]
  exact (hall m).resolve_left hm.ne' n hn
theorem f_mul_of_ne_zero
    (omega:Omega) {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0) :
    f omega (m*n)=f omega m*f omega n :=
  f_mul_of_pos omega (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
public noncomputable def fMonoidWithZeroHom (omega:Omega):ℕ →*₀ ℝ where
  toFun n:=if n=0 then 0 else f omega n
  map_zero':=by simp
  map_one':=by simp
  map_mul' m n:=by
    by_cases hm:m=0
    . simp [hm]
    by_cases hn:n=0
    . simp [hn]
    simp only [hm,hn,mul_eq_zero,or_false,ite_false]
    exact f_mul_of_ne_zero omega hm hn
@[simp] theorem fMonoidWithZeroHom_apply_of_pos
    (omega:Omega) {n:ℕ} (hn:0 < n) :
    fMonoidWithZeroHom omega n=f omega n:=by
  simp [fMonoidWithZeroHom,hn.ne']
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.Targets
open MeasureTheory Filter
namespace Erdos
namespace Problem1144
public noncomputable def normSum (omega:Omega) (N:ℕ):ℝ :=
  S omega (N+1) / Real.sqrt (((N+1:ℕ):ℝ))
theorem measurable_normSum (N:ℕ) :
    Measurable fun omega:Omega => normSum omega N:=by
  unfold normSum
  exact (measurable_S (N+1)).div_const _
theorem abs_normSum_le_sqrt (omega:Omega) (N:ℕ) :
    |normSum omega N| <= Real.sqrt (((N+1:ℕ):ℝ)):=by
  rw [normSum,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_pos:0 < Real.sqrt (((N+1:ℕ):ℝ)) :=
    Real.sqrt_pos_of_pos (by positivity)
  rw [div_le_iff₀ hsqrt_pos]
  have hS:=abs_S_le omega (N+1)
  rw [<- pow_two,Real.sq_sqrt (by positivity)]
  exact hS
public def SquareTarget:Prop :=
  ∀ᵐ omega ∂ mu,∀ A:ℝ,∃ᶠ r:ℕ in atTop,A ≤ Y omega r
public def Erdos1144:Prop :=
  ∀ᵐ omega ∂ mu,∀ A:ℝ,∃ᶠ N:ℕ in atTop,A ≤ normSum omega N
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperDecomposition
open scoped BigOperators
namespace Erdos
namespace Problem1144
public def IsXSmooth (X n:ℕ):Prop :=
  ∀ p ∈ n.primeFactors,p ≤ X
theorem not_isXSmooth_iff_exists_large_prime_of_ne_zero
    (X n:ℕ) (hn:n ≠ 0) :
    ¬ IsXSmooth X n <->
      ∃ p:ℕ,p.Prime /\ X < p /\ p ∣ n:=by
  constructor
  . intro h
    unfold IsXSmooth at h
    push Not at h
    rcases h with ⟨p,hp_mem,hXp⟩
    exact
      ⟨p,Nat.prime_of_mem_primeFactors hp_mem,hXp,
        Nat.dvd_of_mem_primeFactors hp_mem⟩
  . rintro ⟨p,hp,hXp,hpn⟩ hsmooth
    have hp_mem:p ∈ n.primeFactors:=hp.mem_primeFactors hpn hn
    exact not_lt_of_ge (hsmooth p hp_mem) hXp
public noncomputable def smoothSum (omega:Omega) (X N:ℕ):ℝ :=
  by
    classical
    exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),f omega n
public noncomputable def roughSum (omega:Omega) (X N:ℕ):ℝ :=
  by
    classical
    exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ IsXSmooth X n),f omega n
public noncomputable def roughSet (X N:ℕ):Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 N).filter (fun n => ¬ IsXSmooth X n)
theorem mem_roughSet {X N n:ℕ} :
    n ∈ roughSet X N <-> n ∈ Finset.Icc 1 N /\ ¬ IsXSmooth X n:=by
  classical
  rw [roughSet,Finset.mem_filter]
theorem S_eq_smoothSum_add_roughSum
    (omega:Omega) (X N:ℕ) :
    S omega N=smoothSum omega X N+roughSum omega X N:=by
  classical
  unfold S smoothSum roughSum
  rw [<- Finset.sum_filter_add_sum_filter_not
    (s:=Finset.Icc 1 N)
    (p:=fun n => IsXSmooth X n)
    (f:=fun n => f omega n)]
theorem roughSum_eq_sum_roughSet
    (omega:Omega) (X N:ℕ) :
    roughSum omega X N=∑ n ∈ roughSet X N,f omega n:=by
  classical
  rfl
theorem prime_dvd_le_of_mem_Icc
    {p n N:ℕ}
    (hn:n ∈ Finset.Icc 1 N) (hpn:p ∣ n) :
    p <= N:=by
  have hn_pos:0 < n:=(Finset.mem_Icc.mp hn).1
  have hnN:n <= N:=(Finset.mem_Icc.mp hn).2
  exact (Nat.le_of_dvd hn_pos hpn).trans hnN
public noncomputable def largePrimeInterval (X N:ℕ):Finset ℕ :=
  (Finset.Icc (X+1) N).filter (fun p => p.Prime)
theorem mem_largePrimeInterval {X N p:ℕ} :
    p ∈ largePrimeInterval X N <-> p.Prime /\ X < p /\ p <= N:=by
  rw [largePrimeInterval,Finset.mem_filter,Finset.mem_Icc]
  constructor
  . rintro ⟨⟨hXp,hpN⟩,hp⟩
    exact ⟨hp,Nat.lt_of_succ_le hXp,hpN⟩
  . rintro ⟨hp,hXp,hpN⟩
    exact ⟨⟨Nat.succ_le_of_lt hXp,hpN⟩,hp⟩
public noncomputable def largePrimePairs (X N:ℕ) :
    Finset (Sigma fun _p:ℕ => ℕ) :=
  (largePrimeInterval X N).sigma fun p => Finset.Icc 1 (N / p)
theorem mem_largePrimePairs {X N:ℕ} {a:Sigma fun _p:ℕ => ℕ} :
    a ∈ largePrimePairs X N <->
      a.1 ∈ largePrimeInterval X N /\ a.2 ∈ Finset.Icc 1 (N / a.1):=by
  rw [largePrimePairs,Finset.mem_sigma]
theorem exists_largePrimeInterval_of_not_isXSmooth
    {X N n:ℕ}
    (hn:n ∈ Finset.Icc 1 N) (hrough:¬ IsXSmooth X n) :
    ∃ p ∈ largePrimeInterval X N,p ∣ n:=by
  have hn_pos:0 < n:=lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1
  have hn_ne:n ≠ 0:=hn_pos.ne'
  rcases (not_isXSmooth_iff_exists_large_prime_of_ne_zero X n hn_ne).mp hrough with
    ⟨p,hp,hXp,hpn⟩
  exact
    ⟨p,
      (mem_largePrimeInterval (X:=X) (N:=N) (p:=p)).mpr
        ⟨hp,hXp,prime_dvd_le_of_mem_Icc hn hpn⟩,
      hpn⟩
theorem large_prime_unique_of_lt_square
    {X N n p q:ℕ}
    (hN:N < X ^ 2)
    (hn:n ∈ Finset.Icc 1 N)
    (hp:p.Prime) (hXp:X < p) (hpn:p ∣ n)
    (hq:q.Prime) (hXq:X < q) (hqn:q ∣ n) :
    p=q:=by
  by_contra hpq_ne
  have hcop:p.Coprime q:=(Nat.coprime_primes hp hq).mpr hpq_ne
  have hpq_dvd:p*q ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd hpn hqn
  have hn_pos:0 < n:=lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1
  have hpq_le_n:p*q <= n:=Nat.le_of_dvd hn_pos hpq_dvd
  have hn_le_N:n <= N:=(Finset.mem_Icc.mp hn).2
  have hpq_le_N:p*q <= N:=hpq_le_n.trans hn_le_N
  have hXsq_lt_pq:X ^ 2 < p*q:=by
    simpa [pow_two] using! Nat.mul_lt_mul_of_lt_of_lt hXp hXq
  have hN_lt_pq:N < p*q:=hN.trans hXsq_lt_pq
  exact not_lt_of_ge hpq_le_N hN_lt_pq
theorem isXSmooth_of_lt
    {X m:ℕ} (hmX:m < X) :
    IsXSmooth X m:=by
  intro q hq
  exact (Nat.le_of_mem_primeFactors hq).trans hmX.le
theorem quotient_lt_X_of_le_div_large
    {X N p m:ℕ}
    (hN:N < X ^ 2) (hXp:X < p) (hm_le:m <= N / p) :
    m < X:=by
  have hXpos:0 < X:=by
    by_contra hXnot
    have hXzero:X=0:=Nat.eq_zero_of_not_pos hXnot
    simp [hXzero] at hN
  by_contra hm_not
  have hXm:X <= m:=le_of_not_gt hm_not
  have hm_pos:0 < m:=lt_of_lt_of_le hXpos hXm
  have hmp_le_N:m*p <= N:=Nat.mul_le_of_le_div p m N hm_le
  have hXsq_lt_mp:X ^ 2 < m*p:=by
    simpa [pow_two] using! Nat.mul_lt_mul_of_le_of_lt hXm hXp hm_pos
  exact not_lt_of_ge hmp_le_N (hN.trans hXsq_lt_mp)
theorem not_dvd_of_le_div_large
    {X N p m:ℕ}
    (hN:N < X ^ 2) (hXp:X < p) (hm_pos:0 < m)
    (hm_le:m <= N / p) :
    ¬ p ∣ m:=by
  have hmX:m < X:=quotient_lt_X_of_le_div_large hN hXp hm_le
  exact Nat.not_dvd_of_pos_of_lt hm_pos (hmX.trans hXp)
public noncomputable def largePrimeContribution
    (omega:Omega) (X N:ℕ):ℝ :=
  ∑ p ∈ largePrimeInterval X N,eps omega p*S omega (N / p)
theorem largePrimeContribution_eq_pairSum
    (omega:Omega) {X N:ℕ} (hN:N < X ^ 2) :
    largePrimeContribution omega X N =
      ∑ p ∈ largePrimeInterval X N,
        ∑ m ∈ Finset.Icc 1 (N / p),f omega (p*m):=by
  unfold largePrimeContribution S
  refine Finset.sum_congr rfl fun p hp_mem => ?_
  rcases (mem_largePrimeInterval (X:=X) (N:=N) (p:=p)).mp hp_mem with
    ⟨hp_prime,hXp,_⟩
  calc
    eps omega p*(∑ m ∈ Finset.Icc 1 (N / p),f omega m)
        = ∑ m ∈ Finset.Icc 1 (N / p),eps omega p*f omega m:=by
          rw [Finset.mul_sum]
    _=∑ m ∈ Finset.Icc 1 (N / p),f omega (p*m):=by
          refine Finset.sum_congr rfl fun m hm_mem => ?_
          have hm_pos:0 < m :=
            lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hm_mem).1
          have hm_le:m <= N / p:=(Finset.mem_Icc.mp hm_mem).2
          have hpm:¬ p ∣ m :=
            not_dvd_of_le_div_large hN hXp hm_pos hm_le
          exact (f_prime_mul_of_not_dvd omega hp_prime hm_pos hpm).symm
theorem largePrimePair_product_mem_roughSet
    {X N:ℕ}
    {a:Sigma fun _p:ℕ => ℕ}
    (ha:a ∈ largePrimePairs X N) :
    a.1*a.2 ∈ roughSet X N:=by
  rcases (mem_largePrimePairs (X:=X) (N:=N) (a:=a)).mp ha with
    ⟨hp_mem,hm_mem⟩
  rcases (mem_largePrimeInterval (X:=X) (N:=N) (p:=a.1)).mp hp_mem with
    ⟨hp_prime,hXp,_⟩
  have hm_pos:0 < a.2 :=
    lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hm_mem).1
  have hm_le:a.2 <= N / a.1:=(Finset.mem_Icc.mp hm_mem).2
  have hmul_pos:0 < a.1*a.2 :=
    Nat.mul_pos hp_prime.pos hm_pos
  have hmul_le_N:a.1*a.2 <= N:=by
    simpa [mul_comm] using! Nat.mul_le_of_le_div a.1 a.2 N hm_le
  have hnot_smooth:¬ IsXSmooth X (a.1*a.2):=by
    rw [not_isXSmooth_iff_exists_large_prime_of_ne_zero X (a.1*a.2)
      hmul_pos.ne']
    exact ⟨a.1,hp_prime,hXp,dvd_mul_right a.1 a.2⟩
  rw [mem_roughSet]
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hmul_pos,hmul_le_N⟩,hnot_smooth⟩
theorem largePrimePair_product_injective
    {X N:ℕ} (hN:N < X ^ 2)
    {a b:Sigma fun _p:ℕ => ℕ}
    (ha:a ∈ largePrimePairs X N)
    (hb:b ∈ largePrimePairs X N)
    (hab:a.1*a.2=b.1*b.2) :
    a=b:=by
  rcases a with ⟨p,m⟩
  rcases b with ⟨q,k⟩
  simp only at ha hb hab ⊢
  rcases (mem_largePrimePairs (X:=X) (N:=N)
      (a:=(⟨p,m⟩:Sigma fun _p:ℕ => ℕ))).mp ha with
    ⟨hp_mem,hm_mem⟩
  rcases (mem_largePrimePairs (X:=X) (N:=N)
      (a:=(⟨q,k⟩:Sigma fun _p:ℕ => ℕ))).mp hb with
    ⟨hq_mem,hk_mem⟩
  rcases (mem_largePrimeInterval (X:=X) (N:=N) (p:=p)).mp hp_mem with
    ⟨hp_prime,hXp,_⟩
  rcases (mem_largePrimeInterval (X:=X) (N:=N) (p:=q)).mp hq_mem with
    ⟨hq_prime,hXq,_⟩
  have hn_mem:p*m ∈ Finset.Icc 1 N :=
    (mem_roughSet.mp
      (largePrimePair_product_mem_roughSet
        (a:=(⟨p,m⟩:Sigma fun _p:ℕ => ℕ)) ha)).1
  have hpq:p=q:=by
    exact large_prime_unique_of_lt_square
      (X:=X) (N:=N) (n:=p*m) (p:=p) (q:=q)
      hN hn_mem
      hp_prime hXp (dvd_mul_right p m)
      hq_prime hXq ⟨k,hab⟩
  subst q
  have hmk:m=k:=Nat.mul_left_cancel hp_prime.pos hab
  subst k
  rfl
theorem exists_largePrimePair_product_eq_of_mem_roughSet
    {X N n:ℕ}
    (hn:n ∈ roughSet X N) :
    ∃ a ∈ largePrimePairs X N,a.1*a.2=n:=by
  rcases (mem_roughSet.mp hn) with ⟨hnIcc,hrough⟩
  rcases exists_largePrimeInterval_of_not_isXSmooth hnIcc hrough with
    ⟨p,hp_mem,hpn⟩
  let m:ℕ:=n / p
  have hn_pos:0 < n:=lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hnIcc).1
  rcases (mem_largePrimeInterval (X:=X) (N:=N) (p:=p)).mp hp_mem with
    ⟨hp_prime,_,_⟩
  have hp_le_n:p <= n:=Nat.le_of_dvd hn_pos hpn
  have hm_pos:0 < m:=Nat.div_pos hp_le_n hp_prime.pos
  have hm_le:m <= N / p :=
    Nat.div_le_div_right (Finset.mem_Icc.mp hnIcc).2
  refine
    ⟨⟨p,m⟩,
      (mem_largePrimePairs (X:=X) (N:=N)
        (a:=(⟨p,m⟩:Sigma fun _p:ℕ => ℕ))).mpr
        ⟨hp_mem,Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hm_pos,hm_le⟩⟩,
      ?_⟩
  dsimp [m]
  simpa [mul_comm] using! (Nat.div_mul_cancel hpn)
theorem largePrimePair_sum_eq_roughSum
    (omega:Omega) {X N:ℕ} (hN:N < X ^ 2) :
    (∑ a ∈ largePrimePairs X N,f omega (a.1*a.2)) =
      roughSum omega X N:=by
  rw [roughSum_eq_sum_roughSet]
  exact Finset.sum_bij
    (fun a _ha => a.1*a.2)
    (fun a ha => largePrimePair_product_mem_roughSet ha)
    (fun a₁ ha₁ a₂ ha₂ hEq =>
      largePrimePair_product_injective hN ha₁ ha₂ hEq)
    (fun n hn => by
      rcases exists_largePrimePair_product_eq_of_mem_roughSet hn with
        ⟨a,ha,hprod⟩
      exact ⟨a,ha,hprod⟩)
    (fun _ _ => rfl)
theorem roughSum_eq_largePrimeContribution
    (omega:Omega) {X N:ℕ} (hN:N < X ^ 2) :
    roughSum omega X N=largePrimeContribution omega X N:=by
  rw [<- largePrimePair_sum_eq_roughSum omega hN]
  rw [largePrimeContribution_eq_pairSum omega hN]
  rw [largePrimePairs,Finset.sum_sigma']
theorem S_eq_smoothSum_add_largePrimeContribution
    (omega:Omega) {X N:ℕ} (hN:N < X ^ 2) :
    S omega N=smoothSum omega X N+largePrimeContribution omega X N:=by
  rw [S_eq_smoothSum_add_roughSum omega X N,
    roughSum_eq_largePrimeContribution omega hN]
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperProcess
open MeasureTheory
open scoped BigOperators
namespace Erdos
namespace Problem1144
public noncomputable def cutoffNormSum (omega:Omega) (N:ℕ):ℝ :=
  S omega N / Real.sqrt (N:ℝ)
theorem normSum_eq_cutoffNormSum_succ (omega:Omega) (N:ℕ) :
    normSum omega N=cutoffNormSum omega (N+1):=by
  rfl
public noncomputable def smoothProcess (omega:Omega) (X N:ℕ):ℝ :=
  smoothSum omega X N / Real.sqrt (N:ℝ)
public noncomputable def smoothPairCount (X N:ℕ):ℝ :=
  by
    classical
    exact
      ∑ a ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
        ∑ b ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
          squareIndicator (a*b)
public noncomputable def smoothSquarePairSet (X N:ℕ) :
    Finset (Sigma fun _a:ℕ => ℕ) :=
  by
    classical
    let S:=(Finset.Icc 1 N).filter (fun n => IsXSmooth X n)
    exact S.sigma fun a => S.filter fun b => IsSquare (a*b)
public noncomputable def smoothSquareKernelSet (X B:ℕ):Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 B).filter fun d => Squarefree d /\ IsXSmooth X d
public noncomputable def smoothSquareKernelWeight (X B:ℕ):ℝ :=
  ∑ d ∈ smoothSquareKernelSet X B,(d:ℝ)⁻¹
public noncomputable def smoothKernelTripleSet (X N:ℕ) :
    Finset (Sigma fun _d:ℕ => ℕ × ℕ) :=
  by
    classical
    exact
      (smoothSquareKernelSet X N).sigma fun d =>
        (Finset.Icc 1 (Nat.sqrt (N / d))).product
          (Finset.Icc 1 (Nat.sqrt (N / d)))
public def smoothKernelTripleToPair (t:Sigma fun _d:ℕ => ℕ × ℕ) :
    Sigma fun _a:ℕ => ℕ :=
  ⟨t.2.1 ^ 2*t.1,t.2.2 ^ 2*t.1⟩
theorem smoothPairCount_eq_card_smoothSquarePairSet (X N:ℕ) :
    smoothPairCount X N=(smoothSquarePairSet X N).card:=by
  classical
  unfold smoothPairCount smoothSquarePairSet squareIndicator
  simp
theorem odd_factorization_sq_mul_squarefree_iff_dvd
    {n d u p:ℕ} (hu:u ≠ 0) (hd:Squarefree d)
    (h:u ^ 2*d=n) (hp:p.Prime) :
    Odd (n.factorization p) <-> p ∣ d:=by
  have hd_ne:d ≠ 0:=hd.ne_zero
  have hfac :
      n.factorization p=2*u.factorization p+d.factorization p:=by
    rw [<- h]
    have hmul :=
      congrArg (fun q:ℕ →₀ ℕ => q p)
        (Nat.factorization_mul (pow_ne_zero 2 hu) hd_ne)
    simpa [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
      two_mul] using! hmul
  constructor
  . intro hodd
    by_contra hnot
    have hd0:d.factorization p=0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hfac,hd0,add_zero] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨u.factorization p,by ring⟩
  . intro hpd
    have hd1:d.factorization p=1 :=
      Nat.factorization_eq_one_of_squarefree hd hp hpd
    rw [hfac,hd1]
    exact ⟨u.factorization p,by ring⟩
theorem squarefree_parts_eq_of_mul_square
    {a b da db ua ub:ℕ}
    (hua:ua ≠ 0) (hub:ub ≠ 0)
    (hda:Squarefree da) (hdb:Squarefree db)
    (ha:ua ^ 2*da=a) (hb:ub ^ 2*db=b)
    (hsq:IsSquare (a*b)) :
    da=db:=by
  have ha_ne:a ≠ 0:=by
    rw [<- ha]
    exact mul_ne_zero (pow_ne_zero 2 hua) hda.ne_zero
  have hb_ne:b ≠ 0:=by
    rw [<- hb]
    exact mul_ne_zero (pow_ne_zero 2 hub) hdb.ne_zero
  rw [Nat.Squarefree.ext_iff hda hdb]
  intro p hp
  have hfac_mul :
      (a*b).factorization p =
        a.factorization p+b.factorization p:=by
    have h :=
      congrArg (fun q:ℕ →₀ ℕ => q p)
        (Nat.factorization_mul ha_ne hb_ne)
    simpa [Finsupp.add_apply] using! h
  have heven_sum:Even (a.factorization p+b.factorization p):=by
    have heven:=factorization_even_of_isSquare
      (mul_ne_zero ha_ne hb_ne) hsq p
    simpa [hfac_mul] using! heven
  have hodd_iff:Odd (a.factorization p) <-> Odd (b.factorization p) :=
    Nat.even_add'.mp heven_sum
  constructor
  . intro hpda
    have haodd:Odd (a.factorization p) :=
      (odd_factorization_sq_mul_squarefree_iff_dvd hua hda ha hp).mpr hpda
    exact
      (odd_factorization_sq_mul_squarefree_iff_dvd hub hdb hb hp).mp
        (hodd_iff.mp haodd)
  . intro hpdb
    have hbodd:Odd (b.factorization p) :=
      (odd_factorization_sq_mul_squarefree_iff_dvd hub hdb hb hp).mpr hpdb
    exact
      (odd_factorization_sq_mul_squarefree_iff_dvd hua hda ha hp).mp
        (hodd_iff.mpr hbodd)
theorem exists_common_squarefree_kernel_of_mul_square
    {a b:ℕ} (ha_pos:0 < a) (hb_pos:0 < b)
    (hsq:IsSquare (a*b)) :
    ∃ d u v:ℕ,Squarefree d /\ 0 < u /\ 0 < v /\
      u ^ 2*d=a /\ v ^ 2*d=b:=by
  rcases Nat.sq_mul_squarefree_of_pos ha_pos with
    ⟨da,ua,hda_pos,hua_pos,ha,hda⟩
  rcases Nat.sq_mul_squarefree_of_pos hb_pos with
    ⟨db,ub,_hdb_pos,hub_pos,hb,hdb⟩
  have hdeq:da=db :=
    squarefree_parts_eq_of_mul_square
      hua_pos.ne' hub_pos.ne' hda hdb ha hb hsq
  exact ⟨db,ua,ub,hdb,hua_pos,hub_pos,by simpa [hdeq] using! ha,hb⟩
theorem exists_smoothSquareKernel_param_of_smooth_pair_square
    {X N a b:ℕ}
    (haIcc:a ∈ Finset.Icc 1 N) (ha_smooth:IsXSmooth X a)
    (hbIcc:b ∈ Finset.Icc 1 N) (_hb_smooth:IsXSmooth X b)
    (hsq:IsSquare (a*b)) :
    ∃ d ∈ smoothSquareKernelSet X N,∃ u v:ℕ,
      u ^ 2*d=a /\ v ^ 2*d=b:=by
  classical
  have ha_pos:0 < a:=(Finset.mem_Icc.mp haIcc).1
  have ha_le:a <= N:=(Finset.mem_Icc.mp haIcc).2
  have hb_pos:0 < b:=(Finset.mem_Icc.mp hbIcc).1
  rcases exists_common_squarefree_kernel_of_mul_square
      ha_pos hb_pos hsq with
    ⟨d,u,v,hd_sqfree,_hu_pos,_hv_pos,hdu,hdv⟩
  have hd_dvd_a:d ∣ a:=⟨u ^ 2,by rw [mul_comm,hdu]⟩
  have hd_pos:0 < d:=Nat.pos_of_ne_zero hd_sqfree.ne_zero
  have hd_le_N:d <= N :=
    (Nat.le_of_dvd ha_pos hd_dvd_a).trans ha_le
  have hd_smooth:IsXSmooth X d:=by
    intro p hp_mem
    have hp_prime:p.Prime:=Nat.prime_of_mem_primeFactors hp_mem
    have hpd:p ∣ d:=Nat.dvd_of_mem_primeFactors hp_mem
    have hpa:p ∣ a:=hpd.trans hd_dvd_a
    have hp_mem_a:p ∈ a.primeFactors :=
      hp_prime.mem_primeFactors hpa ha_pos.ne'
    exact ha_smooth p hp_mem_a
  refine ⟨d,?_,u,v,hdu,hdv⟩
  unfold smoothSquareKernelSet
  rw [Finset.mem_filter,Finset.mem_Icc]
  exact ⟨⟨hd_pos,hd_le_N⟩,hd_sqfree,hd_smooth⟩
theorem smoothKernelTripleToPair_surjOn_smoothSquarePairSet (X N:ℕ) :
    Set.SurjOn smoothKernelTripleToPair
      (smoothKernelTripleSet X N:Set (Sigma fun _d:ℕ => ℕ × ℕ))
      (smoothSquarePairSet X N:Set (Sigma fun _a:ℕ => ℕ)):=by
  classical
  intro y hy
  rcases y with ⟨a,b⟩
  unfold smoothSquarePairSet at hy
  simp only [Finset.mem_coe,Finset.mem_sigma,Finset.mem_filter] at hy
  rcases hy with ⟨haS,hbS,hsq⟩
  rcases haS with ⟨haIcc,ha_smooth⟩
  rcases hbS with ⟨hbIcc,hb_smooth⟩
  rcases exists_smoothSquareKernel_param_of_smooth_pair_square
      haIcc ha_smooth hbIcc hb_smooth hsq with
    ⟨d,hdKernel,u,v,hdu,hdv⟩
  have ha_le:a <= N:=(Finset.mem_Icc.mp haIcc).2
  have hb_le:b <= N:=(Finset.mem_Icc.mp hbIcc).2
  have hd_pos:0 < d:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hdKernel).1).1
  have hu2_le_div:u ^ 2 <= N / d:=by
    rw [Nat.le_div_iff_mul_le hd_pos]
    exact hdu ▸ ha_le
  have hv2_le_div:v ^ 2 <= N / d:=by
    rw [Nat.le_div_iff_mul_le hd_pos]
    exact hdv ▸ hb_le
  have hu_mem:u ∈ Finset.Icc 1 (Nat.sqrt (N / d)):=by
    rw [Finset.mem_Icc]
    constructor
    . have hu_pos:0 < u:=by
        by_contra hu0
        have:a=0:=by
          rw [<- hdu,Nat.eq_zero_of_not_pos hu0]
          simp
        have ha_pos:0 < a :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp haIcc).1
        exact (ne_of_gt ha_pos) this
      exact Nat.succ_le_of_lt hu_pos
    . exact Nat.le_sqrt'.mpr hu2_le_div
  have hv_mem:v ∈ Finset.Icc 1 (Nat.sqrt (N / d)):=by
    rw [Finset.mem_Icc]
    constructor
    . have hv_pos:0 < v:=by
        by_contra hv0
        have:b=0:=by
          rw [<- hdv,Nat.eq_zero_of_not_pos hv0]
          simp
        have hb_pos:0 < b :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hbIcc).1
        exact (ne_of_gt hb_pos) this
      exact Nat.succ_le_of_lt hv_pos
    . exact Nat.le_sqrt'.mpr hv2_le_div
  refine ⟨⟨d,(u,v)⟩,?_,?_⟩
  . unfold smoothKernelTripleSet
    simp only [Finset.mem_coe,Finset.mem_sigma]
    exact ⟨hdKernel,Finset.mem_product.mpr ⟨hu_mem,hv_mem⟩⟩
  . ext <;> simp [smoothKernelTripleToPair,hdu,hdv]
theorem smoothPairCount_le_card_smoothKernelTripleSet (X N:ℕ) :
    smoothPairCount X N <= (smoothKernelTripleSet X N).card:=by
  rw [smoothPairCount_eq_card_smoothSquarePairSet]
  exact_mod_cast
    Finset.card_le_card_of_surjOn smoothKernelTripleToPair
      (smoothKernelTripleToPair_surjOn_smoothSquarePairSet X N)
theorem card_smoothKernelTripleSet_le_mul_smoothSquareKernelWeight
    (X N:ℕ) :
    ((smoothKernelTripleSet X N).card:ℝ) <=
      (N:ℝ)*smoothSquareKernelWeight X N:=by
  classical
  unfold smoothKernelTripleSet smoothSquareKernelWeight
  rw [Finset.card_sigma]
  calc
    ((∑ x ∈ smoothSquareKernelSet X N,
        ((Finset.Icc 1 (N / x).sqrt).product
          (Finset.Icc 1 (N / x).sqrt)).card:ℕ):ℝ)
        =
        ∑ x ∈ smoothSquareKernelSet X N,
          (((Finset.Icc 1 (N / x).sqrt).product
            (Finset.Icc 1 (N / x).sqrt)).card:ℝ):=by
          simp
    _ <=
        ∑ x ∈ smoothSquareKernelSet X N,
          (N:ℝ) / (x:ℝ):=by
          refine Finset.sum_le_sum fun x hx => ?_
          calc
            (((Finset.Icc 1 (N / x).sqrt).product
              (Finset.Icc 1 (N / x).sqrt)).card:ℝ)
                =
                ((Nat.sqrt (N / x)) ^ 2:ℕ):=by
                  simp [Finset.card_product,pow_two]
            _ <= ((N / x:ℕ):ℝ):=by
                  exact_mod_cast Nat.sqrt_le' (N / x)
            _ <= (N:ℝ) / (x:ℝ):=by
                  exact Nat.cast_div_le
    _ =
        (N:ℝ) *
          ∑ x ∈ smoothSquareKernelSet X N,(x:ℝ)⁻¹:=by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [div_eq_mul_inv]
theorem smoothPairCount_le_mul_smoothSquareKernelWeight
    (X N:ℕ) :
    smoothPairCount X N <= (N:ℝ)*smoothSquareKernelWeight X N :=
  (smoothPairCount_le_card_smoothKernelTripleSet X N).trans
    (card_smoothKernelTripleSet_le_mul_smoothSquareKernelWeight X N)
public noncomputable def largePrimeProcess (omega:Omega) (X N:ℕ):ℝ :=
  largePrimeContribution omega X N / Real.sqrt (N:ℝ)
public noncomputable def largePrimeCoeff
    (omega:Omega) (_X N p:ℕ):ℝ :=
  S omega (N / p) / Real.sqrt (N:ℝ)
theorem cutoffNormSum_eq_smoothProcess_add_largePrimeProcess
    (omega:Omega) {X N:ℕ} (hN:N < X ^ 2) :
    cutoffNormSum omega N =
      smoothProcess omega X N+largePrimeProcess omega X N:=by
  unfold cutoffNormSum smoothProcess largePrimeProcess
  rw [S_eq_smoothSum_add_largePrimeContribution omega hN]
  ring
theorem largePrimeProcess_eq_sum_coeff
    (omega:Omega) (X N:ℕ) :
    largePrimeProcess omega X N =
      ∑ p ∈ largePrimeInterval X N,
        eps omega p*largePrimeCoeff omega X N p:=by
  unfold largePrimeProcess largePrimeContribution largePrimeCoeff
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _hp => ?_
  ring
@[simp] theorem abs_eps (omega:Omega) (p:ℕ) :
    |eps omega p|=1:=by
  unfold eps
  by_cases h:omega p <;> simp [h]
theorem smoothSum_eq_S_of_forall_smooth
    (omega:Omega) {X N:ℕ}
    (h:∀ n ∈ Finset.Icc 1 N,IsXSmooth X n) :
    smoothSum omega X N=S omega N:=by
  classical
  unfold smoothSum S
  rw [Finset.filter_true_of_mem h]
theorem quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval
    {X Y N p:ℕ} (hN:N < X*Y)
    (hp:p ∈ largePrimeInterval X N) :
    N / p < Y:=by
  rcases (mem_largePrimeInterval (X:=X) (N:=N) (p:=p)).mp hp with
    ⟨_hp_prime,hXp,_hpN⟩
  have hYpos:0 < Y:=by
    by_contra hY
    have hYzero:Y=0:=Nat.eq_zero_of_not_pos hY
    simp [hYzero] at hN
  by_contra hquot
  have hYle:Y <= N / p:=le_of_not_gt hquot
  have hYp_le:Y*p <= N:=Nat.mul_le_of_le_div p Y N hYle
  have hXY_lt:X*Y < p*Y:=Nat.mul_lt_mul_of_pos_right hXp hYpos
  have hpY_le:p*Y <= N:=by simpa [Nat.mul_comm] using! hYp_le
  omega
theorem S_div_eq_smoothSum_of_lt_mul_of_largePrimeInterval
    (omega:Omega) {X Y N p:ℕ} (hN:N < X*Y)
    (hp:p ∈ largePrimeInterval X N) :
    S omega (N / p)=smoothSum omega Y (N / p):=by
  have hquot:N / p < Y :=
    quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval hN hp
  exact
    (smoothSum_eq_S_of_forall_smooth
      (omega:=omega) (X:=Y) (N:=N / p) (by
        intro m hm
        exact isXSmooth_of_lt
          ((Finset.mem_Icc.mp hm).2.trans_lt hquot))).symm
theorem largePrimeCoeff_eq_smallerSmoothSum
    (omega:Omega) {X Y N p:ℕ} (hN:N < X*Y)
    (hp:p ∈ largePrimeInterval X N) :
    largePrimeCoeff omega X N p =
      smoothSum omega Y (N / p) / Real.sqrt (N:ℝ):=by
  unfold largePrimeCoeff
  rw [S_div_eq_smoothSum_of_lt_mul_of_largePrimeInterval omega hN hp]
theorem integrable_f_mul_f (a b:ℕ) :
    Integrable (fun omega:Omega => f omega a*f omega b) mu:=by
  refine Integrable.of_bound ?_ 1 ?_
  . exact ((measurable_f a).mul (measurable_f b)).aestronglyMeasurable
  . exact ae_of_all _ fun omega => by
      simp [abs_f]
theorem integral_f_mul_f_eq_squareIndicator
    {a b:ℕ} (ha:0 < a) (hb:0 < b) :
    ∫ omega,f omega a*f omega b ∂ mu =
      squareIndicator (a*b):=by
  let idx:Bool -> ℕ:=fun t => if t then a else b
  have hpos:∀ t,t ∈ (Finset.univ:Finset Bool) -> 0 < idx t:=by
    intro t _ht
    cases t
    . exact hb
    . exact ha
  have h:=integral_prod_f_indexed
    (I:=(Finset.univ:Finset Bool)) (n:=idx) hpos
  have hfun :
      (fun omega:Omega => f omega a*f omega b)
        =
      (fun omega:Omega => ∏ t,f omega (idx t)):=by
    funext omega
    simp [idx]
  have hprod:(∏ t ∈ (Finset.univ:Finset Bool),idx t)=a*b:=by
    simp [idx]
  rw [hfun,h,hprod]
theorem integrable_S_sq (N:ℕ) :
    Integrable (fun omega:Omega => (S omega N) ^ 2) mu:=by
  refine
    Integrable.of_bound
      ((measurable_S N).pow_const 2).aestronglyMeasurable
      ((N:ℝ) ^ 2) ?_
  exact ae_of_all _ fun omega => by
    have hS:=abs_S_le omega N
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (S omega N))]
    have hSsq:(S omega N) ^ 2=|S omega N| ^ 2:=by
      rw [sq_abs]
    rw [hSsq]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
theorem integrable_S_mul_S (M N:ℕ) :
    Integrable (fun omega:Omega => S omega M*S omega N) mu:=by
  refine
    Integrable.of_bound
      ((measurable_S M).mul (measurable_S N)).aestronglyMeasurable
      ((M:ℝ)*(N:ℝ)) ?_
  exact ae_of_all _ fun omega => by
    have hM:=abs_S_le omega M
    have hN:=abs_S_le omega N
    rw [Real.norm_eq_abs,abs_mul]
    exact
      mul_le_mul hM hN (abs_nonneg _) (by exact_mod_cast Nat.zero_le M)
theorem integral_smoothSum_sq_eq_smoothPairCount (X N:ℕ) :
    ∫ omega,(smoothSum omega X N) ^ 2 ∂ mu =
      smoothPairCount X N:=by
  classical
  unfold smoothSum smoothPairCount
  simp_rw [pow_two,Finset.sum_mul_sum]
  rw [integral_finsetSum]
  . apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    . apply Finset.sum_congr rfl
      intro b hb
      have ha_pos:0 < a:=(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb_pos:0 < b:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      exact integral_f_mul_f_eq_squareIndicator ha_pos hb_pos
    . intro b _hb
      exact integrable_f_mul_f a b
  . intro a _ha
    exact
      integrable_finsetSum
        ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
        fun b _hb => integrable_f_mul_f a b
theorem integrable_smoothSum_sq (X N:ℕ) :
    Integrable (fun omega:Omega => (smoothSum omega X N) ^ 2) mu:=by
  classical
  unfold smoothSum
  simp_rw [pow_two,Finset.sum_mul_sum]
  exact
    integrable_finsetSum
      ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
      fun a _ha =>
        integrable_finsetSum
          ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
          fun b _hb => integrable_f_mul_f a b
theorem integrable_smoothProcess_sq (X N:ℕ) :
    Integrable (fun omega:Omega => (smoothProcess omega X N) ^ 2) mu:=by
  refine
    ((integrable_smoothSum_sq X N).div_const
      ((Real.sqrt (N:ℝ)) ^ 2)).congr ?_
  exact ae_of_all _ fun omega => by
    change
      (smoothSum omega X N) ^ 2 / (Real.sqrt (N:ℝ)) ^ 2 =
        (smoothProcess omega X N) ^ 2
    unfold smoothProcess
    ring
theorem integral_smoothProcess_sq_eq_smoothPairCount_div (X N:ℕ) :
    ∫ omega,(smoothProcess omega X N) ^ 2 ∂ mu =
      smoothPairCount X N / (Real.sqrt (N:ℝ)) ^ 2:=by
  calc
    ∫ omega,(smoothProcess omega X N) ^ 2 ∂ mu
        =
        ∫ omega,
          (smoothSum omega X N) ^ 2 / (Real.sqrt (N:ℝ)) ^ 2 ∂ mu:=by
          apply integral_congr_ae
          exact ae_of_all _ fun omega => by
            unfold smoothProcess
            ring
    _ =
        (∫ omega,(smoothSum omega X N) ^ 2 ∂ mu) /
          (Real.sqrt (N:ℝ)) ^ 2:=by
          rw [integral_div]
    _=smoothPairCount X N / (Real.sqrt (N:ℝ)) ^ 2:=by
          rw [integral_smoothSum_sq_eq_smoothPairCount]
theorem measurable_smoothProcess (X N:ℕ) :
    Measurable fun omega:Omega => smoothProcess omega X N:=by
  classical
  unfold smoothProcess smoothSum
  exact
    (Finset.measurable_sum _ fun n _hn => measurable_f n).div_const _
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateGaussianReplacement
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
theorem candidate_cubic_taylor_bound
    {f:ℝ -> ℝ} (hf:ContDiff ℝ 3 f) {C:ℝ}
    (hC:∀ x,|iteratedDeriv 3 f x| ≤ C) (x:ℝ) :
    |f x - (f 0+deriv f 0*x+(iteratedDeriv 2 f 0 / 2)*x ^ 2)| <=
      C * |x| ^ 3 / 6:=by
  by_cases hx:x=0
  . simp [hx]
  have hx':(0:ℝ) ≠ x:=Ne.symm hx
  have huniq:UniqueDiffOn ℝ (uIcc (0:ℝ) x) :=
    uniqueDiffOn_Icc (by simpa only [min_lt_max] using! hx')
  obtain ⟨z,_,hz⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=2) hx' hf.contDiffOn
  have hpoly:taylorWithinEval f 2 (uIcc (0:ℝ) x) 0 x =
      f 0+deriv f 0*x+(iteratedDeriv 2 f 0 / 2)*x ^ 2:=by
    rw [taylorWithinEval_succ f 1,taylorWithinEval_succ f 0,taylor_within_zero_eval]
    norm_num only [Nat.reduceAdd]
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num:(2:WithTop ℕ∞) <= 3)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num:(1:WithTop ℕ∞) <= 3)).contDiffAt (left_mem_uIcc)]
    simp only [iteratedDeriv_one,smul_eq_mul]
    norm_num
    ring
  rw [hpoly] at hz
  rw [hz,abs_div,abs_mul,abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC z) (pow_nonneg (abs_nonneg x) 3)) (by norm_num)
theorem candidate_integrable_gaussian_abs_cube :
    Integrable (fun x:ℝ => |x| ^ 3) (gaussianReal 0 1):=by
  have h:MemLp (id:ℝ -> ℝ) (3:ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal (3:NNReal)
  simpa only [Real.norm_eq_abs,id_eq] using! h.integrable_norm_pow (by norm_num:3 ≠ 0)
theorem candidate_rademacher_gaussian_smooth_replacement
    {f:ℝ -> ℝ} (hf:ContDiff ℝ 3 f) {C D:ℝ}
    (hC:∀ x,|iteratedDeriv 3 f x| ≤ C) (hD:∀ x,|f x| ≤ D) :
    |(f 1+f (-1)) / 2 - ∫ x,f x ∂ gaussianReal 0 1| <=
      (C / 6)*(1+∫ x:ℝ,|x| ^ 3 ∂ gaussianReal 0 1):=by
  let γ:Measure ℝ:=gaussianReal 0 1
  let P:ℝ -> ℝ:=fun x => f 0+deriv f 0*x+(iteratedDeriv 2 f 0 / 2)*x ^ 2
  have hfi:Integrable f γ:=Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable
    D (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using! hD x)
  have hxi:Integrable (fun x:ℝ => x) γ:=by
    have h:MemLp (id:ℝ -> ℝ) 1 γ:=memLp_id_gaussianReal (1:NNReal)
    exact h.integrable (by norm_num)
  have hx2i:Integrable (fun x:ℝ => x ^ 2) γ:=by
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal (2:NNReal))
  have hPi:Integrable P γ :=
    ((integrable_const _).add (hxi.const_mul _)).add (hx2i.const_mul _)
  have hxmean:(∫ x:ℝ,x ∂γ)=0:=integral_id_gaussianReal
  have hxsecond:(∫ x:ℝ,x ^ 2 ∂γ)=1:=by
    have h:=variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral (X:=fun x:ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at h
    simpa only [sub_zero,NNReal.coe_one] using! h
  have hPmean:(∫ x,P x ∂γ)=f 0+iteratedDeriv 2 f 0 / 2:=by
    dsimp only [P]
    rw [integral_add (f:=fun x => f 0+deriv f 0*x)
        (g:=fun x => (iteratedDeriv 2 f 0 / 2)*x ^ 2)
        ((integrable_const _).add (hxi.const_mul _)) (hx2i.const_mul _),
      integral_add (f:=fun _ => f 0) (g:=fun x => deriv f 0*x)
        (integrable_const _) (hxi.const_mul _),integral_const,
      integral_const_mul,integral_const_mul,hxmean,hxsecond]
    simp
  have hR:|(f 1+f (-1)) / 2 - (∫ x,P x ∂γ)| <= C / 6:=by
    have hp:(P 1+P (-1)) / 2=∫ x,P x ∂γ:=by rw [hPmean];dsimp [P];ring
    have h1:=candidate_cubic_taylor_bound hf hC 1
    have hn:=candidate_cubic_taylor_bound hf hC (-1)
    change |f 1 - P 1| <= C * |(1:ℝ)| ^ 3 / 6 at h1
    change |f (-1) - P (-1)| <= C * |(-1:ℝ)| ^ 3 / 6 at hn
    norm_num at h1 hn
    rw [<- hp]
    calc
      _=|(f 1 - P 1)+(f (-1) - P (-1))| / 2:=by
        have he:(f 1+f (-1)) / 2 - (P 1+P (-1)) / 2 =
            ((f 1 - P 1)+(f (-1) - P (-1))) / 2:=by ring
        rw [he,abs_div]
        norm_num
      _ <= (|f 1 - P 1|+|f (-1) - P (-1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ <= C / 6:=by linarith
  have hG:|(∫ x,f x ∂γ) - ∫ x,P x ∂γ| <=
      (C / 6)*∫ x:ℝ,|x| ^ 3 ∂γ:=by
    rw [<- integral_sub hfi hPi]
    calc
      _ <= ∫ x,|f x - P x| ∂γ:=abs_integral_le_integral_abs
      _ <= ∫ x:ℝ,(C / 6) * |x| ^ 3 ∂γ:=by
        apply integral_mono (hfi.sub hPi).abs
          (candidate_integrable_gaussian_abs_cube.const_mul _)
        intro x
        exact (candidate_cubic_taylor_bound hf hC x).trans_eq (by ring)
      _=_:=integral_const_mul _ _
  have h:=abs_sub_le ((f 1+f (-1)) / 2) (∫ x,P x ∂γ) (∫ x,f x ∂γ)
  rw [abs_sub_comm (∫ x,P x ∂γ)] at h
  dsimp only [γ] at hR hG h
  nlinarith
private theorem candidate_inverse_cube_step {x:ℝ} (hx:1 <= x) :
    1 / (x+1) ^ 3+1 / (x+1) ^ 2 <= 1 / x ^ 2:=by
  have hx0:0 < x:=lt_of_lt_of_le zero_lt_one hx
  have hx1:0 < x+1:=by linarith
  field_simp
  nlinarith [sq_nonneg x]
theorem candidate_sum_inverse_cube_tail {X N:ℕ} (hX:1 <= X) :
    (∑ p ∈ Finset.Icc (X+1) N,1 / (p:ℝ) ^ 3) ≤ 1 / (X:ℝ) ^ 2:=by
  by_cases hXN:X <= N
  . have hstrong:(∑ p ∈ Finset.Icc (X+1) N,1 / (p:ℝ) ^ 3) ≤
        1 / (X:ℝ) ^ 2 - 1 / (N:ℝ) ^ 2:=by
      induction N,hXN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hs:=candidate_inverse_cube_step
            (show (1:ℝ) <= n by exact_mod_cast hX.trans hn)
          simp only [Nat.cast_add,Nat.cast_one]
          linarith
    exact hstrong.trans (sub_le_self _ (by positivity))
  . have hempty:Finset.Icc (X+1) N=∅:=Finset.Icc_eq_empty_of_lt (by omega)
    simp only [hempty,Finset.sum_empty]
    positivity
theorem candidate_log_fresh_coefficient_abs_le
    (omega:Omega) (t:ℝ) {p:ℕ} (hp:0 < p) :
    |S omega (⌊Real.exp t⌋₊ / p) / Real.exp (t / 2)| <= Real.exp (t / 2) / p:=by
  have hp0:(0:ℝ) < p:=Nat.cast_pos.mpr hp
  rw [abs_div,abs_of_pos (Real.exp_pos _)]
  calc
    _ <= ((⌊Real.exp t⌋₊ / p:ℕ):ℝ) / Real.exp (t / 2) :=
      div_le_div_of_nonneg_right (abs_S_le omega _) (Real.exp_pos _).le
    _ <= ((⌊Real.exp t⌋₊:ℝ) / p) / Real.exp (t / 2) :=
      div_le_div_of_nonneg_right Nat.cast_div_le (Real.exp_pos _).le
    _ <= (Real.exp t / p) / Real.exp (t / 2) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) hp0.le)
        (Real.exp_pos _).le
    _=Real.exp (t / 2) / p:=by
      have hsq:Real.exp t=Real.exp (t / 2) ^ 2:=by
        rw [pow_two,<- Real.exp_add]
        congr 1
        ring
      rw [hsq]
      field_simp
theorem candidate_log_fresh_cubic_coefficient_budget
    {ι:Type*} [Fintype ι] (omega:Omega) (u:ι -> ℝ)
    {X N:ℕ} (hX:1 <= X) (P:Finset ℕ)
    (hP:P ⊆ Finset.Icc (X+1) N) {U:ℝ} (hU:∀ i,u i ≤ U) :
    (∑ p ∈ P,(∑ i,|S omega (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)|) ^ 3) ≤
      (Fintype.card ι:ℝ) ^ 3*Real.exp (3*U / 2) / (X:ℝ) ^ 2:=by
  classical
  have hcoeff {p:ℕ} (hp:p ∈ P) :
      (∑ i,|S omega (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)|) ≤
        (Fintype.card ι:ℝ)*Real.exp (U / 2) / p:=by
    have hp0:0 < p:=by have:=(Finset.mem_Icc.mp (hP hp)).1;omega
    calc
      _ ≤ ∑ _i:ι,Real.exp (U / 2) / p:=by
        apply Finset.sum_le_sum
        intro i _
        exact (candidate_log_fresh_coefficient_abs_le omega (u i) hp0).trans
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hU i]))
            (Nat.cast_nonneg p))
      _=_:=by simp;ring
  have htail:(∑ p ∈ P,1 / (p:ℝ) ^ 3) ≤ 1 / (X:ℝ) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)).trans
      (candidate_sum_inverse_cube_tail hX)
  have he:Real.exp (U / 2) ^ 3=Real.exp (3*U / 2):=by
    rw [pow_succ,pow_two,<- Real.exp_add,<- Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑ p ∈ P,((Fintype.card ι:ℝ)*Real.exp (U / 2) / p) ^ 3:=by
      apply Finset.sum_le_sum
      intro p hp
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hcoeff hp) 3
    _=((Fintype.card ι:ℝ) ^ 3*Real.exp (3*U / 2)) *
        ∑ p ∈ P,1 / (p:ℝ) ^ 3:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow,mul_pow,he]
      ring
    _ <= ((Fintype.card ι:ℝ) ^ 3*Real.exp (3*U / 2))*(1 / (X:ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _=_:=by ring
theorem candidate_log_fresh_cubic_coefficient_budget_exp
    {ι:Type*} [Fintype ι] (omega:Omega) (u:ι -> ℝ)
    {T β:ℝ} (hT:Real.log 2 <= T) {N:ℕ} (P:Finset ℕ)
    (hP:P ⊆ Finset.Icc (⌊Real.exp T⌋₊+1) N) (hU:∀ i,u i ≤ β*T) :
    (∑ p ∈ P,(∑ i,|S omega (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)|) ^ 3) ≤
      4*(Fintype.card ι:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T):=by
  have heT:2 <= Real.exp T:=by
    simpa only [Real.exp_log (by norm_num:(0:ℝ) < 2)] using! Real.exp_le_exp.mpr hT
  have hfloor:Real.exp T / 2 <= (⌊Real.exp T⌋₊:ℝ):=by
    have h:=Nat.sub_one_lt_floor (Real.exp T)
    linarith
  have hX:1 <= ⌊Real.exp T⌋₊:=Nat.floor_pos.mpr (by linarith)
  have hbudget:=candidate_log_fresh_cubic_coefficient_budget omega u hX P hP hU
  have heq:Real.exp (3*(β*T) / 2) / (Real.exp T / 2) ^ 2 =
      4*Real.exp ((3*β / 2 - 2)*T):=by
    have hdiff:Real.exp ((3*β / 2 - 2)*T) =
        Real.exp (3*(β*T) / 2) / Real.exp T ^ 2:=by
      rw [pow_two,<- Real.exp_add,<- Real.exp_sub]
      congr 1
      ring
    rw [hdiff]
    ring
  calc
    _ <= (Fintype.card ι:ℝ) ^ 3*Real.exp (3*(β*T) / 2) /
        (⌊Real.exp T⌋₊:ℝ) ^ 2:=hbudget
    _ <= (Fintype.card ι:ℝ) ^ 3*Real.exp (3*(β*T) / 2) /
        (Real.exp T / 2) ^ 2:=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hfloor 2
    _=_:=by rw [mul_div_assoc,heq];ring
theorem candidate_polynomial_cubic_budget_tendsto_zero
    {β:ℝ} (hβ:β < 4 / 3) (d:ℕ) :
    Filter.Tendsto (fun T:ℝ => T ^ d*Real.exp ((3*β / 2 - 2)*T))
      Filter.atTop (nhds 0):=by
  have h:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (d:ℝ) (2 - 3*β / 2) (by linarith)
  convert! h using 1
  ext T
  rw [Real.rpow_natCast]
  congr 2
  ring
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianIteration
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
public noncomputable def candidateRademacherLaw:Measure ℝ :=
  (1 / 2:ℝ≥0∞) • Measure.dirac 1+(1 / 2:ℝ≥0∞) • Measure.dirac (-1)
public instance candidateRademacherLaw_isProbabilityMeasure:IsProbabilityMeasure candidateRademacherLaw where
  measure_univ:=by simp [candidateRademacherLaw,ENNReal.inv_two_add_inv_two]
theorem candidate_integral_rademacher (f:ℝ -> ℝ) :
    (∫ x,f x ∂ candidateRademacherLaw)=(f 1+f (-1)) / 2:=by
  have hi (x:ℝ):Integrable f ((1 / 2:ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (f:=f) (by simp)).smul_measure (by norm_num)
  rw [candidateRademacherLaw,integral_add_measure (hi 1) (hi (-1)),
    integral_smul_measure,integral_smul_measure]
  simp
  ring
private def candidatePiSplit {n:ℕ} (i:Fin (n+1)) :
    (Fin (n+1) -> ℝ) ≃ᵐ (Fin n -> ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1) => ℝ) i).trans
    MeasurableEquiv.prodComm
private theorem candidate_pi_integral_split {n:ℕ}
    (M:Fin (n+1) -> Measure ℝ) [∀ i,IsProbabilityMeasure (M i)]
    (i:Fin (n+1)) (F:(Fin (n+1) -> ℝ) -> ℝ)
    (hF:Measurable F) {D:ℝ} (hD:∀ x,|F x| ≤ D) :
    (∫ x,F x ∂ Measure.pi M) =
      ∫ w,∫ t,F (i.insertNth t w) ∂ M i
        ∂ Measure.pi (fun j:Fin n => M (i.succAbove j)):=by
  let e:=candidatePiSplit i
  have hp:MeasurePreserving e (Measure.pi M)
      ((Measure.pi fun j:Fin n => M (i.succAbove j)).prod (M i)) :=
    (measurePreserving_piFinSuccAbove M i).trans Measure.measurePreserving_swap
  have hm:Measurable (fun z => F (e.symm z)):=hF.comp e.symm.measurable
  have hi:Integrable (fun z => F (e.symm z))
      ((Measure.pi fun j:Fin n => M (i.succAbove j)).prod (M i)) :=
    Integrable.of_bound hm.aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using! hD (e.symm z))
  calc
    _=∫ z,F (e.symm z) ∂((Measure.pi fun j:Fin n => M (i.succAbove j)).prod (M i)):=by
      simpa only [e.symm_apply_apply] using! hp.integral_comp' (fun z => F (e.symm z))
    _=_:=integral_prod _ hi
theorem candidate_pi_coordinate_smooth_replacement {n:ℕ}
    (M:Fin (n+1) -> Measure ℝ) [∀ i,IsProbabilityMeasure (M i)]
    (i:Fin (n+1)) (hMi:M i=candidateRademacherLaw)
    (F:(Fin (n+1) -> ℝ) -> ℝ) (hF:Measurable F) {C D:ℝ}
    (hD:∀ x,|F x| ≤ D)
    (hC3:∀ v,ContDiff ℝ 3 (fun t => F (Function.update v i t)))
    (hC:∀ v t,|iteratedDeriv 3 (fun s => F (Function.update v i s)) t| ≤ C) :
    |(∫ x,F x ∂ Measure.pi M) -
      ∫ x,F x ∂ Measure.pi (Function.update M i (gaussianReal 0 1))| <=
      (C / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1):=by
  classical
  let M':=Function.update M i (gaussianReal 0 1)
  let R:Measure (Fin n -> ℝ):=Measure.pi fun j:Fin n => M (i.succAbove j)
  let e:=candidatePiSplit i
  have:∀ j,IsProbabilityMeasure (M' j):=by
    intro j
    by_cases hj:j=i
    . subst j
      simpa only [M',Function.update_self] using!
        (inferInstance:IsProbabilityMeasure (gaussianReal 0 1))
    . simpa [M',hj] using! (inferInstance:IsProbabilityMeasure (M j))
  have hrest:Measure.pi (fun j:Fin n => M' (i.succAbove j))=R:=by
    congr 1
    funext j
    simp [M',i.succAbove_ne j]
  have hsource:=candidate_pi_integral_split M i F hF hD
  have htarget:=candidate_pi_integral_split M' i F hF hD
  rw [hrest] at htarget
  simp only [M',Function.update_self] at htarget
  rw [hMi] at hsource
  have hi (ν:Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun z:(Fin n -> ℝ) × ℝ => F (e.symm z)) (R.prod ν) :=
    Integrable.of_bound (hF.comp e.symm.measurable).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using! hD (e.symm z))
  have hiR:Integrable (fun w => ∫ t,F (i.insertNth t w) ∂ candidateRademacherLaw) R :=
    (hi candidateRademacherLaw).integral_prod_left
  have hiG:Integrable (fun w => ∫ t,F (i.insertNth t w) ∂ gaussianReal 0 1) R :=
    (hi (gaussianReal 0 1)).integral_prod_left
  have hpoint (w:Fin n -> ℝ) :
      |(∫ t,F (i.insertNth t w) ∂ candidateRademacherLaw) -
        ∫ t,F (i.insertNth t w) ∂ gaussianReal 0 1| <=
      (C / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1):=by
    rw [candidate_integral_rademacher]
    have heq:(fun t => F (Function.update (i.insertNth 0 w) i t)) =
        (fun t => F (i.insertNth t w)):=by simp only [Fin.update_insertNth]
    apply candidate_rademacher_gaussian_smooth_replacement
      (f:=fun t => F (i.insertNth t w)) (C:=C) (D:=D)
    . simpa only [heq] using! hC3 (i.insertNth 0 w)
    . intro t
      simpa only [heq] using! hC (i.insertNth 0 w) t
    . exact fun t => hD _
  rw [hsource,htarget]
  rw [show (∫ w,(∫ t,F (i.insertNth t w) ∂ candidateRademacherLaw) ∂ R) - ∫ w,(∫ t,F (i.insertNth t w) ∂ gaussianReal 0 1) ∂ R=∫ w,((∫ t,F (i.insertNth t w) ∂ candidateRademacherLaw) - ∫ t,F (i.insertNth t w) ∂ gaussianReal 0 1) ∂ R from (integral_sub hiR hiG).symm]
  calc
    _ <= ∫ w,|(∫ t,F (i.insertNth t w) ∂ candidateRademacherLaw) -
        ∫ t,F (i.insertNth t w) ∂ gaussianReal 0 1| ∂ R:=abs_integral_le_integral_abs
    _ <= ∫ _w,(C / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1) ∂ R :=
      integral_mono (hiR.sub hiG).abs (integrable_const _) hpoint
    _=_:=by simp
theorem candidate_pi_rademacher_gaussian_smooth_replacement {n:ℕ}
    (F:(Fin n -> ℝ) -> ℝ) (hF:Measurable F) (C:Fin n -> ℝ) {D:ℝ}
    (hD:∀ x,|F x| ≤ D)
    (hC3:∀ i v,ContDiff ℝ 3 (fun t => F (Function.update v i t)))
    (hC:∀ i v t,|iteratedDeriv 3 (fun s => F (Function.update v i s)) t| ≤ C i) :
    |(∫ x,F x ∂ Measure.pi (fun _:Fin n => candidateRademacherLaw)) -
      ∫ x,F x ∂ Measure.pi (fun _:Fin n => gaussianReal 0 1)| <=
      ((∑ i,C i) / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1):=by
  classical
  cases n with
  | zero =>
      have hmeas:(fun _:Fin 0 => candidateRademacherLaw) =
          (fun _:Fin 0 => gaussianReal 0 1):=funext fun i => Fin.elim0 i
      rw [hmeas]
      simp
  | succ n =>
      let M:ℕ -> Fin (n+1) -> Measure ℝ:=fun k i =>
        if (i:ℕ) < k then gaussianReal 0 1 else candidateRademacherLaw
      have hM (k:ℕ):∀ i,IsProbabilityMeasure (M k i):=by
        intro i
        dsimp [M]
        split <;> infer_instance
      let E:ℕ -> ℝ:=fun k => ∫ x,F x ∂ Measure.pi (M k)
      let c:ℕ -> ℝ:=fun k => if hk:k < n+1 then C ⟨k,hk⟩ else 0
      have hzero:M 0=fun _ => candidateRademacherLaw:=by funext i;simp [M]
      have hlast:M (n+1)=fun _ => gaussianReal 0 1:=by
        funext i
        simp [M,i.isLt]
      have hstep (k:ℕ) (hk:k < n+1) :
          |E k - E (k+1)| <= (c k / 6) *
            (1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1):=by
        let i:Fin (n+1):=⟨k,hk⟩
        have hki:M k i=candidateRademacherLaw:=by simp [M,i]
        have hupdate:M (k+1)=Function.update (M k) i (gaussianReal 0 1):=by
          funext j
          by_cases hj:j=i
          . subst j
            simp [M,i]
          . have hjk:(j:ℕ) ≠ k:=by
              intro h
              exact hj (Fin.ext h)
            simp [M,hj,show ((j:ℕ) < k+1) <-> (j:ℕ) < k by omega]
        have h:=candidate_pi_coordinate_smooth_replacement (M k) i hki F hF hD
          (hC3 i) (hC i)
        simpa only [E,hupdate,c,dif_pos hk,i] using! h
      have hsum:(∑ k ∈ Finset.range (n+1),c k)=∑ i,C i:=by
        rw [<- Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [c]
        rw [dif_pos i.isLt]
      rw [<- hzero,<- hlast]
      change |E 0 - E (n+1)| <= _
      . rw [<- Finset.sum_range_sub' E (n+1)]
        calc
          _ ≤ ∑ k ∈ Finset.range (n+1),|E k - E (k+1)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (n+1),(c k / 6) *
              (1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1):=by
            apply Finset.sum_le_sum
            intro k hk
            exact hstep k (Finset.mem_range.mp hk)
          _=_:=by rw [<- Finset.sum_mul,<- Finset.sum_div,hsum]
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSmoothing
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
theorem candidate_iteratedDeriv_prod_bound {ι:Type*}
    (s:Finset ι) (f:ι -> ℝ -> ℝ) (r:ι -> ℝ) (hr:∀ i,0 ≤ r i) (q:ℕ)
    (hf:∀ i ∈ s,ContDiff ℝ q (f i))
    (hb:∀ i ∈ s,∀ k ≤ q,∀ t,|iteratedDeriv k (f i) t| ≤ r i ^ k)
    (k:ℕ) (hk:k <= q) (t:ℝ) :
    |iteratedDeriv k (fun x => ∏ i ∈ s,f i x) t| ≤ (∑ i ∈ s,r i) ^ k:=by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [iteratedDeriv_const]
  | @insert i s hi ih =>
      have hfi:=hf i (Finset.mem_insert_self _ _)
      have hfs:∀ j ∈ s,ContDiff ℝ q (f j):=fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hbs:∀ j ∈ s,∀ l ≤ q,∀ x,|iteratedDeriv l (f j) x| ≤ r j ^ l :=
        fun j hj => hb j (Finset.mem_insert_of_mem hj)
      have hfp:ContDiff ℝ q (fun x => ∏ j ∈ s,f j x):=contDiff_prod hfs
      have he:(fun x => ∏ j ∈ insert i s,f j x) =
          (fun x => f i x*∏ j ∈ s,f j x):=by
        funext x
        exact Finset.prod_insert hi
      rw [he,iteratedDeriv_fun_mul
        (hfi.of_le (by exact_mod_cast hk)).contDiffAt
        (hfp.of_le (by exact_mod_cast hk)).contDiffAt,
        Finset.sum_insert hi,add_pow]
      calc
        _ ≤ ∑ j ∈ Finset.range (k+1),
            |(k.choose j:ℝ)*iteratedDeriv j (f i) t *
              iteratedDeriv (k - j) (fun x => ∏ l ∈ s,f l x) t| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (k+1),r i ^ j*(∑ l ∈ s,r l) ^ (k - j) *
            (k.choose j:ℝ):=by
          apply Finset.sum_le_sum
          intro j hj
          have hjk:j <= k:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hleft:=hb i (Finset.mem_insert_self _ _) j (hjk.trans hk) t
          have hright:=ih hfs hbs (k - j) ((Nat.sub_le _ _).trans hk)
          rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
          calc
            _ ≤ (k.choose j:ℝ)*r i ^ j*(∑ l ∈ s,r l) ^ (k - j):=by
              gcongr
              exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hr i) _)
            _=_:=by ring
private theorem candidate_compactSupport_iteratedDeriv
    {f:ℝ -> ℝ} (hf:HasCompactSupport f) (k:ℕ) :
    HasCompactSupport (iteratedDeriv k f):=by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using! hf
  | succ k ih => simpa only [iteratedDeriv_succ] using! ih.deriv
theorem candidate_bump_derivative_power_bound (b:ContDiffBump (0:ℝ)) :
    ∃ B:ℝ,1 ≤ B /\ ∀ k ≤ 3,∀ t:ℝ,|iteratedDeriv k b t| ≤ B ^ k:=by
  have hex:∀ k:Fin 4,∃ C:ℝ,∀ t:ℝ,|iteratedDeriv (k:ℕ) b t| ≤ C:=by
    intro k
    have hc:Continuous (iteratedDeriv (k:ℕ) b) :=
      (b.contDiff:ContDiff ℝ (k:ℕ) b).continuous_iteratedDeriv' _
    simpa only [Real.norm_eq_abs] using!
      (candidate_compactSupport_iteratedDeriv b.hasCompactSupport (k:ℕ)).exists_bound_of_continuous hc
  choose C hC using hex
  let B:ℝ:=1+∑ k:Fin 4,max 0 (C k)
  have hB:1 <= B:=by
    have hs:0 ≤ ∑ k:Fin 4,max 0 (C k):=Finset.sum_nonneg fun _ _ => le_max_left _ _
    dsimp [B]
    linarith
  refine ⟨B,hB,?_⟩
  intro k hk t
  by_cases hk0:k=0
  . subst k
    simpa only [iteratedDeriv_zero,pow_zero,abs_of_nonneg b.nonneg] using! b.le_one (x:=t)
  . let j:Fin 4:=⟨k,by omega⟩
    have hj:C j <= B:=by
      have hsum:=Finset.single_le_sum (fun l (_:l ∈ (Finset.univ:Finset (Fin 4))) =>
        le_max_left 0 (C l)) (Finset.mem_univ j)
      dsimp only [B]
      exact (le_max_right 0 (C j)).trans (hsum.trans (by linarith))
    exact (hC j t).trans (hj.trans (le_self_pow₀ hB hk0))
public noncomputable def candidateAbsoluteMaxSmooth {ι:Type*}
    (b:ContDiffBump (0:ℝ)) (J:Finset ι) (x:ι -> ℝ):ℝ :=
  1 - ∏ i ∈ J,b (x i)
theorem candidateAbsoluteMaxSmooth_mem_Icc {ι:Type*}
    (b:ContDiffBump (0:ℝ)) (J:Finset ι) (x:ι -> ℝ) :
    candidateAbsoluteMaxSmooth b J x ∈ Icc 0 1:=by
  have h0:0 ≤ ∏ i ∈ J,b (x i):=Finset.prod_nonneg fun _ _ => b.nonneg
  have h1:(∏ i ∈ J,b (x i)) ≤ 1:=Finset.prod_le_one
    (fun _ _ => b.nonneg) (fun _ _ => b.le_one)
  constructor <;> dsimp [candidateAbsoluteMaxSmooth] <;> linarith
theorem candidateAbsoluteMaxSmooth_eq_zero {ι:Type*}
    (b:ContDiffBump (0:ℝ)) (J:Finset ι) (x:ι -> ℝ)
    (hx:∀ i ∈ J,|x i| ≤ b.rIn):candidateAbsoluteMaxSmooth b J x=0:=by
  have hb:∀ i ∈ J,b (x i)=1:=by
    intro i hi
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using! hx i hi
  simp [candidateAbsoluteMaxSmooth,Finset.prod_eq_one hb]
theorem candidateAbsoluteMaxSmooth_eq_one {ι:Type*}
    (b:ContDiffBump (0:ℝ)) (J:Finset ι) (x:ι -> ℝ)
    (hx:∃ i ∈ J,b.rOut ≤ |x i|):candidateAbsoluteMaxSmooth b J x=1:=by
  obtain ⟨i,hi,hx⟩:=hx
  have hb:b (x i)=0:=b.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero] using! hx)
  simp [candidateAbsoluteMaxSmooth,Finset.prod_eq_zero (f:=fun i => b (x i)) hi hb]
theorem candidateAbsoluteMaxSmooth_affine_third_bound {ι:Type*}
    (b:ContDiffBump (0:ℝ)) {B:ℝ} (hB:1 <= B)
    (hb:∀ k ≤ 3,∀ t:ℝ,|iteratedDeriv k b t| ≤ B ^ k)
    (J:Finset ι) (z a:ι -> ℝ) (t:ℝ) :
    |iteratedDeriv 3 (fun s => candidateAbsoluteMaxSmooth b J (fun i => z i+a i*s)) t| <=
      B ^ 3*(∑ i ∈ J,|a i|) ^ 3:=by
  have hf (i:ι):ContDiff ℝ 3 (fun s => b (z i+a i*s)) :=
    b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hd (i:ι) (k:ℕ) (hk:k <= 3) (s:ℝ) :
      |iteratedDeriv k (fun t => b (z i+a i*t)) s| <= (B * |a i|) ^ k:=by
    have hc:ContDiff ℝ k (fun t => b (z i+t)) :=
      b.contDiff.comp (contDiff_const.add contDiff_id)
    rw [iteratedDeriv_comp_const_mul hc (a i),iteratedDeriv_comp_const_add,
      abs_mul,abs_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left (hb k hk _) (pow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  have h:=candidate_iteratedDeriv_prod_bound J
    (fun i s => b (z i+a i*s)) (fun i => B * |a i|)
    (fun i => mul_nonneg (by linarith) (abs_nonneg _)) 3
    (fun i _ => hf i) (fun i _ => hd i) 3 le_rfl t
  change |iteratedDeriv 3 (fun s => 1 - ∏ i ∈ J,b (z i+a i*s)) t| ≤ _
  rw [iteratedDeriv_const_sub (by norm_num),iteratedDeriv_neg,abs_neg]
  simpa only [<- Finset.mul_sum,mul_pow] using! h
private theorem candidate_linearForm_update {n:ℕ}
    (a v:Fin n -> ℝ) (j:Fin n) (t:ℝ) :
    (∑ p,a p*Function.update v j t p) =
      (∑ p ∈ Finset.univ.erase j,a p*v p)+a j*t:=by
  classical
  have he:(fun p => a p*Function.update v j t p) =
      Function.update (fun p => a p*v p) j (a j*t):=by
    funext p
    by_cases hp:p=j
    . subst p
      simp
    . simp [hp]
  rw [he,Finset.sum_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring
private theorem candidate_selected_linear_smooth_replacement
    {n:ℕ} {ι:Type*} (b:ContDiffBump (0:ℝ)) {B:ℝ} (hB:1 <= B)
    (hb:∀ k ≤ 3,∀ t:ℝ,|iteratedDeriv k b t| ≤ B ^ k)
    (J:Finset ι) (a:Fin n -> ι -> ℝ) :
    let F:(Fin n -> ℝ) -> ℝ:=fun v =>
      candidateAbsoluteMaxSmooth b J (fun i => ∑ p,a p i*v p)
    |(∫ v,F v ∂ Measure.pi (fun _:Fin n => candidateRademacherLaw)) -
      ∫ v,F v ∂ Measure.pi (fun _:Fin n => gaussianReal 0 1)| <=
      (B ^ 3 / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1) *
        ∑ p,(∑ i ∈ J,|a p i|) ^ 3:=by
  classical
  dsimp only
  let F:(Fin n -> ℝ) -> ℝ:=fun v =>
    candidateAbsoluteMaxSmooth b J (fun i => ∑ p,a p i*v p)
  have hF:Measurable F:=by
    unfold F candidateAbsoluteMaxSmooth
    apply measurable_const.sub
    apply Finset.measurable_prod
    intro i _
    exact (b.contDiff:ContDiff ℝ 3 b).continuous.measurable.comp
      (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p))
  have hD:∀ v,|F v| ≤ 1:=by
    intro v
    have h:=candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p,a p i*v p)
    exact (abs_le.mpr ⟨by linarith [h.1],h.2⟩)
  have hsection (j:Fin n) (v:Fin n -> ℝ) :
      (fun t => F (Function.update v j t)) =
        (fun t => candidateAbsoluteMaxSmooth b J
          (fun i => (∑ p ∈ Finset.univ.erase j,a p i*v p)+a j i*t)):=by
    funext t
    unfold F
    congr 1
    funext i
    exact candidate_linearForm_update (fun p => a p i) v j t
  have hC3 (j:Fin n) (v:Fin n -> ℝ) :
      ContDiff ℝ 3 (fun t => F (Function.update v j t)):=by
    rw [hsection]
    unfold candidateAbsoluteMaxSmooth
    apply contDiff_const.sub
    apply contDiff_prod
    intro i _
    exact b.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hC (j:Fin n) (v:Fin n -> ℝ) (t:ℝ) :
      |iteratedDeriv 3 (fun s => F (Function.update v j s)) t| <=
        B ^ 3*(∑ i ∈ J,|a j i|) ^ 3:=by
    rw [hsection]
    exact candidateAbsoluteMaxSmooth_affine_third_bound b hB hb J _ _ t
  have h:=candidate_pi_rademacher_gaussian_smooth_replacement F hF
    (fun j => B ^ 3*(∑ i ∈ J,|a j i|) ^ 3) hD hC3 hC
  rw [<- Finset.mul_sum] at h
  exact h.trans_eq (by ring)
private theorem candidate_selected_linear_max_comparison_of_bump
    {n:ℕ} {ι:Type*} (b:ContDiffBump (0:ℝ)) {B:ℝ} (hB:1 <= B)
    (hb:∀ k ≤ 3,∀ t:ℝ,|iteratedDeriv k b t| ≤ B ^ k)
    (J:Finset ι) (a:Fin n -> ι -> ℝ) :
    (Measure.pi (fun _:Fin n => gaussianReal 0 1)).real
        {v | ∃ i ∈ J,b.rOut ≤ |∑ p,a p i*v p|} ≤
      (Measure.pi (fun _:Fin n => candidateRademacherLaw)).real
        {v | ∃ i ∈ J,b.rIn < |∑ p,a p i*v p|} +
      (B ^ 3 / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1) *
        ∑ p,(∑ i ∈ J,|a p i|) ^ 3:=by
  classical
  let R:Measure (Fin n -> ℝ):=Measure.pi fun _:Fin n => candidateRademacherLaw
  let G:Measure (Fin n -> ℝ):=Measure.pi fun _:Fin n => gaussianReal 0 1
  let F:(Fin n -> ℝ) -> ℝ:=fun v =>
    candidateAbsoluteMaxSmooth b J (fun i => ∑ p,a p i*v p)
  let ER:Set (Fin n -> ℝ):={v | ∃ i ∈ J,b.rIn < |∑ p,a p i*v p|}
  let EG:Set (Fin n -> ℝ):={v | ∃ i ∈ J,b.rOut ≤ |∑ p,a p i*v p|}
  have hlin (i:ι):Measurable fun v:Fin n -> ℝ => ∑ p,a p i*v p :=
    Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p)
  have hER:MeasurableSet ER:=by
    convert! J.measurableSet_biUnion (fun i _ => measurableSet_lt
      (measurable_const:Measurable (fun _:Fin n -> ℝ => b.rIn)) (hlin i).abs) using 1
    ext v
    simp [ER]
  have hEG:MeasurableSet EG:=by
    convert! J.measurableSet_biUnion (fun i _ => measurableSet_le
      (measurable_const:Measurable (fun _:Fin n -> ℝ => b.rOut)) (hlin i).abs) using 1
    ext v
    simp [EG]
  have hF:Measurable F:=measurable_const.sub
    (Finset.measurable_prod _ fun i _ =>
      (b.contDiff:ContDiff ℝ 3 b).continuous.measurable.comp (hlin i))
  have hFi (P:Measure (Fin n -> ℝ)) [IsProbabilityMeasure P]:Integrable F P:=by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    filter_upwards [] with v
    have h:=candidateAbsoluteMaxSmooth_mem_Icc b J (fun i => ∑ p,a p i*v p)
    exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have hFR:(∫ v,F v ∂ R) <= R.real ER:=by
    rw [<- integral_indicator_one hER]
    apply integral_mono (hFi R) ((integrable_const _).indicator hER)
    intro v
    by_cases hv:v ∈ ER
    . rw [indicator_of_mem hv]
      exact (candidateAbsoluteMaxSmooth_mem_Icc b J _).2
    . rw [indicator_of_notMem hv]
      apply le_of_eq
      apply candidateAbsoluteMaxSmooth_eq_zero
      intro i hi
      exact le_of_not_gt fun h => hv ⟨i,hi,h⟩
  have hFG:G.real EG <= ∫ v,F v ∂ G:=by
    rw [<- integral_indicator_one hEG]
    apply integral_mono ((integrable_const _).indicator hEG) (hFi G)
    intro v
    by_cases hv:v ∈ EG
    . rw [indicator_of_mem hv]
      exact le_of_eq (candidateAbsoluteMaxSmooth_eq_one b J _ hv).symm
    . rw [indicator_of_notMem hv]
      exact (candidateAbsoluteMaxSmooth_mem_Icc b J _).1
  have hrep:=candidate_selected_linear_smooth_replacement b hB hb J a
  change |(∫ v,F v ∂ R) - ∫ v,F v ∂ G| <= _ at hrep
  rw [abs_sub_comm] at hrep
  have hdiff:=(le_abs_self ((∫ v,F v ∂ G) - ∫ v,F v ∂ R)).trans hrep
  change G.real EG <= R.real ER+_
  linarith
theorem candidate_selected_linear_max_rademacher_comparison
    {K δ:ℝ} (hK:0 < K) (hδ:0 < δ) :
    ∃ C:ℝ,0 < C /\ ∀ (n m:ℕ) (J:Finset (Fin m)) (a:Fin n -> Fin m -> ℝ),
      (Measure.pi (fun _:Fin n => gaussianReal 0 1)).real
          {v | ∃ i ∈ J,K+δ ≤ |∑ p,a p i*v p|} ≤
        (Measure.pi (fun _:Fin n => candidateRademacherLaw)).real
          {v | ∃ i ∈ J,K < |∑ p,a p i*v p|} +
        C*∑ p,(∑ i ∈ J,|a p i|) ^ 3:=by
  let b:ContDiffBump (0:ℝ):=⟨K,K+δ,hK,by linarith⟩
  obtain ⟨B,hB,hb⟩:=candidate_bump_derivative_power_bound b
  let C:=(B ^ 3 / 6)*(1+∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1)
  have hC:0 < C:=by
    have hthird:0 <= ∫ t:ℝ,|t| ^ 3 ∂ gaussianReal 0 1 :=
      integral_nonneg fun t => pow_nonneg (abs_nonneg t) 3
    dsimp [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro n m J a
  exact candidate_selected_linear_max_comparison_of_bump b hB hb J a
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianFresh
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
theorem candidate_selected_fresh_max_rademacher_comparison
    {K δ:ℝ} (hK:0 < K) (hδ:0 < δ) :
    ∃ C:ℝ,0 < C /\ ∀ (n m:ℕ) (omega:Omega) (u:Fin m -> ℝ)
      (q:Fin n -> ℕ) (_hq:Function.Injective q) (J:Finset (Fin m))
      (T β:ℝ),Real.log 2 <= T ->
      (∀ p,⌊Real.exp T⌋₊ < q p) -> (∀ i,u i ≤ β*T) ->
      (Measure.pi (fun _:Fin n => gaussianReal 0 1)).real
          {v | ∃ i ∈ J,K+δ ≤ |∑ p,
            (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2))*v p|} <=
        (Measure.pi (fun _:Fin n => candidateRademacherLaw)).real
          {v | ∃ i ∈ J,K < |∑ p,
            (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2))*v p|} +
        C*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T):=by
  classical
  obtain ⟨C,hC,hcomp⟩:=candidate_selected_linear_max_rademacher_comparison hK hδ
  refine ⟨4*C,by positivity,?_⟩
  intro n m omega u q hq J T β hT hqT hu
  let P:=Finset.univ.image q
  have hP:P ⊆ Finset.Icc (⌊Real.exp T⌋₊+1) (Finset.univ.sup q):=by
    intro p hp
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hp
    exact Finset.mem_Icc.mpr ⟨hqT j,Finset.le_sup (f:=q) (Finset.mem_univ j)⟩
  let a:Fin n -> Fin m -> ℝ:=fun p i =>
    S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
  have hbudget:(∑ p,(∑ i ∈ J,|a p i|) ^ 3) ≤
      4*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T):=by
    calc
      _ ≤ ∑ p,(∑ i,|a p i|) ^ 3:=by
        apply Finset.sum_le_sum
        intro p _
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
          (fun _ _ _ => abs_nonneg _)
      _=∑ p ∈ P,(∑ i,|S omega (⌊Real.exp (u i)⌋₊ / p) /
          Real.exp (u i / 2)|) ^ 3:=by
        symm
        apply Finset.sum_image
        exact fun _ _ _ _ h => hq h
      _ <= _:=by
        simpa only [Fintype.card_fin] using!
          candidate_log_fresh_cubic_coefficient_budget_exp omega u hT P hP hu
  have h:=hcomp n m J a
  have he:C*∑ p,(∑ i ∈ J,|a p i|) ^ 3 ≤
      (4*C)*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T):=by
    calc
      _ <= C*(4*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T)) :=
        mul_le_mul_of_nonneg_left hbudget hC.le
      _=_:=by ring
  exact h.trans (add_le_add_right he _)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnvelope
open MeasureTheory Set Filter
open scoped ENNReal symmDiff BigOperators
namespace Erdos.Problem1144
theorem candidate_measurableCylinders_measureDense
    (ν:Measure Omega) [IsFiniteMeasure ν] :
    ν.MeasureDense (measurableCylinders (fun _:ℕ => Bool)):=by
  apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν
  . exact ⟨empty_mem_measurableCylinders _,
      fun _ h => compl_mem_measurableCylinders h,
      fun _ _ hs ht => union_mem_measurableCylinders hs ht⟩
  . exact generateFrom_measurableCylinders.symm
theorem exists_candidate_measurableCylinder_concentration
    (ν:Measure Omega) [IsFiniteMeasure ν] {E:Set Omega}
    (hE:MeasurableSet E) (hpos:0 < ν.real E)
    {δ:ℝ} (hδ:0 < δ) (hδone:δ < 1) :
    ∃ C ∈ measurableCylinders (fun _:ℕ => Bool),
      0 < ν.real C /\ (1 - δ)*ν.real C < ν.real (C ∩ E):=by
  have heps:0 < δ*ν.real E / 2:=by positivity
  obtain ⟨C,hC,herr⟩:=(candidate_measurableCylinders_measureDense ν).approx
    E hE (measure_ne_top _ _) (δ*ν.real E / 2) heps
  have herrR:ν.real (E ∆ C) < δ*ν.real E / 2:=by
    exact (ENNReal.toReal_lt_of_lt_ofReal herr)
  have hEC:ν.real E - ν.real C <= ν.real (E ∆ C) :=
    (le_measureReal_sdiff (μ:=ν) (s₁:=E) (s₂:=C)).trans
      (measureReal_mono (by intro x hx;exact Or.inl hx))
  have hCE:ν.real (C \ E) <= ν.real (E ∆ C) :=
    measureReal_mono (by intro x hx;exact Or.inr hx)
  have hChalf:ν.real E / 2 < ν.real C:=by nlinarith
  have hClarge:0 < ν.real C:=by linarith
  have hdiff:ν.real (C \ E) < δ*ν.real C:=by nlinarith
  have hsplit:=measureReal_inter_add_sdiff (μ:=ν) (s:=C) hE
  exact ⟨C,hC,hClarge,by nlinarith⟩
public def candidateCylinder (s:Finset ℕ) (η:s -> Bool):Set Omega :=
  cylinder s {η}
theorem measurableSet_candidateCylinder (s:Finset ℕ) (η:s -> Bool) :
    MeasurableSet (candidateCylinder s η) :=
  (measurableSet_singleton η).cylinder s
theorem mu_candidateCylinder (s:Finset ℕ) (η:s -> Bool) :
    mu (candidateCylinder s η)=(1 / 2:ℝ≥0∞) ^ s.card:=by
  classical
  unfold candidateCylinder mu
  rw [Measure.infinitePi_cylinder _ (measurableSet_singleton η),Measure.pi_singleton]
  have hcoin:∀ b:Bool,coin {b}=(1 / 2:ℝ≥0∞):=by
    intro b
    cases b <;> simp [coin]
  simp [hcoin]
theorem mu_candidateCylinder_ne_zero (s:Finset ℕ) (η:s -> Bool) :
    mu (candidateCylinder s η) ≠ 0:=by
  rw [mu_candidateCylinder]
  exact pow_ne_zero _ (by norm_num)
public noncomputable def candidateCylinderLaw (s:Finset ℕ) (η:s -> Bool):Measure Omega :=
  ProbabilityTheory.cond mu (candidateCylinder s η)
public instance candidateCylinderLaw_isProbabilityMeasure (s:Finset ℕ) (η:s -> Bool) :
    IsProbabilityMeasure (candidateCylinderLaw s η) :=
  ProbabilityTheory.cond_isProbabilityMeasure (mu_candidateCylinder_ne_zero s η)
theorem candidateCylinderLaw_real (s:Finset ℕ) (η:s -> Bool) (E:Set Omega) :
    (candidateCylinderLaw s η).real E =
      mu.real (candidateCylinder s η ∩ E) / mu.real (candidateCylinder s η):=by
  simp only [measureReal_def]
  unfold candidateCylinderLaw
  rw [ProbabilityTheory.cond_apply (measurableSet_candidateCylinder s η),
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  ring
theorem exists_candidateCylinder_concentration
    (ν:Measure Omega) [IsFiniteMeasure ν] {E:Set Omega}
    (hE:MeasurableSet E) (hpos:0 < ν.real E)
    {δ:ℝ} (hδ:0 < δ) (hδone:δ < 1) :
    ∃ (s:Finset ℕ) (η:s -> Bool),0 < ν.real (candidateCylinder s η) /\
      (1 - δ)*ν.real (candidateCylinder s η) <
        ν.real (candidateCylinder s η ∩ E):=by
  classical
  obtain ⟨C,hC,_,hconc⟩ :=
    exists_candidate_measurableCylinder_concentration ν hE hpos hδ hδone
  obtain ⟨s,B,hB,rfl⟩:=(mem_measurableCylinders C).mp hC
  have hCmeas:MeasurableSet (cylinder s B:Set Omega) :=
    MeasurableSet.of_mem_measurableCylinders hC
  have hsum (ξ:Measure Omega) [IsFiniteMeasure ξ] :
      (∑ η ∈ B.toFinset,ξ.real (candidateCylinder s η)) =
        ξ.real (cylinder s B):=by
    simpa only [candidateCylinder,cylinder,Set.coe_toFinset] using!
      (sum_measureReal_preimage_singleton (μ:=ξ) B.toFinset
        (f:=s.restrict) (fun η _ => measurableSet_candidateCylinder s η))
  have hsumE:(∑ η ∈ B.toFinset,ν.real (candidateCylinder s η ∩ E)) =
      ν.real (cylinder s B ∩ E):=by
    have h:=hsum (ν.restrict E)
    simpa only [measureReal_restrict_apply (measurableSet_candidateCylinder s _),
      measureReal_restrict_apply hCmeas] using! h
  obtain ⟨η,hη⟩:∃ η:s -> Bool,
      (1 - δ)*ν.real (candidateCylinder s η) <
        ν.real (candidateCylinder s η ∩ E):=by
    by_contra! hn
    have h:=Finset.sum_le_sum (s:=B.toFinset) (fun η _ => hn η)
    rw [<- Finset.mul_sum] at h
    rw [hsumE,hsum ν] at h
    linarith
  refine ⟨s,η,?_,hη⟩
  have hmono:ν.real (candidateCylinder s η ∩ E) <=
      ν.real (candidateCylinder s η):=measureReal_mono inter_subset_left
  have hnonneg:=measureReal_nonneg (μ:=ν) (s:=candidateCylinder s η)
  by_contra! hn
  have hz:ν.real (candidateCylinder s η)=0:=le_antisymm hn hnonneg
  simp only [hz,mul_zero] at hη hmono
  linarith
public def candidateUpperEnvelope (M:ℝ):Set Omega :=
  {omega | ∀ N:ℕ,normSum omega N ≤ M}
theorem measurableSet_candidateUpperEnvelope (M:ℝ) :
    MeasurableSet (candidateUpperEnvelope M):=by
  simpa only [candidateUpperEnvelope,setOf_forall] using!
    (MeasurableSet.iInter fun N =>
      measurableSet_le (measurable_normSum N) (measurable_const (a:=M)))
theorem candidate_positive_frequently_of_no_upperEnvelope (omega:Omega)
    (h:∀ M:ℕ,omega ∉ candidateUpperEnvelope (M:ℝ)) :
    ∀ A:ℝ,∃ᶠ N:ℕ in atTop,A ≤ normSum omega N:=by
  intro A
  rw [frequently_atTop]
  intro N₀
  obtain ⟨M,hM⟩:=exists_nat_gt (max A (Real.sqrt (N₀+1:ℕ)))
  have hnot:=h M
  simp only [candidateUpperEnvelope,mem_setOf_eq,not_forall,not_le] at hnot
  obtain ⟨N,hN⟩:=hnot
  refine ⟨N,?_,(le_max_left _ _).trans (hM.le.trans hN.le)⟩
  by_contra! hsmall
  have hbound:=(le_abs_self (normSum omega N)).trans (abs_normSum_le_sqrt omega N)
  have hsqrt:Real.sqrt ((N+1:ℕ):ℝ) <= Real.sqrt ((N₀+1:ℕ):ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hsmall.le)
  have:=le_max_right A (Real.sqrt (N₀+1:ℕ))
  linarith
theorem candidate_upperEnvelope_null_of_cylinder_gap
    (M:ℝ) {δ:ℝ} (hδ:0 < δ) (hδone:δ < 1)
    (hgap:∀ (s:Finset ℕ) (η:s -> Bool),
      mu.real (candidateCylinder s η ∩ candidateUpperEnvelope M) <=
        (1 - δ)*mu.real (candidateCylinder s η)) :
    mu (candidateUpperEnvelope M)=0:=by
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! hpos
  obtain ⟨s,η,_,hconc⟩:=exists_candidateCylinder_concentration mu
    (measurableSet_candidateUpperEnvelope M) hpos hδ hδone
  exact (not_lt_of_ge (hgap s η)) hconc
theorem erdos1144_of_candidateCylinderEnvelopeGap
    (hgap:∀ M:ℕ,∃ δ:ℝ,0 < δ /\ δ < 1 /\
      ∀ (s:Finset ℕ) (η:s -> Bool),
        mu.real (candidateCylinder s η ∩ candidateUpperEnvelope M) <=
          (1 - δ)*mu.real (candidateCylinder s η)):Erdos1144:=by
  have hnull:∀ M:ℕ,mu (candidateUpperEnvelope M)=0:=by
    intro M
    obtain ⟨δ,hδ,hδone,hbound⟩:=hgap M
    exact candidate_upperEnvelope_null_of_cylinder_gap M hδ hδone hbound
  have hae:∀ᵐ omega ∂ mu,∀ M:ℕ,omega ∉ candidateUpperEnvelope M :=
    ae_all_iff.mpr (fun M => by simpa only [ae_iff,not_not,setOf_mem_eq] using! hnull M)
  exact hae.mono fun omega h => candidate_positive_frequently_of_no_upperEnvelope omega h
theorem erdos1144_of_candidateConditionalEnvelopeGap
    (hgap:∀ M:ℕ,∃ δ:ℝ,0 < δ /\ δ < 1 /\
      ∀ (s:Finset ℕ) (η:s -> Bool),
        (candidateCylinderLaw s η).real (candidateUpperEnvelope M) <= 1 - δ) :
    Erdos1144:=by
  apply erdos1144_of_candidateCylinderEnvelopeGap
  intro M
  obtain ⟨δ,hδ,hδone,hbound⟩:=hgap M
  refine ⟨δ,hδ,hδone,fun s η => ?_⟩
  have h:=hbound s η
  rw [candidateCylinderLaw_real] at h
  have hpos:0 < mu.real (candidateCylinder s η) :=
    ENNReal.toReal_pos (mu_candidateCylinder_ne_zero s η) (measure_ne_top _ _)
  exact (div_le_iff₀ hpos).mp h
end Erdos.Problem1144
end
section -- Erdos.Problem1144.RademacherConcentration
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem1144
private theorem abs_eps_m12 (omega:Omega) (p:ℕ) :
    |eps omega p|=1:=by
  unfold eps
  by_cases h:omega p <;> simp [h]
public def freshSignFlip (s:Finset ℕ) (omega:Omega):Omega :=
  fun p => if p ∈ s then !omega p else omega p
theorem measurable_freshSignFlip (s:Finset ℕ) :
    Measurable (freshSignFlip s):=by
  let flipCoord:(p:ℕ) -> Bool -> Bool:=fun p b => if p ∈ s then !b else b
  change Measurable (fun omega:Omega => fun p => flipCoord p (omega p))
  exact measurable_pi_lambda _ fun p =>
    (measurable_of_finite (flipCoord p)).comp (measurable_pi_apply p)
theorem coin_map_not:coin.map (fun b:Bool => !b)=coin:=by
  ext t ht
  by_cases hf:false ∈ t <;> by_cases htmem:true ∈ t <;>
    simp [Measure.map_apply (measurable_of_finite fun b:Bool => !b) ht,coin,hf,htmem]
theorem measurePreserving_freshSignFlip (s:Finset ℕ) :
    MeasurePreserving (freshSignFlip s) mu mu:=by
  let flipCoord:(p:ℕ) -> Bool -> Bool:=fun p b => if p ∈ s then !b else b
  refine ⟨measurable_freshSignFlip s,?_⟩
  change Measure.map (fun omega:Omega => fun p => flipCoord p (omega p))
      (Measure.infinitePi fun _:ℕ => coin)=Measure.infinitePi fun _:ℕ => coin
  rw [Measure.infinitePi_map_pi (fun _:ℕ => coin)
    (fun p => measurable_of_finite (flipCoord p))]
  congr 1
  funext p
  dsimp [flipCoord]
  by_cases hp:p ∈ s
  . simp [hp,coin_map_not]
  . simp [hp]
@[simp] theorem eps_freshSignFlip_of_mem
    (s:Finset ℕ) (omega:Omega) {p:ℕ} (hp:p ∈ s) :
    eps (freshSignFlip s omega) p=-eps omega p:=by
  unfold freshSignFlip eps
  simp [hp]
  cases omega p <;> simp
@[simp] theorem eps_freshSignFlip_of_notMem
    (s:Finset ℕ) (omega:Omega) {p:ℕ} (hp:p ∉ s) :
    eps (freshSignFlip s omega) p=eps omega p:=by
  simp [freshSignFlip,eps,hp]
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperFreshCoefficientScreen
open scoped BigOperators
namespace Erdos
namespace Problem1144
theorem f_freshSignFlip_eq_of_disjoint_sfKernel
    (s:Finset ℕ) (omega:Omega) (n:ℕ)
    (hdisj:Disjoint s (sfKernel n)) :
    f (freshSignFlip s omega) n=f omega n:=by
  classical
  unfold f
  apply Finset.prod_congr rfl
  intro q hq
  apply eps_freshSignFlip_of_notMem
  intro hqs
  exact Finset.disjoint_left.mp hdisj hqs hq
theorem sfKernel_subset_primeFactors (n:ℕ) :
    sfKernel n ⊆ n.primeFactors:=by
  intro p hp
  exact (Finset.mem_filter.mp hp).1
theorem disjoint_sfKernel_of_isXSmooth_of_above
    {Y n:ℕ} (hn:IsXSmooth Y n) (s:Finset ℕ)
    (hs:∀ q ∈ s,Y < q) :
    Disjoint s (sfKernel n):=by
  rw [Finset.disjoint_left]
  intro q hqs hqker
  have hqY:q <= Y:=hn q (sfKernel_subset_primeFactors n hqker)
  exact (not_lt_of_ge hqY) (hs q hqs)
theorem smoothSum_freshSignFlip_eq_of_above
    (s:Finset ℕ) (omega:Omega) (Y N:ℕ)
    (hs:∀ q ∈ s,Y < q) :
    smoothSum (freshSignFlip s omega) Y N=smoothSum omega Y N:=by
  classical
  unfold smoothSum
  apply Finset.sum_congr rfl
  intro n hn
  have hsmooth:IsXSmooth Y n:=(Finset.mem_filter.mp hn).2
  exact f_freshSignFlip_eq_of_disjoint_sfKernel s omega n
    (disjoint_sfKernel_of_isXSmooth_of_above hsmooth s hs)
theorem largePrimeCoeff_freshSignFlip_eq_of_above
    (s:Finset ℕ) (omega:Omega) {X Y N p:ℕ}
    (hN:N < X*Y) (hp:p ∈ largePrimeInterval X N)
    (hs:∀ q ∈ s,Y < q) :
    largePrimeCoeff (freshSignFlip s omega) X N p =
      largePrimeCoeff omega X N p:=by
  rw [largePrimeCoeff_eq_smallerSmoothSum
      (freshSignFlip s omega) hN hp,
    largePrimeCoeff_eq_smallerSmoothSum omega hN hp,
    smoothSum_freshSignFlip_eq_of_above s omega Y (N / p) hs]
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateReflection
open MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
section FiniteMeasure
variable {α ι:Type*} [MeasurableSpace α]
variable {ν:Measure α}
theorem candidate_measurePreserving_restrict_of_invariant
    {τ:α -> α} (hτ:MeasurePreserving τ ν ν)
    {C:Set α} (hC:MeasurableSet C) (hCI:τ ⁻¹' C=C) :
    MeasurePreserving τ (ν.restrict C) (ν.restrict C):=by
  simpa only [hCI] using! hτ.restrict_preimage hC
variable [IsFiniteMeasure ν]
theorem candidate_measureReal_le_two_of_reflection_cover
    {τ:α -> α} (hτ:MeasurePreserving τ ν ν)
    {E P:Set α} (hcover:E ⊆ P ∪ τ ⁻¹' P) :
    ν.real E <= 2*ν.real P:=by
  have hpre:ν.real (τ ⁻¹' P) <= ν.real P :=
    ENNReal.toReal_mono (measure_ne_top ν P) (hτ.measure_preimage_le P)
  calc
    ν.real E <= ν.real (P ∪ τ ⁻¹' P):=measureReal_mono hcover
    _ <= ν.real P+ν.real (τ ⁻¹' P):=measureReal_union_le _ _
    _ <= 2*ν.real P:=by linarith
theorem candidate_measureReal_old_negative_le_twice_full
    {τ:α -> α} (hτ:MeasurePreserving τ ν ν)
    (A Z:α -> ℝ) (b:ℝ)
    (hA:∀ ω,A (τ ω)=A ω)
    (hZ:∀ ω,Z (τ ω)=-Z ω) :
    ν.real {ω | A ω < -b} <= 2*ν.real {ω | A ω+Z ω < -b}:=by
  apply candidate_measureReal_le_two_of_reflection_cover hτ
  intro ω hω
  change A ω < -b at hω
  by_cases hz:Z ω <= 0
  . exact Or.inl (by change A ω+Z ω < -b;linarith)
  . right
    change A (τ ω)+Z (τ ω) < -b
    rw [hA,hZ]
    linarith
theorem candidate_measureReal_selected_positive_ge_half_absolute
    {τ:α -> α} (hτ:MeasurePreserving τ ν ν)
    (Z:α -> ι -> ℝ) (R:α -> ι -> Prop) (K:ℝ)
    (hR:∀ ω i,R (τ ω) i <-> R ω i)
    (hZ:∀ ω i,Z (τ ω) i=-Z ω i) :
    ν.real {ω | ∃ i,R ω i /\ K < |Z ω i|} / 2 ≤
      ν.real {ω | ∃ i,R ω i /\ K < Z ω i}:=by
  have htwice :
      ν.real {ω | ∃ i,R ω i /\ K < |Z ω i|} ≤
        2*ν.real {ω | ∃ i,R ω i /\ K < Z ω i}:=by
    apply candidate_measureReal_le_two_of_reflection_cover hτ
    rintro ω ⟨i,hi,hzi⟩
    rcases lt_abs.mp hzi with hp | hn
    . exact Or.inl ⟨i,hi,hp⟩
    . right
      refine ⟨i,(hR ω i).mpr hi,?_⟩
      rw [hZ]
      linarith
  linarith
end FiniteMeasure
theorem smoothProcess_freshSignFlip_eq_of_above
    (s:Finset ℕ) (ω:Omega) (X N:ℕ)
    (hs:∀ p ∈ s,X < p) :
    smoothProcess (freshSignFlip s ω) X N=smoothProcess ω X N:=by
  unfold smoothProcess
  rw [smoothSum_freshSignFlip_eq_of_above s ω X N hs]
theorem largePrimeProcess_freshSignFlip_superset_eq_neg
    (s:Finset ℕ) (ω:Omega) {X N:ℕ}
    (hN:N < X ^ 2) (hs:∀ p ∈ s,X < p)
    (hcover:largePrimeInterval X N ⊆ s) :
    largePrimeProcess (freshSignFlip s ω) X N=-largePrimeProcess ω X N:=by
  classical
  rw [largePrimeProcess_eq_sum_coeff,largePrimeProcess_eq_sum_coeff,<- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eps_freshSignFlip_of_mem s ω (hcover hp),
    largePrimeCoeff_freshSignFlip_eq_of_above s ω
      (by simpa [pow_two] using! hN) hp hs]
  ring
public noncomputable def candidateGridFreshPrimes
    {ι:Type*} [Fintype ι] (X:ℕ) (N:ι -> ℕ):Finset ℕ :=
  Finset.univ.biUnion fun i => largePrimeInterval X (N i)
theorem candidateGridFreshPrimes_above {ι:Type*} [Fintype ι]
    (X:ℕ) (N:ι -> ℕ) :
    ∀ p ∈ candidateGridFreshPrimes X N,X < p:=by
  classical
  intro p hp
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hp
  exact (mem_largePrimeInterval.mp hi).2.1
theorem largePrimeInterval_subset_candidateGridFreshPrimes
    {ι:Type*} [Fintype ι] (X:ℕ) (N:ι -> ℕ) (i:ι) :
    largePrimeInterval X (N i) ⊆ candidateGridFreshPrimes X N:=by
  classical
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hp⟩
theorem largePrimeProcess_candidateGridFreshFlip_eq_neg
    {ι:Type*} [Fintype ι] (X:ℕ) (N:ι -> ℕ)
    (hN:∀ i,N i < X ^ 2) (ω:Omega) (i:ι) :
    largePrimeProcess (freshSignFlip (candidateGridFreshPrimes X N) ω) X (N i) =
      -largePrimeProcess ω X (N i) :=
  largePrimeProcess_freshSignFlip_superset_eq_neg _ ω (hN i)
    (candidateGridFreshPrimes_above X N)
    (largePrimeInterval_subset_candidateGridFreshPrimes X N i)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScreen
open MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
section Screen
variable {α ι:Type*} [Fintype ι]
public noncomputable def candidateGoodIndices (A:α -> ι -> ℝ) (b:ℝ) (ω:α):Finset ι :=
  Finset.univ.filter fun i => -b <= A ω i
public noncomputable def candidateRetainedIndices
    (A:α -> ι -> ℝ) (b ρ:ℝ) (ω:α):Finset ι :=
  if ρ*Fintype.card ι <= (candidateGoodIndices A b ω).card then
    candidateGoodIndices A b ω else Finset.univ
public noncomputable def candidateOldBadCount (A:α -> ι -> ℝ) (b:ℝ) (ω:α):ℝ :=
  ∑ i,if A ω i < -b then 1 else 0
@[simp] theorem mem_candidateGoodIndices (A:α -> ι -> ℝ) (b:ℝ) (ω:α) (i:ι) :
    i ∈ candidateGoodIndices A b ω <-> -b <= A ω i:=by
  classical
  simp [candidateGoodIndices]
theorem candidateGoodIndices_card_add_badCount (A:α -> ι -> ℝ) (b:ℝ) (ω:α) :
    ((candidateGoodIndices A b ω).card:ℝ)+candidateOldBadCount A b ω =
      Fintype.card ι:=by
  classical
  have h:=Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i:ι => -b <= A ω i)
  have hc:=congrArg (fun n:ℕ => (n:ℝ)) h
  simpa [candidateGoodIndices,candidateOldBadCount,not_le] using! hc
theorem candidateGoodIndices_dense_iff_badCount
    (A:α -> ι -> ℝ) (b ρ:ℝ) (ω:α) :
    ρ*Fintype.card ι <= (candidateGoodIndices A b ω).card <->
      candidateOldBadCount A b ω <= (1 - ρ)*Fintype.card ι:=by
  have h:=candidateGoodIndices_card_add_badCount A b ω
  constructor <;> intro hd <;> nlinarith
theorem candidateRetainedIndices_card_lower
    (A:α -> ι -> ℝ) (b ρ:ℝ) (hρ:ρ <= 1) (ω:α) :
    ρ*Fintype.card ι <= (candidateRetainedIndices A b ρ ω).card:=by
  classical
  unfold candidateRetainedIndices
  split_ifs with h
  . exact h
  . simpa using! mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (Fintype.card ι) :
      (0:ℝ) <= Fintype.card ι)
theorem candidateRetainedIndices_invariant
    (A:α -> ι -> ℝ) (b ρ:ℝ) (τ:α -> α)
    (hA:∀ ω i,A (τ ω) i=A ω i) (ω:α) :
    candidateRetainedIndices A b ρ (τ ω)=candidateRetainedIndices A b ρ ω:=by
  classical
  have hg:candidateGoodIndices A b (τ ω)=candidateGoodIndices A b ω:=by
    ext i
    simp [hA]
  simp only [candidateRetainedIndices,hg]
variable [MeasurableSpace α]
theorem measurable_candidateOldBadCount
    (A:α -> ι -> ℝ) (hA:∀ i,Measurable fun ω => A ω i) (b:ℝ) :
    Measurable (candidateOldBadCount A b):=by
  classical
  unfold candidateOldBadCount
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.ite (measurableSet_lt (hA i) measurable_const) measurable_const
theorem measurableSet_mem_candidateRetainedIndices
    (A:α -> ι -> ℝ) (hA:∀ i,Measurable fun ω => A ω i)
    (b ρ:ℝ) (i:ι) :
    MeasurableSet {ω | i ∈ candidateRetainedIndices A b ρ ω}:=by
  classical
  have hd:MeasurableSet {ω | ρ*Fintype.card ι <=
      (candidateGoodIndices A b ω).card}:=by
    simp_rw [candidateGoodIndices_dense_iff_badCount]
    exact measurableSet_le (measurable_candidateOldBadCount A hA b) measurable_const
  have hgood:MeasurableSet {ω | -b <= A ω i} :=
    measurableSet_le measurable_const (hA i)
  have heq:{ω | i ∈ candidateRetainedIndices A b ρ ω} =
      ({ω | ρ*Fintype.card ι <= (candidateGoodIndices A b ω).card} ∩
        {ω | -b <= A ω i}) ∪
      {ω | ρ*Fintype.card ι <= (candidateGoodIndices A b ω).card}ᶜ:=by
    ext ω
    simp only [candidateRetainedIndices,Set.mem_setOf_eq,Set.mem_union,
      Set.mem_inter_iff,Set.mem_compl_iff]
    split_ifs <;> simp_all
  rw [heq]
  exact (hd.inter hgood).union hd.compl
variable {ν:Measure α} [IsFiniteMeasure ν]
theorem integrable_candidateOldBadCount
    (A:α -> ι -> ℝ) (hA:∀ i,Measurable fun ω => A ω i) (b:ℝ) :
    Integrable (candidateOldBadCount A b) ν:=by
  classical
  unfold candidateOldBadCount
  apply integrable_finsetSum
  intro i _
  simpa only [Set.indicator,Set.mem_setOf_eq] using!
    (integrable_const (1:ℝ)).indicator (measurableSet_lt (hA i) measurable_const)
theorem integral_candidateOldBadCount
    (A:α -> ι -> ℝ) (hA:∀ i,Measurable fun ω => A ω i) (b:ℝ) :
    (∫ ω,candidateOldBadCount A b ω ∂ν) =
      ∑ i,ν.real {ω | A ω i < -b}:=by
  classical
  unfold candidateOldBadCount
  rw [integral_finsetSum]
  . apply Finset.sum_congr rfl
    intro i _
    simpa only [Set.indicator,Set.mem_setOf_eq] using!
      integral_indicator_one (μ:=ν) (measurableSet_lt (hA i) measurable_const)
  . intro i _
    simpa only [Set.indicator,Set.mem_setOf_eq] using!
      (integrable_const (1:ℝ)).indicator (measurableSet_lt (hA i) measurable_const)
theorem candidate_measureReal_sparse_good_le
    [Nonempty ι] (A:α -> ι -> ℝ) (hA:∀ i,Measurable fun ω => A ω i)
    (b ρ B:ℝ) (hρ:ρ < 1)
    (hbudget:(∑ i,ν.real {ω | A ω i < -b}) ≤ B*Fintype.card ι) :
    ν.real {ω | ((candidateGoodIndices A b ω).card:ℝ) < ρ*Fintype.card ι} <=
      B / (1 - ρ):=by
  classical
  let d:ℝ:=(1 - ρ)*Fintype.card ι
  have hn:(0:ℝ) < Fintype.card ι:=Nat.cast_pos.mpr Fintype.card_pos
  have hd:0 < d:=mul_pos (sub_pos.mpr hρ) hn
  have hnonneg:∀ ω,0 ≤ candidateOldBadCount A b ω:=by
    intro ω
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hint:=(integrable_candidateOldBadCount (ν:=ν) A hA b).div_const d
  have hmark:=hint.measure_le_integral (ae_of_all _ fun ω => div_nonneg (hnonneg ω) hd.le)
    (s:={ω | ((candidateGoodIndices A b ω).card:ℝ) < ρ*Fintype.card ι})
    (by
      intro ω hω
      apply (one_le_div hd).mpr
      have hcard:=candidateGoodIndices_card_add_badCount A b ω
      change ((candidateGoodIndices A b ω).card:ℝ) < ρ*Fintype.card ι at hω
      dsimp [d]
      nlinarith)
  have hreal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω => div_nonneg (hnonneg ω) hd.le),
    integral_div,integral_candidateOldBadCount A hA b] at hreal
  refine hreal.trans ?_
  calc
    (∑ i,ν.real {ω | A ω i < -b}) / d ≤ (B*Fintype.card ι) / d :=
      div_le_div_of_nonneg_right hbudget hd.le
    _=B / (1 - ρ):=by dsimp [d];field_simp
omit [IsFiniteMeasure ν] in
theorem candidate_measureReal_envelope_le_of_absolute_crossing
    [Nonempty ι] [IsProbabilityMeasure ν]
    (A Z:α -> ι -> ℝ) (hAmeas:∀ i,Measurable fun ω => A ω i)
    (τ:α -> α) (hτ:MeasurePreserving τ ν ν)
    (hA:∀ ω i,A (τ ω) i=A ω i)
    (hZ:∀ ω i,Z (τ ω) i=-Z ω i)
    (M b ρ p B:ℝ) (hρ:ρ < 1)
    (hbudget:(∑ i,ν.real {ω | A ω i < -b}) ≤ B*Fintype.card ι)
    (hcross:p ≤ ν.real {ω | ∃ i ∈ candidateRetainedIndices A b ρ ω,
      M+b < |Z ω i|})
    {E:Set α} (hE:MeasurableSet E)
    (hcap:∀ ω ∈ E,∀ i,A ω i+Z ω i ≤ M) :
    ν.real E <= 1 - p / 2+B / (1 - ρ):=by
  classical
  let P:Set α:={ω | ∃ i ∈ candidateRetainedIndices A b ρ ω,M+b < Z ω i}
  let F:Set α :=
    {ω | ((candidateGoodIndices A b ω).card:ℝ) < ρ*Fintype.card ι}
  have hpositive:=candidate_measureReal_selected_positive_ge_half_absolute hτ Z
    (fun ω i => i ∈ candidateRetainedIndices A b ρ ω) (M+b)
    (fun ω i => by
      rw [candidateRetainedIndices_invariant A b ρ τ hA]) hZ
  have hcover:P ⊆ Eᶜ ∪ F:=by
    rintro ω ⟨i,hi,hz⟩
    by_cases he:ω ∈ E
    . right
      change ((candidateGoodIndices A b ω).card:ℝ) < ρ*Fintype.card ι
      by_contra hd
      have hd':ρ*Fintype.card ι <= (candidateGoodIndices A b ω).card:=le_of_not_gt hd
      have hgood:-b <= A ω i:=by
        simpa only [candidateRetainedIndices,if_pos hd',mem_candidateGoodIndices] using! hi
      have hfull:=hcap ω he i
      linarith
    . exact Or.inl he
  have hupper:ν.real P <= 1 - ν.real E+B / (1 - ρ):=by
    calc
      ν.real P <= ν.real (Eᶜ ∪ F):=measureReal_mono hcover
      _ <= ν.real Eᶜ+ν.real F:=measureReal_union_le _ _
      _ <= (1 - ν.real E)+B / (1 - ρ):=by
        rw [probReal_compl_eq_one_sub hE]
        exact add_le_add_right (candidate_measureReal_sparse_good_le A hAmeas b ρ B hρ hbudget) _
  change _ <= ν.real P at hpositive
  linarith
end Screen
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCylinderScreen
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
theorem candidateCylinder_freshSignFlip_preimage
    (s t:Finset ℕ) (η:s -> Bool) (hst:Disjoint s t) :
    freshSignFlip t ⁻¹' candidateCylinder s η=candidateCylinder s η:=by
  have hrestrict (ω:Omega):s.restrict (freshSignFlip t ω)=s.restrict ω:=by
    funext p
    have hp:(p:ℕ) ∉ t:=fun ht => Finset.disjoint_left.mp hst p.property ht
    simp only [Finset.restrict_def,freshSignFlip,if_neg hp]
  ext ω
  change s.restrict (freshSignFlip t ω) ∈ ({η}:Set (s -> Bool)) <->
    s.restrict ω ∈ ({η}:Set (s -> Bool))
  rw [hrestrict]
theorem candidateCylinderLaw_freshSignFlip
    (s t:Finset ℕ) (η:s -> Bool) (hst:Disjoint s t) :
    MeasurePreserving (freshSignFlip t) (candidateCylinderLaw s η)
      (candidateCylinderLaw s η):=by
  have h:=candidate_measurePreserving_restrict_of_invariant
    (measurePreserving_freshSignFlip t) (measurableSet_candidateCylinder s η)
    (candidateCylinder_freshSignFlip_preimage s t η hst)
  refine ⟨measurable_freshSignFlip t,?_⟩
  unfold candidateCylinderLaw ProbabilityTheory.cond
  rw [Measure.map_smul,h.map_eq]
theorem candidateCylinderLaw_gridFreshFlip
    {ι:Type*} [Fintype ι] (s:Finset ℕ) (η:s -> Bool)
    (X:ℕ) (N:ι -> ℕ) (hs:∀ p ∈ s,p ≤ X) :
    MeasurePreserving (freshSignFlip (candidateGridFreshPrimes X N))
      (candidateCylinderLaw s η) (candidateCylinderLaw s η):=by
  apply candidateCylinderLaw_freshSignFlip
  apply Finset.disjoint_left.mpr
  intro p hp ht
  exact (not_lt_of_ge (hs p hp)) (candidateGridFreshPrimes_above X N p ht)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateLogProcess
open MeasureTheory Set
namespace Erdos.Problem1144
public noncomputable def harperCandidateLogProcess (omega:Omega) (t:ℝ):ℝ :=
  if 0 <= t then S omega ⌊Real.exp t⌋₊ / Real.exp (t / 2) else 0
public noncomputable def harperCandidateLogNormalization (t:ℝ):ℝ :=
  Real.sqrt (⌊Real.exp t⌋₊:ℝ) / Real.exp (t / 2)
theorem measurable_harperCandidateLogProcess :
    Measurable (fun z:Omega × ℝ ↦ harperCandidateLogProcess z.1 z.2):=by
  have hS:Measurable (fun z:Omega × ℕ ↦ S z.1 z.2) :=
    measurable_from_prod_countable_left measurable_S
  have hnum:Measurable (fun z:Omega × ℝ ↦ S z.1 ⌊Real.exp z.2⌋₊) :=
    hS.comp (measurable_fst.prodMk (Real.measurable_exp.comp measurable_snd).nat_floor)
  exact (hnum.div (Real.measurable_exp.comp (measurable_snd.div_const 2))).ite
    (measurableSet_le measurable_const measurable_snd) measurable_const
theorem measurable_harperCandidateLogNormalization :
    Measurable harperCandidateLogNormalization:=by
  unfold harperCandidateLogNormalization
  fun_prop
theorem harperCandidateLogCutoff_pos {t:ℝ} (ht:0 <= t) :
    0 < ⌊Real.exp t⌋₊ :=
  Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr ht)
theorem harperCandidateLogNormalization_mem_Icc (t:ℝ) :
    harperCandidateLogNormalization t ∈ Icc 0 1:=by
  constructor
  . unfold harperCandidateLogNormalization
    positivity
  . unfold harperCandidateLogNormalization
    apply (div_le_one (Real.exp_pos _)).2
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (Nat.floor_le (Real.exp_pos t).le)
theorem harperCandidateLogProcess_eq_cutoffNormSum_mul
    (omega:Omega) {t:ℝ} (ht:0 <= t) :
    harperCandidateLogProcess omega t =
      cutoffNormSum omega ⌊Real.exp t⌋₊*harperCandidateLogNormalization t:=by
  have hcut:(⌊Real.exp t⌋₊:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (harperCandidateLogCutoff_pos ht))
  have hsqrt:Real.sqrt (⌊Real.exp t⌋₊:ℝ) ≠ 0:=by
    exact Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [harperCandidateLogProcess,if_pos ht,cutoffNormSum,
    harperCandidateLogNormalization]
  field_simp
theorem harperCandidateLogProcess_le_of_cutoffNormSum_le
    (omega:Omega) {M:ℝ} (hM:0 <= M)
    (hbound:∀ N:ℕ,cutoffNormSum omega N ≤ M) (t:ℝ) :
    harperCandidateLogProcess omega t <= M:=by
  by_cases ht:0 <= t
  . rw [harperCandidateLogProcess_eq_cutoffNormSum_mul omega ht]
    have hfactor:=harperCandidateLogNormalization_mem_Icc t
    calc
      _ <= M*harperCandidateLogNormalization t :=
        mul_le_mul_of_nonneg_right (hbound _) hfactor.1
      _ <= M:=mul_le_of_le_one_right hM hfactor.2
  . simpa [harperCandidateLogProcess,ht] using! hM
theorem harperCandidateLogProcess_le_of_normSum_le
    (omega:Omega) {M:ℝ} (hM:0 <= M)
    (hbound:∀ N:ℕ,normSum omega N ≤ M) (t:ℝ) :
    harperCandidateLogProcess omega t <= M:=by
  apply harperCandidateLogProcess_le_of_cutoffNormSum_le omega hM _ t
  intro N
  cases N with
  | zero => simpa [cutoffNormSum] using! hM
  | succ N => exact hbound N
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateLogScreen
open MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def harperCandidateLogOld (ω:Omega) (X:ℕ) (t:ℝ):ℝ :=
  smoothProcess ω X ⌊Real.exp t⌋₊*harperCandidateLogNormalization t
public noncomputable def harperCandidateLogFresh (ω:Omega) (X:ℕ) (t:ℝ):ℝ :=
  largePrimeProcess ω X ⌊Real.exp t⌋₊*harperCandidateLogNormalization t
theorem harperCandidateLogProcess_eq_logOld_add_logFresh
    (ω:Omega) {X:ℕ} {t:ℝ} (ht:0 <= t)
    (hcut:⌊Real.exp t⌋₊ < X ^ 2) :
    harperCandidateLogProcess ω t =
      harperCandidateLogOld ω X t+harperCandidateLogFresh ω X t:=by
  rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
    cutoffNormSum_eq_smoothProcess_add_largePrimeProcess ω hcut,add_mul]
  rfl
theorem measurable_harperCandidateLogOld (X:ℕ) (t:ℝ) :
    Measurable fun ω => harperCandidateLogOld ω X t :=
  (measurable_smoothProcess X ⌊Real.exp t⌋₊).mul_const _
theorem measurable_harperCandidateLogOld_joint (X:ℕ) :
    Measurable fun z:Omega × ℝ => harperCandidateLogOld z.1 X z.2:=by
  have hA:Measurable fun z:Omega × ℕ => smoothProcess z.1 X z.2 :=
    measurable_from_prod_countable_left (measurable_smoothProcess X)
  exact (hA.comp (measurable_fst.prodMk
    (Real.measurable_exp.comp measurable_snd).nat_floor)).mul
    (measurable_harperCandidateLogNormalization.comp measurable_snd)
theorem harperCandidateLogOld_gridFreshFlip
    {ι:Type*} [Fintype ι] (X:ℕ) (t:ι -> ℝ) (ω:Omega) (i:ι) :
    harperCandidateLogOld
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊)) ω) X (t i) =
      harperCandidateLogOld ω X (t i):=by
  unfold harperCandidateLogOld
  rw [smoothProcess_freshSignFlip_eq_of_above _ ω X _
    (candidateGridFreshPrimes_above X (fun i => ⌊Real.exp (t i)⌋₊))]
theorem harperCandidateLogFresh_gridFreshFlip
    {ι:Type*} [Fintype ι] (X:ℕ) (t:ι -> ℝ)
    (hcut:∀ i,⌊Real.exp (t i)⌋₊ < X ^ 2) (ω:Omega) (i:ι) :
    harperCandidateLogFresh
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊)) ω) X (t i) =
      -harperCandidateLogFresh ω X (t i):=by
  unfold harperCandidateLogFresh
  rw [largePrimeProcess_candidateGridFreshFlip_eq_neg X _ hcut ω i,neg_mul]
theorem candidate_measureReal_log_envelope_le_of_absolute_crossing
    {ι:Type*} [Fintype ι] [Nonempty ι]
    {ν:Measure Omega} [IsProbabilityMeasure ν]
    (X:ℕ) (t:ι -> ℝ) (ht:∀ i,0 ≤ t i)
    (hcut:∀ i,⌊Real.exp (t i)⌋₊ < X ^ 2)
    (hν:MeasurePreserving
      (freshSignFlip (candidateGridFreshPrimes X (fun i => ⌊Real.exp (t i)⌋₊))) ν ν)
    (M:ℕ) (b ρ p B:ℝ) (hρ:ρ < 1)
    (hbudget:(∑ i,ν.real {ω | harperCandidateLogOld ω X (t i) < -b}) ≤
      B*Fintype.card ι)
    (hcross:p ≤ ν.real {ω | ∃ i ∈ candidateRetainedIndices
      (fun ω i => harperCandidateLogOld ω X (t i)) b ρ ω,
      (M:ℝ)+b < |harperCandidateLogFresh ω X (t i)|}) :
    ν.real (candidateUpperEnvelope M) <= 1 - p / 2+B / (1 - ρ):=by
  apply candidate_measureReal_envelope_le_of_absolute_crossing
    (fun ω i => harperCandidateLogOld ω X (t i))
    (fun ω i => harperCandidateLogFresh ω X (t i))
    (fun i => measurable_harperCandidateLogOld X (t i))
    _ hν (harperCandidateLogOld_gridFreshFlip X t)
    (harperCandidateLogFresh_gridFreshFlip X t hcut)
    M b ρ p B hρ hbudget hcross (measurableSet_candidateUpperEnvelope M)
  intro ω hω i
  rw [<- harperCandidateLogProcess_eq_logOld_add_logFresh ω (ht i) (hcut i)]
  exact harperCandidateLogProcess_le_of_normSum_le ω (Nat.cast_nonneg M) hω (t i)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianFiber
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
public def candidateFreshFlipSet {n:ℕ} (q:Fin n -> ℕ) (b:Fin n -> Bool):Finset ℕ :=
  (Finset.univ.filter fun p => b p=true).image q
theorem candidateFreshFlipSet_subset {n:ℕ} (q:Fin n -> ℕ) (b:Fin n -> Bool) :
    candidateFreshFlipSet q b ⊆ Finset.univ.image q:=by
  exact Finset.image_subset_image (Finset.filter_subset _ _)
private theorem candidateFreshFlipSet_mem {n:ℕ} (q:Fin n -> ℕ)
    (hq:Function.Injective q) (b:Fin n -> Bool) (p:Fin n) :
    q p ∈ candidateFreshFlipSet q b <-> b p=true:=by
  simp only [candidateFreshFlipSet,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and]
  constructor
  . rintro ⟨j,hj,hp⟩
    simpa only [hq hp] using! hj
  . intro hp
    exact ⟨p,hp,rfl⟩
private theorem candidate_flipSign_coin_map (s:Bool) :
    coin.map (fun b:Bool => if b then -boolSign s else boolSign s) =
      candidateRademacherLaw:=by
  ext E hE
  rw [Measure.map_apply (measurable_of_finite _) hE]
  cases s <;> by_cases hp:(1:ℝ) ∈ E <;> by_cases hn:(-1:ℝ) ∈ E <;>
    simp [coin,boolSign,candidateRademacherLaw,Set.indicator,Set.preimage,
      hp,hn,add_comm]
theorem candidate_freshFlip_eps_law {n:ℕ} (q:Fin n -> ℕ)
    (hq:Function.Injective q) (omega:Omega) :
    (Measure.pi (fun _:Fin n => coin)).map
        (fun b p => eps (freshSignFlip (candidateFreshFlipSet q b) omega) (q p)) =
      Measure.pi (fun _:Fin n => candidateRademacherLaw):=by
  have he:(fun (b:Fin n -> Bool) p =>
      eps (freshSignFlip (candidateFreshFlipSet q b) omega) (q p)) =
      (fun b p => if b p then -boolSign (omega (q p)) else boolSign (omega (q p))):=by
    funext b p
    by_cases hb:b p=true
    . rw [eps_freshSignFlip_of_mem _ _ ((candidateFreshFlipSet_mem q hq b p).mpr hb)]
      simp [hb,eps_eq_boolSign]
    . rw [eps_freshSignFlip_of_notMem _ _ (fun hp => hb
        ((candidateFreshFlipSet_mem q hq b p).mp hp))]
      simp [hb,eps_eq_boolSign]
  rw [he,Measure.pi_map_pi (μ:=fun _:Fin n => coin) (f:=fun (p:Fin n) (b:Bool) =>
    if b then -boolSign (omega (q p)) else boolSign (omega (q p)))
    (fun _ => (measurable_of_finite _).aemeasurable)]
  congr 1
  funext p
  exact candidate_flipSign_coin_map (omega (q p))
theorem candidate_selected_freshFlip_fiber_eq {n m:ℕ}
    (q:Fin n -> ℕ) (hq:Function.Injective q)
    (a:Omega -> Fin n -> Fin m -> ℝ) (J:Omega -> Finset (Fin m))
    (ha:∀ omega b,a (freshSignFlip (candidateFreshFlipSet q b) omega)=a omega)
    (hJ:∀ omega b,J (freshSignFlip (candidateFreshFlipSet q b) omega)=J omega)
    (omega:Omega) (K:ℝ) :
    (Measure.pi (fun _:Fin n => candidateRademacherLaw)).real
        {v | ∃ i ∈ J omega,K < |∑ p,a omega p i*v p|} =
      (Measure.pi (fun _:Fin n => coin)).real
        {b | ∃ i ∈ J (freshSignFlip (candidateFreshFlipSet q b) omega),
          K < |∑ p,a (freshSignFlip (candidateFreshFlipSet q b) omega) p i *
            eps (freshSignFlip (candidateFreshFlipSet q b) omega) (q p)|}:=by
  have hE:MeasurableSet {v:Fin n -> ℝ |
      ∃ i ∈ J omega,K < |∑ p,a omega p i*v p|}:=by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi:i ∈ J omega
    . simp only [hi,true_and]
      exact measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun p _ => measurable_const.mul (measurable_pi_apply p)).abs
    . simp [hi]
  rw [<- candidate_freshFlip_eps_law q hq omega,measureReal_def,
    Measure.map_apply (measurable_of_finite _) hE]
  simp only [ha,hJ,measureReal_def,Set.preimage_setOf_eq]
theorem candidate_freshFlip_fiber_average {n:ℕ}
    (q:Fin n -> ℕ) (P:Measure Omega) [IsProbabilityMeasure P]
    (hP:∀ b,MeasurePreserving (freshSignFlip (candidateFreshFlipSet q b)) P P)
    {E:Set Omega} (hE:MeasurableSet E) :
    (∫ omega,(Measure.pi (fun _:Fin n => coin)).real
      {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E} ∂ P)=P.real E:=by
  classical
  let B:=Measure.pi (fun _:Fin n => coin)
  have hpoint (omega:Omega):B.real
      {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E} =
      ∑ b:Fin n -> Bool,B.real {b} *
        (freshSignFlip (candidateFreshFlipSet q b) ⁻¹' E).indicator
          (fun _ => (1:ℝ)) omega:=by
    let D:Set (Fin n -> Bool) :=
      {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E}
    have hD:MeasurableSet D:=Set.toFinite D |>.measurableSet
    rw [<- integral_indicator_one (μ:=B) hD]
    change (∫ b,D.indicator (fun _ => (1:ℝ)) b ∂ B)=_
    rw [integral_fintype ((integrable_const (1:ℝ)).indicator hD)]
    apply Finset.sum_congr rfl
    intro b _
    simp only [smul_eq_mul,D,Set.indicator,Set.mem_preimage,Set.mem_setOf_eq]
  change (∫ omega,B.real {b | freshSignFlip (candidateFreshFlipSet q b) omega ∈ E} ∂ P)=_
  simp_rw [hpoint]
  rw [integral_finsetSum]
  . simp_rw [integral_const_mul]
    have hterm (b:Fin n -> Bool) :
        (∫ omega,(freshSignFlip (candidateFreshFlipSet q b) ⁻¹' E).indicator
          (fun _ => (1:ℝ)) omega ∂ P)=P.real E:=by
      calc
        _=P.real (freshSignFlip (candidateFreshFlipSet q b) ⁻¹' E):=by
          simpa using! integral_indicator_one (μ:=P) (hE.preimage (hP b).measurable)
        _=P.real E:=(hP b).measureReal_preimage hE.nullMeasurableSet
    simp_rw [hterm]
    rw [<- Finset.sum_mul]
    simp [B]
  . intro b _
    exact ((integrable_const (1:ℝ)).indicator
      (hE.preimage (hP b).measurable)).const_mul _
theorem candidate_selected_fresh_sign_fiber_average {n m:ℕ}
    (q:Fin n -> ℕ) (hq:Function.Injective q)
    (a:Omega -> Fin n -> Fin m -> ℝ) (J:Omega -> Finset (Fin m))
    (ha:∀ omega b,a (freshSignFlip (candidateFreshFlipSet q b) omega)=a omega)
    (hJ:∀ omega b,J (freshSignFlip (candidateFreshFlipSet q b) omega)=J omega)
    (P:Measure Omega) [IsProbabilityMeasure P]
    (hP:∀ b,MeasurePreserving (freshSignFlip (candidateFreshFlipSet q b)) P P)
    (K:ℝ) (hE:MeasurableSet {omega | ∃ i ∈ J omega,
      K < |∑ p,a omega p i*eps omega (q p)|}) :
    (∫ omega,(Measure.pi (fun _:Fin n => candidateRademacherLaw)).real
      {v | ∃ i ∈ J omega,K < |∑ p,a omega p i*v p|} ∂ P) =
      P.real {omega | ∃ i ∈ J omega,K < |∑ p,a omega p i*eps omega (q p)|}:=by
  simp_rw [candidate_selected_freshFlip_fiber_eq q hq a J ha hJ]
  exact candidate_freshFlip_fiber_average q P hP hE
theorem candidateCylinderLaw_freshFlipSet {n:ℕ}
    (s:Finset ℕ) (eta:s -> Bool) (q:Fin n -> ℕ)
    (hq:∀ p,q p ∉ s) (b:Fin n -> Bool) :
    MeasurePreserving (freshSignFlip (candidateFreshFlipSet q b))
      (candidateCylinderLaw s eta) (candidateCylinderLaw s eta):=by
  apply candidateCylinderLaw_freshSignFlip
  apply Finset.disjoint_left.mpr
  intro p hp ht
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (candidateFreshFlipSet_subset q b ht)
  exact hq j hp
theorem candidate_log_fresh_coefficient_freshFlipSet {n m:ℕ}
    (q:Fin n -> ℕ) (u:Fin m -> ℝ) (X:ℕ)
    (hq:∀ p,X < q p) (hu:∀ i,⌊Real.exp (u i)⌋₊ < X ^ 2)
    (omega:Omega) (b:Fin n -> Bool) (p:Fin n) (i:Fin m) :
    S (freshSignFlip (candidateFreshFlipSet q b) omega) (⌊Real.exp (u i)⌋₊ / q p) /
        Real.exp (u i / 2) =
      S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2):=by
  have hsmall:⌊Real.exp (u i)⌋₊ / q p < X :=
    quotient_lt_X_of_le_div_large (hu i) (hq p) le_rfl
  have hsmooth:∀ k ∈ Finset.Icc 1 (⌊Real.exp (u i)⌋₊ / q p),IsXSmooth X k :=
    fun k hk => isXSmooth_of_lt ((Finset.mem_Icc.mp hk).2.trans_lt hsmall)
  rw [<- smoothSum_eq_S_of_forall_smooth _ hsmooth,
    <- smoothSum_eq_S_of_forall_smooth omega hsmooth]
  rw [smoothSum_freshSignFlip_eq_of_above]
  intro r hr
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (candidateFreshFlipSet_subset q b hr)
  exact hq j
theorem candidate_log_retained_freshFlipSet {n m:ℕ}
    (q:Fin n -> ℕ) (u:Fin m -> ℝ) (X:ℕ)
    (hq:∀ p,X < q p) (b ρ:ℝ) (omega:Omega) (v:Fin n -> Bool) :
    candidateRetainedIndices (fun omega i => harperCandidateLogOld omega X (u i)) b ρ
        (freshSignFlip (candidateFreshFlipSet q v) omega) =
      candidateRetainedIndices (fun omega i => harperCandidateLogOld omega X (u i))
        b ρ omega:=by
  apply candidateRetainedIndices_invariant
  intro omega i
  unfold harperCandidateLogOld
  rw [smoothProcess_freshSignFlip_eq_of_above]
  intro r hr
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (candidateFreshFlipSet_subset q v hr)
  exact hq j
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianConditional
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
private theorem candidate_measurable_selected_linear_crossing {n m:ℕ}
    (a:Omega -> Fin n -> Fin m -> ℝ) (J:Omega -> Finset (Fin m))
    (ha:∀ p i,Measurable fun omega => a omega p i)
    (hJ:∀ i,MeasurableSet {omega | i ∈ J omega}) (K:ℝ) :
    MeasurableSet {z:Omega × (Fin n -> ℝ) |
      ∃ i ∈ J z.1,K ≤ |∑ p,a z.1 p i*z.2 p|} /\
    MeasurableSet {z:Omega × (Fin n -> ℝ) |
      ∃ i ∈ J z.1,K < |∑ p,a z.1 p i*z.2 p|}:=by
  have hf (i:Fin m):Measurable fun z:Omega × (Fin n -> ℝ) =>
      |∑ p,a z.1 p i*z.2 p|:=by
    apply Measurable.abs
    apply Finset.measurable_sum
    intro p _
    exact ((ha p i).comp measurable_fst).mul ((measurable_pi_apply p).comp measurable_snd)
  constructor <;> simp only [Set.setOf_exists] <;> apply MeasurableSet.iUnion <;> intro i
  . exact ((hJ i).preimage measurable_fst).inter (measurableSet_le measurable_const (hf i))
  . exact ((hJ i).preimage measurable_fst).inter (measurableSet_lt measurable_const (hf i))
theorem candidate_conditional_selected_fresh_max_comparison
    {K δ:ℝ} (hK:0 < K) (hδ:0 < δ) :
    ∃ C:ℝ,0 < C /\ ∀ (n m:ℕ) (s:Finset ℕ) (eta:s -> Bool)
      (u:Fin m -> ℝ) (q:Fin n -> ℕ) (T β b ρ:ℝ),
      Function.Injective q -> Real.log 2 <= T ->
      (∀ p ∈ s,p ≤ ⌊Real.exp T⌋₊) -> (∀ p,⌊Real.exp T⌋₊ < q p) ->
      (∀ i,⌊Real.exp (u i)⌋₊ < ⌊Real.exp T⌋₊ ^ 2) ->
      (∀ i,u i ≤ β*T) ->
      let J:=candidateRetainedIndices
        (fun omega i => harperCandidateLogOld omega ⌊Real.exp T⌋₊ (u i)) b ρ
      let a:Omega -> Fin n -> Fin m -> ℝ:=fun omega p i =>
        S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
      (∫ omega,(Measure.pi (fun _:Fin n => gaussianReal 0 1)).real
        {v | ∃ i ∈ J omega,K+δ ≤ |∑ p,a omega p i*v p|}
          ∂ candidateCylinderLaw s eta) <=
        (candidateCylinderLaw s eta).real
          {omega | ∃ i ∈ J omega,K < |∑ p,a omega p i*eps omega (q p)|} +
        C*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T):=by
  classical
  obtain ⟨C,hC,hcomp⟩:=candidate_selected_fresh_max_rademacher_comparison hK hδ
  refine ⟨C,hC,?_⟩
  intro n m s eta u q T β b ρ hq hT hs hqT hcut hu
  dsimp only
  let P:=candidateCylinderLaw s eta
  let G:=Measure.pi (fun _:Fin n => gaussianReal 0 1)
  let R:=Measure.pi (fun _:Fin n => candidateRademacherLaw)
  let J:=candidateRetainedIndices
    (fun omega i => harperCandidateLogOld omega ⌊Real.exp T⌋₊ (u i)) b ρ
  let a:Omega -> Fin n -> Fin m -> ℝ:=fun omega p i =>
    S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
  have ha (p:Fin n) (i:Fin m):Measurable fun omega => a omega p i :=
    (measurable_S _).div_const _
  have hJ (i:Fin m):MeasurableSet {omega | i ∈ J omega} :=
    measurableSet_mem_candidateRetainedIndices _
      (fun i => measurable_harperCandidateLogOld _ (u i)) b ρ i
  have hGint:Integrable (fun omega => G.real
      {v | ∃ i ∈ J omega,K+δ ≤ |∑ p,a omega p i*v p|}) P:=by
    exact Measure.integrable_measure_prodMk_left
      (candidate_measurable_selected_linear_crossing a J ha hJ (K+δ)).1 (by finiteness)
  have hRint:Integrable (fun omega => R.real
      {v | ∃ i ∈ J omega,K < |∑ p,a omega p i*v p|}) P:=by
    exact Measure.integrable_measure_prodMk_left
      (candidate_measurable_selected_linear_crossing a J ha hJ K).2 (by finiteness)
  have hE:MeasurableSet {omega | ∃ i ∈ J omega,
      K < |∑ p,a omega p i*eps omega (q p)|}:=by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact (hJ i).inter (measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun p _ => (ha p i).mul (measurable_eps (q p))).abs)
  have hR:(∫ omega,R.real
      {v | ∃ i ∈ J omega,K < |∑ p,a omega p i*v p|} ∂ P) =
      P.real {omega | ∃ i ∈ J omega,K < |∑ p,a omega p i*eps omega (q p)|}:=by
    apply candidate_selected_fresh_sign_fiber_average q hq a J _ _ P _ K hE
    . intro omega v
      funext p i
      exact candidate_log_fresh_coefficient_freshFlipSet q u _ hqT hcut omega v p i
    . intro omega v
      exact candidate_log_retained_freshFlipSet q u _ hqT b ρ omega v
    . intro v
      apply candidateCylinderLaw_freshFlipSet
      intro p hp
      exact (not_lt_of_ge (hs _ hp)) (hqT p)
  have hi:=integral_mono hGint (hRint.add
    (integrable_const (C*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T))))
    (fun omega => hcomp n m omega u q hq (J omega) T β hT hqT hu)
  simp only [Pi.add_apply] at hi
  rw [integral_add hRint (integrable_const _),hR] at hi
  simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using! hi
theorem candidate_fresh_linear_sum_eq_logFresh {n m:ℕ}
    (q:Fin n -> ℕ) (hq:Function.Injective q) (u:Fin m -> ℝ) (X:ℕ)
    (himage:Finset.univ.image q =
      candidateGridFreshPrimes X (fun i => ⌊Real.exp (u i)⌋₊))
    (omega:Omega) (i:Fin m) (hui:0 <= u i) :
    (∑ p,(S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)) *
      eps omega (q p))=harperCandidateLogFresh omega X (u i):=by
  classical
  let P:=candidateGridFreshPrimes X (fun i => ⌊Real.exp (u i)⌋₊)
  have hsum:(∑ p ∈ P,eps omega p*S omega (⌊Real.exp (u i)⌋₊ / p)) =
      largePrimeContribution omega X ⌊Real.exp (u i)⌋₊:=by
    symm
    apply Finset.sum_subset (largePrimeInterval_subset_candidateGridFreshPrimes X _ i)
    intro p hp hpi
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hp
    have hprime:=(mem_largePrimeInterval.mp hj).1
    have hXp:=(mem_largePrimeInterval.mp hj).2.1
    have hNp:⌊Real.exp (u i)⌋₊ < p:=by
      by_contra h
      exact hpi (mem_largePrimeInterval.mpr ⟨hprime,hXp,Nat.le_of_not_gt h⟩)
    simp [Nat.div_eq_of_lt hNp,S]
  have hN:0 < ⌊Real.exp (u i)⌋₊:=by
    apply Nat.floor_pos.mpr
    simpa only [Real.exp_zero] using! Real.exp_le_exp.mpr hui
  have hsqrt:Real.sqrt (⌊Real.exp (u i)⌋₊:ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  calc
    _=(∑ p ∈ P,eps omega p*S omega (⌊Real.exp (u i)⌋₊ / p)) /
        Real.exp (u i / 2):=by
      dsimp only [P]
      rw [Finset.sum_div,<- himage,Finset.sum_image]
      . apply Finset.sum_congr rfl
        intro p _
        ring
      . exact fun _ _ _ _ h => hq h
    _=largePrimeContribution omega X ⌊Real.exp (u i)⌋₊ / Real.exp (u i / 2):=by
      rw [hsum]
    _=_:=by
      unfold harperCandidateLogFresh largePrimeProcess harperCandidateLogNormalization
      field_simp
theorem candidate_conditional_logFresh_max_comparison
    {K δ:ℝ} (hK:0 < K) (hδ:0 < δ) :
    ∃ C:ℝ,0 < C /\ ∀ (n m:ℕ) (s:Finset ℕ) (eta:s -> Bool)
      (u:Fin m -> ℝ) (q:Fin n -> ℕ) (T β b ρ:ℝ),
      Function.Injective q -> Real.log 2 <= T ->
      (∀ p ∈ s,p ≤ ⌊Real.exp T⌋₊) ->
      Finset.univ.image q=candidateGridFreshPrimes ⌊Real.exp T⌋₊
        (fun i => ⌊Real.exp (u i)⌋₊) ->
      (∀ i,0 ≤ u i /\ ⌊Real.exp (u i)⌋₊ < ⌊Real.exp T⌋₊ ^ 2) ->
      (∀ i,u i ≤ β*T) ->
      let J:=candidateRetainedIndices
        (fun omega i => harperCandidateLogOld omega ⌊Real.exp T⌋₊ (u i)) b ρ
      (∫ omega,(Measure.pi (fun _:Fin n => gaussianReal 0 1)).real
        {v | ∃ i ∈ J omega,K+δ ≤ |∑ p,
          (S omega (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2))*v p|}
          ∂ candidateCylinderLaw s eta) <=
        (candidateCylinderLaw s eta).real {omega | ∃ i ∈ J omega,
          K < |harperCandidateLogFresh omega ⌊Real.exp T⌋₊ (u i)|} +
        C*(m:ℝ) ^ 3*Real.exp ((3*β / 2 - 2)*T):=by
  obtain ⟨C,hC,hcomp⟩:=candidate_conditional_selected_fresh_max_comparison hK hδ
  refine ⟨C,hC,?_⟩
  intro n m s eta u q T β b ρ hq hT hs himage hcut hu
  have hqT (p:Fin n):⌊Real.exp T⌋₊ < q p:=by
    apply candidateGridFreshPrimes_above _ (fun i => ⌊Real.exp (u i)⌋₊)
    rw [<- himage]
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ p,rfl⟩
  have h:=hcomp n m s eta u q T β b ρ hq hT hs hqT (fun i => (hcut i).2) hu
  have hsum (omega:Omega) (i:Fin m) :=
    candidate_fresh_linear_sum_eq_logFresh q hq u _ himage omega i (hcut i).1
  dsimp only at h ⊢
  simpa only [hsum] using! h
end Erdos.Problem1144
end
section -- Erdos.Problem1144.SquareConvolution
open scoped BigOperators
namespace Erdos
namespace Problem1144
public noncomputable def gSquarefree (omega:Omega) (n:ℕ):ℝ:=by
  classical
  exact if Squarefree n then f omega n else 0
public noncomputable def squareDivisors (n:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 n).filter fun d => d ^ 2 ∣ n
public noncomputable def squareSmoothing (omega:Omega) (n:ℕ):ℝ :=
  ∑ d ∈ squareDivisors n,gSquarefree omega (n / d ^ 2)
public noncomputable def GSquarefree (omega:Omega) (N:ℕ):ℝ :=
  ∑ n ∈ Finset.Icc 1 N,gSquarefree omega n
@[simp] theorem gSquarefree_of_squarefree
    (omega:Omega) {n:ℕ} (hn:Squarefree n) :
    gSquarefree omega n=f omega n:=by
  simp [gSquarefree,hn]
@[simp] theorem gSquarefree_of_not_squarefree
    (omega:Omega) {n:ℕ} (hn:¬ Squarefree n) :
    gSquarefree omega n=0:=by
  simp [gSquarefree,hn]
theorem measurable_gSquarefree (n:ℕ) :
    Measurable fun omega:Omega => gSquarefree omega n:=by
  by_cases hn:Squarefree n
  . simpa [gSquarefree,hn] using! measurable_f n
  . simp [gSquarefree,hn]
theorem measurable_GSquarefree (N:ℕ) :
    Measurable fun omega:Omega => GSquarefree omega N:=by
  unfold GSquarefree
  exact Finset.measurable_sum _ fun n _ => measurable_gSquarefree n
theorem mem_squareDivisors {d n:ℕ} :
    d ∈ squareDivisors n <-> 1 <= d /\ d <= n /\ d ^ 2 ∣ n:=by
  simp [squareDivisors,and_assoc]
theorem squareDivisors_pos {d n:ℕ} (hd:d ∈ squareDivisors n) :
    0 < d :=
  lt_of_lt_of_le zero_lt_one (mem_squareDivisors.mp hd).1
theorem squareDivisors_sq_dvd {d n:ℕ} (hd:d ∈ squareDivisors n) :
    d ^ 2 ∣ n :=
  (mem_squareDivisors.mp hd).2.2
theorem card_square_multipliers_le (n d:ℕ) (hdpos:0 < d) :
    ((Finset.Icc 1 n).filter fun k => k ^ 2*d <= n).card =
      Nat.sqrt (n / d):=by
  classical
  have hfin :
      ((Finset.Icc 1 n).filter fun k => k ^ 2*d <= n) =
        Finset.Icc 1 (Nat.sqrt (n / d)):=by
    ext k
    constructor
    . intro hk
      rw [Finset.mem_filter,Finset.mem_Icc] at hk
      have hk_pos:1 <= k:=hk.1.1
      have hk2_le_div:k ^ 2 <= n / d:=by
        rw [Nat.le_div_iff_mul_le hdpos]
        simpa [Nat.mul_comm] using! hk.2
      exact Finset.mem_Icc.mpr ⟨hk_pos,(Nat.le_sqrt').mpr hk2_le_div⟩
    . intro hk
      rw [Finset.mem_Icc] at hk
      have hk_pos:1 <= k:=hk.1
      have hk2_le_div:k ^ 2 <= n / d :=
        (Nat.le_sqrt').mp hk.2
      have hmul:k ^ 2*d <= n:=by
        rw [Nat.le_div_iff_mul_le hdpos] at hk2_le_div
        simpa [Nat.mul_comm] using! hk2_le_div
      have hk_le_n:k <= n:=by
        have hd_one:1 <= d:=Nat.succ_le_of_lt hdpos
        have hk_le_sq:k <= k ^ 2:=by
          simpa [pow_two] using! Nat.le_mul_self k
        have hsq_le_prod:k ^ 2 <= k ^ 2*d :=
          Nat.le_mul_of_pos_right (k ^ 2) hdpos
        exact le_trans hk_le_sq (le_trans hsq_le_prod hmul)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk_pos,hk_le_n⟩,hmul⟩
  rw [hfin]
  simp
theorem GSquarefree_div_sq_eq_squareMultiplierFilter
    (omega:Omega) (n k:ℕ) (hkpos:0 < k) :
    GSquarefree omega (n / k ^ 2) =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => k ^ 2*d ≤ n),
        gSquarefree omega d:=by
  classical
  unfold GSquarefree
  have hk2pos:0 < k ^ 2:=Nat.pow_pos (n:=2) hkpos
  have hfin :
      Finset.Icc 1 (n / k ^ 2) =
        (Finset.Icc 1 n).filter (fun d => k ^ 2*d <= n):=by
    ext d
    constructor
    . intro hd
      rw [Finset.mem_Icc] at hd
      have hmul:k ^ 2*d <= n:=by
        rw [Nat.le_div_iff_mul_le hk2pos] at hd
        simpa [Nat.mul_comm] using! hd.2
      have hd_le_n:d <= n:=by
        exact le_trans hd.2 (Nat.div_le_self n (k ^ 2))
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd.1,hd_le_n⟩,hmul⟩
    . intro hd
      rw [Finset.mem_filter,Finset.mem_Icc] at hd
      have hle_div:d <= n / k ^ 2:=by
        rw [Nat.le_div_iff_mul_le hk2pos]
        simpa [Nat.mul_comm] using! hd.2
      exact Finset.mem_Icc.mpr ⟨hd.1.1,hle_div⟩
  rw [hfin]
theorem sum_GSquarefree_div_sq_eq_squareMultiplierCount
    (omega:Omega) (n:ℕ) :
    (∑ k ∈ Finset.Icc 1 n,GSquarefree omega (n / k ^ 2)) =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2*d ≤ n),
          gSquarefree omega d:=by
  classical
  calc
    (∑ k ∈ Finset.Icc 1 n,GSquarefree omega (n / k ^ 2))
        =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ d ∈ (Finset.Icc 1 n).filter (fun d => k ^ 2*d ≤ n),
          gSquarefree omega d:=by
        refine Finset.sum_congr rfl ?_
        intro k hk
        exact
          GSquarefree_div_sq_eq_squareMultiplierFilter omega n k
            ((Finset.mem_Icc.mp hk).1)
    _ =
      ∑ k ∈ Finset.Icc 1 n,
        ∑ d ∈ Finset.Icc 1 n,
          if k ^ 2*d <= n then gSquarefree omega d else 0:=by
        refine Finset.sum_congr rfl ?_
        intro k _hk
        rw [Finset.sum_filter]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.Icc 1 n,
          if k ^ 2*d <= n then gSquarefree omega d else 0:=by
        exact Finset.sum_comm
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2*d ≤ n),
          gSquarefree omega d:=by
        refine Finset.sum_congr rfl ?_
        intro d _hd
        rw [Finset.sum_filter]
theorem sfKernel_eq_of_sq_mul_squarefree
    {n d u:ℕ} (hu:u ≠ 0) (hd:Squarefree d)
    (h:u ^ 2*d=n) :
    sfKernel n=sfKernel d:=by
  ext p
  have hd_ne:d ≠ 0:=hd.ne_zero
  have hfac :
      n.factorization p =
        2*u.factorization p+d.factorization p:=by
    rw [<- h]
    have hmul :=
      congrArg (fun q:ℕ →₀ ℕ => q p)
        (Nat.factorization_mul (pow_ne_zero 2 hu) hd_ne)
    simpa [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
      two_mul] using! hmul
  rw [mem_sfKernel_iff_odd_factorization,
    mem_sfKernel_iff_odd_factorization,hfac]
  have heven:Even (2*u.factorization p) :=
    ⟨u.factorization p,by ring⟩
  constructor
  . intro hodd
    exact (Nat.odd_add'.mp hodd).mpr heven
  . intro hodd
    exact Even.add_odd heven hodd
theorem mem_sfKernel_iff_dvd_of_squarefree
    {d p:ℕ} (hd:Squarefree d) (hp:Nat.Prime p) :
    p ∈ sfKernel d <-> p ∣ d:=by
  rw [mem_sfKernel_iff_odd_factorization]
  constructor
  . intro hodd
    by_contra hnot
    have hzero:d.factorization p=0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hzero] at hodd
    exact Nat.not_odd_zero hodd
  . intro hpd
    have hone:d.factorization p=1 :=
      Nat.factorization_eq_one_of_squarefree hd hp hpd
    rw [hone]
    norm_num
theorem eq_of_squarefree_of_sfKernel_eq
    {a b:ℕ} (ha:Squarefree a) (hb:Squarefree b)
    (hker:sfKernel a=sfKernel b) :
    a=b:=by
  rw [Nat.Squarefree.ext_iff ha hb]
  intro p hp
  rw [<- mem_sfKernel_iff_dvd_of_squarefree ha hp,
    <- mem_sfKernel_iff_dvd_of_squarefree hb hp,hker]
theorem f_eq_of_sq_mul_squarefree
    (omega:Omega) {n a u:ℕ} (hu:u ≠ 0)
    (ha:Squarefree a) (h:u ^ 2*a=n) :
    f omega n=f omega a:=by
  rw [f,sfKernel_eq_of_sq_mul_squarefree hu ha h,f]
theorem squareDivisor_eq_of_squarefree_quotient
    {n a u d:ℕ} (hu:0 < u) (ha:Squarefree a)
    (h:u ^ 2*a=n) (hd:d ∈ squareDivisors n)
    (hq:Squarefree (n / d ^ 2)) :
    d=u:=by
  let q:ℕ:=n / d ^ 2
  have hdvd:d ^ 2 ∣ n:=squareDivisors_sq_dvd hd
  have hdpos:0 < d:=squareDivisors_pos hd
  have hqdef:q=n / d ^ 2:=rfl
  have hd_decomp:d ^ 2*q=n:=by
    simpa [q] using! Nat.mul_div_cancel' hdvd
  have hq_eq_a:q=a:=by
    have hker_q:sfKernel n=sfKernel q :=
      sfKernel_eq_of_sq_mul_squarefree hdpos.ne' (by simpa [q] using! hq)
        hd_decomp
    have hker_a:sfKernel n=sfKernel a :=
      sfKernel_eq_of_sq_mul_squarefree hu.ne' ha h
    exact
      eq_of_squarefree_of_sfKernel_eq
        (by simpa [q] using! hq) ha (by rw [<- hker_q,hker_a])
  have ha_pos:0 < a:=Nat.pos_of_ne_zero ha.ne_zero
  have hsquares:d ^ 2=u ^ 2:=by
    apply Nat.mul_right_cancel ha_pos
    calc
      d ^ 2*a=d ^ 2*q:=by rw [hq_eq_a]
      _=n:=hd_decomp
      _=u ^ 2*a:=h.symm
  exact Nat.pow_left_injective (by norm_num:2 ≠ 0) hsquares
theorem f_eq_squareSmoothing
  (omega:Omega) {n:ℕ} (hn:0 < n) :
  f omega n=squareSmoothing omega n:=by
  classical
  rcases Nat.sq_mul_squarefree_of_pos hn with
    ⟨a,u,ha_pos,hu_pos,hdecomp,ha_sf⟩
  have hu_mem:u ∈ squareDivisors n:=by
    rw [mem_squareDivisors]
    have hu_le_sq:u <= u ^ 2:=by
      simpa [pow_two] using! Nat.le_mul_self u
    have hu_sq_le_n:u ^ 2 <= n:=by
      rw [<- hdecomp]
      exact Nat.le_mul_of_pos_right (u ^ 2) ha_pos
    exact
      ⟨Nat.succ_le_of_lt hu_pos,le_trans hu_le_sq hu_sq_le_n,
        ⟨a,hdecomp.symm⟩⟩
  have hquot_u:n / u ^ 2=a:=by
    rw [<- hdecomp]
    exact Nat.mul_div_right a (Nat.pow_pos (n:=2) hu_pos)
  symm
  unfold squareSmoothing
  rw [Finset.sum_eq_single u]
  . rw [hquot_u,gSquarefree_of_squarefree omega ha_sf]
    exact
      (f_eq_of_sq_mul_squarefree (omega:=omega) (n:=n) (a:=a) (u:=u)
        hu_pos.ne' ha_sf hdecomp).symm
  . intro d hd hdu
    by_cases hq:Squarefree (n / d ^ 2)
    . have hdu_eq:d=u :=
        squareDivisor_eq_of_squarefree_quotient hu_pos ha_sf hdecomp hd hq
      exact (hdu hdu_eq).elim
    . simp [gSquarefree,hq]
  . intro hu_not
    exact (hu_not hu_mem).elim
theorem S_eq_sum_squareSmoothing
  (omega:Omega) (N:ℕ) :
  S omega N=∑ n ∈ Finset.Icc 1 N,squareSmoothing omega n:=by
  rw [S]
  refine Finset.sum_congr rfl ?_
  intro n hn
  exact f_eq_squareSmoothing omega ((Finset.mem_Icc.mp hn).1)
theorem sum_square_multiples_eq_GSquarefree
    (omega:Omega) (N k:ℕ) (hkpos:0 < k) :
    (∑ n ∈ Finset.Icc 1 N,
        if k ^ 2 ∣ n then gSquarefree omega (n / k ^ 2) else 0) =
      GSquarefree omega (N / k ^ 2):=by
  classical
  rw [<- Finset.sum_filter]
  rw [GSquarefree_div_sq_eq_squareMultiplierFilter omega N k hkpos]
  have hk2pos:0 < k ^ 2:=Nat.pow_pos (n:=2) hkpos
  exact Finset.sum_bij
    (fun n _hn => n / k ^ 2)
    (fun n hn => by
      rw [Finset.mem_filter,Finset.mem_Icc] at hn ⊢
      have hn_pos:0 < n:=lt_of_lt_of_le zero_lt_one hn.1.1
      have hle_sq:k ^ 2 <= n:=Nat.le_of_dvd hn_pos hn.2
      have hquot_pos:0 < n / k ^ 2:=Nat.div_pos hle_sq hk2pos
      have hmul_eq:k ^ 2*(n / k ^ 2)=n :=
        Nat.mul_div_cancel' hn.2
      exact
        ⟨⟨Nat.succ_le_of_lt hquot_pos,
            le_trans (Nat.div_le_self n (k ^ 2)) hn.1.2⟩,
          by simpa [hmul_eq] using! hn.1.2⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      rw [Finset.mem_filter,Finset.mem_Icc] at hn₁ hn₂
      have hmul₁:k ^ 2*(n₁ / k ^ 2)=n₁ :=
        Nat.mul_div_cancel' hn₁.2
      have hmul₂:k ^ 2*(n₂ / k ^ 2)=n₂ :=
        Nat.mul_div_cancel' hn₂.2
      have hmul_div_eq:k ^ 2*(n₁ / k ^ 2)=k ^ 2*(n₂ / k ^ 2) :=
        congrArg (fun q => k ^ 2*q) hEq
      calc
        n₁=k ^ 2*(n₁ / k ^ 2):=hmul₁.symm
        _=k ^ 2*(n₂ / k ^ 2):=hmul_div_eq
        _=n₂:=hmul₂)
    (fun d hd => by
      rw [Finset.mem_filter,Finset.mem_Icc] at hd
      refine ⟨k ^ 2*d,?_,?_⟩
      . rw [Finset.mem_filter,Finset.mem_Icc]
        have hd_pos:0 < d:=lt_of_lt_of_le zero_lt_one hd.1.1
        have hprod_pos:0 < k ^ 2*d:=Nat.mul_pos hk2pos hd_pos
        exact
          ⟨⟨Nat.succ_le_of_lt hprod_pos,hd.2⟩,
            ⟨d,rfl⟩⟩
      . exact Nat.mul_div_right d hk2pos)
    (fun n _hn => rfl)
theorem sum_squareSmoothing_eq_sum_GSquarefree_div_sq
    (omega:Omega) (N:ℕ) :
    (∑ n ∈ Finset.Icc 1 N,squareSmoothing omega n) =
      ∑ d ∈ Finset.Icc 1 N,GSquarefree omega (N / d ^ 2):=by
  classical
  calc
    (∑ n ∈ Finset.Icc 1 N,squareSmoothing omega n)
        =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ Finset.Icc 1 N,
          if d ^ 2 ∣ n then gSquarefree omega (n / d ^ 2) else 0:=by
        refine Finset.sum_congr rfl ?_
        intro n hn
        unfold squareSmoothing
        have hfilter :
            squareDivisors n =
              (Finset.Icc 1 N).filter (fun d => d ^ 2 ∣ n):=by
          ext d
          rw [mem_squareDivisors,Finset.mem_filter,Finset.mem_Icc]
          constructor
          . intro hd
            exact
              ⟨⟨hd.1,le_trans hd.2.1 (Finset.mem_Icc.mp hn).2⟩,
                hd.2.2⟩
          . intro hd
            have hd_pos:0 < d:=lt_of_lt_of_le zero_lt_one hd.1.1
            have hn_pos:0 < n:=lt_of_lt_of_le zero_lt_one
              (Finset.mem_Icc.mp hn).1
            have hd_sq_le_n:d ^ 2 <= n:=Nat.le_of_dvd hn_pos hd.2
            have hd_le_sq:d <= d ^ 2:=by
              simpa [pow_two] using! Nat.le_mul_self d
            exact
              ⟨hd.1.1,le_trans hd_le_sq hd_sq_le_n,hd.2⟩
        rw [hfilter,Finset.sum_filter]
    _ =
      ∑ d ∈ Finset.Icc 1 N,
        ∑ n ∈ Finset.Icc 1 N,
          if d ^ 2 ∣ n then gSquarefree omega (n / d ^ 2) else 0:=by
        exact Finset.sum_comm
    _ =
      ∑ d ∈ Finset.Icc 1 N,GSquarefree omega (N / d ^ 2):=by
        refine Finset.sum_congr rfl ?_
        intro d hd
        exact sum_square_multiples_eq_GSquarefree omega N d
          ((Finset.mem_Icc.mp hd).1)
theorem S_eq_squareSmoothing
  (omega:Omega) (N:ℕ) :
  S omega N =
    ∑ d ∈ Finset.Icc 1 N,GSquarefree omega (N / d ^ 2):=by
  rw [S_eq_sum_squareSmoothing omega N]
  exact sum_squareSmoothing_eq_sum_GSquarefree_div_sq omega N
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTrackBFiniteBlock
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace Erdos
namespace Problem1144
public noncomputable def squarefreeWeightedSum
    (S:Finset ℕ) (w:ℕ -> ℝ) (omega:Omega):ℝ :=
  ∑ n ∈ S,w n*gSquarefree omega n
theorem integrable_gSquarefree_mul_gSquarefree (a b:ℕ) :
    Integrable
      (fun omega:Omega => gSquarefree omega a*gSquarefree omega b) mu:=by
  by_cases ha:Squarefree a <;> by_cases hb:Squarefree b
  . simpa [gSquarefree,ha,hb] using! integrable_f_mul_f a b
  . simp [gSquarefree,hb]
  . simp [gSquarefree,ha]
  . simp [gSquarefree,ha,hb]
theorem integral_gSquarefree_mul_gSquarefree_eq
    {a b:ℕ} (ha_pos:0 < a) (hb_pos:0 < b) :
    ∫ omega,gSquarefree omega a*gSquarefree omega b ∂ mu =
      (if Squarefree a /\ Squarefree b then squareIndicator (a*b) else 0):=by
  by_cases ha:Squarefree a <;> by_cases hb:Squarefree b
  . simp [gSquarefree,ha,hb,integral_f_mul_f_eq_squareIndicator ha_pos hb_pos]
  . simp [gSquarefree,hb]
  . simp [gSquarefree,ha]
  . simp [gSquarefree,ha,hb]
theorem integrable_squarefreeWeightedSum_sq
    (S:Finset ℕ) (w:ℕ -> ℝ) :
    Integrable (fun omega:Omega => (squarefreeWeightedSum S w omega) ^ 2) mu:=by
  classical
  unfold squarefreeWeightedSum
  simp_rw [pow_two,Finset.sum_mul_sum]
  exact
    integrable_finsetSum S fun a _ha =>
      integrable_finsetSum S fun b _hb =>
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul (w a*w b)).congr
          (ae_of_all _ fun omega => by ring)
theorem integral_squarefreeWeightedSum_sq_eq
    (S:Finset ℕ) (w:ℕ -> ℝ)
    (hpos:∀ n,n ∈ S -> 0 < n) :
    ∫ omega,(squarefreeWeightedSum S w omega) ^ 2 ∂ mu =
      ∑ a ∈ S,∑ b ∈ S,
        w a*w b *
          (if Squarefree a /\ Squarefree b then squareIndicator (a*b) else 0):=by
  classical
  unfold squarefreeWeightedSum
  simp_rw [pow_two,Finset.sum_mul_sum]
  rw [integral_finsetSum]
  . refine Finset.sum_congr rfl ?_
    intro a ha
    rw [integral_finsetSum]
    . refine Finset.sum_congr rfl ?_
      intro b hb
      have ha_pos:0 < a:=hpos a ha
      have hb_pos:0 < b:=hpos b hb
      calc
        ∫ omega,(w a*gSquarefree omega a)*(w b*gSquarefree omega b) ∂ mu
            =
          w a*w b *
            ∫ omega,gSquarefree omega a*gSquarefree omega b ∂ mu:=by
              rw [<- integral_const_mul]
              congr 1
              funext omega
              ring
        _ =
          w a*w b *
            (if Squarefree a /\ Squarefree b then squareIndicator (a*b) else 0):=by
              rw [integral_gSquarefree_mul_gSquarefree_eq ha_pos hb_pos]
    . intro b _hb
      exact
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul
          (w a*w b)).congr
          (ae_of_all _ fun omega => by ring)
  . intro a _ha
    exact
      integrable_finsetSum S fun b _hb =>
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul
          (w a*w b)).congr
          (ae_of_all _ fun omega => by ring)
theorem eq_of_squarefree_mul_isSquare
    {a b:ℕ} (ha:Squarefree a) (hb:Squarefree b)
    (_ha_pos:0 < a) (_hb_pos:0 < b)
    (hsq:IsSquare (a*b)) :
    a=b:=by
  have h :=
    squarefree_parts_eq_of_mul_square
      (a:=a) (b:=b) (da:=a) (db:=b) (ua:=1) (ub:=1)
      (by norm_num) (by norm_num) ha hb (by simp) (by simp) hsq
  exact h
theorem squareIndicator_mul_squarefree_eq_ite
    {a b:ℕ} (ha:Squarefree a) (hb:Squarefree b)
    (ha_pos:0 < a) (hb_pos:0 < b) :
    squareIndicator (a*b)=if a=b then 1 else 0:=by
  classical
  rw [squareIndicator]
  by_cases hsq:IsSquare (a*b)
  . rw [if_pos hsq,
      if_pos (eq_of_squarefree_mul_isSquare ha hb ha_pos hb_pos hsq)]
  . have hne:a ≠ b:=by
      intro hab
      apply hsq
      subst hab
      exact ⟨a,by ring⟩
    rw [if_neg hsq,if_neg hne]
theorem integral_squarefreeWeightedSum_sq_eq_diag
    (S:Finset ℕ) (w:ℕ -> ℝ)
    (hpos:∀ n,n ∈ S -> 0 < n)
    (hsf:∀ n,n ∈ S -> Squarefree n) :
    ∫ omega,(squarefreeWeightedSum S w omega) ^ 2 ∂ mu =
      ∑ n ∈ S,(w n) ^ 2:=by
  classical
  rw [integral_squarefreeWeightedSum_sq_eq S w hpos]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have ha_pos:0 < a:=hpos a ha
  have ha_sf:Squarefree a:=hsf a ha
  calc
    ∑ b ∈ S,w a*w b *
        (if Squarefree a /\ Squarefree b then squareIndicator (a*b) else 0)
        =
      ∑ b ∈ S,if a=b then w a*w b else 0:=by
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hb_pos:0 < b:=hpos b hb
        have hb_sf:Squarefree b:=hsf b hb
        rw [if_pos ⟨ha_sf,hb_sf⟩,
          squareIndicator_mul_squarefree_eq_ite ha_sf hb_sf ha_pos hb_pos]
        by_cases hab:a=b <;> simp [hab]
    _=w a*w a:=by
        rw [Finset.sum_eq_single a]
        . simp
        . intro b hb hba
          have hab:a ≠ b:=fun h => hba h.symm
          simp [hab]
        . intro ha_not
          exact False.elim (ha_not ha)
    _=(w a) ^ 2:=by
        ring
public noncomputable def trackBGridErrorCanonicalSupport (N:ℕ):Finset ℕ :=
  (Finset.Icc 1 (N+1)).filter Squarefree
public noncomputable def trackBCompleteCanonicalWeight (N d:ℕ):ℝ :=
  ((Nat.sqrt ((N+1) / d):ℕ):ℝ) /
    Real.sqrt (((N+1:ℕ):ℝ))
public noncomputable def trackBCompleteCanonicalUnnormalizedWeight
    (n d:ℕ):ℝ :=
  ((Nat.sqrt (n / d):ℕ):ℝ)
theorem canonicalUnnormalizedWeightedSum_eq_squareMultiplierCount
    (omega:Omega) (n:ℕ) :
    squarefreeWeightedSum ((Finset.Icc 1 n).filter Squarefree)
        (trackBCompleteCanonicalUnnormalizedWeight n) omega =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2*d ≤ n),
          gSquarefree omega d:=by
  classical
  unfold squarefreeWeightedSum trackBCompleteCanonicalUnnormalizedWeight
  calc
    (∑ d ∈ (Finset.Icc 1 n).filter Squarefree,
        ((Nat.sqrt (n / d):ℕ):ℝ)*gSquarefree omega d)
        =
      ∑ d ∈ Finset.Icc 1 n,
        ((Nat.sqrt (n / d):ℕ):ℝ)*gSquarefree omega d:=by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro d hd
        by_cases hsf:Squarefree d
        . simp [hsf]
        . simp [hsf,gSquarefree]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        (( ((Finset.Icc 1 n).filter fun k => k ^ 2*d <= n).card:ℕ):ℝ) *
          gSquarefree omega d:=by
        refine Finset.sum_congr rfl ?_
        intro d hd
        have hdpos:0 < d:=(Finset.mem_Icc.mp hd).1
        rw [card_square_multipliers_le n d hdpos]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2*d ≤ n),
          gSquarefree omega d:=by
        refine Finset.sum_congr rfl ?_
        intro d hd
        simp [mul_comm]
theorem S_eq_canonicalUnnormalized_of_squareSmoothing
    (omega:Omega) (n:ℕ) :
    S omega n =
      squarefreeWeightedSum ((Finset.Icc 1 n).filter Squarefree)
        (trackBCompleteCanonicalUnnormalizedWeight n) omega:=by
  rw [S_eq_squareSmoothing omega n]
  rw [sum_GSquarefree_div_sq_eq_squareMultiplierCount omega n]
  exact (canonicalUnnormalizedWeightedSum_eq_squareMultiplierCount omega n).symm
theorem normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized
    (omega:Omega) (N:ℕ)
    (hS :
      S omega (N+1) =
        squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
          (trackBCompleteCanonicalUnnormalizedWeight (N+1)) omega) :
    normSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBCompleteCanonicalWeight N) omega:=by
  classical
  unfold normSum
  rw [hS]
  unfold squarefreeWeightedSum trackBCompleteCanonicalWeight
    trackBCompleteCanonicalUnnormalizedWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d _hd
  ring
theorem trackBGridErrorCanonicalWeight_le_zero_aux
    {n d:ℕ} (hnpos:0 < n) (hdpos:0 < d) :
    ((Nat.sqrt (n / d):ℝ) / Real.sqrt ((n:ℕ):ℝ) -
        (Real.sqrt ((d:ℕ):ℝ))⁻¹) <= 0:=by
  let k:=Nat.sqrt (n / d)
  have hnR:0 < ((n:ℕ):ℝ):=by exact_mod_cast hnpos
  have hdR:0 < ((d:ℕ):ℝ):=by exact_mod_cast hdpos
  have hsn:0 < Real.sqrt ((n:ℕ):ℝ):=Real.sqrt_pos_of_pos hnR
  have hsd:0 < Real.sqrt ((d:ℕ):ℝ):=Real.sqrt_pos_of_pos hdR
  have hnat:d*k ^ 2 <= n:=by
    dsimp [k]
    calc
      d*(Nat.sqrt (n / d)) ^ 2 <= d*(n / d):=by
        exact Nat.mul_le_mul_left d (Nat.sqrt_le' (n / d))
      _=(n / d)*d:=by ring
      _ <= n:=Nat.div_mul_le_self n d
  have hsq :
      ((k:ℝ)*Real.sqrt ((d:ℕ):ℝ)) ^ 2 <=
        (Real.sqrt ((n:ℕ):ℝ)) ^ 2:=by
    rw [mul_pow,Real.sq_sqrt (le_of_lt hdR),
      Real.sq_sqrt (le_of_lt hnR)]
    have hnat_comm:k ^ 2*d <= n:=by
      simpa [Nat.mul_comm] using! hnat
    exact_mod_cast hnat_comm
  have hmul :
      (k:ℝ)*Real.sqrt ((d:ℕ):ℝ) <=
        Real.sqrt ((n:ℕ):ℝ):=by
    have habs:=sq_le_sq.mp hsq
    simpa [abs_of_nonneg
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _)] using! habs
  have hdiv1 :
      (k:ℝ) <= Real.sqrt ((n:ℕ):ℝ) /
        Real.sqrt ((d:ℕ):ℝ):=by
    rw [le_div_iff₀ hsd]
    simpa [mul_comm] using! hmul
  have hdiv :
      (k:ℝ) / Real.sqrt ((n:ℕ):ℝ) <=
        (Real.sqrt ((d:ℕ):ℝ))⁻¹:=by
    calc
      (k:ℝ) / Real.sqrt ((n:ℕ):ℝ) <=
          (Real.sqrt ((n:ℕ):ℝ) / Real.sqrt ((d:ℕ):ℝ)) /
            Real.sqrt ((n:ℕ):ℝ):=by
        exact div_le_div_of_nonneg_right hdiv1 (le_of_lt hsn)
      _=(Real.sqrt ((d:ℕ):ℝ))⁻¹:=by
        field_simp [hsn.ne',hsd.ne']
  linarith
theorem trackBGridErrorCanonicalSupport_pos
    {N d:ℕ} (hd:d ∈ trackBGridErrorCanonicalSupport N) :
    0 < d:=by
  rw [trackBGridErrorCanonicalSupport,Finset.mem_filter,Finset.mem_Icc] at hd
  exact hd.1.1
theorem trackBGridErrorCanonicalSupport_squarefree
    {N d:ℕ} (hd:d ∈ trackBGridErrorCanonicalSupport N) :
    Squarefree d:=by
  rw [trackBGridErrorCanonicalSupport,Finset.mem_filter] at hd
  exact hd.2
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateSquareError
open MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
theorem normSum_eq_canonicalWeightedSum (omega:Omega) (N:ℕ) :
    normSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBCompleteCanonicalWeight N) omega:=by
  apply normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized
  exact S_eq_canonicalUnnormalized_of_squareSmoothing omega (N+1)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateLaplaceIntegrability
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
theorem candidate_integrable_normSum_sq (N:ℕ) :
    Integrable (fun ω:Omega ↦ normSum ω N ^ 2) mu:=by
  simp_rw [normSum_eq_canonicalWeightedSum]
  exact integrable_squarefreeWeightedSum_sq _ _
theorem candidate_integral_normSum_sq_le_harmonic (N:ℕ) :
    (∫ ω,normSum ω N ^ 2 ∂ mu) <= (harmonic (N+1):ℝ):=by
  simp_rw [normSum_eq_canonicalWeightedSum]
  rw [integral_squarefreeWeightedSum_sq_eq_diag _ _
    (fun _ hd ↦ trackBGridErrorCanonicalSupport_pos hd)
    (fun _ hd ↦ trackBGridErrorCanonicalSupport_squarefree hd)]
  calc
    _ ≤ ∑ d ∈ trackBGridErrorCanonicalSupport N,(d:ℝ)⁻¹:=by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos:=trackBGridErrorCanonicalSupport_pos hd
      have hle:trackBCompleteCanonicalWeight N d <= (Real.sqrt (d:ℝ))⁻¹:=by
        have h:=trackBGridErrorCanonicalWeight_le_zero_aux (Nat.succ_pos N) hdpos
        change trackBCompleteCanonicalWeight N d - (Real.sqrt (d:ℝ))⁻¹ <= 0 at h
        linarith
      have hnonneg:0 <= trackBCompleteCanonicalWeight N d:=by
        unfold trackBCompleteCanonicalWeight
        positivity
      calc
        trackBCompleteCanonicalWeight N d ^ 2 <= (Real.sqrt (d:ℝ))⁻¹ ^ 2 :=
          pow_le_pow_left₀ hnonneg hle 2
        _=(d:ℝ)⁻¹:=by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
    _ ≤ ∑ d ∈ Finset.Icc 1 (N+1),(d:ℝ)⁻¹:=by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      . exact Finset.filter_subset _ _
      . intro d _ _
        positivity
    _=(harmonic (N+1):ℝ):=by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
theorem candidate_integrable_logProcess (t:ℝ) :
    Integrable (fun ω ↦ harperCandidateLogProcess ω t) mu:=by
  apply Integrable.of_bound
    (measurable_harperCandidateLogProcess.comp measurable_prodMk_right).aestronglyMeasurable
    ((⌊Real.exp t⌋₊:ℝ) / Real.exp (t / 2))
  filter_upwards [] with ω
  change ‖harperCandidateLogProcess ω t‖ <= (⌊Real.exp t⌋₊:ℝ) / Real.exp (t / 2)
  by_cases ht:0 <= t
  . simp only [harperCandidateLogProcess,if_pos ht,Real.norm_eq_abs,abs_div,
      abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_right (abs_S_le ω _) (Real.exp_pos _).le
  . simp only [harperCandidateLogProcess,if_neg ht,norm_zero]
    positivity
theorem candidate_integrable_logProcess_sq (t:ℝ) :
    Integrable (fun ω ↦ harperCandidateLogProcess ω t ^ 2) mu:=by
  by_cases ht:0 <= t
  . have hcut:=harperCandidateLogCutoff_pos ht
    have heq (ω:Omega):harperCandidateLogProcess ω t =
        normSum ω (⌊Real.exp t⌋₊ - 1)*harperCandidateLogNormalization t:=by
      rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
        normSum_eq_cutoffNormSum_succ,Nat.sub_add_cancel hcut]
    simp_rw [heq,mul_pow]
    exact (candidate_integrable_normSum_sq _).mul_const _
  . simpa only [harperCandidateLogProcess,if_neg ht,zero_pow (by decide:2 ≠ 0)]
      using! (integrable_const (μ:=mu) (0:ℝ))
theorem candidate_integral_logProcess_sq_le {t:ℝ} (ht:0 <= t) :
    (∫ ω,harperCandidateLogProcess ω t ^ 2 ∂ mu) <= 1+t:=by
  have hcut:=harperCandidateLogCutoff_pos ht
  have heq (ω:Omega):harperCandidateLogProcess ω t =
      normSum ω (⌊Real.exp t⌋₊ - 1)*harperCandidateLogNormalization t:=by
    rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht,
      normSum_eq_cutoffNormSum_succ,Nat.sub_add_cancel hcut]
  have hfactor:=harperCandidateLogNormalization_mem_Icc t
  calc
    _ <= ∫ ω,normSum ω (⌊Real.exp t⌋₊ - 1) ^ 2 ∂ mu:=by
      apply integral_mono (candidate_integrable_logProcess_sq t)
        (candidate_integrable_normSum_sq _)
      intro ω
      dsimp only
      rw [heq,mul_pow]
      have hf:harperCandidateLogNormalization t ^ 2 <= 1:=by nlinarith [hfactor.1,hfactor.2]
      exact mul_le_of_le_one_right (sq_nonneg _) hf
    _ <= (harmonic ⌊Real.exp t⌋₊:ℝ):=by
      simpa only [Nat.sub_add_cancel hcut] using!
        candidate_integral_normSum_sq_le_harmonic (⌊Real.exp t⌋₊ - 1)
    _ <= 1+t:=by
      simpa only [Real.log_exp] using!
        harmonic_floor_le_one_add_log (Real.exp t) (Real.one_le_exp_iff.mpr ht)
theorem candidate_integral_abs_logProcess_le {t:ℝ} (ht:0 <= t) :
    (∫ ω,|harperCandidateLogProcess ω t| ∂ mu) <= 2+t:=by
  have hpoint (ω:Omega):|harperCandidateLogProcess ω t| <=
      harperCandidateLogProcess ω t ^ 2+1:=by
    have hs:=sq_abs (harperCandidateLogProcess ω t)
    nlinarith [sq_nonneg (|harperCandidateLogProcess ω t| - 1)]
  have h:=integral_mono (candidate_integrable_logProcess t).abs
    ((candidate_integrable_logProcess_sq t).add (integrable_const (1:ℝ))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (candidate_integrable_logProcess_sq t) (integrable_const (1:ℝ))] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith [candidate_integral_logProcess_sq_le ht]
theorem candidate_integrable_laplace_majorant {T:ℝ} (hT:0 < T) :
    IntegrableOn (fun t:ℝ ↦ Real.exp (-t / T)*(2+t)) (Ioi 0):=by
  have hi:IntegrableOn (fun t:ℝ ↦ t*Real.exp (-t / T)) (Ioi 0):=by
    simpa only [Real.rpow_one,div_eq_mul_inv,mul_comm,mul_neg,neg_mul] using!
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (s:=1) (p:=1) (b:=T⁻¹) (by norm_num) (by norm_num) (inv_pos.mpr hT)
  have he:IntegrableOn (fun t:ℝ ↦ Real.exp (-t / T)) (Ioi 0):=by
    simpa only [div_eq_mul_inv,mul_comm,mul_neg,neg_mul] using!
      integrableOn_exp_mul_Ioi (a:=-T⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hT)) 0
  have hs:IntegrableOn (fun t:ℝ ↦ 2*Real.exp (-t / T) +
      t*Real.exp (-t / T)) (Ioi 0):=(he.const_mul 2).add hi
  refine hs.congr (ae_of_all _ fun t ↦ ?_)
  ring
theorem candidate_integrable_laplace_product {T:ℝ} (hT:0 < T) :
    Integrable (fun z:ℝ × Omega ↦ Real.exp (-z.1 / T) *
      harperCandidateLogProcess z.2 z.1) ((volume.restrict (Ioi 0)).prod mu):=by
  let F:ℝ × Omega -> ℝ:=fun z ↦ Real.exp (-z.1 / T) *
    harperCandidateLogProcess z.2 z.1
  have hF:Measurable F:=by
    exact (Real.measurable_exp.comp (measurable_fst.neg.div_const T)).mul
      (measurable_harperCandidateLogProcess.comp measurable_swap)
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  . exact ae_of_all _ fun t ↦
      (candidate_integrable_logProcess t).const_mul (Real.exp (-t / T))
  . apply (candidate_integrable_laplace_majorant hT).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖∫ ω,‖Real.exp (-t / T)*harperCandidateLogProcess ω t‖ ∂ mu‖ <= _
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (candidate_integral_abs_logProcess_le ht.le)
      (Real.exp_pos _).le
theorem candidate_ae_integrable_laplace {T:ℝ} (hT:0 < T) :
    ∀ᵐ ω ∂ mu,IntegrableOn
      (fun t ↦ Real.exp (-t / T)*harperCandidateLogProcess ω t) (Ioi 0) :=
  (candidate_integrable_laplace_product hT).prod_left_ae
theorem candidateCylinderLaw_ae_integrable_laplace
    (s:Finset ℕ) (η:s -> Bool) {T:ℝ} (hT:0 < T) :
    ∀ᵐ ω ∂ candidateCylinderLaw s η,IntegrableOn
      (fun t ↦ Real.exp (-t / T)*harperCandidateLogProcess ω t) (Ioi 0):=by
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le (candidate_ae_integrable_laplace hT)
theorem candidate_integrable_laplaceTransform {T:ℝ} (hT:0 < T) :
    Integrable (fun ω ↦ ∫ t in Ioi 0,
      Real.exp (-t / T)*harperCandidateLogProcess ω t) mu :=
  (candidate_integrable_laplace_product hT).integral_prod_right
end Erdos.Problem1144
end
section -- Erdos.Problem1144.AbsoluteTail
open MeasureTheory Filter
open scoped ENNReal
namespace Erdos
namespace Problem1144
theorem f_freshSignFlip_singleton (p:ℕ) (omega:Omega) (m:ℕ) :
    f (freshSignFlip {p} omega) m =
      if p ∈ sfKernel m then -f omega m else f omega m:=by
  classical
  rw [f,f]
  by_cases hp:p ∈ sfKernel m
  . rw [if_pos hp,<- Finset.mul_prod_erase (sfKernel m)
      (fun q => eps (freshSignFlip {p} omega) q) hp,
      eps_freshSignFlip_of_mem {p} omega (by simp)]
    have hrest :
        ∏ q ∈ (sfKernel m).erase p,eps (freshSignFlip {p} omega) q =
          ∏ q ∈ (sfKernel m).erase p,eps omega q:=by
      apply Finset.prod_congr rfl
      intro q hq
      exact eps_freshSignFlip_of_notMem {p} omega
        (by simpa using! Finset.ne_of_mem_erase hq)
    rw [hrest,<- Finset.mul_prod_erase (sfKernel m) (eps omega) hp]
    ring
  . rw [if_neg hp]
    apply Finset.prod_congr rfl
    intro q hq
    have hqp:q ≠ p:=by
      intro h
      subst q
      exact hp hq
    exact eps_freshSignFlip_of_notMem {p} omega
      (by simpa using! hqp)
theorem sum_dvd_div_eq_sum_Icc_div
    (g:ℕ -> ℝ) (N p:ℕ) (hp:0 < p) :
    (∑ n ∈ Finset.Icc 1 N,
      if p ∣ n then g (n / p) else 0) =
        ∑ m ∈ Finset.Icc 1 (N / p),g m:=by
  classical
  rw [<- Finset.sum_filter]
  exact Finset.sum_bij
    (fun n _hn => n / p)
    (fun n hn => by
      rw [Finset.mem_filter,Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      have hn_pos:0 < n:=lt_of_lt_of_le zero_lt_one hn.1.1
      have hp_le_n:p <= n:=Nat.le_of_dvd hn_pos hn.2
      exact ⟨Nat.succ_le_of_lt (Nat.div_pos hp_le_n hp),
        Nat.div_le_div_right hn.1.2⟩)
    (fun n₁ hn₁ n₂ hn₂ heq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      have hmul₁:p*(n₁ / p)=n₁:=Nat.mul_div_cancel' hn₁.2
      have hmul₂:p*(n₂ / p)=n₂:=Nat.mul_div_cancel' hn₂.2
      calc
        n₁=p*(n₁ / p):=hmul₁.symm
        _=p*(n₂ / p):=congrArg (p*·) heq
        _=n₂:=hmul₂)
    (fun m hm => by
      rw [Finset.mem_Icc] at hm
      let n:=p*m
      have hn_le:n <= N:=by
        dsimp [n]
        simpa [mul_comm] using! (Nat.le_div_iff_mul_le hp).mp hm.2
      have hn_pos:0 < n:=mul_pos hp (lt_of_lt_of_le zero_lt_one hm.1)
      refine ⟨n,?_,?_⟩
      . rw [Finset.mem_filter,Finset.mem_Icc]
        exact ⟨⟨Nat.succ_le_of_lt hn_pos,hn_le⟩,dvd_mul_right p m⟩
      . dsimp [n]
        exact Nat.mul_div_cancel_left m hp)
    (fun _n _hn => rfl)
theorem oneCoordinateFlip_coefficient_recurrence
    (p:ℕ) (hp:p.Prime) (omega:Omega) {n:ℕ} (hn:0 < n) :
    f (freshSignFlip {p} omega) n+eps omega p *
        (if p ∣ n then f (freshSignFlip {p} omega) (n / p) else 0) =
      f omega n - eps omega p *
        (if p ∣ n then f omega (n / p) else 0):=by
  classical
  by_cases hpn:p ∣ n
  . have hp_le_n:p <= n:=Nat.le_of_dvd hn hpn
    have hq_pos:0 < n / p:=Nat.div_pos hp_le_n hp.pos
    have hmul:p*(n / p)=n:=Nat.mul_div_cancel' hpn
    have hflip :
        f (freshSignFlip {p} omega) n =
          eps (freshSignFlip {p} omega) p *
            f (freshSignFlip {p} omega) (n / p):=by
      calc
        f (freshSignFlip {p} omega) n =
            f (freshSignFlip {p} omega) (p*(n / p)) :=
          congrArg (f (freshSignFlip {p} omega)) hmul.symm
        _=_:=f_prime_mul (freshSignFlip {p} omega) hp hq_pos
    have horiginal :
        f omega n=eps omega p*f omega (n / p):=by
      calc
        f omega n=f omega (p*(n / p)) :=
          congrArg (f omega) hmul.symm
        _=_:=f_prime_mul omega hp hq_pos
    have heps :
        eps (freshSignFlip {p} omega) p=-eps omega p :=
      eps_freshSignFlip_of_mem {p} omega (by simp)
    simp only [hpn,↓reduceIte]
    rw [hflip,horiginal,heps]
    ring
  . have hpnotmem:p ∉ sfKernel n:=not_mem_sfKernel_of_not_dvd hpn
    simp [hpn,f_freshSignFlip_singleton,hpnotmem]
@[simp] theorem freshSignFlip_freshSignFlip
    (s:Finset ℕ) (omega:Omega) :
    freshSignFlip s (freshSignFlip s omega)=omega:=by
  funext p
  by_cases hp:p ∈ s <;> cases homega:omega p <;>
    simp [freshSignFlip,hp,homega]
theorem prime_of_mem_sfKernel {m p:ℕ} (hp:p ∈ sfKernel m) :
    p.Prime:=by
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
theorem f_freshSignFlip_singleton_of_not_prime
    (p:ℕ) (hp:¬ p.Prime) (omega:Omega) (m:ℕ) :
    f (freshSignFlip {p} omega) m=f omega m:=by
  rw [f_freshSignFlip_singleton,if_neg]
  exact fun hmem => hp (prime_of_mem_sfKernel hmem)
theorem freshSignFlip_insert_of_notMem
    (p:ℕ) (s:Finset ℕ) (hp:p ∉ s) (omega:Omega) :
    freshSignFlip (insert p s) omega =
      freshSignFlip {p} (freshSignFlip s omega):=by
  funext q
  by_cases hqp:q=p
  . subst q
    cases homega:omega p <;> simp [freshSignFlip,hp,homega]
  . by_cases hqs:q ∈ s <;>
      cases homega:omega q <;>
      simp [freshSignFlip,hqp,hqs,homega]
end Problem1144
end Erdos
end
section -- Erdos.Problem520.Bonami
open scoped BigOperators
namespace Erdos
namespace Problem520
public def cubeSign (b:Bool):ℝ:=if b then 1 else -1
end Problem520
end Erdos
end
section -- Erdos.Problem520.Model
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
public abbrev Omega:=ℕ -> Bool
public noncomputable def coin:Measure Bool :=
  (1 / 2:ℝ≥0∞) • Measure.dirac false +
    (1 / 2:ℝ≥0∞) • Measure.dirac true
public instance coin_isProbabilityMeasure:IsProbabilityMeasure coin where
  measure_univ:=by
    simp [coin,ENNReal.inv_two_add_inv_two]
public noncomputable def μ:Measure Omega :=
  Measure.infinitePi fun _:ℕ => coin
public instance μ_isProbabilityMeasure:IsProbabilityMeasure μ:=by
  dsimp [μ]
  infer_instance
theorem iIndepFun_coordinates :
    iIndepFun (fun p (omega:Omega) => omega p) μ:=by
  simpa [μ] using!
    (iIndepFun_infinitePi
      (P:=fun _:ℕ => coin)
      (X:=fun _:ℕ => id)
      (by fun_prop))
public def ε (omega:Omega) (p:ℕ):ℝ :=
  if omega p then 1 else -1
theorem measurable_ε (p:ℕ):Measurable fun omega:Omega => ε omega p:=by
  exact (measurable_of_finite (fun b:Bool => if b then (1:ℝ) else -1)).comp
    (measurable_pi_apply p)
theorem iIndepFun_ε:iIndepFun (fun p (omega:Omega) => ε omega p) μ:=by
  simpa [ε,Function.comp_def] using!
    iIndepFun_coordinates.comp
      (fun (_p:ℕ) (b:Bool) => if b then (1:ℝ) else -1)
      (fun _p => measurable_of_finite _)
@[simp] theorem ε_sq (omega:Omega) (p:ℕ):ε omega p ^ 2=1:=by
  simp [ε]
@[simp] theorem abs_ε (omega:Omega) (p:ℕ):|ε omega p|=1:=by
  simp only [ε]
  split <;> simp
theorem integrable_ε (p:ℕ):Integrable (fun omega:Omega => ε omega p) μ:=by
  apply Integrable.of_bound (measurable_ε p).aestronglyMeasurable 1
  exact ae_of_all μ fun omega => by simp
theorem integral_ε (p:ℕ):∫ omega,ε omega p ∂μ=0:=by
  let g:Bool -> ℝ:=fun b => if b then 1 else -1
  have hmap:Measure.map (fun omega:Omega => omega p) μ=coin:=by
    simpa [μ] using! Measure.infinitePi_map_eval (fun _:ℕ => coin) p
  calc
    (∫ omega,ε omega p ∂μ)=∫ omega,g (omega p) ∂μ:=by rfl
    _=∫ b,g b ∂ Measure.map (fun omega:Omega => omega p) μ:=by
      symm
      exact integral_map (measurable_pi_apply p).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _=∫ b,g b ∂ coin:=by rw [hmap]
    _=0:=by
      have hgfalse:Integrable g ((1 / 2:ℝ≥0∞) • Measure.dirac false) :=
        (integrable_dirac (f:=g) (by simp)).smul_measure (by norm_num)
      have hgtrue:Integrable g ((1 / 2:ℝ≥0∞) • Measure.dirac true) :=
        (integrable_dirac (f:=g) (by simp)).smul_measure (by norm_num)
      rw [coin,integral_add_measure hgfalse hgtrue,
        integral_smul_measure,integral_smul_measure]
      norm_num [g]
public noncomputable def f (omega:Omega) (n:ℕ):ℝ :=
  if Squarefree n then
    ∏ p ∈ n.primeFactors,ε omega p
  else
    0
@[simp] theorem f_eq_zero_of_not_squarefree (omega:Omega) {n:ℕ}
    (hn:¬Squarefree n) :
    f omega n=0:=by
  simp [f,hn]
@[simp] theorem f_eq_prod_primeFactors_of_squarefree (omega:Omega) {n:ℕ}
    (hn:Squarefree n) :
    f omega n=∏ p ∈ n.primeFactors,ε omega p:=by
  simp [f,hn]
public noncomputable def partialSum (omega:Omega) (N:ℕ):ℝ :=
  ∑ k ∈ Finset.range N,f omega (k+1)
end Problem520
end Erdos
end
section -- Erdos.Problem520.FreshExpansion
open Finset
open scoped BigOperators
namespace Erdos
namespace Problem520
public def freshPrimes (a b:ℕ):Finset ℕ :=
  (b+1).primesBelow.filter fun p => a < p
theorem mem_freshPrimes {a b p:ℕ} :
    p ∈ freshPrimes a b <-> p.Prime /\ a < p /\ p <= b:=by
  simp [freshPrimes,Nat.mem_primesBelow,
    and_comm,and_left_comm,and_assoc]
theorem primesBelow_succ_eq_union_freshPrimes {a b:ℕ} (hab:a <= b) :
    (b+1).primesBelow=(a+1).primesBelow ∪ freshPrimes a b:=by
  ext p
  simp only [Nat.mem_primesBelow,mem_freshPrimes,Finset.mem_union]
  constructor
  . rintro ⟨hpb,hp⟩
    by_cases hpa:p < a+1
    . exact Or.inl ⟨hpa,hp⟩
    . exact Or.inr ⟨hp,by omega,by omega⟩
  . rintro (⟨hpa,hp⟩ | ⟨hp,_hap,hpb⟩)
    . exact ⟨lt_of_lt_of_le hpa (Nat.add_le_add_right hab 1),hp⟩
    . exact ⟨by omega,hp⟩
theorem primesBelow_succ_disjoint_freshPrimes (a b:ℕ) :
    Disjoint (a+1).primesBelow (freshPrimes a b):=by
  rw [Finset.disjoint_left]
  intro p hpold hpfresh
  have hold:=(Nat.mem_primesBelow.mp hpold).1
  have hfresh:=(mem_freshPrimes.mp hpfresh).2.1
  omega
public def freshProduct (S:Finset ℕ):ℕ :=
  ∏ p ∈ S,p
theorem freshProduct_squarefree {S:Finset ℕ}
    (hS:∀ p ∈ S,p.Prime) :
    Squarefree (freshProduct S):=by
  unfold freshProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  . intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)
  . intro p hp
    exact (hS p hp).squarefree
theorem freshProduct_primeFactors {S:Finset ℕ}
    (hS:∀ p ∈ S,p.Prime) :
    (freshProduct S).primeFactors=S:=by
  exact Nat.primeFactors_prod hS
public def freshCharacter (omega:Omega) (S:Finset ℕ):ℝ :=
  ∏ p ∈ S,ε omega p
@[simp] theorem f_freshProduct (omega:Omega) {S:Finset ℕ}
    (hS:∀ p ∈ S,p.Prime) :
    f omega (freshProduct S)=freshCharacter omega S:=by
  rw [f_eq_prod_primeFactors_of_squarefree omega (freshProduct_squarefree hS),
    freshProduct_primeFactors hS]
  rfl
public noncomputable def Ψ (omega:Omega) (z y:ℕ):ℝ :=
  ∑ n ∈ Nat.smoothNumbersUpTo z (y+1),f omega n
public def squarefreeSmoothSets (z y:ℕ):Finset (Finset ℕ) :=
  ((y+1).primesBelow.powerset).filter fun S => freshProduct S <= z
theorem mem_squarefreeSmoothSets {z y:ℕ} {S:Finset ℕ} :
    S ∈ squarefreeSmoothSets z y <->
      S ⊆ (y+1).primesBelow /\ freshProduct S <= z:=by
  simp [squarefreeSmoothSets]
theorem freshProduct_pos_of_primes {S:Finset ℕ}
    (hS:∀ p ∈ S,p.Prime) :
    0 < freshProduct S:=by
  exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp =>
    (hS p hp).ne_zero
theorem Ψ_eq_sum_squarefreeSmoothSets (omega:Omega) (z y:ℕ) :
    Ψ omega z y =
      ∑ S ∈ squarefreeSmoothSets z y,freshCharacter omega S:=by
  classical
  unfold Ψ
  rw [<- Finset.sum_filter_of_ne (p:=Squarefree) (fun n _hn hfn => by
    by_contra hn
    exact hfn (f_eq_zero_of_not_squarefree omega hn))]
  exact Finset.sum_bij
    (fun n _hn => n.primeFactors)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      rw [mem_squarefreeSmoothSets]
      have hsmooth:=(Nat.mem_smoothNumbersUpTo.mp hn.1).2
      exact ⟨Nat.primeFactors_subset_of_mem_smoothNumbers hsmooth,
        by simpa [freshProduct,Nat.prod_primeFactors_of_squarefree hn.2] using!
          (Nat.mem_smoothNumbersUpTo.mp hn.1).1⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      calc
        n₁=freshProduct n₁.primeFactors:=by
          simp [freshProduct,Nat.prod_primeFactors_of_squarefree hn₁.2]
        _=freshProduct n₂.primeFactors:=congrArg freshProduct hEq
        _=n₂:=by
          simp [freshProduct,Nat.prod_primeFactors_of_squarefree hn₂.2])
    (fun S hS => by
      rw [mem_squarefreeSmoothSets] at hS
      have hprime:∀ p ∈ S,p.Prime:=fun p hp =>
        Nat.prime_of_mem_primesBelow (hS.1 hp)
      refine ⟨freshProduct S,?_,?_⟩
      . rw [Finset.mem_filter,Nat.mem_smoothNumbersUpTo]
        refine ⟨⟨hS.2,?_⟩,freshProduct_squarefree hprime⟩
        exact Nat.mem_smoothNumbers_of_primeFactors_subset
          (by
            exact Finset.prod_ne_zero_iff.mpr fun p hp =>
              (hprime p hp).ne_zero)
          (by
            rw [freshProduct_primeFactors hprime]
            exact hS.1.trans (Finset.filter_subset _ _))
      . exact freshProduct_primeFactors hprime)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      exact f_eq_prod_primeFactors_of_squarefree omega hn.2)
end Problem520
end Erdos
end
section -- Erdos.Problem520.ConditionalFiber
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
open Filtration
lemma measurable_restrict_piFinset (s:Finset ℕ) :
    Measurable[piFinset s] (s.restrict:Omega -> (s -> Bool)):=by
  rw [piFinset_eq_comap_restrict]
  exact Measurable.of_comap_le le_rfl
theorem integrable_of_stronglyMeasurable_piFinset {s:Finset ℕ}
    {F:Omega -> ℝ} (hF:StronglyMeasurable[piFinset s] F) :
    Integrable F μ:=by
  let base:Omega:=fun _ => false
  let C:ℝ:=∑ eta:s -> Bool,
    |F (Function.updateFinset base s eta)|
  have hdep:DependsOn F (s:Set ℕ) :=
    hF.dependsOn_of_piFinset
  have hbound:∀ omega:Omega,‖F omega‖ ≤ C:=by
    intro omega
    have heq:F omega =
        F (Function.updateFinset base s (s.restrict omega)):=by
      apply hdep
      intro i hi
      have hi':i ∈ s:=hi
      simp [Function.updateFinset,hi']
    rw [heq,Real.norm_eq_abs]
    exact Finset.single_le_sum
      (fun eta _heta => abs_nonneg
        (F (Function.updateFinset base s eta)))
      (Finset.mem_univ (s.restrict omega))
  apply Integrable.of_bound
    ((hF.mono (piFinset.le s)).aestronglyMeasurable) C
  exact ae_of_all μ hbound
end Problem520
end Erdos
end
section -- Erdos.Problem520.SmoothMartingale
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory
namespace Erdos
namespace Problem520
public def εProcess (p:ℕ) (omega:Omega):ℝ:=ε omega p
theorem stronglyMeasurable_εProcess (p:ℕ) :
    StronglyMeasurable (εProcess p) :=
  (measurable_ε p).stronglyMeasurable
public noncomputable def εFiltration :
    Filtration ℕ (inferInstance:MeasurableSpace Omega) :=
  Filtration.natural εProcess stronglyMeasurable_εProcess
theorem stronglyAdapted_εProcess :
    StronglyAdapted εFiltration εProcess :=
  Filtration.stronglyAdapted_natural stronglyMeasurable_εProcess
theorem stronglyMeasurable_ε_filtration {q p:ℕ} (hqp:q <= p) :
    StronglyMeasurable[εFiltration p] (fun omega:Omega => ε omega q):=by
  exact (stronglyAdapted_εProcess q).mono (εFiltration.mono hqp)
theorem stronglyMeasurable_freshCharacter_filtration {S:Finset ℕ} {p:ℕ}
    (hS:∀ q ∈ S,q ≤ p) :
    StronglyMeasurable[εFiltration p]
      (fun omega:Omega => freshCharacter omega S):=by
  classical
  unfold freshCharacter
  exact Finset.stronglyMeasurable_fun_prod S fun q hq =>
    stronglyMeasurable_ε_filtration (hS q hq)
@[simp] theorem abs_freshCharacter (omega:Omega) (S:Finset ℕ) :
    |freshCharacter omega S|=1:=by
  rw [freshCharacter,Finset.abs_prod]
  simp
theorem stronglyMeasurable_Ψ_filtration (z p:ℕ) :
    StronglyMeasurable[εFiltration p] (fun omega:Omega => Ψ omega z p):=by
  classical
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets]
  apply Finset.stronglyMeasurable_fun_sum
  intro S hS
  apply stronglyMeasurable_freshCharacter_filtration
  intro q hq
  have hsub:=(mem_squarefreeSmoothSets.mp hS).1 hq
  exact Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hsub).1
theorem norm_Ψ_le_card (omega:Omega) (z p:ℕ) :
    ‖Ψ omega z p‖ <= (squarefreeSmoothSets z p).card:=by
  rw [Ψ_eq_sum_squarefreeSmoothSets]
  calc
    ‖∑ S ∈ squarefreeSmoothSets z p,freshCharacter omega S‖ ≤
        ∑ S ∈ squarefreeSmoothSets z p,‖freshCharacter omega S‖ :=
      norm_sum_le _ _
    _=(squarefreeSmoothSets z p).card:=by
      simp [Real.norm_eq_abs]
end Problem520
end Erdos
end
section -- Erdos.Problem520.RealSmooth
open MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def ΨReal (omega:Omega) (z:ℝ) (y:ℕ):ℝ :=
  Ψ omega ⌊z⌋₊ y
theorem measurable_ΨReal_cutoff (omega:Omega) (y:ℕ) :
    Measurable fun z:ℝ => ΨReal omega z y:=by
  unfold ΨReal
  exact (measurable_of_countable fun n:ℕ => Ψ omega n y).comp
    Nat.measurable_floor
set_option maxHeartbeats 4000000 in
theorem measurable_ΨReal_joint (y:ℕ) :
    Measurable fun x:ℝ × Omega => ΨReal x.2 x.1 y:=by
  have hNat:Measurable fun x:ℕ × Omega => Ψ x.2 x.1 y:=by
    apply measurable_from_prod_countable_right
    intro n
    exact ((stronglyMeasurable_Ψ_filtration n y).mono
      (εFiltration.le y)).measurable
  exact hNat.comp
    ((Nat.measurable_floor.comp measurable_fst).prodMk measurable_snd)
end Problem520
end Erdos
end
section -- Erdos.Problem520.ThinEuler
open Finset
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def freshReciprocalSum (a b:ℕ):ℝ :=
  ∑ p ∈ freshPrimes a b,(p:ℝ)⁻¹
end Problem520
end Erdos
end
section -- Erdos.Problem520.Equation16Helpers
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
private theorem smoothSum_zero_cutoff (omega:Omega) (y:ℕ) :
    Ψ omega 0 y=0:=by
  have hempty:Nat.smoothNumbersUpTo 0 (y+1)=∅:=by
    ext n
    simp only [Nat.mem_smoothNumbersUpTo,Finset.notMem_empty,iff_false]
    rintro ⟨hn,hsmooth⟩
    have hn0:n=0:=Nat.eq_zero_of_le_zero hn
    subst n
    exact (Nat.ne_zero_of_mem_smoothNumbers hsmooth) rfl
  unfold Ψ
  rw [hempty]
  simp
theorem abs_ΨReal_le_powerset_card (old:Omega) (z:ℝ) (a:ℕ) :
    |ΨReal old z a| <= (((a+1).primesBelow.powerset.card:ℕ):ℝ):=by
  have hcard:(squarefreeSmoothSets ⌊z⌋₊ a).card <=
      ((a+1).primesBelow.powerset).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc
    |ΨReal old z a|=‖Ψ old ⌊z⌋₊ a‖:=by
      rw [ΨReal,Real.norm_eq_abs]
    _ <= (squarefreeSmoothSets ⌊z⌋₊ a).card :=
      norm_Ψ_le_card old ⌊z⌋₊ a
    _ <= (((a+1).primesBelow.powerset.card:ℕ):ℝ):=by
      exact_mod_cast hcard
theorem integrableOn_ΨReal_sq_div_sq (old:Omega) (a:ℕ) :
    IntegrableOn (fun z:ℝ ↦ |ΨReal old z a| ^ 2 / z ^ 2)
      (Ioi (0:ℝ)):=by
  let F:ℝ -> ℝ:=fun z ↦ |ΨReal old z a| ^ 2 / z ^ 2
  let C:ℝ:=(((a+1).primesBelow.powerset.card:ℕ):ℝ)
  have hnear:IntegrableOn F (Ioc (0:ℝ) 1):=by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo' (μ:=volume) (by simp)]
    have hzero:EqOn F 0 (Ioo (0:ℝ) 1):=by
      intro z hz
      have hfloor:⌊z⌋₊=0:=Nat.floor_eq_zero.mpr hz.2
      change F z=0
      simp [F,ΨReal,hfloor,smoothSum_zero_cutoff]
    exact (integrableOn_zero (μ:=volume) (s:=Ioo (0:ℝ) 1)).congr_fun
      hzero.symm measurableSet_Ioo
  have hfarMajor:IntegrableOn
      (fun z:ℝ ↦ C ^ 2*z ^ (-2:ℝ)) (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have hFmeas:AEStronglyMeasurable F
      (volume.restrict (Ioi (1:ℝ))):=by
    apply Measurable.aestronglyMeasurable
    exact (((measurable_ΨReal_cutoff old a).abs.pow_const 2).div
      (measurable_id.pow_const 2)).stronglyMeasurable.measurable
  have hfar:IntegrableOn F (Ioi (1:ℝ)):=by
    refine Integrable.mono' hfarMajor hFmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hzmem
    have hPsi:|ΨReal old z a| <= C:=by
      simpa only [C] using! abs_ΨReal_le_powerset_card old z a
    have hC:0 <= C:=by positivity
    have hz:0 < z:=zero_lt_one.trans hzmem
    rw [Real.norm_eq_abs,abs_of_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      F z <= C ^ 2 / z ^ 2:=by
        unfold F
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hPsi 2) (sq_nonneg z)
      _=C ^ 2*z ^ (-2:ℝ):=by
        rw [show (-2:ℝ)=-(2:ℝ) by norm_num,
          Real.rpow_neg hz.le,Real.rpow_two]
        ring
  rw [<- Ioc_union_Ioi_eq_Ioi (show (0:ℝ) <= 1 by norm_num)]
  exact hnear.union hfar
end Problem520
end Erdos
end
section -- Erdos.Problem520.NormalizedEnergy
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def smoothEnergy (omega:Omega) (y:ℕ):ℝ :=
  ∫ z in Ioi (0:ℝ),|ΨReal omega z y| ^ 2 / z ^ 2
theorem integrableOn_smoothEnergy_integrand (omega:Omega) (y:ℕ) :
    IntegrableOn (fun z:ℝ ↦ |ΨReal omega z y| ^ 2 / z ^ 2)
      (Ioi (0:ℝ)) :=
  integrableOn_ΨReal_sq_div_sq omega y
theorem smoothEnergy_nonneg (omega:Omega) (y:ℕ) :
    0 <= smoothEnergy omega y:=by
  unfold smoothEnergy
  exact integral_nonneg fun z ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
theorem smoothEnergy_eq_of_eq_on_primesBelow
    {omega omega':Omega} {y:ℕ}
    (h:∀ p ∈ (y+1).primesBelow,omega p=omega' p) :
    smoothEnergy omega y=smoothEnergy omega' y:=by
  have hΨ (n:ℕ):Ψ omega n y=Ψ omega' n y:=by
    rw [Ψ_eq_sum_squarefreeSmoothSets,Ψ_eq_sum_squarefreeSmoothSets]
    apply Finset.sum_congr rfl
    intro S hS
    unfold freshCharacter
    apply Finset.prod_congr rfl
    intro p hp
    have hpold:p ∈ (y+1).primesBelow :=
      (mem_squarefreeSmoothSets.mp hS).1 hp
    unfold ε
    rw [h p hpold]
  unfold smoothEnergy
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _hz
  change |Ψ omega ⌊z⌋₊ y| ^ 2 / z ^ 2 =
    |Ψ omega' ⌊z⌋₊ y| ^ 2 / z ^ 2
  rw [hΨ]
theorem stronglyMeasurable_smoothEnergy (y:ℕ) :
    StronglyMeasurable[Filtration.piFinset ((y+1).primesBelow)]
      (fun omega:Omega ↦ smoothEnergy omega y):=by
  classical
  let s:Finset ℕ:=(y+1).primesBelow
  let base:Omega:=fun _ ↦ false
  let G:(s -> Bool) -> ℝ:=fun eta ↦
    smoothEnergy (Function.updateFinset base s eta) y
  have hG:StronglyMeasurable G :=
    (measurable_of_finite G).stronglyMeasurable
  have hcomp:StronglyMeasurable[Filtration.piFinset s]
      (fun omega:Omega ↦ G (s.restrict omega)) :=
    hG.comp_measurable (measurable_restrict_piFinset s)
  have heq:(fun omega:Omega ↦ smoothEnergy omega y) =
      fun omega:Omega ↦ G (s.restrict omega):=by
    funext omega
    change smoothEnergy omega y =
      smoothEnergy (Function.updateFinset base s (s.restrict omega)) y
    apply smoothEnergy_eq_of_eq_on_primesBelow
    intro p hp
    change p ∈ s at hp
    simp [Function.updateFinset,hp]
  change StronglyMeasurable[Filtration.piFinset s]
    (fun omega:Omega ↦ smoothEnergy omega y)
  rw [heq]
  exact hcomp
theorem integrable_smoothEnergy (y:ℕ) :
    Integrable (fun omega:Omega ↦ smoothEnergy omega y) μ :=
  integrable_of_stronglyMeasurable_piFinset
    (stronglyMeasurable_smoothEnergy y)
public noncomputable def caichNormalizedEnergy
    (ell K y₀ y:ℕ) (omega:Omega):ℝ :=
  (2*Real.pi) *
    Real.exp
      (-Real.log (Real.log (y:ℝ) / Real.log (y₀:ℝ)) /
        ((ell:ℝ) ^ K)) *
    (smoothEnergy omega y / Real.log (y:ℝ))
theorem caichNormalizedEnergy_nonneg
    {ell K y₀ y:ℕ} (hy:1 < y) (omega:Omega) :
    0 <= caichNormalizedEnergy ell K y₀ y omega:=by
  unfold caichNormalizedEnergy
  have hlogy:0 < Real.log (y:ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  exact mul_nonneg
    (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (div_nonneg (smoothEnergy_nonneg omega y) hlogy.le)
end Problem520
end Erdos
end
section -- Erdos.Problem520.ExactEnergyMartingale
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
public noncomputable def primeEnergyNormalizer (y:ℕ):ℝ :=
  ∏ p ∈ (y+1).primesBelow,(1+(p:ℝ)⁻¹)
public noncomputable def freshPrimeEnergyNormalizer (a b:ℕ):ℝ :=
  ∏ p ∈ freshPrimes a b,(1+(p:ℝ)⁻¹)
theorem primeEnergyNormalizer_pos (y:ℕ) :
    0 < primeEnergyNormalizer y:=by
  unfold primeEnergyNormalizer
  exact Finset.prod_pos fun p hp => by positivity
theorem freshPrimeEnergyNormalizer_pos (a b:ℕ) :
    0 < freshPrimeEnergyNormalizer a b:=by
  unfold freshPrimeEnergyNormalizer
  exact Finset.prod_pos fun p hp => by positivity
theorem primeEnergyNormalizer_factor {a b:ℕ} (hab:a <= b) :
    primeEnergyNormalizer b =
      primeEnergyNormalizer a*freshPrimeEnergyNormalizer a b:=by
  unfold primeEnergyNormalizer freshPrimeEnergyNormalizer
  rw [primesBelow_succ_eq_union_freshPrimes hab]
  exact Finset.prod_union (primesBelow_succ_disjoint_freshPrimes a b)
end Problem520
end Erdos
end
section -- Erdos.Problem520.OrthogonalMaximal
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal symmDiff
namespace Erdos
namespace Problem520
theorem measurable_f (n:ℕ):Measurable fun omega:Omega => f omega n:=by
  by_cases hn:Squarefree n
  . simp only [f,if_pos hn]
    exact Finset.measurable_fun_prod n.primeFactors fun p _ => measurable_ε p
  . simp [f,hn]
theorem integral_freshCharacter_of_nonempty (S:Finset ℕ)
    (hS:S.Nonempty) :
    ∫ omega,freshCharacter omega S ∂μ=0:=by
  let X:S -> Omega -> ℝ:=fun p omega => ε omega p.1
  have hX:iIndepFun X μ:=by
    exact iIndepFun.precomp Subtype.val_injective iIndepFun_ε
  have hprod:=hX.integral_fun_prod_eq_prod_integral
    (fun p => (measurable_ε p.1).aestronglyMeasurable)
  have hzero:∏ p:S,∫ omega,X p omega ∂μ=0:=by
    apply Finset.prod_eq_zero (i:=⟨hS.choose,hS.choose_spec⟩)
    . exact Finset.mem_univ _
    . exact integral_ε hS.choose
  calc
    (∫ omega,freshCharacter omega S ∂μ) =
        ∫ omega,∏ p:S,ε omega p.1 ∂μ:=by
      congr 1
      funext omega
      exact (Finset.prod_coe_sort S (fun p => ε omega p)).symm
    _=∏ p:S,∫ omega,X p omega ∂μ:=hprod
    _=0:=hzero
theorem freshCharacter_mul (omega:Omega) (S T:Finset ℕ) :
    freshCharacter omega S*freshCharacter omega T =
      freshCharacter omega (S ∆ T):=by
  classical
  have hS:S=(S \ T) ∪ (S ∩ T):=by
    ext p
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hT:T=(T \ S) ∪ (S ∩ T):=by
    ext p
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hdS:Disjoint (S \ T) (S ∩ T):=by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2
  have hdT:Disjoint (T \ S) (S ∩ T):=by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).1
  have hdST:Disjoint (S \ T) (T \ S):=by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have hsymm:S ∆ T=(S \ T) ∪ (T \ S):=rfl
  have hcommon:freshCharacter omega (S ∩ T) ^ 2=1:=by
    unfold freshCharacter
    rw [<- Finset.prod_pow]
    simp
  have hcharS:freshCharacter omega S =
      freshCharacter omega (S \ T)*freshCharacter omega (S ∩ T):=by
    calc
      freshCharacter omega S =
          freshCharacter omega ((S \ T) ∪ (S ∩ T)) :=
        congrArg (freshCharacter omega) hS
      _=freshCharacter omega (S \ T) *
          freshCharacter omega (S ∩ T):=by
        unfold freshCharacter
        rw [Finset.prod_union hdS]
  have hcharT:freshCharacter omega T =
      freshCharacter omega (T \ S)*freshCharacter omega (S ∩ T):=by
    calc
      freshCharacter omega T =
          freshCharacter omega ((T \ S) ∪ (S ∩ T)) :=
        congrArg (freshCharacter omega) hT
      _=freshCharacter omega (T \ S) *
          freshCharacter omega (S ∩ T):=by
        unfold freshCharacter
        rw [Finset.prod_union hdT]
  have hcharSymm:freshCharacter omega (S ∆ T) =
      freshCharacter omega (S \ T)*freshCharacter omega (T \ S):=by
    calc
      freshCharacter omega (S ∆ T) =
          freshCharacter omega ((S \ T) ∪ (T \ S)) :=
        congrArg (freshCharacter omega) hsymm
      _=freshCharacter omega (S \ T) *
          freshCharacter omega (T \ S):=by
        unfold freshCharacter
        rw [Finset.prod_union hdST]
  rw [hcharS,hcharT,hcharSymm]
  calc
    freshCharacter omega (S \ T)*freshCharacter omega (S ∩ T) *
        (freshCharacter omega (T \ S)*freshCharacter omega (S ∩ T)) =
      freshCharacter omega (S \ T)*freshCharacter omega (T \ S) *
        freshCharacter omega (S ∩ T) ^ 2:=by ring
    _=freshCharacter omega (S \ T)*freshCharacter omega (T \ S):=by
      rw [hcommon]
      ring
theorem integral_f_mul_f (m n:ℕ) :
    ∫ omega,f omega m*f omega n ∂μ =
      if Squarefree m /\ Squarefree n /\ m=n then 1 else 0:=by
  by_cases hm:Squarefree m
  . by_cases hn:Squarefree n
    . simp only [f,if_pos hm,if_pos hn]
      change (∫ omega,
        freshCharacter omega m.primeFactors *
          freshCharacter omega n.primeFactors ∂μ)=_
      simp_rw [freshCharacter_mul]
      by_cases hmn:m=n
      . subst n
        simp [hm,freshCharacter]
      . have hpf:m.primeFactors ≠ n.primeFactors:=by
          intro h
          have hprod:(∏ p ∈ m.primeFactors,p) =
              ∏ p ∈ n.primeFactors,p :=
            congrArg (fun S:Finset ℕ => ∏ p ∈ S,p) h
          exact hmn ((Nat.prod_primeFactors_of_squarefree hm).symm.trans
            (hprod.trans (Nat.prod_primeFactors_of_squarefree hn)))
        rw [if_neg (by tauto)]
        exact integral_freshCharacter_of_nonempty _
          (Finset.symmDiff_nonempty.mpr hpf)
    . rw [if_neg (by tauto)]
      simp_rw [f_eq_zero_of_not_squarefree _ hn]
      simp
  . rw [if_neg (by tauto)]
    simp_rw [f_eq_zero_of_not_squarefree _ hm]
    simp
theorem integrable_f_mul_f (m n:ℕ) :
    Integrable (fun omega:Omega => f omega m*f omega n) μ:=by
  apply Integrable.of_bound
    ((measurable_f m).mul (measurable_f n)).aestronglyMeasurable 1
  filter_upwards [] with omega
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  have hm:|f omega m| <= 1:=by
    by_cases h:Squarefree m
    . rw [f_eq_prod_primeFactors_of_squarefree omega h,abs_prod]
      simp
    . simp [f,h]
  have hn:|f omega n| <= 1:=by
    by_cases h:Squarefree n
    . rw [f_eq_prod_primeFactors_of_squarefree omega h,abs_prod]
      simp
    . simp [f,h]
  nlinarith [abs_nonneg (f omega m),abs_nonneg (f omega n)]
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperEulerProduct
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def harperEulerFactor
    (omega:Omega) (p:ℕ) (t:ℝ):ℝ :=
  (1+ε omega p*Real.cos (t*Real.log (p:ℝ)) /
      Real.sqrt (p:ℝ)) ^ 2 +
    (ε omega p*Real.sin (t*Real.log (p:ℝ)) /
      Real.sqrt (p:ℝ)) ^ 2
theorem harperEulerFactor_nonneg (omega:Omega) (p:ℕ) (t:ℝ) :
    0 <= harperEulerFactor omega p t:=by
  unfold harperEulerFactor
  positivity
theorem harperEulerFactor_eq
    (omega:Omega) {p:ℕ} (hp:0 < p) (t:ℝ) :
    harperEulerFactor omega p t =
      1+(p:ℝ)⁻¹ +
        2*ε omega p*Real.cos (t*Real.log (p:ℝ)) /
          Real.sqrt (p:ℝ):=by
  have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp
  have hsqrt:Real.sqrt (p:ℝ) ≠ 0:=(Real.sqrt_pos.2 hpR).ne'
  have hsqrtSq:Real.sqrt (p:ℝ) ^ 2=(p:ℝ) :=
    Real.sq_sqrt hpR.le
  have htrig :
      Real.sin (t*Real.log (p:ℝ)) ^ 2 +
        Real.cos (t*Real.log (p:ℝ)) ^ 2=1 :=
    Real.sin_sq_add_cos_sq _
  have heps:ε omega p ^ 2=1:=ε_sq omega p
  have hinv:(p:ℝ)⁻¹=(Real.sqrt (p:ℝ))⁻¹ ^ 2:=by
    calc
      (p:ℝ)⁻¹=(Real.sqrt (p:ℝ) ^ 2)⁻¹ :=
        congrArg (fun x:ℝ ↦ x⁻¹) hsqrtSq.symm
      _=(Real.sqrt (p:ℝ))⁻¹ ^ 2:=by rw [inv_pow]
  unfold harperEulerFactor
  rw [hinv]
  field_simp [hsqrt]
  nlinarith [hsqrtSq]
theorem stronglyMeasurable_harperEulerFactor (p:ℕ) (t:ℝ) :
    StronglyMeasurable (fun omega:Omega ↦ harperEulerFactor omega p t):=by
  unfold harperEulerFactor
  have heps:StronglyMeasurable (fun omega:Omega ↦ ε omega p) :=
    (measurable_ε p).stronglyMeasurable
  have hreal:StronglyMeasurable (fun omega:Omega ↦
      ε omega p*Real.cos (t*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ)):=by
    simpa only [div_eq_mul_inv,mul_assoc] using!
      heps.mul_const
        (Real.cos (t*Real.log (p:ℝ))*(Real.sqrt (p:ℝ))⁻¹)
  have himag:StronglyMeasurable (fun omega:Omega ↦
      ε omega p*Real.sin (t*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ)):=by
    simpa only [div_eq_mul_inv,mul_assoc] using!
      heps.mul_const
        (Real.sin (t*Real.log (p:ℝ))*(Real.sqrt (p:ℝ))⁻¹)
  exact ((stronglyMeasurable_const.add hreal).pow 2).add (himag.pow 2)
theorem integral_harperEulerFactor
    {p:ℕ} (hp:0 < p) (t:ℝ) :
    (∫ omega,harperEulerFactor omega p t ∂μ)=1+(p:ℝ)⁻¹:=by
  have heq:(fun omega:Omega ↦ harperEulerFactor omega p t) =
      fun omega ↦
        (1+(p:ℝ)⁻¹) +
          (2*Real.cos (t*Real.log (p:ℝ)) /
            Real.sqrt (p:ℝ))*ε omega p:=by
    funext omega
    rw [harperEulerFactor_eq omega hp]
    ring
  have hc:Integrable (fun _:Omega ↦ 1+(p:ℝ)⁻¹) μ :=
    integrable_const _
  have hepsInt:Integrable (fun omega:Omega ↦
      (2*Real.cos (t*Real.log (p:ℝ)) / Real.sqrt (p:ℝ)) *
        ε omega p) μ :=
    (integrable_ε p).const_mul _
  rw [heq,integral_add hc hepsInt,integral_const,integral_const_mul,
    integral_ε]
  simp
public noncomputable def harperEulerDensity
    (y:ℕ) (omega:Omega) (t:ℝ):ℝ :=
  ∏ p ∈ (y+1).primesBelow,harperEulerFactor omega p t
theorem harperEulerDensity_nonneg (y:ℕ) (omega:Omega) (t:ℝ) :
    0 <= harperEulerDensity y omega t:=by
  unfold harperEulerDensity
  exact Finset.prod_nonneg fun p hp ↦ harperEulerFactor_nonneg omega p t
theorem stronglyMeasurable_harperEulerDensity (y:ℕ) (t:ℝ) :
    StronglyMeasurable (fun omega:Omega ↦ harperEulerDensity y omega t):=by
  unfold harperEulerDensity
  exact Finset.stronglyMeasurable_fun_prod _ fun p _ ↦
    stronglyMeasurable_harperEulerFactor p t
theorem harperEulerDensity_eq_of_eq_on_primesBelow
    {y:ℕ} {omega omega':Omega}
    (h:∀ p ∈ (y+1).primesBelow,omega p=omega' p) (t:ℝ) :
    harperEulerDensity y omega t=harperEulerDensity y omega' t:=by
  unfold harperEulerDensity
  apply Finset.prod_congr rfl
  intro p hp
  unfold harperEulerFactor ε
  rw [h p hp]
theorem stronglyMeasurable_harperEulerDensity_piFinset (y:ℕ) (t:ℝ) :
    StronglyMeasurable[Filtration.piFinset ((y+1).primesBelow)]
      (fun omega:Omega ↦ harperEulerDensity y omega t):=by
  classical
  let s:Finset ℕ:=(y+1).primesBelow
  let base:Omega:=fun _ ↦ false
  let G:(s -> Bool) -> ℝ:=fun eta ↦
    harperEulerDensity y (Function.updateFinset base s eta) t
  have hG:StronglyMeasurable G :=
    (measurable_of_finite G).stronglyMeasurable
  have hcomp:StronglyMeasurable[Filtration.piFinset s]
      (fun omega:Omega ↦ G (s.restrict omega)) :=
    hG.comp_measurable (measurable_restrict_piFinset s)
  have heq:(fun omega:Omega ↦ harperEulerDensity y omega t) =
      fun omega:Omega ↦ G (s.restrict omega):=by
    funext omega
    apply harperEulerDensity_eq_of_eq_on_primesBelow
    intro p hp
    change p ∈ s at hp
    simp [Function.updateFinset,hp]
  change StronglyMeasurable[Filtration.piFinset s]
    (fun omega:Omega ↦ harperEulerDensity y omega t)
  rw [heq]
  exact hcomp
theorem integrable_harperEulerDensity (y:ℕ) (t:ℝ) :
    Integrable (fun omega:Omega ↦ harperEulerDensity y omega t) μ :=
  integrable_of_stronglyMeasurable_piFinset
    (stronglyMeasurable_harperEulerDensity_piFinset y t)
theorem integral_harperEulerDensity (y:ℕ) (t:ℝ) :
    (∫ omega,harperEulerDensity y omega t ∂μ) =
      primeEnergyNormalizer y:=by
  let P:Finset ℕ:=(y+1).primesBelow
  let X:P -> Omega -> ℝ:=fun p omega ↦
    harperEulerFactor omega p.1 t
  have hbase:iIndepFun
      (fun p:P ↦ fun omega:Omega ↦ ε omega p.1) μ:=by
    exact iIndepFun.precomp (g:=fun p:P ↦ p.1)
      Subtype.val_injective iIndepFun_ε
  have hX:iIndepFun X μ:=by
    have hcomp:=hbase.comp
      (fun p (x:ℝ) ↦
        (1+x*Real.cos (t*Real.log (p.1:ℝ)) /
            Real.sqrt (p.1:ℝ)) ^ 2 +
          (x*Real.sin (t*Real.log (p.1:ℝ)) /
            Real.sqrt (p.1:ℝ)) ^ 2)
      (fun _ ↦ by fun_prop)
    simpa only [X,harperEulerFactor,Function.comp_apply] using! hcomp
  have hprod:=hX.integral_fun_prod_eq_prod_integral
    (fun p ↦ (stronglyMeasurable_harperEulerFactor p.1 t).aestronglyMeasurable)
  unfold harperEulerDensity primeEnergyNormalizer
  calc
    (∫ omega,∏ p ∈ P,harperEulerFactor omega p t ∂μ) =
        ∫ omega,∏ p:P,X p omega ∂μ:=by
      congr 1
      funext omega
      exact (Finset.prod_coe_sort P (fun p ↦ harperEulerFactor omega p t)).symm
    _=∏ p:P,∫ omega,X p omega ∂μ:=hprod
    _=∏ p:P,(1+(p.1:ℝ)⁻¹):=by
      apply Finset.prod_congr rfl
      intro p _hp
      exact integral_harperEulerFactor
        (Nat.Prime.pos (Nat.prime_of_mem_primesBelow p.property)) t
    _=∏ p ∈ P,(1+(p:ℝ)⁻¹) :=
      Finset.prod_coe_sort P (fun p ↦ 1+(p:ℝ)⁻¹)
public noncomputable def normalizedHarperEulerDensity
    (y:ℕ) (omega:Omega) (t:ℝ):ℝ :=
  harperEulerDensity y omega t / primeEnergyNormalizer y
theorem normalizedHarperEulerDensity_nonneg
    (y:ℕ) (omega:Omega) (t:ℝ) :
    0 <= normalizedHarperEulerDensity y omega t:=by
  exact div_nonneg (harperEulerDensity_nonneg y omega t)
    (primeEnergyNormalizer_pos y).le
theorem integrable_normalizedHarperEulerDensity (y:ℕ) (t:ℝ) :
    Integrable
      (fun omega:Omega ↦ normalizedHarperEulerDensity y omega t) μ:=by
  unfold normalizedHarperEulerDensity
  exact (integrable_harperEulerDensity y t).div_const _
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperLogTaylor
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
namespace Erdos
namespace Problem520
public noncomputable def harperComplexPrimeTerm
    (omega:Omega) (p:ℕ) (t:ℝ):ℂ :=
  ((ε omega p / Real.sqrt (p:ℝ):ℝ):ℂ) *
    Complex.exp
      ((-(t*Real.log (p:ℝ)):ℝ)*Complex.I)
theorem norm_harperComplexPhase (u:ℝ) :
    ‖Complex.exp ((-u:ℝ)*Complex.I)‖=1:=by
  exact Complex.norm_exp_ofReal_mul_I (-u)
theorem norm_harperComplexPrimeTerm
    (omega:Omega) {p:ℕ} (hp:0 < p) (t:ℝ) :
    ‖harperComplexPrimeTerm omega p t‖=(Real.sqrt (p:ℝ))⁻¹:=by
  have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp
  rw [harperComplexPrimeTerm,norm_mul,norm_harperComplexPhase]
  simp only [mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_div,abs_ε,abs_of_pos (Real.sqrt_pos.2 hpR)]
  simp
@[simp] theorem harperComplexPrimeTerm_re
    (omega:Omega) (p:ℕ) (t:ℝ) :
    (harperComplexPrimeTerm omega p t).re =
      ε omega p*Real.cos (t*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ):=by
  rw [harperComplexPrimeTerm,Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg,Real.sin_neg,Complex.mul_re,
    Complex.ofReal_re,Complex.add_re,Complex.ofReal_im,
    Complex.I_re,mul_zero,Complex.I_im,mul_one]
  ring
@[simp] theorem harperComplexPrimeTerm_im
    (omega:Omega) (p:ℕ) (t:ℝ) :
    (harperComplexPrimeTerm omega p t).im =
      -(ε omega p*Real.sin (t*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ)):=by
  rw [harperComplexPrimeTerm,Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg,Real.sin_neg,Complex.mul_im,
    Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,
    Complex.I_re,mul_zero,Complex.I_im,mul_one,add_zero]
  ring
theorem harperEulerFactor_eq_normSq_complex
    (omega:Omega) (p:ℕ) (t:ℝ) :
    harperEulerFactor omega p t =
      ‖1+harperComplexPrimeTerm omega p t‖ ^ 2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.one_re,
    harperComplexPrimeTerm_re,Complex.add_im,Complex.one_im,
    harperComplexPrimeTerm_im]
  unfold harperEulerFactor
  ring
theorem harperEulerFactor_pos
    (omega:Omega) {p:ℕ} (hp:p.Prime) (t:ℝ) :
    0 < harperEulerFactor omega p t:=by
  have hpR:(1:ℝ) < (p:ℝ):=by exact_mod_cast hp.one_lt
  have hsqrtOne:(1:ℝ) < Real.sqrt (p:ℝ):=by
    rw [Real.lt_sqrt (by norm_num)]
    simpa using! hpR
  have htermLt:‖harperComplexPrimeTerm omega p t‖ < 1:=by
    rw [norm_harperComplexPrimeTerm omega hp.pos t]
    exact (inv_lt_one₀ (Real.sqrt_pos.2 (by positivity))).2 hsqrtOne
  have hne:1+harperComplexPrimeTerm omega p t ≠ 0:=by
    intro hzero
    have hneg:harperComplexPrimeTerm omega p t=-1:=by
      exact eq_neg_of_add_eq_zero_right hzero
    have hone:‖harperComplexPrimeTerm omega p t‖=1:=by
      rw [hneg]
      norm_num
    linarith
  rw [harperEulerFactor_eq_normSq_complex]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)
theorem norm_harperComplexPrimeTerm_le_half
    (omega:Omega) {p:ℕ} (hp:4 <= p) (t:ℝ) :
    ‖harperComplexPrimeTerm omega p t‖ <= 1 / 2:=by
  rw [norm_harperComplexPrimeTerm omega (by omega) t]
  have hpR:(4:ℝ) <= (p:ℝ):=by exact_mod_cast hp
  have hsqrt:(2:ℝ) <= Real.sqrt (p:ℝ):=by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hp
  simpa [one_div] using! inv_anti₀ (by norm_num:(0:ℝ) < 2) hsqrt
public noncomputable def harperLogQuadratic (z:ℂ):ℂ:=z - z ^ 2 / 2
theorem harperLogQuadratic_primeTerm_re
    (omega:Omega) {p:ℕ} (hp:0 < p) (t:ℝ) :
    (harperLogQuadratic (harperComplexPrimeTerm omega p t)).re =
      ε omega p*Real.cos (t*Real.log (p:ℝ)) /
          Real.sqrt (p:ℝ) -
        Real.cos (2*(t*Real.log (p:ℝ))) / (2*(p:ℝ)):=by
  let θ:ℝ:=t*Real.log (p:ℝ)
  let a:ℝ:=ε omega p / Real.sqrt (p:ℝ)
  have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp
  have hsqrtSq:Real.sqrt (p:ℝ) ^ 2=(p:ℝ) :=
    Real.sq_sqrt hpR.le
  have haSq:a ^ 2=(p:ℝ)⁻¹:=by
    dsimp [a]
    rw [div_pow,ε_sq,hsqrtSq]
    simp [one_div]
  unfold harperLogQuadratic
  rw [pow_two]
  simp only [Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.mul_im,
    harperComplexPrimeTerm_re,harperComplexPrimeTerm_im]
  norm_num [Complex.normSq]
  have hre:ε omega p*Real.cos (t*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ)=a*Real.cos θ:=by
    dsimp [a,θ]
    ring
  have him:ε omega p*Real.sin (t*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ)=a*Real.sin θ:=by
    dsimp [a,θ]
    ring
  rw [hre,him]
  change ((a*Real.cos θ)*(a*Real.cos θ) -
        (a*Real.sin θ)*(a*Real.sin θ))*2 / 4 =
      Real.cos (2*θ) / (2*(p:ℝ))
  rw [show Real.cos (2*θ) =
      Real.cos θ ^ 2 - Real.sin θ ^ 2 by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ] ]
  rw [show a*Real.cos θ*(a*Real.cos θ) -
        a*Real.sin θ*(a*Real.sin θ) =
      a ^ 2*(Real.cos θ ^ 2 - Real.sin θ ^ 2) by ring,haSq]
  dsimp [a,θ]
  field_simp
  ring
public noncomputable def harperLogPrimeIncrement
    (omega:Omega) (p:ℕ) (t:ℝ):ℝ :=
  (Complex.log (1+harperComplexPrimeTerm omega p t)).re
theorem harperLogPrimeIncrement_eq_half_log_factor
    (omega:Omega) (p:ℕ) (t:ℝ) :
    harperLogPrimeIncrement omega p t =
      (1 / 2:ℝ)*Real.log (harperEulerFactor omega p t):=by
  rw [harperLogPrimeIncrement,Complex.log_re,
    harperEulerFactor_eq_normSq_complex,Real.log_pow]
  ring
theorem harperEulerDensity_pos
    (y:ℕ) (omega:Omega) (t:ℝ) :
    0 < harperEulerDensity y omega t:=by
  unfold harperEulerDensity
  exact Finset.prod_pos fun p hp ↦
    harperEulerFactor_pos omega
      (Nat.prime_of_mem_primesBelow hp) t
theorem norm_log_one_add_harperPrimeTerm_sub_quadratic_le
    (omega:Omega) {p:ℕ} (hp:4 <= p) (t:ℝ) :
    ‖Complex.log (1+harperComplexPrimeTerm omega p t) -
        harperLogQuadratic (harperComplexPrimeTerm omega p t)‖ <=
      (2 / 3:ℝ)*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
  let z:=harperComplexPrimeTerm omega p t
  have hzhalf:‖z‖ <= 1 / 2 :=
    norm_harperComplexPrimeTerm_le_half omega hp t
  have hzlt:‖z‖ < 1:=hzhalf.trans_lt (by norm_num)
  have h:=Complex.norm_log_sub_logTaylor_le 2 hzlt
  have hpoly:Complex.log (1+z) - Complex.logTaylor 3 z =
      Complex.log (1+z) - harperLogQuadratic z:=by
    congr 1
    simp [Complex.logTaylor_succ,Complex.logTaylor_zero,
      harperLogQuadratic]
    ring
  rw [hpoly] at h
  norm_num at h
  have hinv:(1 - ‖z‖)⁻¹ <= (2:ℝ):=by
    apply (inv_le_comm₀ (by linarith [norm_nonneg z]) (by norm_num)).2
    linarith
  have hnorm:=norm_harperComplexPrimeTerm omega (by omega:0 < p) t
  calc
    ‖Complex.log (1+z) - harperLogQuadratic z‖ <=
        ‖z‖ ^ 3*(1 - ‖z‖)⁻¹ / 3:=h
    _ <= ‖z‖ ^ 3*2 / 3:=by
      gcongr
    _=(2 / 3:ℝ)*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
      rw [hnorm]
      ring
theorem abs_harperLogPrimeIncrement_sub_main_le
    (omega:Omega) {p:ℕ} (hp:4 <= p) (t:ℝ) :
    |harperLogPrimeIncrement omega p t -
        (ε omega p*Real.cos (t*Real.log (p:ℝ)) /
            Real.sqrt (p:ℝ) -
          Real.cos (2*(t*Real.log (p:ℝ))) / (2*(p:ℝ)))| <=
      (2 / 3:ℝ)*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
  let z:=harperComplexPrimeTerm omega p t
  let A:=Complex.log (1+z) - harperLogQuadratic z
  calc
    |harperLogPrimeIncrement omega p t -
        (ε omega p*Real.cos (t*Real.log (p:ℝ)) /
            Real.sqrt (p:ℝ) -
          Real.cos (2*(t*Real.log (p:ℝ))) / (2*(p:ℝ)))| =
        |A.re|:=by
      congr 1
      dsimp [A,z,harperLogPrimeIncrement]
      rw [harperLogQuadratic_primeTerm_re omega (by omega) t]
    _ <= ‖A‖:=Complex.abs_re_le_norm A
    _ <= (2 / 3:ℝ)*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
      exact norm_log_one_add_harperPrimeTerm_sub_quadratic_le
        omega hp t
theorem summable_harperCubicScale :
    Summable (fun n:ℕ ↦ (Real.sqrt (n:ℝ))⁻¹ ^ 3):=by
  have h:=Real.summable_nat_rpow.mpr
    (by norm_num:(-3 / 2:ℝ) < -1)
  convert! h using 1
  funext n
  rw [<- Real.rpow_neg_one,<- Real.rpow_natCast,
    <- Real.rpow_mul (Real.sqrt_nonneg (n:ℝ)),Real.sqrt_eq_rpow,
    <- Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperTiltedLaw
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def harperCoordinateFactor (p:ℕ) (t:ℝ) (b:Bool):ℝ :=
  harperEulerFactor (fun _ ↦ b) p t
theorem harperCoordinateFactor_nonneg (p:ℕ) (t:ℝ) (b:Bool) :
    0 <= harperCoordinateFactor p t b :=
  harperEulerFactor_nonneg (fun _ ↦ b) p t
theorem harperCoordinateFactor_false_add_true (p:ℕ) (t:ℝ) :
    harperCoordinateFactor p t false+harperCoordinateFactor p t true =
      2*(1+(p:ℝ)⁻¹):=by
  by_cases hp:p=0
  . subst p
    norm_num [harperCoordinateFactor,harperEulerFactor,ε]
  . have hp0:0 < p:=Nat.pos_of_ne_zero hp
    rw [harperCoordinateFactor,harperCoordinateFactor,
      harperEulerFactor_eq (fun _ ↦ false) hp0,
      harperEulerFactor_eq (fun _ ↦ true) hp0]
    simp [ε]
    ring
public noncomputable def harperTiltedCoinWeight (p:ℕ) (t:ℝ) (b:Bool):ℝ :=
  harperCoordinateFactor p t b / (2*(1+(p:ℝ)⁻¹))
theorem harperTiltedCoinWeight_nonneg (p:ℕ) (t:ℝ) (b:Bool) :
    0 <= harperTiltedCoinWeight p t b:=by
  unfold harperTiltedCoinWeight
  exact div_nonneg (harperCoordinateFactor_nonneg p t b) (by positivity)
theorem harperTiltedCoinWeight_false_add_true (p:ℕ) (t:ℝ) :
    harperTiltedCoinWeight p t false+harperTiltedCoinWeight p t true=1:=by
  unfold harperTiltedCoinWeight
  rw [<- add_div,harperCoordinateFactor_false_add_true]
  field_simp
public noncomputable def harperTiltedCoinWeightNNReal
    (p:ℕ) (t:ℝ) (b:Bool):ℝ≥0 :=
  ⟨harperTiltedCoinWeight p t b,harperTiltedCoinWeight_nonneg p t b⟩
theorem harperTiltedCoinWeightNNReal_false_add_true (p:ℕ) (t:ℝ) :
    harperTiltedCoinWeightNNReal p t false +
        harperTiltedCoinWeightNNReal p t true=1:=by
  ext
  exact harperTiltedCoinWeight_false_add_true p t
public noncomputable def harperTiltedCoin (p:ℕ) (t:ℝ):Measure Bool :=
  (harperTiltedCoinWeightNNReal p t false:ℝ≥0∞) • Measure.dirac false +
    (harperTiltedCoinWeightNNReal p t true:ℝ≥0∞) • Measure.dirac true
public instance harperTiltedCoin_isProbabilityMeasure (p:ℕ) (t:ℝ) :
    IsProbabilityMeasure (harperTiltedCoin p t) where
  measure_univ:=by
    simp [harperTiltedCoin]
    rw [<- ENNReal.coe_add,harperTiltedCoinWeightNNReal_false_add_true]
    simp
@[simp] theorem harperTiltedCoin_apply_singleton
    (p:ℕ) (t:ℝ) (b:Bool) :
    harperTiltedCoin p t {b} =
      (harperTiltedCoinWeightNNReal p t b:ℝ≥0∞):=by
  cases b <;> simp [harperTiltedCoin]
@[simp] theorem harperTiltedCoin_real_singleton
    (p:ℕ) (t:ℝ) (b:Bool) :
    (harperTiltedCoin p t).real {b} =
      harperTiltedCoinWeight p t b:=by
  rw [Measure.real,harperTiltedCoin_apply_singleton]
  rfl
theorem integral_harperTiltedCoin (p:ℕ) (t:ℝ) (g:Bool -> ℝ) :
    (∫ b,g b ∂ harperTiltedCoin p t) =
      harperTiltedCoinWeight p t false*g false +
        harperTiltedCoinWeight p t true*g true:=by
  rw [integral_fintype (Integrable.of_finite :
    Integrable g (harperTiltedCoin p t))]
  simp [smul_eq_mul]
  ring
theorem integral_coin_bool (g:Bool -> ℝ) :
    (∫ b,g b ∂ coin)=(g false+g true) / 2:=by
  have hgfalse:Integrable g
      ((1 / 2:ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (f:=g) (by simp)).smul_measure (by norm_num)
  have hgtrue:Integrable g
      ((1 / 2:ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (f:=g) (by simp)).smul_measure (by norm_num)
  rw [coin,integral_add_measure hgfalse hgtrue,
    integral_smul_measure,integral_smul_measure]
  norm_num
  ring
public noncomputable def harperTiltBias (p:ℕ) (t:ℝ):ℝ :=
  2*Real.cos (t*Real.log (p:ℝ)) /
    (Real.sqrt (p:ℝ)*(1+(p:ℝ)⁻¹))
theorem harperCoordinateFactor_true_sub_false (p:ℕ) (t:ℝ) :
    harperCoordinateFactor p t true - harperCoordinateFactor p t false =
      4*Real.cos (t*Real.log (p:ℝ)) / Real.sqrt (p:ℝ):=by
  by_cases hp:p=0
  . subst p
    norm_num [harperCoordinateFactor,harperEulerFactor,ε]
  . have hp0:0 < p:=Nat.pos_of_ne_zero hp
    rw [harperCoordinateFactor,harperCoordinateFactor,
      harperEulerFactor_eq (fun _ ↦ true) hp0,
      harperEulerFactor_eq (fun _ ↦ false) hp0]
    simp [ε]
    ring
theorem harperTiltedCoinWeight_true_sub_false (p:ℕ) (t:ℝ) :
    harperTiltedCoinWeight p t true - harperTiltedCoinWeight p t false =
      harperTiltBias p t:=by
  by_cases hp:p=0
  . subst p
    norm_num [harperTiltedCoinWeight,harperCoordinateFactor,
      harperEulerFactor,harperTiltBias,ε]
  . have hp0:0 < p:=Nat.pos_of_ne_zero hp
    have hpR:(0:ℝ) < p:=by exact_mod_cast hp0
    have hsqrt:Real.sqrt (p:ℝ) ≠ 0:=(Real.sqrt_pos.2 hpR).ne'
    have hnormalizer:1+(p:ℝ)⁻¹ ≠ 0:=by positivity
    unfold harperTiltedCoinWeight harperTiltBias
    rw [<- sub_div,harperCoordinateFactor_true_sub_false]
    field_simp
    ring
public abbrev HarperPrimeIndex (y:ℕ):={p:ℕ // p ∈ (y+1).primesBelow}
public abbrev HarperPrimeCube (y:ℕ):=HarperPrimeIndex y -> Bool
public noncomputable def harperTiltedCubeLaw (y:ℕ) (t:ℝ) :
    Measure (HarperPrimeCube y) :=
  Measure.pi fun p:HarperPrimeIndex y ↦ harperTiltedCoin p.1 t
public instance harperTiltedCubeLaw_isProbabilityMeasure (y:ℕ) (t:ℝ) :
    IsProbabilityMeasure (harperTiltedCubeLaw y t):=by
  unfold harperTiltedCubeLaw
  infer_instance
public noncomputable def harperCubeDensity
    (y:ℕ) (t:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∏ p:HarperPrimeIndex y,harperCoordinateFactor p.1 t (eta p)
public noncomputable def normalizedHarperCubeDensity
    (y:ℕ) (t:ℝ) (eta:HarperPrimeCube y):ℝ :=
  harperCubeDensity y t eta / primeEnergyNormalizer y
theorem harperTiltedCoinWeight_eq_normalized_mul_half
    (p:ℕ) (t:ℝ) (b:Bool) :
    harperTiltedCoinWeight p t b =
      (harperCoordinateFactor p t b / (1+(p:ℝ)⁻¹))*(1 / 2:ℝ):=by
  unfold harperTiltedCoinWeight
  have hnormalizer:1+(p:ℝ)⁻¹ ≠ 0:=by positivity
  field_simp
theorem prod_harperCoordinateNormalizer (y:ℕ) :
    (∏ p:HarperPrimeIndex y,(1+(p.1:ℝ)⁻¹)) =
      primeEnergyNormalizer y:=by
  unfold primeEnergyNormalizer
  exact Finset.prod_coe_sort ((y+1).primesBelow)
    (fun p ↦ 1+(p:ℝ)⁻¹)
theorem prod_harperTiltedCoinWeight_eq
    (y:ℕ) (t:ℝ) (eta:HarperPrimeCube y) :
    (∏ p:HarperPrimeIndex y,harperTiltedCoinWeight p.1 t (eta p)) =
      normalizedHarperCubeDensity y t eta *
        ∏ _p:HarperPrimeIndex y,(1 / 2:ℝ):=by
  simp_rw [harperTiltedCoinWeight_eq_normalized_mul_half]
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,
    prod_harperCoordinateNormalizer]
  rfl
@[simp] theorem harperTiltedCubeLaw_real_singleton
    (y:ℕ) (t:ℝ) (eta:HarperPrimeCube y) :
    (harperTiltedCubeLaw y t).real {eta} =
      ∏ p:HarperPrimeIndex y,harperTiltedCoinWeight p.1 t (eta p):=by
  rw [Measure.real,harperTiltedCubeLaw,Measure.pi_singleton,
    ENNReal.toReal_prod]
  simp only [harperTiltedCoin_apply_singleton,ENNReal.coe_toReal]
  rfl
theorem fairHarperCubeLaw_real_singleton
    (y:ℕ) (eta:HarperPrimeCube y) :
    (Measure.pi (fun _:HarperPrimeIndex y ↦ coin)).real {eta} =
      ∏ _p:HarperPrimeIndex y,(1 / 2:ℝ):=by
  rw [Measure.real,Measure.pi_singleton]
  have hcoin (p:HarperPrimeIndex y) :
      coin {eta p}=(1 / 2:ℝ≥0∞):=by
    cases eta p <;> simp [coin]
  simp_rw [hcoin]
  rw [ENNReal.toReal_prod]
  simp
theorem harperTiltedCubeLaw_real_singleton_eq
    (y:ℕ) (t:ℝ) (eta:HarperPrimeCube y) :
    (harperTiltedCubeLaw y t).real {eta} =
      normalizedHarperCubeDensity y t eta *
        (Measure.pi (fun _:HarperPrimeIndex y ↦ coin)).real {eta}:=by
  rw [harperTiltedCubeLaw_real_singleton,
    fairHarperCubeLaw_real_singleton,
    prod_harperTiltedCoinWeight_eq]
theorem integral_harperTiltedCubeLaw_eq
    (y:ℕ) (t:ℝ) (g:HarperPrimeCube y -> ℝ) :
    (∫ eta,g eta ∂ harperTiltedCubeLaw y t) =
      ∫ eta,normalizedHarperCubeDensity y t eta*g eta
        ∂ Measure.pi (fun _:HarperPrimeIndex y ↦ coin):=by
  rw [integral_fintype (Integrable.of_finite :
      Integrable g (harperTiltedCubeLaw y t)),
    integral_fintype (Integrable.of_finite :
      Integrable (fun eta ↦ normalizedHarperCubeDensity y t eta*g eta)
        (Measure.pi (fun _:HarperPrimeIndex y ↦ coin)))]
  apply Finset.sum_congr rfl
  intro eta heta
  rw [harperTiltedCubeLaw_real_singleton_eq]
  simp only [smul_eq_mul]
  ring
theorem iIndepFun_harperTiltedCube_coordinates (y:ℕ) (t:ℝ) :
    iIndepFun
      (fun p:HarperPrimeIndex y ↦
        fun eta:HarperPrimeCube y ↦ eta p)
      (harperTiltedCubeLaw y t):=by
  unfold harperTiltedCubeLaw
  exact iIndepFun_pi
    (X:=fun _:HarperPrimeIndex y ↦ id)
    (fun _ ↦ aemeasurable_id)
theorem measurePreserving_harperTiltedCube_eval
    (y:ℕ) (t:ℝ) (p:HarperPrimeIndex y) :
    MeasurePreserving
      (fun eta:HarperPrimeCube y ↦ eta p)
      (harperTiltedCubeLaw y t) (harperTiltedCoin p.1 t):=by
  unfold harperTiltedCubeLaw
  exact measurePreserving_eval
    (fun q:HarperPrimeIndex y ↦ harperTiltedCoin q.1 t) p
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperTiltedMoments
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
theorem epsilon_const_eq_cubeSign (b:Bool) (p:ℕ) :
    ε (fun _ ↦ b) p=cubeSign b:=by
  cases b <;> rfl
public noncomputable def harperCoordinateLogIncrement
    (p:ℕ) (u:ℝ) (b:Bool):ℝ :=
  harperLogPrimeIncrement (fun _ ↦ b) p u
public noncomputable def harperLinearPrimeIncrement
    (p:ℕ) (u:ℝ) (b:Bool):ℝ :=
  cubeSign b*Real.cos (u*Real.log (p:ℝ)) /
    Real.sqrt (p:ℝ)
public noncomputable def harperPrimeSecondHarmonic (p:ℕ) (u:ℝ):ℝ :=
  Real.cos (2*(u*Real.log (p:ℝ))) / (2*(p:ℝ))
public noncomputable def harperCoordinateLogMain
    (p:ℕ) (u:ℝ) (b:Bool):ℝ :=
  harperLinearPrimeIncrement p u b - harperPrimeSecondHarmonic p u
theorem abs_harperCoordinateLogIncrement_sub_main_le
    {p:ℕ} (hp:4 <= p) (u:ℝ) (b:Bool) :
    |harperCoordinateLogIncrement p u b -
        harperCoordinateLogMain p u b| <=
      (2 / 3:ℝ)*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
  simpa only [harperCoordinateLogIncrement,harperCoordinateLogMain,
    harperLinearPrimeIncrement,harperPrimeSecondHarmonic,
    epsilon_const_eq_cubeSign] using!
      abs_harperLogPrimeIncrement_sub_main_le
        (fun _ ↦ b) hp u
theorem integral_cubeSign_sub_bias_sq_harperTiltedCoin
    (p:ℕ) (t:ℝ) :
    (∫ b,(cubeSign b - harperTiltBias p t) ^ 2
        ∂ harperTiltedCoin p t) =
      1 - harperTiltBias p t ^ 2:=by
  rw [integral_harperTiltedCoin]
  change harperTiltedCoinWeight p t false *
        ((-1:ℝ) - harperTiltBias p t) ^ 2 +
      harperTiltedCoinWeight p t true *
        (1 - harperTiltBias p t) ^ 2=_
  have hsum:=harperTiltedCoinWeight_false_add_true p t
  have hdiff:=harperTiltedCoinWeight_true_sub_false p t
  nlinarith
theorem integral_harperLinearPrimeIncrement
    (p:ℕ) (t u:ℝ) :
    (∫ b,harperLinearPrimeIncrement p u b
        ∂ harperTiltedCoin p t) =
      harperTiltBias p t *
        (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ)):=by
  rw [integral_harperTiltedCoin]
  unfold harperLinearPrimeIncrement
  change harperTiltedCoinWeight p t false *
        ((-1:ℝ)*Real.cos (u*Real.log (p:ℝ)) /
          Real.sqrt (p:ℝ)) +
      harperTiltedCoinWeight p t true *
        (1*Real.cos (u*Real.log (p:ℝ)) /
          Real.sqrt (p:ℝ))=_
  rw [<- harperTiltedCoinWeight_true_sub_false]
  ring
theorem integral_harperLinearPrimeIncrement_sub_mean_sq
    (p:ℕ) (t u:ℝ) :
    (∫ b,
        (harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u*Real.log (p:ℝ)) /
              Real.sqrt (p:ℝ))) ^ 2
        ∂ harperTiltedCoin p t) =
      (Real.cos (u*Real.log (p:ℝ)) /
          Real.sqrt (p:ℝ)) ^ 2 *
        (1 - harperTiltBias p t ^ 2):=by
  let c:ℝ:=Real.cos (u*Real.log (p:ℝ)) /
    Real.sqrt (p:ℝ)
  have hpoint (b:Bool) :
      harperLinearPrimeIncrement p u b - harperTiltBias p t*c =
        c*(cubeSign b - harperTiltBias p t):=by
    dsimp [c,harperLinearPrimeIncrement]
    ring
  simp_rw [show Real.cos (u*Real.log (p:ℝ)) /
      Real.sqrt (p:ℝ)=c by rfl,hpoint,mul_pow]
  rw [integral_const_mul,
    integral_cubeSign_sub_bias_sq_harperTiltedCoin]
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperPrimeBlocks
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public def harperPrimeCoordinates
    (y:ℕ) (P:ℕ -> Prop) [DecidablePred P] :
    Finset (HarperPrimeIndex y) :=
  Finset.univ.filter fun p ↦ P p.1
@[simp] theorem mem_harperPrimeCoordinates
    {y:ℕ} {P:ℕ -> Prop} [DecidablePred P]
    (p:HarperPrimeIndex y) :
    p ∈ harperPrimeCoordinates y P <-> P p.1:=by
  simp [harperPrimeCoordinates]
public def harperPrimeInterval (y lo hi:ℕ) :
    Finset (HarperPrimeIndex y) :=
  harperPrimeCoordinates y fun p ↦ lo < p /\ p <= hi
@[simp] theorem mem_harperPrimeInterval
    {y lo hi:ℕ} (p:HarperPrimeIndex y) :
    p ∈ harperPrimeInterval y lo hi <-> lo < p.1 /\ p.1 <= hi:=by
  simp [harperPrimeInterval]
public noncomputable def harperLinearPrimeMean (p:ℕ) (t u:ℝ):ℝ :=
  harperTiltBias p t *
    (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ))
public noncomputable def harperLinearPrimeCenteredVariance
    (p:ℕ) (t u:ℝ):ℝ :=
  (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ)) ^ 2 *
    (1 - harperTiltBias p t ^ 2)
public noncomputable def harperLinearBlockSum
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (u:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∑ p ∈ S,harperLinearPrimeIncrement p.1 u (eta p)
public noncomputable def harperLinearBlockMean
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (t u:ℝ):ℝ :=
  ∑ p ∈ S,harperLinearPrimeMean p.1 t u
public noncomputable def harperLinearBlockVariance
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (t u:ℝ):ℝ :=
  ∑ p ∈ S,harperLinearPrimeCenteredVariance p.1 t u
theorem integral_harperTiltedCube_eval
    (y:ℕ) (t:ℝ) (p:HarperPrimeIndex y) (g:Bool -> ℝ) :
    (∫ eta,g (eta p) ∂ harperTiltedCubeLaw y t) =
      ∫ b,g b ∂ harperTiltedCoin p.1 t:=by
  have hmp:=measurePreserving_harperTiltedCube_eval y t p
  calc
    (∫ eta,g (eta p) ∂ harperTiltedCubeLaw y t) =
        ∫ b,g b ∂ Measure.map
          (fun eta:HarperPrimeCube y ↦ eta p)
          (harperTiltedCubeLaw y t):=by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _=∫ b,g b ∂ harperTiltedCoin p.1 t:=by
      rw [hmp.map_eq]
theorem integral_harperLinearBlockSum
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    (∫ eta,harperLinearBlockSum y S u eta
        ∂ harperTiltedCubeLaw y t) =
      harperLinearBlockMean y S t u:=by
  unfold harperLinearBlockSum harperLinearBlockMean
  rw [integral_finsetSum S fun _ _ ↦ Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_harperTiltedCube_eval,
    integral_harperLinearPrimeIncrement]
  rfl
theorem variance_harperLinearPrimeCoordinate
    (y:ℕ) (t u:ℝ) (p:HarperPrimeIndex y) :
    variance
        (fun eta:HarperPrimeCube y ↦
          harperLinearPrimeIncrement p.1 u (eta p))
        (harperTiltedCubeLaw y t) =
      harperLinearPrimeCenteredVariance p.1 t u:=by
  have hmp:=measurePreserving_harperTiltedCube_eval y t p
  let f:Bool -> ℝ:=harperLinearPrimeIncrement p.1 u
  calc
    variance (fun eta:HarperPrimeCube y ↦ f (eta p))
        (harperTiltedCubeLaw y t) =
        variance f
          (Measure.map (fun eta:HarperPrimeCube y ↦ eta p)
            (harperTiltedCubeLaw y t)):=by
      symm
      simpa only [Function.comp_apply] using!
        (variance_map
          (X:=f)
          (Y:=fun eta:HarperPrimeCube y ↦ eta p)
          (measurable_of_finite f).aemeasurable
          hmp.measurable.aemeasurable)
    _=variance f (harperTiltedCoin p.1 t):=by
      rw [hmp.map_eq]
    _=harperLinearPrimeCenteredVariance p.1 t u:=by
      rw [variance_eq_integral (measurable_of_finite f).aemeasurable]
      dsimp [f]
      rw [integral_harperLinearPrimeIncrement,
        integral_harperLinearPrimeIncrement_sub_mean_sq]
      rfl
theorem pairwise_indepFun_harperLinearPrimeCoordinates
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    Set.Pairwise (↑S:Set (HarperPrimeIndex y)) fun p q ↦
      (fun eta:HarperPrimeCube y ↦
          harperLinearPrimeIncrement p.1 u (eta p)) ⟂ᵢ[
            harperTiltedCubeLaw y t]
        (fun eta:HarperPrimeCube y ↦
          harperLinearPrimeIncrement q.1 u (eta q)):=by
  intro p hp q hq hpq
  have hcoord :=
    (iIndepFun_harperTiltedCube_coordinates y t).indepFun hpq
  have hcomp:=hcoord.comp
    (measurable_of_finite (harperLinearPrimeIncrement p.1 u))
    (measurable_of_finite (harperLinearPrimeIncrement q.1 u))
  simpa only [Function.comp_apply] using! hcomp
theorem variance_harperLinearBlockSum
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    variance (harperLinearBlockSum y S u)
        (harperTiltedCubeLaw y t) =
      harperLinearBlockVariance y S t u:=by
  let X:HarperPrimeIndex y -> HarperPrimeCube y -> ℝ :=
    fun p eta ↦ harperLinearPrimeIncrement p.1 u (eta p)
  have hmem:∀ p ∈ S,MemLp (X p) 2 (harperTiltedCubeLaw y t):=by
    intro p hp
    exact (memLp_two_iff_integrable_sq
      (measurable_of_finite (X p)).aestronglyMeasurable).2
        Integrable.of_finite
  have hindep:Set.Pairwise (↑S:Set (HarperPrimeIndex y)) fun p q ↦
      X p ⟂ᵢ[harperTiltedCubeLaw y t] X q:=by
    simpa only [X] using!
      pairwise_indepFun_harperLinearPrimeCoordinates y S t u
  have hvariance:=ProbabilityTheory.IndepFun.variance_sum hmem hindep
  rw [harperLinearBlockVariance]
  calc
    variance (harperLinearBlockSum y S u)
        (harperTiltedCubeLaw y t) =
        ∑ p ∈ S,
          variance (X p) (harperTiltedCubeLaw y t):=by
      rw [show harperLinearBlockSum y S u=∑ p ∈ S,X p by
        funext eta
        simp only [harperLinearBlockSum,X,Finset.sum_apply] ]
      exact hvariance
    _=∑ p ∈ S,harperLinearPrimeCenteredVariance p.1 t u:=by
      apply Finset.sum_congr rfl
      intro p hp
      exact variance_harperLinearPrimeCoordinate y t u p
theorem integral_harperLinearBlockSum_sub_mean_sq
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    (∫ eta,
        (harperLinearBlockSum y S u eta -
          harperLinearBlockMean y S t u) ^ 2
        ∂ harperTiltedCubeLaw y t) =
      harperLinearBlockVariance y S t u:=by
  have hvariance:=variance_harperLinearBlockSum y S t u
  rw [variance_eq_integral
    (measurable_of_finite (harperLinearBlockSum y S u)).aemeasurable,
    integral_harperLinearBlockSum] at hvariance
  exact hvariance
public noncomputable def harperLogBlockSum
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (u:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∑ p ∈ S,harperCoordinateLogIncrement p.1 u (eta p)
public noncomputable def harperLogMainBlockSum
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (u:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∑ p ∈ S,harperCoordinateLogMain p.1 u (eta p)
public noncomputable def harperLogMainBlockMean
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (t u:ℝ):ℝ :=
  ∑ p ∈ S,
    (harperLinearPrimeMean p.1 t u - harperPrimeSecondHarmonic p.1 u)
public noncomputable def harperBlockCubicRemainder
    (y:ℕ) (S:Finset (HarperPrimeIndex y)):ℝ :=
  ∑ p ∈ S,(2 / 3:ℝ)*(Real.sqrt (p.1:ℝ))⁻¹ ^ 3
theorem harperBlockCubicRemainder_nonneg
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) :
    0 <= harperBlockCubicRemainder y S:=by
  unfold harperBlockCubicRemainder
  exact Finset.sum_nonneg fun p hp ↦ by positivity
theorem abs_harperLogBlockSum_sub_main_le
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (h4:∀ p ∈ S,4 ≤ p.1) (u:ℝ) (eta:HarperPrimeCube y) :
    |harperLogBlockSum y S u eta - harperLogMainBlockSum y S u eta| <=
      harperBlockCubicRemainder y S:=by
  unfold harperLogBlockSum harperLogMainBlockSum
    harperBlockCubicRemainder
  rw [<- Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperCoordinateLogIncrement p.1 u (eta p) -
          harperCoordinateLogMain p.1 u (eta p))| <=
        ∑ p ∈ S,
          |harperCoordinateLogIncrement p.1 u (eta p) -
            harperCoordinateLogMain p.1 u (eta p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S,
        (2 / 3:ℝ)*(Real.sqrt (p.1:ℝ))⁻¹ ^ 3:=by
      apply Finset.sum_le_sum
      intro p hp
      exact abs_harperCoordinateLogIncrement_sub_main_le (h4 p hp) u (eta p)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperTiltedBounds
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos
namespace Problem520
theorem abs_harperTiltBias_le
    {p:ℕ} (hp:0 < p) (t:ℝ) :
    |harperTiltBias p t| <= 2*(Real.sqrt (p:ℝ))⁻¹:=by
  have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp
  have hsqrt:0 < Real.sqrt (p:ℝ):=Real.sqrt_pos.2 hpR
  have hnormalizer:1 <= 1+(p:ℝ)⁻¹:=by
    exact le_add_of_nonneg_right (inv_nonneg.mpr hpR.le)
  rw [harperTiltBias,abs_div,abs_mul,abs_mul,
    abs_of_nonneg (by norm_num:(0:ℝ) <= 2),
    abs_of_pos hsqrt,abs_of_pos (by positivity:(0:ℝ) < 1+(p:ℝ)⁻¹)]
  have hcos:|Real.cos (t*Real.log (p:ℝ))| <= 1 :=
    Real.abs_cos_le_one _
  apply (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
  . nlinarith
  . simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left hnormalizer hsqrt.le
theorem harperTiltBias_sq_le_four_div
    {p:ℕ} (hp:0 < p) (t:ℝ) :
    harperTiltBias p t ^ 2 <= 4 / (p:ℝ):=by
  have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp
  have hsqrtSq:Real.sqrt (p:ℝ) ^ 2=(p:ℝ) :=
    Real.sq_sqrt hpR.le
  have h:=sq_le_sq₀ (abs_nonneg (harperTiltBias p t))
    (by positivity:0 <= 2*(Real.sqrt (p:ℝ))⁻¹)
  have hsq:=h.mpr (abs_harperTiltBias_le hp t)
  rw [sq_abs] at hsq
  calc
    harperTiltBias p t ^ 2 <=
        (2*(Real.sqrt (p:ℝ))⁻¹) ^ 2:=hsq
    _=4 / (p:ℝ):=by
      rw [mul_pow,inv_pow,hsqrtSq]
      ring
theorem three_fourths_le_one_sub_harperTiltBias_sq
    {p:ℕ} (hp:16 <= p) (t:ℝ) :
    (3 / 4:ℝ) <= 1 - harperTiltBias p t ^ 2:=by
  have hp0:0 < p:=by omega
  have hpR:(16:ℝ) <= (p:ℝ):=by exact_mod_cast hp
  have hdiv:4 / (p:ℝ) <= (1 / 4:ℝ):=by
    apply (div_le_iff₀ (by positivity:(0:ℝ) < (p:ℝ))).2
    nlinarith
  have hb:=harperTiltBias_sq_le_four_div hp0 t
  linarith
theorem one_sub_harperTiltBias_sq_le_one (p:ℕ) (t:ℝ) :
    1 - harperTiltBias p t ^ 2 <= 1:=by
  exact sub_le_self _ (sq_nonneg _)
theorem abs_cubeSign_sub_harperTiltBias_le_two
    {p:ℕ} (hp:4 <= p) (t:ℝ) (b:Bool) :
    |cubeSign b - harperTiltBias p t| <= 2:=by
  have hbias:|harperTiltBias p t| <= 1:=by
    have hsqrt:(2:ℝ) <= Real.sqrt (p:ℝ):=by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast hp
    have h:=abs_harperTiltBias_le (by omega:0 < p) t
    have hinv:2*(Real.sqrt (p:ℝ))⁻¹ <= 1:=by
      rw [<- div_eq_mul_inv]
      exact (div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2
        (by simpa using! hsqrt)
    exact h.trans hinv
  calc
    |cubeSign b - harperTiltBias p t| <=
        |cubeSign b|+|harperTiltBias p t|:=abs_sub _ _
    _ <= 2:=by
      cases b <;> norm_num [cubeSign] <;> linarith
theorem abs_harperLinearPrimeIncrement_sub_mean_le
    {p:ℕ} (hp:4 <= p) (t u:ℝ) (b:Bool) :
    |harperLinearPrimeIncrement p u b -
        harperTiltBias p t *
          (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ))| <=
      2*(Real.sqrt (p:ℝ))⁻¹:=by
  have hpoint :
      harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ)) =
        (cubeSign b - harperTiltBias p t) *
          Real.cos (u*Real.log (p:ℝ)) *
            (Real.sqrt (p:ℝ))⁻¹:=by
    unfold harperLinearPrimeIncrement
    ring
  rw [hpoint,abs_mul,abs_mul]
  have hsign:=abs_cubeSign_sub_harperTiltBias_le_two hp t b
  have hcos:|Real.cos (u*Real.log (p:ℝ))| <= 1 :=
    Real.abs_cos_le_one _
  have hinv:0 <= |(Real.sqrt (p:ℝ))⁻¹|:=abs_nonneg _
  calc
    |cubeSign b - harperTiltBias p t| *
          |Real.cos (u*Real.log (p:ℝ))| *
        |(Real.sqrt (p:ℝ))⁻¹| <=
      2*1 * |(Real.sqrt (p:ℝ))⁻¹|:=by gcongr
    _=2*(Real.sqrt (p:ℝ))⁻¹:=by
      rw [abs_of_nonneg (by positivity)]
      ring
theorem abs_harperLinearPrimeIncrement_sub_mean_pow_three_le
    {p:ℕ} (hp:4 <= p) (t u:ℝ) (b:Bool) :
    |harperLinearPrimeIncrement p u b -
        harperTiltBias p t *
          (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ))| ^ 3 <=
      8*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
  have h:=abs_harperLinearPrimeIncrement_sub_mean_le hp t u b
  have hpow:=pow_le_pow_left₀ (abs_nonneg _) h 3
  calc
    |harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u*Real.log (p:ℝ)) /
              Real.sqrt (p:ℝ))| ^ 3 <=
        (2*(Real.sqrt (p:ℝ))⁻¹) ^ 3:=hpow
    _=8*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by ring
theorem integral_abs_harperLinearPrimeIncrement_sub_mean_pow_three_le
    {p:ℕ} (hp:4 <= p) (t u:ℝ) :
    (∫ b,
        |harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u*Real.log (p:ℝ)) /
              Real.sqrt (p:ℝ))| ^ 3
        ∂ harperTiltedCoin p t) <=
      8*(Real.sqrt (p:ℝ))⁻¹ ^ 3:=by
  rw [integral_harperTiltedCoin]
  let R:ℝ:=8*(Real.sqrt (p:ℝ))⁻¹ ^ 3
  have hwf:=harperTiltedCoinWeight_nonneg p t false
  have hwt:=harperTiltedCoinWeight_nonneg p t true
  have hf :=
    abs_harperLinearPrimeIncrement_sub_mean_pow_three_le hp t u false
  have ht :=
    abs_harperLinearPrimeIncrement_sub_mean_pow_three_le hp t u true
  have hsum:=harperTiltedCoinWeight_false_add_true p t
  change harperTiltedCoinWeight p t false*_ +
      harperTiltedCoinWeight p t true*_ <= R
  calc
    harperTiltedCoinWeight p t false *
          |harperLinearPrimeIncrement p u false -
            harperTiltBias p t *
              (Real.cos (u*Real.log (p:ℝ)) /
                Real.sqrt (p:ℝ))| ^ 3 +
        harperTiltedCoinWeight p t true *
          |harperLinearPrimeIncrement p u true -
            harperTiltBias p t *
              (Real.cos (u*Real.log (p:ℝ)) /
                Real.sqrt (p:ℝ))| ^ 3 <=
        harperTiltedCoinWeight p t false*R +
          harperTiltedCoinWeight p t true*R :=
      add_le_add (mul_le_mul_of_nonneg_left hf hwf)
        (mul_le_mul_of_nonneg_left ht hwt)
    _=R:=by rw [<- add_mul,hsum,one_mul]
theorem harperPrimeCoefficient_sq
    {p:ℕ} (hp:0 < p) (u:ℝ) :
    (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ)) ^ 2 =
      Real.cos (u*Real.log (p:ℝ)) ^ 2 / (p:ℝ):=by
  have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp
  rw [div_pow,Real.sq_sqrt hpR.le]
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperBlockSchedule
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos
namespace Problem520
public def harperBlockEndpoint (j:ℕ):ℕ:=2 ^ (16*2 ^ j)
theorem harperBlockEndpoint_pos (j:ℕ) :
    0 < harperBlockEndpoint j:=by
  exact pow_pos (by norm_num) _
theorem harperBlockEndpoint_ge_sixteen (j:ℕ) :
    16 <= harperBlockEndpoint j:=by
  have hexp:4 <= 16*2 ^ j:=by
    have hpow:1 <= 2 ^ j:=Nat.one_le_pow _ _ (by norm_num)
    omega
  have hmono:=Nat.pow_le_pow_right (by norm_num:0 < 2) hexp
  norm_num at hmono ⊢
  exact hmono
theorem harperBlockEndpoint_succ (j:ℕ) :
    harperBlockEndpoint (j+1)=harperBlockEndpoint j ^ 2:=by
  unfold harperBlockEndpoint
  rw [show 16*2 ^ (j+1)=(16*2 ^ j)*2 by
    rw [pow_succ]
    ring,pow_mul]
theorem strictMono_harperBlockEndpoint :
    StrictMono harperBlockEndpoint:=by
  intro j k hjk
  unfold harperBlockEndpoint
  apply Nat.pow_lt_pow_right (by norm_num)
  have hpow:2 ^ j < 2 ^ k :=
    Nat.pow_lt_pow_right (by norm_num) hjk
  exact Nat.mul_lt_mul_of_pos_left hpow (by norm_num)
theorem monotone_harperBlockEndpoint :
    Monotone harperBlockEndpoint :=
  strictMono_harperBlockEndpoint.monotone
public def harperScheduledPrimeBlock (y j:ℕ) :
    Finset (HarperPrimeIndex y) :=
  harperPrimeInterval y (harperBlockEndpoint j)
    (harperBlockEndpoint (j+1))
@[simp] theorem mem_harperScheduledPrimeBlock
    {y j:ℕ} (p:HarperPrimeIndex y) :
    p ∈ harperScheduledPrimeBlock y j <->
      harperBlockEndpoint j < p.1 /\
        p.1 <= harperBlockEndpoint (j+1):=by
  simp [harperScheduledPrimeBlock]
theorem four_le_prime_of_mem_harperScheduledPrimeBlock
    {y j:ℕ} {p:HarperPrimeIndex y}
    (hp:p ∈ harperScheduledPrimeBlock y j) :
    4 <= p.1:=by
  have hlo:=harperBlockEndpoint_ge_sixteen j
  have hp':=(mem_harperScheduledPrimeBlock p).mp hp
  omega
theorem sixteen_le_prime_of_mem_harperScheduledPrimeBlock
    {y j:ℕ} {p:HarperPrimeIndex y}
    (hp:p ∈ harperScheduledPrimeBlock y j) :
    16 <= p.1:=by
  have hlo:=harperBlockEndpoint_ge_sixteen j
  have hp':=(mem_harperScheduledPrimeBlock p).mp hp
  omega
theorem disjoint_harperScheduledPrimeBlock
    (y:ℕ) {j k:ℕ} (hjk:j ≠ k) :
    Disjoint (harperScheduledPrimeBlock y j)
      (harperScheduledPrimeBlock y k):=by
  wlog hlt:j < k generalizing j k
  . have hkj:k < j:=by omega
    exact (this hkj.ne hkj).symm
  rw [Finset.disjoint_left]
  intro p hpj hpk
  have hj:=(mem_harperScheduledPrimeBlock p).mp hpj
  have hk:=(mem_harperScheduledPrimeBlock p).mp hpk
  have hjk':j+1 <= k:=by omega
  have hscale:harperBlockEndpoint (j+1) <=
      harperBlockEndpoint k:=monotone_harperBlockEndpoint hjk'
  omega
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperCubicTail
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
theorem harperCubicScale_eq_rpow (n:ℕ) :
    (Real.sqrt (n:ℝ))⁻¹ ^ 3=(n:ℝ) ^ (-(3:ℝ) / 2):=by
  rw [<- Real.rpow_neg_one,<- Real.rpow_natCast,
    <- Real.rpow_mul (Real.sqrt_nonneg (n:ℝ)),Real.sqrt_eq_rpow,
    <- Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
theorem sum_Ioc_harperCubicScale_le
    {A B:ℕ} (hA:1 <= A) (hAB:A <= B) :
    (∑ n ∈ Finset.Ioc A B,(Real.sqrt (n:ℝ))⁻¹ ^ 3) ≤
      2*(A:ℝ) ^ (-(1:ℝ) / 2):=by
  have hApos:(0:ℝ) < A:=by exact_mod_cast (Nat.zero_lt_of_lt hA)
  have hanti:AntitoneOn (fun x:ℝ ↦ x ^ (-(3:ℝ) / 2))
      (Set.Icc (A:ℝ) (B:ℝ)):=by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos
      (by norm_num:(-(3:ℝ) / 2) <= 0)).mono
    intro x hx
    exact hApos.trans_le hx.1
  have hsum:=hanti.sum_le_integral_Ico hAB
  have hshift :
      (∑ n ∈ Finset.Ioc A B,(n:ℝ) ^ (-(3:ℝ) / 2)) =
        ∑ n ∈ Finset.Ico A B,
          ((n+1:ℕ):ℝ) ^ (-(3:ℝ) / 2):=by
    rw [<- Finset.Ico_add_one_add_one_eq_Ioc]
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using!
      (Finset.sum_Ico_add
        (fun n:ℕ ↦ (n:ℝ) ^ (-(3:ℝ) / 2)) A B 1).symm
  have hzero:(0:ℝ) ∉ Set.uIcc (A:ℝ) (B:ℝ):=by
    rw [Set.uIcc_of_le (by exact_mod_cast hAB)]
    intro h
    have hle:=(Set.mem_Icc.mp h).1
    linarith
  have hint :
      (∫ x in (A:ℝ)..(B:ℝ),x ^ (-(3:ℝ) / 2)) =
        (((B:ℝ) ^ (-(1:ℝ) / 2) -
            (A:ℝ) ^ (-(1:ℝ) / 2)) /
          (-(1:ℝ) / 2)):=by
    have hexp:-(3:ℝ) / 2+1=-(1:ℝ) / 2:=by norm_num
    simpa only [hexp] using!
      (integral_rpow
        (a:=(A:ℝ)) (b:=(B:ℝ))
        (r:=(-(3:ℝ) / 2)) (Or.inr ⟨by norm_num,hzero⟩))
  calc
    (∑ n ∈ Finset.Ioc A B,(Real.sqrt (n:ℝ))⁻¹ ^ 3) =
        ∑ n ∈ Finset.Ioc A B,(n:ℝ) ^ (-(3:ℝ) / 2):=by
      apply Finset.sum_congr rfl
      intro n hn
      exact harperCubicScale_eq_rpow n
    _=∑ n ∈ Finset.Ico A B,
          ((n+1:ℕ):ℝ) ^ (-(3:ℝ) / 2):=hshift
    _ <= ∫ x in (A:ℝ)..(B:ℝ),x ^ (-(3:ℝ) / 2):=hsum
    _=2*((A:ℝ) ^ (-(1:ℝ) / 2) -
          (B:ℝ) ^ (-(1:ℝ) / 2)):=by rw [hint];ring
    _ <= 2*(A:ℝ) ^ (-(1:ℝ) / 2):=by
      have hBnonneg:0 <= (B:ℝ) ^ (-(1:ℝ) / 2) :=
        Real.rpow_nonneg (Nat.cast_nonneg B) _
      linarith
theorem sum_Ioc_harperCubicScale_le_inv_sqrt
    {A B:ℕ} (hA:1 <= A) (hAB:A <= B) :
    (∑ n ∈ Finset.Ioc A B,(Real.sqrt (n:ℝ))⁻¹ ^ 3) ≤
      2*(Real.sqrt (A:ℝ))⁻¹:=by
  calc
    (∑ n ∈ Finset.Ioc A B,(Real.sqrt (n:ℝ))⁻¹ ^ 3) ≤
        2*(A:ℝ) ^ (-(1:ℝ) / 2) :=
      sum_Ioc_harperCubicScale_le hA hAB
    _=2*(Real.sqrt (A:ℝ))⁻¹:=by
      congr 1
      rw [Real.sqrt_eq_rpow,<- Real.rpow_neg (Nat.cast_nonneg A)]
      congr 1
      ring
theorem harperBlockCubicRemainder_scheduled_le (y j:ℕ) :
    harperBlockCubicRemainder y (harperScheduledPrimeBlock y j) <=
      (4 / 3:ℝ)*(Real.sqrt (harperBlockEndpoint j:ℝ))⁻¹:=by
  let S:=harperScheduledPrimeBlock y j
  let e:HarperPrimeIndex y ↪ ℕ:=Function.Embedding.subtype _
  let A:=harperBlockEndpoint j
  let B:=harperBlockEndpoint (j+1)
  have hsubset:S.map e ⊆ Finset.Ioc A B:=by
    intro n hn
    rw [Finset.mem_map] at hn
    obtain ⟨p,hp,rfl⟩:=hn
    simpa only [Finset.mem_Ioc,e,A,B] using!
      (mem_harperScheduledPrimeBlock p).mp hp
  have hsum :
      (∑ n ∈ S.map e,(Real.sqrt (n:ℝ))⁻¹ ^ 3) ≤
        ∑ n ∈ Finset.Ioc A B,(Real.sqrt (n:ℝ))⁻¹ ^ 3:=by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro n hnB hnS
    positivity
  have hA:1 <= A:=Nat.one_le_iff_ne_zero.mpr
    (harperBlockEndpoint_pos j).ne'
  have hAB:A <= B:=monotone_harperBlockEndpoint (by omega)
  have htail:=sum_Ioc_harperCubicScale_le_inv_sqrt hA hAB
  unfold harperBlockCubicRemainder
  calc
    (∑ p ∈ S,(2 / 3:ℝ) *
        (Real.sqrt (p.1:ℝ))⁻¹ ^ 3) =
        ∑ n ∈ S.map e,(2 / 3:ℝ) *
          (Real.sqrt (n:ℝ))⁻¹ ^ 3:=by
      rw [Finset.sum_map]
      rfl
    _=(2 / 3:ℝ) *
        ∑ n ∈ S.map e,(Real.sqrt (n:ℝ))⁻¹ ^ 3:=by
      rw [Finset.mul_sum]
    _ <= (2 / 3:ℝ) *
        ∑ n ∈ Finset.Ioc A B,(Real.sqrt (n:ℝ))⁻¹ ^ 3:=by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ <= (2 / 3:ℝ) *
        (2*(Real.sqrt (A:ℝ))⁻¹):=by
      exact mul_le_mul_of_nonneg_left htail (by norm_num)
    _=(4 / 3:ℝ) *
        (Real.sqrt (harperBlockEndpoint j:ℝ))⁻¹:=by
      dsimp [A]
      ring
end Problem520
end Erdos
end
section -- Erdos.Problem520.External.PNT.Auxiliary
namespace Complex
lemma hasDerivAt_ofReal (x:ℝ):HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x
lemma deriv_ofReal (x:ℝ):deriv ofReal x=1 :=
  (hasDerivAt_ofReal x).deriv
lemma differentiableAt_ofReal (x:ℝ):DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt
end Complex
lemma DifferentiableAt.comp_ofReal {e:ℂ -> ℂ} {z:ℝ} (hf:DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x:ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e:ℂ -> ℂ} {z:ℝ} (hf:DifferentiableAt ℂ e z) :
    deriv (fun x:ℝ ↦ e x) z=deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv
lemma Differentiable.comp_ofReal {e:ℂ -> ℂ} (h:Differentiable ℂ e) :
    Differentiable ℝ (fun x:ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal
lemma DifferentiableAt.ofReal_comp {z:ℝ} {f:ℝ -> ℝ} (hf:DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y:ℝ) ↦ (f y:ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt
lemma Differentiable.ofReal_comp {f:ℝ -> ℝ} (hf:Differentiable ℝ f) :
    Differentiable ℝ (fun (y:ℝ) ↦ (f y:ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z:ℝ} {f:ℝ -> ℝ} {u:ℂ}
    (hf:HasDerivAt (fun y ↦ (f y:ℂ)) u z) :
    ∃ u':ℝ,u=u' /\ HasDerivAt f u' z:=by
  lift u to ℝ
  . have H:=(imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def,imCLM_apply,ofReal_im,deriv_const] at H
    rwa [eq_comm,comp_apply,imCLM_apply,toSpanSingleton_apply_one] at H
  refine ⟨u,rfl,?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply,toSpanSingleton_apply_one,reCLM_apply,ofReal_re]
lemma DifferentiableAt.ofReal_comp_iff {z:ℝ} {f:ℝ -> ℝ} :
    DifferentiableAt ℝ (fun (y:ℝ) ↦ (f y:ℂ)) z <-> DifferentiableAt ℝ f z:=by
  refine ⟨fun H ↦ ?_,ofReal_comp⟩
  obtain ⟨u,_,hu₂⟩:=H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂
lemma Differentiable.ofReal_comp_iff {f:ℝ -> ℝ} :
    Differentiable ℝ (fun (y:ℝ) ↦ (f y:ℂ)) <-> Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff
lemma deriv.ofReal_comp {z:ℝ} {f:ℝ -> ℝ} :
    deriv (fun (y:ℝ) ↦ (f y:ℂ)) z=deriv f z:=by
  by_cases hf:DifferentiableAt ℝ f z
  . exact hf.hasDerivAt.ofReal_comp.deriv
  . have hf':=mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf,deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]
end
section -- Erdos.Problem520.External.PNT.MellinCalculus
open scoped ContDiff
theorem MeasureTheory.setIntegral_integral_swap {α:Type*} {β:Type*} {E:Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ:MeasureTheory.Measure α}
    {ν:MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f:α -> β -> E) {s:Set α} {t:Set β}
    (hf:IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x:α) in s,∫ (y:β) in t,f x y ∂ν ∂μ)
      = ∫ (y:β) in t,∫ (x:α) in s,f x y ∂μ ∂ν:=by
  apply integral_integral_swap
  convert! hf.integrable
  exact Measure.prod_restrict s t
open Complex Topology Filter Real MeasureTheory Set
variable {𝕂:Type*} [RCLike 𝕂]
lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f:ℝ -> 𝕂) {a:ℝ} (ha:0 < a) :
    ∫ (y:ℝ) in Ioi 0,f (y*a) / y=∫ (y:ℝ) in Ioi 0,f y / y:=by
  have:=integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul,zero_mul,eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [<- integral_smul] at this
  rw [<- this,setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a:𝕂),div_mul,mul_div_assoc,div_self ?_,mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha
lemma MeasureTheory.integral_comp_mul_right_I0i_haar_real
    (f:ℝ -> ℝ) {a:ℝ} (ha:0 < a) :
    ∫ (y:ℝ) in Ioi 0,f (y*a) / y=∫ (y:ℝ) in Ioi 0,f y / y :=
  MeasureTheory.integral_comp_mul_right_I0i_haar f ha
lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f:ℝ -> 𝕂) {a:ℝ} (ha:0 < a) :
    ∫ (y:ℝ) in Ioi 0,f (a*y) / y=∫ (y:ℝ) in Ioi 0,f y / y:=by
  convert! integral_comp_mul_right_I0i_haar f ha using 5;ring
lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f:ℝ -> ℝ) {p:ℝ} (hp:p ≠ 0) :
    ∫ (y:ℝ) in Ioi 0,|p| * f (y ^ p) / y=∫ (y:ℝ) in Ioi 0,f y / y:=by
  rw [<- integral_comp_rpow_Ioi (fun y ↦ f y / y) hp,setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos:0 < y:=mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne',smul_eq_mul]
  field_simp
lemma MeasureTheory.integral_comp_inv_I0i_haar (f:ℝ -> 𝕂) :
    ∫ (y:ℝ) in Ioi 0,f (1 / y) / y=∫ (y:ℝ) in Ioi 0,f y / y:=by
  have:=integral_comp_rpow_Ioi (fun y ↦ f y / y) (p:=-1) (by simp)
  rw [<- this,setIntegral_congr_fun (by simp)]
  intro y hy
  have:(y:𝕂) ≠ 0:=(RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg,abs_one,rpow_neg_one,map_inv₀,div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul,RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]
lemma MeasureTheory.integral_comp_div_I0i_haar
    (f:ℝ -> 𝕂) {a:ℝ} (ha:0 < a) :
    ∫ (y:ℝ) in Ioi 0,f (a / y) / y=∫ (y:ℝ) in Ioi 0,f y / y:=by
  calc
    _=∫ (y:ℝ) in Ioi 0,f (a*y) / y:=?_
    _=_:=integral_comp_mul_left_I0i_haar f ha
  convert! (integral_comp_inv_I0i_haar fun y ↦ f (a*(1 / y))).symm using 4
  . rw [mul_one_div]
  . rw [one_div_one_div]
theorem Complex.ofReal_rpow {x:ℝ} (h:x > 0) (y:ℝ) :
    (((x:ℝ) ^ (y:ℝ)):ℝ)=(x:ℂ) ^ (y:ℂ):=by
  rw [rpow_def_of_pos h,ofReal_exp,ofReal_mul,Complex.ofReal_log h.le,
    Complex.cpow_def_of_ne_zero]
  simp only [ne_eq,ofReal_eq_zero,ne_of_gt h,not_false_eq_true]
@[simp]
lemma Function.support_abs {α:Type*} (f:α -> 𝕂) :
    (fun x ↦ ‖f x‖).support=f.support:=by
  simp only [support,ne_eq];simp_rw [norm_ne_zero_iff]
@[simp]
lemma Function.support_ofReal {f:ℝ -> ℝ} :
    (fun x ↦ ((f x):ℂ)).support=f.support:=by
  apply Function.support_comp_eq (g:=ofReal);simp
lemma Function.support_mul_subset_of_subset {s:Set ℝ} {f g:ℝ -> 𝕂}
    (fSupp:f.support ⊆ s):(f*g).support ⊆ s:=by
  simp_rw [support_mul',inter_subset,subset_union_of_subset_right fSupp]
lemma Function.support_of_along_fiber_subset_subset {α β M:Type*} [Zero M]
    {f:α × β -> M} {s:Set α} {t:Set β}
    (hx:∀ (y:β),(fun x ↦ f (x,y)).support ⊆ s)
    (hy:∀ (x:α),(fun y ↦ f (x,y)).support ⊆ t) :
    f.support ⊆ s ×ˢ t:=by
  intro ⟨x,y⟩ hxy
  constructor
  . exact hx y (by simp only [Function.mem_support,ne_eq] at hxy ⊢;exact hxy)
  . exact hy x (by simp only [Function.mem_support,ne_eq] at hxy ⊢;exact hxy)
lemma Function.support_deriv_subset_Icc {a b:ℝ} {f:ℝ -> 𝕂}
    (fSupp:f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b:=by
    have:=support_deriv_subset (f:=fun x ↦ f x)
    dsimp [tsupport] at this
    have:=subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this
lemma IntervalIntegral.integral_eq_integral_of_support_subset_Icc {a b:ℝ} {μ:Measure ℝ}
    [NullSingletonClass μ] {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:ℝ -> E} (h:f.support ⊆ Icc a b) :
    ∫ x in a..b,f x ∂μ=∫ x,f x ∂μ:=by
  rcases le_total a b with hab | hab
  . rw [intervalIntegral.integral_of_le hab,<- integral_Icc_eq_integral_Ioc,
    <- integral_indicator measurableSet_Icc,indicator_eq_self.2 h]
  . by_cases hab2:b=a
    . rw [hab2] at h ⊢
      simp only [intervalIntegral.integral_same]
      simp only [Icc_self] at h
      have:∫ (x:ℝ),f x ∂μ=∫ (x:ℝ) in {a},f x ∂μ:=by
        rw [ <- integral_indicator (by simp),indicator_eq_self.2 h]
      rw [this,integral_singleton];simp [Measure.real]
    . rw [Icc_eq_empty_iff.mpr <| by exact fun x ↦ hab2 <| le_antisymm hab x,subset_empty_iff,
          Function.support_eq_empty_iff] at h;simp [h]
lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ:Measure ℝ}
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t:Set ℝ} {f:ℝ -> E} (h:f.support ⊆ t) (ht:MeasurableSet t) :
    ∫ x in s,f x ∂μ=∫ x in s ∩ t,f x ∂μ:=by
  rw [<- setIntegral_indicator ht,indicator_eq_self.2 h]
lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ:Measure ℝ}
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s:Set ℝ} {f:ℝ -> E} (h:f.support ⊆ Icc a b) (hs:Icc a b ⊆ s) :
    ∫ x in s,f x ∂μ=∫ x in Icc a b,f x ∂μ:=by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]
lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C:ℝ}
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f:ℝ -> E} (hab:a ≤ b) (h:∀ x ∈ (Icc a b),‖f x‖ ≤ C) :
    ‖∫ x in a..b,f x‖ <= C * |b - a|:=by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx
lemma Filter.TendstoAtZero_of_support_in_Icc {a b:ℝ} (f:ℝ -> 𝕂) (ha:0 < a)
    (fSupp:f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0):=by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc;replace hc:=(mem_Ioo.mp hc).2
  have h:c ∉ Icc a b:=fun h ↦ by linarith [mem_Icc.mp h]
  convert! mt (Function.support_subset_iff.mp fSupp c) h;simp
lemma Filter.TendstoAtTop_of_support_in_Icc {a b:ℝ} (f:ℝ -> 𝕂)
    (fSupp:f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0):=by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc;rw [mem_Ioi] at hc
  have h:c ∉ Icc a b:=fun h ↦ by linarith [mem_Icc.mp h]
  convert! mt (Function.support_subset_iff.mp fSupp c) h;simp
lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b:ℝ} (f:ℝ -> 𝕂) (ha:0 < a)
    (fSupp:f.support ⊆ Set.Icc a b) :
    f =O[𝓝[>] 0] fun _ ↦ (0:ℝ):=by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith:(0:ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h,(mem_Ioo.mp hc).2]
lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b:ℝ} (f:ℝ -> 𝕂)
    (fSupp:f.support ⊆ Set.Icc a b) :
    f =O[atTop] fun _ ↦ (0:ℝ):=by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc;replace hc:=mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]
lemma deriv.ofReal_comp' {f:ℝ -> ℝ} :
    deriv (fun x:ℝ ↦ (f x:ℂ))=(fun x ↦ ((deriv f) x:ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp
lemma deriv.comp_ofReal' {e:ℂ -> ℂ} (hf:Differentiable ℂ e) :
    deriv (fun x:ℝ ↦ e x)=fun (x:ℝ) ↦ deriv e x :=
  funext fun _ ↦ deriv.comp_ofReal (hf.differentiableAt)
lemma PartialIntegration (f g:ℝ -> ℂ)
    (fDiff:DifferentiableOn ℝ f (Ioi 0))
    (gDiff:DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt:IntegrableOn (f*deriv g) (Ioi 0))
    (gDerivfInt:IntegrableOn (deriv f*g) (Ioi 0))
    (lim_at_zero:Tendsto (f*g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf:Tendsto (f*g) atTop (𝓝 0)) :
    ∫ x in Ioi 0,f x*deriv g x=-∫ x in Ioi 0,deriv f x*g x:=by
  simpa using! integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf
lemma PartialIntegration_of_support_in_Icc {a b:ℝ} (f g:ℝ -> ℂ) (ha:0 < a)
    (h:a <= b)
    (fSupp:f.support ⊆ Set.Icc a b)
    (fDiff:DifferentiableOn ℝ f (Ioi 0))
    (gDiff:DifferentiableOn ℝ g (Ioi 0))
    (fderivCont:ContinuousOn (deriv f) (Ioi 0))
    (gderivCont:ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0,f x*deriv g x=-∫ x in Ioi 0,deriv f x*g x:=by
  have Icc_sub:Icc a b ⊆ Ioi 0:=(Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp:=Function.support_deriv_subset_Icc fSupp
  have fgSupp:(f*g).support ⊆ Icc a b:=Function.support_mul_subset_of_subset fSupp
  have fDerivgInt:IntegrableOn (f*deriv g) (Ioi 0):=by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt:IntegrableOn (deriv f*g) (Ioi 0):=by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero:Tendsto (f*g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f*g) ha fgSupp
  have lim_at_inf:Tendsto (f*g) atTop (𝓝 0):=TendstoAtTop_of_support_in_Icc (f*g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf
public noncomputable def MellinConvolution (f g:ℝ -> 𝕂) (x:ℝ):𝕂 :=
  ∫ y in Ioi 0,f y*g (x / y) / y
lemma MellinConvolutionSymmetric (f g:ℝ -> 𝕂) {x:ℝ} (xpos:0 < x) :
    MellinConvolution f g x=MellinConvolution g f x:=by
  unfold MellinConvolution
  calc
    _=∫ y in Ioi 0,f (y*x)*g (1 / y) / y:=?_
    _=_:=?_
  . rw [<- integral_comp_mul_right_I0i_haar (fun y ↦ f y*g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  . convert! (integral_comp_inv_I0i_haar fun y ↦ f (y*x)*g (1 / y)).symm using 3
    rw [one_div_one_div,mul_comm,mul_comm_div,one_mul]
open Pointwise in
lemma support_MellinConvolution_subsets {f g:ℝ -> 𝕂} {A B:Set ℝ} (hf:f.support ⊆ A)
    (hg:g.support ⊆ B):(MellinConvolution f g).support ⊆ A*B:=by
  rw [Function.support_subset_iff'] at hf hg ⊢
  intro x hx
  unfold MellinConvolution
  simp only [Set.mem_mul,not_exists,not_and] at hx
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (by measurability)]
  intro y hy
  simp only [mem_Ioi] at hy
  simp only [Pi.zero_apply,div_eq_zero_iff,mul_eq_zero,map_eq_zero]
  left
  by_cases hyA:y ∈ A
  . right
    apply hg
    intro hxyB
    apply hx _ hyA _ hxyB
    field_simp
  . left
    apply hf _ hyA
open Pointwise in
lemma support_MellinConvolution (f g:ℝ -> 𝕂) :
    (MellinConvolution f g).support ⊆ f.support*g.support :=
  support_MellinConvolution_subsets subset_rfl subset_rfl
lemma MellinConvolutionTransform (f g:ℝ -> ℂ) (s:ℂ)
    (hf:IntegrableOn (fun x y ↦ f y*g (x / y) / (y:ℂ)*(x:ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    mellin (MellinConvolution f g) s=mellin f s*mellin g s:=by
  dsimp [mellin,MellinConvolution]
  set f₁:ℝ × ℝ -> ℂ :=
    fun ⟨x,y⟩ ↦ f y*g (x / y) / (y:ℂ)*(x:ℂ) ^ (s - 1)
  calc
    _=∫ (x:ℝ) in Ioi 0,∫ (y:ℝ) in Ioi 0,f₁ (x,y):=?_
    _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,f₁ (x,y) :=
        setIntegral_integral_swap _ hf
    _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
        f y*g (x / y) / ↑y*↑x ^ (s - 1):=rfl
    _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
        f y*g (x*y / y) / ↑y*↑(x*y) ^ (s - 1)*y:=?_
    _=∫ (y:ℝ) in Ioi 0,∫ (x:ℝ) in Ioi 0,
        f y*↑y ^ (s - 1)*(g x*↑x ^ (s - 1)):=?_
    _=∫ (y:ℝ) in Ioi 0,
        f y*↑y ^ (s - 1)*∫ (x:ℝ) in Ioi 0,g x*↑x ^ (s - 1):=?_
    _=_:=integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)];intro y hy;simp only [ofReal_mul])
  . simp only [integral_mul_const,f₁,mul_comm]
  . simp only [integral_mul_const]
    have:=integral_comp_mul_right_Ioi
      (fun x ↦ f y*g (x / y) / (y:ℂ)*(x:ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ:(y:ℂ) ≠ 0:=slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul,one_div,mul_zero,real_smul,ofReal_inv,field] at this ⊢
    rw [<- this]
    field_simp
    congr with x
    ring_nf
  . rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ:y ≠ 0:=ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ:(y:ℂ) ≠ 0:=by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  . apply integral_const_mul
  . congr <;> ext <;> ring
lemma mem_within_strip (σ₁ σ₂:ℝ) :
    {s:ℂ | σ₁ <= s.re /\ s.re <= σ₂} ∈
      𝓟 {s | σ₁ <= s.re /\ s.re <= σ₂} :=
  mem_principal_self _
lemma MellinOfPsi_aux {ν:ℝ -> ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2)
    {s:ℂ} (hs:s ≠ 0) :
    ∫ (x:ℝ) in Ioi 0,(ν x)*(x:ℂ) ^ (s - 1) =
    - (1 / s)*∫ (x:ℝ) in Ioi 0,(deriv ν x)*(x:ℂ) ^ s:=by
  let g (s:ℂ):=fun (x:ℝ)  ↦ x ^ s / s
  have gderiv {s:ℂ} (hs:s ≠ 0) {x: ℝ} (hx:x ∈ Ioi 0) :
      deriv (g s) x=x ^ (s - 1):=by
    have:=HasDerivAt.cpow_const (c:=s) (hasDerivAt_id (x:ℂ)) (Or.inl hx)
    simp_rw [mul_one,id_eq] at this
    rw [deriv_div_const,deriv.comp_ofReal (e:=fun x ↦ x ^ s)]
    . rw [this.deriv,mul_div_right_comm,div_self hs,one_mul]
    . apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv,this]
  calc
    _= ∫ (x:ℝ) in Ioi 0,↑(ν x)*deriv (@g s) x:=?_
    _=-∫ (x:ℝ) in Ioi 0,deriv (fun x ↦ ↑(ν x)) x*@g s x:=?_
    _=-∫ (x:ℝ) in Ioi 0,deriv ν x*@g s x:=?_
    _=-∫ (x:ℝ) in Ioi 0,deriv ν x*x ^ s / s:=by simp only [mul_div,g]
    _=_:=?_
  . rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  . apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a:=1 / 2) (b:=2) (by norm_num) (by norm_num)
    . simpa only [Function.support_subset_iff,ne_eq,ofReal_eq_zero]
    . exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    . refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e:=fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    . simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    . apply ContinuousOn.congr (f:=fun (x:ℝ) ↦ (x:ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  . congr;funext;congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  . simp only [neg_mul,neg_inj]
    conv => lhs;rhs;intro;rw [<- mul_one_div,mul_comm]
    rw [integral_const_mul]
lemma MellinOfPsi {ν:ℝ -> ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0,∀ (σ₁:ℝ) (_:0 < σ₁) (s:ℂ) (_:σ₁ ≤ s.re) (_:s.re ≤ 2),
    ‖mellin (fun x ↦ (ν x:ℂ)) s‖ <= C*‖s‖⁻¹:=by
  let f:=fun (x:ℝ) ↦ ‖deriv ν x‖
  have cont:ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a,_,max⟩:=isCompact_Icc.exists_isMaxOn (f:=f) (by norm_num) cont
  let σ₂:ℝ:=2
  let C:ℝ:=f a*2 ^ σ₂*(3 / 2)
  have mainBnd:∀ (σ₁:ℝ),0 < σ₁ -> ∀ (s:ℂ),σ₁ ≤ s.re -> s.re ≤ 2 ->
      ‖mellin (fun x ↦ (ν x:ℂ)) s‖ <= C*‖s‖⁻¹:=by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0:=fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin,f,MellinOfPsi_aux diffν suppν s_ne_zero,norm_mul,smul_eq_mul,mul_comm]
    gcongr
    . simp
    calc
      _ <= ∫ (x:ℝ) in Ioi 0,‖(deriv ν x*(x:ℂ) ^ s)‖:=?_
      _=∫ (x:ℝ) in Icc (1 / 2) 2,‖(deriv ν x*(x:ℂ) ^ s)‖:=?_
      _ <= ‖∫ (x:ℝ) in Icc (1 / 2) 2,‖(deriv ν x*(x:ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ <= _:=?_
    . simp_rw [norm_integral_le_integral_norm]
    . apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      . simp only [Function.support_abs,Function.support_mul,Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      . exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    . have:=intervalIntegral.norm_integral_le_of_norm_le_const' (C:=f a*2 ^ σ₂)
        (f:=fun x ↦ f x*‖(x:ℂ) ^ s‖) (a:=(1 / 2:ℝ)) ( b:=2) (by norm_num) ?_
      . simp only [Real.norm_eq_abs,norm_real,norm_mul] at this ⊢
        rwa [(by norm_num: |(2:ℝ) - 1 / 2|=3 / 2),
            intervalIntegral.integral_of_le (by norm_num),<- integral_Icc_eq_integral_Ioc] at this
      . intro x hx;
        have f_bound:=isMaxOn_iff.mp max x hx
        have pow_bound:‖(x:ℂ) ^ s‖ <= 2 ^ σ₂:=by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos:0 <= x:=by linarith [(mem_Icc.mp hx).1]
          have h:=rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith:0 <= s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg:0 <= C:=by
    have hh:=mainBnd 1 (by norm_num) ((3:ℂ) / 2) (by norm_num) (by norm_num)
    have hhh:0 <= ‖mellin (fun x ↦ (ν x:ℂ)) ((3:ℂ) / 2)‖:=by positivity
    have hhhh:0 < ‖(3:ℂ) / 2‖⁻¹:=by norm_num
    have:=hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero:C=0
  . refine ⟨1,by linarith,?_⟩
    intro ε εpos s hs₁ hs₂
    have:=mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero,zero_mul] at this
    have:0 <= 1*‖s‖⁻¹:=by positivity
    linarith
  . exact ⟨C,lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)),mainBnd⟩
public noncomputable def DeltaSpike (ν:ℝ -> ℝ) (ε:ℝ):ℝ -> ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε
lemma DeltaSpikeMass {ν:ℝ -> ℝ} (mass_one:∫ x in Ioi 0,ν x / x=1) {ε:ℝ}
    (εpos:0 < ε):∫ x in Ioi 0,((DeltaSpike ν ε) x) / x=1 :=
  calc
    _=∫ (x:ℝ) in Ioi 0,(|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))):=by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul,abs_of_pos (one_div_pos.mpr εpos)]
      symm;calc
        _=(ν (x ^ (1 / ε)) / x ^ (1 / ε))*x ^ (1 / ε - 1)*(1 / ε):=by ring
        _=_:=by rw [rpow_sub hx,rpow_one]
        _=(ν (x ^ (1 / ε)) / x ^ (1 / ε)*x ^ (1 / ε) / x)*(1/ ε):=by ring
        _=_:=by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _=(ν (x ^ (1 / ε)) / ε / x):=by ring
    _=1:=by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z),<- mass_one]
      simp only [ne_eq,div_eq_zero_iff,one_ne_zero,εpos.ne',or_self,not_false_eq_true]
lemma DeltaSpikeSupport_aux {ν:ℝ -> ℝ} {ε:ℝ} (εpos:0 < ε)
    (suppν:ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε):=by
  unfold DeltaSpike
  simp only [one_div,Function.support_subset_iff,ne_eq,ite_eq_left_iff,not_lt,div_eq_zero_iff,
    not_forall,exists_prop,mem_Icc,and_imp]
  intro x hx h;push Not at h
  have:=suppν <| Function.mem_support.mpr h.1
  simp only [one_div,mem_Icc] at this
  have hl:=(le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε,<- rpow_neg (by norm_num)] at hl
  refine ⟨hl,(rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num):0 <= (2:ℝ) ^ (-ε))]
lemma DeltaSpikeSupport' {ν:ℝ -> ℝ} {ε x:ℝ} (εpos:0 < ε) (xnonneg:0 <= x)
    (suppν:ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 -> x ∈ Icc (2 ^ (-ε)) (2 ^ ε):=by
  intro h
  have:(fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x=DeltaSpike ν ε x:=by
    simp [xnonneg]
  rw [<- this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h
lemma DeltaSpikeSupport {ν:ℝ -> ℝ} {ε x:ℝ} (εpos:0 < ε) (xnonneg:0 <= x)
    (suppν:ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) -> DeltaSpike ν ε x=0:=by
  contrapose!;exact DeltaSpikeSupport' εpos xnonneg suppν
lemma DeltaSpikeContinuous {ν:ℝ -> ℝ} {ε:ℝ} (εpos:0 < ε)
    (diffν:ContDiff ℝ 1 ν):Continuous (fun x ↦ DeltaSpike ν ε x):=by
  apply diffν.continuous.comp (g:=ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le
lemma DeltaSpikeOfRealContinuous {ν:ℝ -> ℝ} {ε:ℝ} (εpos:0 < ε)
    (diffν:ContDiff ℝ 1 ν):Continuous (fun x ↦ (DeltaSpike ν ε x:ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν
theorem MellinOfDeltaSpike (ν:ℝ -> ℝ) {ε:ℝ} (εpos:ε > 0) (s:ℂ) :
    mellin (fun x ↦ (DeltaSpike ν ε x:ℂ)) s=mellin (fun x ↦ (ν x:ℂ)) (ε*s):=by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const,mellin_comp_rpow (fun x ↦ (ν x:ℂ)),abs_of_nonneg (by positivity)]
  simp only [one_div,inv_inv,ofReal_inv,div_inv_eq_mul,real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf
lemma MellinOfDeltaSpikeAt1 (ν:ℝ -> ℝ) {ε:ℝ} (εpos:ε > 0) :
    mellin (fun x ↦ (DeltaSpike ν ε x:ℂ)) 1=mellin (fun x ↦ (ν x:ℂ)) ε:=by
  convert! MellinOfDeltaSpike ν εpos 1;simp [mul_one]
lemma MellinOfDeltaSpikeAt1_asymp {ν:ℝ -> ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one:∫ x in Set.Ioi 0,ν x / x=1) :
    (fun (ε:ℝ) ↦ (mellin (fun x ↦ (ν x:ℂ)) ε) - 1) =O[𝓝[>]0] id:=by
  have diff:DifferentiableWithinAt ℝ
      (fun (ε:ℝ) ↦ mellin (fun x ↦ (ν x:ℂ)) ε - 1) (Ioi 0) 0:=by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a:=1) (b:=-1) ?_ ?_ (by simp) ?_ (by simp)
    . apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have:=diffν.continuous;continuity
    . apply Asymptotics.IsBigO.trans_le (g':=fun _ ↦ (0:ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a:=1 / 2) (b:=2)
      rwa [ν.support_ofReal]
    . apply Asymptotics.IsBigO.trans_le (g':=fun _ ↦ (0:ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a:=1 / 2) (b:=2) (ha:=(by norm_num))
      rwa [ν.support_ofReal]
  have:=ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right,sub_zero] at this
  convert! this
  simp only [mellin,zero_sub,cpow_neg_one,smul_eq_mul]
  rw [<- ofReal_one,<- mass_one];convert! integral_ofReal.symm;field_simp;simp
lemma MellinOf1 (s:ℂ) (h:s.re > 0) :
    mellin ((fun x ↦ if 0 < x /\ x <= 1 then 1 else 0)) s=1 / s:=by
  convert! (hasMellin_one_Ioc h).right
  congr
public noncomputable def Smooth1 (ν:ℝ -> ℝ) (ε:ℝ):ℝ -> ℝ :=
  MellinConvolution (fun x ↦ if 0 < x /\ x <= 1 then 1 else 0) (DeltaSpike ν ε)
lemma Smooth1_def_ite {ν:ℝ -> ℝ} {ε x:ℝ} (xpos:0 < x) :
    Smooth1 ν ε x=MellinConvolution (fun x ↦ if 0 < x /\ x <= 1 then 1 else 0)
      (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x:=by
  unfold Smooth1
  rw [MellinConvolutionSymmetric _ _ xpos]
  conv => lhs;rw [MellinConvolutionSymmetric _ _ xpos]
  unfold MellinConvolution
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi]
  simp +contextual only [mem_Ioi,true_and,ite_mul,one_mul,zero_mul,RCLike.ofReal_real_eq_id,
    id_eq,mul_ite,mul_zero]
  intro y ypos
  rw [eq_comm,if_neg (by push Not;positivity)]
lemma Smooth1Properties_estimate {ε:ℝ} (εpos:0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2:=by
  apply (div_lt_iff₀' εpos).mpr
  have:1 - 1 / (2:ℝ) ^ ε=((2:ℝ) ^ ε - 1) / (2:ℝ) ^ ε:=by
    rw [sub_div,div_self (by positivity)]
  rw [<- Real.log_rpow (by norm_num),rpow_neg (by norm_num),inv_eq_one_div (2 ^ ε),this]
  set c:=(2:ℝ) ^ ε
  have hc:1 < c:=by
    rw [<- rpow_zero (2:ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f:=(fun x ↦ x*Real.log x - x)
  rw [(by simp [f]:-1=f 1),(by simp [f]:c*Real.log c - c=f c)]
  have mono: StrictMonoOn f <| Ici 1:=by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    . apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx;simp only [mem_Ici] at hx;simp only [id_eq,ne_eq];linarith
    . intro x hx;simp only [nonempty_Iio,interior_Ici',mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub,deriv_fun_mul,Real.deriv_log,deriv_id'',one_mul,mul_inv_cancel₀]
      . simp [log_pos hx]
      . linarith
      . simp only [differentiableAt_fun_id]
      . simp only [differentiableAt_log_iff,ne_eq];linarith
      . exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      . simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc
lemma Smooth1Properties_below_aux {x ε:ℝ} (hx:x <= 1 - Real.log 2*ε) (εpos:0 < ε) :
    x < 2 ^ (-ε):=by
  calc
    x <= 1 - Real.log 2*ε:=hx
    _ < 2 ^ (-ε):=?_
  rw [sub_lt_iff_lt_add,add_comm,<- sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos
lemma Smooth1Properties_below {ν:ℝ -> ℝ} (suppν:ν.support ⊆ Icc (1 / 2) 2)
    (mass_one:∫ x in Ioi 0,ν x / x=1) :
    ∃ (c:ℝ),0 < c /\ c=Real.log 2 /\
      ∀ (ε x) (_:0 < ε),0 < x -> x ≤ 1 - c*ε -> Smooth1 ν ε x=1:=by
  set c:=Real.log 2;use c
  refine ⟨log_pos (by norm_num),rfl,?_⟩
  intro ε x εpos xpos hx
  have hx2:=Smooth1Properties_below_aux hx εpos
  rewrite [<- DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _=∫ (y:ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y:=?_
    _=∫ (y:ℝ) in Ioi 0,DeltaSpike ν ε (x / y) / y:=?_
    _=_:=integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  . rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h:y <= 1 <;> simp [indicator,mem_Ioi.mp hy,h]
  . rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have:y ≠ 0:=by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self,mem_Ioc,not_and,not_le,div_eq_zero_iff,this,or_false]
    intro hy2;replace hy2:=hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    . simp only [mem_Icc,not_and,not_le];intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr;nlinarith:x / y < 2 ^ (-ε))]
    . rw [le_div_iff₀ (by linarith),zero_mul];exact xpos.le
lemma Smooth1Properties_above_aux {x ε:ℝ} (hx:1+(2*Real.log 2)*ε <= x)
    (hε:ε ∈ Ioo 0 1) :
    2 ^ ε < x:=by
  calc
    x >= 1+(2*Real.log 2)*ε:=hx
    _ > 2 ^ ε:=?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2*Real.log 2 > 2*(1 - 2 ^ (-ε)) / ε:=?_
    _ > 2 ^ ε*(1 - 2 ^ (-ε)) / ε:=?_
    _=(2 ^ ε - 1) / ε:=?_
  . field_simp
    exact Smooth1Properties_estimate hε.1
  . have:(2:ℝ) ^ ε < 2:=by
      nth_rewrite 1 [<- pow_one 2]
      convert! rpow_lt_rpow_of_exponent_lt (x:=2) (by norm_num) hε.2 <;> norm_num
    have pos: 0 < (1 - 2 ^ (-ε)) / ε:=by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      convert! rpow_lt_rpow_of_exponent_lt (x:=2) (by norm_num) (neg_lt_zero.mpr hε.1);norm_num
    have:=(mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  . have:(2:ℝ) ^ ε*(2:ℝ) ^ (-ε)=(2:ℝ) ^ (ε - ε):=by
      rw [<- rpow_add (by norm_num),add_neg_cancel,sub_self]
    conv => lhs;lhs;ring_nf;rhs;simp [this]
lemma Smooth1Properties_above_aux2 {x y ε:ℝ} (hε:ε ∈ Ioo 0 1) (hy:y ∈ Ioc 0 1)
  (hx2:2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε):=by
  obtain ⟨εpos,ε1⟩:=hε
  obtain ⟨ypos,y1⟩:=hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε):=?_
    _=2 / y ^ (1 / ε):=?_
    _ >= 2 / y:=?_
    _ >= 2:=?_
  . rw [gt_iff_lt,div_rpow,div_rpow,lt_div_iff₀,mul_comm_div,div_self,mul_one]
    <;> try positivity
    . exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    . exact LT.lt.le <| lt_trans (by positivity) hx2
  . rw [div_rpow,<- rpow_mul,mul_div_cancel₀ 1 <| ne_of_gt εpos,rpow_one] <;> positivity
  . have:y ^ (1 / ε) <= y:=by
      nth_rewrite 2 [<- rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos:0 < y ^ (1 / ε):=rpow_pos_of_pos ypos _
    rw [ge_iff_le,div_le_iff₀,div_mul_eq_mul_div,le_div_iff₀',mul_comm] <;> try linarith
  . rw [ge_iff_le,le_div_iff₀ <| ypos];exact (mul_le_iff_le_one_right zero_lt_two).mpr y1
lemma Smooth1Properties_above {ν:ℝ -> ℝ} (suppν:ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c:ℝ),0 < c /\ c=2*Real.log 2 /\
      ∀ (ε x) (_:ε ∈ Ioo 0 1),1+c*ε ≤ x -> Smooth1 ν ε x=0:=by
  set c:=2*Real.log 2;use c
  constructor
  . simp only [c,zero_lt_two,mul_pos_iff_of_pos_left];exact log_pos (by norm_num)
  constructor
  . rfl
  intro ε x hε hx
  have hx2:=Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul,one_mul,zero_mul,RCLike.ofReal_real_eq_id,id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos:=mem_Ioi.mp hy
  by_cases y1:y <= 1
  swap
  . simp [ypos,y1]
  simp only [mem_Ioi.mp hy,y1,and_self,↓reduceIte,div_eq_zero_iff];left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc,not_and,not_le]
  on_goal 2 =>
    suffices h:2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num):0 < (2:ℝ) ^ ε)]
  all_goals
  try intro
  have:x / y=((x / y) ^ (1 / ε)) ^ ε:=by
    rw [<- rpow_mul]
    simp only [one_div,inv_mul_cancel₀ (ne_of_gt hε.1),rpow_one]
    apply div_nonneg_iff.mpr;left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le,ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos,y1⟩ hx2
lemma DeltaSpikeNonNeg_of_NonNeg {ν:ℝ -> ℝ} (νnonneg:∀ x > 0,0 ≤ ν x)
     {x ε:ℝ} (xpos:0 < x) (εpos:0 < ε) :
    0 <= DeltaSpike ν ε x:=by
  dsimp [DeltaSpike]
  have:0 < x ^ (1 / ε):=by positivity
  have:0 <= ν (x ^ (1 / ε)):=νnonneg _ this
  positivity
lemma MellinConvNonNeg_of_NonNeg {f g:ℝ -> ℝ} (f_nonneg:∀ x > 0,0 ≤ f x)
    (g_nonneg:∀ x > 0,0 ≤ g x) {x:ℝ} (xpos:0 < x) :
    0 <= MellinConvolution f g x:=by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  . exact measurableSet_Ioi
  . intro y ypos;simp only [mem_Ioi] at ypos
    have:0 <= f y:=f_nonneg _ ypos
    have:0 < x / y:=by positivity
    have:0 <= g (x / y):=g_nonneg _ this
    positivity
lemma Smooth1Nonneg {ν:ℝ -> ℝ} (νnonneg:∀ x > 0,0 ≤ ν x) {ε x:ℝ}
    (xpos:0 < x) (εpos:0 < ε):0 <= Smooth1 ν ε x:=by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  . intro y hy;by_cases h:y <= 1 <;> simp [h,hy]
  . intro y ypos;exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos
lemma Smooth1LeOne_aux {x ε:ℝ} {ν:ℝ -> ℝ} (xpos:0 < x) (εpos:0 < ε)
    (mass_one:∫ x in Ioi 0,ν x / x=1) :
    ∫ (y:ℝ) in Ioi 0,ν ((x / y) ^ (1 / ε)) / ε / y=1:=by
    calc
      _=∫ (y:ℝ) in Ioi 0,(ν (y ^ (1 / ε)) / ε) / y:=?_
      _=∫ (y:ℝ) in Ioi 0,ν y / y:=?_
      _=1:=mass_one
    . have:=integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr;funext y;congr;field_simp [mul_comm]
    . have:=integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [<- this,abs_of_pos <| one_div_pos.mpr εpos]
      field_simp
lemma Smooth1LeOne {ν:ℝ -> ℝ} (νnonneg:∀ x > 0,0 ≤ ν x)
    (mass_one:∫ x in Ioi 0,ν x / x=1) {ε:ℝ} (εpos:0 < ε) {x:ℝ} (xpos:0 < x) :
    Smooth1 ν ε x <= 1:=by
  unfold Smooth1 MellinConvolution DeltaSpike
  have:=Smooth1LeOne_aux xpos εpos mass_one
  calc
    _=∫ (y:ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y*(ν ((x / y) ^ (1 / ε)) / ε / y):=?_
    _ <= ∫ (y:ℝ) in Ioi 0,(ν ((x / y) ^ (1 / ε)) / ε) / y:=?_
    _=1:=this
  . rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul,one_mul,zero_mul,RCLike.ofReal_real_eq_id,id_eq,mem_Ioc]
    intro y hy;aesop
  . refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    . refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have:(fun x ↦ if 0 < x /\ x <= 1 then 1 else 0) =
          indicator (Ioc 0 1) (1:ℝ -> ℝ):=by
        aesop
      simp only [mem_Ioc,this,measurableSet_Ioc,aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    . simp only [ite_mul,one_mul,zero_mul]
      intro y hy
      by_cases h:y <= 1
      . aesop
      field_simp
      simp only [mem_Ioc,h,and_false,↓reduceIte,one_div,mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      . apply νnonneg;exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      . positivity
lemma MellinOfSmooth1a {ν:ℝ -> ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Icc (1 / 2) 2)
    {ε:ℝ} (εpos:0 < ε) {s:ℂ} (hs:0 < s.re) :
    mellin (fun x ↦ (Smooth1 ν ε x:ℂ)) s =
      s⁻¹*mellin (fun x ↦ (ν x:ℂ)) (ε*s):=by
  let f':ℝ -> ℂ:=fun x ↦ DeltaSpike ν ε x
  let f:ℝ -> ℂ:=fun x ↦ DeltaSpike ν ε x / x
  let g:ℝ -> ℂ:=fun x ↦ if 0 < x /\ x <= 1 then 1 else 0
  let F:ℝ × ℝ -> ℂ:=Function.uncurry fun x y ↦ f y*g (x / y)*(x:ℂ) ^ (s - 1)
  let S:={⟨x,y⟩:ℝ × ℝ | 0 < x  /\ x <= y /\ 2 ^ (-ε) <= y /\ y <= 2 ^ ε}
  let F':ℝ × ℝ -> ℂ:=piecewise S (fun ⟨x,y⟩ ↦ f y*(x:ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx:=Ioc 0 ((2:ℝ) ^ ε)
  let Ty:=Icc ((2:ℝ) ^ (-ε)) ((2:ℝ) ^ ε)
  have Seq:S=(Tx ×ˢ Ty) ∩ {(x,y):ℝ × ℝ | x <= y}:=by
    ext ⟨x,y⟩;constructor
    . exact fun h ↦ ⟨⟨⟨h.1,le_trans h.2.1 h.2.2.2⟩,⟨h.2.2.1,h.2.2.2⟩⟩,h.2.1⟩
    . exact fun h ↦  ⟨h.1.1.1,⟨h.2,h.1.2.1,h.1.2.2⟩⟩
  have SsubI:S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1,lt_of_lt_of_le (by apply rpow_pos_of_pos;norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty:=by simp_rw [Seq,inter_subset_left]
  have Smeas:MeasurableSet S:=by
    rw [Seq];apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod,Tx,Ty]
  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0):=by
    apply IntegrableOn.congr_fun (f:=F') ?_ ?_ (by simp [measurableSet_prod]);swap
    . simp only [F,F',f,g,mul_ite,mul_one,mul_zero]
      intro ⟨x,y⟩ hz
      by_cases hS:⟨x,y⟩ ∈ S <;> simp only [hS,piecewise]
      <;> simp only [mem_prod,mem_Ioi,mem_setOf_eq,not_and,not_le,S] at hz hS
      . simp [div_pos hz.1 hz.2,(div_le_one hz.2).mpr hS.2.1]
      . by_cases hxy:x / y <= 1
        swap
        . simp [hxy]
        have hy:y ∉ Icc (2 ^ (-ε)) (2 ^ ε):=by
          simp only [mem_Icc,not_and,not_le];exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    . classical
      apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn,Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      . apply MeasureTheory.Measure.restrict_mono SsubT le_rfl
      have:volume.restrict (Tx ×ˢ Ty)=(volume.restrict Tx).prod (volume.restrict Ty):=by
        rw [Measure.prod_restrict,MeasureTheory.Measure.volume_eq_prod]
      conv => rw [this];lhs;intro;rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f:=fun x ↦ (x:ℂ) ^ (s - 1))
        (μ:=Measure.restrict volume Tx)
      . simp only [Tx]
        rw [<- IntegrableOn,integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        . simp [hs]
        . apply rpow_pos_of_pos (by norm_num)
      . apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        . exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        . exact continuous_ofReal.continuousOn
        . intro x hx;simp only [mem_Icc] at hx;simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num):(0:ℝ) < 2 ^ (-ε))]
  have:mellin (MellinConvolution g f') s=mellin g s*mellin f' s:=by
    rw [mul_comm,<- MellinConvolutionTransform f' g s
      (by convert! int_F using 1;simp only [f',F,f];field_simp)]
    dsimp [mellin];rw [setIntegral_congr_fun (by simp)]
    intro x hx;simp_rw [MellinConvolutionSymmetric _ _ <| mem_Ioi.mp hx]
  convert! this using 1
  . congr;funext x;convert! integral_ofReal.symm
    simp only [MellinConvolution,RCLike.ofReal_div,ite_mul,one_mul,zero_mul,@apply_ite ℝ ℂ,
      algebraMap.coe_zero,g];rfl
  . rw [MellinOf1 s hs,MellinOfDeltaSpike ν εpos s]
    simp
lemma MellinOfSmooth1b {ν:ℝ -> ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C:ℝ) (_:0 < C),∀ (σ₁:ℝ) (_:0 < σ₁)
    (s) (_:σ₁ <= s.re) (_:s.re <= 2) (ε:ℝ) (_:0 < ε) (_:ε < 1),
    ‖mellin (fun x ↦ (Smooth1 ν ε x:ℂ)) s‖ <= C*(ε*‖s‖ ^ 2)⁻¹:=by
  obtain ⟨C,Cpos,hC⟩:=MellinOfPsi diffν suppν
  refine ⟨C,Cpos,?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1:ε*σ₁ <= (ε*s).re:=by
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith
  have hh2:(ε*s).re <= 2:=by
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith
  calc
    ‖s⁻¹*mellin (fun x ↦ (ν x:ℂ)) (ε*s)‖ =
        ‖s⁻¹‖*‖mellin (fun x ↦ (ν x:ℂ)) (ε*s)‖:=by simp
    _                        <= ‖s⁻¹‖*(C*(ε*‖s‖)⁻¹):=by
      gcongr
      convert! hC (ε*σ₁) (by positivity) (ε*s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                       =C*(ε*‖s‖ ^ 2)⁻¹:=by
      simp only [norm_inv,mul_inv_rev]
      ring
lemma MellinOfSmooth1c {ν:ℝ -> ℝ} (diffν:ContDiff ℝ 1 ν)
    (suppν:ν.support ⊆ Icc (1 / 2) 2)
    (mass_one:∫ x in Ioi 0,ν x / x=1) :
    (fun ε ↦ mellin (fun x ↦ (Smooth1 ν ε x:ℂ)) 1 - 1) =O[𝓝[>]0] id:=by
  have h:=MellinOfDeltaSpikeAt1_asymp diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c,hc⟩:=h
  use c
  filter_upwards [hc,Ioo_mem_nhdsGT (by linarith:(0:ℝ) < 1)] with ε hε hε'
  rw [MellinOfSmooth1a diffν suppν hε'.1 (s:=1) (by norm_num)]
  simp only [inv_one,mul_one,one_mul,id_eq,Real.norm_eq_abs]
  exact hε
lemma Smooth1ContinuousAt {SmoothingF:ℝ -> ℝ}
    (diffSmoothingF:ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos:∀ x > 0,0 ≤ SmoothingF x)
    (suppSmoothingF:SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε:ℝ} (εpos:0 < ε) {y:ℝ} (ypos:0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y:=by
  apply ContinuousAt.congr
    (f:=(fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x /\ x <= 1 then 1 else 0) x)) _
  . filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound:=(fun x ↦ 2 ^ ε*DeltaSpike SmoothingF ε x))
  . filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    . apply Measurable.mul
      . exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      . apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s:=Ici x) (by measurability)
        ext a
        constructor
        . intro ha
          have apos:0 < a:=lt_of_lt_of_le hx ha
          constructor
          . exact div_pos hx apos
          . exact (div_le_one apos).mpr ha
        . intro ha
          have:0 < a:=(div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    . fun_prop
  . filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite,mul_one,mul_zero,RCLike.ofReal_real_eq_id,id_eq,norm_div,norm_eq_abs]
    by_cases! h:DeltaSpike SmoothingF ε t=0
    . simp [h]
    have:=DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg:0 <= DeltaSpike SmoothingF ε t:=by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ <= |DeltaSpike SmoothingF ε t| / |t|:=by
        gcongr
        . split_ifs with h
          . apply le_refl
          . exact dsnonneg
      _ <= _:=by
        rw [_root_.abs_of_nonneg dsnonneg,mul_comm,div_eq_mul_one_div,_root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        . convert! this.1 using 1
          rw [div_eq_iff (by positivity),<- rpow_add (by norm_num),neg_add_cancel,rpow_zero]
  . apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    . apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f:=DeltaSpike SmoothingF ε)
      . apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      . intro x hx
        have:x ∈ Ioi 0:=by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator,if_pos this]
    . unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq,ite_eq_right_iff,Classical.not_imp,mem_Icc,and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  . have:∀ᵐ (a:ℝ) ∂ volume.restrict (Ioi 0),a ≠ y:=by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability),this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have:(fun x_1 ↦ if 0 < x_1 / x /\ x_1 / x <= 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1:ℝ)):=by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right,div_le_one₀,hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx,ypos.ne',hx2.symm]
lemma Smooth1MellinConvergent {Ψ:ℝ -> ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
    (suppΨ:Ψ.support ⊆ Icc (1 / 2) 2) (hε:ε ∈ Ioo 0 1)
    (Ψnonneg:∀ x > 0,0 ≤ Ψ x) (mass_one:∫ x in Ioi 0,Ψ x / x=1)
    {s:ℂ} (hs:0 < s.re):MellinConvergent (fun x ↦ (Smooth1 Ψ ε x:ℂ)) s:=by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  . apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  . rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c,cpos,ceq,hc⟩:=Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1+c*ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero,norm_zero,neg_mul,one_mul,norm_eq_abs,abs_exp]
    bound
  . rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real,norm_eq_abs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx
lemma Smooth1MellinDifferentiable {Ψ:ℝ -> ℝ} {ε:ℝ} (diffΨ:ContDiff ℝ 1 Ψ)
    (suppΨ:Ψ.support ⊆ Icc (1 / 2) 2) (hε:ε ∈ Ioo 0 1)
    (Ψnonneg:∀ x > 0,0 ≤ Ψ x) (mass_one:∫ x in Ioi 0,Ψ x / x=1)
    {s:ℂ} (hs:0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x ↦ (Smooth1 Ψ ε x:ℂ))) s:=by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  . apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  . rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c,cpos,ceq,hc⟩:=Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1+c*ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero,norm_zero,neg_mul,one_mul,norm_eq_abs,abs_exp]
    bound
  . rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real,norm_eq_abs,neg_zero,rpow_zero,one_mem,CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx
end
section -- Erdos.Problem520.External.PNT.Mathlib.Algebra.Notation.Support
namespace Function
variable {α:Type*} [Zero α]
theorem support_id:support (id:α -> α)={0}ᶜ:=by
  ext;simp
theorem support_id' {α:Type*} [Zero α]:support (fun x:α ↦ x)={0}ᶜ :=
  support_id
end Function
end
section -- Erdos.Problem520.External.PNT.SmoothExistence
open MeasureTheory Set Real
open scoped ContDiff
lemma smooth_urysohn_support_Ioo {a b c d:ℝ} (h1:a < b) (h3:c < d) :
    ∃ Ψ:ℝ -> ℝ,(ContDiff ℝ ∞ Ψ) /\ (HasCompactSupport Ψ) /\
    Set.indicator (Set.Icc b c) 1 <= Ψ /\ Ψ <= Set.indicator (Set.Ioo a d) 1 /\
    (Function.support Ψ=Set.Ioo a d):=by
  have:=exists_contMDiff_zero_iff_one_iff_of_isClosed (n:=⊤)
    (modelWithCornersSelf ℝ ℝ) (s:=Set.Iic a ∪ Set.Ici d) (t:=Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left,Set.disjoint_iff,Set.subset_def,
        Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,Set.mem_empty_iff_false,
        and_imp,imp_false,not_le,Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ,hΨSmooth,hΨrange,hΨ0,hΨ1⟩:=this
  simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ici,Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff,mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth,?_,?_,?_,?_⟩
  . apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff,ne_eq,mem_Icc,<- hΨ0,not_or]
    bound
  . apply Set.indicator_le'
    . intro x hx
      rw [hΨ1 x |>.mp,Pi.one_apply]
      simpa using! hx
    . exact fun x _ ↦ (hΨrange x).1
  . intro x
    apply Set.le_indicator_apply
    . exact fun _ ↦ (hΨrange x).2
    . intro hx
      rw [<- hΨ0 x |>.mp]
      simpa [-not_and,mem_Ioo,not_and_or,not_lt] using! hx
  . ext x
    simp only [Function.mem_support,ne_eq,mem_Ioo,<- hΨ0,not_or,not_le]
lemma SmoothExistence :
    ∃ (ν:ℝ -> ℝ),(ContDiff ℝ ∞ ν) /\ (∀ x,0 ≤ ν x) /\
    ν.support ⊆ Icc (1 / 2) 2 /\ ∫ x in Ici 0,ν x / x=1:=by
  suffices h:∃ (ν:ℝ -> ℝ),(ContDiff ℝ ∞ ν) /\ (∀ x,0 ≤ ν x) /\
      ν.support ⊆ Set.Icc (1 / 2) 2 /\ 0 < ∫ x in Set.Ici 0,ν x / x by
    obtain ⟨ν,hν,hνnonneg,hνsupp,hνpos⟩:=h
    let c:=(∫ x in Ici 0,ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c,fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos),?_,?_⟩
    . rw [Function.support_div,Function.support_const (ne_of_lt hνpos).symm,inter_univ]
      convert! hνsupp
    . simp only [div_right_comm _ c _,integral_div c,div_self <| ne_of_gt hνpos,c]
  have:=smooth_urysohn_support_Ioo (a:=1 / 2) (b:=1) (c:=3 / 2) (d:=2)
    (by linarith) (by linarith)
  obtain ⟨ν,hνContDiff,_,hν0,hν1,hνSupport⟩:=this
  use ν,hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc,Pi.one_apply,Pi.le_def,mem_Ioo] at hν0 hν1
  simp only [hνSupport,subset_def,mem_Ioo,mem_Icc,and_imp]
  split_ands
  . exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  . exact fun y hy hy' ↦ ⟨by linarith,by linarith⟩
  . rw [integral_pos_iff_support_of_nonneg]
    . simp only [Function.support_div,measurableSet_Ici,Measure.restrict_apply',
        hνSupport,Function.support_id']
      have:(Ioo (1 / 2:ℝ) 2 ∩ {0}ᶜ ∩ Ici 0)=Ioo (1 / 2) 2:=by
        ext x
        simp only [one_div,mem_inter_iff,mem_Ioo,mem_compl_iff,mem_singleton_iff,mem_Ici]
        bound
      simp only [this,volume_Ioo,ENNReal.ofReal_pos,sub_pos,gt_iff_lt]
      linarith
    . simp_rw [Pi.le_def,Pi.zero_apply]
      intro y
      by_cases h:y ∈ Function.support ν
      . apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport,mem_Ioo] at h
        linarith [h.left]
      . simp only [Function.mem_support,ne_eq,not_not] at h
        simp [h]
    . have:(fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2:=by
        rw [Function.support_div,hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc,ne_eq,and_imp,id_eq]
      intros;linarith
end
section -- Erdos.Problem520.External.PNT.Fourier
open Complex
@[simp] lemma deriv_ofReal:deriv ofReal=fun _ => 1:=by
  ext x ;exact ((hasDerivAt_id x).ofReal_comp).deriv
end
section -- Erdos.Problem520.External.PNT.Mathlib.Analysis.SpecialFunctions.Log.Basic
open Filter Real
theorem Real.tendsto_pow_log_div_pow_atTop (a:ℝ) (b:ℝ) (ha:0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0):=by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end
section -- Erdos.Problem520.External.PNT.Rectangle
open Complex Set Topology
open scoped Interval
variable {z w:ℂ} {c:ℝ}
namespace Rectangle
lemma symm:Rectangle z w=Rectangle w z:=by
  simp [Rectangle,uIcc_comm]
lemma symm_re:Rectangle (w.re+z.im*I) (z.re+w.im*I)=Rectangle z w:=by
  simp [Rectangle,uIcc_comm]
end Rectangle
public def RectangleBorder (z w:ℂ):Set ℂ :=
  [[z.re,w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im,w.im]] ∪
    [[z.re,w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im,w.im]]
public def Square (p:ℂ) (c:ℝ):Set ℂ:=Rectangle (-c - c*I+p) (c+c*I+p)
lemma Square_apply (p:ℂ) (cpos:c > 0) :
    Square p c=Icc (-c+p.re) (c+p.re) ×ℂ Icc (-c+p.im) (c+p.im):=by
  rw [Square,Rectangle,uIcc_of_le (by simp;linarith),uIcc_of_le (by simp;linarith)]
  simp
@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t:Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t)=s ×ˢ t :=
  rfl
@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R:Type*} {S:Type*} [Semiring R]
    [Semiring S] {σ:R →+* S} {σ':S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M:Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂:Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e:M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm=e.symm :=
  rfl
lemma segment_reProdIm_segment_eq_convexHull (z w:ℂ) :
    [[z.re,w.re]] ×ℂ [[z.im,w.im]] =
      convexHull ℝ {z,z.re+w.im*I,w.re+z.im*I,w}:=by
  simp_rw [<- segment_eq_uIcc,<- convexHull_pair,<- convexHull_reProdIm,reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using! by tauto
lemma rectangle_in_convex {U:Set ℂ} (U_convex:Convex ℝ U) {z w:ℂ} (hz:z ∈ U)
    (hw:w ∈ U) (hzw:(z.re+w.im*I) ∈ U) (hwz:(w.re+z.im*I) ∈ U) :
    Rectangle z w ⊆ U:=by
  rw [Rectangle,segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex
lemma mem_Rect {z w:ℂ} (zRe_lt_wRe:z.re <= w.re) (zIm_lt_wIm:z.im <= w.im) (p:ℂ) :
    p ∈ Rectangle z w <->
      z.re <= p.re /\ p.re <= w.re /\ z.im <= p.im /\ p.im <= w.im:=by
  rw [Rectangle,uIcc_of_le zRe_lt_wRe,uIcc_of_le zIm_lt_wIm]
  exact and_assoc
lemma square_neg (p:ℂ) (c:ℝ):Square p (-c)=Square p c:=by
  simpa [Square] using! Rectangle.symm
theorem Set.left_not_mem_uIoo {a b:ℝ}:a ∉ Set.uIoo a b :=
  fun ⟨h1,h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
theorem Set.right_not_mem_uIoo {a b:ℝ}:b ∉ Set.uIoo a b :=
  fun ⟨h1,h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
theorem Set.ne_left_of_mem_uIoo {a b c:ℝ} (hc:c ∈ Set.uIoo a b):c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)
theorem Set.ne_right_of_mem_uIoo {a b c:ℝ} (hc:c ∈ Set.uIoo a b):c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)
lemma left_mem_rect (z w:ℂ):z ∈ Rectangle z w:=⟨left_mem_uIcc,left_mem_uIcc⟩
lemma right_mem_rect (z w:ℂ):w ∈ Rectangle z w:=⟨right_mem_uIcc,right_mem_uIcc⟩
lemma rect_subset_iff {z w z' w':ℂ} :
    Rectangle z' w' ⊆ Rectangle z w <-> z' ∈ Rectangle z w /\ w' ∈ Rectangle z w:=by
  use fun h ↦ ⟨h (left_mem_rect z' w'),h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge,hz're_le⟩,⟨hz'im_ge,hz'im_le⟩⟩,
    ⟨⟨hw're_ge,hw're_le⟩,⟨hw'im_ge,hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge,hxre_le⟩,⟨hxim_ge,hxim_le⟩⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  . exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  . exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  . exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  . exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)
lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃:ℝ} (x₀_le_x₁:x₀ <= x₁)
    (x₁_le_x₂:x₁ <= x₂) (x₂_le_x₃:x₂ <= x₃) (y₀_le_y₁:y₀ <= y₁)
    (y₁_le_y₂:y₁ <= y₂) (y₂_le_y₃:y₂ <= y₃) :
    Rectangle (x₁+y₁*I) (x₂+y₂*I) ⊆
      Rectangle (x₀+y₀*I) (x₃+y₃*I):=by
  rw [rect_subset_iff,mem_Rect,mem_Rect]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simpa using! by linarith
lemma RectSubRect' {z₀ z₁ z₂ z₃:ℂ} (x₀_le_x₁:z₀.re <= z₁.re)
    (x₁_le_x₂:z₁.re <= z₂.re) (x₂_le_x₃:z₂.re <= z₃.re)
    (y₀_le_y₁:z₀.im <= z₁.im) (y₁_le_y₂:z₁.im <= z₂.im)
    (y₂_le_y₃:z₂.im <= z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃:=by
  rw [<- re_add_im z₀,<- re_add_im z₁,<- re_add_im z₂,<- re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃
lemma rectangleBorder_subset_rectangle (z w:ℂ):RectangleBorder z w ⊆ Rectangle z w:=by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h:=hx
  . exact ⟨h.1,h.2 ▸ left_mem_uIcc⟩
  . exact ⟨h.1 ▸ left_mem_uIcc,h.2⟩
  . exact ⟨h.1,h.2 ▸ right_mem_uIcc⟩
  . exact ⟨h.1 ▸ right_mem_uIcc,h.2⟩
lemma rectangle_disjoint_singleton {z w p:ℂ}
    (h:(p.re < z.re /\ p.re < w.re) \/ (p.im < z.im /\ p.im < w.im) \/
      (z.re < p.re /\ w.re < p.re) \/ (z.im < p.im /\ w.im < p.im)) :
    Disjoint (Rectangle z w) {p}:=by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h:=h
  . exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  . exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  . exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  . exact Or.inr (notMem_uIcc_of_gt h.1 h.2)
lemma rectangleBorder_disjoint_singleton {z w p:ℂ}
    (h:p.re ≠ z.re /\ p.re ≠ w.re /\ p.im ≠ z.im /\ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p}:=by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder,Set.mem_union,not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2,fun hc ↦ h.1 hc.1⟩,fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p:ℂ}
    (hz:z₀.re <= z₁.re /\ z₁.re <= z₂.re /\ z₂.re <= z₃.re /\
      z₀.im <= z₁.im /\ z₁.im <= z₂.im /\ z₂.im <= z₃.im)
    (hp:(p.re < z₁.re /\ p.re < z₂.re) \/ (p.im < z₁.im /\ p.im < z₂.im) \/
      (z₁.re < p.re /\ z₂.re < p.re) \/ (z₁.im < p.im /\ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by apply RectSubRect' <;> tauto,rectangle_disjoint_singleton hp⟩
lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p:ℂ}
    (hz:z₀.re <= z₁.re /\ z₁.re <= z₂.re /\ z₂.re <= z₃.re /\
      z₀.im <= z₁.im /\ z₁.im <= z₂.im /\ z₂.im <= z₃.im)
    (hp:p.re ≠ z₁.re /\ p.re ≠ z₂.re /\ p.im ≠ z₁.im /\ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by apply RectSubRect' <;> tauto),
    rectangleBorder_disjoint_singleton hp⟩
lemma rectangle_mem_nhds_iff {z w p:ℂ} :
    Rectangle z w ∈ 𝓝 p <-> p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im):=by
  simp_rw [<- mem_interior_iff_mem_nhds,Rectangle,Complex.interior_reProdIm,uIoo,uIcc,
    interior_Icc]
lemma mapsTo_rectangle_left_re (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑z.re+↑y*I) [[z.im,w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp,by simp [hx]⟩
lemma mapsTo_rectangle_right_re (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑w.re+↑y*I) [[z.im,w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp,by simp [hx]⟩
lemma mapsTo_rectangle_left_im (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+z.im*I) [[z.re,w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx],by simp⟩
lemma mapsTo_rectangle_right_im (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+w.im*I) [[z.re,w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx],by simp⟩
lemma mapsTo_rectangleBorder_left_re (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑z.re+↑y*I) [[z.im,w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq,RectangleBorder]
lemma mapsTo_rectangleBorder_right_re (z w:ℂ) :
    MapsTo (fun (y:ℝ) => ↑w.re+↑y*I) [[z.im,w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq,RectangleBorder]
lemma mapsTo_rectangleBorder_left_im (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+z.im*I) [[z.re,w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq,RectangleBorder]
lemma mapsTo_rectangleBorder_right_im (z w:ℂ) :
    MapsTo (fun (x:ℝ) => ↑x+w.im*I) [[z.re,w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq,RectangleBorder]
lemma mapsTo_rectangle_left_re_NoP (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ RectangleBorder z w) :
    MapsTo (fun (y:ℝ) => ↑z.re+↑y*I) [[z.im,w.im]] (Rectangle z w \ {p}):=by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w,disjoint_singleton_right.mpr pNotOnBorder⟩
lemma mapsTo_rectangle_right_re_NoP (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ RectangleBorder z w) :
    MapsTo (fun (y:ℝ) => ↑w.re+↑y*I) [[z.im,w.im]] (Rectangle z w \ {p}):=by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w,disjoint_singleton_right.mpr pNotOnBorder⟩
lemma mapsTo_rectangle_left_im_NoP (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ RectangleBorder z w) :
    MapsTo (fun (x:ℝ) => ↑x+z.im*I) [[z.re,w.re]] (Rectangle z w \ {p}):=by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w,disjoint_singleton_right.mpr pNotOnBorder⟩
lemma mapsTo_rectangle_right_im_NoP (z w:ℂ) {p:ℂ}
    (pNotOnBorder:p ∉ RectangleBorder z w) :
    MapsTo (fun (x:ℝ) => ↑x+w.im*I) [[z.re,w.re]] (Rectangle z w \ {p}):=by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w,disjoint_singleton_right.mpr pNotOnBorder⟩
theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p:ℂ}
    (hp:Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w:=by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1:=rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1,Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2,Set.ne_right_of_mem_uIoo h1.2⟩
theorem Complex.nhds_hasBasis_square (p:ℂ):(𝓝 p).HasBasis (0 < ·) (Square p ·):=by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [<- nhds_prod_eq,Homeomorph.map_nhds_eq,Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  . intro;rfl
  . intros
    rw [<- uIcc_of_lt (by linarith),<- uIcc_of_lt (by linarith)]
    simpa [Square,Rectangle] using! by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _
lemma square_mem_nhds (p:ℂ) {c:ℝ} (hc:c ≠ 0) :
    Square p c ∈ 𝓝 p:=by
  wlog hc_pos:0 < c generalizing c with h
  . rw [<- square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos
lemma square_subset_square {p:ℂ} {c₁ c₂:ℝ} (hc₁:0 < c₁) (hc:c₁ <= c₂) :
    Square p c₁ ⊆ Square p c₂:=by
  apply RectSubRect' <;> simpa using! by linarith
lemma SmallSquareInRectangle {z w p:ℂ} (pInRectInterior:Rectangle z w ∈ nhds p) :
    ∀ᶠ (c:ℝ) in 𝓝[>]0,Square p c ⊆ Rectangle z w:=by
  obtain ⟨ε,hε0,hε⟩:=((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0,hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε
end
section -- Erdos.Problem520.External.PNT.ResidueCalcOnRectangles
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g:ℂ -> E} {z w p c A:ℂ}
  {x x₁ x₂ y y₁ y₂ σ:ℝ}
public noncomputable def HIntegral (f:ℂ -> E) (x₁ x₂ y:ℝ):E :=
    ∫ x in x₁..x₂,f (x+y*I)
public noncomputable def VIntegral (f:ℂ -> E) (x y₁ y₂:ℝ):E :=
    I • ∫ y in y₁..y₂,f (x+y*I)
public noncomputable def HIntegral' (f:ℂ -> E) (x₁ x₂ y:ℝ):E :=
    (1 / (2*π*I)) • HIntegral f x₁ x₂ y
public noncomputable def VIntegral' (f:ℂ -> E) (x y₁ y₂:ℝ):E :=
    (1 / (2*π*I)) • VIntegral f x y₁ y₂
lemma HIntegral_symm :
    HIntegral f x₁ x₂ y=-HIntegral f x₂ x₁ y:=integral_symm _ _
lemma VIntegral_symm :
    VIntegral f x y₁ y₂=-VIntegral f x y₂ y₁:=by
  simp_rw [VIntegral,integral_symm y₁ y₂,smul_neg,neg_neg]
public noncomputable def RectangleIntegral (f:ℂ -> E) (z w:ℂ):E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
public noncomputable abbrev RectangleIntegral' (f:ℂ -> E) (z w:ℂ):E :=
    (1 / (2*π*I)) • RectangleIntegral f z w
public noncomputable def UpperUIntegral (f:ℂ -> E) (σ σ' T:ℝ):E :=
    HIntegral f σ σ' T +
    I • (∫ y:ℝ in Ici T,f (σ'+y*I)) -
    I • (∫ y:ℝ in Ici T,f (σ+y*I))
public noncomputable def LowerUIntegral (f:ℂ -> E) (σ σ' T:ℝ):E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y:ℝ in Iic (-T),f (σ'+y*I)) +
    I • (∫ y:ℝ in Iic (-T),f (σ+y*I))
public noncomputable def VerticalIntegral (f:ℂ -> E) (σ:ℝ):E :=
    I • ∫ t:ℝ,f (σ+t*I)
public noncomputable abbrev VerticalIntegral' (f:ℂ -> E) (σ:ℝ):E :=
    (1 / (2*π*I)) • VerticalIntegral f σ
lemma verticalIntegral_split_three (a b:ℝ)
    (hf:Integrable (fun t:ℝ ↦ f (σ+t*I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a,f (σ+t*I))+VIntegral f σ a b +
      I • ∫ t in Ici b,f (σ+t*I):=by
  simp_rw [VerticalIntegral,VIntegral,<- smul_add]
  congr
  rw [<- integral_Iic_sub_Iic hf.restrict hf.restrict,add_sub_cancel,
    integral_Iic_eq_integral_Iio,integral_Iio_add_Ici hf.restrict hf.restrict]
lemma DiffVertRect_eq_UpperLowerUs {σ σ' T:ℝ}
    (f_int_σ:Integrable (fun (t:ℝ) ↦ f (σ+t*I)))
    (f_int_σ':Integrable (fun (t:ℝ) ↦ f (σ'+t*I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I*T) (σ'+I*T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T:=by
  rw [verticalIntegral_split_three (-T) T f_int_σ,verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral,UpperUIntegral,LowerUIntegral]
  simp only [sub_re,mul_re,I_re,add_re,ofReal_re,I_im,ofReal_im,sub_im,mul_im,add_im]
  ring_nf
  abel
public abbrev HolomorphicOn (f:ℂ -> E) (s:Set ℂ):Prop :=
    DifferentiableOn ℂ f s
theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s:Set ℂ} {c:ℂ} (hc:s ∈ nhds c)
    (hd:HolomorphicOn f (s \ {c}))
    (hb:BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g:ℂ -> E),
      HolomorphicOn g s /\ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h:z=c then (hz.2 h).elim
      else by simp [h]⟩
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U:Set ℂ} (f_holo:HolomorphicOn f U)
    (hU:Rectangle z w ⊆ U) :
    RectangleIntegral f z w=0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
theorem RectangleIntegral_congr (h:Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w=RectangleIntegral g z w:=by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_+I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  . exact Or.inl <| Or.inl <| Or.inl ⟨by simpa,by simp⟩
  . exact Or.inl <| Or.inr ⟨by simpa,by simp⟩
  . exact Or.inr ⟨by simp,by simpa⟩
  . exact Or.inl <| Or.inl <| Or.inr ⟨by simp,by simpa⟩
theorem RectangleIntegral'_congr (h:Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w=RectangleIntegral' g z w:=by
  rw [RectangleIntegral',RectangleIntegral_congr h]
theorem rectangleIntegral_symm (f:ℂ -> E) (z w:ℂ) :
    RectangleIntegral f z w=RectangleIntegral f w z:=by
  simp_rw [RectangleIntegral,HIntegral,VIntegral,intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im,sub_neg_eq_add,smul_neg,sub_neg_eq_add,
    <- sub_eq_add_neg,neg_add_eq_sub,sub_add_eq_add_sub]
theorem rectangleIntegral_symm_re (f:ℂ -> E) (z w:ℂ) :
    RectangleIntegral f (w.re+z.im*I) (z.re+w.im*I)=-RectangleIntegral f z w:=by
  simp only [RectangleIntegral,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,
    mul_one,sub_self,add_zero,add_im,mul_im,zero_add,neg_sub,<- sub_eq_zero,sub_zero]
  rw [HIntegral_symm (y:=z.im),HIntegral_symm (y:=w.im)]
  abel
public def RectangleBorderIntegrable (f:ℂ -> E) (z w:ℂ):Prop :=
    IntervalIntegrable (fun x => f (x+z.im*I)) volume z.re w.re /\
    IntervalIntegrable (fun x => f (x+w.im*I)) volume z.re w.re /\
    IntervalIntegrable (fun y => f (w.re+y*I)) volume z.im w.im /\
    IntervalIntegrable (fun y => f (z.re+y*I)) volume z.im w.im
theorem RectangleBorderIntegrable.add {f g:ℂ -> E}
    (hf:RectangleBorderIntegrable f z w) (hg:RectangleBorderIntegrable g z w) :
    RectangleIntegral (f+g) z w=RectangleIntegral f z w+RectangleIntegral g z w:=by
  dsimp [RectangleIntegral,HIntegral,VIntegral]
  have h₁:=intervalIntegral.integral_add hf.1 hg.1
  have h₂:=intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃:=intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄:=intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁,h₂,h₃,h₄];simp only [smul_add];abel
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf:ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf:ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))
omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf:ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder:p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w:=by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w,disjoint_singleton_right.mpr pNotOnBorder⟩
theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf:HolomorphicOn f (Rectangle z w \ {p})) (hp:Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)
theorem HolomorphicOn.rectangleBorderIntegrable (hf:HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w:=hf.continuousOn.rectangleBorderIntegrable
lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁:ℝ}
    (f_int_x₀_a_bot:IntervalIntegrable (fun x => f (↑x+↑y₀*I)) volume x₀ a)
    (f_int_a_x₁_bot:IntervalIntegrable (fun x => f (↑x+↑y₀*I)) volume a x₁)
    (f_int_x₀_a_top:IntervalIntegrable (fun x => f (↑x+↑y₁*I)) volume x₀ a)
    (f_int_a_x₁_top:IntervalIntegrable (fun x => f (↑x+↑y₁*I)) volume a x₁) :
    RectangleIntegral f (x₀+y₀*I) (x₁+y₁*I) =
      RectangleIntegral f (x₀+y₀*I) (a+y₁*I) +
      RectangleIntegral f (a+y₀*I) (x₁+y₁*I):=by
  dsimp [RectangleIntegral,HIntegral,VIntegral]
  simp only [add_zero,zero_add,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero]
  have h₁:=integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂:=integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  rw [<- h₁,<- h₂]
  abel
lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁:ℝ}
    (ha:a ∈ [[x₀,x₁]])
    (hf:RectangleBorderIntegrable f (↑x₀+↑y₀*I) (↑x₁+↑y₁*I)) :
    RectangleIntegral f (x₀+y₀*I) (x₁+y₁*I) =
      RectangleIntegral f (x₀+y₀*I) (a+y₁*I) +
      RectangleIntegral f (a+y₀*I) (x₁+y₁*I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using! hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using! hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using! hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using! hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁:ℝ}
    (f_int_y₀_b_left:IntervalIntegrable (fun y => f (x₀+y*I)) volume y₀ b)
    (f_int_b_y₁_left:IntervalIntegrable (fun y => f (x₀+y*I)) volume b y₁)
    (f_int_y₀_b_right:IntervalIntegrable (fun y => f (x₁+y*I)) volume y₀ b)
    (f_int_b_y₁_right:IntervalIntegrable (fun y => f (x₁+y*I)) volume b y₁) :
    RectangleIntegral f (x₀+y₀*I) (x₁+y₁*I) =
      RectangleIntegral f (x₀+y₀*I) (x₁+b*I) +
      RectangleIntegral f (x₀+b*I) (x₁+y₁*I):=by
  dsimp [RectangleIntegral,HIntegral,VIntegral]
  simp only [add_zero,zero_add,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero]
  have h₁:=integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂:=integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [<- h₁,<- h₂];simp only [smul_add];abel
lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁:ℝ}
    (hb:b ∈ [[y₀,y₁]])
    (hf:RectangleBorderIntegrable f (↑x₀+↑y₀*I) (↑x₁+↑y₁*I)) :
    RectangleIntegral f (x₀+y₀*I) (x₁+y₁*I) =
      RectangleIntegral f (x₀+y₀*I) (x₁+b*I) +
      RectangleIntegral f (x₀+b*I) (x₁+y₁*I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using! hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using! hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using! hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using! hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p:ℂ}
    (h_orientation:z₀.re <= z₃.re /\ z₀.im <= z₃.im /\
      z₁.re <= z₂.re /\ z₁.im <= z₂.im)
    (hp:Rectangle z₁ z₂ ∈ 𝓝 p) (hz:Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo:HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃=RectangleIntegral f z₁ z₂:=by
  obtain ⟨hz₀_re,hz₀_im,hz₁_re,hz₁_im⟩:=h_orientation
  have:=rect_subset_iff.mp hz
  rw [Rectangle,uIcc_of_le hz₀_re,uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,⟨_,_⟩,⟨_,_⟩⟩:=this
  obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_,_,_,_⟩:=show
      p.re < z₂.re /\ p.re < z₃.re /\ p.im < z₂.im /\ p.im < z₃.im from
    ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨_,_,_,_⟩:=show
      z₀.re < p.re /\ z₁.re < p.re /\ z₀.im < p.im /\ z₁.im < p.im from
    ⟨by linarith,by linarith,by linarith,by linarith⟩
  have fCont:=fHolo.continuousOn
  have hbot:RectangleBorderIntegrable f (↑z₀.re+↑z₀.im*I)
      (↑z₃.re+↑z₃.im*I):=?_
  have htop:RectangleBorderIntegrable f (↑z₀.re+↑z₁.im*I)
      (↑z₃.re+↑z₃.im*I):=?_
  have hleft:RectangleBorderIntegrable f (↑z₀.re+↑z₁.im*I)
      (↑z₃.re+↑z₂.im*I):=?_
  have hright:RectangleBorderIntegrable f (↑z₁.re+↑z₁.im*I)
      (↑z₃.re+↑z₂.im*I):=?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    . simp_all
    . simpa using! ⟨by linarith,by linarith,by linarith,by linarith⟩
  }
  have hbot':z₁.im ∈ [[z₀.im,z₃.im]]:=?_
  have htop':z₂.im ∈ [[z₁.im,z₃.im]]:=?_
  have hleft':z₁.re ∈ [[z₀.re,z₃.re]]:=?_
  have hright':z₂.re ∈ [[z₁.re,z₃.re]]:=?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'':Rectangle (↑z₀.re+↑z₀.im*I) (↑z₃.re+↑z₁.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  have htop'':Rectangle (↑z₀.re+↑z₂.im*I) (↑z₃.re+↑z₃.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  have hleft'':Rectangle (↑z₀.re+↑z₁.im*I) (↑z₁.re+↑z₂.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  have hright'':Rectangle (↑z₂.re+↑z₁.im*I) (↑z₃.re+↑z₂.im*I) ⊆
    Rectangle z₀ z₃ \ {p}:=?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁:=RectangleIntegralVSplit' hbot' hbot
  have h₂:=fHolo.vanishesOnRectangle hbot''
  have h₃:=RectangleIntegralVSplit' htop' htop
  have h₄:=fHolo.vanishesOnRectangle htop''
  have h₅:=RectangleIntegralHSplit' hleft' hleft
  have h₆:=fHolo.vanishesOnRectangle hleft''
  have h₇:=RectangleIntegralHSplit' hright' hright
  have h₈:=fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  abel
lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p:ℂ}
    (zRe_lt_wRe:z.re <= w.re) (zIm_lt_wIm:z.im <= w.im)
    (hp:Rectangle z w ∈ 𝓝 p) (fHolo:HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c:ℝ) in 𝓝[>]0,
      RectangleIntegral f z w=RectangleIntegral f (-c - I*c+p) (c+I*c+p):=by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,SmallSquareInRectangle hp]
  intro c ⟨cpos,_⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo
lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p:ℂ}
    (zRe_le_wRe:z.re <= w.re) (zIm_le_wIm:z.im <= w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (fHolo:HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c:ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w=RectangleIntegral' f (-c - I*c+p) (c+I*c+p):=by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral',h]
theorem ResidueTheoremAtOrigin_aux1c (a b:ℝ) :
    let f:ℝ -> ℂ:=fun y => (y+I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem ResidueTheoremAtOrigin_aux1c' (a b:ℝ) :
    let f:ℝ -> ℂ:=fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem ResidueTheoremAtOrigin_aux2c (a b:ℝ) :
    let f:ℝ -> ℂ:=fun y => (1+y*I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem ResidueTheoremAtOrigin_aux2c' (a b:ℝ) :
    let f:ℝ -> ℂ:=fun y => (-1+y*I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable
theorem RectangleIntegral.const_smul (f:ℂ -> E) (z w c:ℂ) :
    RectangleIntegral (fun s => c • f s) z w=c • RectangleIntegral f z w:=by
  simp [RectangleIntegral,HIntegral,VIntegral,smul_add,smul_sub,smul_smul,mul_comm]
theorem RectangleIntegral.const_mul' (f:ℂ -> E) (z w c:ℂ) :
    RectangleIntegral' (fun s => c • f s) z w=c • RectangleIntegral' f z w:=by
  simp [RectangleIntegral',RectangleIntegral.const_smul,smul_smul]
  ring_nf
theorem RectangleIntegral.translate (f:ℂ -> E) (z w p:ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w=RectangleIntegral f (z - p) (w - p):=by
  simp_rw [RectangleIntegral,HIntegral,VIntegral,sub_re,sub_im,
    <- intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
theorem RectangleIntegral.translate' (f:ℂ -> E) (z w p:ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w=RectangleIntegral' f (z - p) (w - p):=by
  simp_rw [RectangleIntegral',RectangleIntegral.translate]
lemma Complex.inv_re_add_im:(x+y*I)⁻¹=(x - I*y) / (x ^ 2+y ^ 2):=by
  rw [Complex.inv_def,div_eq_mul_inv]
  congr <;> simp [conj_ofReal,normSq] <;> ring
lemma sq_add_sq_ne_zero (hy:y ≠ 0):x ^ 2+y ^ 2 ≠ 0:=by
  linarith [sq_nonneg x,sq_pos_iff.mpr hy]
lemma continuous_self_div_sq_add_sq (hy:y ≠ 0) :
    Continuous fun x => x / (x ^ 2+y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)
lemma integral_self_div_sq_add_sq (hy:y ≠ 0) :
    ∫ x in x₁..x₂,x / (x ^ 2+y ^ 2) =
    Real.log (x₂ ^ 2+y ^ 2) / 2 - Real.log (x₁ ^ 2+y ^ 2) / 2:=by
  let f (x:ℝ):ℝ:=Real.log (x ^ 2+y ^ 2) / 2
  have e1 {x}:=HasDerivAt.add_const (y ^ 2) (by simpa using! hasDerivAt_pow 2 x)
  have e2 {x}:HasDerivAt f (x / (x ^ 2+y ^ 2)) x:=by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3:deriv f=fun x => x / (x ^ 2+y ^ 2):=funext (fun _ => e2.deriv)
  have e4:Continuous (deriv f):=by simpa only [e3] using! continuous_self_div_sq_add_sq hy
  simp_rw [<- e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)
lemma integral_const_div_sq_add_sq (hy:y ≠ 0) :
    ∫ x in x₁..x₂,y / (x ^ 2+y ^ 2)=Real.arctan (x₂ / y) - Real.arctan (x₁ / y):=by
  nth_rewrite 1 [<- div_mul_cancel₀ x₁ hy,<- div_mul_cancel₀ x₂ hy]
  simp_rw [<- mul_integral_comp_mul_right,<- intervalIntegral.integral_const_mul,
    <- integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring
lemma integral_const_div_self_add_im (hy:y ≠ 0) :
    ∫ x:ℝ in x₁..x₂,A / (x+y*I) =
    A*(Real.log (x₂ ^ 2+y ^ 2) / 2 - Real.log (x₁ ^ 2+y ^ 2) / 2) -
    A*I*(Real.arctan (x₂ / y) - Real.arctan (x₁ / y)):=by
  have e1 {x:ℝ}:A / (x+y*I)=A*x / (x ^ 2+y ^ 2) - A*I*y / (x ^ 2+y ^ 2):=by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2:IntervalIntegrable (fun x ↦ A*x / (x ^ 2+y ^ 2)) volume x₁ x₂:=by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3:IntervalIntegrable (fun x ↦ A*I*y / (x ^ 2+y ^ 2)) volume x₁ x₂:=by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1),integral_sub e2 e3,mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy,integral_const_div_sq_add_sq hy]
lemma integral_const_div_re_add_self (hx:x ≠ 0) :
    ∫ y:ℝ in y₁..y₂,A / (x+y*I) =
    A / I*(Real.log (y₂ ^ 2+(-x) ^ 2) / 2 - Real.log (y₁ ^ 2+(-x) ^ 2) / 2) -
    A / I*I*(Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)):=by
  have l1 {y:ℝ}:A / (x+y*I)=A / I / (y+↑(-x)*I):=by
    have e1:x+y*I ≠ 0:=by
      contrapose! hx
      simpa using! congr_arg re hx
    have e2:y+I*↑(-x) ≠ 0:=by
      contrapose! hx
      simpa using! congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2:-x ≠ 0:=by rwa [neg_ne_zero]
  simp_rw [l1,integral_const_div_self_add_im l2]
lemma ResidueTheoremAtOrigin' {z w c:ℂ}
    (h1:z.re < 0) (h2:z.im < 0) (h3:0 < w.re) (h4:0 < w.im) :
    RectangleIntegral (fun s => c / s) z w=2*I*π*c:=by
  simp only [RectangleIntegral,HIntegral,VIntegral,smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne,integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne,integral_const_div_self_add_im h4.ne.symm]
  have l1:z.im*w.re⁻¹=(w.re*z.im⁻¹)⁻¹:=by group
  have l3:=arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4:w.im*z.re⁻¹=(z.re*w.im⁻¹)⁻¹:=by group
  have l6:=arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1:z.im*z.re⁻¹=(z.re*z.im⁻¹)⁻¹:=by group
  have r3:=arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4:w.im*w.re⁻¹=(w.re*w.im⁻¹)⁻¹:=by group
  have r6:=arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div,inv_I,mul_neg,neg_mul,I_sq,neg_neg,arctan_neg,ofReal_neg,
    sub_neg_eq_add]
  rw [l1,l3,l4,l6,r1,r3,r4,r6]
  ring_nf
  simp only [I_sq,ofReal_sub,ofReal_mul,ofReal_ofNat,ofReal_div,ofReal_neg,ofReal_one]
  ring_nf
theorem ResidueTheoremInRectangle
    (zRe_le_wRe:z.re <= w.re) (zIm_le_wIm:z.im <= w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w=c:=by
  simp only [rectangle_mem_nhds_iff,uIoo_of_le zRe_le_wRe,uIoo_of_le zIm_le_wIm,
    mem_reProdIm,mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate',RectangleIntegral']
  have:1 / (2*↑π*I)*(2*I*↑π*c)=c:=by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]
lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1+I)=1:=by
  rw [RectangleIntegral',ResidueTheoremAtOrigin']
  all_goals simp [field]
lemma ResidueTheoremOnRectangleWithSimplePole {f g:ℂ -> ℂ} {z w p A:ℂ}
    (zRe_le_wRe:z.re <= w.re) (zIm_le_wIm:z.im <= w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (gHolo:HolomorphicOn g (Rectangle z w))
    (principalPart:Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w=A:=by
  have principalPart':Set.EqOn f (g+(fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply,<- principalPart hs,Pi.sub_apply,sub_add_cancel]
  have:Set.EqOn f (g+(fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1:RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2:HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}):=by
    apply DifferentiableOn.mono (t:={p}ᶜ)
    . apply DifferentiableOn.div
      . exact differentiableOn_const _
      . exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      . exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    . rintro s ⟨_,hs⟩
      exact hs
  have t3:RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral',RectangleBorderIntegrable.add t1 t3,smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl),smul_zero,zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior
lemma IsBigO_to_BddAbove {f:ℂ -> ℂ} {p:ℂ}
    (f_near_p:f =O[𝓝[≠] p] (1:ℂ -> ℂ)) :
    ∃ U ∈ 𝓝 p,BddAbove (norm ∘ f '' (U \ {p})):=by
  simp only [isBigO_iff,Pi.one_apply,one_mem,CStarRing.norm_of_mem_unitary,mul_one] at f_near_p
  obtain ⟨c,hc⟩:=f_near_p
  dsimp [Filter.Eventually,nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U,hU,⟨U_is_open,p_in_U⟩⟩:=mem_nhds_iff.mp hc
  use U
  constructor
  . exact IsOpen.mem_nhds U_is_open p_in_U
  . refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply,mem_image,Set.mem_sdiff,mem_singleton_iff] at hy
    obtain ⟨x,⟨x_in_U,x_not_p⟩,fxy⟩:=hy
    rw [<- fxy]
    simpa [x_not_p] using! hU x_in_U
theorem BddAbove_on_rectangle_of_bdd_near {z w p:ℂ} {f:ℂ -> ℂ}
    (f_cont:ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p:f =O[𝓝[≠] p] (1:ℂ -> ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})):=by
  obtain ⟨V,V_in_nhds,V_prop⟩:=IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W,W_subset,W_open,p_in_W⟩:=V_in_nhds
  set U:=Rectangle z w
  have:U \ {p}=(U \ W) ∪ ((U ∩ W) \ {p}):=by
    ext x
    simp only [Set.mem_sdiff,mem_singleton_iff,mem_union,mem_inter_iff]
    constructor
    . intro ⟨xu,x_not_p⟩
      tauto
    . intro h
      rcases h with ⟨h1,h2⟩ | ⟨⟨h1,h2⟩,h3⟩
      . refine ⟨h1,?_⟩
        intro h
        rw [<- h] at p_in_W
        exact h2 p_in_W
      . tauto
  rw [this,image_union]
  apply BddAbove.union
  . apply IsCompact.bddAbove_image
    . apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    . apply f_cont.norm.mono
      apply sdiff_subset_sdiff_right
      simpa
  . exact V_prop.mono
      (image_mono <| sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)
theorem ResidueTheoremOnRectangleWithSimplePole' {f:ℂ -> ℂ} {z w p A:ℂ}
    (zRe_le_wRe:z.re <= w.re) (zIm_le_wIm:z.im <= w.im)
    (pInRectInterior:Rectangle z w ∈ 𝓝 p) (fHolo:HolomorphicOn f (Rectangle z w \ {p}))
    (near_p:(f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1:ℂ -> ℂ)) :
    RectangleIntegral' f z w=A:=by
  set g:=f - (fun s ↦ A / (s - p))
  have gHolo:HolomorphicOn g (Rectangle z w \ {p}):=by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have:s - p ≠ 0:=sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have:=BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h,⟨hHolo,hEq⟩⟩:=existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
end
section -- Erdos.Problem520.External.PNT.ZetaBounds
open Complex Topology Filter Interval Set Asymptotics
lemma div_cpow_eq_cpow_neg (a x s:ℂ):a / x ^ s=a*x ^ (-s):=by
  rw [div_eq_mul_inv,cpow_neg]
lemma one_div_cpow_eq_cpow_neg (x s:ℂ):1 / x ^ s=x ^ (-s):=by
  convert! div_cpow_eq_cpow_neg 1 x s using 1;simp
lemma div_rpow_eq_rpow_neg (a x s:ℝ) (hx:0 <= x):a / x ^ s=a*x ^ (-s):=by
  rw [div_eq_mul_inv,Real.rpow_neg hx]
lemma div_rpow_neg_eq_rpow_div {x y s:ℝ} (hx:0 <= x) (hy:0 <= y) :
    x ^ (-s) / y ^ (-s)=(y / x) ^ s:=by
  rw [div_eq_mul_inv,Real.rpow_neg hx,Real.rpow_neg hy,Real.div_rpow hy hx];field_simp
lemma div_rpow_eq_rpow_div_neg {x y s:ℝ} (hx:0 <= x) (hy:0 <= y) :
    x ^ s / y ^ s=(y / x) ^ (-s):=by
  convert! div_rpow_neg_eq_rpow_div (s:=-s) hx hy using 1;simp only [neg_neg]
theorem ResidueOfTendsTo {f:ℂ -> ℂ} {p:ℂ} {U:Set ℂ}
    (hU:U ∈ 𝓝 p)
    (hf:HolomorphicOn f (U \ {p}))
    {A:ℂ}
    (h_limit:Tendsto (fun s ↦ (s - p)*f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A*(s - p)⁻¹) '' (V \ {p})):=by
  have h_event:∀ᶠ s in 𝓝[≠] p,‖(s - p)*f s - A‖ < 1:=by
    simp_rw [<- dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p,s ≠ p -> ‖(s - p)*f s - A‖ < 1:=by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀,hV₀_mem,hV₀_prop⟩
  have h_bound :
      ∀ s,s ∈ V₀ \ {p} -> ‖(s - p)*f s‖ ≤ ‖A‖+1:=by
    intro s hs
    rcases hs with ⟨hV₀,hsne⟩
    calc ‖(s - p)*f s‖=‖((s - p)*f s - A)+A‖:=by
          ring_nf
        _ <= ‖(s - p)*f s - A‖+‖A‖:=norm_add_le ((s - p)*f s - A) A
        _ <= 1+‖A‖:=add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _=‖A‖+1:=add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p)*f s) '' (V₀ \ {p})):=by
    refine ⟨‖A‖+1,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact h_bound s hs
  set W:Set ℂ:=V₀ ∩ U with hW_def
  have hW_mem:(W:Set ℂ) ∈ 𝓝 p:=inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀:(W \ {p}) ⊆ (V₀ \ {p}):=by
    intro z hz;exact ⟨hz.1.1,hz.2⟩
  have h_prod_holo:HolomorphicOn (fun z ↦ (z - p)*f z) (W \ {p}):=by
    have h_id:HolomorphicOn (fun z:ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW:HolomorphicOn f (W \ {p}):=by
      apply hf.mono
      exact sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W:BddAbove (norm ∘ (fun s ↦ (s - p)*f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  obtain ⟨g,hg_holo,hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p)*f z:=by
    have hW_diff_mem:(W \ {p}:Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA:Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW:p ∈ W:=by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g:ContinuousAt g p:=by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp:Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq:g p=A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q:ℂ -> ℂ:=fun z ↦ (g z - A) / (z - p)
  have h_deriv:HasDerivAt g (deriv g p) p:=by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit:Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)):=by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub,smul_eq_mul,inv_mul_eq_div,g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q:∀ᶠ z in 𝓝[≠] p,‖q z - deriv g p‖ < 1:=by
    simp_rw [<- dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds:∀ᶠ z in 𝓝 p,z ≠ p -> ‖q z - deriv g p‖ < 1:=by
    simpa using! (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁,hV₁_mem,hV₁_prop⟩
  have h_q_bound :
      ∀ z,z ∈ V₁ \ {p} -> ‖q z‖ ≤ ‖deriv g p‖+1:=by
    intro z hz
    rcases hz with ⟨hV₁,hz_ne⟩
    calc ‖q z‖=‖(q z - deriv g p)+(deriv g p)‖:=by
          ring_nf
        _ <= ‖q z - deriv g p‖+‖deriv g p‖:=norm_add_le (q z - deriv g p) (deriv g p)
        _ <= 1+‖deriv g p‖ :=add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _=‖deriv g p‖+1:=add_comm 1 ‖deriv g p‖
  have h_eq_diff :
      EqOn (fun z ↦ f z - A*(z - p)⁻¹) q (W \ {p}):=by
    intro z hz
    simp only
    have hz_ne:(z - p) ≠ 0:=sub_ne_zero.mpr hz.2
    have hgz:g z=(z - p)*f z:=by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz,q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖+1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2,hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW,z_ne_p⟩
  simp only [Pi.sub_apply,Pi.one_apply,one_mem,CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁,z_ne_p⟩
theorem analyticAt_riemannZeta {s:ℂ} (s_ne_one:s ≠ 1) :
  AnalyticAt ℂ riemannZeta s:=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz
  exact differentiableAt_riemannZeta hz
theorem differentiableAt_deriv_riemannZeta {s:ℂ} (s_ne_one:s ≠ 1) :
    DifferentiableAt ℂ (deriv riemannZeta) s:=by
  exact (analyticAt_riemannZeta s_ne_one).deriv.differentiableAt
theorem riemannZetaResidue :
    ∃ U ∈ 𝓝 1,BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})):=by
  have zeta_holc:HolomorphicOn riemannZeta (univ \ {1}):=by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert! ResidueOfTendsTo univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem deriv_eqOn_of_eqOn_punctured (f g:ℂ -> ℂ) (U:Set ℂ) (p:ℂ)
    (hU_open:IsOpen U)
    (h_eq:EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}):=by
  intro x hx
  have hx_in_U:x ∈ U:=hx.1
  have hx_ne_p:x ≠ p:=hx.2
  have h_eq_nhds:∀ᶠ y in 𝓝 x,f y=g y:=by
    rw [eventually_nhds_iff]
    use U \ {p}
    exact ⟨h_eq,hU_open.sdiff isClosed_singleton,hx⟩
  exact EventuallyEq.deriv_eq h_eq_nhds
theorem analytic_deriv_bounded_near_point
    (f:ℂ -> ℂ) {U:Set ℂ} {p:ℂ} (hU:IsOpen U) (hp:p ∈ U) (hf:HolomorphicOn f U) :
    (deriv f) =O[𝓝[≠] p] (1:ℂ -> ℂ):=by
  have U_in_filter:U ∈ 𝓝 p:=by
    exact IsOpen.mem_nhds hU hp
  have T:=(analyticOn_iff_differentiableOn hU).mpr hf
  have T2:ContDiffOn ℂ 1 f U :=
      DifferentiableOn.contDiffOn hf hU
  have T3:ContinuousOn (fun x ↦ ((deriv f) x)) U:=by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4:=T3.continuousAt U_in_filter
  have T5:(deriv f) =O[𝓝 p] (1:ℂ -> ℂ) :=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left
theorem derivative_const_plus_product {g:ℂ -> ℂ} (A p x:ℂ) (hg:DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A)+g*fun s ↦ s - p) x=deriv g x*(x - p)+g x:=by
    have h_eq:((fun _ ↦ A)+g*fun s ↦ s - p)=fun s ↦ A+g s*(s - p):=by rfl
    rw [h_eq]
    rw [deriv_const_add',
      deriv_fun_mul hg (differentiableAt_fun_id.fun_sub (differentiableAt_const p))]
    simp
theorem diff_translation (p:ℂ):deriv (fun x => x - p)=fun _ => 1:=by
  ext x
  simp [deriv_id'',deriv_const]
lemma deriv_inv_sub {x p:ℂ} (hp:x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x= -((x - p) ^ 2)⁻¹:=by
  let inv_x:=fun (x:ℂ) ↦ x⁻¹
  let trans_x:=fun x ↦ x - p
  let T:(inv_x ∘ trans_x)=fun x ↦ (x - p)⁻¹ :=by rfl
  rw [<- T,deriv_comp,deriv_inv',diff_translation]
  . simp [trans_x]
  . have:=sub_ne_zero_of_ne hp
    fun_prop (disch:=assumption)
  . fun_prop
theorem deriv_f_minus_A_inv_sub_clean (f:ℂ -> ℂ) (A x p:ℂ)
    (hf:DifferentiableAt ℂ f x) (hp:x ≠ p) :
    deriv (f  - (fun z ↦ A*(z - p)⁻¹)) x=deriv f x+A*((x - p) ^ 2)⁻¹:=by
  have h1:DifferentiableAt ℂ (fun z => (z - p)⁻¹) x:=by
    apply DifferentiableAt.inv (by fun_prop)
    rwa [sub_ne_zero]
  rw [deriv_sub hf (DifferentiableAt.const_mul h1 A),deriv_const_mul A h1,deriv_inv_sub hp]
  ring
theorem nonZeroOfBddAbove {f:ℂ -> ℂ} {p:ℂ} {U:Set ℂ}
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A*(s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p,IsOpen V /\ ∀ s ∈ V \ {p},f s ≠ 0:=by
  have h_decomp:∀ s,f s=(f s - A*(s - p)⁻¹)+A*(s - p)⁻¹:=by
    intro s
    ring
  obtain ⟨M,hM⟩:=f_near_p
  have A_norm_pos:0 < ‖A‖:=norm_pos_iff.mpr A_ne_zero
  let δ:=‖A‖ / (‖M‖+1)
  have δ_pos:0 < δ:=by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  obtain ⟨V,hV_open,hV_mem,hV_sub⟩:∃ V,IsOpen V /\ p ∈ V /\ V ⊆ U ∩ Metric.ball p δ:=by
    obtain ⟨W,hW_sub,hW_open,hW_mem⟩:=mem_nhds_iff.mp U_in_nhds
    let V:=W ∩ Metric.ball p δ
    have VNp:V ∈ 𝓝 p:=(𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V,IsOpen.inter hW_open Metric.isOpen_ball,mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V,mem_nhds_iff.mpr ⟨V,subset_refl V,hV_open,hV_mem⟩,hV_open
  intro s hs
  have hs_in_U:s ∈ U:=hV_sub hs.1 |>.1
  have hs_near_p:dist s p < δ:=hV_sub hs.1 |>.2
  have hs_ne_p:s ≠ p:=hs.2
  rw [h_decomp s]
  have bound_first:‖f s - A*(s - p)⁻¹‖ <= M:=by
    apply hM
    exact ⟨s,⟨hs_in_U,hs_ne_p⟩,rfl⟩
  have large_second:‖M‖+1 < ‖A*(s - p)⁻¹‖:=by
    rw [norm_mul,norm_inv,<- div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm,<- lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  by_contra h_zero
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero,norm_neg] at bound_first
  have:‖M‖+1 < ‖M‖:=(lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this
theorem logDerivResidue' {f:ℂ -> ℂ} {p:ℂ} {U:Set ℂ}
    (U_is_open:IsOpen U)
    (non_zero:∀ x ∈ U \ {p},f x ≠ 0)
    (holc:HolomorphicOn f (U \ {p}))
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A*(s - p)⁻¹) '' (U \ {p}))) :
    (deriv f*f⁻¹+(fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ -> ℂ):=by
  have simpleHolo:HolomorphicOn (fun s ↦ A / (s - p)) (U \ {p}):=by
    apply DifferentiableOn.mono (t:={p}ᶜ)
    . apply DifferentiableOn.div
      . exact differentiableOn_const _
      . exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      . exact fun x hx => by rw [sub_ne_zero];exact hx
    . rintro s ⟨_,hs⟩ ;exact hs
  have f_minus_pole_is_holomorphic:HolomorphicOn (f - (fun s ↦ A*(s - p)⁻¹)) (U \ {p}):=by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo
  let ⟨g,⟨g_is_holomorphic,g_is_f_minus_pole⟩⟩:=existsDifferentiableOn_of_bddAbove
    U_in_nhds f_minus_pole_is_holomorphic f_near_p
  let h:=(fun _ ↦ A)+g*(fun (s:ℂ) ↦ (s - p))
  have linear_is_holomorphic:HolomorphicOn (fun (s:ℂ ) ↦ (s - p)) U:=by
    exact DifferentiableOn.sub_const differentiableOn_id p
  have h_is_holomorphic:HolomorphicOn h U:=by
    have T:=DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T
  have h_continuous:ContinuousOn h U :=
    by exact DifferentiableOn.continuousOn h_is_holomorphic
  have deriv_h_identity:∀x ∈ (U \ {p}),(deriv h) x=f x+(deriv f x)*(x - p):=by
    intro x x_in_u_not_p
    have x_in_u:x ∈ U:=by exact mem_of_mem_sdiff x_in_u_not_p
    have x_not_p:x ≠ p:=by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    have weird:U ∈ 𝓝 x:=by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)
    rw [derivative_const_plus_product,<- g_is_f_minus_pole x_in_u_not_p,
      <- deriv_eqOn_of_eqOn_punctured _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      deriv_f_minus_A_inv_sub_clean]
    . simp only [Pi.sub_apply]
      have:=sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    . apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    . exact x_not_p
    . exact g_is_holomorphic.differentiableAt weird
  have h_identity:∀x ∈ (U \ {p}),h x=(f x)*(x - p) :=by
    intro x x_in_u_not_p
    have hyp_x_not_p:x ≠ p:=by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h,Pi.add_apply,Pi.mul_apply]
    rw [<- g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h :
      EqOn (deriv f*f⁻¹+fun s ↦ (s - p)⁻¹) ((deriv h)*h⁻¹) (U \ {p}):=by
    simp only [Set.mem_sdiff,mem_singleton_iff,ne_eq,and_imp,Function.comp_apply,Pi.sub_apply,
      DifferentiableOn.sub_iff_right,differentiableOn_const,DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p:x ≠ p:=by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u:x ∈ U:=by exact mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p,h_identity _ x_in_u x_not_p]
    field_simp [sub_ne_zero.mpr x_not_p,non_zero x (x_in_u) x_not_p]
    ring
  have h_inv_bounded :
      h⁻¹ =O[𝓝[≠] p] (1:ℂ -> ℂ):=by
    have:ContinuousAt h⁻¹ p:=by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h,A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left
  have h_deriv_bounded :
        (deriv h) =O[𝓝[≠] p] (1:ℂ -> ℂ) :=
          analytic_deriv_bounded_near_point h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic
  have h_log_deriv_bounded :
    ((deriv h)*h⁻¹) =O[𝓝[≠] p] (1:ℂ -> ℂ) :=by
      have T:=Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T
  have u_not_p_in_filter:U \ {p} ∈ 𝓝[≠] p:=by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T:=Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded
theorem logDerivResidue {f:ℂ -> ℂ} {p:ℂ} {U:Set ℂ}
    (non_zero:∀ x ∈ U \ {p},f x ≠ 0)
    (holc:HolomorphicOn f (U \ {p}))
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A*(s - p)⁻¹) '' (U \ {p}))) :
    (deriv f*f⁻¹+(fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ -> ℂ) :=
    by
      let ⟨U',⟨a,b,c⟩⟩:=mem_nhds_iff.mp U_in_nhds
      have W:(U' \ {p}) ⊆ U':=by
        exact sdiff_subset
      have T:(U' \ {p}) ⊆ (U \ {p}):=by
        exact sdiff_subset_sdiff a (subset_refl _)
      refine logDerivResidue' b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      . intro x hyp_x
        exact non_zero x <| T hyp_x
      . exact DifferentiableOn.mono holc T
      . exact (f_near_p.mono (image_mono (sdiff_subset_sdiff a (subset_refl _))))
lemma BddAbove_to_IsBigO {f:ℂ -> ℂ} {p:ℂ}
    {U:Set ℂ} (hU:U ∈ 𝓝 p) (bdd:BddAbove (norm ∘ f '' (U \ {p}))) :
    f =O[𝓝[≠] p] (1:ℂ -> ℂ) :=by
  dsimp [BddAbove,upperBounds] at bdd
  rcases bdd with ⟨C,hC⟩
  have h:∀ x ∈ U \ {p},‖f x‖ ≤ C:=by
    intro x hx
    have fx_is_norm:‖f x‖ ∈ norm ∘ f ''(U \ {p}):=by
      exact ⟨x,hx,rfl⟩
    exact hC fx_is_norm
  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff,mem_singleton_iff,and_imp,mem_compl_iff,Pi.one_apply,one_mem,
    CStarRing.norm_of_mem_unitary,mul_one] at h ⊢
  filter_upwards [hU] using h
theorem logDerivResidue'' {f:ℂ -> ℂ} {p:ℂ} {U:Set ℂ}
    (non_zero:∀ x ∈ U \ {p},f x ≠ 0)
    (holc:HolomorphicOn f (U \ {p}))
    (U_in_nhds:U ∈ 𝓝 p) {A:ℂ} (A_ne_zero:A ≠ 0)
    (f_near_p:BddAbove (norm ∘ (f - fun s ↦ A*(s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p,BddAbove (norm ∘ (deriv f*f⁻¹+(fun s ↦ (s - p)⁻¹)) '' (V \ {p})):=by
  apply IsBigO_to_BddAbove
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem ResidueMult {f g:ℂ -> ℂ} {p:ℂ} {U:Set ℂ}
    (g_holc:HolomorphicOn g U) (U_in_nhds:U ∈ 𝓝 p) {A:ℂ}
    (f_near_p:(f - (fun s ↦ A*(s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ -> ℂ)) :
    (f*g - (fun s ↦ A*g p*(s - p)⁻¹)) =O[𝓝[≠] p] (1:ℂ -> ℂ):=by
  have:(f*g - fun s ↦ A*g p*(s - p)⁻¹)
      = (f - A • fun s ↦ (s - p)⁻¹)*g+fun s ↦ (A*(g s - g p) / (s - p)):=by
    ext;simp;ring
  rw[this]
  have p_in_U:p ∈ U:=mem_of_mem_nhds U_in_nhds
  refine Asymptotics.IsBigO.add ?_ ?_
  . rw[<- mul_one (1:ℂ -> ℂ)]
    refine Asymptotics.IsBigO.mul f_near_p ?_
    have g_cont:ContinuousAt g p:=by
      exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
    have:=g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono this inf_le_left
  .
    suffices (fun s ↦ A*((s - p)⁻¹*(g s - g p))) =O[𝓝[≠] p] 1 by
      convert! this using 2
      rw[div_eq_mul_inv]
      ring
    apply Asymptotics.IsBigO.const_mul_left
    have g_diff:HasDerivAt g (deriv g p) p :=
        (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at g_diff
    apply Asymptotics.IsLittleO.isBigO at g_diff
    have:(fun x' ↦ deriv g p*(x' - p)) =O[𝓝 p] fun x' ↦ x' - p:=by
      apply Asymptotics.IsBigO.const_mul_left
      exact Asymptotics.isBigO_refl (fun x ↦ x - p) (𝓝 p)
    have h1:=g_diff.add this
    have h2:(fun x ↦ g x - g p) =O[𝓝 p] fun x' ↦ x' - p:=by
      convert! h1 using 2
      simp
      ring
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
    . filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff,mem_singleton_iff] at hx
      exact inv_ne_zero (sub_ne_zero.mpr hx)
    . simp only [div_inv_eq_mul]
      refine Asymptotics.IsBigO.mono ?_ inf_le_left
      simpa
theorem riemannZetaLogDerivResidue :
    ∃ U ∈ 𝓝 1,BddAbove (norm ∘ (-((deriv riemannZeta) / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})):=by
  obtain ⟨U,U_in_nhds,hU⟩:=riemannZetaResidue
  have hU':BddAbove (norm ∘ (riemannZeta - fun s ↦ 1*(s - 1)⁻¹) '' (U \ {1})):=by
    simp only [Function.comp_apply,Pi.sub_apply,one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds,V_is_open,hV⟩:=nonZeroOfBddAbove U_in_nhds one_ne_zero hU'
  let W:=V ∩ interior U
  have hW:∀ s ∈ W \ {1},riemannZeta s ≠ 0:=by
    intro s hs
    have s_in_V_diff:s ∈ V \ {1}:=⟨hs.1.1,hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc: HolomorphicOn riemannZeta (W \ {1}):=by
    intro y hy
    simp only [Set.mem_sdiff,mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds:W ∈ 𝓝 1:=by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have:=logDerivResidue'' hW ζ_holc W_in_nhds one_ne_zero
  have HW:BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})):=by
    obtain ⟨c,hc⟩:=bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x,x_in_W,fxy⟩
    apply hc
    exact ⟨x,⟨interior_subset x_in_W.1.2,x_in_W.2⟩,fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a,‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖=‖(deriv riemannZeta a / riemannZeta a)+(a - 1)⁻¹‖:=by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a)+(a - 1)⁻¹)‖:=by ring_nf
       _=‖(deriv riemannZeta a / riemannZeta a)+(a - 1)⁻¹‖:=by rw [norm_neg]
  simp only [Function.comp_apply,Pi.sub_apply] at hU
  simp only [Function.comp_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply,aux]
  apply this HW
theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1:ℂ -> ℂ):=by
  obtain ⟨U,hU,bdd⟩:=riemannZetaLogDerivResidue
  convert! BddAbove_to_IsBigO hU bdd using 2
  rw [neg_div]
public noncomputable def riemannZeta0 (N:ℕ) (s:ℂ):ℂ :=
  (∑ n ∈ Finset.range (N+1),1 / (n:ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s)+(- N ^ (-s)) / 2
      + s*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ (s+1)
lemma riemannZeta0_apply (N:ℕ) (s:ℂ):riemannZeta0 N s =
    (∑ n ∈ Finset.range (N+1),1 / (n:ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s)+(- N ^ (-s)) / 2
      + s*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1))):=by
  simp_rw [riemannZeta0,div_cpow_eq_cpow_neg];ring
lemma Real.differentiableAt_cpow_const_of_ne (s:ℂ) {x:ℝ} (xpos:0 < x) :
    DifferentiableAt ℝ (fun (x:ℝ) ↦ (x:ℂ) ^ s) x:=by
  apply DifferentiableAt.comp_ofReal (e:=fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s:ℂ} {x:ℝ} (x_ne:x ≠ 0) :
    1 / (x:ℂ) ^ s=(x:ℂ) ^ (-s):=by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [<- cpow_add _ _ <| mod_cast x_ne,neg_add_cancel,cpow_zero]
lemma ContDiffOn.hasDeriv_deriv {φ:ℝ -> ℂ} {s:Set ℝ} (φDiff:ContDiffOn ℝ 1 φ s) {x:ℝ}
    (x_in_s:s ∈ nhds x):HasDerivAt φ (deriv φ x) x :=
  (ContDiffAt.hasStrictDerivAt (φDiff.contDiffAt x_in_s) (by simp)).hasDerivAt
lemma ContDiffOn.continuousOn_deriv {φ:ℝ -> ℂ} {a b:ℝ}
    (φDiff:ContDiffOn ℝ 1 φ (uIoo a b)) :
    ContinuousOn (deriv φ) (uIoo a b):=by
  apply ContDiffOn.continuousOn (𝕜:=ℝ) (n:=0)
  exact (fun h ↦ ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).1 h).2.2) φDiff
lemma LinearDerivative_ofReal (x:ℝ) (a b:ℂ):HasDerivAt (fun (t:ℝ) ↦ a*t+b) a x:=by
  refine HasDerivAt.add_const b ?_
  convert! (ContinuousLinearMap.hasDerivAt Complex.ofRealCLM).const_mul a using 1;simp
lemma sum_eq_int_deriv_aux2 {φ:ℝ -> ℂ} {a b:ℝ} (c:ℂ)
    (φDiff:∀ x ∈ [[a,b]],HasDerivAt φ (deriv φ x) x)
    (derivφCont:ContinuousOn (deriv φ) [[a,b]]) :
    ∫ (x:ℝ) in a..b,(c - x)*deriv φ x =
      (c - b)*φ b - (c - a)*φ a+∫ (x:ℝ) in a..b,φ x:=by
  set u:=fun (x:ℝ) ↦ c - x
  set u':=fun (x:ℝ) ↦ (-1:ℂ)
  have hu:∀ x ∈ uIcc a b,HasDerivAt u (u' x) x:=by
    exact fun x _ ↦ by convert! LinearDerivative_ofReal x (-1:ℂ) c;ring
  have hu':IntervalIntegrable u' MeasureTheory.volume a b:=by
    apply Continuous.intervalIntegrable;continuity
  have hv':IntervalIntegrable (deriv φ) MeasureTheory.volume a b :=
    derivφCont.intervalIntegrable
  convert! intervalIntegral.integral_mul_deriv_eq_deriv_mul hu φDiff hu' hv' using 1;simp [u,u']
lemma integrability_aux₀ {a b:ℝ} :
    ∀ᵐ (x:ℝ) ∂ MeasureTheory.Measure.restrict MeasureTheory.volume [[a,b]],
      ‖(⌊x⌋:ℂ)‖ <= max ‖a‖ ‖b‖+1:=by
  apply (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
  refine MeasureTheory.ae_of_all _ (fun x hx ↦ ?_)
  simp only [inf_le_iff,le_sup_iff,mem_Icc] at hx
  simp only [norm_intCast,Real.norm_eq_abs]
  have:|x| <= max |a| |b|:=by
    obtain x_ge_a | x_ge_b:=hx.1 <;> obtain x_le_a | x_le_b:=hx.2
    . rw [(by linarith:x=a)];apply le_max_left
    . apply abs_le_max_abs_abs x_ge_a x_le_b
    . rw [max_comm];apply abs_le_max_abs_abs x_ge_b x_le_a
    . rw [(by linarith:x=b)];apply le_max_right
  obtain hx | hx:=abs_cases x
  . rw [_root_.abs_of_nonneg <| by exact_mod_cast Int.floor_nonneg.mpr hx.2]
    apply le_trans (Int.floor_le x) <| le_trans (hx.1 ▸ this) (by simp)
  . rw [_root_.abs_of_nonpos <| by exact_mod_cast Int.floor_nonpos hx.2.le]
    linarith [(Int.lt_floor_add_one x).le]
lemma integrability_aux₁ {a b:ℝ} :
    IntervalIntegrable (fun (x:ℝ) ↦ (⌊x⌋:ℂ)) MeasureTheory.volume a b:=by
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded ?_ ?_ integrability_aux₀
  . simp only [Real.volume_interval,ne_eq,ENNReal.ofReal_ne_top,not_false_eq_true]
  . apply Measurable.aestronglyMeasurable
    apply Measurable.comp (by exact fun ⦃t⦄ _ ↦ trivial) Int.measurable_floor
lemma integrability_aux₂ {a b:ℝ} :
    IntervalIntegrable (fun (x:ℝ) ↦ (1:ℂ) / 2 - x) MeasureTheory.volume a b :=
  Continuous.continuousOn (by continuity) |>.intervalIntegrable
lemma integrability_aux {a b:ℝ} :
    IntervalIntegrable (fun (x:ℝ) ↦ (⌊x⌋:ℂ)+1 / 2 - x) MeasureTheory.volume a b:=by
  convert! integrability_aux₁.add integrability_aux₂ using 2;ring
lemma Finset_coe_Nat_Int (f:ℤ -> ℂ) (m n:ℕ) :
    (∑ x ∈ Finset.Ioc m n,f x)=∑ x ∈ Finset.Ioc (m:ℤ) n,f x:=by
  apply Finset.sum_nbij (i:=(fun (x:ℕ) ↦ (x:ℤ))) ?_ ?_ ?_ fun _ _ ↦ rfl
  . intro x hx;simp only [Finset.mem_Ioc,Nat.cast_lt,Nat.cast_le] at hx ⊢;exact hx
  . intro x₁ _ x₂ _ h;simp only [Nat.cast_inj] at h;exact h
  . intro x hx
    simp only [Finset.coe_Ioc,mem_image,mem_Ioc] at hx ⊢
    lift x to ℕ using (by linarith);exact ⟨x,by exact_mod_cast hx,rfl⟩
lemma sum_eq_int_deriv {φ:ℝ -> ℂ} {a b:ℝ} (apos:0 <= a) (a_lt_b:a < b)
    (φDiff:∀ x ∈ [[a,b]],HasDerivAt φ (deriv φ x) x)
    (derivφCont:ContinuousOn (deriv φ) [[a,b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋,φ n =
      (∫ x in a..b,φ x)+(⌊b⌋+1 / 2 - b)*φ b - (⌊a⌋+1 / 2 - a)*φ a
        - ∫ x in a..b,(⌊x⌋+1 / 2 - x)*deriv φ x:=by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  have:MeasureTheory.IntegrableOn (deriv φ) (Icc a b):=by
    apply intervalIntegrable_iff_integrableOn_Icc_of_le a_lt_b.le |>.mp
    exact ContinuousOn.intervalIntegrable derivφCont
  have:=sum_mul_eq_sub_sub_integral_mul (c:=fun _ ↦ 1) apos a_lt_b.le
    (fun x hx ↦ (φDiff x hx).differentiableAt) this
  simp only [mul_one,Finset.sum_const,Nat.card_Icc,tsub_zero,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at this
  have coe :=Finset_coe_Nat_Int (fun n ↦ φ n) ⌊a⌋₊ ⌊b⌋₊
  rw [Int.natCast_floor_eq_floor apos,Int.natCast_floor_eq_floor (by linarith)] at coe
  rw [<- coe]
  convert! this using 1
  rw [<- intervalIntegral.integral_of_le a_lt_b.le]
  rw [<- Int.natCast_floor_eq_floor apos,<- Int.natCast_floor_eq_floor (by linarith)]
  have:=by
    calc ∫ (t:ℝ) in a..b,deriv φ t*(↑⌊t⌋₊+1)
      _=∫ (t:ℝ) in a..b,((↑⌊t⌋+1 / 2 - t)*deriv φ t - (-1/2 - t)*deriv φ t):=by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le a_lt_b.le] at hx
        beta_reduce
        rw [<- Int.natCast_floor_eq_floor (by linarith[hx.1])]
        simp only [Int.cast_natCast]
        ring
      _=(∫ (t:ℝ) in a..b,(↑⌊t⌋+1 / 2 - t)*deriv φ t) -
          (∫ (t:ℝ) in a..b,(-1 / 2 - t)*deriv φ t):=by
        apply  intervalIntegral.integral_sub
        . apply integrability_aux.mul_continuousOn derivφCont
        . apply ContinuousOn.intervalIntegrable
          exact ContinuousOn.mul (by fun_prop) derivφCont
      _=(∫ (t:ℝ) in a..b,(⌊t⌋+1 / 2 - t)*deriv φ t) -
      ((-1 / 2 - b)*φ b - (-1 / 2 - a)*φ a+∫ (x:ℝ) in a..b,φ x):=by
        rw [<- uIcc_of_le a_lt_b.le] at φDiff
        rw [sum_eq_int_deriv_aux2 _ φDiff derivφCont]
  rw [this]
  ring_nf!
lemma xpos_of_uIcc {a b:ℕ} (ha:a ∈ Ioo 0 b) {x:ℝ} (x_in:x ∈ [[(a:ℝ),b]]) :
    0 < x:=by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le),mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1:(0:ℝ) < a)]
lemma neg_s_ne_neg_one {s:ℂ} (s_ne_one:s ≠ 1):-s ≠ -1:=fun hs ↦ s_ne_one <| neg_inj.mp hs
lemma ZetaSum_aux1₁ {a b:ℕ} {s:ℂ} (s_ne_one:s ≠ 1) (ha:a ∈ Ioo 0 b) :
    (∫ (x:ℝ) in a..b,1 / (x:ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s):=by
  convert! integral_cpow (a:=a) (b:=b) (r:=-s) ?_ using 1
  . refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  . norm_cast;rw [(by ring:-s+1=1 - s)]
  . right;refine ⟨neg_s_ne_neg_one s_ne_one,?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1φDiff {s:ℂ} {x:ℝ} (xpos:0 < x) :
    HasDerivAt (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s) (deriv (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s) x) x:=by
  exact hasDerivAt_deriv_iff.mpr <| DifferentiableAt.div
    (differentiableAt_const _)
    (Real.differentiableAt_cpow_const_of_ne s xpos)
    (by simp [cpow_eq_zero_iff,xpos.ne'])
lemma ZetaSum_aux1φderiv {s:ℂ} (s_ne_zero:s ≠ 0) {x:ℝ} (xpos:0 < x) :
    deriv (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s) x=(fun (x:ℝ) ↦ -s*(x:ℂ) ^ (-(s+1))) x:=by
  let r:=-s - 1
  have r_add1_ne_zero:r+1 ≠ 0:=fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero,r] at hr
  have r_ne_neg1:r ≠ -1:=fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv:=hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have:=hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  . ext y
    by_cases y_zero:(y:ℂ)=0
    . simp only [y_zero,ne_eq,s_ne_zero,not_false_eq_true,zero_cpow,div_zero,
      r_add1_ne_zero,zero_div,mul_zero]
    . have:(y:ℂ) ^ s ≠ 0:=fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div,sub_add_cancel,cpow_neg,neg_mul,r]
      field_simp
  . simp only [r]
    ring_nf
lemma ZetaSum_aux1derivφCont {s:ℂ} (s_ne_zero:s ≠ 0) {a b:ℕ} (ha:a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t:ℝ) ↦ 1 / (t:ℂ) ^ s)) [[a,b]]:=by
  have:EqOn _ (fun (t:ℝ) ↦ -s*(t:ℂ) ^ (-(s+1))) [[a,b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c:=-s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1 {a b:ℕ} {s:ℂ} (s_ne_one:s ≠ 1) (s_ne_zero:s ≠ 0) (ha:a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc (a:ℤ) b,1 / (n:ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s)+1 / 2*(1 / b ^ (s)) - 1 / 2*(1 / a ^ s)
      + s*∫ x in a..b,(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1)):=by
  let φ:=fun (x:ℝ) ↦ 1 / (x:ℂ) ^ s
  let φ':=fun (x:ℝ) ↦ -s*(x:ℂ) ^ (-(s+1))
  have xpos:∀ x ∈ [[(a:ℝ),b]],0 < x:=fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff:∀ x ∈ [[(a:ℝ),b]],HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv:∀ x ∈ [[(a:ℝ),b]],deriv φ x=φ' x:=by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont:ContinuousOn (deriv φ) [[a,b]]:=ZetaSum_aux1derivφCont s_ne_zero ha
  convert! sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  . congr <;> simp only [Int.floor_natCast]
  . rw [Int.floor_natCast,Int.floor_natCast,<- intervalIntegral.integral_const_mul]
    simp_rw [mul_div,<- mul_div,φ,ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs;rw [sub_eq_add_neg]
    congr;any_goals norm_cast;simp only [one_div,add_sub_cancel_left]
    rw [<- intervalIntegral.integral_neg,intervalIntegral.integral_congr]
    simp only [φ,one_div] at φderiv
    intro x hx;simp_rw [φderiv x hx,φ'];ring_nf
lemma ZetaSum_aux1_1' {a b x:ℝ} (apos:0 < a) (hx:x ∈ Icc a b):0 < x :=
  lt_of_lt_of_le apos hx.1
lemma ZetaSum_aux1_1 {a b x:ℝ} (apos:0 < a) (a_lt_b:a < b) (hx:x ∈ [[a,b]]):0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
lemma ZetaSum_aux1_2 {a b:ℝ} {c:ℝ} (apos:0 < a) (a_lt_b:a < b)
    (h:c ≠ 0 /\ 0 ∉ [[a,b]]) :
    ∫ (x:ℝ) in a..b,1 / x ^ (c+1)=(a ^ (-c) - b ^ (-c)) / c:=by
  rw [(by ring:(a ^ (-c) - b ^ (-c)) / c=(b ^ (-c) - a ^ (-c)) / (-c))]
  have:=integral_rpow (a:=a) (b:=b) (r:=-c-1) (Or.inr ⟨by simp [h.1],h.2⟩)
  simp only [sub_add_cancel] at this
  rw [<- this]
  apply intervalIntegral.integral_congr
  intro x hx
  have:0 <= x:=(ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this,sub_eq_add_neg,add_comm]
lemma ZetaSum_aux1_3a (x:ℝ):-(1/2) < ⌊ x ⌋+1/2 - x:=by
  norm_num [<- add_assoc];linarith [sub_pos_of_lt (Int.lt_floor_add_one x)]
lemma ZetaSum_aux1_3b (x:ℝ):⌊x⌋+1/2 - x <= 1/2:=by
  linarith [Int.floor_le x]
lemma ZetaSum_aux1_3 (x:ℝ):‖(⌊x⌋+1/2 - x)‖ <= 1/2 :=
  abs_le.mpr ⟨le_of_lt (ZetaSum_aux1_3a x),ZetaSum_aux1_3b x⟩
lemma ZetaSum_aux1_4' (x:ℝ) (hx:0 < x) (s:ℂ) :
      ‖(⌊x⌋+1 / 2 - (x:ℝ)) / (x:ℂ) ^ (s+1)‖ =
      ‖⌊x⌋+1 / 2 - x‖ / x ^ ((s+1).re):=by
  simp_rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,<- norm_real]
  simp
lemma ZetaSum_aux1_4 {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} :
  ∫ (x:ℝ) in a..b,‖(↑⌊x⌋+(1:ℝ) / 2 - ↑x) / (x:ℂ) ^ (s+1)‖ =
    ∫ (x:ℝ) in a..b,|⌊x⌋+1 / 2 - x| / x ^ (s+1).re:=by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s
lemma ZetaSum_aux1_5a {a b:ℝ} (apos:0 < a) {s:ℂ} (x:ℝ)
  (h:x ∈ Icc a b):|↑⌊x⌋+1 / 2 - x| / x ^ (s.re+1) <= 1 / x ^ (s.re+1):=by
  apply div_le_div_of_nonneg_right _ _
  . exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  . apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)
lemma ZetaSum_aux1_5b {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re+1)) MeasureTheory.volume a b:=by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  . exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  . exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
open MeasureTheory in
lemma measurable_floor_add_half_sub:Measurable fun (u:ℝ) ↦ ↑⌊u⌋+1 / 2 - u:=by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
open MeasureTheory in
lemma ZetaSum_aux1_5c {a b:ℝ} {s:ℂ} :
    let g:ℝ -> ℝ:=fun u ↦ |↑⌊u⌋+1 / 2 - u| / u ^ (s.re+1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)):=by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub
lemma ZetaSum_aux1_5d {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋+1 / 2 - u| / u ^ (s.re+1)) MeasureTheory.volume a b:=by
  set g:ℝ -> ℝ:=(fun u ↦ |↑⌊u⌋+1 / 2 - u| / u ^ (s.re+1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs,one_div,norm_inv,abs_div,_root_.abs_abs]
  conv => rw [div_eq_mul_inv,<- one_div];rhs;rw [<- one_mul |x ^ (s.re+1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num
lemma ZetaSum_aux1_5 {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re) :
  ∫ (x:ℝ) in a..b,|⌊x⌋+1 / 2 - x| / x ^ (s.re+1) <=
    ∫ (x:ℝ) in a..b,1 / x ^ (s.re+1):=by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  . exact ZetaSum_aux1_5a apos
  . exact ZetaSum_aux1_5d apos a_lt_b σpos
  . exact ZetaSum_aux1_5b apos a_lt_b σpos
lemma ZetaBnd_aux1a {a b:ℝ} (apos:0 < a) (a_lt_b:a < b) {s:ℂ} (σpos:0 < s.re) :
    ∫ x in a..b,‖(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ (s+1)‖ <=
      (a ^ (-s.re) - b ^ (-s.re)) / s.re:=by
  calc
    _=∫ x in a..b,|(⌊x⌋+1 / 2 - x)| / x ^ (s+1).re:=ZetaSum_aux1_4 apos a_lt_b
    _ <= ∫ x in a..b,1 / x ^ (s.re+1):=ZetaSum_aux1_5 apos a_lt_b σpos
    _=(a ^ (-s.re) - b ^ (-s.re)) / s.re:=?_
  refine ZetaSum_aux1_2 (c:=s.re) apos a_lt_b ⟨ne_of_gt σpos,?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h
lemma tsum_eq_partial_add_tail {N:ℕ} (f:ℕ -> ℂ) (hf:Summable f) :
    ∑' (n:ℕ),f n=(∑ n ∈ Finset.range N,f n)+∑' (n:ℕ),f (n+N):=by
  rw [<- Summable.sum_add_tsum_nat_add (f:=f) (h:=hf) (k:=N)]
lemma Finset.Ioc_eq_Ico (M N:ℕ):Finset.Ioc N M=Finset.Ico (N+1) (M+1):=by
  ext a;simp only [Finset.mem_Ioc,Finset.mem_Ico];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma Finset.Ioc_eq_Icc (M N:ℕ):Finset.Ioc N M=Finset.Icc (N+1) M:=by
  ext a;simp only [Finset.mem_Ioc,Finset.mem_Icc];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N:ℕ):Finset.Icc N M=Finset.Ico N (M+1):=by
  ext a;simp only [Finset.mem_Icc,Finset.mem_Ico];constructor <;> intro ⟨h₁,h₂⟩ <;> omega
lemma finsetSum_tendsto_tsum {N:ℕ} {f:ℕ -> ℂ} (hf:Summable f) :
    Tendsto (fun (k:ℕ) ↦ ∑ n ∈ Finset.Ico N k,f n) atTop (𝓝 (∑' (n:ℕ),f (n+N))):=by
  have:=Summable.hasSum_iff_tendsto_nat hf (m:=∑' (n:ℕ),f n) |>.mp hf.hasSum
  have const:=tendsto_const_nhds (α:=ℕ) (x:=∑ i ∈ Finset.range N,f i) (f:=atTop)
  have:=Filter.Tendsto.sub this const
  rw [tsum_eq_partial_add_tail f hf (N:=N),add_comm,add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N+1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s:ℂ} (s_re_gt:1 < s.re) :
    Tendsto (fun (x:ℕ) ↦ (x:ℂ) ^ (1 - s)) atTop (𝓝 0):=by
  have one_sub_s_re_ne:(1 - s).re ≠ 0:=by simp only [sub_re,one_re];linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re,one_re,neg_sub]:(1 - s).re=- (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop;simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s:ℂ} (hs:0 < s.re) :
    Tendsto (fun (x:ℕ) ↦ ((x:ℂ) ^ s)⁻¹) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv,Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma ZetaSum_aux2a:∃ C,∀ (x:ℝ),‖⌊x⌋+1 / 2 - x‖ ≤ C:=by
  use 1 / 2;exact ZetaSum_aux1_3
lemma ZetaSum_aux3 {N:ℕ} {s:ℂ} (s_re_gt:1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k,1 / (n:ℂ) ^ s) atTop
    (𝓝 (∑' (n:ℕ),1 / (n+N+1:ℂ) ^ s)):=by
  let f:=fun (n:ℕ) ↦ 1 / (n:ℂ) ^ s
  have hf:=Complex.summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert! finsetSum_tendsto_tsum (f:=fun n ↦ f (n+1)) (N:=N) ?_ using 1
  . ext k
    rw [Finset.sum_Ico_add']
  . congr;ext n;simp only [one_div,Nat.cast_add,Nat.cast_one,f]
  . rwa [summable_nat_add_iff (k:=1)]
lemma integrableOn_of_Zeta0_fun {N:ℕ} (N_pos:0 < N) {s:ℂ} (s_re_gt:0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x:ℝ) ↦ (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1))) (Ioi N)
    MeasureTheory.volume:=by
  obtain ⟨c,hc⟩:=ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c:=c) ?_ ?_
  . apply MeasureTheory.ae_of_all
    convert! hc;simp only [<- Complex.norm_real];simp
  . apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  . refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N:ℕ} (N_pos:0 < N) {s:ℂ} (s_re_gt:1 < s.re) :
    ∑' (n:ℕ),1 / (n+N+1:ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1)):=by
  have s_ne_zero:s ≠ 0:=fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one:s ≠ 1:=fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X:=ℂ) (Y:=ℕ) (l:=atTop)
    (f:=fun k ↦ ((k:ℂ) ^ (1 - s) - (N:ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2*(1 / ↑k ^ s) - 1 / 2*(1 / ↑N ^ s)
      + s*∫ (x:ℝ) in (N:ℝ)..k,(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1)))
    (b:=(- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1)))
  . apply Filter.Tendsto.congr'
      (f₁:=fun (k:ℕ) ↦ ∑ n ∈ Finset.Ioc N k,1 / (n:ℂ) ^ s) (l₁:=atTop)
    . apply Filter.eventually_atTop.mpr
      use N+1
      intro k hk
      convert! ZetaSum_aux1 (a:=N) (b:=k) s_ne_one s_ne_zero ⟨N_pos,hk⟩ using 1
      convert! Finset_coe_Nat_Int (fun n ↦ 1 / (n:ℂ) ^ s) N k
    . exact ZetaSum_aux3 s_re_gt
  . apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    . rw [(by ring:-↑N ^ (1 - s) / (1 - s)=(0 - ↑N ^ (1 - s)) / (1 - s)+0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div,one_mul,one_div,(by congr;ring:𝓝 (0:ℂ)=𝓝 ((0:ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    . simp_rw [mul_comm_div,one_mul,one_div,cpow_neg];exact tendsto_const_nhds
    . exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a:=N)
        (b:=(fun (n:ℕ) ↦ (n:ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop
open MeasureTheory in
lemma ZetaBnd_aux1b (N:ℕ) (Npos:1 <= N) {σ t:ℝ} (σpos:0 < σ) :
    ‖∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ ((σ+t*I)+1)‖
    <= N ^ (-σ) / σ:=by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x:=atTop (α:=ℝ)) (f:=fun (t:ℝ) ↦ ∫ (x:ℝ) in N..t,
    ‖(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ (σ+t*I+1)‖) ?_ ?_
  . apply intervalIntegral_tendsto_integral_Ioi (μ:=volume) (l:=atTop) (b:=id)
      (f:=fun (x:ℝ) ↦ ‖(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ (σ+t*I+1)‖) N ?_ ?_ |>.congr' ?_
    . filter_upwards [Filter.mem_atTop ((N:ℝ))]
      intro u hu
      simp only [id_eq,intervalIntegral.integral_of_le hu,norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx;beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    . apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s:=σ+t*I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv,cpow_neg]
    . exact fun ⦃_⦄ a ↦ a
  . filter_upwards [mem_atTop (N+1:ℝ)] with t ht
    have:(N ^ (-σ) - t ^ (-σ)) / σ <= N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a:=N) (b:=t) (by positivity) (by linarith) ?_ <;> simp [σpos]
lemma ZetaBnd_aux1 (N:ℕ) (Npos:1 <= N) {σ t:ℝ} (hσ:σ ∈ Ioc 0 2) (ht:2 <= |t|) :
    ‖(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ ((σ+t*I)+1)‖
    <= 2 * |t| * N ^ (-σ) / σ:=by
  rw [norm_mul,mul_div_assoc]
  rw [Set.mem_Ioc] at hσ
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [Complex.norm_of_nonneg hσ.1.le,Complex.norm_mul,norm_real,Real.norm_eq_abs,norm_I,
    mul_one]
  linarith [hσ.2]
lemma ZetaBnd_aux1p (N:ℕ) (Npos:1 <= N) {σ:ℝ} (hσ:σ ∈ Ioc 0 2) :
    (fun (t:ℝ) ↦
      ‖(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ ((σ+t*I)+1)‖)
    =O[Filter.principal {t | 2 <= |t|}] fun t ↦ |t| * N ^ (-σ) / σ:=by
  rw [Asymptotics.IsBigO_def]
  use 2
  rw [Asymptotics.isBigOWith_principal]
  intro t ht
  simp only [mem_setOf_eq] at ht
  rw [norm_norm,norm_mul,mul_div_assoc,norm_mul]
  have:2*(‖|t|‖*‖↑N ^ (-σ) / σ‖)=(2 * |t|)*((N:ℝ) ^ (-σ) / σ):=by
    simp only [Real.norm_eq_abs,_root_.abs_abs,norm_div]
    have:σ ≠ 0:=by linarith [hσ.1]
    field_simp
    rw [abs_of_pos hσ.1]
    have:0 < (N:ℝ) ^ (-σ):=by
      refine Real.rpow_pos_of_pos ?_ _
      positivity
    rw [abs_of_pos this]
    ring
  rw [this]
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [norm_real,norm_mul,norm_I,mul_one,Complex.norm_of_nonneg hσ.1.le,Real.norm_eq_abs]
  linarith [hσ.2]
lemma isOpen_aux:IsOpen {z:ℂ | z ≠ 1 /\ 0 < z.re}:=by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g:=fun (z:ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma integrable_log_over_pow {r:ℝ} (rneg:r < 0) {N:ℕ} (Npos:0 < N) :
    IntegrableOn (fun (x:ℝ) ↦ ‖x ^ (r - 1)‖*‖Real.log x‖) <| Ioi N:=by
  apply IntegrableOn.mono_set (hst:=Set.Ioi_subset_Ici <| le_refl (N:ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g:=fun x ↦ x ^ (r / 2 - 1))
  . apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    . apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx;left;contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
    . apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx;simp only [id_eq];contrapose! Npos with h;exact_mod_cast h ▸ mem_Ici.mp hx
  . have:=isLittleO_log_rpow_atTop (r:=-r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually,Filter.eventually_atTop] at this
    obtain ⟨C,hC⟩:=this
    have hh:=hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have:=Filter.eventually_atTop.mp hh
    obtain ⟨x₀,hx₀ ⟩:=this
    filter_upwards [hh,Filter.mem_atTop x₀,Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul,Real.norm_eq_abs,_root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos:0 < y:=by linarith
    have:y ^ (r / 2 - 1)=y ^ (r - 1)*y ^ (-r / 2):=by
      rw [<- Real.rpow_add y_pos];ring_nf
    rw [this,abs_mul]
    have y_gt:y >= x₀:=by linarith
    have:=hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [<- mul_assoc,mul_comm C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc:=this) (a:=|y ^ (r - 1)|) (ha:=by simp)
  . have:=integrableOn_Ioi_rpow_iff (s:=r / 2 - 1) (t:=N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N:ℕ} (Npos:0 < N) {s:ℂ} (s_re_gt:0 < s.re) :
    IntegrableOn (fun (x:ℝ) ↦ (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(s+1))*(-Real.log x)) (Ioi N)
    volume:=by
  simp_rw [mul_assoc]
  obtain ⟨c,hc⟩:=ZetaSum_aux2a
  apply Integrable.bdd_mul (c:=c) ?_ ?_ ?_
  . simp only [neg_add_rev,mul_neg,add_comm,<- sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    . apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      . intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        . exact RCLike.continuous_ofReal.continuousWithinAt
        . simp only [ofReal_mem_slitPlane];linarith [mem_Ioi.mp hx]
      . apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx;simp only [id_eq];linarith [mem_Ioi.mp hx]
    . simp only [norm_mul,norm_real]
      have:=integrable_log_over_pow (r:=-s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff,norm_eq_zero,Real.log_eq_zero]
      left
      have xpos:0 < x:=by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos,Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  . apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  . apply MeasureTheory.ae_of_all
    convert! hc with _ x;simp only [<- Complex.norm_real];simp
open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N:ℕ} (Npos:0 < N) {s:ℂ} (hs:s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-z - 1))
    (∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (- s - 1)*(- Real.log x)) s:=by
  simp only [mem_setOf_eq] at hs
  set f:ℝ -> ℂ:=fun x ↦ (⌊x⌋:ℂ)+1 / 2 - x
  set F:ℂ -> ℝ -> ℂ:=fun s x ↦ (x:ℂ) ^ (- s - 1)*f x
  set F':ℂ -> ℝ -> ℂ:=fun s x ↦ (x:ℂ) ^ (- s - 1)*(- Real.log x)*f x
  set ε:=s.re / 2
  have ε_pos:0 < ε:=by aesop
  set bound:ℝ -> ℝ:=fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ:Measure ℝ:=volume.restrict (Ioi (N:ℝ))
  have hF_meas:∀ᶠ (z:ℂ) in 𝓝 s,AEStronglyMeasurable (F z) μ:=by
    have:{z:ℂ | 0 < z.re} ∈ 𝓝 s:=by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re},fun ⦃a⦄ a ↦ a,isOpen_lt continuous_const Complex.continuous_re,hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F,f];ext x;ring_nf
  have hF_int:Integrable (F s) μ:=by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F,f];ext x;ring_nf
  have hF'_meas:AEStronglyMeasurable (F' s) μ:=by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F',f];ext x;ring_nf
  have IoiSubIoi1:(Ioi (N:ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast];omega) <| mem_Ioi.mp hx
  have measSetIoi1:MeasurableSet {x:ℝ | 1 < x}:=(isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x:ℝ) ∂ volume.restrict {x | 1 < x},∀ z ∈ Metric.ball s ε,‖F' z x‖ ≤ bound x:=by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F',f,bound]
    calc _=‖(x:ℂ) ^ (-z - 1)‖*‖-(Real.log x)‖*‖(⌊x⌋+1 / 2 - x)‖:=by
            simp only [mul_neg,one_div,neg_mul,norm_neg,norm_mul,norm_real,Real.norm_eq_abs,
              <- (by simp:(((⌊x⌋+2⁻¹ - x):ℝ):ℂ)=(⌊x⌋:ℂ)+2⁻¹ - ↑x),
              Complex.norm_real]
         _=‖x ^ (-z.re - 1)‖*‖-(Real.log x)‖*‖(⌊x⌋+1 / 2 - x)‖:=?_
         _=|x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋+1 / 2 - x)|:=by simp
         _ <= _:=?_
    . congr! 2
      simp only [Real.norm_eq_abs,norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re,neg_re,one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    . rw [mul_comm,<- mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball,ε,Complex.dist_eq] at hz
      apply le_trans (b:=1 * |x ^ (-z.re - 1)|)
      . apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      . simp_rw [one_mul,Real.abs_rpow_of_nonneg (by linarith:0 <= x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left;exact hx.le)
        have:=abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re,neg_le_sub_iff_le_add,tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound:∀ᵐ x ∂μ,∀ z ∈ Metric.ball s ε,‖F' z x‖ ≤ bound x:=by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable:Integrable bound μ:=by
    simp only [bound]
    convert! integrable_log_over_pow (r:=-s.re / 2) (by linarith) Npos using 0
  have h_diff:∀ᵐ x ∂μ,∀ z ∈ Metric.ball s ε,HasDerivAt (fun w ↦ F w x) (F' z x) z:=by
    simp only [F,F',f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1,self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c:=fun (w:ℂ) ↦ (x:ℂ) ^ (-w-1))
      (c':=(x:ℂ) ^ (-z-1)*-Real.log x) (d:=(⌊x⌋:ℝ)+1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h:=fun w ↦ -w-1) (h':=-1) (h₂:=fun w ↦ x ^ w)
      (h₂':=x ^ (-z-1)*Real.log x) (x:=z) ?_ ?_ using 0
    . simp only [mul_neg,mul_one];congr! 2
    .
      convert! HasDerivAt.const_cpow (c:=(x:ℂ)) (f:=fun w ↦ w) (f':=1) (x:=-z-1)
        (hasDerivAt_id _) ?_ using 1
      . simp only [mul_one,mul_eq_mul_left_iff,cpow_eq_zero_iff,ofReal_eq_zero,ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      . right
        intro h
        simp only [Metric.mem_ball,ε,Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have:=(abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re,neg_re,one_re,neg_le_sub_iff_le_add,le_neg_add_iff_add_le] at this
        linarith
    . apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=s)
    (s:=Metric.ball s ε) (bound:=bound) (μ:=μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  . ext a;simp only [one_div,F,f];ring_nf
  . simp only [one_div,mul_neg,neg_mul,neg_inj,F',f];ring_nf
public noncomputable def ζ₀' (N:ℕ) (s:ℂ):ℂ :=
    ∑ n ∈ Finset.range (N+1),-1 / (n:ℂ) ^ s*Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2+Real.log N*N ^ (1 - s) / (1 - s)) +
    Real.log N*N ^ (-s) / 2 +
    (1*(∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (- s - 1)) +
    s*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (- s - 1)*(- Real.log x))
lemma HasDerivAt_neg_cpow_over2 {N:ℕ} (Npos:0 < N) (s:ℂ) :
    HasDerivAt (fun x:ℂ ↦ -(N:ℂ) ^ (-x) / 2) (-((- Real.log N)*(N:ℂ) ^ (-s)) / 2) s:=by
  convert! hasDerivAt_neg' s |>.const_cpow (c:=N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma HasDerivAt_cpow_over_var (N:ℕ) {z:ℂ} (z_ne_zero:z ≠ 0) :
    HasDerivAt (fun z ↦ -(N:ℂ) ^ z / z)
      (((N:ℂ) ^ z / z ^ 2) - (Real.log N*N ^ z / z)) z:=by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c:=fun z ↦ - (N:ℂ) ^ z) (d:=fun z ↦ z⁻¹)
    (c':=- (N:ℂ) ^ z*Real.log N)
    (d':=- (z ^ 2)⁻¹) ?_ ?_ using 1
  . simp only [natCast_log,neg_mul,mul_neg,neg_neg]
    ring_nf
  . simp only [natCast_log,neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c:=(N:ℂ)) (f:=id) (f':=1) (x:=z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq,mul_one]
  . exact hasDerivAt_inv z_ne_zero
lemma HasDerivAtZeta0 {N:ℕ} (Npos:0 < N) {s:ℂ} (reS_pos:0 < s.re) (s_ne_one:s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s:=by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  . intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c:=n) (by aesop) using 1
    all_goals (ring_nf;simp [cpow_neg])
  . convert! HasDerivAt.comp (h₂:=fun z ↦ -(N:ℂ) ^ z / z) (h:=fun z ↦ 1 - z) (h':=-1)
      (h₂':=((N:ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N:ℝ)*(N:ℂ) ^ (1 - s) / (1 - s)))
      (x:=s) ?_ ?_ using 1
    . ring_nf
    . exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero];exact s_ne_one.symm)
    . convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1;simp
  . convert! HasDerivAt_neg_cpow_over2 Npos s using 1;simp only [natCast_log,neg_mul,neg_neg]
  . simp_rw [div_cpow_eq_cpow_neg,neg_add,<- sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1
lemma HolomorphicOn_riemannZeta0 {N:ℕ} (N_pos:0 < N) :
    HolomorphicOn (riemannZeta0 N) {s:ℂ | s ≠ 1 /\ 0 < s.re} :=
  fun _ ⟨hs₁,hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HolomophicOn_riemannZeta :
    HolomorphicOn riemannZeta {s:ℂ | s ≠ 1}:=by
  intro z hz
  simp only [mem_setOf_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma isPathConnected_aux:IsPathConnected {z:ℂ | z ≠ 1 /\ 0 < z.re}:=by
  use (2:ℂ)
  constructor
  . simp
  intro w hw;simp only [ne_eq,mem_setOf_eq] at hw
  by_cases w_im:w.im=0
  . apply JoinedIn.trans (y:=1+I)
    . let f:ℝ -> ℂ:=fun t ↦ (1+I)*t+2*(1 - t)
      have cont:Continuous f:=by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,one_re,
        I_re,add_zero,ofReal_re,one_mul,add_im,one_im,I_im,zero_add,ofReal_im,mul_zero,
        sub_zero,re_ofNat,sub_re,im_ofNat,sub_im,sub_self,f]
      intro x hx;simp only [mem_Icc] at hx
      refine ⟨?_,by linarith⟩
      intro h
      rw [Complex.ext_iff] at h;simp [(by apply And.right;simpa [w_im] using! h:x=0)] at h
    . let f:ℝ -> ℂ:=fun t ↦ w*t+(1+I)*(1 - t)
      have cont:Continuous f:=by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,
        ofReal_re,ofReal_im,mul_zero,sub_zero,one_re,I_re,add_zero,sub_re,one_mul,add_im,
        one_im,I_im,zero_add,sub_im,sub_self,f]
      intro x hx;simp only [mem_Icc] at hx
      simp only [mem_setOf_eq]
      constructor
      . intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have:x=1:=by linarith [(by apply And.right;simpa [w_im] using! h:1 - x=0)]
        rw [Complex.ext_iff,one_re,one_im];exact ⟨by simpa [this,w_im] using! h,w_im⟩
      . by_cases hxx:x=0
        . simp only [hxx];linarith
        . have:0 < x:=lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have:0 <= 1 - x:=by linarith
          have:=hw.2
          positivity
  . let f:ℝ -> ℂ:=fun t ↦ w*t+2*(1 - t)
    have cont:Continuous f:=by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval,ne_eq,image_subset_iff,preimage_setOf_eq,add_re,mul_re,ofReal_re,
      ofReal_im,mul_zero,sub_zero,re_ofNat,sub_re,one_re,im_ofNat,sub_im,one_im,sub_self,
      f]
    intro x hx;simp only [mem_Icc] at hx
    constructor
    . intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right;simpa [w_im] using! h:x=0)] at h
    . by_cases hxx:x=0
      . simp only [hxx];linarith
      . have:0 < x:=lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have:0 <= 1 - x:=by linarith
        have:=hw.2
        positivity
lemma Zeta0EqZeta {N:ℕ} (N_pos:0 < N) {s:ℂ} (reS_pos:0 < s.re) (s_ne_one:s ≠ 1) :
    riemannZeta0 N s=riemannZeta s:=by
  let f:=riemannZeta
  let g:=riemannZeta0 N
  let U:={z:ℂ | z ≠ 1 /\ 0 < z.re}
  have f_an:AnalyticOnNhd ℂ f U:=by
    apply (HolomophicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq,setOf_subset_setOf,and_imp,U]
    exact fun a ha _ ↦ ha
  have g_an:AnalyticOnNhd ℂ g U:=(HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU:IsPreconnected U:=by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2:(2:ℂ) ∈ U:=by simp [U]
  have s_mem:s ∈ U:=by simp [U,reS_pos,s_ne_one]
  convert! (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem:{z:ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ):=by
    apply mem_nhds_iff.mpr
    use {z:ℂ | 1 < z.re}
    simp only [setOf_subset_setOf,imp_self,forall_const,mem_setOf_eq,re_ofNat,
      Nat.one_lt_ofNat,and_true,true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g,zeta_eq_tsum_one_div_nat_cpow hz,riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [<- sub_eq_add_neg,<- ZetaSum_aux2 N_pos hz,
    <- (Complex.summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N+1)]
  norm_cast
lemma DerivZeta0EqDerivZeta {N:ℕ} (N_pos:0 < N) {s:ℂ} (reS_pos:0 < s.re)
    (s_ne_one:s ≠ 1) :
    deriv (riemannZeta0 N) s=(deriv riemannZeta) s:=by
  let U:={z:ℂ | z ≠ 1 /\ 0 < z.re}
  have {x:ℂ} (hx:x ∈ U):riemannZeta0 N x=riemannZeta x:=by
    simp only [mem_setOf_eq,U] at hx;exact Zeta0EqZeta (N:=N) N_pos hx.2 hx.1
  refine deriv_eqOn isOpen_aux ?_ (by simp [s_ne_one,reS_pos])
  intro x hx
  have hζ:=HolomophicOn_riemannZeta.mono (by aesop)|>.hasDerivAt (s:=U) <|
    isOpen_aux.mem_nhds hx
  exact hζ.hasDerivWithinAt.congr (fun y hy ↦ this hy) (this hx)
lemma le_trans₄ {α:Type*} [Preorder α] {a b c d:α}:a <= b -> b <= c -> c <= d -> a <= d :=
  fun hab hbc hcd ↦ le_trans (le_trans hab hbc) hcd
lemma lt_trans₄ {α:Type*} [Preorder α] {a b c d:α}:a < b -> b < c -> c < d -> a < d :=
  fun hab hbc hcd ↦ lt_trans (lt_trans hab hbc) hcd
lemma norm_add₅_le {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E) :
    ‖a+b+c+d+e‖ <= ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖:=by
  apply le_trans <| norm_add_le (a+b+c+d) e
  simp only [add_le_add_iff_right];apply norm_add₄_le
lemma norm_add₆_le {E:Type*} [SeminormedAddGroup E] (a:E) (b:E) (c:E) (d:E) (e:E)
    (f:E) :
    ‖a+b+c+d+e+f‖ <= ‖a‖+‖b‖+‖c‖+‖d‖+‖e‖+‖f‖:=by
  apply le_trans <| norm_add_le (a+b+c+d+e) f
  simp only [add_le_add_iff_right];apply norm_add₅_le
lemma add_le_add_le_add {α:Type*} [Add α] [Preorder α]
    [CovariantClass α α (fun x x_1 ↦ x+x_1) fun x x_1 ↦ x <= x_1]
    [CovariantClass α α (Function.swap fun x x_1 ↦ x+x_1) fun x x_1 ↦ x <= x_1]
    {a b c d e f:α} (h₁:a <= b) (h₂:c <= d) (h₃:e <= f):a+c+e <= b+d+f :=
  add_le_add (add_le_add h₁ h₂) h₃
lemma add_le_add_le_add_le_add {α:Type*} [Add α] [Preorder α]
    [CovariantClass α α (fun x x_1 ↦ x+x_1) fun x x_1 ↦ x <= x_1]
    [CovariantClass α α (Function.swap fun x x_1 ↦ x+x_1) fun x x_1 ↦ x <= x_1]
    {a b c d e f g h:α} (h₁:a <= b) (h₂:c <= d) (h₃:e <= f) (h₄:g <= h) :
    a+c+e+g <= b+d+f+h:= add_le_add (add_le_add_le_add h₁ h₂ h₃) h₄
lemma mul_le_mul₃ {α:Type*} {a b c d e f:α} [MulZeroClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] (h₁:a <= b) (h₂:c <= d) (h₃:e <= f) (c0:0 <= c) (b0:0 <= b)
    (e0:0 <= e):a*c*e <= b*d*f:=by
  apply mul_le_mul (mul_le_mul h₁ h₂ c0 b0) h₃ e0 <| mul_nonneg b0 <| le_trans c0 h₂
lemma ZetaBnd_aux2 {n:ℕ} {t A σ:ℝ} (Apos:0 < A) (σpos:0 < σ) (n_le_t:n <= |t|)
    (σ_ge:(1:ℝ) - A / Real.log |t| <= σ) :
    ‖(n:ℂ) ^ (-(σ+t*I))‖ <= (n:ℝ)⁻¹*Real.exp A:=by
  set s:=σ+t*I
  by_cases n0:n=0
  . simp_rw [n0,CharP.cast_eq_zero,inv_zero,zero_mul]
    rw [Complex.zero_cpow ?_]
    . simp
    . exact fun h ↦ σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
  have n_gt_0:0 < n:=Nat.pos_of_ne_zero n0
  have n_gt_0':(0:ℝ) < (n:ℝ):=Nat.cast_pos.mpr n_gt_0
  have n_ge_1:1 <= (n:ℝ):=Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
  calc
    _=|((n:ℝ) ^ (-σ))|:=?_
    _ <= Real.exp (Real.log n*-σ):=Real.abs_rpow_le_exp_log_mul (n:ℝ) (-σ)
    _ <= Real.exp (Real.log n* -(1 - A / Real.log t)):=?_
    _ <= Real.exp (- Real.log n+A):=Real.exp_le_exp_of_le ?_
    _ <= _:=by rw [Real.exp_add,Real.exp_neg,Real.exp_log n_gt_0']
  . have:‖(n:ℂ) ^ (-s)‖=n ^ (-s.re):=norm_cpow_eq_rpow_re_of_pos n_gt_0' (-s)
    rw [this,abs_eq_self.mpr <| Real.rpow_nonneg n_gt_0'.le _];simp [s]
  . apply Real.exp_le_exp_of_le <| mul_le_mul_of_nonneg_left _ <| Real.log_nonneg n_ge_1
    rw [neg_sub,neg_le_sub_iff_le_add,add_comm,<- Real.log_abs];linarith
  . simp only [neg_sub,le_neg_add_iff_add_le]
    ring_nf
    conv => rw [mul_comm,<- mul_assoc,<- Real.log_abs];rhs;rw [<- one_mul A]
    gcongr
    by_cases ht1:|t|=1
    . simp [ht1]
    apply (inv_mul_le_iff₀ ?_).mpr
    . convert! Real.log_le_log n_gt_0' n_le_t using 1;rw [mul_one]
    . exact Real.log_pos <| lt_of_le_of_ne (le_trans n_ge_1 n_le_t) <| fun t ↦ ht1 (t.symm)
lemma logt_gt_one {t:ℝ} (t_ge:3 <= t):1 < Real.log t :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
lemma UpperBnd_aux {A σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2)) (t_gt:3 < |t|)
    (σ_ge:1 - A / Real.log |t| <= σ) :
    let N:=⌊|t|⌋₊;
    0 < N /\ N <= |t| /\ 1 < Real.log |t| /\ 1 - A < σ /\ 0 < σ /\ σ+t*I ≠ 1:=by
  intro N
  have Npos:0 < N:=Nat.floor_pos.mpr (by linarith)
  have N_le_t:N <= |t|:=Nat.floor_le <| abs_nonneg _
  have logt_gt:=logt_gt_one t_gt.le
  have σ_gt:1 - A < σ:=by
    apply lt_of_lt_of_le ((sub_lt_sub_iff_left (a:=1)).mpr ?_) σ_ge
    exact (div_lt_iff₀ (by linarith)).mpr <| lt_mul_right hA.1 logt_gt
  refine ⟨Npos,N_le_t,logt_gt,σ_gt,by linarith [hA.2],?_⟩
  contrapose! t_gt
  simp only [Complex.ext_iff,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
    sub_self,add_zero,one_re,add_im,mul_im,zero_add,one_im] at t_gt
  norm_num [t_gt.2]
lemma UpperBnd_aux2 {A σ t:ℝ} (t_ge:3 < |t|) (σ_ge:1 - A / Real.log |t| <= σ) :
      |t| ^ (1 - σ) <= Real.exp A:=by
  have:|t| ^ (1 - σ) <= |t| ^ (A / Real.log |t|) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply le_trans this ?_
  conv => lhs;lhs;rw [<- Real.exp_log (by linarith:0 < |t|)]
  rw [div_eq_mul_inv,Real.rpow_mul (by positivity),<- Real.exp_mul,<- Real.exp_mul,mul_comm,
    <- mul_assoc,inv_mul_cancel₀,one_mul]
  apply Real.log_ne_zero.mpr;split_ands <;> linarith
lemma riemannZeta0_zero_aux (N:ℕ) (Npos:0 < N) :
    ∑ x ∈ Finset.Ico 0 N,((x:ℝ))⁻¹=∑ x ∈ Finset.Ico 1 N,((x:ℝ))⁻¹:=by
  have:Finset.Ico 1 N ⊆ Finset.Ico 0 N:=by
    intro x hx
    simp only [Finset.mem_Ico,Nat.Ico_zero_eq_range,Finset.mem_range] at hx ⊢
    exact hx.2
  rw [<- Finset.sum_sdiff (s₁:=Finset.Ico 1 N) (s₂:=Finset.Ico 0 N) this]
  have:Finset.Ico 0 N \ Finset.Ico 1 N=Finset.range 1:=by
    ext a
    simp only [Nat.Ico_zero_eq_range,Finset.mem_sdiff,Finset.mem_range,Finset.mem_Ico,not_and,
      not_lt,Finset.range_one,Finset.mem_singleton]
    exact ⟨fun _ ↦ by omega,fun ha ↦ ⟨by simp [ha,Npos],by omega⟩⟩
  rw [this];simp
lemma UpperBnd_aux3 {A C σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2))
    (σ_ge:1 - A / Real.log |t| <= σ) (t_gt:3 < |t|) (hC:2 <= C):let N:=⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N+1),(n:ℂ) ^ (-(σ+t*I))‖ ≤
      Real.exp A*C*Real.log |t|:=by
  intro N
  obtain ⟨Npos,N_le_t,_,_,σPos,_⟩:=UpperBnd_aux hA t_gt σ_ge
  have logt_gt:=logt_gt_one t_gt.le
  have (n:ℕ) (hn:n ∈ Finset.range (N+1)):=ZetaBnd_aux2 (n:=n) hA.1 σPos ?_ σ_ge
  . replace:=norm_sum_le_of_le (Finset.range (N+1)) this
    rw [<- Finset.sum_mul,mul_comm _ (Real.exp A)] at this
    rw [mul_assoc]
    apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
    have:1+Real.log (N:ℝ) <= C*Real.log |t|:=by
      by_cases hN:N=1
      . simp only [hN,Nat.cast_one,Real.log_one,add_zero]
        have:2*1 <= C*Real.log |t|:=mul_le_mul hC logt_gt.le (by linarith) (by linarith)
        linarith
      . rw [(by ring:C*Real.log |t|=Real.log |t|+(C - 1)*Real.log |t|),
          <- one_mul <| Real.log (N: ℝ)]
        apply add_le_add logt_gt.le
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact Real.log_le_log (by positivity) N_le_t
    refine le_trans ?_ this
    convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
    . simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.range_eq_Ico]
      rw [riemannZeta0_zero_aux (N+1) (by linarith)];congr! 1
  . simp only [Finset.mem_range] at hn
    linarith [(by exact_mod_cast (by omega:n <= N):(n:ℝ) <= N)]
lemma Nat.self_div_floor_bound {t:ℝ} (t_ge:1 <= |t|):let N:=⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2:=by
  intro N
  have Npos:0 < N:=Nat.floor_pos.mpr (by linarith)
  have N_le_t:N <= |t|:=Nat.floor_le <| abs_nonneg _
  constructor
  . apply le_div_iff₀ (by simp [Npos]) |>.mpr;simp [N_le_t]
  . apply div_le_iff₀ (by positivity) |>.mpr
    suffices |t| < N+1 by linarith [(by exact_mod_cast (by omega):1 <= (N:ℝ))]
    apply Nat.lt_floor_add_one
lemma UpperBnd_aux5 {σ t:ℝ} (t_ge:3 < |t|) (σ_le:σ <= 2):(|t| / ⌊|t|⌋₊) ^ σ <= 4:=by
  obtain ⟨h₁,h₂⟩:=Nat.self_div_floor_bound (by linarith)
  calc _ <= ((|t| / ↑⌊|t|⌋₊) ^ (2:ℝ)):=by gcongr
       _ <= (2:ℝ) ^ (2:ℝ):=by gcongr
       _=4:=by norm_num
lemma UpperBnd_aux6 {σ t:ℝ} (t_ge:3 < |t|) (hσ:σ ∈ Ioc (1 / 2) 2)
    (neOne:σ+t*I ≠ 1) (Npos:0 < ⌊|t|⌋₊) (N_le_t:⌊|t|⌋₊ <= |t|) :
    ⌊|t|⌋₊ ^ (1 - σ) / ‖1 - (σ+t*I)‖ <= |t| ^ (1 - σ)*2 /\
    ⌊|t|⌋₊ ^ (-σ) / 2 <= |t| ^ (1 - σ) /\ ⌊|t|⌋₊ ^ (-σ) / σ <= 8 * |t| ^ (-σ):=by
  have bnd:=UpperBnd_aux5 t_ge hσ.2
  have bnd':(|t| / ⌊|t|⌋₊) ^ σ <= 2 * |t|:=by linarith
  split_ands
  . apply (div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
    conv => rw [mul_assoc];rhs;rw [mul_comm]
    apply (div_le_iff₀ <| Real.rpow_pos_of_pos (by linarith) _).mp
    rw [div_rpow_eq_rpow_div_neg (by positivity) (by positivity),neg_sub]
    refine le_trans₄ ?_ bnd' ?_
    . exact Real.rpow_le_rpow_of_exponent_le (one_le_div (by positivity) |>.mpr N_le_t) (by simp)
    . apply (mul_le_mul_iff_right₀ (by norm_num)).mpr;simpa using! abs_im_le_norm (1 - (σ+t*I))
  . apply div_le_iff₀ (by norm_num) |>.mpr
    rw [Real.rpow_sub (by linarith),Real.rpow_one,div_mul_eq_mul_div,mul_comm]
    apply div_le_iff₀ (by positivity) |>.mp
    convert! bnd' using 1
    rw [<- Real.rpow_neg (by linarith),div_rpow_neg_eq_rpow_div (by positivity) (by positivity)]
  . apply div_le_iff₀ (by linarith [hσ.1]) |>.mpr
    rw [mul_assoc,mul_comm,mul_assoc]
    apply div_le_iff₀' (by positivity) |>.mp
    apply le_trans ?_ (by linarith [hσ.1]:4 <= σ*8)
    convert! bnd using 1;exact div_rpow_neg_eq_rpow_div (by positivity) (by positivity)
lemma ZetaUpperBnd' {A σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2)) (t_gt:3 < |t|)
    (hσ:σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C:=Real.exp A*(5+8*2);
    let N:=⌊|t|⌋₊;
    let s:=σ+t*I;
    ‖∑ n ∈ Finset.range (N+1),1 / (n:ℂ) ^ s‖+‖(N:ℂ) ^ (1 - s) / (1 - s)‖
    + ‖(N:ℂ) ^ (-s) / 2‖
    + ‖s*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ (s+1)‖
    <= C*Real.log |t|:=by
  intros C N s
  obtain ⟨Npos,N_le_t,logt_gt,σ_gt,σPos,neOne⟩:=UpperBnd_aux hA t_gt hσ.1
  replace σ_gt:1 / 2 < σ:=by linarith [hA.2]
  calc
    _ <= Real.exp A*2*Real.log |t|+‖N ^ (1 - s) / (1 - s)‖+‖(N:ℂ) ^ (-s) / 2‖ +
      ‖s*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x) / (x:ℂ) ^ (s+1)‖:=?_
    _ <= Real.exp A*2*Real.log |t|+‖N ^ (1 - s) / (1 - s)‖+‖(N:ℂ) ^ (-s) / 2‖ +
      2 * |t| * N ^ (-σ) / σ :=?_
    _=Real.exp A*2*Real.log |t|+N ^ (1 - σ) / ‖(1 - s)‖+N ^ (-σ) / 2 +
      2 * |t| * N ^ (-σ) / σ :=?_
    _ <= Real.exp A*2*Real.log |t|+|t| ^ (1 - σ)*2 +
        |t| ^ (1 - σ)+2 * |t| * (8 * |t| ^ (-σ)):=?_
    _=Real.exp A*2*Real.log |t|+(3+8*2) * |t| ^ (1 - σ):=?_
    _ <= Real.exp A*2*Real.log |t|+(3+8*2)*Real.exp A*1:=?_
    _ <= Real.exp A*2*Real.log |t|+(3+8*2)*Real.exp A*Real.log |t|:=?_
    _=_:=by ring
  . simp only [add_le_add_iff_right,one_div_cpow_eq_cpow_neg]
    convert! UpperBnd_aux3 (C:=2) hA hσ.1 t_gt le_rfl using 1
  . simp only [add_le_add_iff_left];exact ZetaBnd_aux1 N (by linarith) ⟨σPos,hσ.2⟩ (by linarith)
  . simp only [norm_div,RCLike.norm_ofNat,s]
    congr <;> (convert! norm_natCast_cpow_of_pos Npos _;simp)
  . have ⟨h₁,h₂,h₃⟩:=UpperBnd_aux6 t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t
    refine add_le_add_le_add_le_add le_rfl h₁ h₂ ?_
    rw [mul_div_assoc]
    exact mul_le_mul_iff_right₀ (mul_pos (by norm_num) (by positivity)) |>.mpr h₃
  . ring_nf;conv => lhs;rhs;lhs;rw [mul_comm |t|]
    rw [<- Real.rpow_add_one (by positivity)];ring_nf
  . simp only [Real.log_abs,add_le_add_iff_left,mul_one]
    exact mul_le_mul_iff_right₀ (by positivity) |>.mpr <| UpperBnd_aux2 t_gt hσ.1
  . simp only [add_le_add_iff_left]
    apply mul_le_mul_iff_right₀ (by norm_num [Real.exp_pos]) |>.mpr <| logt_gt.le
lemma ZetaUpperBnd :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Icc (1 - A / Real.log |t|) 2),‖riemannZeta (σ+t*I)‖ <= C*Real.log |t|:=by
  let A:=(1 / 2:ℝ)
  let C:=Real.exp A*(5+8*2)
  refine ⟨A,⟨by norm_num,by norm_num⟩,C,(by positivity),?_⟩
  intro σ t t_gt ⟨σ_ge,σ_le⟩
  obtain ⟨Npos,_,_,_,σPos,neOne⟩:=UpperBnd_aux ⟨by norm_num,by norm_num⟩ t_gt σ_ge
  rw [<- Zeta0EqZeta Npos (by simp [σPos]) neOne]
  apply le_trans (by apply norm_add₄_le) ?_
  convert! ZetaUpperBnd' ⟨by norm_num,le_rfl⟩ t_gt ⟨σ_ge,σ_le⟩ using 1;simp
lemma norm_complex_log_ofNat (n:ℕ):‖(n:ℂ).log‖=(n:ℝ).log:=by
  have:=Complex.ofReal_log (x:=(n:ℝ)) (Nat.cast_nonneg n)
  rw [(by simp:((n:ℝ):ℂ)=(n:ℂ))] at this
  rw [<- this,Complex.norm_of_nonneg]
  exact Real.log_natCast_nonneg n
lemma Real.log_natCast_monotone:Monotone (fun (n:ℕ) ↦ Real.log n):=by
  intro n m hnm
  cases n
  . simp only [CharP.cast_eq_zero,Real.log_zero,Real.log_natCast_nonneg]
  . apply Real.log_le_log <;> simp only [Nat.cast_add,Nat.cast_one]
    . exact Nat.cast_add_one_pos _
    . exact_mod_cast hnm
lemma Finset.Icc0_eq (N:ℕ):Finset.Icc 0 N={0} ∪ Finset.Icc 1 N:=by
  refine Finset.ext_iff.mpr ?_
  intro a
  cases a
  . simp only [Finset.mem_Icc,le_refl,zero_le,and_self,Finset.mem_union,Finset.mem_singleton,
    nonpos_iff_eq_zero,one_ne_zero,and_true,or_false]
  . simp only [Finset.mem_Icc,le_add_iff_nonneg_left,zero_le,true_and,Finset.mem_union,
    Finset.mem_singleton,add_eq_zero,one_ne_zero,and_false,false_or]
lemma harmonic_eq_sum_Icc0_aux (N:ℕ) :
    ∑ i ∈ Finset.Icc 0 N,(i:ℝ)⁻¹=∑ i ∈ Finset.Icc 1 N,(i:ℝ)⁻¹:=by
  rw [Finset.Icc0_eq,Finset.sum_union]
  . simp only [Finset.sum_singleton,CharP.cast_eq_zero,inv_zero,zero_add]
  . simp only [Finset.disjoint_singleton_left,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,
    zero_le,and_true,not_false_eq_true]
lemma harmonic_eq_sum_Icc0 (N:ℕ):∑ i ∈ Finset.Icc 0 N,(i:ℝ)⁻¹=(harmonic N:ℝ):=by
  rw [harmonic_eq_sum_Icc0_aux,harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
lemma DerivUpperBnd_aux1 {A C σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2))
    (σ_ge:1 - A / Real.log |t| <= σ) (t_gt:3 < |t|) (hC:2 <= C):let N:=⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N+1),-1 / (n:ℂ) ^ (σ+t*I)*(Real.log n)‖
      <= Real.exp A*C*(Real.log |t|) ^ 2:=by
  intro N
  obtain ⟨Npos,N_le_t,_,_,σPos,_⟩:=UpperBnd_aux hA t_gt σ_ge
  have logt_gt:=logt_gt_one t_gt.le
  have logN_pos:0 <= Real.log N:=Real.log_nonneg (by norm_cast)
  have fact0 {n:ℕ} (hn:n <= N):n <= |t|:=by linarith [(by exact_mod_cast hn:(n:ℝ) <= N)]
  have fact1 {n:ℕ} (hn:n <= N) :
    ‖(n:ℂ) ^ (-(σ+t*I))‖ <= (n:ℝ)⁻¹*A.exp:=ZetaBnd_aux2 hA.1 σPos (fact0 hn) σ_ge
  have fact2 {n:ℕ} (hn:n <= N):Real.log n <= Real.log |t|:=by
    cases n
    . simp only [CharP.cast_eq_zero,Real.log_zero];linarith
    . exact Real.log_le_log (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
  have fact3 (n:ℕ) (hn:n <= N) :
    ‖-1 / (n:ℂ) ^ (σ+t*I)*(Real.log n)‖ <= (n:ℝ)⁻¹*Real.exp A*(Real.log |t|):=by
    convert! mul_le_mul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) (by positivity)
    simp only [norm_mul,norm_div,norm_neg,norm_one,one_div,natCast_log,<- norm_inv,cpow_neg]
    congr;exact norm_complex_log_ofNat n
  have:=norm_sum_le_of_le (Finset.range (N+1))
    (by simp only [Finset.mem_range,Nat.lt_succ_iff];exact fact3)
  rw [<- Finset.sum_mul,<- Finset.sum_mul,mul_comm _ A.exp,mul_assoc] at this
  rw [mul_assoc]
  apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
  rw [pow_two,<- mul_assoc,Finset.range_eq_Ico,<- Finset.Icc_eq_Ico,harmonic_eq_sum_Icc0]
  apply le_trans (mul_le_mul (h₁:=harmonic_le_one_add_log (n:=N)) (le_refl (Real.log |t|))
    (by linarith) (by linarith))
  apply (mul_le_mul_iff_left₀ (by linarith)).mpr
  rw [(by ring:C*Real.log |t|=Real.log |t|+(C - 1)*Real.log |t|),
      <- one_mul <| Real.log (N: ℝ)]
  refine add_le_add logt_gt.le <| mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
  exact Real.log_le_log (by positivity) N_le_t
lemma DerivUpperBnd_aux2 {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2) :
    let N:=⌊|t|⌋₊;
    let s:=↑σ+↑t*I;
    0 < N -> ↑N <= |t| -> s ≠ 1 ->
    1 / 2 < σ -> ‖-↑N ^ (1 - s) / (1 - s) ^ 2‖ <= A.exp*2*(1 / 3):=by
  intro N s Npos N_le_t neOne σ_gt
  dsimp only [s]
  simp_rw [norm_div,norm_neg,norm_pow,norm_natCast_cpow_of_pos Npos _,
    sub_re,one_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,
    mul_one,sub_self,add_zero]
  have h:=UpperBnd_aux6 t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.1
  rw [(by ring_nf:N ^ (1 - σ) / ‖1 - (↑σ+↑t*I)‖ ^ 2 =
          N ^ (1 - σ) / ‖1 - (↑σ+↑t*I)‖*1 / ‖1 - (↑σ+↑t*I)‖)]
  apply mul_le_mul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
  . rw [mul_one];exact le_trans h (by gcongr;exact UpperBnd_aux2 t_gt hσ.1)
  . rw [inv_eq_one_div,div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
        mul_comm,<- mul_div_assoc,mul_one,le_div_iff₀ (by norm_num),one_mul]
    apply le_trans t_gt.le ?_
    rw [<- abs_neg];convert! abs_im_le_norm (1 - (σ+t*I));simp
  . exact mul_nonneg (Real.exp_nonneg _) (by norm_num)
theorem DerivUpperBnd_aux3 {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2) :
    let N:=⌊|t|⌋₊;
    let s:=↑σ+↑t*I;
    0 < N -> ↑N <= |t| -> s ≠ 1 -> 1 / 2 < σ ->
    ‖↑(N:ℝ).log*↑N ^ (1 - s) / (1 - s)‖ <= A.exp*2 * |t|.log:=by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div,norm_mul,mul_div_assoc,mul_comm]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  . have h:=UpperBnd_aux6 t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.1
    convert! le_trans h ?_ using 1
    . simp [s,norm_natCast_cpow_of_pos Npos _,N]
    . gcongr;exact UpperBnd_aux2 t_gt hσ.1
  . rw [natCast_log,norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux4 {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2) :
    let N:=⌊|t|⌋₊;
    let s:=↑σ+↑t*I;
    0 < N -> ↑N <= |t| -> s ≠ 1 -> 1 / 2 < σ ->
    ‖↑(N:ℝ).log*(N:ℂ) ^ (-s) / 2‖ <= A.exp * |t|.log:=by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div,norm_mul,mul_div_assoc,mul_comm,RCLike.norm_ofNat]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  . have h:=UpperBnd_aux6 t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.2.1
    convert! le_trans h (UpperBnd_aux2 t_gt hσ.1) using 1
    simp [s,norm_natCast_cpow_of_pos Npos _,N]
  . rw [natCast_log,norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux5 {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2) :
    let N:=⌊|t|⌋₊;
    let s:=↑σ+↑t*I;
    0 < N -> 1 / 2 < σ ->
    ‖1*∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋+1 / 2 - ↑x)*(x:ℂ) ^ (-s - 1)‖ <=
    1 / 3*(2 * |t| * ↑N ^ (-σ) / σ):=by
  intro N s Npos σ_gt
  have neZero:s ≠ 0:=by
    contrapose! σ_gt
    simp only [Complex.ext_iff,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
      sub_self,add_zero,zero_re,add_im,mul_im,zero_add,zero_im,s] at σ_gt
    linarith
  have:1=1 / s*s:=by field_simp
  nth_rewrite 1 [this]
  rw [mul_assoc,norm_mul]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  . simp only [s,norm_div,norm_one]
    apply one_div_le_one_div (norm_pos_iff.mpr neZero) (by norm_num) |>.mpr
    apply le_trans t_gt.le ?_
    convert! abs_im_le_norm (σ+t*I);simp
  . have hσ:σ ∈ Ioc 0 2:=⟨(by linarith),hσ.2⟩
    simp only [s]
    have:=ZetaBnd_aux1 N (by omega) hσ (by linarith)
    simp only [div_cpow_eq_cpow_neg] at this
    convert! this using 1;congr;funext x;ring_nf
theorem DerivUpperBnd_aux6 {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2) :
    let N:=⌊|t|⌋₊;
    0 < N -> ↑N <= |t| -> ↑σ+↑t*I ≠ 1 -> 1 / 2 < σ ->
    2 * |t| * ↑N ^ (-σ) / σ <= 2*(8*A.exp):=by
  intro N Npos N_le_t neOne σ_gt
  rw [mul_div_assoc,mul_assoc]
  apply mul_le_mul_iff_right₀ (by norm_num) |>.mpr
  have h:=UpperBnd_aux6 t_gt ⟨σ_gt,hσ.2⟩ neOne Npos N_le_t |>.2.2
  apply le_trans (mul_le_mul_iff_right₀ (a:=|t|) (by positivity) |>.mpr h) ?_
  rw [<- mul_assoc,mul_comm _ 8,mul_assoc]
  gcongr
  convert! UpperBnd_aux2 t_gt hσ.1 using 1
  rw [mul_comm,<- Real.rpow_add_one (by positivity)];ring_nf
lemma DerivUpperBnd_aux7_1 {x σ t:ℝ} (hx:1 <= x) :
    let s:=↑σ+↑t*I;
    ‖(↑⌊x⌋+1 / 2 - ↑x)*(x:ℂ) ^ (-s - 1)*-↑x.log‖=|(↑⌊x⌋+1 / 2 - x)| * x ^ (-σ - 1)*x.log:=by
  have xpos:0 < x:=lt_of_lt_of_le (by norm_num) hx
  have:‖(x.log:ℂ)‖=x.log:=Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [<- norm_real,this,Complex.norm_cpow_eq_rpow_re_of_pos xpos,<- Real.norm_eq_abs,<- ofReal_ofNat,
    <- ofReal_inv,<- ofReal_add,<- ofReal_sub,<- ofReal_intCast,one_div]
lemma DerivUpperBnd_aux7_2 {x σ:ℝ} (hx:1 <= x) :
    |(↑⌊x⌋+1 / 2 - x)| * x ^ (-σ - 1)*x.log <= x ^ (-σ - 1)*x.log:=by
  rw [<- one_mul (x ^ (-σ - 1)*Real.log x),mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by bound)
  exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
lemma DerivUpperBnd_aux7_3 {x σ:ℝ} (xpos:0 < x) (σnz:σ ≠ 0) :
    HasDerivAt (fun t ↦ -(1 / σ ^ 2*t ^ (-σ)+1 / σ*t ^ (-σ)*Real.log t))
      (x ^ (-σ - 1)*Real.log x) x:=by
  have h1:=Real.hasDerivAt_rpow_const (p:=-σ) (Or.inl xpos.ne.symm)
  have h2:=h1.const_mul (1 / σ^2)
  have cancel:1 / σ^2*σ=1 / σ:=by field_simp
  rw [neg_mul,mul_neg,<- mul_assoc,cancel] at h2
  have h3:=Real.hasDerivAt_log xpos.ne.symm
  have h4:=HasDerivAt.mul (h1.const_mul (1 / σ)) h3
  have cancel:=Real.rpow_add xpos (-σ) (-1)
  have:-σ+-1=-σ - 1:=by rfl
  rw [<- Real.rpow_neg_one x,mul_assoc (1 / σ) (x ^ (-σ)),<- cancel,this] at h4
  convert! h2.add h4 |>.neg using 1
  field_simp;ring
lemma DerivUpperBnd_aux7_3' {a σ:ℝ} (apos:0 < a) (σnz:σ ≠ 0) :
    ∀ x ∈ Ici a,HasDerivAt (fun t ↦ -(1 / σ ^ 2*t ^ (-σ)+1 / σ*t ^ (-σ)*Real.log t))
      (x ^ (-σ - 1)*Real.log x) x:=by
  intro x hx
  simp at hx
  exact DerivUpperBnd_aux7_3 (by linarith) σnz
lemma DerivUpperBnd_aux7_nonneg {a σ:ℝ} (ha:1 <= a) :
    ∀ x ∈ Ioi a,0 ≤ x ^ (-σ - 1)*Real.log x:=by
  intro x hx
  simp at hx
  bound
lemma DerivUpperBnd_aux7_tendsto {σ:ℝ} (σpos:0 < σ) :
    Tendsto (fun t ↦ -(1 / σ ^ 2*t ^ (-σ)+1 / σ*t ^ (-σ)*Real.log t)) atTop (nhds 0):=by
  have h1:=tendsto_rpow_neg_atTop σpos
  have h2:=h1.const_mul (1 / σ^2)
  have h3:Tendsto (fun t:ℝ ↦ t ^ (-σ)*Real.log t) atTop (nhds 0):=by
    have:=Real.tendsto_pow_log_div_pow_atTop σ 1 σpos
    simp only [Real.rpow_one] at this
    apply Tendsto.congr' _ this
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_comm]
    apply div_rpow_eq_rpow_neg _ _ _ hx
  have h4:=h3.const_mul (1 / σ)
  have h5:=(h2.add h4).neg
  convert! h5 using 1
  . ext;ring
  simp
open MeasureTheory in
lemma DerivUpperBnd_aux7_4 {a σ:ℝ} (σpos:0 < σ) (ha:1 <= a) :
    IntegrableOn (fun x ↦ x ^ (-σ - 1)*Real.log x) (Ioi a) volume:=by
  apply integrableOn_Ioi_deriv_of_nonneg' (l:=0)
  . exact DerivUpperBnd_aux7_3' (by linarith) (by linarith)
  . exact DerivUpperBnd_aux7_nonneg ha
  . exact DerivUpperBnd_aux7_tendsto σpos
open MeasureTheory in
lemma DerivUpperBnd_aux7_5 {a σ:ℝ} (σpos:0 < σ) (ha:1 <= a) :
    IntegrableOn (fun x ↦ |(↑⌊x⌋+(1:ℝ) / 2 - x)| * x ^ (-σ - 1)*Real.log x)
      (Ioi a) volume:=by
  simp_rw [mul_assoc]
  apply Integrable.bdd_mul (c:=1 / 2) <| DerivUpperBnd_aux7_4 σpos ha
  . exact Measurable.aestronglyMeasurable <| Measurable.abs measurable_floor_add_half_sub
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs,_root_.abs_abs]
  exact  ZetaSum_aux1_3 x
open MeasureTheory in
lemma DerivUpperBnd_aux7_integral_eq {a σ:ℝ} (ha:1 <= a) (σpos:0 < σ) :
    ∫ (x:ℝ) in Ioi a,x ^ (-σ - 1)*Real.log x =
      1 / σ^2*a ^ (-σ)+1 / σ*a ^ (-σ)*Real.log a:=by
  convert! integral_Ioi_of_hasDerivAt_of_nonneg'
    (DerivUpperBnd_aux7_3' (by linarith) (by linarith))
    (DerivUpperBnd_aux7_nonneg ha) (DerivUpperBnd_aux7_tendsto σpos) using 1
  ring
open MeasureTheory in
theorem DerivUpperBnd_aux7 {A σ t:ℝ} (t_gt:3 < |t|) (hσ:σ ∈ Icc (1 - A / |t|.log) 2) :
    let N:=⌊|t|⌋₊;
    let s:=↑σ+↑t*I;
    0 < N -> ↑N <= |t| -> s ≠ 1 -> 1 / 2 < σ ->
    ‖s*∫ (x:ℝ) in Ioi (N:ℝ),(↑⌊x⌋+1 / 2 - ↑x)*(x:ℂ) ^ (-s - 1)*-↑x.log‖ <=
      6 * |t| * ↑N ^ (-σ) / σ * |t|.log:=by
  intro N s Npos N_le_t neOne σ_gt
  have σpos:0 < σ:=lt_trans (by norm_num) σ_gt
  rw [norm_mul,(by ring:6 * |t| * ↑N ^ (-σ) / σ*Real.log |t|=(2 * |t|)*(3*↑N ^ (-σ) / σ*Real.log |t|))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  . apply le_trans (by apply norm_add_le)
    simp [abs_of_pos σpos]
    linarith [hσ.2]
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x:ℝ) in Ioi (N:ℝ),‖(↑⌊x⌋+1 / 2 - ↑x)*(x:ℂ) ^ (-s - 1)*-↑x.log‖
    _=∫ (x:ℝ) in Ioi (N:ℝ),|(↑⌊x⌋+1 / 2 - x)| * x ^ (-σ - 1)*x.log:=by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact DerivUpperBnd_aux7_1 (lt_of_le_of_lt (mod_cast Npos) hx).le
    _ <= ∫ (x:ℝ) in Ioi (N:ℝ),x ^ (-σ - 1)*x.log:=by
      apply setIntegral_mono_on _ _ (by measurability)
      . intro x hx
        exact DerivUpperBnd_aux7_2 (lt_of_le_of_lt (mod_cast Npos) hx).le
      . apply DerivUpperBnd_aux7_5 σpos (mod_cast Npos)
      apply DerivUpperBnd_aux7_4 σpos (mod_cast Npos)
    _=1 / σ^2*N ^ (-σ)+1 / σ*N ^ (-σ)*Real.log N :=
      DerivUpperBnd_aux7_integral_eq (mod_cast Npos) σpos
    _ <= 3*↑N ^ (-σ) / σ * |t|.log:=by
      have h2:1 / σ*↑N ^ (-σ)*Real.log ↑N <= ↑N ^ (-σ) / σ*Real.log |t|:=calc
        _=↑N ^ (-σ) / σ*Real.log N:=by ring
        _ <= _:=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.log_le_log (mod_cast Npos) N_le_t
      have:2 <= 2*Real.log |t|:=by
        nth_rewrite 1  [<- mul_one 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact logt_gt_one t_gt.le |>.le
      have h1:1 / σ^2*↑N ^ (-σ) <= 2*↑N ^ (-σ) / σ*Real.log |t|:=calc
        1 / σ^2*↑N ^ (-σ)=(↑N ^ (-σ) / σ)*(1 / σ):=by ring
        _ <= ↑N ^ (-σ) / σ*(2*Real.log |t|):= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply le_trans _ this
          exact (one_div_le σpos (by norm_num)).mpr σ_gt.le
        _=_:=by ring
      convert! add_le_add h1 h2 using 1
      ring
lemma ZetaDerivUpperBnd' {A σ t:ℝ} (hA:A ∈ Ioc 0 (1 / 2)) (t_gt:3 < |t|)
    (hσ:σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C:=Real.exp A*59;
    let N:=⌊|t|⌋₊;
    let s:=σ+t*I;
    ‖∑ n ∈ Finset.range (N+1),-1 / (n:ℂ) ^ s*(Real.log n)‖ +
      ‖-(N:ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N)*(N:ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N)*(N:ℂ) ^ (-s) / 2‖ +
      ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1))‖ +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖
        <= C*Real.log |t| ^ 2:=by
  intros C N s
  obtain ⟨Npos,N_le_t,logt_gt,σ_gt,_,neOne⟩:=UpperBnd_aux hA t_gt hσ.1
  replace σ_gt:1 / 2 < σ:=by linarith [hA.2]
  calc _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      ‖-(N:ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N)*(N:ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N)*(N:ℂ) ^ (-s) / 2‖ +
      ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1))‖ +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖:=by
        gcongr;exact DerivUpperBnd_aux1 hA hσ.1 t_gt (by simp:(2:ℝ) <= 2)
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      ‖(Real.log N)*(N:ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N)*(N:ℂ) ^ (-s) / 2‖ +
      ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1))‖ +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖:=by
        gcongr;exact DerivUpperBnd_aux2 t_gt hσ Npos N_le_t neOne σ_gt
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      Real.exp A*2*(Real.log |t|) +
      ‖(Real.log N)*(N:ℂ) ^ (-s) / 2‖ +
      ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1))‖ +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖:=by
        gcongr;exact DerivUpperBnd_aux3 t_gt hσ Npos N_le_t neOne σ_gt
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      Real.exp A*2*(Real.log |t|) +
      Real.exp A*(Real.log |t|) +
      ‖(1*∫ (x:ℝ) in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1))‖ +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖:=by
        gcongr;exact DerivUpperBnd_aux4 t_gt hσ Npos N_le_t neOne σ_gt
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      Real.exp A*2*(Real.log |t|) +
      Real.exp A*(Real.log |t|) +
      1 / 3*(2 * |t| * N ^ (-σ) / σ) +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖:=by
        gcongr;exact DerivUpperBnd_aux5 t_gt hσ Npos σ_gt
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      Real.exp A*2*(Real.log |t|) +
      Real.exp A*(Real.log |t|) +
      1 / 3*(2*(8*Real.exp A)) +
      ‖s*∫ (x:ℝ) in Ioi (N:ℝ),
        (⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-s - 1)*-(Real.log x)‖:=by
        gcongr;exact DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      Real.exp A*2*(Real.log |t|) +
      Real.exp A*(Real.log |t|) +
      1 / 3*(2*(8*Real.exp A)) +
      (6 * |t| * N ^ (-σ) / σ)*(Real.log |t|):=by
        gcongr;exact DerivUpperBnd_aux7 t_gt hσ Npos N_le_t neOne σ_gt
    _ <= Real.exp A*2*(Real.log |t|) ^ 2 +
      Real.exp A*2*(1 / 3) +
      Real.exp A*2*(Real.log |t|) +
      Real.exp A*(Real.log |t|) +
      1 / 3*(2*(8*Real.exp A)) +
      (6*(8*Real.exp A))*(Real.log |t|):=by
        gcongr;convert! mul_le_mul_of_nonneg_left (DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt) (by norm_num:(0:ℝ) <= 3) using 1 <;> ring
    _ <= _:=by
      simp only [C]
      ring_nf
      rw [(by ring:A.exp * |t|.log ^ 2*59=A.exp * |t|.log ^ 2*6+A.exp * |t|.log ^ 2*51 +
        A.exp * |t|.log ^ 2*2)]
      nth_rewrite 1 [<- mul_one A.exp]
      gcongr
      swap
      . nth_rewrite 1 [<- mul_one |t|.log,(by ring:|t|.log ^ 2=|t|.log * |t|.log)]
        gcongr
      nlinarith
lemma ZetaDerivUpperBnd :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Icc (1 - A / Real.log |t|) 2),
    ‖(deriv riemannZeta) (σ+t*I)‖ <= C*Real.log |t| ^ 2:=by
  obtain ⟨A,hA,_,_,_⟩:=ZetaUpperBnd
  let C:=Real.exp A*59
  refine ⟨A,hA,C,by positivity,?_⟩
  intro σ t t_gt ⟨σ_ge,σ_le⟩
  obtain ⟨Npos,N_le_t,_,_,σPos,neOne⟩:=UpperBnd_aux hA t_gt σ_ge
  rw [<- DerivZeta0EqDerivZeta Npos (by simp [σPos]) neOne]
  set N:ℕ:=⌊|t|⌋₊
  rw [(HasDerivAtZeta0 Npos (s:=σ+t*I) (by simp [σPos]) neOne).deriv]
  dsimp only [ζ₀']
  rw [<- add_assoc]
  set aa:=∑ n ∈ Finset.range (N+1),-1 / (n:ℂ) ^ (σ+t*I)*(Real.log n)
  set bb:=-(N:ℂ) ^ (1 - (σ+t*I)) / (1 - (σ+t*I)) ^ 2
  set cc:=(Real.log N)*(N:ℂ) ^ (1 - (σ+t*I)) / (1 - (σ+t*I))
  set dd:=(Real.log N)*(N:ℂ) ^ (-(σ+t*I)) / 2
  set ee:=1*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(σ+t*I) - 1)
  set ff:=(σ+t*I)*∫ x in Ioi (N:ℝ),(⌊x⌋+1 / 2 - x)*(x:ℂ) ^ (-(σ+t*I) - 1)*-(Real.log x)
  rw [(by ring:aa+(bb+cc)+dd+ee+ff=aa+bb+cc+dd+ee+ff)]
  apply le_trans (by apply norm_add₆_le) ?_
  convert! ZetaDerivUpperBnd' hA t_gt ⟨σ_ge,σ_le⟩
lemma Tendsto_nhdsWithin_punctured_map_add {f:ℝ -> ℝ} (a x:ℝ)
    (f_mono:StrictMono f) (f_iso:Isometry f) :
    Tendsto (fun y ↦ f y+a) (𝓝[>] x) (𝓝[>] (f x+a)):=by
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro v hv
  simp only [mem_nhdsWithin] at hv
  obtain ⟨u,hu,hu2,hu3⟩:=hv
  let t:={x | f x+a ∈ u}
  have:t ∩ Ioi x ∈ 𝓝[>] x:=by
    simp only [mem_nhdsWithin]
    use t
    simp only [subset_inter_iff,inter_subset_left,inter_subset_right,and_self,
      and_true,t,mem_setOf_eq]
    refine ⟨?_,by simp [hu2]⟩
    simp only [Metric.isOpen_iff,gt_iff_lt,mem_setOf_eq] at hu ⊢
    intro x hx
    obtain ⟨ε,εpos,hε⟩:=hu (f x+a) hx
    simp only [Metric.ball,setOf_subset_setOf] at hε ⊢
    exact ⟨ε,εpos,fun _ hy ↦ hε (by simp [isometry_iff_dist_eq.mp f_iso,hy])⟩
  filter_upwards [this]
  intro b hb
  simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,t] at hb
  refine hu3 ?_
  simp only [mem_inter_iff,mem_Ioi,add_lt_add_iff_right]
  exact ⟨hb.1,f_mono hb.2⟩
lemma Tendsto_nhdsWithin_punctured_add (a x:ℝ) :
    Tendsto (fun y ↦ y+a) (𝓝[>] x) (𝓝[>] (x+a)) :=
  Tendsto_nhdsWithin_punctured_map_add a x strictMono_id isometry_id
lemma riemannZeta_isBigO_near_one_horizontal :
    (fun x:ℝ ↦ riemannZeta (1+x)) =O[𝓝[>] 0] (fun x ↦ (1:ℂ) / x):=by
  have:(fun w:ℂ ↦ riemannZeta (1+w)) =O[𝓝[≠] 0] (1 / ·):=by
    have H:Tendsto (fun w ↦ w*riemannZeta (1+w)) (𝓝[≠] 0) (𝓝 1):=by
      convert! Tendsto.comp (f:=fun w ↦ 1+w) riemannZeta_residue_one ?_ using 1
      . ext w
        simp only [Function.comp_apply,add_sub_cancel_left]
      . refine tendsto_iff_comap.mpr <| map_le_iff_le_comap.mp <| Eq.le ?_
        convert! Homeomorph.map_punctured_nhds_eq (Homeomorph.addLeft (1:ℂ)) 0 using 2 <;> simp
    exact ((Asymptotics.isBigO_mul_iff_isBigO_div eventually_mem_nhdsWithin).mp <|
      Tendsto.isBigO_one ℂ H).trans <| Asymptotics.isBigO_refl ..
  exact (isBigO_comp_ofReal_nhds_ne this).mono <| nhdsGT_le_nhdsNE 0
lemma ZetaNear1BndFilter :
    (fun σ:ℝ ↦ riemannZeta σ) =O[𝓝[>](1:ℝ)] (fun σ ↦ (1:ℂ) / (σ - 1)):=by
  have:=Tendsto_nhdsWithin_punctured_add (a:=-1) (x:=1)
  simp only [add_neg_cancel,<- sub_eq_add_neg] at this
  have:=riemannZeta_isBigO_near_one_horizontal.comp_tendsto this
  convert! this using 1 <;> {ext;simp}
lemma ZetaNear1BndExact :
    ∃ (c:ℝ) (_:0 < c),∀ (σ:ℝ) (_:σ ∈ Ioc 1 2),‖riemannZeta σ‖ ≤ c / (σ - 1):=by
  have:=ZetaNear1BndFilter
  rw [Asymptotics.isBigO_iff] at this
  obtain ⟨c,U,hU,V,hV,h⟩:=this
  obtain ⟨T,hT,T_open,h1T⟩:=mem_nhds_iff.mp hU
  obtain ⟨ε,εpos,hε⟩:=Metric.isOpen_iff.mp T_open 1 h1T
  simp only [Metric.ball] at hε
  replace hε:Ico 1 (1+ε) ⊆ U:=by
    refine subset_trans (subset_trans ?_ hε) hT
    intro x hx
    simp only [mem_Ico] at hx
    simp only [dist,abs_lt]
    exact ⟨by linarith,by linarith⟩
  let W:=Icc (1+ε) 2
  have W_compact:IsCompact {ofReal z | z ∈ W} :=
    IsCompact.image isCompact_Icc continuous_ofReal
  have cont:ContinuousOn riemannZeta {ofReal z | z ∈ W}:=by
    apply HasDerivAt.continuousOn (f':=(deriv riemannZeta))
    intro σ hσ
    exact (differentiableAt_riemannZeta (by contrapose! hσ;simp [W,hσ,εpos])).hasDerivAt
  obtain ⟨C,hC⟩:=IsCompact.exists_bound_of_continuousOn W_compact cont
  let C':=max (C+1) 1
  replace hC:∀ (σ:ℝ),σ ∈ W -> ‖riemannZeta σ‖ < C':=by
    intro σ hσ
    simp only [lt_max_iff,C']
    have:=hC σ
    simp only [mem_setOf_eq,ofReal_inj,exists_eq_right] at this
    exact Or.inl <| lt_of_le_of_lt (this hσ) (by norm_num)
  have Cpos:0 < C':=by simp [C']
  use max (2*C') c,(by simp [Cpos])
  intro σ ⟨σ_ge,σ_le⟩
  by_cases hσ:σ ∈ U ∩ V
  . simp only [<- h,mem_setOf_eq] at hσ
    apply le_trans hσ ?_
    norm_cast
    have:0 <= 1 / (σ - 1):=by apply one_div_nonneg.mpr;linarith
    simp only [Real.norm_eq_abs,abs_eq_self.mpr this,mul_div,mul_one]
    exact div_le_div₀ (by simp [Cpos.le]) (by simp) (by linarith) (by rfl)
  . replace hσ:σ ∈ W:=by
      simp only [mem_inter_iff,hV σ_ge,and_true] at hσ
      simp only [mem_Icc,σ_le,and_true,W]
      contrapose! hσ;exact hε ⟨σ_ge.le,hσ⟩
    apply le_trans (hC σ hσ).le ((le_div_iff₀ (by linarith)).mpr ?_)
    rw [le_max_iff,mul_comm 2];exact Or.inl <| mul_le_mul_of_nonneg_left (by linarith) Cpos.le
lemma norm_zeta_product_ge_one {x:ℝ} (hx:0 < x) (y:ℝ) :
    ‖riemannZeta (1+x) ^ 3*riemannZeta (1+x+I*y) ^ 4*riemannZeta (1+x+2*I*y)‖ >= 1:=by
  have h₀:1 < ( 1+x:ℂ).re:=by simp[hx]
  have h₁:1 < (1+x+I*y).re:=by simp [hx]
  have h₂:1 < (1+x+2*I*y).re:=by simp [hx]
  simpa only [one_pow,norm_mul,norm_pow,DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta,h₀,h₁,h₂] using!
    DirichletCharacter.norm_LSeries_product_ge_one (1:DirichletCharacter ℂ 1) hx y
theorem ZetaLowerBound1_aux1 {σ t:ℝ} (this:1 <= ‖riemannZeta σ‖ ^ (3:ℝ)*‖riemannZeta (σ+I*t)‖ ^ (4:ℝ)*‖riemannZeta (σ+2*I*t)‖) :
  ‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4)*‖riemannZeta (σ+t*I)‖ >= 1:=by
  use (one_le_pow_iff_of_nonneg (by bound) four_ne_zero).1 (by_contra (this.not_gt ∘ ?_))
  simp_rw [mul_pow,<- Real.rpow_natCast,<- Real.rpow_mul (norm_nonneg _)]
  norm_num [mul_right_comm,mul_comm (t:ℂ),mul_pow]
lemma ZetaLowerBound1 {σ t:ℝ} (σ_gt:1 < σ) :
    ‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4)*‖riemannZeta (σ+t*I)‖ >= 1:=by
  have:=norm_zeta_product_ge_one (x:=σ - 1) (by linarith) t
  simp_rw [ge_iff_le,norm_mul,norm_pow,ofReal_sub,ofReal_one,add_sub_cancel,<- Real.rpow_natCast]
    at this
  apply ZetaLowerBound1_aux1 this
lemma ZetaLowerBound2 {σ t:ℝ} (σ_gt:1 < σ) :
    1 / (‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4)) <= ‖riemannZeta (σ+t*I)‖:=by
  have:=ZetaLowerBound1 (t:=t) σ_gt
  exact (div_le_iff₀' (pos_of_mul_pos_left (one_pos.trans_le this) (norm_nonneg _) ) ).mpr this
theorem ZetaLowerBound3_aux1 (A:ℝ) (ha:A ∈ Ioc 0 (1 / 2)) (t:ℝ)
  (ht_2:3 < |2*t|):0 < A / Real.log |2*t|:=by
  exact div_pos ha.1 <| Real.log_pos (by linarith)
theorem ZetaLowerBound3_aux2 {C:ℝ}
  {σ t:ℝ}
  (ζ_2t_bound:‖riemannZeta (σ+(2*t)*I)‖ <= C*Real.log |2*t|) :
  ‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4) <= (C*Real.log |2*t|) ^ ((1:ℝ) / 4):=by
  bound
theorem ZetaLowerBound3_aux3 (C:ℝ) (c_near:ℝ) {σ:ℝ} (t:ℝ) (σ_gt:1 < σ) :
  c_near ^ ((3:ℝ) / 4)*((-1+σ) ^ ((3:ℝ) / 4))⁻¹*C ^ ((1:ℝ) / 4)*Real.log |t*2| ^ ((1:ℝ) / 4) =
    c_near ^ ((3:ℝ) / 4)*C ^ ((1:ℝ) / 4)*Real.log |t*2| ^ ((1:ℝ) / 4)*(-1+σ) ^ (-(3:ℝ) / 4):=by
  exact (symm) (.trans (by rw [neg_div,Real.rpow_neg (by linarith)]) (by ring))
theorem ZetaLowerBound3_aux4 (C:ℝ) (hC:0 < C)
  (c_near:ℝ) (hc_near:0 < c_near) {σ:ℝ} (t:ℝ) (ht:3 < |t|)
  (σ_gt:1 < σ)
   :
  0 < c_near ^ ((3:ℝ) / 4)*(σ - 1) ^ (-(3:ℝ) / 4)*C ^ ((1:ℝ) / 4)*Real.log |2*t| ^ ((1:ℝ) / 4):=by
  match sub_pos.mpr σ_gt with | S => match Real.log_pos (by simp;linarith:abs (2 *t) > 1) with | S => positivity
theorem ZetaLowerBound3_aux5
  {σ:ℝ} (t:ℝ)
  (this:‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4)*‖riemannZeta (σ+t*I)‖ >= 1) :
  0 < ‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4) :=
  pos_of_mul_pos_left (this.trans_lt' zero_lt_one) (norm_nonneg _)
lemma ZetaLowerBound3 :
    ∃ c > 0,∀ {σ:ℝ} (_:σ ∈ Ioc 1 2) (t:ℝ) (_:3 < |t|),
    c*(σ - 1) ^ ((3:ℝ) / 4) / (Real.log |t|) ^ ((1:ℝ) / 4) <= ‖riemannZeta (σ+t*I)‖:=by
  obtain ⟨A,ha,C,hC,h_upper⟩:=ZetaUpperBnd
  obtain ⟨c_near,hc_near,h_near⟩:=ZetaNear1BndExact
  use 1 / (c_near ^ ((3:ℝ) / 4)*(2*C) ^ ((1:ℝ) / 4)),by positivity
  intro σ hσ t ht
  obtain ⟨σ_gt,σ_le⟩:=hσ
  have lower:=ZetaLowerBound2 (t:=t) σ_gt
  apply le_trans _ lower
  have ζ_σ_bound:‖riemannZeta σ‖ <= c_near / (σ - 1):=by
    exact h_near σ ⟨σ_gt,σ_le⟩
  have ht_2:3 < |2*t|:=by simp only [abs_mul,Nat.abs_ofNat];linarith
  have σ_in_range:σ ∈ Icc (1 - A / Real.log |2*t|) 2:=by
    constructor
    .
      have:0 < A / Real.log |2*t|:=by
        exact ZetaLowerBound3_aux1 A ha t ht_2
      nlinarith
    . exact σ_le
  have ζ_2t_bound:=h_upper σ (2*t) ht_2 σ_in_range
  have denom_bound:‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4) <=
      (c_near / (σ - 1)) ^ ((3:ℝ) / 4)*(C*Real.log |2*t|) ^ ((1:ℝ) / 4):=by
    apply mul_le_mul
    . apply Real.rpow_le_rpow (norm_nonneg _) ζ_σ_bound (by norm_num)
    . apply ZetaLowerBound3_aux2
      convert! ζ_2t_bound
      norm_cast
    . apply Real.rpow_nonneg (norm_nonneg _)
    . apply Real.rpow_nonneg (div_nonneg (by linarith) (by linarith))
  have:(c_near / (σ - 1)) ^ ((3:ℝ) / 4)*(C*Real.log |2*t|) ^ ((1:ℝ) / 4) =
         c_near ^ ((3:ℝ) / 4)*(σ - 1) ^ (-(3:ℝ) / 4)*C ^ ((1:ℝ) / 4)*(Real.log |2*t|) ^ ((1:ℝ) / 4):=by
    rw [Real.div_rpow (by linarith) (by linarith),Real.mul_rpow (by linarith) (Real.log_nonneg (by linarith))]
    ring_nf
    exact ZetaLowerBound3_aux3 _ _ _ σ_gt
  rw [this] at denom_bound
  have pos_left:0 < c_near ^ ((3:ℝ) / 4)*(σ - 1) ^ (-(3:ℝ) / 4)*C ^ ((1:ℝ) / 4)*(Real.log |2*t|) ^ ((1:ℝ) / 4):=by
    apply ZetaLowerBound3_aux4 C hC c_near hc_near t ht σ_gt
  have pos_right:0 < ‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4):=by
    apply ZetaLowerBound3_aux5 _ <| ZetaLowerBound1 (t:=t) σ_gt
  use (div_le_div_of_nonneg_left zero_le_one pos_right denom_bound).trans' ?_
  simp_rw [abs_mul,abs_two,neg_div,Real.rpow_neg (sub_pos.2 σ_gt).le] at *
  have hlog:0 < Real.log |t|:=Real.log_pos <| ht.trans' <| by norm_num
  have:0 < Real.log |t| ^ (1 / 4:ℝ):=Real.rpow_pos_of_pos hlog _
  have hlog2:0 < Real.log (2 * |t|):=Real.log_pos <| ht_2.trans' <| by norm_num
  have:0 < Real.log (2 * |t|) ^ (1 / 4:ℝ):=Real.rpow_pos_of_pos hlog2 (1 / 4)
  field_simp
  rw [Real.mul_rpow two_pos.le hC.le]
  move_mul [C ^ (1 / 4)]
  rw [mul_le_mul_iff_left₀]
  swap
  . positivity
  rw [<- Real.mul_rpow two_pos.le hlog.le]
  apply Real.rpow_le_rpow hlog2.le ?_ (by norm_num)
  rw [<- Real.log_rpow (ht.trans' (by norm_num))]
  apply Real.log_le_log (ht_2.trans' (by norm_num))
  rw [Real.rpow_two,sq]
  gcongr
  exact ht.trans' (by norm_num) |>.le
lemma ZetaInvBound1 {σ t:ℝ} (σ_gt:1 < σ) :
    1 / ‖riemannZeta (σ+t*I)‖ <= ‖riemannZeta σ‖ ^ ((3:ℝ) / 4)*‖riemannZeta (σ+2*t*I)‖ ^ ((1:ℝ) / 4):=by
  apply (div_le_iff₀ ?_).mpr
  . apply (Real.rpow_le_rpow_iff (z:=4) (by norm_num) ?_ (by norm_num)).mp
    . simp only [Real.one_rpow]
      rw [Real.mul_rpow,Real.mul_rpow,<- Real.rpow_mul,<- Real.rpow_mul]
      . simp only [isUnit_iff_ne_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          IsUnit.div_mul_cancel,Real.rpow_one]
        conv => rw [mul_assoc];rhs;rhs;rw [mul_comm]
        rw [<- mul_assoc]
        have:=norm_zeta_product_ge_one (x:=σ - 1) (by linarith) t
        simp_rw [ge_iff_le,norm_mul,norm_pow,ofReal_sub,ofReal_one,add_sub_cancel,<- Real.rpow_natCast] at this
        convert! this using 3 <;> ring_nf
      any_goals ring_nf
      any_goals apply norm_nonneg
      any_goals apply Real.rpow_nonneg <| norm_nonneg _
      apply mul_nonneg <;> apply Real.rpow_nonneg <| norm_nonneg _
    . refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> simp [Real.rpow_nonneg]
  . have s_ne_one:σ+t*I ≠ 1:=by
      contrapose! σ_gt;apply le_of_eq;apply And.left;simpa [Complex.ext_iff] using! σ_gt
    simpa using! riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma Ioi_union_Iio_mem_cocompact {a:ℝ} (ha:0 <= a):Ioi (a:ℝ) ∪ Iio (-a:ℝ) ∈ cocompact ℝ:=by
  simp only [Filter.mem_cocompact]
  use Icc (-a) a
  constructor
  . exact isCompact_Icc
  . rw [@compl_subset_iff_union,<- union_assoc,Icc_union_Ioi_eq_Ici,union_comm,Iio_union_Ici]
    linarith
lemma lt_abs_mem_cocompact {a:ℝ} (ha:0 <= a):{t | a < |t|} ∈ cocompact ℝ:=by
  convert! Ioi_union_Iio_mem_cocompact ha using 1;ext t
  simp only [mem_setOf_eq,mem_union,mem_Ioi,mem_Iio,lt_abs,lt_neg]
lemma ZetaInvBound2 :
    ∃ C > 0,∀ {σ:ℝ} (_:σ ∈ Ioc 1 2) (t:ℝ) (_:3 < |t|),
    1 / ‖riemannZeta (σ+t*I)‖ <= C*(σ - 1) ^ (-(3:ℝ) / 4)*(Real.log |t|) ^ ((1:ℝ) / 4):=by
  obtain ⟨A,ha,C,hC,h⟩:=ZetaUpperBnd
  obtain ⟨c,hc,h_inv⟩:=ZetaNear1BndExact
  refine ⟨(2*C) ^ ((1:ℝ)/ 4)*c ^ ((3:ℝ)/ 4),by positivity,?_⟩
  intro σ hσ t t_gt
  obtain ⟨σ_gt,σ_le⟩:=hσ
  have ht':3 < |2*t|:=by simp only [abs_mul,Nat.abs_ofNat];linarith
  have hnezero: ((σ - 1) / c) ^ (-3 / 4:ℝ) ≠ 0:=by
    have:(σ - 1) / c ≠ 0:=ne_of_gt <| div_pos (by linarith) hc
    contrapose! this
    rwa [Real.rpow_eq_zero (div_nonneg (by linarith) hc.le) (by norm_num)] at this
  calc
    _ <= ‖‖riemannZeta σ‖ ^ (3 / 4:ℝ)*‖riemannZeta (↑σ+2*↑t*I)‖ ^ (1 / 4:ℝ)‖:=?_
    _ <= ‖((σ - 1) / c) ^ (-3 / 4:ℝ)*‖riemannZeta (↑σ+2*↑t*I)‖ ^ (1 / 4:ℝ)‖:=?_
    _ <= ‖((σ - 1) / c) ^ (-3 / 4:ℝ)*C ^ (1 / 4:ℝ)*(Real.log |2*t|) ^ (1 / 4:ℝ)‖:=?_
    _ <= ‖((σ - 1) / c) ^ (-3 / 4:ℝ)*C ^ (1 / 4:ℝ)*(Real.log (|t| ^ 2)) ^ (1 / 4:ℝ)‖:=?_
    _=‖((σ - 1)) ^ (-3 / 4:ℝ)*c ^ (3 / 4:ℝ)*(C ^ (1 / 4:ℝ)*(Real.log (|t| ^ 2)) ^ (1 / 4:ℝ))‖:=?_
    _=‖((σ - 1)) ^ (-3 / 4:ℝ)*c ^ (3 / 4:ℝ)*((2*C) ^ (1 / 4:ℝ)*Real.log |t| ^ (1 / 4:ℝ))‖:=?_
    _=_:=?_
  . simp only [norm_mul]
    convert! ZetaInvBound1 σ_gt using 2
    <;> exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
  . have bnd1: ‖riemannZeta σ‖ ^ (3 / 4:ℝ) <= ((σ - 1) / c) ^ (-(3:ℝ) / 4):=by
      have:((σ - 1) / c) ^ (-(3:ℝ) / 4)=(((σ - 1) / c) ^ (-1:ℝ)) ^ (3 / 4:ℝ):=by
        rw [<- Real.rpow_mul ?_]
        . ring_nf
        . exact div_nonneg (by linarith) hc.le
      rw [this]
      apply Real.rpow_le_rpow (by simp [norm_nonneg]) ?_ (by norm_num)
      convert! h_inv σ ⟨σ_gt,σ_le⟩ using 1;simp [Real.rpow_neg_one,inv_div]
    simp only [norm_mul]
    apply (mul_le_mul_iff_left₀ ?_).mpr
    . convert! bnd1 using 1
      . exact abs_eq_self.mpr <| Real.rpow_nonneg (norm_nonneg _) _
      . exact abs_eq_self.mpr <| Real.rpow_nonneg (div_nonneg (by linarith) hc.le) _
    . apply lt_iff_le_and_ne.mpr ⟨(by simp),?_⟩
      have:riemannZeta (↑σ+2*↑t*I) ≠ 0:=by
        apply riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
      symm;exact fun h2 ↦ this (by simpa using! h2)
  . replace h:=h σ (2*t) (by simpa using! ht') ⟨?_,σ_le⟩
    . have:0 <= Real.log |2*t|:=Real.log_nonneg (by linarith)
      conv => rhs;rw [mul_assoc,<- Real.mul_rpow hC.le this]
      rw [norm_mul,norm_mul]
      conv => rhs;rhs;rw [Real.norm_rpow_of_nonneg <| mul_nonneg hC.le this]
      conv => lhs;rhs;rw [Real.norm_rpow_of_nonneg <| norm_nonneg _]
      apply (mul_le_mul_iff_right₀ ?_).mpr
      . apply Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
        convert! h using 1
        . simp
        . rw [Real.norm_eq_abs,abs_eq_self.mpr <| mul_nonneg hC.le this]
      . simpa only [Real.norm_eq_abs,abs_pos]
    . linarith [(div_nonneg ha.1.le (Real.log_nonneg (by linarith)):0 <= A / Real.log |2*t|)]
  . simp only [Real.log_abs,norm_mul]
    apply (mul_le_mul_iff_right₀ ?_).mpr
    . rw [<- Real.log_abs,Real.norm_rpow_of_nonneg <| Real.log_nonneg (by linarith)]
      have:1 <= |(|t| ^ 2)|:=by
        simp only [_root_.sq_abs,_root_.abs_pow,one_le_sq_iff_one_le_abs]
        linarith
      conv => rhs;rw [<- Real.log_abs,Real.norm_rpow_of_nonneg <| Real.log_nonneg this]
      apply Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
      . rw [Real.norm_eq_abs,abs_eq_self.mpr <| Real.log_nonneg (by linarith)]
        rw [abs_eq_self.mpr <| Real.log_nonneg this,abs_mul,Real.log_abs,Nat.abs_ofNat]
        apply Real.log_le_log (mul_pos (by norm_num) (by linarith)) (by nlinarith)
    . apply mul_pos (abs_pos.mpr hnezero) (abs_pos.mpr ?_)
      have:C ≠ 0:=ne_of_gt hC
      contrapose! this;rwa [Real.rpow_eq_zero (by linarith) (by norm_num)] at this
  . have:(-3:ℝ) / 4=-((3:ℝ)/ 4):=by norm_num
    simp only [norm_mul,mul_eq_mul_right_iff,this,<- mul_assoc];left;left
    conv => lhs;rw [Real.div_rpow (by linarith) hc.le,Real.rpow_neg hc.le,div_inv_eq_mul,norm_mul]
  . simp only [Real.log_pow,Nat.cast_ofNat,norm_mul,Real.norm_eq_abs]
    congr! 1
    rw [Real.mul_rpow (by norm_num) hC.le,Real.mul_rpow (by norm_num) <|
        Real.log_nonneg (by linarith),abs_mul,abs_mul,<- mul_assoc,mul_comm _ |2 ^ (1 / 4)|]
  . simp only [norm_mul,Real.norm_eq_abs]
    have:(2*C) ^ ((1:ℝ)/ 4)*c ^ ((3:ℝ)/ 4) =
      |(2*C) ^ ((1:ℝ)/ 4)*c ^ ((3:ℝ)/ 4)|:=by
      rw [abs_eq_self.mpr (by apply mul_nonneg <;> (apply Real.rpow_nonneg;linarith))]
    rw [this,abs_mul,abs_eq_self.mpr (by apply Real.rpow_nonneg;linarith),abs_eq_self.mpr (by positivity),
      abs_eq_self.mpr (by positivity),abs_eq_self.mpr (by apply Real.rpow_nonneg (Real.log_nonneg (by linarith)))]
    ring_nf
lemma deriv_fun_re {t:ℝ} {f:ℂ -> ℂ} (diff:∀ (σ:ℝ),DifferentiableAt ℂ f (↑σ+↑t*I)) :
    (deriv fun {σ₂:ℝ} ↦ f (σ₂+t*I))=fun (σ:ℝ) ↦ deriv f (σ+t*I):=by
  ext σ
  have:=deriv_comp (h:=fun (σ:ℝ) ↦ σ+t*I) (h₂:=f) σ (diff σ) ?_
  . simp only [deriv_add_const',_root_.deriv_ofReal,mul_one] at this
    exact this
  . apply DifferentiableAt.add_const _ <| differentiableAt_ofReal σ
lemma Zeta_eq_int_derivZeta {σ₁ σ₂ t:ℝ} (t_ne_zero:t ≠ 0) :
    (∫ σ in σ₁..σ₂,(deriv riemannZeta) (σ+t*I))=riemannZeta (σ₂+t*I) - riemannZeta (σ₁+t*I):=by
  have diff:∀ (σ:ℝ),DifferentiableAt ℂ riemannZeta (σ+t*I):=by
    intro σ
    refine differentiableAt_riemannZeta ?_
    contrapose! t_ne_zero;apply And.right;simpa [Complex.ext_iff] using! t_ne_zero
  apply intervalIntegral.integral_deriv_eq_sub'
  . exact deriv_fun_re diff
  . intro s _
    apply DifferentiableAt.comp
    . exact (diff s).restrictScalars ℝ
    . exact DifferentiableAt.add_const (c:=t*I) <| differentiableAt_ofReal _
  . apply ContinuousOn.comp (g:=(deriv riemannZeta)) ?_ ?_ (mapsTo_image _ _)
    . apply HasDerivAt.continuousOn (f':=deriv <| (deriv riemannZeta))
      intro x hx
      apply hasDerivAt_deriv_iff.mpr
      replace hx:x ≠ 1:=by
        contrapose! hx
        simp only [hx,mem_image,Complex.ext_iff,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,
          I_im,mul_one,sub_self,add_zero,one_re,add_im,mul_im,zero_add,one_im,not_exists,
          not_and]
        exact fun _ _ _ ↦ t_ne_zero
      exact differentiableAt_deriv_riemannZeta hx
    . exact continuous_ofReal.continuousOn.add continuousOn_const
lemma Zeta_diff_Bnd :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ₁ σ₂:ℝ) (t:ℝ) (_:3 < |t|)
    (_:1 - A / Real.log |t| <= σ₁) (_:σ₂ <= 2) (_:σ₁ < σ₂),
    ‖riemannZeta (σ₂+t*I) - riemannZeta (σ₁+t*I)‖ <=  C*Real.log |t| ^ 2*(σ₂ - σ₁):=by
  obtain ⟨A,hA,C,Cpos,hC⟩:=ZetaDerivUpperBnd
  refine ⟨A,hA,C,Cpos,?_⟩
  intro σ₁ σ₂ t t_gt σ₁_ge σ₂_le σ₁_lt_σ₂
  have t_ne_zero:t ≠ 0:=by contrapose! t_gt;simp only [t_gt,abs_zero,Nat.ofNat_nonneg]
  rw [<- Zeta_eq_int_derivZeta t_ne_zero]
  convert! intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  . congr;rw [_root_.abs_of_nonneg (by linarith)]
  . intro σ hσ;rw [uIoc_of_le σ₁_lt_σ₂.le,mem_Ioc] at hσ
    exact hC σ t t_gt ⟨le_trans σ₁_ge hσ.1.le,le_trans hσ.2 σ₂_le⟩
lemma ZetaInvBnd_aux' {t:ℝ} (logt_gt_one:1 < Real.log |t|):Real.log |t| < Real.log |t| ^ 9:=by
  nth_rewrite 1 [<- Real.rpow_one <| Real.log |t|]
  exact mod_cast Real.rpow_lt_rpow_left_iff (y:=1) (z:=9) logt_gt_one |>.mpr (by norm_num)
lemma ZetaInvBnd_aux {t:ℝ} (logt_gt_one:1 < Real.log |t|):Real.log |t| <= Real.log |t| ^ 9 :=
    ZetaInvBnd_aux' logt_gt_one |>.le
lemma ZetaInvBnd_aux2 {A C₁ C₂:ℝ} (Apos:0 < A) (C₁pos:0 < C₁) (C₂pos:0 < C₂)
    (hA:A <= 1 / 2*(C₁ / (C₂*2)) ^ (4:ℝ)) :
    0 < (C₁*A ^ (3 / 4:ℝ) - C₂*2*A)⁻¹:=by
  simp only [inv_pos,sub_pos]
  apply div_lt_iff₀ (by positivity) |>.mp
  rw [div_eq_mul_inv,<- Real.rpow_neg (by positivity),mul_assoc]
  apply lt_div_iff₀' (by positivity) |>.mp
  nth_rewrite 1 [<- Real.rpow_one A]
  rw [<- Real.rpow_add (by positivity)]
  norm_num
  apply Real.rpow_lt_rpow_iff (z:=4) (by positivity) (by positivity) (by positivity) |>.mp
  rw [<- Real.rpow_mul (by positivity)]
  norm_num
  apply lt_of_le_of_lt hA
  rw [div_mul_comm,mul_one,Real.rpow_ofNat]
  apply half_lt_self
  positivity
lemma ZetaInvBnd :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / (Real.log |t|) ^ 9) (1+A / (Real.log |t|) ^ 9)),
    1 / ‖riemannZeta (σ+t*I)‖ <= C*(Real.log |t|) ^ (7:ℝ):=by
  obtain ⟨C',C'pos,hC₁⟩:=ZetaInvBound2
  obtain ⟨A',hA',C₂,C₂pos,hC₂⟩:=Zeta_diff_Bnd
  set C₁:=1 / C'
  let A:=min A' <| (1 / 2:ℝ)*(C₁ / (C₂*2)) ^ (4:ℝ)
  have Apos:0 < A:=by have:=hA'.1;positivity
  have Ale:A <= 1 / 2:=by dsimp only [A];apply min_le_iff.mpr;left;exact hA'.2
  set C:=(C₁*A ^ (3 / 4:ℝ) - C₂*2*A)⁻¹
  have Cpos:0 < C:=by
    refine ZetaInvBnd_aux2 (by positivity) (by positivity) (by positivity) ?_
    apply min_le_right
  refine ⟨A,⟨Apos,by linarith [hA'.2]⟩ ,C,Cpos,?_⟩
  intro σ t t_gt hσ
  have logt_gt_one:=logt_gt_one t_gt.le
  have σ_ge:1 - A / Real.log |t| <= σ:=by
    apply le_trans ?_ hσ.1
    suffices A / Real.log |t| ^ 9 <= A / Real.log |t| by linarith
    exact div_le_div₀ Apos.le (by rfl) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  obtain ⟨_,_,neOne⟩:=UpperBnd_aux ⟨Apos,Ale⟩ t_gt σ_ge
  set σ':=1+A / Real.log |t| ^ 9
  have σ'_gt:1 < σ':=by simp only [σ',lt_add_iff_pos_right];positivity
  have σ'_le:σ' <= 2:=by
    simp only [σ']
    suffices A / Real.log |t| ^ 9 < 1 by linarith
    apply div_lt_one (by positivity) |>.mpr
    exact lt_trans₄ (by linarith) logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
  set s:=σ+t*I
  set s':=σ'+t*I
  by_cases h0:‖riemannZeta s‖ ≠ 0
  swap
  . simp only [ne_eq,not_not] at h0;simp only [h0,div_zero];positivity
  apply div_le_iff₀ (by positivity) |>.mpr <| div_le_iff₀' (by positivity) |>.mp ?_
  have pos_aux:0 < (σ' - 1):=by linarith
  calc
    _ >= ‖riemannZeta s'‖ - ‖riemannZeta s - riemannZeta s'‖:=?_
    _ >= C₁*(σ' - 1) ^ ((3:ℝ)/ 4)*Real.log |t|  ^ ((-1:ℝ)/ 4) - C₂*Real.log |t| ^ 2*(σ' - σ):=?_
    _ >= C₁*(A / Real.log |t| ^ (9:ℝ)) ^ ((3:ℝ)/ 4)*Real.log |t| ^ ((-1:ℝ)/ 4) - C₂*Real.log |t| ^ (2:ℝ)*2*A / Real.log |t| ^ (9:ℝ):=?_
    _ >= C₁*A ^ ((3:ℝ)/ 4)*Real.log |t| ^ (-7:ℝ) - C₂*2*A*Real.log |t| ^ (-7:ℝ):=?_
    _=(C₁*A ^ ((3:ℝ)/ 4) - C₂*2*A)*Real.log |t| ^ (-7:ℝ):=by ring
    _ >= _:=?_
  . apply ge_iff_le.mpr
    convert! norm_sub_norm_le (a:=riemannZeta s') (b:=riemannZeta s' - riemannZeta s) using 1
    . rw [(by simp:riemannZeta s' - riemannZeta s=-(riemannZeta s - riemannZeta s'))];simp only [norm_neg]
    . simp
  . apply sub_le_sub
    . have:=one_div_le ?_ (by positivity) |>.mp <| hC₁ ⟨σ'_gt,σ'_le⟩ t t_gt
      . convert! this using 1
        rw [one_div,mul_inv_rev,mul_comm,mul_inv_rev,mul_comm _ C'⁻¹]
        simp only [one_div C',C₁]
        congr <;> (rw [<- Real.rpow_neg (by linarith),neg_div]);rw [neg_neg]
      . apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
    . rw [(by simp:riemannZeta s - riemannZeta s'=-(riemannZeta s' - riemannZeta s)),norm_neg]
      refine hC₂ σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ;exact hσ.2
      apply le_trans ?_ hσ.1
      rw [tsub_le_iff_right,<- add_sub_right_comm,le_sub_iff_add_le,add_le_add_iff_left]
      exact div_le_div₀ hA'.1.le (by simp [A]) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  . apply sub_le_sub (by simp only [add_sub_cancel_left,σ'];exact_mod_cast le_rfl) ?_
    rw [mul_div_assoc,mul_assoc _ 2 _]
    apply mul_le_mul (by exact_mod_cast le_rfl) ?_ (by linarith [hσ.2]) (by positivity)
    suffices h:σ'+(1 - A / Real.log |t| ^ 9) <= (1+A / Real.log |t| ^ 9)+σ by
      simp only [tsub_le_iff_right]
      convert! le_sub_right_of_add_le h using 1;ring_nf;norm_cast;simp
    exact add_le_add (by linarith) (by linarith [hσ.1])
  . simp_rw [tsub_le_iff_right,div_eq_mul_inv _ (Real.log |t| ^ (9:ℝ))]
    rw [<- Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) (by positivity)]
    rw [<- Real.rpow_mul (by positivity)]
    ring_nf
    conv => rhs;lhs;rw [mul_assoc,<- Real.rpow_add (by positivity)]
    rw [(by ring:C₂*Real.log |t| ^ (2:ℝ)*A*Real.log |t| ^ (-9:ℝ)*2=C₂*(Real.log |t| ^ (2:ℝ)*Real.log |t| ^ (-9:ℝ) )*A*2)]
    rw [<- Real.rpow_add (by positivity)];norm_num;group;exact le_rfl
  . apply div_le_iff₀ (by positivity) |>.mpr
    conv => rw [mul_assoc];rhs;rhs;rw [mul_comm C,<- mul_assoc,<- Real.rpow_add (by positivity)]
    have:=inv_inv C ▸ mul_inv_cancel₀ (a:=C⁻¹) (by positivity) |>.symm.le
    simpa [C] using! this
lemma ZetaLowerBnd :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (c:ℝ) (_:0 < c),
    ∀ (σ:ℝ)
    (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / (Real.log |t|) ^ 9) 1),
    c / (Real.log |t|) ^ (7:ℝ) <= ‖riemannZeta (σ+t*I)‖:=by
  obtain ⟨C₁,C₁pos,hC₁⟩:=ZetaLowerBound3
  obtain ⟨A',hA',C₂,C₂pos,hC₂⟩:=Zeta_diff_Bnd
  let A:=min A' ((C₁ / (4*C₂)) ^ 4)
  have hA:A ∈ Ioc 0 (1 / 2) :=
    ⟨lt_min hA'.1 (by positivity),(min_le_left A' _).trans hA'.2⟩
  let C:=C₁*A ^ ((3:ℝ) /4) - 2*C₂*A
  have hc_pos:0 < C:=by
    have:= A.rpow_le_rpow hA.1.le (min_le_right _ _) (inv_pos.mpr four_pos).le
    erw [Real.pow_rpow_inv_natCast (div_pos C₁pos (mul_pos four_pos C₂pos)).le four_ne_zero,
      le_div_iff₀ (mul_pos four_pos C₂pos)] at this
    norm_num [mul_assoc,C,mul_left_comm,C₂pos,hA.1,
      (mul_le_mul_of_nonneg_right this (A.rpow_nonneg hA.1.le _)).trans_lt',←A.rpow_add]
  refine ⟨A,hA,C,hc_pos,fun σ t L ⟨σ_low_bound,σ_le_one⟩=>?_⟩
  let σ':=1+A / Real.log |t| ^  (9:ℝ)
  have triangular: ‖riemannZeta (σ+t*I)‖ >=  ‖riemannZeta (σ'+t*I)‖ -  ‖riemannZeta (σ+t*I) - riemannZeta (σ'+t*I)‖:=by
    apply sub_le_iff_le_add.mpr.comp (sub_sub_self @_ (@_:ℂ)▸norm_sub_le _ _).trans
      (by rw [add_comm])
  have one_leLogT:1 <= Real.log |t|:=(logt_gt_one L.le).le
  have one_half_le_log_pow:1 / 2 <= Real.log |t| ^ 9 :=
    one_half_lt_one.le.trans <| one_le_pow₀ one_leLogT
  have σ'_ge:1 <= σ':=by
    simp_all only [gt_iff_lt,mem_Ioc,Real.log_abs,one_div,and_imp,tsub_le_iff_right,
      lt_inf_iff,div_pos_iff_of_pos_left,Nat.ofNat_pos,mul_pos_iff_of_pos_left,pow_pos,
      and_self,inf_le_iff,true_or,sub_pos,mem_Ico,and_true,ofReal_add,ofReal_one,
      ofReal_div,ge_iff_le,le_add_iff_nonneg_right,A,C,σ']
    apply div_nonneg
    . apply le_min
      . linarith
      . have:(C₁ / (4*C₂)) ^ 4=((C₁ / (4*C₂)) ^ 2) ^ 2:=by ring
        rw [this]
        apply sq_nonneg
    . positivity
  have right_sub: -‖riemannZeta (σ+t*I) -  riemannZeta (σ'+t*I)‖ >= - C₂*Real.log |t| ^ 2*(σ' - σ):=by
    change - C₂*Real.log |t| ^ 2*(σ' - σ) <= -‖riemannZeta (σ+t*I) -  riemannZeta (σ'+t*I)‖
    have:=hC₂ σ σ' t L ?_ ?_ ?_
    . convert! neg_le_neg this using 1
      . ring
      . congr! 1
        have:riemannZeta (↑σ+↑t*I) - riemannZeta (↑σ'+↑t*I) =
            - (riemannZeta (↑σ'+↑t*I) - riemannZeta (↑σ+↑t*I)):=by ring
        rw [this,norm_neg]
    . have:1 - A' / Real.log |t| <= 1 - A / (Real.log |t|) ^ 9:=by
        gcongr
        . exact hA'.1.le
        . bound
        . bound
      linarith
    . have:σ' <= 1+A:=by
        simp_all only [gt_iff_lt,mem_Ioc,Real.log_abs,one_div,and_imp,tsub_le_iff_right,
          lt_inf_iff,div_pos_iff_of_pos_left,Nat.ofNat_pos,mul_pos_iff_of_pos_left,pow_pos,
          and_self,inf_le_iff,true_or,sub_pos,mem_Ico,and_true,ofReal_add,ofReal_one,
          ofReal_div,ge_iff_le,le_add_iff_nonneg_right,add_le_add_iff_left,le_inf_iff,
          σ',A,C]
        have:1 <= Real.log t ^ (9:ℕ):=by
          bound
        have:1 <= Real.log t ^ (9:ℝ):=by
          exact_mod_cast this
        refine ⟨?_,?_⟩
        . rw [<- min_div_div_right]
          . rw [min_le_iff]
            left
            bound
          . exact le_trans (zero_le_one) this
        . rw [<- min_div_div_right]
          . rw [min_le_iff]
            right
            bound
          . exact le_trans (zero_le_one) this
      . bound [hA.2]
    . linarith
  have right':-‖riemannZeta (σ+t*I) -  riemannZeta (σ'+t*I)‖   >= - C₂*2*A / Real.log |t| ^ 7:=by
    have:=(abs t).log_pos (by bound)
    refine right_sub.trans' ((div_le_iff₀ (pow_pos this 7)).2 @?_|>.trans
      (mul_le_mul_of_nonpos_left (sub_le_sub_left σ_low_bound (1+_) )
        (by ·linear_combination C₂*this*(.log |t|))))
    exact (mod_cast (by linear_combination (2 *_* A) *div_self ↑(pow_pos this 09).ne'))
  have left_sub:‖riemannZeta (σ'+t*I)‖ >= C₁*(σ' - 1) ^ ((3:ℝ) /4) / Real.log |t| ^ 4:=by
    use (hC₁ ⟨lt_add_of_pos_right (1) (by bound[hA.1]),
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans (?_)))⟩ t L).trans' ?_
    . norm_num only [one_mul,Real.rpow_ofNat,one_half_le_log_pow]
    . simp_all only [gt_iff_lt,mem_Ioc,lt_inf_iff,div_pos_iff_of_pos_left,Nat.ofNat_pos,
        mul_pos_iff_of_pos_left,pow_pos,and_self,inf_le_iff,true_or,sub_pos,mem_Ico,
        ofReal_add,ofReal_one,ofReal_div,ge_iff_le,le_add_iff_nonneg_right,neg_mul,
        neg_le_neg_iff,add_sub_cancel_left,σ',A,C]
      gcongr
      have: Real.log |t| ^ ((1:ℝ) / 4) <= Real.log |t| ^ (4:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_leLogT (by norm_num)
      exact_mod_cast this
  have left':‖riemannZeta (σ'+t*I)‖ >= C₁*A ^ ((3:ℝ) /4) / Real.log |t| ^ 7:=by
    contrapose! hC₁
    use σ',⟨lt_add_of_pos_right 1<|by bound[hA'.1],
      add_le_of_le_sub_left ((div_le_iff₀ (by bound)).2 (hA.2.trans ?_))⟩,t,L,hC₁.trans_le ?_
    . norm_num only [one_mul,Real.rpow_ofNat,one_half_le_log_pow]
    . norm_num only [σ',add_sub_cancel_left,A.div_rpow hA.1.le,mul_div,pow_pos,L.trans',
        ←Real.rpow_natCast,←Real.rpow_mul,le_of_lt,Real.log_pos,refl,div_div,←Real.rpow_sub]
      rw [Real.div_rpow hA.1.le,<- Real.rpow_mul (by linarith),<- mul_div_assoc,div_div,<- Real.rpow_add (by linarith)]
      . norm_num
      . apply Real.rpow_nonneg (by linarith)
  have ineq:‖riemannZeta (σ+t*I)‖ >= (C₁*A ^ ((3:ℝ) /4) - C₂*2*A) / Real.log |t| ^ 7:=by
    linear_combination left'+triangular+right'
  rw [mul_comm C₂] at ineq
  exact_mod_cast ineq
lemma ZetaZeroFree :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)),
    ∀ (σ:ℝ)
    (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / (Real.log |t|) ^ 9) 1),
    riemannZeta (σ+t*I) ≠ 0:=by
  obtain ⟨A,hA,c,hc,h_lower⟩:=ZetaLowerBnd
  refine ⟨A,hA,?_⟩
  intro σ t ht hσ h_zero
  have:=h_lower σ t ht hσ
  rw [h_zero,norm_zero] at this
  have pos_bound:0 < c / (Real.log |t|) ^ (7:ℝ):=by
    apply div_pos hc
    apply Real.rpow_pos_of_pos
    apply Real.log_pos
    linarith
  linarith
lemma LogDerivZetaBnd :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ico (1 - A / Real.log |t| ^ 9) (1+A / Real.log |t| ^ 9)),‖(deriv riemannZeta) (σ+t*I) / riemannZeta (σ+t*I)‖ <=
      C*Real.log |t| ^ 9:=by
  obtain ⟨A,hA,C,hC,h⟩:=ZetaInvBnd
  obtain ⟨A',hA',C',hC',h'⟩:=ZetaDerivUpperBnd
  use min A A',⟨lt_min hA.1 hA'.1,min_le_of_right_le hA'.2⟩,C*C',mul_pos hC hC'
  intro σ t t_gt ⟨σ_ge,σ_lt⟩
  have logt_gt:(1:ℝ) < Real.log |t|:=logt_gt_one t_gt.le
  have σ_ge':1 - A / Real.log |t| ^ 9 <= σ:=by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div_of_nonneg_right (min_le_left A A')
    exact pow_nonneg (zero_le_one.trans logt_gt.le) _
  have σ_ge'':1 - A' / Real.log |t| <= σ:=by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div₀ hA'.1.le (min_le_right A A') (lt_trans (by norm_num) logt_gt) ?_
    exact le_self_pow₀ logt_gt.le (by norm_num)
  replace h:=h σ t t_gt ⟨σ_ge',by calc
    σ < 1+min A A' / Real.log |t| ^ 9:=σ_lt
    _ <= 1+A / Real.log |t| ^ 9:=by gcongr;simp⟩
  replace h':=h' σ t t_gt ⟨σ_ge'',by
   calc
    σ <= 1+min A A' / Real.log |t| ^ 9:=by linarith [σ_lt]
    _ <= 1+(1/2) / Real.log |t| ^ 9:=by gcongr;simp [Set.mem_Ioc] at hA' hA ⊢ ;simp [hA.2]
    _ <= 1+(1/2) / 1:=by
          gcongr
          calc
            1 <= Real.log |t|:=by linarith
            _ <= (Real.log |t|)^9:=Real.self_le_rpow_of_one_le (by linarith) (by linarith)
          norm_cast
    _ <= 2:=by linarith
    ⟩
  simp only [norm_div]
  convert! mul_le_mul h h' (by simp) ?_ using 1 <;> (norm_cast;ring_nf);positivity
lemma ZetaNoZerosOn1Line (t:ℝ):riemannZeta (1+t*I) ≠ 0:=by
  refine riemannZeta_ne_zero_of_one_le_re ?_
  simp
lemma ZetaCont:ContinuousOn riemannZeta (univ \ {1}):=by
  apply continuousOn_of_forall_continuousAt (fun x hx ↦ ?_)
  apply DifferentiableAt.continuousAt (𝕜:=ℂ)
  convert! differentiableAt_riemannZeta ?_
  simp only [Set.mem_sdiff,mem_univ,mem_singleton_iff,true_and] at hx
  exact hx
lemma ZetaNoZerosInBox (T:ℝ) :
    ∃ (σ:ℝ) (_:σ < 1),∀ (t:ℝ) (_:|t| ≤ T)
    (σ':ℝ) (_:σ' >= σ),riemannZeta (σ'+t*I) ≠ 0:=by
  by_contra! h
  have hn (n:ℕ):=h (1 - 1 / (n+1)) (sub_lt_self _ (by positivity))
  have:∃ (tn:ℕ -> ℝ) (σn:ℕ -> ℝ),(∀ n,σn n ≤ 1) /\
    (∀ n,(1:ℝ) - 1 / (n+1) ≤ σn n) /\ (∀ n,|tn n| ≤ T) /\
    (∀ n,riemannZeta (σn n+tn n*I)=0):=by
    choose t ht σ' hσ' hζ using hn
    refine ⟨t,σ',?_,hσ',ht,hζ⟩
    intro n
    by_contra! hσn
    have:=riemannZeta_ne_zero_of_one_lt_re (s:=σ' n+t n*I)
    simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,
      add_zero,ne_eq] at this
    exact this hσn (hζ n)
  choose t σ' hσ'_le hσ'_ge ht hζ using this
  have σTo1:Filter.Tendsto σ' Filter.atTop (𝓝 1):=by
    use sub_zero (1: ℝ)▸tendsto_order.2 ⟨fun A B=>? _,fun A B=>?_⟩
    . apply (((tendsto_inv_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat (1))).congr (by norm_num)).const_sub 1).eventually_const_lt
          B|>.mono (hσ'_ge ·|>.trans_lt')
    . norm_num[(hσ'_le _).trans_lt,B.trans_le']
  have:∃ (t₀:ℝ) (subseq:ℕ -> ℕ),
      Filter.Tendsto (t ∘ subseq) Filter.atTop (𝓝 t₀) /\
      Filter.Tendsto subseq Filter.atTop Filter.atTop:=by
    refine (isCompact_Icc.isSeqCompact fun and => abs_le.1 (ht and)).imp fun and ⟨x,A,B,_⟩ => ?_
    use A,by omega,B.tendsto_atTop
  obtain ⟨t₀,subseq,tTendsto,subseqTendsto⟩:=this
  have σTo1:Filter.Tendsto (σ' ∘ subseq) Filter.atTop (𝓝 1) :=
    σTo1.comp subseqTendsto
  have (n:ℕ):riemannZeta (σ' (subseq n)+I*(t (subseq n)))=0:=by
    convert! hζ (subseq n) using 3
    ring
  have ToOneT0:Filter.Tendsto (fun n ↦ (σ' (subseq n):ℂ)+Complex.I*(t (subseq n))) Filter.atTop
      (𝓝[≠]((1:ℂ)+I*t₀)):=by
    simp_rw [tendsto_nhdsWithin_iff,Function.comp_def] at tTendsto ⊢
    constructor
    . exact (σTo1.ofReal.add (tTendsto.ofReal.const_mul _)).trans (by simp)
    . filter_upwards with n
      apply ne_of_apply_ne riemannZeta
      rw [this]
      apply Ne.symm
      apply riemannZeta_ne_zero_of_one_le_re
      simp only [add_re,one_re,mul_re,I_re,ofReal_re,zero_mul,I_im,ofReal_im,mul_zero,
        sub_self,add_zero,le_refl]
  by_cases ht₀:t₀=0
  . have ZetaBlowsUp:∀ᶠ s in 𝓝[≠](1:ℂ),‖riemannZeta s‖ ≥ 1:=by
      simp_all only [ge_iff_le,one_div,tsub_le_iff_right,Function.comp_def,ofReal_zero,
        mul_zero,add_zero,norm_eq_sqrt_real_inner,Complex.inner,mul_re,conj_re,conj_im,
        mul_neg,sub_neg_eq_add,Real.one_le_sqrt,eventually_nhdsWithin_iff,mem_compl_iff,
        mem_singleton_iff]
      contrapose! h
      simp_all only [ne_eq]
      delta abs at*
      exfalso
      simp_rw [Metric.nhds_basis_ball.frequently_iff]at*
      choose! I A B using h
      choose a s using exists_seq_strictAnti_tendsto (0: ℝ)
      apply ((isCompact_closedBall _ _).isSeqCompact
        fun and=>(A _ (s.2.1 and)).le.trans (s.2.2.bddAbove_range.some_mem ⟨and,rfl⟩)).elim
      simp only [Metric.mem_ball,dist_eq_norm_sub] at A
      refine fun and ⟨a,H,S,M⟩=> ?_
      refine absurd (tendsto_nhds_unique M (tendsto_sub_nhds_zero_iff.1
        (( squeeze_zero_norm fun and=>le_of_lt (A _ (s.2.1 _) ) )
          (s.2.2.comp S.tendsto_atTop)))) fun and=>?_
      norm_num[*,Function.comp_def] at M
      have:=@riemannZeta_residue_one
      use one_ne_zero (tendsto_nhds_unique (this.comp (tendsto_nhdsWithin_iff.2
        ⟨ M,.of_forall (by norm_num[*])⟩)) ( squeeze_zero_norm ?_
          ((M.sub_const 1).norm.trans (by rw [sub_self,norm_zero]))))
      use fun and =>.trans (norm_mul_le_of_le ↑(le_rfl) (Complex.norm_def _▸Real.sqrt_le_one.mpr
        (B ↑_ (s.2.1 ↑_)).right.le)) (by rw [mul_one])
    have ZetaNonZ:∀ᶠ s in 𝓝[≠](1:ℂ),riemannZeta s ≠ 0:=by
      filter_upwards [ZetaBlowsUp]
      intro s hs hfalse
      rw [hfalse] at hs
      simp only [norm_zero,ge_iff_le] at hs
      linarith
    rw [ht₀] at ToOneT0
    simp only [ofReal_zero,mul_zero,add_zero] at ToOneT0
    rcases (ToOneT0.eventually ZetaNonZ).exists with ⟨n,hn⟩
    exact hn (this n)
  . have zetaIsZero:riemannZeta (1+Complex.I*t₀)=0:=by
      have cont:=@ZetaCont
      use isClosed_singleton.isSeqClosed
        this
        (.comp
          (cont.continuousAt.comp (eventually_ne_nhds (by field_simp;simp [ht₀])).mono
            fun and=>.intro ⟨⟩)
          (ToOneT0.trans (inf_le_left)))
    exact riemannZeta_ne_zero_of_one_le_re (s:=1+I*t₀) (by simp) zetaIsZero
lemma LogDerivZetaHoloOn {S:Set ℂ} (s_ne_one:1 ∉ S)
    (nonzero:∀ s ∈ S,riemannZeta s ≠ 0) :
    HolomorphicOn (fun s ↦ (deriv riemannZeta) s / riemannZeta s) S:=by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  . apply differentiableAt_deriv_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
  . apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
theorem LogDerivZetaHolcSmallT :
    ∃ (σ₂:ℝ) (_:σ₂ < 1),HolomorphicOn (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (( [[ σ₂,2 ]] ×ℂ [[ -3,3 ]]) \ {1}):=by
  obtain ⟨σ₂,hσ₂_lt_one,hζ_ne_zero⟩:=ZetaNoZerosInBox 3
  refine ⟨σ₂,hσ₂_lt_one,?_⟩
  let U:=([[σ₂,2]] ×ℂ [[-3,3]]) \ {1}
  have s_in_U_im_le3:∀ s ∈ U,|s.im| ≤ 3:=by
    intro s hs
    rw [mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox,_hne⟩
    rcases hbox with ⟨hre,him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower,him_upper⟩:=him
    apply abs_le.2
    simp only [neg_le_self_iff,Nat.ofNat_nonneg,inf_of_le_left] at him_lower
    simp only [neg_le_self_iff,Nat.ofNat_nonneg,sup_of_le_right] at him_upper
    exact ⟨him_lower,him_upper⟩
  have s_in_U_re_ges2:∀ s ∈ U,σ₂ ≤ s.re:=by
    intro s hs
    rw [mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox,_hne⟩
    rcases hbox with ⟨hre,_him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower,hre_upper⟩:=hre
    have:min σ₂ 2=σ₂:=by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rwa [<- this]
  apply LogDerivZetaHoloOn
  . exact notMem_sdiff_of_mem rfl
  . intro s hs
    rw[<- re_add_im s]
    apply hζ_ne_zero
    . apply s_in_U_im_le3 _ hs
    . apply s_in_U_re_ges2 _ hs
theorem LogDerivZetaHolcLargeT :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)),∀ (T:ℝ) (_:3 ≤ T),
    HolomorphicOn (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
      (( (Icc ((1:ℝ) - A / Real.log T ^ 9) 2)  ×ℂ (Icc (-T) T) ) \ {1}):=by
  obtain ⟨A,A_inter,restOfZetaZeroFree⟩:=ZetaZeroFree
  obtain ⟨σ₁,σ₁_lt_one,noZerosInBox⟩:=ZetaNoZerosInBox 3
  let A₀:=min A ((1 - σ₁)*Real.log 3 ^ 9)
  refine ⟨A₀,?_,?_⟩
  . constructor
    . apply lt_min A_inter.1
      bound
    . exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply LogDerivZetaHoloOn
  . exact notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  . exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [<- re_add_im s]
  have:=Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  . apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_,lt_one⟩
    calc
      _ <= 1 - A₀ / Real.log T ^ 9:=by
        gcongr
        . exact A_inter.1.le
        . bound
        . bound
        . bound
        . exact abs_le.mpr ⟨this.2.1,this.2.2⟩
      _ <= _:= by exact this.1.1
  . apply noZerosInBox _ le3
    calc
      _ >= 1 - A₀ / Real.log T ^ 9:=by exact this.1.1
      _ >= 1 - A₀ / Real.log 3 ^ 9:=by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ >= 1 - (((1 - σ₁)*Real.log 3 ^ 9)) / Real.log 3 ^ 9:= by
        gcongr
        apply min_le_right
      _=_:=by field_simp;simp
theorem summable_complex_then_summable_real_part (f:ℕ -> ℂ)
    (h:Summable f):Summable (fun n ↦ (f n).re):=by
  rcases h with ⟨s,hs⟩
  exact ⟨s.re, hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
theorem dlog_riemannZeta_bdd_on_vertical_lines_generalized
    (σ₀ σ₁ t:ℝ) (σ₀_gt_one:1 < σ₀) (σ₀_lt_σ₁:σ₀ <= σ₁) :
    ‖(- (deriv riemannZeta) (σ₁+t*I) / riemannZeta (σ₁+t*I))‖ <= ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖:=by
  let s₁:=σ₁+t*I
  have s₁_re_eq_sigma:s₁.re=σ₁:=by
    rw [add_re,ofReal_re,mul_I_re,ofReal_im]
    ring
  have s₀_re_eq_sigma:(↑σ₀:ℂ).re=σ₀:=by
    rw [ofReal_re]
  let s₀:=σ₀
  have σ₁_gt_one:1 < σ₁:=by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one:1 < (↑σ₀:ℂ).re:=by exact σ₀_gt_one
  have s₁_re_geq_one:1 < s₁.re:=by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [<- (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries
  have summable_von_mangoldt_at_σ₀:Summable (fun i ↦ LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i):=by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one
  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i).re):=by
    exact summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value:Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(vonMangoldt n)) s₁ i‖):=by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [<- norm_neg,<- neg_div,<- ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [<- re_eq_norm.mpr,re_tsum summable_von_mangoldt_at_σ₀]
  . apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s:=σ₀) _ _ _
    . rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    . rwa [s₁_re_eq_sigma,s₀_re_eq_sigma]
  . apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
theorem triv_bound_zeta: ∃C ≥ 0,∀(σ₀ t:ℝ),1 < σ₀ ->
    ‖- (deriv riemannZeta) (σ₀+t*I) / riemannZeta (σ₀+t*I)‖ <= (σ₀ - 1)⁻¹+C:=by
  let ⟨U,⟨U_in_nhds,zeta_residue_on_U⟩⟩:=riemannZetaLogDerivResidue
  let ⟨open_in_U,⟨open_in_U_subs_U,open_in_U_is_open,one_in_open_U⟩⟩ :=
    mem_nhds_iff.mp U_in_nhds
  let ⟨ε₀,⟨ε_pos,metric_ball_around_1_is_in_U'⟩⟩ :=
    EMetric.isOpen_iff.mp open_in_U_is_open (1:ℂ) one_in_open_U
  let ε:=if ε₀=⊤ then ENNReal.ofReal 1 else ε₀
  have O1:ε ≠ ⊤:=by
    unfold ε
    by_cases h:ε₀=⊤ <;> simp [*]
  have metric_ball_around_1_is_in_U :
    Metric.eball (1:ℂ) ε ⊆ U:=by
      unfold ε
      by_cases h:ε₀=⊤
      . simp only [↓reduceIte,ENNReal.ofReal_one,h]
        have T:Metric.eball (1:ℂ) 1 ⊆ Metric.eball 1 ε₀:=by
          simp [*]
        exact subset_trans (subset_trans T metric_ball_around_1_is_in_U') open_in_U_subs_U
      . simp only [h,↓reduceIte]
        exact subset_trans metric_ball_around_1_is_in_U' open_in_U_subs_U
  have O2:ε ≠ 0:=by
    unfold ε
    by_cases h:ε₀=⊤
    . simp [*]
    . simp only [↓reduceIte,ne_eq,h]
      exact pos_iff_ne_zero.mp ε_pos
  let metric_ball_around_1:=Metric.eball (1:ℂ) ε
  let ε_div_two:=ε / 2
  let boundary:=ENNReal.toReal (1+ε_div_two)
  let ⟨bound,⟨bound_pos,bound_prop⟩⟩ :=
      BddAbove.exists_ge zeta_residue_on_U 0
  have boundary_geq_one:1 < boundary:=by
      unfold boundary
      have Z:(1:ENNReal).toReal=1:=by rfl
      rw [←Z]
      have U:ε_div_two ≠ ⊤:=by
        refine ENNReal.div_ne_top O1 ?_
        simp
      simp only [ENNReal.toReal_one,ne_eq,ENNReal.one_ne_top,not_false_eq_true,
        ENNReal.toReal_add _ U,lt_add_iff_pos_right,gt_iff_lt]
      refine ENNReal.toReal_pos ?_ ?_
      . unfold ε_div_two
        simp [*]
      . exact U
  let const:ℝ:=bound
  let final_const:ℝ:=(boundary - 1)⁻¹+const
  have final_const_pos:final_const >= 0:=by bound
  have const_le_final_const:const <= final_const:=by bound
  refine ⟨final_const,final_const_pos,fun σ₀ t σ₀_gt ↦ ?_⟩
  have U4:ENNReal.ofReal 1 ≠ ⊤:=by exact ENNReal.ofReal_ne_top
  have Z0:ε_div_two.toReal < ε.toReal:=by
    exact ENNReal.toReal_strict_mono O1 <| ENNReal.half_lt_self O2 O1
  by_cases! h:σ₀ <= boundary
  . have σ₀_in_ball:(↑σ₀:ℂ) ∈ metric_ball_around_1:=by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_setOf_eq]
      rw [edist_dist,dist_eq_norm]
      norm_cast
      have U:0 <= σ₀ - 1:=by linarith
      simp only [Real.norm_of_nonneg U,gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _ <= boundary - 1:=by linarith
        _=ENNReal.toReal (1+ε_div_two) - 1:=rfl
        _=ENNReal.toReal (1+ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1):=by simp
        _ <= ENNReal.toReal (1+ε_div_two - ENNReal.ofReal 1):=ENNReal.le_toReal_sub U4
        _=ENNReal.toReal (ε_div_two):=by
          simp only [ENNReal.ofReal_one];rw [ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
        _ < ε.toReal:=Z0
    have σ₀_in_U:(↑σ₀:ℂ) ∈ (U \ {1}):=by
      refine mem_sdiff_singleton.mpr ?_
      constructor
      . exact metric_ball_around_1_is_in_U σ₀_in_ball
      . by_contra a
        have U:σ₀=1:=by exact ofReal_eq_one.mp a
        rw [U] at σ₀_gt
        linarith
    have bdd:=Set.forall_mem_image.mp bound_prop (σ₀_in_U)
    simp only [Function.comp_apply,Pi.sub_apply,Pi.neg_apply,Pi.div_apply] at bdd
    calc
      _ <= ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖:=by
        exact dlog_riemannZeta_bdd_on_vertical_lines_generalized σ₀ σ₀ t (σ₀_gt) (by simp)
      _=‖- (deriv riemannZeta) σ₀ / riemannZeta σ₀‖:=by simp only [Complex.norm_div,norm_neg]
      _=‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹)+(σ₀ - 1)⁻¹‖:=by
        simp only [Complex.norm_div,norm_neg,ofReal_inv,ofReal_sub,ofReal_one,sub_add_cancel]
      _ <= ‖(- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹)‖+‖(σ₀ - 1)⁻¹‖:=by
        have Z:=norm_add_le (- (deriv riemannZeta) σ₀ / riemannZeta σ₀ - (σ₀ - 1)⁻¹) ((σ₀ - 1)⁻¹)
        norm_cast at Z
      _ <= const+‖(σ₀ - 1)⁻¹‖:=by
        have U:=add_le_add_left bdd ‖(σ₀ - 1)⁻¹‖
        ring_nf at U
        ring_nf
        norm_cast at U
        norm_cast
      _ <= const+(σ₀ - 1)⁻¹:=by
        simp [norm_inv]
        have pos:0 <= σ₀ - 1:=by
          linarith
        simp [abs_of_nonneg pos]
      _=(σ₀ - 1)⁻¹+const:=by
        rw [add_comm]
      _ <= (σ₀ - 1)⁻¹+final_const:=by
        simp [const_le_final_const]
  . have boundary_in_ball:(↑boundary:ℂ) ∈ metric_ball_around_1:=by
      unfold metric_ball_around_1
      unfold Metric.eball
      simp only [mem_setOf_eq]
      rw [edist_dist,dist_eq_norm]
      norm_cast
      have U:0 <= boundary - 1:=by linarith
      simp only [Real.norm_of_nonneg U,gt_iff_lt]
      simp only [ENNReal.ofReal_lt_iff_lt_toReal U O1]
      calc
        _=ENNReal.toReal (1+ε_div_two) - 1:=rfl
        _=ENNReal.toReal (1+ε_div_two) - ENNReal.toReal (ENNReal.ofReal 1):=by simp
        _ <= ENNReal.toReal (1+ε_div_two - ENNReal.ofReal 1):=ENNReal.le_toReal_sub U4
        _=ENNReal.toReal (ε_div_two):=by
          simp only [ENNReal.ofReal_one];rw [ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
        _ < ε.toReal:=Z0
    have boundary_in_U:(↑boundary:ℂ) ∈ U \ {1}:=by
      refine mem_sdiff_singleton.mpr ?_
      constructor
      . exact metric_ball_around_1_is_in_U boundary_in_ball
      . by_contra a
        norm_cast at a
        norm_cast at boundary_geq_one
        simp [←a] at boundary_geq_one
    have bdd:=Set.forall_mem_image.mp bound_prop (boundary_in_U)
    calc
      _ <= ‖(deriv riemannZeta) boundary / riemannZeta boundary‖:=by
        exact dlog_riemannZeta_bdd_on_vertical_lines_generalized boundary σ₀ t
          (boundary_geq_one) (by linarith)
      _=‖- (deriv riemannZeta) boundary / riemannZeta boundary‖:=by simp only [Complex.norm_div,norm_neg]
      _=‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹)+(boundary - 1)⁻¹‖:=by
        simp only [Complex.norm_div,norm_neg,ofReal_inv,ofReal_sub,ofReal_one,sub_add_cancel]
      _ <= ‖(- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹)‖+‖(boundary - 1)⁻¹‖:=by
        have Z:=norm_add_le (- (deriv riemannZeta) boundary / riemannZeta boundary - (boundary - 1)⁻¹) ((boundary - 1)⁻¹)
        norm_cast at Z
      _ <= const+‖(boundary - 1)⁻¹‖:=by
        have U9:=add_le_add_left bdd ‖(boundary - 1)⁻¹‖
        ring_nf at U9
        ring_nf
        norm_cast at U9
        norm_cast
        simpa [*] using! U9
      _ <= const+(boundary - 1)⁻¹:=by
        simp [norm_inv]
        have pos:0 <= boundary - 1:=by
          linarith
        simp [abs_of_nonneg pos]
      _=(boundary - 1)⁻¹+const:=by
        rw [add_comm]
      _=final_const:=by rfl
      _ <= _:=by bound
lemma LogDerivZetaBndUnif :
    ∃ (A:ℝ) (_:A ∈ Ioc 0 (1 / 2)) (C:ℝ) (_:0 < C),∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ici (1 - A / Real.log |t| ^ 9)),‖(deriv riemannZeta) (σ+t*I) / riemannZeta (σ+t*I)‖ <=
      C*Real.log |t| ^ 9:=by
  let ⟨A,pf_A,C,C_pos,ζbd_in⟩:=LogDerivZetaBnd
  let ⟨C_triv,⟨pf_C_triv,ζbd_out⟩⟩:=triv_bound_zeta
  have T0:A > 0:=pf_A.1
  have ha:1 <= A⁻¹:=by
    simp only [one_div,mem_Ioc,true_and,T0] at pf_A
    have U:=(inv_le_inv₀ (by positivity) (by positivity)).mpr pf_A
    simp only [inv_inv] at U
    linarith
  refine ⟨A,pf_A,((1+C+C_triv)*A⁻¹),(by positivity),fun σ t hyp_t hyp_σ ↦ ?_⟩
  have logt_gt':(1:ℝ) < Real.log |t| ^ 9:=by
    calc
      1 < Real.log |t|:=logt_gt_one hyp_t.le
      _ <= (Real.log |t|) ^ 9:=ZetaInvBnd_aux (logt_gt_one hyp_t.le)
  have logt_gt'':(1:ℝ) < 1+A / Real.log |t| ^ 9:=by
    simp only [lt_add_iff_pos_right,div_pos_iff_of_pos_left,T0]
    positivity
  have T1:∀⦃σ:ℝ⦄,1+A / Real.log |t| ^ 9 ≤ σ -> 1 < σ:=by
    intros
    linarith
  have T2:∀⦃σ:ℝ⦄,1+A / Real.log |t| ^ 9 ≤ σ -> A / Real.log |t| ^ 9 ≤ σ - 1:=by
    intro σ' hyp_σ'
    calc
      A / Real.log |t| ^ 9=(1+A / Real.log |t| ^ 9) - 1:=by ring_nf
      _ <= σ' - 1:=by gcongr
  by_cases h:σ ∈ Ico (1 - A / Real.log |t| ^ 9) (1+A / Real.log |t| ^ 9)
  . calc
      ‖(deriv riemannZeta) (↑σ+↑t*I) / riemannZeta (↑σ+↑t*I)‖ <= C*Real.log |t| ^ 9:=ζbd_in σ t hyp_t h
      _ <= ((1+C+C_triv)*A⁻¹)*Real.log |t| ^ 9:=by
          gcongr
          . calc
              C <= 1+C:=by simp only [le_add_iff_nonneg_left,zero_le_one]
              _ <= (1+C+C_triv)*1:=by simp only [mul_one,le_add_iff_nonneg_right];positivity
              _ <= (1+C+C_triv)*A⁻¹:=by gcongr
  . simp only [mem_Ico,tsub_le_iff_right,not_and,not_lt,mem_Ici] at h hyp_σ
    replace h:=h hyp_σ
    calc
      ‖(deriv riemannZeta) (σ+t*I) / riemannZeta (σ+t*I)‖=‖-(deriv riemannZeta) (σ+t*I) / riemannZeta (σ+t*I)‖:=by simp only [Complex.norm_div,
        norm_neg]
      _ <= (σ - 1)⁻¹+C_triv:=ζbd_out σ t (by exact T1 h)
      _ <= (A / Real.log |t| ^ 9)⁻¹+C_triv:=by
          gcongr
          . exact T2 h
      _ <= (A / Real.log |t| ^ 9)⁻¹+C_triv*A⁻¹:=by
          gcongr
          exact le_mul_of_one_le_right pf_C_triv ha
      _ <= (1+C_triv)*A⁻¹*Real.log |t| ^ 9:=by
          simp only [inv_div]
          ring_nf
          gcongr
          . simp only [inv_pos,le_mul_iff_one_le_left,T0]
            linarith
      _ <= (1+C+C_triv)*A⁻¹*Real.log |t| ^ 9:=by gcongr;simp only [le_add_iff_nonneg_right];positivity
end
section -- Erdos.Problem520.External.PNT.ZetaConj
open scoped Complex ComplexConjugate
theorem deriv_conj_conj' (f:ℂ -> ℂ) (p:ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p)=conj (deriv f p):=by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  . rfl
  simp
theorem deriv_riemannZeta_conj (s:ℂ) :
    deriv riemannZeta (conj s)=conj (deriv riemannZeta s):=by
  simp [<- deriv_conj_conj']
theorem logDerivZeta_conj (s:ℂ) :
    (deriv riemannZeta / riemannZeta) (conj s)=conj ((deriv riemannZeta / riemannZeta) s):=by
  simp [deriv_riemannZeta_conj,riemannZeta_conj]
theorem logDerivZeta_conj' (s:ℂ) :
    (logDeriv riemannZeta) (conj s)=conj (logDeriv riemannZeta s):=logDerivZeta_conj s
theorem intervalIntegral_conj {f:ℝ -> ℂ} {a b:ℝ} :
    ∫ (x:ℝ) in a..b,conj (f x)=conj (∫ (x:ℝ) in a..b,f x):=by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,integral_conj,<- RCLike.conj_smul,
    <- intervalIntegral.intervalIntegral_eq_integral_uIoc]
end

namespace E1144_SM0
open scoped Classical Topology
public def m0 : Prop := type_of% @intervalIntegral_conj
end E1144_SM0

section
namespace OMA.R_erdos_1144_R2
def H1 : Prop := E1144_SM0.m0
def H2 : Prop := E1144_SM0.m0 → ∀ᵐ ω ∂OMA.S_erdos_1144.coins, ∀ M : ℝ, ∃ᶠ N : ℕ in Filter.atTop, M < ((∑ m ∈ Finset.Icc 1 N, OMA.S_erdos_1144.randomCMF ω m : ℤ) : ℝ) / Real.sqrt N
theorem main : H1 → H2 → type_of% @OMA.S_erdos_1144.main :=
  fun h1 h2 => h2 h1
end OMA.R_erdos_1144_R2
end
