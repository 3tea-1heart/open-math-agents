import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate ContDiff
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
theorem chenSwitchBits_le {x : ℝ} (hx : 4 ≤ x) (hl : 1 ≤ log x) :
    (((Nat.log 2 (⌊2*x⌋₊+2)+1):ℕ):ℝ) ≤ (1+2/log 2)*log x := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hf := Nat.floor_le (by linarith only [hx] : (0:ℝ) ≤ 2*x)
  have hp : (2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ x^2 := by
    have h : (2:ℝ)^(Nat.log 2 (⌊2*x⌋₊+2)) ≤ ((⌊2*x⌋₊+2:ℕ):ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊2*x⌋₊+2 ≠ 0 by omega)
    push_cast at h
    nlinarith only [hf,h,hx]
  have hlo := log_le_log (by positivity) hp
  rw [log_pow,log_pow] at hlo
  push_cast at hlo
  have hh : (Nat.log 2 (⌊2*x⌋₊+2):ℝ) ≤ 2/log 2 * log x := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h₂).mpr hlo
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith only [hh,hl]

def H1 : Prop :=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let ε:ℝ:=1/20000000;
  ∀ t v r s:ℝ,1/3≤t→t≤v→v≤1/2→0≤r→0 ≤ s→
  r≤(2-t)/3-ε-v+2*(ε/100)→s≤v-2*(ε/100)→v≤1-(2-t)/3-2*(ε/100)→((4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2∨4/11≤t)∨v≤4/9-1/4000000)→
  ∀ (R:ℕ),(R:ℝ)=x^s→
  ∀ (V U T:Finset ℕ)(f g a:ℕ→ℝ),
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
  ∀ (b:List (Finset ℕ))(lab:List Bool),(∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈J.filter Squarefree,a m*β false n*(∑ q∈V,∑ i∈U,f q*g i*D (q*i) (m*n))|≤C*x/(log x)^N

def H2 : Prop :=
  ∀ᶠ x:ℝ in atTop,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  ∀ (o:Fin 6)(b:List (Finset ℕ))(lab:List Bool),
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  ∀ (m:ℕ),0 < m→(m:ℝ)≤2*x→m.Coprime P→|β true m|≤((1+log (2*x))*(log x)^2)^12

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1]
  intro hDivide hAxis hprime N
  have hDivide := hDivide hprime
  obtain ⟨C,hC,hDivide⟩ := hDivide (N+2)
  let D₀ : ℝ := 1+2/log 2
  have hD₀ : 0<D₀ := by unfold D₀; positivity
  refine ⟨D₀^2*C,by positivity,?_⟩
  filter_upwards [hDivide,hAxis,eventually_ge_atTop (4:ℝ),
      tendsto_log_atTop.eventually_ge_atTop (max 1 (log 2/(1/20000000:ℝ)))] with x hDivide hAxis hx hLog
  intro t v L ht ht' htv hL hLex hv hWidth hMargin V U f g hV hU hf hg o b lab T hb hLen hT
  have hx₁ : 1<x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hlog := log_pos hx₁
  have hLog₁ : 1≤log x := (le_max_left _ _).trans hLog
  let ε : ℝ := 1/20000000
  have hε : 0<ε := by unfold ε; norm_num
  have hlogδ : log 2/log x≤ε := by
    have h := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hLog)
    exact (div_le_iff₀ hlog).mpr (by linarith only [h])
  have htv' : t≤v := by linarith only [htv]
  have e₀ : ((1:ℝ)/2000000)/500=2*(ε/100) := by norm_num [ε]
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0)
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let W₀:ℝ:=((1+log (2*x))*(log x)^2)^12
  let a : ℕ→ℝ := β true
  let B := J.filter Squarefree
  have hA (m : ℕ) (hm : m∈T) : |a m|≤W₀ := by
    obtain ⟨hLow,hHigh,hP⟩ := hT m hm
    have hm₀ : 0 < m := Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le hLow)
    have hm' : (m:ℝ)≤2*x := by
      refine hHigh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_le hx₁.le (show 1-v≤1 by linarith only [ht,htv'])
    exact hAxis o b lab m hm₀ hm' hP
  let F (q i : ℕ) := ∑ m∈T,∑ n∈B,a m*β false n*(f q*g i*D (q*i) (m*n))
  have he : (∑ m∈T,∑ n∈B,a m*β false n*K' (m*n)) =
      ∑ q∈V,∑ i∈U,if q.Coprime 2∧i.Coprime 2 then F q i else 0 := by
    have factor (q i : ℕ) : Int.gcd (-2) (q*i:ℕ)=1 ↔ q.Coprime 2 ∧ i.Coprime 2 := by
      change (2:ℕ).Coprime (q*i) ↔ _
      rw [Nat.coprime_mul_iff_right]
      exact and_congr Nat.coprime_comm Nat.coprime_comm
    let G (mn qi : ℕ×ℕ) := a mn.1*β false mn.2*(f qi.1*g qi.2*
      (if qi.1.Coprime 2∧qi.2.Coprime 2 then D (qi.1*qi.2) (mn.1*mn.2) else 0))
    calc
      _ = ∑ mn∈T×ˢB,∑ qi∈V×ˢU,G mn qi := by
        simp only [K',G,sum_product,mul_sum,factor]
      _ = ∑ qi∈V×ˢU,∑ mn∈T×ˢB,G mn qi := sum_comm
      _ = _ := by
        simp only [sum_product]
        refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
        by_cases h : q.Coprime 2∧i.Coprime 2
        · simp only [G,F,if_pos h]
        · simp only [G,if_neg h,mul_zero,sum_const_zero]
  let V₀ := V.filter (fun q=>q.Coprime 2)
  let U₀ := U.filter (fun i=>i.Coprime 2)
  have hp : (∑ q∈V,∑ i∈U,if q.Coprime 2∧i.Coprime 2 then F q i else 0) =
      ∑ q∈V₀,∑ i∈U₀,F q i := by
    unfold V₀ U₀
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q.Coprime 2
    · rw [if_pos hq, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i.Coprime 2
      · rw [if_pos (And.intro hq hi), if_pos hi]
      · rw [if_neg (fun h : q.Coprime 2 ∧ i.Coprime 2 => hi h.2), if_neg hi]
    · simp only [hq,false_and,if_false,sum_const_zero]
  let I := range (((Nat.log 2 (⌊2*x⌋₊+2)+1):ℕ))
  let Vd (j : ℕ) := V₀.filter (fun q=>Nat.log 2 q=j)
  let Ud (j : ℕ) := U₀.filter (fun i=>Nat.log 2 (i-1)=j)
  have hCap (p : ℝ) (hp : p≤1) : x^p≤x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le hp
  have hIdx {n : ℕ} (hn : (n:ℝ)≤x) : Nat.log 2 n∈I := by
    apply mem_range.mpr
    refine Nat.lt_succ_of_le (Nat.log_mono_right ?_)
    exact (Nat.le_floor (hn.trans (by linarith only [hx] : x≤2*x))).trans (Nat.le_add_right _ _)
  have hVd (q : ℕ) (hq : q∈V₀) := hIdx ((hV q (mem_filter.mp hq).1).2.trans
    (hCap _ (by linarith only [hv] : v-(1:ℝ)/2000000/500≤1)))
  have hUd (i : ℕ) (hi : i∈U₀) : Nat.log 2 (i-1)∈I := by
    have h := (hU i (mem_filter.mp hi).1).2.trans (hCap _ (by linarith only [ht,htv',hLex] : L≤1))
    exact hIdx ((Nat.cast_le.mpr (Nat.sub_le i 1)).trans h)
  have hSum : (∑ q∈V₀,∑ i∈U₀,F q i) = ∑ j∈I,∑ k∈I,∑ q∈Vd j,∑ i∈Ud k,F q i := by
    calc
      _ = ∑ j∈I,∑ q∈Vd j,∑ i∈U₀,F q i := (sum_fiberwise_of_maps_to hVd _).symm
      _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        calc
          _ = ∑ q∈Vd j,∑ k∈I,∑ i∈Ud k,F q i :=
            sum_congr rfl fun q _ => (sum_fiberwise_of_maps_to hUd (F q)).symm
          _ = _ := sum_comm
  have hPow (n : ℕ) (hn : 0<n) : x^(log (n:ℝ)/log x) = (n:ℝ) := by
    rw [rpow_def_of_pos hx₀,show log x*(log (n:ℝ)/log x)=log (n:ℝ) by field_simp [hlog.ne'],
      exp_log (Nat.cast_pos.mpr hn)]
  have hLocal (j k : ℕ) : |∑ q∈Vd j,∑ i∈Ud k,F q i|≤C*x/(log x)^(N+2) := by
    rcases (Vd j).eq_empty_or_nonempty with hNil | ⟨q₀,hq₀⟩
    · simp only [hNil,sum_empty,abs_zero]; positivity
    rcases (Ud k).eq_empty_or_nonempty with hNil | ⟨i₀,hi₀⟩
    · simp only [hNil,sum_empty,sum_const_zero,abs_zero]; positivity
    let R : ℕ := 2^j
    let S : ℕ := 2^(k+1)
    let s := log (R:ℝ)/log x
    let r := log (S:ℝ)/log x
    have hR₀ : 0<R := by unfold R; positivity
    have hS₀ : 0<S := by unfold S; positivity
    have hR : (R:ℝ)=x^s := (hPow R hR₀).symm
    have hS : (S:ℝ)=x^r := (hPow S hS₀).symm
    have hs : 0 ≤ s := div_nonneg (log_nonneg (Nat.one_le_cast.mpr hR₀)) hlog.le
    have hr : 0≤r := div_nonneg (log_nonneg (Nat.one_le_cast.mpr hS₀)) hlog.le
    have hQ (q : ℕ) (hq : q∈Vd j) : x^s≤(q:ℝ)∧(q:ℝ)≤2*x^s∧q.Coprime 2 := by
      obtain ⟨hq,hj⟩ := mem_filter.mp hq
      have hp := (hV q (mem_filter.mp hq).1).1
      refine ⟨?_,?_,(mem_filter.mp hq).2⟩
      · rw [← hR]
        exact Nat.cast_le.mpr (by simpa only [hj,R] using Nat.pow_log_le_self 2 hp.ne')
      · rw [← hR]
        have hi := (Nat.lt_pow_succ_log_self (x:=q) (b:=2) (by decide)).le
        rw [hj,pow_succ,mul_comm] at hi
        exact_mod_cast hi
    have hU' (i : ℕ) (hi : i∈Ud k) : x^r/2≤(i:ℝ)∧(i:ℝ)≤x^r∧i.Coprime 2 := by
      obtain ⟨hi,hk⟩ := mem_filter.mp hi
      have hPos := (hU i (mem_filter.mp hi).1).1
      have hLo : 2^k≤ i := by
        by_cases h : i=1
        · have hk' : k=0 := by simpa [h] using hk.symm
          simp [h,hk']
        · exact (hk ▸ Nat.pow_log_le_self 2 (show i-1≠0 by omega)).trans (Nat.sub_le _ _)
      have hHi : i≤S := by
        have hh := Nat.lt_pow_succ_log_self (x:=i-1) (b:=2) (by decide)
        rw [hk] at hh
        change i-1<S at hh
        omega
      rw [← hS]
      refine ⟨?_,Nat.cast_le.mpr hHi,(mem_filter.mp hi).2⟩
      unfold S
      rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by norm_num)]
      exact Nat.cast_le.mpr hLo
    have sCap : s≤v-2*(ε/100) := (rpow_le_rpow_left_iff hx₁).mp
      ((hQ q₀ hq₀).1.trans (by rw [← e₀]; exact (hV q₀ (mem_filter.mp (mem_filter.mp hq₀).1).1).2))
    have rCap : r≤L+log 2/log x := by
      apply (rpow_le_rpow_left_iff hx₁).mp
      have hTwo : x^(log 2/log x)=(2:ℝ) := by
        simpa only [Nat.cast_ofNat] using hPow 2 (by decide)
      rw [rpow_add hx₀, hTwo]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp ((hU' i₀ hi₀).1.trans
        (hU i₀ (mem_filter.mp (mem_filter.mp hi₀).1).1).2)
    have hr' : r≤(2-t)/3-ε-v+2*(ε/100) := by linarith only [rCap,hlogδ,hLex]
    have hWid : v≤1-(2-t)/3-2*(ε/100) := by rwa [← e₀]
    have hMargin' : ((4*((2-t)/3)-2-3*ε+6*(ε/100)≤v/2∨4/11≤t)∨v≤4/9-1/4000000) := by
      rcases hMargin with h | h
      · left
        simpa only [ε,show (1:ℝ)/2000000/10=1/20000000 by norm_num,show (1:ℝ)/2000000/1000=(1/20000000)/100 by norm_num] using h
      · exact Or.inr (by linarith only [h.2])
    have hBox := hDivide t v r s ht htv' hv hr hs hr' sCap hWid hMargin' R hR (Vd j) (Ud k) T f g a
      hQ hU' (fun q hq => hf q (mem_filter.mp (mem_filter.mp hq).1).1)
      (fun i hi => hg i (mem_filter.mp (mem_filter.mp hi).1).1)
      (fun m hm => ⟨(hT m hm).1,(hT m hm).2.1⟩) hA o b lab hb hLen
    let G (qi mn : ℕ×ℕ) := a mn.1*β false mn.2*(f qi.1*g qi.2*D (qi.1*qi.2) (mn.1*mn.2))
    calc
      _ = |∑ qi∈Vd j×ˢUd k,∑ mn∈T×ˢB,G qi mn| := by simp only [F,G,sum_product]
      _ = |∑ mn∈T×ˢB,∑ qi∈Vd j×ˢUd k,G qi mn| := congrArg abs sum_comm
      _ ≤ _ := by simpa only [G,sum_product,← mul_sum] using hBox
  change |∑ m∈T,∑ n∈B,a m*β false n*K' (m*n)|≤_
  rw [he,hp,hSum]
  have hCount := chenSwitchBits_le hx hLog₁
  have hB : 0≤C*x/(log x)^(N+2) := by positivity
  calc
    _ ≤ ∑ j∈I,∑ k∈I,|∑ q∈Vd j,∑ i∈Ud k,F q i| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    _ ≤ (((Nat.log 2 (⌊2*x⌋₊+2)+1):ℕ):ℝ)*((((Nat.log 2 (⌊2*x⌋₊+2)+1):ℕ):ℝ)*(C*x/(log x)^(N+2))) := by
      simpa only [I,sum_const,card_range,nsmul_eq_mul] using
        (sum_le_sum (s:=I) fun j _ => sum_le_sum (s:=I) fun k _ => hLocal j k)
    _ ≤ (D₀*log x)*((D₀*log x)*(C*x/(log x)^(N+2))) := by gcongr
    _ = _ := by rw [pow_add]; field_simp [hlog.ne'] <;> ring
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
end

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
