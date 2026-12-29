import OMAReductions.R_Green17_green_17_parts_ii_R3_H3_R1
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
open OMA.R_Green17_green_17_parts_ii_R3_H3_R1
noncomputable section
section
namespace Green17
def zAF {A:Type} [Fintype A]
    (w:A → ℝ) (f g:A → ℂ):ℂ:=
  ∑ a,(w a:ℂ) * (f a * star (g a))
end Green17
end
section
namespace Green17
abbrev Sym3:= Fin 3
def zAG (x y z:Sym3):Prop:=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)
instance (x y z:Sym3):Decidable (zAG x y z):=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))
end Green17
end
section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace Green17
def zAI (t θ:ℝ):ℂ:=
  Complex.exp ((t:ℂ) * (θ:ℂ) * Complex.I)
lemma zAJ (t θ:ℝ):‖zAI t θ‖ = 1:= by
  unfold zAI
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _
end Green17
end
section
namespace Green17
def zAK (_:Fin 3):ℝ:= 1/3
def zAL:ℝ:= √((3:ℝ)/2)
def zAM:ℝ:= √((1:ℝ)/2)
def zAN (k x:Fin 3):ℝ:=
  if k = 0 then 1 else if k = 1 then
    (if x = 0 then zAL else if x = 1 then -zAL else 0)
  else (if x = 2 then -2*zAM else zAM)
lemma zAO (k l:Fin 3):
    (∑ x,zAK x * (zAN k x * zAN l x)) =
      if k=l then 1 else 0:= by
  have ha:zAL^2 = 3/2:= Real.sq_sqrt (by norm_num)
  have hb:zAM^2 = 1/2:= Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    norm_num +decide [Fin.sum_univ_three,zAK,zAN] <;> nlinarith
end Green17
end
section
open scoped BigOperators ENNReal Topology
namespace Green17.zAE
open Filter Set MeasureTheory 
open Classical
def zAP {X Z:Type} [Fintype X] [MeasurableSpace Z]
    (w:X → ℝ) (hw:∀x,0 ≤ w x) (h1:∑ x,w x = 1) (F:X → Z):
    ProbabilityMeasure Z:=
  ⟨∑ x,ENNReal.ofReal (w x) • Measure.dirac (F x),by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ,Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x),h1,ENNReal.ofReal_one]⟩
lemma zAQ {X Z:Type} [Fintype X] [MeasurableSpace Z]
    (w:X → ℝ) (hw:∀x,0 ≤ w x) (h1:∑ x,w x = 1) (F:X → Z)
    {s:Set Z} (hs:MeasurableSet s):
    (zAP w hw h1 F:Measure Z) s =
      ENNReal.ofReal (∑ x,if F x ∈ s then w x else 0):= by
  change (∑ x,ENNReal.ofReal (w x) • Measure.dirac (F x)) s = _
  rw [Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h:F x ∈ s <;>
      simp [Measure.smul_apply,Measure.dirac_apply',hs,Set.indicator,h]
  · intro x _
    split <;> simp [hw]
lemma zAR {X Z:Type} [Fintype X] [MeasurableSpace Z]
    (w:X → ℝ) (hw:∀x,0 ≤ w x) (h1:∑ x,w x = 1) (F:X → Z)
    {s:Set Z} (hs:MeasurableSet s):
    ((zAP w hw h1 F:Measure Z) s).toReal =
      ∑ x,if F x ∈ s then w x else 0:= by
  rw [zAQ _ _ _ _ hs,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
end Green17.zAE
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
abbrev zAS:= Fin 3 × Bool
def zAT (j:Fin 3) (a:zAS):Fin 3:=
  a.1 + if a.2 then j else 0
def zAU (_:zAS):ℝ:= 1 / 6
lemma zAV (a:zAS):0 ≤ zAU a:= by
  norm_num [zAU]
lemma zAW:∑ a:zAS,zAU a = 1:= by
  rw [Fintype.sum_prod_type]
  norm_num [zAU,Fin.sum_univ_three,Fintype.sum_bool]
end Green17
end
section
namespace Green17.PhaseHaar
open Green17 MeasureTheory zAE
def zAX:Set (Fin 3 → Fin 3):=
  {x | zAG (x 0) (x 1) (x 2)}
instance:DecidablePred (· ∈ zAX):=
  fun x => inferInstanceAs (Decidable (zAG (x 0) (x 1) (x 2)))
def zAZ:zAS ≃ zAX where
  toFun t:= ⟨fun j => zAT j t,by
    rcases t with ⟨x,b⟩
    cases b <;> simp [zAX,zAG,zAT]⟩
  invFun x:= (x.val 0,decide (x.val 1 ≠ x.val 0))
  left_inv t:= by
    rcases t with ⟨x,b⟩
    cases b <;> fin_cases x <;> decide
  right_inv x:= by
    apply Subtype.ext
    funext j
    have h:zAG (x.val 0) (x.val 1) (x.val 2):= x.property
    rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · fin_cases j <;> simp [zAT,hy,hz]
    · fin_cases j <;> simp [zAT,hy,hz]
def zAa:ProbabilityMeasure zAX:=
  zAP zAU zAV zAW zAZ
lemma zAb (t:zAX):
    (zAa:Measure zAX).real {t} = 1/6:= by
  rcases zAZ.surjective t with ⟨a,rfl⟩
  unfold zAa Measure.real
  rw [zAR _ _ _ _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff,zAZ.injective.eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,zAU]
lemma zAc (j a:Fin 3):
    (∑ t:zAX,if t.val j = a then
      (zAa:Measure zAX).real {t} else 0) =
      zAK a:= by
  simp only [zAb]
  have H:(∑ t:zAX,if t.val j = a then (1/6:ℝ) else 0) =
      ∑ u:zAS,if zAT j u = a then (1/6:ℝ) else 0:= by
    apply Fintype.sum_equiv zAZ.symm
    intro x
    have h:zAT j (zAZ.symm x) = x.val j:=
      congrArg (fun t:zAX => t.val j) (zAZ.apply_symm_apply x)
    rw [h]
  rw [H,Fintype.sum_prod_type]
  fin_cases j <;> fin_cases a <;> norm_num +decide [Fin.sum_univ_three,Fintype.sum_bool,
    zAT,zAK]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Set
namespace Green17.zAD
variable {B:Type} [MeasurableSpace B] (μ:Measure B) [IsProbabilityMeasure μ]
def zAd (n:ℕ) (x:ℕ → B):Fin n → B:= fun i => x i.val
def zAe (n:ℕ) (x:ℕ → B):{i:ℕ // n ≤ i} → B:= fun i => x i.val
lemma zAf (n:ℕ):Measurable (zAd (B:= B) n):=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _
lemma zAg (n:ℕ):Measurable (zAe (B:= B) n):=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _
lemma zAh (n:ℕ):
    (Measure.infinitePi (fun _:ℕ => μ)).map (zAd n) = Measure.pi (fun _:Fin n => μ):= by
  have h:= iIndepFun_infinitePi (P:= fun _:ℕ => μ) (X:= fun _ b => b) (fun _ => measurable_id)
  have hi:= iIndepFun.precomp (g:= (Fin.val:Fin n → ℕ)) Fin.val_injective h
  have he:= hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  change (Measure.infinitePi (fun _:ℕ => μ)).map (fun (x:ℕ → B) (i:Fin n) => x i.val) = _
  simpa only [Measure.infinitePi_map_eval] using he
lemma zAi (n:ℕ):
    IndepFun (zAd n) (zAe n) (Measure.infinitePi fun _:ℕ => μ):= by
  let o:= (inferInstance:MeasurableSpace (ℕ → B))
  let E (i:ℕ):= MeasurableSpace.comap (fun x:ℕ → B => x i) inferInstance
  have hE:∀i,E i ≤ o:= fun i => (measurable_pi_apply i).comap_le
  have hind:iIndep E (Measure.infinitePi fun _:ℕ => μ):=
    iIndepFun_infinitePi (P:= fun _:ℕ => μ) (X:= fun _ b => b) (fun _ => measurable_id)
  have hd:Disjoint {i:ℕ | i < n} {i:ℕ | n ≤ i}:= by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (Nat.not_lt_of_le h₂) h₁
  have hin:= indep_iSup_of_disjoint hE hind hd
  change Indep (MeasurableSpace.comap (zAd (B:= B) n) inferInstance)
    (MeasurableSpace.comap (zAe (B:= B) n) inferInstance) _
  rw [show MeasurableSpace.comap (zAd (B:= B) n) inferInstance = ⨆ i:Fin n,E i.val
      from MeasurableSpace.comap_process_pi _,
      show MeasurableSpace.comap (zAe (B:= B) n) inferInstance = ⨆ i:{i:ℕ // n ≤ i},E i.val
      from MeasurableSpace.comap_process_pi _]
  apply indep_of_indep_of_le hin
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)
end Green17.zAD
end
section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PhaseHaar
open Green17.zAD
def zAj (j:Fin 3) (x:zAX):Fin 3:= x.val j
lemma zAk (j:Fin 3):Measurable (zAj j):= measurable_of_finite _
lemma zAl (j a:Fin 3):
    ((zAa:Measure zAX).map (zAj j)).real {a} =
      zAK a:= by
  rw [map_measureReal_apply (zAk j) (measurableSet_singleton _)]
  classical
  let s:= Finset.univ.filter (fun x:zAX => zAj j x = a)
  have he:(s:Set zAX) = zAj j ⁻¹' {a}:= by
    ext x
    simp [s]
  rw [← he,← sum_measureReal_singleton]
  unfold s
  rw [Finset.sum_filter]
  exact zAc j a
def zAm:=
  (zAa:Measure zAX).map (zAj 0)
instance:IsProbabilityMeasure zAm:=
  (Measure.isProbabilityMeasure_map_iff (zAk 0).aemeasurable).mpr inferInstance
lemma zAo (j:Fin 3):
    (zAa:Measure zAX).map (zAj j) = zAm:= by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  simp only [zAm,zAl]
def zAp (j:Fin 3) (x:ℕ → zAX) (i:ℕ):Fin 3:= zAj j (x i)
lemma zAq (j:Fin 3):Measurable (zAp j):=
  measurable_pi_iff.mpr fun i => (zAk j).comp (measurable_pi_apply i)
def zAr:Measure (ℕ → zAX):=
  Measure.infinitePi (fun _:ℕ => (zAa:Measure zAX))
def zAs:Measure (ℕ → Fin 3):=
  Measure.infinitePi (fun _:ℕ => zAm)
instance:IsProbabilityMeasure zAr:= inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _:ℕ => (zAa:Measure zAX)))
instance:IsProbabilityMeasure zAs:= inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _:ℕ => zAm))
lemma zAv (j:Fin 3):
    MeasurePreserving (zAp j) zAr zAs:= by
  refine ⟨zAq j,?_⟩
  unfold zAp zAr zAs
  rw [Measure.infinitePi_map_pi _ (fun _ => zAk j)]
  simp_rw [zAo]
end Green17.PhaseHaar
end
section
open Finset
namespace Green17
namespace HermiteWick
open Polynomial
def raise:Polynomial ℤ →ₗ[ℤ] Polynomial ℤ where
  toFun p:= X*p - derivative p
  map_add' p q:= by simp only [mul_add,map_add]; ring
  map_smul' c p:= by
    simp only [map_smul,smul_sub,mul_smul_comm,RingHom.id_apply]
@[simp] theorem zAw (p:Polynomial ℤ):raise p = X*p - derivative p:= rfl
lemma zAx (p:Polynomial ℤ):
    derivative (raise p) = raise (derivative p) + p:= by
  simp only [zAw,map_sub,derivative_mul,derivative_X,one_mul]
  ring
lemma zAy (n:ℕ):raise (hermite n) = hermite (n+1):= by
  rw [zAw,hermite_succ]
lemma zAz (n:ℕ):
    derivative (hermite (n+1)) = (n+1) • hermite n:= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← zAy,zAx,ih,map_nsmul,zAy]
    simp only [add_nsmul,one_nsmul]
lemma zA0 (n:ℕ):
    derivative (hermite n) = n • hermite (n-1):= by
  cases n with
  | zero => simp
  | succ n => exact zAz n
lemma zA1 (d c:ℕ) (p:Polynomial ℤ):
    (raise:Polynomial ℤ → Polynomial ℤ)^[d] (c • p) =
      c • (raise:Polynomial ℤ → Polynomial ℤ)^[d] p:= by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_nsmul]
lemma zA2 (d n:ℕ):
    (raise:Polynomial ℤ → Polynomial ℤ)^[d] (hermite n) = hermite (n+d):= by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih,zAy]; rfl
lemma zA3 (n k:ℕ):
    (derivative:Polynomial ℤ → Polynomial ℤ)^[k] (hermite n) =
      n.descFactorial k • hermite (n-k):= by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,zA0,smul_smul,Nat.descFactorial_succ]
    rw [Nat.mul_comm (n.descFactorial k)]
    congr 2
lemma zA4 (n:ℕ) (p:Polynomial ℤ):
    hermite (n+1) * p = raise (hermite n * p) + hermite n * derivative p:= by
  rw [hermite_succ,zAw,derivative_mul]
  ring
lemma zA5 (m:ℕ) (p:Polynomial ℤ):
    hermite m * p =
      ∑ k ∈ range (m+1),m.choose k •
        (raise:Polynomial ℤ → Polynomial ℤ)^[m-k]
          ((derivative:Polynomial ℤ → Polynomial ℤ)^[k] p):= by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [zA4,ih p,ih (derivative p),map_sum]
    simp_rw [map_nsmul]
    let F (k:ℕ):= (raise:Polynomial ℤ → Polynomial ℤ)^[m+1-k]
      ((derivative:Polynomial ℤ → Polynomial ℤ)^[k] p)
    have hr:
        (∑ k ∈ range (m+1),m.choose k •
          raise ((raise:Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative:Polynomial ℤ → Polynomial ℤ)^[k] p))) =
        ∑ k ∈ range (m+2),m.choose k • F k:= by
      rw [sum_range_succ (fun k => m.choose k • F k) (m+1)]
      have hz:m.choose (m+1) = 0:= Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [hz,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      have hh:m+1-k = m-k+1:= by have:= mem_range.mp hk; omega
      simp only [F,hh,Function.iterate_succ_apply']
    have hd:
        (∑ k ∈ range (m+1),m.choose k •
          (raise:Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative:Polynomial ℤ → Polynomial ℤ)^[k] (derivative p))) =
        ∑ k ∈ range (m+2),(if k = 0 then 0 else m.choose (k-1)) • F k:= by
      rw [sum_range_succ' (fun k => (if k = 0 then 0 else m.choose (k-1)) • F k) (m+1)]
      simp only [ite_true,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,F,Nat.add_sub_add_right]
      rw [Function.iterate_succ_apply]
    rw [hr,hd,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    change m.choose k • F k + (if k = 0 then 0 else m.choose (k-1)) • F k =
      (m+1).choose k • F k
    rw [←add_nsmul]
    congr 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.choose_succ_succ]; ac_rfl
lemma zA6 (m n:ℕ):
    hermite m * hermite n =
      ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite (m+n-2*k):= by
  rw [zA5]
  calc
    _ = ∑ k ∈ range (m+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)):= by
      apply sum_congr rfl
      intro k _
      rw [zA3,zA1,zA2,
        smul_smul,Nat.descFactorial_eq_factorial_mul_choose]
      congr 1
      ac_rfl
    _ = ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)):= by
      symm
      apply sum_subset (range_mono (by omega:min m n+1 ≤ m+1))
      intro k hk hnot
      have hm:k < m+1:= mem_range.mp hk
      have hn:n < k:= by
        have h:¬ k < min m n+1:= fun h => hnot (mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hn,mul_zero,zero_nsmul]
    _ = _:= by
      apply sum_congr rfl
      intro k hk
      congr 2
      have hh:= mem_range.mp hk
      omega
lemma zA7 {R:Type} [CommRing R] (x:R) (m n:ℕ):
    (hermite m).eval₂ (Int.castRingHom R) x * (hermite n).eval₂ (Int.castRingHom R) x =
      ∑ k ∈ range (min m n+1),(k.factorial * m.choose k * n.choose k:ℕ) •
        (hermite (m+n-2*k)).eval₂ (Int.castRingHom R) x:= by
  let e:= eval₂RingHom (Int.castRingHom R) x
  change e (hermite m) * e (hermite n) = _
  rw [← map_mul,zA6,map_sum]
  simp only [map_nsmul]
  rfl
end HermiteWick
end Green17
end
section
open Polynomial MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators
namespace Green17.zAB
def w (x:ℝ):= Real.exp (-(1/2:ℝ) * x^2)
def H (n:ℕ) (x:ℝ):ℝ:= aeval x (hermite n)
lemma zA8 (p:ℝ[X]):Integrable fun x => p.eval x * w x:= by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he:(fun x => (p+q).eval x * w x) =
        (fun x => p.eval x * w x) + (fun x => q.eval x * w x):= by
      funext x
      change (p+q).eval x * w x = p.eval x * w x + q.eval x * w x
      rw [eval_add,add_mul]
    rw [he]
    exact hp.add hq
  | monomial n c =>
    have h:Integrable fun x:ℝ => x^n * w x:= by
      simpa only [w,Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b:= 1/2) (s:= n) (by norm_num) (lt_of_lt_of_le (by norm_num:(-1:ℝ) < 0) (Nat.cast_nonneg n)))
    simpa only [eval_monomial,mul_assoc] using h.const_mul c
lemma zA9 (p:ℝ[X]):
    Tendsto (fun x => p.eval x * w x) (cocompact ℝ) (𝓝 0):= by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add,add_mul,zero_add] using hp.add hq
  | monomial n c =>
    have h:Tendsto (fun x:ℝ => x^n * w x) (cocompact ℝ) (𝓝 0):= by
      apply squeeze_zero_norm (a:= fun x:ℝ => |x|^n * w x)
      · intro x
        rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
      · simpa only [w,Real.rpow_natCast] using
          (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a:= 1/2) (by norm_num) n)
    simpa only [eval_monomial,mul_assoc,mul_zero] using (tendsto_const_nhds (x:= c)).mul h
lemma zBA (n:ℕ) (x:ℝ):
    H n x = ((hermite n).map (Int.castRingHom ℝ)).eval x:= by
  rw [H,aeval_def,eval₂_eq_eval_map]
  rfl
lemma zBB (n:ℕ):Integrable fun x => H n x * w x:= by
  simp_rw [zBA]
  exact zA8 _
lemma zBC (n:ℕ) (x:ℝ):
    HasDerivAt (fun y => H n y * w y) (-(H (n+1) x * w x)) x:= by
  have hw:HasDerivAt w (-x * w x) x:= by
    have hi:= (hasDerivAt_id x).pow 2 |>.const_mul (-(1/2:ℝ))
    convert hi.exp using 1
    · rfl
    · simp [w]; ring
  have h:= ((hermite n).hasDerivAt_aeval x).mul hw
  convert h using 1 <;> try rfl
  change -(aeval x (hermite (n+1)) * w x) = _
  rw [← HermiteWick.zAy,HermiteWick.zAw]
  simp only [map_sub,map_mul,aeval_X]
  change -((x * aeval x (hermite n) - aeval x (derivative (hermite n))) * w x) = _
  change _ = aeval x (derivative (hermite n)) * w x + aeval x (hermite n) * (-x * w x)
  ring
lemma zBD (n:ℕ):(∫ x,H (n+1) x * w x) = 0:= by
  have hlim:Tendsto (fun x => H n x * w x) (cocompact ℝ) (𝓝 0):= by
    simp_rw [zBA]
    exact zA9 _
  rw [cocompact_eq_atBot_atTop] at hlim
  have h:= integral_of_hasDerivAt_of_tendsto (zBC n)
    (zBB (n+1)).neg (hlim.mono_left le_sup_left) (hlim.mono_left le_sup_right)
  rw [integral_neg,sub_self,neg_eq_zero] at h
  exact h
lemma zBE (x:ℝ):gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * w x:= by
  unfold gaussianPDFReal w
  simp only [NNReal.coe_one,mul_one,sub_zero]
  congr 1
  congr 1
  ring
lemma zBF (p:ℝ[X]):
    Integrable (fun x => p.eval x) (gaussianReal 0 1):= by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa only [toReal_gaussianPDF,zBE,smul_eq_mul,mul_assoc,mul_left_comm (w _) _ _,
    mul_comm (w _) _] using (zA8 p).const_mul ((√(2*π))⁻¹)
lemma zBG (n:ℕ):
    Integrable (H n) (gaussianReal 0 1):= by
  change Integrable (fun x => H n x) (gaussianReal 0 1)
  simp_rw [zBA]
  exact zBF _
lemma zBH (m n:ℕ):
    Integrable (fun x => H m x * H n x) (gaussianReal 0 1):= by
  simp_rw [zBA,← eval_mul]
  exact zBF _
lemma zBI (n:ℕ):
    (∫ x,H n x ∂gaussianReal 0 1) = if n = 0 then 1 else 0:= by
  cases n with
  | zero => simp [H]
  | succ n =>
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [zBE,smul_eq_mul,mul_assoc,mul_comm (w _) (H _ _)]
    rw [integral_const_mul,zBD,mul_zero,if_neg (Nat.succ_ne_zero n)]
lemma zBJ (m n:ℕ):
    (∫ x,H m x * H n x ∂gaussianReal 0 1) = if m = n then (m.factorial:ℝ) else 0:= by
  classical
  change (∫ x,(hermite m).eval₂ (Int.castRingHom ℝ) x *
    (hermite n).eval₂ (Int.castRingHom ℝ) x ∂gaussianReal 0 1) = _
  simp_rw [HermiteWick.zA7]
  change (∫ x,∑ k ∈ Finset.range (min m n+1),(k.factorial * m.choose k * n.choose k:ℕ) •
    H (m+n-2*k) x ∂gaussianReal 0 1) = _
  rw [integral_finsetSum]
  · simp_rw [nsmul_eq_mul,integral_const_mul,zBI]
    by_cases h:m = n
    · subst n
      rw [if_pos rfl,Finset.sum_eq_single m]
      · simp [show m + m - 2 * m = 0 by omega]
      · intro k hk hkm
        have hk':= Finset.mem_range.mp hk
        simp [show m + m - 2 * k ≠ 0 by omega]
      · simp
    · rw [if_neg h,Finset.sum_eq_zero]
      intro k hk
      have hk':= Finset.mem_range.mp hk
      simp [show m+n-2*k ≠ 0 by omega]
  · intro k hk
    simp only [nsmul_eq_mul]
    exact (zBG _).const_mul _
end Green17.zAB
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace Green17.HermiteProduct
open zAB
variable {ι:Type} [Fintype ι]
def std (ι:Type) [Fintype ι]:Measure (ι → ℝ):=
  Measure.pi (fun _:ι => gaussianReal 0 1)
def raw (a:ι → ℕ) (x:ι → ℝ):ℝ:= ∏ i,H (a i) (x i)
def zBK (a:ι → ℕ):ℝ:=
  ∏ i,((a i).factorial:ℝ)
lemma zBL (a:ι → ℕ):0 < zBK a:=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)
lemma zBM (a b:ι → ℕ):
    Integrable (fun x => raw a x * raw b x) (std ι):= by
  simpa only [raw,std,Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun i:ι => zBH (a i) (b i)))
lemma zBN [DecidableEq (ι → ℕ)] (a b:ι → ℕ):
    (∫ x,raw a x * raw b x ∂std ι) = if a = b then zBK a else 0:= by
  unfold raw std
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => H (a i) x * H (b i) x)]
  simp_rw [zBJ]
  by_cases h:a = b
  · subst b
    simp [zBK]
  · have he:∃i:ι,a i ≠ b i:= by
      by_contra! nh
      exact h (funext nh)
    obtain ⟨i,hi⟩:= he
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
def ψ (a:ι → ℕ) (x:ι → ℝ):ℝ:=
  (Real.sqrt (zBK a))⁻¹ * raw a x
lemma zBO (a:ι → ℕ):Continuous (raw a):= by
  unfold raw
  apply continuous_finsetProd
  intro i _
  simp only [zBA]
  exact (Polynomial.continuous _).comp (continuous_apply i)
lemma zBP (a b:ι → ℕ):
    Integrable (fun x => ψ a x * ψ b x) (std ι):= by
  convert (zBM a b).const_mul
    ((Real.sqrt (zBK a))⁻¹ * (Real.sqrt (zBK b))⁻¹) using 1
  funext x
  simp only [ψ]
  ring
lemma zBQ [DecidableEq (ι → ℕ)] (a b:ι → ℕ):
    (∫ x,ψ a x * ψ b x ∂std ι) = if a = b then 1 else 0:= by
  have he:∀x,ψ a x * ψ b x =
      ((Real.sqrt (zBK a))⁻¹ * (Real.sqrt (zBK b))⁻¹) *
        (raw a x * raw b x):= by intro x; simp only [ψ]; ring
  simp_rw [he,integral_const_mul,zBN]
  split_ifs with h
  · subst b
    have hp:= zBL a
    rw [← mul_inv,← pow_two,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · simp
end Green17.HermiteProduct
end
section
open MeasureTheory ProbabilityTheory
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d:ℕ}
def zBR (u:Fin d → ι) (i:ι):ℕ:= Fintype.card {s // u s = i}
abbrev Multi (ι:Type) [Fintype ι] [DecidableEq ι] (d:ℕ):=
  ↥(Finset.univ.image (zBR (ι:= ι) (d:= d)))
def zBS (u:Fin d → ι):Multi ι d:=
  ⟨zBR u,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
def copies (α:Multi ι d):ℕ:= Fintype.card {u // zBS u = α}
lemma zBT (α:Multi ι d):0 < copies α:= by
  obtain ⟨u,_,hu⟩:= Finset.mem_image.mp α.property
  exact Fintype.card_pos_iff.mpr ⟨⟨u,Subtype.ext hu⟩⟩
def zBU (α:Multi ι d):{u // zBS u = α}:=
  Classical.choice (Fintype.card_pos_iff.mp (zBT α))
def zBV (A:(Fin d → ι) → ℝ):Prop:=
∀(u:Fin d → ι) (σ:Equiv.Perm (Fin d)),A (u ∘ σ) = A u
omit [Fintype ι] in
lemma zBW (u:Fin d → ι) (σ:Equiv.Perm (Fin d)):
    zBR (u ∘ σ) = zBR u:= by
  funext i
  exact Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))
omit [Fintype ι] in
lemma zBX {u v:Fin d → ι} (h:zBR u = zBR v):
∃σ:Equiv.Perm (Fin d),u ∘ σ = v:= by
  classical
  let e (i:ι):{s // v s = i} ≃ {s // u s = i}:=
    Fintype.equivOfCardEq (congrFun h.symm i)
  let σ:Equiv.Perm (Fin d):=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ,?_⟩
  funext s
  exact (e (v s) ⟨s,rfl⟩).property
lemma zBY {A:(Fin d → ι) → ℝ} (hA:zBV A)
    {u v:Fin d → ι} (h:zBS u = zBS v):A u = A v:= by
  have he:zBR u = zBR v:= congrArg Subtype.val h
  obtain ⟨σ,hσ⟩:= zBX he
  rw [← hσ]
  exact (hA u σ).symm
def chaos (A:(Fin d → ι) → ℝ) (x:ι → ℝ):ℝ:=
  ∑ u,A u * raw (zBR u) x
def zBZ (A:(Fin d → ι) → ℝ) (α:Multi ι d):ℝ:=
  ∑ u:{u // zBS u = α},A u.val
lemma zBa {M:Type} [AddCommMonoid M] (f:(Fin d → ι) → M):
    (∑ u,f u) = ∑ α:Multi ι d,∑ u:{u // zBS u = α},f u.val:= by
  let e:= Equiv.sigmaFiberEquiv (zBS (ι:= ι) (d:= d))
  trans ∑ z:Σ α:Multi ι d,{u // zBS u = α},f z.2.val
  · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact Fintype.sum_sigma _
lemma zBb (A:(Fin d → ι) → ℝ) (x:ι → ℝ):
    chaos A x = ∑ α:Multi ι d,zBZ A α * raw α.val x:= by
  unfold chaos zBZ
  rw [zBa]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hu:zBR u.val = α.val:= congrArg Subtype.val u.property
  rw [hu]
lemma zBc {A:(Fin d → ι) → ℝ} (hA:zBV A)
    (α:Multi ι d):zBZ A α = (copies α:ℝ) * A (zBU α).val:= by
  unfold zBZ
  calc
    _ = ∑ _:{u // zBS u = α},A (zBU α).val:= by
      apply Finset.sum_congr rfl
      intro u _
      exact zBY hA (u.property.trans (zBU α).property.symm)
    _ = _:= by simp [copies,nsmul_eq_mul]
lemma zBd (u v:Fin d → ι):
    v ∈ MulAction.orbit (Equiv.Perm (Fin d))ᵈᵐᵃ u ↔ zBS v = zBS u:= by
  change (∃g:(Equiv.Perm (Fin d))ᵈᵐᵃ,g • u = v) ↔ _
  constructor
  · rintro ⟨g,rfl⟩
    apply Subtype.ext
    exact zBW u (DomMulAct.mk.symm g)
  · intro h
    have he:zBR u = zBR v:= congrArg Subtype.val h.symm
    obtain ⟨g,hg⟩:= zBX he
    exact ⟨DomMulAct.mk g,hg⟩
lemma zBe (α:Multi ι d):
    copies α * (∏ i,(α.val i).factorial) = d.factorial:= by
  classical
  let u:= (zBU α).val
  have hu:zBS u = α:= (zBU α).property
  have hm:zBR u = α.val:= congrArg Subtype.val hu
  let G:= (Equiv.Perm (Fin d))ᵈᵐᵃ
  let eG:G ≃ Equiv.Perm (Fin d):= DomMulAct.mk.symm
  let:Fintype G:= Fintype.ofEquiv _ eG.symm
  let eO:MulAction.orbit G u ≃ {v // zBS v = α}:=
    Equiv.subtypeEquiv (Equiv.refl _) (fun v => by simpa only [Equiv.refl_apply,hu] using zBd u v)
  let eS:MulAction.stabilizer G u ≃ {g:Equiv.Perm (Fin d) // u ∘ g = u}:=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  let:Fintype (MulAction.stabilizer G u):= Fintype.ofEquiv _ eS.symm
  have h:= MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G:= G) u
  rw [Fintype.card_congr eO,Fintype.card_congr eS,DomMulAct.stabilizer_card,
    Fintype.card_congr eG,Fintype.card_perm,
    Fintype.card_fin] at h
  change copies α * (∏ i,(zBR u i).factorial) = d.factorial at h
  rwa [hm] at h
lemma zBf (α:Multi ι d):
    (copies α:ℝ) * zBK α.val = (d.factorial:ℝ):= by
  unfold zBK
  rw [← Nat.cast_prod,← Nat.cast_mul,zBe]
def zBg (A:(Fin d → ι) → ℝ) (α:Multi ι d):ℝ:=
  zBZ A α * Real.sqrt (zBK α.val)
lemma zBh (A:(Fin d → ι) → ℝ) (x:ι → ℝ):
    chaos A x = ∑ α:Multi ι d,zBg A α * ψ α.val x:= by
  rw [zBb]
  apply Finset.sum_congr rfl
  intro α _
  have h:= Real.sqrt_ne_zero'.mpr (zBL α.val)
  simp only [zBg,ψ,mul_assoc]
  rw [mul_inv_cancel_left₀ h]
lemma zBi (A B:(Fin d → ι) → ℝ):
    Integrable (fun x => chaos A x * chaos B x) (std ι):= by
  simp_rw [zBh,Finset.sum_mul,Finset.mul_sum]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  have h:= (zBP α.val β.val).const_mul (zBg A α * zBg B β)
  convert h using 1 <;> try rfl
  funext x
  ring
lemma zBj (A B:(Fin d → ι) → ℝ):
    (∫ x,chaos A x * chaos B x ∂std ι) =
      ∑ α:Multi ι d,zBg A α * zBg B α:= by
  classical
  have hp (α β:Multi ι d):
    Integrable (fun x => zBg A α * ψ α.val x * (zBg B β * ψ β.val x))
      (std ι):= by
    have h:= (zBP α.val β.val).const_mul (zBg A α * zBg B β)
    convert h using 1 <;> try rfl
    funext x
    ring
  simp_rw [zBh,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β),Finset.sum_eq_single α]
  · have he:∀x,zBg A α * ψ α.val x * (zBg B α * ψ α.val x) =
        (zBg A α * zBg B α) * (ψ α.val x * ψ α.val x):= by intro x; ring
    simp_rw [he,integral_const_mul,zBQ]
    simp
  · intro β _ hne
    have hne':α.val ≠ β.val:= fun h => hne (Subtype.ext h.symm)
    have he:∀x,zBg A α * ψ α.val x * (zBg B β * ψ β.val x) =
        (zBg A α * zBg B β) * (ψ α.val x * ψ β.val x):= by intro x; ring
    simp_rw [he,integral_const_mul,zBQ]
    simp [hne']
  · simp
lemma zBk {A B:(Fin d → ι) → ℝ}
    (hA:zBV A) (hB:zBV B):
    (∫ x,chaos A x * chaos B x ∂std ι) = (d.factorial:ℝ) * ∑ u,A u * B u:= by
  rw [zBj,zBa (fun u => A u * B u),Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  simp only [zBg,zBc hA,zBc hB]
  have hw:= zBL α.val
  have he:(∑ u:{u // zBS u = α},A u.val * B u.val) =
      (copies α:ℝ) * (A (zBU α).val * B (zBU α).val):= by
    calc
      _ = ∑ _:{u // zBS u = α},A (zBU α).val * B (zBU α).val:= by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have h:= u.property.trans (zBU α).property.symm
        rw [zBY hA h,zBY hB h]
      _ = _:= by simp [copies,nsmul_eq_mul]
  rw [he,← zBf α]
  calc
    _ = (copies α:ℝ)^2 * (Real.sqrt (zBK α.val))^2 *
        (A (zBU α).val * B (zBU α).val):= by ring
    _ = _:= by rw [Real.sq_sqrt hw.le]; ring
lemma zBl (u:Fin d → ι):∑ i,zBR u i = d:= by
  have h:= Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  simpa only [Fintype.card_sigma,Fintype.card_fin,zBR] using h
lemma zBm (α:Multi ι d):∑ i,α.val i = d:= by
  have h:zBR (zBU α).val = α.val:=
    congrArg Subtype.val (zBU α).property
  rw [← h,zBl]
lemma zBn {e:ℕ} (hne:d ≠ e)
    (A:(Fin d → ι) → ℝ) (B:(Fin e → ι) → ℝ):
    (∫ x,chaos A x * chaos B x ∂std ι) = 0:= by
  classical
  have hp (α:Multi ι d) (β:Multi ι e):
    Integrable (fun x => zBg A α * ψ α.val x * (zBg B β * ψ β.val x))
      (std ι):= by
    have h:= (zBP α.val β.val).const_mul (zBg A α * zBg B β)
    convert h using 1 <;> try rfl
    funext x
    ring
  simp_rw [zBh,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  have hne':α.val ≠ β.val:= by
    intro h
    apply hne
    rw [← zBm α,← zBm β,h]
  have he:∀x,zBg A α * ψ α.val x * (zBg B β * ψ β.val x) =
      (zBg A α * zBg B β) * (ψ α.val x * ψ β.val x):= by intro x; ring
  simp_rw [he,integral_const_mul,zBQ]
  simp [hne']
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d e:ℕ}
def zBo (u:Fin d → ι) (v:Fin e → ι):Fin (d+e) → ι:=
  Sum.elim u v ∘ finSumFinEquiv.symm
def zBp:
    (Fin d → ι) × (Fin e → ι) ≃ (Fin (d+e) → ι) where
  toFun uv:= zBo uv.1 uv.2
  invFun w:=
    (fun i => w (finSumFinEquiv (Sum.inl i)),fun j => w (finSumFinEquiv (Sum.inr j)))
  left_inv uv:= by ext i <;> simp [zBo]
  right_inv w:= by
    funext i
    obtain ⟨j,rfl⟩:= finSumFinEquiv.surjective i
    cases j <;> simp [zBo]
end Green17.SymmetricChaos
end
section
namespace Green17.WickContraction
open HermiteProduct zAB
variable {ι:Type} [Fintype ι]
lemma zBq (x:ι → ℝ):raw (0:ι → ℕ) x = 1:= by
  simp [raw,H]
end Green17.WickContraction
end
section
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def zBr {d p:ℕ} (h:d = p) (A:(Fin d → ι) → ℝ):
    (Fin p → ι) → ℝ:= h ▸ A
omit [Fintype ι] [DecidableEq ι] in
lemma zBs {d p:ℕ} (h:d = p) {A:(Fin d → ι) → ℝ} (hA:zBV A):
    zBV (zBr h A):= by subst p; exact hA
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d:ℕ}
def zBt (T:(Fin d → ι) → ℝ):ℝ:=
  Real.sqrt (∑ u,T u ^ 2)
omit [DecidableEq ι] in
lemma zBu (T:(Fin d → ι) → ℝ):zBt T ^ 2 = ∑ u,T u ^ 2:=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
lemma zBv (T:(Fin d → ι) → ℝ):
    (∫ x,chaos T x * chaos T x ∂std ι) ≤ (d.factorial:ℝ) * zBt T ^ 2:= by
  rw [zBj,zBu,zBa,Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have ha:zBZ T a ^ 2 ≤ (copies a:ℝ) *
      ∑ u:{u // zBS u = a},T u.val ^ 2:= by
    have hh:= Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ:Finset {u // zBS u = a})
      (r:= fun u => T u.val) (f:= fun _ => (1:ℝ)) (g:= fun u => T u.val ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [zBZ,copies] using hh
  have hw:= zBL a.val
  calc
    zBg T a * zBg T a
      = zBZ T a ^ 2 * zBK a.val:= by
        have h:= Real.sq_sqrt hw.le
        calc
          _ = zBZ T a ^ 2 * (Real.sqrt (zBK a.val))^2:= by
            simp only [zBg]; ring
          _ = _:= by rw [h]
    _ ≤ ((copies a:ℝ) * ∑ u:{u // zBS u = a},T u.val ^ 2) *
        zBK a.val:= mul_le_mul_of_nonneg_right ha hw.le
    _ = _:= by rw [← zBf a]; ring
lemma zBw (T:(Fin d → ι) → ℝ):Continuous (chaos T):= by
  have h:Continuous (fun x => ∑ a:Multi ι d,zBZ T a * raw a.val x):=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (zBO a.val))
  convert h using 1
  exact funext (zBb T)
lemma zBx (T:(Fin d → ι) → ℝ):MemLp (chaos T) 2 (std ι):= by
  rw [memLp_two_iff_integrable_sq (zBw T).aestronglyMeasurable]
  simpa only [pow_two] using zBi T T
def zBy (T:(Fin d → ι) → ℝ):(ι → ℝ) →₂[std ι] ℝ:=
  (zBx T).toLp (chaos T)
lemma zBz (T:(Fin d → ι) → ℝ):
    ‖zBy T‖ ^ 2 = ∫ x,chaos T x * chaos T x ∂std ι:= by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(zBx T).coeFn_toLp] with x hx
  rw [zBy,hx]
  rfl
lemma zB0 (T:(Fin d → ι) → ℝ):
    ‖zBy T‖ ≤ Real.sqrt (d.factorial:ℝ) * zBt T:= by
  have hd:0 ≤ (d.factorial:ℝ):= by positivity
  have h₁:0 ≤ Real.sqrt (d.factorial:ℝ) * zBt T:=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂:‖zBy T‖ ^ 2 ≤ (Real.sqrt (d.factorial:ℝ) * zBt T)^2:= by
    rw [zBz,mul_pow,Real.sq_sqrt hd]
    exact zBv T
  nlinarith [norm_nonneg (zBy T)]
def zB1 {p r:ℕ} (A:(Fin (p+r) → ι) → ℝ):
    Matrix (Fin p → ι) (Fin r → ι) ℝ:=
  fun u w => A (zBo u w)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def zB2 {p q:ℕ} (A:(Fin p → ι) → ℝ) (B:(Fin q → ι) → ℝ)
    (z:Fin (p+q) → ι):ℝ:=
  A (zBp.symm z).1 * B (zBp.symm z).2
def zB3 {d e:ℕ} (h:d = e) (u:Fin d → ι):Fin e → ι:=
  fun i => u (Fin.cast h.symm i)
lemma zB4 (c:ℝ) (x:ι → ℝ):
    chaos (d:= 0) (fun _:Fin 0 → ι => c) x = c:= by
  have h (u:Fin 0 → ι):zBR u = 0:= by
    funext i
    unfold zBR
    simp
  unfold chaos
  simp only [h,WickContraction.zBq,mul_one]
  simp
lemma zB5 (c:ℝ):
    (zBy (d:= 0) (fun _:Fin 0 → ι => c):(ι → ℝ) → ℝ)
      =ᵐ[std ι] fun _ => c:= by
  unfold zBy
  exact (zBx _).coeFn_toLp.trans (Filter.Eventually.of_forall (zB4 c))
def zB6 (c:ℝ):(ι → ℝ) →₂[std ι] ℝ:=
  zBy (d:= 0) (fun _:Fin 0 → ι => c)
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d:ℕ}
def zB7 (A:(Fin d → ι) → ℝ) (u:Fin d → ι):ℝ:=
  (d.factorial:ℝ)⁻¹ * ∑ σ:Equiv.Perm (Fin d),A (u ∘ σ)
omit [Fintype ι] [DecidableEq ι] in
lemma zB8 (A:(Fin d → ι) → ℝ):zBV (zB7 A):= by
  intro u τ
  unfold zB7
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl
def zB9 (σ:Equiv.Perm (Fin d)):(Fin d → ι) ≃ (Fin d → ι) where
  toFun u:= u ∘ σ
  invFun u:= u ∘ σ.symm
  left_inv u:= by funext i; simp
  right_inv u:= by funext i; simp
omit [DecidableEq ι] in
lemma zCA {M:Type} [AddCommMonoid M]
    (f:(Fin d → ι) → M) (σ:Equiv.Perm (Fin d)):
    (∑ u,f (u ∘ σ)) = ∑ u,f u:=
  Fintype.sum_equiv (zB9 σ) _ _ (fun _ => rfl)
lemma zCB (A:(Fin d → ι) → ℝ) (x:ι → ℝ):
    chaos (zB7 A) x = chaos A x:= by
  have hn:(d.factorial:ℝ) ≠ 0:= by positivity
  unfold chaos
  calc
    _ = (d.factorial:ℝ)⁻¹ * ∑ u:Fin d → ι,∑ σ:Equiv.Perm (Fin d),
        A (u ∘ σ) * raw (zBR (u ∘ σ)) x:= by
      simp only [zB7,Finset.sum_mul,Finset.mul_sum,zBW]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun σ _ => ?_))
      ring
    _ = _:= by
      rw [Finset.sum_comm]
      have h (σ:Equiv.Perm (Fin d)):
          (∑ u:Fin d → ι,A (u ∘ σ) * raw (zBR (u ∘ σ)) x) =
          ∑ u:Fin d → ι,A u * raw (zBR u) x:=
        zCA (fun u => A u * raw (zBR u) x) σ
      simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
        Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn]
lemma zCC (A:(Fin d → ι) → ℝ):
    zBy (zB7 A) = zBy A:= by
  apply MeasureTheory.Lp.ext
  unfold zBy
  filter_upwards [(zBx A).coeFn_toLp,(zBx (zB7 A)).coeFn_toLp] with x hA hs
  rw [hA,hs,zCB]
omit [DecidableEq ι] in
lemma zCD (A:(Fin d → ι) → ℝ):
    zBt (zB7 A) ≤ zBt A:= by
  have hn:0 < (d.factorial:ℝ):= by positivity
  have hp₁ (u:Fin d → ι):zB7 A u ^ 2 ≤
      (d.factorial:ℝ)⁻¹ * ∑ σ:Equiv.Perm (Fin d),A (u ∘ σ) ^ 2:= by
    have h:= Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ:Finset (Equiv.Perm (Fin d)))
      (r:= fun σ => A (u ∘ σ)) (f:= fun _ => (1:ℝ)) (g:= fun σ => A (u ∘ σ)^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at h
    rw [zB7,mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    have he:((d.factorial:ℝ)⁻¹)^2 * (d.factorial:ℝ) = (d.factorial:ℝ)⁻¹:= by
      field_simp
    rw [← mul_assoc,he]
  have hp:zBt (zB7 A) ^ 2 ≤ zBt A ^ 2:= by
    rw [zBu,zBu]
    calc
      _ ≤ ∑ u:Fin d → ι,(d.factorial:ℝ)⁻¹ * ∑ σ:Equiv.Perm (Fin d),A (u ∘ σ) ^ 2:=
        Finset.sum_le_sum (fun u _ => hp₁ u)
      _ = _:= by
        rw [← Finset.mul_sum,Finset.sum_comm]
        have h (σ:Equiv.Perm (Fin d)):
            (∑ u:Fin d → ι,A (u ∘ σ)^2) = ∑ u:Fin d → ι,A u^2:=
          zCA (fun u => A u^2) σ
        simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
          Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn.ne']
  exact le_of_pow_le_pow_left₀ (by decide:(2:ℕ) ≠ 0) (Real.sqrt_nonneg _) hp
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {X:Type} {P Q:X → Prop} [DecidablePred P] [DecidablePred Q]
section Whole
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma zCE {q r:ℕ}
    (B:(Fin q → ι) → ℝ) (C:(Fin r → ι) → ℝ) (v:Fin q → ι) (w:Fin r → ι):
    zB2 B C (zBo v w) = B v * C w:= by
  unfold zB2
  have h:zBp (v,w) = zBo v w:= rfl
  rw [← h,Equiv.symm_apply_apply]
end Whole
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.Flattening
variable {I J K L:Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
def zCF (A:Matrix I J ℝ) (B:Matrix K L ℝ):
    Matrix (I × K) (J × L) ℝ:= fun i j => A i.1 j.1 * B i.2 j.2
lemma zCG [DecidableEq J] (A:Matrix I J ℝ) (x:J → ℝ):
    (∑ i,(A *ᵥ x) i ^ 2) ≤ ‖A‖^2 * ∑ j,x j ^ 2:= by
  have h:= pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 x)) 2
  change ‖toLp 2 (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖toLp 2 x‖)^2 at h
  rw [mul_pow] at h
  simpa only [PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using h
omit [Fintype I] [Fintype K] in
lemma zCH (A:Matrix I J ℝ) (B:Matrix K L ℝ)
    (x:J × L → ℝ) (i:I) (k:K):
    ((zCF A B) *ᵥ x) (i,k) =
      (A *ᵥ fun j => (B *ᵥ fun l => x (j,l)) k) i:= by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by simp only [zCF]; ring)
lemma zCI [DecidableEq J] [DecidableEq L] (A:Matrix I J ℝ) (B:Matrix K L ℝ) (x:J × L → ℝ):
    (∑ i,((zCF A B) *ᵥ x) i ^ 2) ≤ (‖A‖ * ‖B‖)^2 * ∑ j,x j ^ 2:= by
  let z (j:J) (k:K):= (B *ᵥ fun l => x (j,l)) k
  calc
    _ = ∑ k:K,∑ i:I,(A *ᵥ fun j => z j k) i ^ 2:= by
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
        (fun i _ => congrArg (· ^ 2) (zCH A B x i k)))
    _ ≤ ∑ k:K,‖A‖^2 * ∑ j:J,z j k ^ 2:=
      Finset.sum_le_sum (fun k _ => zCG A (fun j => z j k))
    _ = ‖A‖^2 * ∑ j:J,∑ k:K,z j k ^ 2:= by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ ‖A‖^2 * ∑ j:J,‖B‖ ^ 2 * ∑ l:L,x (j,l) ^ 2:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => zCG B (fun l => x (j,l))))
        (sq_nonneg _)
    _ = _:= by rw [← Finset.mul_sum,← mul_assoc,← mul_pow,Fintype.sum_prod_type]
lemma zCJ [DecidableEq J] [DecidableEq L] (A:Matrix I J ℝ) (B:Matrix K L ℝ):
    ‖zCF A B‖ ≤ ‖A‖ * ‖B‖:= by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x => ?_)
  obtain ⟨u,rfl⟩:= (WithLp.equiv 2 (J × L → ℝ)).symm.surjective x
  have h:= zCI A B u
  have h':‖(Matrix.toEuclideanLin (𝕜:= ℝ) (m:= I × K) (n:= J × L)).trans
      LinearMap.toContinuousLinearMap (zCF A B) (toLp 2 u)‖ ^ 2 ≤
      (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2:= by
    change ‖toLp 2 ((zCF A B) *ᵥ u)‖^2 ≤ (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2
    rw [mul_pow]
    simpa only [PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using h
  exact le_of_pow_le_pow_left₀ (by decide:(2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) h'
end Green17.Flattening
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma zCK {d e:ℕ} (h:d = e) (T:(Fin d → ι) → ℝ)
    (v:Fin e → ι):zBr h T v = T (zB3 h.symm v):= by
  subst e
  rfl
end Green17.SymmetricChaos
end
section
open MeasureTheory Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Green17.Flattening
variable {ι:Type} [Fintype ι] [DecidableEq ι]
lemma zCL {d:ℕ} {A:(Fin d → ι) → ℝ} (hA:zBV A):
    zBt A ≤ ‖zBy A‖:= by
  apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ) ≠ 0) (norm_nonneg _)
  rw [zBz,zBk hA hA,zBu]
  simp_rw [← pow_two]
  have h:(1:ℝ) ≤ (d.factorial:ℝ):= by exact_mod_cast Nat.factorial_pos d
  exact le_mul_of_one_le_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h
lemma zCM {d e:ℕ} (h:d ≠ e) (A:(Fin d → ι) → ℝ) (B:(Fin e → ι) → ℝ):
    ⟪zBy A,zBy B⟫ = 0:= by
  rw [MeasureTheory.L2.inner_def]
  refine (integral_congr_ae ?_).trans (zBn h A B)
  filter_upwards [(zBx A).coeFn_toLp,(zBx B).coeFn_toLp] with x hA hB
  rw [zBy,zBy,hA,hB]
  exact mul_comm _ _
def zCN {D:ℕ} (A:(i:Fin D) → (Fin i.val → ι) → ℝ):
    (ι → ℝ) →₂[std ι] ℝ:= ∑ i,zBy (A i)
lemma zCO {D:ℕ}
    (A:(i:Fin D) → (Fin i.val → ι) → ℝ) (i:Fin D):
    ‖zBy (A i)‖ ≤ ‖zCN A‖:= by
  have hnorm:‖zCN A‖ ^ 2 = ∑ j,‖zBy (A j)‖ ^ 2:= by
    unfold zCN
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [inner_sum,Finset.sum_eq_single j,real_inner_self_eq_norm_sq]
    · intro k _ hk
      exact zCM (fun h => hk (Fin.ext h.symm)) _ _
    · simp
  apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ) ≠ 0) (norm_nonneg _)
  rw [hnorm]
  exact Finset.single_le_sum (f:= fun j => ‖zBy (A j)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.Flattening
lemma zCP {I J:Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A:Matrix I J ℝ) {C:ℝ} (hc:0 ≤ C)
    (h:∀x:J → ℝ,(∑ i,(A *ᵥ x) i ^ 2) ≤ C^2 * ∑ j,x j ^ 2):
    ‖A‖ ≤ C:= by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  obtain ⟨u,rfl⟩:= (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ C * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ) ≠ 0) (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  simpa only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] using h u
def zCQ {I J K L:Type} (a:I ≃ K) (b:J ≃ L) (M:Matrix K L ℝ):
    Matrix I J ℝ:= fun i j => M (a i) (b j)
lemma zCR {I J K L:Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a:I ≃ K) (b:J ≃ L) (M:Matrix K L ℝ):
    ‖zCQ a b M‖ ≤ ‖M‖:= by
  apply zCP _ (norm_nonneg _)
  intro x
  let y:L → ℝ:= fun l => x (b.symm l)
  have hy (j:J):y (b j) = x j:= by simp [y]
  have hx (i:I):(zCQ a b M *ᵥ x) i =
      (M *ᵥ y) (a i):= by
    unfold Matrix.mulVec dotProduct zCQ
    exact Fintype.sum_equiv b _ _ (fun j => by rw [hy])
  simp_rw [hx]
  have h:= zCG M y
  have h₁:(∑ i,(M *ᵥ y) (a i) ^ 2) = ∑ k,(M *ᵥ y) k ^ 2:=
    Fintype.sum_equiv a _ _ (fun _ => rfl)
  have h₂:(∑ j,x j ^ 2) = ∑ l,y l ^ 2:=
    Fintype.sum_equiv b _ _ (fun _ => by rw [hy])
  rwa [h₁,h₂]
lemma zCS {I J K L:Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a:I ≃ K) (b:J ≃ L) (M:Matrix K L ℝ):
    ‖zCQ a b M‖ = ‖M‖:= by
  apply le_antisymm (zCR a b M)
  have h:zCQ a.symm b.symm (zCQ a b M) = M:= by
    ext i j
    simp only [zCQ,Equiv.apply_symm_apply]
  simpa only [h] using (zCR a.symm b.symm (zCQ a b M))
end Green17.Flattening
end
section
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Matrix WithLp
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def zCT {d:ℕ} (A B:(Fin d → ι) → ℝ):ℝ:=
  ∑ z,A z * B z
omit [DecidableEq ι] in
lemma zCU {d:ℕ} {A:(Fin d → ι) → ℝ} (hA:zBV A)
    (B:(Fin d → ι) → ℝ):
    zCT A (zB7 B) = zCT A B:= by
  unfold zCT zB7
  calc
    _ = (d.factorial:ℝ)⁻¹ * ∑ σ:Equiv.Perm (Fin d),∑ z:Fin d → ι,
          A (z ∘ σ) * B (z ∘ σ):= by
      have h (z:Fin d → ι) (σ:Equiv.Perm (Fin d)):A (z ∘ σ) = A z:= hA z σ
      simp_rw [h]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _:= by
      simp_rw [zCA (fun z => A z * B z)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ (by positivity:(d.factorial:ℝ) ≠ 0)]
omit [DecidableEq ι] in
lemma zCV {p q:ℕ} (A:(Fin (p+q) → ι) → ℝ)
    (B:(Fin p → ι) → ℝ) (C:(Fin q → ι) → ℝ):
    zCT A (zB2 B C) =
      ∑ u:Fin p → ι,∑ v:Fin q → ι,zB1 A u v * (B u * C v):= by
  unfold zCT
  rw [← Fintype.sum_prod_type (fun z:(Fin p → ι) × (Fin q → ι) => zB1 A z.1 z.2 * (B z.1 * C z.2))]
  apply Fintype.sum_equiv (zBp (ι:= ι) (d:= p) (e:= q)).symm
  intro z
  unfold zB2 zB1
  rw [show zBo (zBp.symm z).1 (zBp.symm z).2 =
    zBp (zBp.symm z) from rfl,Equiv.apply_symm_apply]
omit [DecidableEq ι] in
lemma zCW {d:ℕ} (A:(Fin d → ι) → ℝ):
    zBt A = ‖toLp 2 A‖:= by
  have hs:(zBt A)^2 = ‖toLp 2 A‖^2:= by
    rw [zBu]
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  nlinarith [show 0 ≤ zBt A from Real.sqrt_nonneg _,norm_nonneg (toLp 2 A)]
omit [Fintype ι] [DecidableEq ι] in
lemma zCX {p q:ℕ} (u:Fin p → ι) (v:Fin q → ι)
    (σ:Equiv.Perm (Fin p)) (τ:Equiv.Perm (Fin q)):
    zBo (u ∘ σ) (v ∘ τ) = zBo u v ∘
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr σ τ)).trans finSumFinEquiv):= by
  funext i
  obtain ⟨j,rfl⟩:= finSumFinEquiv.surjective i
  cases j <;> simp [zBo,Equiv.sumCongr_apply]
omit [Fintype ι] [DecidableEq ι] in
lemma zCY {p q:ℕ} {A:(Fin (p+q) → ι) → ℝ}
    (hA:zBV A) (u:Fin p → ι) (v:Fin q → ι)
    (σ:Equiv.Perm (Fin p)) (τ:Equiv.Perm (Fin q)):
    zB1 A (u ∘ σ) (v ∘ τ) = zB1 A u v:= by
  unfold zB1
  rw [zCX]
  apply hA
omit [DecidableEq ι] in
lemma zCZ {p q:ℕ}
    {A:(Fin (p+q) → ι) → ℝ} (hA:zBV A)
    (B:(Fin p → ι) → ℝ) (C:(Fin q → ι) → ℝ):
    zCT A (zB2 (zB7 B) (zB7 C)) =
      zCT A (zB2 B C):= by
  simp only [zCV]
  calc
    _ = ∑ u,zB7 B u * ∑ v,zB1 A u v * zB7 C v:= by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ u,zB7 B u * ∑ v,zB1 A u v * C v:= by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply zCU
      intro v τ
      have H:= zCY hA u v (Equiv.refl _) τ
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = ∑ v,C v * ∑ u,zB1 A u v * zB7 B u:= by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v,C v * ∑ u,zB1 A u v * B u:= by
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      apply zCU
      intro u σ
      have H:= zCY hA u v σ (Equiv.refl _)
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = _:= by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
end Green17.SymmetricChaos
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.zAA
variable {I:Type} (E:I → Type)
variable [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
def zCa:Submodule ℝ ((i:I) → E i) where
  carrier:= {x |∃R:ℝ,∀i,‖x i‖ ≤ R}
  zero_mem':= ⟨0,by simp⟩
  add_mem':= by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,fun i => (norm_add_le _ _).trans (add_le_add (hr i) (hs i))⟩
  smul_mem':= by
    rintro c x ⟨r,hr⟩
    refine ⟨‖c‖*r,fun i => ?_⟩
    change ‖c • x i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)
lemma zCb (U:Ultrafilter I) (f:I → ℝ)
    (h:∃R:ℝ,∀ᶠ i in (U:Filter I),‖f i‖ ≤ R):
∃x,Tendsto f (U:Filter I) (𝓝 x):= by
  obtain ⟨R,hR⟩:= h
  have hm:∀ᶠ i in (U:Filter I),f i ∈ Icc (-R) R:=
    hR.mono (fun i hi => abs_le.mp (by simpa [Real.norm_eq_abs] using hi))
  obtain ⟨x,_,hx⟩:= (isCompact_Icc:IsCompact (Icc (-R) R)).ultrafilter_le_nhds'
    (U.map f) (Ultrafilter.mem_map.mpr hm)
  exact ⟨x,hx⟩
lemma zCc (x y:zCa E):
∃R:ℝ,∀i,‖(inner ℝ (x.val i) (y.val i))‖ ≤ R:= by
  obtain ⟨r,hr⟩:= x.property
  obtain ⟨s,hs⟩:= y.property
  refine ⟨max r 0 * max s 0,fun i => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul (le_max_of_le_left (hr i)) (le_max_of_le_left (hs i))
    (norm_nonneg _) (le_max_right _ _)
def zCd (U:Ultrafilter I) (x y:zCa E):ℝ:=
  Classical.choose (zCb U (fun i => (inner ℝ (x.val i) (y.val i)))
    (let ⟨R,hR⟩:= zCc E x y; ⟨R,Eventually.of_forall hR⟩))
lemma zCe (U:Ultrafilter I) (x y:zCa E):
    Tendsto (fun i => (inner ℝ (x.val i) (y.val i))) (U:Filter I) (𝓝 (zCd E U x y)):= by
  unfold zCd
  exact (zCb U (fun i => inner ℝ (x.val i) (y.val i))
    (let ⟨R,hR⟩:= zCc E x y; ⟨R,Eventually.of_forall hR⟩)).choose_spec
lemma zCf (U:Ultrafilter I) (x y:zCa E):
    zCd E U x y = zCd E U y x:= by
  apply tendsto_nhds_unique (zCe E U x y)
  simpa only [real_inner_comm] using zCe E U y x
lemma zCg (U:Ultrafilter I) (x:zCa E):
    0 ≤ zCd E U x x:=
  ge_of_tendsto' (zCe E U x x) (fun _ => real_inner_self_nonneg)
lemma zCh (U:Ultrafilter I) (x y z:zCa E):
    zCd E U (x+y) z = zCd E U x z + zCd E U y z:= by
  apply tendsto_nhds_unique (zCe E U (x+y) z)
  have h:= (zCe E U x z).add (zCe E U y z)
  convert h using 1
  funext i
  change inner ℝ (x.val i + y.val i) (z.val i) = _
  exact inner_add_left _ _ _
lemma zCi (U:Ultrafilter I) (c:ℝ) (x y:zCa E):
    zCd E U (c • x) y = c * zCd E U x y:= by
  apply tendsto_nhds_unique (zCe E U (c • x) y)
  have h:= (tendsto_const_nhds (x:= c)).mul (zCe E U x y)
  convert h using 1
  funext i
  change inner ℝ (c • x.val i) (y.val i) = _
  exact real_inner_smul_left _ _ _
abbrev zCj (U:Ultrafilter I):
    PreInnerProductSpace.Core ℝ (zCa E) where
  inner:= zCd E U
  conj_inner_symm x y:= zCf E U y x
  re_inner_nonneg x:= zCg E U x
  add_left:= zCh E U
  smul_left x y c:= zCi E U c x y
end Green17.zAA
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.zAA
variable {I:Type} (E:I → Type)
variable [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
def zCk (_U:Ultrafilter I):Type _:= ↥(zCa E)
instance (U:Ultrafilter I):AddCommGroup (zCk E U):=
  inferInstanceAs (AddCommGroup (zCa E))
instance (U:Ultrafilter I):Module ℝ (zCk E U):=
  inferInstanceAs (Module ℝ (zCa E))
abbrev zCn (U:Ultrafilter I):
    PreInnerProductSpace.Core ℝ (zCk E U):=
  zCj E U
instance (U:Ultrafilter I):SeminormedAddCommGroup (zCk E U):=
  letI:PreInnerProductSpace.Core ℝ (zCk E U):= zCn E U
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:= ℝ)
instance (U:Ultrafilter I):InnerProductSpace ℝ (zCk E U):=
  InnerProductSpace.ofCore (zCn E U)
def zCq (U:Ultrafilter I):zCa E →ₗ[ℝ] zCk E U:=
  LinearMap.id
@[simp] theorem zCr (U:Ultrafilter I) (x y:zCa E):
    ⟪zCq E U x,zCq E U y⟫_ℝ = zCd E U x y:= rfl
abbrev zCs (U:Ultrafilter I):=
  UniformSpace.Completion (SeparationQuotient (zCk E U))
def zCt (U:Ultrafilter I) (x:zCa E):
    zCs E U:=
  let z:SeparationQuotient (zCk E U):= SeparationQuotient.mk (zCq E U x)
  z
lemma zCu (U:Ultrafilter I) (x y:zCa E):
    ⟪zCt E U x,zCt E U y⟫_ℝ = zCd E U x y:= by
  rw [zCt,zCt,UniformSpace.Completion.inner_coe,
    SeparationQuotient.inner_mk_mk,zCr]
lemma zCv (U:Ultrafilter I) (x y:zCa E):
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℝ) (U:Filter I)
      (𝓝 ⟪zCt E U x,zCt E U y⟫_ℝ):= by
  rw [zCu]
  exact zCe E U x y
lemma zCw (U:Ultrafilter I) (x:zCa E):
    Tendsto (fun i => ‖x.val i‖) (U:Filter I) (𝓝 ‖zCt E U x‖):= by
  have h:= (Real.continuous_sqrt.continuousAt.tendsto.comp (zCv E U x x))
  have he:Real.sqrt (inner ℝ (zCt E U x) (zCt E U x)) =
      ‖zCt E U x‖:= (norm_eq_sqrt_real_inner (zCt E U x)).symm
  simpa only [Function.comp_def,he,real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using h
end Green17.zAA
end
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.zAA
variable {I:Type} (E F:I → Type)
variable [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
variable [∀i,NormedAddCommGroup (F i)] [∀i,InnerProductSpace ℝ (F i)]
variable (U:Ultrafilter I) (T:∀i,E i →L[ℝ] F i) (C:ℝ) (hC:∀i,‖T i‖ ≤ C)
def zCx:zCa E →ₗ[ℝ] zCa F where
  toFun x:= ⟨fun i => T i (x.val i),by
    obtain ⟨R,hR⟩:= x.property
    refine ⟨C * max R 0,fun i => ?_⟩
    apply ((T i).le_opNorm _).trans
    exact mul_le_mul (hC i) ((hR i).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC i))⟩
  map_add' x y:= by ext i; exact map_add (T i) _ _
  map_smul' c x:= by ext i; exact map_smul (T i) _ _
lemma zCy (x:zCa E):
    ‖zCt F U (zCx E F T C hC x)‖ ≤ C * ‖zCt E U x‖:= by
  apply le_of_tendsto_of_tendsto (zCw F U _)
    ((tendsto_const_nhds (x:= C)).mul (zCw E U x))
  refine Eventually.of_forall fun i => ?_
  change ‖T i (x.val i)‖ ≤ C * ‖x.val i‖
  exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))
@[simp] theorem zCz (x:zCa E):
    ‖zCt E U x‖ = ‖zCq E U x‖:= by
  change ‖((SeparationQuotient.mk (zCq E U x):
      SeparationQuotient (zCk E U)):zCs E U)‖ = _
  simp
def zC0:zCk E U →L[ℝ] zCk F U:=
  ((zCq F U).comp ((zCx E F T C hC).comp
    (show zCk E U →ₗ[ℝ] zCa E from LinearMap.id))).mkContinuous C <|
    fun x => by
      let y:zCa E:= x
      change ‖zCq F U (zCx E F T C hC y)‖ ≤ C * ‖zCq E U y‖
      rw [← zCz F U,← zCz E U]
      exact zCy E F U T C hC y
def zC1:
    SeparationQuotient (zCk E U) →L[ℝ] SeparationQuotient (zCk F U):=
  SeparationQuotient.liftCLM
    ((SeparationQuotient.mkCLM ℝ (zCk F U)).comp (zC0 E F U T C hC))
    (fun _ _ h => (h.map (by fun_prop)).eq)
def zC2:zCs E U →L[ℝ] zCs F U:=
  (zC1 E F U T C hC).completion
lemma zC3 (x:zCa E):
    zC2 E F U T C hC (zCt E U x) =
      zCt F U (zCx E F T C hC x):= by
  unfold zC2 zCt
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl
lemma zC4 (x:zCa E) (y:zCa F):
    Tendsto (fun i => ⟪T i (x.val i),y.val i⟫_ℝ) (U:Filter I)
      (𝓝 ⟪zC2 E F U T C hC (zCt E U x),zCt F U y⟫_ℝ):= by
  rw [zC3]
  exact zCv F U _ y
end Green17.zAA
end
section
open Set Filter
open scoped InnerProductSpace Topology
namespace Green17.zAA
variable {I:Type} (E F:I → Type)
variable [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
variable [∀i,NormedAddCommGroup (F i)] [∀i,InnerProductSpace ℝ (F i)]
lemma zC5 (U:Ultrafilter I):DenseRange (zCt E U):= by
  apply Dense.mono _ UniformSpace.Completion.denseRange_coe
  rintro _ ⟨q,rfl⟩
  obtain ⟨x,rfl⟩:= SeparationQuotient.surjective_mk q
  refine ⟨(show zCa E from x),?_⟩
  rfl
lemma zC6 (U:Ultrafilter I)
    (T:∀i,E i →L[ℝ] F i) (S:∀i,F i →L[ℝ] E i)
    (C C':ℝ) (hC:∀i,‖T i‖ ≤ C) (hC':∀i,‖S i‖ ≤ C')
    (h:∀i x y,⟪T i x,y⟫_ℝ = ⟪x,S i y⟫_ℝ)
    (x:zCs E U) (y:zCs F U):
    ⟪zC2 E F U T C hC x,y⟫_ℝ =
      ⟪x,zC2 F E U S C' hC' y⟫_ℝ:= by
  let A:= zC2 E F U T C hC
  let B:= zC2 F E U S C' hC'
  change ⟪A x,y⟫_ℝ = ⟪x,B y⟫_ℝ
  refine isClosed_property (e:= Prod.map (zCt E U) (zCt F U))
    ((zC5 E U).prodMap (zC5 F U))
    (p:= fun q => ⟪A q.1,q.2⟫_ℝ = ⟪q.1,B q.2⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (x,y)
  rintro ⟨a,b⟩
  change ⟪A (zCt E U a),zCt F U b⟫_ℝ =
    ⟪zCt E U a,B (zCt F U b)⟫_ℝ
  have h₁:= zC4 E F U T C hC a b
  have h₂:= zC4 F E U S C' hC' b a
  have hseq:(fun i => ⟪T i (a.val i),b.val i⟫_ℝ) =
      (fun i => ⟪S i (b.val i),a.val i⟫_ℝ):= by
    funext i
    rw [h,real_inner_comm]
  rw [hseq] at h₁
  exact (tendsto_nhds_unique h₁ h₂).trans ((real_inner_comm (zCt E U a) (B (zCt F U b))))
end Green17.zAA
end
section
open Filter
open scoped Topology
namespace Green17.zAA
variable {I:Type} (E:I → Type)
variable [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
def zC7 (U:Ultrafilter I):
    zCa E →ₗ[ℝ] zCs E U:=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    ((SeparationQuotient.mkCLM ℝ (zCk E U)).toLinearMap.comp (zCq E U))
@[simp] theorem zC8 (U:Ultrafilter I) (x:zCa E):
    zC7 E U x = zCt E U x:= rfl
lemma zC9 (U:Ultrafilter I) (x y:zCa E):
    Tendsto (fun i => dist (x.val i) (y.val i)) (U:Filter I)
      (𝓝 (dist (zCt E U x) (zCt E U y))):= by
  have h:= zCw E U (x-y)
  change Tendsto (fun i => ‖x.val i - y.val i‖) (U:Filter I)
    (𝓝 ‖zCt E U (x-y)‖) at h
  rw [show zCt E U (x-y) = zCt E U x - zCt E U y from
    (map_sub (zC7 E U) x y)] at h
  simpa only [dist_eq_norm] using h
end Green17.zAA
end
section
open Filter Set
open scoped Topology
namespace Green17.zAA
variable (E:ℕ → Type)
variable [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
lemma zDA (U:Ultrafilter ℕ) (hfree:(U:Filter ℕ) ≤ atTop):
    Function.Surjective (zCt E U):= by
  classical
  intro v
  let r (k:ℕ):ℝ:= 1/(k+1)
  have hr (k:ℕ):0 < r k:= by dsimp [r]; positivity
  have hrmono {j k:ℕ} (h:j ≤ k):r k ≤ r j:= by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  obtain ⟨b,hb⟩:= Classical.axiomOfChoice (fun k:ℕ =>
      Metric.mem_closure_iff.mp (zC5 E U v) (r k) (hr k))
  obtain ⟨x,hx⟩:= Classical.axiomOfChoice (fun k => (hb k).1)
  have hnear (k:ℕ):dist (zCt E U (x k)) v < r k:= by
    rw [hx]
    rw [dist_comm (b k) v]
    exact (hb k).2
  obtain ⟨R0,hR0⟩:= (x 0).property
  let R:= max R0 (‖v‖+2)
  let good (i k:ℕ):Prop:= k = 0 ∨
    (‖(x k).val i‖ ≤ R ∧∀j < k,dist ((x k).val i) ((x j).val i) ≤ 3 * r j)
  let cand (i:ℕ):= (Finset.range (i+1)).filter (good i)
  have hnon (i:ℕ):(cand i).Nonempty:= ⟨0,by simp [cand,good]⟩
  let K (i:ℕ):= (cand i).max' (hnon i)
  have hKg (i:ℕ):good i (K i):=
    (Finset.mem_filter.mp (Finset.max'_mem (cand i) (hnon i))).2
  have hgood (k:ℕ):∀ᶠ i in (U:Filter ℕ),good i k:= by
    have hnormlim:‖zCt E U (x k)‖ < R:= by
      have h1:= norm_le_norm_sub_add (zCt E U (x k)) v
      rw [← dist_eq_norm] at h1
      have hk:= (hnear k).trans_le (hrmono (Nat.zero_le k))
      have hr0:r 0 = 1:= by simp [r]
      rw [hr0] at hk
      exact (show ‖zCt E U (x k)‖ < ‖v‖+2 by linarith).trans_le (le_max_right _ _)
    have hdistlim (j:ℕ) (hjk:j < k):
        dist (zCt E U (x k)) (zCt E U (x j)) < 3*r j:= by
      have h1:= dist_triangle_right (zCt E U (x k)) (zCt E U (x j)) v
      have hj:= hnear j
      have hk:= (hnear k).trans_le (hrmono hjk.le)
      linarith [hr j]
    have hd:∀ᶠ i in (U:Filter ℕ),∀j ∈ Finset.range k,
        dist ((x k).val i) ((x j).val i) < 3*r j:=
      (eventually_all_finset _).mpr fun j hj =>
        (zC9 E U (x k) (x j)).eventually_lt_const
          (hdistlim j (Finset.mem_range.mp hj))
    filter_upwards [(zCw E U (x k)).eventually_lt_const hnormlim,hd] with i hn hd
    exact Or.inr ⟨hn.le,fun j hj => (hd j (Finset.mem_range.mpr hj)).le⟩
  have hK (k:ℕ):∀ᶠ i in (U:Filter ℕ),k ≤ K i:= by
    filter_upwards [hgood k,hfree (eventually_ge_atTop k)] with i hi hk
    apply (cand i).le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hi⟩
  let y:zCa E:= ⟨fun i => (x (K i)).val i,⟨R,fun i => by
    change ‖(x (K i)).val i‖ ≤ R
    rcases hKg i with h0|h1
    · rw [h0]
      exact (hR0 i).trans (le_max_left _ _)
    · exact h1.1⟩⟩
  refine ⟨y,?_⟩
  have hd (j:ℕ):dist (zCt E U y) (zCt E U (x j)) ≤ 3*r j:= by
    apply le_of_tendsto (zC9 E U y (x j))
    filter_upwards [hK (j+1)] with i hi
    rcases hKg i with h0|h1
    · omega
    · exact h1.2 j (by omega)
  have ht (j:ℕ):dist (zCt E U y) v ≤ 4*r j:= by
    calc
      _ ≤ dist (zCt E U y) (zCt E U (x j)) +
          dist (zCt E U (x j)) v:= dist_triangle _ _ _
      _ ≤ 4*r j:= by linarith [hd j,(hnear j).le]
  have hr0:Tendsto (fun j => 4 * r j) atTop (𝓝 (0:ℝ)):= by
    simpa only [mul_zero] using (tendsto_const_nhds (x:= (4:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hr0 ht) dist_nonneg)
end Green17.zAA
end
section
open Set
open scoped InnerProductSpace
namespace Green17.zAA
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def zDB (S:Set H):Submodule ℝ H:=
  (Submodule.span ℝ S).topologicalClosure
lemma zDC (S:Set H) (x:H):
∃d ∈ zDB S,∃p ∈ (zDB S)ᗮ,x = d+p:= by
  let D:= zDB S
  have hD:IsClosed (D:Set H):= by
    change IsClosed ((Submodule.span ℝ S).topologicalClosure:Set H)
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  let:CompleteSpace D:= hD.completeSpace_coe
  exact D.exists_add_mem_mem_orthogonal x
omit [CompleteSpace H] in
lemma zDD (S:Set H) {x p:H}
    (hp:p ∈ (zDB S)ᗮ) (hx:x ∈ S):⟪x,p⟫_ℝ = 0:= by
  exact ((zDB S).mem_orthogonal p).mp hp x
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))
end Green17.zAA
end
section
open WithLp Filter
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {ι:Type} [Fintype ι] {p q:ℕ}
def zDE (d:ℕ):Submodule ℝ (EuclideanSpace ℝ (Fin d → ι)) where
  carrier:= {a | zBV a.ofLp}
  zero_mem':= by intro _ _; rfl
  add_mem':= by
    intro a b ha hb u σ
    change a.ofLp (u ∘ σ) + b.ofLp (u ∘ σ) = a.ofLp u + b.ofLp u
    rw [ha u σ,hb u σ]
  smul_mem':= by
    intro c a ha u σ
    change c * a.ofLp (u ∘ σ) = c * a.ofLp u
    rw [ha u σ]
def zDF [DecidableEq ι]
    (a:zDE (ι:= ι) p) (b:zDE (ι:= ι) q):
    zDE (ι:= ι) (p+q):=
  ⟨toLp 2 (zB7 (zB2 a.val.ofLp b.val.ofLp)),zB8 _⟩
lemma zDG (a:(Fin p → ι) → ℝ) (b:(Fin q → ι) → ℝ):
    zBt (zB2 a b) = zBt a * zBt b:= by
  unfold zBt
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul_sum]
  congr 1
  calc
    _ = ∑ uv:(Fin p → ι) × (Fin q → ι),(a uv.1)^2 * (b uv.2)^2:= by
      let e:= zBp (ι:= ι) (d:= p) (e:= q)
      symm
      apply Fintype.sum_equiv e
      intro u
      simp [zB2,e,mul_pow]
    _ = _:= Fintype.sum_prod_type _
lemma zDH [DecidableEq ι] (a:zDE (ι:= ι) p)
    (b:zDE (ι:= ι) q):
    ‖zDF a b‖ ≤ ‖a‖*‖b‖:= by
  change ‖toLp 2 (zB7 (zB2 a.val.ofLp b.val.ofLp))‖ ≤ ‖a.val‖*‖b.val‖
  rw [← zCW]
  refine (zCD _).trans ?_
  rw [zDG,zCW,zCW]
section Varying
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
abbrev zDI (U:Ultrafilter I) (d:ℕ):=
  zAA.zCs (fun i => zDE (ι:= ιs i) d) U
def zDJ
    (a:zAA.zCa (fun i => zDE (ι:= ιs i) p))
    (b:zAA.zCa (fun i => zDE (ι:= ιs i) q)):
    zAA.zCa (fun i => zDE (ι:= ιs i) (p+q)):=
  ⟨fun i => zDF (a.val i) (b.val i),by
    obtain ⟨M,hM⟩:= a.property
    obtain ⟨N,hN⟩:= b.property
    refine ⟨max M 0*max N 0,fun i => (zDH _ _).trans ?_⟩
    exact mul_le_mul ((hM i).trans (le_max_left _ _)) ((hN i).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)⟩
def zDK (U:Ultrafilter I) (d:ℕ):Set (zDI ιs U d):=
  {v |∃(p q:ℕ) (hd:p+q = d),0 < p ∧ 0 < q ∧
∃(a:zAA.zCa (fun i => zDE (ι:= ιs i) p))
      (b:zAA.zCa (fun i => zDE (ι:= ιs i) q)),
      v = hd ▸ zAA.zCt _ U (zDJ ιs a b)}
lemma zDL (U:Ultrafilter I) (d:ℕ) (v:zDI ιs U d):
∃x ∈ zAA.zDB (zDK ιs U d),
∃y ∈ (zAA.zDB (zDK ιs U d))ᗮ,
      v = x+y:= zAA.zDC _ _
end Varying
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
open Green17.Flattening
variable {A B:Type}
def zDM (M:Matrix B A ℝ) (d:ℕ):
    Matrix (Fin d → B) (Fin d → A) ℝ:=
  fun u v => ∏ j,M (u j) (v j)
@[simp] theorem zDN (M:Matrix B A ℝ) (d:ℕ):
    (zDM M d).transpose = zDM M.transpose d:= rfl
lemma zDO (M:Matrix B A ℝ) {d:ℕ}
    (u:Fin d → B) (v:Fin d → A) (τ:Equiv.Perm (Fin d)):
    zDM M d (u ∘ τ) (v ∘ τ) = zDM M d u v:= by
  unfold zDM
  exact Fintype.prod_equiv τ (fun j => M ((u ∘ τ) j) ((v ∘ τ) j))
    (fun j => M (u j) (v j)) (fun _ => rfl)
lemma zDP (M:Matrix B A ℝ) (p q:ℕ)
    (u:(Fin p → B) × (Fin q → B)) (v:(Fin p → A) × (Fin q → A)):
    zDM M (p+q) (zBp u) (zBp v) =
      zDM M p u.1 v.1 * zDM M q u.2 v.2:= by
  unfold zDM
  rw [Fin.prod_univ_add]
  simp [zBp,zBo,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
lemma zDQ (M:Matrix B A ℝ) (p q:ℕ):
    zDM M (p+q) =
      zCQ zBp.symm zBp.symm
        (zCF (zDM M p) (zDM M q)):= by
  ext u v
  obtain ⟨u,rfl⟩:= zBp.surjective u
  obtain ⟨v,rfl⟩:= zBp.surjective v
  simpa [zCQ,zCF] using zDP M p q u v
variable [Fintype A] [Fintype B] [DecidableEq A]
lemma zDR (M:Matrix B A ℝ) {d:ℕ}
    {a:(Fin d → A) → ℝ} (ha:zBV a):zBV (zDM M d *ᵥ a):= by
  intro u τ
  simp only [Matrix.mulVec,dotProduct]
  apply (Fintype.sum_equiv (zB9 τ).symm _ _ ?_)
  intro w
  let v:= (zB9 τ).symm w
  have hv:v ∘ τ = w:= (zB9 τ).apply_symm_apply w
  rw [show w = v ∘ τ from hv.symm,zDO,ha]
  simp only [show v ∘ τ = zB9 τ v from rfl,Equiv.symm_apply_apply]
lemma zDS (M:Matrix B A ℝ) (d:ℕ):
    ‖zDM M d‖ ≤ ‖M‖^d:= by
  induction d with
  | zero =>
    rw [pow_zero]
    apply zCP _ zero_le_one
    let:Unique (Fin 0 → A):= Pi.uniqueOfIsEmpty (fun _:Fin 0 => A)
    let:Unique (Fin 0 → B):= Pi.uniqueOfIsEmpty (fun _:Fin 0 => B)
    intro x
    simp [zDM,Matrix.mulVec,dotProduct,Fintype.sum_unique]
  | succ d ih =>
    rw [zDQ,pow_succ]
    have h1:‖zDM M 1‖ = ‖M‖:= by
      let a:(Fin 1 → B) ≃ B:= Equiv.funUnique (Fin 1) B
      let b:(Fin 1 → A) ≃ A:= Equiv.funUnique (Fin 1) A
      have h:zDM M 1 = zCQ a b M:= by
        ext x y
        simp [zDM,zCQ,a,b,Fin.prod_univ_one]
      rw [h,zCS]
    exact (zCR _ _ _).trans <|
      (zCJ _ _).trans (by rw [h1]; gcongr)
end Green17.SymmetricChaos
end
section
open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open Green17.Flattening
def zDT {X J ι:Type} [Fintype J] (tag:X → J)
    (F:(j:J) → ({x // tag x = j} → ι) → ℝ) (z:X → ι):ℝ:=
  ∏ j,F j (fun x => z x.val)
end Green17.SymmetricChaos
end
section
open Filter Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zDU {C:Type} [Fintype C] [DecidableEq C]
    (M:Matrix C B ℝ) (N:Matrix B A ℝ) (d:ℕ):
    zDM (M*N) d = zDM M d * zDM N d:= by
  ext u w
  change (∏ j,∑ v,M (u j) v * N v (w j)) =
    ∑ v:Fin d → B,zDM M d u v * zDM N d v w
  rw [Fintype.prod_sum]
  simp only [zDM,Finset.prod_mul_distrib]
lemma zDV (d:ℕ):
    zDM (1:Matrix A A ℝ) d = (1:Matrix (Fin d → A) (Fin d → A) ℝ):= by
  classical
  ext u v
  simp only [zDM,Matrix.one_apply]
  by_cases h:u = v
  · subst v
    simp
  · obtain ⟨j,hj⟩:∃j,u j ≠ v j:= by
      by_contra! ht
      exact h (funext ht)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
lemma zDW {C:Type} [Fintype C] [DecidableEq C]
    (M:Matrix C A ℝ) (N:Matrix C B ℝ) (d:ℕ)
    (a:(Fin d → A) → ℝ) (b:(Fin d → B) → ℝ):
    (zDM M d *ᵥ a) ⬝ᵥ (zDM N d *ᵥ b) =
      a ⬝ᵥ (zDM (Mᵀ*N) d *ᵥ b):= by
  rw [dotProduct_comm (zDM M d *ᵥ a) (zDM N d *ᵥ b)]
  rw [← dotProduct_transpose_mulVec (zDM M d) a (zDM N d *ᵥ b)]
  rw [zDN,mulVec_mulVec,← zDU]
lemma zDX (M:Matrix B A ℝ) (d:ℕ)
    (a:(Fin d → A) → ℝ):
    zBt (zDM M d *ᵥ a) ≤ ‖M‖^d * zBt a:= by
  have h:= Green17.Flattening.zCG (zDM M d) a
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (zDS M d) (Real.sqrt_nonneg _)
end Green17.SymmetricChaos
end
section
open Matrix MeasureTheory
namespace Green17.PhaseHaar
open Green17
def zDY (j:Fin 3):
    Matrix zAX (Fin 2) ℝ:=
  fun a k => Real.sqrt ((zAa:Measure zAX).real {a}) *
    zAN k.succ (a.val j)
lemma zDZ (j:Fin 3) (g:Fin 3 → ℝ):
    (∑ a:zAX,
      (zAa:Measure zAX).real {a} * g (a.val j)) =
      ∑ b,zAK b * g b:= by
  classical
  let u:= fun a:zAX =>
    (zAa:Measure zAX).real {a}
  change (∑ a,u a * g (a.val j)) = _
  calc
    _ = ∑ a:zAX,∑ b:Fin 3,(if a.val j = b then u a else 0) * g b:= by
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
    _ = ∑ b:Fin 3,(∑ a:zAX,if a.val j = b then u a else 0) * g b:= by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _:= by simp_rw [u,zAc]
lemma zDa (j l:Fin 3) (k m:Fin 2):
    ((zDY j)ᵀ * zDY l) k m =
      ∑ a:zAX,
        (zAa:Measure zAX).real {a} *
          (zAN k.succ (a.val j) * zAN m.succ (a.val l)):= by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.transpose_apply]
  unfold zDY
  let v:= (zAa:Measure zAX).real {a}
  have hv:0 ≤ v:= measureReal_nonneg
  have h:(Real.sqrt v)^2 = v:= Real.sq_sqrt hv
  change (Real.sqrt v * _) * (Real.sqrt v * _) = v * _
  calc
    _ = (Real.sqrt v)^2 *
        (zAN k.succ (a.val j) * zAN m.succ (a.val l)):= by ring
    _ = _:= by rw [h]
lemma zDb (j:Fin 3):
    (zDY j)ᵀ * zDY j = 1:= by
  classical
  ext k m
  rw [zDa,zDZ j
    (fun x => zAN k.succ x * zAN m.succ x),
    zAO,Matrix.one_apply]
  by_cases hm:k=m
  · subst m
    simp
  · have hs:k.succ ≠ m.succ:= fun h => hm (Fin.succ_injective _ h)
    simp [hm,hs]
end Green17.PhaseHaar
end
section
namespace Green17.PhaseHaar
def zDc (s:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  fun a b => if a = b then 1/2 else if a = 0 then s else -s
lemma zDd (s:ℝ) (hs:s^2 = 3/4):
    zDc s ^ 3 = -(1:Matrix (Fin 2) (Fin 2) ℝ):= by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num +decide [pow_succ,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,zDc] <;>
    nlinarith [congrArg (fun z:ℝ => z * s) hs]
lemma zDe (s:ℝ) (hs:s^2 = 3/4):
    zDc s ^ 6 = 1:= by
  rw [show (6:ℕ) = 3*2 from rfl,pow_mul,zDd _ hs]
  simp
lemma zDf (s:ℝ) (hs:s^2 = 3/4):
    (zDc s).transpose * zDc s = 1:= by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num +decide [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,zDc] <;> nlinarith
lemma zDg (s:ℝ) (hs:s^2 = 3/4):
    (zDc s).transpose = zDc s ^ 5:= by
  calc
    _ = (zDc s).transpose * zDc s ^ 6:= by rw [zDe _ hs,mul_one]
    _ = _:= by rw [show (6:ℕ) = 5 + 1 by decide,pow_succ',← mul_assoc,
      zDf _ hs,one_mul]
def zDh (a b:ℝ) (k:Fin 2) (x:Fin 3):ℝ:=
  if k = 0 then if x = 0 then a else if x = 1 then -a else 0
  else if x = 2 then -2*b else b
set_option maxHeartbeats 1000000 in
lemma zDi (a b:ℝ) (ha:a^2 = 3/2) (hb:b^2 = 1/2)
    (j l:Fin 3) (k m:Fin 2):
    (∑ x:Fin 3,(1/6:ℝ) *
      (zDh a b k x * zDh a b m x +
        zDh a b k (x+j) * zDh a b m (x+l))) =
      (if j = l then (1:Matrix (Fin 2) (Fin 2) ℝ) else
        (1/2:ℝ) • (if l = j+1 then zDc (a*b) else (zDc (a*b)).transpose)) k m:= by
  fin_cases j <;> fin_cases l <;> fin_cases k <;> fin_cases m <;>
    norm_num +decide [Fin.sum_univ_three,zDh,zDc,Matrix.one_apply,
      Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] <;> nlinarith
end Green17.PhaseHaar
end
section
open Matrix MeasureTheory
namespace Green17.PhaseHaar
open Green17
def zDj:Matrix (Fin 2) (Fin 2) ℝ:=
  zDc (zAL * zAM)
lemma zDk:
    (zAL * zAM)^2 = (3:ℝ)/4:= by
  have ha:zAL^2 = 3/2:= Real.sq_sqrt (by norm_num)
  have hb:zAM^2 = 1/2:= Real.sq_sqrt (by norm_num)
  rw [mul_pow,ha,hb]
  norm_num
lemma zDl:zDjᵀ = zDj ^ 5:=
  zDg _ zDk
lemma zDm:zDjᵀ * zDj = 1:=
  zDf _ zDk
lemma zDn (k:Fin 2) (x:Fin 3):
    zAN k.succ x = zDh zAL zAM k x:= by
  fin_cases k <;> fin_cases x <;> norm_num +decide [zAN,zDh]
lemma zDo (j l:Fin 3):
    (zDY j)ᵀ * zDY l =
      if j = l then 1 else (1/2:ℝ) •
        (if l = j+1 then zDj else zDjᵀ):= by
  classical
  ext k m
  rw [zDa]
  simp only [zAb,zDn]
  let w:Fin 2 → Fin 3 → ℝ:= zDh zAL zAM
  change (∑ a:zAX,(1/6:ℝ) *
      (w k (a.val j) * w m (a.val l))) = _
  have he:(∑ a:zAX,(1/6:ℝ) *
      (w k (a.val j) * w m (a.val l))) =
      ∑ a:zAS,(1/6:ℝ) * (w k (zAT j a) * w m (zAT l a)):=
    Fintype.sum_equiv zAZ.symm _ _ fun a => by
      have h (i:Fin 3):zAT i (zAZ.symm a) = a.val i:=
        congrArg (fun t:zAX => t.val i)
          (zAZ.apply_symm_apply a)
      rw [h j,h l]
  rw [he,Fintype.sum_prod_type]
  have hb:(∑ x:Fin 3,∑ b:Bool,(1/6:ℝ) *
      (w k (zAT j (x,b)) * w m (zAT l (x,b)))) =
      ∑ x:Fin 3,(1/6:ℝ) *
        (w k x * w m x + w k (x+j) * w m (x+l)):= by
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fintype.sum_bool,zAT,Bool.false_eq_true,ite_false,ite_true,add_zero,mul_add]
    ring
  rw [hb]
  exact zDi zAL zAM
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) j l k m
end Green17.PhaseHaar
end
section
open Matrix
namespace Green17.PhaseHaar
variable {S A B C:Type} [DecidableEq S]
def zDp (M:Matrix B A ℝ):Matrix (S × B) (S × A) ℝ:=
  fun b a => if b.1 = a.1 then M b.2 a.2 else 0
lemma zDq (M:Matrix B A ℝ):
    (zDp (S:= S) M)ᵀ = zDp Mᵀ:= by
  ext a b
  simp [zDp,eq_comm]
lemma zDr [DecidableEq A]:zDp (S:= S) (1:Matrix A A ℝ) = 1:= by
  ext b a
  rcases b with ⟨s,b⟩
  rcases a with ⟨t,a⟩
  by_cases h:s=t <;> simp [zDp,Matrix.one_apply,h]
lemma zDs [Fintype S] [Fintype B] (M:Matrix C B ℝ) (N:Matrix B A ℝ):
    zDp (S:= S) (M*N) = zDp (S:= S) M * zDp (S:= S) N:= by
  classical
  ext c a
  rcases c with ⟨s,c⟩
  rcases a with ⟨t,a⟩
  erw [Matrix.mul_apply,Fintype.sum_prod_type]
  unfold zDp
  change (if s=t then (M*N) c a else 0) =
    ∑ r:S,∑ b:B,(if s=r then M c b else 0) * (if r=t then N b a else 0)
  by_cases h:s=t
  · subst t
    rw [if_pos rfl,Matrix.mul_apply,Finset.sum_eq_single s]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr:s=r
    · subst r
      simp [h]
    · simp [hr]
lemma zDt (c:ℝ) (M:Matrix B A ℝ):
    zDp (S:= S) (c • M) = c • zDp M:= by
  ext a b
  by_cases h:a.1=b.1 <;> simp [zDp,h]
lemma zDu [Fintype S] [Fintype A] [DecidableEq A]
    (M:Matrix A A ℝ) (k:ℕ):
    zDp (S:= S) (M^k) = (zDp M)^k:= by
  induction k with
  | zero => simpa only [pow_zero] using (zDr (S:= S) (A:= A))
  | succ k ih => erw [pow_succ,pow_succ,zDs,ih] <;> rfl
def zDv (S:Type) [DecidableEq S] (j:Fin 3):
    Matrix (S × zAX) (S × Fin 2) ℝ:=
  zDp (zDY j)
lemma zDw [Fintype S] (j:Fin 3):
    (zDv S j)ᵀ * zDv S j = 1:= by
  unfold zDv
  erw [zDq,← zDs,zDb,zDr]
lemma zDx [Fintype S] (j l:Fin 3):
    (zDv S j)ᵀ * zDv S l =
      if j=l then 1 else (1/2:ℝ) •
        (if l=j+1 then zDp zDj else (zDp zDj)ᵀ):= by
  unfold zDv
  erw [zDq,← zDs,zDo]
  by_cases h:j=l
  · simp [h,zDr]
  by_cases g:l=j+1
  · simp [h,g,zDt]
  · simp [h,g,zDt,zDq]
end Green17.PhaseHaar
end
section
open WithLp Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {J:Type} [Fintype J] [DecidableEq J] {q d:ℕ}
lemma zDy
    {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)]
    (U:Ultrafilter I) {D:ℕ}
    (A B:zAA.zCa (fun i => zDE (ι:= ιs i) D)):
    Tendsto (fun i => (D.factorial:ℝ) *
      ∑ w,(A.val i).val.ofLp w * (B.val i).val.ofLp w) (U:Filter I)
      (𝓝 ((D.factorial:ℝ) * ⟪zAA.zCt _ U A,zAA.zCt _ U B⟫_ℝ)):= by
  have h:= (zAA.zCv _ U A B).const_mul (D.factorial:ℝ)
  convert h using 1
  funext i
  congr 1
  change (∑ w,(A.val i).val.ofLp w * (B.val i).val.ofLp w) =
    ⟪(A.val i).val,(B.val i).val⟫_ℝ
  rw [PiLp.inner_apply]
  simp [Real.inner_apply,mul_comm]
lemma zDz {ι:Type} [Fintype ι] [DecidableEq ι]
    {D:ℕ} (hD:0 < D) (A:(Fin D → ι) → ℝ):
    (∫ x,chaos A x ∂HermiteProduct.std ι) = 0:= by
  have hf:= zBn (Nat.ne_of_gt hD) A
    (fun _:Fin 0 → ι => (1:ℝ))
  calc
    _ = ∫ x,chaos A x * chaos (d:= 0) (fun _:Fin 0 → ι => (1:ℝ)) x
      ∂HermiteProduct.std ι:= by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change chaos A x = chaos A x * chaos (d:= 0) (fun _:Fin 0 → ι => (1:ℝ)) x
        rw [zB4,mul_one]
    _ = _:= hf
end Green17.SymmetricChaos
end
section
open MeasureTheory
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d:ℕ}
lemma zD0 (A:(Fin d → ι) → ℝ):
    (zBy A:(ι → ℝ) → ℝ) =ᵐ[std ι] chaos A:=
  (zBx A).coeFn_toLp
lemma zD1:zBy (0:(Fin d → ι) → ℝ) = 0:= by
  apply Lp.ext
  filter_upwards [zD0 (0:(Fin d → ι) → ℝ),Lp.coeFn_zero ℝ 2 (std ι)] with x hx h0
  rw [hx,h0]
  simp [chaos]
lemma zD2 (A B:(Fin d → ι) → ℝ):
    zBy (A+B) = zBy A + zBy B:= by
  apply Lp.ext
  filter_upwards [zD0 (A+B),zD0 A,
    zD0 B,Lp.coeFn_add (zBy A) (zBy B)] with x h₀ h₁ h₂ h₃
  rw [h₀,h₃,Pi.add_apply,h₁,h₂]
  simp only [chaos,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma zD3 (a:ℝ) (A:(Fin d → ι) → ℝ):
    zBy (a • A) = a • zBy A:= by
  apply Lp.ext
  filter_upwards [zD0 (a • A),zD0 A,
    Lp.coeFn_smul a (zBy A)] with x h₀ h₁ h₂
  rw [h₀,h₂,Pi.smul_apply,h₁]
  simp only [chaos,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
lemma zD4 {T:Type} (s:Finset T) (A:T → (Fin d → ι) → ℝ):
    zBy (∑ t ∈ s,A t) = ∑ t ∈ s,zBy (A t):= by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zD1 (ι:= ι) (d:= d))
  | @insert t s ht ih => rw [Finset.sum_insert ht,Finset.sum_insert ht,zD2,ih]
lemma zD5 {e:ℕ} (h:d=e) (A:(Fin d → ι) → ℝ):
    zBy (zBr h A) = zBy A:= by
  subst e
  rfl
end Green17.SymmetricChaos
end
section
open WithLp MeasureTheory
namespace Green17.SymmetricChaos
variable {J:Type} {ι:Type} {N M:ℕ}
lemma zD6 [Fintype ι] [DecidableEq ι]
    (T:(Fin N → ι) → ℝ) (σ:Equiv.Perm (Fin N)) (x:ι → ℝ):
    chaos (fun z => T (z ∘ σ)) x = chaos T x:= by
  unfold chaos
  calc
    _ = ∑ u,T (u ∘ σ) * HermiteProduct.raw (zBR (u ∘ σ)) x:= by
      apply Finset.sum_congr rfl
      intro u _
      rw [zBW]
    _ = _:= zCA (fun u => T u * HermiteProduct.raw (zBR u) x) σ
lemma zD7 [Fintype ι] [DecidableEq ι]
    (T:(Fin N → ι) → ℝ) (σ:Equiv.Perm (Fin N)):
    zBy (fun z => T (z ∘ σ)) = zBy T:= by
  apply Lp.ext
  filter_upwards [zD0 (fun z => T (z ∘ σ)),zD0 T]
    with x h₁ h₂
  rw [h₁,h₂,zD6]
lemma zD8 {X Y J:Type} {tag:X → J} {tag':Y → J}
    (h:∀j,{x // tag x = j} ≃ {y // tag' y = j}) (j:J)
    (x:{x // tag x = j}):
    Equiv.ofFiberEquiv h x.val = (h j x).val:= by
  rcases x with ⟨x,hx⟩
  subst j
  rfl
def zD9 [Fintype J]
    (tag:Fin N → J) (D:J → ℕ)
    (enum:∀j,Fin (D j) ≃ {x // tag x = j})
    (A:∀j,(Fin (D j) → ι) → ℝ):
    (Fin N → ι) → ℝ:=
  zDT tag (fun j z => A j (z ∘ enum j))
lemma zEA [Fintype J]
    (tag:Fin N → J) (tag':Fin M → J) (D:J → ℕ)
    (enum:∀j,Fin (D j) ≃ {x // tag x = j})
    (enum':∀j,Fin (D j) ≃ {x // tag' x = j})
    (A:∀j,(Fin (D j) → ι) → ℝ) (z:Fin M → ι):
    zD9 tag D enum A
      (z ∘ Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))) =
    zD9 tag' D enum' A z:= by
  unfold zD9 zDT
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (A j)
  funext k
  change z (Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j)) (enum j k).val) =
    z (enum' j k).val
  rw [zD8 (fun j => (enum j).symm.trans (enum' j)) j (enum j k)]
  simp
lemma zEB [Fintype J] [Fintype ι] [DecidableEq ι]
    (tag:Fin N → J) (tag':Fin M → J) (D:J → ℕ)
    (enum:∀j,Fin (D j) ≃ {x // tag x = j})
    (enum':∀j,Fin (D j) ≃ {x // tag' x = j})
    (A:∀j,(Fin (D j) → ι) → ℝ):
    zBy (zD9 tag D enum A) = zBy (zD9 tag' D enum' A):= by
  let e:= Equiv.ofFiberEquiv (fun j => (enum j).symm.trans (enum' j))
  have hn:N=M:= by simpa using (Fintype.card_congr e)
  subst M
  have h:(fun z => zD9 tag D enum A (z ∘ e)) =
      zD9 tag' D enum' A:= by
    funext z
    exact zEA tag tag' D enum enum' A z
  rw [← h,zD7]
end Green17.SymmetricChaos
end
section
open MeasureTheory
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J ι:Type} [Fintype J]
abbrev zEC (D:J → ℕ):= Fintype.card (Σ j,Fin (D j))
def zED (D:J → ℕ) (i:Fin (zEC D)):J:=
  ((Fintype.equivFin (Σ j,Fin (D j))).symm i).fst
def zEE (D:J → ℕ) (j:J):
    Fin (D j) ≃ {i // zED D i = j}:=
  let e:= Fintype.equivFin (Σ j,Fin (D j))
  Equiv.ofBijective (fun k => ⟨e ⟨j,k⟩,by
    change (e.symm (e ⟨j,k⟩)).fst = j
    rw [e.symm_apply_apply]⟩)
    ⟨by
      intro a b h
      have hs:= e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2,by
      intro x
      obtain ⟨⟨j',k⟩,hk⟩:= e.surjective x.val
      have hs:j' = j:= by
        have ht:= x.property
        change (e.symm x.val).fst = j at ht
        rwa [← hk,e.symm_apply_apply] at ht
      subst j'
      exact ⟨k,Subtype.ext hk⟩⟩
def zEF (D:J → ℕ)
    (A:∀j,(Fin (D j) → ι) → ℝ):(Fin (zEC D) → ι) → ℝ:=
  zD9 (zED D) D (zEE D) A
variable [Fintype ι] [DecidableEq ι]
def zEG (D:J → ℕ)
    (A:∀j,(Fin (D j) → ι) → ℝ):(ι → ℝ) →₂[std ι] ℝ:=
  zBy (zEF D A)
lemma zEH {N:ℕ} (tag:Fin N → J) (D:J → ℕ)
    (enum:∀j,Fin (D j) ≃ {x // tag x = j})
    (A:∀j,(Fin (D j) → ι) → ℝ):
    zBy (zD9 tag D enum A) = zEG D A:=
  zEB tag (zED D) D enum (zEE D) A
lemma zEI (D:J → ℕ) (A:∀j,(Fin (D j) → ι) → ℝ)
    (hpos:∃j,0 < D j):
    (∫ x,(zEG D A:(ι → ℝ) → ℝ) x ∂std ι) = 0:= by
  obtain ⟨j,hj⟩:= hpos
  have hd:0 < zEC D:= Fintype.card_pos_iff.mpr ⟨⟨j,⟨0,hj⟩⟩⟩
  exact (integral_congr_ae (zD0 _)).trans
    (zDz hd _)
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J K ι:Type} [Fintype J] [Fintype K] [Fintype ι] [DecidableEq ι]
lemma zEJ (e:J ≃ K) (D:J → ℕ)
    (A:∀j,(Fin (D j) → ι) → ℝ):
    zEG D A = zEG (fun k => D (e.symm k)) (fun k => A (e.symm k)):= by
  let tag:= zED D
  let t:Fin (zEC D) → K:= fun x => e (tag x)
  let f (k:K):{x // tag x = e.symm k} ≃ {x // t x = k}:=
    (Equiv.refl _).subtypeEquiv (fun x => by
      change tag x = e.symm k ↔ e (tag x) = k
      exact ⟨fun h => by rw [h,e.apply_symm_apply],fun h => e.injective (h.trans (e.apply_symm_apply k).symm)⟩)
  let enum (k:K):Fin (D (e.symm k)) ≃ {x // t x=k}:=
    (zEE D (e.symm k)).trans (f k)
  have h:zEF D A =
      zD9 t (fun k => D (e.symm k)) enum (fun k => A (e.symm k)):= by
    funext z
    unfold zEF zD9 zDT
    apply Fintype.prod_equiv e
    intro j
    have hk:e.symm (e j) = j:= e.symm_apply_apply j
    change A j (fun p => z (zEE D j p).val) =
      A (e.symm (e j)) (fun p => z (zEE D (e.symm (e j)) p).val)
    rw [hk]
  unfold zEG at ⊢
  rw [h]
  exact zEH t _ enum _
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J:Type}
def zEK (K:J → J → ℝ) (x:J → ℝ):List J → ℝ
  | [] => 1
  | a::L => x a * zEK K x L -
      ∑ j:Fin L.length,K a (L.get j) * zEK K x (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons,List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
@[simp] theorem zEL (K:J → J → ℝ) (x:J → ℝ):
    zEK K x [] = 1:= by rw [zEK]
lemma zEM (K:J → J → ℝ) (x:J → ℝ) (a:J) (L:List J):
    zEK K x (a::L) = x a * zEK K x L -
      ∑ j:Fin L.length,K a (L.get j) * zEK K x (L.eraseIdx j.val):= by
  rw [zEK]
lemma zEN (K:J → J → ℝ) (x:J → ℝ)
    (a:J) (L:List J):
    x a * zEK K x L = zEK K x (a::L) +
      ∑ j:Fin L.length,K a (L.get j) * zEK K x (L.eraseIdx j.val):= by
  rw [zEM]
  ring
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J:Type}
abbrev zEO (J:Type):= List (ℝ × List J)
def zEP (K:J → J → ℝ) (x:J → ℝ)
    (terms:zEO J):ℝ:=
  (terms.map (fun t => t.1 * zEK K x t.2)).sum
lemma zEQ (K:J → J → ℝ) (x:J → ℝ)
    (L R:zEO J):
    zEP K x (L++R) = zEP K x L + zEP K x R:= by
  simp [zEP]
def zER (K:J → J → ℝ) (a:J)
    (t:ℝ × List J):zEO J:=
  (t.1,a::t.2)::List.ofFn (fun i:Fin t.2.length =>
    (t.1 * K a (t.2.get i),t.2.eraseIdx i.val))
lemma zES (K:J → J → ℝ) (x:J → ℝ)
    (a:J) (t:ℝ × List J):
    zEP K x (zER K a t) =
      x a * (t.1 * zEK K x t.2):= by
  rcases t with ⟨c,L⟩
  unfold zEP zER
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn]
  rw [mul_left_comm (x a),zEN,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    change (c * K a (L.get i)) * zEK K x (L.eraseIdx i.val) = _
    exact mul_assoc _ _ _)
lemma zET (K:J → J → ℝ) (x:J → ℝ)
    (a:J) (L:zEO J):
    zEP K x (L.flatMap (zER K a)) =
      x a * zEP K x L:= by
  induction L with
  | nil => simp [zEP]
  | cons t L ih =>
    rw [List.flatMap_cons,zEQ,zES,ih]
    change _ = x a * (t.1 * zEK K x t.2 + zEP K x L)
    rw [mul_add]
def zEU (K:J → J → ℝ):List J → zEO J
  | [] => [(1,[])]
  | a::L => (zEU K L).flatMap (zER K a)
lemma zEV (K:J → J → ℝ) (x:J → ℝ) (L:List J):
    zEP K x (zEU K L) = (L.map x).prod:= by
  induction L with
  | nil => simp [zEU,zEP]
  | cons a L ih =>
    rw [zEU,zET,ih,List.map_cons,List.prod_cons]
end Green17.SymmetricChaos
end
section
open MeasureTheory
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J K ι:Type} [Fintype ι] [DecidableEq ι]
lemma zEW [Fintype J] {D E:J → ℕ}
    (h:∀j,D j = E j) (A:∀j,(Fin (D j) → ι) → ℝ)
    (B:∀j,(Fin (E j) → ι) → ℝ) (hB:∀j,zBr (h j) (A j) = B j):
    zEG D A = zEG E B:= by
  have heq:D=E:= funext h
  subst E
  have hAB:A=B:= funext (fun j => hB j)
  rw [hAB]
lemma zEX [Fintype J] [Fintype K] (e:J ≃ K) (D:K → ℕ)
    (A:∀k,(Fin (D k) → ι) → ℝ):
    zEG (fun j => D (e j)) (fun j => A (e j)) = zEG D A:=
  (zEJ e.symm D A).symm
def zEY (D:J → ℕ)
    (A:∀j,(Fin (D j) → ι) → ℝ) (L:List J):(ι → ℝ) →₂[std ι] ℝ:=
  zEG (fun i:Fin L.length => D (L.get i)) (fun i => A (L.get i))
lemma zEZ {D:J → ℕ} (A:∀j,(Fin (D j) → ι) → ℝ)
    {a b:J} (h:a=b):
    zBr (congrArg D h) (A a) = A b:= by subst b; rfl
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J:Type} [Fintype J] [DecidableEq J]
variable (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zEa {d e:ℕ} (h:d=e)
    (A:zAA.zCa (fun i => zDE (ι:= ιs i) d)):
    zAA.zCa (fun i => zDE (ι:= ιs i) e):=
  h ▸ A
def zEb {d e:ℕ} (h:e=d)
    (A:zAA.zCa (fun i => zDE (ι:= ιs i) d))
    (B:zAA.zCa (fun i => zDE (ι:= ιs i) e)) (i:I):ℝ:=
  (d.factorial:ℝ) * ∑ w,(A.val i).val.ofLp w * (zBr h (B.val i).val.ofLp) w
def zEc (U:Ultrafilter I) {d e:ℕ} (h:e=d)
    (A:zAA.zCa (fun i => zDE (ι:= ιs i) d))
    (B:zAA.zCa (fun i => zDE (ι:= ιs i) e)):ℝ:=
  (d.factorial:ℝ) * ⟪zAA.zCt _ U A,
    zAA.zCt _ U (zEa ιs h B)⟫_ℝ
lemma zEd (U:Ultrafilter I) {d e:ℕ} (h:e=d)
    (A:zAA.zCa (fun i => zDE (ι:= ιs i) d))
    (B:zAA.zCa (fun i => zDE (ι:= ιs i) e)):
    Tendsto (zEb ιs h A B) (U:Filter I)
      (𝓝 (zEc ιs U h A B)):= by
  subst e
  exact zDy ιs U A B
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J:Type}
variable (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zEe (U:Ultrafilter I) (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (a b:J):ℝ:=
  if h:D b = D a then zEc ιs U h (B a) (B b) else 0
end Green17.SymmetricChaos
end
section
open MeasureTheory
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def zEf {J:Type} [Fintype J] {D:ℕ}
    (g:J → ℕ) (A:∀j,(Fin (g j) → ι) → ℝ) (k:Fin D):
    (Fin k.val → ι) → ℝ:=
  ∑ j,if h:g j = k.val then zBr h (zB7 (A j)) else 0
lemma zEg {J:Type} [Fintype J] {D:ℕ}
    (g:J → ℕ) (A:∀j,(Fin (g j) → ι) → ℝ) (k:Fin D):
    zBV (zEf g A k):= by
  intro u σ
  unfold zEf
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:g j = k.val
  · rw [dif_pos h]
    exact (zBs h (zB8 (A j))) u σ
  · simp [h]
lemma zEh {J:Type} [Fintype J] {D:ℕ}
    (g:J → ℕ) (A:∀j,(Fin (g j) → ι) → ℝ) (hg:∀j,g j < D):
    zCN (zEf (D:= D) g A) = ∑ j,zBy (A j):= by
  classical
  unfold zCN zEf
  simp_rw [zD4]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (⟨g j,hg j⟩:Fin D)]
  · rw [dif_pos rfl,zD5,zCC]
  · intro k _ hk
    have h:g j ≠ k.val:= fun hh => hk (Fin.ext hh.symm)
    rw [dif_neg h,zD1]
  · simp
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def zEi {D E:ℕ}
    (A:(i:Fin D) → (Fin i.val → ι) → ℝ):(j:Fin E) → (Fin j.val → ι) → ℝ:=
  zEf (fun i:Fin D => i.val) A
lemma zEj {D E:ℕ} (h:D≤E) (A:(i:Fin D) → (Fin i.val → ι) → ℝ):
    zCN (zEi (E:= E) A) = zCN A:=
  zEh (D:= E) (fun i:Fin D => i.val) A (fun i => i.isLt.trans_le h)
lemma zEk {D E:ℕ} (A:(i:Fin D) → (Fin i.val → ι) → ℝ) (j:Fin E):
    zBV (zEi A j):= zEg (fun i:Fin D => i.val) A j
lemma zEl {D:ℕ} (A B:(i:Fin D) → (Fin i.val → ι) → ℝ):
    zCN (fun i => A i+B i) = zCN A+zCN B:= by
  simp only [zCN,zD2,Finset.sum_add_distrib]
lemma zEm {D:ℕ} (a:ℝ) (A:(i:Fin D) → (Fin i.val → ι) → ℝ):
    zCN (fun i => a • A i) = a • zCN A:= by
  simp only [zCN,zD3,Finset.smul_sum]
section Varying
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zEn
    (F:∀i:I,(ιs i → ℝ) →₂[std (ιs i)] ℝ):Prop:=
∃D:ℕ,∃A:(i:I) → (k:Fin D) → (Fin k.val → ιs i) → ℝ,
    (∀i k,zBV (A i k)) ∧∀i,zCN (A i) = F i
lemma zEn.zero:zEn ιs (fun i => (0:(ιs i → ℝ) →₂[std (ιs i)] ℝ)):= by
  refine ⟨0,fun _ j => Fin.elim0 j,(fun _ j => Fin.elim0 j),fun i => ?_⟩
  simp [zCN]
lemma zEn.add {F G:∀i:I,(ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF:zEn ιs F) (hG:zEn ιs G):
    zEn ιs (fun i => F i+G i):= by
  obtain ⟨D,A,_,hA⟩:= hF
  obtain ⟨E,B,_,hB⟩:= hG
  let A':= fun i => zEi (E:= max D E) (A i)
  let B':= fun i => zEi (E:= max D E) (B i)
  refine ⟨max D E,fun i k => A' i k + B' i k,(fun i k => ?_),fun i => ?_⟩
  · intro x σ
    exact congrArg₂ (· + ·) (zEk (A i) k x σ) (zEk (B i) k x σ)
  · rw [zEl]
    change zCN (zEi (E:= max D E) (A i)) +
      zCN (zEi (E:= max D E) (B i)) = F i+G i
    rw [zEj (le_max_left _ _) (A i),zEj (le_max_right _ _) (B i),hA,hB]
lemma zEn.smul {F:∀i:I,(ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (a:I → ℝ) (hF:zEn ιs F):
    zEn ιs (fun i => a i • F i):= by
  obtain ⟨D,A,hS,hA⟩:= hF
  refine ⟨D,fun i k => a i • A i k,(fun i k => ?_),fun i => ?_⟩
  · intro x σ
    change a i * A i k (x ∘ σ) = a i * A i k x
    rw [hS i k x σ]
  · rw [zEm,hA]
end Varying
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type}
variable (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
lemma zEo (D:J → ℕ) (ι:Type) [Fintype ι] [DecidableEq ι]
    (A:∀j,(Fin (D j) → ι) → ℝ):
    (zEY D A []:(ι → ℝ) → ℝ) =ᵐ[std ι] fun _ => 1:= by
  let E:Fin (List.length ([]:List J)) → ℕ:= fun i => D (([]:List J).get i)
  letI:IsEmpty (Σ j:Fin (List.length ([]:List J)),Fin (E j)):= ⟨fun j => Fin.elim0 j.1⟩
  have he:zEC E = 0:= Fintype.card_eq_zero
  have hword:zEF E (fun i => A (([]:List J).get i)) =
      fun _ => (1:ℝ):= by
    funext w
    simp [zEF,zD9,zDT]
  have ha:(fun _:Fin (zEC E) → ι => (1:ℝ)) =
      zBr he.symm (fun _:Fin 0 → ι => (1:ℝ)):= by
    funext w
    rw [zCK]
  change (zBy (zEF E (fun i => A (([]:List J).get i))):(ι → ℝ) → ℝ)
    =ᵐ[std ι] fun _ => 1
  rw [hword,ha,zD5]
  exact zB5 1
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type}
variable (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
lemma covarianceEval_eq_integral {ι:Type} [Fintype ι] [DecidableEq ι] {d e:ℕ}
    (A:(Fin d → ι) → ℝ) (B:(Fin e → ι) → ℝ) (hA:zBV A) (hB:zBV B):
    (∫ x,chaos A x * chaos B x ∂std ι) =
      if h:e=d then (d.factorial:ℝ) * ∑ w,A w * (zBr h B) w else 0:= by
  by_cases h:e=d
  · subst e
    rw [dif_pos rfl]
    exact zBk hA hB
  · rw [dif_neg h]
    exact zBn (Ne.symm h) A B
variable {I J:Type} (ιs:I → Type)
variable [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
lemma primitive_covariance_integral_tendsto (U:Ultrafilter I) (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (a b:J):
    Tendsto (fun i => ∫ x,chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i))
      (U:Filter I) (𝓝 (zEe ιs U D B a b)):= by
  unfold zEe
  by_cases h:D b = D a
  · rw [dif_pos h]
    have he (i:I):(∫ x,chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = zEb ιs h (B a) (B b) i:= by
      rw [covarianceEval_eq_integral _ _ ((B a).val i).property ((B b).val i).property,dif_pos h]
      rfl
    simpa only [he] using zEd ιs U h (B a) (B b)
  · rw [dif_neg h]
    have he (i:I):(∫ x,chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = 0:=
      zBn (Ne.symm h) _ _
    simpa only [he] using (tendsto_const_nhds:Tendsto (fun _:I => (0:ℝ)) (U:Filter I) (𝓝 0))
end Green17.SymmetricChaos
end

open Green17 Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
set_option maxHeartbeats 1500000 in
lemma primitive_iff {I:Type} (E:I → Type) [∀i,Fintype (E i)] [∀i,DecidableEq (E i)]
    (U:Ultrafilter I) (d:ℕ) (v:zAA.zCa (fun i => zDE (ι:= E i) d)):
    v ∈ (primitiveTensors E U d).exists.choose ↔ zAA.zCt _ U v ∈
      (zAA.zDB (zDK E U d))ᗮ:= by
  refine Iff.trans ((primitiveTensors E U d).exists.choose_spec v) ?_
  dsimp only
  constructor
  · intro h
    rw [zAA.zDB,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p,q,e,hp,hq,a,b,rfl⟩:= hz
      subst d
      exact tendsto_nhds_unique (zAA.zCv _ U (zDJ E a b) v)
        (h p q rfl hp hq a b)
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]
  · intro hv p q e hp hq a b
    subst d
    have hz:zAA.zCt _ U (zDJ E a b) ∈ zDK E U (p+q):=
      ⟨p,q,rfl,hp,hq,a,b,rfl⟩
    have h:= zAA.zCv _ U (zDJ E a b) v
    rw [zAA.zDD _ hv hz] at h
    exact h
end Green17.SymmetricChaos

variable [hwk:Fact (∀(I J:Type) (E:I → Type) [∀i,Fintype (E i)] [∀i,DecidableEq (E i)] (U:Ultrafilter I),U ∈ (wickFilters E J).exists.choose)]
omit hwk
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type}
variable (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
set_option maxHeartbeats 2000000 in
include hwk in
lemma zEp
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:List J):
∃F:(i:I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      zEn ιs F ∧
      (∀i,(F i:(ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        zEK (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L) ∧
      Tendsto (fun i => ‖F i - zEY D (fun j => ((B j).val i).val.ofLp) L‖)
        (U:Filter I) (𝓝 0):= by
  have h:= ((wickFilters ιs J).exists.choose_spec U).mp (hwk.out I J ιs U)
  exact h D hD B (fun j => (primitive_iff ιs U _ _).mpr (hB j))
    (zEe ιs U D B) (primitive_covariance_integral_tendsto ιs U D B)
    (zEK _) (zEL _) (zEM _)
    (fun _ _ a => zBx a) L
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
lemma zEq {ι:Type} [Fintype ι] [DecidableEq ι]
    (f:(ι → ℝ) →₂[std ι] ℝ):
    ‖∫ x,(f:(ι → ℝ) → ℝ) x ∂std ι‖ ≤ ‖f‖:= by
  let one:(ι → ℝ) →₂[std ι] ℝ:= zB6 1
  have hOne:‖one‖ ≤ 1:= by
    refine (zB0 _).trans ?_
    change Real.sqrt ((Nat.factorial 0:ℕ):ℝ) * zBt (fun _:Fin 0 → ι => (1:ℝ)) ≤ 1
    norm_num [zBt]
  have hinner:⟪one,f⟫_ℝ = ∫ x,(f:(ι → ℝ) → ℝ) x ∂std ι:= by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [zB5 (ι:= ι) 1] with x hx
    change ((f:(ι → ℝ) → ℝ) x) * (one:(ι → ℝ) → ℝ) x = _
    change (one:(ι → ℝ) → ℝ) x = 1 at hx
    rw [hx,mul_one]
  rw [← hinner]
  exact (norm_inner_le_norm _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg f))
variable {I J:Type} (ιs:I → Type)
variable [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
include hwk in
lemma zEr (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:List J) (i:I):
    Integrable (fun x:ιs i → ℝ =>
      zEK (zEe ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L) (std (ιs i)):= by
  letI:IsProbabilityMeasure (std (ιs i)):=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _:ιs i => ProbabilityTheory.gaussianReal 0 1)))
  obtain ⟨F,_,hae,_⟩:= zEp ιs U D hD B hB L
  exact ((Lp.memLp (F i)).integrable (by norm_num)).congr (hae i)
include hwk in
lemma zEs (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:List J):
    Tendsto (fun i => ∫ x:ιs i → ℝ,
      zEK (zEe ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i))
      (U:Filter I) (𝓝 (if L = [] then 1 else 0)):= by
  classical
  cases L with
  | nil =>
    have h (i:I):(∫ x:ιs i → ℝ,(1:ℝ) ∂std (ιs i)) = 1:= by
      letI:IsProbabilityMeasure (std (ιs i)):=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _:ιs i => ProbabilityTheory.gaussianReal 0 1)))
      simp
    simpa only [zEL,h,ite_true] using
      (tendsto_const_nhds:Tendsto (fun _:I => (1:ℝ)) (U:Filter I) (𝓝 1))
  | cons j L =>
    simp only [List.cons_ne_nil,ite_false]
    obtain ⟨F,_,hae,hlim⟩:= zEp ιs U D hD B hB (j::L)
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    exact Filter.Eventually.of_forall fun i => by
      letI:IsProbabilityMeasure (std (ιs i)):=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _:ιs i => ProbabilityTheory.gaussianReal 0 1)))
      let W:= zEY D (fun b => ((B b).val i).val.ofLp) (j::L)
      have hzero:(∫ x,(W:(ιs i → ℝ) → ℝ) x ∂std (ιs i)) = 0:=
        zEI _ _ ⟨0,hD j⟩
      have hdiff:
          (∫ x,((F i - W:(ιs i → ℝ) →₂[std (ιs i)] ℝ):(ιs i → ℝ) → ℝ) x ∂std (ιs i)) =
          ∫ x,(F i:(ιs i → ℝ) → ℝ) x ∂std (ιs i):= by
        calc
          _ = ∫ x,(F i:(ιs i → ℝ) → ℝ) x - (W:(ιs i → ℝ) → ℝ) x ∂std (ιs i):=
            integral_congr_ae (Lp.coeFn_sub (F i) W)
          _ = (∫ x,(F i:(ιs i → ℝ) → ℝ) x ∂std (ιs i)) -
              (∫ x,(W:(ιs i → ℝ) → ℝ) x ∂std (ιs i)):=
            integral_sub ((Lp.memLp (F i)).integrable (by norm_num))
              ((Lp.memLp W).integrable (by norm_num))
          _ = _:= by rw [hzero,sub_zero]
      rw [← integral_congr_ae (hae i),← hdiff]
      exact zEq _
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type)
variable [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zEt (terms:zEO J):ℝ:= by
  classical
  exact (terms.map (fun t => t.1 * (if t.2 = [] then 1 else 0))).sum
def zEu (K:J → J → ℝ) (L:List J):ℝ:=
  zEt (zEU K L)
include hwk in
lemma zEv (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (terms:zEO J) (i:I):
    Integrable (fun x:ιs i → ℝ =>
      zEP (zEe ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms) (std (ιs i)):= by
  induction terms with
  | nil =>
    change Integrable (0:(ιs i → ℝ) → ℝ) (std (ιs i))
    exact integrable_zero (ιs i → ℝ) ℝ (std (ιs i))
  | cons t L ih =>
    change Integrable ((fun x:ιs i → ℝ => t.1 * zEK (zEe ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) t.2) +
      (fun x => zEP (zEe ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) L)) (std (ιs i))
    exact ((zEr ιs U D hD B hB t.2 i).const_mul t.1).add ih
include hwk in
lemma zEw (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (terms:zEO J):
    Tendsto (fun i => ∫ x:ιs i → ℝ,
      zEP (zEe ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms ∂std (ιs i))
      (U:Filter I) (𝓝 (zEt terms)):= by
  classical
  induction terms with
  | nil =>
    simp only [zEP,List.map_nil,List.sum_nil,zEt,integral_zero]
    exact tendsto_const_nhds
  | cons t L ih =>
    have h (i:I):(∫ x:ιs i → ℝ,
        zEP (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) (t::L) ∂std (ιs i)) =
        t.1 * (∫ x:ιs i → ℝ,zEK (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 ∂std (ιs i)) +
        ∫ x:ιs i → ℝ,zEP (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i):= by
      change (∫ x:ιs i → ℝ,t.1 * zEK (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 +
        zEP (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i)) = _
      rw [integral_add ((zEr ιs U D hD B hB t.2 i).const_mul t.1)
          (zEv ιs U D hD B hB L i),integral_const_mul]
    simp_rw [h]
    exact ((zEs ιs U D hD B hB t.2).const_mul t.1).add ih
include hwk in
lemma zEx (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:List J):
    Tendsto (fun i => ∫ x:ιs i → ℝ,
      (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod ∂std (ιs i))
      (U:Filter I) (𝓝 (zEu (zEe ιs U D B) L)):= by
  have h:= zEw ιs U D hD B hB
    (zEU (zEe ιs U D B) L)
  simpa only [zEV,zEu] using h
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J ι:Type} [Fintype J] [DecidableEq J] {q:ℕ}
lemma zEy (A:(Fin 1 → ι) → ℝ):zBV A:= by
  intro u σ
  apply congrArg A
  funext i
  exact congrArg u (Subsingleton.elim _ _)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J ι:Type} [Fintype ι] [DecidableEq ι]
lemma zEz {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
    (U:Ultrafilter I)
    (B:zAA.zCa (fun i => zDE (ι:= ιs i) 1)):
    zAA.zCt _ U B ∈
      (zAA.zDB (zDK ιs U 1))ᗮ:= by
  have h:zDK ιs U 1 = ∅:= by
    ext x
    constructor
    · rintro ⟨p,q,hpq,hp,hq,_⟩
      omega
    · simp
  rw [h,zAA.zDB,Submodule.span_empty]
  have hclosed:IsClosed (↑(⊥:Submodule ℝ (zDI ιs U 1)):Set (zDI ιs U 1)):= by
    simpa only [Submodule.bot_coe] using (isClosed_singleton (x:= (0:zDI ιs U 1)))
  rw [hclosed.submodule_topologicalClosure_eq]
  apply (Submodule.mem_orthogonal _ _).2
  intro y hy
  have hy0:y = 0:= by simpa using hy
  subst y
  simp
def zE0 (A:(Fin 1 → ι) → ℝ):
    zAA.zCa (fun _:Unit => zDE (ι:= ι) 1):= by
  let a:zDE (ι:= ι) 1:= ⟨toLp 2 A,zEy A⟩
  exact ⟨fun _ => a,‖a‖,fun _ => le_rfl⟩
include hwk in
lemma zE1 (A:J → (Fin 1 → ι) → ℝ) (L:List J):
    (∫ x,(L.map (fun j => chaos (A j) x)).prod ∂std ι) =
      zEu (fun a b => ∑ w,A a w * A b w) L:= by
  let U:Ultrafilter Unit:= pure ()
  let B:= fun j => zE0 (A j)
  have hK (a b:J):
      zEe (fun _:Unit => ι) U (fun _ => 1) B a b =
        ∑ w,A a w * A b w:= by
    unfold zEe
    rw [dif_pos rfl]
    have h:= zEd (fun _:Unit => ι) U rfl (B a) (B b)
    change Tendsto _ ((pure ():Ultrafilter Unit):Filter Unit) _ at h
    rw [Ultrafilter.coe_pure] at h
    have hh:= tendsto_nhds_unique h (tendsto_pure_nhds (zEb
      (fun _:Unit => ι) rfl (B a) (B b)) ())
    rw [hh]
    change (Nat.factorial 1:ℝ) * (∑ w,A a w * A b w) = _
    norm_num
  have h:= zEx (fun _:Unit => ι) U (fun _:J => 1)
    (by exact fun _ => Nat.one_pos) B (fun j => zEz _ U (B j)) L
  change Tendsto _ ((pure ():Ultrafilter Unit):Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have h':= tendsto_nhds_unique h (tendsto_pure_nhds
    (fun _:Unit => ∫ x,(L.map (fun j => chaos (A j) x)).prod ∂std ι) ())
  rw [← h']
  exact congrArg (fun K => zEu K L) (funext fun a => funext (hK a))
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J ι:Type} [Fintype ι] [DecidableEq ι]
lemma zE2 (A:J → (Fin 1 → ι) → ℝ):
    zEe (fun _:Unit => ι) (pure ()) (fun _:J => 1)
      (fun j => zE0 (A j)) = fun a b => ∑ w,A a w * A b w:= by
  funext a b
  let U:Ultrafilter Unit:= pure ()
  let B:= fun j => zE0 (A j)
  change zEe (fun _:Unit => ι) U (fun _:J => 1) B a b = _
  unfold zEe
  rw [dif_pos rfl]
  have h:= zEd (fun _:Unit => ι) U rfl (B a) (B b)
  change Tendsto _ ((pure ():Ultrafilter Unit):Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have hh:= tendsto_nhds_unique h (tendsto_pure_nhds (zEb
    (fun _:Unit => ι) rfl (B a) (B b)) ())
  rw [hh]
  change (Nat.factorial 1:ℝ) * (∑ w,A a w * A b w) = _
  norm_num
include hwk in
lemma zE3 (A:J → (Fin 1 → ι) → ℝ) (L:List J):
    (zEY (fun _:J => 1) A L:(ι → ℝ) → ℝ) =ᵐ[std ι] fun x =>
      zEK (fun a b => ∑ w,A a w * A b w) (fun j => chaos (A j) x) L:= by
  let U:Ultrafilter Unit:= pure ()
  let B:= fun j => zE0 (A j)
  obtain ⟨F,_,hF,hlim⟩:= zEp (fun _:Unit => ι) U
    (fun _:J => 1) (fun _ => Nat.one_pos) B
    (fun j => zEz _ U (B j)) L
  change Tendsto _ ((pure ():Ultrafilter Unit):Filter Unit) _ at hlim
  rw [Ultrafilter.coe_pure] at hlim
  have hzero:= tendsto_nhds_unique (tendsto_pure_nhds
    (fun i:Unit => ‖F i - zEY (fun _:J => 1) A L‖) ()) hlim
  have he:F () = zEY (fun _:J => 1) A L:=
    sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hx:= hF ()
  change (F ():(ι → ℝ) → ℝ) =ᵐ[std ι] fun x =>
    zEK (zEe (fun _:Unit => ι) (pure ())
      (fun _:J => 1) (fun j => zE0 (A j))) (fun j => chaos (A j) x) L at hx
  rw [zE2,he] at hx
  exact hx
end Green17.SymmetricChaos
end
section
open WithLp
namespace Green17.SymmetricChaos
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p q:ℕ}
set_option maxHeartbeats 800000 in
lemma zE4 (a a':zDE (ι:= ι) p) (b:zDE (ι:= ι) q):
    zDF (a+a') b = zDF a b + zDF a' b:= by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change zB7 (zB2 (fun v => a.val.ofLp v+a'.val.ofLp v) b.val.ofLp) u =
    zB7 (zB2 a.val.ofLp b.val.ofLp) u +
    zB7 (zB2 a'.val.ofLp b.val.ofLp) u
  simp only [zB7,zB2,add_mul,Finset.sum_add_distrib,mul_add]
set_option maxHeartbeats 800000 in
lemma zE5 (a:zDE (ι:= ι) p) (b b':zDE (ι:= ι) q):
    zDF a (b+b') = zDF a b + zDF a b':= by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change zB7 (zB2 a.val.ofLp (fun v => b.val.ofLp v+b'.val.ofLp v)) u =
    zB7 (zB2 a.val.ofLp b.val.ofLp) u +
    zB7 (zB2 a.val.ofLp b'.val.ofLp) u
  simp only [zB7,zB2,mul_add,Finset.sum_add_distrib]
set_option maxHeartbeats 800000 in
lemma zE6 (c:ℝ) (a:zDE (ι:= ι) p) (b:zDE (ι:= ι) q):
    zDF (c • a) b = c • zDF a b:= by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change zB7 (zB2 (fun v => c*a.val.ofLp v) b.val.ofLp) u =
    c * zB7 (zB2 a.val.ofLp b.val.ofLp) u
  simp only [zB7,zB2,mul_assoc,← Finset.mul_sum]
  ring
set_option maxHeartbeats 800000 in
lemma zE7 (c:ℝ) (a:zDE (ι:= ι) p) (b:zDE (ι:= ι) q):
    zDF a (c • b) = c • zDF a b:= by
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  funext u
  change zB7 (zB2 a.val.ofLp (fun v => c*b.val.ofLp v)) u =
    c * zB7 (zB2 a.val.ofLp b.val.ofLp) u
  simp only [zB7,zB2,mul_left_comm _ c,← Finset.mul_sum]
def zE8:
    zDE (ι:= ι) p →ₗ[ℝ] zDE (ι:= ι) q →ₗ[ℝ] zDE (ι:= ι) (p+q) where
  toFun a:=
    { toFun:= zDF a
      map_add':= zE5 a
      map_smul':= fun c b => zE7 c a b }
  map_add' a a':= LinearMap.ext fun b => zE4 a a' b
  map_smul' c a:= LinearMap.ext fun b => zE6 c a b
end Green17.SymmetricChaos
end
section
open Filter
open scoped Topology
namespace Green17.SymmetricChaos
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p q:ℕ}
set_option maxHeartbeats 800000 in
lemma zE9 (a a':zDE (ι:= ι) p)
    (b b':zDE (ι:= ι) q):
    dist (zDF a b) (zDF a' b') ≤ dist a a' * ‖b‖ + ‖a'‖ * dist b b':= by
  have hl:zDF a b - zDF a' b = zDF (a-a') b:= by
    change (zE8 (p:= p) (q:= q) a) b - (zE8 a') b =
      (zE8 (a-a')) b
    rw [map_sub]
    rfl
  have hr:zDF a' b - zDF a' b' = zDF a' (b-b'):= by
    change zDF a' b - zDF a' b' = (zE8 a') (b-b')
    exact (map_sub (zE8 a') b b').symm
  calc
    _ ≤ dist (zDF a b) (zDF a' b) +
      dist (zDF a' b) (zDF a' b'):= dist_triangle _ _ _
    _ ≤ _:= by
      simp only [dist_eq_norm,hl,hr]
      exact add_le_add (zDH _ _) (zDH _ _)
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
abbrev zFA (d:ℕ):= zAA.zCa (fun i => zDE (ι:= ιs i) d)
abbrev zFB (U:Ultrafilter I) (d:ℕ) (a:zFA ιs d):
    zDI ιs U d:= zAA.zCt _ U a
lemma zFC (U:Ultrafilter I)
    (a a':zFA ιs p) (b b':zFA ιs q):
    dist (zFB ιs U (p+q) (zDJ ιs a b))
        (zFB ιs U (p+q) (zDJ ιs a' b')) ≤
      dist (zFB ιs U p a) (zFB ιs U p a') * ‖zFB ιs U q b‖ +
        ‖zFB ιs U p a'‖ * dist (zFB ιs U q b) (zFB ιs U q b'):= by
  exact le_of_tendsto_of_tendsto
    (zAA.zC9 _ U (zDJ ιs a b) (zDJ ιs a' b'))
    (((zAA.zC9 _ U a a').mul (zAA.zCw _ U b)).add
     ((zAA.zCw _ U a').mul (zAA.zC9 _ U b b')))
    (.of_forall fun i => zE9 (a.val i) (a'.val i) (b.val i) (b'.val i))
lemma zFD (U:Ultrafilter I)
    (a a':zFA ιs p) (b b':zFA ιs q)
    (ha:zFB ιs U p a = zFB ιs U p a')
    (hb:zFB ιs U q b = zFB ιs U q b'):
    zFB ιs U (p+q) (zDJ ιs a b) =
      zFB ιs U (p+q) (zDJ ιs a' b'):= by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  simpa only [ha,hb,dist_self,zero_mul,mul_zero,add_zero] using zFC ιs U a a' b b'
def zFE (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
    (a:zDI ιn U p) (b:zDI ιn U q):zDI ιn U (p+q):=
  let A:= Classical.choose (zAA.zDA (fun i => zDE (ι:= ιn i) p) U hU a)
  let B:= Classical.choose (zAA.zDA (fun i => zDE (ι:= ιn i) q) U hU b)
  zFB ιn U (p+q) (zDJ ιn A B)
lemma zFF (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
    (a:zFA ιn p) (b:zFA ιn q):
    zFE U hU ιn (zFB ιn U p a) (zFB ιn U q b) =
      zFB ιn U (p+q) (zDJ ιn a b):= by
  unfold zFE
  apply zFD
  · exact Classical.choose_spec (zAA.zDA _ U hU _)
  · exact Classical.choose_spec (zAA.zDA _ U hU _)
lemma zFG (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
    (a a':zDI ιn U p) (b b':zDI ιn U q):
    dist (zFE U hU ιn a b) (zFE U hU ιn a' b') ≤
      dist a a' * ‖b‖ + ‖a'‖ * dist b b':= by
  obtain ⟨A,rfl⟩:= zAA.zDA (fun i => zDE (ι:= ιn i) p) U hU a
  obtain ⟨A',rfl⟩:= zAA.zDA (fun i => zDE (ι:= ιn i) p) U hU a'
  obtain ⟨B,rfl⟩:= zAA.zDA (fun i => zDE (ι:= ιn i) q) U hU b
  obtain ⟨B',rfl⟩:= zAA.zDA (fun i => zDE (ι:= ιn i) q) U hU b'
  simpa only [zFF U hU] using zFC ιn U A A' B B'
lemma zFH (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]:
    Continuous (fun ab:zDI ιn U p × zDI ιn U q => zFE U hU ιn ab.1 ab.2):= by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hf0:Tendsto (fun y:zDI ιn U p × zDI ιn U q => y.1) (𝓝 x) (𝓝 x.1):=
    continuous_fst.continuousAt
  have hg0:Tendsto (fun y:zDI ιn U p × zDI ιn U q => y.2) (𝓝 x) (𝓝 x.2):=
    continuous_snd.continuousAt
  have hf:Tendsto (fun y:zDI ιn U p × zDI ιn U q => dist y.1 x.1) (𝓝 x) (𝓝 0):= by
    simpa only [dist_self] using hf0.dist (tendsto_const_nhds (x:= x.1))
  have hg:Tendsto (fun y:zDI ιn U p × zDI ιn U q => dist y.2 x.2) (𝓝 x) (𝓝 0):= by
    simpa only [dist_self] using hg0.dist (tendsto_const_nhds (x:= x.2))
  have hz:Tendsto (fun y:zDI ιn U p × zDI ιn U q =>
      dist y.1 x.1 * ‖y.2‖ + ‖x.1‖ * dist y.2 x.2) (𝓝 x) (𝓝 0):= by
    simpa only [zero_mul,mul_zero,zero_add] using (hf.mul hg0.norm).add (hg.const_mul ‖x.1‖)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun y => ?_) hz
  exact zFG U hU ιn y.1 x.1 y.2 x.2
end Green17.SymmetricChaos
end
section
open Filter
namespace Green17.SymmetricChaos
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)] {p q:ℕ}
lemma zFI (a a':(zDI ιn U (p))) (b:(zDI ιn U (q))):
    zFE U hU ιn (a+a') b = zFE U hU ιn a b + zFE U hU ιn a' b:= by
  obtain ⟨A,rfl⟩:= zAA.zDA _ U hU a
  obtain ⟨A',rfl⟩:= zAA.zDA _ U hU a'
  obtain ⟨B,rfl⟩:= zAA.zDA _ U hU b
  change zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A + (zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A') ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) =
    zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) + zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A') ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B)
  rw [← map_add,show zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) =
    (zAA.zC7 (fun i => zDE (ι:= ιn i) (p+q)) U) (zDJ ιn A B) from zFF U hU ιn A B,
    show zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A') ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) = (zAA.zC7 (fun i => zDE (ι:= ιn i) (p+q)) U) (zDJ ιn A' B) from
      zFF U hU ιn A' B,← map_add]
  simp only [zAA.zC8,zFF]
  congr 1
  apply Subtype.ext
  exact funext fun i => zE4 (A.val i) (A'.val i) (B.val i)
lemma zFJ (a:(zDI ιn U (p))) (b b':(zDI ιn U (q))):
    zFE U hU ιn a (b+b') = zFE U hU ιn a b + zFE U hU ιn a b':= by
  obtain ⟨A,rfl⟩:= zAA.zDA _ U hU a
  obtain ⟨B,rfl⟩:= zAA.zDA _ U hU b
  obtain ⟨B',rfl⟩:= zAA.zDA _ U hU b'
  change zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B + (zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B') =
    zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) + zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B')
  rw [← map_add,show zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) =
    (zAA.zC7 (fun i => zDE (ι:= ιn i) (p+q)) U) (zDJ ιn A B) from zFF U hU ιn A B,
    show zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B') = (zAA.zC7 (fun i => zDE (ι:= ιn i) (p+q)) U) (zDJ ιn A B') from
      zFF U hU ιn A B',← map_add]
  simp only [zAA.zC8,zFF]
  congr 1
  apply Subtype.ext
  exact funext fun i => zE5 (A.val i) (B.val i) (B'.val i)
lemma zFK (c:ℝ) (a:(zDI ιn U (p))) (b:(zDI ιn U (q))):
    zFE U hU ιn (c • a) b = c • zFE U hU ιn a b:= by
  obtain ⟨A,rfl⟩:= zAA.zDA _ U hU a
  obtain ⟨B,rfl⟩:= zAA.zDA _ U hU b
  change zFE U hU ιn (c • (zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) = c • zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B)
  rw [← map_smul,show zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) =
    (zAA.zC7 (fun i => zDE (ι:= ιn i) (p+q)) U) (zDJ ιn A B) from zFF U hU ιn A B,← map_smul]
  simp only [zAA.zC8,zFF]
  congr 1
  apply Subtype.ext
  exact funext fun i => zE6 c (A.val i) (B.val i)
lemma zFL (c:ℝ) (a:(zDI ιn U (p))) (b:(zDI ιn U (q))):
    zFE U hU ιn a (c • b) = c • zFE U hU ιn a b:= by
  obtain ⟨A,rfl⟩:= zAA.zDA _ U hU a
  obtain ⟨B,rfl⟩:= zAA.zDA _ U hU b
  change zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) (c • (zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) = c • zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B)
  rw [← map_smul,show zFE U hU ιn ((zAA.zC7 (fun i => zDE (ι:= ιn i) (p)) U) A) ((zAA.zC7 (fun i => zDE (ι:= ιn i) (q)) U) B) =
    (zAA.zC7 (fun i => zDE (ι:= ιn i) (p+q)) U) (zDJ ιn A B) from zFF U hU ιn A B,← map_smul]
  simp only [zAA.zC8,zFF]
  congr 1
  apply Subtype.ext
  exact funext fun i => zE7 c (A.val i) (B.val i)
def zFM:(zDI ιn U (p)) →ₗ[ℝ] (zDI ιn U (q)) →ₗ[ℝ] (zDI ιn U (p+q)) where
  toFun a:= {
    toFun:= zFE U hU ιn a
    map_add':= zFJ U hU ιn a
    map_smul':= fun c b => zFL U hU ιn c a b }
  map_add' a b:= LinearMap.ext fun d => zFI U hU ιn a b d
  map_smul' c a:= LinearMap.ext fun b => zFK U hU ιn c a b
end Green17.SymmetricChaos
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
lemma zFN
    (S:∀d,Submodule ℝ (zDI ιn U d))
    (step:∀p q,0 < p → 0 < q →∀(a:zDI ιn U p) (b:zDI ιn U q),
      a ∈ S p → b ∈ S q → zFE U hU ιn a b ∈ S (p+q))
    (p q:ℕ) (hp:0 < p) (hq:0 < q)
    (a:zDI ιn U p) (b:zDI ιn U q)
    (ha:a ∈ (S p).topologicalClosure) (hb:b ∈ (S q).topologicalClosure):
    zFE U hU ιn a b ∈ (S (p+q)).topologicalClosure:= by
  let f:zDI ιn U p × zDI ιn U q → zDI ιn U (p+q):=
    fun ab => zFE U hU ιn ab.1 ab.2
  have hclosed:IsClosed (f ⁻¹' ((S (p+q)).topologicalClosure:Set (zDI ιn U (p+q)))):=
    (S (p+q)).isClosed_topologicalClosure.preimage (zFH U hU ιn)
  have hs:((S p:Set (zDI ιn U p)) ×ˢ (S q:Set (zDI ιn U q))) ⊆
      f ⁻¹' ((S (p+q)).topologicalClosure:Set (zDI ιn U (p+q))):= by
    intro ab hab
    exact Submodule.le_topologicalClosure _ (step p q hp hq ab.1 ab.2 hab.1 hab.2)
  change (a,b) ∈ f ⁻¹' ((S (p+q)).topologicalClosure:Set (zDI ιn U (p+q)))
  apply closure_minimal hs hclosed
  rw [closure_prod_eq]
  exact ⟨ha,hb⟩
lemma zFO
    (S:∀d,Submodule ℝ (zDI ιn U d))
    (primitive:∀d,0 < d →∀a ∈ (zAA.zDB (zDK ιn U d))ᗮ,
      a ∈ S d)
    (step:∀p q,0 < p → 0 < q →∀(a:zDI ιn U p) (b:zDI ιn U q),
      a ∈ S p → b ∈ S q → zFE U hU ιn a b ∈ S (p+q))
    (d:ℕ) (hd:0 < d) (v:zDI ιn U d):
    v ∈ (S d).topologicalClosure:= by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨a,ha,b,hb,rfl⟩:= zDL ιn U d v
    apply Submodule.add_mem _
    · have hh:Submodule.span ℝ (zDK ιn U d) ≤ (S d).topologicalClosure:= by
        apply Submodule.span_le.2
        rintro w ⟨p,q,he,hp,hq,P,Q,rfl⟩
        subst d
        change zFB ιn U (p+q) (zDJ ιn P Q) ∈ (S (p+q)).topologicalClosure
        rw [← zFF U hU]
        refine zFN U hU ιn S step p q hp hq _ _ ?_ ?_
        · exact ih p (by omega) hp _
        · exact ih q (by omega) hq _
      exact (Submodule.topologicalClosure_minimal _ hh (S d).isClosed_topologicalClosure) ha
    · exact Submodule.le_topologicalClosure _ (primitive d hd b hb)
end Green17.SymmetricChaos
end
section
open Filter Set
open scoped InnerProductSpace
namespace Green17.SymmetricChaos
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
inductive zFP:ℕ → Type _ where
  | leaf (d:ℕ) (hd:0 < d) (A:zFA ιn d)
      (hA:zFB ιn U d A ∈ (zAA.zDB (zDK ιn U d))ᗮ):
      zFP d
  | join {p q:ℕ}:zFP p → zFP q → zFP (p+q)
def zFP.family:
    {d:ℕ} → zFP U ιn d → zFA ιn d
  | _,.leaf _ _ a _ => a
  | _,.join a b => zDJ ιn (zFP.family a) (zFP.family b)
def zFP.value {d:ℕ} (a:zFP U ιn d):zDI ιn U d:=
  zFB ιn U d a.family
lemma zFP.zFQ {p q:ℕ}
    (a:zFP U ιn p) (b:zFP U ιn q):
    (zFP.join a b).value = zFE U hU ιn a.value b.value:= by
  simpa only [zFP.value,zFP.family] using
    (zFF U hU ιn a.family b.family).symm
def zFR (d:ℕ):Submodule ℝ (zDI ιn U d):=
  Submodule.span ℝ (Set.range (zFP.value (U:= U) (ιn:= ιn) (d:= d)))
lemma zFS (p q:ℕ)
    (a:zDI ιn U p) (b:zDI ιn U q)
    (ha:a ∈ zFR U ιn p) (hb:b ∈ zFR U ιn q):
    zFE U hU ιn a b ∈ zFR U ιn (p+q):= by
  let F:= zFM U hU ιn (p:= p) (q:= q)
  let S:= zFR U ιn (p+q)
  have hleft (y:zFP U ιn q):
      F a y.value ∈ S:= by
    let L:= F.flip y.value
    have hle:zFR U ιn p ≤ S.comap L:= by
      apply Submodule.span_le.2
      rintro _ ⟨x,rfl⟩
      change zFE U hU ιn x.value y.value ∈ S
      rw [← zFP.zFQ U hU ιn x y]
      exact Submodule.subset_span ⟨zFP.join x y,rfl⟩
    exact hle ha
  have hle:zFR U ιn q ≤ S.comap (F a):= by
    apply Submodule.span_le.2
    rintro _ ⟨y,rfl⟩
    exact hleft y
  exact hle hb
include hU in
lemma zFT (d:ℕ) (hd:0 < d) (v:zDI ιn U d):
    v ∈ (zFR U ιn d).topologicalClosure:= by
  apply zFO U hU ιn (zFR U ιn) ?_ ?_ d hd v
  · intro e he a ha
    obtain ⟨A,rfl⟩:= zAA.zDA _ U hU a
    exact Submodule.subset_span ⟨zFP.leaf e he A ha,rfl⟩
  · exact fun p q _ _ => zFS U hU ιn p q
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J K ι:Type} [Fintype J] [Fintype K] {p q:ℕ}
def zFU (a:Fin p → J) (b:Fin q → K) (x:Fin (p+q)):J ⊕ K:=
  Sum.elim (Sum.inl ∘ a) (Sum.inr ∘ b) (finSumFinEquiv.symm x)
@[simp] theorem zFV (a:Fin p → J) (b:Fin q → K) (x:Fin p):
    zFU a b (finSumFinEquiv (Sum.inl x:Fin p ⊕ Fin q)) = .inl (a x):= by simp [zFU]
@[simp] theorem zFW (a:Fin p → J) (b:Fin q → K) (x:Fin q):
    zFU a b (finSumFinEquiv (Sum.inr x:Fin p ⊕ Fin q)) = .inr (b x):= by simp [zFU]
def zFX (a:Fin p → J) (b:Fin q → K) (j:J):
    {x // a x = j} ≃ {x // zFU a b x = Sum.inl j}:=
  Equiv.ofBijective (fun x => ⟨finSumFinEquiv (Sum.inl x.val:Fin p ⊕ Fin q),
    by rw [zFV,x.property]⟩) ⟨by
      intro x y h
      exact Subtype.ext (Sum.inl.inj (finSumFinEquiv.injective (congrArg Subtype.val h))),by
      intro x
      obtain ⟨z,hz⟩:= finSumFinEquiv.surjective x.val
      have h:= x.property
      rw [← hz] at h
      cases z with
      | inl t => rw [zFV] at h; exact ⟨⟨t,Sum.inl.inj h⟩,Subtype.ext hz⟩
      | inr t => rw [zFW] at h; cases h⟩
def zFY (a:Fin p → J) (b:Fin q → K) (k:K):
    {x // b x = k} ≃ {x // zFU a b x = Sum.inr k}:=
  Equiv.ofBijective (fun x => ⟨finSumFinEquiv (Sum.inr x.val:Fin p ⊕ Fin q),
    by rw [zFW,x.property]⟩) ⟨by
      intro x y h
      exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val h))),by
      intro x
      obtain ⟨z,hz⟩:= finSumFinEquiv.surjective x.val
      have h:= x.property
      rw [← hz] at h
      cases z with
      | inr t => rw [zFW] at h; exact ⟨⟨t,Sum.inr.inj h⟩,Subtype.ext hz⟩
      | inl t => rw [zFV] at h; cases h⟩
def zFZ (a:Fin p → J) (b:Fin q → K)
    (D:J → ℕ) (E:K → ℕ)
    (ea:∀j,Fin (D j) ≃ {x // a x = j}) (eb:∀k,Fin (E k) ≃ {x // b x = k}):
∀l,Fin (Sum.elim D E l) ≃ {x // zFU a b x = l}
  | .inl j => (ea j).trans (zFX a b j)
  | .inr k => (eb k).trans (zFY a b k)
def zFa {D:J → ℕ} {E:K → ℕ}
    (A:∀j,(Fin (D j) → ι) → ℝ) (B:∀k,(Fin (E k) → ι) → ℝ):
∀l,(Fin (Sum.elim D E l) → ι) → ℝ
  | .inl j => A j
  | .inr k => B k
lemma zFb (a:Fin p → J) (b:Fin q → K)
    (D:J → ℕ) (E:K → ℕ)
    (ea:∀j,Fin (D j) ≃ {x // a x = j}) (eb:∀k,Fin (E k) ≃ {x // b x = k})
    (A:∀j,(Fin (D j) → ι) → ℝ) (B:∀k,(Fin (E k) → ι) → ℝ):
    zB2 (zD9 a D ea A) (zD9 b E eb B) =
      zD9 (zFU a b) (Sum.elim D E) (zFZ a b D E ea eb) (zFa A B):= by
  funext z
  obtain ⟨⟨u,v⟩,rfl⟩:= zBp.surjective z
  change zB2 _ _ (zBo u v) = _
  rw [zCE]
  simp only [zD9,zDT,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    change A j (fun x => u (ea j x).val) = A j
      (fun x => zBo u v (finSumFinEquiv (Sum.inl (ea j x).val:Fin p ⊕ Fin q)))
    congr 1
    funext x
    simp [zBo]
  · apply Finset.prod_congr rfl
    intro k _
    change B k (fun x => v (eb k x).val) = B k
      (fun x => zBo u v (finSumFinEquiv (Sum.inr (eb k x).val:Fin p ⊕ Fin q)))
    congr 1
    funext x
    simp [zBo]
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d p q:ℕ}
lemma zFc {A B:(Fin d → ι) → ℝ}
    (hA:zBV A) (hB:zBV B)
    (h:∀C:(Fin d → ι) → ℝ,zBV C → zCT C A = zCT C B):
    A = B:= by
  let C:(Fin d → ι) → ℝ:= fun u => A u - B u
  have hC:zBV C:= by intro u σ; change A (u ∘ σ) - B (u ∘ σ) = A u - B u; rw [hA,hB]
  have hz:(∑ u,C u ^ 2) = 0:= by
    calc
      _ = zCT C A - zCT C B:= by
        unfold zCT
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        dsimp [C]
        ring
      _ = 0:= sub_eq_zero.mpr (h C hC)
  funext u
  have hu:C u ^ 2 ≤ 0:= hz ▸ Finset.single_le_sum
    (f:= fun j => C j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ u)
  change (A u - B u)^2 ≤ 0 at hu
  nlinarith
lemma zFd
    (A:(Fin p → ι) → ℝ) (B:(Fin q → ι) → ℝ):
    zB7 (zB2 (zB7 A) (zB7 B)) =
      zB7 (zB2 A B):= by
  apply zFc (zB8 _) (zB8 _)
  intro C hC
  rw [zCU hC,zCU hC,
    zCZ hC]
end Green17.SymmetricChaos
end
section
open Filter WithLp MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
structure zFe (d:ℕ) where
  J:Type
  [finiteJ:Fintype J]
  [decidableJ:DecidableEq J]
  D:J → ℕ
  pos:∀j,0 < D j
  B:∀j,zFA ιn (D j)
  primitive:∀j,zFB ιn U (D j) (B j) ∈
    (zAA.zDB (zDK ιn U (D j)))ᗮ
  tag:Fin d → J
  enumeration:∀j,Fin (D j) ≃ {x // tag x = j}
instance {U:Ultrafilter ℕ} {ιn:ℕ → Type} [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)] {d:ℕ} (obj:zFe U ιn d):Fintype obj.J:= obj.finiteJ
instance {U:Ultrafilter ℕ} {ιn:ℕ → Type} [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)] {d:ℕ} (obj:zFe U ιn d):DecidableEq obj.J:= obj.decidableJ
def zFh (d:ℕ) (j:Unit):Fin d ≃ {x:Fin d // () = j}:=
  { toFun:= fun x => ⟨x,Subsingleton.elim _ _⟩
    invFun:= Subtype.val
    left_inv:= fun _ => rfl
    right_inv:= fun _ => Subtype.ext rfl }
def zFi {J K:Type} (D:J → ℕ) (E:K → ℕ)
    (B:∀j,zFA ιn (D j)) (C:∀k,zFA ιn (E k)):
∀l,zFA ιn (Sum.elim D E l)
  | .inl j => B j
  | .inr k => C k
def zFe.tensor {d:ℕ} (L:zFe U ιn d) (i:ℕ):
    (Fin d → ιn i) → ℝ:=
  zD9 L.tag L.D L.enumeration (fun j => ((L.B j).val i).val.ofLp)
def zFe.join {p q:ℕ}
    (A:zFe U ιn p) (B:zFe U ιn q):
    zFe U ιn (p+q) where
  J:= A.J ⊕ B.J
  D:= Sum.elim A.D B.D
  pos:= fun l => match l with
    | .inl j => A.pos j
    | .inr k => B.pos k
  B:= zFi ιn A.D B.D A.B B.B
  primitive:= fun l => match l with
    | .inl j => A.primitive j
    | .inr k => B.primitive k
  tag:= zFU A.tag B.tag
  enumeration:= zFZ A.tag B.tag A.D B.D A.enumeration B.enumeration
lemma zFe.zFj {p q:ℕ}
    (A:zFe U ιn p) (B:zFe U ιn q) (i:ℕ):
    (A.join U ιn B).tensor U ιn i = zB2 (A.tensor U ιn i) (B.tensor U ιn i):= by
  unfold zFe.tensor zFe.join
  rw [zFb]
  congr 1
  funext j
  cases j <;> rfl
def zFP.layout:
    {d:ℕ} → zFP U ιn d → zFe U ιn d
  | _,.leaf d hd A hA => {
      J:= Unit
      D:= fun _ => d
      pos:= fun _ => hd
      B:= fun _ => A
      primitive:= fun _ => hA
      tag:= fun _ => ()
      enumeration:= zFh d }
  | _,.join a b => (zFP.layout a).join U ιn (zFP.layout b)
lemma zFk {ι:Type} [Fintype ι] [DecidableEq ι] {d:ℕ}
    (A:(Fin d → ι) → ℝ) (hA:zBV A):zB7 A = A:= by
  apply zFc (zB8 _) hA
  exact fun C hC => zCU hC A
lemma zFP.zFl {d:ℕ}
    (T:zFP U ιn d) (i:ℕ):
    ((T.family U ιn).val i).val.ofLp = zB7 ((T.layout U ιn).tensor U ιn i):= by
  induction T with
  | leaf d hd A hA =>
    have h:((A.val i).val.ofLp) =
        zD9 (fun _:Fin d => ()) (fun _ => d) (zFh d)
          (fun _ => (A.val i).val.ofLp):= by
      funext x
      unfold zD9 zDT
      rw [Fintype.prod_unique]
      rfl
    change (A.val i).val.ofLp = zB7
      (zD9 (fun _:Fin d => ()) (fun _ => d) (zFh d)
        (fun _ => (A.val i).val.ofLp))
    exact ((congrArg zB7 h.symm).trans (zFk _ (A.val i).property)).symm
  | join a b ha hb =>
    simp only [zFP.family,zFP.layout,zFe.zFj]
    change zB7 (zB2 _ _) = _
    rw [ha,hb,zFd]
lemma zFP.zFm {d:ℕ}
    (T:zFP U ιn d) (i:ℕ):
    zBy (((T.family U ιn).val i).val.ofLp) =
      zEG (T.layout U ιn).D (fun j => (((T.layout U ιn).B j).val i).val.ofLp):= by
  rw [zFP.zFl U ιn T i,zCC]
  exact zEH _ _ _ _
end Green17.SymmetricChaos
end
section
open Set
namespace Green17
def zFn (n:ℕ) (y:ℂ):ℂ:=
  ∑ k ∈ Finset.range (n+1),y^k / (k.factorial:ℂ)
lemma zFo (c:ℂ) (n:ℕ):
    iteratedDeriv n (fun x:ℝ => Complex.exp ((x:ℂ)*c)) =
      fun x:ℝ => c^n * Complex.exp ((x:ℂ)*c):= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have h₀:HasDerivAt (fun y:ℝ => (y:ℂ)) (1:ℂ) x:= by
      change HasDerivAt Complex.ofRealCLM (1:ℂ) x
      exact Complex.ofRealCLM.hasDerivAt
    have h:= ((h₀.mul_const c).cexp).const_mul (c^n)
    rw [h.deriv,pow_succ]
    ring
lemma zFp (n:ℕ) (x:ℝ) (hx:0 ≤ x)
    (c:ℂ) (hc:c.re = 0) (hn:‖c‖ = 1):
    ‖Complex.exp ((x:ℂ)*c) - zFn n ((x:ℂ)*c)‖ ≤
      x^(n+1)/(n.factorial:ℝ):= by
  let f:= fun y:ℝ => Complex.exp ((y:ℂ)*c)
  let S:= Icc (0:ℝ) (x+1)
  have hx1:0 < x+1:= by linarith
  have hdiff:ContDiff ℝ ⊤ f:= by
    change ContDiff ℝ ⊤ (fun y:ℝ => Complex.exp (Complex.ofRealCLM y*c))
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hi (k:ℕ) (y:ℝ) (hy:y ∈ S):
      iteratedDerivWithin k f S y = c^k * f y:= by
    have hd:ContDiff ℝ (k:ℕ) f:= hdiff.of_le le_top
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx1)
      hd.contDiffAt hy]
    exact congrFun (zFo c k) y
  have hb (y:ℝ) (hy:y ∈ S):‖iteratedDerivWithin (n+1) f S y‖ ≤ 1:= by
    rw [hi _ _ hy,norm_mul,norm_pow,hn,one_pow,one_mul]
    dsimp [f]
    rw [Complex.norm_exp]
    simp [Complex.mul_re,hc]
  have hp:taylorWithinEval f n S 0 x = zFn n ((x:ℂ)*c):= by
    unfold taylorWithinEval taylorWithin zFn
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PolynomialModule.comp_eval]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_zero,
      PolynomialModule.eval_single,taylorCoeffWithin]
    rw [hi _ _ (show (0:ℝ) ∈ S from ⟨le_rfl,hx1.le⟩)]
    simp [f,Complex.real_smul,mul_pow,div_eq_mul_inv]
    ring
  have hdn:ContDiff ℝ (n+1:ℕ) f:= hdiff.of_le le_top
  have h:= taylor_mean_remainder_bound (f:= f) (C:= 1) hx1.le
    hdn.contDiffOn (show x ∈ S from ⟨hx,by linarith⟩) hb
  change ‖f x - taylorWithinEval f n S 0 x‖ ≤
    1 * (x-0)^(n+1)/(n.factorial:ℝ) at h
  rw [hp,one_mul,sub_zero] at h
  exact h
lemma zFq (n:ℕ) (x:ℝ):
    ‖zAI 1 x - zFn n ((x:ℂ)*Complex.I)‖ ≤
      |x|^(n+1)/(n.factorial:ℝ):= by
  have hphase:zAI 1 x = Complex.exp ((x:ℂ)*Complex.I):= by
    simp [zAI]
  rw [hphase]
  by_cases hx:0 ≤ x
  · rw [abs_of_nonneg hx]
    exact zFp n x hx Complex.I (by simp) (by simp)
  · have h:= zFp n (-x) (by linarith) (-Complex.I) (by simp) (by simp)
    have hz:((-x:ℝ):ℂ) * (-Complex.I) = (x:ℂ)*Complex.I:= by
      simp
    rw [hz] at h
    simpa only [abs_of_neg (lt_of_not_ge hx)] using h
end Green17
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17
lemma zFr (n:ℕ) (x:ℝ):
    zFn n ((x:ℂ)*Complex.I) =
      ∑ k ∈ Finset.range (n+1),(Complex.I^k/(k.factorial:ℂ)) * (x^k:ℝ):= by
  unfold zFn
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow,Complex.ofReal_pow]
  ring
variable {X:Type} [MeasurableSpace X] {μ:Measure X}
lemma zFs (f:X → ℝ)
    (h:∀k:ℕ,Integrable (fun x => (f x)^k) μ) (n:ℕ):
    Integrable (fun x => zFn n ((f x:ℂ)*Complex.I)) μ:= by
  simp_rw [zFr]
  exact integrable_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)
lemma zFt (f:X → ℝ)
    (h:∀k:ℕ,Integrable (fun x => (f x)^k) μ) (n:ℕ):
    (∫ x,zFn n ((f x:ℂ)*Complex.I) ∂μ) =
      ∑ k ∈ Finset.range (n+1),
        (Complex.I^k/(k.factorial:ℂ)) * Complex.ofReal (∫ x,(f x)^k ∂μ):= by
  simp_rw [zFr]
  rw [integral_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)]
  simp_rw [integral_const_mul,integral_complex_ofReal]
lemma zFu [IsProbabilityMeasure μ] (f:X → ℝ)
    (h:∀k:ℕ,Integrable (fun x => (f x)^k) μ) (n:ℕ) (hen:Even (n+1)):
    ‖(∫ x,zAI 1 (f x) ∂μ) - ∫ x,zFn n ((f x:ℂ)*Complex.I) ∂μ‖ ≤
      (∫ x,(f x)^(n+1) ∂μ) / (n.factorial:ℝ):= by
  have hr:Integrable (fun x => zFn n ((f x:ℂ)*Complex.I)) μ:=
    zFs f h n
  have hm:Integrable f μ:= by simpa only [pow_one] using h 1
  have hct:Continuous (zAI 1):= by
    unfold zAI
    change Continuous (fun x:ℝ => Complex.exp ((1:ℂ) * Complex.ofRealCLM x * Complex.I))
    fun_prop
  have hl:Integrable (fun x => zAI 1 (f x)) μ:=
    Integrable.of_bound (hct.comp_aestronglyMeasurable hm.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ => (zAJ _ _).le)
  have hi:Integrable (fun x => (f x)^(n+1) / (n.factorial:ℝ)) μ:=
    (h (n+1)).div_const _
  rw [← integral_sub hl hr,← integral_div]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hl.sub hr).norm hi (Filter.Eventually.of_forall fun x => ?_))
  simpa only [hen.pow_abs] using zFq n (f x)
lemma zFv
    {I:Type} {l:Filter I} (α:I → Type) [∀i,MeasurableSpace (α i)]
    (ρ:∀i,Measure (α i)) [∀i,IsProbabilityMeasure (ρ i)]
    (f:∀i,α i → ℝ) [IsProbabilityMeasure μ] (g:X → ℝ)
    (hpf:∀(i:I) (k:ℕ),Integrable (fun x => (f i x)^k) (ρ i))
    (hpg:∀k:ℕ,Integrable (fun x => (g x)^k) μ)
    (hm:∀k:ℕ,Tendsto (fun i => ∫ x,(f i x)^k ∂ρ i) l
      (𝓝 (∫ x,(g x)^k ∂μ)))
    (ht:∀ε:ℝ,0 < ε →∃n:ℕ,Even (n+1) ∧ (∫ x,(g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε):
    Tendsto (fun i => ∫ x,zAI 1 (f i x) ∂ρ i) l
      (𝓝 (∫ x,zAI 1 (g x) ∂μ)):= by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hen,herr⟩:= ht (ε/4) (by positivity)
  let P (i:I):= ∫ x,zFn n ((f i x:ℂ)*Complex.I) ∂ρ i
  let Q:= ∫ x,zFn n ((g x:ℂ)*Complex.I) ∂μ
  have hp:Tendsto P l (𝓝 Q):= by
    change Tendsto (fun i => ∫ x,zFn n ((f i x:ℂ)*Complex.I) ∂ρ i) l
      (𝓝 (∫ x,zFn n ((g x:ℂ)*Complex.I) ∂μ))
    simp_rw [zFt _ (hpf _) n]
    rw [zFt g hpg n]
    exact tendsto_finsetSum _ (fun k _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hm k)).const_mul _)
  have he:Tendsto (fun i => (∫ x,(f i x)^(n+1) ∂ρ i)/(n.factorial:ℝ)) l
      (𝓝 ((∫ x,(g x)^(n+1) ∂μ)/(n.factorial:ℝ))):=
    (hm (n+1)).div_const _
  have he':= (tendsto_order.1 he).2 (ε/3) (by linarith)
  have hp':= Metric.tendsto_nhds.1 hp (ε/3) (by positivity)
  filter_upwards [he',hp'] with i hei hpi
  rw [dist_eq_norm]
  have ha:= zFu (f i) (hpf i) n hen
  have hb:= zFu g hpg n hen
  let Z:= ∫ x,zAI 1 (f i x) ∂ρ i
  let W:= ∫ x,zAI 1 (g x) ∂μ
  change ‖Z-W‖ < ε
  have hh:‖Z-W‖ ≤ ‖Z-P i‖ + ‖P i-Q‖ + ‖W-Q‖:= by
    have h₀:Z-W = ((Z-P i)+(P i-Q))+(Q-W):= by abel
    rw [h₀]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_sub_rev]))
  rw [dist_eq_norm] at hpi
  linarith
end Green17
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type)
variable [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
lemma zFw (U:Ultrafilter I) (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (a b:J):
    zEe ιs U D B a b = zEe ιs U D B b a:= by
  have h:= primitive_covariance_integral_tendsto ιs U D B a b
  have h':= primitive_covariance_integral_tendsto ιs U D B b a
  have he:(fun i => ∫ x,chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i)) =
      fun i => ∫ x,chaos ((B b).val i).val.ofLp x * chaos ((B a).val i).val.ofLp x ∂std (ιs i):= by
    funext i
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_comm _ _
  rw [he] at h
  exact tendsto_nhds_unique h h'
lemma zFx [Fintype J] [DecidableEq J]
    (U:Ultrafilter I) (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j))):
    (Matrix.of (zEe ιs U D B)).PosSemidef:= by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    exact zFw ιs U D B b a
  · intro v
    let K:= zEe ιs U D B
    let f (i:I) (a:J) (x:ιs i → ℝ):= chaos ((B a).val i).val.ofLp x
    let F (i:I):= ∑ a,∑ b,(v a * v b) * ∫ x,f i a x * f i b x ∂std (ιs i)
    have hF:Tendsto F (U:Filter I) (𝓝 (∑ a,∑ b,(v a * v b) * K a b)):= by
      refine tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ => ?_))
      exact (primitive_covariance_integral_tendsto ιs U D B a b).const_mul _
    have hnon (i:I):0 ≤ F i:= by
      have hi (a b:J):Integrable (fun x => f i a x * f i b x) (std (ιs i)):=
        (zBx ((B a).val i).val.ofLp).integrable_mul (zBx ((B b).val i).val.ofLp)
      have he:F i = ∫ x,(∑ a,v a * f i a x)^2 ∂std (ιs i):= by
        unfold F
        simp_rw [← integral_const_mul]
        calc
          _ = ∑ a,∫ x,∑ b,(v a*v b) * (f i a x*f i b x) ∂std (ιs i):= by
            apply Finset.sum_congr rfl
            intro a _
            exact (integral_finsetSum Finset.univ (fun b _ => (hi a b).const_mul (v a*v b))).symm
          _ = ∫ x,∑ a,∑ b,(v a*v b) * (f i a x*f i b x) ∂std (ιs i):=
            (integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ (fun b _ =>
              (hi a b).const_mul (v a*v b)))).symm
          _ = _:= by
            apply integral_congr_ae
            filter_upwards with x
            simp only [pow_two,Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            ring
      rw [he]
      exact integral_nonneg (fun x => sq_nonneg _)
    have h:= ge_of_tendsto hF (Filter.Eventually.of_forall hnon)
    convert h using 1
    simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change v a * (K a b * v b) = (v a * v b) * K a b
    ring
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
lemma zFy (w:Fin 1 → ι) (a:ι):
    zBR w a = if w 0 = a then 1 else 0:= by
  unfold zBR
  by_cases h:w 0 = a
  · rw [if_pos h]
    letI:Unique {i:Fin 1 // w i = a}:= ⟨⟨⟨0,h⟩⟩,fun _ => Subsingleton.elim _ _⟩
    exact Fintype.card_unique
  · rw [if_neg h]
    letI:IsEmpty {i:Fin 1 // w i = a}:=
      ⟨fun i => h ((congrArg w (Subsingleton.elim i.val 0)).symm.trans i.property)⟩
    exact Fintype.card_eq_zero
lemma zFz (w:Fin 1 → ι) (x:ι → ℝ):
    raw (zBR w) x = x (w 0):= by
  classical
  unfold raw
  rw [Finset.prod_eq_single (w 0)]
  · rw [zFy,if_pos rfl]
    simp [zAB.H,Polynomial.hermite_one]
  · intro b _ hb
    rw [zFy,if_neg (Ne.symm hb)]
    simp [zAB.H,Polynomial.hermite_zero]
  · simp
lemma zF0 (A:(Fin 1 → ι) → ℝ) (x:ι → ℝ):
    chaos A x = ∑ a,A (fun _ => a) * x a:= by
  unfold chaos
  simp_rw [zFz]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
  intro w
  have h:(fun (_:Fin 1) => w 0) = w:= by
    funext i
    exact congrArg w (Subsingleton.elim _ _)
  rw [show (Equiv.funUnique (Fin 1) ι) w = w 0 from rfl,h]
lemma zF1 (S:Matrix ι ι ℝ) (hS:S.PosSemidef)
    (a b:ι):
    (∑ w:Fin 1 → ι,CFC.sqrt S a (w 0) * CFC.sqrt S b (w 0)) = S a b:= by
  have hs:(CFC.sqrt S)ᵀ = CFC.sqrt S:= by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsq:= CFC.sqrt_mul_sqrt_self S hS.nonneg
  calc
    _ = ∑ k,CFC.sqrt S a k * CFC.sqrt S b k:=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
    _ = (CFC.sqrt S * (CFC.sqrt S)ᵀ) a b:= by rw [Matrix.mul_apply]; rfl
    _ = _:= by rw [hs,hsq]
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
include hwk in
lemma zF2
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:List J):
    let S:= Matrix.of (zEe ιs U D B)
    Tendsto (fun i => ∫ x:ιs i → ℝ,(L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod
        ∂std (ιs i)) (U:Filter I)
      (𝓝 (∫ x:J → ℝ,(L.map (fun j => ∑ k,CFC.sqrt S j k * x k)).prod ∂std J)):= by
  dsimp only
  let S:= Matrix.of (zEe ιs U D B)
  have hS:= zFx ιs U D B
  let A (j:J) (w:Fin 1 → J):= CFC.sqrt S j (w 0)
  have h:= zE1 A L
  have hK:(fun a b => ∑ w,A a w * A b w) = zEe ιs U D B:= by
    funext a b
    exact zF1 S hS a b
  rw [hK] at h
  have he:
      (fun x:J → ℝ => (L.map (fun j => chaos (A j) x)).prod) =
      fun x => (L.map (fun j => ∑ k,CFC.sqrt S j k*x k)).prod:= by
    funext x
    have hv:(fun j => chaos (A j) x) = fun j => ∑ k,CFC.sqrt S j k*x k:= by
      funext j
      exact zF0 (A j) x
    rw [hv]
  have h':= zEx ιs U D hD B hB L
  rw [← h,he] at h'
  exact h'
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J X:Type} [Fintype J] [MeasurableSpace X]
lemma zF3 (c:J → ℝ) (y:J → ℝ) (p:ℕ):
    (∑ j,c j*y j)^p =
      ∑ u:Fin p → J,(∏ r,c (u r)) * ((List.ofFn u).map y).prod:= by
  classical
  have hh:= Fintype.prod_sum (fun (_:Fin p) (j:J) => c j*y j)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib,List.map_ofFn,List.prod_ofFn]
  rfl
lemma zF4 {μ:Measure X}
    (c:J → ℝ) (Y:J → X → ℝ) (p:ℕ)
    (h:∀u:Fin p → J,Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ):
    (∫ x,(∑ j,c j*Y j x)^p ∂μ) =
      ∑ u:Fin p → J,(∏ r,c (u r)) * (∫ x,((List.ofFn u).map (fun j => Y j x)).prod ∂μ):= by
  simp_rw [zF3]
  rw [integral_finsetSum _ (fun u _ => (h u).const_mul _)]
  simp only [integral_const_mul]
lemma zF5 {μ:Measure X}
    (c:J → ℝ) (Y:J → X → ℝ) (p:ℕ)
    (h:∀u:Fin p → J,Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ):
    Integrable (fun x => (∑ j,c j*Y j x)^p) μ:= by
  simp_rw [zF3]
  exact integrable_finsetSum _ (fun u _ => (h u).const_mul _)
variable [DecidableEq J]
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
include hwk in
lemma zF6
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:List J) (i:I):
    Integrable (fun x:ιs i → ℝ => (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod)
      (std (ιs i)):= by
  have h:= zEv ιs U D hD B hB
    (zEU (zEe ιs U D B) L) i
  simpa only [zEV] using h
include hwk in
lemma zF7 (M:Matrix J J ℝ) (L:List J):
    Integrable (fun x:J → ℝ => (L.map (fun j => ∑ k,M j k*x k)).prod) (std J):= by
  let U:Ultrafilter Unit:= pure ()
  let A:J → (Fin 1 → J) → ℝ:= fun j w => M j (w 0)
  let B:= fun j => zE0 (A j)
  have h:= zF6 (fun _:Unit => J) U (fun _ => 1)
    (fun _ => Nat.one_pos) B (fun j => zEz _ U (B j)) L ()
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have hv:(fun j => chaos (A j) x) = fun j => ∑ k,M j k*x k:= by
    funext j
    exact zF0 (A j) x
  change (L.map (fun j => chaos (A j) x)).prod = _
  rw [hv]
include hwk in
lemma zF8
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (c:J → ℝ) (p:ℕ):
    let S:= Matrix.of (zEe ιs U D B)
    Tendsto (fun i => ∫ x:ιs i → ℝ,(∑ j,c j * chaos ((B j).val i).val.ofLp x)^p
        ∂std (ιs i)) (U:Filter I)
      (𝓝 (∫ x:J → ℝ,(∑ j,c j * ∑ k,CFC.sqrt S j k*x k)^p ∂std J)):= by
  dsimp only
  let S:= Matrix.of (zEe ιs U D B)
  have ha (i:I):= zF4 (μ:= std (ιs i)) c
    (fun j x => chaos ((B j).val i).val.ofLp x) p
    (fun u => zF6 ιs U D hD B hB (List.ofFn u) i)
  have hb:= zF4 (μ:= std J) c
    (fun j x => ∑ k,CFC.sqrt S j k * x k) p
    (fun u => zF7 (CFC.sqrt S) (List.ofFn u))
  change Tendsto (fun i => ∫ x:ιs i → ℝ,(∑ j,c j * chaos ((B j).val i).val.ofLp x)^p
    ∂std (ιs i)) (U:Filter I)
    (𝓝 (∫ x:J → ℝ,(∑ j,c j * ∑ k,CFC.sqrt S j k*x k)^p ∂std J))
  rw [hb]
  simp_rw [ha]
  exact tendsto_finsetSum _ (fun u _ =>
    (zF2 ιs U D hD B hB (List.ofFn u)).const_mul _)
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17
lemma zF9 {X:Type} [MeasurableSpace X] {μ:Measure X}
    (g:X → ℝ) (hg:Integrable (fun x => Real.exp (2*|g x|)) μ)
    (hgpow:∀k:ℕ,Integrable (fun x => (g x)^k) μ):
∀ε:ℝ,0 < ε →
∃n:ℕ,Even (n+1) ∧ (∫ x,(g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε:= by
  intro ε hε
  let M:= ∫ x,Real.exp (2*|g x|) ∂μ
  have hp:Tendsto (fun m:ℕ => (1/2:ℝ)^(m+1)*M) atTop (𝓝 0):= by
    have h:= tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(0:ℝ) ≤ 1/2)
      (by norm_num:(1/2:ℝ)<1)
    simpa only [pow_succ,mul_zero,zero_mul] using ((h.mul_const (1/2:ℝ)).mul_const M)
  obtain ⟨m,hm⟩:= ((tendsto_order.mp hp).2 ε hε).exists
  let p:= 2*(m+1)
  let n:= p-1
  have hpn:n+1=p:= by dsimp [n,p]; omega
  have even:Even (n+1):= by rw [hpn]; exact ⟨m+1,two_mul _⟩
  have hs (m:ℕ):2*(m+1) ≤ 2^(m+1):= by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hs':(p:ℝ) ≤ (2:ℝ)^(m+1):= by exact_mod_cast hs m
  have hcoef:(p:ℝ)*(1/2:ℝ)^p ≤ (1/2:ℝ)^(m+1):= by
    refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq ?_
    dsimp [p]
    rw [pow_mul,← mul_pow]
    norm_num
  have hpoint (x:X):(g x)^(n+1)/(n.factorial:ℝ) ≤
      (1/2:ℝ)^(m+1) * Real.exp (2*|g x|):= by
    have h:= Real.pow_div_factorial_le_exp (x:= 2*|g x|) (by positivity) p
    rw [mul_pow] at h
    have hfact:(p.factorial:ℝ) = (p:ℝ)*(n.factorial:ℝ):= by
      rw [← hpn,Nat.factorial_succ]
      norm_num
    have he:(g x)^(n+1)/(n.factorial:ℝ) =
        ((p:ℝ)*(1/2:ℝ)^p) * ((2:ℝ)^p * |g x|^p / (p.factorial:ℝ)):= by
      rw [← even.pow_abs,hpn,hfact]
      have hpos:(p:ℝ) ≠ 0:= by dsimp [p]; positivity
      field_simp
      rw [← mul_pow,← mul_pow]
      congr 1
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  refine ⟨n,even,?_⟩
  rw [← integral_div]
  have hh:= integral_mono_ae ((hgpow (n+1)).div_const (n.factorial:ℝ))
    (hg.const_mul ((1/2:ℝ)^(m+1))) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  exact hh.trans_lt hm
namespace SymmetricChaos
open HermiteProduct
lemma zGA {J:Type} [Fintype J] (v:J → ℝ):
    Integrable (fun x:J → ℝ => Real.exp (2*|∑ j,v j*x j|)) (std J):= by
  have h (a:ℝ):Integrable (fun x:J → ℝ => Real.exp (a*∑ j,v j*x j)) (std J):= by
    simp only [Finset.mul_sum,Real.exp_sum,← mul_assoc]
    exact Integrable.fintype_prod (fun j => integrable_exp_mul_gaussianReal (a*v j))
  have hp:= h 2
  have hn:= h (-2)
  refine (hp.add hn).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le,Pi.add_apply]
    by_cases hx:0 ≤ ∑ j,v j*x j
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
end SymmetricChaos
end Green17
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
include hwk in
lemma zGB
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (c:J → ℝ):
    let S:= Matrix.of (zEe ιs U D B)
    Tendsto (fun i => ∫ x:ιs i → ℝ,zAI 1 (∑ j,c j * chaos ((B j).val i).val.ofLp x)
        ∂std (ιs i)) (U:Filter I)
      (𝓝 (∫ x:J → ℝ,zAI 1 (∑ j,c j * ∑ k,CFC.sqrt S j k*x k) ∂std J)):= by
  dsimp only
  letI:∀i,IsProbabilityMeasure (std (ιs i)):=
    fun i => inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _:ιs i => gaussianReal 0 1)))
  letI:IsProbabilityMeasure (std J):=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _:J => gaussianReal 0 1)))
  let S:= Matrix.of (zEe ιs U D B)
  let f (i:I) (x:ιs i → ℝ):= ∑ j,c j * chaos ((B j).val i).val.ofLp x
  let g (x:J → ℝ):= ∑ j,c j * ∑ k,CFC.sqrt S j k*x k
  change Tendsto (fun i => ∫ x,zAI 1 (f i x) ∂std (ιs i))
    (U:Filter I) (𝓝 (∫ x,zAI 1 (g x) ∂std J))
  have hf (i:I) (p:ℕ):Integrable (fun x => (f i x)^p) (std (ιs i)):=
    zF5 c _ p
      (fun u => zF6 ιs U D hD B hB (List.ofFn u) i)
  have hg (p:ℕ):Integrable (fun x => (g x)^p) (std J):=
    zF5 c _ p
      (fun u => zF7 (CFC.sqrt S) (List.ofFn u))
  have hge:Integrable (fun x => Real.exp (2*|g x|)) (std J):= by
    let v (k:J):= ∑ j,c j*CFC.sqrt S j k
    have he (x:J → ℝ):g x = ∑ k,v k*x k:= by
      dsimp [g,v]
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    simpa only [← he] using zGA v
  apply zFv (fun i => ιs i → ℝ) (fun i => std (ιs i)) f g hf hg
  · exact fun p => zF8 ιs U D hD B hB c p
  · exact zF9 g hge hg
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology RealInnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
def zGC (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I) (x:ιs i → ℝ):EuclideanSpace ℝ J:=
  toLp 2 (fun j => chaos ((B j).val i).val.ofLp x)
lemma zGD (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j))) (i:I):
    Continuous (zGC ιs D B i):= by
  unfold zGC
  exact (PiLp.continuous_toLp 2 (fun _:J => ℝ)).comp (continuous_pi fun j => zBw _)
def zGE (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I):Measure (EuclideanSpace ℝ J):=
  (std (ιs i)).map (zGC ιs D B i)
instance zGF (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j))) (i:I):
    IsProbabilityMeasure (zGE ιs D B i):= by
  letI:IsProbabilityMeasure (std (ιs i)):=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _:ιs i => gaussianReal 0 1)))
  exact (Measure.isProbabilityMeasure_map_iff (zGD ιs D B i).measurable.aemeasurable).2 inferInstance
lemma zGG (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I) (t:EuclideanSpace ℝ J):
    charFun (zGE ιs D B i) t =
      ∫ x:ιs i → ℝ,zAI 1 (∑ j,t.ofLp j * chaos ((B j).val i).val.ofLp x) ∂std (ιs i):= by
  rw [charFun_apply,zGE,
    integral_map (zGD ιs D B i).measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [zGC,zAI,PiLp.inner_apply,mul_comm]
lemma zGH (S:Matrix J J ℝ) (t:EuclideanSpace ℝ J):
    charFun (multivariateGaussian 0 S) t =
      ∫ x:J → ℝ,zAI 1 (∑ j,t.ofLp j * ∑ k,CFC.sqrt S j k*x k) ∂std J:= by
  rw [charFun_apply,multivariateGaussian]
  let M:= CFC.sqrt S
  have hf:(fun x:EuclideanSpace ℝ J => 0 + Matrix.toEuclideanCLM (𝕜:= ℝ) M x) =
      (Matrix.toEuclideanCLM (𝕜:= ℝ) M:EuclideanSpace ℝ J → EuclideanSpace ℝ J):= by
    funext x
    exact zero_add _
  change (∫ y,Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)
    ∂(stdGaussian (EuclideanSpace ℝ J)).map (fun x => 0 + Matrix.toEuclideanCLM (𝕜:= ℝ) M x)) = _
  rw [hf,← map_pi_eq_stdGaussian]
  rw [integral_map (Matrix.toEuclideanCLM (𝕜:= ℝ) M).continuous.measurable.aemeasurable
      (by fun_prop)]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [Matrix.mulVec,dotProduct,PiLp.inner_apply,zAI,M,mul_comm]
include hwk in
lemma zGI
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (t:EuclideanSpace ℝ J):
    Tendsto (fun i => charFun (zGE ιs D B i) t) (U:Filter I)
      (𝓝 (charFun (multivariateGaussian 0 (Matrix.of (zEe ιs U D B))) t)):= by
  simp_rw [zGG,zGH]
  exact zGB ιs U D hD B hB t.ofLp
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp BoundedContinuousFunction Real
open scoped BigOperators Topology RealInnerProductSpace ENNReal
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1600000 in
lemma zGJ (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j))):
∃C:ℝ,0 ≤ C ∧∀i:I,
      Integrable (fun z:EuclideanSpace ℝ J => ‖z‖ ^ 2) (zGE ιs D B i) ∧
      (∫ z:EuclideanSpace ℝ J,‖z‖ ^ 2 ∂zGE ιs D B i) ≤ C:= by
  classical
  choose R hR using fun j => (B j).property
  let C j:= ((D j).factorial:ℝ) * max (R j) 0 ^ 2
  refine ⟨∑ j,C j,Finset.sum_nonneg (fun j _ => by dsimp [C]; positivity),fun i => ?_⟩
  let v:= zGC ιs D B i
  have hv:= zGD ιs D B i
  have hfun:(fun x => ‖v x‖ ^ 2) = fun x:ιs i → ℝ =>
      ∑ j,chaos ((B j).val i).val.ofLp x * chaos ((B j).val i).val.ofLp x:= by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change chaos ((B j).val i).val.ofLp x ^ 2 = _
    ring
  have hi j:= zBi ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  have hm:AEMeasurable v (std (ιs i)):= hv.measurable.aemeasurable
  change Integrable _ ((std (ιs i)).map v) ∧ (∫ z,‖z‖ ^ 2 ∂(std (ιs i)).map v) ≤ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    change Integrable (fun x => ‖v x‖ ^ 2) _
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map hm (by fun_prop),hfun,integral_finsetSum _ (fun j _ => hi j)]
    refine Finset.sum_le_sum fun j _ => (zBv _).trans ?_
    have hnorm:zBt ((B j).val i).val.ofLp = ‖(B j).val i‖:= by
      change _ = ‖((B j).val i).val‖
      simpa using zCW ((B j).val i).val.ofLp
    rw [hnorm]
    dsimp [C]
    gcongr
    exact (hR j i).trans (le_max_left _ _)
lemma zGK
    {E:Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ:I → Measure E) [∀i,IsFiniteMeasure (μ i)]
    (C:ℝ) (hC:0 ≤ C)
    (h:∀i,Integrable (fun z => ‖z‖ ^ 2) (μ i) ∧ (∫ z,‖z‖ ^ 2 ∂μ i) ≤ C):
    IsTightMeasureSet (Set.range μ):= by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  by_cases he:ε = ⊤
  · exact ⟨∅,isCompact_empty,by simp [he]⟩
  have hεr:0 < ε.toReal:= ENNReal.toReal_pos hε.ne' he
  let R:= 1 + C / ε.toReal
  have hR:0 < R:= by dsimp [R]; positivity
  have hR1:1 ≤ R:= by dsimp [R]; linarith [div_nonneg hC hεr.le]
  have hRε:C ≤ R ^ 2 * ε.toReal:= by
    have hq:C / ε.toReal ≤ R:= by dsimp [R]; linarith
    have hm:= (div_le_iff₀ hεr).mp hq
    exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) hεr.le)
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨i,rfl⟩
  have hs:(Metric.closedBall (0:E) R)ᶜ ⊆ {z:E | R ^ 2 ≤ ‖z‖ ^ 2}:= by
    intro z hz
    have hz':R < ‖z‖:= by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    exact (pow_le_pow_left₀ hR.le hz'.le 2)
  refine (measure_mono hs).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he]
  have hm:= (mul_meas_ge_le_integral_of_nonneg (μ:= μ i)
    (Eventually.of_forall fun z => sq_nonneg ‖z‖) (h i).1 (R ^ 2)).trans (h i).2
  change R ^ 2 * ((μ i) {z:E | R ^ 2 ≤ ‖z‖ ^ 2}).toReal ≤ C at hm
  exact le_of_mul_le_mul_left (hm.trans hRε) (sq_pos_of_pos hR)
def zGL (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I):ProbabilityMeasure (EuclideanSpace ℝ J):=
  ⟨zGE ιs D B i,inferInstance⟩
lemma zGM {F:Filter I}
    {μ:I → ProbabilityMeasure (EuclideanSpace ℝ J)}
    {ν:ProbabilityMeasure (EuclideanSpace ℝ J)}
    (ht:IsTightMeasureSet (Set.range fun i => (μ i:Measure (EuclideanSpace ℝ J))))
    (hc:∀t:EuclideanSpace ℝ J,
      Tendsto (fun i => charFun (μ i:Measure (EuclideanSpace ℝ J)) t) F
        (𝓝 (charFun (ν:Measure (EuclideanSpace ℝ J)) t))):
    Tendsto μ F (𝓝 ν):= by
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints (𝕜:= ℂ) ht
    (A:= charPoly continuous_probChar (L:= innerₗ (EuclideanSpace ℝ J)) continuous_inner) ?_ ?_
  · refine separatesPoints_charPoly continuous_probChar probChar_ne_one _ ?_
    exact fun v hv => DFunLike.ne_iff.mpr ⟨v,inner_self_ne_zero.mpr hv⟩
  · exact fun _ => ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun hc
include hwk in
lemma zGN
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ):
    Tendsto (zGL ιs D B) (U:Filter I)
      (𝓝 (⟨multivariateGaussian 0 (Matrix.of (zEe ιs U D B)),inferInstance⟩:
        ProbabilityMeasure (EuclideanSpace ℝ J))):= by
  obtain ⟨C,hC,h⟩:= zGJ ιs D B
  have ht:= zGK (zGE ιs D B) C hC h
  refine zGM (μ:= zGL ιs D B) ?_ ?_
  · exact ht
  · intro t
    exact zGI ιs U D hD B hB t
include hwk in
lemma zGO
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (P:EuclideanSpace ℝ J → ℝ) (hP:Continuous P) (t:ℝ):
    Tendsto (fun i => ∫ x:ιs i → ℝ,zAI t (P (zGC ιs D B i x)) ∂std (ιs i))
      (U:Filter I)
      (𝓝 (∫ z,zAI t (P z) ∂multivariateGaussian 0 (Matrix.of (zEe ιs U D B)))):= by
  have hc:Continuous (fun z => zAI t (P z)):= by unfold zAI; fun_prop
  let g:EuclideanSpace ℝ J →ᵇ ℂ:= BoundedContinuousFunction.mkOfBound
    ⟨_,hc⟩ 2 (fun x y => by
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      change ‖zAI t (P x)‖ + ‖zAI t (P y)‖ ≤ 2
      norm_num [zAJ])
  have hw:= (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (zGN ιs U D hD B hB) g
  change Tendsto (fun i => ∫ z,zAI t (P z) ∂zGE ιs D B i)
    (U:Filter I) _ at hw
  have he (i:I):(∫ z,zAI t (P z) ∂zGE ιs D B i) =
      ∫ x:ιs i → ℝ,zAI t (P (zGC ιs D B i x)) ∂std (ιs i):= by
    rw [zGE,integral_map
      (zGD ιs D B i).measurable.aemeasurable hc.aestronglyMeasurable]
  simpa only [he,g,BoundedContinuousFunction.mkOfBound_coe,ContinuousMap.coe_mk,
    ProbabilityMeasure.coe_mk] using hw
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.SymmetricChaos
lemma zGP {I:Type} (μ:I → Measure (ℕ → ℝ))
    (h:∀j:ℕ,IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x j)):
    IsTightMeasureSet (Set.range μ):= by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j:ℕ):ℝ≥0∞:= 2 ^ (-1 - (j:ℤ))
  have hw (j:ℕ):0 < ε * w j:= by
    apply ENNReal.mul_pos hε.ne'
    change (2:ℝ≥0∞) ^ (-1 - (j:ℤ)) ≠ 0
    rw [show -1 - (j:ℤ) = -((j + 1:ℕ):ℤ) by omega,ENNReal.zpow_neg,zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose K hK hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w j) (hw j)
  refine ⟨Set.pi Set.univ K,(by convert isCompact_pi_infinite hK using 1; ext x; simp [Set.mem_pi]),?_⟩
  rintro _ ⟨i,rfl⟩
  have he:(Set.pi Set.univ K)ᶜ = ⋃ j:ℕ,(fun x:ℕ → ℝ => x j) ⁻¹' (K j)ᶜ:= by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j,ε * w j:= by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← Measure.map_apply (measurable_pi_apply j) (hK j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ = ε:= by rw [ENNReal.tsum_mul_left]; simp [w,ENNReal.tsum_two_zpow_neg_add_one]
lemma zGQ {I:Type} (U:Ultrafilter I)
    (μ:I → ProbabilityMeasure (ℕ → ℝ))
    (h:∀j:ℕ,IsTightMeasureSet
      (Set.range fun i => (μ i:Measure (ℕ → ℝ)).map fun x => x j)):
∃ν:ProbabilityMeasure (ℕ → ℝ),Tendsto μ (U:Filter I) (𝓝 ν):= by
  have ht:= zGP (fun i => (μ i:Measure (ℕ → ℝ))) h
  have he:{((m:ProbabilityMeasure (ℕ → ℝ)):Measure (ℕ → ℝ)) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i:Measure (ℕ → ℝ))):= by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc:IsCompact (closure (Set.range μ)):=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact ht)
  obtain ⟨ν,_,hν⟩:= hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zGR
    (D:ℕ → ℕ) (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I):ProbabilityMeasure (ℕ → ℝ):= by
  letI:IsProbabilityMeasure (std (ιs i)):= inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _:ιs i => gaussianReal 0 1)))
  let p:ProbabilityMeasure (ιs i → ℝ):= ⟨std (ιs i),inferInstance⟩
  exact p.map (f:= fun x j => chaos ((B j).val i).val.ofLp x) (measurable_pi_iff.mpr (fun j => (zBw _).measurable)).aemeasurable
lemma zGS
    (D:ℕ → ℕ) (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (j:ℕ):
    IsTightMeasureSet (Set.range fun i =>
      (zGR ιs D B i:Measure (ℕ → ℝ)).map fun x => x j):= by
  let μ (i:I):= (std (ιs i)).map (chaos ((B j).val i).val.ofLp)
  have he (i:I):(zGR ιs D B i:Measure (ℕ → ℝ)).map
      (fun x => x j) = μ i:= by
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map (fun x:ℕ → ℝ => x j) = _
    rw [Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda (fun x k => chaos ((B k).val i).val.ofLp x) (fun k => (zBw _).measurable))]
    rfl
  simp_rw [he]
  letI (i:I):IsProbabilityMeasure (μ i):=
    letI:IsProbabilityMeasure (std (ιs i)):= inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _:ιs i => gaussianReal 0 1)))
    (Measure.isProbabilityMeasure_map_iff (zBw _).measurable.aemeasurable).2 inferInstance
  obtain ⟨R,hR⟩:= (B j).property
  refine zGK μ ((D j).factorial * max R 0 ^ 2) (by positivity) fun i => ?_
  let Y:= chaos ((B j).val i).val.ofLp
  have hm:= (zBw ((B j).val i).val.ofLp).measurable.aemeasurable (μ:= std (ιs i))
  change Integrable (fun z:ℝ => ‖z‖^2) ((std (ιs i)).map Y) ∧ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    simpa [Function.comp_def,Real.norm_eq_abs,sq_abs,pow_two] using
      zBi ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  · change (∫ z:ℝ,‖z‖^2 ∂(std (ιs i)).map Y) ≤ _
    rw [integral_map hm (by fun_prop)]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
    refine (zBv _).trans ?_
    rw [zCW]
    have hb:‖toLp 2 ((B j).val i).val.ofLp‖ ≤ max R 0:= (hR i).trans (le_max_left _ _)
    gcongr
    simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hb 2
include hwk in
lemma zGT (U:Ultrafilter I)
    (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ):
∃ν:ProbabilityMeasure (ℕ → ℝ),
      Tendsto (zGR ιs D B) (U:Filter I) (𝓝 ν) ∧
∀(J:Type) [Fintype J] [DecidableEq J] (f:J → ℕ),
        ((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j)))):= by
  obtain ⟨ν,hν⟩:= zGQ U
    (zGR ιs D B) (zGS ιs D B)
  refine ⟨ν,hν,?_⟩
  intro J _ _ f
  let g:(ℕ → ℝ) → EuclideanSpace ℝ J:= fun x => toLp 2 (fun j => x (f j))
  have hg:Continuous g:= (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have hgν:= ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hg
  have he (i:I):(zGR ιs D B i).map hg.measurable.aemeasurable =
      zGL ιs (D ∘ f) (fun j => B (f j)) i:= by
    apply Subtype.ext
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map g = _
    rw [Measure.map_map hg.measurable (measurable_pi_lambda (fun x k => chaos ((B k).val i).val.ofLp x) (fun k => (zBw _).measurable))]
    rfl
  simp_rw [he] at hgν
  exact congrArg (fun m:ProbabilityMeasure (EuclideanSpace ℝ J) => m.toMeasure)
    (tendsto_nhds_unique hgν
      (zGN ιs U (D ∘ f) (fun j => hD (f j)) _ (fun j => hB (f j))))
end Green17.SymmetricChaos
end
section
namespace Green17.SymmetricChaos
variable {J E:Type} [TopologicalSpace E]
lemma zGU (K:J → J → ℝ) (z:E → J → ℝ)
    (hz:∀j,Continuous fun x => z x j) (L:List J):
    Continuous fun x => zEK K (z x) L:= by
  match L with
  | [] => simpa only [zEL] using (continuous_const:Continuous (fun _:E => (1:ℝ)))
  | a::L =>
    simp only [zEM]
    exact ((hz a).mul (zGU K z hz L)).sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (zGU K z hz (L.eraseIdx j.val)))
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons,List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
lemma zGV (K:J → J → ℝ) (z:E → J → ℝ)
    (hz:∀j,Continuous fun x => z x j) (L:zEO J):
    Continuous fun x => zEP K (z x) L:= by
  induction L with
  | nil => simpa [zEP] using (continuous_const:Continuous (fun _:E => (0:ℝ)))
  | cons t L ih =>
    change Continuous (fun x => t.1 * zEK K (z x) t.2 + zEP K (z x) L)
    exact (continuous_const.mul (zGU K z hz t.2)).add ih
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Green17
lemma zGW (t x y:ℝ):
    ‖zAI t x - zAI t y‖ ≤ ‖t‖ * ‖x - y‖:= by
  have h:zAI t x = zAI t (x-y) * zAI t y:= by
    unfold zAI
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h,← sub_one_mul,norm_mul,zAJ,mul_one,← norm_mul]
  unfold zAI
  rw [← Complex.ofReal_mul,mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
lemma zGX (f:Ω →₂[μ] ℝ):(∫ x,‖f x‖ ∂μ) ≤ ‖f‖:= by
  have hf:= Lp.memLp f
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num:(1:ℝ≥0∞) ≤ 2) hf.aestronglyMeasurable)
lemma zGY {f:Ω → ℝ} (hf:AEStronglyMeasurable f μ) (t:ℝ):
    Integrable (fun x => zAI t (f x)) μ:= by
  refine (integrable_const (1:ℝ)).mono ?_ (.of_forall fun x => by rw [zAJ]; norm_num)
  have h:Continuous (zAI t):= by unfold zAI; fun_prop
  exact h.comp_aestronglyMeasurable hf
lemma zGZ (t:ℝ) (f g:Ω →₂[μ] ℝ):
    ‖(∫ x,zAI t (f x) ∂μ) - (∫ x,zAI t (g x) ∂μ)‖ ≤ ‖t‖ * ‖f-g‖:= by
  rw [← integral_sub (zGY (Lp.aestronglyMeasurable f) t)
    (zGY (Lp.aestronglyMeasurable g) t)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x,‖t‖ * ‖(f-g) x‖ ∂μ:= by
      refine integral_mono_ae
        ((zGY (Lp.aestronglyMeasurable f) t).sub
          (zGY (Lp.aestronglyMeasurable g) t)).norm
        (((Lp.memLp (f-g)).integrable (by norm_num)).norm.const_mul ‖t‖) ?_
      filter_upwards [Lp.coeFn_sub f g] with x hx
      rw [hx]
      exact zGW t _ _
    _ = ‖t‖ * (∫ x,‖(f-g) x‖ ∂μ):= integral_const_mul _ _
    _ ≤ _:= mul_le_mul_of_nonneg_left (zGX (f-g)) (norm_nonneg _)
end Green17
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zGa (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j))) (i:I):
    zEO J → (ιs i → ℝ) →₂[std (ιs i)] ℝ
  | [] => 0
  | (c,L)::T => c • zEY D (fun j => ((B j).val i).val.ofLp) L +
      zGa D B i T
include hwk in
lemma zGb (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (T:zEO J):
∃F:(i:I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      zEn ιs F ∧
      (∀i,(F i:(ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        zEP (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) T) ∧
      Tendsto (fun i => ‖F i - zGa ιs D B i T‖) (U:Filter I) (𝓝 0):= by
  induction T with
  | nil =>
    refine ⟨fun _ => 0,zEn.zero ιs,fun i => ?_,?_⟩
    · filter_upwards [Lp.coeFn_zero (E:= ℝ) (p:= 2) (μ:= std (ιs i))] with x hx
      simpa only [zEP,List.map_nil,List.sum_nil,Pi.zero_apply] using hx
    · simp only [zGa,sub_self,norm_zero]
      exact tendsto_const_nhds
  | cons t T ih =>
    obtain ⟨c,L⟩:= t
    obtain ⟨F,hF,hfa,hfd⟩:= zEp ιs U D hD B hB L
    obtain ⟨G,hG,hga,hgd⟩:= ih
    let V:(i:I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ:= fun i => c • F i + G i
    refine ⟨V,zEn.add ιs (zEn.smul ιs (fun _ => c) hF) hG,fun i => ?_,?_⟩
    · filter_upwards [Lp.coeFn_add (c • F i) (G i),Lp.coeFn_smul c (F i),hfa i,hga i]
        with x ha hs hf hg
      change V i x = c * zEK (zEe ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L +
        zEP (zEe ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) T
      change V i x = _ at ha
      rw [ha]
      change (c • F i) x + G i x = _
      rw [hs]
      change c * F i x + G i x = _
      rw [hf,hg]
    · have hS:Tendsto (fun i => ‖c‖ * ‖F i - zEY D (fun j => ((B j).val i).val.ofLp) L‖ +
          ‖G i - zGa ιs D B i T‖) (U:Filter I) (𝓝 0):= by
        simpa using (hfd.const_mul ‖c‖).add hgd
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hS
      refine Eventually.of_forall fun i => ?_
      unfold V
      rw [zGa,add_sub_add_comm,← smul_sub]
      exact (norm_add_le _ _).trans (by rw [norm_smul])
variable [Fintype J] [DecidableEq J]
include hwk in
lemma zGc (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (L:zEO J) (t:ℝ):
    Tendsto (fun i => ∫ x,zAI t
      ((zGa ιs D B i L) x) ∂std (ιs i))
      (U:Filter I) (𝓝 (∫ z:EuclideanSpace ℝ J,zAI t
        (zEP (zEe ιs U D B) z.ofLp L)
        ∂multivariateGaussian 0 (Matrix.of (zEe ιs U D B)))):= by
  let P:EuclideanSpace ℝ J → ℝ:= fun z =>
    zEP (zEe ιs U D B) z.ofLp L
  have hP:Continuous P:= zGV _ _ (fun j => by fun_prop) _
  have hmain:= zGO ιs U D hD B hB P hP t
  obtain ⟨F,_,hae,hclose⟩:= zGb ιs U D hD B hB L
  let W (i:I):= zGa ιs D B i L
  let A (i:I):= ∫ x,zAI t (W i x) ∂std (ιs i)
  let C (i:I):= ∫ x:ιs i → ℝ,zAI t (P (zGC ιs D B i x)) ∂std (ιs i)
  have hsmall:Tendsto (fun i => C i - A i) (U:Filter I) (𝓝 0):= by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hb:Tendsto (fun i => ‖t‖ * ‖F i - W i‖) (U:Filter I) (𝓝 0):= by
      simpa using hclose.const_mul ‖t‖
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    refine .of_forall fun i => ?_
    letI:IsProbabilityMeasure (std (ιs i)):= inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _:ιs i => gaussianReal 0 1)))
    have he:(∫ x,zAI t (F i x) ∂std (ιs i)) = C i:= by
      apply integral_congr_ae
      filter_upwards [hae i] with x hx
      exact congrArg (zAI t) hx
    change ‖C i - A i‖ ≤ _
    rw [← he]
    exact zGZ t (F i) (W i)
  have h:= hmain.sub hsmall
  change Tendsto (fun i => C i - (C i - A i)) _ _ at h
  simpa [A,W] using h
end Green17.SymmetricChaos
end
section
open MvPolynomial
namespace Green17.SymmetricChaos
variable {J:Type}
def zGd (K:J → J → ℝ):List J → MvPolynomial J ℝ
  | [] => 1
  | a::L => X a * zGd K L -
      ∑ j:Fin L.length,C (K a (L.get j)) * zGd K (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons,List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
lemma zGe (K:J → J → ℝ) (x:J → ℝ) (L:List J):
    eval x (zGd K L) = zEK K x L:= by
  match L with
  | [] => simp [zGd]
  | a::L =>
    rw [zGd,zEM]
    simp only [map_sub,map_mul,eval_X,map_sum,eval_C]
    congr 1
    · rw [zGe]
    · exact Finset.sum_congr rfl (fun j _ => by rw [zGe])
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons,List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
def zGf (K:J → J → ℝ):zEO J → MvPolynomial J ℝ
  | [] => 0
  | (c,L)::T => C c * zGd K L + zGf K T
lemma zGg (K:J → J → ℝ) (x:J → ℝ) (T:zEO J):
    eval x (zGf K T) = zEP K x T:= by
  induction T with
  | nil => simp [zGf,zEP]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change eval x (C c * zGd K L + zGf K T) =
      c * zEK K x L + zEP K x T
    rw [map_add,map_mul,eval_C,zGe,ih]
lemma zGh (u:J →₀ ℕ) (c:ℝ):
∃L:List J,∀x:J → ℝ,eval x (monomial u c) = c * (L.map x).prod:= by
  have h (v:J →₀ ℕ) (a:ℝ):= induction_on_monomial
    (motive:= fun p =>∃b:ℝ,∃L:List J,∀x:J → ℝ,eval x p = b * (L.map x).prod)
    (fun b => ⟨b,[],fun x => by simp⟩)
    (fun p j ⟨b,L,hL⟩ => ⟨b,j::L,fun x => by
      rw [map_mul,eval_X,hL,List.map_cons,List.prod_cons]; ring⟩) v a
  obtain ⟨b,L,hL⟩:= h u c
  have hb:c=b:= by simpa [eval_monomial,Finsupp.prod] using hL (fun _ => 1)
  exact ⟨L,fun x => hb ▸ hL x⟩
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter MvPolynomial Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
include hwk in
lemma zGi
    (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (P:MvPolynomial J ℝ):
    let q (i:I) (x:ιs i → ℝ) (j:J):= chaos ((B j).val i).val.ofLp x
    let S:= Matrix.of (zEe ιs U D B)
    let z (x:J → ℝ) (j:J):= ∑ k,CFC.sqrt S j k * x k
    (∀i,Integrable (fun x => eval (q i x) P) (std (ιs i))) ∧
    Integrable (fun x => eval (z x) P) (std J) ∧
    Tendsto (fun i => ∫ x,eval (q i x) P ∂std (ιs i)) (U:Filter I)
      (𝓝 (∫ x,eval (z x) P ∂std J)):= by
  dsimp only
  let q (i:I) (x:ιs i → ℝ) (j:J):= chaos ((B j).val i).val.ofLp x
  let S:= Matrix.of (zEe ιs U D B)
  let z (x:J → ℝ) (j:J):= ∑ k,CFC.sqrt S j k * x k
  change (∀i,Integrable (fun x => eval (q i x) P) (std (ιs i))) ∧
    Integrable (fun x => eval (z x) P) (std J) ∧
    Tendsto (fun i => ∫ x,eval (q i x) P ∂std (ιs i)) (U:Filter I)
      (𝓝 (∫ x,eval (z x) P ∂std J))
  induction P using MvPolynomial.induction_on' with
  | monomial v c =>
    obtain ⟨L,hL⟩:= zGh v c
    simp_rw [hL]
    refine ⟨fun i => (zF6 ιs U D hD B hB L i).const_mul c,
      (zF7 (CFC.sqrt S) L).const_mul c,?_⟩
    simp_rw [integral_const_mul]
    exact (zF2 ιs U D hD B hB L).const_mul c
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨fun i => (hP.1 i).add (hQ.1 i),hP.2.1.add hQ.2.1,?_⟩
    have hi (i:I):= integral_add (hP.1 i) (hQ.1 i)
    simp_rw [hi,integral_add hP.2.1 hQ.2.1]
    exact hP.2.2.add hQ.2.2
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter MvPolynomial Matrix WithLp
open scoped BigOperators Topology MatrixOrder InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
lemma zGj {Ω:Type} [MeasurableSpace Ω]
    {μ:Measure Ω} (f:Ω →₂[μ] ℝ):‖f‖ ^ 2 = ∫ x,(f x) ^ 2 ∂μ:= by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,pow_two]
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
include hwk in
lemma zGk (U:Ultrafilter I) (D:J → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (T:zEO J):
    let K:= zEe ιs U D B
    let S:= Matrix.of K
    Tendsto (fun i => ‖zGa ιs D B i T‖) (U:Filter I)
      (𝓝 (Real.sqrt (∫ x:J → ℝ,(zEP K (fun j => ∑ k,CFC.sqrt S j k*x k) T)^2
        ∂std J))):= by
  dsimp only
  let K:= zEe ιs U D B
  let S:= Matrix.of K
  let z (x:J → ℝ) (j:J):= ∑ k,CFC.sqrt S j k * x k
  let L:= Real.sqrt (∫ x:J → ℝ,(zEP K (z x) T)^2 ∂std J)
  change Tendsto _ _ (𝓝 L)
  obtain ⟨F,_,hae,hδ⟩:= zGb ιs U D hD B hB T
  let W (i:I):= zGa ιs D B i T
  have hp:= (zGi ιs U D hD B hB ((zGf K T)^2)).2.2
  simp only [map_pow,zGg] at hp
  have he (i:I):(∫ x:ιs i → ℝ,
        (zEP K (fun j => chaos ((B j).val i).val.ofLp x) T)^2 ∂std (ιs i)) = ‖F i‖^2:= by
    rw [zGj]
    apply integral_congr_ae
    filter_upwards [hae i] with x hx
    rw [hx]
  simp_rw [he] at hp
  have hf:Tendsto (fun i => ‖F i‖) (U:Filter I) (𝓝 L):= by
    have h:= Real.continuous_sqrt.continuousAt.tendsto.comp hp
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using h
  have hsmall:Tendsto (fun i => ‖F i‖ - ‖W i‖) (U:Filter I) (𝓝 0):= by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hδ
    exact Eventually.of_forall fun i => abs_norm_sub_norm_le (F i) (W i)
  simpa [W] using hf.sub hsmall
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp MvPolynomial
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J:Type} [Fintype J] [DecidableEq J]
def zGl (S:Matrix J J ℝ) (x:J → ℝ):EuclideanSpace ℝ J:=
  toLp 2 (fun j => ∑ k,CFC.sqrt S j k*x k)
lemma zGm (S:Matrix J J ℝ):Continuous (zGl S):= by
  unfold zGl
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))
lemma zGn (S:Matrix J J ℝ):
    multivariateGaussian 0 S = (std J).map (zGl S):= by
  rw [multivariateGaussian,← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x j
  simp [zGl,Matrix.mulVec,dotProduct]
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
include hwk in
lemma zGo
    (U:Ultrafilter I) (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (f:J → ℕ)
    (hν:((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j)))))
    (P:MvPolynomial J ℝ):
    Integrable (fun x:ℕ → ℝ => eval (fun j => x (f j)) P) (ν:Measure (ℕ → ℝ)) ∧
    Tendsto (fun i => ∫ x:ιs i → ℝ,eval (fun j => chaos ((B (f j)).val i).val.ofLp x) P ∂std (ιs i))
      (U:Filter I) (𝓝 (∫ x:ℕ → ℝ,eval (fun j => x (f j)) P ∂(ν:Measure (ℕ → ℝ)))):= by
  let g:(ℕ → ℝ) → EuclideanSpace ℝ J:= fun x => toLp 2 (fun j => x (f j))
  let S:= Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j)))
  let p (z:EuclideanSpace ℝ J):= eval z.ofLp P
  have hg:Continuous g:= (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hp:Continuous p:= by
    have hx (j:J):Continuous (fun z:EuclideanSpace ℝ J => z.ofLp j):= by fun_prop
    exact (MvPolynomial.continuous_eval P).comp (continuous_pi hx)
  have hmap:(ν:Measure (ℕ → ℝ)).map g = (std J).map (zGl S):= by
    exact hν.trans (zGn _)
  have h:= zGi ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) P
  have hmg:AEMeasurable (zGl S) (std J):=
    (zGm S).measurable.aemeasurable
  constructor
  · change Integrable (p ∘ g) (ν:Measure (ℕ → ℝ))
    apply (integrable_map_measure hp.aestronglyMeasurable hg.measurable.aemeasurable).1
    rw [hmap]
    exact (integrable_map_measure hp.aestronglyMeasurable hmg).2 h.2.1
  · have hh:(∫ x:ℕ → ℝ,eval (fun j => x (f j)) P ∂(ν:Measure (ℕ → ℝ))) =
        ∫ x:J → ℝ,eval (fun j => ∑ k,CFC.sqrt S j k * x k) P ∂std J:= by
      change (∫ x,p (g x) ∂(ν:Measure (ℕ → ℝ))) = ∫ x,p (zGl S x) ∂std J
      rw [← integral_map hg.measurable.aemeasurable hp.aestronglyMeasurable,hmap,
        integral_map hmg hp.aestronglyMeasurable]
    rw [hh]
    exact h.2.2
include hwk in
lemma zGp
    (U:Ultrafilter I) (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (f:J → ℕ)
    (hν:((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j)))))
    (P:MvPolynomial J ℝ):
    MemLp (fun x:ℕ → ℝ => eval (fun j => x (f j)) P) 2 (ν:Measure (ℕ → ℝ)):= by
  have h:= zGo ιs U D hD B hB ν f hν (P^2)
  have hc:Continuous (fun x:ℕ → ℝ => eval (fun j => x (f j)) P):=
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun _ => continuous_apply _)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    (by simpa only [map_pow] using h.1)
include hwk in
lemma zGq
    (U:Ultrafilter I) (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (f:J → ℕ)
    (hν:((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j)))))
    (T:zEO J):
    let K:= zEe ιs U (D ∘ f) (fun j => B (f j))
∃V:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ,
      (V:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
        (fun x => zEP K (fun j => x (f j)) T) ∧
      Tendsto (fun i => ‖zGa ιs (D ∘ f) (fun j => B (f j)) i T‖)
        (U:Filter I) (𝓝 ‖V‖):= by
  dsimp only
  let K:= zEe ιs U (D ∘ f) (fun j => B (f j))
  let S:= Matrix.of K
  let P:= zGf K T
  let F (x:ℕ → ℝ):= eval (fun j => x (f j)) P
  have hF:MemLp F 2 (ν:Measure (ℕ → ℝ)):=
    zGp ιs U D hD B hB ν f hν P
  let V:= hF.toLp F
  have hV:(V:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] F:= hF.coeFn_toLp
  have hae:(V:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
        (fun x => zEP K (fun j => x (f j)) T):= by
    filter_upwards [hV] with x hx
    exact hx.trans (zGg _ _ _)
  refine ⟨V,hae,?_⟩
  have h1:= (zGo ιs U D hD B hB ν f hν (P^2)).2
  have h2:= (zGi ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) (P^2)).2.2
  have he:= tendsto_nhds_unique h1 h2
  simp only [map_pow,P,zGg] at he
  have hs:‖V‖^2 = ∫ x:ℕ → ℝ,(zEP K (fun j => x (f j)) T)^2 ∂(ν:Measure (ℕ → ℝ)):= by
    rw [zGj]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have hn:= zGk ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) T
  change Tendsto _ _ (𝓝 (Real.sqrt (∫ x:J → ℝ,
    (zEP K (fun j => ∑ k,CFC.sqrt S j k*x k) T)^2 ∂std J))) at hn
  rw [← he,← hs,Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zGr (T:zEO J):zEO J:=
  T.map fun (c,L) => (-c,L)
lemma zGs (K:J → J → ℝ) (x:J → ℝ) (T:zEO J):
    zEP K x (zGr T) = -zEP K x T:= by
  induction T with
  | nil => simp [zGr,zEP]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change -c * zEK K x L + zEP K x (zGr T) =
      -(c * zEK K x L + zEP K x T)
    rw [ih]
    ring
lemma zGt (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I) (T R:zEO J):
    zGa ιs D B i (T ++ R) =
      zGa ιs D B i T + zGa ιs D B i R:= by
  induction T with
  | nil => simp [zGa]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    simp only [List.cons_append,zGa,ih,add_assoc]
lemma zGu (D:J → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I) (T:zEO J):
    zGa ιs D B i (zGr T) = -zGa ιs D B i T:= by
  induction T with
  | nil => simp [zGr,zGa]
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    simp only [zGr,List.map_cons,zGa,neg_smul,neg_add_rev]
    rw [show List.map (fun (t:ℝ × List J) => (-t.1,t.2)) T = zGr T from rfl,ih]
    exact add_comm _ _
variable [Fintype J] [DecidableEq J]
include hwk in
lemma zGv
    (U:Ultrafilter I) (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (f:J → ℕ)
    (hν:((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j)))))
    (T R:zEO J)
    (v w:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)
    (hv:(v:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
      fun x => zEP (zEe ιs U (D ∘ f) (fun j => B (f j))) (fun j => x (f j)) T)
    (hw:(w:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
      fun x => zEP (zEe ιs U (D ∘ f) (fun j => B (f j))) (fun j => x (f j)) R):
    Tendsto (fun i => dist (zGa ιs (D ∘ f) (fun j => B (f j)) i T)
        (zGa ιs (D ∘ f) (fun j => B (f j)) i R)) (U:Filter I) (𝓝 (dist v w)):= by
  obtain ⟨d,hd,hlim⟩:= zGq ιs U D hD B hB ν f hν
    (T ++ zGr R)
  have he:d = v-w:= by
    apply Lp.ext
    filter_upwards [hd,hv,hw,Lp.coeFn_sub v w] with x hx h1 h2 h3
    rw [h3]
    change d x = v x - w x
    rw [h1,h2,hx,zEQ,zGs,sub_eq_add_neg]
  rw [he] at hlim
  simp only [dist_eq_norm,zGt,zGu,
    sub_eq_add_neg] at hlim ⊢
  exact hlim
end Green17.SymmetricChaos
end
section
open MeasureTheory
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J K:Type}
def zGw (f:J → K) (T:zEO J):zEO K:=
  T.map fun (c,L) => (c,L.map f)
lemma zGx (f:J → K) (C:K → K → ℝ) (z:K → ℝ) (L:List J):
    zEK C z (L.map f) = zEK (fun a b => C (f a) (f b)) (z ∘ f) L:= by
  match L with
  | [] => simp
  | a::L =>
    rw [List.map_cons,zEM,zEM,zGx]
    congr 1
    let e:Fin (L.map f).length ≃ Fin L.length:= finCongr (List.length_map _)
    apply Fintype.sum_equiv e
    intro j
    have hget:(L.map f).get j = f (L.get (e j)):= by simp [e]
    rw [hget,List.eraseIdx_map,zGx]
    rfl
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons,List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
lemma zGy (f:J → K) (C:K → K → ℝ) (z:K → ℝ) (T:zEO J):
    zEP C z (zGw f T) =
      zEP (fun a b => C (f a) (f b)) (z ∘ f) T:= by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change c * zEK C z (L.map f) + zEP C z (zGw f T) =
      c * zEK _ _ L + _
    rw [zGx,ih]
    rfl
variable {ι:Type} [Fintype ι] [DecidableEq ι]
lemma zGz (f:J → K) (D:K → ℕ)
    (A:∀k,(Fin (D k) → ι) → ℝ) (L:List J):
    zEY D A (L.map f) =
      zEY (D ∘ f) (fun j => A (f j)) L:= by
  unfold zEY
  rw [← zEX (finCongr (List.length_map f))]
  let e:Fin (L.map f).length ≃ Fin L.length:= finCongr (List.length_map f)
  have hget (j:Fin (L.map f).length):(L.map f).get j = f (L.get (e j)):= by simp [e]
  exact zEW (fun j => congrArg D (hget j)) _ _
    (fun j => zEZ A (hget j))
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
lemma zG0 (f:J → K) (D:K → ℕ)
    (B:∀k,zAA.zCa (fun i => zDE (ι:= ιs i) (D k)))
    (i:I) (T:zEO J):
    zGa ιs D B i (zGw f T) =
      zGa ιs (D ∘ f) (fun j => B (f j)) i T:= by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rcases t with ⟨c,L⟩
    change c • zEY D (fun k => ((B k).val i).val.ofLp) (L.map f) +
        zGa ιs D B i (zGw f T) =
      c • zEY (D ∘ f) (fun j => ((B (f j)).val i).val.ofLp) L +
        zGa ιs (D ∘ f) (fun j => B (f j)) i T
    rw [zGz,ih]
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
structure zG1 where
  J:Type
  [finiteJ:Fintype J]
  [decidableJ:DecidableEq J]
  idx:J → ℕ
  terms:zEO J
instance (obj:zG1):Fintype obj.J:= obj.finiteJ
instance (obj:zG1):DecidableEq obj.J:= obj.decidableJ
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
abbrev zG4 (U:Ultrafilter I) (D:ℕ → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (ν:ProbabilityMeasure (ℕ → ℝ)):Prop:=
∀(J:Type) [Fintype J] [DecidableEq J] (f:J → ℕ),
    ((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (zEe ιs U (D ∘ f) (fun j => B (f j))))
def zG1.zG5 (E:zG1) (D:ℕ → ℕ)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (i:I):(ιs i → ℝ) →₂[std (ιs i)] ℝ:=
  zGa ιs (D ∘ E.idx) (fun j => B (E.idx j)) i E.terms
def zG1.eval (E:zG1) (U:Ultrafilter I)
    (D:ℕ → ℕ) (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (x:ℕ → ℝ):ℝ:=
  zEP (zEe ιs U (D ∘ E.idx) (fun j => B (E.idx j))) (fun j => x (E.idx j)) E.terms
variable (U:Ultrafilter I) (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zG4 ιs U D B ν)
include hD hB hν
include hwk in
lemma zG1.zG6 (E:zG1):
∃v:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ,
      (v:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] E.eval ιs U D B ∧
      Tendsto (fun i => ‖E.zG5 ιs D B i‖) (U:Filter I) (𝓝 ‖v‖):=
  zGq ιs U D hD B hB ν E.idx (hν E.J E.idx) E.terms
include hwk in
lemma zG1.zG7 (E F:zG1)
    (v w:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)
    (hv:(v:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] E.eval ιs U D B)
    (hw:(w:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] F.eval ιs U D B):
    Tendsto (fun i => dist (E.zG5 ιs D B i) (F.zG5 ιs D B i))
      (U:Filter I) (𝓝 (dist v w)):= by
  let iL:E.J → E.J ⊕ F.J:= Sum.inl
  let iR:F.J → E.J ⊕ F.J:= Sum.inr
  let a:= Sum.elim E.idx F.idx
  let K:= zEe ιs U (D ∘ a) (fun j => B (a j))
  have hv':(v:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
      (fun x => zEP K (fun j => x (a j)) (zGw iL E.terms)):= by
    filter_upwards [hv] with x hx
    rw [hx,zGy]
    rfl
  have hw':(w:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
      (fun x => zEP K (fun j => x (a j)) (zGw iR F.terms)):= by
    filter_upwards [hw] with x hx
    rw [hx,zGy]
    rfl
  have h:= zGv ιs U D hD B hB ν a (hν _ a)
    (zGw iL E.terms) (zGw iR F.terms) v w hv' hw'
  simp only [zG0] at h
  exact h
include hwk in
lemma zG1.zG8 (E:zG1)
    (v:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)
    (hv:(v:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] E.eval ιs U D B)
    (t:ℝ):
    Tendsto (fun i => ∫ x,zAI t (E.zG5 ιs D B i x) ∂std (ιs i))
      (U:Filter I) (𝓝 (∫ x,zAI t (v x) ∂(ν:Measure (ℕ → ℝ)))):= by
  let f:= E.idx
  let K:= zEe ιs U (D ∘ f) (fun j => B (f j))
  let g:(ℕ → ℝ) → EuclideanSpace ℝ E.J:= fun x => toLp 2 (fun j => x (f j))
  let p (z:EuclideanSpace ℝ E.J):= zAI t (zEP K z.ofLp E.terms)
  have hg:Continuous g:= (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hp0:Continuous (fun z:EuclideanSpace ℝ E.J => zEP K z.ofLp E.terms):=
    zGV _ _ (fun _ => by fun_prop) _
  have hp:Continuous p:= by unfold p zAI; fun_prop
  have hmap:((ν:Measure (ℕ → ℝ)).map g) = multivariateGaussian 0 (Matrix.of K):=
    hν E.J f
  have he:(∫ x,zAI t (v x) ∂(ν:Measure (ℕ → ℝ))) =
      ∫ z,p z ∂multivariateGaussian 0 (Matrix.of K):= by
    calc
      _ = ∫ x,p (g x) ∂(ν:Measure (ℕ → ℝ)):= by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        exact congrArg (zAI t) hx
      _ = _:= by rw [← integral_map hg.measurable.aemeasurable hp.aestronglyMeasurable,hmap]
  rw [he]
  exact zGc ιs U (D ∘ f) (fun j => hD (f j))
    (fun j => B (f j)) (fun j => hB (f j)) E.terms t
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory WithLp
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
structure zG9 where
  J:Type
  [finiteJ:Fintype J]
  [decidableJ:DecidableEq J]
  D:J → ℕ
  pos:∀j,0 < D j
  B:∀j,zFA ιn (D j)
  primitive:∀j,zFB ιn U (D j) (B j) ∈
    (zAA.zDB (zDK ιn U (D j)))ᗮ
  terms:zEO J
instance {U:Ultrafilter ℕ} {ιn:ℕ → Type} [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)] (obj:zG9 U ιn):Fintype obj.J:= obj.finiteJ
instance {U:Ultrafilter ℕ} {ιn:ℕ → Type} [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)] (obj:zG9 U ιn):DecidableEq obj.J:= obj.decidableJ
def zG9.zG5 (F:zG9 U ιn) (i:ℕ):
    (ιn i → ℝ) →₂[std (ιn i)] ℝ:=
  zGa ιn F.D F.B i F.terms
def zG9.zero:zG9 U ιn where
  J:= Fin 0
  D:= Fin.elim0
  pos:= fun j => Fin.elim0 j
  B:= fun j => Fin.elim0 j
  primitive:= fun j => Fin.elim0 j
  terms:= []
lemma zG9.zHC (i:ℕ):
    (zG9.zero U ιn).zG5 U ιn i = 0:= by
  rfl
def zG9.add (F G:zG9 U ιn):zG9 U ιn where
  J:= F.J ⊕ G.J
  D:= Sum.elim F.D G.D
  pos:= fun j => match j with
    | .inl j => F.pos j
    | .inr j => G.pos j
  B:= zFi ιn F.D G.D F.B G.B
  primitive:= fun j => match j with
    | .inl j => F.primitive j
    | .inr j => G.primitive j
  terms:= zGw Sum.inl F.terms ++ zGw Sum.inr G.terms
lemma zG9.zHD (F G:zG9 U ιn) (i:ℕ):
    (F.add U ιn G).zG5 U ιn i = F.zG5 U ιn i + G.zG5 U ιn i:= by
  unfold zG9.zG5 zG9.add
  rw [zGt,zG0,zG0]
  rfl
def zG9.smul (c:ℝ) (F:zG9 U ιn):zG9 U ιn:=
  {F with terms:= F.terms.map fun (a,L) => (c*a,L)}
lemma zHE {J I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
    (D:J → ℕ) (B:∀j,zFA ιs (D j)) (i:I) (c:ℝ) (L:zEO J):
    zGa ιs D B i (L.map fun (a,W) => (c*a,W)) =
      c • zGa ιs D B i L:= by
  induction L with
  | nil => simp only [List.map_nil,zGa,smul_zero]
  | cons h L ih =>
    obtain ⟨a,W⟩:= h
    simp only [List.map_cons,zGa,ih,smul_add,mul_smul]
lemma zG9.zHF (c:ℝ) (F:zG9 U ιn) (i:ℕ):
    (F.smul U ιn c).zG5 U ιn i = c • F.zG5 U ιn i:= by
  exact zHE ιn F.D F.B i c F.terms
lemma zHG {J ι:Type} [Fintype J] [Fintype ι] [DecidableEq ι]
    (D:J → ℕ) (A:∀j,(Fin (D j) → ι) → ℝ)
    (m:ℕ) (e:Fin m ≃ J):
    zEY D A (List.ofFn e) = zEG D A:= by
  let b:Fin (List.ofFn e).length ≃ Fin m:= finCongr List.length_ofFn
  have hb (j:Fin (List.ofFn e).length):(List.ofFn e).get j = e (b j):= by simp [b,Fin.ext_iff]
  unfold zEY
  rw [← zEX (b.trans e)]
  exact zEW (fun j => congrArg D (hb j)) _ _
    (fun j => zEZ A (hb j))
def zFe.asForm {d:ℕ} (L:zFe U ιn d):
    zG9 U ιn where
  J:= L.J
  D:= L.D
  pos:= L.pos
  B:= L.B
  primitive:= L.primitive
  terms:= [(1,List.ofFn (Fintype.equivFin L.J).symm)]
lemma zFP.zHH {d:ℕ} (T:zFP U ιn d) (i:ℕ):
    ((T.layout U ιn).asForm U ιn).zG5 U ιn i = zBy (((T.family U ιn).val i).val.ofLp):= by
  rw [zFP.zFm U ιn T i]
  unfold zG9.zG5 zFe.asForm
  simp only [zGa,one_smul,add_zero,zHG]
end Green17.SymmetricChaos
end
section
open Matrix
namespace Green17.SymmetricChaos
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zHI (M:Matrix B A ℝ) {p q:ℕ}
    (u:Fin p → B) (v:Fin q → B) (a:Fin p → A) (b:Fin q → A):
    zDM M (p+q) (zBo u v) (zBo a b) =
      zDM M p u a * zDM M q v b:= by
  simp [zDM,Fin.prod_univ_add,zBo,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
lemma zHJ (M:Matrix B A ℝ) {p q:ℕ}
    (a:(Fin p → A) → ℝ) (b:(Fin q → A) → ℝ):
    zDM M (p+q) *ᵥ zB2 a b =
      zB2 (zDM M p *ᵥ a)
        (zDM M q *ᵥ b):= by
  funext w
  obtain ⟨⟨u,v⟩,rfl⟩:= zBp.surjective w
  change (zDM M (p+q) *ᵥ zB2 a b) (zBo u v) =
    zB2 (zDM M p *ᵥ a) (zDM M q *ᵥ b) (zBo u v)
  rw [zCE]
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun z:(Fin p → A) × (Fin q → A) =>
    zDM M p u z.1 * a z.1 * (zDM M q v z.2 * b z.2))]
  apply Fintype.sum_equiv (zBp (ι:= A) (d:= p) (e:= q)).symm
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩:= (zBp (ι:= A) (d:= p) (e:= q)).surjective z
  rw [Equiv.symm_apply_apply]
  change zDM M (p+q) (zBo u v) (zBo x y) *
      zB2 a b (zBo x y) = _
  rw [zHI,zCE]
  ring
end Green17.SymmetricChaos
end
section
open Matrix WithLp
namespace Green17.SymmetricChaos
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zHK (M:Matrix B A ℝ) {d:ℕ}
    (a:(Fin d → A) → ℝ):
    zDM M d *ᵥ zB7 a = zB7 (zDM M d *ᵥ a):= by
  funext u
  change (∑ v,zDM M d u v * zB7 a v) = _
  unfold zB7
  calc
    _ = (d.factorial:ℝ)⁻¹ * ∑ σ:Equiv.Perm (Fin d),∑ v:Fin d → A,
        zDM M d u v * a (v ∘ σ):= by
      calc
        _ = ∑ v:Fin d → A,∑ σ:Equiv.Perm (Fin d),
            (d.factorial:ℝ)⁻¹ * (zDM M d u v * a (v ∘ σ)):= by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun σ _ => ?_))
          ring
        _ = _:= by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = _:= by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      change (∑ v,zDM M d u v * a (v ∘ σ)) =
        ∑ v,zDM M d (u ∘ σ) v * a v
      calc
        _ = ∑ v,zDM M d (u ∘ σ) (v ∘ σ) * a (v ∘ σ):= by
          simp only [zDO]
        _ = _:= zCA (fun v => zDM M d (u ∘ σ) v * a v) σ
def zHL (M:Matrix B A ℝ) {d:ℕ}
    (a:zDE (ι:= A) d):zDE (ι:= B) d:=
  ⟨toLp 2 (zDM M d *ᵥ a.val.ofLp),zDR M a.property⟩
lemma zHM (M:Matrix B A ℝ) {p q:ℕ}
    (a:zDE (ι:= A) p) (b:zDE (ι:= A) q):
    zHL M (zDF a b) =
      zDF (zHL M a) (zHL M b):= by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  change zDM M (p+q) *ᵥ zB7 (zB2 a.val.ofLp b.val.ofLp) =
    zB7 (zB2 (zDM M p *ᵥ a.val.ofLp) (zDM M q *ᵥ b.val.ofLp))
  rw [zHK,zHJ]
end Green17.SymmetricChaos
end
section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zHN (M:Matrix B A ℝ) {d:ℕ}
    (a:zDE (ι:= A) d) (b:zDE (ι:= B) d):
    ⟪b,zHL M a⟫_ℝ = ⟪zHL Mᵀ b,a⟫_ℝ:= by
  change inner ℝ b.val (toLp 2 (zDM M d *ᵥ a.val.ofLp)) =
    inner ℝ (toLp 2 (zDM Mᵀ d *ᵥ b.val.ofLp)) a.val
  simp only [PiLp.inner_apply,Real.inner_apply]
  change b.val.ofLp ⬝ᵥ (zDM M d *ᵥ a.val.ofLp) =
    (zDM Mᵀ d *ᵥ b.val.ofLp) ⬝ᵥ a.val.ofLp
  rw [← zDN,dotProduct_comm ((zDM M d)ᵀ *ᵥ b.val.ofLp)]
  exact (dotProduct_transpose_mulVec (zDM M d) a.val.ofLp b.val.ofLp).symm
lemma zHO (M:Matrix B A ℝ) {d:ℕ} (a:zDE (ι:= A) d):
    ‖zHL M a‖ ≤ ‖M‖^d * ‖a‖:= by
  change ‖toLp 2 (zDM M d *ᵥ a.val.ofLp)‖ ≤ ‖M‖^d * ‖a.val‖
  rw [← zCW]
  refine (zDX M d _).trans_eq ?_
  rw [zCW]
variable {I:Type} (α β:I → Type) [∀i,Fintype (α i)] [∀i,DecidableEq (α i)]
  [∀i,Fintype (β i)] [∀i,DecidableEq (β i)]
def zHP (M:∀i,Matrix (β i) (α i) ℝ) {C:ℝ}
    (hC:0 ≤ C) (hM:∀i,‖M i‖ ≤ C) {d:ℕ} (a:zFA α d):zFA β d:=
  ⟨fun i => zHL (M i) (a.val i),by
    obtain ⟨R,hR⟩:= a.property
    refine ⟨C^d * max R 0,fun i => (zHO _ _).trans ?_⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM i) d)
      ((hR i).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)⟩
lemma zHQ (M:∀i,Matrix (β i) (α i) ℝ) {C:ℝ}
    (hC:0 ≤ C) (hM:∀i,‖M i‖ ≤ C) {p q:ℕ}
    (a:zFA α p) (b:zFA α q):
    zHP α β M hC hM (zDJ α a b) =
      zDJ β (zHP α β M hC hM a) (zHP α β M hC hM b):= by
  apply Subtype.ext
  exact funext fun i => zHM (M i) (a.val i) (b.val i)
lemma zHR (U:Ultrafilter I)
    (M:∀i,Matrix (β i) (α i) ℝ) {C D:ℝ}
    (hC:0 ≤ C) (hM:∀i,‖M i‖ ≤ C) (hD:0 ≤ D) (hMT:∀i,‖(M i)ᵀ‖ ≤ D)
    {d:ℕ} (a:zFA α d)
    (ha:zFB α U d a ∈ (zAA.zDB (zDK α U d))ᗮ):
    zFB β U d (zHP α β M hC hM a) ∈
      (zAA.zDB (zDK β U d))ᗮ:= by
  rw [zAA.zDB,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,q,he,hp,hq,b,c,rfl⟩:= hz
    subst d
    let T:= fun i => (M i)ᵀ
    let X:= zHP α β M hC hM a
    let Y:= zDJ β b c
    let Y':= zHP β α T hD hMT Y
    have hy:zFB α U (p+q) Y' ∈ zDK α U (p+q):= by
      unfold Y' Y
      rw [zHQ]
      exact ⟨p,q,rfl,hp,hq,_,_,rfl⟩
    have h0:= zAA.zDD _ ha hy
    have h1:= zAA.zCv _ U Y X
    have h2:= zAA.zCv _ U Y' a
    have heq (i:I):⟪Y.val i,X.val i⟫_ℝ = ⟪Y'.val i,a.val i⟫_ℝ:=
      zHN (M i) (a.val i) (Y.val i)
    simp_rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).trans h0
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology NNReal
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι]
lemma zHS:Measure.IsOpenPosMeasure (std ι):= by
  letI:Measure.IsOpenPosMeasure (gaussianReal (0:ℝ) (1:ℝ≥0)):=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num:(1:ℝ≥0) ≠ 0)).isOpenPosMeasure
  exact inferInstanceAs (Measure.IsOpenPosMeasure (Measure.pi fun _:ι => gaussianReal 0 1))
include hwk in
lemma zHT (d:ℕ) (A:Fin d → ι → ℝ):
    chaos (fun w:Fin d → ι => ∏ i,A i (w i)) =
      fun x:ι → ℝ => zEK
        (fun i j => ∑ k,A i k * A j k)
        (fun i => ∑ k,A i k * x k) (List.ofFn (fun i:Fin d => i)):= by
  let C (i:Fin d) (w:Fin 1 → ι):= A i (w 0)
  let f:List (Fin d):= List.ofFn (fun i:Fin d => i)
  let e (i:Fin d):Fin 1 ≃ {r:Fin d // r = i}:=
    { toFun:= fun _ => ⟨i,rfl⟩
      invFun:= fun _ => 0
      left_inv:= fun _ => Subsingleton.elim _ _
      right_inv:= fun x => Subtype.ext x.property.symm }
  have hL:zBy (fun w:Fin d → ι => ∏ i,A i (w i)) =
      zEY (fun _:Fin d => 1) C f:= by
    change zBy (fun w:Fin d → ι => ∏ i,A i (w i)) =
      zEY (fun _:Fin d => 1) C (List.ofFn (Equiv.refl (Fin d)))
    rw [zHG _ _ d (Equiv.refl (Fin d))]
    have he:= zEH (fun i:Fin d => i)
      (fun _ => 1) e C
    change zBy (fun w:Fin d → ι => ∏ i,A i (w i)) = _
    rw [← he]
    rfl
  have hK (i j:Fin d):(∑ w:Fin 1 → ι,C i w * C j w) = ∑ k,A i k * A j k:= by
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
  have hC (x:ι → ℝ) (i:Fin d):chaos (C i) x = ∑ k,A i k * x k:=
    zF0 _ _
  have hc:= zE3 C f
  rw [← hL] at hc
  have hae:= (zD0 _).symm.trans hc
  letI:Measure.IsOpenPosMeasure (std ι):= zHS
  apply Measure.eq_of_ae_eq (μ:= std ι)
  · simpa only [hK,hC] using hae
  · exact zBw _
  · apply zGU
    intro j
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
end Green17.SymmetricChaos
end
section
open MeasureTheory Matrix WithLp
namespace Green17.SymmetricChaos
open HermiteProduct
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zHU {d:ℕ} (w:Fin d → A) (x:A → ℝ):
    chaos (fun u => zDM (1:Matrix A A ℝ) d u w) x = raw (zBR w) x:= by
  rw [zDV]
  classical
  simp [chaos,Matrix.one_apply,Finset.sum_ite_eq']
include hwk in
lemma zHV {d:ℕ} (M:Matrix B A ℝ) (hM:Mᵀ * M = 1)
    (w:Fin d → A) (x:B → ℝ):
    chaos (fun u => zDM M d u w) x = raw (zBR w) (Mᵀ *ᵥ x):= by
  rw [← zHU w (Mᵀ *ᵥ x)]
  have he1:= congrFun (zHT d (fun i b => M b (w i))) x
  have he2:= congrFun (zHT d (fun i a => (1:Matrix A A ℝ) a (w i))) (Mᵀ *ᵥ x)
  change chaos (fun u => zDM M d u w) x = _ at he1
  change chaos (fun u => zDM (1:Matrix A A ℝ) d u w) (Mᵀ *ᵥ x) = _ at he2
  rw [he1,he2]
  congr 1
  · funext i j
    calc
      _ = (Mᵀ * M) (w i) (w j):= rfl
      _ = (1:Matrix A A ℝ) (w i) (w j):= by rw [hM]
      _ = ((1:Matrix A A ℝ)ᵀ * (1:Matrix A A ℝ)) (w i) (w j):= by simp
      _ = _:= rfl
  · funext i
    change (Mᵀ *ᵥ x) (w i) =
      (∑ k,(1:Matrix A A ℝ) k (w i) * (Mᵀ *ᵥ x) k)
    simp [Matrix.one_apply,Finset.sum_ite_eq']
include hwk in
lemma zHW {d:ℕ} (M:Matrix B A ℝ) (hM:Mᵀ * M = 1)
    (a:(Fin d → A) → ℝ) (x:B → ℝ):
    chaos (zDM M d *ᵥ a) x = chaos a (Mᵀ *ᵥ x):= by
  have he:chaos (zDM M d *ᵥ a) x =
      ∑ w,a w * chaos (fun u => zDM M d u w) x:= by
    unfold chaos
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
    ring
  rw [he]
  change _ = ∑ w,a w * raw (zBR w) (Mᵀ *ᵥ x)
  exact Finset.sum_congr rfl (fun w _ => congrArg (a w * ·) (zHV M hM w x))
end Green17.SymmetricChaos
end
section
open Matrix
namespace Green17.SymmetricChaos
variable {A B J:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype J]
def zHX {d:ℕ} (tag:Fin d → J) (D:J → ℕ)
    (e:∀j,Fin (D j) ≃ {x // tag x = j}):(Σ j,Fin (D j)) ≃ Fin d:=
  (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv tag)
def zHY {d:ℕ} (tag:Fin d → J) (D:J → ℕ)
    (e:∀j,Fin (D j) ≃ {x // tag x = j}):(Fin d → A) ≃ ((j:J) → Fin (D j) → A):=
  { toFun:= fun w j k => w (e j k).val
    invFun:= fun b t => let s:= (zHX tag D e).symm t; b s.1 s.2
    left_inv:= fun w => by
      funext t
      let z:= (zHX tag D e).symm t
      change w (zHX tag D e z) = w t
      rw [Equiv.apply_symm_apply]
    right_inv:= fun b => by
      funext j k
      have he:(zHX tag D e).symm (e j k).val = ⟨j,k⟩:=
        (zHX tag D e).symm_apply_apply ⟨j,k⟩
      exact congrArg (fun t:Σ j,Fin (D j) => b t.1 t.2) he }
lemma zHZ {d:ℕ} (M:Matrix B A ℝ) (tag:Fin d → J)
    (D:J → ℕ) (e:∀j,Fin (D j) ≃ {x // tag x = j})
    (X:∀j,(Fin (D j) → A) → ℝ):
    zDM M d *ᵥ zD9 tag D e X =
      zD9 tag D e (fun j => zDM M (D j) *ᵥ X j):= by
  classical
  funext u
  change (∑ v,zDM M d u v * zD9 tag D e X v) = _
  unfold zD9 zDT
  change (∑ v,zDM M d u v * ∏ j,X j (fun k => v (e j k).val)) =
    ∏ j,∑ w:Fin (D j) → A,zDM M (D j) (fun k => u (e j k).val) w * X j w
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (zHY tag D e)
  intro v
  have ht:zDM M d u v = ∏ j,zDM M (D j)
      (fun k => u (e j k).val) (fun k => v (e j k).val):= by
    unfold zDM
    rw [← Fintype.prod_sigma (fun z:Σ j,Fin (D j) => M (u (e z.1 z.2).val) (v (e z.1 z.2).val))]
    exact Fintype.prod_equiv (zHX tag D e).symm _ _ (fun t => by
      let z:= (zHX tag D e).symm t
      change M (u t) (v t) = M (u (zHX tag D e z)) (v (zHX tag D e z))
      rw [Equiv.apply_symm_apply])
  rw [ht,← Finset.prod_mul_distrib]
  rfl
lemma zHa (M:Matrix B A ℝ) (D:J → ℕ)
    (X:∀j,(Fin (D j) → A) → ℝ):
    zDM M (zEC D) *ᵥ zEF D X =
      zEF D (fun j => zDM M (D j) *ᵥ X j):=
  zHZ M _ _ _ _
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace Green17
lemma zHb {E F:Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L:E →L[ℝ] F) (hL:∀t:F,L (L.adjoint t) = t):
    (stdGaussian E).map L = stdGaussian F:= by
  apply Measure.ext_of_charFun
  funext t
  have hpair (x:E):⟪L x,t⟫ = ⟪x,L.adjoint t⟫:=
    (L.adjoint_inner_right x t).symm
  have hn:‖L.adjoint t‖^2 = ‖t‖^2:= by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hpair,hL]
  calc
    _ = charFun (stdGaussian E) (L.adjoint t):= by
      rw [charFun_apply,charFun_apply,integral_map L.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _:= by
      rw [charFun_stdGaussian,charFun_stdGaussian]
      exact congrArg Complex.exp (by exact_mod_cast (congrArg (fun u:ℝ => -u/2) hn))
end Green17
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
namespace Green17
def zHc {A B:Type}
    [Fintype A] [DecidableEq A] [Fintype B] (M:Matrix B A ℝ):
    EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ B:=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
lemma zHd {A B:Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M:Matrix B A ℝ):
    (zHc M).adjoint = zHc Mᵀ:= by
  unfold zHc
  rw [← LinearMap.adjoint_toContinuousLinearMap,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toEuclideanLin_eq_toLin_orthonormal,← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toLin_conjTranspose]
lemma zHe {A B:Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M:Matrix B A ℝ)
    (hM:M*Mᵀ = 1):
    (stdGaussian (EuclideanSpace ℝ A)).map (zHc M) =
      stdGaussian (EuclideanSpace ℝ B):= by
  apply zHb
  intro t
  rw [zHd]
  change toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp)) = t
  rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec,toLp_ofLp]
namespace PhaseHaar
lemma zHf (j:Fin 3):
    (stdGaussian (EuclideanSpace ℝ zAX)).map
      (zHc (zDY j)ᵀ) =
        stdGaussian (EuclideanSpace ℝ (Fin 2)):= by
  apply zHe
  rw [Matrix.transpose_transpose]
  exact zDb j
end PhaseHaar
end Green17
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zHg (M:Matrix B A ℝ) (hM:Mᵀ * M = 1):
    MeasurePreserving (fun x:B → ℝ => Mᵀ *ᵥ x) (std B) (std A):= by
  let l:= Green17.zHc Mᵀ
  let eB:= MeasurableEquiv.toLp 2 (B → ℝ)
  let eA:= MeasurableEquiv.toLp 2 (A → ℝ)
  have hB:(std B).map eB = stdGaussian (EuclideanSpace ℝ B):= map_pi_eq_stdGaussian
  have hA:(std A).map eA = stdGaussian (EuclideanSpace ℝ A):= map_pi_eq_stdGaussian
  have hL:(stdGaussian (EuclideanSpace ℝ B)).map l = stdGaussian (EuclideanSpace ℝ A):=
    Green17.zHe Mᵀ (by simpa using hM)
  have hf:(fun x:B → ℝ => Mᵀ *ᵥ x) = eA.symm ∘ l ∘ eB:= rfl
  refine ⟨?_,?_⟩
  · rw [hf]
    exact eA.symm.measurable.comp (l.continuous.measurable.comp eB.measurable)
  · rw [hf,← Measure.map_map eA.symm.measurable (l.continuous.measurable.comp eB.measurable),
      ← Measure.map_map l.continuous.measurable eB.measurable,hB,hL,← hA,
      Measure.map_map eA.symm.measurable eA.measurable]
    simp
def zHh (M:Matrix B A ℝ) (hM:Mᵀ * M = 1):
    ((A → ℝ) →₂[std A] ℝ) →ₗᵢ[ℝ] ((B → ℝ) →₂[std B] ℝ):=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x:B → ℝ => Mᵀ *ᵥ x) (zHg M hM)
include hwk in
lemma zHi (M:Matrix B A ℝ) (hM:Mᵀ * M = 1)
    {d:ℕ} (a:(Fin d → A) → ℝ):
    zHh M hM (zBy a) = zBy (zDM M d *ᵥ a):= by
  let f (x:B → ℝ):= Mᵀ *ᵥ x
  have hf:MeasurePreserving f (std B) (std A):= zHg M hM
  have hc:= Lp.coeFn_compMeasurePreserving (zBy a) hf
  have ha:= hf.quasiMeasurePreserving.ae_eq (zD0 a)
  apply Lp.ext
  refine hc.trans (ha.trans ?_)
  filter_upwards [zD0 (zDM M d *ᵥ a)] with x hx
  change chaos a (Mᵀ *ᵥ x) = (zBy (zDM M d *ᵥ a)) x
  rw [hx,zHW M hM]
include hwk in
lemma zHj (M:Matrix B A ℝ) (hM:Mᵀ * M = 1)
    {J:Type} (D:J → ℕ) (a:∀j,(Fin (D j) → A) → ℝ) (L:List J):
    zHh M hM (zEY D a L) =
      zEY D (fun j => zDM M (D j) *ᵥ a j) L:= by
  unfold zEY zEG
  rw [zHi,zHa]
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ) (α β:ℕ → Type)
  [∀i,Fintype (α i)] [∀i,DecidableEq (α i)] [∀i,Fintype (β i)] [∀i,DecidableEq (β i)]
def zG9.zHk (F:zG9 U α)
    (M:∀i,Matrix (β i) (α i) ℝ) {C D:ℝ}
    (hC:0 ≤ C) (hM:∀i,‖M i‖ ≤ C) (hD:0 ≤ D) (hMT:∀i,‖(M i)ᵀ‖ ≤ D):
    zG9 U β where
  J:= F.J
  D:= F.D
  pos:= F.pos
  B:= fun j => zHP α β M hC hM (F.B j)
  primitive:= fun j => zHR α β U M hC hM hD hMT (F.B j) (F.primitive j)
  terms:= F.terms
include hwk in
lemma zG9.zHl (F:zG9 U α)
    (M:∀i,Matrix (β i) (α i) ℝ) {C D:ℝ}
    (hC:0 ≤ C) (hM:∀i,‖M i‖ ≤ C) (hD:0 ≤ D) (hMT:∀i,‖(M i)ᵀ‖ ≤ D)
    (hiso:∀i,(M i)ᵀ * M i = 1) (i:ℕ):
    (F.zHk U α β M hC hM hD hMT).zG5 U β i =
      zHh (M i) (hiso i) (F.zG5 U α i):= by
  unfold zG9.zHk zG9.zG5
  let X (j:F.J):= ((F.B j).val i).val.ofLp
  change zGa β F.D (fun j => zHP α β M hC hM (F.B j)) i F.terms =
    zHh (M i) (hiso i) (zGa α F.D F.B i F.terms)
  generalize F.terms = L
  induction L with
  | nil => rw [zGa,zGa,map_zero]
  | cons a L ih =>
    obtain ⟨c,W⟩:= a
    simp only [zGa,map_add,map_smul,← ih,zHj]
    rfl
end Green17.SymmetricChaos
end
section
open Filter WithLp MeasureTheory
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
def zHm (d:ℕ) (i:ℕ):
    zDE (ι:= ιn i) d →ₗ[ℝ] ((ιn i → ℝ) →₂[std (ιn i)] ℝ) where
  toFun A:= zBy A.val.ofLp
  map_add' A B:= zD2 A.val.ofLp B.val.ofLp
  map_smul' c A:= zD3 c A.val.ofLp
lemma zHn (d:ℕ) (i:ℕ)
    (A B:zDE (ι:= ιn i) d):
    dist (zHm ιn d i A) (zHm ιn d i B) ≤
      Real.sqrt (d.factorial:ℝ) * dist A B:= by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  change ‖zBy (A-B).val.ofLp‖ ≤ _
  refine (zB0 _).trans_eq ?_
  rw [zCW]
  rfl
lemma zHo (d:ℕ) (x:zDI ιn U d)
    (h:x ∈ zFR U ιn d):
∃(A:zFA ιn d) (F:zG9 U ιn),
      zFB ιn U d A = x ∧∀i,F.zG5 U ιn i = zHm ιn d i (A.val i):= by
  let CL:= zAA.zC7 (fun i => zDE (ι:= ιn i) d) U
  unfold zFR at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T,rfl⟩:= hx
    exact ⟨T.family U ιn,(T.layout U ιn).asForm U ιn,rfl,zFP.zHH U ιn T⟩
  | zero =>
    refine ⟨0,zG9.zero U ιn,map_zero CL,fun i => ?_⟩
    rw [zG9.zHC]
    exact (map_zero (zHm ιn d i)).symm
  | add x y _ _ hx hy =>
    obtain ⟨A,F,hA,hF⟩:= hx
    obtain ⟨B,G,hB,hG⟩:= hy
    refine ⟨A+B,F.add U ιn G,?_,fun i => ?_⟩
    · exact (map_add CL A B).trans (congrArg₂ (·+·) hA hB)
    · rw [zG9.zHD,hF,hG]
      exact (map_add (zHm ιn d i) (A.val i) (B.val i)).symm
  | smul c x _ hx =>
    obtain ⟨A,F,hA,hF⟩:= hx
    refine ⟨c • A,F.smul U ιn c,?_,fun i => ?_⟩
    · exact (map_smul CL c A).trans (congrArg (c • ·) hA)
    · rw [zG9.zHF,hF]
      exact (map_smul (zHm ιn d i) c (A.val i)).symm
lemma zHp (hU:(U:Filter ℕ) ≤ atTop)
    (d:ℕ) (hd:0 < d) (A:zFA ιn d) (ε:ℝ) (hε:0 < ε):
∃F:zG9 U ιn,∀ᶠ i in (U:Filter ℕ),
      dist (F.zG5 U ιn i) (zHm ιn d i (A.val i)) ≤ ε:= by
  have hK:0 < Real.sqrt (d.factorial:ℝ):= Real.sqrt_pos.2 (by positivity)
  let δ:= ε / Real.sqrt (d.factorial:ℝ)
  have hδ:0 < δ:= div_pos hε hK
  have hD:= zFT U hU ιn d hd (zFB ιn U d A)
  change zFB ιn U d A ∈ ((zFR U ιn d).topologicalClosure:
    Set (zDI ιn U d)) at hD
  rw [Submodule.topologicalClosure_coe] at hD
  obtain ⟨x,hx,hnear⟩:= Metric.mem_closure_iff.1 hD δ hδ
  obtain ⟨B,F,hB,hF⟩:= zHo U ιn d x hx
  refine ⟨F,?_⟩
  have hlim:= zAA.zC9
    (fun i => zDE (ι:= ιn i) d) U A B
  have hnear':dist (zFB ιn U d A) (zFB ιn U d B) < δ:= by rwa [hB]
  filter_upwards [hlim.eventually (gt_mem_nhds hnear')] with i hi
  rw [hF,dist_comm (zHm ιn d i (B.val i))]
  refine (zHn ιn d i (A.val i) (B.val i)).trans ?_
  have hq:Real.sqrt (d.factorial:ℝ) * δ = ε:= by
    dsimp [δ]
    field_simp
  exact (mul_le_mul_of_nonneg_left hi.le hK.le).trans_eq hq
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory WithLp
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ) (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
def zG9.const (c:ℝ):zG9 U ιn:=
  { zG9.zero U ιn with terms:= [(c,[])] }
lemma zG9.zHq (c:ℝ) (i:ℕ):
    ((zG9.const U ιn c).zG5 U ιn i:(ιn i → ℝ) → ℝ)
      =ᵐ[std (ιn i)] fun _ => c:= by
  let W:= zEY (fun j:Fin 0 => Fin.elim0 j)
    (fun j:Fin 0 => (Fin.elim0 j:(Fin (Fin.elim0 j:ℕ) → ιn i) → ℝ)) []
  have hW:(W:(ιn i → ℝ) → ℝ) =ᵐ[std (ιn i)] fun _ => 1:=
    zEo _ _ _
  have he:(zG9.const U ιn c).zG5 U ιn i = c • W:= by
    unfold zG9.zG5 zG9.const
    rw [zGa]
    simp only [zGa,add_zero]
    congr 2
    funext j
    exact Fin.elim0 j
  rw [he]
  filter_upwards [Lp.coeFn_smul c W,hW] with x hx h1
  rw [hx]
  change c * W x = c
  rw [h1,mul_one]
lemma zHr (i:ℕ) (A:zDE (ι:= ιn i) 0):
    ‖A‖ = ‖A.val.ofLp (fun j => Fin.elim0 j)‖:= by
  change ‖A.val‖ = _
  rw [← show toLp 2 A.val.ofLp = A.val from rfl,← zCW]
  unfold zBt
  simp only [Fintype.sum_unique]
  rw [Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
  congr 1
lemma zHs (A:zFA ιn 0) (ε:ℝ) (hε:0 < ε):
∃F:zG9 U ιn,∀ᶠ i in (U:Filter ℕ),
      dist (F.zG5 U ιn i) (zHm ιn 0 i (A.val i)) ≤ ε:= by
  let y (i:ℕ):= (A.val i).val.ofLp (fun j => Fin.elim0 j)
  obtain ⟨R,hR⟩:= A.property
  have hbound:∃R:ℝ,∀ᶠ i in (U:Filter ℕ),‖y i‖ ≤ R:=
    ⟨R,Eventually.of_forall fun i => (zHr ιn i (A.val i)).symm.le.trans (hR i)⟩
  obtain ⟨c,hc⟩:= zAA.zCb U y hbound
  refine ⟨zG9.const U ιn c,?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hc ε hε] with i hi
  let B:zDE (ι:= ιn i) 0:= ⟨toLp 2 (fun _ => c),fun _ _ => rfl⟩
  have hb:(zG9.const U ιn c).zG5 U ιn i = zHm ιn 0 i B:= by
    apply Lp.ext
    exact (zG9.zHq U ιn c i).trans (zB5 c).symm
  rw [hb]
  refine (zHn ιn 0 i B (A.val i)).trans ?_
  rw [Nat.factorial_zero,Nat.cast_one,Real.sqrt_one,one_mul,dist_eq_norm,zHr]
  change ‖c - y i‖ ≤ ε
  have:= hi.le
  rw [dist_comm,dist_eq_norm] at this
  exact this
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos
variable (U:Ultrafilter ℕ)
variable (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
variable (F:ℕ → zG9 U ιn)
def zHt (x:Σ n,(F n).J):ℕ:=
  Nat.pair x.1 ((Fintype.equivFin (F x.1).J) x.2).val
lemma zHu:Function.Injective (zHt U ιn F):= by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  have hp:= congrArg Nat.unpair h
  simp only [zHt,Nat.unpair_pair] at hp
  have hab:= congrArg Prod.fst hp
  dsimp at hab
  subst b
  have hjk:j = k:=
    (Fintype.equivFin (F a).J).injective (Fin.ext (congrArg Prod.snd hp))
  subst k
  rfl
def zHv (o:Option (Σ n,(F n).J)):ℕ:=
  match o with
  | none => 1
  | some x => (F x.1).D x.2
def zHw:
    (o:Option (Σ n,(F n).J)) → zFA ιn (zHv U ιn F o)
  | none => 0
  | some x => (F x.1).B x.2
lemma zHx (o:Option (Σ n,(F n).J)):
    0 < zHv U ιn F o:= by
  cases o with
  | none => exact Nat.one_pos
  | some x => exact (F x.1).pos x.2
lemma zHy (o:Option (Σ n,(F n).J)):
    zFB ιn U (zHv U ιn F o) (zHw U ιn F o) ∈
      (zAA.zDB (zDK ιn U (zHv U ιn F o)))ᗮ:= by
  cases o with
  | none =>
    change zAA.zC7 (fun i => zDE (ι:= ιn i) 1) U 0 ∈
      (zAA.zDB (zDK ιn U 1))ᗮ
    rw [map_zero]
    exact Submodule.zero_mem _
  | some x => exact (F x.1).primitive x.2
lemma zHz {J:Type} (D E:J → ℕ)
    (A:∀j,zFA ιn (D j)) (B:∀j,zFA ιn (E j))
    (h:∀j,D j = E j)
    (hB:∀j,zEa ιn (h j) (A j) = B j)
    (i:ℕ) (T:zEO J):
    zGa ιn D A i T = zGa ιn E B i T:= by
  have he:D = E:= funext h
  subst E
  have hf:A = B:= funext hB
  rw [hf]
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
include hwk in
lemma zH0
    (U:Ultrafilter I) (D:ℕ → ℕ) (hD:∀j,0 < D j)
    (B:∀j,zAA.zCa (fun i => zDE (ι:= ιs i) (D j)))
    (hB:∀j,zAA.zCt _ U (B j) ∈
      (zAA.zDB (zDK ιs U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zG4 ιs U D B ν)
    (X:∀i,(ιs i → ℝ) →₂[std (ιs i)] ℝ)
    (E:ℕ → zG1) (ε:ℕ → ℝ) (hε:Tendsto ε atTop (𝓝 0))
    (hclose:∀n,∀ᶠ i in (U:Filter I),dist ((E n).zG5 ιs D B i) (X i) ≤ ε n):
∃V:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ,
      (∃v:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ),
        (∀n,(v n:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] (E n).eval ιs U D B) ∧
        Tendsto v atTop (𝓝 V) ∧∀n,dist (v n) V ≤ ε n) ∧
∀t:ℝ,Tendsto (fun i => ∫ x,zAI t (X i x) ∂std (ιs i))
        (U:Filter I) (𝓝 (∫ x,zAI t (V x) ∂(ν:Measure (ℕ → ℝ)))):= by
  choose v hvae _ using fun n => zG1.zG6 ιs U D hD B hB ν hν (E n)
  have hdist (m n:ℕ):dist (v m) (v n) ≤ ε m + ε n:= by
    apply le_of_tendsto
      (zG1.zG7 ιs U D hD B hB ν hν (E m) (E n)
        (v m) (v n) (hvae m) (hvae n))
    filter_upwards [hclose m,hclose n] with i hm hn
    refine (dist_triangle _ (X i) _).trans ?_
    rw [dist_comm (X i)]
    exact add_le_add hm hn
  have hc:CauchySeq v:= by
    apply Metric.cauchySeq_iff.2
    intro η hη
    refine (eventually_atTop.1 (hε.eventually (gt_mem_nhds (half_pos hη)))).imp ?_
    intro N hN m hm n hn
    exact (hdist m n).trans_lt (by linarith [hN m hm,hN n hn])
  obtain ⟨V,hV⟩:= cauchySeq_tendsto_of_complete hc
  have hdistV (n:ℕ):dist (v n) V ≤ ε n:= by
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:= v n)).dist hV)
      (show Tendsto (fun m => ε n + ε m) atTop (𝓝 (ε n)) from by
        simpa using (tendsto_const_nhds (x:= ε n)).add hε)
    exact .of_forall fun m => hdist n m
  refine ⟨V,⟨v,hvae,hV,hdistV⟩,fun t => ?_⟩
  let A (i:I):= ∫ x,zAI t (X i x) ∂std (ιs i)
  let P (n:ℕ) (i:I):= ∫ x,zAI t ((E n).zG5 ιs D B i x) ∂std (ιs i)
  let Q (a:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ):=
    ∫ x,zAI t (a x) ∂(ν:Measure (ℕ → ℝ))
  change Tendsto A (U:Filter I) (𝓝 (Q V))
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hεt:Tendsto (fun n => ‖t‖ * ε n) atTop (𝓝 0):= by
    simpa using hε.const_mul ‖t‖
  obtain ⟨n,hn⟩:= (hεt.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).exists
  have hP:Tendsto (P n) (U:Filter I) (𝓝 (Q (v n))):=
    zG1.zG8 ιs U D hD B hB ν hν (E n) (v n) (hvae n) t
  filter_upwards [hclose n,Metric.tendsto_nhds.1 hP (η/3) (by positivity)] with i hi hj
  letI:IsProbabilityMeasure (std (ιs i)):= inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _:ιs i => gaussianReal 0 1)))
  have hAP:dist (A i) (P n i) ≤ ‖t‖ * ε n:= by
    rw [dist_comm (A i),dist_eq_norm]
    exact (zGZ t ((E n).zG5 ιs D B i) (X i)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi) (norm_nonneg _))
  have hQ:dist (Q (v n)) (Q V) ≤ ‖t‖ * ε n:= by
    rw [dist_eq_norm]
    exact (zGZ t (v n) V).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hdistV n) (norm_nonneg _))
  apply (dist_triangle _ (P n i) _).trans_lt
  have hh:= dist_triangle (P n i) (Q (v n)) (Q V)
  linarith
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory WithLp ProbabilityTheory
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ) (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
abbrev zH1 (X:∀i,(ιn i → ℝ) →₂[std (ιn i)] ℝ):Prop:=
∀ε:ℝ,0 < ε →∃F:zG9 U ιn,
∀ᶠ i in (U:Filter ℕ),dist (F.zG5 U ιn i) (X i) ≤ ε
lemma zH1.add {X Y:∀i,(ιn i → ℝ) →₂[std (ιn i)] ℝ}
    (hX:zH1 U ιn X) (hY:zH1 U ιn Y):
    zH1 U ιn (fun i => X i + Y i):= by
  intro ε hε
  obtain ⟨F,hF⟩:= hX (ε/2) (half_pos hε)
  obtain ⟨G,hG⟩:= hY (ε/2) (half_pos hε)
  refine ⟨F.add U ιn G,?_⟩
  filter_upwards [hF,hG] with i hi hj
  rw [zG9.zHD]
  have hh:= (dist_add_add_le (F.zG5 U ιn i) (G.zG5 U ιn i) (X i) (Y i))
  exact hh.trans (by linarith)
lemma zH1.zH2 {K:Type} (s:Finset K)
    (X:K →∀i,(ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX:∀k ∈ s,zH1 U ιn (X k)):
    zH1 U ιn (fun i => ∑ k ∈ s,X k i):= by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨zG9.zero U ιn,Eventually.of_forall fun i => by
      simp only [Finset.sum_empty,zG9.zHC,dist_self]
      exact he.le⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact zH1.add U ιn (hX k (Finset.mem_insert_self _ _))
      (ih (fun j hj => hX j (Finset.mem_insert_of_mem hj)))
lemma zH3 (hU:(U:Filter ℕ) ≤ atTop)
    (X:∀i,(ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (hX:zEn ιn X) (R:ℝ) (hR:∀i,‖X i‖ ≤ R):
    zH1 U ιn X:= by
  obtain ⟨D,A,hS,ha⟩:= hX
  have he (i:ℕ):X i = ∑ k:Fin D,zBy (A i k):= (ha i).symm
  rw [funext he]
  apply zH1.zH2 U ιn Finset.univ
  intro k _
  let B:zFA ιn k.val:= ⟨fun i => ⟨toLp 2 (A i k),hS i k⟩,
    ⟨R,fun i => by
      change ‖toLp 2 (A i k)‖ ≤ R
      rw [← zCW]
      exact (zCL (hS i k)).trans
        ((zCO (A i) k).trans (by rw [ha i]; exact hR i))⟩⟩
  intro ε hε
  by_cases hk:k.val = 0
  ·
    let hB:zFA ιn 0:= hk ▸ B
    obtain ⟨F,hF⟩:= zHs U ιn hB ε hε
    refine ⟨F,?_⟩
    filter_upwards [hF] with i hi
    have heq (d:ℕ) (h:d = 0) (C:zFA ιn d):
        zHm ιn 0 i ((h ▸ C:zFA ιn 0).val i) =
          zHm ιn d i (C.val i):= by subst d; rfl
    change dist (F.zG5 U ιn i) (zHm ιn 0 i ((hk ▸ B:zFA ιn 0).val i)) ≤ ε at hi
    rw [heq _ hk B] at hi
    exact hi
  ·
    exact zHp U ιn hU k.val (by omega) B ε hε
end Green17.SymmetricChaos
end
section
open Filter Matrix MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
lemma zH4 {A B:Type} [Fintype A] [Fintype B] [DecidableEq A]
    (M:Matrix B A ℝ) (hM:Mᵀ * M = 1):
    ‖M‖ ≤ 1:= by
  apply Green17.Flattening.zCP _ zero_le_one
  intro a
  have h:= dotProduct_transpose_mulVec M a (M *ᵥ a)
  rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec] at h
  simp only [dotProduct,← pow_two] at h
  simpa only [one_pow,one_mul] using h.symm.le
lemma zH5 {A B:Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M:Matrix B A ℝ) (hM:Mᵀ * M = 1):
    ‖Mᵀ‖ ≤ 1:= by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,Matrix.l2_opNorm_conjTranspose]
  exact zH4 M hM
lemma zH6
    {A B C:Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (M:Matrix C A ℝ) (N:Matrix C B ℝ) {d:ℕ}
    (a:zDE (ι:= A) d) (b:zDE (ι:= B) d):
    ⟪zHL M a,zHL N b⟫_ℝ =
      a.val.ofLp ⬝ᵥ (zDM (Mᵀ*N) d *ᵥ b.val.ofLp):= by
  change inner ℝ (toLp 2 (zDM M d *ᵥ a.val.ofLp))
    (toLp 2 (zDM N d *ᵥ b.val.ofLp)) = _
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact zDW M N d a.val.ofLp b.val.ofLp
variable (U:Ultrafilter ℕ) (α β:ℕ → Type)
  [∀i,Fintype (α i)] [∀i,DecidableEq (α i)] [∀i,Fintype (β i)] [∀i,DecidableEq (β i)]
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
variable {A B C:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]
lemma zH7 (c:ℝ) (M:Matrix B A ℝ) (d:ℕ):
    zDM (c • M) d = (c^d) • zDM M d:= by
  ext a b
  simp [zDM,Finset.prod_mul_distrib]
lemma zH8 {d:ℕ} (a:zDE (ι:= A) d):
    zHL (1:Matrix A A ℝ) a = a:= by
  apply Subtype.ext
  change toLp 2 (zDM (1:Matrix A A ℝ) d *ᵥ a.val.ofLp) = a.val
  rw [zDV,Matrix.one_mulVec,toLp_ofLp]
lemma zH9 (M:Matrix C B ℝ) (N:Matrix B A ℝ) {d:ℕ}
    (a:zDE (ι:= A) d):
    zHL (M*N) a = zHL M (zHL N a):= by
  apply Subtype.ext
  change toLp 2 (zDM (M*N) d *ᵥ a.val.ofLp) =
    toLp 2 (zDM M d *ᵥ (zDM N d *ᵥ a.val.ofLp))
  rw [zDU,mulVec_mulVec]
def zIA (M:Matrix B A ℝ) (d:ℕ):
    zDE (ι:= A) d →ₗ[ℝ] zDE (ι:= B) d where
  toFun:= zHL M
  map_add' a b:= by
    apply Subtype.ext
    change toLp 2 (zDM M d *ᵥ (a.val.ofLp + b.val.ofLp)) =
      toLp 2 (zDM M d *ᵥ a.val.ofLp + zDM M d *ᵥ b.val.ofLp)
    rw [Matrix.mulVec_add]
  map_smul' c a:= by
    apply Subtype.ext
    change toLp 2 (zDM M d *ᵥ (c • a.val.ofLp)) =
      toLp 2 (c • (zDM M d *ᵥ a.val.ofLp))
    rw [Matrix.mulVec_smul]
def zIB (M:Matrix B A ℝ) (d:ℕ):
    zDE (ι:= A) d →L[ℝ] zDE (ι:= B) d:=
  (zIA M d).mkContinuous (‖M‖^d) (zHO M)
lemma zIC (M:Matrix B A ℝ) (d:ℕ):
    ‖zIB M d‖ ≤ ‖M‖^d:=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (zHO M)
lemma zID (M:Matrix C B ℝ) (N:Matrix B A ℝ) (d:ℕ):
    zIB (M*N) d =
      (zIB M d).comp (zIB N d):=
  ContinuousLinearMap.ext (zH9 M N)
lemma zIE (d:ℕ):
    zIB (1:Matrix A A ℝ) d = 1:=
  ContinuousLinearMap.ext zH8
lemma zIF (M:Matrix A A ℝ) (d k:ℕ):
    zIB (M^k) d = (zIB M d)^k:= by
  induction k with
  | zero => simpa only [pow_zero] using (zIE (A:= A) d)
  | succ k ih =>
    rw [pow_succ,zID,ih,pow_succ]
    rfl
lemma zIG (M:Matrix B A ℝ) (d:ℕ):
    (zIB M d).adjoint = zIB Mᵀ d:= by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  exact (zHN M x y).symm
end Green17.SymmetricChaos
end
section
open Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {S:Type} [Fintype S] [DecidableEq S]
def zIH (S:Type) [DecidableEq S]:
    Matrix (S × Fin 2) (S × Fin 2) ℝ:= zDp zDj
lemma zII:
    (zIH S)ᵀ = (zIH S)^5:= by
  unfold zIH
  rw [zDq,zDl,zDu]
lemma zIJ:
    (zIH S)ᵀ * zIH S = 1:= by
  unfold zIH
  erw [zDq,← zDs,zDm,zDr]
lemma zIK (d:ℕ):
    (zIB (zIH S) d).adjoint =
      (zIB (zIH S) d)^5:= by
  rw [zIG,zII,zIF]
lemma zIL (j l:Fin 3) (d:ℕ):
    zDM ((zDv S j)ᵀ * zDv S l) d =
      if j=l then 1 else ((1/2:ℝ)^d) •
        (if l=j+1 then zDM (zIH S) d
          else (zDM (zIH S) d)ᵀ):= by
  rw [zDx]
  by_cases h:j=l
  · simp [h,zDV]
  by_cases g:l=j+1
  · simp [h,g,zH7,zIH]
  · simp [h,g,zH7,zIH]
end Green17.PhaseHaar
end
section
open Filter
open scoped InnerProductSpace
namespace Green17.zAA
variable (E:ℕ → Type) [∀i,NormedAddCommGroup (E i)] [∀i,InnerProductSpace ℝ (E i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
include hU
lemma zIM
    (S:∀i,E i →L[ℝ] E i) (C:ℝ) (hS:∀i,‖S i‖ ≤ C)
    (h:∀i x,S i x = x):
    zC2 E E U S C hS = 1:= by
  ext v
  obtain ⟨a,rfl⟩:= zDA E U hU v
  rw [zC3]
  change zCt E U (zCx E E S C hS a) = zCt E U a
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)
lemma zIN
    (T S R:∀i,E i →L[ℝ] E i) (C D F:ℝ)
    (hT:∀i,‖T i‖ ≤ C) (hS:∀i,‖S i‖ ≤ D) (hR:∀i,‖R i‖ ≤ F)
    (h:∀i x,R i x = T i (S i x)):
    zC2 E E U R F hR =
      zC2 E E U T C hT * zC2 E E U S D hS:= by
  ext v
  obtain ⟨a,rfl⟩:= zDA E U hU v
  change zC2 E E U R F hR (zCt E U a) =
    zC2 E E U T C hT (zC2 E E U S D hS (zCt E U a))
  rw [zC3,zC3,zC3]
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)
lemma zIO
    (T:∀i,E i →L[ℝ] E i) (C:ℝ) (hT:∀i,‖T i‖ ≤ C)
    (D:ℕ → ℝ) (hPow:∀k i,‖(T i)^k‖ ≤ D k) (k:ℕ):
    (zC2 E E U T C hT)^k =
      zC2 E E U (fun i => (T i)^k) (D k) (hPow k):= by
  induction k with
  | zero =>
    rw [pow_zero]
    symm
    exact zIM E U hU _ _ _ (fun i x => by simp)
  | succ k ih =>
    rw [pow_succ',ih]
    symm
    exact zIN E U hU T (fun i => (T i)^k) _
      C (D k) (D (k+1)) hT (hPow k) (hPow (k+1)) (fun i x => by rw [pow_succ']; rfl)
omit hU
variable [∀i,CompleteSpace (E i)]
lemma zIP
    (T S:∀i,E i →L[ℝ] E i) (C D:ℝ)
    (hT:∀i,‖T i‖ ≤ C) (hS:∀i,‖S i‖ ≤ D)
    (h:∀i,(T i).adjoint = S i):
    (zC2 E E U T C hT).adjoint = zC2 E E U S D hS:= by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  calc
    _ = ⟪x,zC2 E E U S D hS y⟫_ℝ:= real_inner_comm _ _
    _ = ⟪zC2 E E U T C hT x,y⟫_ℝ:=
      (zC6 E E U T S C D hT hS
        (fun i a b => by rw [← h i]; exact ((T i).adjoint_inner_right a b).symm) x y).symm
    _ = ⟪y,zC2 E E U T C hT x⟫_ℝ:= real_inner_comm y (zC2 E E U T C hT x)
end Green17.zAA
end
section
open Filter Matrix
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
abbrev zIQ (d:ℕ) (i:ℕ):Type _:=
  ↥(zDE (ι:= S i × Fin 2) d)
def zIR (d:ℕ) (i:ℕ):
    zIQ S d i →L[ℝ] zIQ S d i:=
  zIB (zIH (S i)) d
lemma zIS (d i:ℕ):‖zIR S d i‖ ≤ 1:= by
  have hm:‖zIH (S i)‖ ≤ 1:=
    zH4 _ (zIJ (S:= S i))
  exact (zIC (zIH (S i)) d).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hm d)
lemma zIT (d k i:ℕ):‖(zIR S d i)^k‖ ≤ 1:= by
  cases k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    refine (norm_pow_le' (zIR S d i) (Nat.succ_pos k)).trans ?_
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (zIR S d i)) (zIS S d i) (k+1)
def zIU (U:Ultrafilter ℕ) (d:ℕ):
    zDI (fun i => S i × Fin 2) U d →L[ℝ] zDI (fun i => S i × Fin 2) U d:=
  zC2 (zIQ S d) (zIQ S d) U (zIR S d) 1
    (zIS S d)
lemma zIV (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop) (d k:ℕ):
    (zIU S U d)^k =
      zC2 (zIQ S d) (zIQ S d) U
        (fun i => (zIR S d i)^k) 1 (zIT S d k):=
  zIO _ U hU _ _ _ (fun _ => 1) (zIT S d) k
lemma zIW (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop) (d:ℕ):
    (zIU S U d).adjoint = (zIU S U d)^5:= by
  rw [zIV S U hU]
  exact zIP _ U _ _ _ _ _ _ (fun i => zIK (S:= S i) d)
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.SymmetricChaos
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zG1.zero:zG1 where
  J:= Fin 0
  idx:= Fin.elim0
  terms:= []
lemma zG1.zHC (D:ℕ → ℕ)
    (B:∀j,zFA ιs (D j)) (i:I):
    zG1.zero.zG5 ιs D B i = 0:= by
  unfold zG1.zG5 zG1.zero
  rfl
lemma zG1.zIX (U:Ultrafilter I) (D:ℕ → ℕ)
    (B:∀j,zFA ιs (D j)) (x:ℕ → ℝ):
    zG1.zero.eval ιs U D B x = 0:= by
  unfold zG1.eval zG1.zero
  rfl
def zG1.add (A B:zG1):zG1 where
  J:= A.J ⊕ B.J
  idx:= Sum.elim A.idx B.idx
  terms:= zGw Sum.inl A.terms ++ zGw Sum.inr B.terms
def zG1.scale (c:ℝ) (A:zG1):zG1:=
  { A with terms:= A.terms.map fun (a,L) => (c*a,L) }
lemma zG1.zHD (D:ℕ → ℕ)
    (B:∀j,zFA ιs (D j)) (i:I) (A C:zG1):
    (A.add C).zG5 ιs D B i = A.zG5 ιs D B i + C.zG5 ιs D B i:= by
  unfold zG1.zG5 zG1.add
  rw [zGt,zG0,zG0]
  rfl
lemma zG1.zIY (U:Ultrafilter I) (D:ℕ → ℕ)
    (B:∀j,zFA ιs (D j)) (x:ℕ → ℝ) (A C:zG1):
    (A.add C).eval ιs U D B x = A.eval ιs U D B x + C.eval ιs U D B x:= by
  unfold zG1.eval zG1.add
  rw [zEQ,zGy,zGy]
  rfl
lemma zIZ {J:Type} (K:J → J → ℝ) (z:J → ℝ)
    (c:ℝ) (T:zEO J):
    zEP K z (T.map fun (a,L) => (c*a,L)) = c * zEP K z T:= by
  induction T with
  | nil => simp [zEP]
  | cons t T ih =>
    obtain ⟨a,L⟩:= t
    change (c*a) * zEK K z L + zEP K z (T.map fun (a,L) => (c*a,L)) =
      c * (a * zEK K z L + zEP K z T)
    rw [ih]
    ring
lemma zG1.zIa (D:ℕ → ℕ)
    (B:∀j,zFA ιs (D j)) (i:I) (c:ℝ) (A:zG1):
    (A.scale c).zG5 ιs D B i = c • A.zG5 ιs D B i:=
  zHE ιs (D ∘ A.idx) _ i c A.terms
lemma zG1.zIb (U:Ultrafilter I) (D:ℕ → ℕ)
    (B:∀j,zFA ιs (D j)) (x:ℕ → ℝ) (c:ℝ) (A:zG1):
    (A.scale c).eval ιs U D B x = c * A.eval ιs U D B x:=
  zIZ _ _ c A.terms
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ) (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
variable (D:ℕ → ℕ) (B:∀j,zFA ιn (D j))
variable (ν:ProbabilityMeasure (ℕ → ℝ))
lemma zIc
    (s:Finset ℕ) (c:ℕ → ℝ) (E:ℕ → zG1)
    (v:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
    (hv:∀j,(v j:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] (E j).eval ιn U D B):
∃F:zG1,
      (∀i,F.zG5 ιn D B i = ∑ j ∈ s,c j • (E j).zG5 ιn D B i) ∧
      ((∑ j ∈ s,c j • v j:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ):(ℕ → ℝ) → ℝ)
        =ᵐ[(ν:Measure (ℕ → ℝ))] F.eval ιn U D B:= by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.zero,fun i => by simp [zG1.zHC],?_⟩
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (ν:Measure (ℕ → ℝ))] with x hx
    rw [zG1.zIX]
    exact hx
  | @insert j s hj ih =>
    obtain ⟨F,hp,hf⟩:= ih
    let a:= (E j).scale (c j)
    refine ⟨a.add F,fun i => by
      rw [zG1.zHD,zG1.zIa,hp,Finset.sum_insert hj],?_⟩
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • v j) (∑ k ∈ s,c k • v k),
      Lp.coeFn_smul (c j) (v j),hv j,hf] with x h1 h2 h3 h4
    rw [h1]
    change (c j • v j) x + (∑ k ∈ s,c k • v k) x = (a.add F).eval ιn U D B x
    rw [h2]
    change c j * v j x + (∑ k ∈ s,c k • v k) x = (a.add F).eval ιn U D B x
    rw [h3,h4,zG1.zIY,zG1.zIb]
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Green17.SymmetricChaos
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zId (S:Set ℕ) (x:ℕ → ℝ):S → ℝ:= fun j => x j.val
lemma zIe (S:Set ℕ):Continuous (zId S):=
  continuous_pi fun _ => continuous_apply _
def zIf (S:Set ℕ) (ν:Measure (ℕ → ℝ)):
    ((S → ℝ) →₂[ν.map (zId S)] ℝ) →ₗᵢ[ℝ] ((ℕ → ℝ) →₂[ν] ℝ):=
  Lp.compMeasurePreservingₗᵢ ℝ (zId S) ⟨(zIe S).measurable,rfl⟩
lemma zIg
    (U:Ultrafilter I) (D:ℕ → ℕ) (B:∀j,zFA ιs (D j))
    (ν:Measure (ℕ → ℝ)) (S:Set ℕ) (E:zG1)
    (hE:∀j,E.idx j ∈ S)
    (v:(ℕ → ℝ) →₂[ν] ℝ)
    (hv:(v:(ℕ → ℝ) → ℝ) =ᵐ[ν] E.eval ιs U D B):
    v ∈ Set.range (zIf S ν):= by
  let K:= zEe ιs U (D ∘ E.idx) (fun j => B (E.idx j))
  let f (x:S → ℝ):= zEP K (fun j => x ⟨E.idx j,hE j⟩) E.terms
  have hf:Continuous f:= zGV _ _ (fun _ => continuous_apply _) _
  have hg:AEMeasurable (zId S) ν:= (zIe S).measurable.aemeasurable
  have hfv:(v:(ℕ → ℝ) → ℝ) =ᵐ[ν] f ∘ zId S:= hv
  have h:MemLp f 2 (ν.map (zId S)):=
    (memLp_map_measure_iff hf.aestronglyMeasurable hg).2 ((memLp_congr_ae hfv).1 (Lp.memLp v))
  refine ⟨h.toLp f,Lp.ext ?_⟩
  let mp:MeasurePreserving (zId S) ν (ν.map (zId S)):=
    ⟨(zIe S).measurable,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (h.toLp f) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp).trans hfv.symm)
lemma zIh
    (U:Ultrafilter I) (D:ℕ → ℕ) (B:∀j,zFA ιs (D j))
    (ν:Measure (ℕ → ℝ)) (S:Set ℕ) (E:ℕ → zG1)
    (hE:∀n j,(E n).idx j ∈ S)
    (v:ℕ → ((ℕ → ℝ) →₂[ν] ℝ)) (V:(ℕ → ℝ) →₂[ν] ℝ)
    (hv:∀n,(v n:(ℕ → ℝ) → ℝ) =ᵐ[ν] (E n).eval ιs U D B)
    (hlim:Tendsto v atTop (𝓝 V)):
    V ∈ Set.range (zIf S ν):= by
  have hc:= (zIf S ν).isometry.isClosedEmbedding.isClosed_range
  exact hc.mem_of_tendsto hlim (.of_forall fun n =>
    zIg ιs U D B ν S (E n) (hE n) (v n) (hv n))
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable (U:Ultrafilter ℕ) (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
variable (F:ℕ → zG9 U ιn)
def zIi (k:ℕ):ℕ:=
  zHv U ιn F (Function.partialInv (zHt U ιn F) k)
def zIj (k:ℕ):zFA ιn (zIi U ιn F k):=
  zHw U ιn F (Function.partialInv (zHt U ιn F) k)
def zIk (n:ℕ):zG1 where
  J:= (F n).J
  idx:= fun j => zHt U ιn F ⟨n,j⟩
  terms:= (F n).terms
lemma zIl (k:ℕ):0 < zIi U ιn F k:=
  zHx U ιn F _
lemma zIm (k:ℕ):
    zFB ιn U _ (zIj U ιn F k) ∈
      (zAA.zDB (zDK ιn U (zIi U ιn F k)))ᗮ:=
  zHy U ιn F _
lemma zIn (n:ℕ) (j:(F n).J):
    zIi U ιn F (zHt U ιn F ⟨n,j⟩) = (F n).D j:=
  congrArg (zHv U ιn F)
    (Function.partialInv_left (zHu U ιn F) ⟨n,j⟩)
lemma zIo (n:ℕ) (j:(F n).J):
    zEa ιn (zIn U ιn F n j)
      (zIj U ιn F (zHt U ιn F ⟨n,j⟩)) = (F n).B j:= by
  have hg (x y:Option (Σ n,(F n).J)) (h:x = y):
      zEa ιn (congrArg (zHv U ιn F) h)
        (zHw U ιn F x) = zHw U ιn F y:= by subst y; rfl
  exact hg _ _ (Function.partialInv_left (zHu U ιn F) ⟨n,j⟩)
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
def zIp (U:Ultrafilter I) {d e:ℕ}
    (A:zFA ιs d) (B:zFA ιs e):ℝ:=
  if h:e=d then zEc ιs U h A B else 0
lemma zIq (U:Ultrafilter I) {d e d' e':ℕ}
    (A:zFA ιs d) (B:zFA ιs e) (ha:d=d') (hb:e=e'):
    zIp ιs U (zEa ιs ha A) (zEa ιs hb B) =
      zIp ιs U A B:= by subst d'; subst e'; rfl
variable (α β γ:I → Type)
  [∀i,Fintype (α i)] [∀i,DecidableEq (α i)]
  [∀i,Fintype (β i)] [∀i,DecidableEq (β i)]
  [∀i,Fintype (γ i)] [∀i,DecidableEq (γ i)]
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped Topology InnerProductSpace BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
def zIr (j l:Fin 3):ℕ:=
  if j=l then 0 else if l=j+1 then 1 else 5
def zIs (j l:Fin 3) (d:ℕ):ℝ:=
  if j=l then 1 else (1/2)^d
variable {A:Type} [Fintype A] [DecidableEq A]
lemma zIt (j l:Fin 3) (d:ℕ):
    zDM ((zDv A j)ᵀ * zDv A l) d =
      (zIs j l d) • zDM ((zIH A) ^ zIr j l) d:= by
  rw [zIL]
  by_cases h:j=l
  · simp [h,zIs,zIr,zDV]
  by_cases g:l=j+1
  · simp [h,g,zIs,zIr]
  · simp [h,g,zIs,zIr,zDN,zII]
lemma zIu (j l:Fin 3) (d:ℕ)
    (a b:zDE (ι:= A × Fin 2) d):
    ⟪zHL (zDv A j) a,zHL (zDv A l) b⟫_ℝ =
      zIs j l d * ⟪a,(zIB (zIH A) d ^ zIr j l) b⟫_ℝ:= by
  rw [zH6,zIt,
    Matrix.smul_mulVec,dotProduct_smul,← zIF]
  congr 1
  change _ = inner ℝ a.val (toLp 2 (zDM ((zIH A)^zIr j l) d *ᵥ b.val.ofLp))
  simp only [PiLp.inner_apply,Real.inner_apply]
  rfl
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
def zIv (j:Fin 3) {d:ℕ} (a:zFA (fun i => S i × Fin 2) d):
    zFA (fun i => S i × zAX) d:=
  zHP (fun i => S i × Fin 2) (fun i => S i × zAX)
    (fun i => zDv (S i) j) zero_le_one
    (fun i => zH4 _ (zDw (S:= S i) j)) a
lemma zIw (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (j l:Fin 3) (d:ℕ) (a b:zFA (fun i => S i × Fin 2) d):
    ⟪zFB _ U d (zIv S j a),zFB _ U d (zIv S l b)⟫_ℝ =
      zIs j l d *
        ⟪zFB _ U d a,(zIU S U d ^ zIr j l) (zFB _ U d b)⟫_ℝ:= by
  let E:= zIQ S d
  let k:= zIr j l
  let T (i:ℕ):= (zIR S d i)^k
  let L:= zC2 E E U T 1 (zIT S d k)
  have hL:(zIU S U d)^k = L:= zIV S U hU d k
  rw [show (zIU S U d)^zIr j l = L from hL]
  have h1:= zAA.zCv _ U (zIv S j a) (zIv S l b)
  have h2:= zAA.zC4 E E U T 1
    (zIT S d k) b a
  have hf (i:ℕ):⟪(zIv S j a).val i,(zIv S l b).val i⟫_ℝ =
      zIs j l d * ⟪T i (b.val i),a.val i⟫_ℝ:= by
    exact (zIu j l d (a.val i) (b.val i)).trans
      (congrArg (zIs j l d * ·) (real_inner_comm (T i (b.val i)) (a.val i)))
  simp_rw [hf] at h1
  exact (tendsto_nhds_unique h1 (h2.const_mul _)).trans
    (congrArg (zIs j l d * ·) (real_inner_comm (zFB _ U d a) (L (zFB _ U d b))))
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos
abbrev zIx (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ):=
∀(J:Type) [Fintype J] [DecidableEq J] (f:J → ℕ),
    ((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b)))
variable (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ)
    (hν:zIx ν K)
include hν
lemma zIy {T:Type} (f:T → ℕ):
    IsGaussianProcess (fun j (x:ℕ → ℝ) => x (f j)) (ν:Measure (ℕ → ℝ)):= by
  classical
  constructor
  intro s
  let g (x:ℕ → ℝ):EuclideanSpace ℝ s:= toLp 2 (fun j => x (f j.val))
  have hg:Continuous g:= (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap:(ν:Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b:s => K (f a.val) (f b.val))):=
    hν s (fun j => f j.val)
  refine ⟨?_⟩
  change IsGaussian ((ν:Measure (ℕ → ℝ)).map ((EuclideanSpace.equiv s ℝ) ∘ g))
  rw [← Measure.map_map (by fun_prop) hg.measurable,hmap]
  infer_instance
lemma zIz
    (hps:∀(f:Bool → ℕ),(Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b:ℕ):
    cov[fun x:ℕ → ℝ => x a,fun x:ℕ → ℝ => x b; (ν:Measure (ℕ → ℝ))] = K a b:= by
  let f:Bool → ℕ:= fun u => if u then b else a
  let g (x:ℕ → ℝ):EuclideanSpace ℝ Bool:= toLp 2 (fun j => x (f j))
  have hg:Continuous g:= (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap:(ν:Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b))):= hν Bool f
  have hval:= covariance_eval_multivariateGaussian (μ:= (0:EuclideanSpace ℝ Bool)) (hps f) false true
  rw [← hmap,covariance_map] at hval
  · exact hval
  · exact (EuclideanSpace.proj false).continuous.aemeasurable.aestronglyMeasurable
  · exact (EuclideanSpace.proj true).continuous.aemeasurable.aestronglyMeasurable
  · exact hg.measurable.aemeasurable
lemma zI0 {T:Type} {S:T → Type}
    (hps:∀(f:Bool → ℕ),(Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (f:∀t,S t → ℕ)
    (hz:∀t t',t ≠ t' →∀(a:S t) (b:S t'),K (f t a) (f t' b) = 0):
    iIndepFun (fun t (x:ℕ → ℝ) j => x (f t j)) (ν:Measure (ℕ → ℝ)):= by
  let g (j:Σ t,S t):= f j.1 j.2
  have h:= zIy ν K hν g
  refine h.iIndepFun_of_covariance_eq_zero (fun _ _ => (measurable_pi_apply _).aemeasurable)
    (fun t t' ht a b => ?_)
  rw [zIz ν K hν hps]
  exact hz t t' ht a b
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos
variable {I:Type} (ιs:I → Type) [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
variable (U:Ultrafilter I) (D:ℕ → ℕ) (B:∀j,zFA ιs (D j))
variable (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zG4 ιs U D B ν)
include hν
lemma zI1:zIx ν (zEe ιs U D B):=
  hν
lemma zI2 {T:Type} {S:T → Type}
    (f:∀t,S t → ℕ)
    (hz:∀t t',t ≠ t' →∀(a:S t) (b:S t'),
      zEe ιs U D B (f t a) (f t' b) = 0):
    iIndepFun (fun t (x:ℕ → ℝ) j => x (f t j)) (ν:Measure (ℕ → ℝ)):= by
  apply zI0 ν (zEe ιs U D B)
    (zI1 ιs U D B ν hν) ?_ f hz
  intro g
  exact zFx ιs U (D ∘ g) (fun j => B (g j))
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos
variable {K:Type} [Encodable K]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (D:K → ℕ) (A:∀k,zFA S (D k))
def zI3 (n:ℕ):ℕ:=
  (Function.partialInv (Encodable.encode:K → ℕ) n).elim 1 D
def zI4 (o:Option K):zFA S (o.elim 1 D):=
  match o with
  | none => 0
  | some k => A k
def zI5 (n:ℕ):
    zFA S (zI3 D n):=
  zI4 S D A (Function.partialInv (Encodable.encode:K → ℕ) n)
lemma zI6 (k:K):
    zI3 D (Encodable.encode k) = D k:= by
  unfold zI3
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl
lemma zI7 (k:K):
    zEa S (zI6 D k)
      (zI5 S D A (Encodable.encode k)) = A k:= by
  have he (x y:Option K) (h:x=y):
      zEa S (congrArg (fun o:Option K => o.elim 1 D) h)
        (zI4 S D A x) = zI4 S D A y:= by subst y; rfl
  exact he _ _ (Function.partialInv_left Encodable.encode_injective k)
lemma zI8 (hD:∀k,0 < D k) (n:ℕ):
    0 < zI3 D n:= by
  unfold zI3
  cases Function.partialInv (Encodable.encode:K → ℕ) n with
  | none => exact Nat.one_pos
  | some k => exact hD k
lemma zI9
    (hA:∀k,zFB S U (D k) (A k) ∈ (zAA.zDB (zDK S U (D k)))ᗮ)
    (n:ℕ):
    zFB S U (zI3 D n) (zI5 S D A n) ∈
       (zAA.zDB (zDK S U (zI3 D n)))ᗮ:= by
  unfold zI5 zI3
  cases Function.partialInv (Encodable.encode:K → ℕ) n with
  | none =>
    change zAA.zC7 (fun i => zDE (ι:= S i) 1) U 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | some k => exact hA k
lemma zJA (k l:K):
    zEe S U (zI3 D) (zI5 S D A)
        (Encodable.encode k) (Encodable.encode l) = zIp S U (A k) (A l):= by
  let Q:= zI5 S D A
  change zIp S U (Q (Encodable.encode k)) (Q (Encodable.encode l)) = _
  exact (zIq S U (Q (Encodable.encode k)) (Q (Encodable.encode l))
      (zI6 D k) (zI6 D l)).symm.trans (by
        rw [zI7 S D A k,zI7 S D A l])
include hwk in
lemma zJB (hD:∀k,0 < D k)
    (hA:∀k,zFB S U (D k) (A k) ∈ (zAA.zDB (zDK S U (D k)))ᗮ):
∃ν:ProbabilityMeasure (ℕ → ℝ),
      Tendsto (zGR S (zI3 D)
        (zI5 S D A)) (U:Filter ℕ) (nhds ν) ∧
      zG4 S U (zI3 D) (zI5 S D A) ν:=
  zGT S U (zI3 D) (zI8 D hD)
    (zI5 S D A) (zI9 S U D A hA)
end Green17.SymmetricChaos
end
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop) (d:ℕ)
abbrev zJC:=
  (zAA.zDB (zDK (fun i => S i × Fin 2) U d))ᗮ
include hU
include hU
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos
lemma zJD
    (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ) (hν:zIx ν K)
    (hps:∀(f:Bool → ℕ),(Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    {P T:Type} (pf:P → ℕ) (tail:T → ℕ)
    (hz:∀p t,K (pf p) (tail t) = 0):
    IndepFun (fun (x:ℕ → ℝ) p => x (pf p)) (fun (x:ℕ → ℝ) t => x (tail t))
      (ν:Measure (ℕ → ℝ)):= by
  have h:= zIy ν K hν (Sum.elim pf tail)
  have he:(fun j (x:ℕ → ℝ) => x (Sum.elim pf tail j)) =
      Sum.elim (fun p (x:ℕ → ℝ) => x (pf p)) (fun t (x:ℕ → ℝ) => x (tail t)):= by
    funext j x
    cases j <;> rfl
  rw [he] at h
  refine h.indepFun_of_covariance_eq_zero
    (fun p => (measurable_pi_apply (pf p)).aemeasurable)
    (fun t => (measurable_pi_apply (tail t)).aemeasurable) (fun p t => ?_)
  rw [zIz ν K hν hps]
  exact hz p t
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (d:ℕ)
lemma zJE (j:Fin 3)
    (A:zFA (fun i => S i × Fin 2) d)
    (h:zFB _ U d A ∈ zJC S U d):
    zFB _ U d (zIv S j A) ∈
      (zAA.zDB (zDK _ U d))ᗮ:= by
  exact zHR _ _ U (fun i => zDv (S i) j)
    zero_le_one (fun i => zH4 _ (zDw (S:= S i) j))
    zero_le_one (fun i => zH5 _ (zDw (S:= S i) j)) A h
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K:Type} [Encodable K]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (D:K → ℕ)
variable (A:∀k,zFA (fun i => S i × Fin 2) (D k))
def zJF (p:K × Fin 3):
    zFA (fun i => S i × zAX) (D p.1):=
  zIv S p.2 (A p.1)
abbrev zJG:=
  zI3 (D ∘ (Prod.fst:K × Fin 3 → K))
abbrev zJH:=
  zI5 (fun i => S i × zAX) (D ∘ Prod.fst)
    (zJF S D A)
def zJI (k:K) (j:Fin 3):ℕ:=
  Encodable.encode (k,j)
abbrev zJJ (ν:ProbabilityMeasure (ℕ → ℝ)):Prop:=
  zG4 (fun i => S i × zAX) U
    (zJG D) (zJH S D A) ν
include hwk in
lemma zJK (hD:∀k,0 < D k)
    (hA:∀k,zFB _ U (D k) (A k) ∈ zJC S U (D k)):
∃ν:ProbabilityMeasure (ℕ → ℝ),
      Tendsto (zGR (fun i => S i × zAX)
        (zJG D) (zJH S D A)) (U:Filter ℕ) (𝓝 ν) ∧
      zJJ S U D A ν:=
  zJB _ U _ _
    (fun p:K × Fin 3 => hD p.1)
    (fun p => zJE S U (D p.1) p.2 (A p.1) (hA p.1))
lemma zJL (a b:K) (j l:Fin 3):
    zEe (fun i => S i × zAX) U
      (zJG D) (zJH S D A)
      (zJI a j) (zJI b l) =
      zIp _ U (zIv S j (A a)) (zIv S l (A b)):=
  zJA _ U _ (zJF S D A) (a,j) (b,l)
end Green17.PhaseHaar
end
section
open Filter Matrix
open scoped BigOperators MatrixOrder InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable {J:Type} [Fintype J] [DecidableEq J]
lemma zJM {I:Type} (ιs:I → Type)
    [∀i,Fintype (ιs i)] [∀i,DecidableEq (ιs i)]
    (U:Ultrafilter I) (d:ℕ) (a b:zFA ιs d):
    zIp ιs U a b =
      (d.factorial:ℝ) * ⟪zFB _ U d a,zFB _ U d b⟫_ℝ:= by
  simp only [zIp,dif_pos rfl,zEc]
  rfl
end Green17.PhaseHaar
end
section
open Filter Matrix WithLp
open scoped BigOperators InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {S A B:Type} [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
def zJN {d:ℕ} (P:Set S) (a:zDE (ι:= S × A) d):Prop:=
∀u:Fin d → S × A,(∃j,(u j).1 ∉ P) → a.val.ofLp u = 0
lemma zJO {d:ℕ} (M:Matrix B A ℝ) (P:Set S)
    (a:zDE (ι:= S × A) d) (ha:zJN P a):
    zJN P (zHL (zDp M) a):= by
  classical
  rintro u ⟨j,hj⟩
  change (zDM (zDp M) d *ᵥ a.val.ofLp) u = 0
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro v _
  by_cases h:(u j).1 = (v j).1
  · rw [ha v ⟨j,h ▸ hj⟩,mul_zero]
  · have h':zDM (zDp M) d u v = 0:= by
      unfold zDM
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [zDp,h]
    rw [h',zero_mul]
lemma zJP {d:ℕ} (hd:0 < d)
    (P Q:Set S) (hPQ:Disjoint P Q)
    (a b:zDE (ι:= S × A) d)
    (ha:zJN P a) (hb:zJN Q b):
    ⟪a,b⟫_ℝ = 0:= by
  let j:Fin d:= ⟨0,hd⟩
  change inner ℝ a.val b.val = 0
  simp only [PiLp.inner_apply,Real.inner_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases h:(u j).1 ∈ P
  · simp only [show b.val.ofLp u = 0 from hb u ⟨j,fun hq => Set.disjoint_left.mp hPQ h hq⟩,zero_mul,mul_zero]
  · simp only [show a.val.ofLp u = 0 from ha u ⟨j,h⟩,zero_mul,mul_zero]
lemma zJQ {d:ℕ} (hd:0 < d)
    (P Q:Set S) (hPQ:Disjoint P Q) (j l:Fin 3)
    (a b:zDE (ι:= S × Fin 2) d)
    (ha:zJN P a) (hb:zJN Q b):
    ⟪zHL (zDv S j) a,zHL (zDv S l) b⟫_ℝ = 0:=
  zJP hd P Q hPQ _ _
    (zJO _ P a ha) (zJO _ Q b hb)
lemma zJR
    (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
    (U:Ultrafilter ℕ) {d e:ℕ} (hd:0 < d)
    (P Q:∀i,Set (S i)) (a:zFA (fun i => S i × Fin 2) d)
    (b:zFA (fun i => S i × Fin 2) e) (j l:Fin 3)
    (h:∀ᶠ i in (U:Filter ℕ),Disjoint (P i) (Q i) ∧
       zJN (P i) (a.val i) ∧ zJN (Q i) (b.val i)):
    zIp _ U (zIv S j a) (zIv S l b) = 0:= by
  by_cases he:e=d
  · subst e
    rw [zJM _ U d]
    have H:= zAA.zCv _ U (zIv S j a) (zIv S l b)
    have hz:(fun i => inner ℝ ((zIv S j a).val i) ((zIv S l b).val i)) =ᶠ[(U:Filter ℕ)] (fun _ => 0):= by
      filter_upwards [h] with i hi
      exact zJQ hd (P i) (Q i) hi.1 j l _ _ hi.2.1 hi.2.2
    rw [tendsto_nhds_unique (H.congr' hz) tendsto_const_nhds,mul_zero]
  · simp only [zIp,dif_neg he]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Polynomial
namespace Green17
def zJS (i:Fin 3):ℝ:=
  if i = 0 then 0 else if i = 1 then Real.sqrt 3 else -Real.sqrt 3
def zJT (i:Fin 3):ℝ:=
  if i = 0 then 2/3 else 1/6
private theorem H_one (x:ℝ):zAB.H 1 x = x:= by
  simp [zAB.H,hermite_one]
private theorem H_two (x:ℝ):zAB.H 2 x = x^2 - 1:= by
  simp [zAB.H,show (2:ℕ) = 1+1 by decide,hermite_succ 1,
    hermite_one,pow_two]
lemma zJU (k:ℕ):
    Integrable (fun x:ℝ => x^k) (gaussianReal 0 1):= by
  simpa using (zAB.zBF ((Polynomial.X:ℝ[X])^k))
private theorem zJV:(∫ x:ℝ,x ∂gaussianReal 0 1) = 0:= by
  simpa only [H_one,show (1:ℕ) ≠ 0 by decide,if_false] using
    zAB.zBI 1
private theorem zJW:(∫ x:ℝ,x^2 ∂gaussianReal 0 1) = 1:= by
  simpa only [H_one,← pow_two,if_true,Nat.factorial_one,Nat.cast_one] using
    zAB.zBJ 1 1
private theorem zJX:(∫ x:ℝ,x^3 ∂gaussianReal 0 1) = 0:= by
  have h:
      (fun x:ℝ => x^3) = fun x => zAB.H 1 x * zAB.H 2 x + x:= by
    funext x
    rw [H_one,H_two]
    ring
  rw [h,integral_add (zAB.zBH 1 2)
    (by simpa only [pow_one] using zJU 1),
    zAB.zBJ,zJV]
  norm_num
private theorem zJY:(∫ x:ℝ,x^4 ∂gaussianReal 0 1) = 3:= by
  have h:(fun x:ℝ => x^4) = fun x =>
      (zAB.H 2 x * zAB.H 2 x + 2*x^2) - 1:= by
    funext x
    rw [H_two]
    ring
  have htwo:Integrable (fun x:ℝ => 2*x^2) (gaussianReal 0 1):=
    (zJU 2).const_mul 2
  let F:ℝ → ℝ:= fun x => zAB.H 2 x * zAB.H 2 x
  let G:ℝ → ℝ:= fun x => 2*x^2
  have hF:Integrable F (gaussianReal 0 1):= zAB.zBH 2 2
  rw [h]
  change (∫ x,(F + G) x - 1 ∂gaussianReal 0 1) = 3
  rw [integral_sub (hF.add htwo) (integrable_const 1)]
  change ((∫ x,F x + G x ∂gaussianReal 0 1) - ∫ x:ℝ,(1:ℝ) ∂gaussianReal 0 1) = 3
  rw [integral_add hF htwo]
  dsimp [F,G]
  rw [zAB.zBJ,integral_const_mul,zJW,integral_const]
  norm_num
lemma zJZ (k:Fin 5):
    (∑ i,zJT i * zJS i ^ k.val) =
      ∫ x:ℝ,x^k.val ∂gaussianReal 0 1:= by
  have hs:(Real.sqrt 3)^2 = (3:ℝ):= Real.sq_sqrt (by norm_num)
  fin_cases k
  · norm_num +decide [Fin.sum_univ_three,zJT,zJS]
  · simpa only [Fin.val_one,pow_one,zJV] using
      (show (∑ i,zJT i * zJS i) = 0 by
        norm_num +decide [Fin.sum_univ_three,zJT,zJS] )
  · simp only [zJW]
    norm_num +decide [Fin.sum_univ_three,zJT,zJS]
  · simp only [zJX]
    norm_num +decide [Fin.sum_univ_three,zJT,zJS]
    <;> ring
  · simp only [zJY]
    have h4:(Real.sqrt 3)^4 = (9:ℝ):= by nlinarith [congrArg (fun x:ℝ => x^2) hs]
    have hm4:(-Real.sqrt 3)^4 = (9:ℝ):= by
      calc
        _ = (Real.sqrt 3)^4:= by ring
        _ = _:= h4
    norm_num +decide [Fin.sum_univ_three,zJT,zJS,h4,hm4]
lemma zJa:∑ i,zJT i = 1:= by
  norm_num +decide [Fin.sum_univ_three,zJT]
lemma zJb:∑ i,zJT i * zJS i = 0:= by
  simpa only [Fin.val_one,pow_one,zJV] using zJZ 1
lemma zJc:∑ i,zJT i * zJS i ^ 2 = 1:= by
  have h:= zJZ 2
  change (∑ i,zJT i * zJS i ^ (2:ℕ)) =
    ∫ x:ℝ,x^(2:ℕ) ∂gaussianReal 0 1 at h
  exact h.trans zJW
end Green17
end
section
namespace Green17
section Modes
variable {X K:Type} [Fintype X] [Fintype K] [DecidableEq K] [Zero K]
  {n:ℕ}
def zJd (k:Fin n → K):ℕ:=
  (Finset.univ.filter fun i => k i ≠ 0).card
end Modes
end Green17
end
section
namespace Green17
abbrev zJe:= Fin 3 × Fin 3
def zJf (b:Bool) (x:zJe):ℝ:=
  if b then zJT x.1 * zJT x.2 else
    zAK x.1 * zAK x.2
def zJg (b:Bool) (k x:Fin 3):ℝ:=
  if b then (if k = 1 then zJS x else 1) else zAN k x
def zJh (b:Bool) (k x:Fin 3):ℝ:=
  if b && decide (k = 2) then zJS x else 1
def zJi (b:Bool) (k:Fin 3) (x:zJe):ℝ:=
  zJg b k x.1 * zJh b k x.2
private theorem zJj (u v:Fin 3 → ℝ):
    (∑ x:zJe,u x.1 * v x.2) = (∑ a,u a) * ∑ b,v b:= by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]
private theorem zJk:∑ a:Fin 3,zAK a = 1:= by
  norm_num [Fin.sum_univ_three,zAK]
private theorem zJl (u f g a b:Fin 3 → ℝ):
    (∑ x:zJe,(u x.1 * u x.2) * ((f x.1 * a x.2) * (g x.1 * b x.2))) =
      (∑ x,u x * (f x * g x)) * (∑ x,u x * (a x * b x)):= by
  rw [← zJj]
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma zJm (b:Bool) (k l:Fin 3):
    (∑ x,zJf b x * (zJi b k x * zJi b l x)) =
      if k=l then 1 else 0:= by
  cases b
  · change (∑ x:zJe,(zAK x.1 * zAK x.2) *
        ((zAN k x.1 * 1) * (zAN l x.1 * 1))) = _
    rw [zJl zAK (zAN k) (zAN l)
      (fun _ => 1) (fun _ => 1),zAO]
    simp [zJk]
  · change (∑ x:zJe,(zJT x.1 * zJT x.2) *
        ((zJg true k x.1 * zJh true k x.2) *
          (zJg true l x.1 * zJh true l x.2))) = _
    rw [zJl]
    have hs:(∑ x,zJT x * (zJS x * zJS x)) = 1:= by
      simpa only [← pow_two] using zJc
    fin_cases k <;> fin_cases l <;>
      norm_num +decide [zJg,zJh,zJa,zJb,hs]
end Green17
end
section
open MeasureTheory ProbabilityTheory
namespace Green17
def zJn (k:Fin 3) (x:ℝ × ℝ):ℝ:=
  (if k = 1 then x.1 else 1) * (if k = 2 then x.2 else 1)
def zJo:Measure (ℝ × ℝ):=
  (gaussianReal 0 1).prod (gaussianReal 0 1)
instance:IsProbabilityMeasure zJo:=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))
@[simp] theorem zJq (k:Fin 3) (x:zJe):
    zJn k (zJS x.1,zJS x.2) = zJi true k x:= by
  simp [zJn,zJi,zJg,zJh]
private theorem zJr {p:ℕ} (w:Fin p → Fin 3) (x:ℝ × ℝ):
    (∏ j,zJn (w j) x) =
      x.1^((Finset.univ.filter fun j => w j = 1).card) *
      x.2^((Finset.univ.filter fun j => w j = 2).card):= by
  simp only [zJn,Finset.prod_mul_distrib]
  rw [Finset.prod_ite,Finset.prod_ite]
  simp
lemma zJs {p:ℕ} (hp:p ≤ 4) (w:Fin p → Fin 3):
    (∫ x,∏ j,zJn (w j) x ∂zJo) =
      ∑ a,zJf true a * ∏ j,zJi true (w j) a:= by
  let r:= (Finset.univ.filter fun j => w j = 1).card
  let s:= (Finset.univ.filter fun j => w j = 2).card
  have hb (i:Fin 3):(Finset.univ.filter fun j => w j = i).card < 5:= by
    have h:= Finset.card_filter_le (s:= (Finset.univ:Finset (Fin p))) (fun j => w j = i)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega
  calc
    _ = (∫ x:ℝ,x^r ∂gaussianReal 0 1) * (∫ x:ℝ,x^s ∂gaussianReal 0 1):= by
      simp_rw [zJr]
      exact integral_prod_mul _ _
    _ = (∑ a,zJT a * zJS a ^ r) *
        (∑ a,zJT a * zJS a ^ s):= by
      rw [zJZ ⟨r,hb 1⟩,zJZ ⟨s,hb 2⟩]
    _ = _:= by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [zJf,Bool.true_eq,ite_true,← zJq,
        zJr]
      dsimp [r,s]
      ring
end Green17
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace BigOperators
namespace Green17
lemma zJt:
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
      (fun x => MeasurableEquiv.finTwoArrow x.ofLp) = zJo:= by
  rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
namespace PhaseHaar
lemma zJu (j:Fin 3):
    (stdGaussian (EuclideanSpace ℝ zAX)).map
      (fun x => MeasurableEquiv.finTwoArrow (zHc (zDY j)ᵀ x).ofLp) =
        zJo:= by
  let f:= zHc (zDY j)ᵀ
  let g:= fun x:EuclideanSpace ℝ (Fin 2) => MeasurableEquiv.finTwoArrow x.ofLp
  change (stdGaussian (EuclideanSpace ℝ zAX)).map (g ∘ f) = _
  rw [← Measure.map_map (by fun_prop:Measurable g) f.continuous.measurable]
  change ((stdGaussian (EuclideanSpace ℝ zAX)).map
    (zHc (zDY j)ᵀ)).map g = _
  rw [zHf]
  exact zJt
end PhaseHaar
end Green17
end
section
open Filter Matrix WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {A:Type} [Fintype A] [DecidableEq A]
def zJv (a:A):zDE (ι:= A) 1:=
  ⟨EuclideanSpace.single (fun _ => a) 1,zEy _⟩
lemma zJw (a:A):‖zJv a‖ = 1:= by
  change ‖EuclideanSpace.single (fun _:Fin 1 => a) (1:ℝ)‖ = 1
  rw [PiLp.norm_single,norm_one]
lemma zJx {S B:Type} [Fintype S] [DecidableEq S]
    [Fintype B] [DecidableEq B] (s:S) (k:B):
    zJN {s} (zJv (s,k)):= by
  rintro u ⟨i,hi⟩
  have hn:(fun _:Fin 1 => (s,k)) ≠ u:= by
    intro he
    apply hi
    change (u i).1 = s
    rw [← he]
  change ((EuclideanSpace.single (fun _:Fin 1 => (s,k)) (1:ℝ))) u = 0
  simp only [PiLp.single_apply,if_neg (Ne.symm hn)]
lemma zJy {B C:Type} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M:Matrix C A ℝ) (N:Matrix C B ℝ) (a:A) (b:B):
    ⟪zHL M (zJv a),zHL N (zJv b)⟫_ℝ =
      (Mᵀ * N) a b:= by
  rw [zH6]
  change (Pi.single (fun _:Fin 1 => a) (1:ℝ)) ⬝ᵥ
    (zDM (Mᵀ*N) 1 *ᵥ Pi.single (fun _:Fin 1 => b) (1:ℝ)) = _
  rw [single_dotProduct,one_mul]
  simp [Matrix.mulVec,dotProduct_single,zDM,Fin.prod_univ_one]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
def zJz (s:∀i,S i) (k:Fin 2):
    zFA (fun i => S i × Fin 2) 1:=
  ⟨fun i => zJv (s i,k),1,fun i => (zJw (s i,k)).le⟩
lemma zJ0 (U:Ultrafilter ℕ) (s:∀i,S i) (k:Fin 2):
    zFB _ U 1 (zJz S s k) ∈ zJC S U 1:=
  zEz _ U _
lemma zJ1 (U:Ultrafilter ℕ)
    (s t:∀i,S i) (j l:Fin 3) (k b:Fin 2) (a:Bool)
    (ha:∀ᶠ i in (U:Filter ℕ),(s i = t i) ↔ a = true):
    zIp _ U
      (zIv S j (zJz S s k))
      (zIv S l (zJz S t b)) =
      if a then ((zDY j)ᵀ * zDY l) k b else 0:= by
  rw [zJM _ U 1]
  let R:= ((zDY j)ᵀ * zDY l) k b
  have H:= zAA.zCv _ U
    (zIv S j (zJz S s k))
    (zIv S l (zJz S t b))
  have hh:(fun i => inner ℝ ((zIv S j (zJz S s k)).val i)
      ((zIv S l (zJz S t b)).val i)) =ᶠ[(U:Filter ℕ)]
        (fun _ => if a then R else 0):= by
    filter_upwards [ha] with i hi
    change ⟪zHL (zDv (S i) j) (zJv (s i,k)),
      zHL (zDv (S i) l) (zJv (t i,b))⟫_ℝ = _
    rw [zJy]
    unfold zDv
    erw [zDq,← zDs]
    simp only [zDp,hi]
    rfl
  rw [tendsto_nhds_unique (H.congr' hh) tendsto_const_nhds]
  simp [R]
lemma zJ2 (U:Ultrafilter ℕ)
    (s:∀i,S i) (Q:∀i,Set (S i)) (k:Fin 2) {d:ℕ}
    (b:zFA (fun i => S i × Fin 2) d) (j l:Fin 3)
    (h:∀ᶠ i in (U:Filter ℕ),s i ∉ Q i ∧ zJN (Q i) (b.val i)):
    zIp _ U (zIv S j (zJz S s k))
      (zIv S l b) = 0:= by
  apply zJR S U Nat.one_pos (fun i => {s i}) Q
  filter_upwards [h] with i hi
  exact ⟨Set.disjoint_singleton_left.mpr hi.1,zJx (s i) k,hi.2⟩
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K:Type} [Encodable K]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (D:K → ℕ)
variable (A:∀k,zFA (fun i => S i × Fin 2) (D k))
lemma zJ3
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zJJ S U D A ν)
    (hD:∀k,0 < D k)
    {T:Type} {Q:T → Type}
    (p:∀t,Q t → K) (P:∀t i,Set (S i))
    (hdisj:∀t u,t ≠ u →∀ᶠ i in (U:Filter ℕ),Disjoint (P t i) (P u i))
    (hP:∀t a,∀ᶠ i in (U:Filter ℕ),zJN (P t i) ((A (p t a)).val i)):
    iIndepFun (fun t (x:ℕ → ℝ) (j:Q t × Fin 3) =>
      x (zJI (p t j.1) j.2)) (ν:Measure (ℕ → ℝ)):= by
  refine zI2 (fun i => S i × zAX) U
    (zJG D) (zJH S D A) ν hν
    (fun t (j:Q t × Fin 3) => zJI (p t j.1) j.2) ?_
  intro t u h a b
  rw [zJL S U D A]
  apply zJR S U (hD _) (P t) (P u)
  filter_upwards [hdisj t u h,hP t a.1,hP u b.1] with i h1 h2 h3
  exact ⟨h1,h2,h3⟩
end Green17.PhaseHaar
end
section
open Matrix Filter WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {A B:Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
def zJ4 (e:A ↪ B):Matrix B A ℝ:=
  fun b a => if b = e a then 1 else 0
lemma zJ5 (e:A ↪ B):
    (zJ4 e)ᵀ * zJ4 e = 1:= by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · simp [zJ4,Matrix.one_apply,e.injective.eq_iff]
  · intro b _ h
    simp [zJ4,h]
  · simp
variable {S C:Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
def zJ6 (P:Set S):(P × C) ↪ (S × C):=
  ⟨fun q => (q.1.val,q.2),fun x y h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z:S × C => z.2) h)⟩
lemma zJ7 (P:Set S) [Fintype P] [DecidablePred (· ∈ P)] {d:ℕ}
    (a:zDE (ι:= P × C) d):
    zJN P (zHL (zJ4 (zJ6 P)) a):= by
  classical
  rintro w ⟨j,hj⟩
  change (zDM (zJ4 (zJ6 P)) d *ᵥ a.val.ofLp) w = 0
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro b _
  have hb:zDM (zJ4 (zJ6 P)) d w b = 0:= by
    unfold zDM
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold zJ4
    have hn:w j ≠ zJ6 P (b j):= by
      intro he
      apply hj
      rw [he]
      exact (b j).1.property
    exact if_neg hn
  rw [hb,zero_mul]
variable (S':ℕ → Type) [∀i,Fintype (S' i)] [∀i,DecidableEq (S' i)]
  (P:∀i,Set (S' i)) [∀i,Fintype (P i)] [∀i,DecidablePred (· ∈ P i)]
end Green17.PhaseHaar
end
section
open Filter
namespace Green17.PhaseHaar
def zJ8 (N:ℕ → ℕ) (m i:ℕ):Set (Fin (N i)):=
  {a | m ≤ a.val}
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex
open scoped RealInnerProductSpace Topology MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
lemma zJ9 {A B:Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (M:Matrix B A ℝ):
    (stdGaussian (EuclideanSpace ℝ A)).map (zHc M) =
      multivariateGaussian 0 (M*Mᵀ):= by
  have hg:(M*Mᵀ).PosSemidef:= by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  let f:= zHc M
  apply Measure.ext_of_charFun
  funext t
  have hpair (x:EuclideanSpace ℝ A):⟪f x,t⟫ = ⟪x,f.adjoint t⟫:=
    (f.adjoint_inner_right x t).symm
  have hn:‖f.adjoint t‖^2 = t ⬝ᵥ ((M*Mᵀ) *ᵥ t):= by
    rw [← real_inner_self_eq_norm_sq,← hpair]
    unfold f
    rw [zHd]
    change inner ℝ (toLp 2 (M *ᵥ (Mᵀ *ᵥ t.ofLp))) t = _
    rw [Matrix.mulVec_mulVec]
    simp [PiLp.inner_apply,Real.inner_apply,dotProduct,mul_comm]
  calc
    _ = charFun (stdGaussian (EuclideanSpace ℝ A)) (f.adjoint t):= by
      rw [charFun_apply,charFun_apply,integral_map f.continuous.aemeasurable (by fun_prop)]
      simp_rw [hpair]
    _ = _:= by
      rw [charFun_stdGaussian,charFun_multivariateGaussian hg]
      simp only [inner_zero_right,ofReal_zero,zero_mul,zero_sub,hn,neg_div]
      rw [← Complex.ofReal_pow,hn]
def zKA:
    Matrix (Fin 2 × Fin 3) zAX ℝ:=
  fun j a => zDY j.2 a j.1
variable {K:Type} [Encodable K] (m:ℕ)
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (s:∀i,Fin m → S i)
variable (D:K → ℕ)
variable (A:∀k,zFA (fun i => S i × Fin 2) (D k))
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (U:Ultrafilter ℕ)
def zKB (r i:ℕ):Fin (N i):=
  if h:r < N i then ⟨r,h⟩ else ⟨0,hN i⟩
variable (K:ℕ → Type) [∀m,Encodable (K m)]
variable (D:∀m,K m → ℕ)
variable (A:∀m k,zFA (fun i => Fin (N i) × Fin 2) (D m k))
abbrev zKC:= (ℕ × Fin 2) ⊕ (Σ m,K m)
def zKD:zKC K → ℕ
  | .inl _ => 1
  | .inr ⟨m,k⟩ => D m k
def zKE:
∀j,zFA (fun i => Fin (N i) × Fin 2) (zKD K D j)
  | .inl ⟨r,k⟩ => zJz (fun i => Fin (N i)) (zKB N hN r) k
  | .inr ⟨m,k⟩ => A m k
abbrev zKF (ν:ProbabilityMeasure (ℕ → ℝ)):=
  zJJ (fun i => Fin (N i)) U (zKD K D)
    (zKE N hN K D A) ν
lemma zKG (hD:∀m k,0 < D m k):
∀j,0 < zKD K D j
  | .inl _ => Nat.one_pos
  | .inr ⟨m,k⟩ => hD m k
include hwk in
lemma zKH
    (hD:∀m k,0 < D m k)
    (hA:∀m k,zFB _ U (D m k) (A m k) ∈ zJC (fun i => Fin (N i)) U (D m k)):
∃ν:ProbabilityMeasure (ℕ → ℝ),zKF N hN U K D A ν:= by
  have hprim (j:zKC K):
      zFB _ U _ (zKE N hN K D A j) ∈
        zJC (fun i => Fin (N i)) U (zKD K D j):= by
    rcases j with ⟨r,k⟩ | ⟨m,k⟩
    · exact zJ0 _ U _ k
    · exact hA m k
  obtain ⟨ν,_,hν⟩:= zJK (fun i => Fin (N i)) U _ _
    (zKG K D hD) hprim
  exact ⟨ν,hν⟩
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
abbrev zKI (m i:ℕ):= zJ8 N m i × Fin 2
abbrev zKJ (i:ℕ):= Fin (N i) × Fin 2
abbrev zKK (i:ℕ):= Fin (N i) × zAX
instance zKL (m i:ℕ):DecidablePred (· ∈ zJ8 N m i):=
  fun a => inferInstanceAs (Decidable (m ≤ a.val))
instance zKM (m i:ℕ):Fintype (zJ8 N m i):= inferInstance
def zKN (m i:ℕ):
    Matrix (zKJ N i) (zKI N m i) ℝ:=
  zJ4 (zJ6 (zJ8 N m i))
lemma zKO (m i:ℕ):
    (zKN N m i)ᵀ * zKN N m i = 1:=
  zJ5 _
def zKP (m:ℕ) (F:zG9 U (zKI N m)):
    zG9 U (zKJ N):=
  F.zHk U _ _ (zKN N m) zero_le_one
    (fun i => zH4 _ (zKO N m i))
    zero_le_one (fun i => zH5 _ (zKO N m i))
include hwk in
lemma zKQ (m:ℕ) (F:zG9 U (zKI N m)) (i:ℕ):
    (zKP N U m F).zG5 U _ i =
      zHh (zKN N m i) (zKO N m i)
        (F.zG5 U _ i):=
  zG9.zHl U _ _ F _ _ _ _ _ (zKO N m) i
lemma zKR (m:ℕ) (F:zG9 U (zKI N m))
    (j:(zKP N U m F).J) (i:ℕ):
    zJN (zJ8 N m i) (((zKP N U m F).B j).val i):= by
  unfold zKP zG9.zHk
  exact zJ7 (zJ8 N m i) ((F.B j).val i)
variable (F:∀m,ℕ → zG9 U (zKI N m))
lemma zKS (m k i:ℕ):
    zJN (zJ8 N m i) ((((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j)))) m k).val i):= by
  let PF:= fun j => zKP N U m (F m j)
  have H (o:Option (Σ r,(PF r).J)):
      zJN (zJ8 N m i)
        ((zHw U (zKJ N) PF o).val i):= by
    cases o with
    | none =>
      change zJN (zJ8 N m i) (0:zDE (ι:= zKJ N i) 1)
      intro _ _
      rfl
    | some j =>
      exact zKR N U m (F m j.1) j.2 i
  exact H _
include hwk in
lemma zKT:
∃ν:ProbabilityMeasure (ℕ → ℝ),
      zKF N hN U ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j)))) ((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j)))) ν:= by
  apply zKH N hN U ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j)))) ((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))
  · exact fun m => zIl U _ _
  · exact fun m => zIm U _ _
def zKU (m r:ℕ) (l:Fin 3):zG1 where
  J:= (F m r).J
  idx:= fun j => zJI
    ((Sum.inr ⟨m,(zIk U (zKJ N)
      (fun a => zKP N U m (F m a)) r).idx j⟩):zKC ((fun _:ℕ => ℕ))) l
  terms:= (F m r).terms
include hwk in
lemma zKV (m r:ℕ) (l:Fin 3) (i:ℕ):
    (zKU N U F m r l).zG5 (zKK N) ((zJG (zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))))) ((zJH (fun i => Fin (N i)) (zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) (zKE N hN ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j)))) ((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))))) i =
      zHh (zDv (Fin (N i)) l) (zDw l)
        (zHh (zKN N m i) (zKO N m i)
          ((F m r).zG5 U _ i)):= by
  let PF:= fun a => zKP N U m (F m a)
  let E:= zKU N U F m r l
  let k (j:E.J):zKC ((fun _:ℕ => ℕ)):=
    Sum.inr ⟨m,(zIk U (zKJ N) PF r).idx j⟩
  let Q:= zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))
  let H:= zJF (fun i => Fin (N i)) Q (zKE N hN ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j)))) ((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j)))))
  let L:zG9 U (zKK N):=
    (PF r).zHk U _ _ (fun i => zDv (Fin (N i)) l) zero_le_one
      (fun i => zH4 _ (zDw l)) zero_le_one
      (fun i => zH5 _ (zDw l))
  have he (j:E.J):((zJG (zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))))) (E.idx j) = L.D j:= by
    exact (zI6 (Q ∘ Prod.fst) (k j,l)).trans
      (zIn U (zKJ N) PF r j)
  have heF (j:E.J):
      zEa (zKK N) (he j) (((zJH (fun i => Fin (N i)) (zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) (zKE N hN ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j)))) ((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))))) (E.idx j)) = L.B j:= by
    let x:= zI6 (Q ∘ Prod.fst) (k j,l)
    let y:= zIn U (zKJ N) PF r j
    have hx:= zI7 (zKK N) (Q ∘ Prod.fst) H (k j,l)
    have htrans {d e f:ℕ} (a:d = e) (b:e = f) (z:zFA (zKK N) d):
        zEa (zKK N) (a.trans b) z =
        zEa (zKK N) b (zEa (zKK N) a z):= by
      subst e f
      rfl
    change zEa (zKK N) (x.trans y)
      (zI5 (zKK N) (Q ∘ Prod.fst) H (Encodable.encode (k j,l))) = L.B j
    rw [htrans x y,hx]
    have hmap {d e:ℕ} (h:d=e) (a:zFA (zKJ N) d):
        zEa (zKK N) h (zIv (fun i => Fin (N i)) l a) =
          zIv (fun i => Fin (N i)) l (zEa (zKJ N) h a):= by
      subst e
      rfl
    change zEa (zKK N) y (zIv (fun i => Fin (N i)) l
      (zIj U (zKJ N) PF ((zIk U (zKJ N) PF r).idx j))) =
      zIv (fun i => Fin (N i)) l ((PF r).B j)
    refine (hmap y _).trans ?_
    exact congrArg (zIv (fun i => Fin (N i)) l) (zIo U (zKJ N) PF r j)
  have hEq:E.zG5 (zKK N) ((zJG (zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))))) ((zJH (fun i => Fin (N i)) (zKD ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) (zKE N hN ((fun _:ℕ => ℕ)) ((fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j)))) ((fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))))) i = L.zG5 U (zKK N) i:=
    zHz (zKK N) _ _ _ _ he heF i _
  rw [show zKU N U F m r l = E from rfl,hEq]
  unfold L
  rw [zG9.zHl U _ _ _ _ _ _ _ _ (fun _ => zDw l),
      zKQ]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (X:∀m,ℕ →∀i,(zKI N m i → ℝ) →₂[std (zKI N m i)] ℝ)
def zKW (m r:ℕ) (j:Fin 3) (i:ℕ):
    (zKK N i → ℝ) →₂[std (zKK N i)] ℝ:=
  zHh (zDv (Fin (N i)) j) (zDw j)
    (zHh (zKN N m i) (zKO N m i)
      (X m r i))
def zKX (m:ℕ) (j:Fin 3):Set ℕ:=
  Set.range fun k:ℕ => zJI
    (Sum.inr ⟨m,k⟩:zKC (fun _ => ℕ)) j
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.SymmetricChaos
def zKY (f:ℕ → ℕ) (x:ℕ → ℝ):ℕ → ℝ:=
  fun n => x (f n)
lemma zKZ (f:ℕ → ℕ):Measurable (zKY f):=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (f n))
lemma zKa (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ)
    (hν:zIx ν K) (f:ℕ → ℕ):
    zIx (ν.map (zKZ f).aemeasurable) (fun a b => K (f a) (f b)):= by
  intro J _ _ g
  let G (x:ℕ → ℝ):EuclideanSpace ℝ J:= toLp 2 (fun j => x (g j))
  have hG:Measurable G:= (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (g j))
  change ((ν:Measure (ℕ → ℝ)).map (zKY f)).map G = _
  rw [Measure.map_map hG (zKZ f)]
  exact hν J (f ∘ g)
lemma zKb (ν μ:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ)
    (hν:zIx ν K) (hμ:zIx μ K):ν = μ:= by
  classical
  apply Subtype.ext
  change (ν:Measure (ℕ → ℝ)) = (μ:Measure (ℕ → ℝ))
  letI:IsProbabilityMeasure (ν:Measure (ℕ → ℝ)):= ν.property
  letI:IsProbabilityMeasure (μ:Measure (ℕ → ℝ)):= μ.property
  refine ext_of_generate_finite (measurableCylinders (fun _:ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨J,A,hA,rfl⟩:= (mem_measurableCylinders s).mp hs
  let g (x:ℕ → ℝ):EuclideanSpace ℝ J:= toLp 2 (fun j => x j.val)
  have hg:Measurable g:= (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.val)
  let e:= MeasurableEquiv.toLp 2 (J → ℝ)
  have hpre:cylinder J A = g ⁻¹' (e.symm ⁻¹' A):= by ext x; rfl
  have heq:(ν:Measure (ℕ → ℝ)).map g = (μ:Measure (ℕ → ℝ)).map g:=
    (hν J Subtype.val).trans (hμ J Subtype.val).symm
  rw [hpre,← Measure.map_apply hg (e.symm.measurable hA),heq,
    Measure.map_apply hg (e.symm.measurable hA)]
lemma zKc (ν:ProbabilityMeasure (ℕ → ℝ))
    (K:ℕ → ℕ → ℝ) (hν:zIx ν K) (f g:ℕ → ℕ)
    (h:∀a b,K (f a) (f b) = K (g a) (g b)):
    ν.map (zKZ f).aemeasurable = ν.map (zKZ g).aemeasurable:= by
  have hK:(fun a b => K (f a) (f b)) = fun a b => K (g a) (g b):= funext fun a => funext (h a)
  apply zKb _ _ _ (zKa ν K hν f)
  rw [hK]
  exact zKa ν K hν g
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix WithLp
namespace Green17.SymmetricChaos
variable {I:Type} (S:I → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter I)
variable (D E:ℕ → ℕ)
variable (A:∀n,zFA S (D n)) (B:∀n,zFA S (E n))
variable (f:ℕ → ℕ)
lemma zKd
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zG4 S U E B ν)
    (hC:∀a b,zEe S U E B (f a) (f b) =
      zEe S U D A a b):
    zG4 S U D A ((ν.map (zKZ f).aemeasurable)):= by
  have H:= zKa ν (zEe S U E B)
    (zI1 S U E B ν hν) f
  have hK:(fun a b => zEe S U E B (f a) (f b)) =
      zEe S U D A:= funext fun a => funext (hC a)
  rw [hK] at H
  intro J _ _ g
  exact H J g
lemma zKe
    (hD:∀n,E (f n) = D n)
    (hA:∀n,zEa S (hD n) (B (f n)) = A n)
    (a b:ℕ):
    zEe S U E B (f a) (f b) =
      zEe S U D A a b:= by
  change zIp S U (B (f a)) (B (f b)) =
    zIp S U (A a) (A b)
  rw [← zIq S U _ _ (hD a) (hD b),hA,hA]
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped InnerProductSpace RealInnerProductSpace ProbabilityTheory
namespace Green17.SymmetricChaos
variable (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ) (hν:zIx ν K)
include hν in
lemma zKf (n:ℕ):
    MemLp (fun x:ℕ → ℝ => x n) 2 (ν:Measure (ℕ → ℝ)):= by
  let f (x:ℕ → ℝ):EuclideanSpace ℝ Unit:= toLp 2 (fun _ => x n)
  have hf:Measurable f:= (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply n)
  let M:Matrix Unit Unit ℝ:= Matrix.of fun _ _ => K n n
  let L:= EuclideanSpace.proj (𝕜:= ℝ) ()
  have h:MemLp L 2 (multivariateGaussian (0:EuclideanSpace ℝ Unit) M):=
    L.comp_memLp' IsGaussian.memLp_two_id
  rw [← hν Unit (fun _ => n)] at h
  exact h.comp_of_map hf.aemeasurable
include hν in
lemma zKg (n:ℕ):
    (∫ x:ℕ → ℝ,x n ∂(ν:Measure (ℕ → ℝ))) = 0:= by
  let f (x:ℕ → ℝ):EuclideanSpace ℝ Unit:= toLp 2 (fun _ => x n)
  have hf:Measurable f:= (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply n)
  let L:= EuclideanSpace.proj (𝕜:= ℝ) ()
  change (∫ x,L (f x) ∂(ν:Measure (ℕ → ℝ))) = _
  have hm:(ν:Measure (ℕ → ℝ)).map f =
      multivariateGaussian (0:EuclideanSpace ℝ Unit) (Matrix.of fun _ _ => K n n):=
    hν Unit (fun _ => n)
  rw [← integral_map hf.aemeasurable L.continuous.measurable.aestronglyMeasurable,
    hm,ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian,map_zero]
def zKh (n:ℕ):
    (ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ:=
  (zKf ν K hν n).toLp _
lemma zKi (n:ℕ):
    (zKh ν K hν n:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
      fun x => x n:=
  (zKf ν K hν n).coeFn_toLp
lemma zKj
    (hps:∀f:Bool → ℕ,(Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b:ℕ):
    ⟪zKh ν K hν a,zKh ν K hν b⟫_ℝ = K a b:= by
  rw [L2.inner_def]
  have H:= zIz ν K hν hps a b
  rw [covariance_eq_sub (zKf ν K hν a) (zKf ν K hν b),
    zKg ν K hν a,zKg ν K hν b,
    zero_mul,sub_zero] at H
  rw [← H]
  apply integral_congr_ae
  filter_upwards [zKi ν K hν a,zKi ν K hν b] with x ha hb
  rw [ha,hb,Real.inner_apply]
  simp [Pi.mul_apply,mul_comm]
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
namespace Green17.SymmetricChaos
open HermiteProduct
def zKk (n:ℕ):zG1 where
  J:= Unit
  idx:= fun _ => n
  terms:= [(1,[()])]
lemma zKl {I:Type} (S:I → Type)
    [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
    (U:Ultrafilter I) (D:ℕ → ℕ) (B:∀n,zFA S (D n))
    (n:ℕ) (x:ℕ → ℝ):
    (zKk n).eval S U D B x = x n:= by
  simp [zKk,zG1.eval,zEP,zEM]
lemma zKm {I:Type} (S:I → Type)
    [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
    (D:ℕ → ℕ) (B:∀n,zFA S (D n)) (n:ℕ) (i:I):
    (zKk n).zG5 S D B i =
      zBy ((B n).val i).val.ofLp:= by
  classical
  let tag (_:Fin (D n)):Fin 1:= 0
  let e (j:Fin 1):Fin (D n) ≃ {x // tag x = j}:=
    (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).symm
  have he:= zEH tag (fun _ => D n) e
    (fun _ => ((B n).val i).val.ofLp)
  have hT:zD9 tag (fun _ => D n) e
    (fun _ => ((B n).val i).val.ofLp) = ((B n).val i).val.ofLp:= by
    funext w
    simp [zD9,zDT,e,Equiv.subtypeUnivEquiv]
    rfl
  rw [hT] at he
  unfold zKk zG1.zG5
  simp only [zGa,one_smul,add_zero,zEY]
  exact he.symm
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (F:∀m,ℕ → zG9 U (zKI N m))
def zKn (p:(ℕ × Fin 2) × Fin 3):ℕ:=
  zJI (Sum.inl p.1:zKC (fun _ => ℕ)) p.2
lemma zKo {I:Type} (B:I → Type)
    [∀i,Fintype (B i)] [∀i,DecidableEq (B i)]
    (d:ℕ → ℕ) (a:∀n,zFA B (d n)) (k e:ℕ) (h:d k = e)
    (c:zFA B e) (hc:zEa B h (a k) = c) (i:I):
    (zKk k).zG5 B d a i = zBy (c.val i).val.ofLp:= by
  subst e
  rw [← hc,zKm]
  rfl
include hwk in
lemma zKp
    (p:(ℕ × Fin 2) × Fin 3) (i:ℕ):
    (zKk (zKn p)).zG5 (zKK N) ((zJG ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))))) ((zJH ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))) (fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))))) i =
      zHh (zDv (Fin (N i)) p.2) (zDw p.2)
        (zBy ((zJv (zKB N hN p.1.1 i,p.1.2)).val.ofLp)):= by
  let k:zKC (fun _ => ℕ):= Sum.inl p.1
  have hD:((zJG ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))))) (zKn p) = 1:=
    zI6 (((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) ∘ Prod.fst) (k,p.2)
  have hA:= zI7 (zKK N) (((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) ∘ Prod.fst)
    (zJF ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))) (fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j)))))) (k,p.2)
  let a:= zIv ((fun i => Fin (N i))) p.2 (zJz ((fun i => Fin (N i))) (zKB N hN p.1.1) p.1.2)
  have hA':zEa (zKK N) hD (((zJH ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))) (fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))))) (zKn p)) = a:= hA
  rw [zKo (zKK N) ((zJG ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))))) ((zJH ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun j => zKP N U m (F m j))) (fun m => zIj U (zKJ N) (fun j => zKP N U m (F m j))))))) _ 1 hD a hA',
    zHi]
  rfl
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable (U:Ultrafilter ℕ) (ιn:ℕ → Type) [∀i,Fintype (ιn i)] [∀i,DecidableEq (ιn i)]
include hwk in
lemma zKq
    (X:ℕ →∀i,(ιn i → ℝ) →₂[std (ιn i)] ℝ)
    (D:ℕ → ℕ) (B:∀j,zFA ιn (D j)) (hD:∀j,0 < D j)
    (hB:∀j,zFB ιn U (D j) (B j) ∈
      (zAA.zDB (zDK ιn U (D j)))ᗮ)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zG4 ιn U D B ν)
    (M:ℕ → ℕ → zG1) (S:ℕ → Set ℕ)
    (hM:∀r n j,(M r n).idx j ∈ S r)
    (ε:ℕ → ℝ) (hz:Tendsto ε atTop (𝓝 0))
    (hclose:∀r n,∀ᶠ i in (U:Filter ℕ),dist ((M r n).zG5 ιn D B i) (X r i) ≤ ε n):
∃(V:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)),
      (∀r,V r ∈ Set.range (zIf (S r) (ν:Measure (ℕ → ℝ)))) ∧
      (∃v:ℕ → ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ),
        (∀r a,(v r a:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
          (M r a).eval ιn U D B) ∧∀r,Tendsto (v r) atTop (𝓝 (V r))) ∧
∀(s:Finset ℕ) (c:ℕ → ℝ) (t:ℝ),
        Tendsto (fun i => ∫ x,zAI t ((∑ r ∈ s,c r • X r i) x) ∂std (ιn i))
          (U:Filter ℕ) (𝓝 (∫ x,zAI t ((∑ r ∈ s,c r • V r) x) ∂(ν:Measure (ℕ → ℝ)))):= by
  choose V hVdata hphase using fun r =>
    zH0 ιn U D hD B hB ν hν (X r) (M r) ε hz (hclose r)
  choose v hv hV hvdist using hVdata
  refine ⟨V,?_,⟨v,hv,hV⟩,fun s c t => ?_⟩
  · intro r
    exact zIh ιn U D B (ν:Measure (ℕ → ℝ))
      (S r) (M r) (hM r) (v r) (V r) (hv r) (hV r)
  · choose P hP hPv using fun n => zIc U ιn D B ν s c (fun r => M r n)
      (fun r => v r n) (fun r => hv r n)
    let δ n:= (∑ r ∈ s,‖c r‖) * ε n
    have hδ:Tendsto δ atTop (𝓝 0):= by simpa only [δ,mul_zero] using hz.const_mul (∑ r ∈ s,‖c r‖)
    have hPclose (n:ℕ):
∀ᶠ i in (U:Filter ℕ),dist ((P n).zG5 ιn D B i) (∑ r ∈ s,c r • X r i) ≤ δ n:= by
      have hall:= (eventually_all_finset s).mpr (fun r _ => hclose r n)
      filter_upwards [hall] with i hi
      rw [hP,dist_eq_norm,← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      change _ ≤ (∑ r ∈ s,‖c r‖) * ε n
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro r hr
      rw [← smul_sub,norm_smul]
      exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hi r hr) (norm_nonneg _)
    obtain ⟨W,⟨w,hw,hwlim,_⟩,hW⟩:= zH0 ιn U D hD B hB ν hν
      (fun i => ∑ r ∈ s,c r • X r i) P δ hδ hPclose
    have hsame (n:ℕ):w n = ∑ r ∈ s,c r • v r n:=
      Lp.ext ((hw n).trans (hPv n).symm)
    have hsum:Tendsto (fun n => ∑ r ∈ s,c r • v r n) atTop (𝓝 (∑ r ∈ s,c r • V r)):=
      tendsto_finsetSum _ (fun r _ => (hV r).const_smul (c r))
    have hWV:W = ∑ r ∈ s,c r • V r:= tendsto_nhds_unique hwlim (by rw [funext hsame]; exact hsum)
    rw [hWV] at hW
    exact hW t
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (X:∀m,ℕ →∀i,(zKI N m i → ℝ) →₂[std (zKI N m i)] ℝ)
abbrev zKr:= (ℕ × ℕ × Fin 3) ⊕ ((ℕ × Fin 2) × Fin 3)
def zKs
    (p:(ℕ × Fin 2) × Fin 3) (i:ℕ):
    (zKK N i → ℝ) →₂[std (zKK N i)] ℝ:=
  zHh (zDv (Fin (N i)) p.2) (zDw p.2)
    (zBy ((zJv (zKB N hN p.1.1 i,p.1.2)).val.ofLp))
def zKt
    (v:zKr) (i:ℕ):(zKK N i → ℝ) →₂[std (zKK N i)] ℝ:=
  match v with
  | .inl p => zKW N X p.1 p.2.1 p.2.2 i
  | .inr p => zKs N hN p i
def zKu:zKr → Set ℕ
  | .inl p => zKX p.1 p.2.2
  | .inr p => {zKn p}
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (X:∀m,ℕ →∀i,(zKI N m i → ℝ) →₂[std (zKI N m i)] ℝ)
set_option maxHeartbeats 1000000 in
include hwk in
lemma zKv
    (hU:(U:Filter ℕ) ≤ atTop)
    (hX:∀m r,zEn (zKI N m) (X m r))
    (R:ℕ → ℕ → ℝ) (hR:∀m r i,‖X m r i‖ ≤ R m r)
    (q:ℕ → zKr):
∃(F:∀m,ℕ → zG9 U (zKI N m))
      (ν:ProbabilityMeasure (ℕ → ℝ))
      (Z:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)),
      let b (m:ℕ):= fun a => zKP N U m (F m a)
      zKF N hN U (fun _ => ℕ) (fun m => zIi U (zKJ N) (b m))
        (fun m => zIj U (zKJ N) (b m)) ν ∧
      (∀r,Z r ∈ Set.range (zIf (zKu (q r))
        (ν:Measure (ℕ → ℝ)))) ∧
      (∀r p,q r = .inr p → (Z r:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
        (fun x => x (zKn p))) ∧
      (∃v:ℕ → ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ),
        (∀r p,q r = .inl p →∀a,
          (v r a:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
            (zKU N U F p.1 (Nat.pair p.2.1 a) p.2.2).eval
              (zKK N) U
              (zJG (zKD (fun _ => ℕ)
                (fun m => zIi U (zKJ N) (b m))))
              (zJH (fun i => Fin (N i))
                (zKD (fun _ => ℕ) (fun m => zIi U (zKJ N) (b m)))
                (zKE N hN (fun _ => ℕ)
                  (fun m => zIi U (zKJ N) (b m))
                  (fun m => zIj U (zKJ N) (b m))))) ∧
∀r,Tendsto (v r) atTop (𝓝 (Z r))) ∧
∀(s:Finset ℕ) (c:ℕ → ℝ) (t:ℝ),
        Tendsto (fun i => ∫ x,zAI t
          ((∑ r ∈ s,c r • zKt N hN X (q r) i) x)
          ∂std (zKK N i)) (U:Filter ℕ)
          (𝓝 (∫ x,zAI t ((∑ r ∈ s,c r • Z r) x) ∂(ν:Measure (ℕ → ℝ)))):= by
  let ε (a:ℕ):= (1:ℝ)/(a+1)
  have hε (a:ℕ):0 < ε a:= by dsimp [ε]; positivity
  have hz:Tendsto ε atTop (𝓝 0):= tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun m r a => zH3 U
    (zKI N m) hU (X m r) (hX m r) (R m r) (hR m r) (ε a) (hε a)
  let F (m k:ℕ):= P m (Nat.unpair k).1 (Nat.unpair k).2
  obtain ⟨ν,hν⟩:= zKT N hN U F
  let b (m:ℕ):= fun a => zKP N U m (F m a)
  let d (m:ℕ):= zIi U (zKJ N) (b m)
  let B (m:ℕ):= zIj U (zKJ N) (b m)
  let D:= zKD (fun _ => ℕ) d
  let A:= zKE N hN (fun _ => ℕ) d B
  let hD:= zKG (fun _ => ℕ) d (fun m => zIl U _ _)
  have hB (k:zKC (fun _ => ℕ)):
      zFB _ U (D k) (A k) ∈ zJC (fun i => Fin (N i)) U (D k):= by
    rcases k with ⟨r,k⟩ | ⟨m,k⟩
    · exact zJ0 _ U _ k
    · exact zIm U _ _ _
  let G:= zJG D
  let W:= zJH (fun i => Fin (N i)) D A
  have hG:= zI8 (D ∘ (Prod.fst:zKC (fun _ => ℕ) × Fin 3 → _))
    (fun k => hD k.1)
  have hW:= zI9 (zKK N) U (D ∘ (Prod.fst:zKC (fun _ => ℕ) × Fin 3 → _))
    (zJF (fun i => Fin (N i)) D A)
    (fun k => zJE _ U (D k.1) k.2 (A k.1) (hB k.1))
  let M (r a:ℕ):= match q r with
    | .inl p => zKU N U F p.1 (Nat.pair p.2.1 a) p.2.2
    | .inr p => zKk (zKn p)
  let T (r i:ℕ):= zKt N hN X (q r) i
  have hM (r a:ℕ) (j:(M r a).J):(M r a).idx j ∈ zKu (q r):= by
    revert j
    unfold M
    cases q r with
    | inl p => intro j; exact ⟨_,rfl⟩
    | inr p => intro j; exact Set.mem_singleton _
  have hC (r a:ℕ):∀ᶠ i in (U:Filter ℕ),
      dist ((M r a).zG5 (zKK N) G W i) (T r i) ≤ ε a:= by
    unfold M T
    generalize q r = p
    cases p with
    | inl p =>
      filter_upwards [hP p.1 p.2.1 a] with i hi
      change dist ((zKU N U F p.1 (Nat.pair p.2.1 a) p.2.2).zG5
        (zKK N) G W i) (zKW N X p.1 p.2.1 p.2.2 i) ≤ _
      rw [zKV N hN U F]
      unfold zKW
      rw [(zHh _ (zDw p.2.2)).isometry.dist_eq,
        (zHh _ (zKO N p.1 i)).isometry.dist_eq]
      simpa only [F,Nat.unpair_pair] using hi
    | inr p =>
      filter_upwards [] with i
      change dist ((zKk (zKn p)).zG5
        (zKK N) G W i) (zKs N hN p i) ≤ _
      rw [zKp N hN U F]
      change dist (zKs N hN p i) (zKs N hN p i) ≤ _
      rw [dist_self]
      exact (hε a).le
  obtain ⟨Z,hZ,⟨v,hv,hvLim⟩,hZ'⟩:= zKq U
    (zKK N) T G W hG hW ν hν M (fun r => zKu (q r)) hM ε hz hC
  refine ⟨F,ν,Z,hν,hZ,?_,⟨v,?_,hvLim⟩,hZ'⟩
  rotate_left
  · intro r p hp a
    have H:= hv r a
    simpa only [M,hp] using H
  intro r p hp
  have hEq (a:ℕ):v r a = v r 0:= by
    apply Lp.ext
    have h1:= hv r a
    have h0:= hv r 0
    simp only [M,hp] at h1 h0
    exact h1.trans h0.symm
  have hL:Z r = v r 0:= tendsto_nhds_unique (hvLim r) (by
    rw [funext hEq]
    exact tendsto_const_nhds)
  rw [hL]
  have H:= hv r 0
  simp only [M,hp] at H
  refine H.trans (Eventually.of_forall ?_)
  intro x
  exact zKl (zKK N) U G W (zKn p) x
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.SymmetricChaos
variable {Ω Ξ J:Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ν:Measure Ω} {μ:Measure Ξ}
lemma zKw (j₀:J) (f:J → Ω → Ξ)
    (hf:∀j,MeasurePreserving (f j) ν μ)
    (p:ℕ → (Ξ →₂[μ] ℝ)) (q:J → (Ω →₂[ν] ℝ))
    (h:∀j,Tendsto (fun n => Lp.compMeasurePreserving (f j) (hf j) (p n))
      atTop (𝓝 (q j))):
∃P:Ξ →₂[μ] ℝ,Tendsto p atTop (𝓝 P) ∧
∀j,q j = Lp.compMeasurePreserving (f j) (hf j) P:= by
  have hiso (j:J):Isometry (Lp.compMeasurePreserving (f j) (hf j):
      (Ξ →₂[μ] ℝ) → (Ω →₂[ν] ℝ)):= Lp.isometry_compMeasurePreserving (hf j)
  have hc:CauchySeq p:= by
    have hd:= (h j₀).cauchySeq
    rw [Metric.cauchySeq_iff] at hd ⊢
    intro ε hε
    obtain ⟨N,hN⟩:= hd ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [← (hiso j₀).dist_eq (p m) (p n)]
    exact hN m hm n hn
  obtain ⟨P,hP⟩:= cauchySeq_tendsto_of_complete hc
  exact ⟨P,hP,fun j => tendsto_nhds_unique (h j)
    ((hiso j).continuous.continuousAt.tendsto.comp hP)⟩
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory
open scoped Topology
namespace Green17.SymmetricChaos
variable {Ω Ξ J:Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (ν:Measure Ω) (μ:Measure Ξ)
variable (j₀:J) (read:J → Ω → Ξ)
variable (hread:∀j,MeasurePreserving (read j) ν μ)
include j₀
lemma zKx
    (f:ℕ → Ξ → ℝ) (hf:∀n,Measurable (f n))
    (v:J → ℕ → (Ω →₂[ν] ℝ)) (z:J → Ω →₂[ν] ℝ)
    (hv:∀j n,(v j n:Ω → ℝ) =ᵐ[ν] f n ∘ read j)
    (hz:∀j,Tendsto (v j) atTop (𝓝 (z j))):
∃p:Ξ →₂[μ] ℝ,∀j,
      z j = Lp.compMeasurePreserving (read j) (hread j) p:= by
  have hL (n:ℕ):MemLp (f n) 2 μ:= by
    rw [← (hread j₀).map_eq]
    exact (memLp_map_measure_iff (hf n).aestronglyMeasurable (hread j₀).aemeasurable).2
      ((memLp_congr_ae (hv j₀ n)).mp (Lp.memLp _))
  let p n:= (hL n).toLp (f n)
  have hp (j:J) (n:ℕ):
      Lp.compMeasurePreserving (read j) (hread j) (p n) = v j n:= by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving (p n) (hread j)).trans
      (((hread j).quasiMeasurePreserving.ae_eq_comp (hL n).coeFn_toLp).trans (hv j n).symm)
  obtain ⟨P,_,hP⟩:= zKw j₀ read hread p z (fun j => by
    simp_rw [hp]
    exact hz j)
  exact ⟨P,hP⟩
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
include hU
lemma zKy {d e:ℕ} (j:Fin 3)
    (a:zFA (fun i => S i × Fin 2) d) (b:zFA (fun i => S i × Fin 2) e):
    zIp _ U (zIv S j a) (zIv S j b) =
      zIp _ U a b:= by
  by_cases h:e=d
  · subst e
    rw [zJM,zJM,
      zIw S U hU]
    simp [zIs,zIr]
  · simp only [zIp,dif_neg h]
variable {K:Type} [Encodable K] (D:K → ℕ)
  (A:∀k,zFA (fun i => S i × Fin 2) (D k))
lemma zKz (k l:K) (j:Fin 3):
    zEe (fun i => S i × zAX) U
      (zJG D) (zJH S D A)
      (zJI k j) (zJI l j) =
      zIp _ U (A k) (A l):= by
  rw [zJL S U D A,zKy S U hU]
lemma zK0
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zJJ S U D A ν)
    (f:ℕ → K) (j l:Fin 3):
    ν.map (zKZ (fun n => zJI (f n) j)).aemeasurable =
      ν.map (zKZ (fun n => zJI (f n) l)).aemeasurable:= by
  let β (i:ℕ):= S i × zAX
  let E:= zJG D
  let B:= zJH S D A
  let C:= zEe β U E B
  apply zKc ν C (zI1 β U E B ν hν)
  intro a b
  exact (zKz S U hU D A (f a) (f b) j).trans
    (zKz S U hU D A (f a) (f b) l).symm
end Green17.PhaseHaar
end
section
open Filter MeasureTheory Matrix
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
abbrev zK1:= zKC (fun _ => ℕ)
def zK2 (n:ℕ):zK1:=
  (Function.partialInv (Encodable.encode:zK1 → ℕ) n).getD (.inl (0,0))
lemma zK3 (k:zK1):zK2 (Encodable.encode k) = k:= by
  rw [zK2,Function.partialInv_left Encodable.encode_injective]
  rfl
def zK4 (j:Fin 3):(ℕ → ℝ) → ℕ → ℝ:=
  zKY (fun n => zJI (zK2 n) j)
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (F:∀m,ℕ → zG9 U (zKI N m))
include hU in
lemma zK5
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zJJ ((fun i => Fin (N i))) U ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))) ν) (j:Fin 3):
    MeasurePreserving (zK4 j) (ν:Measure (ℕ → ℝ))
      ((ν:Measure (ℕ → ℝ)).map (zK4 0)):= by
  refine ⟨zKZ _,?_⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (zK0 ((fun i => Fin (N i))) U hU ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))) ν hν zK2 j 0)
include hU in
set_option maxHeartbeats 1000000 in
lemma zK6
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zJJ ((fun i => Fin (N i))) U ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))) ν)
    (m r:ℕ)
    (v:Fin 3 → ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
    (z:Fin 3 → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
    (hv:∀j a,(v j a:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
      (zKU N U F m (Nat.pair r a) j).eval (zKK N) U ((zJG ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))))) ((zJH ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))))))
    (hz:∀j,Tendsto (v j) atTop (𝓝 (z j))):
∃p:(ℕ → ℝ) →₂[((ν:Measure (ℕ → ℝ)).map (zK4 0))] ℝ,
∀j,z j = Lp.compMeasurePreserving (zK4 j)
        (zK5 N hN U hU F ν hν j) p:= by
  let form (a:ℕ):= F m (Nat.pair r a)
  let key (a:ℕ) (k:(form a).J):zK1:=
    .inr ⟨m,(zIk U (zKJ N)
      (fun u => zKP N U m (F m u)) (Nat.pair r a)).idx k⟩
  let gram (a:ℕ) (f g:(form a).J):=
    zIp _ U (((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))) (key a f)) (((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))) (key a g))
  let φ (a:ℕ) (y:ℕ → ℝ):= zEP (gram a)
    (fun k => y (Encodable.encode (key a k))) (form a).terms
  have hφ (a:ℕ):Measurable (φ a):=
    (zGV _ _ (fun _ => continuous_apply _) _).measurable
  apply zKx _ _ 0 zK4
    (zK5 N hN U hU F ν hν) φ hφ v z ?_ hz
  intro j a
  apply (hv j a).trans
  apply Eventually.of_forall
  intro x
  let idx (k:(form a).J):= zJI (key a k) j
  have hc:zEe (zKK N) U (((zJG ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))))) ∘ idx) (fun k => ((zJH ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))))) (idx k)) = gram a:= by
    funext f g
    exact zKz ((fun i => Fin (N i))) U hU ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))) (key a f) (key a g) j
  change zEP (zEe (zKK N) U (((zJG ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))))) ∘ idx) (fun k => ((zJH ((fun i => Fin (N i))) ((zKD (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))))) ((zKE N hN (fun _:ℕ => ℕ) (fun m => zIi U (zKJ N) (fun a => zKP N U m (F m a))) (fun m => zIj U (zKJ N) (fun a => zKP N U m (F m a))))))) (idx k)))
    (fun k => x (idx k)) (form a).terms = _
  rw [hc]
  unfold φ zK4 zKY
  simp only [Function.comp_apply,zK3,idx]
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
namespace Green17.SymmetricChaos
variable {J K:Type} [Encodable J] [Encodable K]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)] (U:Ultrafilter ℕ)
variable (D:J → ℕ) (E:K → ℕ)
variable (A:∀j,zFA S (D j)) (B:∀k,zFA S (E k))
def zK7 (f:J → K) (z:K) (n:ℕ):ℕ:=
  Encodable.encode ((Function.partialInv (Encodable.encode:J → ℕ) n).elim z f)
lemma zK8 (f:J → K) (z:K) (j:J):
    zK7 f z (Encodable.encode j) = Encodable.encode (f j):= by
  unfold zK7
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl
lemma zK9 (f:J → K) (z:K)
    (hd:∀j,E (f j) = D j)
    (hb:∀j,zEa S (hd j) (B (f j)) = A j)
    (hz:E z = 1) (hBz:zEa S hz (B z) = 0)
    (ν:ProbabilityMeasure (ℕ → ℝ))
    (hν:zG4 S U (zI3 E) (zI5 S E B) ν):
    zG4 S U (zI3 D) (zI5 S D A)
      (ν.map (zKZ (zK7 f z)).aemeasurable):= by
  let q:= zK7 f z
  let label (p:Option J):K:= p.elim z f
  have hd' (p:Option J):E (label p) = p.elim 1 D:= by
    cases p with
    | none => exact hz
    | some j => exact hd j
  have hb' (p:Option J):
      zEa S (hd' p) (B (label p)) = zI4 S D A p:= by
    cases p with
    | none => exact hBz
    | some j => exact hb j
  have d' (n:ℕ):zI3 E (q n) = zI3 D n:=
    (zI6 E (label _)).trans (hd' _)
  have ht (n:ℕ):zEa S (d' n) (zI5 S E B (q n)) =
      zI5 S D A n:= by
    let p:= Function.partialInv (Encodable.encode:J → ℕ) n
    let l:= label p
    let α:= zI6 E l
    let β:= hd' p
    have hs {d e w:ℕ} (h:d = e) (h':e = w) (u:zFA S d):
        zEa S (h.trans h') u =
        zEa S h' (zEa S h u):= by subst e w; rfl
    change zEa S (α.trans β) (zI5 S E B (Encodable.encode l)) =
      zI4 S D A p
    rw [hs α β]
    rw [show zEa S α (zI5 S E B (Encodable.encode l)) = B l from
      zI7 S E B l]
    exact hb' p
  apply zKd S U _ _ _ _ q ν hν
  exact zKe S U _ _ _ _ q d' ht
end Green17.SymmetricChaos
end
section
open Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
lemma zLA (M:Matrix B A ℝ) (a:A) (u:Fin 1 → B):
    (zHL M (zJv a)).val.ofLp u = M (u 0) a:= by
  change (zDM M 1 *ᵥ (Pi.single (fun _:Fin 1 => a) (1:ℝ))) u = _
  simp [Matrix.mulVec,dotProduct_single,zDM]
lemma zLB
    {S:Type} [Fintype S] [DecidableEq S] (M:Matrix B A ℝ) (s:S) (k:A):
    zHL (zDp (S:= S) M) (zJv (s,k)) =
      ∑ b:B,M b k • zJv (s,b):= by
  classical
  apply Subtype.ext
  ext u
  simp only [Submodule.coe_sum,Submodule.coe_smul]
  change (zHL (zDp (S:= S) M) (zJv (s,k))).val.ofLp u =
    EuclideanSpace.proj u (∑ b:B,M b k • (zJv (s,b)).val)
  rw [zLA,zDp]
  simp only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.coe_proj,zJv,PiLp.single_apply]
  have hh (b:B):u = (fun _ => (s,b)) ↔ u 0 = (s,b):= by
    refine ⟨fun h => congrFun h 0,fun h => ?_⟩
    funext i
    rwa [show i = 0 from Subsingleton.elim _ _]
  simp_rw [hh]
  by_cases h:(u 0).1 = s
  · rw [if_pos h,Finset.sum_eq_single (u 0).2]
    · have he:u 0 = (s,(u 0).2):= Prod.ext h rfl
      rw [if_pos he,mul_one]
    · intro b _ hb
      have hn:u 0 ≠ (s,b):= fun he => hb (congrArg Prod.snd he).symm
      simp [hn]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hn:u 0 ≠ (s,b):= fun he => h (congrArg Prod.fst he)
    simp [hn]
open Green17.zAA
lemma zLC
    (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
    (U:Ultrafilter ℕ) (s:∀i,S i) (k:Fin 2):
    zIU S U 1 (zFB _ U 1 (zJz S s k)) =
      ∑ b:Fin 2,zDj b k • zFB _ U 1 (zJz S s b):= by
  unfold zIU
  rw [zC3]
  change zC7 (zIQ S 1) U _ =
    ∑ b:Fin 2,zDj b k •
      zC7 (zIQ S 1) U (zJz S s b)
  simp_rw [← map_smul]
  rw [← map_sum]
  congr 1
  apply Subtype.ext
  funext i
  change zHL (zIH (S i)) (zJv (s i,k)) = _
  rw [zIH,zLB]
  simp only [Fin.sum_univ_two]
  rfl
end Green17.PhaseHaar
end
section
open Filter
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) {J:Type} (s:J →∀i,S i)
def zLD:Submodule ℝ (zDI (fun i => S i × Fin 2) U 1):=
  Submodule.span ℝ (Set.range fun p:J × Fin 2 =>
    zFB _ U 1 (zJz S (s p.1) p.2))
lemma zLE {j:J} {b:Fin 2}:
    zFB _ U 1 (zJz S (s j) b) ∈ zLD S U s:=
  Submodule.subset_span ⟨(j,b),rfl⟩
lemma zLF {x:(zDI (fun i => S i × Fin 2) U 1)} (hx:x ∈ zLD S U s):
    (zIU S U 1) x ∈ zLD S U s:= by
  refine Submodule.span_induction (p:= fun y _ => (zIU S U 1) y ∈ zLD S U s)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨j,b⟩,rfl⟩
    rw [zLC]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (zLE S U s)
  · simp
  · intro y z _ _ hy hz
    simpa only [map_add] using Submodule.add_mem _ hy hz
  · intro c y _ hy
    simpa only [map_smul] using Submodule.smul_mem (zLD S U s) c hy
lemma zLG (k:ℕ) {x:(zDI (fun i => S i × Fin 2) U 1)} (hx:x ∈ zLD S U s):
    ((zIU S U 1) ^ k) x ∈ zLD S U s:= by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact zLF S U s ih
lemma zLH (hU:(U:Filter ℕ) ≤ atTop)
    {x:(zDI (fun i => S i × Fin 2) U 1)} (hx:x ∈ (zLD S U s)ᗮ):
    (zIU S U 1) x ∈ (zLD S U s)ᗮ:= by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left,zIW S U hU]
  exact hx _ (zLG S U s 5 hy)
end Green17.PhaseHaar
end
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) {J:Type} (s:J →∀i,S i)
set_option synthInstance.maxHeartbeats 120000 in
def zLI:(zDI (fun i => S i × Fin 2) U 1) →L[ℝ] (zDI (fun i => S i × Fin 2) U 1):=
  ContinuousLinearMap.id ℝ _ - (zLD S U s).topologicalClosure.starProjection
set_option synthInstance.maxHeartbeats 120000 in
lemma zLJ (z:(zDI (fun i => S i × Fin 2) U 1)):
    zLI S U s z + (zLD S U s).topologicalClosure.starProjection z = z:=
  sub_add_cancel z ((zLD S U s).topologicalClosure.starProjection z)
set_option synthInstance.maxHeartbeats 120000 in
lemma zLK
    (hU:(U:Filter ℕ) ≤ atTop) (z:(zDI (fun i => S i × Fin 2) U 1)) (k:ℕ):
    ((zIU S U 1) ^ k) (zLI S U s z) ∈ (zLD S U s)ᗮ:= by
  induction k with
  | zero =>
    rw [pow_zero,ContinuousLinearMap.one_apply,← Submodule.orthogonal_closure (zLD S U s)]
    exact Submodule.sub_starProjection_mem_orthogonal (K:= (zLD S U s).topologicalClosure) z
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact zLH S U s hU ih
lemma zLL (hU:(U:Filter ℕ) ≤ atTop) (z:(zDI (fun i => S i × Fin 2) U 1)) (k:ℕ)
    (j:J) (b:Fin 2):
    ⟪zFB _ U 1 (zJz S (s j) b),
      ((zIU S U 1) ^ k) (zLI S U s z)⟫_ℝ = 0:=
  (Submodule.mem_orthogonal _ _).mp (zLK S U s hU z k)
    _ (zLE S U s)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable {J:Type} (s:J →∀i,S i)
def zLM {d:ℕ}
    (a:zFA (fun i => S i × Fin 2) d):zFA (fun i => S i × Fin 2) d:= by
  by_cases h:d = 1
  · subst d
    exact Classical.choose (zDA _ U hU
      (zLI S U s (zFB _ U 1 a)))
  · exact a
lemma zLN
    (a:zFA (fun i => S i × Fin 2) 1):
    zFB _ U 1 (zLM S U hU s a) =
      zLI S U s (zFB _ U 1 a):= by
  unfold zLM
  simp only [dite_true]
  exact Classical.choose_spec (zDA _ U hU
    (zLI S U s (zFB _ U 1 a)))
lemma zLO {d:ℕ} (hd:d ≠ 1)
    (a:zFA (fun i => S i × Fin 2) d):
    zLM S U hU s a = a:= by
  simp [zLM,hd]
lemma zLP {d:ℕ}
    (a:zFA (fun i => S i × Fin 2) d)
    (ha:zFB _ U d a ∈ zJC S U d):
    zFB _ U d (zLM S U hU s a) ∈ zJC S U d:= by
  by_cases hd:d = 1
  · subst d
    exact zEz _ U _
  · simpa only [zLO S U hU s hd] using ha
lemma zLQ {d:ℕ}
    (a:zFA (fun i => S i × Fin 2) d) (p:J) (b:Fin 2) (j l:Fin 3):
    zIp _ U (zIv S j (zJz S (s p) b))
      (zIv S l (zLM S U hU s a)) = 0:= by
  by_cases hd:d = 1
  · subst d
    rw [zJM,zIw S U hU,
      zLN,zLL S U s hU,mul_zero,mul_zero]
  · unfold zIp
    rw [dif_neg hd]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {J K:Type} [Encodable J] [Encodable K]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (s:J →∀i,S i) (D:K → ℕ)
variable (A:∀k,zFA (fun i => S i × Fin 2) (D k))
abbrev zLR (J K:Type):= (J × Fin 2) ⊕ (K ⊕ K)
def zLS:zLR J K → ℕ
  | .inl _ => 1
  | .inr (.inl k) => D k
  | .inr (.inr k) => D k
def zLT:
∀k,zFA (fun i => S i × Fin 2) (zLS (J:= J) D k)
  | .inl ⟨j,b⟩ => zJz S (s j) b
  | .inr (.inl k) => A k
  | .inr (.inr k) => zLM S U hU s (A k)
def zLU (x:ℕ → ℝ) (j:(J × Fin 2) × Fin 3):ℝ:=
  x (zJI (Sum.inl j.1:zLR J K) j.2)
def zLV (x:ℕ → ℝ) (k:K × Fin 3):ℝ:=
  x (zJI (Sum.inr (Sum.inr k.1):zLR J K) k.2)
set_option maxHeartbeats 250000 in
include hwk in
lemma zLW
    (hD:∀k,0 < D k)
    (hA:∀k,zFB _ U _ (A k) ∈ zJC S U (D k)):
∃ν:ProbabilityMeasure (ℕ → ℝ),
      zJJ S U (zLS (J:= J) D)
        (zLT S U hU s D A) ν ∧
      IndepFun (zLU (J:= J) (K:= K))
        (zLV (J:= J) (K:= K)) (ν:Measure (ℕ → ℝ)):= by
  let D':= zLS (J:= J) D
  let A':= zLT S U hU s D A
  have hD' (k:zLR J K):0 < D' k:= by
    rcases k with ⟨_,_⟩ | (k | k)
    · exact Nat.one_pos
    · exact hD k
    · exact hD k
  have hA' (k:zLR J K):zFB _ U _ (A' k) ∈ zJC S U (D' k):= by
    rcases k with ⟨j,b⟩ | (k | k)
    · exact zJ0 _ U (s j) b
    · exact hA k
    · exact zLP S U hU s _ (hA k)
  obtain ⟨ν,_,hν⟩:= zJK S U D' A' hD' hA'
  change∃ν:ProbabilityMeasure (ℕ → ℝ),zJJ S U D' A' ν ∧ _
  refine ⟨ν,hν,?_⟩
  let β (i:ℕ):= S i × zAX
  let E:ℕ → ℕ:= zJG D'
  let B:∀k,zFA β (E k):= zJH S D' A'
  let C:ℕ → ℕ → ℝ:= zEe β U E B
  have hps (g:Bool → ℕ):(Matrix.of (fun a b => C (g a) (g b))).PosSemidef:=
    zFx β U (E ∘ g) (fun k => B (g k))
  let pf (j:(J × Fin 2) × Fin 3):=
    zJI (Sum.inl j.1:zLR J K) j.2
  let tf (k:K × Fin 3):=
    zJI (Sum.inr (Sum.inr k.1):zLR J K) k.2
  refine zJD ν C
    (zI1 β U E B ν hν) hps pf tf ?_
  rintro ⟨⟨p,b⟩,j⟩ ⟨k,l⟩
  change C (zJI (Sum.inl (p,b):zLR J K) j)
    (zJI (Sum.inr (Sum.inr k):zLR J K) l) = 0
  exact (zJL S U D' A'
    (Sum.inl (p,b)) (Sum.inr (Sum.inr k)) j l).trans
    (zLQ S U hU s (A k) p b j l)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
abbrev zLX:= (ℕ × ℕ) ⊕ Unit
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (d:ℕ → ℕ → ℕ) (A:∀m k,zFA (zKJ N) (d m k))
def zLY (d:ℕ → ℕ → ℕ):zLX → ℕ
  | .inl (m,k) => d m k
  | .inr _ => 1
def zLZ:
∀k,zFA (zKJ N) (zLY d k)
  | .inl (m,k) => A m k
  | .inr _ => 0
def zLa:
    zKC (fun _ => ℕ) → zLR ℕ zLX
  | .inl p => .inl p
  | .inr ⟨m,k⟩ => .inr (.inl (.inl (m,k)))
def zLb (p:zKC (fun _ => ℕ) × Fin 3):
    zLR ℕ zLX × Fin 3:= (zLa p.1,p.2)
def zLc:zLR ℕ zLX × Fin 3:=
  (.inr (.inl (.inr ())),0)
def zLd:ℕ → ℕ:=
  zK7 zLb zLc
lemma zLe (p:zKC (fun _ => ℕ)) (j:Fin 3):
    zLd (zJI p j) = zJI (zLa p) j:=
  zK8 _ _ (p,j)
set_option maxHeartbeats 500000 in
lemma zLf
    (ν:ProbabilityMeasure (ℕ → ℝ))
    (hν:zJJ (fun i => Fin (N i)) U
      (zLS (J:= ℕ) (zLY d))
      (zLT (fun i => Fin (N i)) U hU (zKB N hN)
        (zLY d) (zLZ N d A)) ν):
    zKF N hN U (fun _ => ℕ) d A
      (ν.map (zKZ zLd).aemeasurable):= by
  let S:= fun i => Fin (N i)
  let D:= zKD (fun _ => ℕ) d
  let B:= zKE N hN (fun _ => ℕ) d A
  let D':= zLS (J:= ℕ) (zLY d)
  let B':= zLT S U hU (zKB N hN)
    (zLY d) (zLZ N d A)
  let DE:(zKC (fun _ => ℕ) × Fin 3) → ℕ:= D ∘ Prod.fst
  let EE:(zLR ℕ zLX × Fin 3) → ℕ:= D' ∘ Prod.fst
  let b:= zJF S D B
  let b':= zJF S D' B'
  have hd (p):EE (zLb p) = DE p:= by
    rcases p with ⟨(p | ⟨m,k⟩),j⟩ <;> rfl
  have hb (p):zEa (zKK N) (hd p)
      (b' (zLb p)) = b p:= by
    rcases p with ⟨(p | ⟨m,k⟩),j⟩ <;> rfl
  have hz:EE zLc = 1:= rfl
  have hBz:zEa (zKK N) hz (b' zLc) = 0:= by
    change zIv S 0 (0:zFA (zKJ N) 1) = 0
    apply Subtype.ext
    funext i
    change zHL (zDv (S i) 0) 0 = 0
    exact map_zero (zIB (zDv (S i) 0) 1)
  exact zK9 (zKK N) U DE EE b b'
    zLb zLc hd hb hz hBz ν hν
set_option maxHeartbeats 600000 in
include hwk in
lemma zLg
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zKF N hN U (fun _ => ℕ) d A ν)
    (hD:∀m k,0 < d m k)
    (hA:∀m k,zFB _ U _ (A m k) ∈ zJC (fun i => Fin (N i)) U (d m k)):
∃ξ:ProbabilityMeasure (ℕ → ℝ),
      zJJ (fun i => Fin (N i)) U
        (zLS (J:= ℕ) (zLY d))
        (zLT (fun i => Fin (N i)) U hU (zKB N hN)
          (zLY d) (zLZ N d A)) ξ ∧
      IndepFun (zLU (J:= ℕ) (K:= zLX))
        (zLV (J:= ℕ) (K:= zLX)) (ξ:Measure (ℕ → ℝ)) ∧
      ξ.map (zKZ zLd).aemeasurable = ν:= by
  let S:= fun i => Fin (N i)
  let D:= zLY d
  let B:= zLZ N d A
  have hd (k:zLX):0 < D k:= by
    rcases k with ⟨m,k⟩ | ⟨⟩
    · exact hD m k
    · exact Nat.one_pos
  have hb (k:zLX):zFB _ U _ (B k) ∈ zJC S U (D k):= by
    rcases k with ⟨m,k⟩ | ⟨⟩
    · exact hA m k
    · exact zEz _ U _
  obtain ⟨ξ,hξ,hI⟩:= zLW S U hU (zKB N hN) D B hd hb
  refine ⟨ξ,hξ,hI,?_⟩
  let D₀:= zKD (fun _ => ℕ) d
  let B₀:= zKE N hN (fun _ => ℕ) d A
  let E:ℕ → ℕ:= zJG D₀
  let F:∀k,zFA (zKK N) (E k):= zJH S D₀ B₀
  exact zKb _ _ _
    (zI1 _ U E F _ (zLf N hN U hU d A ξ hξ))
    (zI1 _ U E F _ hν)
end Green17.PhaseHaar
end
section
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
variable {J E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
lemma zLh (x:J → E) (y:J → F)
    (h:∀i j,⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) (s:Finset J) (b:J → ℝ):
    ‖∑ j ∈ s,b j • x j‖ = ‖∑ j ∈ s,b j • y j‖:= by
  have he:
      ⟪∑ j ∈ s,b j • x j,∑ j ∈ s,b j • x j⟫_ℝ =
        ⟪∑ j ∈ s,b j • y j,∑ j ∈ s,b j • y j⟫_ℝ:= by
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (∑ j ∈ s,b j • x j),norm_nonneg (∑ j ∈ s,b j • y j)]
end Green17.SymmetricChaos
end
section
open Filter
open scoped Topology BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
variable {J E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
private theorem zLi [DecidableEq J] {G:Type} [AddCommGroup G] [Module ℝ G]
    (s:Finset J) (b:J → ℝ) (v:Unit ⊕ J → G):
    (∑ j ∈ insert (Sum.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _:Unit => (-1:ℝ)) b) j • v j) =
      (∑ j ∈ s,b j • v (.inr j)) - v (.inl ()):= by
  have hn:(Sum.inl ():Unit ⊕ J) ∉ s.map ⟨Sum.inr,Sum.inr_injective⟩:= by
    simp
  rw [Finset.sum_insert hn,Finset.sum_map]
  simp only [Sum.elim_inl,neg_smul,one_smul,Function.Embedding.coeFn_mk,Sum.elim_inr]
  abel
lemma zLj (x:Unit ⊕ J → E) (y:Unit ⊕ J → F)
    (h:∀i j,⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) (b:J → ℝ)
    (hx:HasSum (fun j => b j • x (.inr j)) (x (.inl ()))):
    HasSum (fun j => b j • y (.inr j)) (y (.inl ())):= by
  classical
  let e:J ↪ Unit ⊕ J:= ⟨Sum.inr,Sum.inr_injective⟩
  let β:Unit ⊕ J → ℝ:= Sum.elim (fun _ => -1) b
  have hn (s:Finset J):
      ‖(∑ j ∈ s,b j • y (.inr j)) - y (.inl ())‖ =
      ‖(∑ j ∈ s,b j • x (.inr j)) - x (.inl ())‖:= by
    have H:= zLh x y h (insert (.inl ()) (s.map e)) β
    change ‖∑ j ∈ insert (.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _:Unit => (-1:ℝ)) b) j • x j‖ =
      ‖∑ j ∈ insert (.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _:Unit => (-1:ℝ)) b) j • y j‖ at H
    rw [zLi s b x,zLi s b y] at H
    exact H.symm
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hx ε hε] with s hs
  rwa [dist_eq_norm,hn,← dist_eq_norm]
end Green17.SymmetricChaos
end
section
open scoped InnerProductSpace
namespace Green17.SymmetricChaos
variable {J E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
lemma zLk (x:Bool ⊕ J → E) (y:Bool ⊕ J → F)
    (h:∀a b,⟪x a,x b⟫_ℝ = ⟪y a,y b⟫_ℝ) (b:J → ℝ)
    (hx:HasSum (fun j => b j • x (.inr j)) (x (.inl true) - x (.inl false))):
    HasSum (fun j => b j • y (.inr j)) (y (.inl true) - y (.inl false)):= by
  let p:Unit ⊕ J → E:= Sum.elim (fun _ => x (.inl true) - x (.inl false)) (fun j => x (.inr j))
  let q:Unit ⊕ J → F:= Sum.elim (fun _ => y (.inl true) - y (.inl false)) (fun j => y (.inr j))
  have hq (a b:Unit ⊕ J):⟪p a,p b⟫_ℝ = ⟪q a,q b⟫_ℝ:= by
    cases a <;> cases b <;> simp only [p,q,Sum.elim_inl,Sum.elim_inr,inner_sub_left,inner_sub_right,h]
  exact zLj p q hq b hx
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos
variable (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ) (hν:zIx ν K)
lemma zLl (Q:Set ℕ) (n:ℕ) (hn:n ∈ Q):
    zKh ν K hν n ∈ Set.range (zIf Q (ν:Measure (ℕ → ℝ))):= by
  let u (x:Q → ℝ):= x ⟨n,hn⟩
  have hm:Measurable u:= measurable_pi_apply _
  let q:= zId Q
  have hq:Measurable q:= (zIe Q).measurable
  have hu:MemLp u 2 ((ν:Measure (ℕ → ℝ)).map q):=
    (memLp_map_measure_iff hm.aestronglyMeasurable hq.aemeasurable).2
      (zKf ν K hν n)
  refine ⟨hu.toLp u,Lp.ext ?_⟩
  let mp:MeasurePreserving q (ν:Measure (ℕ → ℝ)) ((ν:Measure (ℕ → ℝ)).map q):= ⟨hq,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (hu.toLp u) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp).trans
      (zKi ν K hν n).symm)
lemma zLm (Q:Set ℕ) (μ:Measure (ℕ → ℝ)):
    IsClosed (Set.range (zIf Q μ)):=
  (zIf Q μ).isometry.isClosedEmbedding.isClosed_range
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped Topology BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
variable (ν:ProbabilityMeasure (ℕ → ℝ)) (K:ℕ → ℕ → ℝ) (hν:zIx ν K)
variable (Q:Set ℕ)
lemma zLn {I:Type}
    (k:I → ℕ) (a:I → ℝ) (z:(((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)))
    (hQ:∀j,a j ≠ 0 → k j ∈ Q)
    (hs:HasSum (fun j => a j • zKh ν K hν (k j)) z):
    z ∈ Set.range (zIf Q (ν:Measure (ℕ → ℝ))):= by
  apply (zLm Q (ν:Measure (ℕ → ℝ))).mem_of_tendsto hs
  apply Eventually.of_forall
  intro s
  change (∑ j ∈ s,a j • zKh ν K hν (k j)) ∈ ((LinearMap.range (LinearIsometry.toLinearMap (zIf Q (ν:Measure (ℕ → ℝ))))))
  apply Submodule.sum_mem
  intro j hj
  by_cases h:a j = 0
  · rw [h,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (zLl ν K hν Q (k j) (hQ j h))
lemma zLo {I:Type} (r n:ℕ)
    (k:I → ℕ) (a:I → ℝ) (hr:r ∈ Q)
    (hQ:∀j,a j ≠ 0 → k j ∈ Q)
    (hs:HasSum (fun j => a j • zKh ν K hν (k j))
      (zKh ν K hν n - zKh ν K hν r)):
    zKh ν K hν n ∈ Set.range (zIf Q (ν:Measure (ℕ → ℝ))):= by
  have hA:= zLn ν K hν Q k a _ hQ hs
  have hB:= zLl ν K hν Q r hr
  change _ ∈ ((LinearMap.range (LinearIsometry.toLinearMap (zIf Q (ν:Measure (ℕ → ℝ)))))) at hA hB ⊢
  simpa only [sub_add_cancel] using Submodule.add_mem _ hA hB
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {L:Type} [Encodable L]
variable (S:ℕ → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (D:L → ℕ) (A:∀k,zFA (fun i => S i × Fin 2) (D k))
variable (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zJJ S U D A ν)
def zLp (j:Fin 3) (k:L):
    (ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ:=
  let E:ℕ → ℕ:= zJG D
  let B:∀k,zFA (fun i => S i × zAX) (E k):=
    zJH S D A
  zKh ν _ (zI1 _ U E B ν hν) (zJI k j)
lemma zLq (j:Fin 3) (k:L):
    (zLp S U D A ν hν j k:(ℕ → ℝ) → ℝ)
      =ᵐ[(ν:Measure (ℕ → ℝ))] fun x => x (zJI k j):=
  by
    let E:ℕ → ℕ:= zJG D
    let B:∀k,zFA (fun i => S i × zAX) (E k):=
      zJH S D A
    exact zKi ν _ (zI1 _ U E B ν hν) (zJI k j)
include hU in
lemma zLr (j:Fin 3) (a b:L):
    ⟪zLp S U D A ν hν j a,zLp S U D A ν hν j b⟫_ℝ =
      zIp _ U (A a) (A b):= by
  let E:ℕ → ℕ:= zJG D
  let B:∀k,zFA (fun i => S i × zAX) (E k):=
    zJH S D A
  let C:ℕ → ℕ → ℝ:= zEe (fun i => S i × zAX) U E B
  have hps (g:Bool → ℕ):(Matrix.of (fun a b => C (g a) (g b))).PosSemidef:=
    zFx _ U (E ∘ g) (fun k => B (g k))
  exact (zKj ν C (zI1 _ U E B ν hν) hps
    (zJI a j) (zJI b j)).trans
    (zKz S U hU D A a b j)
include hU in
lemma zLs (j:Fin 3) (a b:L)
    (ha:D a = 1) (hb:D b = 1):
    ⟪zLp S U D A ν hν j a,zLp S U D A ν hν j b⟫_ℝ =
      ⟪zFB _ U 1 (zEa _ ha (A a)),
        zFB _ U 1 (zEa _ hb (A b))⟫_ℝ:= by
  rw [zLr S U hU]
  rw [← zIq _ U (A a) (A b) ha hb,zJM]
  simp
include hU in
lemma zLt (j:Fin 3) (a b:L)
    (h:D a = D b) (hab:zEa _ h (A a) = A b):
    zLp S U D A ν hν j a = zLp S U D A ν hν j b:= by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:= ℝ)).mp
  simp only [inner_sub_left,inner_sub_right,zLr S U hU]
  have h1:= zIq _ U (A a) (A a) h h
  have h2:= zIq _ U (A a) (A b) h rfl
  have h3:= zIq _ U (A b) (A a) rfl h
  rw [hab] at h1
  rw [hab] at h2 h3
  change zIp _ U (A b) (A b) = zIp _ U (A a) (A b) at h2
  change zIp _ U (A b) (A b) = zIp _ U (A b) (A a) at h3
  rw [← h1,← h2,← h3]
  ring
end Green17.PhaseHaar
end
section
open Filter WithLp
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
def zLu (p:ℕ × Fin 2):
    zDI (fun i => Fin (N i) × Fin 2) U 1:=
  zFB _ U 1 (zJz (fun i => Fin (N i))
    (zKB N hN p.1) p.2)
lemma zLv (hGrow:Tendsto N (U:Filter ℕ) atTop):
    Orthonormal ℝ (zLu N hN U):= by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  let fp:= zJz (fun i => Fin (N i)) (zKB N hN p.1) p.2
  let fq:= zJz (fun i => Fin (N i)) (zKB N hN q.1) q.2
  have hl:= zCv _ U fp fq
  have he:(fun i => inner ℝ (fp.val i) (fq.val i)) =ᶠ[(U:Filter ℕ)]
      fun _ => if p = q then (1:ℝ) else 0:= by
    filter_upwards [(tendsto_atTop.1 hGrow) (max p.1 q.1 + 1)] with i hi
    have hp:p.1 < N i:= (Nat.lt_succ_of_le (le_max_left _ _)).trans_le hi
    have hq:q.1 < N i:= (Nat.lt_succ_of_le (le_max_right _ _)).trans_le hi
    let a:= (zKB N hN p.1 i,p.2)
    let b:= (zKB N hN q.1 i,q.2)
    have hc:(fun _:Fin 1 => a) = (fun _ => b) ↔ p = q:= by
      constructor
      · intro H
        have H':= congrFun H 0
        apply Prod.ext
        · have H'':= congrArg (fun z:Fin (N i) × Fin 2 => z.1.val) H'
          simpa only [a,b,zKB,dif_pos hp,dif_pos hq] using H''
        · exact congrArg (fun z:Fin (N i) × Fin 2 => z.2) H'
      · intro h; subst q; rfl
    change ⟪EuclideanSpace.single (fun _:Fin 1 => a) (1:ℝ),
      EuclideanSpace.single (fun _:Fin 1 => b) (1:ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul,PiLp.single_apply,hc]
  exact tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
end Green17.PhaseHaar
end
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
variable {E I:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (v:I → E)
lemma zLw (hv:Orthonormal ℝ v) (z:E):
    HasSum (fun j => ⟪v j,z⟫_ℝ • v j) ((((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).starProjection z):= by
  let x (j:I):((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v)))):= ⟨v j,Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j,rfl⟩)⟩
  have hx:Orthonormal ℝ x:=
    (Submodule.subtypeₗᵢ ((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).orthonormal_comp_iff.1 hv
  have h0:(Submodule.span ℝ (Set.range x))ᗮ = ⊥:= by
    apply le_antisymm _ bot_le
    intro u hu
    have hu' (j:I):⟪v j,(u:E)⟫_ℝ = 0:=
      (Submodule.mem_orthogonal _ _).mp hu (x j) (Submodule.subset_span ⟨j,rfl⟩)
    have ho:(u:E) ∈ (Submodule.span ℝ (Set.range v))ᗮ:= by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j,rfl⟩:= hy; exact hu' j
      | zero => simp
      | add a b _ _ ha hb => simp [inner_add_left,ha,hb]
      | smul a b _ hb => simp [real_inner_smul_left,hb]
    have hh:(u:E) ∈ (Submodule.topologicalClosure (Submodule.span ℝ (Set.range v)))ᗮ:= (Submodule.orthogonal_closure ((Submodule.span ℝ (Set.range v)))).symm ▸ ho
    have hself:= (Submodule.mem_orthogonal _ _).mp hh (u:E) u.property
    rw [Submodule.mem_bot]
    exact Subtype.ext (inner_self_eq_zero.mp hself)
  let b:= HilbertBasis.mkOfOrthogonalEqBot hx h0
  have hb (j:I):(b j:((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))) = x j:= congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hx h0) j
  have hsum:= (b.hasSum_orthogonalProjectionOnto z).mapL (((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).subtypeL
  simpa only [hb,Submodule.subtypeL_apply,Submodule.coe_smul,Submodule.starProjection_apply,x] using hsum
lemma zLx (hv:Orthonormal ℝ v) (z:E)
    (Q:I → Prop) [DecidablePred Q] (hQ:∀j,¬Q j → ⟪v j,z⟫_ℝ = 0):
    HasSum (fun j => if Q j then ⟪v j,z⟫_ℝ • v j else 0) ((((Submodule.topologicalClosure (Submodule.span ℝ (Set.range v))))).starProjection z):= by
  classical
  have he:(fun j => if Q j then ⟪v j,z⟫_ℝ • v j else 0) = fun j => ⟪v j,z⟫_ℝ • v j:= by
    funext j
    by_cases h:Q j <;> simp [h,hQ]
  rw [he]
  exact zLw v hv z
end Green17.PhaseHaar
end
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAA
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (hU:(U:Filter ℕ) ≤ atTop) (hGrow:Tendsto N (U:Filter ℕ) atTop)
variable {m:ℕ} (a:zFA (fun i => Fin (N i) × Fin 2) 1)
include hU hGrow
lemma zLy
    (ha:∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) (a.val i))
    (p:ℕ × Fin 2) (hp:p.1 < m):
    ⟪zLu N hN U p,zFB _ U 1 a⟫_ℝ = 0:= by
  let S:= fun i => Fin (N i)
  let b:= zJz S (zKB N hN p.1) p.2
  have H:= zJ2 S U (zKB N hN p.1)
    (zJ8 N m) p.2 a 0 0 (by
      filter_upwards [ha,(tendsto_atTop.1 hGrow) m] with i hai hi
      have hpi:= hp.trans_le hi
      refine ⟨?_,hai⟩
      change ¬m ≤ (zKB N hN p.1 i).val
      rw [zKB,dif_pos hpi]
      exact Nat.not_le_of_lt hp)
  rw [zJM] at H
  change (Nat.factorial 1:ℝ) * ⟪zFB _ U 1 (zIv S 0 b),
    zFB _ U 1 (zIv S 0 a)⟫_ℝ = 0 at H
  rw [zIw S U hU] at H
  simpa only [Nat.factorial_one,Nat.cast_one,one_mul,zIs,zIr,ite_true,
    pow_zero,ContinuousLinearMap.one_apply,b,zLu] using H
set_option maxHeartbeats 900000 in
lemma zLz
    (ha:∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) (a.val i)):
    HasSum (fun p:ℕ × Fin 2 => if m ≤ p.1 then
      ⟪zLu N hN U p,zFB _ U 1 a⟫_ℝ •
        zLu N hN U p else 0)
      (zFB _ U 1 a - zLI (fun i => Fin (N i)) U
        (fun p:ℕ => zKB N hN p) (zFB _ U 1 a)):= by
  let v:= zLu N hN U
  let z:= zFB _ U 1 a
  let S:= fun i => Fin (N i)
  let s:= fun p:ℕ => zKB N hN p
  have H:= zLx v (zLv N hN U hGrow) z
    (fun p => m ≤ p.1) (fun p hp =>
      zLy N hN U hU hGrow a ha p (Nat.lt_of_not_ge hp))
  have hh:= zLJ S U s z
  have he:(zLD S U s).topologicalClosure.starProjection z =
      z - zLI S U s z:= by
    apply eq_sub_of_add_eq
    rwa [add_comm]
  have hg:(Submodule.span ℝ (Set.range v)) = zLD S U s:= rfl
  rw [hg,he] at H
  exact H
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
abbrev zL0:= zLR ℕ zLX
def zL1 (m k:ℕ):zL0:= .inr (.inl (.inl (m,k)))
def zL2 (m k:ℕ):zL0:= .inr (.inr (.inl (m,k)))
def zL3 (m:ℕ) (j:Fin 3):Set ℕ:=
  Set.range (fun k:zLX =>
    zJI (Sum.inr (Sum.inr k):zL0) j) ∪
  Set.range (fun p:{p:ℕ × Fin 2 // m ≤ p.1} =>
    zJI (Sum.inl p.val:zL0) j)
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (hU:(U:Filter ℕ) ≤ atTop)
variable (d:ℕ → ℕ → ℕ) (A:∀m k,zFA (zKJ N) (d m k))
lemma zL4 (m k:ℕ) (hd:d m k = 1):
    zEa (zKJ N) hd
      (zLM ((fun i => Fin (N i))) U hU (zKB N hN) (A m k)) =
    zLM ((fun i => Fin (N i))) U hU (zKB N hN)
      (zEa (zKJ N) hd (A m k)):= by
  generalize A m k = a
  revert hd a
  generalize d m k = e
  intro h a
  subst e
  rfl
set_option maxHeartbeats 1000000 in
lemma zL5
    (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (hν:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ν)
    (m k:ℕ) (j:Fin 3)
    (hA:∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) ((A m k).val i)):
    zLp ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ν hν j (zL1 m k) ∈
      Set.range (zIf (zL3 m j) (ν:Measure (ℕ → ℝ))):= by
  classical
  let E:ℕ → ℕ:= zJG ((zLS (J:= ℕ) (zLY d)))
  let C:∀k,zFA (zKK N) (E k):= zJH ((fun i => Fin (N i))) ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A)))
  let K:ℕ → ℕ → ℝ:= zEe _ U E C
  let hK:= zI1 _ U E C ν hν
  let old:= zL1 m k
  let new:= zL2 m k
  let X:= zLp ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ν hν j
  have hnew:zJI new j ∈ zL3 m j:= Or.inl ⟨.inl (m,k),rfl⟩
  by_cases hd:d m k = 1
  · let map:Bool ⊕ (ℕ × Fin 2) → zL0
      | .inl true => old
      | .inl false => new
      | .inr p => .inl p
    have hdeg (p:Bool ⊕ (ℕ × Fin 2)):((zLS (J:= ℕ) (zLY d))) (map p) = 1:= by
      rcases p with (b | p)
      · cases b <;> exact hd
      · exact rfl
    let v (p:Bool ⊕ (ℕ × Fin 2)):=
      zFB _ U 1 (zEa _ (hdeg p) (((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) (map p)))
    let x (p:Bool ⊕ (ℕ × Fin 2)):= X (map p)
    have hg (p q:Bool ⊕ (ℕ × Fin 2)):⟪v p,v q⟫_ℝ = ⟪x p,x q⟫_ℝ:=
      (zLs ((fun i => Fin (N i))) U hU ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ν hν j _ _ (hdeg p) (hdeg q)).symm
    let a:= zEa (zKJ N) hd (A m k)
    have ha:∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) (a.val i):= by
      have H {e:ℕ} (u:zFA (zKJ N) e) (h:e = 1):
          (∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) (u.val i)) →
∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i)
            ((zEa _ h u).val i):= by subst e; exact id
      exact H (A m k) hd hA
    let aCoeff (p:ℕ × Fin 2):= if m ≤ p.1 then
      ⟪zLu N hN U p,zFB _ U 1 a⟫_ℝ else 0
    have hv:v (.inl false) = zLI ((fun i => Fin (N i))) U (zKB N hN) (zFB _ U 1 a):= by
      change zFB _ U 1 (zEa _ hd
        (zLM ((fun i => Fin (N i))) U hU (zKB N hN) (A m k))) = _
      rw [zL4 N hN U hU d A m k hd,zLN]
    have hgs:= zLz N hN U hU hGrow a ha
    have hvs:HasSum (fun p => aCoeff p • v (.inr p)) (v (.inl true)-v (.inl false)):= by
      rw [hv]
      convert hgs using 1
      · funext p
        by_cases h:m ≤ p.1 <;> simp only [aCoeff,h,ite_true,ite_false,zero_smul] <;> rfl
      · rfl
    have H:= zLk v x hg aCoeff hvs
    exact zLo ν K hK (zL3 m j)
      (zJI new j) (zJI old j)
      (fun p => zJI (Sum.inl p:zL0) j) aCoeff hnew
      (fun p hp => Or.inr ⟨⟨p,by by_contra hh; exact hp (if_neg hh)⟩,rfl⟩) H
  · have he:X old = X new:= zLt ((fun i => Fin (N i))) U hU ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ν hν j
      old new rfl (by
        change A m k = zLM ((fun i => Fin (N i))) U hU (zKB N hN) (A m k)
        rw [zLO ((fun i => Fin (N i))) U hU _ hd])
    change X old ∈ _
    rw [he]
    exact zLl ν K hK _ _ hnew
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos
lemma zL6 (Q:Set ℕ) (μ:Measure (ℕ → ℝ))
    (v:(ℕ → ℝ) →₂[μ] ℝ) (hv:v ∈ Set.range (zIf Q μ)):
∃f:(Q → ℝ) → ℝ,Measurable f ∧
      (v:(ℕ → ℝ) → ℝ) =ᵐ[μ] f ∘ zId Q:= by
  obtain ⟨z,rfl⟩:= hv
  let mp:MeasurePreserving (zId Q) μ (μ.map (zId Q)):=
    ⟨(zIe Q).measurable,rfl⟩
  have hz:= (Lp.memLp z).aestronglyMeasurable.aemeasurable
  exact ⟨hz.mk z,hz.measurable_mk,
    (Lp.coeFn_compMeasurePreserving z mp).trans (mp.quasiMeasurePreserving.ae_eq_comp hz.ae_eq_mk)⟩
lemma zL7 (Q:Set ℕ) (μ:Measure (ℕ → ℝ))
    (v:(ℕ → ℝ) →₂[μ] ℝ) (f:(Q → ℝ) → ℝ) (hf:Measurable f)
    (hv:(v:(ℕ → ℝ) → ℝ) =ᵐ[μ] f ∘ zId Q):
    v ∈ Set.range (zIf Q μ):= by
  let mp:MeasurePreserving (zId Q) μ (μ.map (zId Q)):=
    ⟨(zIe Q).measurable,rfl⟩
  have hL:MemLp f 2 (μ.map (zId Q)):=
    (memLp_map_measure_iff hf.aestronglyMeasurable mp.aemeasurable).mpr
      ((memLp_congr_ae hv).mp (Lp.memLp v))
  refine ⟨hL.toLp f,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hL.toLp f) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp hL.coeFn_toLp).trans hv.symm)
lemma zL8
    (P Q:Set ℕ) (μ ν:Measure (ℕ → ℝ)) (r:ℕ → ℕ)
    (hr:MeasurePreserving (zKY r) ν μ)
    (v:(ℕ → ℝ) →₂[μ] ℝ) (hv:v ∈ Set.range (zIf P μ))
    (hR:∀k:P,∃f:(Q → ℝ) → ℝ,Measurable f ∧
      (fun x:ℕ → ℝ => x (r k.val)) =ᵐ[ν] f ∘ zId Q):
    (Lp.compMeasurePreservingₗᵢ ℝ (zKY r) hr) v ∈ Set.range (zIf Q ν):= by
  obtain ⟨g,hg,hvg⟩:= zL6 P μ v hv
  choose f hf hfA using hR
  let F (z:Q → ℝ) (k:P):= f k z
  have hF:Measurable F:= measurable_pi_iff.2 hf
  have hA:zId P ∘ zKY r =ᵐ[ν] F ∘ zId Q:= by
    have H:= ae_all_iff.2 hfA
    filter_upwards [H] with x hx
    exact funext hx
  apply zL7 Q ν _ (g ∘ F) (hg.comp hF)
  exact (Lp.coeFn_compMeasurePreserving v hr).trans
    ((hr.quasiMeasurePreserving.ae_eq_comp hvg).trans (hA.fun_comp g))
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (d:ℕ → ℕ → ℕ) (A:∀m k,zFA (zKJ N) (d m k))
set_option maxHeartbeats 1000000 in
lemma zL9
    (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (ξ:ProbabilityMeasure (ℕ → ℝ)) (hξ:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ)
    (ν:ProbabilityMeasure (ℕ → ℝ))
    (hR:MeasurePreserving (zKY zLd)
      (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)))
    (m:ℕ) (j:Fin 3)
    (hA:∀k,∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) ((A m k).val i))
    (Z:(ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)
    (hZ:Z ∈ Set.range (zIf (zKX m j) (ν:Measure (ℕ → ℝ)))):
    (Lp.compMeasurePreservingₗᵢ ℝ (zKY zLd) hR) Z ∈
      Set.range (zIf (zL3 m j) (ξ:Measure (ℕ → ℝ))):= by
  apply zL8 _ _ _ _ _ hR Z hZ
  rintro ⟨p,hp⟩
  obtain ⟨k,rfl⟩:= hp
  let n:= zL1 m k
  let a:= zLp ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ hξ j n
  have ha:= zL5 N hN U hU d A hGrow ξ hξ m k j (hA k)
  obtain ⟨f,hf,hAF⟩:= zL6 _ _ a ha
  refine ⟨f,hf,?_⟩
  have ha':= zLq ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ hξ j n
  change (fun x:ℕ → ℝ => x (zLd
    (zJI (Sum.inr ⟨m,k⟩:zKC (fun _ => ℕ)) j))) =ᵐ[_] _
  rw [zLe]
  exact ha'.symm.trans hAF
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
namespace Green17.zAD
universe u
abbrev zMA {m:ℕ} (F T:Type u):Fin m ⊕ Unit → Type u
  | .inl _ => F
  | .inr _ => T
instance zMB {m:ℕ} (F T:Type u) [MeasurableSpace F] [MeasurableSpace T]
:∀i:Fin m ⊕ Unit,MeasurableSpace (zMA F T i)
  | .inl _ => inferInstanceAs (MeasurableSpace F)
  | .inr _ => inferInstanceAs (MeasurableSpace T)
end Green17.zAD
end
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (K:ℕ → Type) [∀m,Encodable (K m)]
variable (D:∀m,K m → ℕ)
variable (A:∀m k,zFA (fun i => Fin (N i) × Fin 2) (D m k))
def zMC (r:ℕ) (x:ℕ → ℝ):
    EuclideanSpace ℝ (Fin 2 × Fin 3):=
  toLp 2 (fun j => x (zJI (Sum.inl (r,j.1):zKC K) j.2))
lemma zMD (r:ℕ):Measurable (zMC K r):=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
def zME:Measure (EuclideanSpace ℝ (Fin 2 × Fin 3)):=
  (stdGaussian (EuclideanSpace ℝ zAX)).map
    (Green17.zHc zKA)
lemma zMF (ν:ProbabilityMeasure (ℕ → ℝ))
    (hν:zKF N hN U K D A ν) (r:ℕ):
    (ν:Measure (ℕ → ℝ)).map (zMC K r) = zME:= by
  let f (j:Fin 2 × Fin 3):=
    zJI (Sum.inl (r,j.1):zKC K) j.2
  change ((ν:Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))):Measure (EuclideanSpace ℝ (Fin 2 × Fin 3))) = _
  rw [hν (Fin 2 × Fin 3) f,zME,zJ9]
  congr 1
  ext j l
  change zEe _ U (zJG ((zKD K D))) (zJH ((fun i => Fin (N i))) ((zKD K D)) ((zKE N hN K D A)))
    (f j) (f l) = _
  unfold f
  rw [zJL ((fun i => Fin (N i))) U _ _]
  change zIp _ U
    (zIv ((fun i => Fin (N i))) j.2 (zJz ((fun i => Fin (N i))) (zKB N hN r) j.1))
    (zIv ((fun i => Fin (N i))) l.2 (zJz ((fun i => Fin (N i))) (zKB N hN r) l.1)) = _
  rw [zJ1 ((fun i => Fin (N i))) U _ _ _ _ _ _ true (Filter.Eventually.of_forall fun _ => by simp)]
  simp [zKA,Matrix.mul_apply]
lemma zMG (ν:ProbabilityMeasure (ℕ → ℝ))
    (hν:zKF N hN U K D A ν)
    (hgrow:Tendsto N (U:Filter ℕ) atTop) (hD:∀m k,0 < D m k):
    (ν:Measure (ℕ → ℝ)).map (fun x r => zMC K r x) =
      Measure.infinitePi (fun _:ℕ => zME):= by
  have hd (r t:ℕ) (h:r ≠ t):∀ᶠ i in (U:Filter ℕ),
      Disjoint ({zKB N hN r i}:Set (Fin (N i))) {zKB N hN t i}:= by
    filter_upwards [(tendsto_atTop.1 hgrow) (max r t + 1)] with i hi
    have hr:r < N i:= (Nat.lt_succ_of_le (Nat.le_max_left _ _)).trans_le hi
    have ht:t < N i:= (Nat.lt_succ_of_le (Nat.le_max_right _ _)).trans_le hi
    refine Set.disjoint_singleton_left.mpr ?_
    intro hh
    have he:= congrArg Fin.val (Set.mem_singleton_iff.mp hh)
    exact h (by simpa only [zKB,dif_pos hr,dif_pos ht] using he)
  have hI:= zJ3 ((fun i => Fin (N i))) U ((zKD K D)) ((zKE N hN K D A)) ν hν
    (zKG K D hD) (fun (r:ℕ) (k:Fin 2) => Sum.inl (r,k))
    (fun r i => {zKB N hN r i}) hd
      (fun r k => Filter.Eventually.of_forall fun i => zJx _ k)
  let f (_:ℕ):(Fin 2 × Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2 × Fin 3):= toLp 2
  have hI':iIndepFun (zMC K) (ν:Measure (ℕ → ℝ)):=
    hI.comp f (fun _ => (PiLp.continuous_toLp 2 _).measurable)
  rw [hI'.map_fun_eq_infinitePi_map (zMD K)]
  congr 1
  exact funext (zMF N hN U K D A ν hν)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
def zMH (r:ℕ) (x:ℕ → ℝ):
    EuclideanSpace ℝ (Fin 2 × Fin 3):=
  toLp 2 (fun p => zLU (J:= ℕ) (K:= zLX) x ((r,p.1),p.2))
lemma zMI (r:ℕ):Measurable (zMH r):=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
def zMJ (j:Fin 3) (z:EuclideanSpace ℝ (Fin 2 × Fin 3)):ℝ × ℝ:=
  (z (0,j),z (1,j))
lemma zMK (j:Fin 3):
    MeasurePreserving (zMJ j) zME zJo:= by
  have hM:Measurable (zMJ j):= by unfold zMJ; fun_prop
  refine ⟨hM,?_⟩
  unfold zME
  rw [Measure.map_map hM (zHc zKA).continuous.measurable]
  exact zJu j
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (hU:(U:Filter ℕ) ≤ atTop)
variable (d:ℕ → ℕ → ℕ) (A:∀m k,zFA (zKJ N) (d m k))
set_option maxHeartbeats 800000 in
lemma zML
    (ξ:ProbabilityMeasure (ℕ → ℝ)) (hξ:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ)
    (hGrow:Tendsto N (U:Filter ℕ) atTop) (hD:∀m k,0 < d m k):
    (ξ:Measure (ℕ → ℝ)).map (fun x r => zMH r x) =
      Measure.infinitePi (fun _:ℕ => zME):= by
  let ν:= ξ.map (zKZ zLd).aemeasurable
  have hν:= zLf N hN U hU d A ξ hξ
  have h:= zMG N hN U (fun _ => ℕ) d A ν hν hGrow hD
  let r (x:ℕ → ℝ) (k:ℕ):= zMC (fun _ => ℕ) k x
  have hr:Measurable r:= measurable_pi_iff.mpr (fun k => zMD _ k)
  change ((ξ:Measure (ℕ → ℝ)).map (zKY zLd)).map r = _ at h
  rw [Measure.map_map hr (zKZ _)] at h
  convert h using 2
  funext x k
  unfold r zMC zMH zLU zKY
  simp only [Function.comp_apply]
  congr 1
  funext p
  rw [zLe]
  rfl
def zMM (j:Fin 3) (x:ℕ → ℝ) (r:ℕ):ℝ × ℝ:=
  zMJ j (zMH r x)
lemma zMN
    (ξ:ProbabilityMeasure (ℕ → ℝ)) (hξ:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ)
    (hGrow:Tendsto N (U:Filter ℕ) atTop) (hD:∀m k,0 < d m k) (j:Fin 3):
    (ξ:Measure (ℕ → ℝ)).map (zMM j) =
      Measure.infinitePi (fun _:ℕ => zJo):= by
  let f (z:ℕ → EuclideanSpace ℝ (Fin 2 × Fin 3)) (r:ℕ):= zMJ j (z r)
  have hf:Measurable f:= measurable_pi_iff.mpr fun r =>
    (zMK j).measurable.comp (measurable_pi_apply r)
  have hr:Measurable (fun x r => zMH r x):=
    measurable_pi_iff.mpr fun r => zMI r
  change (ξ:Measure (ℕ → ℝ)).map (f ∘ fun x r => zMH r x) = _
  rw [← Measure.map_map hf hr,zML N hN U hU d A ξ hξ hGrow hD]
  letI:IsProbabilityMeasure zME:= by
    unfold zME
    exact (Measure.isProbabilityMeasure_map_iff
      (zHc zKA).continuous.aemeasurable).mpr inferInstance
  rw [Measure.infinitePi_map_pi _ (fun _ => (zMK j).measurable)]
  simp only [(zMK j).map_eq]
def zMO (n:ℕ):zLX:=
  (Encodable.decode (α:= zLX) n).getD (.inr ())
def zMP (j:Fin 3):(ℕ → ℝ) → ℕ → ℝ:=
  zKY (fun n => zJI (Sum.inr (Sum.inr (zMO n)):zL0) j)
lemma zMQ
    (ξ:ProbabilityMeasure (ℕ → ℝ)) (hξ:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ) (j:Fin 3):
    (ξ:Measure (ℕ → ℝ)).map (zMP j) =
      (ξ:Measure (ℕ → ℝ)).map (zMP 0):=
  congrArg ProbabilityMeasure.toMeasure
    (zK0 ((fun i => Fin (N i))) U hU ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ hξ (fun n => .inr (.inr (zMO n))) j 0)
def zMR (j:Fin 3) (x:ℕ → ℝ):
    (ℕ → ℝ) × (ℕ → ℝ × ℝ):=
  (zMP j x,zMM j x)
lemma zMS
    (ξ:ProbabilityMeasure (ℕ → ℝ)) (hξ:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ)
    (hI:IndepFun (zLU (J:= ℕ) (K:= zLX))
      (zLV (J:= ℕ) (K:= zLX)) (ξ:Measure (ℕ → ℝ)))
    (hGrow:Tendsto N (U:Filter ℕ) atTop) (hD:∀m k,0 < d m k) (j:Fin 3):
    MeasurePreserving (zMR j) (ξ:Measure (ℕ → ℝ))
      (((ξ:Measure (ℕ → ℝ)).map (zMP 0)).prod
        (Measure.infinitePi fun _:ℕ => zJo)):= by
  let p (x:((ℕ × Fin 2) × Fin 3) → ℝ) (r:ℕ):= (x ((r,0),j),x ((r,1),j))
  let q (x:(zLX × Fin 3) → ℝ) (n:ℕ):= x (zMO n,j)
  have hp:Measurable p:= measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hq:Measurable q:= measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hRaw:Measurable (zLU (J:= ℕ) (K:= zLX)):=
    measurable_pi_iff.mpr (fun q => measurable_pi_apply _)
  have hP:Measurable (zMM j):=
    hp.comp hRaw
  have hQ:Measurable (zMP j):= zKZ _
  have H:IndepFun (zMP j) (zMM j) (ξ:Measure (ℕ → ℝ)):=
    (hI.comp hp hq).symm
  refine ⟨hQ.prodMk hP,?_⟩
  unfold zMR
  rw [H.map_prod_eq_prod_map_map hQ.aemeasurable hP.aemeasurable,
    zMQ N hN U hU d A ξ hξ,
    zMN N hN U hU d A ξ hξ hGrow hD]
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
namespace Green17.SymmetricChaos
lemma zMT {Ω X:Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ:Measure Ω) (p q:Ω → X) (hp:Measurable p) (hq:Measurable q)
    (hL:μ.map p = μ.map q) (f g:X → ℝ) (hf:Measurable f) (hg:Measurable g)
    (h:f ∘ p =ᵐ[μ] g ∘ p):f ∘ q =ᵐ[μ] g ∘ q:= by
  have hS:= measurableSet_eq_fun hf hg
  have H:= (ae_map_iff hp.aemeasurable hS).2 h
  rw [hL] at H
  exact ae_of_ae_map hq.aemeasurable H
end Green17.SymmetricChaos
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
def zMU (n:ℕ):zL0:=
  (Encodable.decode (α:= zL0) n).getD (.inl (0,0))
def zMV (j:Fin 3):(ℕ → ℝ) → ℕ → ℝ:=
  zKY (fun n => zJI (zMU n) j)
lemma zMW (k:zL0):
    zMU (Encodable.encode k) = k:= by
  rw [zMU,Encodable.encodek]
  rfl
lemma zMX (j:Fin 3) (x:ℕ → ℝ) (k:zL0):
    zMV j x (Encodable.encode k) = x (zJI k j):= by
  unfold zMV zKY
  change x (zJI (zMU (Encodable.encode k)) j) = _
  rw [zMW]
lemma zMY (j:Fin 3):
    zK4 j ∘ zKY zLd =
      zKY (fun n => Encodable.encode (zLa (zK2 n))) ∘
        zMV j:= by
  funext x n
  change x (zLd (zJI (zK2 n) j)) =
    zMV j x (Encodable.encode (zLa (zK2 n)))
  rw [zMX,zLe]
end Green17.PhaseHaar
end
section
open MeasureTheory Set
namespace Green17.zAD
variable {Ω:Type} [mΩ:MeasurableSpace Ω]
  {P:ℕ → Type} [∀n,MeasurableSpace (P n)]
def zMZ (p:∀n,Ω → P n) (hp:∀n,Measurable (p n))
    (r:∀n l,n ≤ l → P l → P n) (hr:∀n l h,Measurable (r n l h))
    (he:∀n l h,p n = r n l h ∘ p l):Filtration ℕ mΩ where
  seq n:= MeasurableSpace.comap (p n) inferInstance
  mono':= by
    intro n l h
    change MeasurableSpace.comap (p n) inferInstance ≤ MeasurableSpace.comap (p l) inferInstance
    rw [he n l h]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hr n l h).comap_le
  le' n:= (hp n).comap_le
lemma zMa {Ω':Type} [mΩ':MeasurableSpace Ω']
    {Q:ℕ → Type} [∀n,MeasurableSpace (Q n)]
    (p:∀n,Ω → P n) (q:∀n,Ω' → Q n)
    (hp:(⨆ n,MeasurableSpace.comap (p n) inferInstance) = mΩ)
    (hq:(⨆ n,MeasurableSpace.comap (q n) inferInstance) = mΩ'):
    (⨆ n,MeasurableSpace.comap (Prod.map (p n) (q n)) inferInstance) =
      (inferInstance:MeasurableSpace (Ω × Ω')):= by
  change (⨆ n,((inferInstance:MeasurableSpace (P n)).prod
    (inferInstance:MeasurableSpace (Q n))).comap (Prod.map (p n) (q n))) = mΩ.prod mΩ'
  simp_rw [MeasurableSpace.comap_prodMap]
  unfold MeasurableSpace.prod
  rw [iSup_sup_eq]
  have h1:= congrArg (MeasurableSpace.comap (Prod.fst:Ω × Ω' → Ω)) hp
  have h2:= congrArg (MeasurableSpace.comap (Prod.snd:Ω × Ω' → Ω')) hq
  rw [MeasurableSpace.comap_iSup] at h1 h2
  rw [h1,h2]
lemma zMb:
    (⨆ _n:ℕ,MeasurableSpace.comap (id:Ω → Ω) inferInstance) = mΩ:= by
  simp
lemma zMc {B:Type} [MeasurableSpace B]:
    (⨆ n,MeasurableSpace.comap (zAd (B:= B) n) inferInstance) =
      (inferInstance:MeasurableSpace (ℕ → B)):= by
  apply le_antisymm
  · exact iSup_le fun n => (zAf n).comap_le
  · change (⨆ i:ℕ,MeasurableSpace.comap (fun z:ℕ → B => z i) inferInstance) ≤ _
    apply iSup_le
    intro i
    apply le_iSup_of_le (i+1)
    have H:(fun z:ℕ → B => z i) =
        (fun y:Fin (i+1) → B => y ⟨i,Nat.lt_succ_self i⟩) ∘ zAd (i+1):= rfl
    rw [H,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
def zMd {B:Type} (n l:ℕ) (h:n ≤ l)
    (x:Fin l → B) (i:Fin n):B:= x (Fin.castLE h i)
lemma zMe {B:Type} [MeasurableSpace B] (n l:ℕ) (h:n ≤ l):
    Measurable (zMd (B:= B) n l h):=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _
end Green17.zAD
end
section
open MeasureTheory ProbabilityTheory Filter
namespace Green17.zAD
variable {B:Type} [MeasurableSpace B] (μ:Measure B) [IsProbabilityMeasure μ]
abbrev zMf (B:Type) (n:ℕ):= {i:ℕ // n ≤ i} → B
def zMg (n:ℕ):Measure (zMf B n):=
  (Measure.infinitePi fun _:ℕ => μ).map (zAe n)
instance (n:ℕ):IsProbabilityMeasure (zMg μ n):=
  (Measure.isProbabilityMeasure_map_iff (zAg n).aemeasurable).mpr inferInstance
lemma zMi (n:ℕ):
    MeasurePreserving (fun x => (zAd n x,zAe n x))
      (Measure.infinitePi fun _:ℕ => μ)
      ((Measure.pi fun _:Fin n => μ).prod (zMg μ n)):= by
  refine ⟨(zAf n).prodMk (zAg n),?_⟩
  rw [(zAi μ n).map_prod_eq_prod_map_map
    (zAf n).aemeasurable (zAg n).aemeasurable,
    zAh μ n]
  rfl
variable {R:Type} [MeasurableSpace R] (γ:Measure R) [IsProbabilityMeasure γ]
def zMj (n:ℕ) (x:R × (ℕ → B)):
    (R × (Fin n → B)) × zMf B n:= ((x.1,zAd n x.2),zAe n x.2)
lemma zMk (n:ℕ):
    MeasurePreserving (zMj (R:= R) (B:= B) n)
      (γ.prod (Measure.infinitePi fun _:ℕ => μ))
      ((γ.prod (Measure.pi fun _:Fin n => μ)).prod (zMg μ n)):=
  ((measurePreserving_prodAssoc γ (Measure.pi fun _:Fin n => μ) (zMg μ n)).symm
    (MeasurableEquiv.prodAssoc:((R × (Fin n → B)) × zMf B n) ≃ᵐ (R × ((Fin n → B) × zMf B n)))).comp
      ((MeasurePreserving.id γ).prod (zMi μ n))
def zMl:
    Filtration ℕ (inferInstance:MeasurableSpace (R × (ℕ → B))):=
  zMZ (fun n => Prod.map id (zAd (B:= B) n))
    (fun n => measurable_id.prodMap (zAf n))
    (fun n l h => Prod.map id (zMd n l h))
    (fun n l h => measurable_id.prodMap (zMe n l h))
    (fun n l h => rfl)
lemma zMm:
    (⨆ n,zMl (R:= R) (B:= B) n) =
      (inferInstance:MeasurableSpace (R × (ℕ → B))):=
  zMa (fun _ => id) zAd zMb zMc
end Green17.zAD
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
def zMn (m:ℕ) (j:Fin 3) (x:ℕ → ℝ):
    (ℕ → ℝ) × zMf (ℝ × ℝ) m:=
  (zMP j x,zAe m (zMM j x))
def zMo (m:ℕ):= zLX ⊕ ({r:ℕ // m ≤ r} × Fin 2)
def zMp (m:ℕ):zMo m → zL0
  | .inl k => .inr (.inr k)
  | .inr p => .inl (p.1.val,p.2)
def zMq (m:ℕ)
    (z:(ℕ → ℝ) × zMf (ℝ × ℝ) m) (k:zMo m):ℝ:=
  match k with
  | .inl k => z.1 (Encodable.encode k)
  | .inr (r,k) => if k = 0 then (z.2 r).1 else (z.2 r).2
lemma zMr (m:ℕ) (k:zMo m):
    Measurable (fun z => zMq m z k):= by
  rcases k with k | ⟨r,k⟩
  · exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h:k = 0
    · simp only [zMq,h,ite_true]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_snd)
    · simp only [zMq,h,ite_false]
      exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_snd)
lemma zMs (m:ℕ) (j:Fin 3) (x:ℕ → ℝ) (k:zMo m):
    zMq m (zMn m j x) k =
      x (zJI (zMp m k) j):= by
  rcases k with k | ⟨r,k⟩
  · unfold zMq zMn zMP zKY zMO
    change x (zJI (Sum.inr (Sum.inr ((Encodable.decode
      (Encodable.encode k)).getD (Sum.inr ()))):zL0) j) = _
    rw [Encodable.encodek]
    rfl
  · fin_cases k <;> rfl
lemma zMt (m:ℕ) (j:Fin 3):
∃f:((ℕ → ℝ) × zMf (ℝ × ℝ) m) → (zL3 m j → ℝ),
      Measurable f ∧ zId (zL3 m j) = f ∘ zMn m j:= by
  classical
  have h (p:zL3 m j):
∃k:zMo m,p.val = zJI (zMp m k) j:= by
    obtain hp | hp:= p.property
    · obtain ⟨l,hl⟩:= hp
      exact ⟨.inl l,hl.symm⟩
    · obtain ⟨l,hl⟩:= hp
      exact ⟨.inr (⟨l.val.1,l.property⟩,l.val.2),hl.symm⟩
  choose k hk using h
  let f (z:(ℕ → ℝ) × zMf (ℝ × ℝ) m) (p:zL3 m j):=
    zMq m z (k p)
  refine ⟨f,measurable_pi_iff.mpr (fun p => zMr m (k p)),?_⟩
  funext x p
  change x p.val = zMq m (zMn m j x) (k p)
  rw [zMs,hk]
def zMu (m:ℕ) (x:ℕ → ℝ):
    (ℕ → ℝ) × zMf (ℝ × ℝ) m:=
  ((fun n => x (Encodable.encode (zMp m (.inl (zMO n))))),
    fun t => (x (Encodable.encode (zMp m (.inr (t,0)))),
      x (Encodable.encode (zMp m (.inr (t,1))))))
lemma zMv (m:ℕ):Measurable (zMu m):=
  (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _))
lemma zMw (m:ℕ) (j:Fin 3):
    zMn m j = zMu m ∘ zMV j:= by
  funext x
  apply Prod.ext
  · funext n
    change x (zJI (Sum.inr (Sum.inr (zMO n)):zL0) j) =
      zMV j x (Encodable.encode (zMp m (.inl (zMO n))))
    rw [zMX]
    rfl
  · funext t
    apply Prod.ext
    · change x (zJI (Sum.inl (t.val,0):zL0) j) =
        zMV j x (Encodable.encode (zMp m (.inr (t,0))))
      rw [zMX]
      rfl
    · change x (zJI (Sum.inl (t.val,1):zL0) j) =
        zMV j x (Encodable.encode (zMp m (.inr (t,1))))
      rw [zMX]
      rfl
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17.PhaseHaar
variable {I H T:Type} [Fintype I] [DecidableEq I]
  [MeasurableSpace H] [MeasurableSpace T]
variable (μ:Measure H) [SFinite μ] (ν:Measure T) [SFinite ν]
lemma zMx (e:I → H → ℝ) (b:I → T → ℝ)
    (he:∀i,MemLp (e i) 2 μ) (hb:∀i,MemLp (b i) 2 ν)
    (hG:∀i j,(∫ x,e i x * e j x ∂μ) = if i=j then 1 else 0):
    (∫ q,(∑ i,e i q.1 * b i q.2)^2 ∂(μ.prod ν)) =
      ∑ i,∫ z,(b i z)^2 ∂ν:= by
  have hh (i j:I):Integrable (fun q:H × T => (e i q.1 * e j q.1) * (b i q.2 * b j q.2))
      (μ.prod ν):= (he i |>.integrable_mul (he j)).mul_prod (hb i |>.integrable_mul (hb j))
  have heq (q:H × T):(∑ i,e i q.1 * b i q.2)^2 =
      ∑ i,∑ j,(e i q.1 * e j q.1) * (b i q.2 * b j q.2):= by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  have hprod (j:I):
      (∫ q:H × T,(e i q.1 * e j q.1) * (b i q.2 * b j q.2) ∂(μ.prod ν)) =
        (if i=j then 1 else 0) * ∫ z,b i z * b j z ∂ν:= by
    rw [integral_prod_mul (fun x => e i x * e j x) (fun z => b i z * b j z),hG]
  simp_rw [hprod]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,one_mul,pow_two]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Green17
abbrev zMy:Bool → Type
  | false => Fin 3
  | true => ℝ × ℝ
instance zMz:(b:Bool) → MeasurableSpace (zMy b)
  | false => inferInstanceAs (MeasurableSpace (Fin 3))
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ))
def zM0:Measure (Fin 3):=
  (1/3:ℝ≥0∞) • Measure.count
instance:IsFiniteMeasure zM0:=
  Measure.smul_finite _ (by norm_num)
def zM2 (b:Bool):Measure (zMy b):=
  match b with
  | true => zJo
  | false => zM0
instance (b:Bool):IsFiniteMeasure (zM2 b):= by
  cases b
  · change IsFiniteMeasure zM0
    infer_instance
  · change IsFiniteMeasure zJo
    infer_instance
def zM4 (b:Bool) (k:Fin 3):
    zMy b → ℝ:=
  match b with
  | true => zJn k
  | false => zAN k
lemma zM5 {p:ℕ} (hp:p ≤ 4) (b:Bool) (w:Fin p → Fin 3):
    (∫ x,∏ j,zM4 b (w j) x ∂zM2 b) =
      ∑ a,zJf b a * ∏ j,zJi b (w j) a:= by
  cases b
  · change (∫ x:Fin 3,∏ j,zAN (w j) x ∂zM0) = _
    have hsing (a:Fin 3):zM0.real {a} = zAK a:= by
      simp [zM0,Measure.real,zAK]
    have hi:Integrable (fun x:Fin 3 => ∏ j,zAN (w j) x) zM0:=
      Integrable.of_finite
    rw [integral_fintype hi]
    simp only [hsing,smul_eq_mul]
    have hu:∑ a:Fin 3,zAK a = 1:= by
      norm_num [Fin.sum_univ_three,zAK]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (zAK a * ∏ j,zAN (w j) a) *
          ∑ b,zAK b:= by rw [hu,mul_one]
      _ = _:= by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp [zJf,zJi,zJg,zJh]
        ring
  · exact zJs hp w
end Green17
end
section
open MeasureTheory
namespace Green17.PhaseHaar
open Green17
lemma zM6 (b:Bool) (k l:Fin 3):
    (∫ x,zM4 b k x * zM4 b l x ∂zM2 b) =
      if k = l then 1 else 0:= by
  let w:Fin 2 → Fin 3:= Fin.cons k (fun _ => l)
  have H:= zM5 (by decide:2 ≤ 4) b w
  simp only [Fin.prod_univ_two,w,Fin.cons_zero,Fin.cons_succ] at H
  exact H.trans (zJm b k l)
variable {n:ℕ} (b:Fin n → Bool)
def zM7 (k:Fin n → Fin 3)
    (x:(i:Fin n) → zMy (b i)):ℝ:=
  ∏ i,zM4 (b i) (k i) (x i)
lemma zM8 (k l:Fin n → Fin 3):
    (∫ x,zM7 b k x * zM7 b l x
      ∂Measure.pi (fun i => zM2 (b i))) = if k=l then 1 else 0:= by
  classical
  unfold zM7
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => zM4 (b i) (k i) x * zM4 (b i) (l i) x)]
  simp_rw [zM6]
  by_cases he:k=l
  · simp [he]
  · have hi:∃i,k i ≠ l i:= by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨i,hi⟩:= hi
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
lemma zM9 (k:Fin n → Fin 3):
    MemLp (zM7 b k) 2 (Measure.pi fun i => zM2 (b i)):= by
  have H (a:Bool) (j:Fin 3):Measurable (zM4 a j):= by
    cases a
    · exact measurable_of_finite _
    · change Measurable (zJn j)
      unfold zJn
      split_ifs <;> fun_prop
  have he:Measurable (zM7 b k):= by
    exact Finset.measurable_prod _ fun i _ => (H (b i) (k i)).comp (measurable_pi_apply i)
  refine (memLp_two_iff_integrable_sq he.aestronglyMeasurable).2 (.of_integral_ne_zero ?_)
  simp_rw [pow_two,zM8 b k k]
  simp
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace Green17.PhaseHaar
lemma zNA {Ω:Type} [m:MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (F:Filtration ℕ m)
    (hF:(⨆ n,F n) = m) (g:Ω → ℝ) (hg:StronglyMeasurable g) (h2:MemLp g 2 μ):
    Tendsto (fun n => (condExpL2 ℝ ℝ (F.le n) (h2.toLp g):Ω →₂[μ] ℝ))
      atTop (𝓝 (h2.toLp g)):= by
  let f:= h2.toLp g
  let P (n:ℕ):Ω →₂[μ] ℝ:= condExpL2 ℝ ℝ (F.le n) f
  have hga:StronglyMeasurable[⨆ n,F n] g:= by rw [hF]; exact hg
  have hge:∀ᵐ x ∂μ,Tendsto (fun n => (μ[g | F n]) x) atTop (𝓝 (g x)):=
    (h2.integrable one_le_two).tendsto_ae_condExp hga
  have hp:∀ᵐ x ∂μ,∀n,P n x = (μ[g | F n]) x:= by
    simp only [ae_all_iff]
    exact fun n => h2.condExpL2_ae_eq_condExp (F.le n)
  have ht:∀ᵐ x ∂μ,Tendsto (fun n => P n x) atTop (𝓝 (f x)):= by
    filter_upwards [hp,hge,h2.coeFn_toLp] with x hx hy hz
    change f x = g x at hz
    simpa only [hx,hz] using hy
  have hFatou:eLpNorm f 2 μ ≤ atTop.liminf (fun n => eLpNorm (P n) 2 μ):=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (Lp.memLp (P n)).aestronglyMeasurable)
      f ht
  have hNormE:Tendsto (fun n => eLpNorm (P n) 2 μ) atTop (𝓝 (eLpNorm f 2 μ)):=
    tendsto_of_le_liminf_of_limsup_le hFatou
      (Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => eLpNorm_condExpL2_le (F.le n) f))
  have hNorm:Tendsto (fun n => ‖P n‖) atTop (𝓝 ‖f‖):= by
    simpa only [Lp.norm_def,Function.comp_def] using
      (ENNReal.tendsto_toReal (Lp.eLpNorm_ne_top f)).comp hNormE
  have he (n:ℕ):‖f - P n‖ ^ 2 = ‖f‖ ^ 2 - ‖P n‖ ^ 2:= by
    have hi:⟪f - P n,P n⟫_ℝ = 0:= by
      rw [inner_sub_left,inner_condExpL2_eq_inner_fun (F.le n) f _
        (aestronglyMeasurable_condExpL2 (𝕜:= ℝ) (F.le n) f),sub_self]
    have he':= norm_add_sq_eq_norm_sq_add_norm_sq_real hi
    rw [sub_add_cancel] at he'
    nlinarith
  have hz:Tendsto (fun n => ‖f - P n‖ ^ 2) atTop (𝓝 0):= by
    have h:Tendsto (fun n => ‖f‖ ^ 2 - ‖P n‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2 - ‖f‖ ^ 2)):=
      (tendsto_const_nhds (x:= ‖f‖ ^ 2)).sub (hNorm.pow 2)
    rw [sub_self] at h
    simpa only [he] using h
  have hz':Tendsto (fun n => ‖f - P n‖) atTop (𝓝 0):= by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hz)
  rw [tendsto_iff_dist_tendsto_zero]
  change Tendsto (fun n => dist (P n) f) atTop (𝓝 0)
  simpa only [dist_eq_norm,norm_sub_rev (P _) f] using hz'
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
variable {Ω X Y:Type} [mΩ:MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
variable (μ:Measure Ω) [IsProbabilityMeasure μ] (α:Measure X) [IsProbabilityMeasure α]
variable (β:Measure Y) [IsProbabilityMeasure β]
variable (r:Ω → X × Y) (hr:MeasurePreserving r μ (α.prod β))
def zNB:MeasurableSpace Ω:=
  MeasurableSpace.comap (Prod.fst ∘ r) inferInstance
include hr in
lemma zNC:zNB r ≤ mΩ:= (measurable_fst.comp hr.measurable).comap_le
include hr in
lemma zND (f:X × Y → ℝ) (hf:StronglyMeasurable f)
    (hFi:Integrable f (α.prod β)):
    μ[f ∘ r | zNB r] =ᵐ[μ] fun ω => ∫ y,f ((r ω).1,y) ∂β:= by
  let g (x:X):= ∫ y,f (x,y) ∂β
  let H:Ω → X:= Prod.fst ∘ r
  have hH:MeasurePreserving H μ α:= (measurePreserving_fst (μ:= α) (ν:= β)).comp hr
  have hg:StronglyMeasurable g:= hf.integral_prod_right'
  have hgi:Integrable g α:= hFi.integral_prod_left
  have hG:Integrable (g ∘ H) μ:=
    (integrable_map_measure hg.aestronglyMeasurable hH.aemeasurable).mp (hH.map_eq.symm ▸ hgi)
  have hF:Integrable (f ∘ r) μ:=
    (integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).mp (hr.map_eq.symm ▸ hFi)
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (zNC μ α β r hr) hF
    (fun _ _ _ => hG.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩:= hs
    have hm (v:Ω → ℝ):(∫ x in H ⁻¹' t,v x ∂μ) =
        ∫ x,(H ⁻¹' t).indicator v x ∂μ:=
      (integral_indicator ((measurable_fst.comp hr.measurable) ht)).symm
    rw [hm,hm]
    have hleft:(H ⁻¹' t).indicator (g ∘ H) = (t.indicator g) ∘ H:= by
      funext x
      by_cases hx:(r x).1 ∈ t <;> simp [Function.comp_apply,H,hx,Set.indicator_of_mem,Set.indicator_of_notMem]
    have hright:(H ⁻¹' t).indicator (f ∘ r) = ((Prod.fst ⁻¹' t).indicator f) ∘ r:= by
      funext x
      by_cases hx:(r x).1 ∈ t <;> simp [Function.comp_apply,H,hx,Set.indicator_of_mem,Set.indicator_of_notMem]
    change (∫ x,(H ⁻¹' t).indicator (g ∘ H) x ∂μ) =
      (∫ x,(H ⁻¹' t).indicator (f ∘ r) x ∂μ)
    rw [hleft,hright]
    simp only [Function.comp_apply]
    rw [← integral_map hH.aemeasurable (hg.indicator ht).aestronglyMeasurable,
      ← integral_map hr.aemeasurable (hf.indicator (measurable_fst ht)).aestronglyMeasurable,
      hH.map_eq,hr.map_eq]
    rw [integral_prod _ (hFi.indicator (measurable_fst ht))]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx:x ∈ t
    · simp [g,hx]
    · simp [hx]
  · have hHm:Measurable[zNB r,_] H:= Measurable.of_comap_le le_rfl
    exact (hg.comp_measurable hHm).aestronglyMeasurable
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.zAD
variable {Ω R B T K:Type} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace B] [MeasurableSpace T] [Fintype K]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (γ:Measure R) [IsProbabilityMeasure γ] (α:Measure B) [IsProbabilityMeasure α]
variable (β:Measure T) [IsProbabilityMeasure β]
variable (read:Ω → (R × B) × T)
variable (hr:MeasurePreserving read μ ((γ.prod α).prod β))
include hr in
lemma zNE
    (s:K → B → ℝ) (c:K → R × T → ℝ)
    (hs:∀k,Measurable (s k)) (hc:∀k,Measurable (c k))
    (hCi:∀k,Integrable (c k) (γ.prod β))
    (hFi:Integrable (fun z:(R × B) × T => ∑ k,s k z.1.2 * c k (z.1.1,z.2))
      ((γ.prod α).prod β)):
    μ[(fun ω => ∑ k,s k (read ω).1.2 * c k ((read ω).1.1,(read ω).2)) |
      zNB read] =ᵐ[μ] fun ω =>
      ∑ k,s k (read ω).1.2 * ∫ y,c k ((read ω).1.1,y) ∂β:= by
  let f (z:(R × B) × T):= ∑ k,s k z.1.2 * c k (z.1.1,z.2)
  have hf:StronglyMeasurable f:= (Finset.measurable_sum _ (fun k _ =>
      ((hs k).comp (measurable_snd.comp measurable_fst)).mul
       ((hc k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
  have H:= zND μ (γ.prod α) β read hr f hf hFi
  apply H.trans
  have hr₀:MeasurePreserving (fun ω => (read ω).1.1) μ γ:=
    (measurePreserving_fst (μ:= γ) (ν:= α)).comp
      ((measurePreserving_fst (μ:= γ.prod α) (ν:= β)).comp hr)
  have hS:∀ᵐ r ∂γ,∀k:K,Integrable (fun y => c k (r,y)) β:=
    ae_all_iff.2 (fun k => (hCi k).prod_right_ae)
  have hSc:= (hr₀.quasiMeasurePreserving.ae hS)
  filter_upwards [hSc] with ω hω
  unfold f
  change (∫ y,∑ k,s k (read ω).1.2 * c k ((read ω).1.1,y) ∂β) = _
  rw [integral_finsetSum _ (fun k _ => (hω k).const_mul _)]
  simp_rw [integral_const_mul]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
variable {H T I:Type} [MeasurableSpace H] [MeasurableSpace T] [Fintype I]
variable (μ:Measure H) [SFinite μ] (ν:Measure T) [SFinite ν]
lemma zNF (f:H → ℝ) (g:T → ℝ)
    (hf:MemLp f 2 μ) (hg:MemLp g 2 ν):
    MemLp (fun p:H × T => f p.1 * g p.2) 2 (μ.prod ν):= by
  have hms:AEStronglyMeasurable (fun p:H × T => f p.1 * g p.2) (μ.prod ν):= by
    exact (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  apply (memLp_two_iff_integrable_sq hms).2
  simpa only [mul_pow] using
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mul_prod
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg)
lemma zNG (f:I → H → ℝ) (g:I → T → ℝ)
    (hf:∀i,MemLp (f i) 2 μ) (hg:∀i,MemLp (g i) 2 ν):
    MemLp (fun p:H × T => ∑ i,f i p.1 * g i p.2) 2 (μ.prod ν):= by
  have hh:= memLp_finsetSum' (Finset.univ:Finset I) (fun i _ => zNF μ ν _ _ (hf i) (hg i))
  convert hh using 1
  funext p
  rw [Finset.sum_apply]
lemma zNH [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f:H × T → ℝ) (hf:Measurable f) (hF:MemLp f 2 (μ.prod ν)):
    MemLp (fun x => ∫ y,f (x,y) ∂ν) 2 μ:= by
  let avg (x:H):= ∫ y,f (x,y) ∂ν
  have havg:StronglyMeasurable avg:= hf.stronglyMeasurable.integral_prod_right'
  let hc:= zND (μ.prod ν) μ ν id (MeasurePreserving.id _) f
    hf.stronglyMeasurable (hF.integrable one_le_two)
  let hle:= zNC (μ.prod ν) μ ν id (MeasurePreserving.id _)
  let g:(H × T) →₂[μ.prod ν] ℝ:= condExpL2 ℝ ℝ hle (hF.toLp f)
  have he:(g:H × T → ℝ) =ᵐ[μ.prod ν] avg ∘ Prod.fst:=
    (hF.condExpL2_ae_eq_condExp hle).trans hc
  rw [← (measurePreserving_fst (μ:= μ) (ν:= ν)).map_eq]
  exact (memLp_map_measure_iff havg.aestronglyMeasurable measurable_fst.aemeasurable).2
    ((memLp_congr_ae he).mp (Lp.memLp g))
end Green17.PhaseHaar
end
section
open MeasureTheory WithLp
namespace Green17.SymmetricChaos
open Green17.HermiteProduct
variable {ι:Type} [Fintype ι] [DecidableEq ι] {d:ℕ}
lemma zNI (w:Fin d ↪ ι) (a:ι):
    zBR (w:Fin d → ι) a = if a ∈ Set.range w then 1 else 0:= by
  classical
  by_cases h:a ∈ Set.range w
  · obtain ⟨i,rfl⟩:= h
    have he:w i ∈ Set.range w:= ⟨i,rfl⟩
    rw [if_pos he]
    unfold zBR
    letI:Unique {j:Fin d // w j = w i}:=
      ⟨⟨i,rfl⟩,fun j => Subtype.ext (w.injective j.property)⟩
    exact Fintype.card_unique
  · rw [if_neg h]
    unfold zBR
    letI:IsEmpty {j:Fin d // w j = a}:= ⟨fun j => h ⟨j.val,j.property⟩⟩
    exact Fintype.card_eq_zero
lemma zNJ (w:Fin d ↪ ι) (x:ι → ℝ):
    raw (zBR (w:Fin d → ι)) x = ∏ i,x (w i):= by
  classical
  unfold raw
  have he (a:ι):zAB.H (zBR (w:Fin d → ι) a) (x a) =
      if a ∈ Set.range w then x a else 1:= by
    rw [zNI]
    split_ifs <;> simp [zAB.H,Polynomial.hermite_one,Polynomial.hermite_zero]
  simp_rw [he]
  rw [← Finset.prod_filter]
  have hu:Finset.univ.filter (· ∈ Set.range w) = (Finset.univ:Finset (Fin d)).map w:= by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Set.mem_range]
  rw [hu,Finset.prod_map]
lemma zNK (w:Fin d ↪ ι) (x:ι → ℝ):
    chaos (Pi.single (w:Fin d → ι) (1:ℝ)) x = ∏ i,x (w i):= by
  classical
  unfold chaos
  have h (j:Fin d → ι):(Pi.single (w:Fin d → ι) (1:ℝ):(Fin d → ι) → ℝ) j =
      if j = (w:Fin d → ι) then 1 else 0:= by
    rw [Pi.single_apply]
  simp_rw [h]
  rw [Finset.sum_eq_single (w:Fin d → ι)]
  · simp [zNJ]
  · intro j _ hj
    simp [hj]
  · simp
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable {S:Type} [Fintype S] [DecidableEq S]
def zNL (w:S → Fin 3):ℕ:= Fintype.card {s // w s ≠ 0}
def zNM (j:Fin 3):Fin 2:=
  ⟨j.val - 1,by omega⟩
def zNN (w:S → Fin 3) (x:S × Fin 2 → ℝ):ℝ:=
  ∏ s,if w s = 0 then 1 else x (s,zNM (w s))
def zNO (w:S → Fin 3):Fin (zNL w) ↪ S × Fin 2:= by
  let e:= (Fintype.equivFin {s // w s ≠ 0}).symm
  refine ⟨fun j => ((e j).val,zNM (w (e j).val)),?_⟩
  intro a b h
  exact e.injective (Subtype.ext (congrArg Prod.fst h))
lemma zNP (w:S → Fin 3) (x:S × Fin 2 → ℝ):
    zNN w x = ∏ j,x (zNO w j):= by
  classical
  unfold zNN zNO
  calc
    _ = ∏ s ∈ Finset.univ.filter (fun s => w s ≠ 0),x (s,zNM (w s)):= by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro s _
      by_cases h:w s = 0 <;> simp [h]
    _ = ∏ s:{s // w s ≠ 0},x (s.val,zNM (w s.val)):= by
      symm
      rw [Finset.prod_subtype (p:= fun s => w s ≠ 0) (Finset.univ.filter (fun s => w s ≠ 0)) (by simp)]
    _ = _:= Fintype.prod_equiv (Fintype.equivFin {s // w s ≠ 0}) _ _ (fun j => by
      let e:= Fintype.equivFin {s // w s ≠ 0}
      change x (j.val,zNM (w j.val)) =
        x ((e.symm (e j)).val,zNM (w (e.symm (e j)).val))
      rw [e.symm_apply_apply])
def zNQ (w:S → Fin 3):
    (Fin (zNL w) → S × Fin 2) → ℝ:=
  Pi.single (zNO w:Fin (zNL w) → S × Fin 2) 1
lemma zNR (w:S → Fin 3):
    ((zBy (zNQ w):(S × Fin 2 → ℝ) →₂[std (S × Fin 2)] ℝ):
        (S × Fin 2 → ℝ) → ℝ) =ᵐ[std (S × Fin 2)] zNN w:= by
  filter_upwards [zD0 (zNQ w)] with x hx
  rw [hx,zNQ,zNK,zNP]
variable {I:Type} (S':I → Type) [∀i,Fintype (S' i)] [∀i,DecidableEq (S' i)]
def zNS
    (d:ℕ) (c:∀i,(S' i → Fin 3) → ℝ) (i:I):
    (S' i × Fin 2 → ℝ) →₂[std (S' i × Fin 2)] ℝ:=
  ∑ w:{w:S' i → Fin 3 // zNL w ≤ d},
    c i w.val • zBy (zNQ w.val)
lemma zNT
    (d:ℕ) (c:∀i,(S' i → Fin 3) → ℝ):
    zEn (fun i => S' i × Fin 2) (zNS S' d c):= by
  let J (i:I):= {w:S' i → Fin 3 // zNL w ≤ d}
  let g (i:I) (w:J i):= zNL w.val
  let A (i:I) (w:J i):= c i w.val • zNQ w.val
  refine ⟨d+1,fun i => zEf (g i) (A i),
    fun i => zEg (g i) (A i),?_⟩
  intro i
  rw [zEh (g i) (A i) (fun w => Nat.lt_succ_of_le w.property)]
  simp only [A,zD3,zNS]
  rfl
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable {S:Type} [Fintype S] [DecidableEq S]
def zNU (w:S → Fin 3) (a:S × Fin 2):ℕ:=
  if w a.1 = a.2.succ then 1 else 0
lemma zNV:Function.Injective (zNU (S:= S)):= by
  intro w v h
  funext s
  have ha (a b:Fin 3) (h:∀k:Fin 2,(if a=k.succ then 1 else 0:ℕ) =
      (if b=k.succ then 1 else 0)):a=b:= by
    fin_cases a <;> fin_cases b <;> first | rfl | exfalso; first | simpa using h 0 | simpa using h 1
  apply ha
  intro k
  exact congrFun h (s,k)
lemma zNW (w:S → Fin 3):zNN w = raw (zNU w):= by
  funext x
  unfold zNN raw
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro s _
  rw [Fin.prod_univ_two]
  generalize h:w s = a
  fin_cases a <;>
    norm_num +decide [zNU,h,zNM,zAB.H,
      Polynomial.hermite_zero,Polynomial.hermite_one]
lemma zNX (w:S → Fin 3):
    zBK (zNU w) = 1:= by
  unfold zBK
  apply Finset.prod_eq_one
  intro j _
  unfold zNU
  split_ifs <;> norm_num
lemma zNY (w v:S → Fin 3):
    (∫ x,zNN w x * zNN v x ∂std (S × Fin 2)) =
      if w=v then 1 else 0:= by
  rw [zNW,zNW,zBN,zNX]
  simp only [zNV.eq_iff]
lemma zNZ:
    Orthonormal ℝ (fun w:S → Fin 3 => zBy (zNQ w)):= by
  apply orthonormal_iff_ite.mpr
  intro w v
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (zNY w v)
  filter_upwards [zNR w,zNR v] with x hw hv
  rw [hw,hv]
  simp [Real.inner_apply,mul_comm]
lemma zNa {I:Type} (S':I → Type) [∀i,Fintype (S' i)]
    [∀i,DecidableEq (S' i)] (d:ℕ) (c:∀i,(S' i → Fin 3) → ℝ) (i:I):
    ‖zNS S' d c i‖^2 =
      ∑ w:{w:S' i → Fin 3 // zNL w ≤ d},(c i w.val)^2:= by
  rw [← real_inner_self_eq_norm_sq]
  unfold zNS
  let E:= {w:S' i → Fin 3 // zNL w ≤ d}
  have ho:Orthonormal ℝ (fun w:E => zBy (zNQ w.val)):=
    (zNZ (S:= S' i)).comp Subtype.val Subtype.val_injective
  rw [ho.inner_sum]
  simp [starRingEnd_apply,pow_two]
  rfl
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17
abbrev zNb:Bool → Type
  | false => zAX
  | true => EuclideanSpace ℝ zAX
instance zNc:(b:Bool) → MeasurableSpace (zNb b)
  | false => inferInstanceAs (MeasurableSpace zAX)
  | true => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ zAX))
def zNd (b:Bool):Measure (zNb b):=
  match b with
  | false => (zAa:Measure zAX)
  | true => stdGaussian (EuclideanSpace ℝ zAX)
instance zNe (b:Bool):IsProbabilityMeasure (zNd b):= by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure (zAa:Measure zAX))
  · exact inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ zAX)))
def zNf (b:Bool) (j:Fin 3):
    zNb b → zMy b:=
  match b with
  | false => fun x => x.val j
  | true => fun x => MeasurableEquiv.finTwoArrow
    (zHc (zDY j)ᵀ x).ofLp
lemma zNg (b:Bool) (j:Fin 3):Measurable (zNf b j):= by
  cases b
  · exact measurable_of_finite _
  · change Measurable (fun x:EuclideanSpace ℝ zAX =>
      MeasurableEquiv.finTwoArrow (zHc (zDY j)ᵀ x).ofLp)
    fun_prop
lemma zNh (a:Fin 3):
    zM0.real {a} = zAK a:= by
  simp [zM0,Measure.real,zAK]
lemma zNi (j:Fin 3):
    (zAa:Measure zAX).map (fun x => x.val j) =
      zM0:= by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  rw [zNh,map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)]
  let s:= Finset.univ.filter (fun x:zAX => x.val j = a)
  have hs:(s:Set zAX) = (fun x:zAX => x.val j) ⁻¹' {a}:= by
    ext x
    simp [s]
  rw [← hs,← sum_measureReal_singleton]
  simpa only [s,Finset.sum_filter] using zAc j a
end Green17.PhaseHaar
end
section
namespace Green17
variable {K:Type} [Fintype K] [DecidableEq K] [Zero K] {n:ℕ}
def zNj (c:(Fin n → K) → ℝ) (i:Fin n):ℝ:=
  ∑ k,if k i = 0 then 0 else (c k)^2
lemma zNk (c:(Fin n → K) → ℝ) (i:Fin n):
    0 ≤ zNj c i:= by
  exact Finset.sum_nonneg fun k _ => by split <;> positivity
lemma zNl (c:(Fin n → K) → ℝ):
    ∑ i,zNj c i = ∑ k,(zJd k:ℝ)*(c k)^2:= by
  unfold zNj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h (i:Fin n):(if k i = 0 then 0 else (c k)^2) =
      (if k i ≠ 0 then (c k)^2 else 0):= by by_cases hi:k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [zJd,nsmul_eq_mul]
lemma zNm (c:(Fin n → K) → ℝ) (d:ℕ)
    (hc:∀k,d < zJd k → c k = 0):
    ∑ i,zNj c i ≤ (d:ℝ)*∑ k,(c k)^2:= by
  rw [zNl,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases h:zJd k ≤ d
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · simp [hc k (lt_of_not_ge h)]
end Green17
end
section
open MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17
variable {n:ℕ}
def zNn (b:Fin n → Bool) (c:(Fin n → Fin 3) → ℝ)
    (x:(i:Fin n) → zMy (b i)):ℝ:=
  ∑ k,c k * ∏ i,zM4 (b i) (k i) (x i)
def zNo (b:Fin n → Bool) (j:Fin 3)
    (c:(Fin n → Fin 3) → ℝ) (x:(i:Fin n) → zNb (b i)):ℝ:=
  zNn b c (fun i => zNf (b i) j (x i))
def zNp (b:Fin n → Bool):
    Measure ((i:Fin n) → zNb (b i)):=
  Measure.pi (fun i => zNd (b i))
instance (b:Fin n → Bool):IsProbabilityMeasure (zNp b):=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => zNd (b i))))
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17
variable {n:ℕ}
lemma zNr (b:Bool) (x:zMy b):
    zM4 b 0 x = 1:= by
  cases b
  · change zAN 0 x = 1
    simp [zAN]
  · change zJn 0 x = 1
    norm_num +decide [zJn]
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17.PhaseHaar
open Green17
variable {n:ℕ}
def zNs {m:ℕ} (τ:Equiv.Perm (Fin m))
    (c:(Fin m → Fin 3) → ℝ) (k:Fin m → Fin 3):ℝ:=
  c (k ∘ τ.symm)
lemma zNt {m:ℕ} (τ:Equiv.Perm (Fin m)) (k:Fin m → Fin 3):
    zJd (k ∘ τ) = zJd k:= by
  simp only [zJd,Finset.card_eq_sum_ones,Finset.sum_filter,Function.comp_apply]
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)
lemma zNu {m:ℕ} (τ:Equiv.Perm (Fin m))
    (c:(Fin m → Fin 3) → ℝ) (i:Fin m):
    zNj (zNs τ c) i = zNj c (τ i):= by
  classical
  unfold zNj
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  simp [zNs,Function.comp_apply,Equiv.arrowCongr]
lemma zNv {m:ℕ}
    (b:Fin m → Bool) (τ:Equiv.Perm (Fin m)) (j:Fin 3)
    (c:(Fin m → Fin 3) → ℝ) (x:∀i,zNb (b (τ i))):
    zNo (b ∘ τ) j (zNs τ c) x =
      zNo b j c
        (MeasurableEquiv.piCongrLeft (fun i => zNb (b i)) τ x):= by
  classical
  unfold zNo zNn
  let e:= MeasurableEquiv.piCongrLeft (fun i => zNb (b i)) τ
  apply Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (Fin 3))) _ _
  intro k
  change c (k ∘ τ.symm) * (∏ i,zM4 (b (τ i)) (k i)
      (zNf (b (τ i)) j (x i))) =
    c (k ∘ τ.symm) * (∏ i,zM4 (b i) ((k ∘ τ.symm) i)
      (zNf (b i) j (e x i)))
  congr 1
  apply Fintype.prod_equiv τ _ _
  intro i
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  change zM4 (b (τ i)) (k i) (zNf (b (τ i)) j (x i)) =
    zM4 (b (τ i)) (k i) (zNf (b (τ i)) j (e x (τ i)))
  have hE:e x (τ i) = x i:=
    MeasurableEquiv.piCongrLeft_apply_apply (β:= fun t => zNb (b t)) τ x i
  exact congrArg (fun y => zM4 (b (τ i)) (k i)
    (zNf (b (τ i)) j y)) hE.symm
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable {I:Type} (S:I → Type) [∀i,Fintype (S i)] [∀i,DecidableEq (S i)]
lemma zNw (d:ℕ)
    (c:∀i,(S i → Fin 3) → ℝ) (i:I)
    (hc:∀w,d < zNL w → c i w = 0):
    (zNS S d c i:(S i × Fin 2 → ℝ) → ℝ)
      =ᵐ[std (S i × Fin 2)] fun x => ∑ w,c i w * zNN w x:= by
  classical
  unfold zNS
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum (fun w _ =>
    (Lp.coeFn_smul _ _).trans ((zNR w.val).fun_comp (fun x => c i w.val * x)))).trans ?_)
  exact Filter.Eventually.of_forall fun x => by
    rw [Finset.sum_apply]
    change (∑ w:{w:S i → Fin 3 // zNL w ≤ d},c i w.val * zNN w.val x) = _
    have he:= Finset.sum_subtype_eq_sum_filter (s:= (Finset.univ:Finset (S i → Fin 3)))
      (p:= fun w => zNL w ≤ d) (fun w => c i w * zNN w x)
    rw [Finset.subtype_univ] at he
    rw [he]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw => by
      rw [hc _ (Nat.lt_of_not_ge (fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))),zero_mul])
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ)
def zNx {m i:ℕ} (h:Fin m → Fin 3)
    (t:zJ8 N m i → Fin 3) (s:Fin (N i)):Fin 3:=
  if hs:s.val < m then h ⟨s.val,hs⟩ else t ⟨s,Nat.le_of_not_gt hs⟩
lemma zNy {m i:ℕ} (h:Fin m → Fin 3)
    (t:zJ8 N m i → Fin 3) (s:zJ8 N m i):
    zNx N h t s.val = t s:= by
  rw [zNx,dif_neg (Nat.not_lt_of_ge s.property)]
lemma zNz {m i:ℕ} (h:Fin m → Fin 3):
    Function.Injective (zNx N (i:= i) h):= by
  intro t u he
  funext s
  have H:= congrFun he s.val
  rwa [zNy,zNy] at H
lemma zN0 {m i:ℕ} (h:Fin m → Fin 3)
    (t:zJ8 N m i → Fin 3):
    zNL t ≤ zNL (zNx N h t):= by
  apply Fintype.card_le_of_injective (fun u:{s // t s ≠ 0} =>
    (⟨u.val.val,by simpa only [zNy] using u.property⟩:
      {s // zNx N h t s ≠ 0}))
  intro u v huv
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x:{s:Fin (N i) // zNx N h t s ≠ 0} => x.val) huv
def zN1
    (c:∀i,(Fin (N i) → Fin 3) → ℝ) {m:ℕ} (h:Fin m → Fin 3) (i:ℕ)
    (t:zJ8 N m i → Fin 3):ℝ:=
  c i (zNx N h t)
lemma zN2
    (c:∀i,(Fin (N i) → Fin 3) → ℝ) {m:ℕ} (h:Fin m → Fin 3) (i:ℕ):
    (∑ t,(zN1 N c h i t)^2) ≤ ∑ w,(c i w)^2:= by
  classical
  let e:(zJ8 N m i → Fin 3) ↪ (Fin (N i) → Fin 3):=
    ⟨_,zNz N (i:= i) h⟩
  change (∑ t,(c i (e t))^2) ≤ _
  have he:= Finset.sum_map Finset.univ e (fun w => (c i w)^2)
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ)
variable (h:∀m,ℕ → Fin m → Fin 3)
variable (d:ℕ → ℕ)
def zN3 (m r i:ℕ):
    (zKI N m i → ℝ) →₂[std (zKI N m i)] ℝ:=
  zNS (fun i => zJ8 N m i) (d r)
    (zN1 N (c r) (h m r)) i
lemma zN4 (m r:ℕ):
    zEn (zKI N m) (zN3 N c h d m r):=
  zNT _ _ _
lemma zN5
    (R:ℕ → ℝ) (hR0:∀r,0 ≤ R r)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2) (m r i:ℕ):
    ‖zN3 N c h d m r i‖ ≤ R r:= by
  classical
  have H:‖zN3 N c h d m r i‖^2 ≤ (R r)^2:= by
    unfold zN3
    rw [zNa]
    refine le_trans ?_ ((zN2 N (c r) (h m r) i).trans (hR r i))
    have he:= Finset.sum_subtype_eq_sum_filter
      (s:= (Finset.univ:Finset (zJ8 N m i → Fin 3)))
      (p:= fun w => zNL w ≤ d r)
      (fun w => (zN1 N (c r) (h m r) i w)^2)
    rw [Finset.subtype_univ] at he
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [hR0 r,norm_nonneg (zN3 N c h d m r i)]
lemma zN6
    (hd:∀r i w,d r < zNL w → c r i w = 0) (m r i:ℕ):
    (zN3 N c h d m r i:(zKI N m i → ℝ) → ℝ)
      =ᵐ[std (zKI N m i)] fun x =>
        ∑ w,zN1 N (c r) (h m r) i w * zNN w x:= by
  unfold zN3
  refine zNw (fun i => zJ8 N m i) (d r)
    (zN1 N (c r) (h m r)) i ?_
  intro w hw
  exact hd r i _ (hw.trans_le (zN0 N (h m r) w))
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ)
variable (h:∀m,ℕ → Fin m → Fin 3)
variable (d:ℕ → ℕ)
lemma zN7
    (hd:∀r i w,d r < zNL w → c r i w = 0) (m r i:ℕ) (j:Fin 3):
    (zKW N (zN3 N c h d) m r j i:
      (zKK N i → ℝ) → ℝ) =ᵐ[std (zKK N i)] fun x =>
        ∑ w,zN1 N (c r) (h m r) i w * zNN w
          ((zKN N m i)ᵀ *ᵥ ((zDv (Fin (N i)) j)ᵀ *ᵥ x)):= by
  let f:= zHg
    (zDv (Fin (N i)) j) (zDw j)
  let g:= zHg
    (zKN N m i) (zKO N m i)
  let p:= zN3 N c h d m r i
  have hp:= zN6 N c h d hd m r i
  have hg:= (Lp.coeFn_compMeasurePreserving p g).trans (g.quasiMeasurePreserving.ae_eq hp)
  exact (Lp.coeFn_compMeasurePreserving _ f).trans (f.quasiMeasurePreserving.ae_eq hg)
end Green17.PhaseHaar
end
section
open MeasureTheory Matrix
namespace Green17.PhaseHaar
variable (N:ℕ → ℕ) {m i:ℕ}
def zN8 (hm:m ≤ N i):
    Fin (N i) ≃ Fin m ⊕ zJ8 N m i where
  toFun s:= if hs:s.val < m then .inl ⟨s.val,hs⟩ else .inr ⟨s,Nat.le_of_not_gt hs⟩
  invFun:= Sum.elim (Fin.castLE hm) Subtype.val
  left_inv s:= by
    by_cases hs:s.val < m
    · simp only [dif_pos hs,Sum.elim_inl]; exact Fin.ext rfl
    · simp only [dif_neg hs,Sum.elim_inr]
  right_inv:= by
    intro a
    cases a with
    | inl a =>
      change (if hs:(Fin.castLE hm a).val < m then
          Sum.inl (⟨(Fin.castLE hm a).val,hs⟩:Fin m)
        else Sum.inr (⟨Fin.castLE hm a,Nat.le_of_not_gt hs⟩:zJ8 N m i)) = Sum.inl a
      have ha:(Fin.castLE hm a).val < m:= a.isLt
      rw [dif_pos ha]
      exact congrArg Sum.inl (Fin.ext rfl)
    | inr b =>
      change (if hs:b.val.val < m then
          Sum.inl (⟨b.val.val,hs⟩:Fin m)
        else Sum.inr (⟨b.val,Nat.le_of_not_gt hs⟩:zJ8 N m i)) = Sum.inr b
      have hb:¬b.val.val < m:= Nat.not_lt_of_ge b.property
      rw [dif_neg hb]
def zN9 (hm:m ≤ N i):
    ((Fin m → Fin 3) × (zJ8 N m i → Fin 3)) ≃ (Fin (N i) → Fin 3):=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (zN8 N hm).symm (Equiv.refl _))
lemma zOA (hm:m ≤ N i)
    (h:Fin m → Fin 3) (t:zJ8 N m i → Fin 3):
    zN9 N hm (h,t) = zNx N h t:= by
  funext s
  change Sum.elim h t (zN8 N hm s) = _
  by_cases hs:s.val < m <;> simp [zN8,zNx,hs]
lemma zOB (hm:m ≤ N i) (f:Fin (N i) → Fin 3 → ℝ)
    (h:Fin m → Fin 3) (t:zJ8 N m i → Fin 3):
    (∏ s,f s (zNx N h t s)) =
      (∏ a,f (Fin.castLE hm a) (h a)) * (∏ b:zJ8 N m i,f b.val (t b)):= by
  calc
    _ = ∏ s:Fin m ⊕ zJ8 N m i,
        f ((zN8 N hm).symm s) (Sum.elim h t s):= by
      apply Fintype.prod_equiv (zN8 N hm)
      intro s
      rw [Equiv.symm_apply_apply]
      exact congrArg (f s) (congrFun (zOA N hm h t).symm s)
    _ = _:= by rw [Fintype.prod_sum_type]; rfl
lemma zOC (hm:m ≤ N i)
    (c:∀i,(Fin (N i) → Fin 3) → ℝ) (f:Fin (N i) → Fin 3 → ℝ):
    (∑ w,c i w * ∏ s,f s (w s)) =
      ∑ h:Fin m → Fin 3,(∏ a,f (Fin.castLE hm a) (h a)) *
        (∑ t:zJ8 N m i → Fin 3,
          zN1 N c h i t * ∏ b:zJ8 N m i,f b.val (t b)):= by
  calc
    _ = ∑ p:(Fin m → Fin 3) × (zJ8 N m i → Fin 3),
      c i (zNx N p.1 p.2) * ∏ s,f s (zNx N p.1 p.2 s):= by
      apply Fintype.sum_equiv (zN9 N hm).symm
      intro w
      obtain ⟨⟨h,t⟩,rfl⟩:= (zN9 N hm).surjective w
      rw [Equiv.symm_apply_apply,zOA]
    _ = _:= by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [zOB N hm,zN1]
      ring
lemma zOD (x:zKJ N i → ℝ)
    (b:zKI N m i):
    ((zKN N m i)ᵀ *ᵥ x) b = x (b.1.val,b.2):= by
  classical
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (b.1.val,b.2)]
  · change (if (b.1.val,b.2) = (b.1.val,b.2) then (1:ℝ) else 0) * _ = _
    simp
  · intro s _ hs
    change (if s = (b.1.val,b.2) then (1:ℝ) else 0) * _ = _
    simp [hs]
  · simp
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17.PhaseHaar
open Green17.zAD
variable {m n:ℕ}
def zOE (h:m ≤ n) (w:Fin m → Fin 3) (a:Fin n):Fin 3:=
  zNx (fun _ => n) (i:= 0) w (fun _ => 0) a
lemma zOF (h:m ≤ n) (w:Fin m → Fin 3) (a:Fin m):
    zOE h w (Fin.castLE h a) = w a:= by
  change (if hs:(Fin.castLE h a).val < m then w ⟨_,hs⟩ else 0) = _
  have ha:(Fin.castLE h a).val < m:= a.isLt
  rw [dif_pos ha]
  rfl
lemma zOG (h:m ≤ n):Function.Injective (zOE h):= by
  intro a b h'
  funext j
  simpa only [zOF] using congrFun h' (Fin.castLE h j)
def zOH {R:Type} (h:m ≤ n)
    (c:(Fin m → Fin 3) → R → ℝ) (v:Fin n → Fin 3):R → ℝ:=
  (Function.partialInv (zOE h) v).elim 0 c
lemma zOI {R:Type} (h:m ≤ n)
    (c:(Fin m → Fin 3) → R → ℝ) (w:Fin m → Fin 3):
    zOH h c (zOE h w) = c w:= by
  unfold zOH
  rw [Function.partialInv_left (zOG h)]
  rfl
lemma zOJ {R:Type} (h:m ≤ n)
    (c:(Fin m → Fin 3) → R → ℝ) (w:Fin n → Fin 3)
    (hw:w ∉ Set.range (zOE h)):
    zOH h c w = 0:= by
  have H:¬∃k,zOE h k = w:= hw
  simp [zOH,Function.partialInv,H]
lemma zOK {B:Type} (h:m ≤ n) (s:Fin 3 → B → ℝ)
    (hs:∀a,s 0 a = 1) (w:Fin m → Fin 3) (x:Fin n → B):
    (∏ a,s (zOE h w a) (x a)) = ∏ a,s (w a) (x (Fin.castLE h a)):= by
  have H:= zOB (fun _ => n) (i:= 0) h (fun a k => s k (x a)) w (fun _ => 0)
  simpa only [zOE,hs,Finset.prod_const_one,mul_one] using H
lemma zOL {B R:Type} (h:m ≤ n) (s:Fin 3 → B → ℝ)
    (hs:∀a,s 0 a = 1) (c:(Fin m → Fin 3) → R → ℝ) (z:R) (x:ℕ → B):
    (∑ w:Fin n → Fin 3,(∏ a,s (w a) (x a.val)) * zOH h c w z) =
      ∑ w:Fin m → Fin 3,(∏ a,s (w a) (x a.val)) * c w z:= by
  classical
  let e:(Fin m → Fin 3) ↪ (Fin n → Fin 3):= ⟨zOE h,zOG h⟩
  let F (w:Fin n → Fin 3):= (∏ a,s (w a) (x a.val)) * zOH h c w z
  have he:(∑ w,F w) = ∑ w ∈ (Finset.univ:Finset (Fin m → Fin 3)).map e,F w:= by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    have hn:w ∉ Set.range (zOE h):= by
      rintro ⟨p,rfl⟩
      exact hw (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)
    simp [F,zOJ h c w hn]
  rw [show _ = ∑ w,F w from rfl,he,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w _
  change (∏ a,s (zOE h w a) (x a.val)) *
    zOH h c (zOE h w) z = _
  rw [zOK h s hs,zOI h c]
  rfl
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable {S B A:Type} [Fintype S] [Fintype B]
lemma zOM:
    MeasurePreserving (fun (x:S × B → ℝ) s => toLp 2 (fun b => x (s,b)))
      (std (S × B)) (Measure.pi fun _:S => stdGaussian (EuclideanSpace ℝ B)):= by
  letI:IsProbabilityMeasure (std B):= by unfold std; infer_instance
  let q (x:S × B → ℝ) (s:S) (b:B):= x (s,b)
  have hq:Measurable q:= measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun b => measurable_pi_apply (s,b)
  let p (y:S → B → ℝ) (k:S × B):= y k.1 k.2
  have hp:Measurable p:= measurable_pi_iff.mpr fun k =>
    (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have hc:(Measure.pi (fun _:S => std B)).map p = std (S × B):= by
    refine (Measure.pi_eq fun E hE => ?_).symm
    rw [Measure.map_apply hp (MeasurableSet.pi Set.countable_univ (fun i _ => hE i))]
    have he:p ⁻¹' (Set.univ.pi E) = Set.univ.pi (fun s => Set.univ.pi (fun b => E (s,b))):= by
      ext y
      simp only [Set.mem_preimage,Set.mem_univ_pi,p,Prod.forall]
    rw [he,Measure.pi_pi,Fintype.prod_prod_type]
    simp only [std,Measure.pi_pi]
  have hqc:(std (S × B)).map q = Measure.pi (fun _:S => std B):= by
    rw [← hc,Measure.map_map hq hp]
    exact Measure.map_id
  have hLp:Measurable (fun x:B → ℝ => toLp 2 x):= (PiLp.continuous_toLp 2 _).measurable
  have hM:Measurable (fun (y:S → B → ℝ) s => toLp 2 (y s)):=
    measurable_pi_iff.mpr fun s => hLp.comp (measurable_pi_apply s)
  refine ⟨hM.comp hq,?_⟩
  change ((std (S × B)).map ((fun (y:S → B → ℝ) s => toLp 2 (y s)) ∘ q)) = _
  have hE:(std B).map (fun x:B → ℝ => toLp 2 x) = stdGaussian (EuclideanSpace ℝ B):=
    map_pi_eq_stdGaussian
  letI:IsProbabilityMeasure ((std B).map (fun x:B → ℝ => toLp 2 x)):= hE ▸ inferInstance
  rw [← Measure.map_map hM hq,hqc,Measure.pi_map_pi (fun _ => hLp.aemeasurable)]
  simp only [hE]
variable [Fintype A] [DecidableEq S] [DecidableEq B]
lemma zON (M:Matrix B A ℝ)
    (x:S × A → ℝ) (s:S) (b:B):
    ((zDp (S:= S) M) *ᵥ x) (s,b) = (M *ᵥ fun a => x (s,a)) b:= by
  classical
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [zDp,Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs
    simp [Ne.symm hs]
  · simp
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory WithLp Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) {m i:ℕ}
def zOO (m:ℕ) (s:Fin (N i)):Bool:= if s.val < m then false else true
def zOP {b c:Bool} (h:b = c):
    zNb b → zNb c:= h ▸ id
lemma zOQ {b c:Bool} (h:b = c):
    MeasurePreserving (zOP h) (zNd b) (zNd c):= by
  cases h
  exact MeasurePreserving.id _
lemma zOR (hm:m ≤ N i) (s:Fin m):
    zOO N m (Fin.castLE hm s) = false:= by
  simp [zOO,s.isLt]
lemma zOS (s:zJ8 N m i):
    zOO N m s.val = true:= by
  unfold zOO
  exact if_neg (Nat.not_lt_of_ge s.property)
def zOT (hm:m ≤ N i)
    (z:(Fin m → zAX) × (zJ8 N m i → EuclideanSpace ℝ zAX)):
      (s:Fin (N i)) → zNb (zOO N m s):=
  MeasurableEquiv.piCongrLeft (fun s => zNb (zOO N m s)) (zN8 N hm).symm
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun v => zNb (zOO N m ((zN8 N hm).symm v)))).symm
      ((fun s => zOP (zOR N hm s).symm (z.1 s)),
      (fun s => zOP (zOS N s).symm (z.2 s))))
lemma zOU (hm:m ≤ N i):
    MeasurePreserving (zOT N hm)
      ((Measure.pi fun _:Fin m => (zAa:Measure zAX)).prod
        (Measure.pi fun _:zJ8 N m i => stdGaussian (EuclideanSpace ℝ zAX)))
      (zNp (zOO N m)):= by
  let e:= zN8 N hm
  let X (s:Fin (N i)):= zNb (zOO N m s)
  let μ (s:Fin (N i)):= zNd (zOO N m s)
  let q:= measurePreserving_piCongrLeft (α:= X) μ e.symm
  let p:= measurePreserving_sumPiEquivProdPi_symm (fun v => μ (e.symm v))
  let hL:= measurePreserving_pi
    (fun _:Fin m => (zAa:Measure zAX))
    (fun s:Fin m => μ (e.symm (.inl s)))
    (fun s => zOQ (zOR N hm s).symm)
  let hR:= measurePreserving_pi
    (fun _:zJ8 N m i => stdGaussian (EuclideanSpace ℝ zAX))
    (fun s:zJ8 N m i => μ (e.symm (.inr s)))
    (fun s => zOQ (zOS N s).symm)
  exact q.comp (p.comp (hL.prod hR))
lemma zOV {b c:Bool} (h:b = c) (j k:Fin 3) (x:zNb b):
    zM4 c k (zNf c j (zOP h x)) =
      zM4 b k (zNf b j x):= by cases h; rfl
lemma zOW (hm:m ≤ N i)
    (z:(Fin m → zAX) × (zJ8 N m i → EuclideanSpace ℝ zAX))
    (s:Fin m):
    zOT N hm z (Fin.castLE hm s) =
      zOP (zOR N hm s).symm (z.1 s):= by
  unfold zOT
  change MeasurableEquiv.piCongrLeft _ (zN8 N hm).symm _
      ((zN8 N hm).symm (.inl s)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl
lemma zOX (hm:m ≤ N i)
    (z:(Fin m → zAX) × (zJ8 N m i → EuclideanSpace ℝ zAX))
    (s:zJ8 N m i):
    zOT N hm z (s.val) =
      zOP (zOS N s).symm (z.2 s):= by
  unfold zOT
  change MeasurableEquiv.piCongrLeft _ (zN8 N hm).symm _
      ((zN8 N hm).symm (.inr s)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl
end Green17.PhaseHaar
end
section
open MeasureTheory Matrix Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) {m i:ℕ}
def zOY (a:Fin m → zAX)
    (j:Fin 3) (h:Fin m → Fin 3):ℝ:=
  ∏ b,zAN (h b) ((a b).val j)
def zOZ (a:Fin m → zAX)
    (j:Fin 3) (x:zKK N i → ℝ) (s:Fin (N i)) (k:Fin 3):ℝ:=
  if hs:s.val < m then zAN k ((a ⟨s.val,hs⟩).val j) else
    if k = 0 then 1 else (((zDv (Fin (N i)) j)ᵀ *ᵥ x) (s,zNM k))
def zOa (a:Fin m → zAX)
    (j:Fin 3) (c:(Fin (N i) → Fin 3) → ℝ) (x:zKK N i → ℝ):ℝ:=
  ∑ w,c w * ∏ s,zOZ N a j x s (w s)
lemma zOb (hm:m ≤ N i)
    (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (H:∀m,ℕ → Fin m → Fin 3) (d:ℕ → ℕ)
    (hd:∀r i w,d r < zNL w → c r i w = 0) (r₀:ℕ)
    (r:(Fin m → Fin 3) → ℕ)
    (hc:∀h,c (r h) i = c r₀ i) (hh:∀h,H m (r h) = h)
    (a:Fin m → zAX) (j:Fin 3):
    zOa N a j (c r₀ i) =ᵐ[std (zKK N i)] fun x =>
      ∑ h,zOY a j h *
        zKW N (zN3 N c H d) m (r h) j i x:= by
  classical
  have hread:∀ᵐ x ∂std (zKK N i),∀h:Fin m → Fin 3,
      zKW N (zN3 N c H d) m (r h) j i x =
        ∑ w,zN1 N (c (r h)) (H m (r h)) i w * zNN w
          ((zKN N m i)ᵀ *ᵥ ((zDv (Fin (N i)) j)ᵀ *ᵥ x)):=
    ae_all_iff.2 (fun h => zN7 N c H d hd m (r h) i j)
  filter_upwards [hread] with x hx
  unfold zOa
  rw [zOC N hm (c r₀)]
  apply Finset.sum_congr rfl
  intro h _
  rw [hx h,hh h]
  congr 1
  · unfold zOY
    apply Finset.prod_congr rfl
    intro b _
    unfold zOZ
    have hb:(Fin.castLE hm b).val < m:= b.isLt
    rw [dif_pos hb]
    rfl
  · apply Finset.sum_congr rfl
    intro t _
    unfold zN1
    rw [hc h]
    congr 1
    unfold zNN
    apply Finset.prod_congr rfl
    intro b _
    unfold zOZ
    rw [dif_neg (Nat.not_lt_of_ge b.property)]
    rw [zOD]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory WithLp Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) {m i:ℕ}
def zOc (x:zKK N i → ℝ)
    (s:zJ8 N m i):EuclideanSpace ℝ zAX:=
  toLp 2 (fun b => x (s.val,b))
lemma zOd:
    MeasurePreserving (zOc N (m:= m) (i:= i))
      (std (zKK N i))
      (Measure.pi fun _:zJ8 N m i => stdGaussian (EuclideanSpace ℝ zAX)):= by
  let μ (_:Fin (N i)):= stdGaussian (EuclideanSpace ℝ zAX)
  let Q (s:Fin (N i)):= s ∈ zJ8 N m i
  let h:= measurePreserving_piEquivPiSubtypeProd μ Q
  let hF:= measurePreserving_fst (μ:= Measure.pi fun s:Subtype Q => μ s)
    (ν:= Measure.pi fun s:{s // ¬Q s} => μ s)
  exact (hF.comp h).comp zOM
lemma zOe {S:Type} [Fintype S] [DecidableEq S]
    (j k:Fin 3) (x:S × zAX → ℝ) (s:S):
    zM4 true k (zNf true j (toLp 2 (fun b => x (s,b)))) =
      if k = 0 then 1 else (((zDv S j)ᵀ *ᵥ x) (s,zNM k)):= by
  change zJn k
    (MeasurableEquiv.finTwoArrow
      (((zDY j)ᵀ) *ᵥ (fun b => x (s,b)))) = _
  rw [zDv,zDq,zON]
  fin_cases k <;> simp [zJn,zNM] <;> rfl
lemma zOf (hm:m ≤ N i)
    (a:Fin m → zAX) (x:zKK N i → ℝ)
    (j:Fin 3) (c:(Fin (N i) → Fin 3) → ℝ):
    zNo (zOO N m) j c
      (zOT N hm (a,zOc N x)) =
      zOa N a j c x:= by
  unfold zNo zNn zOa
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  obtain ⟨u,rfl⟩:= (zN8 N hm).symm.surjective s
  cases u with
  | inl s =>
    change zM4 (zOO N m (Fin.castLE hm s)) _
      (zNf _ j (zOT N hm _ (Fin.castLE hm s))) =
      zOZ N a j x (Fin.castLE hm s) (w (Fin.castLE hm s))
    rw [zOW,zOV]
    unfold zOZ
    have hs:(Fin.castLE hm s).val < m:= s.isLt
    rw [dif_pos hs]
    rfl
  | inr s =>
    change zM4 (zOO N m s.val) _
      (zNf _ j (zOT N hm _ s.val)) =
      zOZ N a j x s.val (w s.val)
    rw [zOX,zOV]
    unfold zOZ
    rw [dif_neg (Nat.not_lt_of_ge s.property)]
    exact zOe j (w s.val) x s.val
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
lemma zOg (b:Bool) (k:Fin 3):
    Measurable (zM4 b k):= by
  cases b
  · exact measurable_of_finite _
  · change Measurable (zJn k)
    unfold zJn
    split <;> split <;> fun_prop
lemma zOh {n:ℕ} (b:Fin n → Bool) (j:Fin 3)
    (c:(Fin n → Fin 3) → ℝ):
    Measurable (zNo b j c):= by
  unfold zNo zNn
  exact Finset.measurable_sum _ (fun w _ => measurable_const.mul
    (Finset.measurable_prod _ fun s _ =>
      (zOg (b s) (w s)).comp
        ((zNg (b s) j).comp (measurable_pi_apply s))))
variable (N:ℕ → ℕ) {m i:ℕ}
lemma zOi {J:Type} [Fintype J] (hm:m ≤ N i)
    (c:J → (Fin (N i) → Fin 3) → ℝ) (role:J → Fin 3) (β:J → ℝ) (t:ℝ):
    let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
    (∫ y,zAI t (∑ j,β j * zNo (zOO N m)
      (role j) (c j) y) ∂zNp (zOO N m)) =
    (∫ a,∫ x,zAI t (∑ j,β j * zOa N a (role j) (c j) x)
      ∂std (zKK N i) ∂μ):= by
  let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
  let ν:= std (zKK N i)
  letI:IsProbabilityMeasure ν:= by unfold ν std; infer_instance
  let p:= (zOU N hm).comp
    ((MeasurePreserving.id μ).prod (zOd N))
  let f:= fun y => zAI t (∑ j,β j * zNo (zOO N m)
    (role j) (c j) y)
  have hf:Measurable f:= by
    refine (show Continuous (zAI t) from by unfold zAI; fun_prop).measurable.comp ?_
    exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (zOh _ _ _))
  change (∫ y,f y ∂zNp (zOO N m)) = _
  rw [← p.map_eq,integral_map p.aemeasurable hf.aestronglyMeasurable]
  let g:= fun z:(Fin m → zAX) × (zKK N i → ℝ) =>
    f (zOT N hm (z.1,zOc N z.2))
  have hg:Integrable g (μ.prod ν):=
    (integrable_const (1:ℝ)).mono' (hf.comp p.measurable).aestronglyMeasurable
      (.of_forall fun z => (zAJ _ _).le)
  change (∫ z,g z ∂μ.prod ν) = _
  rw [integral_prod g hg]
  simp only [g,f,zOf]
  rfl
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.zAD
instance:IsProbabilityMeasure zM0:= by
  rw [← zNi 0]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
instance (b:Bool):IsProbabilityMeasure (zM2 b):= by
  cases b
  · exact inferInstanceAs (IsProbabilityMeasure zM0)
  · exact inferInstanceAs (IsProbabilityMeasure zJo)
variable {R:Type} [MeasurableSpace R] (γ:Measure R) [IsProbabilityMeasure γ]
abbrev zOl (R:Type) (b:Bool):= R × (ℕ → zMy b)
def zOm (b:Bool):Measure (zOl R b):=
  γ.prod (Measure.infinitePi fun _:ℕ => zM2 b)
instance (b:Bool):IsProbabilityMeasure (zOm γ b):= by
  unfold zOm
  infer_instance
def zOo (b:Bool) (n:ℕ)
    (a:(Fin n → Fin 3) → R → ℝ) (x:zOl R b):ℝ:=
  ∑ h,zM7 (fun _:Fin n => b) h (zAd n x.2) * a h x.1
lemma zOp (b:Bool) (n:ℕ):
    MeasurePreserving (fun x:zOl R b => (zAd n x.2,x.1))
      (zOm γ b) ((Measure.pi fun _:Fin n => zM2 b).prod γ):= by
  have hp:MeasurePreserving (zAd (B:= zMy b) n)
      (Measure.infinitePi fun _:ℕ => zM2 b)
      (Measure.pi fun _:Fin n => zM2 b):=
    ⟨zAf n,zAh _ n⟩
  exact (Measure.measurePreserving_swap (μ:= γ) (ν:= Measure.pi fun _:Fin n => zM2 b)).comp
    ((MeasurePreserving.id γ).prod hp)
set_option maxHeartbeats 600000 in
lemma zOq (b:Bool) (n:ℕ)
    (a:(Fin n → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ):
    MemLp (zOo b n a) 2 (zOm γ b):= by
  let σ:Measure (Fin n → zMy b):= Measure.pi fun _:Fin n => zM2 b
  let f (q:(Fin n → zMy b) × R):ℝ:=
    ∑ k,zM7 (fun _:Fin n => b) k q.1 * a k q.2
  have H:MemLp f 2 (σ.prod γ):=
    zNG σ γ (zM7 (fun _:Fin n => b)) a
      (zM9 (fun _:Fin n => b)) ha
  have hp:= zOp γ b n
  change MemLp (f ∘ (fun x:zOl R b => (zAd n x.2,x.1))) 2 (zOm γ b)
  exact H.comp_measurePreserving hp
lemma zOr (b:Bool) {m n:ℕ} (hm:m ≤ n)
    (a:(Fin m → Fin 3) → R → ℝ):
    zOo b m a = zOo b n (zOH hm a):= by
  funext x
  exact (zOL hm (zM4 b) (zNr b) a x.1 x.2).symm
lemma zOs {m n:ℕ} (hm:m ≤ n)
    (a:(Fin m → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ) (w:Fin n → Fin 3):
    MemLp (zOH hm a w) 2 γ:= by
  by_cases hw:w ∈ Set.range (zOE hm)
  · obtain ⟨p,rfl⟩:= hw
    rw [zOI]
    exact ha _
  · rw [zOJ hm a w hw]
    exact MemLp.zero
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology BigOperators RealInnerProductSpace
namespace Green17.SymmetricChaos
open Green17
variable {Ω J:Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (x:J → Ω →₂[μ] ℝ)
def zOt (ω:Ω):EuclideanSpace ℝ J:=
  toLp 2 (fun j => x j ω)
lemma zOu:AEMeasurable (zOt μ x) μ:=
  ((PiLp.continuous_toLp 2 _).measurable).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun j => (Lp.memLp (x j)).aestronglyMeasurable.aemeasurable)
def zOv:ProbabilityMeasure (EuclideanSpace ℝ J):=
  ⟨μ.map (zOt μ x),
    (Measure.isProbabilityMeasure_map_iff (zOu μ x)).mpr inferInstance⟩
lemma zOw:
    Integrable (fun z => ‖z‖^2) (zOv μ x:Measure (EuclideanSpace ℝ J)) ∧
    (∫ z,‖z‖ ^ 2 ∂(zOv μ x:Measure (EuclideanSpace ℝ J))) = ∑ j,‖x j‖^2:= by
  have hfun:(fun ω => ‖zOt μ x ω‖ ^ 2) = fun ω => ∑ j,(x j ω)^2:= by
    funext ω
    rw [PiLp.norm_sq_eq_of_L2]
    simp [zOt,Real.norm_eq_abs,sq_abs]
  have hi j:= (memLp_two_iff_integrable_sq (Lp.memLp (x j)).aestronglyMeasurable).mp (Lp.memLp (x j))
  change Integrable _ (μ.map (zOt μ x)) ∧
      (∫ z,‖z‖ ^ 2 ∂μ.map (zOt μ x)) = _
  constructor
  · apply (integrable_map_measure (by fun_prop) (zOu μ x)).2
    change Integrable (fun ω => ‖zOt μ x ω‖^2) μ
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map (zOu μ x) (by fun_prop),hfun,
      integral_finsetSum _ (fun j _ => hi j)]
    exact Finset.sum_congr rfl (fun j _ => (zGj (x j)).symm)
lemma zOx (t:EuclideanSpace ℝ J):
    charFun (zOv μ x:Measure (EuclideanSpace ℝ J)) t =
      ∫ ω,zAI 1 ((∑ j,(t j) • x j) ω) ∂μ:= by
  change charFun (μ.map (zOt μ x)) t = _
  rw [charFun_apply,integral_map (zOu μ x) (by fun_prop)]
  apply integral_congr_ae
  have he:= (Lp.coeFn_finsetSum Finset.univ (fun j => (t j) • x j)).trans
    (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (t j) (x j)))
  filter_upwards [he] with ω hw
  rw [hw]
  simp only [zOt,PiLp.inner_apply,Real.inner_apply,zAI,Complex.ofReal_one,one_mul]
  congr 2
  apply congrArg Complex.ofReal
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
lemma zOy {I Ω₀:Type} [MeasurableSpace Ω₀]
    {Ω:I → Type} [∀i,MeasurableSpace (Ω i)] (U:Filter I)
    (ν:∀i,ProbabilityMeasure (Ω i)) (ν₀:ProbabilityMeasure Ω₀)
    (f:∀i,J → Ω i →₂[(ν i:Measure (Ω i))] ℝ)
    (g:J → Ω₀ →₂[(ν₀:Measure Ω₀)] ℝ)
    (B:ℝ) (hB:0 ≤ B) (hBudget:∀i,(∑ j,‖f i j‖^2) ≤ B)
    (hP:∀c:J → ℝ,Tendsto
      (fun i => ∫ x,zAI 1 ((∑ j,c j • f i j) x) ∂(ν i:Measure (Ω i))) U
        (𝓝 (∫ x,zAI 1 ((∑ j,c j • g j) x) ∂(ν₀:Measure Ω₀)))):
    Tendsto (fun i => zOv (ν i:Measure (Ω i)) (f i)) U
      (𝓝 (zOv (ν₀:Measure Ω₀) g)):= by
  apply zGM
  · apply zGK _ B hB
    intro i
    obtain ⟨hi,he⟩:= zOw (ν i:Measure (Ω i)) (f i)
    exact ⟨hi,he.trans_le (hBudget i)⟩
  · intro t
    simp_rw [zOx]
    exact hP (fun j => t j)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.zAD Green17.SymmetricChaos
variable {R:Type} [MeasurableSpace R] (γ:Measure R) [IsProbabilityMeasure γ]
def zOz (b:Bool) (n:ℕ)
    (a:(Fin n → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ):
    (zOl R b) →₂[zOm γ b] ℝ:=
  (zOq γ b n a ha).toLp _
lemma zO0 (b:Bool) (n:ℕ)
    (a:(Fin n → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ):
    (zOz γ b n a ha:zOl R b → ℝ) =ᵐ[zOm γ b]
      zOo b n a:=
  (zOq γ b n a ha).coeFn_toLp
lemma zO1 (b:Bool) (n:ℕ)
    (a:(Fin n → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ):
    ‖zOz γ b n a ha‖^2 = ∑ h,∫ r,(a h r)^2 ∂γ:= by
  rw [zGj]
  calc
    _ = ∫ x,(zOo b n a x)^2 ∂zOm γ b:=
      integral_congr_ae ((zO0 γ b n a ha).fun_comp (fun x => x^2))
    _ = _:= by
      let p:= zOp γ b n
      let g (x:(Fin n → zMy b) × R):=
        (∑ h,zM7 (fun _:Fin n => b) h x.1 * a h x.2)^2
      have hg:AEStronglyMeasurable g ((Measure.pi fun _:Fin n => zM2 b).prod γ):=
        ((zNG _ _ _ _ (zM9 (fun _:Fin n => b)) ha).aestronglyMeasurable.pow 2)
      change (∫ x,g ((zAd n x.2),x.1) ∂zOm γ b) = _
      rw [← integral_map p.aemeasurable (p.map_eq.symm ▸ hg),p.map_eq]
      exact zMx _ γ _ a (zM9 _) ha (zM8 _)
lemma zO2 (b:Bool) {m n:ℕ} (hm:m ≤ n)
    (a:(Fin m → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ):
    zOz γ b m a ha =
      zOz γ b n (zOH hm a) (zOs γ hm a ha):= by
  apply Lp.ext
  apply (zO0 γ b m a ha).trans
  rw [zOr b hm a]
  exact (zO0 γ b n _ _).symm
lemma zO3 (b:Bool) (n:ℕ)
    (a c:(Fin n → Fin 3) → R → ℝ) (ha:∀h,MemLp (a h) 2 γ) (hc:∀h,MemLp (c h) 2 γ):
    zOz γ b n a ha - zOz γ b n c hc =
      zOz γ b n (fun h x => a h x - c h x) (fun h => (ha h).sub (hc h)):= by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (zOz γ b n a ha) (zOz γ b n c hc),
    zO0 γ b n a ha,zO0 γ b n c hc,zO0 γ b n
      (fun h x => a h x - c h x) (fun h => (ha h).sub (hc h))] with x hx hxa hxc hxd
  rw [hx]
  change zOz γ b n a ha x - zOz γ b n c hc x = _
  rw [hxa,hxc,hxd]
  unfold zOo
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
lemma zO4 (b b':Bool) {m n:ℕ} (hm:m ≤ n)
    (a:(Fin m → Fin 3) → R → ℝ) (c:(Fin n → Fin 3) → R → ℝ)
    (ha:∀h,MemLp (a h) 2 γ) (hc:∀h,MemLp (c h) 2 γ):
    dist (zOz γ b m a ha) (zOz γ b n c hc) =
      dist (zOz γ b' m a ha) (zOz γ b' n c hc):= by
  rw [zO2 γ b hm a ha,zO2 γ b' hm a ha]
  simp only [dist_eq_norm,zO3]
  have he (d:Bool):= zO1 γ d n
    (fun h x => zOH hm a h x - c h x)
    (fun h => (zOs γ hm a ha h).sub (hc h))
  have heq:= (he b).trans (he b').symm
  nlinarith [norm_nonneg (zOz γ b n
      (fun h x => zOH hm a h x - c h x)
      (fun h => (zOs γ hm a ha h).sub (hc h))),
    norm_nonneg (zOz γ b' n
      (fun h x => zOH hm a h x - c h x)
      (fun h => (zOs γ hm a ha h).sub (hc h)))]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.zAD Green17.SymmetricChaos
variable {R:Type} [MeasurableSpace R] (γ:Measure R) [IsProbabilityMeasure γ]
abbrev zO5 (m:ℕ):= zMf (ℝ × ℝ) m
def zO6 (b:Bool) (m:ℕ):
    Measure ((Fin m → zMy b) × (R × zO5 m)):=
  (Measure.pi fun _:Fin m => zM2 b).prod (γ.prod (zMg zJo m))
instance (b:Bool) (m:ℕ):IsProbabilityMeasure (zO6 γ b m):= by
  unfold zO6
  infer_instance
def zO8 (m:ℕ) (x:zOl R true):
    (Fin m → zMy true) × (R × zO5 m):=
  (zAd m x.2,(x.1,zAe m x.2))
lemma zO9 (m:ℕ):
    MeasurePreserving (zO8 (R:= R) m) (zOm γ true) (zO6 γ true m):= by
  let α:= Measure.pi (fun _:Fin m => zJo)
  let β:= zMg zJo m
  let h:= zMk zJo γ m
  let sw:= (Measure.measurePreserving_swap (μ:= γ) (ν:= α)).prod (MeasurePreserving.id β)
  exact (measurePreserving_prodAssoc α γ β).comp (sw.comp h)
def zPA (b:Bool) (m:ℕ)
    (c:(Fin m → Fin 3) → (R × zO5 m) → ℝ)
    (x:(Fin m → zMy b) × (R × zO5 m)):ℝ:=
  ∑ k,zM7 (fun _:Fin m => b) k x.1 * c k x.2
lemma zPB (b:Bool) (m:ℕ)
    (c:(Fin m → Fin 3) → (R × zO5 m) → ℝ)
    (hc:∀k,MemLp (c k) 2 (γ.prod (zMg zJo m))):
    MemLp (zPA b m c) 2 (zO6 γ b m):=
  zNG _ _ (zM7 (fun _:Fin m => b)) c (zM9 _) hc
def zPC (b:Bool) (m:ℕ)
    (c:(Fin m → Fin 3) → (R × zO5 m) → ℝ)
    (hc:∀k,MemLp (c k) 2 (γ.prod (zMg zJo m))):
    ((Fin m → zMy b) × (R × zO5 m)) →₂[zO6 γ b m] ℝ:=
  (zPB γ b m c hc).toLp _
lemma zPD (b:Bool) (m:ℕ)
    (c:(Fin m → Fin 3) → (R × zO5 m) → ℝ)
    (hc:∀k,MemLp (c k) 2 (γ.prod (zMg zJo m))):
    ‖zPC γ b m c hc‖^2 = ∑ h,∫ x,(c h x)^2 ∂(γ.prod (zMg zJo m)):= by
  rw [zGj]
  calc
    _ = ∫ x,(zPA b m c x)^2 ∂zO6 γ b m:=
      integral_congr_ae (((zPB γ b m c hc).coeFn_toLp).fun_comp fun x => x^2)
    _ = _:= zMx _ _ _ _ (zM9 _) hc (zM8 _)
lemma zPE (b b':Bool) (m:ℕ)
    (c:(Fin m → Fin 3) → (R × zO5 m) → ℝ)
    (hc:∀k,MemLp (c k) 2 (γ.prod (zMg zJo m))):
    ‖zPC γ b m c hc‖ = ‖zPC γ b' m c hc‖:= by
  have he:= (zPD γ b m c hc).trans (zPD γ b' m c hc).symm
  nlinarith [norm_nonneg (zPC γ b m c hc),norm_nonneg (zPC γ b' m c hc)]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
lemma zPF (γ:Measure (ℕ → ℝ)) [SFinite γ] (m:ℕ):
    MeasurePreserving (Prod.map id (zAe (B:= ℝ × ℝ) m)) (zOm γ true)
      (γ.prod (zMg zJo m)):= by
  let α:Measure (ℕ → ℝ × ℝ):= Measure.infinitePi (fun _:ℕ => zJo)
  change MeasurePreserving (Prod.map id (zAe (B:= ℝ × ℝ) m)) (γ.prod α) _
  letI:IsProbabilityMeasure α:= inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _:ℕ => zJo))
  have hp:MeasurePreserving (zAe (B:= ℝ × ℝ) m) α (zMg zJo m):=
    ⟨zAg m,rfl⟩
  exact (MeasurePreserving.id γ).prod hp
lemma zPG
    (ξ ν:Measure (ℕ → ℝ)) (r:ℕ → ℕ)
    (hr:MeasurePreserving (zKY r) ξ ν)
    (Z:(ℕ → ℝ) →₂[ν] ℝ)
    (γ:Measure (ℕ → ℝ)) [SFinite γ] (m:ℕ) (j:Fin 3)
    (hLaw:MeasurePreserving (zMR j) ξ (zOm γ true))
    (c:(ℕ → ℝ) × zO5 m → ℝ) (hc:Measurable c)
    (h:(Z:(ℕ → ℝ) → ℝ) ∘ zKY r =ᵐ[ξ] c ∘ zMn m j):
    MemLp c 2 (γ.prod (zMg zJo m)):= by
  have mp:MeasurePreserving (zMn m j) ξ (γ.prod (zMg zJo m)):=
    (zPF γ m).comp hLaw
  rw [← mp.map_eq]
  exact (memLp_map_measure_iff hc.aestronglyMeasurable mp.aemeasurable).2
    ((memLp_congr_ae h).mp ((Lp.memLp Z).comp_measurePreserving hr))
end Green17.PhaseHaar
end
section
open Filter
open scoped Topology
namespace Green17.PhaseHaar
lemma zPH {G T:Type} [PseudoMetricSpace G] [PseudoMetricSpace T]
    [CompleteSpace T] (g:ℕ → G) (x:ℕ → T) (f:G)
    (hg:Tendsto g atTop (𝓝 f))
    (he:∀n m,n ≤ m → dist (x n) (x m) = dist (g n) (g m)):
∃y:T,Tendsto x atTop (𝓝 y):= by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff] at *
  intro ε hε
  obtain ⟨N,hN⟩:= Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  refine ⟨N,fun n hn m hm => ?_⟩
  rcases le_total n m with h | h
  · rw [he n m h]
    exact hN n hn m hm
  · rw [dist_comm,he m n h]
    exact hN m hm n hn
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.zAD Green17.SymmetricChaos
variable {R:Type} [MeasurableSpace R]
variable (γ:Measure R) [IsProbabilityMeasure γ]
abbrev zPI (m:ℕ) (R:Type):=
  (Fin m → Fin 3) → (R × zO5 m) → ℝ
def zPJ {m:ℕ} (c:zPI m R)
    (h:Fin m → Fin 3) (z:R):ℝ:=
  ∫ y,c h (z,y) ∂zMg zJo m
lemma zPK {m:ℕ} (c:zPI m R)
    (hm:∀h,Measurable (c h))
    (hc:∀h,MemLp (c h) 2 (γ.prod (zMg zJo m))) (h:Fin m → Fin 3):
    MemLp (zPJ c h) 2 γ:=
  zNH γ (zMg zJo m) (c h) (hm h) (hc h)
lemma zPL (m:ℕ) (c:zPI m R)
    (hm:∀h,Measurable (c h))
    (hc:∀h,MemLp (c h) 2 (γ.prod (zMg zJo m)))
    (f:zOl R true → ℝ) (hf:MemLp f 2 (zOm γ true))
    (he:f =ᵐ[zOm γ true] zPA true m c ∘ zO8 m):
    (condExpL2 ℝ ℝ ((zMl (R:= R) (B:= ℝ × ℝ)).le m) (hf.toLp f):
        (zOl R true) →₂[zOm γ true] ℝ) =
      zOz γ true m (zPJ c) (zPK γ c hm hc):= by
  let μ:= zOm γ true
  let α:= Measure.pi (fun _:Fin m => zJo)
  let β:= zMg zJo m
  let read:= zMj (R:= R) (B:= ℝ × ℝ) m
  have hr:MeasurePreserving read μ ((γ.prod α).prod β):=
    zMk zJo γ m
  let s:= zM7 (fun _:Fin m => true)
  have hs (k):Measurable (s k):= by
    unfold s zM7
    exact Finset.measurable_prod _ fun i _ =>
      (zOg true (k i)).comp (measurable_pi_apply i)
  let F (z:(R × (Fin m → ℝ × ℝ)) × zO5 m):=
    ∑ k,s k z.1.2 * c k (z.1.1,z.2)
  let swap:= (Measure.measurePreserving_swap (μ:= γ) (ν:= α)).prod (MeasurePreserving.id β)
  let mp:= (measurePreserving_prodAssoc α γ β).comp swap
  have hFi:Integrable F ((γ.prod α).prod β):=
    ((zPB γ true m c hc).comp_measurePreserving mp).integrable one_le_two
  have H:= zNE μ γ α β read hr s c hs hm
    (fun k => (hc k).integrable one_le_two) hFi
  apply Lp.ext
  have hce:= hf.condExpL2_ae_eq_condExp (𝕜:= ℝ) ((zMl (R:= R) (B:= ℝ × ℝ)).le m)
  apply hce.trans
  have hfEq:f =ᵐ[μ] F ∘ read:= he
  refine (condExp_congr_ae hfEq).trans ?_
  exact H.trans (zO0 γ true m (zPJ c)
    (zPK γ c hm hc)).symm
lemma zPM
    (c:∀m,zPI m R) (hm:∀m h,Measurable (c m h))
    (hc:∀m h,MemLp (c m h) 2 (γ.prod (zMg zJo m)))
    (f:zOl R true → ℝ) (hf:Measurable f)
    (hL:MemLp f 2 (zOm γ true))
    (he:∀m,f =ᵐ[zOm γ true] zPA true m (c m) ∘ zO8 m):
∃Z:zOl R false →₂[zOm γ false] ℝ,
      Tendsto (fun m => zOz γ false m (zPJ (c m))
        (zPK γ (c m) (hm m) (hc m))) atTop (𝓝 Z) ∧
      Tendsto (fun m => zOz γ true m (zPJ (c m))
        (zPK γ (c m) (hm m) (hc m))) atTop (𝓝 (hL.toLp f)):= by
  let H:= zMl (R:= R) (B:= ℝ × ℝ)
  have h:= zNA (zOm γ true) H zMm
    f hf.stronglyMeasurable hL
  have hE (m:ℕ):= zPL γ m (c m) (hm m) (hc m) f hL (he m)
  simp_rw [H,hE] at h
  obtain ⟨Z,hZ⟩:= zPH _ _ _ h (fun n m hnm =>
    zO4 γ false true hnm _ _ _ _)
  exact ⟨Z,hZ,h⟩
end Green17.PhaseHaar
end
section
open MeasureTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
lemma zPN {A:Type} [Fintype A] [DecidableEq A] (v:A):
    (zBy (zJv v).val.ofLp:(A → ℝ) → ℝ)
      =ᵐ[std A] fun x => x v:= by
  let e:Fin 1 ↪ A:= ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
  have H:= zD0 (zJv v).val.ofLp
  filter_upwards [H] with x hx
  rw [hx]
  change chaos (Pi.single (e:Fin 1 → A) (1:ℝ)) x = _
  rw [zNK]
  simp [e]
  rfl
lemma zPO (N:ℕ → ℕ) (hN:∀i,0 < N i)
    (p:(ℕ × Fin 2) × Fin 3) (i:ℕ):
    (zKs N hN p i:(zKK N i → ℝ) → ℝ)
      =ᵐ[std (zKK N i)] fun x =>
        ((zDv (Fin (N i)) p.2)ᵀ *ᵥ x) (zKB N hN p.1.1 i,p.1.2):= by
  let f:= zHg (zDv (Fin (N i)) p.2)
    (zDw p.2)
  exact (Lp.coeFn_compMeasurePreserving _ f).trans
    (f.quasiMeasurePreserving.ae_eq_comp (zPN _))
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) {m i:ℕ}
def zPP
    (h:Fin m → Fin 3) (j:Fin 3) (x:zKK N i → ℝ):ℝ:=
  ∏ b,if h b = 0 then 1 else zKs N hN ((b.val,zNM (h b)),j) i x
def zPQ
    (j:Fin 3) (c:(Fin (N i) → Fin 3) → ℝ) (x:zKK N i → ℝ):ℝ:=
  ∑ v,c v * zNN v ((zDv (Fin (N i)) j)ᵀ *ᵥ x)
lemma zPR (hm:m ≤ N i)
    (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ)
    (H:∀m,ℕ → Fin m → Fin 3) (d:ℕ → ℕ)
    (hd:∀r i w,d r < zNL w → c r i w = 0) (r₀:ℕ)
    (r:(Fin m → Fin 3) → ℕ)
    (hc:∀h,c (r h) i = c r₀ i) (hh:∀h,H m (r h) = h) (j:Fin 3):
    zPQ N j (c r₀ i) =ᵐ[std (zKK N i)] fun x =>
      ∑ h,zPP N hN h j x *
        zKW N (zN3 N c H d) m (r h) j i x:= by
  classical
  have hread:∀ᵐ x ∂std (zKK N i),∀h:Fin m → Fin 3,
      zKW N (zN3 N c H d) m (r h) j i x =
        ∑ w,zN1 N (c (r h)) (H m (r h)) i w * zNN w
          ((zKN N m i)ᵀ *ᵥ ((zDv (Fin (N i)) j)ᵀ *ᵥ x)):=
    ae_all_iff.2 (fun h => zN7 N c H d hd m (r h) i j)
  have hraw:∀ᵐ x ∂std (zKK N i),∀(b:Fin m) (k:Fin 2),
      zKs N hN ((b.val,k),j) i x =
        ((zDv (Fin (N i)) j)ᵀ *ᵥ x) (Fin.castLE hm b,k):= by
    apply ae_all_iff.2
    intro b
    apply ae_all_iff.2
    intro k
    have he:zKB N hN b.val i = Fin.castLE hm b:= by
      rw [zKB,dif_pos (b.isLt.trans_le hm)]
      rfl
    filter_upwards [zPO N hN ((b.val,k),j) i] with x hx
    change zKs N hN ((b.val,k),j) i x =
      ((zDv (Fin (N i)) j)ᵀ *ᵥ x) (zKB N hN b.val i,k) at hx
    rwa [he] at hx
  filter_upwards [hread,hraw] with x hx hr
  let f (s:Fin (N i)) (k:Fin 3):= if k = 0 then 1 else
    ((zDv (Fin (N i)) j)ᵀ *ᵥ x) (s,zNM k)
  change (∑ v,c r₀ i v * ∏ s,f s (v s)) = _
  rw [zOC N hm (c r₀) f]
  apply Finset.sum_congr rfl
  intro h _
  rw [hx h,hh h]
  congr 1
  · unfold zPP f
    apply Finset.prod_congr rfl
    intro b _
    rw [hr b (zNM (h b))]
  · apply Finset.sum_congr rfl
    intro t _
    unfold zN1
    rw [hc h]
    congr 1
    unfold zNN f
    apply Finset.prod_congr rfl
    intro b _
    rw [zOD]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {I Ω₀ J A:Type} [MeasurableSpace Ω₀] [Fintype J] [DecidableEq J]
variable {Ω:I → Type} [∀i,MeasurableSpace (Ω i)]
variable (U:Filter I) (ν:∀i,ProbabilityMeasure (Ω i)) (ν₀:ProbabilityMeasure Ω₀)
variable (f:∀i,ℕ → Ω i →₂[(ν i:Measure (Ω i))] ℝ)
variable (g:ℕ → Ω₀ →₂[(ν₀:Measure Ω₀)] ℝ)
lemma zPS (e:J ↪ ℕ) (R:ℕ → ℝ) (hR:∀i j,‖f i j‖ ≤ R j)
    (h:∀(s:Finset ℕ) (c:ℕ → ℝ),Tendsto
      (fun i => ∫ x,zAI 1 ((∑ j ∈ s,c j • f i j) x) ∂(ν i:Measure (Ω i))) U
      (𝓝 (∫ x,zAI 1 ((∑ j ∈ s,c j • g j) x) ∂(ν₀:Measure Ω₀)))):
    Tendsto (fun i => zOv (ν i:Measure (Ω i)) (fun j => f i (e j))) U
      (𝓝 (zOv (ν₀:Measure Ω₀) (fun j => g (e j)))):= by
  classical
  refine zOy U ν ν₀ _ _ (∑ j:J,(R (e j))^2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
  · exact Finset.sum_le_sum fun j _ => by
      exact pow_le_pow_left₀ (norm_nonneg _) (hR i (e j)) 2
  · intro c
    let v:ℕ → ℝ:= Function.extend e c 0
    have hv:∀j,v (e j) = c j:= fun j => e.injective.extend_apply _ _ _
    have H:= h (Finset.univ.map e) v
    simp only [Finset.sum_map,hv] at H
    exact H
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
lemma zPT (e:J ↪ ℕ) (R:ℕ → ℝ)
    (hR:∀i j,‖f i j‖ ≤ R j)
    (h:∀(s:Finset ℕ) (c:ℕ → ℝ),Tendsto
      (fun i => ∫ x,zAI 1 ((∑ j ∈ s,c j • f i j) x) ∂(ν i:Measure (Ω i))) U
      (𝓝 (∫ x,zAI 1 ((∑ j ∈ s,c j • g j) x) ∂(ν₀:Measure Ω₀))))
    (μ:Measure A) [IsProbabilityMeasure μ] (φ:A → EuclideanSpace ℝ J →ᵇ ℂ):
    Tendsto (fun i => ∫ a,∫ x,φ a (zOt (ν i:Measure (Ω i))
      (fun j => f i (e j)) x) ∂(ν i:Measure (Ω i)) ∂μ) U
      (𝓝 (∫ a,∫ x,φ a (zOt (ν₀:Measure Ω₀)
        (fun j => g (e j)) x) ∂(ν₀:Measure Ω₀) ∂μ)):= by
  have hv:= zPS U ν ν₀ f g e R hR h
  simp_rw [integral_fintype (Integrable.of_finite:Integrable (fun a:A => ∫ x,
    φ a (zOt (ν₀:Measure Ω₀) (fun j => g (e j)) x) ∂(ν₀:Measure Ω₀)) μ)]
  have he (i:I):= integral_fintype (Integrable.of_finite:
      Integrable (fun a:A => ∫ x,φ a (zOt (ν i:Measure (Ω i))
        (fun j => f i (e j)) x) ∂(ν i:Measure (Ω i))) μ)
  simp_rw [he]
  apply tendsto_finsetSum
  intro a _
  apply Tendsto.const_smul
  have H:= (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hv (φ a)
  have hmap (i:I):
      (∫ x,φ a x ∂(zOv (ν i:Measure (Ω i)) (fun j => f i (e j)):Measure _)) =
      (∫ x,φ a (zOt (ν i:Measure (Ω i)) (fun j => f i (e j)) x) ∂(ν i:Measure (Ω i))):=
    integral_map (zOu _ _) (φ a).continuous.measurable.aestronglyMeasurable
  have hmap₀:
      (∫ x,φ a x ∂(zOv (ν₀:Measure Ω₀) (fun j => g (e j)):Measure _)) =
      (∫ x,φ a (zOt (ν₀:Measure Ω₀) (fun j => g (e j)) x) ∂(ν₀:Measure Ω₀)):=
    integral_map (zOu _ _) (φ a).continuous.measurable.aestronglyMeasurable
  simpa only [hmap,hmap₀] using H
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction BigOperators
namespace Green17.SymmetricChaos
lemma zPU {I E:Type}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (U:Filter I) [U.NeBot] (ν:I → ProbabilityMeasure E) (ν₀:ProbabilityMeasure E)
    (hv:Tendsto ν U (𝓝 ν₀)) (f:E → ℝ) (hf:Continuous f)
    (h₀:∀ᶠ i in U,f =ᵐ[(ν i:Measure E)] 0):f =ᵐ[(ν₀:Measure E)] 0:= by
  let F (x:E):= min |f x| 1
  have hF:Continuous F:= hf.abs.min continuous_const
  have hpos (x:E):0 ≤ F x:= le_min (abs_nonneg _) zero_le_one
  have hle (x:E):F x ≤ 1:= min_le_right _ _
  let g:E →ᵇ ℝ:= BoundedContinuousFunction.mkOfBound ⟨F,hF⟩ 2 (fun a b => by
    rw [Real.dist_eq]
    change |F a - F b| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hpos a),abs_of_nonneg (hpos b)]; linarith [hle a,hle b]))
  have hG:= (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hv g
  have hZ:(fun i => ∫ x,g x ∂(ν i:Measure E)) =ᶠ[U] fun _ => 0:= by
    filter_upwards [h₀] with i hi
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    change min |f x| 1 = 0
    rw [show f x = 0 from hx,abs_zero,min_eq_left zero_le_one]
  have hI:(∫ x,F x ∂(ν₀:Measure E)) = 0:=
    tendsto_nhds_unique (hG.congr' hZ) tendsto_const_nhds
  have hFi:Integrable F (ν₀:Measure E):=
    (integrable_const (1:ℝ)).mono' hF.measurable.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hpos x)]; exact hle x)
  have H:= (integral_eq_zero_iff_of_nonneg_ae (.of_forall hpos) hFi).1 hI
  filter_upwards [H] with x hx
  change min |f x| 1 = 0 at hx
  by_contra h
  exact (ne_of_gt (lt_min (abs_pos.mpr h) zero_lt_one)) hx
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.SymmetricChaos
variable {I Ω₀ J:Type} [MeasurableSpace Ω₀] [Fintype J] [DecidableEq J]
variable {Ω:I → Type} [∀i,MeasurableSpace (Ω i)]
variable (U:Filter I) (ν:∀i,ProbabilityMeasure (Ω i)) (ν₀:ProbabilityMeasure Ω₀)
variable (f:∀i,ℕ → Ω i →₂[(ν i:Measure (Ω i))] ℝ)
variable (g:ℕ → Ω₀ →₂[(ν₀:Measure Ω₀)] ℝ)
lemma zPV {M:Type} [AddCommMonoid M] [Module ℝ M]
    (e:J → ℕ) (γ:J → ℝ) (x:ℕ → M):
    (∑ j,γ j • x (e j)) = ∑ r ∈ Finset.univ.image e,
      (∑ j ∈ Finset.univ.filter (fun j => e j = r),γ j) • x r:= by
  classical
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t:= Finset.univ.image e) (fun j _ => Finset.mem_image_of_mem e (Finset.mem_univ j))
    (fun j => γ j • x (e j))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.1 hj).2]
lemma zPW (e:J → ℕ) (R:ℕ → ℝ) (hR:∀i j,‖f i j‖ ≤ R j)
    (h:∀(s:Finset ℕ) (c:ℕ → ℝ),Tendsto
      (fun i => ∫ x,zAI 1 ((∑ j ∈ s,c j • f i j) x) ∂(ν i:Measure (Ω i))) U
      (𝓝 (∫ x,zAI 1 ((∑ j ∈ s,c j • g j) x) ∂(ν₀:Measure Ω₀)))):
    Tendsto (fun i => zOv (ν i:Measure (Ω i)) (fun j => f i (e j))) U
      (𝓝 (zOv (ν₀:Measure Ω₀) (fun j => g (e j)))):= by
  classical
  refine zOy U ν ν₀ _ _ (∑ j:J,(R (e j))^2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
  · exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hR i (e j)) 2
  · intro γ
    simp_rw [zPV e γ]
    exact h (Finset.univ.image e) _
lemma zPX [U.NeBot] (e:J → ℕ)
    (R:ℕ → ℝ) (hR:∀i j,‖f i j‖ ≤ R j)
    (h:∀(s:Finset ℕ) (c:ℕ → ℝ),Tendsto
      (fun i => ∫ x,zAI 1 ((∑ j ∈ s,c j • f i j) x) ∂(ν i:Measure (Ω i))) U
      (𝓝 (∫ x,zAI 1 ((∑ j ∈ s,c j • g j) x) ∂(ν₀:Measure Ω₀))))
    (φ:EuclideanSpace ℝ J → ℝ) (hφ:Continuous φ)
    (he:∀ᶠ i in U,φ ∘ zOt (ν i:Measure (Ω i)) (fun j => f i (e j))
       =ᵐ[(ν i:Measure (Ω i))] 0):
    φ ∘ zOt (ν₀:Measure Ω₀) (fun j => g (e j)) =ᵐ[(ν₀:Measure Ω₀)] 0:= by
  have hv:= zPW U ν ν₀ f g e R hR h
  have hMeas:MeasurableSet {x | φ x = 0}:= measurableSet_eq_fun hφ.measurable measurable_const
  have H:= zPU U _ _ hv φ hφ (by
    filter_upwards [he] with i hi
    exact (ae_map_iff (zOu _ _) hMeas).2 hi)
  exact ae_of_ae_map (zOu _ _) H
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable {J:Type} [Fintype J]
variable {m:ℕ}
def zPY
    (role:J → Fin 3) (β:J → ℝ) (t:ℝ) (a:Fin m → zAX):
    EuclideanSpace ℝ (J × (Fin m → Fin 3)) →ᵇ ℂ:=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => zAI t
      (∑ j,β j * ∑ h,zOY a (role j) h * z (j,h)),
      by unfold zAI; fun_prop⟩ 2 (fun x y => by
        rw [dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        norm_num [zAJ])
variable (N:ℕ → ℕ)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ)
variable (H:∀m,ℕ → Fin m → Fin 3) (d:ℕ → ℕ)
set_option maxHeartbeats 1000000 in
lemma zPZ [DecidableEq J]
    (U:Ultrafilter ℕ) (hGrow:∀ᶠ i in (U:Filter ℕ),m ≤ N i)
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (R:ℕ → ℝ) (hR0:∀r,0 ≤ R r)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2)
    (q:ℕ → ℕ × ℕ × Fin 3) (ν:ProbabilityMeasure (ℕ → ℝ))
    (Z:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
    (hZ:∀(s:Finset ℕ) (γ:ℕ → ℝ),
      Tendsto (fun i => ∫ x,zAI 1
          ((∑ r ∈ s,γ r • zKW N (zN3 N c H d)
            (q r).1 (q r).2.1 (q r).2.2 i) x) ∂std (zKK N i)) (U:Filter ℕ)
        (𝓝 (∫ x,zAI 1 ((∑ r ∈ s,γ r • Z r) x) ∂(ν:Measure (ℕ → ℝ)))))
    (e:(J × (Fin m → Fin 3)) ↪ ℕ) (r:J → (Fin m → Fin 3) → ℕ)
    (base:J → ℕ) (role:J → Fin 3) (β:J → ℝ) (t:ℝ)
    (he:∀j h,q (e (j,h)) = (m,r j h,role j))
    (hc:∀j h i,c (r j h) i = c (base j) i) (hh:∀j h,H m (r j h) = h):
    let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
    Tendsto (fun i => ∫ a,∫ x,zAI t
      (∑ j,β j * zOa N a (role j) (c (base j) i) x)
      ∂std (zKK N i) ∂μ) (U:Filter ℕ)
      (𝓝 (∫ a,∫ x,zPY role β t a
        (zOt (ν:Measure (ℕ → ℝ)) (fun j => Z (e j)) x)
        ∂(ν:Measure (ℕ → ℝ)) ∂μ)):= by
  classical
  let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
  let τ (i:ℕ):ProbabilityMeasure (zKK N i → ℝ):= ⟨std _,by unfold std; infer_instance⟩
  let g i v:= zKW N (zN3 N c H d)
    (q v).1 (q v).2.1 (q v).2.2 i
  have hg (i v:ℕ):‖g i v‖ ≤ R (q v).2.1:= by
    unfold g zKW
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact zN5 N c H d R hR0 hR _ _ _
  have hW:= zPT (U:Filter ℕ) τ ν g Z e
    (fun v => R (q v).2.1) hg hZ μ (zPY role β t)
  apply hW.congr'
  filter_upwards [hGrow] with i hi
  apply integral_congr_ae
  filter_upwards [] with a
  apply integral_congr_ae
  have hp:= ae_all_iff.2 (fun j:J => zOb N hi c H d hd
    (base j) (r j) (fun h => hc j h i) (hh j) a (role j))
  filter_upwards [hp] with x hx
  change zAI t
    (∑ j,β j * ∑ h,zOY a (role j) h * g i (e (j,h)) x) = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  unfold g
  rw [he j h]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
def zPa {m:ℕ} (r:ℕ) (h:Fin m → Fin 3):ℕ:=
  Nat.pair r (Encodable.encode h)
def zPb (m r:ℕ):Fin m → Fin 3:=
  (Encodable.decode (α:= Fin m → Fin 3) (Nat.unpair r).2).getD (fun _ => 0)
lemma zPc {m:ℕ} (r:ℕ) (h:Fin m → Fin 3):
    (Nat.unpair (zPa r h)).1 = r:= by
  rw [zPa,Nat.unpair_pair]
lemma zPd {m:ℕ} (r:ℕ) (h:Fin m → Fin 3):
    zPb m (zPa r h) = h:= by
  rw [zPb,zPa,Nat.unpair_pair,Encodable.encodek]
  rfl
def zPe (v:ℕ):ℕ × ℕ × Fin 3:=
  (Encodable.decode (α:= ℕ × ℕ × Fin 3) v).getD (0,0,0)
def zPf {J:Type} {m:ℕ} (g:J ↪ ℕ × Fin 3):
    (J × (Fin m → Fin 3)) ↪ ℕ where
  toFun a:= Encodable.encode (m,zPa (g a.1).1 a.2,(g a.1).2)
  inj':= by
    rintro ⟨a,h⟩ ⟨b,t⟩ he
    have H:= Encodable.encode_injective he
    have hr:= congrArg (fun v:ℕ × ℕ × Fin 3 => v.2.1) H
    have hj:g a = g b:= Prod.ext
      (by simpa only [zPc] using congrArg (fun x => (Nat.unpair x).1) hr)
      (congrArg (fun v:ℕ × ℕ × Fin 3 => v.2.2) H)
    have ht:h = t:= by
      simpa only [zPd] using congrArg (zPb m) hr
    exact Prod.ext (g.injective hj) ht
lemma zPg {J:Type} {m:ℕ} (g:J ↪ ℕ × Fin 3)
    (j:J) (h:Fin m → Fin 3):
    zPe (zPf g (j,h)) =
      (m,zPa (g j).1 h,(g j).2):= by
  unfold zPe zPf
  change (Encodable.decode (Encodable.encode (m,zPa (g j).1 h,(g j).2))).getD _ = _
  rw [Encodable.encodek]
  rfl
end Green17.PhaseHaar
end
section
open Filter MeasureTheory WithLp
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
def zPh (r:ℕ):zKr:=
  (Encodable.decode (α:= zKr) r).getD (.inl (0,0,0))
lemma zPi (v:zKr):
    zPh (Encodable.encode v) = v:= by
  rw [zPh,Encodable.encodek]
  rfl
abbrev zPj (m:ℕ):= Unit ⊕ ((Fin m → Fin 3) ⊕ (Fin m × Fin 2))
def zPk (m:ℕ) (z:EuclideanSpace ℝ (zPj m)):ℝ:=
  z (.inl ()) -
    ∑ h:Fin m → Fin 3,
      (∏ b,if h b = 0 then 1 else z (.inr (.inr (b,zNM (h b))))) *
      z (.inr (.inl h))
lemma zPl (m:ℕ):Continuous (zPk m):= by
  unfold zPk
  refine (show Continuous (fun z:EuclideanSpace ℝ (zPj m) => z (.inl ())) from by fun_prop).sub
    (continuous_finsetSum _ (fun h _ => (continuous_finsetProd _ (fun b _ => ?_)).mul (by fun_prop)))
  by_cases hb:h b = 0
  · simpa only [if_pos hb] using (continuous_const:Continuous (fun _:EuclideanSpace ℝ (zPj m) => (1:ℝ)))
  · simp only [if_neg hb]
    fun_prop
def zPm (m r:ℕ) (j:Fin 3):zPj m → ℕ
  | .inl _ => Encodable.encode (α:= zKr)
      (.inl (0,zPa r (fun _:Fin 0 => 0),j))
  | .inr (.inl h) => Encodable.encode (α:= zKr)
      (.inl (m,zPa r h,j))
  | .inr (.inr (b,k)) => Encodable.encode (α:= zKr) (.inr ((b.val,k),j))
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ)
def zPn (q:ℕ) (i:ℕ):
    (zKK N i → ℝ) →₂[std (zKK N i)] ℝ:=
  zKt N hN
    (zN3 N (fun r => c (Nat.unpair r).1) zPb
      (fun r => d (Nat.unpair r).1)) (zPh q) i
lemma zPo (m r:ℕ) (j:Fin 3) (i:ℕ)
    (hm:m ≤ N i) (hd:∀r i w,d r < zNL w → c r i w = 0):
    (fun x => zPk m
      (zOt (std (zKK N i))
        (fun a => zPn N hN c d (zPm m r j a) i) x))
      =ᵐ[std (zKK N i)] 0:= by
  let c' (r:ℕ):= c (Nat.unpair r).1
  let d' (r:ℕ):= d (Nat.unpair r).1
  have h0:= zPR N hN (Nat.zero_le (N i)) c'
    zPb d' (fun r i w => hd _ _ _) (zPa r (fun _:Fin 0 => 0))
    (zPa r) (fun h => by simp only [c',zPc])
    (fun h => zPd r h) j
  have hM:= zPR N hN hm c'
    zPb d' (fun r i w => hd _ _ _) (zPa r (fun _:Fin 0 => 0))
    (zPa r) (fun h => by simp only [c',zPc])
    (fun h => zPd r h) j
  filter_upwards [h0,hM] with x h0x hMx
  unfold zPk zOt
  change _ - _ = 0
  rw [sub_eq_zero]
  have hf:(∑ h:Fin 0 → Fin 3,zPP N hN h j x *
        zKW N (zN3 N c' zPb d')
          0 (zPa r h) j i x) =
      zKW N (zN3 N c' zPb d')
        0 (zPa r (fun _:Fin 0 => 0)) j i x:= by
    rw [Fintype.sum_unique]
    unfold zPP
    rw [show (Finset.univ:Finset (Fin 0)) = ∅ by exact Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    congr 4
    exact Subsingleton.elim _ _
  rw [hf] at h0x
  change zPn N hN c d _ i x =
    ∑ h:Fin m → Fin 3,
      (∏ b,if h b = 0 then 1 else zPn N hN c d _ i x) *
        zPn N hN c d _ i x
  simp only [zPn,zPm,zPi,
    zKt]
  exact h0x.symm.trans hMx
end Green17.PhaseHaar
end
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ)
lemma zPp (p:(ℕ × Fin 2) × Fin 3) (i:ℕ):
    ‖zKs N hN p i‖ ≤ 1:= by
  unfold zKs
  rw [LinearIsometry.norm_map]
  apply (zB0 _).trans
  rw [zCW]
  change Real.sqrt (Nat.factorial 1:ℝ) *
    ‖zJv (zKB N hN p.1.1 i,p.1.2)‖ ≤ 1
  rw [zJw]
  norm_num
end Green17.PhaseHaar
end
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ)
set_option maxHeartbeats 1000000 in
include hwk in
lemma zPq
    (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop) (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (R:ℕ → ℝ) (hR0:∀r,0 ≤ R r)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2):
∃(F:∀m,ℕ → zG9 U (zKI N m))
      (ν:ProbabilityMeasure (ℕ → ℝ))
      (Z:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)),
      let b (m:ℕ):= fun a => zKP N U m (F m a)
      zKF N hN U (fun _ => ℕ) (fun m => zIi U (zKJ N) (b m))
        (fun m => zIj U (zKJ N) (b m)) ν ∧
      (∀r,Z r ∈ Set.range (zIf (zKu (zPh r))
        (ν:Measure (ℕ → ℝ)))) ∧
      (∀r p,zPh r = .inr p → (Z r:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))]
        (fun x => x (zKn p))) ∧
      (∀m r j,(fun x => zPk m
        (zOt (ν:Measure (ℕ → ℝ)) (fun a => Z (zPm m r j a)) x))
          =ᵐ[(ν:Measure (ℕ → ℝ))] 0) ∧
      (∀m r,∃f:(ℕ → ℝ) → ℝ,Measurable f ∧∀j:Fin 3,
        ((Z (Encodable.encode (α:= zKr) (.inl (m,r,j)))):(ℕ → ℝ) → ℝ)
          =ᵐ[(ν:Measure (ℕ → ℝ))] f ∘ zK4 j) ∧
∀(s:Finset ℕ) (γ:ℕ → ℝ) (t:ℝ),
        Tendsto (fun i => ∫ x,zAI t ((∑ r ∈ s,γ r • zPn N hN c d r i) x)
          ∂std (zKK N i)) (U:Filter ℕ)
          (𝓝 (∫ x,zAI t ((∑ r ∈ s,γ r • Z r) x) ∂(ν:Measure (ℕ → ℝ)))):= by
  classical
  let c' (r:ℕ):= c (Nat.unpair r).1
  let d' (r:ℕ):= d (Nat.unpair r).1
  let R' (r:ℕ):= R (Nat.unpair r).1
  let X:= zN3 N c' zPb d'
  obtain ⟨F,ν,Z,hν,hS,hRaw,⟨v,hv,hvLim⟩,hW⟩:= zKv N hN U X hU
    (zN4 N c' zPb d') (fun _ r => R' r)
    (fun m r i => zN5 N c' zPb d' R'
      (fun r => hR0 _) (fun r i => hR _ i) m r i) zPh
  refine ⟨F,ν,Z,hν,hS,hRaw,?_,?_,hW⟩
  rotate_left
  · intro m r
    let e (j:Fin 3):= Encodable.encode (α:= zKr) (.inl (m,r,j))
    obtain ⟨p,hp⟩:= zK6 N hN U hU F ν hν m r (fun j => v (e j))
      (fun j => Z (e j)) (fun j a => hv (e j) (m,r,j) (zPi _) a)
      (fun j => hvLim (e j))
    have hf:= (Lp.memLp p).aestronglyMeasurable.aemeasurable
    refine ⟨hf.mk p,hf.measurable_mk,fun j => ?_⟩
    let mp:= zK5 N hN U hU F ν hν j
    change (Z (e j):(ℕ → ℝ) → ℝ) =ᵐ[_] _
    rw [hp]
    exact (Lp.coeFn_compMeasurePreserving p mp).trans (mp.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk)
  intro m r j
  let νi (i:ℕ):ProbabilityMeasure (zKK N i → ℝ):= ⟨std _,by unfold std; infer_instance⟩
  let f (i z:ℕ):= zPn N hN c d z i
  let E (z:ℕ):= match zPh z with | .inl p => R' p.2.1 | .inr _ => 1
  have hE (i z:ℕ):‖f i z‖ ≤ E z:= by
    unfold f zPn E
    cases zPh z with
    | inl p =>
      change ‖zKW N X p.1 p.2.1 p.2.2 i‖ ≤ R' p.2.1
      unfold zKW
      rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
      exact zN5 N c' zPb d' R'
        (fun r => hR0 _) (fun r i => hR _ i) _ _ _
    | inr p => exact zPp N hN p i
  apply zPX (U:Filter ℕ) νi ν f Z (zPm m r j) E hE
    (fun s γ => hW s γ 1) (zPk m) (zPl m)
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  exact zPo N hN c d m r j i hi hd
end Green17.PhaseHaar
end
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.zAD Green17.SymmetricChaos
def zPr {m:ℕ} (r:ℕ) (h:Fin m → Fin 3) (j:Fin 3):ℕ:=
  Encodable.encode (α:= zKr) (.inl (m,zPa r h,j))
def zPs
    (c:∀m,zPI m (ℕ → ℝ)) (x:zOl (ℕ → ℝ) true):ℝ:=
  c 0 (fun _ => 0) (x.1,zAe 0 x.2)
lemma zPt (x:ℕ → ℝ) (p:(ℕ × Fin 2) × Fin 3):
    zKY zLd x (zKn p) =
      if p.1.2 = 0 then (zMM p.2 x p.1.1).1 else (zMM p.2 x p.1.1).2:= by
  rcases p with ⟨⟨r,k⟩,j⟩
  unfold zKY zKn
  rw [zLe]
  fin_cases k <;> rfl
variable (ξ ν:ProbabilityMeasure (ℕ → ℝ))
variable (γ:Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
variable (hR:MeasurePreserving (zKY zLd)
  (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)))
variable (hLaw:∀j,MeasurePreserving (zMR j)
  (ξ:Measure (ℕ → ℝ)) (zOm γ true))
variable (Z:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
include hR hLaw in
set_option maxHeartbeats 1000000 in
lemma zPu
    (r:ℕ) (c:∀m,zPI m (ℕ → ℝ))
    (hC:∀m h,Measurable (c m h))
    (hCoeff:∀m h j,
      ((Z (zPr r h j)):(ℕ → ℝ) → ℝ) ∘ zKY zLd
        =ᵐ[(ξ:Measure (ℕ → ℝ))] c m h ∘ zMn m j)
    (hRaw:∀q p,zPh q = .inr p →
      (Z q:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] fun x => x (zKn p))
    (hCo:∀m j,(fun x => zPk m
      (zOt (ν:Measure (ℕ → ℝ)) (fun a => Z (zPm m r j a)) x))
        =ᵐ[(ν:Measure (ℕ → ℝ))] 0):
    (∀m h,MemLp (c m h) 2 (γ.prod (zMg zJo m))) ∧
    Measurable (zPs c) ∧ MemLp (zPs c) 2 (zOm γ true) ∧
∀m,zPs c =ᵐ[zOm γ true]
      zPA true m (c m) ∘ zO8 m:= by
  have hcL (m) (h:Fin m → Fin 3):= zPG
    (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)) zLd hR
    (Z (zPr r h 0)) γ m 0 (hLaw 0) (c m h) (hC m h) (hCoeff m h 0)
  let f:= zPs c
  have hf:Measurable f:= (hC 0 (fun _ => 0)).comp
    (measurable_id.prodMap (zAg 0))
  have hLp:MemLp f 2 (zOm γ true):=
    (hcL 0 (fun _ => 0)).comp_measurePreserving (zPF γ 0)
  refine ⟨hcL,hf,hLp,fun m => ?_⟩
  let t:= zPA true m (c m) ∘ zO8 m
  have ht:Measurable t:= by
    let B:= (Fin m → zMy true) × ((ℕ → ℝ) × zO5 m)
    have Hb:Measurable (zPA true m (c m):B → ℝ):= by
      unfold zPA zM7
      exact Finset.measurable_sum _ (fun k _ => (Finset.measurable_prod _ fun i _ =>
        (zOg true (k i)).comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((hC m k).comp measurable_snd))
    exact Hb.comp (zO9 γ m).measurable
  have hFP:= hCoeff 0 (fun _ => 0) 0
  have hCP:= ae_all_iff.2 (fun h => hCoeff m h 0)
  have hRP:∀ᵐ x ∂(ξ:Measure (ℕ → ℝ)),∀(b:Fin m) (k:Fin 2),
      Z (zPm m r 0 (.inr (.inr (b,k)))) (zKY zLd x) =
        if k = 0 then (zMM 0 x b.val).1 else (zMM 0 x b.val).2:= by
    apply ae_all_iff.2
    intro b
    apply ae_all_iff.2
    intro k
    have H:= hR.quasiMeasurePreserving.ae_eq_comp
      (hRaw (zPm m r 0 (.inr (.inr (b,k)))) ((b.val,k),0) (zPi _))
    filter_upwards [H] with x hx
    exact hx.trans (zPt x _)
  have hWeak:= hR.quasiMeasurePreserving.ae_eq_comp (hCo m 0)
  have hAe:(f ∘ zMR 0) =ᵐ[(ξ:Measure (ℕ → ℝ))] t ∘ zMR 0:= by
    filter_upwards [hFP,hCP,hRP,hWeak] with x hFx hCx hRx hx
    change zPk m
      (zOt (ν:Measure (ℕ → ℝ)) (fun a => Z (zPm m r 0 a))
        (zKY zLd x)) = 0 at hx
    unfold zPk zOt at hx
    have he:= sub_eq_zero.mp hx
    change f (zMR 0 x) = t (zMR 0 x)
    change (Z (zPr r (fun _:Fin 0 => 0) 0) (zKY zLd x)) =
      (∑ h:Fin m → Fin 3,(∏ b,if h b = 0 then 1 else
        Z (zPm m r 0 (.inr (.inr (b,zNM (h b)))))
          (zKY zLd x)) *
        Z (zPr r h 0) (zKY zLd x)) at he
    have hF':Z (zPr r (fun _:Fin 0 => 0) 0)
        (zKY zLd x) = f (zMR 0 x):= hFx
    rw [hF'] at he
    rw [he]
    unfold t zPA zM7
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro h _
    have h':Z (zPr r h 0) (zKY zLd x) =
        c m h (zMn m 0 x):= hCx h
    rw [h']
    congr 1
    apply Finset.prod_congr rfl
    intro b _
    rw [hRx b (zNM (h b))]
    change (if h b = 0 then 1 else if zNM (h b) = 0 then
      (zMM 0 x b.val).1 else (zMM 0 x b.val).2) =
      zJn (h b) (zMM 0 x b.val)
    generalize h b = k
    fin_cases k <;> simp [zJn,zNM]
  have H:= (ae_map_iff (hLaw 0).aemeasurable (measurableSet_eq_fun hf ht)).2 hAe
  rwa [(hLaw 0).map_eq] at H
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
abbrev zPv:= (ℕ → ℝ) × (ℕ → zAX)
abbrev zPw (b:Bool):= zOl (ℕ → ℝ) b
def zPx (j:Fin 3) (x:zPv):zPw false:=
  (zMP j x.1,zAp j x.2)
def zPy (m:ℕ) (j:Fin 3) (x:zPv):
    (Fin m → Fin 3) × ((ℕ → ℝ) × zO5 m):=
  (zAd m (zAp j x.2),zMn m j x.1)
variable (ξ γ:Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
lemma zPz (j:Fin 3):
    MeasurePreserving (zAp j) zAr
      (Measure.infinitePi fun _:ℕ => zM0):= by
  have h:zAm = zM0:= zNi 0
  simpa only [zAs,h] using zAv j
lemma zP0 (j:Fin 3)
    (hLaw:MeasurePreserving (zMR j) ξ (zOm γ true)):
    MeasurePreserving (zPx j) (ξ.prod zAr) (zOm γ false):=
  ((measurePreserving_fst (μ:= γ)
    (ν:= Measure.infinitePi fun _:ℕ => zJo)).comp hLaw).prod (zPz j)
lemma zP1 (m:ℕ) (j:Fin 3)
    (hLaw:MeasurePreserving (zMR j) ξ (zOm γ true)):
    MeasurePreserving (zPy m j) (ξ.prod zAr) (zO6 γ false m):= by
  let α:= Measure.pi (fun _:Fin m => zM0)
  let β:= γ.prod (zMg zJo m)
  have hP:MeasurePreserving (zAd (B:= Fin 3) m)
      (Measure.infinitePi fun _:ℕ => zM0) α:=
    ⟨zAf m,zAh _ m⟩
  let t:= (zPF γ m).comp hLaw
  exact (Measure.measurePreserving_swap (μ:= β) (ν:= α)).comp
    (t.prod (hP.comp (zPz j)))
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
variable (γ:Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
def zP2 {m:ℕ} (c:zPI m (ℕ → ℝ)):
    zPI m (ℕ → ℝ):=
  fun k z => c k z - zPJ c k z.1
lemma zP3 {m:ℕ} (c:zPI m (ℕ → ℝ))
    (hm:∀h,Measurable (c h))
    (hc:∀h,MemLp (c h) 2 (γ.prod (zMg zJo m))) (h:Fin m → Fin 3):
    MemLp (zP2 c h) 2 (γ.prod (zMg zJo m)):=
  (hc h).sub ((zPK γ c hm hc h).comp_measurePreserving
    (measurePreserving_fst (μ:= γ) (ν:= zMg zJo m)))
lemma zP4 (b:Bool) (m:ℕ)
    (c:zPI m (ℕ → ℝ))
    (q:(Fin m → zMy b) × ((ℕ → ℝ) × zO5 m)):
    zPA b m (zP2 c) q = zPA b m c q -
      ∑ k,zM7 (fun _:Fin m => b) k q.1 * zPJ c k q.2.1:= by
  unfold zPA zP2
  simp_rw [mul_sub,Finset.sum_sub_distrib]
lemma zP5 (m:ℕ)
    (c:zPI m (ℕ → ℝ))
    (hm:∀h,Measurable (c h))
    (hc:∀h,MemLp (c h) 2 (γ.prod (zMg zJo m)))
    (f:zPw true → ℝ) (hf:MemLp f 2 (zOm γ true))
    (he:f =ᵐ[zOm γ true] zPA true m c ∘ zO8 m):
    ‖zPC γ false m (zP2 c) (zP3 γ c hm hc)‖ =
      ‖hf.toLp f - zOz γ true m (zPJ c)
        (zPK γ c hm hc)‖:= by
  rw [zPE γ false true]
  let g:= zPC γ true m (zP2 c) (zP3 γ c hm hc)
  let h:= zOz γ true m (zPJ c) (zPK γ c hm hc)
  let r:= zO8 (R:= ℕ → ℝ) m
  let p:= zO9 γ m
  let T:
      (((Fin m → zMy true) × ((ℕ → ℝ) × zO5 m)) →₂[zO6 γ true m] ℝ) →ₗᵢ[ℝ]
        (zPw true →₂[zOm γ true] ℝ):= Lp.compMeasurePreservingₗᵢ ℝ r p
  have hg:T g = hf.toLp f - h:= by
    apply Lp.ext
    have h1:= Lp.coeFn_compMeasurePreserving g p
    have h2:= p.quasiMeasurePreserving.ae_eq_comp
      (zPB γ true m (zP2 c) (zP3 γ c hm hc)).coeFn_toLp
    filter_upwards [h1.trans h2,Lp.coeFn_sub (hf.toLp f) h,hf.coeFn_toLp,
      zO0 γ true m _ _,he] with x hx hs hxf hh hfe
    change Lp.compMeasurePreserving (zO8 m) p g x = _
    rw [hx,hs]
    change zPA true m (zP2 c) (r x) = (hf.toLp f) x - h x
    rw [hxf,hh,hfe,zP4]
    rfl
  change ‖g‖ = ‖hf.toLp f - h‖
  rw [← hg]
  exact (T.norm_map g).symm
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.zAD Green17.SymmetricChaos
variable (ξ γ:Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
variable (j:Fin 3) (hj:MeasurePreserving (zMR j) ξ (zOm γ true))
def zP6 (m:ℕ) (c:zPI m (ℕ → ℝ))
    (hc:∀k,MemLp (c k) 2 (γ.prod (zMg zJo m))):
    zPv →₂[ξ.prod zAr] ℝ:=
  Lp.compMeasurePreserving (zPy m j)
    (zP1 ξ γ m j hj) (zPC γ false m c hc)
def zP7:
    (zPw false →₂[zOm γ false] ℝ) →ₗᵢ[ℝ]
      (zPv →₂[ξ.prod zAr] ℝ):=
  Lp.compMeasurePreservingₗᵢ ℝ (zPx j)
    (zP0 ξ γ j hj)
lemma zP8 (m:ℕ)
    (c:zPI m (ℕ → ℝ))
    (hc:∀k,MemLp (c k) 2 (γ.prod (zMg zJo m))):
    (zP6 ξ γ j hj m c hc:zPv → ℝ) =ᵐ[ξ.prod zAr]
      zPA false m c ∘ zPy m j:= by
  let mp:= zP1 ξ γ m j hj
  exact (Lp.coeFn_compMeasurePreserving (zPC γ false m c hc) mp).trans
    (mp.quasiMeasurePreserving.ae_eq_comp (zPB γ false m c hc).coeFn_toLp)
lemma zP9 (m:ℕ) (c:zPI m (ℕ → ℝ))
    (hm:∀h,Measurable (c h))
    (hc:∀h,MemLp (c h) 2 (γ.prod (zMg zJo m)))
    (f:zPw true → ℝ) (hf:MemLp f 2 (zOm γ true))
    (he:f =ᵐ[zOm γ true] zPA true m c ∘ zO8 m):
    ‖zP6 ξ γ j hj m c hc -
      zP7 ξ γ j hj (zOz γ false m (zPJ c)
        (zPK γ c hm hc))‖ =
      ‖hf.toLp f - zOz γ true m (zPJ c)
        (zPK γ c hm hc)‖:= by
  let p:= zP6 ξ γ j hj m c hc
  let q:= zP7 ξ γ j hj (zOz γ false m (zPJ c)
      (zPK γ c hm hc))
  let k:= zP6 ξ γ j hj m (zP2 c) (zP3 γ c hm hc)
  have hk:p - q = k:= by
    apply Lp.ext
    have hp:= zP8 ξ γ j hj m c hc
    have hk:= zP8 ξ γ j hj m (zP2 c) (zP3 γ c hm hc)
    let Q:= zOz γ false m (zPJ c)
      (zPK γ c hm hc)
    let mp:= zP0 ξ γ j hj
    have hq:= (Lp.coeFn_compMeasurePreserving Q mp).trans
      (mp.quasiMeasurePreserving.ae_eq_comp (zO0 γ false m _ _))
    filter_upwards [Lp.coeFn_sub p q,hp,hk,hq] with x hx hpx hkx hqx
    rw [hx]
    change zP6 ξ γ j hj m c hc x - q x =
      zP6 ξ γ j hj m (zP2 c) (zP3 γ c hm hc) x
    rw [hpx,hkx]
    change q x = _ at hqx
    rw [hqx]
    simp only [Function.comp_apply,zP4]
    rfl
  change ‖p-q‖ = _
  rw [hk]
  unfold k zP6
  rw [Lp.norm_compMeasurePreserving]
  exact zP5 γ m c hm hc f hf he
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
variable (ξ γ:Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
variable (H:∀j,MeasurePreserving (zMR j) ξ (zOm γ true))
include H in
lemma zQA
    (c:∀m,zPI m (ℕ → ℝ)) (hm:∀m h,Measurable (c m h))
    (hc:∀m h,MemLp (c m h) 2 (γ.prod (zMg zJo m)))
    (f:zPw true → ℝ) (hf:Measurable f) (hL:MemLp f 2 (zOm γ true))
    (he:∀m,f =ᵐ[zOm γ true] zPA true m (c m) ∘ zO8 m):
∃z:zPw false →₂[zOm γ false] ℝ,∀j,
      Tendsto (fun m => zP6 ξ γ j (H j) m (c m) (hc m))
        atTop (𝓝 (zP7 ξ γ j (H j) z)):= by
  obtain ⟨z,hF,hG⟩:= zPM γ c hm hc f hf hL he
  refine ⟨z,fun j => ?_⟩
  let T:= zP7 ξ γ j (H j)
  let G m:= zOz γ true m (zPJ (c m))
    (zPK γ (c m) (hm m) (hc m))
  let A m:= T (zOz γ false m (zPJ (c m))
    (zPK γ (c m) (hm m) (hc m)))
  let V m:= zP6 ξ γ j (H j) m (c m) (hc m)
  have hA:Tendsto A atTop (𝓝 (T z)):= T.continuous.continuousAt.tendsto.comp hF
  have hD (m:ℕ):dist (V m) (A m) = dist (G m) (hL.toLp f):= by
    rw [dist_comm (G m),dist_eq_norm,dist_eq_norm]
    exact zP9 ξ γ j (H j) m (c m) (hm m) (hc m) f hL (he m)
  have h0:Tendsto (fun m => dist (V m) (A m)) atTop (𝓝 0):= by
    simp_rw [hD]
    exact tendsto_iff_dist_tendsto_zero.mp hG
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:= fun _ => 0)
    (h:= fun m => dist (V m) (A m) + dist (A m) (T z))
  · exact tendsto_const_nhds
  · simpa only [add_zero] using h0.add (tendsto_iff_dist_tendsto_zero.mp hA)
  · exact fun _ => dist_nonneg
  · exact fun m => dist_triangle (V m) (A m) (T z)
variable {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
lemma zQB (t:ℝ):
    Continuous (fun f:Ω →₂[μ] ℝ => ∫ x,zAI t (f x) ∂μ):= by
  apply (LipschitzWith.continuous
    (K:= ‖t‖₊) (f:= fun f:Ω →₂[μ] ℝ => ∫ x,zAI t (f x) ∂μ))
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm]
  exact zGZ t f g
lemma zQC {I J:Type} (u:Filter I) (s:Finset J)
    (f:J → I → Ω →₂[μ] ℝ) (z:J → Ω →₂[μ] ℝ) (h:∀j ∈ s,Tendsto (f j) u (𝓝 (z j)))
    (β:J → ℝ) (t:ℝ):
    Tendsto (fun i => ∫ x,zAI t ((∑ j ∈ s,β j • f j i) x) ∂μ) u
      (𝓝 (∫ x,zAI t ((∑ j ∈ s,β j • z j) x) ∂μ)):=
  (zQB μ t).continuousAt.tendsto.comp
    (tendsto_finsetSum _ fun j hj => (h j hj).const_smul (β j))
end Green17.PhaseHaar
end
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
def zQD:ℕ ↪ ℕ:=
  ⟨fun n => 2*n,fun a b h => by change 2*a = 2*b at h; omega⟩
lemma zQE (n:ℕ):
    zPh (zQD n) = .inl (zPe n):= by
  change (Encodable.decodeSum (2*n)).getD _ = _
  rw [Encodable.decodeSum]
  have h:Nat.bodd (2*n) = false:= by rw [Nat.mul_comm]; simp [Nat.bodd]
  rw [h,Nat.div2_val]
  have h':2*n/2 = n:= by omega
  rw [h']
  unfold zPe
  change ((Encodable.decode (α:= ℕ × ℕ × Fin 3) n).map
    (Sum.inl:ℕ × ℕ × Fin 3 → zKr)).getD (.inl (0,0,0)) = _
  cases (Encodable.decode (α:= ℕ × ℕ × Fin 3) n) <;> rfl
variable (N:ℕ → ℕ) (hN:∀i,0 < N i)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ)
set_option maxHeartbeats 1200000 in
lemma zQF
    (U:Ultrafilter ℕ) (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (R:ℕ → ℝ) (hR0:∀r,0 ≤ R r)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2)
    (ν:ProbabilityMeasure (ℕ → ℝ)) (Z:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
    (hW:∀(s:Finset ℕ) (γ:ℕ → ℝ) (t:ℝ),
        Tendsto (fun i => ∫ x,zAI t ((∑ r ∈ s,γ r • zPn N hN c d r i) x)
          ∂std (zKK N i)) (U:Filter ℕ)
          (𝓝 (∫ x,zAI t ((∑ r ∈ s,γ r • Z r) x) ∂(ν:Measure (ℕ → ℝ)))))
    (m:ℕ) (s:Finset (ℕ × Fin 3)) (β:s → ℝ) (t:ℝ):
    let e:(s × (Fin m → Fin 3)) ↪ ℕ:= zPf (Function.Embedding.subtype (· ∈ s))
    let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
    let role (j:s):= j.val.2
    Tendsto (fun i => ∫ x,zAI t (∑ j:s,β j * zNo
      (zOO N m) (role j) (c j.val.1 i) x) ∂zNp (zOO N m))
      (U:Filter ℕ) (𝓝 (∫ a,∫ x,zPY role β t a
        (zOt (ν:Measure (ℕ → ℝ)) (fun j => Z (zQD (e j))) x)
          ∂(ν:Measure (ℕ → ℝ)) ∂μ)):= by
  classical
  let b (r:ℕ):= (Nat.unpair r).1
  let X:= zN3 N (c ∘ b) zPb (d ∘ b)
  let p:= zPe
  let a:= zQD
  let Z' (n:ℕ):= Z (a n)
  let e:(s × (Fin m → Fin 3)) ↪ ℕ:= zPf (Function.Embedding.subtype (· ∈ s))
  have hf (r i:ℕ):zPn N hN c d (a r) i =
      zKW N X (p r).1 (p r).2.1 (p r).2.2 i:= by
    unfold zPn
    rw [zQE]
    rfl
  have hC (S:Finset ℕ) (γ:ℕ → ℝ):=
    hW (S.map a) (Function.extend a γ 0) 1
  have he (γ:ℕ → ℝ) (r:ℕ):Function.extend a γ 0 (a r) = γ r:=
    a.injective.extend_apply _ _ _
  have hT (S:Finset ℕ) (γ:ℕ → ℝ):
      Tendsto (fun i => ∫ x,zAI 1 ((∑ r ∈ S,γ r •
        zKW N X (p r).1 (p r).2.1 (p r).2.2 i) x) ∂std (zKK N i)) (U:Filter ℕ)
        (𝓝 (∫ x,zAI 1 ((∑ r ∈ S,γ r • Z' r) x) ∂(ν:Measure (ℕ → ℝ)))):= by
    simpa only [Finset.sum_map,he,hf,Z'] using hC S γ
  have h:= zPZ N (c ∘ b) zPb (d ∘ b) U
    ((tendsto_atTop.1 hGrow) m) (fun r i w => hd (b r) i w) (R ∘ b) (fun r => hR0 (b r))
    (fun r i => hR (b r) i) p ν Z' hT
    e (fun j h => zPa j.val.1 h)
    (fun j:s => zPa j.val.1 (fun _:Fin m => 0)) (fun j => j.val.2) β t
    (fun j h => zPg (Function.Embedding.subtype (· ∈ s)) j h)
    (fun _ _ _ => by simp only [Function.comp_apply,b,zPc])
    (fun j h => zPd j.val.1 h)
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  simpa only [Function.comp_apply,b,zPc] using
    (zOi N hi (fun j:s => c j.val.1 i) (fun j:s => j.val.2) β t).symm
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.zAD Green17.SymmetricChaos HermiteProduct
variable (ξ ν:ProbabilityMeasure (ℕ → ℝ)) (γ:Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
variable (mp:MeasurePreserving (zKY zLd)
  (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)))
variable (H:∀j,MeasurePreserving (zMR j) (ξ:Measure (ℕ → ℝ)) (zOm γ true))
variable (Z:ℕ → (ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)
lemma zQG {m:ℕ} (s:Finset (ℕ × Fin 3))
    (j:s) (h:Fin m → Fin 3):
    zQD (zPf (Function.Embedding.subtype (· ∈ s)) (j,h)) =
      zPr j.val.1 h j.val.2:= rfl
include mp in
set_option maxHeartbeats 1500000 in
lemma zQH (m:ℕ) (s:Finset (ℕ × Fin 3))
    (β:s → ℝ) (t:ℝ) (c:ℕ → zPI m (ℕ → ℝ))
    (hc:∀r h,MemLp (c r h) 2 (γ.prod (zMg zJo m)))
    (hCoeff:∀r h j,((Z (zPr r h j)):(ℕ → ℝ) → ℝ) ∘
       zKY zLd =ᵐ[(ξ:Measure (ℕ → ℝ))] c r h ∘ zMn m j):
    let e:(s × (Fin m → Fin 3)) ↪ ℕ:= zPf (Function.Embedding.subtype (· ∈ s))
    let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
    (∫ x,zAI t ((∑ j:s,β j • zP6
      (ξ:Measure (ℕ → ℝ)) γ j.val.2 (H j.val.2) m (c j.val.1) (hc j.val.1)) x)
      ∂((ξ:Measure (ℕ → ℝ)).prod zAr)) =
    (∫ a,∫ x,zPY (fun j:s => j.val.2) β t a
      (zOt (ν:Measure (ℕ → ℝ)) (fun j => Z (zQD (e j))) x)
        ∂(ν:Measure (ℕ → ℝ)) ∂μ):= by
  classical
  let ζ:= (ξ:Measure (ℕ → ℝ)).prod zAr
  let μ:= Measure.pi (fun _:Fin m => (zAa:Measure zAX))
  let e:(s × (Fin m → Fin 3)) ↪ ℕ:= zPf (Function.Embedding.subtype (· ∈ s))
  let V (j:s):= zP6 (ξ:Measure (ℕ → ℝ)) γ j.val.2 (H j.val.2) m
    (c j.val.1) (hc j.val.1)
  let φ (a:Fin m → zAX) (x:ℕ → ℝ):=
    zPY (fun j:s => j.val.2) β t a
      (zOt (ν:Measure (ℕ → ℝ)) (fun j => Z (zQD (e j))) x)
  let G (x:zPv):ℂ:= φ (zAd m x.2)
    (zKY zLd x.1)
  have hV:∀ᵐ x ∂ζ,∀j:s,V j x =
      zPA false m (c j.val.1) (zPy m j.val.2 x):= by
    exact ae_all_iff.2 (fun j => zP8 (ξ:Measure (ℕ → ℝ))
      γ j.val.2 (H j.val.2) m _ _)
  have hZ:∀ᵐ x ∂(ξ:Measure (ℕ → ℝ)),∀(j:s) (h:Fin m → Fin 3),
      Z (zQD (e (j,h))) (zKY zLd x) =
      c j.val.1 h (zMn m j.val.2 x):= by
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro h
    rw [show zQD (e (j,h)) = zPr j.val.1 h j.val.2 from
      zQG s j h]
    exact hCoeff _ _ _
  let hfst:= measurePreserving_fst (μ:= (ξ:Measure (ℕ → ℝ))) (ν:= zAr)
  have hZ':= hfst.quasiMeasurePreserving.ae hZ
  have his:(fun x => zAI t ((∑ j:s,β j • V j) x)) =ᵐ[ζ] G:= by
    have he:= (Lp.coeFn_finsetSum Finset.univ (fun j:s => β j • V j)).trans
      (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (β j) (V j)))
    filter_upwards [hV,hZ',he] with x hv hz hx
    rw [hx]
    unfold G φ zPY zOt
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk,WithLp.ofLp_toLp]
    change zAI t (∑ j:s,β j * V j x) =
      zAI t (∑ j:s,β j * ∑ h,zOY (zAd m x.2) j.val.2 h *
        Z (zQD (e (j,h))) (zKY zLd x.1))
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hv j]
    congr 1
    unfold zPA
    apply Finset.sum_congr rfl
    intro h _
    rw [hz j h]
    rfl
  have hOrig:Integrable (fun x => zAI t ((∑ j:s,β j • V j) x)) ζ:=
    zGY (Lp.aestronglyMeasurable _) t
  have hG:Integrable G ζ:= hOrig.congr his
  change (∫ x,zAI t ((∑ j:s,β j • V j) x) ∂ζ) = _
  rw [integral_congr_ae his,integral_prod_symm G hG]
  have hφ (a:Fin m → zAX):AEStronglyMeasurable (φ a) (ν:Measure (ℕ → ℝ)):=
    (zPY _ _ _ a).continuous.measurable.comp_aemeasurable
      (zOu _ _) |>.aestronglyMeasurable
  have hI (a:Fin m → zAX):
      (∫ x,φ a (zKY zLd x) ∂(ξ:Measure (ℕ → ℝ))) =
      ∫ x,φ a x ∂(ν:Measure (ℕ → ℝ)):= by
    rw [← integral_map mp.aemeasurable (mp.map_eq.symm ▸ hφ a),mp.map_eq]
  unfold G
  simp_rw [hI]
  have hP:MeasurePreserving (zAd (B:= zAX) m) zAr μ:=
    ⟨zAf m,zAh _ m⟩
  let L (a:Fin m → zAX):= ∫ x,φ a x ∂(ν:Measure (ℕ → ℝ))
  have hL:Measurable L:= measurable_of_finite _
  change (∫ a,L (zAd m a) ∂zAr) = ∫ a,L a ∂μ
  rw [← integral_map hP.aemeasurable hL.aestronglyMeasurable,hP.map_eq]
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.zAD
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
variable (d:ℕ → ℕ → ℕ) (A:∀m k,zFA (zKJ N) (d m k))
set_option maxHeartbeats 800000 in
lemma zQI
    (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (ξ:ProbabilityMeasure (ℕ → ℝ)) (hξ:zJJ ((fun i => Fin (N i))) U ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ)
    (ν:ProbabilityMeasure (ℕ → ℝ))
    (hR:MeasurePreserving (zKY zLd)
      (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)))
    (m:ℕ)
    (hA:∀k,∀ᶠ i in (U:Filter ℕ),zJN (zJ8 N m i) ((A m k).val i))
    (Z:Fin 3 → (ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ)
    (hZ:Z 0 ∈ Set.range (zIf (zKX m 0) (ν:Measure (ℕ → ℝ))))
    (f:(ℕ → ℝ) → ℝ) (hf:Measurable f)
    (hF:∀j,(Z j:(ℕ → ℝ) → ℝ) =ᵐ[(ν:Measure (ℕ → ℝ))] f ∘ zK4 j):
∃g:((ℕ → ℝ) × zMf (ℝ × ℝ) m) → ℝ,Measurable g ∧
∀j,(Z j:(ℕ → ℝ) → ℝ) ∘ zKY zLd
        =ᵐ[(ξ:Measure (ℕ → ℝ))] g ∘ zMn m j:= by
  let v:= (Lp.compMeasurePreservingₗᵢ ℝ (zKY zLd) hR) (Z 0)
  have hs:= zL9 N hN U hU d A hGrow ξ hξ ν hR m 0 hA (Z 0) hZ
  obtain ⟨g₀,hg₀,hvg⟩:= zL6 _ _ v hs
  obtain ⟨read,hr,he⟩:= zMt m 0
  let g:= g₀ ∘ read
  refine ⟨g,hg₀.comp hr,fun j => ?_⟩
  have hv:(v:(ℕ → ℝ) → ℝ) =ᵐ[(ξ:Measure (ℕ → ℝ))]
      g ∘ zMn m 0:= by simpa only [he,Function.comp_assoc,g] using hvg
  have readZ (j:Fin 3):= hR.quasiMeasurePreserving.ae_eq_comp (hF j)
  have hw:∀j,(Z j:(ℕ → ℝ) → ℝ) ∘ zKY zLd
     =ᵐ[(ξ:Measure (ℕ → ℝ))] (f ∘ (zKY (fun n =>
        Encodable.encode (zLa (zK2 n))))) ∘ zMV j:= by
    intro j
    have H:= readZ j
    rwa [Function.comp_assoc,zMY,← Function.comp_assoc] at H
  have h₀:= ((Lp.coeFn_compMeasurePreserving (Z 0) hR).symm.trans hv)
  rw [zMw,← Function.comp_assoc] at h₀
  have h:= (hw 0).symm.trans h₀
  have hm j:Measurable (zMV j):= zKZ _
  have hI (j:Fin 3):(ξ:Measure (ℕ → ℝ)).map (zMV 0) =
      (ξ:Measure (ℕ → ℝ)).map (zMV j):=
    congrArg ProbabilityMeasure.toMeasure
      (zK0 ((fun i => Fin (N i))) U hU ((zLS (J:= ℕ) (zLY d))) ((zLT ((fun i => Fin (N i))) U hU (zKB N hN) (zLY d) (zLZ N d A))) ξ hξ zMU 0 j)
  have ha:= zMT (ξ:Measure (ℕ → ℝ)) _ _ (hm 0) (hm j) (hI j) _ _
    (hf.comp (zKZ _)) ((hg₀.comp hr).comp (zMv m)) h
  apply (hw j).trans
  rwa [zMw,← Function.comp_assoc]
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct Green17.zAD
variable (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ)
variable (hU:(U:Filter ℕ) ≤ atTop)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ)
set_option maxHeartbeats 1600000 in
include hwk in
lemma zQJ
    (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (R:ℕ → ℝ) (hR0:∀r,0 ≤ R r)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2):
∃(F:∀m,ℕ → zG9 U (zKI N m))
      (ν ξ:ProbabilityMeasure (ℕ → ℝ))
      (Z:ℕ → ((ℕ → ℝ) →₂[(ν:Measure (ℕ → ℝ))] ℝ))
      (C:ℕ →∀m,zPI m (ℕ → ℝ)),
      let γ:= (ξ:Measure (ℕ → ℝ)).map (zMP 0)
      let b m:= fun a => zKP N U m (F m a)
      let D m:= zIi U (zKJ N) (b m)
      let A m:= zIj U (zKJ N) (b m)
      zJJ (fun i => Fin (N i)) U
        (zLS (J:= ℕ) (zLY D))
        (zLT (fun i => Fin (N i)) U hU (zKB N hN)
          (zLY D) (zLZ N D A)) ξ ∧
      MeasurePreserving (zKY zLd) (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)) ∧
      (∀j,MeasurePreserving (zMR j) (ξ:Measure (ℕ → ℝ)) (zOm γ true)) ∧
      (∀r m h,Measurable (C r m h)) ∧
      (∀r m h j,
        ((Z (zPr r h j)):(ℕ → ℝ) → ℝ) ∘ zKY zLd
          =ᵐ[(ξ:Measure (ℕ → ℝ))] C r m h ∘ zMn m j) ∧
      (∀r m h,MemLp (C r m h) 2 (γ.prod (zMg zJo m))) ∧
      (∀r,Measurable (zPs (C r)) ∧
        MemLp (zPs (C r)) 2 (zOm γ true) ∧
∀m,zPs (C r) =ᵐ[zOm γ true]
          zPA true m (C r m) ∘ zO8 m) ∧
∀(s:Finset ℕ) (β:ℕ → ℝ) (t:ℝ),
        Tendsto (fun i => ∫ x,zAI t ((∑ r ∈ s,β r • zPn N hN c d r i) x)
          ∂std (zKK N i)) (U:Filter ℕ)
          (𝓝 (∫ x,zAI t ((∑ r ∈ s,β r • Z r) x) ∂(ν:Measure (ℕ → ℝ)))):= by
  classical
  obtain ⟨F,ν,Z,hν,hSupp,hRaw,hCo,hCommon,hW⟩:=
    zPq N hN c d U hU hGrow hd R hR0 hR
  let b (m:ℕ):= fun a => zKP N U m (F m a)
  let D (m:ℕ):= zIi U (zKJ N) (b m)
  let A (m:ℕ):= zIj U (zKJ N) (b m)
  have hD (m k:ℕ):0 < D m k:= zIl _ _ _ _
  have hA (m k:ℕ):zFB _ U _ (A m k) ∈ zJC (fun i => Fin (N i)) U (D m k):=
    zIm _ _ _ _
  obtain ⟨ξ,hξ,hI,hmap⟩:= zLg N hN U hU D A ν hν hD hA
  have mp:MeasurePreserving (zKY zLd)
      (ξ:Measure (ℕ → ℝ)) (ν:Measure (ℕ → ℝ)):=
    ⟨zKZ _,congrArg ProbabilityMeasure.toMeasure hmap⟩
  let γ:= (ξ:Measure (ℕ → ℝ)).map (zMP 0)
  letI:IsProbabilityMeasure γ:=
    (Measure.isProbabilityMeasure_map_iff (zKZ _).aemeasurable).mpr inferInstance
  have hLaw (j:Fin 3):MeasurePreserving (zMR j) (ξ:Measure (ℕ → ℝ))
      (zOm γ true):= zMS N hN U hU D A ξ hξ hI hGrow hD j
  have hc (r m:ℕ) (h:Fin m → Fin 3):∃f,Measurable f ∧∀j,
      ((Z (zPr r h j)):(ℕ → ℝ) → ℝ) ∘ zKY zLd
        =ᵐ[(ξ:Measure (ℕ → ℝ))] f ∘ zMn m j:= by
    let W (j:Fin 3):= Z (zPr r h j)
    have hSupp':W 0 ∈ Set.range (zIf (zKX m 0) (ν:Measure (ℕ → ℝ))):= by
      have hs:= hSupp (zPr r h 0)
      have he:zPh (zPr r h 0) =
          .inl (m,zPa r h,0):= zPi _
      rw [he] at hs
      exact hs
    obtain ⟨f,hf,hF⟩:= hCommon m (zPa r h)
    exact zQI N hN U hU D A hGrow ξ hξ ν mp m
      (fun k => Eventually.of_forall (fun i => zKS N U F m k i))
      W hSupp' f hf hF
  choose C hC hCp using hc
  have hG (r:ℕ):= zPu ξ ν γ mp hLaw Z r (C r) (hC r) (hCp r) hRaw
    (fun m j => hCo m r j)
  exact ⟨F,ν,ξ,Z,C,hξ,mp,hLaw,hC,hCp,fun r => (hG r).1,fun r => (hG r).2,hW⟩
end Green17.PhaseHaar
end
section
namespace Green17.PhaseHaar
lemma zQK {n:ℕ} (w:Fin n → ℝ) (h0:∀i,0 ≤ w i):
∃e:Equiv.Perm (Fin n),Antitone (w ∘ e) ∧
∀m:ℕ,∀i:Fin n,m ≤ i.val →
        w (e i) ≤ (∑ j,w j)/(m+1:ℝ):= by
  classical
  let e:= Tuple.sort (fun i => OrderDual.toDual (w i))
  have he:Antitone (w ∘ e):= Tuple.monotone_sort (fun i => OrderDual.toDual (w i))
  refine ⟨e,he,?_⟩
  intro m i hi
  let emb:Fin (m+1) ↪ Fin n:= ⟨Fin.castLE (Nat.succ_le_of_lt (hi.trans_lt i.isLt)),Fin.castLE_injective _⟩
  let s:= Finset.univ.map emb
  have hs:s.card = m+1:= by simp [s]
  have hp (j:Fin n) (hj:j ∈ s):w (e i) ≤ w (e j):= by
    obtain ⟨k,_,rfl⟩:= Finset.mem_map.mp hj
    exact he (show emb k ≤ i from (Nat.lt_succ_iff.mp k.isLt).trans hi)
  have hsum:=
    (Finset.sum_le_sum fun j hj => hp j hj:
      (∑ _j ∈ s,w (e i)) ≤ ∑ j ∈ s,w (e j)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => h0 (e j)))
  rw [Finset.sum_const,nsmul_eq_mul,hs,Fintype.sum_equiv e (fun j => w (e j)) w (fun _ => rfl)] at hsum
  apply (le_div_iff₀ (by positivity:0 < (m+1:ℝ))).2
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hsum
end Green17.PhaseHaar
end
section
namespace Green17.PhaseHaar
def zQL (B:ℕ → ℝ) (r:ℕ):ℝ:=
  (1/2:ℝ)^(r+1) / (1+B r)
lemma zQM (B:ℕ → ℝ) (hB:∀r,0 ≤ B r) (r:ℕ):
    0 < zQL B r:= by
  have hh:0 ≤ B r:= hB r
  unfold zQL
  positivity
lemma zQN (n:ℕ):
    (∑ r ∈ Finset.range n,(1/2:ℝ)^(r+1)) = 1-(1/2:ℝ)^n:= by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ (1/2:ℝ) n]
    ring
lemma zQO
    (N:ℕ → ℕ) (I:∀i,ℕ → Fin (N i) → ℝ) (B:ℕ → ℝ)
    (hB:∀r,0 ≤ B r) (hI:∀i r s,0 ≤ I i r s)
    (hBudget:∀i r,(∑ s,I i r s) ≤ B r):
∃e:∀i,Equiv.Perm (Fin (N i)),
∀i r m (s:Fin (N i)),r < i → m ≤ s.val →
        zQL B r * I i r (e i s) ≤ 1/(m+1:ℝ):= by
  let W i (s:Fin (N i)):= ∑ r ∈ Finset.range i,zQL B r * I i r s
  have hW i s:0 ≤ W i s:= Finset.sum_nonneg fun r _ =>
    mul_nonneg (zQM B hB r).le (hI i r s)
  have hBW i:(∑ s,W i s) ≤ 1:= by
    unfold W
    rw [Finset.sum_comm]
    have H:(∑ r ∈ Finset.range i,∑ s,zQL B r * I i r s) ≤
        ∑ r ∈ Finset.range i,(1/2:ℝ)^(r+1):= by
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (hBudget i r) (zQM B hB r).le).trans
      unfold zQL
      have hpos:0 < 1+B r:= by linarith [hB r]
      rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
      have hhalf:0 ≤ (1/2:ℝ)^(r+1):= by positivity
      nlinarith [hhalf]
    exact H.trans (by
      rw [zQN]
      exact sub_le_self _ (by positivity))
  choose e _ he using fun i => zQK (W i) (hW i)
  refine ⟨e,fun i r m s hr hs => ?_⟩
  have H:= Finset.single_le_sum
    (f:= fun r => zQL B r * I i r (e i s))
    (fun r _ => mul_nonneg (zQM B hB r).le (hI i r (e i s)))
    (Finset.mem_range.2 hr)
  exact H.trans ((he i m s hs).trans (div_le_div_of_nonneg_right (hBW i) (by positivity)))
end Green17.PhaseHaar
end
section
namespace Green17.PhaseHaar
lemma zQP {n:ℕ} (w:Fin n → Fin 3):
    zNL w = zJd w:= by
  classical
  simp [zNL,zJd,Fintype.card_subtype]
lemma zQQ {n:ℕ} (e:Equiv.Perm (Fin n))
    (c:(Fin n → Fin 3) → ℝ):
    (∑ w,(zNs e c w)^2) = ∑ w,(c w)^2:=
  Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ (fun _ => rfl)
end Green17.PhaseHaar
end
section
namespace Green17.PhaseHaar
variable (N:ℕ → ℕ)
variable (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ) (R:ℕ → ℝ)
def zQR (e:∀i,Equiv.Perm (Fin (N i))) (r i:ℕ):
    (Fin (N i) → Fin 3) → ℝ:= zNs (e i) (c r i)
def zQS (r:ℕ):ℝ:= (d r:ℝ) * (R r)^2
lemma zQT
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2):
∃e:∀i,Equiv.Perm (Fin (N i)),
      (∀r i w,d r < zNL w → zQR N c e r i w = 0) ∧
      (∀r i,(∑ w,(zQR N c e r i w)^2) ≤ (R r)^2) ∧
      (∀r i m (s:Fin (N i)),r < i → m ≤ s.val →
        zNj (zQR N c e r i) s ≤
          (zQL (zQS d R) r)⁻¹/(m+1:ℝ)):= by
  have hB:∀r,0 ≤ zQS d R r:= by
    intro r; unfold zQS; positivity
  have hBudget (i r:ℕ):
      (∑ s,zNj (c r i) s) ≤ zQS d R r:= by
    apply (zNm (c r i) (d r) (fun w h => hd r i w (by
      simpa only [zQP] using h))).trans
    exact mul_le_mul_of_nonneg_left (hR r i) (by positivity)
  obtain ⟨e,he⟩:= zQO N (fun i r => zNj (c r i))
    (zQS d R) hB (fun i r s => zNk _ _) hBudget
  refine ⟨e,?_,?_,?_⟩
  · intro r i w hw
    unfold zQR zNs
    apply hd
    simpa only [zQP,zNt] using hw
  · intro r i
    unfold zQR
    rw [zQQ]
    exact hR r i
  · intro r i m s hr hs
    unfold zQR
    rw [zNu]
    let a:= zQL (zQS d R) r
    have ha:0 < a:= zQM _ hB r
    have H:= he i r m s hr hs
    calc
      _ ≤ (1/(m+1:ℝ))/a:= (le_div_iff₀ ha).2 (by simpa only [a,mul_comm] using H)
      _ = _:= by simp only [a,div_eq_mul_inv,one_mul]; ring
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17.PhaseHaar
variable {n:ℕ} {J:Type} [Fintype J]
def zQU (b:Fin n → Bool)
    (c:J → (Fin n → Fin 3) → ℝ) (role:J → Fin 3) (β:J → ℝ) (t:ℝ):ℂ:=
  ∫ x,zAI t (∑ j,β j * zNo b (role j) (c j) x) ∂zNp b
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar
variable (N:ℕ → ℕ) (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ)
variable (d:ℕ → ℕ) (R W:ℕ → ℝ)
lemma zQV (hrp:∀U,U ∈ replacementFilters.exists.choose)
    (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2)
    (hW:∀r,0 ≤ W r)
    (hTail:∀r i m (a:Fin (N i)),r < i → m ≤ a.val →
      zNj (c r i) a ≤ W r/(m+1:ℝ))
    (s:Finset (ℕ × Fin 3)) (β:s → ℝ) (t:ℝ):
∃(ε:ℕ → ℝ),Tendsto ε atTop (𝓝 0) ∧∀m,∀ᶠ i in (U:Filter ℕ),
       dist (zQU (fun _:Fin (N i) => false)
              (fun j:s => c j.val.1 i) (fun j => j.val.2) β t)
            (zQU (zOO N m)
              (fun j:s => c j.val.1 i) (fun j => j.val.2) β t) ≤ ε m:= by
  exact ((replacementFilters.exists.choose_spec U).mp (hrp U)) N c d R W hU hd hR hW hTail s β t
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17.PhaseHaar
lemma zQW {n:ℕ} {J:Type} [Fintype J]
    (b:Fin n → Bool) (e:Equiv.Perm (Fin n))
    (c:J → (Fin n → Fin 3) → ℝ) (role:J → Fin 3) (β:J → ℝ) (t:ℝ):
    zQU (b ∘ e) (fun j => zNs e (c j)) role β t =
      zQU b c role β t:= by
  let p:= MeasurableEquiv.piCongrLeft (fun i => zNb (b i)) e
  have hp:MeasurePreserving p (zNp (b ∘ e)) (zNp b):=
    measurePreserving_piCongrLeft (fun i => zNd (b i)) e
  unfold zQU
  calc
    _ = ∫ x,zAI t (∑ j,β j * zNo b (role j) (c j) (p x))
        ∂zNp (b ∘ e):= by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [zNv b e]
      rfl
    _ = _:= hp.integral_comp' (fun y => zAI t (∑ j,β j * zNo b (role j) (c j) y))
end Green17.PhaseHaar
end
section
open Filter
open scoped Topology
namespace Green17.PhaseHaar
lemma zQX {I X:Type} [PseudoMetricSpace X]
    (U:Filter I) (orig:I → X) (hybr:ℕ → I → X) (lim:ℕ → X) (L:X)
    (ε:ℕ → ℝ) (hzero:Tendsto ε atTop (𝓝 0))
    (hlim:Tendsto lim atTop (𝓝 L))
    (hhybr:∀n,Tendsto (hybr n) U (𝓝 (lim n)))
    (herr:∀n,∀ᶠ i in U,dist (orig i) (hybr n i) ≤ ε n):
    Tendsto orig U (𝓝 L):= by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  have h₁:∀ᶠ n in atTop,ε n < δ/3:= hzero.eventually (gt_mem_nhds (by positivity))
  have h₂:= (Metric.tendsto_nhds.1 hlim) (δ/3) (by positivity)
  obtain ⟨n,hε,hL⟩:= (h₁.and h₂).exists
  filter_upwards [herr n,(Metric.tendsto_nhds.1 (hhybr n)) (δ/3) (by positivity)] with i he hh
  have hh':= dist_triangle (orig i) (hybr n i) L
  have hL':= dist_triangle (hybr n i) (lim n) L
  linarith
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct Green17.zAD
set_option maxHeartbeats 1800000 in
include hwk in
lemma zQY (hrp:∀U,U ∈ replacementFilters.exists.choose)
    (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (hGrow:Tendsto N (U:Filter ℕ) atTop)
    (c:ℕ →∀i,(Fin (N i) → Fin 3) → ℝ) (d:ℕ → ℕ)
    (hd:∀r i w,d r < zNL w → c r i w = 0)
    (R:ℕ → ℝ) (hR0:∀r,0 ≤ R r)
    (hR:∀r i,(∑ w,(c r i w)^2) ≤ (R r)^2):
∃(F:∀m,ℕ → zG9 U (zKI N m))
      (ξ:ProbabilityMeasure (ℕ → ℝ))
      (Z:ℕ → zPw false → ℝ),
      let γ:= (ξ:Measure (ℕ → ℝ)).map (zMP 0)
      let b m:= fun a => zKP N U m (F m a)
      let D m:= zIi U (zKJ N) (b m)
      let A m:= zIj U (zKJ N) (b m)
      zJJ (fun i => Fin (N i)) U
        (zLS (J:= ℕ) (zLY D))
        (zLT (fun i => Fin (N i)) U hU (zKB N hN)
          (zLY D) (zLZ N D A)) ξ ∧
      (∀r,Measurable (Z r)) ∧
∀(s:Finset (ℕ × Fin 3)) (β:s → ℝ) (t:ℝ),
        Tendsto (fun i => zQU (fun _:Fin (N i) => false)
          (fun j:s => c j.val.1 i) (fun j => j.val.2) β t) (U:Filter ℕ)
        (𝓝 (∫ x:zPv,zAI t
          (∑ j:s,β j * Z j.val.1 (zPx j.val.2 x))
            ∂((ξ:Measure (ℕ → ℝ)).prod zAr))):= by
  classical
  obtain ⟨e,hed,heR,heT⟩:= zQT N c d R hd hR
  let g:= zQR N c e
  obtain ⟨F,ν,ξ,Q,C,hξ,hmap,hLaw,hC,hCoeff,hCL,hF,hW⟩:=
    zQJ N hN U hU g d hGrow hed R hR0 heR
  let γ:= (ξ:Measure (ℕ → ℝ)).map (zMP 0)
  letI:IsProbabilityMeasure γ:=
    (Measure.isProbabilityMeasure_map_iff (zKZ _).aemeasurable).mpr inferInstance
  let ζ:= (ξ:Measure (ℕ → ℝ)).prod zAr
  have hg (r:ℕ):= zQA (ξ:Measure (ℕ → ℝ)) γ hLaw
    (C r) (hC r) (hCL r) (zPs (C r)) (hF r).1 (hF r).2.1 (hF r).2.2
  choose P hP using hg
  let V (r:ℕ) (j:Fin 3) (m:ℕ):=
    zP6 (ξ:Measure (ℕ → ℝ)) γ j (hLaw j) m (C r m) (hCL r m)
  let W (r:ℕ) (j:Fin 3):= zP7 (ξ:Measure (ℕ → ℝ)) γ j (hLaw j) (P r)
  have hPae (r:ℕ):= (Lp.memLp (P r)).aestronglyMeasurable.aemeasurable
  let Z (r:ℕ):= (hPae r).mk (P r)
  refine ⟨F,ξ,Z,hξ,fun r => (hPae r).measurable_mk,?_⟩
  intro s β t
  let εW (r:ℕ):= (zQL (zQS d R) r)⁻¹
  have hB (r:ℕ):0 ≤ zQS d R r:= by unfold zQS; positivity
  obtain ⟨ε,hε,hERR⟩:= zQV N g d R εW hrp U hU hed heR
    (fun r => (inv_pos.mpr (zQM _ hB r)).le) heT s β t
  let hY:= fun m i => zQU (zOO N m)
    (fun j:s => g j.val.1 i) (fun j => j.val.2) β t
  let lim (m:ℕ):= ∫ x,zAI t ((∑ j:s,β j • V j.val.1 j.val.2 m) x) ∂ζ
  let f (m:ℕ):= ∫ x,zAI t ((∑ j:s,β j • W j.val.1 j.val.2) x) ∂ζ
  have hlim:Tendsto lim atTop (𝓝 (f 0)):=
    zQC ζ atTop Finset.univ _ _
      (fun j _ => hP j.val.1 j.val.2) β t
  have hCut (m:ℕ):Tendsto (hY m) (U:Filter ℕ) (𝓝 (lim m)):= by
    have h:= zQF N hN g d U hGrow hed R hR0 heR ν Q hW m s β t
    have heq:= zQH ξ ν γ hmap hLaw Q m s β t (fun r => C r m)
      (fun r => hCL r m) (fun r => hCoeff r m)
    dsimp only at h heq
    rw [← heq] at h
    exact h
  have hMain:= zQX (U:Filter ℕ) _ hY lim (f 0) ε hε hlim hCut hERR
  have hOrig:= hMain.congr' (Eventually.of_forall (fun i =>
    zQW (fun _:Fin (N i) => false) (e i)
      (fun j:s => c j.val.1 i) (fun j => j.val.2) β t))
  have hFinal:f 0 = (∫ x:zPv,zAI t
      (∑ j:s,β j * Z j.val.1 (zPx j.val.2 x)) ∂ζ):= by
    apply integral_congr_ae
    have H:= (Lp.coeFn_finsetSum Finset.univ (fun j:s => β j • W j.val.1 j.val.2)).trans
      (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (β j) (W j.val.1 j.val.2)))
    have hWae:∀ᵐ x ∂ζ,∀j:s,
        W j.val.1 j.val.2 x = Z j.val.1 (zPx j.val.2 x):= by
      apply ae_all_iff.2
      intro j
      let p:= zP0 (ξ:Measure (ℕ → ℝ)) γ j.val.2 (hLaw j.val.2)
      exact (Lp.coeFn_compMeasurePreserving (P j.val.1) p).trans
        (p.quasiMeasurePreserving.ae_eq_comp (hPae j.val.1).ae_eq_mk)
    filter_upwards [H,hWae] with x hx hw
    rw [hx]
    congr 1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hw]
  rwa [← hFinal]
end Green17.PhaseHaar
end
section
open Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
lemma zQZ (d:ℕ → ℕ → ℕ) (hd:∀m k,0 < d m k):
∀k:zL0,
      0 < zLS (J:= ℕ) (zLY d) k:= by
  rintro (⟨r,b⟩ | (⟨m,k⟩ | ⟨⟩) | (⟨m,k⟩ | ⟨⟩)) <;> first | exact Nat.one_pos | exact hd _ _
lemma zQa
    (N:ℕ → ℕ) (hN:∀i,0 < N i) (U:Ultrafilter ℕ) (hU:(U:Filter ℕ) ≤ atTop)
    (d:ℕ → ℕ → ℕ) (A:∀m k,zFA (zKJ N) (d m k))
    (hA:∀m k,zFB _ U _ (A m k) ∈ zJC (fun i => Fin (N i)) U (d m k))
    (k:zL0):
    zFB _ U _ (zLT (fun i => Fin (N i)) U hU
      (zKB N hN) (zLY d) (zLZ N d A) k) ∈
      zJC (fun i => Fin (N i)) U (zLS (J:= ℕ) (zLY d) k):= by
  rcases k with (⟨r,b⟩ | (⟨m,t⟩ | ⟨⟩) | (⟨m,t⟩ | ⟨⟩))
  · exact zJ0 _ U _ b
  · exact hA m t
  · exact zEz _ U _
  · exact zLP _ U hU _ _ (hA m t)
  · exact zEz _ U _
end Green17.PhaseHaar
end
end

open Green17 Green17.PhaseHaar Green17.SymmetricChaos Green17.HermiteProduct
open MeasureTheory Filter ProbabilityTheory WithLp
open scoped Topology Matrix InnerProductSpace
noncomputable section
namespace Green17.PhaseHaar
variable (N:ℕ → ℕ) (U:Ultrafilter ℕ) (D:zL0 → ℕ)
variable (A:∀k,zFA (fun i => Fin (N i) × Fin 2) (D k))
def coordChaos (n i:ℕ) (x:(Fin (N i) × zAX) → ℝ):ℝ:=
  (Function.partialInv (Encodable.encode:zL0 × Fin 3 → ℕ) n).elim
    (chaos (fun _:Fin 1 → Fin (N i) × zAX => 0) x)
    (fun p => chaos (((zIv (fun i => Fin (N i)) p.2 (A p.1)).val i).val.ofLp) x)
lemma coordChaos_eq (n i:ℕ) (x:(Fin (N i) × zAX) → ℝ):
    coordChaos N D A n i x = chaos (((zJH (fun i => Fin (N i)) D A n).val i).val.ofLp) x:= by
  suffices h:∀o:Option (zL0 × Fin 3),
      o.elim (chaos (fun _:Fin 1 → Fin (N i) × zAX => 0) x)
        (fun p => chaos (((zIv (fun i => Fin (N i)) p.2 (A p.1)).val i).val.ofLp) x) =
      chaos (((zI4 (fun i => Fin (N i) × zAX) (D ∘ Prod.fst)
        (zJF (fun i => Fin (N i)) D A) o).val i).val.ofLp) x from
    h (Function.partialInv (Encodable.encode:zL0 × Fin 3 → ℕ) n)
  rintro (_ | p) <;> rfl
lemma coordChaos_limit (a b:ℕ):
    Tendsto (fun i => ∫ x,coordChaos N D A a i x * coordChaos N D A b i x
      ∂std (Fin (N i) × zAX)) (U:Filter ℕ)
      (𝓝 (zEe (fun i => Fin (N i) × zAX) U
        (zJG D) (zJH (fun i => Fin (N i)) D A) a b)):= by
  simp_rw [coordChaos_eq]
  exact primitive_covariance_integral_tendsto _ _ _ _ _ _
end Green17.PhaseHaar

set_option maxHeartbeats 3000000 in
lemma catalogue_iff (ν:ProbabilityMeasure (ℕ → ℝ)):
    ν ∈ catalogueLaws.exists.choose ↔
∃(N:ℕ → ℕ) (U:Ultrafilter ℕ),(U:Filter ℕ) ≤ atTop ∧
∃(D:zL0 → ℕ) (A:∀k,zFA (fun i => Fin (N i) × Fin 2) (D k)),
        (∀k,0 < D k) ∧
        (∀k,zFB _ U _ (A k) ∈ zJC (fun i => Fin (N i)) U (D k)) ∧
        (∃k,D k = 1 ∧∀i,((A k).val i).val = 0) ∧
        zJJ (fun i => Fin (N i)) U D A ν:= by
  refine Iff.trans (catalogueLaws.exists.choose_spec ν) ?_
  dsimp only
  constructor
  · rintro ⟨N,U,hU,D,A,hd,ha,hz,C,hC,hM⟩
    refine ⟨N,U,hU,D,A,hd,fun j => (primitive_iff _ U _ _).mp (ha j),hz,?_⟩
    have he:C = zEe (fun i => Fin (N i) × zAX) U
        (zJG D) (zJH (fun i => Fin (N i)) D A):=
      funext fun a => funext fun b => tendsto_nhds_unique (hC a b) (coordChaos_limit N U D A a b)
    subst C
    exact hM
  · rintro ⟨N,U,hU,D,A,hd,ha,hz,hM⟩
    exact ⟨N,U,hU,D,A,hd,fun j => (primitive_iff _ U _ _).mpr (ha j),hz,_,
      coordChaos_limit N U D A,hM⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R3_H3_R1.H2:= by
  intro hw hr U
  letI:Fact (∀(I J:Type) (E:I → Type) [∀i,Fintype (E i)] [∀i,DecidableEq (E i)] (U:Ultrafilter I),U ∈ (wickFilters E J).exists.choose):= ⟨hw⟩
  apply ((terminalFilters catalogueLaws.exists.choose).exists.choose_spec U).mpr
  dsimp only
  intro N hN hU hg c d hd R hR0 hR
  obtain ⟨F,ξ,Z,hξ,hZ,hL⟩:= zQY hr N hN U hU hg c d hd R hR0 hR
  refine ⟨ξ,Z,(catalogue_iff ξ).mpr ?_,hZ,hL⟩
  let p m:= fun a => zKP N U m (F m a)
  let D m:= zIi U (zKJ N) (p m)
  let C m:= zIj U (zKJ N) (p m)
  refine ⟨N,U,hU,zLS (J:= ℕ) (zLY D),
    zLT (fun i => Fin (N i)) U hU (zKB N hN)
      (zLY D) (zLZ N D C),
    zQZ D (fun m => zIl _ _ _),
    zQa N hN U hU D C (fun m => zIm _ _ _),?_,hξ⟩
  exact ⟨.inr (.inl (.inr ())),rfl,fun _ => rfl⟩
end
