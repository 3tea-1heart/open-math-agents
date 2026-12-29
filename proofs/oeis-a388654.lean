import OMAStatements.S_oeis_a388654
open scoped BigOperators
/-
OEIS A388654  ·  Erdős #380
数学背景  T. Tao, Products of consecutive integers with unusual anatomy,
arXiv:2603.27990, Thm. 1.7.

本文件裁剪、合并并改写了以下公开的 Lean 证明，缩短了辅助引理名。
https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems
  Erdos380  区间、筛法和渐近估计（Boris Alexeev 提交）
  Erdos469  Rankin 估计（Zachary J. Lewis 和 GPT-5.6 Sol Ultra）
  Erdos534/Erdos534Core  初等 Chebyshev 估计（Codex 和 GPT-5.6 Sol）
https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1/BoundedGaps
  大筛、特征和与加权素数和（Apache-2.0，已修改）

以三次 Chebyshev 差分估计代替素数定理。对加权和的误差做分部求和，
控制素数倒数和。短区间按到平方倍数的距离计数，长区间用高阶筛。
最后在自然数截点比较集合，排除乘积为 1 的情形。
-/
section
namespace ElementaryChebyshev
open Real Finsupp Finset
open ArithmeticFunction hiding log
open scoped Chebyshev
noncomputable def T (x:ℝ):ℝ:=
  ∑ n∈Finset.Icc 1 ⌊x⌋₊,log n
theorem T.le (x:ℝ) (hx:1≤ x):T x≤ x*log x-x+1+log x:=by
  rw [T,← Ico_insert_right <| Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne',
    sum_insert right_notMem_Ico]
  have:MonotoneOn log (Set.Icc (1:ℕ) ⌊x⌋₊):=
    fun a ha _ _ hab ↦ log_le_log (lt_of_lt_of_le one_pos (by grind)) hab
  have:∑ n∈Finset.Ico 1 ⌊x⌋₊,log n≤⌊x⌋₊*log ⌊x⌋₊-⌊x⌋₊+1:=
    calc ∑ n∈Finset.Ico 1 ⌊x⌋₊,log n
       ≤∫ t in (1:ℕ)..(⌊x⌋₊:ℕ),log t:=this.sum_le_integral_Ico <|
          Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
      _=⌊x⌋₊*log ⌊x⌋₊-⌊x⌋₊+1:=by simp
  have h1:(1:ℝ)≤⌊x⌋₊:=by simp_all
  have h3:∀ t∈interior (Set.Ici 1),
      DifferentiableWithinAt ℝ (_root_.id*log-_root_.id) (interior (Set.Ici 1)) t:=by
    intro t ht
    simp only [Set.nonempty_Iio,interior_Ici',Set.mem_Ioi] at ht
    apply DifferentiableAt.differentiableWithinAt
    fun_prop ( disch:=positivity )
  have h4:∀ t∈interior (Set.Ici 1),0≤ deriv (fun t ↦ t*log t-t) t:=by
    intro t ht
    simp only [Set.nonempty_Iio,interior_Ici',Set.mem_Ioi] at ht
    have:DifferentiableAt ℝ (fun t ↦ t*log t) t:=by fun_prop ( disch:=positivity )
    have hderiv:deriv (fun t ↦ t*log t-t) t=log t:=by
      simp [show (fun t ↦ t*log t-t)=(fun t ↦ t*log t)-_root_.id by rfl,
        deriv_sub this differentiableAt_id,deriv_mul_log (by linarith)]
    exact hderiv ▸ log_nonneg (le_of_lt ht)
  have h5:ContinuousOn (fun t ↦ t*log t-t) (Set.Ici 1):=by fun_prop
  have h2:MonotoneOn (fun t ↦ t*log t-t) (Set.Ici 1):=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) h5 h3 h4
  have:(⌊x⌋₊:ℝ)*log ⌊x⌋₊-⌊x⌋₊≤ x*log x-x:=by
    exact h2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr hx) <| Nat.floor_le (by grind)
  linarith [log_le_log (by positivity) <| Nat.floor_le (by linarith)]
theorem T.ge (x:ℝ) (hx:1≤ x):T x≥x*log x-x+1-log x:=by
  have hone_le_floor:1≤⌊x⌋₊:=Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  simp only [T,← Ico_insert_right hone_le_floor,sum_insert right_notMem_Ico]
  have mono_log:MonotoneOn log (Set.Icc (1:ℕ) ⌊x⌋₊):=fun a ha _ _ hab ↦
    log_le_log (lt_of_lt_of_le one_pos (by simpa using ha.1)) hab
  have h1:∀ n≥1,∑ i∈Ico 1 n,log (i+1:ℕ)=log n+∑ i∈Ico 1 n,log i:=by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base=> simp
    | succ n hn ih=> grind [Nat.Ico_succ_right_eq_insert_Ico]
  have sum_shift:∑ i∈Ico 1 ⌊x⌋₊,log (i+1:ℕ)=log ⌊x⌋₊+∑ i∈Ico 1 ⌊x⌋₊,log i:=by
    exact h1 ⌊x⌋₊ hone_le_floor
  have int_le_T:∫ t in (1:ℕ)..(⌊x⌋₊:ℕ),log t≤ log ⌊x⌋₊+∑ n∈Ico 1 ⌊x⌋₊,log n:=by
    linarith [mono_log.integral_le_sum_Ico hone_le_floor]
  have int_eq:∫ t in (1:ℕ)..(⌊x⌋₊:ℕ),log t=⌊x⌋₊*log ⌊x⌋₊-⌊x⌋₊+1:=by simp
  have h2:∫ t in (⌊x⌋₊:ℝ)..x,log t≤(x-⌊x⌋₊)*log x:=by
    calc ∫ t in (⌊x⌋₊:ℝ)..x,log t
     ≤∫ _ in (⌊x⌋₊:ℝ)..x,log x:=
          (intervalIntegral.integral_mono_on (Nat.floor_le <| by linarith)
            intervalIntegral.intervalIntegrable_log'
            intervalIntegrable_const fun t ht ↦
              log_le_log (lt_of_lt_of_le (by positivity) ht.1) ht.2)
      _=(x-⌊x⌋₊)*log x:=by simp
  have target_le_int:x*log x-x+1-log x≤⌊x⌋₊*log ⌊x⌋₊-⌊x⌋₊+1:=by
    calc x*log x-x+1-log x
       ≤(x*log x-x+1)-(x-⌊x⌋₊)*log x:=by
          nlinarith [log_nonneg hx,Nat.lt_floor_add_one x]
      _≤(x*log x-x+1)-∫ t in (⌊x⌋₊:ℝ)..x,log t:=by grind
      _=⌊x⌋₊*log ⌊x⌋₊-⌊x⌋₊+1:=by grind [integral_log]
  linarith
theorem T.Zer (x:ℝ):T x=∑ n∈Icc 1 ⌊x⌋₊,Λ n*⌊x/n⌋₊:=by
  unfold T
  simp_rw [← log_apply,← vonMangoldt_mul_zeta]
  rw [← show Ioc 0 ⌊x⌋₊=Icc 1 ⌊x⌋₊ by ext n; simp; omega,
    sum_Ioc_mul_zeta_eq_sum]
  simp [Nat.floor_div_natCast]
noncomputable def E (ν:ℕ →₀ ℝ) (x:ℝ):ℝ:=ν.sum (fun m w ↦ w*⌊ x/m ⌋₊)
theorem T.Zz2 (ν:ℕ →₀ ℝ) (x:ℝ):
    ν.sum (fun m w ↦ w*T (x/m))=∑ n∈Icc 1 ⌊x⌋₊,Λ n*E ν (x/n):=by
  simp_rw [T.Zer,E,Finsupp.mul_sum]
  rw [← sum_finsetSum_comm]
  apply Finsupp.sum_congr fun y hy ↦ ?_
  rw [Finset.mul_sum]
  by_cases hy:y=0
  · simp [hy]
  have one_le_y:1≤(y:ℝ):=by grind [Nat.one_le_cast]
  by_cases hx:x < 1
  · simp [hx,show x/y < 1 from div_lt_one (by linarith)|>.mpr (by linarith)]
  apply sum_subset_zero_on_sdiff
  · apply Icc_subset_Icc_right
    gcongr
    exact div_le_self (by linarith) one_le_y
  · intro t ht
    simp only [mem_sdiff,mem_Icc,not_and,not_le] at ht
    simp only [mul_eq_zero,Nat.cast_eq_zero,Nat.floor_eq_zero]
    right
    right
    apply div_lt_one (by linarith)|>.mpr
    have:=ht.2 ht.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have:=div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · grind
open Finsupp in
noncomputable def ν:ℕ →₀ ℝ:=single 1 1-single 2 1-single 3 1-single 5 1+single 30 1
private lemma Zz5:ν.support={1,2,3,5,30}:=by
  norm_num [ν,Finset.ext_iff]; grind
private lemma Zz4 (f:ℕ→ℝ):
    ν.sum (fun m w ↦ w*f m)=f 1-f 2-f 3-f 5+f 30:=by
  rw [ν,sum_add_index (by simp) (by intros; ring)]
  grind only [sum_single_index,sum_sub_index]
private lemma Za6 (y:ℝ):
    E ν y=⌊y⌋₊-⌊y/2⌋₊-⌊y/3⌋₊-⌊y/5⌋₊+⌊y/30⌋₊:=by
  rw [E,ν,sum_add_index' (by grind) (by grind)]
  grind [sum_single_index,sum_sub_index]
private lemma Zhr {y:ℝ} (hy:0≤ y) {k:ℕ} (hk:1≤ k):
    k*⌊y/k⌋₊≤⌊y⌋₊∧⌊y⌋₊ < k*⌊y/k⌋₊+k:=by
  have hk':(0:ℝ) < k:=by exact_mod_cast hk
  have hdivnn:0≤ y/k:=div_nonneg hy hk'.le
  refine ⟨Nat.le_floor ?_,?_⟩
  · push_cast
    have:=Nat.floor_le hdivnn
    calc ((k:ℝ)*⌊y/k⌋₊)=k*(y/k)-k*(y/k-⌊y/k⌋₊):=by ring
      _≤ k*(y/k):=by nlinarith [Nat.floor_le hdivnn]
      _=y:=mul_div_cancel₀ _ hk'.ne'
  · have hlt:y/k < ⌊y/k⌋₊+1:=Nat.lt_floor_add_one (y/k)
    have hy_lt:y < (k:ℝ)*(⌊y/k⌋₊+1):=by linarith [(div_lt_iff₀ hk').mp hlt]
    have:(⌊y⌋₊:ℝ) < (k:ℝ)*(⌊y/k⌋₊+1):=(Nat.floor_le hy).trans_lt hy_lt
    exact_mod_cast this
theorem Za5 (x:ℝ) (hx:x∈Set.Ico 1 6):E ν x=1:=by
  obtain ⟨h1,h6⟩:=hx
  have hx0:(0:ℝ)≤ x:=by linarith
  simp only [Za6,Nat.floor_eq_zero.mpr (by linarith:x/30 < 1)]
  have hflb:1≤⌊x⌋₊:=by rwa [Nat.one_le_floor_iff]
  have hfub:⌊x⌋₊≤5:=Nat.lt_succ_iff.mp (Nat.floor_lt' (by grind) |>.mpr h6)
  have h2:=Zhr hx0 (k:=2) (by norm_num)
  have h3:=Zhr hx0 (k:=3) (by norm_num)
  have h5:=Zhr hx0 (k:=5) (by norm_num)
  push_cast at h2 h3 h5
  rw [show ⌊x⌋₊=⌊x/2⌋₊+⌊x/3⌋₊+⌊x/5⌋₊+1 by omega]
  grind
theorem Za7 (x:ℝ) (hx:x≥0):E ν (x+30)=E ν x:=by
  have h (k:ℝ):(x+30)/k=x/k+(30/k):=by ring
  simp_rw [Za6,h 2,h 3,h 5,h 30]
  norm_num
  repeat rw [Nat.floor_add_ofNat (by positivity)]
  rw [Nat.floor_add_one (by positivity)]
  grind
theorem Za4 (x:ℝ) (hx:x≥0):0≤ E ν x∧E ν x≤1:=by
  have:∀ y,0≤ y→ y < 30→0≤ E ν y∧E ν y≤1:=fun y hy0 hy30 ↦ by
    simp only [Za6,Nat.floor_eq_zero.mpr (by linarith:y/30 < 1),
      Nat.cast_zero,add_zero]
    have h2:=Zhr hy0 (k:=2) (by norm_num)
    have h3:=Zhr hy0 (k:=3) (by norm_num)
    have h5:=Zhr hy0 (k:=5) (by norm_num)
    push_cast at h2 h3 h5
    have hfy:⌊y⌋₊ < 30:=Nat.floor_lt' (by norm_num) |>.mpr (by exact_mod_cast hy30)
    have hlb:⌊y/2⌋₊+⌊y/3⌋₊+⌊y/5⌋₊≤⌊y⌋₊:=by omega
    have hub:⌊y⌋₊≤⌊y/2⌋₊+⌊y/3⌋₊+⌊y/5⌋₊+1:=by omega
    have hlb':((⌊y/2⌋₊+⌊y/3⌋₊+⌊y/5⌋₊:ℕ):ℝ)≤(⌊y⌋₊:ℝ):=by exact_mod_cast hlb
    have hub':((⌊y⌋₊:ℕ):ℝ)≤((⌊y/2⌋₊+⌊y/3⌋₊+⌊y/5⌋₊+1:ℕ):ℝ):=by exact_mod_cast hub
    push_cast at hlb' hub'
    refine ⟨by linarith,by linarith⟩
  let y:=x-⌊x/30⌋₊*30
  have hy:0≤ y∧y < 30:=⟨by linarith [Nat.floor_le (by positivity:0≤ x/30)],by
    linarith [Nat.lt_floor_add_one (x/30)]⟩
  have hxy:E ν x=E ν y:=by
    have:x=y+⌊x/30⌋₊*30:=by ring
    rw [this]; induction ⌊x/30⌋₊ with
    | zero=> simp
    | succ n ih=> simp [add_mul,← add_assoc,Za7 _ (by linarith:y+n*30≥0),ih]
  exact hxy ▸ this y hy.1 hy.2
noncomputable def U (x:ℝ):ℝ:=ν.sum (fun m w ↦ w*T (x/m))
theorem Zrv (x:ℝ) (hx:x > 0):ψ x≥U x:=by
  unfold U Chebyshev.psi
  rw [T.Zz2,
    ← show Ioc 0 ⌊x⌋₊=Icc 1 ⌊x⌋₊ by ext n; simp; omega]
  gcongr with i
  have:=Za4 (x/i) (div_nonneg hx.le (by simp))
  grw [this.2,mul_one]
theorem Zrt (x:ℝ) (hx:x > 0):ψ x-ψ (x/6)≤ U x:=by
  unfold U Chebyshev.psi
  rw [T.Zz2,
    ← show Ioc 0 ⌊x⌋₊=Icc 1 ⌊x⌋₊ by ext n; simp; omega]
  have subset:Ioc 0 ⌊x/6⌋₊⊆Ioc 0 ⌊x⌋₊:=by
    apply Ioc_subset_Ioc_right
    gcongr
    exact div_le_self hx.le (by norm_num)
  rw [← sum_sdiff_eq_sub subset,← sum_sdiff subset]
  refine le_add_of_le_of_nonneg (sum_le_sum fun n hn ↦ ?_)
    (sum_nonneg fun n hn ↦ mul_nonneg vonMangoldt_nonneg ?_)
  · rw [Za5,mul_one]
    simp_all only [gt_iff_lt,Finset.mem_sdiff,Finset.mem_Ioc,not_and,not_le,Set.mem_Ico]
    refine ⟨one_le_div (by simp; grind)|>.mpr <| Nat.le_floor_iff hx.le |>.mp hn.1.2,?_⟩
    have:=hn.2 hn.1.1
    apply div_lt_iff₀ (by simp; grind)|>.mpr
    rw [Nat.floor_lt <| div_nonneg (by linarith) (by linarith)] at this
    have:=div_lt_iff₀ (by linarith)|>.mp this
    rwa [mul_comm] at this
  · exact Za4 _ (div_nonneg hx.le (by simp))|>.1
noncomputable def a:ℝ:=- ν.sum (fun m w ↦ w*log m/m)
lemma Zaj:a=(7/15)*Real.log 2+(3/10)*Real.log 3+(1/6)*Real.log 5:=by
  norm_num [a,Finsupp.sum,single_apply,Zz5]
  norm_num [Finset.sum,ν]
  grind [show (30:ℝ)=2*3*5 by ring,log_mul,log_mul]
theorem Zai:a∈Set.Icc 0.92129 0.92130:=by
  norm_num [ElementaryChebyshev.Zaj]
  constructor <;> nlinarith [Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_three_gt_d9,Real.log_three_lt_d9,Real.log_five_gt_d9,Real.log_five_lt_d9]
noncomputable def e (x:ℝ):ℝ:=
  (T x-(x*log x-x+1))
lemma Zaf.Zjk (x:ℝ):T x=x*log x-x+1+(e x):=by
  unfold e
  ring
lemma Zaf.Zjl (x:ℝ) (hx:1≤ x):|e x|≤ log x:=by
  rw [abs_le]
  unfold e
  constructor <;> linarith [T.ge x hx,T.le x hx]
lemma Zaf.Zjm (x:ℝ):
    U x=ν.sum (fun m w ↦ w*((x/m)*(log (x/m))))
         -ν.sum (fun m w ↦ w*(x/m))
         +ν.sum (fun _m w ↦ w)
         +ν.sum (fun m w ↦ w*e (x/m)):=by
  simp [U,Finsupp.sum,Zaf.Zjk,sub_eq_add_neg,add_mul,mul_comm,sum_add_distrib]
lemma Zaf.Zjn (x:ℝ) (hx:0 < x):
    ν.sum (fun m w ↦ w*((x/m)*log (x/m)))=a*x:=by
  have hx0:x ≠ 0:=ne_of_gt hx
  have ha:a=-(log 1/1-log 2/2-log 3/3-log 5/5+log 30/30):=by
    simp_rw [a,mul_div_assoc]; rw [Zz4 (fun m ↦ log m/m)]; push_cast; rfl
  rw [Zz4 (fun m ↦ (x/m)*log (x/m)),ha]
  simp [Real.log_div hx0]
  ring
lemma Zaf.Zjo (x:ℝ):ν.sum (fun m w ↦ w*(x/m))=0:=by
  rw [Zz4 (fun m ↦ x/m)]; push_cast; ring
lemma Zaf.Zjp:ν.sum (fun _ w ↦ w)=(-1:ℝ):=by
  have:=Zz4 (fun _ ↦ (1:ℝ)); simp at this; linarith
lemma Finsupp.Zao (A:Type*) (ν:A →₀ ℝ) (g:A→ℝ→ℝ):|ν.sum g|≤ν.sum |g|:=by
  simp_rw [Finsupp.sum.eq_1]
  exact abs_sum_le_sum_abs (fun i ↦ g i (ν i)) ν.support
theorem Zaf (x:ℝ) (hx:30≤ x):|U x-a*x|≤5*log x-5:=by
  have hxpos:0 < x:=lt_of_lt_of_le (by norm_num) hx
  rw [Zaf.Zjm,Zaf.Zjn x hxpos]
  ring_nf
  have hlin:ν.sum (fun m w ↦ x*w*(↑m)⁻¹)=0:=
    by simpa [div_eq_mul_inv,mul_assoc,mul_left_comm] using Zaf.Zjo x
  rw [hlin]; ring_nf; rw [Zaf.Zjp]
  grw [abs_add_le,Finsupp.Zao]
  norm_num
  have hsupp_eq:ν.support={1,2,3,5,30}:=Zz5
  have hmem_of_supp:∀ i∈ν.support,0 < i∧i≤30:=fun i hi ↦ by
    have:i∈({1,2,3,5,30}:Finset ℕ):=hsupp_eq ▸ hi
    simp only [mem_insert,mem_singleton] at this
    constructor <;> omega
  have h:ν.sum |fun m w ↦ w*e (x*(↑m)⁻¹)|≤ν.sum (fun m w ↦ |w| *log (x*(↑m)⁻¹)):=by
    apply Finsupp.sum_le_sum
    intro i hi
    simp only [Pi.abs_apply,abs_mul]
    obtain ⟨hi_pos,hi_le⟩:=hmem_of_supp i hi
    have hxi:1≤ x*(↑i)⁻¹:=by
      rw [le_mul_inv_iff₀ (by exact_mod_cast hi_pos)]
      linarith [show (i:ℝ)≤30 from by exact_mod_cast hi_le]
    gcongr; exact Zaf.Zjl _ hxi
  grw [h]
  have hlog_split:ν.sum (fun m w ↦ |w| *log (x*(m:ℝ)⁻¹)) =
      log x*ν.sum (fun m w ↦ |w|)-ν.sum (fun m w ↦ |w| *log (↑m:ℝ)):=by
    simp only [Finsupp.sum]
    conv_rhs=> rw [Finset.mul_sum,← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_pos:(0:ℝ) < m:=by exact_mod_cast (hmem_of_supp m hm).1
    rw [← div_eq_mul_inv,Real.log_div (ne_of_gt hxpos) (ne_of_gt hm_pos)]; ring
  rw [hlog_split]
  have expand_sum:∀ f:ℕ→ℝ→ℝ,(∀ n,f n 0=0) →
      ν.sum f=f 1 1+f 2 (-1)+f 3 (-1)+f 5 (-1)+f 30 1:=by
    intro f hf
    rw [Finsupp.sum_of_support_subset _ hsupp_eq.le _ (by intros; simp [hf])]
    simp only [sum_insert (by decide:(1:ℕ) ∉ ({2,3,5,30}:Finset ℕ)),
               sum_insert (by decide:(2:ℕ) ∉ ({3,5,30}:Finset ℕ)),
               sum_insert (by decide:(3:ℕ) ∉ ({5,30}:Finset ℕ)),
               sum_insert (by decide:(5:ℕ) ∉ ({30}:Finset ℕ)),
               sum_singleton,ν,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_apply]
    norm_num
    ring
  have habs:ν.sum (fun m w ↦ |w|)=5:=by
    rw [expand_sum _ (by intros; simp)]; norm_num
  have hgeq6:ν.sum (fun m w ↦ |w| *log m)≥6:=by
    have hsum_eq:ν.sum (fun m w ↦ |w| *log (m:ℝ))=log 2+log 3+log 5+log 30:=by
      rw [expand_sum _ (by intros; simp)]
      simp [log_one]
    have hlog30:log (30:ℝ)=log 2+log 3+log 5:=by
      calc
        log (30:ℝ)=log ((2*3:ℝ)*5):=by norm_num
        _=log (2*3:ℝ)+log 5:=
          log_mul (by norm_num) (by norm_num)
        _=log 2+log 3+log 5:=by
          rw [log_mul (by norm_num:(2:ℝ) ≠ 0)
            (by norm_num:(3:ℝ) ≠ 0)]
    rw [hlog30] at hsum_eq
    linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,
      Real.log_five_gt_d9]
  grw [hgeq6]; rw [habs]; linarith
theorem Zrw (x:ℝ) (hx:30≤ x):ψ x≥a*x-5*log x+5:=by
  have h2:=abs_sub_le_iff.mp (Zaf x hx)
  linarith [Zrv x (by linarith),h2.1]
theorem Zru (x:ℝ) (hx:30≤ x):ψ x-ψ (x/6)≤ a*x+5*log x-5:=by
  have h2:=abs_sub_le_iff.mp (Zaf x hx)
  linarith [Zrt x (by linarith),h2.2]
end ElementaryChebyshev
end
section
namespace Erdos469
noncomputable section
def Zna (r:Real):Nat →* Real where
  toFun n:=(n:Real)^r
  map_one':=by simp
  map_mul' m n:=by
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
@[simp] theorem Znb (r:Real) (n:Nat):
    Zna r n=(n:Real)^r:=rfl
def Zv1 (delta:Real) (y:Nat):Real:=
  ∏ p∈(y+1).primesBelow,(1-(p:Real)^(delta-1))⁻¹
theorem Zqh {delta:Real}
    (_hdelta_pos:0 < delta) (hdelta_lt_one:delta < 1)
    {p:Nat} (hp:p.Prime):
    0 < (p:Real)^(delta-1)∧(p:Real)^(delta-1) < 1:=by
  constructor
  · exact Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (sub_neg.mpr hdelta_lt_one)
theorem Zi5 {delta:Real}
    (hdelta_pos:0 < delta) (hdelta_lt_one:delta < 1) (y:Nat):
    HasSum
      (fun m:(y+1).smoothNumbers=> (m.1:Real)^(delta-1))
      (Zv1 delta y):=by
  have hprime:∀ {p:Nat},p.Prime →
      ‖Zna (delta-1) p‖ < 1:=by
    intro p hp
    rw [Znb,Real.norm_eq_abs,
      abs_of_pos (Zqh
        hdelta_pos hdelta_lt_one hp).1]
    exact (Zqh
      hdelta_pos hdelta_lt_one hp).2
  simpa [Zv1] using
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f:=Zna (delta-1)) hprime (y+1)).2
def Zv0 (x k:Nat):Finset k.smoothNumbers:=
  (Nat.smoothNumbersUpTo x k).attach.map
    { toFun:=fun n =>
        ⟨n.1,(Nat.mem_smoothNumbersUpTo.mp n.2).2⟩
      inj':=by
        intro m n h
        apply Subtype.ext
        exact congrArg (fun z:k.smoothNumbers=> z.1) h }
@[simp] theorem Zbf (x k:Nat):
    (Zv0 x k).card =
      (Nat.smoothNumbersUpTo x k).card:=by
  simp [Zv0]
theorem Zlr {x k:Nat}
    {m:k.smoothNumbers} (hm:m∈Zv0 x k):
    m.1≤ x:=by
  simp only [Zv0,Finset.mem_map] at hm
  obtain ⟨n,_,hn⟩:=hm
  subst m
  exact (Nat.mem_smoothNumbersUpTo.mp n.2).1
theorem Zbg {x y:Nat} {delta:Real}
    (_hx:0 < x) (hdelta_pos:0 < delta) (hdelta_lt_one:delta < 1):
    ((Nat.smoothNumbersUpTo x (y+1)).card:Real) ≤
      (x:Real)^(1-delta)*Zv1 delta y:=by
  let s:Real:=1-delta
  let terms:=Zv0 x (y+1)
  have hs_pos:0 < s:=sub_pos.mpr hdelta_lt_one
  have hEuler:=Zi5
    hdelta_pos hdelta_lt_one y
  have hnonneg (m:(y+1).smoothNumbers):
      0≤(m.1:Real)^(delta-1):=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpoint (m:(y+1).smoothNumbers) (hm:m∈terms):
      1≤(x:Real)^s*(m.1:Real)^(delta-1):=by
    have hmPos:0 < m.1:=
      Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers m.2)
    have hmx:m.1≤ x:=Zlr hm
    have hpow:(m.1:Real)^s≤(x:Real)^s:=by
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hmx) hs_pos.le
    calc
      1=(m.1:Real)^s*(m.1:Real)^(delta-1):=by
        rw [← Real.rpow_add (by exact_mod_cast hmPos)]
        simp [s]
      _≤(x:Real)^s*(m.1:Real)^(delta-1):=
        mul_le_mul_of_nonneg_right hpow (hnonneg m)
  calc
    ((Nat.smoothNumbersUpTo x (y+1)).card:Real) =
        ∑ m∈terms,(1:Real):=by
      simp [terms]
    _≤∑ m∈terms,
        (x:Real)^s*(m.1:Real)^(delta-1):=by
      exact Finset.sum_le_sum fun m hm=> hpoint m hm
    _=(x:Real)^s *
        ∑ m∈terms,(m.1:Real)^(delta-1):=by
      rw [Finset.mul_sum]
    _≤(x:Real)^s*Zv1 delta y:=by
      apply mul_le_mul_of_nonneg_left _
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (hEuler.summable.sum_le_tsum terms
        (fun m _=> hnonneg m)).trans_eq hEuler.tsum_eq
    _=(x:Real)^(1-delta) *
        Zv1 delta y:=rfl
def Zry:Real:=
  (1-(2:Real)^(-(1/2:Real)))⁻¹
theorem Zrz:0 < Zry:=by
  apply inv_pos.mpr
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by norm_num))
theorem Zio {u:Real}
    (hu_nonneg:0≤ u)
    (hu_le:u≤(2:Real)^(-(1/2:Real))):
    (1-u)⁻¹≤ Real.exp (Zry*u):=by
  let c:Real:=(2:Real)^(-(1/2:Real))
  have hc_lt_one:c < 1:=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hden_pos:0 < 1-u:=sub_pos.mpr (hu_le.trans_lt hc_lt_one)
  have hcden_pos:0 < 1-c:=sub_pos.mpr hc_lt_one
  have hlog:-Real.log (1-u)≤(1-u)⁻¹-1:=by
    linarith [Real.one_sub_inv_le_log_of_pos hden_pos]
  have hrewrite:(1-u)⁻¹-1=u*(1-u)⁻¹:=by
    field_simp
    ring
  have hinv:(1-u)⁻¹≤(1-c)⁻¹:=by
    exact (inv_le_inv₀ hden_pos hcden_pos).2 (sub_le_sub_left hu_le 1)
  have hexponent:-Real.log (1-u)≤ Zry*u:=by
    calc
      -Real.log (1-u)≤(1-u)⁻¹-1:=hlog
      _=u*(1-u)⁻¹:=hrewrite
      _≤ u*(1-c)⁻¹:=
        mul_le_mul_of_nonneg_left hinv hu_nonneg
      _=Zry*u:=by
        simp [Zry,c,mul_comm]
  calc
    (1-u)⁻¹=Real.exp (-Real.log (1-u)):=by
      rw [Real.exp_neg,Real.exp_log hden_pos]
    _≤ Real.exp (Zry*u):=
      Real.exp_le_exp.mpr hexponent
theorem Zqg {delta:Real}
    (hdelta_le_half:delta≤1/2) {p:Nat} (hp:p.Prime):
    (p:Real)^(delta-1)≤(2:Real)^(-(1/2:Real)):=by
  calc
    (p:Real)^(delta-1)≤(p:Real)^(-(1/2:Real)):=by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast hp.one_le
      · linarith
    _≤(2:Real)^(-(1/2:Real)):=by
      exact Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by exact_mod_cast hp.two_le) (by norm_num)
end
end Erdos469
end
section
noncomputable section
namespace BG
open Finset Nat Real ArithmeticFunction
noncomputable def Zlf (n:ℕ):ℝ:=
  ∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d/(d:ℝ)
noncomputable def Zpq (n:ℕ):ℝ:=
  ∑ p∈Nat.primesLE n,Real.log p/(p:ℝ)
private noncomputable def Zle (n:ℕ):ℝ:=
  (∑ d∈Ioc 0 n,
    ArithmeticFunction.vonMangoldt d*(n/d:ℕ))/(n:ℝ)
private noncomputable def Znj (n:ℕ):ℝ:=
  ∑ d∈Ioc 0 n,
    (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d)/(d:ℝ)
theorem Zvs (n:ℕ):
    (∑ m∈Ioc 0 n,Real.log m)=Real.log n !:=by
  induction n with
  | zero=> simp
  | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n),ih,Nat.factorial_succ,
        Nat.cast_mul,Real.log_mul]
      · ring
      · exact_mod_cast Nat.succ_ne_zero n
      · exact_mod_cast Nat.factorial_ne_zero n
theorem Zvt (n:ℕ):
    (∑ m∈Ioc 0 n,Real.log m) =
      ∑ d∈Ioc 0 n,
        ArithmeticFunction.vonMangoldt d*(n/d:ℕ):=by
  calc
    (∑ m∈Ioc 0 n,Real.log m) =
        ∑ m∈Ioc 0 n,
          (ArithmeticFunction.vonMangoldt*ArithmeticFunction.zeta) m:=by
      apply sum_congr rfl
      intro m hm
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
    _=_:=ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
      ArithmeticFunction.vonMangoldt n
private theorem Zhp {n:ℕ} (hn:0 < n):
    Zle n≤ Zlf n:=by
  unfold Zle Zlf
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro d hd
  have hdPos:0 < d:=(Finset.mem_Ioc.mp hd).1
  have hfloor:((n/d:ℕ):ℝ)/n≤1/(d:ℝ):=by
    rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hdPos)]
    norm_cast
    simpa only [one_mul] using Nat.div_mul_le_self n d
  calc
    ArithmeticFunction.vonMangoldt d*(n/d:ℕ)/(n:ℝ) =
        ArithmeticFunction.vonMangoldt d*(((n/d:ℕ):ℝ)/n):=by
      ring
    _≤ ArithmeticFunction.vonMangoldt d*(1/(d:ℝ)):=
      mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
    _=ArithmeticFunction.vonMangoldt d/(d:ℝ):=by ring
private theorem Zi3 {n:ℕ} (hn:0 < n):
    Zlf n≤ Zle n+Chebyshev.psi n/n:=by
  unfold Zlf Zle
  calc
    (∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d/(d:ℝ)) ≤
        ∑ d∈Ioc 0 n,
          (ArithmeticFunction.vonMangoldt d*(n/d:ℕ)/(n:ℝ) +
            ArithmeticFunction.vonMangoldt d/(n:ℝ)):=by
      apply Finset.sum_le_sum
      intro d hd
      have hdPos:0 < d:=(Finset.mem_Ioc.mp hd).1
      have hmod:=Nat.mod_lt n hdPos
      have hdecomp:=Nat.div_add_mod n d
      have hnd:n≤(n/d+1)*d:=by
        calc
          n=d*(n/d)+n % d:=hdecomp.symm
          _≤ d*(n/d)+d:=Nat.add_le_add_left hmod.le _
          _=(n/d+1)*d:=by
            rw [Nat.add_mul,one_mul,Nat.mul_comm (n/d) d]
      have hfloor:(1:ℝ)/d ≤
          ((n/d:ℕ):ℝ)/n+1/n:=by
        calc
          (1:ℝ)/d≤((n/d+1:ℕ):ℝ)/n:=by
            rw [div_le_div_iff₀ (by exact_mod_cast hdPos) (by exact_mod_cast hn)]
            norm_cast
            simpa only [one_mul] using hnd
          _=((n/d:ℕ):ℝ)/n+1/n:=by
            push_cast
            ring
      calc
        ArithmeticFunction.vonMangoldt d/(d:ℝ) =
            ArithmeticFunction.vonMangoldt d*(1/(d:ℝ)):=by ring
        _≤ ArithmeticFunction.vonMangoldt d *
            (((n/d:ℕ):ℝ)/n+1/n):=
          mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
        _=ArithmeticFunction.vonMangoldt d*(n/d:ℕ)/(n:ℝ) +
            ArithmeticFunction.vonMangoldt d/(n:ℝ):=by ring
    _=(∑ d∈Ioc 0 n,
          ArithmeticFunction.vonMangoldt d*(n/d:ℕ))/(n:ℝ) +
        Chebyshev.psi n/n:=by
      rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
      congr 2
      simp [Chebyshev.psi]
private theorem Zkh {n:ℕ} (hn:0 < n):
    Real.log n-1≤ Zle n:=by
  have hsum:=Zvt n
  have hfactorial:=Zvs n
  have hstirling:=Stirling.le_log_factorial_stirling hn.ne'
  have hlogn:0≤ Real.log n:=Real.log_natCast_nonneg n
  have hlog2pi:0≤ Real.log (2*Real.pi):=by
    apply Real.log_nonneg
    nlinarith [Real.pi_gt_three]
  have hbasic:(n:ℝ)*Real.log n-n≤ Real.log n !:=by
    linarith
  unfold Zle
  rw [← hsum,hfactorial]
  apply (le_div_iff₀ (by exact_mod_cast hn)).2
  nlinarith
private theorem Zhq {n:ℕ} (hn:0 < n):
    Zle n≤ Real.log n:=by
  have hsum:=Zvt n
  have hfactorial:=Zvs n
  have hfacReal:(n !:ℝ)≤(n:ℝ)^n:=by
    exact_mod_cast Nat.factorial_le_pow n
  have hlogFac:Real.log (n !:ℝ)≤ Real.log ((n:ℝ)^n):=by
    exact Real.strictMonoOn_log.monotoneOn
      (by simp only [Set.mem_Ioi]; positivity)
      (by simp only [Set.mem_Ioi]; positivity) hfacReal
  rw [Real.log_pow] at hlogFac
  unfold Zle
  rw [← hsum,hfactorial]
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  nlinarith
theorem Zam (n:ℕ):
    |Zlf n-Real.log n|≤ Real.log 4+4:=by
  rcases n.eq_zero_or_pos with rfl | hn
  · have hC:(0:ℝ)≤ Real.log 4+4:=by
      have hlog4:(0:ℝ)≤ Real.log (4:ℝ):=
        Real.log_nonneg (by norm_num)
      linarith
    simpa [Zlf] using hC
  have hlowerFloor:=Zkh hn
  have hupperFloor:=Zhq hn
  have hfloorLe:=Zhp hn
  have hharmonicUpper:=Zi3 hn
  have hpsi:=Chebyshev.psi_le_const_mul_self
    (show (0:ℝ)≤ n by positivity)
  have hpsiDiv:Chebyshev.psi n/n≤ Real.log 4+4:=by
    apply (div_le_iff₀ (by exact_mod_cast hn)).2
    simpa [mul_comm] using hpsi
  rw [abs_le]
  constructor
  · have hC:(1:ℝ)≤ Real.log 4+4:=by
      have hlog4:(0:ℝ)≤ Real.log (4:ℝ):=
        Real.log_nonneg (by norm_num)
      linarith
    linarith
  · linarith
private theorem Zlg (n:ℕ):
    Zlf n =
      Zpq n+Znj n:=by
  classical
  unfold Zlf Zpq
    Znj
  calc
    (∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d/(d:ℝ)) =
        ∑ d∈Ioc 0 n,
          ((if d.Prime then ArithmeticFunction.vonMangoldt d else 0)/(d:ℝ) +
            (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d)/(d:ℝ)):=by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hp:d.Prime <;> simp [hp]
    _=(∑ d∈Ioc 0 n,
          (if d.Prime then ArithmeticFunction.vonMangoldt d else 0)/(d:ℝ)) +
        ∑ d∈Ioc 0 n,
          (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d)/(d:ℝ):=by
      rw [Finset.sum_add_distrib]
    _=_:=by
      congr 1
      calc
        (∑ d∈Ioc 0 n,
            (if d.Prime then ArithmeticFunction.vonMangoldt d else 0)/(d:ℝ)) =
            ∑ p∈(Ioc 0 n).filter Nat.Prime,
              ArithmeticFunction.vonMangoldt p/(p:ℝ):=by
          simp only [ite_div,zero_div,Finset.sum_filter]
        _=∑ p∈Nat.primesLE n,
              ArithmeticFunction.vonMangoldt p/(p:ℝ):=by
          apply Finset.sum_congr
          · rw [Nat.primesLE_eq_filter_Icc_one]
            ext p
            simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hp,hpn⟩,hprime⟩
              exact ⟨⟨Nat.succ_le_iff.mpr hp,hpn⟩,hprime⟩
            · rintro ⟨⟨hp,hpn⟩,hprime⟩
              exact ⟨⟨Nat.succ_le_iff.mp hp,hpn⟩,hprime⟩
          · intro p hp
            rfl
        _=∑ p∈Nat.primesLE n,Real.log p/(p:ℝ):=by
          apply Finset.sum_congr rfl
          intro p hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime
            (Nat.prime_of_mem_primesLE hp)]
private theorem Zxh:
    Summable fun n:ℕ =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)/(n:ℝ):=by
  let : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have hcast:∀ n:ℕ,(n:ZMod 1)=0:=
    fun n=> Subsingleton.elim _ _
  simpa [ArithmeticFunction.vonMangoldt.residueClass,hcast] using
    (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
      (0:ZMod 1))
theorem Zgk:
    ∃ C:ℝ,∀ n:ℕ,
      |Zpq n-Real.log n|≤ C:=by
  let f:ℕ→ℝ:=fun d =>
    (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d)/(d:ℝ)
  refine ⟨Real.log 4+4+∑' d:ℕ,f d,fun n=> ?_⟩
  have hfNonneg (d:ℕ):0≤ f d:=by
    unfold f
    split_ifs <;> positivity
  have hfSummable:Summable f:=Zxh
  have hnonprimeNonneg:0≤ Znj n:=by
    change 0≤∑ d∈Ioc 0 n,f d
    exact Finset.sum_nonneg fun d hd=> hfNonneg d
  have hnonprimeLe:Znj n≤∑' d:ℕ,f d:=by
    change (∑ d∈Ioc 0 n,f d)≤∑' d:ℕ,f d
    exact hfSummable.sum_le_tsum (Ioc 0 n) fun d hd=> hfNonneg d
  have hsplit:=Zlg n
  have heq:Zpq n-Real.log n =
      (Zlf n-Real.log n) -
        Znj n:=by
    rw [hsplit]
    ring
  rw [heq]
  calc
    |(Zlf n-Real.log n) -
        Znj n| ≤
        |Zlf n-Real.log n| +
          |Znj n|:=abs_sub _ _
    _≤(Real.log 4+4)+(∑' d:ℕ,f d):=by
      apply add_le_add (Zam n)
      rwa [abs_of_nonneg hnonprimeNonneg]
end BG
end
end
section
open scoped BigOperators Topology
namespace E38
def maxP (n:ℕ):ℕ:=max 1 (n.primeFactors.sup id)
@[simp] lemma Zjg:maxP 0=1:=by
  simp [maxP]
@[simp] lemma Zjd:maxP 1=1:=by
  simp [maxP]
lemma Zoh (n:ℕ):1≤ maxP n:=
  le_max_left _ _
lemma Zqd {n p:ℕ} (hn:n ≠ 0)
    (hp:p.Prime) (hpn:p∣n):p≤ maxP n:=by
  exact (Finset.le_sup (f:=id) (hp.mem_primeFactors hpn hn)).trans
    (le_max_right _ _)
lemma Zj6 {n y:ℕ} (hy:1≤ y)
    (h:∀ p,p.Prime→ p∣n→ p≤ y):maxP n≤ y:=by
  apply max_le hy
  apply Finset.sup_le
  intro p hp
  exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
lemma Zj9 {n:ℕ} (hn:1 < n):
    maxP n∈n.primeFactors:=by
  have hs:n.primeFactors.sup id∈n.primeFactors:=by
    simpa using Finset.sup_mem_of_nonempty (f:=id)
      (Nat.nonempty_primeFactors.mpr hn)
  have h1:1≤ n.primeFactors.sup id:=
    (Nat.prime_of_mem_primeFactors hs).one_le
  simpa [maxP,max_eq_right h1] using hs
lemma Zjf {n:ℕ} (hn:1 < n):
    (maxP n).Prime:=
  Nat.prime_of_mem_primeFactors (Zj9 hn)
lemma Zj4 {n:ℕ} (hn:1 < n):
    maxP n∣n:=
  Nat.dvd_of_mem_primeFactors (Zj9 hn)
lemma Zj8 {n:ℕ} (hn:1≤ n):
    maxP n≤ n:=by
  apply max_le hn
  exact Finset.sup_le fun _ hp=> Nat.le_of_mem_primeFactors hp
@[simp] lemma Zjc {p:ℕ} (hp:p.Prime):
    maxP p=p:=by
  simp [maxP,hp.primeFactors,max_eq_right hp.one_le]
lemma Zje (n:ℕ) {k:ℕ} (hk:k ≠ 0):
    maxP (n^k)=maxP n:=by
  simp only [maxP,Nat.primeFactors_pow n hk]
lemma Zjb {m n:ℕ} (hm:m ≠ 0) (hn:n ≠ 0):
    maxP (m*n)=max (maxP m) (maxP n):=by
  simp only [maxP,Nat.primeFactors_mul hm hn,Finset.sup_union]
  change max 1 (max (m.primeFactors.sup id) (n.primeFactors.sup id)) =
    max (max 1 (m.primeFactors.sup id)) (max 1 (n.primeFactors.sup id))
  omega
def prodI (u v:ℕ):ℕ:=∏ n∈Finset.Icc u v,n
@[simp] lemma Zin (n:ℕ):prodI n n=n:=by
  simp [prodI]
lemma Zim {u v:ℕ} (hu:1≤ u):0 < prodI u v:=by
  apply Finset.prod_pos
  intro n hn
  exact lt_of_lt_of_le (by omega:0 < u) (Finset.mem_Icc.mp hn).1
lemma Zdo {u v n:ℕ} (hn:n∈Finset.Icc u v):
    n∣prodI u v:=
  Finset.dvd_prod_of_mem id hn
def topP (u v:ℕ):ℕ:=maxP (prodI u v)
def BadInt (u v:ℕ):Prop:=
  1≤ u∧u≤ v∧1 < prodI u v ∧
    topP u v^2∣prodI u v
def BadPt (n:ℕ):Prop:=
  ∃ u v:ℕ,BadInt u v∧u≤ n∧n≤ v
def Anchor (n:ℕ):Prop:=2≤ n∧maxP n^2∣n
@[simp] lemma Zaw (n:ℕ):
    BadInt n n↔Anchor n:=by
  simp only [BadInt,topP,Zin,le_refl,
    true_and,Anchor]
  omega
lemma Anchor.Zax {n:ℕ} (hn:Anchor n):BadPt n:=
  ⟨n,n,(Zaw n).mpr hn,le_rfl,le_rfl⟩
lemma BadPt.pos {n:ℕ} (hn:BadPt n):0 < n:=by
  obtain ⟨u,v,hu,hun,hnv⟩:=hn
  exact lt_of_lt_of_le (by have:=hu.1; omega:0 < u) hun
noncomputable section
def badSet (N:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 N).filter BadPt
def anchors (N:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 N).filter Anchor
@[simp] lemma Zlj {N n:ℕ}:
    n∈badSet N↔1≤ n∧n≤ N∧BadPt n:=by
  classical
  simp [badSet,and_assoc]
@[simp] lemma Zlq {N n:ℕ}:
    n∈anchors N↔1≤ n∧n≤ N∧Anchor n:=by
  classical
  simp [anchors,and_assoc]
lemma Zub (N:ℕ):
    anchors N⊆badSet N:=by
  intro n hn
  obtain ⟨hn1,hnN,hbad⟩:=Zlq.mp hn
  exact Zlj.mpr ⟨hn1,hnN,hbad.Zax⟩
def B (x:ℝ):ℝ:=((badSet ⌊x⌋₊).card:ℝ)
def A (x:ℝ):ℝ:=((anchors ⌊x⌋₊).card:ℝ)
end
end E38
end
section
namespace E38
noncomputable section
def Zyg (s:Finset ℕ) (k:ℕ) (f:Fin k→ s):ℕ:=
  ∏ i,(f i).val
def Zpr (s:Finset ℕ) (k:ℕ):Finset ℕ:=
  Finset.univ.image (Zyg s k)
def Zr4 (s:Finset ℕ) (k n:ℕ):ℕ:=
  (Finset.univ.filter fun f:Fin k→ s=> Zyg s k f=n).card
lemma Zqn {s:Finset ℕ} {k:ℕ}
    (hs:∀ p∈s,p.Prime) {f g:Fin k→ s}
    (hfg:Zyg s k f=Zyg s k g):
    (List.ofFn fun i=> (f i).val).Perm (List.ofFn fun i=> (g i).val):=by
  have hf:∀ p∈List.ofFn (fun i=> (f i).val),p.Prime:=by
    rw [List.forall_mem_ofFn_iff]
    exact fun i=> hs _ (f i).property
  have hg:∀ p∈List.ofFn (fun i=> (g i).val),p.Prime:=by
    rw [List.forall_mem_ofFn_iff]
    exact fun i=> hs _ (g i).property
  exact (Nat.primeFactorsList_unique
    (by simpa only [List.prod_ofFn,Zyg] using hfg) hf).trans
    (Nat.primeFactorsList_unique (List.prod_ofFn) hg).symm
lemma Zyp (s:Finset ℕ) (k:ℕ):
    Function.Injective (fun f:Fin k→ s=> List.ofFn fun i=> (f i).val):=by
  intro f g hfg
  have h:=List.ofFn_injective hfg
  funext i
  exact Subtype.ext (congrFun h i)
lemma Zr6 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    (k n:ℕ):Zr4 s k n≤ k.factorial:=by
  classical
  let t:=Finset.univ.filter fun f:Fin k→ s=> Zyg s k f=n
  change t.card≤ k.factorial
  rcases t.eq_empty_or_nonempty with ht | ⟨g,hg⟩
  · simp [ht]
  have hgprod:Zyg s k g=n:=(Finset.mem_filter.mp hg).2
  let l:=List.ofFn fun i=> (g i).val
  calc
    t.card≤ l.permutations.toFinset.card:=by
      apply Finset.card_le_card_of_injOn
        (fun f:Fin k→ s=> List.ofFn fun i=> (f i).val)
      · intro f hf
        apply List.mem_toFinset.mpr
        apply List.mem_permutations.mpr
        exact Zqn hs
          ((Finset.mem_filter.mp hf).2.trans hgprod.symm)
      · exact (Zyp s k).injOn
    _≤ l.permutations.length:=List.toFinset_card_le _
    _=k.factorial:=by simp [l,List.length_permutations]
lemma Zx5 (s:Finset ℕ) (k:ℕ):
    ∑ n∈Zpr s k,Zr4 s k n=s.card^k:=by
  classical
  have h:=Finset.card_eq_sum_card_image (Zyg s k)
    (Finset.univ:Finset (Fin k→ s))
  simpa [Zpr,Zr4] using h.symm
lemma Zx6 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    (k:ℕ):
    ∑ n∈Zpr s k,Zr4 s k n^2 ≤
      k.factorial*s.card^k:=by
  calc
    _≤∑ n∈Zpr s k,k.factorial*Zr4 s k n:=by
      apply Finset.sum_le_sum
      intro n _hn
      simpa [pow_two] using
        Nat.mul_le_mul_right (Zr4 s k n)
          (Zr6 hs k n)
    _=k.factorial*s.card^k:=by rw [← Finset.mul_sum,Zx5]
lemma Zxa {s:Finset ℕ} (k:ℕ) {R:Type*} [Semiring R]
    (F:ℕ→ R):
    (∑ f:Fin k→ s,F (Zyg s k f)) =
      ∑ n∈Zpr s k,(Zr4 s k n:R)*F n:=by
  classical
  have h:=Finset.sum_fiberwise_of_maps_to
    (fun f (_:f∈(Finset.univ:Finset (Fin k→ s))) =>
      Finset.mem_image_of_mem (Zyg s k) (Finset.mem_univ f))
    (fun f=> F (Zyg s k f))
  rw [← h]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    _=∑ _f∈Finset.univ.filter (fun f:Fin k→ s=> Zyg s k f=n),F n:=by
      apply Finset.sum_congr rfl
      intro f hf
      rw [(Finset.mem_filter.mp hf).2]
    _=_:=by simp [Zr4]
lemma Zwc (s:Finset ℕ) (k:ℕ) {R:Type*} [CommSemiring R]
    (χ:ℕ →* R):
    (∑ p∈s,χ p)^k =
      ∑ n∈Zpr s k,(Zr4 s k n:R)*χ n:=by
  classical
  calc
    (∑ p∈s,χ p)^k=∏ _i:Fin k,∑ p:s,χ p.val:=by
      rw [← Finset.sum_subtype s (by simp) (fun p=> χ p)]
      simp
    _=∑ f:Fin k→ s,∏ i,χ (f i).val:=Fintype.prod_sum _
    _=∑ f:Fin k→ s,χ (Zyg s k f):=by
      simp only [Zyg,map_prod]
    _=_:=Zxa k χ
lemma Zps {s:Finset ℕ} {P k:ℕ}
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P):
    Zpr s k⊆Finset.Ioc 0 (P^k):=by
  classical
  intro n hn
  obtain ⟨f,_hf,rfl⟩:=Finset.mem_image.mp hn
  apply Finset.mem_Ioc.mpr
  constructor
  · exact Finset.prod_pos fun i _=> (hs _ (f i).property).pos
  · calc
      Zyg s k f≤∏ _i:Fin k,P:=
        Finset.prod_le_prod' fun i _=> hP _ (f i).property
      _=P^k:=by simp
end
end E38
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BG
noncomputable def Zcp
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ r,∑ s∈Finset.univ.erase r,
    u r*star (u s) *
      (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ)
namespace CosecantHilbert
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def Zct (x:ι→ℝ):Matrix ι ι ℂ:=fun r s =>
  if r=s then 0
  else (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ)
def Zi6 (x:ι→ℝ):Matrix ι ι ℂ:=
  Complex.I • Zct x
def Zva (x:ι→ℝ) (u:ι→ℂ) (s:ι):ℂ:=
  ∑ r∈Finset.univ.erase s,
    u r*(((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ)
omit [Fintype ι] in
lemma Zcu (x:ι→ℝ) (r:ι):Zct x r r=0:=by
  simp [Zct]
omit [Fintype ι] in
lemma Zcv (x:ι→ℝ) (r s:ι):
    Zct x s r=-Zct x r s:=by
  by_cases hrs:r=s
  · subst s
    simp [Zct]
  · rw [Zct,Zct,if_neg hrs,if_neg (Ne.symm hrs)]
    rw [show x s-x r=-(x r-x s) by ring,mul_neg,Real.sin_neg,inv_neg]
    norm_cast
omit [Fintype ι] in
lemma Zvn (x:ι→ℝ) (r s:ι):
    star (Zct x r s)=Zct x r s:=by
  by_cases hrs:r=s
  · subst s
    simp [Zct]
  · rw [Zct,if_neg hrs]
    exact Complex.conj_ofReal _
omit [Fintype ι] in
lemma Zi7 (x:ι→ℝ):
    (Zi6 x).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro r s
  change star (Complex.I*(Zct x) s r) =
    Complex.I*(Zct x) r s
  calc
    star (Complex.I*(Zct x) s r) =
        star Complex.I*star ((Zct x) s r):=by rw [star_mul']
    _=(-Complex.I)*(Zct x) s r:=by
      rw [show star Complex.I=-Complex.I by exact Complex.conj_I,
        Zvn]
    _=(-Complex.I)*(-(Zct x) r s):=by
      rw [Zcv]
    _=Complex.I*(Zct x) r s:=by ring
lemma Zvb (x:ι→ℝ) (u:ι→ℂ) (s:ι):
    Zva x u s=-(Zct x *ᵥ u) s:=by
  have hdiag:(Zct x) s s*u s=0:=by
    rw [Zcu,zero_mul]
  have hsum:
      ∑ i∈Finset.univ.erase s,(Zct x) s i*u i =
        ∑ i,(Zct x) s i*u i:=
    Finset.sum_erase Finset.univ hdiag
  rw [Zva,mulVec,dotProduct,← hsum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs:r ≠ s:=Finset.ne_of_mem_erase hr
  rw [show (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) =
      (Zct x) r s by simp [Zct,hrs]]
  rw [Zcv]
  ring
lemma Zvc
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (hu:Zi6 x *ᵥ u=(μ:ℂ) • u) (s:ι):
    Zva x u s=Complex.I*μ*u s:=by
  have hs:=congr_fun hu s
  rw [Zvb]
  have hs':Complex.I*(Zct x *ᵥ u) s=(μ:ℂ)*u s:=by
    simpa only [Zi6,smul_mulVec,Pi.smul_apply,smul_eq_mul]
      using hs
  calc
    -(Zct x *ᵥ u) s =
        Complex.I*(Complex.I*(Zct x *ᵥ u) s):=by
          rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
    _=Complex.I*((μ:ℂ)*u s):=by rw [hs']
    _=Complex.I*μ*u s:=by ring
lemma Zw1 (a:ι) (f:ι→ℂ):
    ∑ b∈Finset.univ.erase a,f b=∑ b,if b=a then 0 else f b:=by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero,zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter,Finset.mem_erase,ne_eq,Finset.mem_univ]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂,h₁⟩
lemma Zcr
    (x:ι→ℝ) (u:ι→ℂ):
    Zcp x u=∑ s,star (u s)*Zva x u s:=by
  simp_rw [Zcp,Zva,Finset.mul_sum,
    Zw1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrs:r=s
  · subst s
    simp
  · simp [hrs,Ne.symm hrs]
    ring
end CosecantHilbert
end BG
end
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BG.CosecantHilbert
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
def Zck (x:ι→ℝ) (u:ι→ℂ) (r:ι):ℂ:=
  ∑ s∈Finset.univ.erase r,
    star (u s)*(((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ)
def Zmi (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ r,∑ s∈Finset.univ.erase r,
    star (u s)*u s *
      (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ)^2
def Zmk (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ r,∑ s∈Finset.univ.erase r,
    ∑ t∈(Finset.univ.erase r).erase s,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
        (((Real.sin (Real.pi*(x r-x t)))⁻¹:ℝ):ℂ)
lemma Zbi (x:ι→ℝ) (u:ι→ℂ):
    (∑ r,(Complex.normSq (Zck x u r):ℂ)) =
      Zmi x u+Zmk x u:=by
  rw [Zmi,Zmk,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  rw [Zck,Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [map_sum,map_mul,Complex.conj_ofReal]
  simp_rw [starRingEnd_apply,star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  have hsmem:s∈Finset.univ.erase r:=hs
  rw [← Finset.sum_erase_add (Finset.univ.erase r)
    (fun t =>
      star (u s) *
        ↑(Real.sin (Real.pi*(x r-x s)))⁻¹ *
        (u t*↑(Real.sin (Real.pi*(x r-x t)))⁻¹)) hsmem]
  ring_nf
lemma Zob (f:ι→ι→ℂ):
    (∑ s,∑ r∈Finset.univ.erase s,f r s) =
      ∑ r,∑ s∈Finset.univ.erase r,f r s:=by
  simp_rw [Zw1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h:r=s
  · subst s
    simp
  · simp [h,Ne.symm h]
omit [Fintype ι] in
private lemma Zw2 (S:Finset ι) (a:ι) (f:ι→ℂ):
    ∑ b∈S.erase a,f b=∑ b∈S,if b=a then 0 else f b:=by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero,zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter,Finset.mem_erase,ne_eq]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂,h₁⟩
omit [Fintype ι] in
lemma Zoc (S:Finset ι) (f:ι→ι→ℂ):
    (∑ s∈S,∑ r∈S.erase s,f s r) =
      ∑ r∈S,∑ s∈S.erase r,f s r:=by
  simp_rw [Zw2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h:r=s
  · subst s
    simp
  · simp [h,Ne.symm h]
def Zd0 (x:ι→ℝ) (r s:ι):ℝ:=
  Real.cos (Real.pi*(x r-x s)) *
    (Real.sin (Real.pi*(x r-x s)))⁻¹
def Za3 (x:ι→ℝ):Prop:=
  ∀ r s t,r ≠ s→ r ≠ t→ s ≠ t →
    (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
        (((Real.sin (Real.pi*(x r-x t)))⁻¹:ℝ):ℂ) =
      (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        ((Zd0 x r s:ℂ)-(Zd0 x r t:ℂ))
end SourceCancellation
end BG.CosecantHilbert
end
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BG.CosecantHilbert
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
private def Zmf (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ r,∑ s∈Finset.univ.erase r,
    ∑ t∈(Finset.univ.erase r).erase s,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r s:ℂ)
private def Zmg (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ r,∑ s∈Finset.univ.erase r,
    ∑ t∈(Finset.univ.erase r).erase s,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r t:ℂ)
lemma Zml
    (x:ι→ℝ) (u:ι→ℂ) (htrig:Za3 x):
    Zmk x u =
      Zmf x u-Zmg x u:=by
  rw [Zmk,Zmf,Zmg,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hrs:r ≠ s:=Ne.symm (Finset.ne_of_mem_erase hs)
  have htr:t ≠ r:=by
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have hts:t ≠ s:=Finset.ne_of_mem_erase ht
  have hi:=htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
  calc
    star (u s)*u t *
        (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
        (((Real.sin (Real.pi*(x r-x t)))⁻¹:ℝ):ℂ) =
      (star (u s)*u t) *
        ((((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
        (((Real.sin (Real.pi*(x r-x t)))⁻¹:ℝ):ℂ)):=by ring
    _=(star (u s)*u t) *
        ((((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        ((Zd0 x r s:ℂ)-(Zd0 x r t:ℂ))):=by rw [hi]
    _=star (u s)*u t *
          (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
          (Zd0 x r s:ℂ) -
        star (u s)*u t *
          (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
          (Zd0 x r t:ℂ):=by ring
omit [Fintype ι] [DecidableEq ι] in
lemma Zd2 (x:ι→ℝ) (r s:ι):
    Zd0 x s r=-Zd0 x r s:=by
  rw [Zd0,Zd0]
  rw [show x s-x r=-(x r-x s) by ring,mul_neg,Real.cos_neg,
    Real.sin_neg,inv_neg]
  ring
lemma Zso (x:ι→ℝ) (u:ι→ℂ) (s:ι):
    (∑ r∈Finset.univ.erase s,
      u r*(((Real.sin (Real.pi*(x s-x r)))⁻¹:ℝ):ℂ)) =
      -Zva x u s:=by
  rw [Zva,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show x s-x r=-(x r-x s) by ring,mul_neg,Real.sin_neg,inv_neg]
  rw [Complex.ofReal_neg]
  ring
def Zmo (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ s,∑ r∈Finset.univ.erase s,∑ t∈Finset.univ.erase s,
    star (u s)*u t *
      (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
      (Zd0 x r s:ℂ)
def Zms (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ t,∑ r∈Finset.univ.erase t,∑ s∈Finset.univ.erase t,
    star (u s)*u t *
      (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
      (Zd0 x r t:ℂ)
def Zmv (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ s,∑ r∈Finset.univ.erase s,
    star (u s)*u r *
      (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
      (Zd0 x r s:ℂ)
def Zd5 (x:ι→ℝ):Matrix ι ι ℂ:=fun s r =>
  if s=r then 0
  else (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
    (Zd0 x r s:ℂ)
omit [Fintype ι] in
lemma Zd6 (x:ι→ℝ):
    (Zd5 x).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro s r
  by_cases hsr:s=r
  · subst r
    simp [Zd5]
  · rw [Zd5,Zd5,if_neg hsr,
      if_neg (Ne.symm hsr)]
    rw [star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal]
    rw [show x s-x r=-(x r-x s) by ring,mul_neg,Real.sin_neg,inv_neg,
      Zd2]
    push_cast
    ring
lemma Zmx
    (x:ι→ℝ) (u:ι→ℂ):
    Zmv x u=star u ⬝ᵥ (Zd5 x *ᵥ u):=by
  rw [Zmv,dotProduct]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro s hs
  have hdiag:(Zd5 x) s s*u s=0:=by
    simp [Zd5]
  have hsum:
      ∑ r∈Finset.univ.erase s,(Zd5 x) s r*u r =
        ∑ r,(Zd5 x) s r*u r:=
    Finset.sum_erase Finset.univ hdiag
  rw [← hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs:r ≠ s:=Finset.ne_of_mem_erase hr
  rw [Zd5,if_neg (Ne.symm hrs)]
  rw [Pi.star_apply]
  ring
lemma Zmy (x:ι→ℝ) (u:ι→ℂ):
    (Zmv x u).im=0:=by
  rw [Zmx]
  exact (Zd6 x).im_star_dotProduct_mulVec_self u
lemma Zn0 (x:ι→ℝ) (u:ι→ℂ):
    Zmv x u =
      ∑ r,∑ s∈Finset.univ.erase r,
        star (u s)*u r *
          (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
          (Zd0 x r s:ℂ):=by
  rw [Zmv]
  exact Zob (fun r s =>
    star (u s)*u r *
      (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ) *
      (Zd0 x r s:ℂ))
lemma Zn1 (x:ι→ℝ) (u:ι→ℂ):
    Zmv x u =
      ∑ r,∑ t∈Finset.univ.erase r,
        star (u r)*u t *
          (((Real.sin (Real.pi*(x r-x t)))⁻¹:ℝ):ℂ) *
          (Zd0 x r t:ℂ):=by
  rw [Zmv]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [show x t-x r=-(x r-x t) by ring,mul_neg,Real.sin_neg,inv_neg,
    Complex.ofReal_neg,Zd2,Complex.ofReal_neg]
  ring
private lemma Zmh (x:ι→ℝ) (u:ι→ℂ):
    Zmg x u =
      ∑ r,∑ t∈Finset.univ.erase r,
        ∑ s∈(Finset.univ.erase r).erase t,
          star (u s)*u t *
            (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
            (Zd0 x r t:ℂ):=by
  rw [Zmg]
  apply Finset.sum_congr rfl
  intro r hr
  exact Zoc (Finset.univ.erase r)
    (fun s t =>
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r t:ℂ))
lemma Zmp (x:ι→ℝ) (u:ι→ℂ):
    Zmo x u =
      Zmf x u-Zmv x u:=by
  rw [Zmo]
  calc
    (∑ s,∑ r∈Finset.univ.erase s,∑ t∈Finset.univ.erase s,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r s:ℂ)) =
      ∑ r,∑ s∈Finset.univ.erase r,∑ t∈Finset.univ.erase s,
        star (u s)*u t *
          (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
          (Zd0 x r s:ℂ):=
        Zob (fun r s =>
          ∑ t∈Finset.univ.erase s,
            star (u s)*u t *
              (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
              (Zd0 x r s:ℂ))
    _=Zmf x u-Zmv x u:=by
      rw [Zmf,Zn0,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsr:s ≠ r:=Finset.ne_of_mem_erase hs
      have hrmem:r∈Finset.univ.erase s:=by simp [Ne.symm hsr]
      rw [← Finset.sum_erase_add (Finset.univ.erase s)
        (fun t =>
          star (u s)*u t *
            (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
            (Zd0 x r s:ℂ)) hrmem]
      rw [Finset.erase_right_comm]
      rw [show x s-x r=-(x r-x s) by ring,mul_neg,Real.sin_neg,inv_neg,
        Complex.ofReal_neg]
      ring
lemma Zmt (x:ι→ℝ) (u:ι→ℂ):
    Zms x u =
      Zmg x u+Zmv x u:=by
  rw [Zms]
  calc
    (∑ t,∑ r∈Finset.univ.erase t,∑ s∈Finset.univ.erase t,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r t:ℂ)) =
      ∑ r,∑ t∈Finset.univ.erase r,∑ s∈Finset.univ.erase t,
        star (u s)*u t *
          (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
          (Zd0 x r t:ℂ):=
        Zob (fun r t =>
          ∑ s∈Finset.univ.erase t,
            star (u s)*u t *
              (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
              (Zd0 x r t:ℂ))
    _=Zmg x u+Zmv x u:=by
      rw [Zmh,Zn1,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have htr:t ≠ r:=Finset.ne_of_mem_erase ht
      have hrmem:r∈Finset.univ.erase t:=by simp [Ne.symm htr]
      rw [← Finset.sum_erase_add (Finset.univ.erase t)
        (fun s =>
          star (u s)*u t *
            (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
            (Zd0 x r t:ℂ)) hrmem]
      rw [Finset.erase_right_comm]
lemma Zmm
    (x:ι→ℝ) (u:ι→ℂ) (htrig:Za3 x):
    Zmk x u =
      Zmo x u-Zms x u +
        2*Zmv x u:=by
  rw [Zml x u htrig]
  have h3:=Zmp x u
  have h4:=Zmt x u
  linear_combination -h3+h4
lemma Zmw (x:ι→ℝ) (u:ι→ℂ):
    Zmv x u=((Zmv x u).re:ℂ):=by
  apply Complex.ext
  · simp
  · simp [Zmy]
def Zd3 (x:ι→ℝ) (u:ι→ℂ):ℂ:=
  ∑ s,∑ r∈Finset.univ.erase s,
    star (u s)*u s*(Zd0 x r s:ℂ)
lemma Zmr
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s):
    Zmo x u =
      (-Complex.I*μ)*Zd3 x u:=by
  rw [Zmo,Zd3]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show (∑ t∈Finset.univ.erase s,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r s:ℂ)) =
      star (u s) *
        (∑ t∈Finset.univ.erase s,
          u t*(((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ)) *
        (Zd0 x r s:ℂ) by
          rw [Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t ht
          ring]
  rw [Zso,hu]
  ring
lemma Zmu
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s):
    Zms x u =
      (-Complex.I*μ)*Zd3 x u:=by
  rw [Zms,Zd3]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hconj:
      (∑ s∈Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ)) =
        -Complex.I*μ*star (u t):=by
    have hstar:=congrArg star (hu t)
    rw [Zva] at hstar
    simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.star_def,
      Complex.conj_I] at hstar
    simpa only [Complex.star_def] using hstar
  rw [show (∑ s∈Finset.univ.erase t,
      star (u s)*u t *
        (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ) *
        (Zd0 x r t:ℂ)) =
      (∑ s∈Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi*(x s-x t)))⁻¹:ℝ):ℂ)) *
        u t*(Zd0 x r t:ℂ) by
          rw [Finset.sum_mul,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s hs
          ring]
  rw [hconj]
  ring
lemma Zmq
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s):
    Zmo x u=Zms x u:=by
  rw [Zmr x u μ hu,
    Zmu x u μ hu]
lemma Zmn
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (htrig:Za3 x)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s):
    Zmk x u =
      2*((Zmv x u).re:ℂ):=by
  rw [Zmm x u htrig,
    Zmq x u μ hu,sub_self,zero_add]
  exact congrArg (fun z:ℂ=> 2*z) (Zmw x u)
end SourceCancellation
end BG.CosecantHilbert
end
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BG.CosecantHilbert
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
section EigenbasisBound
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
omit [DecidableEq ι] in
lemma Znx
    (T:E →ₗ[ℂ] E) (b:OrthonormalBasis ι ℂ E) (μ:ι→ℝ)
    (hT:∀ i,T (b i)=(μ i:ℂ) • b i)
    {C:ℝ} (_hC:0≤ C) (hμ:∀ i,|μ i|≤ C) (u:E):
    ‖inner ℂ u (T u)‖≤ C*‖u‖^2:=by
  let a:ι→ℂ:=fun i=> (b.repr u).ofLp i
  have hu:∑ i,a i • b i=u:=b.sum_repr u
  have hTu:T u=∑ i,((μ i:ℂ)*a i) • b i:=by
    rw [← hu,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,hT]
    simp only [smul_smul]
    ring_nf
  have hinner:
      inner ℂ u (T u)=∑ i,star (a i)*((μ i:ℂ)*a i):=by
    calc
      inner ℂ u (T u) =
          inner ℂ (∑ i,a i • b i) (∑ i,((μ i:ℂ)*a i) • b i):=by
            rw [hu,hTu]
      _=∑ i,star (a i)*((μ i:ℂ)*a i):=by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_smul_left]
        rw [b.orthonormal.inner_right_fintype]
        rw [Complex.star_def]
  have hnorm:∑ i,‖a i‖^2=‖u‖^2:=by
    change (∑ i,‖(b.repr u).ofLp i‖^2)=‖u‖^2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _:ι=> ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner]
  calc
    ‖∑ i,star (a i)*((μ i:ℂ)*a i)‖ ≤
        ∑ i,‖star (a i)*((μ i:ℂ)*a i)‖:=norm_sum_le _ _
    _≤∑ i,C*‖a i‖^2:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have ha:0≤‖a i‖:=norm_nonneg _
      nlinarith [hμ i]
    _=C*∑ i,‖a i‖^2:=by rw [Finset.mul_sum]
    _=C*‖u‖^2:=by rw [hnorm]
lemma Zo1
    (A:Matrix ι ι ℂ) (hA:A.IsHermitian)
    {C:ℝ} (hC:0≤ C) (hμ:∀ i,|hA.eigenvalues i|≤ C)
    (u:ι→ℂ):
    ‖star u ⬝ᵥ (A *ᵥ u)‖≤ C*∑ i,‖u i‖^2:=by
  let U:EuclideanSpace ℂ ι:=WithLp.toLp 2 u
  have hbound:=Znx
    (ι:=ι) (E:=EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
    hA.eigenvectorBasis hA.eigenvalues
    (fun i=> by
      rw [Matrix.toLpLin_apply,hA.mulVec_eigenvectorBasis]
      rw [WithLp.toLp_smul,WithLp.toLp_ofLp]
      exact RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _)
    hC hμ U
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
  change ‖star u ⬝ᵥ (A *ᵥ u)‖≤ C*∑ i,‖u i‖^2
  simpa only [U,WithLp.ofLp_toLp,Matrix.toLpLin_apply,
    PiLp.norm_sq_eq_of_L2,dotProduct_comm] using hbound
lemma Zcq
    (x:ι→ℝ) (u:ι→ℂ):
    Zcp x u =
      Complex.I*(star u ⬝ᵥ (Zi6 x *ᵥ u)):=by
  rw [Zcr,dotProduct]
  simp_rw [Zvb]
  rw [Zi6,smul_mulVec]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    star (u s)*-(Zct x *ᵥ u) s =
        -(star (u s)*(Zct x *ᵥ u) s):=by ring
    _=(Complex.I*Complex.I) *
        (star (u s)*(Zct x *ᵥ u) s):=by
          rw [Complex.I_mul_I]
          ring
    _=Complex.I *
        (star (u s)*(Complex.I*(Zct x *ᵥ u) s)):=by ring
lemma Zns
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (heigen:∀ i,
      (Zi7 x).eigenvalues i^2≤δ⁻¹^2)
    (u:ι→ℂ):
    ‖Zcp x u‖≤δ⁻¹*∑ i,‖u i‖^2:=by
  have hC:0≤δ⁻¹:=(inv_pos.mpr hδ).le
  have habs:∀ i,
      |(Zi7 x).eigenvalues i|≤δ⁻¹:=by
    intro i
    rw [← (sq_le_sq₀ (abs_nonneg _) hC)]
    simpa only [sq_abs] using heigen i
  rw [Zcq,norm_mul,Complex.norm_I,
    one_mul]
  exact Zo1
    (Zi6 x) (Zi7 x)
    hC habs u
lemma Znt
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hanalytic:∀ (μ:ℝ) (v:ι→ℂ),
      (∀ s,Zva x v s=Complex.I*μ*v s) →
      (∑ r,‖v r‖^2)=1→μ^2≤δ⁻¹^2)
    (u:ι→ℂ):
    ‖Zcp x u‖≤δ⁻¹*∑ i,‖u i‖^2:=by
  apply Zns x hδ
  intro i
  let hH:=Zi7 x
  let v:ι→ℂ:=(hH.eigenvectorBasis i).ofLp
  have hv:Zi6 x *ᵥ v =
      (hH.eigenvalues i:ℂ) • v:=by
    have heig:=hH.mulVec_eigenvectorBasis i
    change Zi6 x *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i:ℂ) • (hH.eigenvectorBasis i).ofLp
    rw [heig]
    exact RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _
  apply hanalytic (hH.eigenvalues i) v
  · exact fun s=> Zvc x v (hH.eigenvalues i) hv s
  · have hvnorm:‖hH.eigenvectorBasis i‖=1:=hH.eigenvectorBasis.orthonormal.1 i
    have hsquare:=PiLp.norm_sq_eq_of_L2 (fun _:ι=> ℂ) (hH.eigenvectorBasis i)
    simpa only [v,hvnorm,one_pow] using hsquare.symm
end EigenbasisBound
end BG.CosecantHilbert
end
end
section
open scoped ComplexConjugate
open Finset
noncomputable section
namespace BG.CosecantHilbert
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma Zcl
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s) (r:ι):
    Zck x u r=Complex.I*μ*star (u r):=by
  have hstar:=congrArg star (Zso x u r)
  simp only [map_sum,map_mul,Complex.conj_ofReal,map_neg,Complex.star_def] at hstar
  rw [hu] at hstar
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal] at hstar
  rw [Zck]
  change (∑ s∈Finset.univ.erase r,
    (starRingEnd ℂ) (u s) *
      (((Real.sin (Real.pi*(x r-x s)))⁻¹:ℝ):ℂ)) =
    Complex.I*μ*(starRingEnd ℂ) (u r)
  calc
    _=-(-Complex.I*μ*(starRingEnd ℂ) (u r)):=hstar
    _=Complex.I*μ*(starRingEnd ℂ) (u r):=by ring
lemma Zbj
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s)
    (hnorm:(∑ r,‖u r‖^2)=1):
    (∑ r,(Complex.normSq (Zck x u r):ℂ))=(μ^2:ℂ):=by
  have hsquare (r:ι):
      Complex.normSq (Complex.I*(μ:ℂ)*star (u r))=μ^2*‖u r‖^2:=by
    rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_I,
      Complex.normSq_ofReal]
    change 1*(μ*μ)*Complex.normSq ((starRingEnd ℂ) (u r)) =
      μ^2*‖u r‖^2
    rw [Complex.normSq_conj,Complex.normSq_eq_norm_sq]
    ring
  simp_rw [Zcl x u μ hu,hsquare]
  have hnormC:(∑ r,(‖u r‖:ℂ)^2)=1:=by
    exact_mod_cast hnorm
  push_cast
  rw [← Finset.mul_sum,hnormC]
  norm_num
lemma Zef
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (htrig:Za3 x)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s)
    (hnorm:(∑ r,‖u r‖^2)=1):
    (μ^2:ℂ)=Zmi x u +
      2*((Zmv x u).re:ℂ):=by
  rw [← Zbj x u μ hu hnorm,
    Zbi,
    Zmn x u μ htrig hu]
lemma Zeg
    (x:ι→ℝ) (u:ι→ℂ) (μ:ℝ)
    (htrig:Za3 x)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s)
    (hnorm:(∑ r,‖u r‖^2)=1):
    μ^2=(Zmi x u).re +
      2*(Zmv x u).re:=by
  have h:=congrArg Complex.re
    (Zef x u μ htrig hu hnorm)
  norm_num [pow_two,Complex.mul_re] at h
  simpa [pow_two] using h
end BG.CosecantHilbert
end
end
section
open Metric
noncomputable section
namespace BG.CosecantHilbert
lemma Zu7 (a:ℝ)
    (ha:(a:UnitAddCircle) ≠ 0):
    Real.sin (Real.pi*a) ≠ 0:=by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ha
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n,?_⟩
  have hna:(n:ℝ)=a:=by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hna
lemma Zrx
    {ι:Type*} (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    {r s:ι} (hrs:r ≠ s):
    ((x r-x s:ℝ):UnitAddCircle) ≠ 0:=by
  change (x r:UnitAddCircle)-(x s:UnitAddCircle) ≠ 0
  rw [sub_ne_zero]
  intro heq
  have hzero:dist (x r:UnitAddCircle) (x s:UnitAddCircle)=0:=by
    rw [heq,dist_self]
  linarith [hsep r s hrs]
lemma Zcs
    {ι:Type*} (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle)):
    Za3 x:=by
  intro r s t hrs hrt hst
  have hrs0:=Zu7 (x r-x s)
    (Zrx x hδ hsep hrs)
  have hrt0:=Zu7 (x r-x t)
    (Zrx x hδ hsep hrt)
  have hst0:=Zu7 (x s-x t)
    (Zrx x hδ hsep hst)
  norm_cast
  dsimp [Zd0]
  field_simp
  rw [show Real.pi*(x s-x t) =
    Real.pi*(x r-x t)-Real.pi*(x r-x s) by ring,Real.sin_sub]
  ring
end BG.CosecantHilbert
end
end
section
open Set Metric
noncomputable section
private def Zbk (z:UnitAddCircle):ℝ:=
  AddCircle.equivIco 1 (-(1/2:ℝ)) z
private lemma Zbl (z:UnitAddCircle):
    Zbk z∈Set.Ico (-(1/2:ℝ)) (1/2):=by
  have hz:=(AddCircle.equivIco 1 (-(1/2:ℝ)) z).property
  constructor
  · exact hz.1
  · dsimp [Zbk]
    linarith [hz.2]
private lemma Zbt (z:UnitAddCircle):
    (Zbk z:UnitAddCircle)=z:=by
  exact AddCircle.coe_equivIco
private lemma Zak (z:UnitAddCircle):
    |Zbk z|≤(1/2:ℝ):=by
  rw [abs_le]
  exact ⟨(Zbl z).1,
    (Zbl z).2.le⟩
private lemma Znv (z:UnitAddCircle):
    ‖z‖=|Zbk z|:=by
  calc
    ‖z‖=‖(Zbk z:UnitAddCircle)‖:=by
      rw [Zbt]
    _=|Zbk z|:=
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by
        simpa using Zak z)
private lemma Zdf (a b:UnitAddCircle):
    dist a b=|Zbk (b-a)|:=by
  rw [dist_comm,dist_eq_norm,Znv]
private lemma Zdg
    (a b base:UnitAddCircle):
    dist a b ≤
      |Zbk (a-base)-Zbk (b-base)|:=by
  rw [dist_eq_norm]
  have hcoe:
      ((Zbk (a-base)-Zbk (b-base):ℝ):
          UnitAddCircle)=a-b:=by
    change (Zbk (a-base):UnitAddCircle) -
      (Zbk (b-base):UnitAddCircle)=a-b
    rw [Zbt,Zbt]
    abel
  calc
    ‖a-b‖ =
        ‖((Zbk (a-base)-Zbk (b-base):ℝ):
          UnitAddCircle)‖:=by rw [hcoe]
    _≤|Zbk (a-base)-Zbk (b-base)|:=by
      change ‖(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ)))
          (Zbk (a-base)) -
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ)))
          (Zbk (b-base))‖ ≤
            |Zbk (a-base)-Zbk (b-base)|
      rw [← map_sub]
      exact QuotientAddGroup.norm_mk_le_norm
private def Zoj {ι:Type*} (y:ι→ UnitAddCircle) (i j:ι) (δ:ℝ):ℕ:=
  ⌊|Zbk (y j-y i)|/δ⌋₊
private def Zok {ι:Type*} (y:ι→ UnitAddCircle) (i:ι) (δ:ℝ)
    (j:{j // j ≠ i}):ℕ ⊕ ℕ:=
  if 0≤ Zbk (y j-y i) then
    Sum.inl (Zoj y i j δ)
  else
    Sum.inr (Zoj y i j δ)
private lemma Zol {ι:Type*} [Fintype ι]
    (y:ι→ UnitAddCircle) (i:ι) {δ:ℝ} (hδ:0 < δ)
    (hsep:Pairwise fun j k=> δ≤ dist (y j) (y k)):
    Function.Injective (Zok y i δ):=by
  intro a b hab
  by_contra hab'
  have hab_val:(a:ι) ≠ b:=fun h=> hab' (Subtype.ext h)
  have hsep_ab:δ≤ dist (y a) (y b):=hsep hab_val
  let ca:=Zbk (y a-y i)
  let cb:=Zbk (y b-y i)
  have hmetric:dist (y a) (y b)≤|ca-cb|:=by
    simpa [ca,cb] using Zdg (y a) (y b) (y i)
  have hfloor_bounds (c:ℝ):
      ((⌊|c|/δ⌋₊:ℕ):ℝ)*δ≤|c| ∧
        |c| < (((⌊|c|/δ⌋₊:ℕ):ℝ)+1)*δ:=by
    constructor
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
    · exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c|/δ))
  by_cases ha:0≤ ca <;> by_cases hb:0≤ cb
  · have hn:Zoj y i a δ=Zoj y i b δ:=by
      simpa [Zok,ca,cb,ha,hb] using hab
    have hba:=hfloor_bounds ca
    have hbb:=hfloor_bounds cb
    have hca:|ca|=ca:=abs_of_nonneg ha
    have hcb:|cb|=cb:=abs_of_nonneg hb
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin:(⌊|ca|/δ⌋₊:ℝ)=(⌊|cb|/δ⌋₊:ℝ):=by
      exact_mod_cast (show ⌊|ca|/δ⌋₊=⌊|cb|/δ⌋₊ by
        simpa [Zoj,ca,cb] using hn)
    rw [hca,hcb] at hbin
    rw [← hbin] at hbb
    have:|ca-cb| < δ:=by rw [abs_lt]; constructor <;> nlinarith
    linarith
  · exfalso
    simp [Zok,ca,cb,ha,hb] at hab
  · exfalso
    simp [Zok,ca,cb,ha,hb] at hab
  · have hn:Zoj y i a δ=Zoj y i b δ:=by
      simpa [Zok,ca,cb,ha,hb] using hab
    have hba:=hfloor_bounds ca
    have hbb:=hfloor_bounds cb
    have hca:|ca|=-ca:=abs_of_nonpos (le_of_not_ge ha)
    have hcb:|cb|=-cb:=abs_of_nonpos (le_of_not_ge hb)
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin:(⌊|ca|/δ⌋₊:ℝ)=(⌊|cb|/δ⌋₊:ℝ):=by
      exact_mod_cast (show ⌊|ca|/δ⌋₊=⌊|cb|/δ⌋₊ by
        simpa [Zoj,ca,cb] using hn)
    rw [hca,hcb] at hbin
    rw [← hbin] at hbb
    have:|ca-cb| < δ:=by rw [abs_lt]; constructor <;> nlinarith
    linarith
private def Zom (δ:ℝ):ℕ ⊕ ℕ→ℝ:=
  Sum.elim (fun n=> (1/(n:ℝ)^2)/δ^2)
    (fun n=> (1/(n:ℝ)^2)/δ^2)
private lemma Zon (n:ℕ) (δ:ℝ):
    (((n:ℝ)*δ)^2)⁻¹=(1/(n:ℝ)^2)/δ^2:=by
  by_cases hn:(n:ℝ)=0
  · simp [hn]
  by_cases hδ:δ=0
  · simp [hδ]
  field_simp
private lemma Zi4 (δ:ℝ):
    HasSum (Zom δ) (Real.pi^2/(3*δ^2)):=by
  have hnat:HasSum (fun n:ℕ=> (1/(n:ℝ)^2)/δ^2)
      ((Real.pi^2/6)/δ^2):=hasSum_zeta_two.div_const (δ^2)
  have hsum:HasSum (Zom δ)
      ((Real.pi^2/6)/δ^2+(Real.pi^2/6)/δ^2):=by
    apply HasSum.sum
    · change HasSum (fun n:ℕ=> (1/(n:ℝ)^2)/δ^2)
        ((Real.pi^2/6)/δ^2)
      exact hnat
    · change HasSum (fun n:ℕ=> (1/(n:ℝ)^2)/δ^2)
        ((Real.pi^2/6)/δ^2)
      exact hnat
  convert hsum using 1
  ring
private lemma Zoo {ι:Type*} [Fintype ι]
    (y:ι→ UnitAddCircle) (i:ι) {δ:ℝ} (hδ:0 < δ)
    (hsep:Pairwise fun j k=> δ≤ dist (y j) (y k)) (j:{j // j ≠ i}):
    (dist (y i) (y j)^2)⁻¹≤ Zom δ (Zok y i δ j):=by
  let c:=Zbk (y j-y i)
  let n:=Zoj y i j δ
  have hsep_ij:δ≤ dist (y i) (y j):=hsep (Ne.symm j.property)
  have hdist_pos:0 < dist (y i) (y j):=hδ.trans_le hsep_ij
  have hdist:dist (y i) (y j)=|c|:=by
    simpa [c] using Zdf (y i) (y j)
  have hn_le:(n:ℝ)*δ≤ dist (y i) (y j):=by
    rw [hdist]
    exact (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le):
        (n:ℝ)≤|c|/δ)
  have hratio:1≤|c|/δ:=by
    apply (le_div_iff₀ hδ).2
    simpa [← hdist] using hsep_ij
  have hn_pos:0 < n:=by
    exact Nat.floor_pos.mpr hratio
  have hnδ_pos:0 < (n:ℝ)*δ:=mul_pos (by exact_mod_cast hn_pos) hδ
  have hsquare:((n:ℝ)*δ)^2≤ dist (y i) (y j)^2:=
    (sq_le_sq₀ hnδ_pos.le (dist_nonneg:0≤ dist (y i) (y j))).2 hn_le
  have hinv:(dist (y i) (y j)^2)⁻¹≤(((n:ℝ)*δ)^2)⁻¹:=
    inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
  rw [Zon] at hinv
  by_cases hc:0≤ c
  · simpa [Zom,Zok,Zoj,c,n,hc] using hinv
  · simpa [Zom,Zok,Zoj,c,n,hc] using hinv
namespace BG
theorem Zw8 {ι:Type*} [Fintype ι] [DecidableEq ι]
    (y:ι→ UnitAddCircle) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s→δ≤ dist (y r) (y s)) (i:ι):
    (∑ j∈Finset.univ.erase i,(dist (y i) (y j)^2)⁻¹) <
      Real.pi^2/(3*δ^2):=by
  classical
  have hpair:Pairwise fun j k=> δ≤ dist (y j) (y k):=fun j k hjk=> hsep j k hjk
  let J:={j // j ≠ i}
  let f:J→ℝ:=fun j=> (dist (y i) (y j)^2)⁻¹
  let e:J→ℕ ⊕ ℕ:=Zok y i δ
  let g:ℕ ⊕ ℕ→ℝ:=Zom δ
  let S:Finset (ℕ ⊕ ℕ):=Finset.univ.image e
  let project:ℕ ⊕ ℕ→ℕ:=Sum.elim id id
  let T:Finset ℕ:=insert 0 (S.image project)
  obtain ⟨m,hm⟩:=Finset.exists_notMem T
  have hm_zero:m ≠ 0:=by
    intro hm0
    apply hm
    simp [T,hm0]
  let missing:ℕ ⊕ ℕ:=Sum.inl m
  have hmissing:missing ∉ S:=by
    intro hmem
    apply hm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨missing,hmem,by simp [project,missing]⟩
  have hmissing_pos:0 < g missing:=by
    have hm_pos:0 < (m:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hm_zero
    simp only [g,missing,Zom,Sum.elim_inl]
    positivity
  have hsum_le:(∑ j:J,f j)≤∑ j:J,g (e j):=by
    apply Finset.sum_le_sum
    intro j hj
    exact Zoo y i hδ hpair j
  have hreindex:(∑ j:J,g (e j))=∑ k∈S,g k:=by
    symm
    exact Finset.sum_image (Zol y i hδ hpair).injOn
  have hfinite_lt:(∑ k∈S,g k) < ∑' k,g k:=by
    have hproper:(∑ k∈S,g k) < ∑ k∈insert missing S,g k:=by
      rw [Finset.sum_insert hmissing]
      linarith
    exact hproper.trans_le ((Zi4 δ).summable.sum_le_tsum
      (insert missing S) (by
        intro k hk
        cases k <;>
          simp only [g,Zom,Sum.elim_inl,Sum.elim_inr] <;> positivity))
  calc
    (∑ j∈Finset.univ.erase i,(dist (y i) (y j)^2)⁻¹)=∑ j:J,f j:=by
      change (∑ j∈Finset.univ.erase i,(dist (y i) (y j)^2)⁻¹) =
        ∑ j:{j // j ≠ i},(dist (y i) (y j)^2)⁻¹
      exact Finset.sum_subtype (p:=fun j=> j ≠ i)
        (Finset.univ.erase i) (fun j=> by simp)
        (fun j=> (dist (y i) (y j)^2)⁻¹)
    _≤∑ j:J,g (e j):=hsum_le
    _=∑ k∈S,g k:=hreindex
    _ < ∑' k,g k:=hfinite_lt
    _=Real.pi^2/(3*δ^2):=(Zi4 δ).tsum_eq
theorem Zw7 {ι:Type*} [Fintype ι] [DecidableEq ι]
    (y:ι→ UnitAddCircle) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s→δ≤ dist (y r) (y s)) (i:ι):
    (∑ j∈Finset.univ.erase i,(dist (y i) (y j)^2)⁻¹) ≤
      Real.pi^2/(3*δ^2):=
  (Zw8 y hδ hsep i).le
end BG
end
end
section
namespace BG
noncomputable def Zcw (x:ℝ):ℝ:=
  (Real.sin (Real.pi*x))⁻¹
private theorem Zco {t:ℝ} (ht:0≤ t):
    Real.cos t≤1-t^2/2+t^4/24:=by
  let f:ℝ→ℝ:=fun y=> 1-y^2/2+y^4/24-Real.cos y
  have hderiv (y:ℝ):
      deriv f y=Real.sin y-(y-y^3/6):=by
    simp (disch:=fun_prop) [f]
    ring
  have hmono:MonotoneOn f (Set.Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hderiv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
  have h:=hmono (by simp) ht ht
  norm_num [f] at h
  linarith
private theorem Zyd {t:ℝ} (ht0:0≤ t)
    (ht:t≤ Real.pi/2):
    t^2*(1+2* |Real.cos t|)≤3*Real.sin t^2:=by
  have hcos0:0≤ Real.cos t:=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcos0]
  have hcos:=Zco ht0
  have hsin:=Real.sin_ge_sub_cube ht0
  have hsin0:0≤ Real.sin t:=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      (ht.trans (by linarith [Real.pi_pos]))
  have ht_two:t≤2:=by linarith [Real.pi_lt_four]
  have hpoly0:0≤ t-t^3/6:=by
    nlinarith [sq_nonneg t,mul_self_le_mul_self ht0 ht_two]
  have hsq:(t-t^3/6)^2≤ Real.sin t^2:=by
    nlinarith
  nlinarith [sq_nonneg t]
private theorem Zan (x:ℝ):
    |Real.sin (Real.pi*x)| =
      Real.sin (Real.pi*‖(x:UnitAddCircle)‖):=by
  let z:ℝ:=x-(round x:ℝ)
  have hzabs:|z|=‖(x:UnitAddCircle)‖:=by
    simp only [z,UnitAddCircle.norm_eq]
  have hzle:|Real.pi*z|≤ Real.pi:=by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    have:=abs_sub_round x
    nlinarith [Real.pi_pos]
  have hlocal:|Real.sin (Real.pi*z)|=Real.sin (Real.pi* |z|):=by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
    rw [abs_mul,abs_of_pos Real.pi_pos]
  have hshift:=Real.sin_sub_int_mul_pi (Real.pi*x) (round x)
  have habs:=congrArg abs hshift
  rw [show Real.pi*x-(round x:ℝ)*Real.pi=Real.pi*z by
    simp [z]
    ring] at habs
  have hsign:|((-1:ℝ)^(round x))|=1:=by
    rw [abs_zpow]
    simp
  rw [abs_mul,hsign,one_mul] at habs
  rw [← habs,hlocal,hzabs]
private theorem Zal (x:ℝ):
    |Real.cos (Real.pi*x)| =
      Real.cos (Real.pi*‖(x:UnitAddCircle)‖):=by
  let z:ℝ:=x-(round x:ℝ)
  have hzabs:|z|=‖(x:UnitAddCircle)‖:=by
    simp only [z,UnitAddCircle.norm_eq]
  have htheta:Real.pi* |z|≤ Real.pi/2:=by
    have:=abs_sub_round x
    dsimp [z]
    nlinarith [Real.pi_pos]
  have hcos0:0≤ Real.cos (Real.pi* |z|):=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by
        have:0≤ Real.pi* |z|:=by positivity
        linarith [Real.pi_pos]) htheta
  have hlocal:|Real.cos (Real.pi*z)|=Real.cos (Real.pi* |z|):=by
    rw [← Real.cos_abs]
    rw [abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg hcos0]
  have hshift:=Real.cos_sub_int_mul_pi (Real.pi*x) (round x)
  have habs:=congrArg abs hshift
  rw [show Real.pi*x-(round x:ℝ)*Real.pi=Real.pi*z by
    simp [z]
    ring] at habs
  have hsign:|((-1:ℝ)^(round x))|=1:=by
    rw [abs_zpow]
    simp
  rw [abs_mul,hsign,one_mul] at habs
  rw [← habs,hlocal,hzabs]
private theorem Zcy
    (x:ℝ) (hx:(x:UnitAddCircle) ≠ 0):
    Zcw x^2*(1+2* |Real.cos (Real.pi*x)|) ≤
      3/(Real.pi^2*‖(x:UnitAddCircle)‖^2):=by
  let d:ℝ:=‖(x:UnitAddCircle)‖
  let t:ℝ:=Real.pi*d
  have hd0:0 < d:=norm_pos_iff.mpr hx
  have hdhalf:d≤1/2:=by
    simpa [d] using
      (AddCircle.norm_le_half_period (1:ℝ) one_ne_zero
        (x:=(x:UnitAddCircle)))
  have ht0:0≤ t:=by positivity
  have ht:t≤ Real.pi/2:=by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsinpos:0 < Real.sin t:=by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have htrig:=Zyd ht0 ht
  have hcost0:0≤ Real.cos t:=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcost0] at htrig
  have hsinequal:|Real.sin (Real.pi*x)|=Real.sin t:=by
    simpa [t,d] using Zan x
  have hcosequal:|Real.cos (Real.pi*x)|=Real.cos t:=by
    simpa [t,d] using Zal x
  have hpi:0 < Real.pi:=Real.pi_pos
  change Zcw x^2*(1+2* |Real.cos (Real.pi*x)|) ≤
    3/(Real.pi^2*d^2)
  rw [hcosequal]
  simp only [Zcw]
  rw [← sq_abs (Real.sin (Real.pi*x))⁻¹,abs_inv,hsinequal]
  rw [inv_pow,inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
    (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
  dsimp [t] at htrig
  nlinarith
theorem Zcz
    (x:ℝ) (hx:(x:UnitAddCircle) ≠ 0):
    Zcw x^2 +
        2* |Real.cot (Real.pi*x)*Zcw x| ≤
      3/(Real.pi^2*‖(x:UnitAddCircle)‖^2):=by
  have hfactor:=Zcy x hx
  convert hfactor using 1
  rw [Real.cot_eq_cos_div_sin,div_eq_mul_inv]
  simp only [Zcw]
  rw [abs_mul,abs_mul]
  have habs:
      |(Real.sin (Real.pi*x))⁻¹| * |(Real.sin (Real.pi*x))⁻¹| =
        (Real.sin (Real.pi*x))⁻¹^2:=by
    rw [← sq,sq_abs]
  rw [mul_assoc,habs]
  ring
end BG
end
section
open scoped ComplexConjugate
open Finset Metric
noncomputable section
namespace BG.CosecantHilbert
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
private lemma Zw3 (a:ι) (f:ι→ℝ):
    ∑ b∈Finset.univ.erase a,f b=∑ b,if b=a then 0 else f b:=by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero,zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter,Finset.mem_erase,ne_eq,Finset.mem_univ]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂,h₁⟩
private lemma Zod (f:ι→ι→ℝ):
    (∑ s,∑ r∈Finset.univ.erase s,f r s) =
      ∑ r,∑ s∈Finset.univ.erase r,f r s:=by
  simp_rw [Zw3]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h:r=s
  · subst s
    simp
  · simp [h,Ne.symm h]
omit [Fintype ι] [DecidableEq ι] in
private lemma Zd1 (x:ι→ℝ) (r s:ι):
    Zd0 x r s=Real.cot (Real.pi*(x r-x s)):=by
  rw [Zd0,Real.cot_eq_cos_div_sin,div_eq_mul_inv]
private def Zd7 (x:ι→ℝ) (r s:ι):ℝ:=
  |Zd0 x r s*Zcw (x r-x s)|
private lemma Zcx (a:ℝ):
    Zcw (-a)=-Zcw a:=by
  rw [Zcw,Zcw,mul_neg,Real.sin_neg,inv_neg]
omit [Fintype ι] [DecidableEq ι] in
private lemma Zd8 (x:ι→ℝ) (r s:ι):
    Zd7 x r s=Zd7 x s r:=by
  rw [Zd7,Zd7,Zd2,
    show x s-x r=-(x r-x s) by ring,Zcx]
  congr 1
  ring
omit [Fintype ι] [DecidableEq ι] in
private lemma Zd9
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    {r s:ι} (hrs:r ≠ s):
    Zcw (x r-x s)^2+2*Zd7 x r s ≤
      3/(Real.pi^2 *
        dist (x r:UnitAddCircle) (x s:UnitAddCircle)^2):=by
  have hpoint:=Zcz (x r-x s)
    (Zrx x hδ hsep hrs)
  have hnorm:‖((x r-x s:ℝ):UnitAddCircle)‖ =
      dist (x r:UnitAddCircle) (x s:UnitAddCircle):=by
    change ‖(x r:UnitAddCircle)-(x s:UnitAddCircle)‖=_
    rw [dist_eq_norm]
  rw [hnorm] at hpoint
  rw [Zd7,Zd1]
  exact hpoint
private lemma Zw0
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    (s:ι):
    (∑ r∈Finset.univ.erase s,
      (Zcw (x r-x s)^2+2*Zd7 x r s)) ≤
      δ⁻¹^2:=by
  calc
    (∑ r∈Finset.univ.erase s,
      (Zcw (x r-x s)^2+2*Zd7 x r s)) ≤
        ∑ r∈Finset.univ.erase s,
          3/(Real.pi^2 *
            dist (x r:UnitAddCircle) (x s:UnitAddCircle)^2):=by
      apply Finset.sum_le_sum
      intro r hr
      exact Zd9 x hδ hsep (Finset.ne_of_mem_erase hr)
    _=(3/Real.pi^2) *
        ∑ r∈Finset.univ.erase s,
          (dist (x s:UnitAddCircle) (x r:UnitAddCircle)^2)⁻¹:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [dist_comm (x s:UnitAddCircle) (x r:UnitAddCircle)]
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    _≤(3/Real.pi^2)*(Real.pi^2/(3*δ^2)):=by
      apply mul_le_mul_of_nonneg_left
      · exact Zw7
          (fun r=> (x r:UnitAddCircle)) hδ hsep s
      · positivity
    _=δ⁻¹^2:=by
      field_simp [ne_of_gt Real.pi_pos,hδ.ne']
private lemma Zmj (x:ι→ℝ) (u:ι→ℂ):
    (Zmi x u).re =
      ∑ r,∑ s∈Finset.univ.erase r,
        ‖u s‖^2*Zcw (x r-x s)^2:=by
  rw [Zmi,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [show star (u s)*u s=(‖u s‖^2:ℂ) by
    exact RCLike.conj_mul (u s)]
  rw [Zcw]
  norm_cast
private lemma Zmz (x:ι→ℝ) (u:ι→ℂ):
    (Zmv x u).re ≤
      ∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖*‖u r‖*Zd7 x r s:=by
  rw [Zmv,Complex.re_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply (Complex.re_le_norm _).trans_eq
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  rw [Zd7,Zcw,Zd0,abs_mul]
  simp only [abs_mul]
  ring
private lemma Zyr
    (x:ι→ℝ) (u:ι→ℂ):
    2*(∑ s,∑ r∈Finset.univ.erase s,
      ‖u s‖*‖u r‖*Zd7 x r s) ≤
      2*(∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖^2*Zd7 x r s):=by
  let D:=∑ s,∑ r∈Finset.univ.erase s,
    ‖u s‖^2*Zd7 x r s
  have hyoung:
      2*(∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖*‖u r‖*Zd7 x r s) ≤
        ∑ s,∑ r∈Finset.univ.erase s,
          (‖u s‖^2+‖u r‖^2)*Zd7 x r s:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    calc
      2*(‖u s‖*‖u r‖*Zd7 x r s) =
          (2*‖u s‖*‖u r‖)*Zd7 x r s:=by ring
      _≤(‖u s‖^2+‖u r‖^2)*Zd7 x r s:=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
  have hswap:
      (∑ s,∑ r∈Finset.univ.erase s,
        ‖u r‖^2*Zd7 x r s)=D:=by
    calc
      (∑ s,∑ r∈Finset.univ.erase s,
        ‖u r‖^2*Zd7 x r s) =
          ∑ r,∑ s∈Finset.univ.erase r,
            ‖u r‖^2*Zd7 x r s:=
        Zod
          (fun r s=> ‖u r‖^2*Zd7 x r s)
      _=D:=by
        dsimp [D]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        rw [Zd8]
  calc
    2*(∑ s,∑ r∈Finset.univ.erase s,
      ‖u s‖*‖u r‖*Zd7 x r s) ≤
        ∑ s,∑ r∈Finset.univ.erase s,
          (‖u s‖^2+‖u r‖^2)*Zd7 x r s:=hyoung
    _=D+D:=by
      simp_rw [add_mul,Finset.sum_add_distrib]
      rw [hswap]
    _=2*D:=by ring
    _=2*(∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖^2*Zd7 x r s):=rfl
private lemma Zn2
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    (u:ι→ℂ) (hnorm:(∑ r,‖u r‖^2)=1):
    (Zmi x u).re+2*(Zmv x u).re ≤
      δ⁻¹^2:=by
  have hS1:(Zmi x u).re =
      ∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖^2*Zcw (x r-x s)^2:=by
    rw [Zmj]
    exact (Zod
      (fun r s=> ‖u s‖^2*Zcw (x r-x s)^2)).symm
  have hS5:2*(Zmv x u).re ≤
      2*(∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖^2*Zd7 x r s):=by
    calc
      2*(Zmv x u).re ≤
          2*(∑ s,∑ r∈Finset.univ.erase s,
            ‖u s‖*‖u r‖*Zd7 x r s):=
        mul_le_mul_of_nonneg_left (Zmz x u) (by norm_num)
      _≤2*(∑ s,∑ r∈Finset.univ.erase s,
          ‖u s‖^2*Zd7 x r s):=
        Zyr x u
  calc
    (Zmi x u).re+2*(Zmv x u).re ≤
        (Zmi x u).re +
          2*(∑ s,∑ r∈Finset.univ.erase s,
            ‖u s‖^2*Zd7 x r s):=
      add_le_add_right hS5 _
    _=∑ s,∑ r∈Finset.univ.erase s,
        ‖u s‖^2 *
          (Zcw (x r-x s)^2+2*Zd7 x r s):=by
      rw [hS1]
      simp_rw [mul_add,Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    _≤∑ s,‖u s‖^2*δ⁻¹^2:=by
      apply Finset.sum_le_sum
      intro s hs
      calc
        (∑ r∈Finset.univ.erase s,
          ‖u s‖^2 *
            (Zcw (x r-x s)^2+2*Zd7 x r s)) =
            ‖u s‖^2 *
              ∑ r∈Finset.univ.erase s,
                (Zcw (x r-x s)^2 +
                  2*Zd7 x r s):=by
          rw [Finset.mul_sum]
        _≤‖u s‖^2*δ⁻¹^2:=
          mul_le_mul_of_nonneg_left
            (Zw0 x hδ hsep s)
            (sq_nonneg ‖u s‖)
    _=δ⁻¹^2:=by
      rw [← Finset.sum_mul,hnorm,one_mul]
lemma Zo3
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    (u:ι→ℂ) (μ:ℝ)
    (hu:∀ s,Zva x u s=Complex.I*μ*u s)
    (hnorm:(∑ r,‖u r‖^2)=1):
    μ^2≤δ⁻¹^2:=by
  rw [Zeg x u μ
    (Zcs x hδ hsep) hu hnorm]
  exact Zn2 x hδ hsep u hnorm
lemma Znu
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    (u:ι→ℂ):
    ‖Zcp x u‖≤δ⁻¹*∑ i,‖u i‖^2:=by
  apply Znt x hδ
  intro μ v hv hnorm
  exact Zo3 x hδ hsep v μ hv hnorm
end BG.CosecantHilbert
end
end
section
open Metric
noncomputable section
namespace BG
theorem Znr
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (x r:UnitAddCircle) (x s:UnitAddCircle))
    (u:ι→ℂ):
    ‖Zcp x u‖≤δ⁻¹*∑ r,‖u r‖^2:=
  CosecantHilbert.Znu x hδ hsep u
end BG
end
end
section
open scoped BigOperators ComplexConjugate
namespace BG.AdditiveLargeSieve
private lemma Zo2 (s:Finset ι) (a b:ι→ℂ):
    ‖∑ i∈s,a i*b i‖^2 ≤
      (∑ i∈s,‖a i‖^2)*∑ i∈s,‖b i‖^2:=by
  have hnorm:
      ‖∑ i∈s,a i*b i‖≤∑ i∈s,‖a i‖*‖b i‖:=by
    calc
      _≤∑ i∈s,‖a i*b i‖:=norm_sum_le _ _
      _=∑ i∈s,‖a i‖*‖b i‖:=by simp_rw [Complex.norm_mul]
  calc
    ‖∑ i∈s,a i*b i‖^2 ≤
        (∑ i∈s,‖a i‖*‖b i‖)^2:=by
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i)))).mpr hnorm
    _≤(∑ i∈s,‖a i‖^2)*∑ i∈s,‖b i‖^2:=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i=> ‖a i‖) (fun i=> ‖b i‖)
private lemma Zc8 (z:ℂ):
    ((‖z‖^2:ℝ):ℂ)=star z*z:=by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rfl
private def Zyc
    (s:Finset ι) (C:ι→κ→ℂ) (v:ι→ℂ) (n:κ):ℂ:=
  ∑ r∈s,C r n*v r
private def Zlh
    (t:Finset κ) (C:ι→κ→ℂ) (w:κ→ℂ) (r:ι):ℂ:=
  ∑ n∈t,C r n*w n
private lemma Zeo (s:Finset ι) (f:ι→ℂ):
    0≤∑ i∈s,‖f i‖^2:=
  Finset.sum_nonneg fun i _=> sq_nonneg ‖f i‖
private lemma Zli
    (s:Finset ι) (t:Finset κ) (C:ι→κ→ℂ) (w:κ→ℂ):
    (((∑ r∈s,‖Zlh t C w r‖^2:ℝ):ℂ)) =
      ∑ n∈t,w n*∑ r∈s,C r n*star (Zlh t C w r):=by
  calc
    (((∑ r∈s,‖Zlh t C w r‖^2:ℝ):ℂ)) =
        ∑ r∈s,star (Zlh t C w r)*Zlh t C w r:=by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact Zc8 _
    _=∑ r∈s,∑ n∈t,
          star (Zlh t C w r)*(C r n*w n):=by
      simp_rw [Zlh,Finset.mul_sum]
    _=∑ n∈t,∑ r∈s,
          star (Zlh t C w r)*(C r n*w n):=by
      rw [Finset.sum_comm]
    _=∑ n∈t,∑ r∈s,
          w n*(C r n*star (Zlh t C w r)):=by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _=∑ n∈t,w n*∑ r∈s,
          C r n*star (Zlh t C w r):=by
      simp_rw [Finset.mul_sum]
theorem Zhl
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C:ι→κ→ℂ) {A:ℝ} (hA:0≤ A)
    (hdual:∀ v:ι→ℂ,
      (∑ n,‖∑ r,C r n*v r‖^2) ≤
        A*∑ r,‖v r‖^2)
    (w:κ→ℂ):
    (∑ r,‖∑ n,C r n*w n‖^2) ≤
      A*∑ n,‖w n‖^2:=by
  let z:ι→ℂ:=Zlh Finset.univ C w
  let v:ι→ℂ:=fun r=> star (z r)
  let L:ℝ:=∑ r,‖z r‖^2
  let W:ℝ:=∑ n,‖w n‖^2
  let R:ℝ:=∑ n,‖Zyc Finset.univ C v n‖^2
  have hL:0≤ L:=Zeo Finset.univ z
  have hW:0≤ W:=Zeo Finset.univ w
  have hpair:(L:ℂ)=∑ n,w n*Zyc Finset.univ C v n:=by
    dsimp only [L,v,z,Zyc]
    rw [Zli]
  have hcs:L^2≤ W*R:=by
    calc
      L^2=‖(L:ℂ)‖^2:=by rw [Complex.norm_of_nonneg hL]
      _=‖∑ n,w n*Zyc Finset.univ C v n‖^2:=by rw [hpair]
      _≤ W*R:=Zo2 Finset.univ w
        (Zyc Finset.univ C v)
  have hR:R≤ A*L:=by
    calc
      R≤ A*∑ r,‖v r‖^2:=by
        dsimp only [R,Zyc]
        exact hdual v
      _=A*L:=by
        dsimp only [L,v]
        rw [Complex.star_def]
        simp only [Complex.norm_conj]
  have hsq:L^2≤(A*W)*L:=by
    calc
      L^2≤ W*R:=hcs
      _≤ W*(A*L):=mul_le_mul_of_nonneg_left hR hW
      _=(A*W)*L:=by ring
  have hmain:L≤ A*W:=by
    rcases hL.eq_or_lt with hLzero | hLpos
    · rw [← hLzero]
      exact mul_nonneg hA hW
    · rw [← mul_le_mul_iff_right₀ hLpos]
      simpa only [pow_two,mul_assoc,mul_comm] using hsq
  simpa only [L,W,z,Zlh] using hmain
end BG.AdditiveLargeSieve
end
section
namespace BG
noncomputable section
abbrev Zp1 (Q:ℕ):=
  {q:ℕ // q∈Finset.Icc 1 Q}
abbrev Zs1 (Q:ℕ):=
  Σ q:Zp1 Q,(ZMod q.1)ˣ
noncomputable instance Zs2 (Q:ℕ):
    Fintype (Zs1 Q):=Fintype.ofFinite _
instance Zp2 {Q:ℕ}
    (q:Zp1 Q):NeZero q.1:=⟨by
  have hq:=q.2
  simp only [Finset.mem_Icc] at hq
  omega⟩
noncomputable def Zs3 {Q:ℕ}
    (x:Zs1 Q):UnitAddCircle:=
  ZMod.toAddCircle (x.2:ZMod x.1.1)
noncomputable def Zyt:AddChar UnitAddCircle ℂ:=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar
theorem Zyv
    {Q:ℕ} (x:Zs1 Q) (n:ℕ):
    Zyt (n • Zs3 x) =
      ZMod.stdAddChar ((x.2:ZMod x.1.1)*(n:ZMod x.1.1)):=by
  calc
    Zyt (n • Zs3 x) =
        Zyt (Zs3 x)^n:=
      AddChar.map_nsmul_eq_pow _ _ _
    _=ZMod.stdAddChar (x.2:ZMod x.1.1)^n:=by
      rfl
    _=ZMod.stdAddChar (n • (x.2:ZMod x.1.1)):=by
      rw [AddChar.map_nsmul_eq_pow]
    _=ZMod.stdAddChar
        ((x.2:ZMod x.1.1)*(n:ZMod x.1.1)):=by
      congr 1
      simp [nsmul_eq_mul,mul_comm]
private theorem Zap {q:ℕ} [NeZero q]
    (u:(ZMod q)ˣ):
    addOrderOf (u:ZMod q)=q:=by
  rw [← ZMod.natCast_zmod_val (u:ZMod q)]
  rw [ZMod.addOrderOf_coe (u:ZMod q).val (NeZero.ne q)]
  have hu:=ZMod.val_coe_unit_coprime u
  rw [Nat.gcd_comm,hu.gcd_eq_one,Nat.div_one]
theorem Zaq {Q:ℕ}
    (x:Zs1 Q):
    addOrderOf (Zs3 x)=x.1.1:=by
  apply Nat.dvd_antisymm
  · rw [← Zap x.2]
    exact addOrderOf_map_dvd ZMod.toAddCircle (x.2:ZMod x.1.1)
  · rw [← Zap x.2,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    apply ZMod.toAddCircle_injective x.1.1
    rw [AddMonoidHom.map_nsmul,map_zero]
    rw [show ZMod.toAddCircle (x.2:ZMod x.1.1) =
      Zs3 x by rfl]
    rw [addOrderOf_nsmul_eq_zero]
theorem Zs4 {Q:ℕ}:
    Function.Injective
      (Zs3:Zs1 Q→ UnitAddCircle):=by
  intro x y hxy
  have hq:x.1.1=y.1.1:=by
    rw [← Zaq x,
      ← Zaq y,hxy]
  rcases x with ⟨q,u⟩
  rcases y with ⟨r,v⟩
  have hqr:q=r:=Subtype.ext hq
  subst r
  have huv:u=v:=by
    apply Units.ext
    apply ZMod.toAddCircle_injective q.1
    exact hxy
  subst v
  exact Sigma.ext_iff.mpr ⟨rfl,HEq.rfl⟩
theorem Zog
    {Q:ℕ} {x y:Zs1 Q} (hxy:x ≠ y):
    (1:ℝ)/(Q:ℝ)^2 ≤
      dist (Zs3 x) (Zs3 y):=by
  have hxq:=x.1.2
  have hyq:=y.1.2
  simp only [Finset.mem_Icc] at hxq hyq
  have hQ:0 < Q:=by omega
  have hxzero:x.1.1 • Zs3 x=0:=by
    rw [← Zaq x,addOrderOf_nsmul_eq_zero]
  have hyzero:y.1.1 • Zs3 y=0:=by
    rw [← Zaq y,addOrderOf_nsmul_eq_zero]
  have hproduct:
      (x.1.1*y.1.1) •
          (Zs3 x-Zs3 y)=0:=by
    rw [nsmul_sub]
    rw [mul_nsmul,hxzero,nsmul_zero]
    rw [mul_comm,mul_nsmul,hyzero,nsmul_zero,sub_zero]
  have hproduct_pos:0 < x.1.1*y.1.1:=Nat.mul_pos hxq.1 hyq.1
  have hfinite:
      IsOfFinAddOrder (Zs3 x-Zs3 y):=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨x.1.1*y.1.1,hproduct_pos,hproduct⟩
  have hdiff:Zs3 x-Zs3 y ≠ 0:=
    sub_ne_zero.mpr (Zs4.ne hxy)
  have horder:
      addOrderOf (Zs3 x-Zs3 y) ≤
        x.1.1*y.1.1:=
    addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
  have hunit:
      (1:ℝ) ≤
        (addOrderOf
          (Zs3 x-Zs3 y):ℝ) *
          ‖Zs3 x-Zs3 y‖:=by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  rw [dist_eq_norm]
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
  calc
    (1:ℝ) ≤
        (addOrderOf
          (Zs3 x-Zs3 y):ℝ) *
          ‖Zs3 x-Zs3 y‖:=hunit
    _≤((x.1.1*y.1.1:ℕ):ℝ) *
          ‖Zs3 x-Zs3 y‖:=by
      gcongr
    _≤(Q:ℝ)^2 *
          ‖Zs3 x-Zs3 y‖:=by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_cast
      nlinarith
    _=‖Zs3 x-Zs3 y‖ *
          (Q:ℝ)^2:=by ring
end
end BG
end
section
noncomputable section
namespace BG.AdditiveLargeSieve
private noncomputable def phase (x:ℝ):ℂ:=
  Complex.exp (2*Real.pi*Complex.I*x)
private lemma Zos (x:ℝ) (n:ℕ):
    phase ((n:ℝ)*x)=phase x^n:=by
  rw [phase,phase,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
private lemma Zop (x y:ℝ):
    phase (x+y)=phase x*phase y:=by
  rw [phase,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring
private lemma Zu7 (t:ℝ)
    (ht:(t:UnitAddCircle) ≠ 0):
    Real.sin (Real.pi*t) ≠ 0:=by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ht
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n,?_⟩
  have hnt:(n:ℝ)=t:=by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hnt
private lemma Zor (t:ℝ):
    (1-phase t)*Complex.I =
      2*phase (t/2)*(Real.sin (Real.pi*t):ℂ):=by
  rw [show phase t=phase (t/2+t/2) by congr 1; ring,
    Zop]
  simp only [phase]
  have hhalf:Complex.exp (2*Real.pi*Complex.I*((t/2:ℝ):ℂ)) =
      Complex.exp (Real.pi*Complex.I*t):=by
    congr 1
    push_cast
    ring
  rw [hhalf]
  rw [Complex.ofReal_sin]
  rw [show ((Real.pi*t:ℝ):ℂ) =
      (Real.pi:ℂ)*(t:ℂ) by push_cast; rfl]
  change (1-Complex.exp (Real.pi*Complex.I*t) *
      Complex.exp (Real.pi*Complex.I*t))*Complex.I =
    2*Complex.exp (Real.pi*Complex.I*t) *
      (Complex.sin (Real.pi*t):ℂ)
  rw [Complex.sin]
  have hcancel:
      Complex.exp (Real.pi*Complex.I*t) *
          Complex.exp (-(Real.pi*Complex.I*t))=1:=by
    rw [← Complex.exp_add]
    simp
  ring_nf
  rw [show Complex.I*Complex.exp (Real.pi*Complex.I*t) *
      Complex.exp (-(Real.pi*Complex.I*t))=Complex.I by
        rw [mul_assoc,hcancel,mul_one]]
private lemma Zyu (n:ℕ) (t:ℝ):
    BG.Zyt
        (n • (t:UnitAddCircle))=phase ((n:ℝ)*t):=by
  rw [AddChar.map_nsmul_eq_pow,Zos]
  congr 1
  rw [BG.Zyt]
  change ((AddCircle.toCircle (t:UnitAddCircle):Circle):ℂ)=phase t
  rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
  simp only [phase]
  congr 1
  push_cast
  ring
private lemma Zot (t:ℝ)
    (ht:(t:UnitAddCircle) ≠ 0):phase t ≠ 1:=by
  intro hphase
  have hzero:(1-phase t)*Complex.I=0:=by rw [hphase]; ring
  have hzero':
      2*phase (t/2)*(Real.sin (Real.pi*t):ℂ)=0:=by
    rw [← Zor]
    exact hzero
  have hsinC:(Real.sin (Real.pi*t):ℂ)=0:=
    (mul_eq_zero.mp hzero').resolve_left
      (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  exact Zu7 t ht
    (Complex.ofReal_eq_zero.mp hsinC)
private lemma Zvu
    {A:Type*} [AddCommMonoid A] (f:ℕ→ A) (m0 N:ℕ):
    (∑ n∈Finset.Ioc m0 (m0+N),f n) =
      ∑ k∈Finset.range N,f (m0+k+1):=by
  let e:ℕ ↪ ℕ:=
    ⟨fun k ↦ m0+k+1,by intro a b hab; dsimp at hab; omega⟩
  have hset:Finset.Ioc m0 (m0+N)=(Finset.range N).map e:=by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_map,Finset.mem_range]
    change (m0 < n∧n≤ m0+N)↔∃ a,a < N∧m0+a+1=n
    constructor
    · intro hn
      refine ⟨n-m0-1,?_,?_⟩
      · omega
      · omega
    · rintro ⟨k,hk,rfl⟩
      omega
  rw [hset,Finset.sum_map]
  rfl
private lemma Zwo (t:ℝ) (ht:(t:UnitAddCircle) ≠ 0)
    (m0 N:ℕ):
    (∑ n∈Finset.Ioc m0 (m0+N),
      phase ((n:ℝ)*t)) =
      phase (((m0:ℝ)+1)*t) *
        ((1-phase ((N:ℝ)*t))/(1-phase t)):=by
  rw [Zvu]
  have hterm (k:ℕ):
      phase (((m0+k+1:ℕ):ℝ)*t) =
        phase (((m0:ℝ)+1)*t)*phase t^k:=by
    have harg:(((m0+k+1:ℕ):ℝ)*t) =
        (((m0:ℝ)+1)*t)+((k:ℝ)*t):=by
      push_cast
      ring
    rw [harg,Zop,Zos]
  simp_rw [hterm]
  rw [← Finset.mul_sum,geom_sum_eq
    (Zot t ht)]
  rw [Zos]
  congr 1
  rw [show phase t-1=-(1-phase t) by ring,div_neg]
  ring
private lemma Zov (a t:ℝ):
    phase ((a+1)*t) =
      phase ((a+1/2)*t)*phase (t/2):=by
  rw [show (a+1)*t=(a+1/2)*t+t/2 by ring,
    Zop]
private lemma Zoq (a t:ℝ) (N:ℕ):
    phase ((a+1)*t)*phase ((N:ℝ)*t) =
      phase (((a+(N:ℝ))+1)*t):=by
  rw [← Zop]
  congr 1
  ring
private lemma Zi2 {H Z s:ℂ}
    (hden:(1-Z)*Complex.I=2*H*s)
    (hZ:Z ≠ 1) (hs:s ≠ 0):
    H*(1-Z)⁻¹=(Complex.I/2)*s⁻¹:=by
  field_simp [sub_ne_zero.mpr hZ,hs]
  calc
    H*2*s=2*H*s:=by ring
    _=(1-Z)*Complex.I:=hden.symm
theorem Zxb
    (t:ℝ) (ht:(t:UnitAddCircle) ≠ 0) (m0 N:ℕ):
    (∑ n∈Finset.Ioc m0 (m0+N),
      BG.Zyt (n • (t:UnitAddCircle))) =
      Complex.I/2 *
        (Complex.exp (2*Real.pi*Complex.I *
          (((m0:ℝ)+1/2)*t)) -
         Complex.exp (2*Real.pi*Complex.I *
          ((((m0+N:ℕ):ℝ)+1/2)*t))) *
        (((Real.sin (Real.pi*t))⁻¹:ℝ):ℂ):=by
  calc
    (∑ n∈Finset.Ioc m0 (m0+N),
        BG.Zyt
          (n • (t:UnitAddCircle))) =
        ∑ n∈Finset.Ioc m0 (m0+N),phase ((n:ℝ)*t):=by
      apply Finset.sum_congr rfl
      intro n hn
      exact Zyu n t
    _=phase (((m0:ℝ)+1)*t) *
        ((1-phase ((N:ℝ)*t))/(1-phase t)):=
      Zwo t ht m0 N
    _=Complex.I/2 *
        (Complex.exp (2*Real.pi*Complex.I *
          (((m0:ℝ)+1/2)*t)) -
         Complex.exp (2*Real.pi*Complex.I *
          ((((m0+N:ℕ):ℝ)+1/2)*t))) *
        (((Real.sin (Real.pi*t))⁻¹:ℝ):ℂ):=by
      let A:ℂ:=phase (((m0:ℝ)+1/2)*t)
      let B:ℂ:=phase ((((m0+N:ℕ):ℝ)+1/2)*t)
      let H:ℂ:=phase (t/2)
      let Z:ℂ:=phase t
      let s:ℂ:=(Real.sin (Real.pi*t):ℂ)
      have hstart:phase (((m0:ℝ)+1)*t)=A*H:=by
        dsimp [A,H]
        exact Zov (m0:ℝ) t
      have hend:phase (((m0:ℝ)+1)*t) *
          phase ((N:ℝ)*t)=B*H:=by
        have h₁:=Zoq (m0:ℝ) t N
        have h₂:=Zov (((m0+N:ℕ):ℝ)) t
        dsimp [B,H]
        calc
          _=phase (((m0:ℝ)+(N:ℝ)+1)*t):=h₁
          _=phase ((((m0+N:ℕ):ℝ)+1)*t):=by
            congr 1
            push_cast
            ring
          _=_:=h₂
      have hnum:phase (((m0:ℝ)+1)*t) *
          (1-phase ((N:ℝ)*t))=(A-B)*H:=by
        calc
          _=phase (((m0:ℝ)+1)*t) -
              phase (((m0:ℝ)+1)*t)*phase ((N:ℝ)*t):=by ring
          _=A*H-phase (((m0:ℝ)+1)*t) *
              phase ((N:ℝ)*t):=by rw [hstart]
          _=A*H-B*H:=by rw [hend]
          _=(A-B)*H:=by ring
      have hden:(1-Z)*Complex.I=2*H*s:=by
        dsimp [Z,H,s]
        exact Zor t
      have hratio:H*(1-Z)⁻¹=(Complex.I/2)*s⁻¹:=
        Zi2 hden
          (Zot t ht)
          (Complex.ofReal_ne_zero.mpr
            (Zu7 t ht))
      dsimp [A,B,H,Z,s] at hnum hratio ⊢
      calc
        phase (((m0:ℝ)+1)*t) *
            ((1-phase ((N:ℝ)*t))/(1-phase t)) =
            (phase (((m0:ℝ)+1)*t) *
              (1-phase ((N:ℝ)*t)))*(1-phase t)⁻¹:=by
                rw [div_eq_mul_inv]
                ring
        _=((phase (((m0:ℝ)+1/2)*t) -
              phase ((((m0+N:ℕ):ℝ)+1/2)*t)) *
              phase (t/2))*(1-phase t)⁻¹:=by rw [hnum]
        _=(Complex.I/2) *
              (phase (((m0:ℝ)+1/2)*t) -
                phase ((((m0+N:ℕ):ℝ)+1/2)*t)) *
              (Real.sin (Real.pi*t):ℂ)⁻¹:=by
                rw [show ((phase (((m0:ℝ)+1/2)*t) -
                    phase ((((m0+N:ℕ):ℝ)+1/2)*t)) *
                    phase (t/2))*(1-phase t)⁻¹ =
                  (phase (((m0:ℝ)+1/2)*t) -
                    phase ((((m0+N:ℕ):ℝ)+1/2)*t)) *
                    (phase (t/2)*(1-phase t)⁻¹) by ring]
                rw [hratio]
                ring
        _=_:=by
          simp only [phase]
          push_cast
          ring
end BG.AdditiveLargeSieve
end
end
section
open scoped BigOperators ComplexConjugate
open Metric
namespace BG
noncomputable section
open AdditiveLargeSieve
private noncomputable def phase (x:ℝ):ℂ:=
  Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
private def lift (x:UnitAddCircle):ℝ:=
  AddCircle.equivIco 1 (0:ℝ) x
private lemma Zbu (x:UnitAddCircle):(lift x:UnitAddCircle)=x:=by
  exact AddCircle.coe_equivIco
private lemma Zou (x:ℝ):‖phase x‖=1:=by
  rw [phase]
  exact Complex.norm_exp_ofReal_mul_I _
private lemma Zbm (x:ℝ) (n:ℕ):
    Zyt (n • (x:UnitAddCircle))=phase ((n:ℝ)*x):=by
  unfold Zyt phase
  change Circle.coeHom (AddCircle.toCircle (n • (x:UnitAddCircle)))=_
  rw [AddCircle.toCircle_nsmul,map_pow,AddCircle.toCircle_apply_mk]
  rw [show Circle.coeHom (Circle.exp (2*Real.pi/1*x)) =
      Complex.exp ((2*Real.pi/1*x:ℝ)*Complex.I) by rfl]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring_nf
private lemma Zbn (x:UnitAddCircle) (n:ℕ):
    Zyt (n • x)=phase ((n:ℝ)*lift x):=by
  calc
    Zyt (n • x) =
        Zyt (n • (lift x:UnitAddCircle)):=by
      rw [Zbu]
    _=phase ((n:ℝ)*lift x):=Zbm (lift x) n
private lemma Zow (a x y:ℝ):
    phase (a*(x-y))=phase (a*x)*star (phase (a*y)):=by
  unfold phase
  simp only [Complex.star_def]
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_ofReal,Complex.conj_I]
  rw [show (starRingEnd ℂ) (2:ℂ)=2 by
    rw [map_ofNat]]
  ring_nf
private lemma Zwt
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (S:Finset ℕ) (y:ι→ℝ) (v:ι→ℂ):
    (((∑ n∈S,‖∑ r,phase ((n:ℝ)*y r)*v r‖^2:ℝ):ℂ)) =
      ∑ r,∑ s,
        v r*star (v s) *
          ∑ n∈S,phase ((n:ℝ)*(y r-y s)):=by
  calc
    (((∑ n∈S,‖∑ r,phase ((n:ℝ)*y r)*v r‖^2:ℝ):ℂ)) =
        ∑ n∈S,
          (∑ r,phase ((n:ℝ)*y r)*v r) *
            star (∑ s,phase ((n:ℝ)*y s)*v s):=by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
      rw [Complex.star_def]
      ring
    _=∑ n∈S,∑ r,∑ s,
          (phase ((n:ℝ)*y r)*v r) *
            star (phase ((n:ℝ)*y s)*v s):=by
      simp only [Complex.star_def,map_sum,star_mul]
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [map_mul]
      ring
    _=∑ r,∑ s,
          v r*star (v s) *
            ∑ n∈S,phase ((n:ℝ)*(y r-y s)):=by
      simp only [Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [map_mul]
      have hphase:=Zow (n:ℝ) (y r) (y s)
      simp only [Complex.star_def] at hphase
      calc
        phase ((n:ℝ)*y r)*v r *
            ((starRingEnd ℂ) (phase ((n:ℝ)*y s)) *
              (starRingEnd ℂ) (v s)) =
            (phase ((n:ℝ)*y r) *
              (starRingEnd ℂ) (phase ((n:ℝ)*y s))) *
              (v r*(starRingEnd ℂ) (v s)):=by ring
        _=phase ((n:ℝ)*(y r-y s)) *
              (v r*(starRingEnd ℂ) (v s)):=by rw [← hphase]
        _=v r*(starRingEnd ℂ) (v s) *
              phase ((n:ℝ)*(y r-y s)):=by ring
private lemma Zwq (S:Finset ℕ) (y:ℝ):
    ∑ n∈S,phase ((n:ℝ)*(y-y))=(S.card:ℂ):=by
  simp [phase]
private lemma Zws
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (S:Finset ℕ) (y:ι→ℝ) (v:ι→ℂ):
    (((∑ n∈S,‖∑ r,phase ((n:ℝ)*y r)*v r‖^2:ℝ):ℂ)) =
      ((S.card:ℝ)*∑ r,‖v r‖^2:ℝ) +
        ∑ r,∑ s∈Finset.univ.erase r,
          v r*star (v s) *
            ∑ n∈S,phase ((n:ℝ)*(y r-y s)):=by
  rw [Zwt S y v]
  calc
    (∑ r,∑ s,
        v r*star (v s) *
          ∑ n∈S,phase ((n:ℝ)*(y r-y s))) =
        ∑ r,(v r*star (v r) *
            ∑ n∈S,phase ((n:ℝ)*(y r-y r)) +
          ∑ s∈Finset.univ.erase r,
            v r*star (v s) *
              ∑ n∈S,phase ((n:ℝ)*(y r-y s))):=by
      apply Finset.sum_congr rfl
      intro r _
      rw [add_comm]
      exact (Finset.sum_erase_add Finset.univ
        (fun s=> v r*star (v s) *
          ∑ n∈S,phase ((n:ℝ)*(y r-y s)))
        (Finset.mem_univ r)).symm
    _=∑ r,(((S.card:ℝ)*‖v r‖^2:ℝ):ℂ) +
          ∑ r,∑ s∈Finset.univ.erase r,
            v r*star (v s) *
              ∑ n∈S,phase ((n:ℝ)*(y r-y s)):=by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z:ℂ=> z+_)
      apply Finset.sum_congr rfl
      intro r _
      rw [Zwq]
      simp only [Complex.star_def,RCLike.mul_conj]
      push_cast
      exact mul_comm _ _
    _=(((S.card:ℝ)*∑ r,‖v r‖^2:ℝ):ℂ) +
          ∑ r,∑ s∈Finset.univ.erase r,
            v r*star (v s) *
              ∑ n∈S,phase ((n:ℝ)*(y r-y s)):=by
      congr 1
      push_cast
      rw [Finset.mul_sum]
private lemma Zwp
    (t:ℝ) (ht:(t:UnitAddCircle) ≠ 0) (m0 N:ℕ):
    (∑ n∈Finset.Ioc m0 (m0+N),phase ((n:ℝ)*t)) =
      Complex.I/2 *
        (phase (((m0:ℝ)+1/2)*t) -
          phase ((((m0+N:ℕ):ℝ)+1/2)*t)) *
        (((Real.sin (Real.pi*t))⁻¹:ℝ):ℂ):=by
  calc
    (∑ n∈Finset.Ioc m0 (m0+N),phase ((n:ℝ)*t)) =
        ∑ n∈Finset.Ioc m0 (m0+N),
          Zyt (n • (t:UnitAddCircle)):=by
      apply Finset.sum_congr rfl
      intro n _
      exact (Zbm t n).symm
    _=Complex.I/2 *
        (Complex.exp (2*Real.pi*Complex.I *
          (((m0:ℝ)+1/2)*t)) -
         Complex.exp (2*Real.pi*Complex.I *
          ((((m0+N:ℕ):ℝ)+1/2)*t))) *
        (((Real.sin (Real.pi*t))⁻¹:ℝ):ℂ):=
      Zxb t ht m0 N
    _=_:=by
      simp only [phase]
      congr 3 <;> push_cast <;> ring_nf
private lemma Zoa
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (y:ι→ℝ) (v:ι→ℂ)
    (hneq:∀ r s,r ≠ s →
      ((y r-y s:ℝ):UnitAddCircle) ≠ 0)
    (m0 N:ℕ):
    (∑ r,∑ s∈Finset.univ.erase r,
      v r*star (v s) *
        ∑ n∈Finset.Ioc m0 (m0+N),
          phase ((n:ℝ)*(y r-y s))) =
      Complex.I/2 *
        (Zcp y
            (fun r=> v r*phase (((m0:ℝ)+1/2)*y r)) -
          Zcp y
            (fun r=> v r *
              phase ((((m0+N:ℕ):ℝ)+1/2)*y r))):=by
  rw [Zcp,Zcp]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hrs:r ≠ s:=Ne.symm (Finset.ne_of_mem_erase hs)
  rw [Zwp (y r-y s) (hneq r s hrs)]
  rw [Zow,Zow]
  simp only [star_mul']
  ring
private lemma Zox
    {ι:Type*} [Fintype ι]
    (a:ℝ) (y:ι→ℝ) (v:ι→ℂ):
    (∑ r,‖v r*phase (a*y r)‖^2)=∑ r,‖v r‖^2:=by
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.norm_mul,Zou,mul_one]
private lemma Zny
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (y:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (y r:UnitAddCircle) (y s:UnitAddCircle))
    (v:ι→ℂ) (m0 N:ℕ):
    ‖∑ r,∑ s∈Finset.univ.erase r,
      v r*star (v s) *
        ∑ n∈Finset.Ioc m0 (m0+N),
          phase ((n:ℝ)*(y r-y s))‖ ≤
      δ⁻¹*∑ r,‖v r‖^2:=by
  have hneq:∀ r s,r ≠ s →
      ((y r-y s:ℝ):UnitAddCircle) ≠ 0:=by
    intro r s hrs
    change (y r:UnitAddCircle)-(y s:UnitAddCircle) ≠ 0
    exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
  rw [Zoa y v hneq m0 N]
  let u₀:ι→ℂ:=
    fun r=> v r*phase (((m0:ℝ)+1/2)*y r)
  let u₁:ι→ℂ:=
    fun r=> v r*phase ((((m0+N:ℕ):ℝ)+1/2)*y r)
  have h₀:=Znr y hδ hsep u₀
  have h₁:=Znr y hδ hsep u₁
  have he₀:(∑ r,‖u₀ r‖^2)=∑ r,‖v r‖^2:=by
    exact Zox _ y v
  have he₁:(∑ r,‖u₁ r‖^2)=∑ r,‖v r‖^2:=by
    exact Zox _ y v
  calc
    ‖Complex.I/2 *
        (Zcp y u₀-Zcp y u₁)‖ =
        (1/2:ℝ) *
          ‖Zcp y u₀-Zcp y u₁‖:=by
      rw [Complex.norm_mul,norm_div,Complex.norm_I]
      norm_num
    _≤(1/2:ℝ) *
        (‖Zcp y u₀‖ +
          ‖Zcp y u₁‖):=by
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _≤(1/2:ℝ) *
        (δ⁻¹*∑ r,‖v r‖^2+δ⁻¹*∑ r,‖v r‖^2):=by
      gcongr
      · simpa only [he₀] using h₀
      · simpa only [he₁] using h₁
    _=δ⁻¹*∑ r,‖v r‖^2:=by ring
private lemma Zwr
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (y:ι→ℝ) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s →
      δ≤ dist (y r:UnitAddCircle) (y s:UnitAddCircle))
    (m0 N:ℕ) (v:ι→ℂ):
    (∑ n∈Finset.Ioc m0 (m0+N),
      ‖∑ r,phase ((n:ℝ)*y r)*v r‖^2) ≤
      ((N:ℝ)+δ⁻¹)*∑ r,‖v r‖^2:=by
  let S:Finset ℕ:=Finset.Ioc m0 (m0+N)
  let E:ℝ:=∑ r,‖v r‖^2
  let O:ℂ:=∑ r,∑ s∈Finset.univ.erase r,
    v r*star (v s) *
      ∑ n∈S,phase ((n:ℝ)*(y r-y s))
  have hexpand:
      (((∑ n∈S,‖∑ r,phase ((n:ℝ)*y r)*v r‖^2:ℝ):ℂ)) =
        ((S.card:ℝ)*E:ℝ)+O:=by
    exact Zws S y v
  have hre:=congrArg Complex.re hexpand
  have hre':
      (∑ n∈S,‖∑ r,phase ((n:ℝ)*y r)*v r‖^2) =
        (S.card:ℝ)*E+O.re:=by
    simpa only [Complex.add_re,Complex.ofReal_re] using hre
  have hcard:(S.card:ℝ)=N:=by
    dsimp only [S]
    rw [Nat.card_Ioc]
    norm_num
  have hO:‖O‖≤δ⁻¹*E:=by
    exact Zny y hδ hsep v m0 N
  calc
    (∑ n∈Finset.Ioc m0 (m0+N),
        ‖∑ r,phase ((n:ℝ)*y r)*v r‖^2) =
        (N:ℝ)*E+O.re:=by rw [hre',hcard]
    _≤(N:ℝ)*E+‖O‖:=
      add_le_add_right (Complex.re_le_norm O) _
    _≤(N:ℝ)*E+δ⁻¹*E:=
      add_le_add_right hO _
    _=((N:ℝ)+δ⁻¹)*∑ r,‖v r‖^2:=by
      dsimp only [E]
      ring
theorem Zwm
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι→ UnitAddCircle) {δ:ℝ} (hδ:0 < δ)
    (hsep:∀ r s,r ≠ s→δ≤ dist (x r) (x s))
    (m0 N:ℕ) (c:ℕ→ℂ):
    (∑ r,‖∑ n∈Finset.Ioc m0 (m0+N),
      c n*Zyt (n • x r)‖^2) ≤
      ((N:ℝ)+δ⁻¹) *
        ∑ n∈Finset.Ioc m0 (m0+N),‖c n‖^2:=by
  classical
  let S:Finset ℕ:=Finset.Ioc m0 (m0+N)
  let y:ι→ℝ:=fun r=> lift (x r)
  let C:ι→{n:ℕ // n∈S}→ℂ:=
    fun r n=> Zyt (n.1 • x r)
  let w:{n:ℕ // n∈S}→ℂ:=fun n=> c n.1
  have hsep':∀ r s,r ≠ s →
      δ≤ dist (y r:UnitAddCircle) (y s:UnitAddCircle):=by
    intro r s hrs
    simpa only [y,Zbu] using hsep r s hrs
  have hA:0≤(N:ℝ)+δ⁻¹:=
    add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
  have hdual:∀ v:ι→ℂ,
      (∑ n:{n:ℕ // n∈S},‖∑ r,C r n*v r‖^2) ≤
        ((N:ℝ)+δ⁻¹)*∑ r,‖v r‖^2:=by
    intro v
    dsimp only [C]
    rw [Finset.sum_coe_sort S
      (fun n:ℕ=> ‖∑ r,Zyt (n • x r)*v r‖^2)]
    simpa only [S,y,Zbn] using
      Zwr y hδ hsep' m0 N v
  have htranspose:=Zhl C hA hdual w
  dsimp only [C,w] at htranspose
  have hinner (r:ι):
      (∑ n:{n:ℕ // n∈S},
        Zyt (n.1 • x r)*c n.1) =
        ∑ n∈S,Zyt (n • x r)*c n:=
    Finset.sum_coe_sort S
      (fun n:ℕ=> Zyt (n • x r)*c n)
  simp_rw [hinner] at htranspose
  rw [Finset.sum_coe_sort S (fun n:ℕ=> ‖c n‖^2)] at htranspose
  simpa only [S,mul_comm] using htranspose
end
end BG
end
section
noncomputable section
namespace BG
theorem Zwj
    (Q m0 N:ℕ) (c:ℕ→ℂ):
    (∑ z:Zs1 Q,
      ‖∑ n∈Finset.Ioc m0 (m0+N),
        c n*ZMod.stdAddChar
          ((z.2:ZMod z.1.1)*(n:ZMod z.1.1))‖^2) ≤
      ((N:ℝ)+(Q:ℝ)^2) *
        ∑ n∈Finset.Ioc m0 (m0+N),‖c n‖^2:=by
  classical
  by_cases hQ:Q=0
  · subst Q
    simp [Zs1,Zp1]
    positivity
  · have hQpos:(0:ℝ) < Q:=by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hdelta:(0:ℝ) < 1/(Q:ℝ)^2:=
      div_pos zero_lt_one (sq_pos_of_pos hQpos)
    have hlarge:=Zwm
      (x:=Zs3)
      (δ:=(1:ℝ)/(Q:ℝ)^2) hdelta
      (fun r s hrs=> Zog hrs)
      m0 N c
    simp_rw [Zyv] at hlarge
    simpa only [inv_div,div_one] using hlarge
end BG
end
end
section
namespace BG
noncomputable section
abbrev Zqp (d:ℕ):=
  {ψ:DirichletCharacter ℂ d // ψ.IsPrimitive}
abbrev Zbp (q d:ℕ):=
  {χ:DirichletCharacter ℂ q // χ.conductor=d}
noncomputable instance Zqr (d:ℕ):
    Fintype (Zqp d):=Fintype.ofFinite _
noncomputable instance Zbq (q d:ℕ):
    Fintype (Zbp q d):=Fintype.ofFinite _
noncomputable def Zqq
    {q d:ℕ} (hq:0 < q) (hd:d∣q):
    Zqp d ≃ Zbp q d:=by
  letI:NeZero q:=⟨by omega⟩
  let f:Zqp d→ Zbp q d:=fun ψ ↦
    ⟨DirichletCharacter.changeLevel hd ψ.1,by
      rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
      exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
  have hf_injective:Function.Injective f:=by
    intro ψ ψ' h
    apply Subtype.ext
    apply DirichletCharacter.changeLevel_injective hd
    exact congrArg Subtype.val h
  have hf_surjective:Function.Surjective f:=by
    intro χ
    rcases χ with ⟨χ,hχ⟩
    subst d
    refine ⟨⟨χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive⟩,?_⟩
    apply Subtype.ext
    exact χ.changeLevel_primitiveCharacter
  exact Equiv.ofBijective f ⟨hf_injective,hf_surjective⟩
theorem Zvy
    {q d:ℕ} (hq:0 < q) (hd:d∣q)
    {M:Type*} [AddCommMonoid M]
    (F:DirichletCharacter ℂ q→ M):
    (∑ χ:Zbp q d,F χ.1) =
      ∑ ψ:Zqp d,
        F (DirichletCharacter.changeLevel hd ψ.1):=by
  let : NeZero q := ⟨by omega⟩
  apply Fintype.sum_equiv (Zqq hq hd).symm
      (fun χ:Zbp q d ↦ F χ.1)
      (fun ψ:Zqp d ↦
        F (DirichletCharacter.changeLevel hd ψ.1))
  intro χ
  have hχ:=(Zqq hq hd).apply_symm_apply χ
  exact (congrArg (fun z:Zbp q d ↦ F z.1) hχ).symm
noncomputable def Zch {q:ℕ} (hq:0 < q)
    (χ:DirichletCharacter ℂ q):q.divisors:=
  ⟨χ.conductor,Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,by omega⟩⟩
noncomputable def Zci {q:ℕ} (hq:0 < q)
    (d:q.divisors):
    {χ:DirichletCharacter ℂ q // Zch hq χ=d} ≃
      Zbp q d.1 where
  toFun χ:=⟨χ.1,congrArg Subtype.val χ.2⟩
  invFun χ:=⟨χ.1,Subtype.ext χ.2⟩
  left_inv χ:=by
    apply Subtype.ext
    rfl
  right_inv χ:=by
    apply Subtype.ext
    rfl
theorem Zvw
    {q:ℕ} (hq:0 < q)
    {M:Type*} [AddCommMonoid M]
    (F:DirichletCharacter ℂ q→ M):
    (∑ χ:DirichletCharacter ℂ q,F χ) =
      ∑ d:q.divisors,
        ∑ χ:Zbp q d.1,F χ.1:=by
  let g:=Zch hq
  have hfiber:=Fintype.sum_fiberwise g F
  rw [← hfiber]
  apply Fintype.sum_congr
  intro d
  exact Fintype.sum_equiv (Zci hq d)
    (fun χ:{χ:DirichletCharacter ℂ q // g χ=d} ↦ F χ.1)
    (fun χ:Zbp q d.1 ↦ F χ.1)
    (fun χ ↦ rfl)
theorem Zvx
    {q:ℕ} (hq:0 < q)
    {M:Type*} [AddCommMonoid M]
    (F:DirichletCharacter ℂ q→ M):
    (∑ χ:DirichletCharacter ℂ q,F χ) =
      ∑ d:q.divisors,
        ∑ ψ:Zqp d.1,
          F (DirichletCharacter.changeLevel
            (Nat.dvd_of_mem_divisors d.2) ψ.1):=by
  rw [Zvw hq F]
  apply Fintype.sum_congr
  intro d
  exact Zvy hq
    (Nat.dvd_of_mem_divisors d.2) F
theorem Zbd
    {q:ℕ} (hq:0 < q):
    Fintype.card (DirichletCharacter ℂ q) =
      ∑ d:q.divisors,Fintype.card (Zqp d.1):=by
  have h:=Zvx
    (M:=ℕ) hq (fun _ ↦ 1)
  simpa using h
theorem Zy7
    {q:ℕ} (hq:0 < q):
    q.totient =
      ∑ d:q.divisors,Fintype.card (Zqp d.1):=by
  let : NeZero q := ⟨by omega⟩
  calc
    q.totient=Nat.card (DirichletCharacter ℂ q):=
      (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q).symm
    _=Fintype.card (DirichletCharacter ℂ q):=Nat.card_eq_fintype_card
    _=∑ d:q.divisors,Fintype.card (Zqp d.1):=
      Zbd hq
end
end BG
end
section
namespace BG
noncomputable section
noncomputable def Zdb
    {q:ℕ} [NeZero q] (b:(ZMod q)ˣ→ℂ)
    (χ:DirichletCharacter ℂ q):ℂ:=
  ∑ a:(ZMod q)ˣ,χ⁻¹ (a:ZMod q)*b a
private theorem Zvp
    {q:ℕ} (χ:DirichletCharacter ℂ q) (a:(ZMod q)ˣ):
    star (χ⁻¹ (a:ZMod q))=χ (a:ZMod q):=by
  rw [MulChar.star_apply']
  simp
private theorem Zdd
    {q:ℕ} (χ:DirichletCharacter ℂ q) (a:(ZMod q)ˣ):
    χ ((a:ZMod q)⁻¹)=(χ (a:ZMod q))⁻¹:=by
  rw [show ((a:ZMod q)⁻¹)=(a⁻¹:(ZMod q)ˣ) by
    exact ZMod.inv_coe_unit a]
  rw [← MulChar.coe_toUnitHom χ,← MulChar.coe_toUnitHom χ]
  simp
private theorem Zx8
    {q:ℕ} [NeZero q] (a c:(ZMod q)ˣ):
    (∑ χ:DirichletCharacter ℂ q,
      star (χ⁻¹ (a:ZMod q))*χ⁻¹ (c:ZMod q)) =
      if a=c then (q.totient:ℂ) else 0:=by
  simp_rw [Zvp]
  simp_rw [MulChar.inv_apply_eq_inv']
  calc
    (∑ χ:DirichletCharacter ℂ q,
        χ (a:ZMod q)*(χ (c:ZMod q))⁻¹) =
        ∑ χ:DirichletCharacter ℂ q,
          χ ((c:ZMod q)⁻¹)*χ (a:ZMod q):=by
      apply Finset.sum_congr rfl
      intro χ _hχ
      rw [Zdd]
      ring
    _=if (c:ZMod q)=(a:ZMod q) then (q.totient:ℂ) else 0:=
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a:ZMod q)
    _=if a=c then (q.totient:ℂ) else 0:=by
      congr 1
      exact propext (by
        simpa [eq_comm] using (Units.val_inj:(a:ZMod q)=c↔a=c))
private theorem Zvo
    {q:ℕ} [NeZero q] (b:(ZMod q)ˣ→ℂ)
    (χ:DirichletCharacter ℂ q):
    star (Zdb b χ) =
      ∑ a:(ZMod q)ˣ,star (b a)*star (χ⁻¹ (a:ZMod q)):=by
  unfold Zdb
  calc
    star (∑ a:(ZMod q)ˣ,χ⁻¹ (a:ZMod q)*b a) =
        ∑ a:(ZMod q)ˣ,star (χ⁻¹ (a:ZMod q)*b a):=by
      exact map_sum (starRingEnd ℂ) _ Finset.univ
    _=∑ a:(ZMod q)ˣ,
        star (b a)*star (χ⁻¹ (a:ZMod q)):=by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [star_mul]
theorem Zwf
    {q:ℕ} [NeZero q] (b:(ZMod q)ˣ→ℂ):
    (∑ χ:DirichletCharacter ℂ q,
      ‖Zdb b χ‖^2) =
      (q.totient:ℝ)*∑ a:(ZMod q)ˣ,‖b a‖^2:=by
  have hcomplex:
      (∑ χ:DirichletCharacter ℂ q,
        star (Zdb b χ) *
          Zdb b χ) =
        (q.totient:ℂ)*∑ a:(ZMod q)ˣ,star (b a)*b a:=by
    simp_rw [Zvo]
    unfold Zdb
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    calc
      (∑ χ:DirichletCharacter ℂ q,
          ∑ a:(ZMod q)ˣ,
            ∑ c:(ZMod q)ˣ,
              (star (b a)*star (χ⁻¹ (a:ZMod q))) *
                (χ⁻¹ (c:ZMod q)*b c)) =
          ∑ a:(ZMod q)ˣ,
            ∑ c:(ZMod q)ˣ,
              ∑ χ:DirichletCharacter ℂ q,
                (star (b a)*star (χ⁻¹ (a:ZMod q))) *
                  (χ⁻¹ (c:ZMod q)*b c):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _ha
        rw [Finset.sum_comm]
      _=∑ a:(ZMod q)ˣ,
          ∑ c:(ZMod q)ˣ,
            (star (b a)*b c) *
              ∑ χ:DirichletCharacter ℂ q,
                star (χ⁻¹ (a:ZMod q))*χ⁻¹ (c:ZMod q):=by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _hχ
        ring
      _=∑ a:(ZMod q)ˣ,
          ∑ c:(ZMod q)ˣ,
            (star (b a)*b c) *
              (if a=c then (q.totient:ℂ) else 0):=by
        simp_rw [Zx8]
      _=∑ a:(ZMod q)ˣ,
          (q.totient:ℂ)*(star (b a)*b a):=by
        apply Finset.sum_congr rfl
        intro a _ha
        simp
        ring
  rw [Complex.star_def] at hcomplex
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hcomplex
  exact_mod_cast hcomplex
private theorem Zwh
    {q:ℕ} [NeZero q] (b:(ZMod q)ˣ→ℂ):
    (∑ ψ:Zqp q,
      ‖Zdb b ψ.1‖^2) ≤
      ∑ χ:DirichletCharacter ℂ q,
        ‖Zdb b χ‖^2:=by
  classical
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun χ:DirichletCharacter ℂ q ↦ χ.IsPrimitive))
    (by simp) (fun χ ↦ ‖Zdb b χ‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (by intros; positivity)
theorem Zwg
    {q:ℕ} [NeZero q] (b:(ZMod q)ˣ→ℂ):
    (∑ ψ:Zqp q,
      ‖Zdb b ψ.1‖^2) ≤
      (q.totient:ℝ)*∑ a:(ZMod q)ˣ,‖b a‖^2:=by
  rw [← Zwf]
  exact Zwh b
end
end BG
end
section
namespace BG
open AddChar Finset
private theorem Zx9 {q:ℕ} [NeZero q] (f:ZMod q→ℂ):
    (∑ k:ZMod q,star (ZMod.dft f k)*ZMod.dft f k) =
      (q:ℂ)*∑ j:ZMod q,star (f j)*f j:=by
  classical
  have hstar (x:ZMod q):
      star (ZMod.stdAddChar x)=ZMod.stdAddChar (-x):=by
    simpa only [Complex.star_def] using
      (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
  simp only [ZMod.dft_apply,smul_eq_mul,star_sum,star_mul]
  simp_rw [hstar]
  simp only [neg_neg]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  have hsummand (i k:ZMod q):
      star (f j)*ZMod.stdAddChar (j*k) *
          (ZMod.stdAddChar (-(i*k))*f i) =
        (star (f j)*f i)*ZMod.stdAddChar (k*(j-i)):=by
    calc
      _=(star (f j)*f i) *
          (ZMod.stdAddChar (j*k)*ZMod.stdAddChar (-(i*k))):=by ring
      _=(star (f j)*f i) *
          ZMod.stdAddChar (j*k+-(i*k)):=by rw [map_add_eq_mul]
      _=_:=by
        rw [show j*k+-(i*k)=k*(j-i) by ring]
  simp_rw [hsummand,← Finset.mul_sum]
  simp_rw [AddChar.sum_mulShift (ψ:=ZMod.stdAddChar) _
    (ZMod.isPrimitive_stdAddChar q)]
  simp only [sub_eq_zero,ZMod.card,Nat.cast_ite,Nat.cast_zero,
    mul_ite,mul_zero]
  simp [eq_comm]
  ring
theorem Zwd {q:ℕ} [NeZero q] (f:ZMod q→ℂ):
    (∑ k:ZMod q,‖ZMod.dft f k‖^2) =
      (q:ℝ)*∑ j:ZMod q,‖f j‖^2:=by
  have h:=Zx9 f
  rw [Complex.star_def] at h
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
theorem Zwe {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q):
    (∑ j:ZMod q,‖χ j‖^2)=(Nat.totient q:ℝ):=by
  classical
  calc
    (∑ j:ZMod q,‖χ j‖^2) =
        ∑ j:ZMod q,if IsUnit j then 1 else 0:=by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj:IsUnit j
      · have hnorm:‖χ j‖=1:=by
          rw [← hj.unit_spec]
          exact χ.unit_norm_eq_one hj.unit
        simp [hj,hnorm]
      · simp [hj,χ.map_nonunit hj]
    _=(((Finset.univ:Finset (ZMod q)).filter IsUnit).card:ℝ):=by
      simp
    _=((Fintype.card (ZMod q)ˣ:ℕ):ℝ):=by
      congr 1
      calc
        ((Finset.univ:Finset (ZMod q)).filter IsUnit).card =
            (Finset.univ.map ⟨((↑):(ZMod q)ˣ→ ZMod q),
              Units.val_injective⟩).card:=by
          congr 1
          ext j
          simp [IsUnit]
        _=Fintype.card (ZMod q)ˣ:=by simp
    _=(Nat.totient q:ℝ):=by rw [ZMod.card_units_eq_totient]
theorem Znw {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive):
    ‖gaussSum χ ZMod.stdAddChar‖=Real.sqrt q:=by
  have hmassNeg:
      (∑ k:ZMod q,‖χ⁻¹ (-k)‖^2)=(Nat.totient q:ℝ):=by
    calc
      _=∑ k:ZMod q,‖χ⁻¹ k‖^2:=
        Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖^2)
      _=(Nat.totient q:ℝ):=Zwe χ⁻¹
  have hparseval:=Zwd (f:=fun j ↦ χ j)
  simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum,norm_mul,mul_pow] at hparseval
  rw [← Finset.sum_mul,hmassNeg,
    Zwe χ] at hparseval
  have htotient:(Nat.totient q:ℝ) ≠ 0:=by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
      (Nat.pos_of_ne_zero (NeZero.ne q))))
  have hsquare:‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
    apply mul_left_cancel₀ htotient
    calc
      (Nat.totient q:ℝ)*‖gaussSum χ ZMod.stdAddChar‖^2 =
          (q:ℝ)*Nat.totient q:=hparseval
      _=(Nat.totient q:ℝ)*q:=by ring
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
    norm_nonneg (gaussSum χ ZMod.stdAddChar),Real.sqrt_nonneg (q:ℝ)]
theorem Zqu {q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) (n:ZMod q):
    (∑ a:ZMod q,χ⁻¹ a*ZMod.stdAddChar (a*n)) =
      χ n*gaussSum χ⁻¹ ZMod.stdAddChar:=by
  have hχinv:χ⁻¹.IsPrimitive:=by
    rw [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_inv]
    exact hχ
  have hfourier:=hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
  simpa only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg,inv_inv,
    mul_comm] using hfourier
end BG
end
section
namespace BG
noncomputable section
private theorem Zxd
    {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (n:ZMod q):
    (∑ u:(ZMod q)ˣ,
      χ⁻¹ (u:ZMod q)*ZMod.stdAddChar ((u:ZMod q)*n)) =
      ∑ a:ZMod q,χ⁻¹ a*ZMod.stdAddChar (a*n):=by
  classical
  let : Fintype (IsUnit.submonoid (ZMod q)) := Fintype.ofFinite _
  calc
    (∑ u:(ZMod q)ˣ,
        χ⁻¹ (u:ZMod q)*ZMod.stdAddChar ((u:ZMod q)*n)) =
        ∑ a:IsUnit.submonoid (ZMod q),
          χ⁻¹ (a:ZMod q)*ZMod.stdAddChar ((a:ZMod q)*n):=by
      apply Fintype.sum_equiv
        (Submonoid.unitsTypeEquivIsUnitSubmonoid (M:=ZMod q)).toEquiv
      intro u
      rfl
    _=∑ a∈(Finset.univ:Finset (ZMod q)).filter IsUnit,
        χ⁻¹ a*ZMod.stdAddChar (a*n):=by
      exact (Finset.sum_subtype
        (p:=IsUnit) ((Finset.univ:Finset (ZMod q)).filter IsUnit)
        (by simp) (fun a ↦ χ⁻¹ a*ZMod.stdAddChar (a*n))).symm
    _=∑ a:ZMod q,χ⁻¹ a*ZMod.stdAddChar (a*n):=by
      apply Finset.sum_filter_of_ne
      intro a _ha hterm
      by_contra ha
      simp [MulChar.map_nonunit χ⁻¹ ha] at hterm
theorem Zdc
    {q:ℕ} [NeZero q] (s:Finset ℕ) (c:ℕ→ℂ)
    (ψ:Zqp q):
    Zdb
        (fun u ↦ ∑ n∈s,
          c n*ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q))) ψ.1 =
      gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n∈s,c n*ψ.1 n:=by
  unfold Zdb
  calc
    (∑ u:(ZMod q)ˣ,
        ψ.1⁻¹ (u:ZMod q) *
          ∑ n∈s,
            c n*ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q))) =
        ∑ u:(ZMod q)ˣ,
          ∑ n∈s,
            ψ.1⁻¹ (u:ZMod q) *
              (c n*ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q))):=by
      apply Finset.sum_congr rfl
      intro u _hu
      rw [Finset.mul_sum]
    _=∑ n∈s,
        ∑ u:(ZMod q)ˣ,
          ψ.1⁻¹ (u:ZMod q) *
            (c n*ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q))):=by
      rw [Finset.sum_comm]
    _=∑ n∈s,c n *
        ∑ u:(ZMod q)ˣ,
          ψ.1⁻¹ (u:ZMod q) *
            ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q)):=by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _hu
      ring
    _=∑ n∈s,c n *
        (ψ.1 (n:ZMod q)*gaussSum ψ.1⁻¹ ZMod.stdAddChar):=by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Zxd]
      rw [Zqu (χ:=ψ.1) ψ.2 (n:ZMod q)]
    _=gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n∈s,c n*ψ.1 n:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      ring
theorem Zz3
    {q:ℕ} [NeZero q] (s:Finset ℕ) (c:ℕ→ℂ):
    (q:ℝ)/(q.totient:ℝ) *
        ∑ ψ:Zqp q,
          ‖∑ n∈s,c n*ψ.1 n‖^2 ≤
      ∑ u:(ZMod q)ˣ,
        ‖∑ n∈s,
          c n*ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q))‖^2:=by
  let b:(ZMod q)ˣ→ℂ:=fun u ↦
    ∑ n∈s,c n*ZMod.stdAddChar ((u:ZMod q)*(n:ZMod q))
  have hphi:(0:ℝ) < q.totient:=by
    exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  have htransform (ψ:Zqp q):
      ‖Zdb b ψ.1‖^2 =
        (q:ℝ)*‖∑ n∈s,c n*ψ.1 n‖^2:=by
    have hψinv:ψ.1⁻¹.IsPrimitive:=by
      rw [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_inv]
      exact ψ.2
    rw [Zdc]
    rw [norm_mul,mul_pow,
      Znw ψ.1⁻¹ hψinv]
    rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  have hsum:
      (∑ ψ:Zqp q,
        ‖Zdb b ψ.1‖^2) =
        (q:ℝ) *
          ∑ ψ:Zqp q,
            ‖∑ n∈s,c n*ψ.1 n‖^2:=by
    simp_rw [htransform,Finset.mul_sum]
  have hparseval:=Zwg b
  rw [div_mul_eq_mul_div,div_le_iff₀ hphi]
  calc
    (q:ℝ) *
        ∑ ψ:Zqp q,
          ‖∑ n∈s,c n*ψ.1 n‖^2 =
        ∑ ψ:Zqp q,
          ‖Zdb b ψ.1‖^2:=hsum.symm
    _≤(q.totient:ℝ)*∑ u:(ZMod q)ˣ,‖b u‖^2:=hparseval
    _=(∑ u:(ZMod q)ˣ,‖b u‖^2)*(q.totient:ℝ):=by ring
end
end BG
end
section
noncomputable section
namespace BG
private theorem Za8 (Q:ℕ):
    Finset.Icc 1 Q=Finset.Ioc 0 Q:=by
  ext q
  simp
  omega
private theorem Zwv
    (Q:ℕ) (f:ℕ→ℝ):
    (∑ q:Zp1 Q,f q.1) =
      ∑ q∈Finset.Ioc 0 Q,f q:=by
  calc
    (∑ q:Zp1 Q,f q.1) =
        ∑ q∈Finset.Icc 1 Q,f q:=
      (Finset.sum_subtype (p:=fun q=> q∈Finset.Icc 1 Q)
        (Finset.Icc 1 Q) (by simp) f).symm
    _=∑ q∈Finset.Ioc 0 Q,f q:=by rw [Za8]
private theorem Zxc
    (Q:ℕ) (f:Zs1 Q→ℝ):
    (∑ q:Zp1 Q,∑ u:(ZMod q.1)ˣ,f ⟨q,u⟩) =
      ∑ z:Zs1 Q,f z:=by
  rw [← Finset.sum_sigma]
  apply Finset.sum_congr
  · ext z
    simp
  · intro z _hz
    rfl
theorem Zxe
    (Q m0 N:ℕ) (c:ℕ→ℂ):
    (∑ q∈Finset.Ioc 0 Q,
      (q:ℝ)/(Nat.totient q:ℝ) *
        ∑ psi:Zqp q,
          ‖∑ n∈Finset.Ioc m0 (m0+N),
            c n*psi.1 n‖^2) ≤
      ((N:ℝ)+(Q:ℝ)^2) *
        ∑ n∈Finset.Ioc m0 (m0+N),‖c n‖^2:=by
  classical
  have hfixed:
      (∑ q:Zp1 Q,
        (q.1:ℝ)/(Nat.totient q.1:ℝ) *
          ∑ psi:Zqp q.1,
            ‖∑ n∈Finset.Ioc m0 (m0+N),
              c n*psi.1 n‖^2) ≤
        ∑ q:Zp1 Q,
          ∑ u:(ZMod q.1)ˣ,
            ‖∑ n∈Finset.Ioc m0 (m0+N),
              c n*ZMod.stdAddChar
                ((u:ZMod q.1)*(n:ZMod q.1))‖^2:=by
    apply Finset.sum_le_sum
    intro q _hq
    exact Zz3
      (q:=q.1) (Finset.Ioc m0 (m0+N)) c
  calc
    (∑ q∈Finset.Ioc 0 Q,
        (q:ℝ)/(Nat.totient q:ℝ) *
          ∑ psi:Zqp q,
            ‖∑ n∈Finset.Ioc m0 (m0+N),
              c n*psi.1 n‖^2) =
        ∑ q:Zp1 Q,
          (q.1:ℝ)/(Nat.totient q.1:ℝ) *
            ∑ psi:Zqp q.1,
              ‖∑ n∈Finset.Ioc m0 (m0+N),
                c n*psi.1 n‖^2:=
      (Zwv Q fun q =>
        (q:ℝ)/(Nat.totient q:ℝ) *
          ∑ psi:Zqp q,
            ‖∑ n∈Finset.Ioc m0 (m0+N),
              c n*psi.1 n‖^2).symm
    _≤∑ q:Zp1 Q,
          ∑ u:(ZMod q.1)ˣ,
            ‖∑ n∈Finset.Ioc m0 (m0+N),
              c n*ZMod.stdAddChar
                ((u:ZMod q.1)*(n:ZMod q.1))‖^2:=hfixed
    _=∑ z:Zs1 Q,
          ‖∑ n∈Finset.Ioc m0 (m0+N),
            c n*ZMod.stdAddChar
              ((z.2:ZMod z.1.1)*(n:ZMod z.1.1))‖^2:=by
      exact Zxc Q fun z =>
        ‖∑ n∈Finset.Ioc m0 (m0+N),
          c n*ZMod.stdAddChar
            ((z.2:ZMod z.1.1)*(n:ZMod z.1.1))‖^2
    _≤((N:ℝ)+(Q:ℝ)^2) *
          ∑ n∈Finset.Ioc m0 (m0+N),‖c n‖^2:=
      Zwj Q m0 N c
private theorem Zxg
    (s t:Finset ℕ) (hst:s⊆t) (c f:ℕ→ℂ):
    (∑ n∈t,(if n∈s then c n else 0)*f n) =
      ∑ n∈s,c n*f n:=by
  calc
    (∑ n∈t,(if n∈s then c n else 0)*f n) =
        ∑ n∈s,(if n∈s then c n else 0)*f n:=by
      symm
      apply Finset.sum_subset hst
      intro n _hnt hns
      simp [hns]
    _=∑ n∈s,c n*f n:=by
      apply Finset.sum_congr rfl
      intro n hns
      simp [hns]
private theorem Zwn
    (s t:Finset ℕ) (hst:s⊆t) (c:ℕ→ℂ):
    (∑ n∈t,‖if n∈s then c n else 0‖^2) =
      ∑ n∈s,‖c n‖^2:=by
  calc
    (∑ n∈t,‖if n∈s then c n else 0‖^2) =
        ∑ n∈s,‖if n∈s then c n else 0‖^2:=by
      symm
      apply Finset.sum_subset hst
      intro n _hnt hns
      simp [hns]
    _=∑ n∈s,‖c n‖^2:=by
      apply Finset.sum_congr rfl
      intro n hns
      simp [hns]
theorem Zxf
    (Q m0 N:ℕ) (s:Finset ℕ)
    (hs:s⊆Finset.Ioc m0 (m0+N)) (c:ℕ→ℂ):
    (∑ q∈Finset.Ioc 0 Q,
      (q:ℝ)/(Nat.totient q:ℝ) *
        ∑ psi:Zqp q,
          ‖∑ n∈s,c n*psi.1 n‖^2) ≤
      ((N:ℝ)+(Q:ℝ)^2)*∑ n∈s,‖c n‖^2:=by
  classical
  let d:ℕ→ℂ:=fun n=> if n∈s then c n else 0
  have htwist (q:ℕ) (psi:Zqp q):
      (∑ n∈Finset.Ioc m0 (m0+N),d n*psi.1 n) =
        ∑ n∈s,c n*psi.1 n:=by
    simpa only [d] using Zxg s
      (Finset.Ioc m0 (m0+N)) hs c (fun n=> psi.1 n)
  have henergy:
      (∑ n∈Finset.Ioc m0 (m0+N),‖d n‖^2) =
        ∑ n∈s,‖c n‖^2:=by
    simpa only [d] using Zwn s
      (Finset.Ioc m0 (m0+N)) hs c
  have hlarge:=Zxe Q m0 N d
  simp_rw [htwist] at hlarge
  rw [henergy] at hlarge
  exact hlarge
end BG
end
end
section
open BG
namespace E38
noncomputable section
lemma Zde (s:Finset ℕ) (k q:ℕ)
    (χ:DirichletCharacter ℂ q):
    (∑ p∈s,χ p)^k =
      ∑ n∈Zpr s k,(Zr4 s k n:ℂ)*χ n:=by
  let χ':ℕ →* ℂ:=χ.toMonoidHom.comp (Nat.castRingHom (ZMod q)).toMonoidHom
  exact Zwc s k χ'
lemma Zr5 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    (k:ℕ):
    ∑ n∈Zpr s k,‖(Zr4 s k n:ℂ)‖^2 ≤
      (k.factorial:ℝ)*(s.card:ℝ)^k:=by
  simp only [Complex.norm_natCast]
  exact_mod_cast Zx6 hs k
theorem Zq9 (s:Finset ℕ) (Q P k:ℕ)
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P):
    (∑ q∈Finset.Ioc 0 Q,
      (q:ℝ)/(Nat.totient q:ℝ) *
        ∑ χ:Zqp q,‖∑ p∈s,χ.val p‖^(2*k)) ≤
      ((P:ℝ)^k+(Q:ℝ)^2) *
        ((k.factorial:ℝ)*(s.card:ℝ)^k):=by
  classical
  have hls:=Zxf
    Q 0 (P^k) (Zpr s k)
    (by simpa using Zps hs hP)
    (fun n=> (Zr4 s k n:ℂ))
  have hnorm (q:ℕ) (χ:Zqp q):
      ‖∑ n∈Zpr s k,(Zr4 s k n:ℂ)*χ.val n‖^2 =
        ‖∑ p∈s,χ.val p‖^(2*k):=by
    rw [← Zde s k q χ.val,norm_pow,← pow_mul,Nat.mul_comm k 2]
  simp_rw [hnorm] at hls
  rw [Nat.cast_pow] at hls
  exact hls.trans (mul_le_mul_of_nonneg_left (Zr5 hs k)
    (by positivity))
def Zpg {q:ℕ} (s:Finset ℕ) (χ:DirichletCharacter ℂ q):ℂ:=
  (∑ p∈s,χ p)/(s.card:ℂ)
theorem Zo8 (s:Finset ℕ) (Q P k:ℕ)
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P) (hne:s.Nonempty):
    (∑ q∈Finset.Ioc 0 Q,
      (q:ℝ)/(Nat.totient q:ℝ) *
        ∑ χ:Zqp q,‖Zpg s χ.val‖^(2*k)) ≤
      (((P:ℝ)^k+(Q:ℝ)^2)*(k.factorial:ℝ))/(s.card:ℝ)^k:=by
  classical
  have hM:0 < (s.card:ℝ):=by exact_mod_cast hne.card_pos
  simp only [Zpg,norm_div,Complex.norm_natCast,div_pow]
  simp_rw [← Finset.sum_div,← mul_div_assoc,← Finset.sum_div]
  have h:=div_le_div_of_nonneg_right (Zq9 s Q P k hs hP)
    (le_of_lt (pow_pos hM (2*k)))
  refine h.trans_eq ?_
  rw [show 2*k=k+k by omega,pow_add]
  field_simp
theorem Zo9
    (s:Finset ℕ) (Q P k:ℕ)
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P) (hne:s.Nonempty):
    (∑ q∈Finset.Ioc 0 Q,
      ∑ χ:Zqp q,‖Zpg s χ.val‖^(2*k)) ≤
      (((P:ℝ)^k+(Q:ℝ)^2)*(k.factorial:ℝ))/(s.card:ℝ)^k:=by
  classical
  refine le_trans (Finset.sum_le_sum ?_)
    (Zo8 s Q P k hs hP hne)
  intro q hq
  have hqpos:=(Finset.mem_Ioc.mp hq).1
  have hφ:0 < (q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hφq:(q.totient:ℝ)≤ q:=by exact_mod_cast Nat.totient_le q
  have hweight:1≤(q:ℝ)/(q.totient:ℝ):=
    (le_div_iff₀ hφ).mpr (by simpa using hφq)
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun χ _=> by positivity) hweight
end
end E38
end
section
namespace E38
noncomputable section
local instance Zbo (q:ℕ):DecidableEq (DirichletCharacter ℂ q):=
  Classical.decEq _
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def Zyh (s:ι→ Finset ℕ) (q:ℕ) (a:ZMod q):ℕ:=by
  classical
  exact (Finset.univ.filter fun f:∀ i,s i =>
    ((∏ i,(f i).val:ℕ):ZMod q)=a).card
lemma Zvv (s:ι→ Finset ℕ) {q:ℕ}
    (χ:DirichletCharacter ℂ q):
    (∑ f:∀ i,s i,χ (∏ i,(f i).val:ℕ)) =
      ∏ i,∑ p∈s i,χ p:=by
  classical
  simp only [Nat.cast_prod,map_prod]
  rw [← Fintype.prod_sum (fun i (p:s i)=> χ p.val)]
  apply Finset.prod_congr rfl
  intro i _hi
  exact (Finset.sum_subtype (s i) (by simp) (fun p=> χ p)).symm
lemma Zy8 (s:ι→ Finset ℕ) {q:ℕ} [NeZero q]
    {a:ZMod q} (ha:IsUnit a):
    (q.totient:ℂ)*(Zyh s q a:ℂ) =
      ∑ χ:DirichletCharacter ℂ q,χ a⁻¹*(∏ i,∑ p∈s i,χ p):=by
  classical
  symm
  calc
    _=∑ χ:DirichletCharacter ℂ q,
        ∑ f:∀ i,s i,χ a⁻¹*χ (∏ i,(f i).val:ℕ):=by
      simp_rw [← Zvv,Finset.mul_sum]
    _=∑ f:∀ i,s i,
        ∑ χ:DirichletCharacter ℂ q,χ a⁻¹*χ (∏ i,(f i).val:ℕ):=
      Finset.sum_comm
    _=∑ f:∀ i,s i,
        if ((∏ i,(f i).val:ℕ):ZMod q)=a then (q.totient:ℂ) else 0:=by
      apply Finset.sum_congr rfl
      intro f _hf
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      simp only [eq_comm]
    _=_:=by simp [Zyh,mul_comm,Finset.sum_ite]
lemma Zpj (s:Finset ℕ) {q:ℕ}
    (χ:DirichletCharacter ℂ q):‖Zpg s χ‖≤1:=by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Zpg]
  have hM:0 < (s.card:ℝ):=by exact_mod_cast hs.card_pos
  rw [Zpg,norm_div,Complex.norm_natCast,div_le_one hM]
  calc
    ‖∑ p∈s,χ p‖≤∑ p∈s,‖χ p‖:=norm_sum_le _ _
    _≤∑ _p∈s,(1:ℝ):=Finset.sum_le_sum fun p _hp=> χ.norm_le_one p
    _=_:=by simp
def Zym (s:ι→ Finset ℕ) (q:ℕ) (a:ZMod q):ℝ:=
  (Zyh s q a:ℝ)/∏ i,((s i).card:ℝ)
lemma Zy9 (s:ι→ Finset ℕ) {q:ℕ} [NeZero q]
    {a:ZMod q} (ha:IsUnit a):
    (q.totient:ℂ)*(Zym s q a:ℂ) =
      ∑ χ:DirichletCharacter ℂ q,χ a⁻¹*(∏ i,Zpg (s i) χ):=by
  classical
  simp only [Zym,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_prod,Zpg,Finset.prod_div_distrib]
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  rw [Zy8 s ha]
lemma Zyo (s:ι→ Finset ℕ) {q:ℕ} [NeZero q]
    {a:ZMod q} (ha:IsUnit a):
    (Zym s q a:ℂ) -
        (∏ i,Zpg (s i) (1:DirichletCharacter ℂ q))/q.totient =
      (∑ χ∈Finset.univ.erase (1:DirichletCharacter ℂ q),
        χ a⁻¹*(∏ i,Zpg (s i) χ))/q.totient:=by
  classical
  have hφ:(q.totient:ℂ) ≠ 0:=by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hia:IsUnit a⁻¹:=by
    rw [← ha.unit_spec,ZMod.inv_coe_unit]
    exact Units.isUnit _
  have h:=Zy9 s ha
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1:DirichletCharacter ℂ q)),
    MulChar.one_apply hia,one_mul] at h
  apply (eq_div_iff hφ).mpr
  rw [sub_mul,div_mul_cancel₀ _ hφ]
  linear_combination h
theorem Zyn (s:ι→ Finset ℕ)
    {q:ℕ} [NeZero q] {a:ZMod q} (ha:IsUnit a):
    ‖(Zym s q a:ℂ) -
        (∏ i,Zpg (s i) (1:DirichletCharacter ℂ q))/q.totient‖ ≤
      (∑ χ∈Finset.univ.erase (1:DirichletCharacter ℂ q),
        ∏ i,‖Zpg (s i) χ‖)/(q.totient:ℝ):=by
  classical
  rw [Zyo s ha,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro χ _hχ
  rw [norm_mul,norm_prod]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _=> norm_nonneg _)
    (χ.norm_le_one a⁻¹)
omit [DecidableEq ι] in
lemma Zqz (f:ι→ℝ) [Nonempty ι]
    (hf:∀ i,0≤ f i):
    ∏ i,f i≤∑ i,f i^Fintype.card ι:=by
  classical
  obtain ⟨j,_hj,hj⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  calc
    ∏ i,f i≤∏ _i:ι,f j:=
      Finset.prod_le_prod (fun i _=> hf i) (fun i hi=> hj i hi)
    _=f j^Fintype.card ι:=by simp
    _≤∑ i,f i^Fintype.card ι:=
      Finset.single_le_sum (fun i _=> pow_nonneg (hf i) _) (Finset.mem_univ j)
theorem Zxr (s:Fin 10→ Finset ℕ)
    {q:ℕ} [NeZero q] {a:ZMod q} (ha:IsUnit a):
    ‖(Zym s q a:ℂ) -
        (∏ i,Zpg (s i) (1:DirichletCharacter ℂ q))/q.totient‖ ≤
      (∑ χ∈Finset.univ.erase (1:DirichletCharacter ℂ q),
        ∑ i,‖Zpg (s i) χ‖^10)/(q.totient:ℝ):=by
  classical
  refine (Zyn s ha).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro χ _hχ
  simpa using Zqz (fun i=> ‖Zpg (s i) χ‖)
    (fun i=> norm_nonneg _)
end
end E38
end
section
namespace E38
noncomputable section
local instance Zyb (q:ℕ):DecidableEq (DirichletCharacter ℂ q):=
  Classical.decEq _
lemma Zpi {d q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ d) (hd:d∣q) (s:Finset ℕ)
    (hs:∀ p∈s,p.Prime):
    ‖Zpg s (DirichletCharacter.changeLevel hd χ) -
        Zpg s χ‖≤(q.primeFactors.card:ℝ)/(s.card:ℝ):=by
  classical
  rw [Zpg,Zpg,← sub_div,norm_div,Complex.norm_natCast,
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _≤∑ p∈s,‖DirichletCharacter.changeLevel hd χ p-χ p‖:=norm_sum_le _ _
    _≤∑ p∈s,if p∈q.primeFactors then (1:ℝ) else 0:=by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hpf:p∈q.primeFactors
      · rw [if_pos hpf]
        have hnu:¬ IsUnit (p:ZMod q):=by
          rw [ZMod.isUnit_prime_iff_not_dvd (hs p hp)]
          exact not_not.mpr (Nat.dvd_of_mem_primeFactors hpf)
        rw [MulChar.map_nonunit _ hnu,zero_sub,norm_neg]
        exact χ.norm_le_one p
      · rw [if_neg hpf]
        have hpd:¬ p∣q:=fun h=> hpf ((hs p hp).mem_primeFactors h (NeZero.ne q))
        have hcop:=(hs p hp).coprime_iff_not_dvd.mpr hpd
        have heq:DirichletCharacter.changeLevel hd χ p=χ p:=by
          simpa using χ.changeLevel_eq_cast_of_dvd' hd hcop.isCoprime
        simp [heq]
    _=((s ∩ q.primeFactors).card:ℝ):=by
      simp only [Finset.sum_boole,Finset.filter_mem_eq_inter]
    _≤(q.primeFactors.card:ℝ):=by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
lemma Zpk (s:Finset ℕ) (hs:s.Nonempty):
    Zpg s (1:DirichletCharacter ℂ 1)=1:=by
  have hf (p:ℕ):(1:DirichletCharacter ℂ 1) p=1:=by
    rw [Subsingleton.elim (p:ZMod 1) 1]
    exact map_one _
  have hM:(s.card:ℂ) ≠ 0:=by exact_mod_cast hs.card_pos.ne'
  simp [Zpg,hf,hM]
lemma Zpl {q:ℕ} [NeZero q]
    (s:Finset ℕ) (hs:∀ p∈s,p.Prime) (hne:s.Nonempty):
    ‖Zpg s (1:DirichletCharacter ℂ q)-1‖ ≤
      (q.primeFactors.card:ℝ)/(s.card:ℝ):=by
  have h:=Zpi
    (1:DirichletCharacter ℂ 1) (one_dvd q) s hs
  simpa only [map_one,Zpk s hne] using h
lemma Znz {ι:Type*} (s:Finset ι) (f:ι→ℂ)
    (hf:∀ i∈s,‖f i‖≤1):
    ‖(∏ i∈s,f i)-1‖≤∑ i∈s,‖f i-1‖:=by
  classical
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert i s hi ih =>
    have hfi:=hf i (Finset.mem_insert_self i s)
    have hfs:∀ j∈s,‖f j‖≤1:=fun j hj=> hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    calc
      ‖f i*(∏ j∈s,f j)-1‖ =
          ‖f i*((∏ j∈s,f j)-1)+(f i-1)‖:=by congr 1; ring
      _≤‖f i*((∏ j∈s,f j)-1)‖+‖f i-1‖:=norm_add_le _ _
      _≤‖(∏ j∈s,f j)-1‖+‖f i-1‖:=by
        rw [norm_mul]
        exact add_le_add
          (mul_le_of_le_one_left (norm_nonneg ((∏ j∈s,f j)-1)) hfi) le_rfl
      _≤_:=by linarith [ih hfs]
theorem Zqv {ι:Type*} [Fintype ι] (s:ι→ Finset ℕ)
    {q:ℕ} [NeZero q] (hs:∀ i p,p∈s i→ p.Prime)
    (hne:∀ i,(s i).Nonempty):
    ‖(∏ i,Zpg (s i) (1:DirichletCharacter ℂ q))-1‖ ≤
      ∑ i,(q.primeFactors.card:ℝ)/((s i).card:ℝ):=by
  refine (Znz Finset.univ
    (fun i=> Zpg (s i) (1:DirichletCharacter ℂ q))
    (fun i _=> Zpj _ _)).trans ?_
  exact Finset.sum_le_sum fun i _=> Zpl
    (s i) (hs i) (hne i)
theorem Zxs (s:Fin 10→ Finset ℕ)
    {q:ℕ} [NeZero q] {a:ZMod q} (ha:IsUnit a)
    (hs:∀ i p,p∈s i→ p.Prime) (hne:∀ i,(s i).Nonempty):
    ‖(Zym s q a:ℂ)-1/(q.totient:ℂ)‖ ≤
      ((∑ i,(q.primeFactors.card:ℝ)/((s i).card:ℝ)) +
        ∑ χ∈Finset.univ.erase (1:DirichletCharacter ℂ q),
          ∑ i,‖Zpg (s i) χ‖^10)/(q.totient:ℝ):=by
  classical
  let c:ℂ:=∏ i,Zpg (s i) (1:DirichletCharacter ℂ q)
  have htri:=norm_sub_le_norm_sub_add_norm_sub (Zym s q a:ℂ)
    (c/(q.totient:ℂ)) (1/(q.totient:ℂ))
  have hp:‖c/(q.totient:ℂ)-1/(q.totient:ℂ)‖ ≤
      (∑ i,(q.primeFactors.card:ℝ)/((s i).card:ℝ))/(q.totient:ℝ):=by
    rw [← sub_div,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (Zqv s hs hne)
      (Nat.cast_nonneg _)
  calc
    _≤_:=htri
    _≤_:=add_le_add (Zxr s ha) hp
    _=_:=by rw [← add_div]; congr 1; exact add_comm _ _
end
end E38
end
section
open BG
namespace E38
noncomputable section
local instance Zcg (q:ℕ):DecidableEq (DirichletCharacter ℂ q):=
  Classical.decEq _
def Zqs (s:Finset ℕ) (k q:ℕ):ℝ:=
  ∑ χ:Zqp q,‖Zpg s χ.val‖^k
def Znk (s:Finset ℕ) (k q:ℕ):ℝ:=
  ∑ χ∈Finset.univ.erase (1:DirichletCharacter ℂ q),‖Zpg s χ‖^k
def Zdm (s:Finset ℕ) (k q:ℕ):ℝ:=
  ∑ d:q.divisors,if d.val=1 then 0 else Zqs s k d.val
lemma Zqt (s:Finset ℕ) (k q:ℕ):
    0≤ Zqs s k q:=Finset.sum_nonneg fun _ _=> by positivity
lemma Znl (s:Finset ℕ) (k q:ℕ):
    Znk s k q =
      ∑ χ:DirichletCharacter ℂ q,if χ=1 then 0 else ‖Zpg s χ‖^k:=by
  classical
  have h:=Finset.sum_erase_add Finset.univ
    (fun χ:DirichletCharacter ℂ q=> if χ=1 then 0 else ‖Zpg s χ‖^k)
    (Finset.mem_univ 1)
  calc
    _=∑ χ∈Finset.univ.erase (1:DirichletCharacter ℂ q),
        if χ=1 then 0 else ‖Zpg s χ‖^k:=by
      apply Finset.sum_congr rfl
      intro χ hχ
      rw [if_neg (Finset.mem_erase.mp hχ).1]
    _=_:=by simpa only [ite_true,if_pos rfl,add_zero] using h
lemma Zph {d q:ℕ} [NeZero q]
    (χ:DirichletCharacter ℂ d) (hd:d∣q) (s:Finset ℕ)
    (hs:∀ p∈s,p.Prime) (k:ℕ):
    ‖Zpg s (DirichletCharacter.changeLevel hd χ)‖^k ≤
      2^(k-1)*(‖Zpg s χ‖^k +
        ((q.primeFactors.card:ℝ)/(s.card:ℝ))^k):=by
  have he:=Zpi χ hd s hs
  have hn:‖Zpg s (DirichletCharacter.changeLevel hd χ)‖ ≤
      ‖Zpg s χ‖+(q.primeFactors.card:ℝ)/(s.card:ℝ):=by
    have htri:=norm_sub_le_norm_sub_add_norm_sub
      (Zpg s (DirichletCharacter.changeLevel hd χ))
      (Zpg s χ) 0
    simp only [sub_zero] at htri
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hn k).trans
    (add_pow_le (norm_nonneg _) (by positivity) k)
lemma Zcj {q:ℕ} [NeZero q] (s:Finset ℕ)
    (hs:∀ p∈s,p.Prime) (k:ℕ) (d:q.divisors):
    (∑ χ:Zqp d.val,
      if DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.property) χ.val=1 then 0
      else ‖Zpg s
        (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.property) χ.val)‖^k) ≤
      2^(k-1)*((if d.val=1 then 0 else Zqs s k d.val) +
        (Fintype.card (Zqp d.val):ℝ) *
          ((q.primeFactors.card:ℝ)/(s.card:ℝ))^k):=by
  classical
  by_cases hd1:d.val=1
  · have heq (χ:Zqp d.val):
        DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.property) χ.val=1:=by
      rw [χ.val.level_one' hd1,map_one]
    simp only [heq,if_true,Finset.sum_const_zero,hd1]
    positivity
  · calc
      _≤∑ χ:Zqp d.val,
          ‖Zpg s
            (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.property) χ.val)‖^k:=by
        apply Finset.sum_le_sum
        intro χ _hχ
        split_ifs
        · positivity
        · exact le_rfl
      _≤∑ χ:Zqp d.val,
          2^(k-1)*(‖Zpg s χ.val‖^k +
            ((q.primeFactors.card:ℝ)/(s.card:ℝ))^k):=by
        exact Finset.sum_le_sum fun χ _=> Zph
          χ.val (Nat.dvd_of_mem_divisors d.property) s hs k
      _=_:=by
        simp [hd1,← Finset.mul_sum,Finset.sum_add_distrib,Zqs]
theorem Znm {q:ℕ} [NeZero q]
    (s:Finset ℕ) (hs:∀ p∈s,p.Prime) (k:ℕ):
    Znk s k q ≤
      2^(k-1)*(Zdm s k q+(q.totient:ℝ) *
        ((q.primeFactors.card:ℝ)/(s.card:ℝ))^k):=by
  classical
  rw [Znl,
    Zvx (NeZero.pos q)]
  refine (Finset.sum_le_sum (fun d _=> Zcj s hs k d)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_mul]
  have hcard:(∑ d:q.divisors,(Fintype.card (Zqp d.val):ℝ)) =
      (q.totient:ℝ):=by
    exact_mod_cast (Zy7 (NeZero.pos q)).symm
  rw [hcard]
  rfl
end
end E38
end
section
open scoped BigOperators Pointwise
namespace E38
noncomputable section
def Zno (F:ℕ→ℝ) (q:ℕ):ℝ:=
  ∑ d∈q.divisors,if d=1 then 0 else F d
lemma Zdn (s:Finset ℕ) (k q:ℕ):
    Zdm s k q=Zno (Zqs s k) q:=by
  unfold Zdm Zno
  exact (Finset.sum_subtype (p:=fun d=> d∈q.divisors) q.divisors (by simp)
    (fun d=> if d=1 then 0 else Zqs s k d)).symm
lemma Znp (F:ℕ→ℝ) {p:ℕ} (hp:p.Prime):
    Zno F p=F p:=by
  simp [Zno,hp.divisors,hp.ne_one,hp.ne_one.symm]
lemma Znq (F:ℕ→ℝ) (hF:∀ n,0≤ F n)
    {p q:ℕ} (hp:p.Prime) (hq:q.Prime):
    Zno F (p*q)≤ F p+F q+F (p*q):=by
  let G:ℕ→ℝ:=fun n=> if n=1 then 0 else F n
  have hG:∀ n,0≤ G n:=fun n=> by
    dsimp [G]
    split_ifs
    · exact le_rfl
    · exact hF n
  have hpq:p*q ≠ 1:=by nlinarith [hp.two_le,hq.two_le]
  unfold Zno
  rw [Nat.divisors_mul,Finset.mul_def]
  calc
    _≤∑ a∈p.divisors ×ˢ q.divisors,G (a.1*a.2):=
      Finset.sum_image_le_of_nonneg (fun n _=> hG n)
    _=_:=by
      rw [Finset.sum_product,hp.divisors,hq.divisors]
      simp [G,hp.ne_one,hp.ne_one.symm,hq.ne_one,hq.ne_one.symm,
        add_comm,add_left_comm,add_assoc]
lemma Zx3 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    (k:ℕ) (F:ℕ→ℝ) (hF:∀ n,0≤ F n):
    (∑ f:Fin k→ s,F (Zyg s k f)) ≤
      (k.factorial:ℝ)*∑ n∈Zpr s k,F n:=by
  rw [Zxa,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _hn
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Zr6 hs k n) (hF n)
lemma Zx1 (s:Finset ℕ) (F:ℕ→ℝ):
    (∑ p∈s,∑ q∈s,F (p*q)) =
      ∑ f:Fin 2→ s,F (Zyg s 2 f):=by
  classical
  calc
    _=∑ p:s,∑ q:s,F (p.val*q.val):=by
      rw [Finset.sum_subtype (p:=fun p=> p∈s) s (by simp)
        (fun p=> ∑ q∈s,F (p*q))]
      apply Finset.sum_congr rfl
      intro p _hp
      exact Finset.sum_subtype (p:=fun q=> q∈s) s (by simp)
        (fun q=> F (p.val*q))
    _=∑ a:s × s,F (a.1.val*a.2.val):=
      (Fintype.sum_prod_type (fun a:s × s=> F (a.1.val*a.2.val))).symm
    _=_:=by
      symm
      apply Fintype.sum_equiv (finTwoArrowEquiv s)
        (fun f:Fin 2→ s=> F (Zyg s 2 f))
        (fun a:s × s=> F (a.1.val*a.2.val))
      intro f
      simp [Zyg,Fin.prod_univ_two,finTwoArrowEquiv]
lemma Zx2 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    {P:ℕ} (hP:∀ p∈s,p≤ P) (F:ℕ→ℝ) (hF:∀ n,0≤ F n):
    (∑ p∈s,∑ q∈s,F (p*q))≤2*∑ n∈Finset.Ioc 0 (P^2),F n:=by
  rw [Zx1]
  have h:=Zx3 hs 2 F hF
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Zps hs hP)
    (fun n _ _=> hF n)
lemma Zs0 (p q:ℕ):
    1/((p*q).totient:ℝ)≤(1/(p.totient:ℝ))*(1/(q.totient:ℝ)):=by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hpφ:0 < (p.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hp)
  have hqφ:0 < (q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  rw [div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le (mul_pos hpφ hqφ)
    (by exact_mod_cast Nat.totient_super_multiplicative p q)
lemma Zqe {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    (F:ℕ→ℝ) (hF:∀ n,0≤ F n) {W:ℝ} (hW0:0≤ W)
    (hW:∀ p∈s,1/(p.totient:ℝ)≤ W) {p q:ℕ} (hp:p∈s) (hq:q∈s):
    Zno F (p*q)/((p*q).totient:ℝ) ≤
      (F p/(p.totient:ℝ))*(1/(q.totient:ℝ)) +
        (1/(p.totient:ℝ))*(F q/(q.totient:ℝ))+W^2*F (p*q):=by
  have hwp:0≤1/(p.totient:ℝ):=by positivity
  have hwq:0≤1/(q.totient:ℝ):=by positivity
  have hw:(1/(p.totient:ℝ))*(1/(q.totient:ℝ))≤ W^2:=by
    simpa [pow_two] using mul_le_mul (hW p hp) (hW q hq) hwq hW0
  calc
    _=Zno F (p*q)*(1/((p*q).totient:ℝ)):=by ring
    _≤(F p+F q+F (p*q)) *
        ((1/(p.totient:ℝ))*(1/(q.totient:ℝ))):=by
      exact mul_le_mul (Znq F hF (hs p hp) (hs q hq))
        (Zs0 p q) (by positivity)
        (add_nonneg (add_nonneg (hF p) (hF q)) (hF (p*q)))
    _≤_:=by
      have he:=mul_le_mul_of_nonneg_right hw (hF (p*q))
      simp only [div_eq_mul_inv,one_mul] at he ⊢
      nlinarith
theorem Zx0 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    (F:ℕ→ℝ) (hF:∀ n,0≤ F n) {W:ℝ} (hW0:0≤ W)
    (hW:∀ p∈s,1/(p.totient:ℝ)≤ W):
    (∑ p∈s,∑ q∈s,Zno F (p*q)/((p*q).totient:ℝ)) ≤
      2*(∑ p∈s,F p/(p.totient:ℝ))*(∑ q∈s,1/(q.totient:ℝ)) +
        W^2*(∑ p∈s,∑ q∈s,F (p*q)):=by
  calc
    _≤∑ p∈s,∑ q∈s,
        ((F p/(p.totient:ℝ))*(1/(q.totient:ℝ)) +
          (1/(p.totient:ℝ))*(F q/(q.totient:ℝ))+W^2*F (p*q)):=by
      exact Finset.sum_le_sum fun p hp=> Finset.sum_le_sum fun q hq =>
        Zqe hs F hF hW0 hW hp hq
    _=_:=by
      simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      ring
theorem Zq7 {s:Finset ℕ} (hs:∀ p∈s,p.Prime)
    {P:ℕ} (hP:∀ p∈s,p≤ P) (F:ℕ→ℝ) (hF:∀ n,0≤ F n)
    {W:ℝ} (hW0:0≤ W) (hW:∀ p∈s,1/(p.totient:ℝ)≤ W):
    (∑ p∈s,Zno F p/(p.totient:ℝ)) +
        (∑ p∈s,∑ q∈s,Zno F (p*q)/((p*q).totient:ℝ)) ≤
      (W*(1+2*∑ p∈s,1/(p.totient:ℝ))+2*W^2) *
        ∑ n∈Finset.Ioc 0 (P^2),F n:=by
  have hsP:s⊆Finset.Ioc 0 (P^2):=by
    intro p hp
    have hple:=hP p hp
    have hp2:=(hs p hp).two_le
    exact Finset.mem_Ioc.mpr ⟨by omega,by nlinarith⟩
  have hsingle:(∑ p∈s,F p/(p.totient:ℝ)) ≤
      W*∑ n∈Finset.Ioc 0 (P^2),F n:=by
    calc
      _≤∑ p∈s,W*F p:=by
        apply Finset.sum_le_sum
        intro p hp
        have h:=mul_le_mul_of_nonneg_right (hW p hp) (hF p)
        simpa [div_eq_mul_inv,mul_comm] using h
      _=W*∑ p∈s,F p:=by rw [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsP (fun n _ _=> hF n)) hW0
  have hpair:=Zx0 hs F hF hW0 hW
  have hprod:=Zx2 hs hP F hF
  have hsum:0≤∑ p∈s,1/(p.totient:ℝ):=Finset.sum_nonneg fun _ _=> by positivity
  have heq:(∑ p∈s,Zno F p/(p.totient:ℝ)) =
      ∑ p∈s,F p/(p.totient:ℝ):=by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Znp F (hs p hp)]
  rw [heq]
  have hsm:=mul_le_mul_of_nonneg_right hsingle
    (mul_nonneg (by norm_num:(0:ℝ)≤2) hsum)
  have hpm:=mul_le_mul_of_nonneg_left hprod (sq_nonneg W)
  nlinarith
end
end E38
end
section
namespace E38
noncomputable section
def Zm7 (t:Finset ℕ) (F:ℕ→ℝ):ℝ:=
  (∑ p∈t,F p)+∑ p∈t,∑ q∈t,F (p*q)
lemma Zm8 (t:Finset ℕ) (F G:ℕ→ℝ):
    Zm7 t (fun q=> F q+G q)=Zm7 t F+Zm7 t G:=by
  simp only [Zm7,Finset.sum_add_distrib]
  ring
lemma Zmd (t:Finset ℕ) (c:ℝ) (F:ℕ→ℝ):
    Zm7 t (fun q=> c*F q)=c*Zm7 t F:=by
  simp only [Zm7,← Finset.mul_sum]
  ring
lemma Zm9 (t:Finset ℕ) (c:ℝ):
    Zm7 t (fun _=> c)=((t.card:ℝ)+(t.card:ℝ)^2)*c:=by
  simp only [Zm7,Finset.sum_const,nsmul_eq_mul]
  ring
lemma Zmb {t:Finset ℕ} {F G:ℕ→ℝ}
    (hp:∀ p∈t,F p≤ G p) (hpq:∀ p∈t,∀ q∈t,F (p*q)≤ G (p*q)):
    Zm7 t F≤ Zm7 t G:=by
  exact add_le_add (Finset.sum_le_sum hp)
    (Finset.sum_le_sum fun p hpt=> Finset.sum_le_sum fun q hqt=> hpq p hpt q hqt)
lemma Zpn {p q:ℕ} (hp:p.Prime) (hq:q.Prime):
    (p*q).primeFactors.card≤2:=by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
  exact (Finset.card_union_le _ _).trans (by simp)
lemma Zx4 (s:Finset ℕ) (P Y:ℕ)
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P) (hne:s.Nonempty):
    (∑ d∈Finset.Ioc 0 (Y^2),Zqs s 10 d) ≤
      (((P:ℝ)^5+(Y:ℝ)^4)*120)/(s.card:ℝ)^5:=by
  have h:=Zo9 s (Y^2) P 5 hs hP hne
  norm_num only [Nat.factorial,Nat.reduceMul,Nat.cast_ofNat,Nat.cast_pow] at h
  simpa only [Zqs,← pow_mul] using h
theorem Zxi (s t:Finset ℕ) (P Y:ℕ)
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P) (hne:s.Nonempty)
    (ht:∀ p∈t,p.Prime) (hY:∀ p∈t,p≤ Y)
    {W:ℝ} (hW0:0≤ W) (hW:∀ p∈t,1/(p.totient:ℝ)≤ W):
    Zm7 t (fun q=> Zdm s 10 q/(q.totient:ℝ)) ≤
      (W*(1+2*∑ p∈t,1/(p.totient:ℝ))+2*W^2) *
        ((((P:ℝ)^5+(Y:ℝ)^4)*120)/(s.card:ℝ)^5):=by
  simp only [Zm7,Zdn]
  refine (Zq7 ht hY (Zqs s 10)
    (Zqt s 10) hW0 hW).trans ?_
  exact mul_le_mul_of_nonneg_left (Zx4 s P Y hs hP hne)
    (by positivity)
lemma Znn {q:ℕ} [NeZero q] (s:Finset ℕ)
    (hs:∀ p∈s,p.Prime) (hq:q.primeFactors.card≤2):
    Znk s 10 q/(q.totient:ℝ) ≤
      512*(Zdm s 10 q/(q.totient:ℝ) +
        (2/(s.card:ℝ))^10):=by
  have hφ:(q.totient:ℝ) ≠ 0:=by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hω:(q.primeFactors.card:ℝ)/(s.card:ℝ)≤2/(s.card:ℝ):=
    div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)
  have he:=pow_le_pow_left₀ (by positivity) hω 10
  have h:=div_le_div_of_nonneg_right
    (Znm (q:=q) s hs 10) (Nat.cast_nonneg q.totient:
      (0:ℝ)≤ q.totient)
  norm_num only [Nat.reduceSub,Nat.reducePow] at h
  have halg:(512:ℝ)*(Zdm s 10 q +
      (q.totient:ℝ)*((q.primeFactors.card:ℝ)/(s.card:ℝ))^10) /
        (q.totient:ℝ) =
      512*(Zdm s 10 q/(q.totient:ℝ) +
        ((q.primeFactors.card:ℝ)/(s.card:ℝ))^10):=by
    field_simp
  refine h.trans ?_
  calc
    _=512*(Zdm s 10 q/(q.totient:ℝ) +
        ((q.primeFactors.card:ℝ)/(s.card:ℝ))^10):=halg
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num)
theorem Zxj (s t:Finset ℕ) (P Y:ℕ)
    (hs:∀ p∈s,p.Prime) (hP:∀ p∈s,p≤ P) (hne:s.Nonempty)
    (ht:∀ p∈t,p.Prime) (hY:∀ p∈t,p≤ Y)
    {W:ℝ} (hW0:0≤ W) (hW:∀ p∈t,1/(p.totient:ℝ)≤ W):
    Zm7 t (fun q=> Znk s 10 q/(q.totient:ℝ)) ≤
      512*((W*(1+2*∑ p∈t,1/(p.totient:ℝ))+2*W^2) *
        ((((P:ℝ)^5+(Y:ℝ)^4)*120)/(s.card:ℝ)^5) +
        ((t.card:ℝ)+(t.card:ℝ)^2)*(2/(s.card:ℝ))^10):=by
  have hpoint {q:ℕ} (hq0:q ≠ 0) (hq:q.primeFactors.card≤2):=
    @Znn q ⟨hq0⟩ s hs hq
  have hmono:Zm7 t (fun q=> Znk s 10 q/q.totient) ≤
      Zm7 t (fun q=> 512 *
        (Zdm s 10 q/q.totient+(2/(s.card:ℝ))^10)):=by
    apply Zmb
    · intro p hp
      exact hpoint (ht p hp).ne_zero (by simp [(ht p hp).primeFactors])
    · intro p hp q hq
      exact hpoint (mul_ne_zero (ht p hp).ne_zero (ht q hq).ne_zero)
        (Zpn (ht p hp) (ht q hq))
  rw [Zmd,Zm8,Zm9] at hmono
  refine hmono.trans ?_
  have hsum:=Zxi s t P Y hs hP hne ht hY hW0 hW
  gcongr
lemma Zma {ι:Type*} (a:Finset ι) (t:Finset ℕ)
    (F:ι→ℕ→ℝ):
    Zm7 t (fun q=> ∑ i∈a,F i q)=∑ i∈a,Zm7 t (F i):=by
  classical
  induction a using Finset.induction_on with
  | empty=> simp [Zm7]
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi,Zm8,ih]
lemma Zme (t:Finset ℕ):
    Zm7 t (fun q=> 1/(q.totient:ℝ)) ≤
      (∑ p∈t,1/(p.totient:ℝ))+(∑ p∈t,1/(p.totient:ℝ))^2:=by
  unfold Zm7
  apply add_le_add le_rfl
  calc
    _≤∑ p∈t,∑ q∈t,(1/(p.totient:ℝ))*(1/(q.totient:ℝ)):=
      Finset.sum_le_sum fun p _=> Finset.sum_le_sum fun q _=> Zs0 p q
    _=_:=by simp_rw [← Finset.mul_sum,← Finset.sum_mul]; ring
lemma Zxk (s t:Finset ℕ) (ht:∀ p∈t,p.Prime):
    Zm7 t (fun q=> ((q.primeFactors.card:ℝ)/(s.card:ℝ))/q.totient) ≤
      (2/(s.card:ℝ)) *
        ((∑ p∈t,1/(p.totient:ℝ))+(∑ p∈t,1/(p.totient:ℝ))^2):=by
  have hpoint {q:ℕ} (hq:q.primeFactors.card≤2):
      ((q.primeFactors.card:ℝ)/(s.card:ℝ))/q.totient ≤
        (2/(s.card:ℝ))*(1/(q.totient:ℝ)):=by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hmono:Zm7 t
      (fun q=> ((q.primeFactors.card:ℝ)/(s.card:ℝ))/q.totient) ≤
        Zm7 t (fun q=> (2/(s.card:ℝ))*(1/(q.totient:ℝ))):=by
    apply Zmb
    · intro p hp
      exact hpoint (by simp [(ht p hp).primeFactors])
    · intro p hp q hq
      exact hpoint (Zpn (ht p hp) (ht q hq))
  rw [Zmd] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (Zme t)
    (by positivity))
def Zxm (s:Fin 10→ Finset ℕ) (q:ℕ):ℝ:=
  ((∑ i,(q.primeFactors.card:ℝ)/((s i).card:ℝ)) +
    ∑ i,Znk (s i) 10 q)/(q.totient:ℝ)
lemma Zxo (s:Fin 10→ Finset ℕ) (q:ℕ):
    0≤ Zxm s q:=by
  unfold Zxm Znk
  positivity
theorem Zxq (s:Fin 10→ Finset ℕ)
    {q:ℕ} [NeZero q] {a:ZMod q} (ha:IsUnit a)
    (hs:∀ i p,p∈s i→ p.Prime) (hne:∀ i,(s i).Nonempty):
    ‖(Zym s q a:ℂ)-1/(q.totient:ℂ)‖ ≤
      Zxm s q:=by
  have h := Zxs s ha hs hne
  rw [Finset.sum_comm] at h
  exact h
lemma Zxn (s:Fin 10→ Finset ℕ) (q:ℕ):
    Zxm s q =
      ∑ i,(((q.primeFactors.card:ℝ)/((s i).card:ℝ))/q.totient +
        Znk (s i) 10 q/q.totient):=by
  simp only [Zxm,add_div,Finset.sum_div,Finset.sum_add_distrib]
theorem Zxp (s:Fin 10→ Finset ℕ) (t:Finset ℕ)
    (P:Fin 10→ℕ) (Y:ℕ)
    (hs:∀ i p,p∈s i→ p.Prime) (hP:∀ i p,p∈s i→ p≤ P i)
    (hne:∀ i,(s i).Nonempty) (ht:∀ p∈t,p.Prime) (hY:∀ p∈t,p≤ Y)
    {W:ℝ} (hW0:0≤ W) (hW:∀ p∈t,1/(p.totient:ℝ)≤ W):
    Zm7 t (Zxm s) ≤
      ∑ i,((2/((s i).card:ℝ)) *
        ((∑ p∈t,1/(p.totient:ℝ))+(∑ p∈t,1/(p.totient:ℝ))^2) +
        512*((W*(1+2*∑ p∈t,1/(p.totient:ℝ))+2*W^2) *
          ((((P i:ℝ)^5+(Y:ℝ)^4)*120)/((s i).card:ℝ)^5) +
          ((t.card:ℝ)+(t.card:ℝ)^2)*(2/((s i).card:ℝ))^10)):=by
  change Zm7 t (fun q=> Zxm s q)≤_
  simp only [Zxn,Zma,Zm8]
  apply Finset.sum_le_sum
  intro i _hi
  exact add_le_add (Zxk (s i) t ht)
    (Zxj (s i) t (P i) Y
      (hs i) (hP i) (hne i) ht hY hW0 hW)
end
end E38
end
section
open scoped BigOperators Topology Asymptotics
open Filter Asymptotics
namespace E38
def bandP (N:ℕ):Finset ℕ:=(Finset.Ioc N (2*N)).filter Nat.Prime
lemma Ze0 (N:ℕ):
    bandP N=(2*N).primesLE \ N.primesLE:=by
  ext p
  simp only [bandP,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_sdiff,
    Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    exact ⟨⟨hhi,hp⟩,fun h=> (not_le_of_gt hlo) h.1⟩
  · rintro ⟨⟨hhi,hp⟩,hnot⟩
    have hlo:¬ p≤ N:=fun h=> hnot ⟨h,hp⟩
    exact ⟨⟨Nat.lt_of_not_ge hlo,hhi⟩,hp⟩
lemma Zdy (N:ℕ):
    (bandP N).card+Nat.primeCounting N=Nat.primeCounting (2*N):=by
  rw [Ze0,← Nat.primesLE_card_eq_primeCounting N,
    ← Nat.primesLE_card_eq_primeCounting (2*N)]
  apply Finset.card_sdiff_add_card_eq_card
  exact Nat.primesLE_mono (by omega)
open ElementaryChebyshev Chebyshev Real in
theorem Zf6:∀ᶠ N:ℕ in atTop,
    (9/10:ℝ)*((N:ℝ)/Real.log N)≤ Nat.primeCounting N ∧
      (Nat.primeCounting N:ℝ)≤(57/50:ℝ)*((N:ℝ)/Real.log N):=by
  have hl:=Real.isLittleO_log_id_atTop.bound (by norm_num:(0:ℝ)<1/10000)
  have hi:=integral_theta_div_log_sq_isLittleO.bound (by norm_num:(0:ℝ)<1/200)
  suffices H:∀ᶠ x:ℝ in atTop,(9/10:ℝ)*(x/log x)≤ Nat.primeCounting ⌊x⌋₊ ∧
      (Nat.primeCounting ⌊x⌋₊:ℝ)≤57/50*(x/log x) by
    simpa using (tendsto_natCast_atTop_atTop.eventually H:∀ᶠ n:ℕ in atTop,_)
  filter_upwards [hl,hi,eventually_ge_atTop 1080] with x h j hx
  have hp:0<x:=by linarith
  have hL:0<log x:=log_pos (by linarith)
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos hL,abs_of_pos hp] at h
  have ha:=mul_le_mul_of_nonneg_right Zai.1 hp.le
  have hb:=mul_le_mul_of_nonneg_right Zai.2 hp.le
  constructor
  · rw [←mul_div_assoc,div_le_iff₀ hL]
    linarith [psi_le_primeCounting_mul_log' x,Zrw x (by linarith)]
  have H:theta x≤(113/100:ℝ)*x:=by
    have h1:=Zru x (by linarith)
    have h2:=Zru (x/6) (by linarith)
    have h3:=Zru (x/6/6) (by linarith)
    have h4:=psi_le_const_mul_self (show 0≤ x/6/6/6 by positivity)
    rw [log_four_eq] at h4
    have h5:=mul_le_mul_of_nonneg_right log_two_lt_d9.le hp.le
    linarith [theta_le_psi x,log_le_log (show 0<x/6 by positivity) (show x/6≤ x by linarith),
      log_le_log (show 0<x/6/6 by positivity) (show x/6/6≤ x by linarith)]
  have j':=(le_norm_self _).trans j
  rw [Real.norm_eq_abs,abs_of_pos (div_pos hp hL)] at j'
  rw [primeCounting_eq_theta_div_log_add_integral (by linarith:2≤ x)]
  have hh:=div_le_div_of_nonneg_right H hL.le
  rw [mul_div_assoc] at hh
  linarith [div_pos hp hL]
lemma Zki {N:ℕ} (hN:8≤ N):
    Real.log ((2*N:ℕ):ℝ)≤(4/3:ℝ)*Real.log N:=by
  have hnpos:0 < (N:ℝ):=by exact_mod_cast (by omega:0 < N)
  have hlog:Real.log 8≤ Real.log (N:ℝ):=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hfour:Real.log 8=3*Real.log 2:=by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hnpos.ne']
  linarith
theorem Zeu:∀ᶠ N:ℕ in atTop,
    ((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ) ∧
      ((bandP N).card:ℝ)≤3*((N:ℝ)/Real.log N):=by
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp Zf6
  filter_upwards [eventually_ge_atTop (max N₀ 8)] with N hN
  have hN0:N₀≤ N:=(le_max_left _ _).trans hN
  have hN4:8≤ N:=(le_max_right _ _).trans hN
  have hn:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hlog:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  have hlog2:0 < Real.log ((2*N:ℕ):ℝ):=
    Real.log_pos (by exact_mod_cast (by omega:1 < 2*N))
  have hband:=Zdy N
  have hbandR:((bandP N).card:ℝ)+(Nat.primeCounting N:ℝ) =
      (Nat.primeCounting (2*N):ℝ):=by exact_mod_cast hband
  obtain ⟨hlo,hhi⟩:=hN₀ N hN0
  obtain ⟨hlo2,hhi2⟩:=hN₀ (2*N) (by omega)
  have hlogratio:=Zki hN4
  have hlogmono:Real.log (N:ℝ)≤ Real.log ((2*N:ℕ):ℝ):=
    Real.log_le_log hn (by exact_mod_cast (by omega:N≤2*N))
  have hscale:(5/4:ℝ)*((N:ℝ)/Real.log N) ≤
      (9/10:ℝ)*(((2*N:ℕ):ℝ)/Real.log ((2*N:ℕ):ℝ)):=by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [← mul_div_assoc,← mul_div_assoc]
    apply (div_le_div_iff₀ hlog (by simpa using hlog2)).mpr
    have hm:=mul_le_mul_of_nonneg_left hlogratio hn.le
    push_cast at hm
    nlinarith
  have hscale2:(((2*N:ℕ):ℝ)/Real.log ((2*N:ℕ):ℝ)) ≤
      2*((N:ℝ)/Real.log N):=by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlog2 hlog).mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (by simpa using hlogmono) (by positivity)
  have hnonneg:0≤(N:ℝ)/Real.log N:=div_nonneg hn.le hlog.le
  constructor <;> nlinarith
end E38
end
section
open scoped BigOperators Topology
namespace E38
noncomputable section
def sumInvP (N:ℕ):ℝ:=∑ p∈N.primesLE,1/(p:ℝ)
open BG Real in
theorem sumInvP_bound:∃ C:ℝ,0≤ C∧∀ N:ℕ,2≤ N →
    |sumInvP N-Real.log (Real.log N)|≤ C:=by
  obtain ⟨C,hC⟩:=Zgk
  have hc:=(abs_nonneg _).trans (hC 2)
  let L (n:ℕ):=log (n:ℝ)
  let E (n:ℕ):=Zpq n-L n
  let F (n:ℕ):=sumInvP n-log (L n)-E n/L n
  let K:=|F 2|+(C+1)/L 2
  have ht:0<L 2:=log_pos (by norm_num)
  have H:∀ n≥2,|F n|+(C+1)/L n≤ K:=by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base=> exact le_rfl
    | succ n hn ih =>
      have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have ha:0<L n:=log_pos (by exact_mod_cast (show 1<n by omega))
      have hb:L n≤ L (n+1):=log_le_log hp (by exact_mod_cast n.le_succ)
      have hd:=ha.trans_le hb
      have d:L (n+1)-L n≤1:=by
        have h:=log_le_sub_one_of_pos (show 0<((n+1:ℕ):ℝ)/n by positivity)
        rw [log_div (by positivity) hp.ne'] at h
        have h2:((n+1:ℕ):ℝ)/n≤2:=(div_le_iff₀ hp).mpr (by exact_mod_cast (show n+1≤2*n by omega))
        exact h.trans (by linarith)
      have g:(sumInvP (n+1)-sumInvP n)*L (n+1) =
          Zpq (n+1)-Zpq n:=by
        simp only [sumInvP,Zpq,Nat.primesLE_succ,L]
        split
        · rw [Finset.sum_insert (Nat.notMem_primesLE n),Finset.sum_insert (Nat.notMem_primesLE n)]
          ring
        · ring
      have u:=log_le_sub_one_of_pos (div_pos hd ha)
      have v:=log_le_sub_one_of_pos (div_pos ha hd)
      rw [log_div hd.ne' ha.ne'] at u
      rw [log_div ha.ne' hd.ne'] at v
      have z:=one_div_le_one_div_of_le ha hb
      have e:=abs_le.mp (hC n)
      have r:=mul_le_mul_of_nonneg_right e.1 (sub_nonneg.mpr z)
      have s:=mul_le_mul_of_nonneg_right e.2 (sub_nonneg.mpr z)
      have t:=mul_le_mul_of_nonneg_right d (sub_nonneg.mpr z)
      change -C≤ Zpq n-L n∧Zpq n-L n≤ C at e
      have w:=(eq_div_iff hd.ne').mpr g
      have hbound:|F (n+1)-F n|≤(C+1)/L n-(C+1)/L (n+1):=by
        unfold F E
        apply abs_le.mpr
        rw [show log (n:ℝ)=L n from rfl] at r s
        have h1:L n/L n=1:=div_self ha.ne'
        have h2:L (n+1)/L (n+1)=1:=div_self hd.ne'
        simp only [div_eq_mul_inv] at *
        constructor <;> linarith only [w,u,v,r,s,t,z,h1,h2]
      linarith [abs_sub_abs_le_abs_sub (F (n+1)) (F n)]
  have hk:0≤ K:=add_nonneg (abs_nonneg _) (div_nonneg (by linarith) ht.le)
  refine ⟨K,hk,fun n hn=> ?_⟩
  have ha:0<L n:=log_pos (by exact_mod_cast (show 1<n by omega))
  have he:|E n/L n|≤(C+1)/L n:=by
    rw [abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right ((hC n).trans (by linarith)) ha.le
  change |sumInvP n-log (L n)|≤ K
  rw [show sumInvP n-log (L n)=F n+E n/L n by unfold F; ring]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl he).trans (H n hn))
lemma Zp4 (L H:ℕ):
    (Finset.Ioc L H).filter Nat.Prime=H.primesLE \ L.primesLE:=by
  ext p
  simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpL,hpH⟩,hp⟩
    exact ⟨⟨hpH,hp⟩,fun h=> (not_le_of_gt hpL) h.1⟩
  · rintro ⟨⟨hpH,hp⟩,hnot⟩
    have hlo:¬ p≤ L:=fun h=> hnot ⟨h,hp⟩
    exact ⟨⟨Nat.lt_of_not_ge hlo,hpH⟩,hp⟩
lemma Zp5 {L H:ℕ} (hLH:L≤ H):
    (∑ p∈(Finset.Ioc L H).filter Nat.Prime,1/(p:ℝ)) =
      sumInvP H-sumInvP L:=by
  rw [Zp4]
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff (Nat.primesLE_mono hLH))
lemma Zqj {p:ℕ} (hp:p.Prime):
    1/(p.totient:ℝ)≤2/(p:ℝ):=by
  have hpR:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
  have hpφ:0 < (p.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hp.pos
  apply (div_le_div_iff₀ hpφ (by positivity)).mpr
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  linarith
lemma Zwz (t:Finset ℕ) {L H:ℕ} (hLH:L≤ H)
    (ht:∀ p∈t,p.Prime) (hL:∀ p∈t,L < p) (hH:∀ p∈t,p≤ H):
    (∑ p∈t,1/(p.totient:ℝ))≤2*(sumInvP H-sumInvP L):=by
  have hsub:t⊆(Finset.Ioc L H).filter Nat.Prime:=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hL p hp,hH p hp⟩,ht p hp⟩
  calc
    _≤∑ p∈t,2/(p:ℝ):=Finset.sum_le_sum fun p hp=> Zqj (ht p hp)
    _≤∑ p∈(Finset.Ioc L H).filter Nat.Prime,2/(p:ℝ):=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> by positivity)
    _=_:=by
      simp only [div_eq_mul_inv]
      rw [← Finset.mul_sum]
      congr 1
      simpa only [one_div] using Zp5 hLH
theorem Zga:∃ C:ℝ,0≤ C ∧
    ∀ (L H:ℕ) (D:ℝ) (t:Finset ℕ),2≤ L→ L≤ H→1≤ D →
      Real.log (H:ℝ)≤ D*Real.log L →
      (∀ p∈t,p.Prime)→(∀ p∈t,L < p)→(∀ p∈t,p≤ H) →
      (∑ p∈t,1/(p.totient:ℝ))≤2*Real.log D+C:=by
  obtain ⟨C,hC0,hC⟩:=sumInvP_bound
  refine ⟨4*C,by positivity,fun L H D t hL hLH hD hlog ht htL htH=> ?_⟩
  have hlogL:0 < Real.log (L:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < L))
  have hlogH:0 < Real.log (H:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < H))
  have hDpos:0 < D:=by linarith
  have hlogs:=Real.log_le_log hlogH hlog
  rw [Real.log_mul hDpos.ne' hlogL.ne'] at hlogs
  have hlow:=(abs_le.mp (hC L hL)).1
  have hhigh:=(abs_le.mp (hC H (by omega))).2
  have hsum:=Zwz t hLH ht htL htH
  linarith
lemma Zq8 {L p:ℕ} (hL:0 < L) (hp:p.Prime) (hLp:L < p):
    1/(p.totient:ℝ)≤1/(L:ℝ):=by
  apply one_div_le_one_div_of_le (by exact_mod_cast hL)
  rw [Nat.totient_prime hp]
  exact_mod_cast (by omega:L≤ p-1)
end
end E38
end
section
open scoped BigOperators Function
namespace E38
def Zxl {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)):
    Finset (ZMod q):=Finset.univ \ vanishing
lemma Zbh {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)):
    (Zxl vanishing).card=q-vanishing.card:=by
  classical
  rw [Zxl,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
noncomputable def Zse {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)) (x:ZMod q):ℂ:=
  (vanishing.card:ℂ)-(q:ℂ)*if x∈vanishing then 1 else 0
@[simp] lemma Zsi {q:ℕ} [NeZero q]
    {vanishing:Finset (ZMod q)} {x:ZMod q} (hx:x∈vanishing):
    Zse vanishing x=(vanishing.card:ℂ)-q:=by
  simp [Zse,hx]
@[simp] lemma Zsj {q:ℕ} [NeZero q]
    {vanishing:Finset (ZMod q)} {x:ZMod q} (hx:x ∉ vanishing):
    Zse vanishing x=(vanishing.card:ℂ):=by
  simp [Zse,hx]
lemma Zx7 {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)):
    ∑ x:ZMod q,Zse vanishing x=0:=by
  classical
  simp only [Zse,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul]
  have hindicator:
      (∑ x:ZMod q,if x∈vanishing then (1:ℂ) else 0) =
        (vanishing.card:ℂ):=by simp
  rw [← Finset.mul_sum,hindicator]
  simp only [Finset.card_univ,ZMod.card]
  ring
noncomputable def Zsf {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)) (a:ZMod q):ℂ:=
  (q:ℂ)⁻¹*ZMod.dft (Zse vanishing) a
@[simp] lemma Zsg {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)):
    Zsf vanishing 0=0:=by
  rw [Zsf,ZMod.dft_apply_zero,Zx7]
  simp
lemma Zsh
    {q:ℕ} [NeZero q] (vanishing:Finset (ZMod q)) (x:ZMod q):
    Zse vanishing x =
      ∑ a:ZMod q,Zsf vanishing a *
        ZMod.stdAddChar (a*x):=by
  have h:=congrFun
    (ZMod.dft.symm_apply_apply (Zse vanishing)) x
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [Zsf,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  ring
lemma Zo0 {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)) (x:ZMod q):
    ‖Zse vanishing x‖^2 =
      if x∈vanishing then
        ((q-vanishing.card:ℕ):ℝ)^2
      else (vanishing.card:ℝ)^2:=by
  classical
  have hcard:vanishing.card≤ q:=by
    simpa using Finset.card_le_univ vanishing
  by_cases hx:x∈vanishing
  · simp only [hx,if_pos,Zsi]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Nat.cast_sub hcard]
    norm_num
    ring
  · simp only [hx]
    rw [Zsj hx]
    norm_num
lemma Zwk {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)):
    (∑ x:ZMod q,‖Zse vanishing x‖^2) =
      (q:ℝ)*vanishing.card*(q-vanishing.card:ℕ):=by
  classical
  have hcard:vanishing.card≤ q:=by
    simpa using Finset.card_le_univ vanishing
  have hnotcard:
      ((Finset.univ:Finset (ZMod q)).filter
        (fun x=> x ∉ vanishing)).card=q-vanishing.card:=by
    rw [← Zbh vanishing]
    congr 1
    ext x
    simp [Zxl]
  simp_rw [Zo0]
  rw [Finset.sum_ite]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  rw [hnotcard]
  push_cast [Nat.cast_sub hcard]
  ring
lemma Zwl {q:ℕ} [NeZero q]
    (vanishing:Finset (ZMod q)):
    (∑ a:ZMod q,‖Zsf vanishing a‖^2) =
      (vanishing.card:ℝ)*(q-vanishing.card:ℕ):=by
  have hq0:(q:ℝ) ≠ 0:=by
    exact_mod_cast (NeZero.ne q)
  calc
    (∑ a:ZMod q,‖Zsf vanishing a‖^2) =
        ((q:ℝ)⁻¹)^2 *
          ∑ a:ZMod q,‖ZMod.dft (Zse vanishing) a‖^2:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _ha
      simp only [Zsf,norm_mul,norm_inv,
        Complex.norm_natCast,mul_pow]
    _=((q:ℝ)⁻¹)^2 *
        ((q:ℝ)*∑ x:ZMod q,‖Zse vanishing x‖^2):=by
      rw [BG.Zwd]
    _=(vanishing.card:ℝ)*(q-vanishing.card:ℕ):=by
      rw [Zwk]
      field_simp
abbrev Zsn {I:Type*} (modulus:I→ℕ):=
  ∀ i,ZMod (modulus i)
noncomputable def Zrh
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (x:Zsn modulus):ℂ:=
  ∏ i,Zse (vanishing i) (x i)
noncomputable def Zri
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (a:Zsn modulus):ℂ:=
  ∏ i,Zsf (vanishing i) (a i)
noncomputable def Zr7
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (a x:Zsn modulus):ℂ:=
  ∏ i,ZMod.stdAddChar (a i*x i)
lemma Zrk
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (x:Zsn modulus):
    Zrh vanishing x =
      ∑ a:Zsn modulus,
        Zri vanishing a *
          Zr7 a x:=by
  classical
  calc
    Zrh vanishing x =
        ∏ i,∑ a:ZMod (modulus i),
          Zsf (vanishing i) a *
            ZMod.stdAddChar (a*x i):=by
      unfold Zrh
      apply Finset.prod_congr rfl
      intro i _hi
      exact Zsh (vanishing i) (x i)
    _=∑ a:Zsn modulus,
        ∏ i,Zsf (vanishing i) (a i) *
          ZMod.stdAddChar (a i*x i):=by
      rw [Finset.prod_univ_sum]
      simp
    _=∑ a:Zsn modulus,
        Zri vanishing a *
          Zr7 a x:=by
      apply Finset.sum_congr rfl
      intro a _ha
      simp only [Zri,Zr7,
        Finset.prod_mul_distrib]
lemma Zrj
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (a:Zsn modulus) (hzero:∃ i,a i=0):
    Zri vanishing a=0:=by
  classical
  obtain ⟨i,hi⟩:=hzero
  unfold Zri
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]
lemma Zwi
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i))):
    (∑ a:Zsn modulus,
        ‖Zri vanishing a‖^2) =
      ∏ i,((vanishing i).card:ℝ) *
        ((modulus i-(vanishing i).card:ℕ):ℝ):=by
  classical
  calc
    (∑ a:Zsn modulus,
        ‖Zri vanishing a‖^2) =
        ∑ a:Zsn modulus,
          ∏ i,‖Zsf (vanishing i) (a i)‖^2:=by
      apply Finset.sum_congr rfl
      intro a _ha
      simp only [Zri,norm_prod,
        Finset.prod_pow]
    _=∏ i,∑ a:ZMod (modulus i),
        ‖Zsf (vanishing i) a‖^2:=by
      rw [Finset.prod_univ_sum]
      simp
    _=∏ i,((vanishing i).card:ℝ) *
        ((modulus i-(vanishing i).card:ℕ):ℝ):=by
      apply Finset.prod_congr rfl
      intro i _hi
      exact Zwl (vanishing i)
noncomputable def Zau
    {I:Type*} [Fintype I] [DecidableEq I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]:
    Finset (Zsn modulus):=by
  classical
  exact Finset.univ.filter fun a=> ∀ i,a i ≠ 0
noncomputable def Zrb
    {I:Type*} [Fintype I] [DecidableEq I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (f:Zsn modulus→ℂ) (a:Zsn modulus):ℂ:=
  ∑ x,f x*Zr7 a x
lemma Zrl
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (x:Zsn modulus) (hx:∀ i,x i ∉ vanishing i):
    Zrh vanishing x =
      ∏ i,((vanishing i).card:ℂ):=by
  classical
  unfold Zrh
  apply Finset.prod_congr rfl
  intro i _hi
  exact Zsj (hx i)
lemma Zrn
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (f:Zsn modulus→ℂ)
    (hvanish:∀ x,(∃ i,x i∈vanishing i)→ f x=0):
    (∏ i,((vanishing i).card:ℂ))*∑ x,f x =
      ∑ x,f x*Zrh vanishing x:=by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases havoid:∀ i,x i ∉ vanishing i
  · rw [Zrl vanishing x havoid]
    ring
  · push Not at havoid
    have hfx:f x=0:=hvanish x havoid
    simp [hfx]
lemma Zrm
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (f:Zsn modulus→ℂ):
    (∑ x,f x*Zrh vanishing x) =
      ∑ a,Zri vanishing a *
        Zrb f a:=by
  classical
  simp_rw [Zrk vanishing]
  unfold Zrb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro x _hx
  ring
lemma Zra
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (f:Zsn modulus→ℂ):
    (∑ a,Zri vanishing a *
        Zrb f a) =
      ∑ a∈Zau,
        Zri vanishing a *
          Zrb f a:=by
  classical
  symm
  unfold Zau
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ha hnot
  have hnotAll:¬ ∀ i,a i ≠ 0:=by
    intro hall
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall⟩)
  push Not at hnotAll
  rw [Zrj
    vanishing a hnotAll]
  simp
theorem Zro
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (f:Zsn modulus→ℂ)
    (hvanish:∀ x,(∃ i,x i∈vanishing i)→ f x=0):
    (∏ i,((vanishing i).card:ℂ))*∑ x,f x =
      ∑ a∈Zau,
        Zri vanishing a *
          Zrb f a:=by
  rw [Zrn vanishing f hvanish,
    Zrm,
    Zra]
private lemma Zo2
    {ι:Type*} (s:Finset ι) (a b:ι→ℂ):
    ‖∑ i∈s,a i*b i‖^2 ≤
      (∑ i∈s,‖a i‖^2)*∑ i∈s,‖b i‖^2:=by
  have hnorm:
      ‖∑ i∈s,a i*b i‖≤∑ i∈s,‖a i‖*‖b i‖:=by
    calc
      _≤∑ i∈s,‖a i*b i‖:=norm_sum_le _ _
      _=∑ i∈s,‖a i‖*‖b i‖:=by
        simp_rw [Complex.norm_mul]
  calc
    ‖∑ i∈s,a i*b i‖^2 ≤
        (∑ i∈s,‖a i‖*‖b i‖)^2:=by
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i)))).mpr hnorm
    _≤(∑ i∈s,‖a i‖^2)*∑ i∈s,‖b i‖^2:=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i=> ‖a i‖) (fun i=> ‖b i‖)
theorem Zn6
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (f:Zsn modulus→ℂ)
    (hvanish:∀ x,(∃ i,x i∈vanishing i)→ f x=0):
    (∏ i,((vanishing i).card:ℝ))^2*‖∑ x,f x‖^2 ≤
      (∏ i,((vanishing i).card:ℝ) *
          ((modulus i-(vanishing i).card:ℕ):ℝ)) *
        ∑ a∈Zau,
          ‖Zrb f a‖^2:=by
  classical
  have hcertificate:=
    Zro vanishing f hvanish
  have hcauchy:=Zo2
    (Zau (modulus:=modulus))
    (Zri vanishing)
    (Zrb f)
  rw [← hcertificate] at hcauchy
  have hleft:
      ‖(∏ i,((vanishing i).card:ℂ))*∑ x,f x‖^2 =
        (∏ i,((vanishing i).card:ℝ))^2 *
          ‖∑ x,f x‖^2:=by
    rw [norm_mul,mul_pow]
    congr 1
    rw [norm_prod]
    simp only [Complex.norm_natCast]
  have hcoeff:
      (∑ a∈Zau,
          ‖Zri vanishing a‖^2) ≤
        ∏ i,((vanishing i).card:ℝ) *
          ((modulus i-(vanishing i).card:ℕ):ℝ):=by
    calc
      (∑ a∈Zau,
          ‖Zri vanishing a‖^2) ≤
          ∑ a,‖Zri vanishing a‖^2:=by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
        intro a _ha _hnot
        positivity
      _=∏ i,((vanishing i).card:ℝ) *
          ((modulus i-(vanishing i).card:ℕ):ℝ):=
        Zwi vanishing
  rw [hleft] at hcauchy
  exact hcauchy.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
theorem Zn5
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (f:Zsn modulus→ℂ)
    (hvanish:∀ x,(∃ i,x i∈vanishing i)→ f x=0)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    (∏ i,((vanishing i).card:ℝ) /
        ((modulus i-(vanishing i).card:ℕ):ℝ)) *
        ‖∑ x,f x‖^2 ≤
      ∑ a∈Zau,
        ‖Zrb f a‖^2:=by
  classical
  let W:ℝ:=∏ i,((vanishing i).card:ℝ)
  let D:ℝ:=∏ i,
    ((modulus i-(vanishing i).card:ℕ):ℝ)
  let E:ℝ:=∑ a∈Zau,
    ‖Zrb f a‖^2
  let F:ℝ:=‖∑ x,f x‖^2
  have hWpos:0 < W:=by
    unfold W
    apply Finset.prod_pos
    intro i _hi
    exact_mod_cast (Finset.card_pos.mpr (hnonempty i))
  have hDpos:0 < D:=by
    unfold D
    apply Finset.prod_pos
    intro i _hi
    exact_mod_cast Nat.sub_pos_of_lt (hproper i)
  have hcross:=
    Zn6 vanishing f hvanish
  have hcoefficient:
      (∏ i,((vanishing i).card:ℝ) *
          ((modulus i-(vanishing i).card:ℕ):ℝ))=W*D:=by
    unfold W D
    exact Finset.prod_mul_distrib
  have hcancel:W*F≤ D*E:=by
    apply le_of_mul_le_mul_left (a:=W) _ hWpos
    calc
      W*(W*F)=W^2*F:=by ring
      _≤(W*D)*E:=by
        simpa only [W,D,E,F,hcoefficient] using hcross
      _=W*(D*E):=by ring
  have hratio:W/D*F≤ E:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ hDpos]
    simpa [mul_comm] using hcancel
  have hprodRatio:
      (∏ i,((vanishing i).card:ℝ) /
          ((modulus i-(vanishing i).card:ℕ):ℝ))=W/D:=by
    unfold W D
    rw [Finset.prod_div_distrib]
  simpa only [hprodRatio,E,F] using hratio
def Zsl
    {I:Type*} (modulus:I→ℕ) (n:ℕ):
    Zsn modulus:=fun i=> (n:ZMod (modulus i))
noncomputable def Zc4
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (support:Finset ℕ) (g:ℕ→ℂ)
    (r:Zsn modulus):ℂ:=by
  classical
  exact ∑ n∈support,if Zsl modulus n=r then g n else 0
lemma Zvz
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (support:Finset ℕ) (g:ℕ→ℂ):
    (∑ r:Zsn modulus,
        Zc4 support g r)=∑ n∈support,g n:=by
  classical
  unfold Zc4
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  simp
lemma Zc5
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (support:Finset ℕ) (g:ℕ→ℂ)
    (hg:∀ n∈support,(∃ i,(n:ZMod (modulus i))∈vanishing i) →
      g n=0)
    (r:Zsn modulus)
    (hr:∃ i,r i∈vanishing i):
    Zc4 support g r=0:=by
  classical
  unfold Zc4
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hnr:Zsl modulus n=r
  · obtain ⟨i,hi⟩:=hr
    have hcoord:(n:ZMod (modulus i))=r i:=by
      simpa [Zsl] using congrFun hnr i
    have hremoved:∃ i,(n:ZMod (modulus i))∈vanishing i:=by
      refine ⟨i,?_⟩
      rwa [hcoord]
    have hgn:g n=0:=hg n hn hremoved
    simp [hnr,hgn]
  · simp [hnr]
lemma Zrc
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (support:Finset ℕ) (g:ℕ→ℂ)
    (a:Zsn modulus):
    Zrb (Zc4 support g) a =
      ∑ n∈support,g n *
        Zr7 a (Zsl modulus n):=by
  classical
  unfold Zrb Zc4
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  simp only [ite_mul,zero_mul]
  simp
theorem Zn3
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (support:Finset ℕ) (g:ℕ→ℂ)
    (hg:∀ n∈support,(∃ i,(n:ZMod (modulus i))∈vanishing i) →
      g n=0)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    (∏ i,((vanishing i).card:ℝ) /
        ((modulus i-(vanishing i).card:ℕ):ℝ)) *
        ‖∑ n∈support,g n‖^2 ≤
      ∑ a∈Zau,
        ‖∑ n∈support,g n *
          Zr7 a (Zsl modulus n)‖^2:=by
  have h:=Zn5 vanishing
    (Zc4 support g)
    (Zc5
      vanishing support g hg) hnonempty hproper
  simpa only [Zvz,
    Zrc] using h
noncomputable def Zrd
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (a:Zsn modulus):UnitAddCircle:=
  ∑ i,ZMod.toAddCircle (a i)
lemma Zr9
    {I:Type*} [Fintype I] {modulus:I→ℕ}
    [∀ i,NeZero (modulus i)]
    (a:Zsn modulus) (n:ℕ):
    Zr7 a (Zsl modulus n) =
      BG.Zyt
        (n • Zrd a):=by
  classical
  calc
    Zr7 a (Zsl modulus n) =
        ∏ i,ZMod.stdAddChar (n • a i):=by
      unfold Zr7 Zsl
      apply Finset.prod_congr rfl
      intro i _hi
      congr 1
      simp [nsmul_eq_mul,mul_comm]
    _=∏ i,ZMod.stdAddChar (a i)^n:=by
      apply Finset.prod_congr rfl
      intro i _hi
      exact AddChar.map_nsmul_eq_pow _ _ _
    _=(∏ i,ZMod.stdAddChar (a i))^n:=by
      rw [Finset.prod_pow]
    _=BG.Zyt
        (Zrd a)^n:=by
      congr 1
      unfold Zrd
      symm
      let ψ:=BG.Zyt
      have hmapSum (s:Finset I):
          ψ (∑ i∈s,ZMod.toAddCircle (a i)) =
            ∏ i∈s,ψ (ZMod.toAddCircle (a i)):=by
        induction s using Finset.induction_on with
        | empty=> simp [ψ]
        | @insert i s hi ih =>
            simp only [Finset.sum_insert hi,Finset.prod_insert hi,
              AddChar.map_add_eq_mul,ih]
      calc
        ψ (∑ i,ZMod.toAddCircle (a i)) =
            ∏ i,ψ (ZMod.toAddCircle (a i)):=hmapSum Finset.univ
        _=∏ i,ZMod.stdAddChar (a i):=by rfl
    _=BG.Zyt
        (n • Zrd a):=by
      symm
      exact AddChar.map_nsmul_eq_pow _ _ _
open scoped Function in
noncomputable def Zd4
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) (hcoprime:Pairwise (Nat.Coprime on modulus))
    (i:I):ℕ:=
  ((ZMod.prodEquivPi modulus hcoprime).symm
    (Pi.single i (1:ZMod (modulus i)))).val
open scoped Function in
lemma Zsm
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus)) (i j:I):
    Zsl modulus (Zd4 modulus hcoprime i) j =
      (Pi.single i (1:ZMod (modulus i)):Zsn modulus) j:=by
  classical
  let:NeZero (∏ i,modulus i):=⟨by
    exact Finset.prod_ne_zero_iff.mpr fun i _=> NeZero.ne (modulus i)⟩
  let e:=ZMod.prodEquivPi modulus hcoprime
  let b:ZMod (∏ i,modulus i):=
    e.symm (Pi.single i (1:ZMod (modulus i)))
  have hcoordinate:=congrFun
    (e.apply_symm_apply (Pi.single i (1:ZMod (modulus i)))) j
  have hbval:((b.val:ℕ):ZMod (∏ i,modulus i))=b:=
    ZMod.natCast_zmod_val b
  change ((b.val:ℕ):ZMod (modulus j))=_
  calc
    ((b.val:ℕ):ZMod (modulus j)) =
        ZMod.castHom (Finset.dvd_prod_of_mem modulus (Finset.mem_univ j)) _
          ((b.val:ℕ):ZMod (∏ i,modulus i)):=by simp
    _=ZMod.castHom (Finset.dvd_prod_of_mem modulus (Finset.mem_univ j)) _ b:=by
      rw [hbval]
    _=(Pi.single i (1:ZMod (modulus i)):Zsn modulus) j:=by
      simpa only [e,b,ZMod.prodEquivPi_apply] using hcoordinate
open scoped Function in
lemma Zr8
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (a:Zsn modulus) (i:I):
    Zr7 a
        (Zsl modulus (Zd4 modulus hcoprime i)) =
      ZMod.stdAddChar (a i):=by
  classical
  unfold Zr7
  rw [Finset.prod_eq_single i]
  · rw [Zsm modulus hcoprime i i,
      Pi.single_eq_same]
    simp
  · intro j _hj hji
    rw [Zsm modulus hcoprime i j,
      Pi.single_eq_of_ne hji]
    simp
  · simp
open scoped Function in
theorem Zrg
    {I:Type*} [Fintype I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus)):
    Function.Injective
      (Zrd:Zsn modulus→ UnitAddCircle):=by
  classical
  intro a b hab
  funext i
  let n:=Zd4 modulus hcoprime i
  have hcharacter:=congrArg
    (fun z:UnitAddCircle =>
      BG.Zyt (n • z)) hab
  rw [← Zr9 a n,
    ← Zr9 b n,
    Zr8 modulus hcoprime a i,
    Zr8 modulus hcoprime b i] at hcharacter
  exact ZMod.injective_stdAddChar hcharacter
open scoped Function in
abbrev Zhn (I:Type*) [Fintype I] (k:ℕ):=
  {s:Finset I // s.card=k}
abbrev Ziq
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] (k:ℕ):=
  Σ T:Zhn I k,
    {a:Zsn (fun i:{i // i∈T.1}=> modulus i.1) //
      a∈Zau}
noncomputable def Zh6
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {k:ℕ}
    (u:Ziq modulus k):Zsn modulus:=
  fun i=> if hi:i∈u.1.1 then u.2.1 ⟨i,hi⟩ else 0
noncomputable def Zir
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {k:ℕ}
    (u:Ziq modulus k):UnitAddCircle:=
  Zrd (Zh6 modulus u)
lemma Zre
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {k:ℕ}
    (u:Ziq modulus k):
    Zir modulus u =
      Zrd u.2.1:=by
  classical
  unfold Zir Zrd
    Zh6
  let F:I→ UnitAddCircle:=fun i =>
    ZMod.toAddCircle (if hi:i∈u.1.1 then u.2.1 ⟨i,hi⟩ else 0)
  change (∑ i:I,F i)=∑ i:{i // i∈u.1.1},ZMod.toAddCircle (u.2.1 i)
  calc
    (∑ i:I,F i)=∑ i∈u.1.1,F i:=by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _hi hiT=> by
        simp [F,hiT]
    _=∑ i:{i // i∈u.1.1},F i:=
      Finset.sum_subtype u.1.1 (by simp) F
    _=∑ i:{i // i∈u.1.1},ZMod.toAddCircle (u.2.1 i):=by
      apply Finset.sum_congr rfl
      intro i _hi
      simp [F,i.2]
theorem Zh7
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {k:ℕ}:
    Function.Injective
      (Zh6 modulus:
        Ziq modulus k→ Zsn modulus):=by
  classical
  rintro ⟨T,a⟩ ⟨U,b⟩ hab
  have ha:∀ i,a.1 i ≠ 0:=by
    simpa only [Zau,Finset.mem_filter,
      Finset.mem_univ,true_and] using a.2
  have hb:∀ i,b.1 i ≠ 0:=by
    simpa only [Zau,Finset.mem_filter,
      Finset.mem_univ,true_and] using b.2
  have hTUfin:T.1=U.1:=by
    ext i
    constructor
    · intro hiT
      by_contra hiU
      have hiEq:=congrFun hab i
      have hz:a.1 ⟨i,hiT⟩=0:=by
        simpa [Zh6,hiT,hiU] using hiEq
      exact ha ⟨i,hiT⟩ hz
    · intro hiU
      by_contra hiT
      have hiEq:=congrFun hab i
      have hz:b.1 ⟨i,hiU⟩=0:=by
        simpa [Zh6,hiT,hiU] using hiEq.symm
      exact hb ⟨i,hiU⟩ hz
  have hTU:T=U:=Subtype.ext hTUfin
  subst U
  have hab':a=b:=by
    apply Subtype.ext
    funext i
    have hiEq:=congrFun hab i.1
    simpa [Zh6,i.2] using hiEq
  rw [hab']
theorem Zis
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus)) {k:ℕ}:
    Function.Injective
      (Zir modulus:
        Ziq modulus k→ UnitAddCircle):=by
  intro a b hab
  apply Zh7 modulus
  apply Zrg modulus hcoprime
  exact hab
lemma Zr0
    {I:Type*} [Fintype I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (S:Finset I) (a:Zsn modulus)
    (ha:∀ i,i ∉ S→ a i=0):
    (∏ i∈S,modulus i) • Zrd a=0:=by
  classical
  unfold Zrd
  rw [← Finset.sum_nsmul]
  apply Finset.sum_eq_zero
  intro i _hi
  by_cases hiS:i∈S
  · obtain ⟨c,hc⟩:=
      Finset.dvd_prod_of_mem (fun j=> modulus j) hiS
    change (∏ j∈S,modulus j) • ZMod.toAddCircle (a i)=0
    rw [hc,mul_nsmul]
    have hzero:modulus i • ZMod.toAddCircle (a i)=0:=by
      rw [← map_nsmul]
      simp
    rw [hzero,nsmul_zero]
  · rw [ha i hiS]
    simp
private lemma Zr2
    {I:Type*} [DecidableEq I] (f:I→ℕ)
    (hf:∀ i,1≤ f i) (S T:Finset I):
    (∏ i∈S ∪ T,f i)≤(∏ i∈S,f i)*(∏ i∈T,f i):=by
  calc
    (∏ i∈S ∪ T,f i) =
        (∏ i∈S,f i)*(∏ i∈T \ S,f i):=by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_self_eq_union]
    _≤(∏ i∈S,f i)*(∏ i∈T,f i):=by
      have hsub:(∏ i∈T \ S,f i)≤∏ i∈T,f i:=
        Finset.prod_le_prod_of_subset_of_one_le'
          (s:=T \ S) (t:=T) (f:=f) Finset.sdiff_subset
          (fun i _hi _=> hf i)
      exact Nat.mul_le_mul_left _ hsub
theorem Zoe
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus)) {k N:ℕ}
    (hproduct:∀ T U:Zhn I k,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    {a b:Ziq modulus k} (hab:a ≠ b):
    (1:ℝ)/N ≤
      dist (Zir modulus a)
        (Zir modulus b):=by
  classical
  let S:Finset I:=a.1.1 ∪ b.1.1
  let Q:ℕ:=∏ i∈S,modulus i
  have hmodpos:∀ i,0 < modulus i:=
    fun i=> Nat.pos_of_ne_zero (NeZero.ne (modulus i))
  have hQpos:0 < Q:=by
    unfold Q S
    exact Finset.prod_pos fun i _=> hmodpos i
  have hQle:Q≤ N:=by
    calc
      Q≤(∏ i∈a.1.1,modulus i) *
          (∏ i∈b.1.1,modulus i):=by
        exact Zr2 modulus (fun i=> hmodpos i)
          a.1.1 b.1.1
      _≤ N:=hproduct a.1 b.1
  have hNpos:0 < N:=lt_of_lt_of_le hQpos hQle
  have haOutside:∀ i,i ∉ S →
      Zh6 modulus a i=0:=by
    intro i hiS
    have hiA:i ∉ a.1.1:=fun hi=> hiS (Finset.mem_union_left _ hi)
    simp [Zh6,hiA]
  have hbOutside:∀ i,i ∉ S →
      Zh6 modulus b i=0:=by
    intro i hiS
    have hiB:i ∉ b.1.1:=fun hi=> hiS (Finset.mem_union_right _ hi)
    simp [Zh6,hiB]
  have haZero:Q • Zir modulus a=0:=by
    exact Zr0
      modulus S (Zh6 modulus a) haOutside
  have hbZero:Q • Zir modulus b=0:=by
    exact Zr0
      modulus S (Zh6 modulus b) hbOutside
  have hdiffZero:Q • (Zir modulus a -
      Zir modulus b)=0:=by
    rw [nsmul_sub,haZero,hbZero,sub_zero]
  have hfinite:IsOfFinAddOrder
      (Zir modulus a -
        Zir modulus b):=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Q,hQpos,hdiffZero⟩
  have hdiff:Zir modulus a -
      Zir modulus b ≠ 0:=
    sub_ne_zero.mpr ((Zis
      modulus hcoprime).ne hab)
  have horder:addOrderOf (Zir modulus a -
      Zir modulus b)≤ Q:=
    addOrderOf_le_of_nsmul_eq_zero hQpos hdiffZero
  have hunit:(1:ℝ) ≤
      (addOrderOf (Zir modulus a -
        Zir modulus b):ℝ) *
        ‖Zir modulus a -
          Zir modulus b‖:=by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  have hQdist:(1:ℝ)/Q ≤
      dist (Zir modulus a)
        (Zir modulus b):=by
    have hQposReal:(0:ℝ) < Q:=by exact_mod_cast hQpos
    rw [dist_eq_norm,div_le_iff₀ hQposReal]
    calc
      (1:ℝ) ≤
          (addOrderOf (Zir modulus a -
            Zir modulus b):ℝ) *
            ‖Zir modulus a -
              Zir modulus b‖:=hunit
      _≤(Q:ℝ)*‖Zir modulus a -
            Zir modulus b‖:=by
        gcongr
      _=‖Zir modulus a -
            Zir modulus b‖*Q:=by ring
  have hQleReal:(Q:ℝ)≤ N:=by exact_mod_cast hQle
  exact (one_div_le_one_div_of_le (by exact_mod_cast hQpos) hQleReal).trans hQdist
open scoped Function in
noncomputable def Zsk
    {I:Type*} (modulus:I→ℕ)
    (vanishing:∀ i,Finset (ZMod (modulus i))) (i:I):ℝ:=
  ((vanishing i).card:ℝ) /
    ((modulus i-(vanishing i).card:ℕ):ℝ)
theorem Zn4
    {I:Type*} [Fintype I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (k m0 N:ℕ) (hsubsets:Nonempty (Zhn I k))
    (hproduct:∀ T U:Zhn I k,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    (g:ℕ→ℂ)
    (hg:∀ n∈Finset.Ioc m0 (m0+N),
      (∃ i,(n:ZMod (modulus i))∈vanishing i)→ g n=0)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    (∑ T:Zhn I k,
        ∏ i∈T.1,Zsk modulus vanishing i) *
        ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 ≤
      ((N:ℝ)+N) *
        ∑ n∈Finset.Ioc m0 (m0+N),‖g n‖^2:=by
  classical
  let A:=Ziq modulus k
  let point:A→ UnitAddCircle:=
    Zir modulus
  let T₀:Zhn I k:=Classical.choice hsubsets
  have hT₀pos:0 < ∏ i∈T₀.1,modulus i:=
    Finset.prod_pos fun i _=> Nat.pos_of_ne_zero (NeZero.ne (modulus i))
  have hNpos:0 < N:=
    lt_of_lt_of_le (Nat.mul_pos hT₀pos hT₀pos) (hproduct T₀ T₀)
  have hdelta:(0:ℝ) < 1/(N:ℝ):=by positivity
  have hsep:∀ r s:A,r ≠ s →
      (1:ℝ)/N≤ dist (point r) (point s):=by
    intro r s hrs
    exact Zoe
      modulus hcoprime hproduct hrs
  have huncertainty (T:Zhn I k):
      (∏ i∈T.1,Zsk modulus vanishing i) *
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 ≤
        ∑ a:{a:Zsn
            (fun i:{i // i∈T.1}=> modulus i.1) //
            a∈Zau},
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt
              (n • point ⟨T,a⟩)‖^2:=by
    have hlocal:=Zn3
      (modulus:=fun i:{i // i∈T.1}=> modulus i.1)
      (fun i=> vanishing i.1) (Finset.Ioc m0 (m0+N)) g
      (by
        intro n hn hremoved
        obtain ⟨i,hi⟩:=hremoved
        exact hg n hn ⟨i.1,hi⟩)
      (fun i=> hnonempty i.1) (fun i=> hproper i.1)
    calc
      (∏ i∈T.1,Zsk modulus vanishing i) *
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 =
          (∏ i:{i // i∈T.1},
            Zsk modulus vanishing i.1) *
            ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2:=by
        rw [Finset.prod_coe_sort]
      _≤∑ a∈Zau,
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            Zr7 a
              (Zsl
                (fun i:{i // i∈T.1}=> modulus i.1) n)‖^2:=by
        simpa only [Zsk] using hlocal
      _=∑ a:{a:Zsn
            (fun i:{i // i∈T.1}=> modulus i.1) //
            a∈Zau},
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt
              (n • point ⟨T,a⟩)‖^2:=by
        simp_rw [point,
          Zre]
        calc
          (∑ a∈Zau,
              ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                Zr7 a
                  (Zsl
                    (fun i:{i // i∈T.1}=> modulus i.1) n)‖^2) =
              ∑ a∈Zau,
                ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                  BG.Zyt
                    (n • Zrd a)‖^2:=by
            apply Finset.sum_congr rfl
            · intro a _ha
              apply congrArg fun z:ℂ=> ‖z‖^2
              · apply Finset.sum_congr rfl
                · intro n _hn
                  rw [Zr9]
          _=∑ a:{a:Zsn
                (fun i:{i // i∈T.1}=> modulus i.1) //
                a∈Zau},
              ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                BG.Zyt
                  (n • Zrd a.1)‖^2:=by
            symm
            exact Finset.sum_coe_sort
              (Zau
                (modulus:=fun i:{i // i∈T.1}=> modulus i.1))
              (fun a:Zsn
                  (fun i:{i // i∈T.1}=> modulus i.1) =>
                ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                  BG.Zyt
                    (n • Zrd a)‖^2)
  have hsumUncertainty:
      (∑ T:Zhn I k,
          ∏ i∈T.1,Zsk modulus vanishing i) *
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 ≤
        ∑ a:A,
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt (n • point a)‖^2:=by
    rw [Finset.sum_mul]
    calc
      (∑ T:Zhn I k,
          (∏ i∈T.1,Zsk modulus vanishing i) *
            ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2) ≤
          ∑ T:Zhn I k,
            ∑ a:{a:Zsn
                (fun i:{i // i∈T.1}=> modulus i.1) //
                a∈Zau},
              ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                BG.Zyt
                  (n • point ⟨T,a⟩)‖^2:=by
        exact Finset.sum_le_sum fun T _hT=> huncertainty T
      _=∑ a:A,
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt (n • point a)‖^2:=by
        rw [Fintype.sum_sigma]
  have hlarge:=
    BG.Zwm
      point hdelta hsep m0 N g
  have hinvDelta:((1:ℝ)/(N:ℝ))⁻¹=(N:ℝ):=by
    have hN0:(N:ℝ) ≠ 0:=by exact_mod_cast hNpos.ne'
    field_simp
  exact hsumUncertainty.trans (by
    simpa only [hinvDelta] using hlarge)
noncomputable def Zs6
    {I:Type*} [Fintype I] [DecidableEq I]
    {modulus:I→ℕ} [∀ i,NeZero (modulus i)]
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (m0 N:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Ioc m0 (m0+N)).filter fun n =>
    ∀ i,(n:ZMod (modulus i)) ∉ vanishing i
theorem Zsc
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (k m0 N:ℕ) (hsubsets:Nonempty (Zhn I k))
    (hproduct:∀ T U:Zhn I k,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    (∑ T:Zhn I k,
        ∏ i∈T.1,Zsk modulus vanishing i) *
        (Zs6 vanishing m0 N).card^2 ≤
      ((N:ℝ)+N) *
        (Zs6 vanishing m0 N).card:=by
  classical
  let E:=Zs6 vanishing m0 N
  let g:ℕ→ℂ:=fun n=> if n∈E then 1 else 0
  have hg:∀ n∈Finset.Ioc m0 (m0+N),
      (∃ i,(n:ZMod (modulus i))∈vanishing i)→ g n=0:=by
    intro n _hn hremoved
    have hnE:n ∉ E:=by
      intro hnE
      have havoid:=(Finset.mem_filter.mp hnE).2
      obtain ⟨i,hi⟩:=hremoved
      exact havoid i hi
    simp [g,hnE]
  have hlarge:=Zn4
    modulus hcoprime vanishing k m0 N hsubsets hproduct g hg
      hnonempty hproper
  have hEsubset:E⊆Finset.Ioc m0 (m0+N):=by
    intro n hn
    have hn':=hn
    simp only [E,Zs6,Finset.mem_filter] at hn'
    exact hn'.1
  have hfilter:
      (Finset.Ioc m0 (m0+N)).filter (fun n=> n∈E)=E:=by
    ext n
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).2
    · intro hn
      exact Finset.mem_filter.mpr ⟨hEsubset hn,hn⟩
  have hsum:(∑ n∈Finset.Ioc m0 (m0+N),g n)=(E.card:ℂ):=by
    change (∑ n∈Finset.Ioc m0 (m0+N),
      if n∈E then (1:ℂ) else 0)=(E.card:ℂ)
    rw [Finset.sum_boole,hfilter]
  have hnorm (n:ℕ):
      ‖g n‖^2=if n∈E then (1:ℝ) else 0:=by
    by_cases hn:n∈E <;> simp [g,hn]
  have henergy:
      (∑ n∈Finset.Ioc m0 (m0+N),‖g n‖^2)=(E.card:ℝ):=by
    simp_rw [hnorm]
    rw [Finset.sum_boole,hfilter]
  rw [hsum,henergy] at hlarge
  simpa only [E,Complex.norm_natCast] using hlarge
theorem Zs7
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (k m0 N:ℕ) (hsubsets:Nonempty (Zhn I k))
    (hproduct:∀ T U:Zhn I k,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    ((Zs6 vanishing m0 N).card:ℝ) ≤
      ((N:ℝ)+N) /
        (∑ T:Zhn I k,
          ∏ i∈T.1,Zsk modulus vanishing i):=by
  classical
  let R:ℝ:=∑ T:Zhn I k,
    ∏ i∈T.1,Zsk modulus vanishing i
  let C:ℝ:=(N:ℝ)+N
  let M:ℝ:=(Zs6 vanishing m0 N).card
  have hratioPos (i:I):0 < Zsk modulus vanishing i:=by
    unfold Zsk
    exact div_pos
      (by exact_mod_cast Finset.card_pos.mpr (hnonempty i))
      (by exact_mod_cast Nat.sub_pos_of_lt (hproper i))
  let T₀:Zhn I k:=Classical.choice hsubsets
  have hRpos:0 < R:=by
    unfold R
    apply Finset.sum_pos
    · intro T _hT
      exact Finset.prod_pos fun i _=> hratioPos i
    · exact ⟨T₀,Finset.mem_univ _⟩
  change M≤ C/R
  by_cases hMzero:M=0
  · rw [hMzero]
    positivity
  · have hMpos:0 < M:=lt_of_le_of_ne (by positivity) (Ne.symm hMzero)
    have hraw:=Zsc
      modulus hcoprime vanishing k m0 N hsubsets hproduct
        hnonempty hproper
    have hcancel:R*M≤ C:=by
      apply le_of_mul_le_mul_right _ hMpos
      simpa only [R,C,M,pow_two,mul_assoc] using hraw
    exact (le_div_iff₀ hRpos).2 (by simpa only [mul_comm] using hcancel)
end E38
end
section
open scoped BigOperators Function
namespace E38
lemma Zbs {M k:ℕ} (hk:0 < k) (hMk:2*k≤ M):
    ((M:ℝ)/(2*k))^k≤(M.choose k:ℝ):=by
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hcast:(M:ℝ)/2≤((M+1-k:ℕ):ℝ):=by
    have h:M≤2*(M+1-k):=by omega
    exact (div_le_iff₀ (by norm_num:(0:ℝ) < 2)).mpr (by
      exact_mod_cast (show M≤(M+1-k)*2 by simpa only [mul_comm] using h))
  have hfac:(k.factorial:ℝ)≤(k:ℝ)^k:=by exact_mod_cast Nat.factorial_le_pow k
  calc
    ((M:ℝ)/(2*k))^k≤(((M+1-k:ℕ):ℝ)/k)^k:=by
      apply pow_le_pow_left₀ (by positivity)
      rw [← div_div]
      exact div_le_div_of_nonneg_right hcast hkR.le
    _=(((M+1-k:ℕ):ℝ)^k)/(k:ℝ)^k:=div_pow _ _ _
    _≤(((M+1-k:ℕ):ℝ)^k)/k.factorial:=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos k) hfac
    _≤_:=Nat.pow_le_choose k M
lemma Zho
    {I:Type*} [Fintype I] (k:ℕ) (w:I→ℝ)
    {a:ℝ} (ha:0≤ a) (hw:∀ i,a≤ w i):
    ((Fintype.card I).choose k:ℝ)*a^k ≤
      ∑ T:Zhn I k,∏ i∈T.1,w i:=by
  classical
  have hsum:(∑ T:Zhn I k,∏ i∈T.1,w i) =
      ∑ T∈(Finset.univ:Finset I).powersetCard k,∏ i∈T,w i:=by
    symm
    exact Finset.sum_subtype (p:=fun T:Finset I=> T.card=k)
      ((Finset.univ:Finset I).powersetCard k) (fun T=> by simp) (fun T=> ∏ i∈T,w i)
  rw [hsum]
  calc
    ((Fintype.card I).choose k:ℝ)*a^k =
        ∑ _T∈(Finset.univ:Finset I).powersetCard k,a^k:=by simp
    _≤_:=by
      apply Finset.sum_le_sum
      intro T hT
      have hcard:T.card=k:=(Finset.mem_powersetCard.mp hT).2
      calc
        a^k=∏ _i∈T,a:=by rw [Finset.prod_const,hcard]
        _≤∏ i∈T,w i:=Finset.prod_le_prod (fun _ _=> ha) (fun i _=> hw i)
theorem Zsb
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    {k H Q:ℕ} (hk:0 < k) (hH:0 < H) (hQ:0 < Q)
    (hcard:2*k≤ Fintype.card I)
    (hmod:∀ i,modulus i≤ Q)
    (hvanish:∀ i,(vanishing i).card=H)
    (hproper:∀ i,H < modulus i)
    (m₀ N:ℕ) (hpower:Q^(2*k)≤ N):
    ((Zs6 vanishing m₀ N).card:ℝ) ≤
      ((N:ℝ)+N)/(((Fintype.card I:ℝ)*H/(2*k*Q))^k):=by
  classical
  have hI:0 < Fintype.card I:=by omega
  have hsubsets:Nonempty (Zhn I k):=by
    obtain ⟨T,hT⟩:=Finset.powersetCard_nonempty.mpr
      (show k≤(Finset.univ:Finset I).card by simpa using (show k≤ Fintype.card I by omega))
    exact ⟨⟨T,(Finset.mem_powersetCard.mp hT).2⟩⟩
  have hprod (T:Zhn I k):(∏ i∈T.1,modulus i)≤ Q^k:=by
    calc
      (∏ i∈T.1,modulus i)≤∏ _i∈T.1,Q:=Finset.prod_le_prod' fun i _=> hmod i
      _=Q^k:=by rw [Finset.prod_const,T.2]
  have hproducts (T U:Zhn I k):
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N:=by
    exact (Nat.mul_le_mul (hprod T) (hprod U)).trans
      (by simpa only [← pow_add,two_mul] using hpower)
  have hsieve:=Zs7 modulus hcoprime vanishing
    k m₀ N hsubsets hproducts
    (fun i=> Finset.card_pos.mp (by rw [hvanish i]; exact hH))
    (fun i=> by rw [hvanish i]; exact hproper i)
  have hratio (i:I):(H:ℝ)/Q≤ Zsk modulus vanishing i:=by
    unfold Zsk
    rw [hvanish i]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg H)
    · exact_mod_cast Nat.sub_pos_of_lt (hproper i)
    · exact_mod_cast (Nat.sub_le (modulus i) H).trans (hmod i)
  have hdenom:(((Fintype.card I:ℝ)*H/(2*k*Q))^k) ≤
      ∑ T:Zhn I k,∏ i∈T.1,Zsk modulus vanishing i:=by
    calc
      (((Fintype.card I:ℝ)*H/(2*k*Q))^k) =
          ((Fintype.card I:ℝ)/(2*k))^k*((H:ℝ)/Q)^k:=by
        rw [← mul_pow]
        congr 1
        ring
      _≤((Fintype.card I).choose k:ℝ)*((H:ℝ)/Q)^k:=
        mul_le_mul_of_nonneg_right (Zbs hk hcard) (by positivity)
      _≤_:=Zho k _ (by positivity) hratio
  exact hsieve.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom)
end E38
end
section
open scoped BigOperators Function
namespace E38
abbrev Ztd {I:Type*} (family:Finset (Finset I)):=
  {s:Finset I // s∈family}
abbrev Zta
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] (family:Finset (Finset I)):=
  Σ T:Ztd family,
    {a:Zsn (fun i:{i // i∈T.1}=> modulus i.1) //
      a∈Zau}
noncomputable def Zh8
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {family:Finset (Finset I)}
    (u:Zta modulus family):Zsn modulus:=
  fun i=> if hi:i∈u.1.1 then u.2.1 ⟨i,hi⟩ else 0
noncomputable def Ztb
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {family:Finset (Finset I)}
    (u:Zta modulus family):UnitAddCircle:=
  Zrd (Zh8 modulus u)
lemma Zrf
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {family:Finset (Finset I)}
    (u:Zta modulus family):
    Ztb modulus u =
      Zrd u.2.1:=by
  classical
  unfold Ztb Zrd
    Zh8
  let F:I→ UnitAddCircle:=fun i =>
    ZMod.toAddCircle (if hi:i∈u.1.1 then u.2.1 ⟨i,hi⟩ else 0)
  change (∑ i:I,F i)=∑ i:{i // i∈u.1.1},ZMod.toAddCircle (u.2.1 i)
  calc
    (∑ i:I,F i)=∑ i∈u.1.1,F i:=by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _hi hiT=> by
        simp [F,hiT]
    _=∑ i:{i // i∈u.1.1},F i:=
      Finset.sum_subtype u.1.1 (by simp) F
    _=∑ i:{i // i∈u.1.1},ZMod.toAddCircle (u.2.1 i):=by
      apply Finset.sum_congr rfl
      intro i _hi
      simp [F,i.2]
theorem Zh9
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)] {family:Finset (Finset I)}:
    Function.Injective
      (Zh8 modulus:
        Zta modulus family→ Zsn modulus):=by
  classical
  rintro ⟨T,a⟩ ⟨U,b⟩ hab
  have ha:∀ i,a.1 i ≠ 0:=by
    simpa only [Zau,Finset.mem_filter,
      Finset.mem_univ,true_and] using a.2
  have hb:∀ i,b.1 i ≠ 0:=by
    simpa only [Zau,Finset.mem_filter,
      Finset.mem_univ,true_and] using b.2
  have hTUfin:T.1=U.1:=by
    ext i
    constructor
    · intro hiT
      by_contra hiU
      have hiEq:=congrFun hab i
      have hz:a.1 ⟨i,hiT⟩=0:=by
        simpa [Zh8,hiT,hiU] using hiEq
      exact ha ⟨i,hiT⟩ hz
    · intro hiU
      by_contra hiT
      have hiEq:=congrFun hab i
      have hz:b.1 ⟨i,hiU⟩=0:=by
        simpa [Zh8,hiT,hiU] using hiEq.symm
      exact hb ⟨i,hiU⟩ hz
  have hTU:T=U:=Subtype.ext hTUfin
  subst U
  have hab':a=b:=by
    apply Subtype.ext
    funext i
    have hiEq:=congrFun hab i.1
    simpa [Zh8,i.2] using hiEq
  rw [hab']
theorem Ztc
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus)) {family:Finset (Finset I)}:
    Function.Injective
      (Ztb modulus:
        Zta modulus family→ UnitAddCircle):=by
  intro a b hab
  apply Zh9 modulus
  apply Zrg modulus hcoprime
  exact hab
private lemma Zda
    {I:Type*} [DecidableEq I] (f:I→ℕ)
    (hf:∀ i,1≤ f i) (S T:Finset I):
    (∏ i∈S ∪ T,f i)≤(∏ i∈S,f i)*(∏ i∈T,f i):=by
  calc
    (∏ i∈S ∪ T,f i) =
        (∏ i∈S,f i)*(∏ i∈T \ S,f i):=by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_self_eq_union]
    _≤(∏ i∈S,f i)*(∏ i∈T,f i):=by
      have hsub:(∏ i∈T \ S,f i)≤∏ i∈T,f i:=
        Finset.prod_le_prod_of_subset_of_one_le'
          (s:=T \ S) (t:=T) (f:=f) Finset.sdiff_subset
          (fun i _hi _=> hf i)
      exact Nat.mul_le_mul_left _ hsub
theorem Zof
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus)) {family:Finset (Finset I)} {N:ℕ}
    (hproduct:∀ T U:Ztd family,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    {a b:Zta modulus family} (hab:a ≠ b):
    (1:ℝ)/N ≤
      dist (Ztb modulus a)
        (Ztb modulus b):=by
  classical
  let S:Finset I:=a.1.1 ∪ b.1.1
  let Q:ℕ:=∏ i∈S,modulus i
  have hmodpos:∀ i,0 < modulus i:=
    fun i=> Nat.pos_of_ne_zero (NeZero.ne (modulus i))
  have hQpos:0 < Q:=by
    unfold Q S
    exact Finset.prod_pos fun i _=> hmodpos i
  have hQle:Q≤ N:=by
    calc
      Q≤(∏ i∈a.1.1,modulus i) *
          (∏ i∈b.1.1,modulus i):=by
        exact Zda modulus (fun i=> hmodpos i)
          a.1.1 b.1.1
      _≤ N:=hproduct a.1 b.1
  have hNpos:0 < N:=lt_of_lt_of_le hQpos hQle
  have haOutside:∀ i,i ∉ S →
      Zh8 modulus a i=0:=by
    intro i hiS
    have hiA:i ∉ a.1.1:=fun hi=> hiS (Finset.mem_union_left _ hi)
    simp [Zh8,hiA]
  have hbOutside:∀ i,i ∉ S →
      Zh8 modulus b i=0:=by
    intro i hiS
    have hiB:i ∉ b.1.1:=fun hi=> hiS (Finset.mem_union_right _ hi)
    simp [Zh8,hiB]
  have haZero:Q • Ztb modulus a=0:=by
    exact Zr0
      modulus S (Zh8 modulus a) haOutside
  have hbZero:Q • Ztb modulus b=0:=by
    exact Zr0
      modulus S (Zh8 modulus b) hbOutside
  have hdiffZero:Q • (Ztb modulus a -
      Ztb modulus b)=0:=by
    rw [nsmul_sub,haZero,hbZero,sub_zero]
  have hfinite:IsOfFinAddOrder
      (Ztb modulus a -
        Ztb modulus b):=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Q,hQpos,hdiffZero⟩
  have hdiff:Ztb modulus a -
      Ztb modulus b ≠ 0:=
    sub_ne_zero.mpr ((Ztc
      modulus hcoprime).ne hab)
  have horder:addOrderOf (Ztb modulus a -
      Ztb modulus b)≤ Q:=
    addOrderOf_le_of_nsmul_eq_zero hQpos hdiffZero
  have hunit:(1:ℝ) ≤
      (addOrderOf (Ztb modulus a -
        Ztb modulus b):ℝ) *
        ‖Ztb modulus a -
          Ztb modulus b‖:=by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  have hQdist:(1:ℝ)/Q ≤
      dist (Ztb modulus a)
        (Ztb modulus b):=by
    have hQposReal:(0:ℝ) < Q:=by exact_mod_cast hQpos
    rw [dist_eq_norm,div_le_iff₀ hQposReal]
    calc
      (1:ℝ) ≤
          (addOrderOf (Ztb modulus a -
            Ztb modulus b):ℝ) *
            ‖Ztb modulus a -
              Ztb modulus b‖:=hunit
      _≤(Q:ℝ)*‖Ztb modulus a -
            Ztb modulus b‖:=by
        gcongr
      _=‖Ztb modulus a -
            Ztb modulus b‖*Q:=by ring
  have hQleReal:(Q:ℝ)≤ N:=by exact_mod_cast hQle
  exact (one_div_le_one_div_of_le (by exact_mod_cast hQpos) hQleReal).trans hQdist
theorem Zn7
    {I:Type*} [Finite I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (family:Finset (Finset I)) (m0 N:ℕ) (hsubsets:Nonempty (Ztd family))
    (hproduct:∀ T U:Ztd family,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    (g:ℕ→ℂ)
    (hg:∀ n∈Finset.Ioc m0 (m0+N),
      (∃ i,(n:ZMod (modulus i))∈vanishing i)→ g n=0)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    (∑ T:Ztd family,
        ∏ i∈T.1,Zsk modulus vanishing i) *
        ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 ≤
      ((N:ℝ)+N) *
        ∑ n∈Finset.Ioc m0 (m0+N),‖g n‖^2:=by
  classical
  let:=Fintype.ofFinite I
  let A:=Zta modulus family
  let point:A→ UnitAddCircle:=
    Ztb modulus
  let T₀:Ztd family:=Classical.choice hsubsets
  have hT₀pos:0 < ∏ i∈T₀.1,modulus i:=
    Finset.prod_pos fun i _=> Nat.pos_of_ne_zero (NeZero.ne (modulus i))
  have hNpos:0 < N:=
    lt_of_lt_of_le (Nat.mul_pos hT₀pos hT₀pos) (hproduct T₀ T₀)
  have hdelta:(0:ℝ) < 1/(N:ℝ):=by positivity
  have hsep:∀ r s:A,r ≠ s →
      (1:ℝ)/N≤ dist (point r) (point s):=by
    intro r s hrs
    exact Zof
      modulus hcoprime hproduct hrs
  have huncertainty (T:Ztd family):
      (∏ i∈T.1,Zsk modulus vanishing i) *
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 ≤
        ∑ a:{a:Zsn
            (fun i:{i // i∈T.1}=> modulus i.1) //
            a∈Zau},
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt
              (n • point ⟨T,a⟩)‖^2:=by
    have hlocal:=Zn3
      (modulus:=fun i:{i // i∈T.1}=> modulus i.1)
      (fun i=> vanishing i.1) (Finset.Ioc m0 (m0+N)) g
      (by
        intro n hn hremoved
        obtain ⟨i,hi⟩:=hremoved
        exact hg n hn ⟨i.1,hi⟩)
      (fun i=> hnonempty i.1) (fun i=> hproper i.1)
    calc
      (∏ i∈T.1,Zsk modulus vanishing i) *
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 =
          (∏ i:{i // i∈T.1},
            Zsk modulus vanishing i.1) *
            ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2:=by
        rw [Finset.prod_coe_sort]
      _≤∑ a∈Zau,
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            Zr7 a
              (Zsl
                (fun i:{i // i∈T.1}=> modulus i.1) n)‖^2:=by
        simpa only [Zsk] using hlocal
      _=∑ a:{a:Zsn
            (fun i:{i // i∈T.1}=> modulus i.1) //
            a∈Zau},
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt
              (n • point ⟨T,a⟩)‖^2:=by
        simp_rw [point,
          Zrf]
        calc
          (∑ a∈Zau,
              ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                Zr7 a
                  (Zsl
                    (fun i:{i // i∈T.1}=> modulus i.1) n)‖^2) =
              ∑ a∈Zau,
                ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                  BG.Zyt
                    (n • Zrd a)‖^2:=by
            apply Finset.sum_congr rfl
            · intro a _ha
              apply congrArg fun z:ℂ=> ‖z‖^2
              · apply Finset.sum_congr rfl
                · intro n _hn
                  rw [Zr9]
          _=∑ a:{a:Zsn
                (fun i:{i // i∈T.1}=> modulus i.1) //
                a∈Zau},
              ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                BG.Zyt
                  (n • Zrd a.1)‖^2:=by
            symm
            exact Finset.sum_coe_sort
              (Zau
                (modulus:=fun i:{i // i∈T.1}=> modulus i.1))
              (fun a:Zsn
                  (fun i:{i // i∈T.1}=> modulus i.1) =>
                ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                  BG.Zyt
                    (n • Zrd a)‖^2)
  have hsumUncertainty:
      (∑ T:Ztd family,
          ∏ i∈T.1,Zsk modulus vanishing i) *
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2 ≤
        ∑ a:A,
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt (n • point a)‖^2:=by
    rw [Finset.sum_mul]
    calc
      (∑ T:Ztd family,
          (∏ i∈T.1,Zsk modulus vanishing i) *
            ‖∑ n∈Finset.Ioc m0 (m0+N),g n‖^2) ≤
          ∑ T:Ztd family,
            ∑ a:{a:Zsn
                (fun i:{i // i∈T.1}=> modulus i.1) //
                a∈Zau},
              ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
                BG.Zyt
                  (n • point ⟨T,a⟩)‖^2:=by
        exact Finset.sum_le_sum fun T _hT=> huncertainty T
      _=∑ a:A,
          ‖∑ n∈Finset.Ioc m0 (m0+N),g n *
            BG.Zyt (n • point a)‖^2:=by
        rw [Fintype.sum_sigma]
  have hlarge:=
    BG.Zwm
      point hdelta hsep m0 N g
  have hinvDelta:((1:ℝ)/(N:ℝ))⁻¹=(N:ℝ):=by
    have hN0:(N:ℝ) ≠ 0:=by exact_mod_cast hNpos.ne'
    field_simp
  exact hsumUncertainty.trans (by
    simpa only [hinvDelta] using hlarge)
theorem Zsd
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (family:Finset (Finset I)) (m0 N:ℕ) (hsubsets:Nonempty (Ztd family))
    (hproduct:∀ T U:Ztd family,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    (∑ T:Ztd family,
        ∏ i∈T.1,Zsk modulus vanishing i) *
        (Zs6 vanishing m0 N).card^2 ≤
      ((N:ℝ)+N) *
        (Zs6 vanishing m0 N).card:=by
  classical
  let E:=Zs6 vanishing m0 N
  let g:ℕ→ℂ:=fun n=> if n∈E then 1 else 0
  have hg:∀ n∈Finset.Ioc m0 (m0+N),
      (∃ i,(n:ZMod (modulus i))∈vanishing i)→ g n=0:=by
    intro n _hn hremoved
    have hnE:n ∉ E:=by
      intro hnE
      have havoid:=(Finset.mem_filter.mp hnE).2
      obtain ⟨i,hi⟩:=hremoved
      exact havoid i hi
    simp [g,hnE]
  have hlarge:=Zn7
    modulus hcoprime vanishing family m0 N hsubsets hproduct g hg
      hnonempty hproper
  have hEsubset:E⊆Finset.Ioc m0 (m0+N):=by
    intro n hn
    have hn':=hn
    simp only [E,Zs6,Finset.mem_filter] at hn'
    exact hn'.1
  have hfilter:
      (Finset.Ioc m0 (m0+N)).filter (fun n=> n∈E)=E:=by
    ext n
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).2
    · intro hn
      exact Finset.mem_filter.mpr ⟨hEsubset hn,hn⟩
  have hsum:(∑ n∈Finset.Ioc m0 (m0+N),g n)=(E.card:ℂ):=by
    change (∑ n∈Finset.Ioc m0 (m0+N),
      if n∈E then (1:ℂ) else 0)=(E.card:ℂ)
    rw [Finset.sum_boole,hfilter]
  have hnorm (n:ℕ):
      ‖g n‖^2=if n∈E then (1:ℝ) else 0:=by
    by_cases hn:n∈E <;> simp [g,hn]
  have henergy:
      (∑ n∈Finset.Ioc m0 (m0+N),‖g n‖^2)=(E.card:ℝ):=by
    simp_rw [hnorm]
    rw [Finset.sum_boole,hfilter]
  rw [hsum,henergy] at hlarge
  simpa only [E,Complex.norm_natCast] using hlarge
theorem Zs9
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (family:Finset (Finset I)) (m0 N:ℕ) (hsubsets:Nonempty (Ztd family))
    (hproduct:∀ T U:Ztd family,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    ((Zs6 vanishing m0 N).card:ℝ) ≤
      ((N:ℝ)+N) /
        (∑ T:Ztd family,
          ∏ i∈T.1,Zsk modulus vanishing i):=by
  classical
  let R:ℝ:=∑ T:Ztd family,
    ∏ i∈T.1,Zsk modulus vanishing i
  let C:ℝ:=(N:ℝ)+N
  let M:ℝ:=(Zs6 vanishing m0 N).card
  have hratioPos (i:I):0 < Zsk modulus vanishing i:=by
    unfold Zsk
    exact div_pos
      (by exact_mod_cast Finset.card_pos.mpr (hnonempty i))
      (by exact_mod_cast Nat.sub_pos_of_lt (hproper i))
  let T₀:Ztd family:=Classical.choice hsubsets
  have hRpos:0 < R:=by
    unfold R
    apply Finset.sum_pos
    · intro T _hT
      exact Finset.prod_pos fun i _=> hratioPos i
    · exact ⟨T₀,Finset.mem_univ _⟩
  change M≤ C/R
  by_cases hMzero:M=0
  · rw [hMzero]
    positivity
  · have hMpos:0 < M:=lt_of_le_of_ne (by positivity) (Ne.symm hMzero)
    have hraw:=Zsd
      modulus hcoprime vanishing family m0 N hsubsets hproduct
        hnonempty hproper
    have hcancel:R*M≤ C:=by
      apply le_of_mul_le_mul_right _ hMpos
      simpa only [R,C,M,pow_two,mul_assoc] using hraw
    exact (le_div_iff₀ hRpos).2 (by simpa only [mul_comm] using hcancel)
noncomputable def Zr3
    {I:Type*} [Fintype I] [DecidableEq I] (modulus:I→ℕ) (Q:ℕ):
    Finset (Finset I):=
  Finset.univ.filter fun T=> (∏ i∈T,modulus i)≤ Q
theorem Zs8
    {I:Type*} [Fintype I] [DecidableEq I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i)))
    (m0 N Q:ℕ) (hQ:1≤ Q) (hQN:Q^2≤ N)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    ((Zs6 vanishing m0 N).card:ℝ) ≤
      ((N:ℝ)+N) /
        (∑ T∈Zr3 modulus Q,
          ∏ i∈T,Zsk modulus vanishing i):=by
  classical
  have hempty:(∅:Finset I)∈Zr3 modulus Q:=by
    simpa [Zr3] using hQ
  have hprod (T U:Ztd (Zr3 modulus Q)):
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N:=by
    have hT:=(Finset.mem_filter.mp T.2).2
    have hU:=(Finset.mem_filter.mp U.2).2
    exact (Nat.mul_le_mul hT hU).trans (by simpa [pow_two] using hQN)
  have h:=Zs9
    modulus hcoprime vanishing (Zr3 modulus Q) m0 N
    ⟨⟨∅,hempty⟩⟩ hprod hnonempty hproper
  have hsum:(∑ T:Ztd (Zr3 modulus Q),
      ∏ i∈T.1,Zsk modulus vanishing i) =
      ∑ T∈Zr3 modulus Q,
        ∏ i∈T,Zsk modulus vanishing i:=
    Finset.sum_coe_sort (Zr3 modulus Q)
      (fun T:Finset I=> ∏ i∈T,Zsk modulus vanishing i)
  rwa [hsum] at h
end E38
end
section
namespace E38
lemma Zja {m n:ℕ} (hn:n ≠ 0) (hmn:m∣n):
    maxP m≤ maxP n:=by
  apply Zj6 (Zoh n)
  intro p hp hpm
  exact Zqd hn hp (hpm.trans hmn)
lemma Zj7 {u v n:ℕ} (hu:1≤ u)
    (hn:n∈Finset.Icc u v):maxP n≤ topP u v:=
  Zja (Zim hu).ne' (Zdo hn)
lemma Zqa {u v p:ℕ} (hp:p.Prime):
    p∣prodI u v↔∃ n∈Finset.Icc u v,p∣n:=by
  exact hp.prime.dvd_finsetProd_iff id
lemma Zeq {u v p a b:ℕ}
    (ha:a∈Finset.Icc u v) (hb:b∈Finset.Icc u v)
    (hpa:p∣a) (hpb:p∣b) (hshort:v-u < p):a=b:=by
  obtain ⟨hau,hav⟩:=Finset.mem_Icc.mp ha
  obtain ⟨hbu,hbv⟩:=Finset.mem_Icc.mp hb
  rcases le_total a b with hab | hba
  · have hd:p∣b-a:=Nat.dvd_sub hpb hpa
    have hz:=Nat.eq_zero_of_dvd_of_lt hd (by omega:b-a < p)
    omega
  · have hd:p∣a-b:=Nat.dvd_sub hpa hpb
    have hz:=Nat.eq_zero_of_dvd_of_lt hd (by omega:a-b < p)
    omega
lemma Zha {u v p:ℕ} (hu:1≤ u):
    (prodI u v).factorization p =
      ∑ n∈Finset.Icc u v,n.factorization p:=by
  unfold prodI
  rw [Nat.factorization_prod]
  · simp
  · intro n hn
    have:=(Finset.mem_Icc.mp hn).1
    omega
lemma Zp3 {u v p a k:ℕ}
    (hu:1≤ u) (hp:p.Prime) (ha:a∈Finset.Icc u v)
    (hunique:∀ n∈Finset.Icc u v,p∣n→ n=a):
    p^k∣prodI u v↔p^k∣a:=by
  have ha0:a ≠ 0:=by
    have:=(Finset.mem_Icc.mp ha).1
    omega
  rw [hp.pow_dvd_iff_le_factorization (Zim hu).ne',
    hp.pow_dvd_iff_le_factorization ha0,Zha hu]
  have heq:(∑ n∈Finset.Icc u v,n.factorization p)=a.factorization p:=by
    apply Finset.sum_eq_single a
    · intro n hn hna
      exact Nat.factorization_eq_zero_of_not_dvd fun hpn=> hna (hunique n hn hpn)
    · exact fun h=> (h ha).elim
  rw [heq]
lemma BadInt.Zgi {u v:ℕ} (hbad:BadInt u v)
    (hshort:v-u < topP u v):
    ∃ a∈Finset.Icc u v,
      topP u v^2∣a∧maxP a=topP u v:=by
  have hp:=Zjf hbad.2.2.1
  have hpd:=Zj4 hbad.2.2.1
  obtain ⟨a,ha,hpa⟩:=(Zqa hp).mp hpd
  have hunique:∀ n∈Finset.Icc u v,topP u v∣n→ n=a:=by
    intro n hn hpn
    exact Zeq hn ha hpn hpa hshort
  have hsquare:=(Zp3 hbad.1 hp ha hunique).mp
    hbad.2.2.2
  refine ⟨a,ha,hsquare,le_antisymm (Zj7 hbad.1 ha) ?_⟩
  have ha0:a ≠ 0:=by
    have:=(Finset.mem_Icc.mp ha).1
    have:=hbad.1
    omega
  exact Zqd ha0 hp hpa
lemma Zep {p n:ℕ} (_hp:0 < p) (hn:0 < n)
    (hdvd:p∣n) (hlt:n < 2*p):n=p:=by
  obtain ⟨k,rfl⟩:=hdvd
  have hk1:1≤ k:=by
    by_contra h
    have:k=0:=by omega
    simp [this] at hn
  have hk2:k < 2:=by nlinarith
  have:k=1:=by omega
  simp [this]
lemma BadInt.Zsp {u v:ℕ} (hbad:BadInt u v):
    v+2≤2*u:=by
  have hu:=hbad.1
  have huv:=hbad.2.1
  have hv2:2≤ v:=by
    by_contra h
    have hv1:v=1:=by omega
    have hu1:u=1:=by omega
    have hprod:=hbad.2.2.1
    simp [hu1,hv1] at hprod
  by_contra h
  obtain ⟨q,hq,hqlo,hqhi⟩:=Nat.exists_prime_lt_and_le_two_mul (v/2) (by omega)
  have hqmem:q∈Finset.Icc u v:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hqdiv:q∣prodI u v:=Zdo hqmem
  have hqp:q≤ topP u v:=
    Zqd (Zim hu).ne' hq hqdiv
  have hp:=Zjf hbad.2.2.1
  have hpd:=Zj4 hbad.2.2.1
  obtain ⟨a,ha,hpa⟩:=(Zqa hp).mp hpd
  have hlarge:v < 2*topP u v:=by omega
  have haeq:a=topP u v:=
    Zep hp.pos (by have:=(Finset.mem_Icc.mp ha).1; omega)
      hpa (lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 hlarge)
  have hpmem:topP u v∈Finset.Icc u v:=haeq ▸ ha
  have hunique:∀ n∈Finset.Icc u v,topP u v∣n→ n=topP u v:=by
    intro n hn hpn
    exact Zep hp.pos (by have:=(Finset.mem_Icc.mp hn).1; omega)
      hpn (lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 hlarge)
  have hsq:=(Zp3 hu hp hpmem hunique).mp hbad.2.2.2
  have hle:=Nat.le_of_dvd hp.pos hsq
  nlinarith [hp.two_le]
end E38
end
section
namespace E38
lemma Zxu {k:ℕ} (hk:2≤ k):
    3*(k+1).primesBelow.card≤2*k:=by
  let t:=(Finset.range ((k-1)/2)).image (fun j=> 2*j+3)
  have hsub:(k+1).primesBelow⊆insert 2 t:=by
    intro p hp
    obtain ⟨hpk,hp⟩:=Nat.mem_primesBelow.mp hp
    have hpmin:=hp.two_le
    rcases hp.eq_two_or_odd with rfl | hpodd
    · exact Finset.mem_insert_self _ _
    · by_cases hp2:p=2
      · exact Finset.mem_insert.mpr (Or.inl hp2)
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨(p-3)/2,Finset.mem_range.mpr ?_,?_⟩ <;> omega
  have hcard:(k+1).primesBelow.card≤(k-1)/2+1:=by
    calc
      _≤(insert 2 t).card:=Finset.card_le_card hsub
      _≤ t.card+1:=Finset.card_insert_le _ _
      _≤_:=by
        have h:=Finset.card_image_le (s:=Finset.range ((k-1)/2))
          (f:=fun j=> 2*j+3)
        simpa [t] using Nat.add_le_add_right h 1
  omega
lemma Zbr {n k:ℕ} (hn:0 < n)
    (hkn:k≤ n) (hk:2≤ k)
    (hsmall:∀ p,p.Prime→ p∣n.choose k→ p≤ k):
    (n.choose k)^3≤ n^(2*k):=by
  have hcpos:0 < n.choose k:=Nat.choose_pos hkn
  have hsub:(n.choose k).primeFactors⊆(k+1).primesBelow:=by
    intro p hp
    have hprime:=Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_iff.mpr (hsmall p hprime (Nat.dvd_of_mem_primeFactors hp)),hprime⟩
  have he:3*(n.choose k).primeFactors.card≤2*k:=
    (Nat.mul_le_mul_left 3 (Finset.card_le_card hsub)).trans
      (Zxu hk)
  have hprod:n.choose k≤ n^(n.choose k).primeFactors.card:=by
    calc
      n.choose k=∏ p∈(n.choose k).primeFactors,p^(n.choose k).factorization p:=
        Nat.prod_primeFactors_pow_factorization hcpos.ne'
      _≤∏ _p∈(n.choose k).primeFactors,n:=
        Finset.prod_le_prod' fun _ _=> Nat.pow_factorization_choose_le hn
      _=_:=Finset.prod_const n
  calc
    (n.choose k)^3≤(n^(n.choose k).primeFactors.card)^3:=Nat.pow_le_pow_left hprod 3
    _=n^(3*(n.choose k).primeFactors.card):=by rw [← pow_mul,Nat.mul_comm]
    _≤_:=Nat.pow_le_pow_right (by omega) he
lemma Zik {u v k:ℕ} (_hu:1≤ u)
    (hku:u+k=v+1):prodI u v=k.factorial*v.choose k:=by
  have hlen:v+1-u=k:=by omega
  have hend:u+k-1=v:=by omega
  unfold prodI
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.prod_Ico_eq_prod_range,
    hlen,← Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_factorial_mul_choose',hend]
lemma Zil {u v k:ℕ} (hku:u+k=v+1):
    u^k≤ prodI u v:=by
  have hlen:v+1-u=k:=by omega
  calc
    u^k=∏ _n∈Finset.Icc u v,u:=by simp [hlen]
    _≤_:=Finset.prod_le_prod' fun n hn=> (Finset.mem_Icc.mp hn).1
theorem Zih {u v k:ℕ} (hu:1≤ u) (hk:2≤ k)
    (hku:u+k=v+1) (hv:v≤2*u) (hlarge:4*k^3 < u):
    k < topP u v:=by
  by_contra h
  have hQ:topP u v≤ k:=by omega
  have hkn:k≤ v:=by omega
  have hvpos:0 < v:=by omega
  have hprod:=Zik hu hku
  have hchoose:v.choose k∣prodI u v:=by
    rw [hprod]
    exact dvd_mul_left _ _
  have hsmall:∀ p,p.Prime→ p∣v.choose k→ p≤ k:=by
    intro p hp hpc
    exact (Zqd (Zim hu).ne' hp
      (hpc.trans hchoose)).trans hQ
  have hc:=Zbr hvpos hkn hk hsmall
  have hl:u^k≤ k^k*v.choose k:=by
    calc
      u^k≤ prodI u v:=Zil hku
      _=k.factorial*v.choose k:=hprod
      _≤_:=Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
  have hpower:(u^3)^k≤(k^3*v^2)^k:=by
    calc
      (u^3)^k=(u^k)^3:=by rw [← pow_mul,← pow_mul,Nat.mul_comm 3 k]
      _≤(k^k*v.choose k)^3:=Nat.pow_le_pow_left hl 3
      _=(k^3)^k*(v.choose k)^3:=by
        rw [mul_pow]
        congr 1
        rw [← pow_mul,← pow_mul,Nat.mul_comm k 3]
      _≤(k^3)^k*(v^2)^k:=by
        exact Nat.mul_le_mul_left _ (by simpa only [pow_mul] using hc)
      _=_:=(mul_pow _ _ _).symm
  have hbase:u^3≤ k^3*v^2:=
    (Nat.pow_le_pow_iff_left (by omega:k ≠ 0)).mp hpower
  have hv2:=Nat.pow_le_pow_left hv 2
  have hmul:=Nat.mul_le_mul_left (k^3) hv2
  have hbound:u^2*u≤ u^2*(4*k^3):=by nlinarith
  have hstrict:=Nat.mul_lt_mul_of_pos_left hlarge (pow_pos (by omega:0 < u) 2)
  exact (not_lt_of_ge hbound) hstrict
end E38
end
section
open Filter
namespace E38
lemma Zjs {v k:ℕ} (hv:0 < v) (hkv:k≤ v)
    (hsmall:∀ p,p.Prime→ p∣v.choose k→ p≤ k):
    Real.log (v.choose k:ℝ)≤ Nat.primeCounting k*Real.log (v:ℝ):=by
  have hc:=Nat.choose_pos hkv
  have hsub:(v.choose k).primeFactors⊆(k+1).primesBelow:=by
    intro p hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_iff.mpr
      (hsmall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hcard:(v.choose k).primeFactors.card≤ Nat.primeCounting k:=by
    have h:=Finset.card_le_card hsub
    simpa only [Nat.primesBelow_card_eq_primeCounting',Nat.primeCounting] using h
  have hprod:v.choose k≤ v^Nat.primeCounting k:=by
    calc
      v.choose k=∏ p∈(v.choose k).primeFactors,p^(v.choose k).factorization p:=
        Nat.prod_primeFactors_pow_factorization hc.ne'
      _≤∏ _p∈(v.choose k).primeFactors,v:=
        Finset.prod_le_prod' fun _ _=> Nat.pow_factorization_choose_le hv
      _=v^(v.choose k).primeFactors.card:=Finset.prod_const v
      _≤ v^Nat.primeCounting k:=Nat.pow_le_pow_right hv hcard
  calc
    Real.log (v.choose k:ℝ)≤ Real.log ((v:ℝ)^Nat.primeCounting k):=by
      apply Real.log_le_log (by exact_mod_cast hc)
      exact_mod_cast hprod
    _=_:=by rw [Real.log_pow]
lemma Zjq {v k:ℕ} (hk:4≤ k) (hkv:2*k≤ v):
    (k:ℝ)*Real.log 4-Real.log k < Real.log (v.choose k:ℝ):=by
  have hp:=Nat.four_pow_lt_mul_centralBinom k hk
  have hm:Nat.centralBinom k≤ v.choose k:=
    Nat.choose_mono k hkv
  have hlt:(4:ℝ)^k < (k:ℝ)*v.choose k:=by
    exact_mod_cast hp.trans_le (Nat.mul_le_mul_left k hm)
  have hc:0 < v.choose k:=Nat.choose_pos (by omega)
  have hlog:=Real.log_lt_log (by positivity:(0:ℝ) < 4^k) hlt
  rw [Real.log_pow,Real.log_mul (by exact_mod_cast (by omega:k ≠ 0))
    (by exact_mod_cast hc.ne')] at hlog
  linarith
lemma Zjr {u v k:ℕ} (hu:1≤ u) (hk:1≤ k)
    (hku:u+k=v+1):
    (k:ℝ)*(Real.log (u:ℝ)-Real.log k)≤ Real.log (v.choose k:ℝ):=by
  have hc:0 < v.choose k:=Nat.choose_pos (by omega)
  have hl:u^k≤ k^k*v.choose k:=by
    calc
      u^k≤ prodI u v:=Zil hku
      _=k.factorial*v.choose k:=Zik hu hku
      _≤_:=Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
  have hlog:=Real.log_le_log (by exact_mod_cast (pow_pos (by omega:0 < u) k))
    (show ((u^k:ℕ):ℝ)≤((k^k*v.choose k:ℕ):ℝ) by exact_mod_cast hl)
  simp only [Nat.cast_pow,Nat.cast_mul] at hlog
  rw [Real.log_mul (pow_ne_zero k (by exact_mod_cast (by omega:k ≠ 0)))
    (by exact_mod_cast hc.ne'),Real.log_pow,Real.log_pow] at hlog
  linarith
lemma Zii {u v k:ℕ} (hu:1≤ u) (hk:4≤ k)
    (hku:u+k=v+1) (hkv:2*k≤ v)
    (hcount:(Nat.primeCounting k:ℝ)≤(57/50:ℝ)*((k:ℝ)/Real.log k))
    (hlog:100≤ Real.log (k:ℝ)) (hsmall:Real.log (k:ℝ)≤(k:ℝ)/100):
    k < topP u v:=by
  by_contra hnot
  have hQ:topP u v≤ k:=by omega
  have hv:0 < v:=by omega
  have hkR:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
  have ht:0 < Real.log (k:ℝ):=by linarith
  have hL:0 < Real.log (v:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < v))
  have hchoose:v.choose k∣prodI u v:=by
    rw [Zik hu hku]
    exact dvd_mul_left _ _
  have hupper:=Zjs hv (by omega:k≤ v)
    (fun p hp hpc=> (Zqd (Zim hu).ne' hp
      (hpc.trans hchoose)).trans hQ)
  have hcountMul:(Nat.primeCounting k:ℝ)*Real.log k≤(57/50:ℝ)*k:=by
    apply (le_div_iff₀ ht).mp
    simpa only [mul_div_assoc] using hcount
  have hlog2lo:(2/3:ℝ) < Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hlog2hi:Real.log 2 < 1:=by linarith [Real.log_two_lt_d9]
  have hlog16:Real.log (16:ℝ)=4*Real.log 2:=by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
  by_cases hvsmall:v≤16*k
  · have hLupper:Real.log (v:ℝ)≤ Real.log k+4:=by
      have h:=Real.log_le_log (by exact_mod_cast hv:(0:ℝ) < v)
        (show (v:ℝ)≤16*k by exact_mod_cast hvsmall)
      rw [Real.log_mul (by norm_num) hkR.ne',hlog16] at h
      linarith
    have hcount100:100*(Nat.primeCounting k:ℝ)≤(57/50:ℝ)*k:=by
      have h:=mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (Nat.primeCounting k):(0:ℝ)≤_)
      nlinarith
    have hLcount:=mul_le_mul_of_nonneg_left hLupper
      (Nat.cast_nonneg (Nat.primeCounting k):(0:ℝ)≤_)
    have hupper':Real.log (v.choose k:ℝ)≤(6/5:ℝ)*k:=by
      nlinarith
    have hlower:=Zjq hk hkv
    have hlog4:(4/3:ℝ) < Real.log 4:=by rw [Real.log_four_eq]; linarith
    have h:=mul_lt_mul_of_pos_left hlog4 hkR
    nlinarith
  · have hLlower:Real.log k+4*Real.log 2≤ Real.log (v:ℝ):=by
      have h:=Real.log_le_log (by positivity:(0:ℝ) < 16*k)
        (show (16:ℝ)*k≤ v by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hvsmall)))
      rw [Real.log_mul (by norm_num) hkR.ne',hlog16] at h
      linarith
    have huR:(0:ℝ) < u:=by exact_mod_cast (by omega:0 < u)
    have hLu:Real.log (v:ℝ)-Real.log 2≤ Real.log (u:ℝ):=by
      have h:=Real.log_le_log (by exact_mod_cast hv:(0:ℝ) < v)
        (show (v:ℝ)≤2*u by exact_mod_cast (by omega:v≤2*u))
      rw [Real.log_mul (by norm_num) huR.ne'] at h
      linarith
    have hlower:=Zjr hu (by omega) hku
    have hlu:=mul_le_mul_of_nonneg_left hLu hkR.le
    have hboth:(k:ℝ)*(Real.log v-Real.log 2-Real.log k) ≤
        Nat.primeCounting k*Real.log v:=by nlinarith
    have hbad:Real.log k*(Real.log v-Real.log 2-Real.log k) ≤
        (57/50:ℝ)*Real.log v:=by
      apply le_of_mul_le_mul_left _ hkR
      have h₁:=mul_le_mul_of_nonneg_right hboth ht.le
      have h₂:=mul_le_mul_of_nonneg_right hcountMul hL.le
      nlinarith
    have hprod:=mul_nonneg (show 0≤ Real.log (k:ℝ)-(57/50:ℝ) by linarith)
      (sub_nonneg.mpr hLlower)
    have htwo:=mul_le_mul_of_nonneg_left hlog2lo.le ht.le
    nlinarith
theorem Zg1:∃ u₀:ℕ,∀ u v k:ℕ,
    u₀≤ u→1≤ u→2≤ k→ u+k=v+1→2*k≤ v →
      k < topP u v:=by
  have hlogsmall:=tendsto_natCast_atTop_atTop.eventually
    (Real.isLittleO_log_id_atTop.bound (by norm_num:(0:ℝ) < 1/100))
  have hloglarge:=(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (100:ℝ))
  have hall:∀ᶠ k:ℕ in atTop,4≤ k ∧
      (Nat.primeCounting k:ℝ)≤(57/50:ℝ)*((k:ℝ)/Real.log k) ∧
      100≤ Real.log (k:ℝ)∧Real.log (k:ℝ)≤(k:ℝ)/100:=by
    filter_upwards [eventually_ge_atTop 4,Zf6,
      hloglarge,hlogsmall] with k hk hc hl hs
    change 100≤ Real.log (k:ℝ) at hl
    refine ⟨hk,hc.2,hl,?_⟩
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,
      abs_of_nonneg (by linarith:0≤ Real.log (k:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg k:(0:ℝ)≤ k),one_div_mul_eq_div] using hs
  obtain ⟨k₀,hk₀⟩:=Filter.eventually_atTop.mp hall
  refine ⟨4*k₀^3+1,?_⟩
  intro u v k hu₀ hu hk hku hkv
  by_cases hkk:k₀≤ k
  · obtain ⟨hk4,hc,hl,hs⟩:=hk₀ k hkk
    exact Zii hu hk4 hku hkv hc hl hs
  · apply Zih hu hk hku (by omega)
    have hpow:=Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_not_ge hkk)) 3
    omega
theorem Zft:∃ u₀:ℕ,∀ u v:ℕ,
    u₀≤ u→ BadInt u v→∃ a∈Finset.Icc u v,
      topP u v^2∣a∧maxP a=topP u v:=by
  obtain ⟨u₀,hu₀⟩:=Zg1
  refine ⟨u₀,?_⟩
  intro u v hu hbad
  apply hbad.Zgi
  by_cases heq:u=v
  · have hQ:=Zoh (prodI u v)
    change v-u < maxP (prodI u v)
    omega
  · have huv:=hbad.2.1
    have hratio:=hbad.Zsp
    have hlt:=hu₀ u v (v-u+1) hu hbad.1 (by omega) (by omega) (by omega)
    omega
end E38
end
section
open scoped BigOperators Function
namespace E38
lemma Zsa
    {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (modulus:I→ℕ) [∀ i,NeZero (modulus i)]
    (hcoprime:Pairwise (Nat.Coprime on modulus))
    (vanishing:∀ i,Finset (ZMod (modulus i))) (m₀ N:ℕ)
    (hproduct:∀ i j,modulus i*modulus j≤ N)
    (hnonempty:∀ i,(vanishing i).Nonempty)
    (hproper:∀ i,(vanishing i).card < modulus i):
    ((Zs6 vanishing m₀ N).card:ℝ) ≤
      ((N:ℝ)+N)/∑ i,Zsk modulus vanishing i:=by
  classical
  let family:=(Finset.univ:Finset I).image (fun i=> ({i}:Finset I))
  have hfamily:∀ T:Ztd family,∃ i:I,T.1={i}:=by
    intro T
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp T.2
    exact ⟨i,hi.symm⟩
  have hnon:Nonempty (Ztd family):=by
    let i:I:=Classical.arbitrary I
    exact ⟨⟨{i},Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩⟩
  have hprod:∀ T U:Ztd family,
      (∏ i∈T.1,modulus i)*(∏ i∈U.1,modulus i)≤ N:=by
    intro T U
    obtain ⟨i,hi⟩:=hfamily T
    obtain ⟨j,hj⟩:=hfamily U
    simpa only [hi,hj,Finset.prod_singleton] using hproduct i j
  have h:=Zs9 modulus hcoprime vanishing
    family m₀ N hnon hprod hnonempty hproper
  have hsum:(∑ T:Ztd family,∏ i∈T.1,
      Zsk modulus vanishing i)=∑ i,Zsk modulus vanishing i:=by
    rw [Finset.sum_coe_sort family
      (fun T:Finset I=> ∏ i∈T,Zsk modulus vanishing i)]
    dsimp [family]
    rw [Finset.sum_image]
    · simp
    · intro i _ j _ h
      simpa only [Finset.singleton_inj] using h
  rwa [hsum] at h
noncomputable def Zhs (q H:ℕ):Finset (ZMod q):=by
  classical
  exact (Finset.range H).image fun j:ℕ=> -(j:ZMod q)
lemma Zht {q H:ℕ} (hH:H≤ q):
    (Zhs q H).card=H:=by
  classical
  calc
    (Zhs q H).card=(Finset.range H).card:=by
      unfold Zhs
      apply Finset.card_image_of_injOn
      intro i hi j hj hij
      have heq:(i:ZMod q)=(j:ZMod q):=neg_injective hij
      have hmod:=congrArg ZMod.val heq
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ((Finset.mem_range.mp hi).trans_le hH),
        Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le hH)] using hmod
    _=H:=Finset.card_range H
def Zv6 (N H T:ℕ):Finset ℕ:=
  (Finset.Icc 1 N).filter fun n=> ∀ j∈Finset.range H,maxP (n+j)≤ T
theorem Zv7 {N H T:ℕ}
    (hT:2≤ T) (hH:0 < H) (hHT:H≤ T) (hN:N≤4*T^2)
    (hcount:((T:ℝ)/Real.log T)/10≤((bandP T).card:ℝ)):
    ((Zv6 N H T).card:ℝ)≤160*(T:ℝ)^2*Real.log T/H:=by
  classical
  let Q:=bandP T
  have hqprime (q:Q):q.1.Prime:=(Finset.mem_filter.mp q.2).2
  have hqlo (q:Q):T < q.1:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp q.2).1).1
  have hqhi (q:Q):q.1≤2*T:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp q.2).1).2
  have hTR:(0:ℝ) < T:=by exact_mod_cast (by omega:0 < T)
  have hHR:(0:ℝ) < H:=by exact_mod_cast hH
  have hlog:0 < Real.log (T:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < T))
  have hQpos:0 < Q.card:=by
    have h:(0:ℝ) < (Q.card:ℝ):=
      lt_of_lt_of_le (by positivity:(0:ℝ) < ((T:ℝ)/Real.log T)/10) hcount
    exact_mod_cast h
  let:Nonempty Q:=(Finset.card_pos.mp hQpos).coe_sort
  let:∀ q:Q,NeZero q.1:=fun q=> ⟨(hqprime q).ne_zero⟩
  let vanish:∀ q:Q,Finset (ZMod q.1):=fun q=> Zhs q.1 H
  have hcoprime:Pairwise (Nat.Coprime on fun q:Q=> q.1):=by
    intro q r hqr
    exact (Nat.coprime_primes (hqprime q) (hqprime r)).mpr (Subtype.coe_ne_coe.mpr hqr)
  have hvcard (q:Q):(vanish q).card=H:=
    Zht (hHT.trans (hqlo q).le)
  have hsieve:=Zsa
    (fun q:Q=> q.1) hcoprime vanish 0 (4*T^2)
    (fun q r=> (Nat.mul_le_mul (hqhi q) (hqhi r)).trans_eq (by ring))
    (fun q=> Finset.card_pos.mp (by rw [hvcard q]; exact hH))
    (fun q=> by rw [hvcard q]; exact hHT.trans_lt (hqlo q))
  have hsubset:Zv6 N H T⊆Zs6 vanish 0 (4*T^2):=by
    intro n hn
    obtain ⟨hnrange,hnsmooth⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩:=Finset.mem_Icc.mp hnrange
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    intro q hres
    obtain ⟨j,hj,heq⟩:=Finset.mem_image.mp hres
    have hzero:((n+j:ℕ):ZMod q.1)=0:=by
      rw [Nat.cast_add,← heq]
      exact neg_add_cancel _
    have hdiv:=(ZMod.natCast_eq_zero_iff (n+j) q.1).mp hzero
    have hle:=(Zqd (by omega:n+j ≠ 0) (hqprime q) hdiv).trans
      (hnsmooth j hj)
    exact (not_le_of_gt (hqlo q)) hle
  have hsum:(H:ℝ)/(20*Real.log T) ≤
      ∑ q:Q,Zsk (fun q:Q=> q.1) vanish q:=by
    have hterm (q:Q):(H:ℝ)/(2*T) ≤
        Zsk (fun q:Q=> q.1) vanish q:=by
      unfold Zsk
      rw [hvcard q]
      apply div_le_div_of_nonneg_left hHR.le
      · exact_mod_cast Nat.sub_pos_of_lt (hHT.trans_lt (hqlo q))
      · exact_mod_cast (Nat.sub_le q.1 H).trans (hqhi q)
    calc
      (H:ℝ)/(20*Real.log T) =
          (((T:ℝ)/Real.log T)/10)*((H:ℝ)/(2*T)):=by
        field_simp
        ring
      _≤(Q.card:ℝ)*((H:ℝ)/(2*T)):=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _=∑ _q:Q,(H:ℝ)/(2*T):=by simp
      _≤_:=Finset.sum_le_sum fun q _=> hterm q
  calc
    ((Zv6 N H T).card:ℝ) ≤
        (Zs6 vanish 0 (4*T^2)).card:=by
      exact_mod_cast Finset.card_le_card hsubset
    _≤_:=hsieve
    _≤(((4*T^2:ℕ):ℝ)+(4*T^2:ℕ))/((H:ℝ)/(20*Real.log T)):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsum
    _=_:=by push_cast; field_simp; ring
theorem Zgw:∃ T₀:ℕ,∀ T≥T₀,
    ∀ N H:ℕ,0 < H→ H≤ T→ N≤4*T^2 →
      ((Zv6 N H T).card:ℝ)≤160*(T:ℝ)^2*Real.log T/H:=by
  obtain ⟨T₁,hT₁⟩:=Filter.eventually_atTop.mp Zeu
  refine ⟨max 2 T₁,?_⟩
  intro T hT N H hH hHT hN
  exact Zv7 ((le_max_left _ _).trans hT) hH hHT hN
    (hT₁ T ((le_max_right _ _).trans hT)).1
noncomputable def Zks (N H:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 N).filter fun n=> ∃ u v:ℕ,
    BadInt u v∧u≤ n∧n≤ v∧2*H≤ v-u+1
lemma Zkt {u₀ N H T:ℕ}
    (hanchor:∀ u v:ℕ,u₀≤ u→ BadInt u v →
      ∃ a∈Finset.Icc u v,topP u v^2∣a ∧
        maxP a=topP u v)
    (hH:0 < H) (hNT:2*N≤ T^2):
    (Zks N H).card≤2*u₀+2*(Zv6 N H T).card:=by
  classical
  let S:=Zv6 N H T
  have hsub:Zks N H⊆Finset.Icc 1 (2*u₀) ∪
      (S ∪ S.image (fun a=> a+H-1)):=by
    intro n hn
    obtain ⟨hnrange,u,v,hbad,hun,hnv,hlen⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩:=Finset.mem_Icc.mp hnrange
    by_cases hnsmall:n≤2*u₀
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1,hnsmall⟩)
    have hratio:=hbad.Zsp
    have hu₀:u₀≤ u:=by omega
    obtain ⟨a,ha,hdiv,_⟩:=hanchor u v hu₀ hbad
    obtain ⟨hua,hav⟩:=Finset.mem_Icc.mp ha
    have hapos:0 < a:=by have:=hbad.1; omega
    have hQsq:topP u v^2≤ T^2:=
      (Nat.le_of_dvd hapos hdiv).trans (by omega)
    have hQT:topP u v≤ T:=(Nat.pow_le_pow_iff_left (by decide:2 ≠ 0)).mp hQsq
    have hsmooth:∀ m∈Finset.Icc u v,maxP m≤ T:=by
      intro m hm
      exact (Zja (Zim hbad.1).ne'
        (Zdo hm)).trans hQT
    apply Finset.mem_union_right
    by_cases hright:n+H-1≤ v
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,?_⟩
      intro j hj
      have hjH:=Finset.mem_range.mp hj
      exact hsmooth (n+j) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨n+1-H,?_,by omega⟩
      apply Finset.mem_filter.mpr
      have hleft:u≤ n+1-H:=by omega
      refine ⟨Finset.mem_Icc.mpr ⟨by have:=hbad.1; omega,by omega⟩,?_⟩
      intro j hj
      have hjH:=Finset.mem_range.mp hj
      exact hsmooth (n+1-H+j) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  calc
    (Zks N H).card ≤
        (Finset.Icc 1 (2*u₀) ∪ (S ∪ S.image (fun a=> a+H-1))).card:=
      Finset.card_le_card hsub
    _≤(Finset.Icc 1 (2*u₀)).card+(S ∪ S.image (fun a=> a+H-1)).card:=
      Finset.card_union_le _ _
    _≤(Finset.Icc 1 (2*u₀)).card+(S.card+(S.image (fun a=> a+H-1)).card):=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _≤2*u₀+(S.card+S.card):=by
      have himage:(S.image (fun a=> a+H-1)).card≤ S.card:=Finset.card_image_le
      simp only [Nat.card_Icc] at *
      omega
    _=_:=by dsimp [S]; omega
theorem Zgq:∃ E T₀:ℕ,∀ T≥T₀,
    ∀ N H:ℕ,0 < H→ H≤ T→2*N≤ T^2 →
      ((Zks N H).card:ℝ) ≤
        E+320*(T:ℝ)^2*Real.log T/H:=by
  obtain ⟨u₀,hanchor⟩:=Zft
  obtain ⟨T₀,hT₀⟩:=Zgw
  refine ⟨2*u₀,T₀,?_⟩
  intro T hT N H hH hHT hNT
  have h₁:=Zkt hanchor hH hNT
  have h₂:=hT₀ T hT N H hH hHT (by omega)
  have h₁R:((Zks N H).card:ℝ) ≤
      (2*u₀:ℕ)+2*((Zv6 N H T).card:ℝ):=by exact_mod_cast h₁
  calc
    _≤_:=h₁R
    _≤((2*u₀:ℕ):ℝ)+2*(160*(T:ℝ)^2*Real.log T/H):=by gcongr
    _=_:=by ring
theorem Zg4:∃ E N₀:ℕ,∀ N≥N₀,
    ∀ H:ℕ,0 < H→ H^2≤2*N →
      ((Zks N H).card:ℝ)≤ E+7680*(N:ℝ)*Real.log N/H:=by
  obtain ⟨E,T₀,hbound⟩:=Zgq
  refine ⟨E,max 2 (T₀^2),?_⟩
  intro N hN H hH hHN
  have hN2:2≤ N:=(le_max_left _ _).trans hN
  have hT₀:T₀^2≤2*N:=((le_max_right _ _).trans hN).trans (by omega)
  let T:=Nat.sqrt (2*N)+1
  have hT:T₀≤ T:=(Nat.le_sqrt'.mpr hT₀).trans (by dsimp [T]; omega)
  have hHT:H≤ T:=(Nat.le_sqrt'.mpr hHN).trans (by dsimp [T]; omega)
  have hNT:2*N≤ T^2:=(Nat.succ_le_succ_sqrt' (2*N)).trans' (by omega)
  have hsq:T^2≤8*N:=by
    have h₁:=Nat.sqrt_le' (2*N)
    have h₂:=Nat.sqrt_le_self (2*N)
    dsimp [T]
    nlinarith
  have hTN:T≤4*N:=by
    have h:=Nat.sqrt_le_self (2*N)
    dsimp [T]
    omega
  have hlogN:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  have hlogT:0≤ Real.log (T:ℝ):=Real.log_nonneg (by
    exact_mod_cast (show 1≤ T by dsimp [T]; omega))
  have hlog:Real.log (T:ℝ)≤3*Real.log N:=by
    have h:=Real.log_le_log (by exact_mod_cast (show 0 < T by dsimp [T]; omega))
      (show (T:ℝ)≤4*N by exact_mod_cast hTN)
    have h₂:Real.log 2≤ Real.log (N:ℝ):=Real.log_le_log (by norm_num)
      (by exact_mod_cast hN2)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega:N ≠ 0)),Real.log_four_eq] at h
    linarith
  have hsqR:(T:ℝ)^2≤8*N:=by exact_mod_cast hsq
  have h:=hbound T hT N H hH hHT hNT
  calc
    _≤ E+320*(T:ℝ)^2*Real.log T/H:=h
    _≤ E+320*(8*N:ℝ)*(3*Real.log N)/H:=by gcongr
    _=_:=by ring
end E38
end
section
open scoped BigOperators Function
namespace E38
noncomputable def Zyw {q:ℕ} (c:(ZMod q)ˣ) (H:ℕ):Finset (ZMod q):=by
  classical
  exact (Zhs q H).image fun r=> (↑c⁻¹:ZMod q)*r
lemma Zyx {q H:ℕ} (c:(ZMod q)ˣ) (hH:H≤ q):
    (Zyw c H).card=H:=by
  classical
  calc
    (Zyw c H).card=(Zhs q H).card:=by
      unfold Zyw
      apply Finset.card_image_of_injOn
      intro r _ s _ h
      have h':=congrArg (fun a:ZMod q=> (c:ZMod q)*a) h
      simpa only [← mul_assoc,Units.mul_inv,one_mul] using h'
    _=H:=Zht hH
lemma Zlt {q H n:ℕ} (c:(ZMod q)ˣ):
    (n:ZMod q)∈Zyw c H ↔
      ∃ j∈Finset.range H,(c:ZMod q)*n+j=0:=by
  classical
  constructor
  · intro hn
    obtain ⟨r,hr,hrn⟩:=Finset.mem_image.mp hn
    obtain ⟨j,hj,hjr⟩:=Finset.mem_image.mp hr
    refine ⟨j,hj,?_⟩
    rw [← hrn,← hjr,← mul_assoc,Units.mul_inv,one_mul,neg_add_cancel]
  · rintro ⟨j,hj,hz⟩
    apply Finset.mem_image.mpr
    refine ⟨-(j:ZMod q),Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    have heq:-(j:ZMod q)=(c:ZMod q)*n:=(eq_neg_of_add_eq_zero_left hz).symm
    rw [heq,← mul_assoc,Units.inv_mul,one_mul]
theorem Ze4 {P k H:ℕ}
    (hP:2≤ P) (hk:0 < k) (hH:0 < H) (hHP:H≤ P)
    (hcount:((P:ℝ)/Real.log P)/10≤((bandP P).card:ℝ))
    (hkP:20*(k:ℝ)*Real.log P≤ P)
    (m₀ N:ℕ) (hpower:(2*P)^(2*k)≤ N)
    (vanish:∀ q:bandP P,Finset (ZMod q.1))
    (hvanish:∀ q,(vanish q).card=H):
    letI:∀ q:bandP P,NeZero q.1:=
      fun q=> ⟨(Finset.mem_filter.mp q.2).2.ne_zero⟩
    ((Zs6 vanish m₀ N).card:ℝ) ≤
      ((N:ℝ)+N)/(((H:ℝ)/(40*k*Real.log P))^k):=by
  classical
  let:∀ q:bandP P,NeZero q.1:=
    fun q=> ⟨(Finset.mem_filter.mp q.2).2.ne_zero⟩
  have hPR:(0:ℝ) < P:=by exact_mod_cast (by omega:0 < P)
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hlog:0 < Real.log (P:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hcard:2*k≤ Fintype.card (bandP P):=by
    have h:(2*k:ℝ)≤((P:ℝ)/Real.log P)/10:=by
      rw [div_div]
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have h':=h.trans hcount
    simpa only [Fintype.card_coe] using (show 2*k≤(bandP P).card by exact_mod_cast h')
  have hcoprime:Pairwise (Nat.Coprime on fun q:bandP P=> q.1):=by
    intro q r hqr
    exact (Nat.coprime_primes (Finset.mem_filter.mp q.2).2 (Finset.mem_filter.mp r.2).2).mpr
      (Subtype.coe_ne_coe.mpr hqr)
  have hsieve:=Zsb (fun q:bandP P=> q.1)
    hcoprime vanish hk hH (by omega:0 < 2*P) hcard
    (fun q=> (Finset.mem_Ioc.mp (Finset.mem_filter.mp q.2).1).2) hvanish
    (fun q=> hHP.trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp q.2).1).1)
    m₀ N hpower
  have hdenom:(H:ℝ)/(40*k*Real.log P) ≤
      (Fintype.card (bandP P):ℝ)*H/(2*k*(2*P:ℕ)):=by
    calc
      (H:ℝ)/(40*k*Real.log P) =
          (((P:ℝ)/Real.log P)/10)*H/(2*k*(2*P:ℕ)):=by
        push_cast
        field_simp
        ring
      _≤_:=by simp only [Fintype.card_coe]; gcongr
  exact hsieve.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hdenom k))
theorem Zgm:∃ P₀:ℕ,∀ P≥P₀,
    ∀ k H:ℕ,0 < k→0 < H→ H≤ P→20*(k:ℝ)*Real.log P≤ P →
    ∀ m₀ N:ℕ,(2*P)^(2*k)≤ N →
    ∀ c:∀ q:bandP P,(ZMod q.1)ˣ,
    letI:∀ q:bandP P,NeZero q.1:=
      fun q=> ⟨(Finset.mem_filter.mp q.2).2.ne_zero⟩
    ((Zs6 (fun q=> Zyw (c q) H) m₀ N).card:ℝ) ≤
      ((N:ℝ)+N)/(((H:ℝ)/(40*k*Real.log P))^k):=by
  obtain ⟨P₁,hP₁⟩:=Filter.eventually_atTop.mp Zeu
  refine ⟨max 2 P₁,?_⟩
  intro P hP k H hk hH hHP hkP m₀ N hpower c
  exact Ze4 ((le_max_left _ _).trans hP) hk hH hHP
    (hP₁ P ((le_max_right _ _).trans hP)).1 hkP m₀ N hpower _
    (fun q=> Zyx (c q) (hHP.trans
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp q.2).1).1.le))
end E38
end
section
namespace E38
theorem Zgd {p M:ℕ} (hp:256≤ p)
    (hM:(2*p)^20≤ M) (hsize:10*Real.log (M:ℝ)≤ p):
    ∃ k:ℕ,0 < k∧(2*p)^(2*k)≤ M ∧
      20*(k:ℝ)*Real.log p≤ p ∧
      (2/5:ℝ)*Real.log M/Real.log p≤ k ∧
      (k:ℝ)≤ Real.log M/(2*Real.log (2*p:ℕ)):=by
  have hpR:(0:ℝ) < p:=by exact_mod_cast (by omega:0 < p)
  have hMpos:0 < M:=lt_of_lt_of_le (pow_pos (by omega:0 < 2*p) 20) hM
  have hMR:(0:ℝ) < M:=by exact_mod_cast hMpos
  have hlogp:0 < Real.log (p:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < p))
  have hlogq:0 < Real.log (2*p:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < 2*p))
  have hlogpq:Real.log (p:ℝ)≤ Real.log (2*p:ℕ):=
    Real.log_le_log hpR (by exact_mod_cast (by omega:p≤2*p))
  have hlogqp:Real.log (2*p:ℕ)≤(9/8:ℝ)*Real.log p:=by
    have h:=Real.log_le_log (by norm_num:(0:ℝ) < 256)
      (show (256:ℝ)≤ p by exact_mod_cast hp)
    have h256:Real.log (256:ℝ)=8*Real.log 2:=by
      rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow]
      norm_num
    rw [h256] at h
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hpR.ne']
    linarith
  have hlogM:20*Real.log (2*p:ℕ)≤ Real.log (M:ℝ):=by
    have h:=Real.log_le_log (by positivity:(0:ℝ) < ((2*p:ℕ):ℝ)^20)
      (show (((2*p:ℕ):ℝ)^20)≤ M by exact_mod_cast hM)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  let t:=Real.log (M:ℝ)/(2*Real.log (2*p:ℕ))
  let k:=⌊t⌋₊
  have ht:10≤ t:=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have ht0:0≤ t:=by linarith
  have hkt:(k:ℝ)≤ t:=Nat.floor_le ht0
  have htk:t < (k:ℝ)+1:=Nat.lt_floor_add_one t
  have hk:0 < k:=by
    have hkR:(0:ℝ) < k:=by linarith
    exact_mod_cast hkR
  have hklog:(k:ℝ)*(2*Real.log (2*p:ℕ))≤ Real.log M:=
    (le_div_iff₀ (by positivity)).mp hkt
  refine ⟨k,hk,?_,?_,?_,hkt⟩
  · have hR:(((2*p)^(2*k):ℕ):ℝ)≤ M:=by
      apply (Real.log_le_log_iff
        (by exact_mod_cast (pow_pos (by omega:0 < 2*p) (2*k))) hMR).mp
      rw [Nat.cast_pow,Real.log_pow]
      push_cast
      push_cast at hklog
      nlinarith
    exact_mod_cast hR
  · have h:=mul_le_mul_of_nonneg_left hlogpq (show (0:ℝ)≤ k by positivity)
    nlinarith
  · have hktlower:(9/10:ℝ)*t≤ k:=by linarith
    have hmul:=mul_le_mul_of_nonneg_right hktlower
      (show 0≤2*Real.log (2*p:ℕ) by positivity)
    have hcancel:t*(2*Real.log (2*p:ℕ))=Real.log M:=
      div_mul_cancel₀ _ (by positivity)
    have hcompare:=mul_le_mul_of_nonneg_left hlogqp (show (0:ℝ)≤ k by positivity)
    apply (div_le_iff₀ hlogp).mpr
    nlinarith
end E38
end
section
namespace E38
lemma Zqo {k:ℕ} {f g:Fin k→ℕ}
    (hf:∀ i,(f i).Prime) (hg:∀ i,(g i).Prime)
    (hd:(∏ i,f i)∣∏ i,g i):(∏ i,f i)=∏ i,g i:=by
  have hf0:(∏ i,f i) ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _=> (hf i).ne_zero
  have hg0:(∏ i,g i) ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _=> (hg i).ne_zero
  have hfl:(List.ofFn f).Perm (∏ i,f i).primeFactorsList:=
    Nat.primeFactorsList_unique List.prod_ofFn (List.forall_mem_ofFn_iff.mpr hf)
  have hgl:(List.ofFn g).Perm (∏ i,g i).primeFactorsList:=
    Nat.primeFactorsList_unique List.prod_ofFn (List.forall_mem_ofFn_iff.mpr hg)
  have hsub:=Nat.primeFactorsList_sublist_of_dvd hd hg0
  have hlen:(∏ i,f i).primeFactorsList.length=(∏ i,g i).primeFactorsList.length:=by
    have hfl':=hfl.length_eq
    have hgl':=hgl.length_eq
    simp only [List.length_ofFn] at hfl' hgl'
    exact hfl'.symm.trans hgl'
  have heq:=hsub.eq_of_length hlen
  have hprod:=congrArg List.prod heq
  simpa only [Nat.prod_primeFactorsList hf0,Nat.prod_primeFactorsList hg0] using hprod
lemma Zy4 {k b c:ℕ} {f g:Fin k→ℕ}
    (hb:0 < b) (hf:∀ i,(f i).Prime) (hg:∀ i,(g i).Prime)
    (hbc:maxP b≤ maxP c)
    (hgc:∀ i,maxP c < g i)
    (hprod:(∏ i,f i)*b=(∏ i,g i)*c):b=c:=by
  have hcop:Nat.Coprime (∏ i,g i) b:=by
    apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    apply (hg i).coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (hgc i)) ((Zqd hb.ne' (hg i) hd).trans hbc)
  have hd:(∏ i,g i)∣(∏ i,f i)*b:=by
    rw [hprod]
    exact dvd_mul_right _ _
  have hdiv:(∏ i,g i)∣∏ i,f i:=hcop.dvd_of_dvd_mul_right hd
  have heq:=Zqo hg hf hdiv
  rw [heq] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _=> (hf i).pos) hprod
theorem Zy5 {k b c:ℕ} {f g:Fin k→ℕ}
    (hb:0 < b) (hc:0 < c) (hf:∀ i,(f i).Prime) (hg:∀ i,(g i).Prime)
    (hfb:∀ i,maxP b < f i) (hgc:∀ i,maxP c < g i)
    (hprod:(∏ i,f i)*b=(∏ i,g i)*c):
    b=c∧(List.ofFn f).Perm (List.ofFn g):=by
  have hbc:b=c:=by
    rcases le_total (maxP b) (maxP c) with h | h
    · exact Zy4 hb hf hg h hgc hprod
    · exact (Zy4 hc hg hf h hfb hprod.symm).symm
  refine ⟨hbc,?_⟩
  have hfg:(∏ i,f i)=∏ i,g i:=by
    rw [hbc] at hprod
    exact Nat.eq_of_mul_eq_mul_right hc hprod
  exact (Nat.primeFactorsList_unique
    (by simpa only [List.prod_ofFn] using hfg) (List.forall_mem_ofFn_iff.mpr hf)).trans
    (Nat.primeFactorsList_unique List.prod_ofFn (List.forall_mem_ofFn_iff.mpr hg)).symm
end E38
end
section
open Filter
namespace E38
noncomputable def Zc9 (K p:ℕ):ℕ:=
  Nat.nth Nat.Prime (Nat.primeCounting' p/K)
lemma Zcb (K p:ℕ):(Zc9 K p).Prime:=Nat.prime_nth_prime _
lemma Zcc {K p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hcomp:Zc9 K p=Zc9 K q)
    (htag:Nat.primeCounting' p % K=Nat.primeCounting' q % K):p=q:=by
  have hdiv:=congrArg Nat.primeCounting' hcomp
  simp only [Zc9,Nat.primeCounting'_nth_eq] at hdiv
  have hindex:Nat.primeCounting' p=Nat.primeCounting' q:=by
    have hp':=Nat.mod_add_div (Nat.primeCounting' p) K
    have hq':=Nat.mod_add_div (Nat.primeCounting' q) K
    rw [htag,hdiv] at hp'
    exact hp'.symm.trans hq'
  have hpn:Nat.nth Nat.Prime (Nat.primeCounting' p)=p:=Nat.nth_count hp
  have hqn:Nat.nth Nat.Prime (Nat.primeCounting' q)=q:=Nat.nth_count hq
  rw [← hpn,← hqn,hindex]
lemma Zpm (n:ℕ):
    Nat.primeCounting n≤ Nat.primeCounting' n+1:=by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  split_ifs <;> omega
theorem Zgj:∃ n₀:ℕ,2≤ n₀∧∀ n≥n₀,
    ((n:ℝ)/Real.log n)/2≤ Nat.primeCounting' n ∧
      (Nat.primeCounting' n:ℝ)≤2*((n:ℝ)/Real.log n):=by
  have hlog:=Real.isLittleO_log_id_atTop.bound (by norm_num:(0:ℝ) < 1/10)
  have hlogNat:=tendsto_natCast_atTop_atTop.eventually hlog
  have hall:∀ᶠ n:ℕ in atTop,
      ((n:ℝ)/Real.log n)/2≤ Nat.primeCounting' n ∧
        (Nat.primeCounting' n:ℝ)≤2*((n:ℝ)/Real.log n):=by
    filter_upwards [Zf6,hlogNat,eventually_ge_atTop 2] with n hp hl hn
    have hL:0 < Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < n))
    have hl':Real.log (n:ℝ)≤(n:ℝ)/10:=by
      simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_pos hL,
        abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ)≤ n),one_div_mul_eq_div] using hl
    have hratio:10≤(n:ℝ)/Real.log n:=(le_div_iff₀ hL).mpr (by linarith)
    have hinc:(Nat.primeCounting n:ℝ)≤ Nat.primeCounting' n+1:=by
      exact_mod_cast Zpm n
    have hmono:(Nat.primeCounting' n:ℝ)≤ Nat.primeCounting n:=by
      exact_mod_cast Nat.monotone_primeCounting' (show n≤ n+1 by omega)
    constructor <;> linarith
  obtain ⟨n₁,hn₁⟩:=Filter.eventually_atTop.mp hall
  exact ⟨max 2 n₁,le_max_left _ _,fun n hn=> hn₁ n ((le_max_right _ _).trans hn)⟩
lemma Zvq
    {n₀:ℕ} (hn₀:2≤ n₀)
    (hbase:∀ n≥n₀,((n:ℝ)/Real.log n)/2≤ Nat.primeCounting' n ∧
      (Nat.primeCounting' n:ℝ)≤2*((n:ℝ)/Real.log n))
    {c n:ℕ} (hc:1≤ c) (hn:n₀≤ n) (hcn:c≤ n):
    (c:ℝ)*Nat.primeCounting' n≤8*Nat.primeCounting' (c*n) ∧
      (Nat.primeCounting' (c*n):ℝ)≤4*c*Nat.primeCounting' n:=by
  have hn2:2≤ n:=hn₀.trans hn
  have hnR:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
  have hcR:(0:ℝ) < c:=by exact_mod_cast (by omega:0 < c)
  have hL:0 < Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < n))
  have hnn:n≤ c*n:=Nat.le_mul_of_pos_left n (by omega)
  have hLC:0 < Real.log (c*n:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < c*n))
  have hloglo:Real.log (n:ℝ)≤ Real.log (c*n:ℕ):=
    Real.log_le_log hnR (by exact_mod_cast hnn)
  have hloghi:Real.log (c*n:ℕ)≤2*Real.log n:=by
    rw [Nat.cast_mul,Real.log_mul hcR.ne' hnR.ne']
    have h:=Real.log_le_log hcR (show (c:ℝ)≤(n:ℝ) by exact_mod_cast hcn)
    linarith
  obtain ⟨hlo,hhi⟩:=hbase n hn
  obtain ⟨hloC,hhiC⟩:=hbase (c*n) (hn.trans hnn)
  have hnl:(n:ℝ)≤2*Real.log n*Nat.primeCounting' n:=by
    have h:=(div_le_iff₀ hL).mp (show (n:ℝ)/Real.log n≤2*Nat.primeCounting' n by linarith)
    nlinarith
  have hnu:(Nat.primeCounting' n:ℝ)*Real.log n≤2*n:=by
    have h:=(le_div_iff₀ hL).mp (show (Nat.primeCounting' n:ℝ)≤(2*n)/Real.log n by
      simpa only [mul_div_assoc] using hhi)
    exact h
  have hcl:(c:ℝ)*n≤4*Real.log n*Nat.primeCounting' (c*n):=by
    have h:=(div_le_iff₀ hLC).mp (show ((c*n:ℕ):ℝ)/Real.log (c*n:ℕ) ≤
      2*Nat.primeCounting' (c*n) by linarith)
    have hm:=mul_le_mul_of_nonneg_right hloghi
      (Nat.cast_nonneg (Nat.primeCounting' (c*n)):(0:ℝ)≤_)
    push_cast at h hm
    nlinarith
  have hcu:(Nat.primeCounting' (c*n):ℝ)*Real.log n≤2*c*n:=by
    have h:=(le_div_iff₀ hLC).mp (show (Nat.primeCounting' (c*n):ℝ) ≤
      (2*((c*n:ℕ):ℝ))/Real.log (c*n:ℕ) by simpa only [mul_div_assoc] using hhiC)
    have hm:=mul_le_mul_of_nonneg_right hloglo
      (Nat.cast_nonneg (Nat.primeCounting' (c*n)):(0:ℝ)≤_)
    push_cast at h hm
    nlinarith
  constructor
  · apply le_of_mul_le_mul_right _ hL
    have hmul:=mul_le_mul_of_nonneg_left hnu hcR.le
    nlinarith
  · apply le_of_mul_le_mul_right _ hL
    have hmul:=mul_le_mul_of_nonneg_left hnl (show (0:ℝ)≤2*c by positivity)
    nlinarith
lemma Zca {K p:ℕ} (hp:p.Prime):
    Zc9 K p≤ p:=by
  calc
    Zc9 K p≤ Nat.nth Nat.Prime (Nat.primeCounting' p):=
      (Nat.nth_monotone Nat.infinite_setOfPred_prime)
        (Nat.div_le_self (Nat.primeCounting' p) K)
    _=p:=Nat.nth_count hp
theorem Zfu {C:ℕ} (hC:1≤ C):
    ∃ P₀:ℕ,∀ p≥P₀,p.Prime →
      C*Zc9 (8*C) p≤ p ∧
        p≤128*C*Zc9 (8*C) p:=by
  obtain ⟨n₀,hn₀,hbase⟩:=Zgj
  let K:=8*C
  let D:=128*C
  let R:=max n₀ D
  have hK:0 < K:=by dsimp [K]; omega
  have hD:1≤ D:=by dsimp [D]; omega
  have hCD:C≤ D:=by dsimp [D]; omega
  have hR:1≤ R:=hD.trans (le_max_right _ _)
  refine ⟨Nat.nth Nat.Prime (K*R),?_⟩
  intro p hp hpprime
  let i:=Nat.primeCounting' p
  let j:=i/K
  let r:=Zc9 K p
  have hi:K*R≤ i:=by
    have h:=Nat.monotone_primeCounting' hp
    simpa only [Nat.primeCounting'_nth_eq] using h
  have hjR:R≤ j:=by
    apply (Nat.le_div_iff_mul_le hK).mpr
    simpa only [mul_comm] using hi
  have hj1:1≤ j:=hR.trans hjR
  have hjr:j≤ r:=by
    have h:=Nat.add_two_le_nth_prime j
    change j≤ Nat.nth Nat.Prime j
    omega
  have hnr:n₀≤ r:=(le_max_left n₀ D).trans (hjR.trans hjr)
  have hDr:D≤ r:=(le_max_right n₀ D).trans (hjR.trans hjr)
  have hcount:Nat.primeCounting' r=j:=Nat.primeCounting'_nth_eq _
  have hij:K*j≤ i:=Nat.mul_div_le i K
  have hij':i < K*(j+1):=by
    have hmod:=Nat.mod_lt i hK
    have hdecomp:=Nat.mod_add_div i K
    dsimp [j]
    nlinarith
  obtain ⟨_,hupper⟩:=Zvq hn₀ hbase hC hnr
    (hCD.trans hDr)
  obtain ⟨hlower,_⟩:=Zvq hn₀ hbase hD hnr hDr
  have hupperN:Nat.primeCounting' (C*r)≤4*C*j:=by
    rw [hcount] at hupper
    exact_mod_cast hupper
  have hlowerN:D*j≤8*Nat.primeCounting' (D*r):=by
    rw [hcount] at hlower
    exact_mod_cast hlower
  change C*r≤ p∧p≤ D*r
  constructor
  · by_contra h
    have hpi:i≤ Nat.primeCounting' (C*r):=
      Nat.monotone_primeCounting' (Nat.le_of_lt (Nat.lt_of_not_ge h))
    dsimp [K] at hij
    nlinarith
  · by_contra h
    have hpi:Nat.primeCounting' (D*r)≤ i:=
      Nat.monotone_primeCounting' (Nat.le_of_lt (Nat.lt_of_not_ge h))
    dsimp [D] at hlowerN
    dsimp [K] at hij'
    nlinarith
end E38
end
section
namespace E38
noncomputable def Zdl (s:Finset ℕ) (N:ℕ):Finset ℕ:=
  (Finset.Icc 1 N).filter fun n=> ∀ p∈s,¬ p∣n
noncomputable def Zdi (s:Finset ℕ) (N:ℕ):ℝ:=
  ∑ n∈Zdl s N,(1:ℝ)/n
lemma Zdh
    (s:Finset ℕ) (N p:ℕ) (hp:0 < p):
    (∑ n∈(Zdl s N).filter (p∣·),(1:ℝ)/n) ≤
      (1/p:ℝ)*Zdi s N:=by
  classical
  let A:=(Zdl s N).filter (p∣·)
  have hmem {n:ℕ} (hn:n∈A):
      n/p∈Zdl s N:=by
    obtain ⟨hnS,hpn⟩:=Finset.mem_filter.mp hn
    obtain ⟨hnI,hav⟩:=Finset.mem_filter.mp hnS
    obtain ⟨hnpos,hnN⟩:=Finset.mem_Icc.mp hnI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · have hquot:n/p*p=n:=Nat.div_mul_cancel hpn
      by_contra h
      have hz:n/p=0:=Nat.eq_zero_of_not_pos (by
        simpa only [Nat.succ_le_iff] using h)
      rw [hz,zero_mul] at hquot
      omega
    · exact (Nat.div_le_self n p).trans hnN
    · intro q hq hqd
      exact hav q hq (hqd.trans (Nat.div_dvd_of_dvd hpn))
  have hinj:Set.InjOn (fun n:ℕ=> n/p) A:=by
    intro n hn m hm heq
    have hn':=Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    have hm':=Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    exact hn'.symm.trans ((congrArg (fun k:ℕ=> k*p) heq).trans hm')
  have heq {n:ℕ} (hn:n∈A):
      (1:ℝ)/n=(1/p:ℝ)*(1/(n/p:ℕ):ℝ):=by
    have hprod:n/p*p=n:=Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    have hcast:((n/p:ℕ):ℝ)*p=n:=by exact_mod_cast hprod
    rw [← hcast]
    simp only [one_div,mul_inv_rev]
  calc
    (∑ n∈A,(1:ℝ)/n) =
        (1/p:ℝ)*∑ n∈A,(1/(n/p:ℕ):ℝ):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n hn=> heq hn
    _=(1/p:ℝ)*∑ n∈A.image (fun n=> n/p),(1/n:ℝ):=by
      rw [Finset.sum_image hinj]
    _≤(1/p:ℝ)*Zdi s N:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
        exact hmem hm
      · intro n _ _
        positivity
lemma Zdk
    (s:Finset ℕ) (N p:ℕ) (hp:0 < p):
    (1-1/p:ℝ)*Zdi s N ≤
      Zdi (insert p s) N:=by
  classical
  have hsplit:Zdi (insert p s) N +
      (∑ n∈(Zdl s N).filter (p∣·),(1:ℝ)/n) =
      Zdi s N:=by
    have hfilter:Zdl (insert p s) N =
        (Zdl s N).filter (fun n=> ¬ p∣n):=by
      ext n
      simp [Zdl,and_left_comm,and_assoc,and_comm]
    rw [Zdi,hfilter]
    exact Finset.sum_filter_not_add_sum_filter _ _ _
  have hremoved:=Zdh s N p hp
  nlinarith
theorem Zdj
    (s:Finset ℕ) (N:ℕ) (hs:∀ p∈s,1≤ p):
    (∏ p∈s,(1-1/p:ℝ))*((harmonic N:ℚ):ℝ) ≤
      Zdi s N:=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Zdi,Zdl,harmonic_eq_sum_Icc,one_div]
  | @insert p s hp ih =>
    have hp1:=hs p (Finset.mem_insert_self p s)
    have hs1:∀ q∈s,1≤ q:=fun q hq=> hs q (Finset.mem_insert_of_mem hq)
    have hpR:(1:ℝ)≤ p:=by exact_mod_cast hp1
    have hfactor:(0:ℝ)≤1-1/p:=by
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hpR)
    rw [Finset.prod_insert hp,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hs1) hfactor).trans
      (Zdk s N p (by omega))
theorem Zcm
    (q N:ℕ) (hq:0 < q):
    (Nat.totient q:ℝ)/q*((harmonic N:ℚ):ℝ) ≤
      ∑ n∈(Finset.Icc 1 N).filter (fun n=> n.Coprime q),(1:ℝ)/n:=by
  classical
  have h:=Zdj q.primeFactors N
    (fun p hp=> (Nat.prime_of_mem_primeFactors hp).one_le)
  have hfilter:Zdl q.primeFactors N =
      (Finset.Icc 1 N).filter (fun n=> n.Coprime q):=by
    ext n
    simp only [Zdl,Finset.mem_filter]
    refine and_congr_right fun _=> ?_
    constructor
    · intro hav
      by_contra hcop
      obtain ⟨p,hp,hpn,hpq⟩:=Nat.Prime.not_coprime_iff_dvd.mp hcop
      exact hav p (Nat.mem_primeFactors.mpr ⟨hp,hpq,hq.ne'⟩) hpn
    · intro hc p hp hpn
      have hp':=Nat.prime_of_mem_primeFactors hp
      exact hp'.ne_one ((hc.coprime_dvd_left hpn).eq_one_of_dvd
        (Nat.dvd_of_mem_primeFactors hp))
  have htot:(Nat.totient q:ℝ) =
      q*∏ p∈q.primeFactors,(1-1/p:ℝ):=by
    have ht:=congrArg (fun x:ℚ=> (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
      Rat.cast_one,Rat.cast_inv,one_div] using ht
  have hratio:(Nat.totient q:ℝ)/q =
      ∏ p∈q.primeFactors,(1-1/p:ℝ):=by
    rw [htot]
    have hqR:(q:ℝ) ≠ 0:=by exact_mod_cast hq.ne'
    field_simp
  rw [hratio]
  simpa only [Zdi,hfilter] using h
noncomputable def Zvl (q N:ℕ):Finset ℕ:=
  (Finset.Icc 1 N).filter fun n=> Squarefree n∧n.Coprime q
noncomputable def Zvj (q N:ℕ):ℝ:=
  ∑ n∈Zvl q N,(1:ℝ)/n
noncomputable def Zu1 (q N:ℕ):ℝ:=
  ∑ n∈Zvl q N,(1:ℝ)/Nat.totient n
lemma Zvr (N:ℕ):
    (∑ n∈Finset.Icc 1 N,(1:ℝ)/(n:ℝ)^2)≤2:=by
  have hset:Finset.Icc 1 N=Finset.Ioo 0 (N+1):=by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ioo]
    omega
  simpa only [hset,one_div,Nat.cast_zero,zero_add,div_one] using
    (sum_Ioo_inv_sq_le (α:=ℝ) 0 (N+1))
lemma Zcn (q N:ℕ):
    (∑ n∈(Finset.Icc 1 N).filter (fun n=> n.Coprime q),(1:ℝ)/n) ≤
      2*Zvj q N:=by
  classical
  let S:=Zvl q N
  let T:=S ×ˢ Finset.Icc 1 N
  let f:ℕ × ℕ→ℕ:=fun ab=> ab.2^2*ab.1
  have hcover:(Finset.Icc 1 N).filter (fun n=> n.Coprime q)⊆T.image f:=by
    intro n hn
    obtain ⟨hnI,hcop⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩:=Finset.mem_Icc.mp hnI
    obtain ⟨a,b,ha,hb,hab,hsq⟩:=Nat.sq_mul_squarefree_of_pos (by omega:0 < n)
    have hadvd:a∣n:=by rw [← hab]; exact dvd_mul_left _ _
    have hbdvd:b∣n:=by rw [← hab,pow_two,mul_assoc]; exact dvd_mul_right _ _
    have haN:a≤ N:=(Nat.le_of_dvd (by omega) hadvd).trans hnN
    have hbN:b≤ N:=(Nat.le_of_dvd (by omega) hbdvd).trans hnN
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨?_,?_⟩,hab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,haN⟩,
        hsq,hcop.coprime_dvd_left hadvd⟩
    · exact Finset.mem_Icc.mpr ⟨hb,hbN⟩
  calc
    (∑ n∈(Finset.Icc 1 N).filter (fun n=> n.Coprime q),(1:ℝ)/n) ≤
        ∑ n∈T.image f,(1:ℝ)/n:=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _=> by positivity)
    _≤∑ ab∈T,(1:ℝ)/f ab:=
      Finset.sum_image_le_of_nonneg (fun _ _=> by positivity)
    _=Zvj q N *
        ∑ b∈Finset.Icc 1 N,(1:ℝ)/(b:ℝ)^2:=by
      simp only [T,f,Finset.sum_product,Nat.cast_mul,Nat.cast_pow,
        one_div,mul_inv_rev,← Finset.mul_sum,← Finset.sum_mul]
      simp only [S,Zvj,one_div]
    _≤ Zvj q N*2:=
      mul_le_mul_of_nonneg_left (Zvr N)
        (by unfold Zvj; positivity)
    _=_:=mul_comm _ _
lemma Zvk (q N:ℕ):
    Zvj q N≤ Zu1 q N:=by
  classical
  apply Finset.sum_le_sum
  intro n hn
  have hn1:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hphi:(0:ℝ) < Nat.totient n:=by
    exact_mod_cast Nat.totient_pos.mpr (by omega:0 < n)
  exact one_div_le_one_div_of_le hphi (by exact_mod_cast Nat.totient_le n)
theorem Zu2 (q N:ℕ) (hq:0 < q):
    (Nat.totient q:ℝ)/q*Real.log (N+1:ℕ) ≤
      2*Zu1 q N:=by
  calc
    (Nat.totient q:ℝ)/q*Real.log (N+1:ℕ) ≤
        (Nat.totient q:ℝ)/q*((harmonic N:ℚ):ℝ):=
      mul_le_mul_of_nonneg_left (by
        simpa only [Nat.cast_add,Nat.cast_one] using (log_add_one_le_harmonic N))
        (by positivity)
    _≤∑ n∈(Finset.Icc 1 N).filter (fun n=> n.Coprime q),(1:ℝ)/n:=
      Zcm q N hq
    _≤2*Zvj q N:=
      Zcn q N
    _≤2*Zu1 q N:=
      mul_le_mul_of_nonneg_left (Zvk q N)
        (by norm_num)
end E38
end
section
open scoped BigOperators Function
namespace E38
noncomputable def Zpp (t:Finset ℕ) (d:ℕ):Finset t:=
  Finset.univ.filter fun p=> p.1∈d.primeFactors
lemma Zr1 {t:Finset ℕ} {d:ℕ}
    (hd:d.primeFactors⊆t) (f:ℕ→ℝ):
    (∏ p∈Zpp t d,f p.1)=∏ p∈d.primeFactors,f p:=by
  classical
  have hfilter:t.filter (·∈d.primeFactors)=d.primeFactors:=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hd)
  calc
    (∏ p∈Zpp t d,f p.1) =
        ∏ p:t,if p.1∈d.primeFactors then f p.1 else 1:=by
      rw [Zpp,Finset.prod_filter]
    _=∏ p∈t,if p∈d.primeFactors then f p else 1:=
      Finset.prod_coe_sort t (fun p=> if p∈d.primeFactors then f p else 1)
    _=_:=by rw [← Finset.prod_filter,hfilter]
lemma Znd {t:Finset ℕ} {d:ℕ}
    (hd:d.primeFactors⊆t) (hsq:Squarefree d):
    (∏ p∈Zpp t d,p.1)=d:=by
  have h:=Zr1 hd (fun p=> (p:ℝ))
  have hprod:=Nat.prod_primeFactors_of_squarefree hsq
  have h':(∏ p∈Zpp t d,p.1)=∏ p∈d.primeFactors,p:=by
    apply Nat.cast_injective (R:=ℝ)
    simpa only [Nat.cast_prod] using h
  exact h'.trans hprod
lemma Zy6 {d:ℕ} (hd:Squarefree d):
    Nat.totient d=∏ p∈d.primeFactors,(p-1):=by
  have h:=Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact mul_right_cancel₀ hd.ne_zero (by simpa only [mul_comm] using h)
lemma Zip {t:Finset ℕ} {d:ℕ}
    (hdt:d.primeFactors⊆t) (hd:Squarefree d):
    (1:ℝ)/Nat.totient d =
      ∏ p∈Zpp t d,(1:ℝ)/(p.1-1:ℕ):=by
  rw [Zr1 hdt (fun p=> (1:ℝ)/(p-1:ℕ)),
    Zy6 hd]
  simp only [Nat.cast_prod,one_div,Finset.prod_inv_distrib]
theorem Zu3
    {t:Finset ℕ} {q Q:ℕ}
    (ht:∀ p,p.Prime→ p≤ Q→¬ p∣q→ p∈t):
    Zu1 q Q ≤
      ∑ T∈Zr3 (fun p:t=> p.1) Q,
        ∏ p∈T,(1:ℝ)/(p.1-1:ℕ):=by
  classical
  let S:=Zvl q Q
  let f:=Zpp t
  have hfactors {d:ℕ} (hd:d∈S):d.primeFactors⊆t:=by
    intro p hp
    obtain ⟨hdI,_,hcop⟩:=Finset.mem_filter.mp hd
    have hpPrime:=Nat.prime_of_mem_primeFactors hp
    apply ht p hpPrime ((Nat.le_of_mem_primeFactors hp).trans (Finset.mem_Icc.mp hdI).2)
    intro hpq
    exact hpPrime.ne_one ((hcop.coprime_dvd_left
      (Nat.dvd_of_mem_primeFactors hp)).eq_one_of_dvd hpq)
  have hprod {d:ℕ} (hd:d∈S):(∏ p∈f d,p.1)=d:=
    Znd (hfactors hd) (Finset.mem_filter.mp hd).2.1
  have hinj:Set.InjOn f S:=by
    intro d hd e he hde
    rw [← hprod hd,← hprod he,hde]
  have hsubset:S.image f⊆Zr3 (fun p:t=> p.1) Q:=by
    intro T hT
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hT
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [hprod hd]
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  calc
    Zu1 q Q =
        ∑ d∈S,∏ p∈f d,(1:ℝ)/(p.1-1:ℕ):=by
      apply Finset.sum_congr rfl
      intro d hd
      exact Zip (hfactors hd)
        (Finset.mem_filter.mp hd).2.1
    _=∑ T∈S.image f,∏ p∈T,(1:ℝ)/(p.1-1:ℕ):=by
      rw [Finset.sum_image hinj]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _=> by positivity)
end E38
end
section
open scoped BigOperators Topology
open Filter
namespace E38
lemma Ze2 {N p:ℕ} (hp:p∈bandP N):p.Prime:=
  (Finset.mem_filter.mp hp).2
lemma Ze1 {N p:ℕ} (hp:p∈bandP N):p≤2*N:=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
lemma Ze8 {N:ℕ} (hN:4≤ N)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ)):
    0 < ((bandP N).card:ℝ):=by
  have hn:0 < (N:ℝ):=by exact_mod_cast (by omega:0 < N)
  have hlog:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  exact lt_of_lt_of_le (by positivity) hc
lemma Ze7 {N:ℕ} (hN:4≤ N)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ)):
    (N:ℝ)≤10*Real.log N*((bandP N).card:ℝ):=by
  have hlog:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  have h1:(N:ℝ)/Real.log N≤10*((bandP N).card:ℝ):=by linarith
  have h2:=(div_le_iff₀ hlog).mp h1
  nlinarith
lemma Zea {N:ℕ} (hN:4≤ N)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ)):
    2/((bandP N).card:ℝ)≤20*Real.log N/(N:ℝ):=by
  have hn:0 < (N:ℝ):=by exact_mod_cast (by omega:0 < N)
  apply (div_le_div_iff₀ (Ze8 hN hc) hn).mpr
  nlinarith [Ze7 hN hc]
lemma Ze9 {N Y:ℕ} (hN:4≤ N)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ))
    (hY:Y^4≤ N^5):
    (((((2*N:ℕ):ℝ)^5+(Y:ℝ)^4)*120) /
      ((bandP N).card:ℝ)^5)≤396000000*(Real.log N)^5:=by
  have hM:=Ze8 hN hc
  apply (div_le_iff₀ (pow_pos hM 5)).mpr
  have hYreal:(Y:ℝ)^4≤(N:ℝ)^5:=by exact_mod_cast hY
  have hpow:=pow_le_pow_left₀ (Nat.cast_nonneg N) (Ze7 hN hc) 5
  calc
    _≤3960*(N:ℝ)^5:=by push_cast; nlinarith
    _≤3960*(10*Real.log N*((bandP N).card:ℝ))^5:=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    _=_:=by ring
theorem Zew:∀ᶠ N:ℕ in atTop,
    (bandP N).Nonempty ∧
      2/((bandP N).card:ℝ)≤20*Real.log N/(N:ℝ) ∧
      ∀ Y:ℕ,Y^4≤ N^5 →
        (((((2*N:ℕ):ℝ)^5+(Y:ℝ)^4)*120) /
          ((bandP N).card:ℝ)^5)≤396000000*(Real.log N)^5:=by
  filter_upwards [Zeu,eventually_ge_atTop 4] with N hc hN
  have hM:0 < (bandP N).card:=by exact_mod_cast Ze8 hN hc.1
  exact ⟨Finset.card_pos.mp hM,Zea hN hc.1,
    fun Y hY=> Ze9 hN hc.1 hY⟩
def Zlv (T:ℕ):Finset ℕ:=
  (Finset.Ioc T (T^110)).filter Nat.Prime
lemma Zly {T p:ℕ} (hp:p∈Zlv T):p.Prime:=
  (Finset.mem_filter.mp hp).2
lemma Zlx {T p:ℕ} (hp:p∈Zlv T):T < p:=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
lemma Zlz {T p:ℕ} (hp:p∈Zlv T):p≤ T^110:=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
lemma Zlw (T:ℕ):(Zlv T).card≤ T^110:=by
  have h:=Finset.card_filter_le (Finset.Ioc T (T^110)) Nat.Prime
  simp only [Nat.card_Ioc] at h
  exact h.trans (Nat.sub_le _ _)
theorem Zg5:∃ S:ℝ,0≤ S ∧
    ∀ T:ℕ,2≤ T→(∑ p∈Zlv T,1/(p.totient:ℝ))≤ S:=by
  obtain ⟨C,hC0,hC⟩:=Zga
  refine ⟨2*Real.log 110+C,by positivity,fun T hT=> ?_⟩
  have hpow:T≤ T^110:=by
    calc
      T=T^1:=by simp
      _≤_:=Nat.pow_le_pow_right (by omega) (by decide)
  apply hC T (T^110) 110 (Zlv T) hT hpow (by norm_num)
  · rw [Nat.cast_pow,Real.log_pow]
    norm_num
  · exact fun _ hp=> Zly hp
  · exact fun _ hp=> Zlx hp
  · exact fun _ hp=> Zlz hp
lemma Zm0 {T:ℕ} (hT:1≤ T) {S s:ℝ}
    (_hs0:0≤ s) (hs:s≤ S):
    (1/(T:ℝ))*(1+2*s)+2*(1/(T:ℝ))^2 ≤
      (3+2*S)/(T:ℝ):=by
  have hTreal:(1:ℝ)≤ T:=by exact_mod_cast hT
  have hw0:(0:ℝ)≤1/(T:ℝ):=by positivity
  have hw1:(1:ℝ)/(T:ℝ)≤1:=(div_le_one (by linarith)).mpr hTreal
  have hw2:(1/(T:ℝ))^2≤1/(T:ℝ):=by nlinarith
  have hmul:=mul_le_mul_of_nonneg_left hs hw0
  simp only [div_eq_mul_inv,one_mul] at *
  nlinarith
lemma Zm1 {T N:ℕ} (hT:1≤ T) (hN:T^90≤ N):
    (T^110)^4≤ N^5:=by
  have hexponents:=Nat.pow_le_pow_right hT (by decide:110*4≤90*5)
  have hpowers:(T^110)^4≤(T^90)^5:=by
    simpa only [pow_mul] using hexponents
  exact hpowers.trans (Nat.pow_le_pow_left hN 5)
lemma Zm2 {T N:ℕ} (_hT:1≤ T) (hN0:0 < N) (hN:N≤ T^110):
    Real.log (N:ℝ)≤110*Real.log T:=by
  have h:=Real.log_le_log (by exact_mod_cast hN0:(0:ℝ) < N)
    (by exact_mod_cast hN:(N:ℝ)≤(T:ℝ)^110)
  simpa only [Real.log_pow,Nat.cast_ofNat] using h
lemma Zm6 {T N:ℕ} (hT:1≤ T)
    (hNlo:T^90≤ N) (hNhi:N≤ T^110)
    (hc:2/((bandP N).card:ℝ)≤20*Real.log N/(N:ℝ)):
    2/((bandP N).card:ℝ)≤2200/(T:ℝ)^24:=by
  have hTpos:0 < (T:ℝ):=by exact_mod_cast (by omega:0 < T)
  have hN25:T^25≤ N:=(Nat.pow_le_pow_right hT (by decide:25≤90)).trans hNlo
  have hNpos:0 < N:=(pow_pos (by omega:0 < T) 25).trans_le hN25
  have hNR:0 < (N:ℝ):=by exact_mod_cast hNpos
  have hlogT:Real.log (T:ℝ)≤ T:=(Real.log_le_sub_one_of_pos hTpos).trans (by linarith)
  have hlogN:Real.log (N:ℝ)≤110*(T:ℝ):=
    (Zm2 hT hNpos hNhi).trans (mul_le_mul_of_nonneg_left hlogT (by norm_num))
  refine hc.trans ((div_le_div_iff₀ hNR (pow_pos hTpos 24)).mpr ?_)
  calc
    20*Real.log N*(T:ℝ)^24≤(2200*(T:ℝ))*(T:ℝ)^24:=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _=2200*(T:ℝ)^25:=by rw [pow_succ]; ring
    _≤2200*(N:ℝ):=mul_le_mul_of_nonneg_left (by exact_mod_cast hN25) (by norm_num)
lemma Zm3 {T N:ℕ} (hT:1≤ T) (hN4:4≤ N)
    (hNlo:T^90≤ N) (hNhi:N≤ T^110)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ)):
    (((((2*N:ℕ):ℝ)^5+((T^110:ℕ):ℝ)^4)*120) /
      ((bandP N).card:ℝ)^5) ≤
        (396000000*(110:ℝ)^5)*(Real.log T)^5:=by
  have h:=Ze9 hN4 hc
    (Zm1 hT hNlo)
  have hlogN:0≤ Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ N))
  calc
    _≤396000000*(Real.log N)^5:=by exact_mod_cast h
    _≤396000000*(110*Real.log T)^5:=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlogN (Zm2 hT (by omega) hNhi) 5) (by norm_num)
    _=_:=by ring
lemma Zm5 {T:ℕ} (hT:1≤ T):
    ((T:ℝ)^110+(T:ℝ)^220)*(2200/(T:ℝ)^24)^10 ≤
      (2*(2200:ℝ)^10)/(T:ℝ):=by
  have hTr:(1:ℝ)≤ T:=by exact_mod_cast hT
  have hTpos:0 < (T:ℝ):=by linarith
  have hT0:(T:ℝ) ≠ 0:=hTpos.ne'
  have hpow:(T:ℝ)^110≤(T:ℝ)^220:=pow_le_pow_right₀ hTr (by decide)
  have hpow20:(T:ℝ)≤(T:ℝ)^20:=by
    calc
      (T:ℝ)=(T:ℝ)^1:=by simp
      _≤_:=pow_le_pow_right₀ hTr (by decide)
  calc
    _≤(2*(T:ℝ)^220)*(2200/(T:ℝ)^24)^10:=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _=(2*(2200:ℝ)^10)/(T:ℝ)^20:=by
      field_simp
    _≤_:=div_le_div_of_nonneg_left (by positivity) hTpos hpow20
lemma Zm4 {T N:ℕ} {S:ℝ}
    (hT:1≤ T) (hlogT:1≤ Real.log (T:ℝ)) (hN4:4≤ N)
    (hNlo:T^90≤ N) (hNhi:N≤ T^110)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ))
    (hS:0≤ S)
    (hsum:(∑ p∈Zlv T,1/(p.totient:ℝ))≤ S):
    (2/((bandP N).card:ℝ)) *
        ((∑ p∈Zlv T,1/(p.totient:ℝ)) +
          (∑ p∈Zlv T,1/(p.totient:ℝ))^2) +
      512*(((1/(T:ℝ)) *
        (1+2*∑ p∈Zlv T,1/(p.totient:ℝ)) +
          2*(1/(T:ℝ))^2) *
        (((((2*N:ℕ):ℝ)^5+((T^110:ℕ):ℝ)^4)*120) /
          ((bandP N).card:ℝ)^5) +
        (((Zlv T).card:ℝ)+((Zlv T).card:ℝ)^2) *
          (2/((bandP N).card:ℝ))^10) ≤
      (2200*(S+S^2) +
        512*((3+2*S)*(396000000*(110:ℝ)^5)+2*(2200:ℝ)^10)) *
          ((Real.log T)^5/(T:ℝ)):=by
  let r:ℝ:=∑ p∈Zlv T,1/(p.totient:ℝ)
  let M:ℝ:=(bandP N).card
  let c:ℝ:=(Zlv T).card
  let K:ℝ:=396000000*(110:ℝ)^5
  let F:ℝ:=(Real.log T)^5/(T:ℝ)
  have hTr:(1:ℝ)≤ T:=by exact_mod_cast hT
  have hTpos:0 < (T:ℝ):=by linarith
  have hr0:0≤ r:=Finset.sum_nonneg fun _ _=> by positivity
  have hL5:1≤(Real.log (T:ℝ))^5:=one_le_pow₀ hlogT
  have hR:=Zm6 hT hNlo hNhi (Zea hN4 hc)
  have hRweak:2/M≤2200/(T:ℝ):=by
    refine hR.trans (div_le_div_of_nonneg_left (by norm_num) hTpos ?_)
    calc
      (T:ℝ)=(T:ℝ)^1:=by simp
      _≤_:=pow_le_pow_right₀ hTr (by decide:1≤24)
  have hrS:r+r^2≤ S+S^2:=by nlinarith
  have hprincipal:(2/M)*(r+r^2)≤(2200*(S+S^2))*F:=by
    calc
      _≤(2200/(T:ℝ))*(S+S^2):=mul_le_mul hRweak hrS (by positivity) (by positivity)
      _≤((2200/(T:ℝ))*(S+S^2))*(Real.log T)^5:=
        le_mul_of_one_le_right (by positivity) hL5
      _=_:=by dsimp [F]; ring
  have hcoefficient:=Zm0 hT hr0 hsum
  have hmoment:=Zm3 hT hN4 hNlo hNhi hc
  have hmain:((1/(T:ℝ))*(1+2*r)+2*(1/(T:ℝ))^2) *
      (((((2*N:ℕ):ℝ)^5+((T^110:ℕ):ℝ)^4)*120)/M^5) ≤
        ((3+2*S)*K)*F:=by
    calc
      _≤((3+2*S)/(T:ℝ))*(K*(Real.log T)^5):=
        mul_le_mul hcoefficient hmoment (by positivity) (by positivity)
      _=_:=by dsimp [F]; ring
  have hcard:c≤(T:ℝ)^110:=by
    dsimp [c]
    exact_mod_cast Zlw T
  have hc0:0≤ c:=Nat.cast_nonneg _
  have hcards:c+c^2≤(T:ℝ)^110+(T:ℝ)^220:=by
    have hh:=add_le_add hcard (pow_le_pow_left₀ hc0 hcard 2)
    simpa only [← pow_mul] using hh
  have herr:(c+c^2)*(2/M)^10≤(2*(2200:ℝ)^10)*F:=by
    calc
      _≤((T:ℝ)^110+(T:ℝ)^220)*(2200/(T:ℝ)^24)^10:=
        mul_le_mul hcards (pow_le_pow_left₀ (by positivity) hR 10) (by positivity) (by positivity)
      _≤(2*(2200:ℝ)^10)/(T:ℝ):=Zm5 hT
      _≤((2*(2200:ℝ)^10)/(T:ℝ))*(Real.log T)^5:=
        le_mul_of_one_le_right (by positivity) hL5
      _=_:=by dsimp [F]; ring
  calc
    _≤(2200*(S+S^2))*F +
        512*(((3+2*S)*K)*F+(2*(2200:ℝ)^10)*F):=
      add_le_add hprincipal (mul_le_mul_of_nonneg_left (add_le_add hmain herr) (by norm_num))
    _=_:=by dsimp [K,F]; ring
theorem Zgz:∃ C:ℝ,0 < C∧∃ T₀:ℕ,
    ∀ T:ℕ,T₀≤ T→∀ N:Fin 10→ℕ,
      (∀ i,T^90≤ N i)→(∀ i,N i≤ T^110) →
      Zm7 (Zlv T)
        (Zxm (fun i=> bandP (N i))) ≤
          C*((Real.log T)^5/(T:ℝ)):=by
  obtain ⟨S,hS0,hS⟩:=Zg5
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp Zeu
  have hlog:∀ᶠ T:ℕ in atTop,1≤ Real.log (T:ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  obtain ⟨T₁,hT₁⟩:=eventually_atTop.mp hlog
  let C₀:ℝ:=2200*(S+S^2) +
    512*((3+2*S)*(396000000*(110:ℝ)^5)+2*(2200:ℝ)^10)
  have hC₀:0 < C₀:=by dsimp [C₀]; positivity
  refine ⟨10*C₀,by positivity,max N₀ (max T₁ 4),fun T hT N hNlo hNhi=> ?_⟩
  have hTN:N₀≤ T:=(le_max_left _ _).trans hT
  have hTT:T₁≤ T:=(le_max_left T₁ 4).trans ((le_max_right N₀ _).trans hT)
  have hT4:4≤ T:=(le_max_right T₁ 4).trans ((le_max_right N₀ _).trans hT)
  have hT1:1≤ T:=by omega
  have hTpow:T≤ T^90:=by
    calc
      T=T^1:=by simp
      _≤_:=Nat.pow_le_pow_right hT1 (by decide)
  have hNi (i:Fin 10):N₀≤ N i:=hTN.trans (hTpow.trans (hNlo i))
  have hNi4 (i:Fin 10):4≤ N i:=hT4.trans (hTpow.trans (hNlo i))
  have hc (i:Fin 10):((N i:ℝ)/Real.log (N i))/10 ≤
      ((bandP (N i)).card:ℝ):=(hN₀ (N i) (hNi i)).1
  have hne (i:Fin 10):(bandP (N i)).Nonempty:=by
    have hcard:0 < (bandP (N i)).card:=by
      exact_mod_cast Ze8 (hNi4 i) (hc i)
    exact Finset.card_pos.mp hcard
  have hfinite:=Zxp
    (fun i=> bandP (N i)) (Zlv T) (fun i=> 2*N i) (T^110)
    (fun _ _ hp=> Ze2 hp) (fun _ _ hp=> Ze1 hp) hne
    (fun _ hp=> Zly hp) (fun _ hp=> Zlz hp)
    (by positivity:(0:ℝ)≤1/(T:ℝ))
    (fun _ hp=> Zq8 (by omega)
      (Zly hp) (Zlx hp))
  refine hfinite.trans ?_
  calc
    _≤∑ _i:Fin 10,C₀*((Real.log T)^5/(T:ℝ)):=by
      apply Finset.sum_le_sum
      intro i _hi
      exact Zm4 hT1 (hT₁ T hTT) (hNi4 i)
        (hNlo i) (hNhi i) (hc i) hS0 (hS T (by omega))
    _=_:=by simp; ring
end E38
end
section
open scoped BigOperators Function
namespace E38
noncomputable def Zrs (q Q:ℕ):Finset ℕ:=
  (Nat.primesLE Q).filter fun p=> ¬ p∣q
lemma Zlo {q Q p:ℕ}:
    p∈Zrs q Q↔p.Prime∧p≤ Q∧¬ p∣q:=by
  simp [Zrs,Nat.mem_primesLE,and_assoc,and_left_comm]
noncomputable def Zar (q a m0 M Q:ℕ):Finset ℕ:=
  (Finset.Ioc m0 (m0+M)).filter fun n=> (q*n+a).Prime∧Q < q*n+a
theorem Zat
    (q a m0 M Q:ℕ) (hq:0 < q) (hQ:1≤ Q) (hQM:Q^2≤ M):
    ((Zar q a m0 M Q).card:ℝ) ≤
      ((M:ℝ)+M)/Zu1 q Q:=by
  classical
  let t:=Zrs q Q
  have ht (p:t):p.1.Prime∧p.1≤ Q∧¬ p.1∣q:=
    Zlo.mp p.2
  let:∀ p:t,NeZero p.1:=fun p=> ⟨(ht p).1.ne_zero⟩
  have hcop (p:t):q.Coprime p.1:=
    ((ht p).1.coprime_iff_not_dvd.mpr (ht p).2.2).symm
  let c (p:t):(ZMod p.1)ˣ:=ZMod.unitOfCoprime q (hcop p)
  let root (p:t):ZMod p.1:=-((c p)⁻¹:(ZMod p.1)ˣ)*(a:ZMod p.1)
  let vanish (p:t):Finset (ZMod p.1):={root p}
  have hroot (p:t) (n:ℕ) (hn:(n:ZMod p.1)=root p):
      p.1∣q*n+a:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hc:(c p:ZMod p.1)=q:=ZMod.coe_unitOfCoprime q (hcop p)
    simp only [Nat.cast_add,Nat.cast_mul,hn,root,← hc]
    simp [← mul_assoc]
  have hsub:Zar q a m0 M Q⊆Zs6 vanish m0 M:=by
    intro n hn
    obtain ⟨hnI,hnprime,hnlarge⟩:=Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr ⟨hnI,?_⟩
    intro p hnp
    have heq:(n:ZMod p.1)=root p:=Finset.mem_singleton.mp hnp
    have hpdvd:=hroot p n heq
    have hpEq:q*n+a=p.1:=(hnprime.dvd_iff_eq (ht p).1.ne_one).mp hpdvd
    have hpQ:=(ht p).2.1
    omega
  have hpair:Pairwise (Nat.Coprime on fun p:t=> p.1):=by
    intro p r hpr
    exact (Nat.coprime_primes (ht p).1 (ht r).1).mpr (Subtype.coe_injective.ne hpr)
  have hsieve:=Zs8
    (fun p:t=> p.1) hpair vanish m0 M Q hQ hQM
    (fun p=> Finset.singleton_nonempty _)
    (fun p=> by simpa [vanish] using (ht p).1.one_lt)
  let D:ℝ:=∑ T∈Zr3 (fun p:t=> p.1) Q,
    ∏ p∈T,(1:ℝ)/(p.1-1:ℕ)
  have hsum:(∑ T∈Zr3 (fun p:t=> p.1) Q,
      ∏ p∈T,Zsk (fun p:t=> p.1) vanish p)=D:=by
    simp [D,Zsk,vanish]
  rw [hsum] at hsieve
  have hden:Zu1 q Q≤ D:=
    Zu3 (fun p hp hpQ hpq =>
      Zlo.mpr ⟨hp,hpQ,hpq⟩)
  have hdenpos:0 < Zu1 q Q:=by
    have hlog:0 < Real.log (Q+1:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < Q+1))
    have hphi:(0:ℝ) < Nat.totient q:=by exact_mod_cast Nat.totient_pos.mpr hq
    have hqR:(0:ℝ) < q:=by exact_mod_cast hq
    have h:=Zu2 q Q hq
    have hpos:0 < (Nat.totient q:ℝ)/q*Real.log (Q+1:ℕ):=by positivity
    linarith
  exact (show ((Zar q a m0 M Q).card:ℝ) ≤
      ((Zs6 vanish m0 M).card:ℝ) by
        exact_mod_cast Finset.card_le_card hsub).trans
    (hsieve.trans (div_le_div_of_nonneg_left (by positivity) hdenpos hden))
theorem Zas
    (q a m0 M Q:ℕ) (hq:0 < q) (hQ:1≤ Q) (hQM:Q^2≤ M):
    ((Zar q a m0 M Q).card:ℝ) ≤
      4*M*q/(Nat.totient q*Real.log (Q+1:ℕ)):=by
  have hsieve:=Zat q a m0 M Q hq hQ hQM
  have hden:=Zu2 q Q hq
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hphi:(0:ℝ) < Nat.totient q:=by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog:0 < Real.log (Q+1:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < Q+1))
  have hdenpos:0 < Zu1 q Q:=by
    have:0 < (Nat.totient q:ℝ)/q*Real.log (Q+1:ℕ):=by positivity
    linarith
  apply hsieve.trans
  rw [div_le_div_iff₀ hdenpos (mul_pos hphi hlog)]
  have hd:(Nat.totient q:ℝ)*Real.log (Q+1:ℕ) ≤
      2*Zu1 q Q*q:=by
    rw [← div_le_iff₀ hqR]
    simpa only [div_mul_eq_mul_div] using hden
  nlinarith [mul_le_mul_of_nonneg_left hd (show (0:ℝ)≤2*M by positivity)]
noncomputable def Zdt (N q:ℕ) (a:ZMod q):ℕ:=
  ((bandP N).filter fun p:ℕ=> (p:ZMod q)=a).card
lemma Zdu
    (N q Q:ℕ) (a:ZMod q) (hq:0 < q) (hqN:q≤ N) (hQN:Q≤ N):
    Zdt N q a≤(Zar q a.val 0 (2*N/q) Q).card:=by
  classical
  let:NeZero q:=⟨hq.ne'⟩
  let S:=(bandP N).filter fun p:ℕ=> (p:ZMod q)=a
  have hdecomp {p:ℕ} (hp:p∈S):q*(p/q)+a.val=p:=by
    have ha:=congrArg ZMod.val (Finset.mem_filter.mp hp).2
    rw [ZMod.val_natCast] at ha
    simpa only [ha,add_comm] using (Nat.mod_add_div p q)
  have hinj:Set.InjOn (fun p:ℕ=> p/q) S:=by
    intro p hp r hr heq
    have h:=congrArg (fun m:ℕ=> q*m+a.val) heq
    exact (hdecomp hp).symm.trans (h.trans (hdecomp hr))
  have hsub:S.image (fun p=> p/q)⊆Zar q a.val 0 (2*N/q) Q:=by
    intro m hm
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hm
    have hpPool:=(Finset.mem_filter.mp hp).1
    have hpI:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hpPool).1
    apply Finset.mem_filter.mpr ⟨?_,?_⟩
    · apply Finset.mem_Ioc.mpr
      constructor
      · exact Nat.div_pos (hqN.trans hpI.1.le) hq
      · simpa only [zero_add] using Nat.div_le_div_right hpI.2
    · rw [hdecomp hp]
      exact ⟨Ze2 hpPool,hQN.trans_lt hpI.1⟩
  calc
    Zdt N q a=S.card:=rfl
    _=(S.image (fun p=> p/q)).card:=(Finset.card_image_of_injOn hinj).symm
    _≤_:=Finset.card_le_card hsub
theorem Zdv
    (N q Q:ℕ) (a:ZMod q) (hq:0 < q) (hqN:q≤ N)
    (hQ:1≤ Q) (hQN:Q≤ N) (hsize:Q^2*q≤2*N):
    (Zdt N q a:ℝ) ≤
      8*N/(Nat.totient q*Real.log (Q+1:ℕ)):=by
  have hQM:Q^2≤2*N/q:=(Nat.le_div_iff_mul_le hq).mpr hsize
  have hcard:(Zdt N q a:ℝ) ≤
      ((Zar q a.val 0 (2*N/q) Q).card:ℝ):=by
    exact_mod_cast Zdu N q Q a hq hqN hQN
  apply hcard.trans ((Zas q a.val 0 (2*N/q) Q hq hQ hQM).trans ?_)
  have hprod:((2*N/q:ℕ):ℝ)*q≤2*N:=by
    exact_mod_cast Nat.div_mul_le_self (2*N) q
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith
lemma Zdw
    (N q Q:ℕ) (a:ZMod q) (hq:0 < q) (hqN:q≤ N)
    (hQ:1≤ Q) (hQN:Q≤ N) (hsize:Q^2*q≤2*N)
    (hN:4≤ N)
    (hc:((N:ℝ)/Real.log N)/10≤((bandP N).card:ℝ)):
    (Zdt N q a:ℝ)/((bandP N).card:ℝ) ≤
      80*Real.log N/(Nat.totient q*Real.log (Q+1:ℕ)):=by
  have hM:=Ze8 hN hc
  have hphi:(0:ℝ) < Nat.totient q:=by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog:0 < Real.log (Q+1:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < Q+1))
  have hcount:=Zdv N q Q a hq hqN hQ hQN hsize
  have hcount':=(le_div_iff₀ (mul_pos hphi hlog)).mp hcount
  have hNcount:=Ze7 hN hc
  apply (div_le_div_iff₀ hM (mul_pos hphi hlog)).mpr
  nlinarith
theorem Zgl:
    ∃ T₀:ℕ,∀ T≥T₀,∀ N:ℕ,T^90≤ N→ N≤ T^110 →
      ∀ q:ℕ,0 < q→ q≤ T^50→∀ a:ZMod q,
        (Zdt N q a:ℝ)/((bandP N).card:ℝ) ≤
          8800/(Nat.totient q:ℝ):=by
  obtain ⟨N₀,hN₀⟩:=Filter.eventually_atTop.mp Zeu
  refine ⟨max 4 N₀,fun T hT N hlow hhigh q hq hqT a=> ?_⟩
  have hT4:4≤ T:=(le_max_left _ _).trans hT
  have hT1:1≤ T:=by omega
  have hTN:T≤ N:=by
    calc
      T=T^1:=by simp
      _≤ T^90:=Nat.pow_le_pow_right hT1 (by decide)
      _≤ N:=hlow
  have hqN:q≤ N:=hqT.trans
    ((Nat.pow_le_pow_right hT1 (by decide:50≤90)).trans hlow)
  have hsize:T^2*q≤2*N:=by
    calc
      T^2*q≤ T^2*T^50:=Nat.mul_le_mul_left _ hqT
      _=T^52:=by rw [← pow_add]
      _≤ T^90:=Nat.pow_le_pow_right hT1 (by decide)
      _≤ N:=hlow
      _≤2*N:=by omega
  have hN4:4≤ N:=hT4.trans hTN
  have hc:=(hN₀ N ((le_max_right _ _).trans (hT.trans hTN))).1
  have hbase:=Zdw N q T a hq hqN hT1 hTN hsize hN4 hc
  have hlog:=Zm2 hT1 (by omega:0 < N) hhigh
  have hlogT:Real.log (T:ℝ)≤ Real.log (T+1:ℕ):=by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show T≤ T+1 by omega)
  have hphi:(0:ℝ) < Nat.totient q:=by exact_mod_cast Nat.totient_pos.mpr hq
  have hL:0 < Real.log (T+1:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < T+1))
  apply hbase.trans
  rw [div_le_div_iff₀ (mul_pos hphi hL) hphi]
  have hLbound:80*Real.log (N:ℝ)≤8800*Real.log (T+1:ℕ):=by linarith
  nlinarith [mul_le_mul_of_nonneg_right hLbound hphi.le]
end E38
end
section
namespace E38
lemma Zh0 {Ω:Type*} (s:Finset Ω) (hs:s.Nonempty)
    (f:Ω→ℝ) (μ:ℝ):
    (𝔼 ω∈s,(f ω-μ)^2) =
      (𝔼 ω∈s,f ω^2)-2*μ*(𝔼 ω∈s,f ω)+μ^2:=by
  calc
    _=𝔼 ω∈s,(f ω^2-(2*μ)*f ω+μ^2):=by
      apply Finset.expect_congr rfl
      intro ω _hω
      ring
    _=_:=by
      rw [Finset.expect_add_distrib,Finset.expect_sub_distrib,
        ← Finset.mul_expect,Finset.expect_const hs]
lemma Zh1 {ι Ω:Type*} (I:Finset ι) (s:Finset Ω) (f:ι→Ω→ℝ):
    (𝔼 ω∈s,(∑ i∈I,f i ω)^2) =
      ∑ i∈I,∑ j∈I,𝔼 ω∈s,f i ω*f j ω:=by
  simp_rw [pow_two,Finset.sum_mul_sum,Finset.expect_sum_comm]
theorem Zhb {ι Ω:Type*}
    (I:Finset ι) (s:Finset Ω) (hs:s.Nonempty) (f:ι→Ω→ℝ)
    (a d:ι→ℝ) (e:ι→ι→ℝ)
    (ha:∀ i∈I,0≤ a i)
    (hfirst:∀ i∈I,a i-d i≤𝔼 ω∈s,f i ω)
    (hpair:∀ i∈I,∀ j∈I,
      (𝔼 ω∈s,f i ω*f j ω)≤ a i*a j+e i j):
    (𝔼 ω∈s,((∑ i∈I,f i ω)-∑ i∈I,a i)^2) ≤
      (∑ i∈I,∑ j∈I,e i j)+2*(∑ i∈I,a i)*(∑ i∈I,d i):=by
  have hμ:0≤∑ i∈I,a i:=Finset.sum_nonneg ha
  have hfirstSum:(∑ i∈I,a i)-(∑ i∈I,d i) ≤
      𝔼 ω∈s,∑ i∈I,f i ω:=by
    rw [Finset.expect_sum_comm,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hfirst
  have hsecondSum:(𝔼 ω∈s,(∑ i∈I,f i ω)^2) ≤
      (∑ i∈I,a i)^2+(∑ i∈I,∑ j∈I,e i j):=by
    rw [Zh1]
    calc
      _≤∑ i∈I,∑ j∈I,(a i*a j+e i j):=
        Finset.sum_le_sum fun i hi=> Finset.sum_le_sum fun j hj=> hpair i hi j hj
      _=_:=by
        simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
        ring
  rw [Zh0 s hs]
  have hmul:=mul_le_mul_of_nonneg_left hfirstSum (mul_nonneg (by norm_num:(0:ℝ)≤2) hμ)
  nlinarith
theorem Zhc {Ω:Type*} (s:Finset Ω) (f:Ω→ℝ) (μ t:ℝ) (ht:0 < t):
    ((s.filter fun ω=> t≤|f ω-μ|).card:ℝ)/(s.card:ℝ) ≤
      (𝔼 ω∈s,(f ω-μ)^2)/t^2:=by
  classical
  have hcount:((s.filter fun ω=> t≤|f ω-μ|).card:ℝ)*t^2 ≤
      ∑ ω∈s,(f ω-μ)^2:=by
    calc
      _=∑ _ω∈s.filter (fun ω=> t≤|f ω-μ|),t^2:=by simp
      _≤∑ ω∈s.filter (fun ω=> t≤|f ω-μ|),(f ω-μ)^2:=by
        apply Finset.sum_le_sum
        intro ω hω
        have habs:=(Finset.mem_filter.mp hω).2
        nlinarith [sq_abs (f ω-μ)]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω _ _=> sq_nonneg (f ω-μ))
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [Finset.expect_eq_sum_div_card]
  have hdiv:=div_le_div_of_nonneg_right hcount (Nat.cast_nonneg s.card:(0:ℝ)≤ s.card)
  convert hdiv using 1
  ring
end E38
end
section
namespace E38
theorem Zww
    {I:Type*} [Fintype I]
    (w:I→ℝ) (J:Finset I) (k:ℕ)
    (hw:∀ i,0≤ w i)
    (hextend:∀ p∈Fintype.piFinset (fun _:Fin k=> J),
      ∃ U∈((Finset.univ:Finset I).powerset.filter fun U=> U.card≤ k),
        (∀ j,p j∈U)∧(∏ j,w (p j))≤∏ i∈U,w i):
    (∑ i∈J,w i)^k ≤
      (k:ℝ)^k *
        ∑ U∈((Finset.univ:Finset I).powerset.filter fun U=> U.card≤ k),
          ∏ i∈U,w i:=by
  classical
  let P:=Fintype.piFinset (fun _:Fin k=> J)
  let K:=((Finset.univ:Finset I).powerset.filter fun U=> U.card≤ k)
  rw [Finset.sum_pow']
  calc
    (∑ p∈P,∏ j,w (p j)) ≤
        ∑ p∈P,∑ U∈K,
          if ∀ j,p j∈U then ∏ i∈U,w i else 0:=by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨U,hUK,hpU,hpWeight⟩:=hextend p (by simpa [P] using hp)
      calc
        (∏ j,w (p j))≤∏ i∈U,w i:=hpWeight
        _=if ∀ j,p j∈U then ∏ i∈U,w i else 0:=by
          simp [hpU]
        _≤∑ V∈K,
            if ∀ j,p j∈V then ∏ i∈V,w i else 0:=by
          exact Finset.single_le_sum
            (s:=K)
            (f:=fun V =>
              if ∀ j,p j∈V then (∏ i∈V,w i) else (0:ℝ))
            (fun V _hV=> by
              by_cases hpV:∀ j,p j∈V
              · simp [hpV,Finset.prod_nonneg fun i _=> hw i]
              · simp [hpV])
            (by simpa [K] using hUK)
    _=∑ U∈K,∑ p∈P,
          if ∀ j,p j∈U then ∏ i∈U,w i else 0:=by
      rw [Finset.sum_comm]
    _≤∑ U∈K,(k:ℝ)^k*∏ i∈U,w i:=by
      apply Finset.sum_le_sum
      intro U hUK
      have hUcard:U.card≤ k:=(Finset.mem_filter.mp hUK).2
      let good:=P.filter fun p=> ∀ j,p j∈U
      have hgoodSubset:good⊆Fintype.piFinset (fun _:Fin k=> U):=by
        intro p hp
        have hpU:∀ j,p j∈U:=(Finset.mem_filter.mp hp).2
        exact Fintype.mem_piFinset.mpr hpU
      have hgoodCard:good.card≤ k^k:=by
        calc
          good.card≤(Fintype.piFinset (fun _:Fin k=> U)).card:=
            Finset.card_le_card hgoodSubset
          _=U.card^k:=Fintype.card_piFinset_const U k
          _≤ k^k:=Nat.pow_le_pow_left hUcard k
      calc
        (∑ p∈P,
            if ∀ j,p j∈U then ∏ i∈U,w i else 0) =
            (good.card:ℝ)*∏ i∈U,w i:=by
          rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,
            Finset.sum_const,nsmul_eq_mul]
        _≤((k^k:ℕ):ℝ)*∏ i∈U,w i:=by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgoodCard)
            (Finset.prod_nonneg fun i _=> hw i)
        _=(k:ℝ)^k*∏ i∈U,w i:=by
          norm_num
    _=(k:ℝ)^k *
        ∑ U∈K,∏ i∈U,w i:=by
      rw [Finset.mul_sum]
lemma Zqy
    {I J:Type*} [DecidableEq I] (s:Finset J) (f:J→ I) (w:I→ℝ)
    (hw0:∀ i,0≤ w i) (hw1:∀ i,w i≤1):
    (∏ j∈s,w (f j))≤∏ i∈s.image f,w i:=by
  classical
  rw [Finset.prod_comp]
  apply Finset.prod_le_prod
  · intro i _
    exact pow_nonneg (hw0 i) _
  · intro i hi
    apply pow_le_of_le_one (hw0 i) (hw1 i)
    apply Nat.ne_of_gt
    apply Finset.card_pos.mpr
    obtain ⟨j,hj,hji⟩:=Finset.mem_image.mp hi
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,hji⟩⟩
theorem Zwx
    {I:Type*} [Fintype I]
    (w:I→ℝ) (k:ℕ) (hw0:∀ i,0≤ w i) (hw1:∀ i,w i≤1):
    (∑ i,w i)^k≤(k:ℝ)^k *
      ∑ U∈((Finset.univ:Finset I).powerset.filter fun U=> U.card≤ k),
        ∏ i∈U,w i:=by
  classical
  apply Zww w Finset.univ k hw0
  intro p _hp
  let U:Finset I:=Finset.univ.image p
  refine ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩,
    fun j=> Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · exact Zqy Finset.univ p w hw0 hw1
lemma Zwy {I:Type*} (s:Finset I) (b:I→ℝ)
    (hb:∀ i∈s,0≤ b i):
    (∑ U∈s.powerset,∏ i∈U,b i)≤ Real.exp (∑ i∈s,b i):=by
  rw [← Finset.prod_one_add,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi
    linarith [hb i hi]
  · intro i _hi
    simpa only [add_comm] using Real.add_one_le_exp (b i)
open Classical in
theorem Zhg
    {I Ω:Type*} [Fintype I]
    (s:Finset Ω) (w b:I→ℝ) (E:I→Ω→ Prop) (k:ℕ) (C:ℝ)
    (hw0:∀ i,0≤ w i) (hw1:∀ i,w i≤1)
    (hb:∀ i,0≤ b i) (hC:0≤ C)
    (hjoint:∀ U:Finset I,U.card≤ k →
      (𝔼 ω∈s,∏ i∈U,if E i ω then (1:ℝ) else 0)≤ C*∏ i∈U,b i):
    (𝔼 ω∈s,(∑ i,w i*if E i ω then (1:ℝ) else 0)^k) ≤
      C*(k:ℝ)^k*Real.exp (∑ i,w i*b i):=by
  classical
  let K:=(Finset.univ:Finset I).powerset.filter fun U=> U.card≤ k
  have hpoint (ω:Ω):
      (∑ i,w i*if E i ω then (1:ℝ) else 0)^k ≤
        (k:ℝ)^k*∑ U∈K,∏ i∈U,w i*if E i ω then (1:ℝ) else 0:=by
    apply Zwx (fun i=> w i*if E i ω then (1:ℝ) else 0) k
    · intro i
      split_ifs <;> simp [hw0 i]
    · intro i
      split_ifs <;> simp [hw1 i]
  have hsubset (U:Finset I) (hU:U∈K):
      (𝔼 ω∈s,∏ i∈U,w i*if E i ω then (1:ℝ) else 0) ≤
        C*∏ i∈U,w i*b i:=by
    simp_rw [Finset.prod_mul_distrib,← Finset.mul_expect]
    calc
      _≤(∏ i∈U,w i)*(C*∏ i∈U,b i):=
        mul_le_mul_of_nonneg_left (hjoint U (Finset.mem_filter.mp hU).2)
          (Finset.prod_nonneg fun i _=> hw0 i)
      _=_:=by ring
  calc
    _≤𝔼 ω∈s,(k:ℝ)^k *
        ∑ U∈K,∏ i∈U,w i*if E i ω then (1:ℝ) else 0:=
      Finset.expect_le_expect fun ω _=> hpoint ω
    _=(k:ℝ)^k*∑ U∈K,
        𝔼 ω∈s,∏ i∈U,w i*if E i ω then (1:ℝ) else 0:=by
      rw [← Finset.mul_expect,Finset.expect_sum_comm]
    _≤(k:ℝ)^k*∑ U∈K,C*∏ i∈U,w i*b i:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsubset) (by positivity)
    _=C*(k:ℝ)^k*∑ U∈K,∏ i∈U,w i*b i:=by
      rw [← Finset.mul_sum]
      ring
    _≤ C*(k:ℝ)^k *
        ∑ U∈(Finset.univ:Finset I).powerset,∏ i∈U,w i*b i:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun U _ _=> Finset.prod_nonneg fun i _=> mul_nonneg (hw0 i) (hb i))
    _≤_:=mul_le_mul_of_nonneg_left
      (Zwy Finset.univ (fun i=> w i*b i)
        (fun i _=> mul_nonneg (hw0 i) (hb i))) (by positivity)
lemma Zhe {Ω:Type*} (s:Finset Ω) (f:Ω→ℝ)
    {C:ℝ} (hC:0≤ C) (hf:∀ ω∈s,f ω≤ C):(𝔼 ω∈s,f ω)≤ C:=by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  · exact Finset.expect_le hs hf
lemma Zhj {I Ω:Type*} (J:Finset I) (s:Finset Ω)
    (f:I→Ω→ℝ) (K:ℝ)
    (hf:∀ i∈J,∀ ω∈s,0≤ f i ω)
    (hmoment:∀ i∈J,(𝔼 ω∈s,f i ω^50)≤ K):
    (𝔼 ω∈s,(∑ i∈J,f i ω)^50)≤(J.card:ℝ)^50*K:=by
  have hpoint (ω:Ω) (hω:ω∈s):
      (∑ i∈J,f i ω)^50≤(J.card:ℝ)^49*∑ i∈J,f i ω^50:=by
    have h:=Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J (f:=fun i=> f i ω)
      (by norm_num:(1:ℝ)≤50) (fun i hi=> hf i hi ω hω)
    norm_num only [show (50:ℝ)-1=49 by norm_num,Real.rpow_ofNat] at h
    exact h
  calc
    _≤𝔼 ω∈s,(J.card:ℝ)^49*∑ i∈J,f i ω^50:=
      Finset.expect_le_expect hpoint
    _=(J.card:ℝ)^49*∑ i∈J,𝔼 ω∈s,f i ω^50:=by
      rw [← Finset.mul_expect,Finset.expect_sum_comm]
    _≤(J.card:ℝ)^49*∑ _i∈J,K:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmoment) (by positivity)
    _=_:=by simp [pow_succ,mul_assoc]
theorem Zhh {Ω:Type*} (s:Finset Ω) (f:Ω→ℝ)
    (k:ℕ) {U:ℝ} (hU:0 < U) (hf:∀ ω∈s,0≤ f ω):
    ((s.filter fun ω=> U≤ f ω).card:ℝ)/(s.card:ℝ) ≤
      (𝔼 ω∈s,f ω^k)/U^k:=by
  classical
  have hcount:((s.filter fun ω=> U≤ f ω).card:ℝ)*U^k≤∑ ω∈s,f ω^k:=by
    calc
      _=∑ _ω∈s.filter (fun ω=> U≤ f ω),U^k:=by simp
      _≤∑ ω∈s.filter (fun ω=> U≤ f ω),f ω^k:=
        Finset.sum_le_sum fun ω hω=> pow_le_pow_left₀ hU.le (Finset.mem_filter.mp hω).2 k
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω hω _=> pow_nonneg (hf ω hω) _)
  apply (le_div_iff₀ (pow_pos hU k)).mpr
  rw [Finset.expect_eq_sum_div_card]
  have hdiv:=div_le_div_of_nonneg_right hcount (Nat.cast_nonneg s.card:(0:ℝ)≤ s.card)
  convert hdiv using 1
  ring
theorem Zhk {I Ω:Type*} (J:Finset I) (hJ:J.Nonempty)
    (s:Finset Ω) (f:I→Ω→ℝ) (K:ℝ)
    (hf:∀ i∈J,∀ ω∈s,0≤ f i ω)
    (hmoment:∀ i∈J,(𝔼 ω∈s,f i ω^50)≤ K)
    {U:ℝ} (hU:0 < U):
    ((s.filter fun ω=> (J.card:ℝ)*U≤∑ i∈J,f i ω).card:ℝ)/(s.card:ℝ) ≤
      K/U^50:=by
  have hJpos:(0:ℝ) < J.card:=by exact_mod_cast hJ.card_pos
  have hm:=Zhh s (fun ω=> ∑ i∈J,f i ω) 50 (mul_pos hJpos hU)
    (fun ω hω=> Finset.sum_nonneg fun i hi=> hf i hi ω hω)
  have hbound:=Zhj J s f K hf hmoment
  apply hm.trans
  calc
    _≤((J.card:ℝ)^50*K)/((J.card:ℝ)*U)^50:=
      div_le_div_of_nonneg_right hbound (by positivity)
    _=_:=by rw [mul_pow]; field_simp
end E38
end
section
namespace E38
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def Zye (s:ι→ Finset ℕ) (f:∀ i,s i):ℕ:=
  ∏ i,(f i).val
def Zyi (s:ι→ Finset ℕ) (q:ℕ) (a:ZMod q)
    (f:∀ i,s i):ℝ:=by
  classical
  exact if (Zye s f:ZMod q)=a then 1 else 0
omit [DecidableEq ι] in
lemma Zyl (s:ι→ Finset ℕ) (q:ℕ) (a:ZMod q) (f:∀ i,s i):
    Zyi s q a f^2=Zyi s q a f:=by
  classical
  unfold Zyi
  split_ifs <;> norm_num
lemma Zh4 (s:ι→ Finset ℕ) (q:ℕ) (a:ZMod q):
    (𝔼 f:∀ i,s i,Zyi s q a f)=Zym s q a:=by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Zyi,Finset.sum_boole,Zym,Zyh,
    Zye,Fintype.card_pi,Fintype.card_coe,Nat.cast_prod]
omit [DecidableEq ι] in
lemma Zyk (s:ι→ Finset ℕ) {q:ℕ}
    {a b:ZMod q} (hab:a ≠ b) (f:∀ i,s i):
    Zyi s q a f*Zyi s q b f=0:=by
  classical
  unfold Zyi
  split_ifs with ha hb
  · exact (hab (ha.symm.trans hb)).elim
  all_goals norm_num
lemma Zh5 (s:ι→ Finset ℕ) {q:ℕ} {a b:ZMod q}
    (hab:a ≠ b):
    (𝔼 f:∀ i,s i,Zyi s q a f*Zyi s q b f)=0:=by
  simp only [Zyk s hab,Finset.expect_const_zero]
theorem Zh2 (s:Fin 10→ Finset ℕ)
    {q:ℕ} [NeZero q] {a:ZMod q} (ha:IsUnit a)
    (hs:∀ i p,p∈s i→ p.Prime) (hne:∀ i,(s i).Nonempty):
    |(𝔼 f:∀ i,s i,Zyi s q a f)-1/(q.totient:ℝ)| ≤
      Zxm s q:=by
  rw [Zh4]
  have h:=Zxq s ha hs hne
  have heq:((Zym s q a-1/(q.totient:ℝ):ℝ):ℂ) =
      (Zym s q a:ℂ)-1/(q.totient:ℂ):=by push_cast; rfl
  rw [← heq] at h
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h
def Zc6 {p q:ℕ} (hpq:p.Coprime q) (a:ZMod p) (b:ZMod q):
    ZMod (p*q):=(ZMod.chineseRemainder hpq).symm (a,b)
lemma Zc7 {p q:ℕ} (hpq:p.Coprime q)
    {a:ZMod p} {b:ZMod q} (ha:IsUnit a) (hb:IsUnit b):
    IsUnit (Zc6 hpq a b):=by
  have hprod:IsUnit (a,b):=by
    obtain ⟨ua,rfl⟩:=ha
    obtain ⟨ub,rfl⟩:=hb
    exact ⟨⟨(ua,ub),(↑ua⁻¹,↑ub⁻¹),by simp,by simp⟩,rfl⟩
  exact hprod.map (ZMod.chineseRemainder hpq).symm.toMonoidHom
lemma Zn9 {p q:ℕ} (hpq:p.Coprime q)
    (a:ZMod p) (b:ZMod q) (n:ℕ):
    ((n:ZMod p)=a∧(n:ZMod q)=b) ↔
      (n:ZMod (p*q))=Zc6 hpq a b:=by
  constructor
  · rintro ⟨ha,hb⟩
    apply (ZMod.chineseRemainder hpq).injective
    rw [map_natCast,Zc6,RingEquiv.apply_symm_apply]
    exact Prod.ext ha hb
  · intro h
    have heq:=congrArg (ZMod.chineseRemainder hpq) h
    rw [map_natCast,Zc6,RingEquiv.apply_symm_apply] at heq
    exact Prod.mk.inj heq
omit [DecidableEq ι] in
lemma Zyj (s:ι→ Finset ℕ) {p q:ℕ}
    (hpq:p.Coprime q) (a:ZMod p) (b:ZMod q) (f:∀ i,s i):
    Zyi s p a f*Zyi s q b f =
      Zyi s (p*q) (Zc6 hpq a b) f:=by
  classical
  unfold Zyi
  simp only [← Zn9 hpq]
  split_ifs <;> simp_all
theorem Zh3 (s:Fin 10→ Finset ℕ)
    {p q:ℕ} [NeZero p] [NeZero q] (hpq:p.Coprime q)
    {a:ZMod p} {b:ZMod q} (ha:IsUnit a) (hb:IsUnit b)
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty):
    |(𝔼 f:∀ i,s i,Zyi s p a f*Zyi s q b f) -
      (1/(p.totient:ℝ))*(1/(q.totient:ℝ))|≤ Zxm s (p*q):=by
  have h:=Zh2 s (Zc7 hpq ha hb) hs hne
  simp only [Zyj s hpq]
  simpa only [Nat.totient_mul hpq,Nat.cast_mul,one_div,mul_inv_rev,mul_comm] using h
end
end E38
end
section
namespace E38
noncomputable section
def Zq1 (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H:ℕ)
    (a:∀ p:ℕ,Fin H→ ZMod p) (f:∀ i,s i):ℝ:=
  ∑ p∈t,∑ j:Fin H,Zyi s p (a p j) f
lemma Zqk (s:Fin 10→ Finset ℕ) {p:ℕ}
    (hp:p.Prime) (a:ZMod p) (ha:IsUnit a)
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty):
    (1/(p.totient:ℝ))-Zxm s p ≤
        𝔼 f:∀ i,s i,Zyi s p a f:=by
  let:NeZero p:=⟨hp.ne_zero⟩
  have h:=(abs_le.mp (Zh2 s ha hs hne)).1
  linarith
lemma Zql (s:Fin 10→ Finset ℕ) {H:ℕ}
    (t:Finset ℕ) (a:∀ p:ℕ,Fin H→ ZMod p)
    (ht:∀ p∈t,p.Prime) (ha:∀ p∈t,∀ j,IsUnit (a p j))
    (hinj:∀ p∈t,Function.Injective (a p))
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty)
    (i j:ℕ × Fin H) (hi:i∈t ×ˢ Finset.univ) (hj:j∈t ×ˢ Finset.univ):
    (𝔼 f:∀ k,s k,
      Zyi s i.1 (a i.1 i.2) f *
        Zyi s j.1 (a j.1 j.2) f) ≤
      (1/(i.1.totient:ℝ))*(1/(j.1.totient:ℝ)) +
        ((if i=j then (1/(i.1.totient:ℝ))+Zxm s i.1 else 0) +
          Zxm s (i.1*j.1)):=by
  classical
  have hip:=(Finset.mem_product.mp hi).1
  have hjp:=(Finset.mem_product.mp hj).1
  let:NeZero i.1:=⟨(ht i.1 hip).ne_zero⟩
  let:NeZero j.1:=⟨(ht j.1 hjp).ne_zero⟩
  by_cases hij:i=j
  · subst j
    simp only [ite_true,← pow_two,Zyl]
    have h:=(abs_le.mp (Zh2 s (ha i.1 hip i.2) hs hne)).2
    have hD:=Zxo s (i.1^2)
    nlinarith [sq_nonneg (1/(i.1.totient:ℝ))]
  · rw [if_neg hij,zero_add]
    by_cases hpq:i.1=j.1
    · have hres:a i.1 i.2 ≠ a i.1 j.2:=by
        intro heq
        exact hij (Prod.ext hpq (hinj i.1 hip heq))
      have heq:Zyi s j.1 (a j.1 j.2) =
          Zyi s i.1 (a i.1 j.2):=
        congrArg (fun p:ℕ=> Zyi s p (a p j.2)) hpq.symm
      rw [heq,Zh5 s hres]
      exact add_nonneg (by positivity) (Zxo _ _)
    · have hcop:i.1.Coprime j.1:=(Nat.coprime_primes (ht i.1 hip) (ht j.1 hjp)).mpr hpq
      have h:=(abs_le.mp (Zh3 s hcop
        (ha i.1 hip i.2) (ha j.1 hjp j.2) hs hne)).2
      linarith
lemma Zw4 (t:Finset ℕ) (H:ℕ) (F:ℕ→ℝ):
    (∑ i∈t ×ˢ (Finset.univ:Finset (Fin H)),F i.1)=(H:ℝ)*∑ p∈t,F p:=by
  rw [Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.mul_sum]
lemma Zw6 (t:Finset ℕ) (H:ℕ) (F:ℕ→ℕ→ℝ):
    (∑ i∈t ×ˢ (Finset.univ:Finset (Fin H)),
      ∑ j∈t ×ˢ (Finset.univ:Finset (Fin H)),F i.1 j.1) =
        (H:ℝ)^2*∑ p∈t,∑ q∈t,F p q:=by
  simp_rw [Zw4,← Finset.mul_sum]
  rw [Zw4 t H (fun p=> ∑ q∈t,F p q)]
  ring
lemma Zw5 (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H:ℕ):
    (∑ i∈t ×ˢ (Finset.univ:Finset (Fin H)),
      ∑ j∈t ×ˢ (Finset.univ:Finset (Fin H)),
        ((if i=j then (1/(i.1.totient:ℝ))+Zxm s i.1 else 0) +
          Zxm s (i.1*j.1))) =
      (H:ℝ)*(∑ p∈t,1/(p.totient:ℝ)) +
        (H:ℝ)*(∑ p∈t,Zxm s p) +
        (H:ℝ)^2*(∑ p∈t,∑ q∈t,Zxm s (p*q)):=by
  classical
  simp_rw [Finset.sum_add_distrib]
  have hdiag:(∑ i∈t ×ˢ (Finset.univ:Finset (Fin H)),
      ∑ j∈t ×ˢ (Finset.univ:Finset (Fin H)),
        if i=j then (1/(i.1.totient:ℝ))+Zxm s i.1 else 0) =
      ∑ i∈t ×ˢ (Finset.univ:Finset (Fin H)),
        ((1/(i.1.totient:ℝ))+Zxm s i.1):=by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  rw [hdiag,Zw6 t H (fun p q=> Zxm s (p*q)),
    Zw4 t H (fun p=> (1/(p.totient:ℝ))+Zxm s p),
    Finset.sum_add_distrib]
  ring
lemma Zq4
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H:ℕ) (a:∀ p:ℕ,Fin H→ ZMod p)
    (ht:∀ p∈t,p.Prime) (ha:∀ p∈t,∀ j,IsUnit (a p j))
    (hinj:∀ p∈t,Function.Injective (a p))
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty):
    (𝔼 f:∀ i,s i,
      (Zq1 s t H a f-(H:ℝ)*∑ p∈t,1/(p.totient:ℝ))^2) ≤
      (H:ℝ)*(∑ p∈t,1/(p.totient:ℝ)) +
        (H:ℝ)*(∑ p∈t,Zxm s p) +
        (H:ℝ)^2*(∑ p∈t,∑ q∈t,Zxm s (p*q)) +
        2*((H:ℝ)*∑ p∈t,1/(p.totient:ℝ)) *
          ((H:ℝ)*∑ p∈t,Zxm s p):=by
  classical
  let I:=t ×ˢ (Finset.univ:Finset (Fin H))
  have hΩ:(Finset.univ:Finset (∀ i,s i)).Nonempty:=
    ⟨fun i=> ⟨Classical.choose (hne i),Classical.choose_spec (hne i)⟩,Finset.mem_univ _⟩
  have hfinite:=Zhb I Finset.univ hΩ
    (fun i f=> Zyi s i.1 (a i.1 i.2) f)
    (fun i=> 1/(i.1.totient:ℝ)) (fun i=> Zxm s i.1)
    (fun i j=> (if i=j then (1/(i.1.totient:ℝ))+Zxm s i.1 else 0) +
      Zxm s (i.1*j.1))
    (fun i _=> by positivity)
    (fun i hi=> Zqk s (ht i.1 (Finset.mem_product.mp hi).1)
      (a i.1 i.2) (ha i.1 (Finset.mem_product.mp hi).1 i.2) hs hne)
    (fun i hi j hj=> Zql s t a ht ha hinj hs hne i j hi hj)
  dsimp only [I] at hfinite
  rw [Zw5,Zw4 t H (fun p=> 1/(p.totient:ℝ)),
    Zw4 t H (Zxm s)] at hfinite
  have hW (f:∀ i,s i):
      (∑ i∈t ×ˢ (Finset.univ:Finset (Fin H)),
        Zyi s i.1 (a i.1 i.2) f)=Zq1 s t H a f:=
    Finset.sum_product _ _ _
  simp_rw [hW] at hfinite
  exact hfinite
lemma Zqb (H:ℕ) {r d e:ℝ}
    (hr0:0≤ r) (hd0:0≤ d) (he0:0≤ e):
    (H:ℝ)*r+(H:ℝ)*d+(H:ℝ)^2*e +
      2*((H:ℝ)*r)*((H:ℝ)*d) ≤
        (H:ℝ)*r+2*(H:ℝ)^2*(1+r)*(d+e):=by
  have hH:(H:ℝ)≤(H:ℝ)^2:=by
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · norm_num
    · have hH1:(1:ℝ)≤ H:=by exact_mod_cast hH
      nlinarith
  have hhd:=mul_le_mul_of_nonneg_right hH hd0
  have hde:d≤ d+e:=by linarith
  have hmain:=mul_le_mul_of_nonneg_left hde
    (by positivity:0≤2*(H:ℝ)^2*r)
  have hnonneg:0≤(H:ℝ)^2*(d+e):=by positivity
  nlinarith
theorem Zq2
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H:ℕ) (a:∀ p:ℕ,Fin H→ ZMod p)
    (ht:∀ p∈t,p.Prime) (ha:∀ p∈t,∀ j,IsUnit (a p j))
    (hinj:∀ p∈t,Function.Injective (a p))
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty):
    (𝔼 f:∀ i,s i,
      (Zq1 s t H a f-(H:ℝ)*∑ p∈t,1/(p.totient:ℝ))^2) ≤
      (H:ℝ)*(∑ p∈t,1/(p.totient:ℝ)) +
        2*(H:ℝ)^2*(1+∑ p∈t,1/(p.totient:ℝ)) *
          Zm7 t (Zxm s):=by
  refine (Zq4 s t H a ht ha hinj hs hne).trans ?_
  exact Zqb H
    (Finset.sum_nonneg fun _ _=> by positivity)
    (Finset.sum_nonneg fun p _=> Zxo s p)
    (Finset.sum_nonneg fun p _=> Finset.sum_nonneg fun q _ =>
      Zxo s (p*q))
lemma Zqc (H:ℕ) {r S E:ℝ}
    (hr:0≤ r) (hrS:r≤ S) (hE:0≤ E) (hsmall:(H:ℝ)*E≤1):
    (H:ℝ)*r+2*(H:ℝ)^2*(1+r)*E≤(H:ℝ)*(2+3*S):=by
  have hH:(0:ℝ)≤ H:=Nat.cast_nonneg _
  have hS:0≤ S:=hr.trans hrS
  calc
    _=(H:ℝ)*r+(2*(H:ℝ)*(1+r))*((H:ℝ)*E):=by ring
    _≤(H:ℝ)*S+(2*(H:ℝ)*(1+S))*1:=
      add_le_add (mul_le_mul_of_nonneg_left hrS hH)
        (mul_le_mul (by gcongr) hsmall (mul_nonneg hH hE) (by positivity))
    _=_:=by ring
theorem Zq3
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H:ℕ) (a:∀ p:ℕ,Fin H→ ZMod p)
    (ht:∀ p∈t,p.Prime) (ha:∀ p∈t,∀ j,IsUnit (a p j))
    (hinj:∀ p∈t,Function.Injective (a p))
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty)
    {S:ℝ} (hS:(∑ p∈t,1/(p.totient:ℝ))≤ S)
    (hsmall:(H:ℝ)*Zm7 t (Zxm s)≤1):
    (𝔼 f:∀ i,s i,
      (Zq1 s t H a f-(H:ℝ)*∑ p∈t,1/(p.totient:ℝ))^2) ≤
        (H:ℝ)*(2+3*S):=by
  refine (Zq2 s t H a ht ha hinj hs hne).trans ?_
  apply Zqc H (Finset.sum_nonneg fun _ _=> by positivity) hS
    _ hsmall
  exact add_nonneg (Finset.sum_nonneg fun p _=> Zxo s p)
    (Finset.sum_nonneg fun p _=> Finset.sum_nonneg fun q _ =>
      Zxo s (p*q))
lemma Zhm {Ω:Type*} [Fintype Ω]
    (f:Ω→ℝ) {μ b t:ℝ} (ht:0 < t) (hbt:μ+t≤ b):
    ((Finset.univ.filter fun ω=> b≤ f ω).card:ℝ)/(Fintype.card Ω:ℝ) ≤
      (𝔼 ω,(f ω-μ)^2)/t^2:=by
  classical
  have hsub:(Finset.univ.filter fun ω=> b≤ f ω) ⊆
      (Finset.univ.filter fun ω=> t≤|f ω-μ|):=by
    intro ω hω
    have hb:=(Finset.mem_filter.mp hω).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith [le_abs_self (f ω-μ)]⟩
  have hcard:((Finset.univ.filter fun ω=> b≤ f ω).card:ℝ) ≤
      ((Finset.univ.filter fun ω=> t≤|f ω-μ|).card:ℝ):=by
    exact_mod_cast Finset.card_le_card hsub
  refine (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)).trans ?_
  simpa only [Finset.card_univ] using Zhc Finset.univ f μ t ht
theorem Zq5
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H:ℕ) (a:∀ p:ℕ,Fin H→ ZMod p)
    (ht:∀ p∈t,p.Prime) (ha:∀ p∈t,∀ j,IsUnit (a p j))
    (hinj:∀ p∈t,Function.Injective (a p))
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty)
    {S U:ℝ} (hS:(∑ p∈t,1/(p.totient:ℝ))≤ S)
    (hsmall:(H:ℝ)*Zm7 t (Zxm s)≤1)
    (hH:0 < H) (hU:0 < U) (hUS:2*S≤ U):
    ((Finset.univ.filter fun f:∀ i,s i =>
      (H:ℝ)*U≤ Zq1 s t H a f).card:ℝ) /
        (Fintype.card (∀ i,s i):ℝ)≤4*(2+3*S)/((H:ℝ)*U^2):=by
  classical
  have hHR:(0:ℝ) < H:=by exact_mod_cast hH
  have hgap:(H:ℝ)*(∑ p∈t,1/(p.totient:ℝ))+(H:ℝ)*U/2 ≤
      (H:ℝ)*U:=by
    have h:=mul_le_mul_of_nonneg_left hS hHR.le
    have h':=mul_le_mul_of_nonneg_left hUS hHR.le
    nlinarith
  have hcheb:=Zhm
    (Zq1 s t H a) (by positivity:0 < (H:ℝ)*U/2) hgap
  have hvar:=Zq3 s t H a
    ht ha hinj hs hne hS hsmall
  refine hcheb.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq ?_)
  field_simp
  ring
end
end E38
end
section
namespace E38
noncomputable section
def Zrp (c:∀ p:ℕ,(ZMod p)ˣ) {H:ℕ} (p:ℕ) (j:Fin H):ZMod p:=
  (c p:ZMod p)*((j.val+1:ℕ):ZMod p)
lemma Zrr (c:∀ p:ℕ,(ZMod p)ˣ) {H p:ℕ}
    (hp:p.Prime) (hH:H < p) (j:Fin H):IsUnit (Zrp c p j):=by
  have hjpos:0 < j.val+1:=by omega
  have hjp:j.val+1 < p:=by have:=j.isLt; omega
  have hcop:(j.val+1).Coprime p:=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hjpos hjp)).symm
  exact (c p).isUnit.mul ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
lemma Zrq (c:∀ p:ℕ,(ZMod p)ˣ) {H p:ℕ}
    (hH:H < p):Function.Injective (Zrp c (H:=H) p):=by
  intro i j hij
  have hcast:((i.val+1:ℕ):ZMod p)=((j.val+1:ℕ):ZMod p):=
    (c p).isUnit.mul_left_cancel hij
  have hi:i.val+1 < p:=by have:=i.isLt; omega
  have hj:j.val+1 < p:=by have:=j.isLt; omega
  have hval:=congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at hval
  apply Fin.ext
  omega
def Zne (c p:ℕ):(ZMod p)ˣ:=
  if h:c.Coprime p then ZMod.unitOfCoprime c h else 1
lemma Znf {c p:ℕ} (hc:c.Coprime p):
    (Zne c p:ZMod p)=c:=by
  unfold Zne
  rw [dif_pos hc]
  exact ZMod.coe_unitOfCoprime c hc
def Zte (c:ℕ) (ε:ℤˣ) (p:ℕ):(ZMod p)ˣ:=
  -(Zne c p)⁻¹*Units.map (Int.castRingHom (ZMod p)).toMonoidHom ε
lemma Zyy {p:ℕ} (c e:(ZMod p)ˣ) (x h:ZMod p):
    (c:ZMod p)*x+(e:ZMod p)*h=0 ↔
      x=((-c⁻¹*e:(ZMod p)ˣ):ZMod p)*h:=by
  have heq:(c:ZMod p)*(((-c⁻¹*e:(ZMod p)ˣ):ZMod p)*h) =
      -((e:ZMod p)*h):=by simp [← mul_assoc]
  constructor
  · intro hx
    apply c.isUnit.mul_left_cancel
    rw [heq]
    exact eq_neg_of_add_eq_zero_left hx
  · intro hx
    rw [hx,heq]
    ring
lemma Ztt {c p H:ℕ} (ε:ℤˣ) (hc:c.Coprime p)
    (j:Fin H) (V:ℕ):
    ((p:ℤ)∣(c*V:ℕ)+(ε:ℤ)*(j.val+1:ℕ)) ↔
      (V:ZMod p)=Zrp (Zte c ε) p j:=by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [← Znf hc]
  exact Zyy (Zne c p)
    (Units.map (Int.castRingHom (ZMod p)).toMonoidHom ε) V (j.val+1:ℕ)
def Zto (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H c:ℕ) (ε:ℤˣ)
    (f:∀ i,s i):ℝ:=
  ∑ p∈t,∑ j:Fin H,
    if (p:ℤ)∣(c*Zye s f:ℕ)+(ε:ℤ)*(j.val+1:ℕ) then 1 else 0
lemma Ztp (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H c:ℕ) (ε:ℤˣ)
    (hc:∀ p∈t,c.Coprime p) (f:∀ i,s i):
    Zto s t H c ε f =
      Zq1 s t H (Zrp (Zte c ε)) f:=by
  classical
  unfold Zto Zq1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro j _hj
  simp only [Zyi,Ztt ε (hc p hp)]
theorem Ztr
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H c:ℕ) (ε:ℤˣ)
    (ht:∀ p∈t,p.Prime) (hHt:∀ p∈t,H < p) (hc:∀ p∈t,c.Coprime p)
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty)
    {S U:ℝ} (hS:(∑ p∈t,1/(p.totient:ℝ))≤ S)
    (hsmall:(H:ℝ)*Zm7 t (Zxm s)≤1)
    (hH:0 < H) (hU:0 < U) (hUS:2*S≤ U):
    ((Finset.univ.filter fun f:∀ i,s i =>
      (H:ℝ)*U≤ Zto s t H c ε f).card:ℝ) /
        (Fintype.card (∀ i,s i):ℝ)≤4*(2+3*S)/((H:ℝ)*U^2):=by
  classical
  simp only [Ztp s t H c ε hc]
  exact Zq5 s t H (Zrp (Zte c ε)) ht
    (fun p hp j=> Zrr _ (ht p hp) (hHt p hp) j)
    (fun p hp=> Zrq _ (hHt p hp)) hs hne hS hsmall hH hU hUS
lemma Ztu {c p H:ℕ} (ε:ℤˣ)
    (hp:p.Prime) (hH:H < p) (hc:¬ c.Coprime p) (j:Fin H) (V:ℕ):
    ¬ ((p:ℤ)∣(c*V:ℕ)+(ε:ℤ)*(j.val+1:ℕ)):=by
  have hpc:p∣c:=by
    by_contra h
    exact hc ((hp.coprime_iff_not_dvd.mpr h).symm)
  have hcz:(c:ZMod p)=0:=(ZMod.natCast_eq_zero_iff c p).mpr hpc
  intro hdiv
  have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    hcz,zero_mul,zero_add] at hz
  have hε:IsUnit ((ε:ℤ):ZMod p):=ε.isUnit.map (Int.castRingHom (ZMod p))
  have hjz:((j.val+1:ℕ):ZMod p)=0:=hε.mul_left_cancel (by simpa using hz)
  have hjdiv:=(ZMod.natCast_eq_zero_iff (j.val+1) p).mp hjz
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by have:=j.isLt; omega) hjdiv
lemma Ztq
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H c:ℕ) (ε:ℤˣ)
    (ht:∀ p∈t,p.Prime) (hHt:∀ p∈t,H < p) (f:∀ i,s i):
    Zto s t H c ε f =
      Zto s (t.filter fun p=> c.Coprime p) H c ε f:=by
  classical
  unfold Zto
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hcp:¬ c.Coprime p:=fun h=> hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
  apply Finset.sum_eq_zero
  intro j _hj
  exact if_neg (Ztu ε (ht p hp) (hHt p hp) hcp j _)
lemma Zmc {u t:Finset ℕ} (hut:u⊆t) (F:ℕ→ℝ)
    (hF:∀ n,0≤ F n):Zm7 u F≤ Zm7 t F:=by
  unfold Zm7
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg hut (fun n _ _=> hF n)
  · calc
      _≤∑ p∈u,∑ q∈t,F (p*q):=
        Finset.sum_le_sum fun p _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hut (fun q _ _=> hF (p*q))
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hut
        (fun p _ _=> Finset.sum_nonneg fun q _=> hF (p*q))
theorem Zts
    (s:Fin 10→ Finset ℕ) (t:Finset ℕ) (H c:ℕ) (ε:ℤˣ)
    (ht:∀ p∈t,p.Prime) (hHt:∀ p∈t,H < p)
    (hs:∀ i r,r∈s i→ r.Prime) (hne:∀ i,(s i).Nonempty)
    {S U:ℝ} (hS:(∑ p∈t,1/(p.totient:ℝ))≤ S)
    (hsmall:(H:ℝ)*Zm7 t (Zxm s)≤1)
    (hH:0 < H) (hU:0 < U) (hUS:2*S≤ U):
    ((Finset.univ.filter fun f:∀ i,s i =>
      (H:ℝ)*U≤ Zto s t H c ε f).card:ℝ) /
        (Fintype.card (∀ i,s i):ℝ)≤4*(2+3*S)/((H:ℝ)*U^2):=by
  classical
  let u:=t.filter fun p=> c.Coprime p
  have hut:u⊆t:=Finset.filter_subset _ _
  have heq:Zto s t H c ε=Zto s u H c ε:=by
    funext f
    exact Ztq s t H c ε ht hHt f
  rw [heq]
  apply Ztr s u H c ε
    (fun p hp=> ht p (hut hp)) (fun p hp=> hHt p (hut hp))
    (fun p hp=> (Finset.mem_filter.mp hp).2) hs hne
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hut (fun _ _ _=> by positivity)).trans hS
  · exact (mul_le_mul_of_nonneg_left
      (Zmc hut _ (Zxo s))
      (Nat.cast_nonneg H)).trans hsmall
  · exact hH
  · exact hU
  · exact hUS
theorem Zgs:
    ∃ C K U₀:ℝ,0 < C∧0 < K∧0 < U₀∧∃ T₀:ℕ,
      ∀ T:ℕ,T₀≤ T→∀ N:Fin 10→ℕ,
        (∀ i,T^90≤ N i)→(∀ i,N i≤ T^110) →
        ∀ H:ℕ,0 < H→ H≤ T →
          (H:ℝ)*(C*((Real.log T)^5/(T:ℝ)))≤1 →
          ∀ (c:ℕ) (ε:ℤˣ) (U:ℝ),U₀≤ U →
            ((Finset.univ.filter fun f:∀ i,bandP (N i) =>
                (H:ℝ)*U≤ Zto (fun i=> bandP (N i))
                  (Zlv T) H c ε f).card:ℝ) /
              (Fintype.card (∀ i,bandP (N i)):ℝ)≤ K/((H:ℝ)*U^2):=by
  obtain ⟨C,hC,Tm,hm⟩:=Zgz
  obtain ⟨S,hS0,hS⟩:=Zg5
  obtain ⟨Tp,hp⟩:=Filter.eventually_atTop.mp Zew
  refine ⟨C,4*(2+3*S),2*S+1,hC,by positivity,by positivity,
    max Tm (max Tp 2),fun T hT N hNlo hNhi H hH hHT hsmall c ε U hU=> ?_⟩
  have hTm:Tm≤ T:=(le_max_left _ _).trans hT
  have hTp:Tp≤ T:=(le_max_left Tp 2).trans ((le_max_right Tm _).trans hT)
  have hT2:2≤ T:=(le_max_right Tp 2).trans ((le_max_right Tm _).trans hT)
  have hTpow:T≤ T^90:=by
    calc
      T=T^1:=by simp
      _≤_:=Nat.pow_le_pow_right (by omega) (by decide)
  have hne (i:Fin 10):(bandP (N i)).Nonempty:=
    (hp (N i) (hTp.trans (hTpow.trans (hNlo i)))).1
  have hmix:=hm T hTm N hNlo hNhi
  apply Zts
    (fun i=> bandP (N i)) (Zlv T) H c ε
    (fun p hp=> Zly hp)
    (fun p hp=> hHT.trans_lt (Zlx hp))
    (fun i r hr=> Ze2 hr) hne (hS T hT2)
  · exact (mul_le_mul_of_nonneg_left hmix (Nat.cast_nonneg H)).trans hsmall
  · exact hH
  · linarith
  · linarith
end
end E38
end
section
namespace E38
lemma Zya (t:Finset ℕ) (ht:∀ p∈t,p.Prime):
    Nat.totient (∏ p∈t,p)=∏ p∈t,Nat.totient p:=by
  classical
  induction t using Finset.induction_on with
  | empty=> simp
  | @insert p t hpt ih =>
    have hp:=ht p (Finset.mem_insert_self _ _)
    have ht':∀ r∈t,r.Prime:=fun r hr=> ht r (Finset.mem_insert_of_mem hr)
    have hc:p.Coprime (∏ r∈t,r):=Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (ht' r hr)).mpr (by intro h; exact hpt (h ▸ hr))
    rw [Finset.prod_insert hpt,Nat.totient_mul hc,Finset.prod_insert hpt,ih ht']
def Zuo (c:ℕ) (h:ℤ) (p r:ℕ):Prop:=
  (p:ℤ)∣(c*r:ℕ)+h
lemma Zup {c p:ℕ} {h:ℤ}
    (hp:p.Prime) (hph:¬ (p:ℤ)∣h) (hc:¬ c.Coprime p) (r:ℕ):
    ¬ Zuo c h p r:=by
  have hpc:p∣c:=by
    by_contra hnot
    exact hc (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hpcr:(p:ℤ)∣(c*r:ℕ):=by
    exact_mod_cast hpc.trans (dvd_mul_right c r)
  intro hhit
  have hdiff:=dvd_sub hhit hpcr
  exact hph (by simpa only [add_sub_cancel_left] using hdiff)
lemma Zqf (t:Finset ℕ) (ht:∀ p∈t,p.Prime)
    (n:ℤ) (hd:∀ p∈t,(p:ℤ)∣n):
    ((∏ p∈t,p:ℕ):ℤ)∣n:=by
  rw [Int.natCast_dvd]
  exact Finset.prod_primes_dvd n.natAbs (fun p hp=> (ht p hp).prime)
    (fun p hp=> Int.natCast_dvd.mp (hd p hp))
open Classical in
theorem Zuq
    {T N:ℕ} (hT:1≤ T)
    (hAP:∀ q:ℕ,0 < q→ q≤ T^50→∀ a:ZMod q,
      (Zdt N q a:ℝ)/((bandP N).card:ℝ) ≤
        8800/(Nat.totient q:ℝ))
    (c:ℕ) (h:ℤ) (t:Finset ℕ)
    (ht:∀ p∈t,p.Prime) (htT:∀ p∈t,p≤ T)
    (hth:∀ p∈t,¬ (p:ℤ)∣h) (hcard:t.card≤50):
    (𝔼 r∈bandP N,
      ∏ p∈t,if Zuo c h p r then (1:ℝ) else 0) ≤
      8800*∏ p∈t,(1:ℝ)/Nat.totient p:=by
  classical
  by_cases hc:∀ p∈t,c.Coprime p
  · let q:=∏ p∈t,p
    have hq:0 < q:=Finset.prod_pos fun p hp=> (ht p hp).pos
    have hqT:q≤ T^50:=by
      calc
        q≤∏ _p∈t,T:=Finset.prod_le_prod' htT
        _=T^t.card:=by simp
        _≤ T^50:=Nat.pow_le_pow_right hT hcard
    have hcop:c.Coprime q:=Nat.Coprime.prod_right hc
    let u:(ZMod q)ˣ:=ZMod.unitOfCoprime c hcop
    let a:ZMod q:=((-u⁻¹:(ZMod q)ˣ):ZMod q)*(h:ZMod q)
    have hpoint (r:ℕ):
        (∏ p∈t,if Zuo c h p r then (1:ℝ) else 0) ≤
          if (r:ZMod q)=a then (1:ℝ) else 0:=by
      rw [Finset.prod_boole]
      by_cases hevent:∀ p∈t,Zuo c h p r
      · have hdiv:(q:ℤ)∣(c*r:ℕ)+h:=
          Zqf t ht _ hevent
        have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdiv
        simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at hz
        have huc:(u:ZMod q)=c:=ZMod.coe_unitOfCoprime c hcop
        rw [← huc] at hz
        have ha:(r:ZMod q)=a:=by
          have hz':(u:ZMod q)*(r:ZMod q)+((1:(ZMod q)ˣ):ZMod q)*h=0:=by
            simpa using hz
          simpa [a] using (Zyy u 1 r h).mp hz'
        rw [if_pos ha]
        split_ifs
        norm_num
      · simp only [if_neg hevent]
        split_ifs <;> norm_num
    calc
      _≤𝔼 r∈bandP N,if (r:ZMod q)=a then (1:ℝ) else 0:=
        Finset.expect_le_expect fun r _=> hpoint r
      _=(Zdt N q a:ℝ)/((bandP N).card:ℝ):=by
        rw [Finset.expect_eq_sum_div_card,Finset.sum_boole]
        rfl
      _≤8800/(Nat.totient q:ℝ):=hAP q hq hqT a
      _=_:=by
        dsimp [q]
        rw [Zya t ht]
        simp only [Nat.cast_prod,div_eq_mul_inv,one_mul,Finset.prod_inv_distrib]
  · push Not at hc
    obtain ⟨p,hp,hpc⟩:=hc
    have hz (r:ℕ):
        (∏ l∈t,if Zuo c h l r then (1:ℝ) else 0)=0:=by
      apply Finset.prod_eq_zero hp
      simp [Zup (ht p hp) (hth p hp) hpc r]
    simp only [hz,Finset.expect_const_zero]
    positivity
open Classical in
noncomputable def Zo4 (t:Finset ℕ) (T c:ℕ) (h:ℤ) (r:ℕ):ℝ:=
  ∑ p∈t,(Real.log p/Real.log T) *
    if Zuo c h p r then (1:ℝ) else 0
theorem Zo5
    {T N:ℕ} (hT:2≤ T)
    (hAP:∀ q:ℕ,0 < q→ q≤ T^50→∀ a:ZMod q,
      (Zdt N q a:ℝ)/((bandP N).card:ℝ) ≤
        8800/(Nat.totient q:ℝ))
    (c:ℕ) (h:ℤ) (t:Finset ℕ)
    (ht:∀ p∈t,p.Prime) (htT:∀ p∈t,p≤ T)
    (hth:∀ p∈t,¬ (p:ℤ)∣h):
    (𝔼 r∈bandP N,Zo4 t T c h r^50) ≤
      8800*(50:ℝ)^50 *
        Real.exp (∑ p∈t,(Real.log p/Real.log T)*(1/(Nat.totient p:ℝ))):=by
  classical
  let w (p:t):ℝ:=Real.log p.1/Real.log T
  let b (p:t):ℝ:=1/Nat.totient p.1
  let E (p:t) (r:ℕ):=Zuo c h p.1 r
  have hlogT:0 < Real.log (T:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < T))
  have hw0 (p:t):0≤ w p:=div_nonneg (Real.log_natCast_nonneg _) hlogT.le
  have hw1 (p:t):w p≤1:=by
    apply (div_le_one hlogT).mpr
    exact Real.log_le_log (by exact_mod_cast (ht p.1 p.2).pos) (by exact_mod_cast htT p.1 p.2)
  have hjoint (U:Finset t) (hU:U.card≤50):
      (𝔼 r∈bandP N,∏ p∈U,if E p r then (1:ℝ) else 0) ≤
        8800*∏ p∈U,b p:=by
    let u:Finset ℕ:=U.image Subtype.val
    have hsub:u⊆t:=by
      intro p hp
      obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hp
      exact r.2
    have hj:=Zuq (T:=T) (N:=N) (by omega) hAP c h u
      (fun p hp=> ht p (hsub hp)) (fun p hp=> htT p (hsub hp))
      (fun p hp=> hth p (hsub hp)) (Finset.card_image_le.trans hU)
    have hprod (r:ℕ):
        (∏ p∈u,if Zuo c h p r then (1:ℝ) else 0) =
          ∏ p∈U,if E p r then (1:ℝ) else 0:=by
      rw [show u=U.image Subtype.val from rfl,Finset.prod_image]
      exact fun _ _ _ _ h=> Subtype.ext h
    have hbprod:(∏ p∈u,(1:ℝ)/Nat.totient p)=∏ p∈U,b p:=by
      rw [show u=U.image Subtype.val from rfl,Finset.prod_image]
      exact fun _ _ _ _ h=> Subtype.ext h
    simpa only [hprod,hbprod] using hj
  have hmoment:=Zhg (bandP N) w b E 50 8800
    hw0 hw1 (fun p=> by dsimp [b]; positivity) (by norm_num) hjoint
  have hmass (r:ℕ):(∑ p:t,w p*if E p r then (1:ℝ) else 0) =
      Zo4 t T c h r:=
    Finset.sum_coe_sort t (fun p=> (Real.log p/Real.log T) *
      if Zuo c h p r then (1:ℝ) else 0)
  have hsum:(∑ p:t,w p*b p) =
      ∑ p∈t,(Real.log p/Real.log T)*(1/(Nat.totient p:ℝ)):=
    Finset.sum_coe_sort t (fun p=> (Real.log p/Real.log T)*(1/(Nat.totient p:ℝ)))
  simpa only [hmass,hsum,Nat.cast_ofNat] using hmoment
theorem Zgr:
    ∃ S:ℝ,0≤ S∧∀ T:ℕ,2≤ T→∀ t:Finset ℕ,t⊆Nat.primesLE T →
      (∑ p∈t,(Real.log p/Real.log T)*(1/(Nat.totient p:ℝ)))≤ S:=by
  obtain ⟨C,hC⟩:=BG.Zgk
  have hC0:0≤ C:=(abs_nonneg _).trans (hC 1)
  have hlog2:0 < Real.log (2:ℝ):=Real.log_pos (by norm_num)
  refine ⟨2+2*C/Real.log 2,by positivity,fun T hT t ht=> ?_⟩
  have hlogT:0 < Real.log (T:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < T))
  have hlogs:Real.log (2:ℝ)≤ Real.log (T:ℝ):=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hM:BG.Zpq T≤ Real.log T+C:=by
    have h:=(abs_le.mp (hC T)).2
    linarith
  calc
    _≤∑ p∈Nat.primesLE T,(Real.log p/Real.log T)*(1/(Nat.totient p:ℝ)):=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun p _ _=> by
        exact mul_nonneg (div_nonneg (Real.log_natCast_nonneg p) hlogT.le) (by positivity))
    _≤∑ p∈Nat.primesLE T,(Real.log p/Real.log T)*(2/(p:ℝ)):=by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (Zqj (Nat.prime_of_mem_primesLE hp))
        (div_nonneg (Real.log_natCast_nonneg p) hlogT.le)
    _=(2/Real.log T)*BG.Zpq T:=by
      rw [BG.Zpq,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _≤(2/Real.log T)*(Real.log T+C):=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _=2+2*C/Real.log T:=by field_simp
    _≤_:=by
      have hd:=div_le_div_of_nonneg_left (show 0≤2*C by positivity) hlog2 hlogs
      linarith
theorem Zgt:
    ∃ K:ℝ,0 < K∧∃ T₀:ℕ,∀ T≥T₀,∀ N:ℕ,
      T^90≤ N→ N≤ T^110→∀ c:ℕ,∀ h:ℤ,∀ t:Finset ℕ,
      t⊆Nat.primesLE T→(∀ p∈t,¬ (p:ℤ)∣h) →
      (𝔼 r∈bandP N,Zo4 t T c h r^50)≤ K:=by
  obtain ⟨T₁,hAP⟩:=Zgl
  obtain ⟨S,hS0,hS⟩:=Zgr
  refine ⟨8800*(50:ℝ)^50*Real.exp S,by positivity,max 2 T₁,?_⟩
  intro T hT N hlow hhigh c h t ht hth
  have hT2:2≤ T:=(le_max_left _ _).trans hT
  have hAP':=hAP T ((le_max_right _ _).trans hT) N hlow hhigh
  have hmoment:=Zo5 hT2 hAP' c h t
    (fun p hp=> Nat.prime_of_mem_primesLE (ht hp))
    (fun p hp=> Nat.le_of_mem_primesLE (ht hp)) hth
  exact hmoment.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hS T hT2 t ht)) (by positivity))
end E38
end
section
namespace E38
def Zpt (n:ℕ):ℕ:=∏ p∈n.primeFactors,p
lemma Zpu (n:ℕ):0 < Zpt n:=
  Finset.prod_pos fun _ hp=> (Nat.prime_of_mem_primeFactors hp).pos
lemma Zvm {a n:ℕ}
    (ha:Squarefree a) (hn:0 < n) (han:a∣n):a≤ Zpt n:=by
  have hsubset:a.primeFactors⊆n.primeFactors:=by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans han,hn.ne'⟩
  rw [← Nat.prod_primeFactors_of_squarefree ha]
  apply Nat.le_of_dvd (Zpu n)
  exact Finset.prod_dvd_prod_of_subset _ _ id hsubset
theorem Zjj {n D:ℕ} (hn:0 < n)
    (hD:∀ d:ℕ,d^2∣n→ d≤ D):n≤ D^2*Zpt n:=by
  obtain ⟨a,b,ha,hb,hab,hsq⟩:=Nat.sq_mul_squarefree_of_pos hn
  have hadvd:a∣n:=by rw [← hab]; exact dvd_mul_left _ _
  have hbdiv:b^2∣n:=by rw [← hab]; exact dvd_mul_right _ _
  calc
    n=b^2*a:=hab.symm
    _≤ D^2*Zpt n:=Nat.mul_le_mul (Nat.pow_le_pow_left (hD b hbdiv) 2)
      (Zvm hsq hn hadvd)
lemma Zk6 (n:ℕ):
    Real.log (Zpt n:ℝ)=∑ p∈n.primeFactors,Real.log (p:ℝ):=by
  rw [Zpt,Nat.cast_prod]
  exact Real.log_prod (fun p hp=> by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
theorem Zjw {n D:ℕ}
    (hn:0 < n) (hDpos:0 < D) (hD:∀ d:ℕ,d^2∣n→ d≤ D):
    Real.log (n:ℝ)≤2*Real.log (D:ℝ)+∑ p∈n.primeFactors,Real.log (p:ℝ):=by
  have hnR:(0:ℝ) < n:=by exact_mod_cast hn
  have hDR:(D:ℝ) ≠ 0:=by exact_mod_cast hDpos.ne'
  have hradR:(Zpt n:ℝ) ≠ 0:=by exact_mod_cast (Zpu n).ne'
  calc
    Real.log (n:ℝ)≤ Real.log (D^2*Zpt n:ℝ):=by
      apply Real.log_le_log hnR
      exact_mod_cast Zjj hn hD
    _=_:=by
      rw [Real.log_mul (pow_ne_zero 2 hDR) hradR,Real.log_pow,Zk6]; norm_num
lemma Zwb {t:Finset ℕ} {n:ℕ}
    (hn:0 < n) (ht:∀ p∈t,p.Prime) (hd:∀ p∈t,p∣n):
    (∑ p∈t,Real.log (p:ℝ))≤ Real.log (n:ℝ):=by
  have hprod:(∏ p∈t,p)∣n:=Finset.prod_primes_dvd n (fun p hp=> (ht p hp).prime) hd
  have hpos:0 < ∏ p∈t,p:=Finset.prod_pos fun p hp=> (ht p hp).pos
  have hcast:(0:ℝ) < ∏ p∈t,(p:ℝ):=by
    rw [← Nat.cast_prod]
    exact_mod_cast hpos
  rw [← Real.log_prod (fun p hp=> by exact_mod_cast (ht p hp).ne_zero)]
  exact Real.log_le_log hcast (by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn hprod)
lemma Zwa {t:Finset ℕ} {h:ℤ}
    (hh:h ≠ 0) (ht:∀ p∈t,p.Prime) (hd:∀ p∈t,(p:ℤ)∣h):
    (∑ p∈t,Real.log (p:ℝ))≤ Real.log (h.natAbs:ℝ):=by
  apply Zwb (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hh)) ht
  intro p hp
  exact Int.natCast_dvd.mp (hd p hp)
end E38
end
section
namespace E38
lemma Zls {n y:ℕ} (hy:1≤ y):
    n∈Nat.smoothNumbers (y+1)↔n ≠ 0∧maxP n≤ y:=by
  constructor
  · intro hn
    refine ⟨hn.1,Zj6 hy ?_⟩
    intro p hp hpn
    exact Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp hn p hp hpn)
  · rintro ⟨hn0,hny⟩
    apply Nat.mem_smoothNumbers'.mpr
    intro p hp hpn
    exact Nat.lt_succ_iff.mpr ((Zqd hn0 hp hpn).trans hny)
def smoothCt (N y:ℕ):ℕ:=(Nat.smoothNumbersUpTo N (y+1)).card
noncomputable section
lemma Zqm {p m:ℕ} (hp:p.Prime)
    (hm:m∈Nat.smoothNumbers (p+1)):maxP (p^2*m)=p:=by
  have hml:=(Zls hp.one_le).mp hm
  rw [Zjb (pow_ne_zero _ hp.ne_zero) hml.1,
    Zje p (by decide),Zjc hp,
    max_eq_left hml.2]
end
end E38
end
section
namespace E38
def Zuc (n:ℕ):ℕ:=n/maxP n^2
lemma Anchor.Zvi {n:ℕ} (hn:Anchor n):
    maxP n^2*Zuc n=n:=
  Nat.mul_div_cancel' hn.2
lemma Anchor.Zc1 {n:ℕ} (hn:Anchor n):
    0 < Zuc n:=by
  have h:=hn.Zvi
  by_contra hnonpos
  have hz:Zuc n=0:=by omega
  rw [hz,mul_zero] at h
  have:=hn.1
  omega
lemma Anchor.Zc0 {n:ℕ} (hn:Anchor n):
    Zuc n∣n:=⟨maxP n^2,by
      simpa only [mul_comm] using hn.Zvi.symm⟩
noncomputable def Zud (K n:ℕ):ℕ:=
  maxP n^2 *
    (Zc9 K (maxP (Zuc n)) *
      (Zuc n/maxP (Zuc n)))
lemma Anchor.Zc3 {n:ℕ} (hn:Anchor n)
    (hq:1 < maxP (Zuc n)):
    maxP (Zuc n) *
      (Zuc n/maxP (Zuc n)) =
        Zuc n:=by
  apply Nat.mul_div_cancel'
  apply Zj4
  have hle:=Zj8 (Nat.succ_le_iff.mpr hn.Zc1)
  omega
lemma Anchor.Zc2 {n:ℕ} (hn:Anchor n)
    (hq:1 < maxP (Zuc n)):
    (maxP (Zuc n)).Prime:=by
  apply Zjf
  have hle:=Zj8 (Nat.succ_le_iff.mpr hn.Zc1)
  omega
lemma Anchor.Zce {K n:ℕ} (hn:Anchor n)
    (hq:1 < maxP (Zuc n)):
    maxP (Zud K n)=maxP n:=by
  let p:=maxP n
  let m:=Zuc n
  let q:=maxP m
  let b:=m/q
  let r:=Zc9 K q
  have hp:p.Prime:=Zjf (by have:=hn.1; omega)
  have hqp:q.Prime:=hn.Zc2 hq
  have hsplit:q*b=m:=hn.Zc3 hq
  have hb:0 < b:=by
    have hm:=hn.Zc1
    change 0 < m at hm
    by_contra h
    have hz:b=0:=Nat.eq_zero_of_not_pos h
    rw [hz,mul_zero] at hsplit
    omega
  have hmn:maxP m≤ p:=
    Zja (by have:=hn.1; omega) hn.Zc0
  have hbq:maxP b≤ q:=
    Zja hn.Zc1.ne'
      ⟨q,by simpa only [mul_comm] using hsplit.symm⟩
  have hr:r.Prime:=Zcb K q
  have hrq:r≤ q:=Zca hqp
  change maxP (p^2*(r*b))=p
  rw [Zjb (pow_ne_zero _ hp.ne_zero) (mul_ne_zero hr.ne_zero hb.ne'),
    Zje p (by decide),Zjc hp,
    Zjb hr.ne_zero hb.ne',Zjc hr]
  exact max_eq_left (max_le (hrq.trans hmn) (hbq.trans hmn))
lemma Anchor.Zcd {K n:ℕ} (hn:Anchor n)
    (hq:1 < maxP (Zuc n)):
    Anchor (Zud K n):=by
  have hl:=hn.Zce (K:=K) hq
  have hp:=Zjf (by have:=hn.1; omega:1 < n)
  have hsq:maxP (Zud K n)^2 ∣
      Zud K n:=by
    rw [hl]
    exact dvd_mul_right _ _
  have hpos:1≤ Zud K n:=by
    by_contra h
    have hz:Zud K n=0:=by omega
    rw [hz,Zjg] at hl
    have:=hp.two_le
    omega
  have hle:=Zj8 hpos
  exact ⟨by rw [hl] at hle; exact hp.two_le.trans hle,hsq⟩
lemma Anchor.Zcf {C K n:ℕ} (hn:Anchor n)
    (hq:1 < maxP (Zuc n))
    (hscale:C*Zc9 K (maxP (Zuc n)) ≤
      maxP (Zuc n)):
    C*Zud K n≤ n:=by
  calc
    C*Zud K n=maxP n^2 *
        ((C*Zc9 K (maxP (Zuc n))) *
          (Zuc n/maxP (Zuc n))):=by
      unfold Zud
      ring
    _≤ maxP n^2*Zuc n:=by
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hscale)).trans_eq
        (congrArg (fun a=> maxP n^2*a) (hn.Zc3 hq))
    _=n:=hn.Zvi
lemma Zue {K n m:ℕ}
    (hn:Anchor n) (hm:Anchor m)
    (hqn:1 < maxP (Zuc n))
    (hqm:1 < maxP (Zuc m))
    (hv:Zud K n=Zud K m)
    (hr:Zc9 K (maxP (Zuc n)) =
      Zc9 K (maxP (Zuc m)))
    (htag:Nat.primeCounting' (maxP (Zuc n)) % K =
      Nat.primeCounting' (maxP (Zuc m)) % K):n=m:=by
  have hp:maxP n=maxP m:=by
    rw [← hn.Zce (K:=K) hqn,
      ← hm.Zce (K:=K) hqm,hv]
  have hq:=Zcc (hn.Zc2 hqn)
    (hm.Zc2 hqm) hr htag
  have hquot:Zuc n/maxP (Zuc n) =
      Zuc m/maxP (Zuc m):=by
    unfold Zud at hv
    rw [hp] at hv
    have hp0:0 < maxP m^2:=
      pow_pos (lt_of_lt_of_le Nat.zero_lt_one (Zoh m)) 2
    have h:=Nat.eq_of_mul_eq_mul_left hp0 hv
    rw [hr] at h
    exact Nat.eq_of_mul_eq_mul_left (Zcb K _).pos h
  have hcof:Zuc n=Zuc m:=by
    calc
      Zuc n=maxP (Zuc n) *
          (Zuc n/maxP (Zuc n)):=
        (hn.Zc3 hqn).symm
      _=maxP (Zuc m) *
          (Zuc m/maxP (Zuc m)):=
        congrArg₂ (·*·) hq hquot
      _=Zuc m:=hm.Zc3 hqm
  calc
    n=maxP n^2*Zuc n:=hn.Zvi.symm
    _=maxP m^2*Zuc m:=by rw [hp,hcof]
    _=m:=hm.Zvi
def Ziu (n R:ℕ):Finset ℕ:=n.primeFactors.filter fun p=> R≤ p
lemma Ziw {n R:ℕ} (hn:0 < n) (hR:1≤ R):
    (Ziu n R).card*Real.log (R:ℝ)≤ Real.log (n:ℝ):=by
  calc
    (Ziu n R).card*Real.log (R:ℝ) =
        ∑ _∈Ziu n R,Real.log (R:ℝ):=by simp
    _≤∑ p∈Ziu n R,Real.log (p:ℝ):=by
      apply Finset.sum_le_sum
      intro p hp
      apply Real.log_le_log (by exact_mod_cast (by omega:0 < R))
      exact_mod_cast (Finset.mem_filter.mp hp).2
    _≤ Real.log (n:ℝ):=Zwb hn
      (fun p hp=> Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (fun p hp=> Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
lemma Ziv {n N R:ℕ} (hn:0 < n)
    (hnN:n≤ N) (hR:1 < R):
    ((Ziu n R).card:ℝ)≤ Real.log (N:ℝ)/Real.log (R:ℝ):=by
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hR))).mpr
  exact (Ziw hn hR.le).trans
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnN))
noncomputable def Zuf (N R K:ℕ):Finset (ℕ × ℕ × ℕ):=by
  classical
  exact (anchors N).biUnion fun n =>
    ((Ziu n R).product (Finset.range K)).image fun rt=> (n,rt)
lemma Zug (N R K:ℕ):
    (Zuf N R K).card ≤
      K*∑ n∈anchors N,(Ziu n R).card:=by
  classical
  calc
    (Zuf N R K).card ≤
        ∑ n∈anchors N,
          (((Ziu n R).product (Finset.range K)).image fun rt=> (n,rt)).card:=
      Finset.card_biUnion_le
    _≤∑ n∈anchors N,(Ziu n R).card*K:=by
      apply Finset.sum_le_sum
      intro n _
      calc
        _≤((Ziu n R).product (Finset.range K)).card:=Finset.card_image_le
        _=(Ziu n R).card*K:=by simp
    _=_:=by rw [← Finset.sum_mul]; ring
theorem Zum {C K N R:ℕ} (hC:0 < C) (hK:0 < K)
    (s:Finset ℕ) (hbad:∀ n∈s,Anchor n)
    (hbound:∀ n∈s,n≤ C*N)
    (hprime:∀ n∈s,1 < maxP (Zuc n))
    (hscale:∀ n∈s,
      C*Zc9 K (maxP (Zuc n)) ≤
        maxP (Zuc n))
    (hlarge:∀ n∈s,
      R≤ Zc9 K (maxP (Zuc n))):
    s.card≤ K*∑ n∈anchors N,(Ziu n R).card:=by
  classical
  apply le_trans _ (Zug N R K)
  apply Finset.card_le_card_of_injOn (fun n=> (Zud K n,
    Zc9 K (maxP (Zuc n)),
    Nat.primeCounting' (maxP (Zuc n)) % K))
  · intro n hn
    have hnB:=hbad n hn
    have hvB:=hnB.Zcd (K:=K) (hprime n hn)
    have hvN:Zud K n≤ N:=by
      have h:=(hnB.Zcf (hprime n hn) (hscale n hn)).trans (hbound n hn)
      exact Nat.le_of_mul_le_mul_left h hC
    have hv0:Zud K n ≠ 0:=by have:=hvB.1; omega
    have hrv:Zc9 K (maxP (Zuc n)) ∣
        Zud K n:=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    apply Finset.mem_biUnion.mpr
    refine ⟨Zud K n,Zlq.mpr
      ⟨by have:=hvB.1; omega,hvN,hvB⟩,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(_,_),Finset.mem_product.mpr ⟨?_,Finset.mem_range.mpr (Nat.mod_lt _ hK)⟩,rfl⟩
    exact Finset.mem_filter.mpr ⟨(Zcb K _).mem_primeFactors hrv hv0,
      hlarge n hn⟩
  · intro n hn m hm h
    exact Zue (hbad n hn) (hbad m hm)
      (hprime n hn) (hprime m hm) (congrArg Prod.fst h)
      (congrArg (fun t:ℕ × ℕ × ℕ=> t.2.1) h)
      (congrArg (fun t:ℕ × ℕ × ℕ=> t.2.2) h)
theorem Zun {C K N R:ℕ} (hC:0 < C) (hK:0 < K)
    (hR:1 < R) (s:Finset ℕ) (hbad:∀ n∈s,Anchor n)
    (hbound:∀ n∈s,n≤ C*N)
    (hprime:∀ n∈s,1 < maxP (Zuc n))
    (hscale:∀ n∈s,
      C*Zc9 K (maxP (Zuc n)) ≤
        maxP (Zuc n))
    (hlarge:∀ n∈s,
      R≤ Zc9 K (maxP (Zuc n))):
    (s.card:ℝ)≤ K*(Real.log (N:ℝ)/Real.log (R:ℝ)) *
      (anchors N).card:=by
  have h:=Zum hC hK s hbad hbound hprime hscale hlarge
  have hsum:(∑ n∈anchors N,((Ziu n R).card:ℝ)) ≤
      (anchors N).card*(Real.log (N:ℝ)/Real.log (R:ℝ)):=by
    calc
      _≤∑ _∈anchors N,Real.log (N:ℝ)/Real.log (R:ℝ):=by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn1,hnN,_⟩:=Zlq.mp hn
        exact Ziv (by omega) hnN hR
      _=_:=by simp
  calc
    (s.card:ℝ)≤(K:ℝ)*∑ n∈anchors N,((Ziu n R).card:ℝ):=by
      exact_mod_cast h
    _≤(K:ℝ)*((anchors N).card*(Real.log (N:ℝ)/Real.log (R:ℝ))):=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg K)
    _=_:=by ring
noncomputable def Zit (N Q:ℕ):Finset ℕ:=by
  classical
  exact (anchors N).filter fun n=> Q≤ maxP (Zuc n)
theorem Zg2 {C:ℕ} (hC:1≤ C):
    ∃ P₀:ℕ,∀ N R:ℕ,1 < R →
      ((Zit (C*N) (max P₀ (128*C*R))).card:ℝ) ≤
        (8*C:ℝ)*(Real.log (N:ℝ)/Real.log (R:ℝ)) *
          (anchors N).card:=by
  classical
  obtain ⟨P₀,hscale⟩:=Zfu hC
  refine ⟨P₀,?_⟩
  intro N R hR
  let s:=Zit (C*N) (max P₀ (128*C*R))
  have hbad:∀ n∈s,Anchor n:=fun n hn =>
    (Zlq.mp (Finset.mem_filter.mp hn).1).2.2
  have hbound:∀ n∈s,n≤ C*N:=fun n hn =>
    (Zlq.mp (Finset.mem_filter.mp hn).1).2.1
  have hqbound:∀ n∈s,max P₀ (128*C*R) ≤
      maxP (Zuc n):=fun n hn=> (Finset.mem_filter.mp hn).2
  have hprime:∀ n∈s,1 < maxP (Zuc n):=by
    intro n hn
    have hlarge:=(le_max_right P₀ (128*C*R)).trans (hqbound n hn)
    have hR':R≤128*C*R:=Nat.le_mul_of_pos_left R (by omega)
    exact hR.trans_le (hR'.trans hlarge)
  have hsc:∀ n∈s,
      C*Zc9 (8*C) (maxP (Zuc n)) ≤
        maxP (Zuc n) ∧
      maxP (Zuc n) ≤
        128*C*Zc9 (8*C) (maxP (Zuc n)):=by
    intro n hn
    exact hscale _ ((le_max_left _ _).trans (hqbound n hn))
      ((hbad n hn).Zc2 (hprime n hn))
  have hlarge:∀ n∈s,
      R≤ Zc9 (8*C) (maxP (Zuc n)):=by
    intro n hn
    have h:=((le_max_right _ _).trans (hqbound n hn)).trans (hsc n hn).2
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have h:=Zun (by omega:0 < C)
    (by omega:0 < 8*C) hR s hbad hbound hprime (fun n hn=> (hsc n hn).1) hlarge
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
end E38
end
section
namespace E38
abbrev Zab (k:ℕ):=ℕ × (Fin k→ℕ) × ℕ
def Zpw {k:ℕ} (r:Zab k):ℕ:=
  r.1^2*((∏ i,r.2.1 i)*r.2.2)
def Zah {k:ℕ} (r:Zab k):Prop:=
  r.1.Prime∧(∀ i,(r.2.1 i).Prime)∧0 < r.2.2 ∧
    (∀ i,r.2.1 i≤ r.1)∧maxP r.2.2≤ r.1 ∧
      ∀ i,maxP r.2.2 < r.2.1 i
lemma Zah.Zj2 {k:ℕ} {r:Zab k} (hr:Zah r):
    maxP (Zpw r)=r.1:=by
  obtain ⟨hp,hf,hb,hfp,hbp,_⟩:=hr
  have hf0:(∏ i,r.2.1 i) ≠ 0:=Finset.prod_ne_zero_iff.mpr fun i _=> (hf i).ne_zero
  have hfl:maxP (∏ i,r.2.1 i)≤ r.1:=by
    apply Zj6 hp.one_le
    intro q hq hqd
    obtain ⟨i,_,hqi⟩:=(hq.prime.dvd_finsetProd_iff (fun i:Fin k=> r.2.1 i)).mp hqd
    have heq:q=r.2.1 i:=(Nat.prime_dvd_prime_iff_eq hq (hf i)).mp hqi
    simpa only [heq] using hfp i
  rw [Zpw,Zjb (pow_ne_zero 2 hp.ne_zero) (mul_ne_zero hf0 hb.ne'),
    Zje r.1 (by decide),Zjc hp,
    Zjb hf0 hb.ne',max_eq_left (max_le hfl hbp)]
lemma Zah.Zu8 {k:ℕ} {r:Zab k} (hr:Zah r):
    Anchor (Zpw r):=by
  have hp:=hr.1
  have hfpos:0 < ∏ i,r.2.1 i:=Finset.prod_pos fun i _=> (hr.2.1 i).pos
  have hpos:0 < Zpw r:=
    mul_pos (pow_pos hp.pos 2) (mul_pos hfpos hr.2.2.1)
  have hle:=Zj8 (Nat.succ_le_iff.mpr hpos)
  rw [hr.Zj2] at hle
  exact ⟨hp.two_le.trans hle,by rw [hr.Zj2]; exact dvd_mul_right _ _⟩
theorem Zyz {k:ℕ} {r s:Zab k}
    (hr:Zah r) (hs:Zah s)
    (heq:Zpw r=Zpw s):
    r.1=s.1∧r.2.2=s.2.2∧(List.ofFn r.2.1).Perm (List.ofFn s.2.1):=by
  have hp:r.1=s.1:=by rw [← hr.Zj2,← hs.Zj2,heq]
  have hprod:(∏ i,r.2.1 i)*r.2.2=(∏ i,s.2.1 i)*s.2.2:=by
    unfold Zpw at heq
    rw [hp] at heq
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hs.1.pos 2) heq
  obtain ⟨hb,hf⟩:=Zy5 hr.2.2.1 hs.2.2.1 hr.2.1 hs.2.1
    hr.2.2.2.2.2 hs.2.2.2.2.2 hprod
  exact ⟨hp,hb,hf⟩
lemma Zz1 {k:ℕ} (S:Finset (Zab k))
    (hvalid:∀ r∈S,Zah r) (n:ℕ):
    (S.filter fun r=> Zpw r=n).card≤ k.factorial:=by
  classical
  let F:=S.filter fun r=> Zpw r=n
  rcases F.eq_empty_or_nonempty with hF | ⟨s,hs⟩
  · change F.card≤ k.factorial
    rw [hF]
    exact Nat.zero_le _
  have hsS:=(Finset.mem_filter.mp hs).1
  have hsval:=(Finset.mem_filter.mp hs).2
  calc
    F.card≤(List.ofFn s.2.1).permutations.toFinset.card:=by
      apply Finset.card_le_card_of_injOn (fun r:Zab k=> List.ofFn r.2.1)
      · intro r hr
        have heq:=(Finset.mem_filter.mp hr).2.trans hsval.symm
        exact List.mem_toFinset.mpr (List.mem_permutations.mpr
          (Zyz (hvalid r (Finset.mem_filter.mp hr).1)
            (hvalid s hsS) heq).2.2)
      · intro r hr t ht hlist
        have heq:=(Finset.mem_filter.mp hr).2.trans (Finset.mem_filter.mp ht).2.symm
        obtain ⟨hp,hb,_⟩:=Zyz
          (hvalid r (Finset.mem_filter.mp hr).1) (hvalid t (Finset.mem_filter.mp ht).1) heq
        exact Prod.ext hp (Prod.ext (List.ofFn_injective hlist) hb)
    _≤(List.ofFn s.2.1).permutations.length:=List.toFinset_card_le _
    _=k.factorial:=by simp [List.length_permutations]
lemma Zah.Zbv {k:ℕ} {r:Zab k} (hr:Zah r):
    Zuc (Zpw r)=(∏ i,r.2.1 i)*r.2.2:=by
  have h:=hr.Zu8.Zvi
  rw [hr.Zj2] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hr.1.pos 2) h
lemma Zah.Zjh {k:ℕ} {r:Zab k}
    (hr:Zah r) (i:Fin k):
    r.2.1 i≤ maxP (Zuc (Zpw r)):=by
  rw [hr.Zbv]
  apply Zqd
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=> (hr.2.1 j).ne_zero) hr.2.2.1.ne')
    (hr.2.1 i)
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
theorem Zz0 {k N R:ℕ}
    (S:Finset (Zab k)) (hvalid:∀ r∈S,Zah r)
    (hsize:∀ r∈S,Zpw r≤ N)
    (hlarge:∀ r∈S,R≤ maxP (Zuc (Zpw r))):
    S.card≤ k.factorial*(Zit N R).card:=by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f:=Zpw)
    (s:=S) (t:=Zit N R) ?_ k.factorial ?_
  · intro r hr
    have hbad:=(hvalid r hr).Zu8
    exact Finset.mem_filter.mpr ⟨Zlq.mpr
      ⟨by have:=hbad.1; omega,hsize r hr,hbad⟩,hlarge r hr⟩
  · intro n _
    exact Zz1 S hvalid n
end E38
end
section
namespace E38
abbrev Za9 (k:ℕ):=ℕ × (Fin k→ℕ) × ℕ
def Zp6 {k:ℕ} (b:Za9 k):ℕ:=
  (2^b.1)^2*((∏ i,2^(b.2.1 i))*b.2.2)
def Zag {k:ℕ} (b:Za9 k):Prop:=
  0 < b.2.2∧(∀ i,b.2.1 i≤ b.1) ∧
    maxP b.2.2≤2^(b.1+2) ∧
      ∀ i,maxP b.2.2≤2^(b.2.1 i+1)
noncomputable def Zti {k:ℕ} (b:Za9 k):Finset (Zab k):=by
  classical
  exact ((bandP (2^(b.1+2))).product
    (Fintype.piFinset fun i:Fin k=> bandP (2^(b.2.1 i+1)))).image
      fun pf=> (pf.1,pf.2,b.2.2)
lemma Zlp {k:ℕ} {b:Za9 k} {r:Zab k}:
    r∈Zti b ↔
      r.1∈bandP (2^(b.1+2)) ∧
      (∀ i,r.2.1 i∈bandP (2^(b.2.1 i+1)))∧r.2.2=b.2.2:=by
  classical
  rcases r with ⟨p,f,c⟩
  simp [Zti,Fintype.mem_piFinset,and_assoc,eq_comm]
lemma Ztk {k:ℕ} (b:Za9 k):
    (Zti b).card=(bandP (2^(b.1+2))).card *
      ∏ i,(bandP (2^(b.2.1 i+1))).card:=by
  classical
  unfold Zti
  rw [Finset.card_image_of_injective]
  · simp
  · intro pf qg h
    dsimp only at h
    exact Prod.ext (congrArg (fun r:Zab k=> r.1) h)
      (congrArg (fun r:Zab k=> r.2.1) h)
lemma Zec {a b p:ℕ}
    (ha:p∈bandP (2^a)) (hb:p∈bandP (2^b)):a=b:=by
  obtain ⟨hpa,hap⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hpb,hbp⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
  have hle:∀ a b:ℕ,a < b→2*2^a≤2^b:=by
    intro a b hab
    calc
      2*2^a=2^(a+1):=(pow_succ' 2 a).symm
      _≤2^b:=Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases lt_trichotomy a b with h | h | h
  · have:=hle a b h
    omega
  · exact h
  · have:=hle b a h
    omega
lemma Ztj {k:ℕ} {a b:Za9 k} {r:Zab k}
    (ha:r∈Zti a) (hb:r∈Zti b):a=b:=by
  obtain ⟨ha0,hai,hac⟩:=Zlp.mp ha
  obtain ⟨hb0,hbi,hbc⟩:=Zlp.mp hb
  have h0:a.1=b.1:=by have:=Zec ha0 hb0; omega
  have hi:a.2.1=b.2.1:=by
    funext i
    have:=Zec (hai i) (hbi i)
    omega
  exact Prod.ext h0 (Prod.ext hi (hac.symm.trans hbc))
lemma Ztl {k:ℕ} (B:Finset (Za9 k)):
    (B:Set (Za9 k)).PairwiseDisjoint Zti:=by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro r hra hrb
  exact hab (Ztj hra hrb)
lemma Ztm {k:ℕ} {b:Za9 k} {r:Zab k}
    (hb:Zag b) (hr:r∈Zti b):Zah r:=by
  obtain ⟨hbc,hbi,hb0,hbP⟩:=hb
  obtain ⟨hr0,hri,hrc⟩:=Zlp.mp hr
  have hp:=(Finset.mem_filter.mp hr0).2
  have hplow:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp hr0).1).1
  refine ⟨hp,(fun i=> (Finset.mem_filter.mp (hri i)).2),by simpa only [hrc] using hbc,
    ?_,?_,?_⟩
  · intro i
    have hhi:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp (hri i)).1).2
    have hpow:2*2^(b.2.1 i+1)≤2^(b.1+2):=by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by have:=hbi i; omega)
    exact (hhi.trans hpow).trans hplow.le
  · simpa only [hrc] using hb0.trans hplow.le
  · intro i
    have hlow:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp (hri i)).1).1
    simpa only [hrc] using (hbP i).trans_lt hlow
lemma Ztn {k:ℕ} {b:Za9 k} {r:Zab k}
    (hr:r∈Zti b):
    Zpw r≤(64*4^k)*Zp6 b:=by
  obtain ⟨hr0,hri,hrc⟩:=Zlp.mp hr
  have hp:r.1≤8*2^b.1:=by
    have h:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp hr0).1).2
    rw [pow_add] at h
    norm_num at h
    nlinarith
  have hq (i:Fin k):r.2.1 i≤4*2^(b.2.1 i):=by
    have h:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp (hri i)).1).2
    rw [pow_succ] at h
    nlinarith
  calc
    Zpw r≤(8*2^b.1)^2*((∏ i,4*2^(b.2.1 i))*b.2.2):=by
      unfold Zpw
      rw [hrc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp 2)
        (Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun i _=> hq i))
    _=(64*4^k)*Zp6 b:=by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Zp6]
      ring
end E38
end
section
namespace E38
theorem Zfv:∃ N₀:ℕ,4≤ N₀∧∀ N≥N₀,
    ∀ c:ℕ,1≤ c→ c≤ N→(bandP N).card≤60*(bandP (c*N)).card:=by
  obtain ⟨N₁,hN₁⟩:=Filter.eventually_atTop.mp Zeu
  refine ⟨max 4 N₁,le_max_left _ _,?_⟩
  intro N hN c hc hcN
  have hN4:4≤ N:=(le_max_left _ _).trans hN
  have hNN₁:N₁≤ N:=(le_max_right _ _).trans hN
  have hNc:N≤ c*N:=Nat.le_mul_of_pos_left _ (by omega)
  have hNR:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hcR:(0:ℝ) < c:=by exact_mod_cast (by omega:0 < c)
  have hL:0 < Real.log (N:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < N))
  have hLc:0 < Real.log (c*N:ℕ):=Real.log_pos (by exact_mod_cast (by omega:1 < c*N))
  have hlog:Real.log (c*N:ℕ)≤2*Real.log N:=by
    rw [Nat.cast_mul,Real.log_mul hcR.ne' hNR.ne']
    have h:=Real.log_le_log hcR (show (c:ℝ)≤ N by exact_mod_cast hcN)
    linarith
  have hupper:=(hN₁ N hNN₁).2
  have hlower:=(hN₁ (c*N) (hNN₁.trans hNc)).1
  have hupper':((bandP N).card:ℝ)*Real.log N≤3*N:=by
    apply (le_div_iff₀ hL).mp
    simpa only [mul_div_assoc] using hupper
  have hlower':(N:ℝ)≤20*((bandP (c*N)).card:ℝ)*Real.log N:=by
    have h:=(div_le_iff₀ hLc).mp
      (show ((c*N:ℕ):ℝ)/Real.log (c*N:ℕ)≤10*(bandP (c*N)).card by
        linarith)
    have hm:=mul_le_mul_of_nonneg_left hlog
      (show (0:ℝ)≤10*(bandP (c*N)).card by positivity)
    have hNcR:(N:ℝ)≤(c*N:ℕ):=by exact_mod_cast hNc
    nlinarith
  have hcard:((bandP N).card:ℝ)≤60*(bandP (c*N)).card:=by
    apply le_of_mul_le_mul_right _ hL
    nlinarith
  exact_mod_cast hcard
theorem Zfw:∃ d₀:ℕ,∀ d≥d₀,
    (bandP (2^d)).card≤60*(bandP (2^(d+1))).card ∧
      (bandP (2^d)).card≤60*(bandP (2^(d+2))).card:=by
  obtain ⟨N₀,hN₀,hbound⟩:=Zfv
  refine ⟨N₀,?_⟩
  intro d hd
  have hdN:N₀≤2^d:=hd.trans (Nat.le_of_lt (show d < 2^d from Nat.lt_two_pow_self))
  have hfour:4≤2^d:=hN₀.trans hdN
  constructor
  · simpa only [pow_succ'] using hbound (2^d) hdN 2 (by norm_num) (by omega)
  · have h:=hbound (2^d) hdN 4 (by norm_num) hfour
    convert h using 1
    rw [pow_add]
    norm_num
    ring_nf
end E38
end
section
namespace E38
def Zp8 {k:ℕ} (b:Za9 k):ℕ:=
  (bandP (2^b.1)).card*∏ i,(bandP (2^(b.2.1 i))).card
def Ztf {k:ℕ} (b:Za9 k):ℕ:=
  (bandP (2^(b.1+2))).card*∏ i,(bandP (2^(b.2.1 i+1))).card
def Zp7 (k:ℕ):ℕ:=64*4^k
lemma Ztg {k:ℕ} (B:Finset (Za9 k)):
    (∑ b∈B,Ztf b)=(B.biUnion Zti).card:=by
  classical
  rw [Finset.card_biUnion (Ztl B)]
  exact Finset.sum_congr rfl fun b _=> (Ztk b).symm
theorem Zth {k N R:ℕ} (hk:0 < k)
    (B:Finset (Za9 k)) (hvalid:∀ b∈B,Zag b)
    (hsize:∀ b∈B,Zp6 b≤ N)
    (hlarge:∀ b∈B,∀ i,R≤2^(b.2.1 i+1)):
    (∑ b∈B,Ztf b) ≤
      k.factorial*(Zit (Zp7 k*N) R).card:=by
  classical
  rw [Ztg]
  refine Zz0 _ ?_ ?_ ?_
  · intro r hr
    obtain ⟨b,hb,hrb⟩:=Finset.mem_biUnion.mp hr
    exact Ztm (hvalid b hb) hrb
  · intro r hr
    obtain ⟨b,hb,hrb⟩:=Finset.mem_biUnion.mp hr
    exact (Ztn hrb).trans (Nat.mul_le_mul_left _ (hsize b hb))
  · intro r hr
    obtain ⟨b,hb,hrb⟩:=Finset.mem_biUnion.mp hr
    let i:Fin k:=⟨0,hk⟩
    have hri:=(Zlp.mp hrb).2.1 i
    have hlow:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp hri).1).1
    exact ((hlarge b hb i).trans hlow.le).trans
      ((Ztm (hvalid b hb) hrb).Zjh i)
lemma Zp9 {k:ℕ} (b:Za9 k)
    (h₀:(bandP (2^b.1)).card≤60*(bandP (2^(b.1+2))).card)
    (hi:∀ i,(bandP (2^(b.2.1 i))).card ≤
      60*(bandP (2^(b.2.1 i+1))).card):
    Zp8 b≤60^(k+1)*Ztf b:=by
  calc
    Zp8 b≤(60*(bandP (2^(b.1+2))).card) *
        ∏ i,60*(bandP (2^(b.2.1 i+1))).card:=
      Nat.mul_le_mul h₀ (Finset.prod_le_prod' fun i _=> hi i)
    _=_:=by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Ztf,pow_succ]
      ring
theorem Zg8 (k:ℕ) (hk:0 < k):
    ∃ d₀:ℕ,∀ N R:ℕ,∀ B:Finset (Za9 k),
      (∀ b∈B,Zag b)→(∀ b∈B,Zp6 b≤ N) →
      (∀ b∈B,d₀≤ b.1)→(∀ b∈B,∀ i,d₀≤ b.2.1 i) →
      (∀ b∈B,∀ i,R≤2^(b.2.1 i+1)) →
      (∑ b∈B,Zp8 b)≤60^(k+1)*k.factorial *
        (Zit (Zp7 k*N) R).card:=by
  obtain ⟨d₀,hd₀⟩:=Zfw
  refine ⟨d₀,?_⟩
  intro N R B hvalid hsize hbase htuple hlarge
  calc
    (∑ b∈B,Zp8 b)≤∑ b∈B,60^(k+1)*Ztf b:=by
      apply Finset.sum_le_sum
      intro b hb
      exact Zp9 b (hd₀ b.1 (hbase b hb)).2
        (fun i=> (hd₀ (b.2.1 i) (htuple b hb i)).1)
    _=60^(k+1)*∑ b∈B,Ztf b:=(Finset.mul_sum ..).symm
    _≤60^(k+1)*(k.factorial *
        (Zit (Zp7 k*N) R).card):=
      Nat.mul_le_mul_left _ (Zth hk B
        hvalid hsize hlarge)
    _=_:=by ring
theorem Zg7 (k:ℕ) (hk:0 < k):
    ∃ d₀ P₀:ℕ,∀ N R:ℕ,1 < R→∀ B:Finset (Za9 k),
      (∀ b∈B,Zag b)→(∀ b∈B,Zp6 b≤ N) →
      (∀ b∈B,d₀≤ b.1)→(∀ b∈B,∀ i,d₀≤ b.2.1 i) →
      (∀ b∈B,∀ i,max P₀ (128*Zp7 k*R)≤2^(b.2.1 i+1)) →
      ((∑ b∈B,Zp8 b):ℝ) ≤
        (60^(k+1)*k.factorial*(8*Zp7 k):ℕ) *
          (Real.log (N:ℝ)/Real.log (R:ℝ))*(anchors N).card:=by
  obtain ⟨d₀,hd₀⟩:=Zg8 k hk
  have hC:1≤ Zp7 k:=by
    unfold Zp7
    have hpow:=Nat.one_le_pow k 4 (by norm_num:1≤4)
    omega
  obtain ⟨P₀,hP₀⟩:=Zg2 hC
  refine ⟨d₀,P₀,?_⟩
  intro N R hR B hvalid hsize hbase htuple hlarge
  have hmass:=hd₀ N (max P₀ (128*Zp7 k*R)) B hvalid hsize hbase htuple hlarge
  have hcompress:=hP₀ N R hR
  calc
    ((∑ b∈B,Zp8 b):ℝ) ≤
        (60^(k+1)*k.factorial:ℕ) *
          ((Zit (Zp7 k*N)
            (max P₀ (128*Zp7 k*R))).card:ℝ):=by exact_mod_cast hmass
    _≤((60^(k+1)*k.factorial:ℕ):ℝ) *
        ((8*Zp7 k:ℝ)*(Real.log (N:ℝ)/Real.log (R:ℝ)) *
          (anchors N).card):=mul_le_mul_of_nonneg_left hcompress (Nat.cast_nonneg _)
    _=_:=by push_cast; ring
end E38
end
section
namespace E38
def Zpx (n:ℕ):ℕ→ℕ
  | 0=> n
  | j+1=> Zpx n j/maxP (Zpx n j)
def Zxz (n j:ℕ):ℕ:=maxP (Zpx n j)
lemma Zj5 {n:ℕ} (hn:0 < n):maxP n∣n:=by
  by_cases h:n=1
  · simp [h]
  · exact Zj4 (by omega)
lemma Zpz {n:ℕ} (hn:0 < n) (j:ℕ):0 < Zpx n j:=by
  induction j with
  | zero=> exact hn
  | succ j ih =>
    exact Nat.div_pos (Zj8 (Nat.succ_le_iff.mpr ih))
      (lt_of_lt_of_le Nat.zero_lt_one (Zoh _))
lemma Zy1 {n:ℕ} (hn:0 < n) (j:ℕ):
    Zxz n j*Zpx n (j+1)=Zpx n j:=
  Nat.mul_div_cancel' (Zj5 (Zpz hn j))
lemma Zq0 {n:ℕ} (hn:0 < n) (j:ℕ):
    Zpx n (j+1)∣Zpx n j:=
  ⟨Zxz n j,by simpa only [mul_comm] using (Zy1 hn j).symm⟩
lemma Zpy {n j l:ℕ} (hn:0 < n) (hjl:j≤ l):
    Zpx n l∣Zpx n j:=by
  induction l,hjl using Nat.le_induction with
  | base=> exact dvd_rfl
  | succ l _ ih=> exact (Zq0 hn l).trans ih
lemma Zy0 {n:ℕ} (hn:0 < n):Antitone (Zxz n):=by
  intro j l hjl
  exact Zja (Zpz hn j).ne'
    (Zpy hn hjl)
lemma Zy2 {n j:ℕ} (hn:0 < n) (hj:1 < Zxz n j):
    (Zxz n j).Prime:=by
  apply Zjf
  have hle:=Zj8 (Nat.succ_le_iff.mpr (Zpz hn j))
  change Zxz n j≤ Zpx n j at hle
  omega
lemma Zy3 {n:ℕ} (hn:0 < n) (k:ℕ):
    (∏ i:Fin k,Zxz n i.val)*Zpx n k=n:=by
  induction k with
  | zero=> simp [Zpx]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [mul_assoc,Zy1 hn k]
    exact ih
def Zb5 (n k:ℕ):Zab k:=
  (maxP n,(fun i=> Zxz (Zuc n) i.val),
    Zpx (Zuc n) k)
lemma Anchor.Zbc {n:ℕ} (hn:Anchor n) (k:ℕ):
    Zpw (Zb5 n k)=n:=by
  unfold Zpw Zb5
  rw [Zy3 hn.Zc1 k]
  exact hn.Zvi
lemma Anchor.Zb7 {n:ℕ} (hn:Anchor n) (k:ℕ):
    0 < (Zb5 n k).2.2:=Zpz hn.Zc1 k
lemma Anchor.Zbb {n:ℕ} (hn:Anchor n)
    {k:ℕ} (i:Fin k):(Zb5 n k).2.1 i≤ maxP n:=by
  have hdiv:Zpx (Zuc n) i.val∣n:=
    (Zpy hn.Zc1 (Nat.zero_le i.val)).trans hn.Zc0
  exact Zja (by have:=hn.1; omega) hdiv
lemma Anchor.Zb6 {n:ℕ} (hn:Anchor n)
    {k:ℕ} (i:Fin k):
    maxP (Zb5 n k).2.2≤(Zb5 n k).2.1 i:=
  Zy0 hn.Zc1 (Nat.le_of_lt i.isLt)
lemma Anchor.Zb9 {n k:ℕ} (hn:Anchor n)
    (hk:0 < k) (hlarge:1 < Zxz (Zuc n) (k-1)):
    ∀ i:Fin k,((Zb5 n k).2.1 i).Prime:=by
  intro i
  apply Zy2 hn.Zc1
  exact hlarge.trans_le (Zy0 hn.Zc1 (by have:=i.isLt; omega))
lemma Anchor.Zba {n k R:ℕ} (hn:Anchor n)
    (hlarge:R≤ Zxz (Zuc n) (k-1)):
    ∀ i:Fin k,R≤(Zb5 n k).2.1 i:=by
  intro i
  exact hlarge.trans (Zy0 hn.Zc1 (by have:=i.isLt; omega))
end E38
end
section
namespace E38
abbrev Zaa {k:ℕ} (b:Za9 k):=
  bandP (2^b.1) × (∀ i,bandP (2^(b.2.1 i)))
def Zpe {k:ℕ} (b:Za9 k) (s:Zaa b):Zab k:=
  (s.1.val,(fun i=> (s.2 i).val),b.2.2)
lemma Zpf {k:ℕ} (b:Za9 k):
    Function.Injective (Zpe b):=by
  intro s t h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun r:Zab k=> r.1) h)
  · funext i
    exact Subtype.ext (congrArg (fun r:Zab k=> r.2.1 i) h)
noncomputable def Zpa {k:ℕ} (b:Za9 k):Finset (Zab k):=
  Finset.univ.image (Zpe b)
lemma Zln {k:ℕ} {b:Za9 k} {r:Zab k}:
    r∈Zpa b↔r.1∈bandP (2^b.1) ∧
      (∀ i,r.2.1 i∈bandP (2^(b.2.1 i)))∧r.2.2=b.2.2:=by
  classical
  constructor
  · intro hr
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hr
    exact ⟨s.1.property,(fun i=> (s.2 i).property),rfl⟩
  · rintro ⟨hp,hf,hb⟩
    apply Finset.mem_image.mpr
    refine ⟨(⟨r.1,hp⟩,fun i=> ⟨r.2.1 i,hf i⟩),Finset.mem_univ _,?_⟩
    exact Prod.ext rfl (Prod.ext rfl hb.symm)
def Zdp (p:ℕ):ℕ:=Nat.log 2 (p-1)
lemma Zdq {p:ℕ} (hp:2≤ p):
    2^Zdp p < p∧p≤2^(Zdp p+1):=by
  have hlow:=Nat.pow_log_le_self 2 (show p-1 ≠ 0 by omega)
  have hhigh:=Nat.lt_pow_succ_log_self (by decide:1 < 2) (p-1)
  change 2^Zdp p≤ p-1 at hlow
  change p-1 < 2^(Zdp p+1) at hhigh
  omega
lemma Zlk {p:ℕ} (hp:p.Prime):
    p∈bandP (2^Zdp p):=by
  obtain ⟨hlow,hhigh⟩:=Zdq hp.two_le
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Ioc.mpr ⟨hlow,by simpa only [pow_succ'] using hhigh⟩,hp⟩
lemma Zds:Monotone Zdp:=by
  intro p q hpq
  exact Nat.log_mono_right (Nat.sub_le_sub_right hpq 1)
def Zb1 (n k:ℕ):Za9 k:=
  (Zdp (maxP n),
    (fun i=> Zdp (Zxz (Zuc n) i.val)),
    Zpx (Zuc n) k)
lemma Anchor.Zb8 {n k:ℕ} (hn:Anchor n)
    (hk:0 < k) (hlarge:1 < Zxz (Zuc n) (k-1)):
    Zb5 n k∈Zpa (Zb1 n k):=by
  apply Zln.mpr
  exact ⟨Zlk (Zjf (by have:=hn.1; omega)),
    (fun i=> Zlk (hn.Zb9 hk hlarge i)),rfl⟩
lemma Anchor.Zb4 {n k:ℕ} (hn:Anchor n)
    (hk:0 < k) (hlarge:1 < Zxz (Zuc n) (k-1)):
    Zag (Zb1 n k):=by
  have hp:=Zjf (by have:=hn.1; omega:1 < n)
  have hq:=hn.Zb9 hk hlarge
  refine ⟨hn.Zb7 k,?_,?_,?_⟩
  · intro i
    exact Zds (hn.Zbb i)
  · let i:Fin k:=⟨0,hk⟩
    have hb:=(hn.Zb6 i).trans (hn.Zbb i)
    exact hb.trans ((Zdq hp.two_le).2.trans
      (Nat.pow_le_pow_right (by norm_num) (by dsimp [Zb1]; omega)))
  · intro i
    exact (hn.Zb6 i).trans (Zdq (hq i).two_le).2
lemma Anchor.Zb2 {n k:ℕ} (hn:Anchor n)
    (hk:0 < k) (hlarge:1 < Zxz (Zuc n) (k-1)):
    Zp6 (Zb1 n k)≤ n:=by
  have hp:=Zjf (by have:=hn.1; omega:1 < n)
  have hq:=hn.Zb9 hk hlarge
  calc
    Zp6 (Zb1 n k)≤ Zpw (Zb5 n k):=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Zdq hp.two_le).1.le 2)
        (Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun i _ =>
          (Zdq (hq i).two_le).1.le))
    _=n:=hn.Zbc k
lemma Anchor.Zb3 {n k R:ℕ} (hn:Anchor n)
    (hk:0 < k) (hprime:1 < Zxz (Zuc n) (k-1))
    (hlarge:R≤ Zxz (Zuc n) (k-1)):
    ∀ i:Fin k,R≤2^((Zb1 n k).2.1 i+1):=by
  intro i
  exact (hn.Zba hlarge i).trans
    (Zdq (hn.Zb9 hk hprime i).two_le).2
end E38
end
section
namespace E38
lemma Zhf {Ω:Type*} (s:Finset Ω) (F:Ω→ℝ):
    (𝔼 r:s,F r.1)=𝔼 r∈s,F r:=by
  rw [Fintype.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,Fintype.card_coe]
  rw [Finset.sum_coe_sort s F]
lemma Zyf {k:ℕ} (s:Fin (k+1)→ Finset ℕ)
    (r:s 0) (f:∀ i:Fin k,s i.succ):
    Zye s (Fin.cons r f)=r.1*∏ i,(f i).1:=by
  simp [Zye,Fin.prod_univ_succ]
lemma Zq6 {k:ℕ}
    (s:Fin (k+1)→ Finset ℕ) (F:ℕ→ℝ) {K:ℝ} (hK:0≤ K)
    (hfirst:∀ v:ℕ,(𝔼 r∈s 0,F (r*v))≤ K):
    (𝔼 f:∀ i,s i,F (Zye s f))≤ K:=by
  classical
  let e:=Fin.consEquiv (fun i=> s i)
  have heq:(𝔼 f:∀ i,s i,F (Zye s f)) =
      𝔼 rf:s 0 × (∀ i:Fin k,s i.succ),F (Zye s (e rf)):=
    (Fintype.expect_equiv e
      (fun rf=> F (Zye s (e rf)))
      (fun f=> F (Zye s f)) (fun _=> rfl)).symm
  rw [heq]
  have hprod (rf:s 0 × (∀ i:Fin k,s i.succ)):
      Zye s (e rf)=rf.1.1*∏ i,(rf.2 i).1:=
    Zyf s rf.1 rf.2
  simp_rw [hprod]
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  apply Zhe _ _ hK
  intro f _
  change (𝔼 r:s 0,F (r.1*∏ i,(f i).1))≤ K
  rw [Zhf (s 0) (fun r=> F (r*∏ i,(f i).1))]
  exact hfirst (∏ i,(f i).1)
lemma Zo7 (t:Finset ℕ) {T:ℕ} (hT:2≤ T)
    (c:ℕ) (h:ℤ) (r:ℕ):0≤ Zo4 t T c h r:=by
  have hlogT:0 < Real.log (T:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < T))
  apply Finset.sum_nonneg
  intro p _
  apply mul_nonneg (div_nonneg (Real.log_natCast_nonneg p) hlogT.le)
  split_ifs <;> norm_num
lemma Zo6 (t:Finset ℕ) (T c v r:ℕ) (h:ℤ):
    Zo4 t T c h (r*v) =
      Zo4 t T (c*v) h r:=by
  unfold Zo4 Zuo
  rw [show c*(r*v)=c*v*r by ring]
theorem Zgu:
    ∃ K:ℝ,0 < K∧∃ T₀:ℕ,∀ T≥T₀,∀ N:Fin 10→ℕ,
      (∀ i,T^90≤ N i)→(∀ i,N i≤ T^110) →
      ∀ c:ℕ,∀ h:ℤ,∀ t:Finset ℕ,
      t⊆Nat.primesLE T→(∀ p∈t,¬ (p:ℤ)∣h) →
      (𝔼 f:∀ i,bandP (N i),
        Zo4 t T c h
          (Zye (fun i=> bandP (N i)) f)^50)≤ K:=by
  obtain ⟨K,hK,T₀,hmoment⟩:=Zgt
  refine ⟨K,hK,T₀,?_⟩
  intro T hT N hlow hhigh c h t ht hth
  apply Zq6 (k:=9)
    (fun i=> bandP (N i)) (fun v=> Zo4 t T c h v^50) hK.le
  intro v
  simp_rw [Zo6]
  exact hmoment T hT (N 0) (hlow 0) (hhigh 0) (c*v) h t ht hth
end E38
end
section
namespace E38
noncomputable def Zus (T:ℕ) (h:ℤ):Finset ℕ:=
  (Nat.primesLE T).filter fun p=> ¬ (p:ℤ)∣h
open Classical in
noncomputable def Ziy (T Y c V:ℕ) (h:ℤ):ℝ:=
  ∑ p∈(Finset.Ioc T Y).filter Nat.Prime,
    if Zuo c h p V then (1:ℝ) else 0
open Classical in
lemma Zk2 (t:Finset ℕ) {T:ℕ} (hT:2≤ T)
    (c:ℕ) (h:ℤ) (V:ℕ):
    Real.log (T:ℝ)*Zo4 t T c h V =
      ∑ p∈t,Real.log (p:ℝ) *
        if Zuo c h p V then (1:ℝ) else 0:=by
  have hlog:Real.log (T:ℝ) ≠ 0:=
    (Real.log_pos (by exact_mod_cast (by omega:1 < T))).ne'
  unfold Zo4
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  field_simp
theorem Zpo
    {n T Y c V:ℕ} {h:ℤ} (hn:0 < n) (hT:2≤ T) (hh:h ≠ 0)
    (heq:(n:ℤ)=(c*V:ℕ)+h) (hsmooth:maxP n≤ Y):
    (∑ p∈n.primeFactors,Real.log (p:ℝ)) ≤
      Real.log (h.natAbs:ℝ) +
        Real.log (T:ℝ)*Zo4 (Zus T h) T c h V +
        Real.log (Y:ℝ)*Ziy T Y c V h:=by
  classical
  let A:=n.primeFactors.filter fun p:ℕ=> (p:ℤ)∣h
  let B:=n.primeFactors.filter fun p:ℕ=> ¬ (p:ℤ)∣h∧p≤ T
  let C:=n.primeFactors.filter fun p:ℕ=> ¬ (p:ℤ)∣h∧T < p
  have hhit {p:ℕ} (hp:p∈n.primeFactors):Zuo c h p V:=by
    unfold Zuo
    rw [← heq]
    exact_mod_cast Nat.dvd_of_mem_primeFactors hp
  have hsplit:(∑ p∈n.primeFactors,Real.log (p:ℝ)) =
      (∑ p∈A,Real.log (p:ℝ))+(∑ p∈B,Real.log (p:ℝ)) +
        (∑ p∈C,Real.log (p:ℝ)):=by
    simp only [A,B,C,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hph:(p:ℤ)∣h <;> by_cases hpT:p≤ T <;>
      simp [hph,hpT,show (T < p)↔¬ p≤ T by omega]
  have hA:(∑ p∈A,Real.log (p:ℝ))≤ Real.log (h.natAbs:ℝ):=
    Zwa hh
      (fun p hp=> Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (fun p hp=> (Finset.mem_filter.mp hp).2)
  have hBsub:B⊆Zus T h:=by
    intro p hp
    obtain ⟨hp,hph,hpT⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpT,Nat.prime_of_mem_primeFactors hp⟩,hph⟩
  have hB:(∑ p∈B,Real.log (p:ℝ)) ≤
      Real.log (T:ℝ)*Zo4 (Zus T h) T c h V:=by
    rw [Zk2 _ hT]
    calc
      _=∑ p∈B,Real.log (p:ℝ) *
          if Zuo c h p V then (1:ℝ) else 0:=by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [if_pos (hhit (Finset.mem_filter.mp hp).1),mul_one]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hBsub (fun p _ _ =>
        mul_nonneg (Real.log_natCast_nonneg p) (by split_ifs <;> norm_num))
  have hCsub:C⊆(Finset.Ioc T Y).filter Nat.Prime:=by
    intro p hp
    obtain ⟨hp,_,hpT⟩:=Finset.mem_filter.mp hp
    have hpP:=Nat.prime_of_mem_primeFactors hp
    have hpY:=(Zqd hn.ne' hpP
      (Nat.dvd_of_mem_primeFactors hp)).trans hsmooth
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpT,hpY⟩,hpP⟩
  have hC:(∑ p∈C,Real.log (p:ℝ))≤ Real.log (Y:ℝ)*Ziy T Y c V h:=by
    unfold Ziy
    rw [Finset.mul_sum]
    calc
      _≤∑ p∈C,Real.log (Y:ℝ) *
          if Zuo c h p V then (1:ℝ) else 0:=by
        apply Finset.sum_le_sum
        intro p hp
        have hpf:=(Finset.mem_filter.mp hp).1
        rw [if_pos (hhit hpf),mul_one]
        exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).pos)
          (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hCsub hp)).1).2)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hCsub (fun p _ _ =>
        mul_nonneg (Real.log_natCast_nonneg Y) (by split_ifs <;> norm_num))
  rw [hsplit]
  linarith
theorem Zv9
    {n D T Y c V:ℕ} {h:ℤ} (hn:0 < n) (hDpos:0 < D)
    (hD:∀ d:ℕ,d^2∣n→ d≤ D) (hT:2≤ T) (hh:h ≠ 0)
    (heq:(n:ℤ)=(c*V:ℕ)+h) (hsmooth:maxP n≤ Y):
    Real.log (n:ℝ)≤2*Real.log (D:ℝ)+Real.log (h.natAbs:ℝ) +
      Real.log (T:ℝ)*Zo4 (Zus T h) T c h V +
      Real.log (Y:ℝ)*Ziy T Y c V h:=by
  have hrad:=Zjw hn hDpos hD
  have hmass:=Zpo hn hT hh heq hsmooth
  linarith
end E38
end
section
namespace E38
def Zu4 (ε:ℤˣ) {H:ℕ} (j:Fin H):ℤ:=
  (ε:ℤ)*(j.val+1:ℕ)
lemma Zu5 (ε:ℤˣ) {H:ℕ} (j:Fin H):
    (Zu4 ε j).natAbs=j.val+1:=by
  simp only [Zu4,Int.natAbs_mul,Int.natAbs_natCast,
    Int.isUnit_iff_natAbs_eq.mp ε.isUnit,one_mul]
lemma Zu6 (ε:ℤˣ) {H:ℕ} (j:Fin H):Zu4 ε j ≠ 0:=by
  apply Int.natAbs_ne_zero.mp
  rw [Zu5]
  omega
noncomputable def Zur (s:Fin 10→ Finset ℕ) (T H c:ℕ) (ε:ℤˣ)
    (f:∀ i,s i):ℝ:=
  ∑ j:Fin H,Zo4 (Zus T (Zu4 ε j)) T c
    (Zu4 ε j) (Zye s f)
def Zae (s:Fin 10→ Finset ℕ) (T H c D:ℕ) (ε:ℤˣ) (L:ℝ)
    (f:∀ i,s i):Prop:=
  ∀ j:Fin H,∃ n:ℕ,0 < n ∧
    (n:ℤ)=(c*Zye s f:ℕ)+Zu4 ε j ∧
    maxP n≤ T^110∧(∀ d:ℕ,d^2∣n→ d≤ D)∧L≤ Real.log n
lemma Zw9 (s:Fin 10→ Finset ℕ) (T H c:ℕ) (ε:ℤˣ)
    (f:∀ i,s i):
    (∑ j:Fin H,Ziy T (T^110) c (Zye s f) (Zu4 ε j)) =
      Zto s (Zlv T) H c ε f:=by
  simp only [Ziy,Zuo,Zu4,
    Zto,Zlv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  simp
lemma Zae.Zk1
    {s:Fin 10→ Finset ℕ} {T H c D:ℕ} {ε:ℤˣ} {L:ℝ} {f:∀ i,s i}
    (hevent:Zae s T H c D ε L f) (hT:2≤ T) (hD:0 < D):
    (H:ℝ)*L≤(H:ℝ)*(2*Real.log D+Real.log H) +
      Real.log T*Zur s T H c ε f +
      (110*Real.log T)*Zto s (Zlv T) H c ε f:=by
  have hpoint (j:Fin H):L≤2*Real.log D+Real.log H +
      Real.log T*Zo4 (Zus T (Zu4 ε j)) T c
        (Zu4 ε j) (Zye s f) +
      Real.log (T^110:ℕ) *
        Ziy T (T^110) c (Zye s f) (Zu4 ε j):=by
    obtain ⟨n,hn,heq,hsmooth,hsq,hL⟩:=hevent j
    have hmass:=Zv9 hn hD hsq hT (Zu6 ε j) heq hsmooth
    have hlog:Real.log ((Zu4 ε j).natAbs:ℝ)≤ Real.log (H:ℝ):=by
      rw [Zu5]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast (by have:=j.isLt; omega:j.val+1≤ H))
    linarith
  have hsum:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin H))) (fun j _=> hpoint j)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Zur,Zw9,
    Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,mul_add] using hsum
lemma Zae.Zut
    {s:Fin 10→ Finset ℕ} {T H c D:ℕ} {ε:ℤˣ} {L U:ℝ} {f:∀ i,s i}
    (hevent:Zae s T H c D ε L f) (hT:2≤ T) (hD:0 < D)
    (hL:2*Real.log D+Real.log H+111*U*Real.log T≤ L):
    (H:ℝ)*U≤ Zur s T H c ε f ∨
      (H:ℝ)*U≤ Zto s (Zlv T) H c ε f:=by
  have hmass:=hevent.Zk1 hT hD
  have hlog:0 < Real.log (T:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < T))
  by_contra h
  push Not at h
  have hsmall:=mul_lt_mul_of_pos_left h.1 hlog
  have hlarge:=mul_lt_mul_of_pos_left h.2 (show 0 < 110*Real.log (T:ℝ) by positivity)
  have hthreshold:=mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤ H by positivity)
  nlinarith
theorem Zgv:
    ∃ K:ℝ,0 < K∧∃ T₀:ℕ,∀ T≥T₀,∀ N:Fin 10→ℕ,
      (∀ i,T^90≤ N i)→(∀ i,N i≤ T^110)→∀ H:ℕ,0 < H →
      ∀ c:ℕ,∀ ε:ℤˣ,∀ U:ℝ,0 < U →
      ((Finset.univ.filter fun f:∀ i,bandP (N i)=> (H:ℝ)*U ≤
        Zur (fun i=> bandP (N i)) T H c ε f).card:ℝ) /
        (Fintype.card (∀ i,bandP (N i)):ℝ)≤ K/U^50:=by
  obtain ⟨K,hK,T₁,hm⟩:=Zgu
  refine ⟨K,hK,max 2 T₁,?_⟩
  intro T hT N hlow hhigh H hH c ε U hU
  let:Nonempty (Fin H):=⟨⟨0,hH⟩⟩
  have hT2:2≤ T:=(le_max_left _ _).trans hT
  have hmoment:=hm T ((le_max_right _ _).trans hT) N hlow hhigh c
  convert
    Zhk (Finset.univ:Finset (Fin H)) Finset.univ_nonempty Finset.univ
      (fun j f=> Zo4 (Zus T (Zu4 ε j)) T c
        (Zu4 ε j) (Zye (fun i=> bandP (N i)) f)) K
      (fun j _ f _=> Zo7 _ hT2 c _ _)
      (fun j _=> hmoment (Zu4 ε j) (Zus T (Zu4 ε j))
        (Finset.filter_subset _ _) (fun p hp=> (Finset.mem_filter.mp hp).2)) hU using 1
  simp only [Finset.card_univ,Fintype.card_fin,Zur]
  rfl
open Classical in
lemma Zhi {Ω:Type*} (s:Finset Ω) (A B E:Ω→ Prop)
    (hE:∀ ω∈s,E ω→ A ω∨B ω):
    ((s.filter E).card:ℝ)/(s.card:ℝ) ≤
      ((s.filter A).card:ℝ)/(s.card:ℝ)+((s.filter B).card:ℝ)/(s.card:ℝ):=by
  classical
  have hsub:s.filter E⊆s.filter A ∪ s.filter B:=by
    intro ω hω
    obtain ⟨hωs,hωE⟩:=Finset.mem_filter.mp hω
    rcases hE ω hωs hωE with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hωs,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hωs,hb⟩)
  have hc:(s.filter E).card≤(s.filter A).card+(s.filter B).card:=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
open Classical in
theorem Zgy:
    ∃ C K U₀:ℝ,0 < C∧0 < K∧0 < U₀∧∃ T₀:ℕ,
      ∀ T≥T₀,∀ N:Fin 10→ℕ,
      (∀ i,T^90≤ N i)→(∀ i,N i≤ T^110) →
      ∀ H:ℕ,0 < H→ H≤ T→(H:ℝ)*(C*(Real.log T^5/(T:ℝ)))≤1 →
      ∀ c D:ℕ,0 < D→∀ ε:ℤˣ,∀ U L:ℝ,U₀≤ U→(H:ℝ)≤ U^48 →
      2*Real.log D+Real.log H+111*U*Real.log T≤ L →
      ((Finset.univ.filter fun f:∀ i,bandP (N i) =>
        Zae (fun i=> bandP (N i)) T H c D ε L f).card:ℝ) /
        (Fintype.card (∀ i,bandP (N i)):ℝ)≤ K/((H:ℝ)*U^2):=by
  obtain ⟨C,Kl,U₀,hC,hKl,hU₀,Tl,hl⟩:=Zgs
  obtain ⟨Ks,hKs,Ts,hs⟩:=Zgv
  refine ⟨C,Ks+Kl,U₀,hC,by positivity,hU₀,max 2 (max Tl Ts),?_⟩
  intro T hT N hlow hhigh H hH hHT hmix c D hD ε U L hU hHU hL
  have hT2:2≤ T:=(le_max_left _ _).trans hT
  have hTl:Tl≤ T:=(le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTs:Ts≤ T:=(le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hUpos:0 < U:=hU₀.trans_le hU
  have hHpos:(0:ℝ) < H:=by exact_mod_cast hH
  have hsmall:=hs T hTs N hlow hhigh H hH c ε U hUpos
  have hlarge:=hl T hTl N hlow hhigh H hH hHT hmix c ε U hU
  have hunion:=Zhi
    (Finset.univ:Finset (∀ i,bandP (N i)))
    (fun f=> (H:ℝ)*U≤ Zur (fun i=> bandP (N i)) T H c ε f)
    (fun f=> (H:ℝ)*U≤ Zto (fun i=> bandP (N i))
      (Zlv T) H c ε f)
    (Zae (fun i=> bandP (N i)) T H c D ε L)
    (fun f _ hf=> hf.Zut hT2 hD hL)
  simp only [Finset.card_univ] at hunion
  have hsmall':Ks/U^50≤ Ks/((H:ℝ)*U^2):=by
    apply div_le_div_of_nonneg_left hKs.le (by positivity)
    calc
      (H:ℝ)*U^2≤ U^48*U^2:=mul_le_mul_of_nonneg_right hHU (by positivity)
      _=U^50:=by rw [← pow_add]
  exact hunion.trans ((add_le_add (hsmall.trans hsmall') hlarge).trans (by rw [add_div]))
end E38
end
section
namespace E38
def Zad (T H D:ℕ) (ε:ℤˣ) (L:ℝ) (a:ℕ):Prop:=
  ∀ j:Fin H,∃ n:ℕ,0 < n∧(n:ℤ)=(a:ℤ)+Zu4 ε j ∧
    maxP n≤ T^110∧(∀ d:ℕ,d^2∣n→ d≤ D)∧L≤ Real.log n
open Classical in
lemma Zhd {Ω:Type*} (s:Finset Ω)
    (E:Ω→ Prop) {δ:ℝ}
    (h:((s.filter E).card:ℝ)/(s.card:ℝ)≤δ):
    ((s.filter E).card:ℝ)≤δ*s.card:=by
  classical
  by_cases hz:s.card=0
  · have hs:=Finset.card_eq_zero.mp hz
    simp [hs]
  · exact (div_le_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hz))).mp h
open Classical in
lemma Zpb {k:ℕ} (b:Za9 k) (E:ℕ→ Prop):
    ((Zpa b).filter fun r=> E (Zpw r)).card =
      ∑ p:bandP (2^b.1),
        (Finset.univ.filter fun f:∀ i,bandP (2^(b.2.1 i)) =>
          E (Zpw (Zpe b (p,f)))).card:=by
  classical
  rw [Zpa,Finset.filter_image,
    Finset.card_image_of_injective _ (Zpf b)]
  simp only [Finset.card_filter,Fintype.sum_prod_type]
open Classical in
lemma Zpc {k:ℕ} (b:Za9 k) (E:ℕ→ Prop) {δ:ℝ}
    (h:∀ p:bandP (2^b.1),
      ((Finset.univ.filter fun f:∀ i,bandP (2^(b.2.1 i)) =>
        E (Zpw (Zpe b (p,f)))).card:ℝ) ≤
      δ*Fintype.card (∀ i,bandP (2^(b.2.1 i)))):
    (((Zpa b).filter fun r=> E (Zpw r)).card:ℝ) ≤
      δ*Zp8 b:=by
  rw [Zpb,Nat.cast_sum]
  calc
    _≤∑ _p:bandP (2^b.1),
        δ*(Fintype.card (∀ i,bandP (2^(b.2.1 i))):ℝ):=
      Finset.sum_le_sum fun p _=> h p
    _=_:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
        Fintype.card_pi,Zp8,Nat.cast_mul,Nat.cast_prod]
      ring
open Classical in
lemma Zpd (b:Za9 10) (T H D:ℕ)
    (ε:ℤˣ) (L δ:ℝ)
    (hprob:∀ c:ℕ,
      ((Finset.univ.filter fun f:∀ i,bandP (2^(b.2.1 i)) =>
        Zae (fun i=> bandP (2^(b.2.1 i))) T H c D ε L f).card:ℝ) /
        (Fintype.card (∀ i,bandP (2^(b.2.1 i))):ℝ)≤δ):
    (((Zpa b).filter fun r=> Zad T H D ε L (Zpw r)).card:ℝ) ≤
      δ*Zp8 b:=by
  apply Zpc
  intro p
  have h:=Zhd Finset.univ
    (Zae (fun i=> bandP (2^(b.2.1 i))) T H (p.val^2*b.2.2) D ε L)
    (by simpa only [Finset.card_univ] using hprob (p.val^2*b.2.2))
  have hevent (f:∀ i,bandP (2^(b.2.1 i))):
      Zad T H D ε L (Zpw (Zpe b (p,f))) ↔
        Zae (fun i=> bandP (2^(b.2.1 i))) T H (p.val^2*b.2.2)
          D ε L f:=by
    have hvalue:Zpw (Zpe b (p,f)) =
        (p.val^2*b.2.2)*Zye (fun i=> bandP (2^(b.2.1 i))) f:=by
      simp only [Zpw,Zpe,Zye]
      ring
    rw [hvalue]
    rfl
  have hfilter:=Finset.filter_congr
    (s:=(Finset.univ:Finset (∀ i,bandP (2^(b.2.1 i)))))
    (fun f _=> hevent f)
  rw [hfilter]
  simpa only [Finset.card_univ] using h
open Classical in
noncomputable def Zi0 (B:Finset (Za9 10)) (T H D:ℕ)
    (ε:ℤˣ) (L:ℝ):Finset ℕ:=
  B.biUnion fun b=> ((Zpa b).filter fun r =>
    Zad T H D ε L (Zpw r)).image Zpw
open Classical in
lemma Zi1 (B:Finset (Za9 10)) (T H D:ℕ)
    (ε:ℤˣ) (L δ:ℝ)
    (hbox:∀ b∈B,
      (((Zpa b).filter fun r =>
        Zad T H D ε L (Zpw r)).card:ℝ) ≤
        δ*Zp8 b):
    ((Zi0 B T H D ε L).card:ℝ)≤δ*∑ b∈B,(Zp8 b:ℝ):=by
  have hnat:(Zi0 B T H D ε L).card ≤
      ∑ b∈B,((Zpa b).filter fun r=> Zad T H D ε L
        (Zpw r)).card:=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _=> Finset.card_image_le)
  calc
    ((Zi0 B T H D ε L).card:ℝ) ≤
        ∑ b∈B,(((Zpa b).filter fun r=> Zad T H D ε L
          (Zpw r)).card:ℝ):=by
      exact_mod_cast hnat
    _≤∑ b∈B,δ*Zp8 b:=Finset.sum_le_sum hbox
    _=_:=(Finset.mul_sum ..).symm
theorem Zgp:
    ∃ C K U₀:ℝ,0 < C∧0 < K∧0 < U₀∧∃ T₀ d₀ P₀:ℕ,
      ∀ T≥T₀,∀ N R:ℕ,1 < R→∀ B:Finset (Za9 10),
      (∀ b∈B,Zag b)→(∀ b∈B,Zp6 b≤ N) →
      (∀ b∈B,d₀≤ b.1)→(∀ b∈B,∀ i,d₀≤ b.2.1 i) →
      (∀ b∈B,∀ i,max P₀ (128*Zp7 10*R)≤2^(b.2.1 i+1)) →
      (∀ b∈B,∀ i,T^90≤2^(b.2.1 i)) →
      (∀ b∈B,∀ i,2^(b.2.1 i)≤ T^110) →
      ∀ H:ℕ,0 < H→ H≤ T→(H:ℝ)*(C*(Real.log T^5/(T:ℝ)))≤1 →
      ∀ D:ℕ,0 < D→∀ ε:ℤˣ,∀ U L:ℝ,U₀≤ U→(H:ℝ)≤ U^48 →
      2*Real.log D+Real.log H+111*U*Real.log T≤ L →
      ((Zi0 B T H D ε L).card:ℝ) ≤
        K*(Real.log (N:ℝ)/Real.log (R:ℝ))*(anchors N).card /
          ((H:ℝ)*U^2):=by
  classical
  obtain ⟨C,Kp,U₀,hC,hKp,hU₀,T₀,hprob⟩:=Zgy
  obtain ⟨d₀,P₀,hnorm⟩:=Zg7 10 (by decide)
  let Kb:ℝ:=(60^(10+1)*Nat.factorial 10*(8*Zp7 10):ℕ)
  have hKb:0 < Kb:=by dsimp [Kb,Zp7]; positivity
  refine ⟨C,Kp*Kb,U₀,hC,mul_pos hKp hKb,hU₀,T₀,d₀,P₀,?_⟩
  intro T hT N R hR B hvalid hsize hbase htuple hlarge hlo hhi H hH hHT hmix D hD ε U L hU hHU hL
  have hUpos:0 < U:=hU₀.trans_le hU
  let δ:=Kp/((H:ℝ)*U^2)
  have hδ:0≤δ:=by dsimp [δ]; positivity
  have hbox (b:Za9 10) (hb:b∈B):
      (((Zpa b).filter fun r =>
        Zad T H D ε L (Zpw r)).card:ℝ) ≤
        δ*Zp8 b:=by
    apply Zpd
    intro c
    exact hprob T hT (fun i=> 2^(b.2.1 i)) (hlo b hb) (hhi b hb)
      H hH hHT hmix c D hD ε U L hU hHU hL
  have hgood:=Zi1 B T H D ε L δ hbox
  have hmass:(∑ b∈B,(Zp8 b:ℝ)) ≤
      Kb*(Real.log (N:ℝ)/Real.log (R:ℝ))*(anchors N).card:=by
    simpa only [Nat.cast_sum,Kb] using hnorm N R hR B hvalid hsize hbase htuple hlarge
  calc
    ((Zi0 B T H D ε L).card:ℝ)≤δ*∑ b∈B,(Zp8 b:ℝ):=hgood
    _≤δ*(Kb*(Real.log (N:ℝ)/Real.log (R:ℝ))*(anchors N).card):=
      mul_le_mul_of_nonneg_left hmass hδ
    _=_:=by dsimp [δ]; ring
end E38
end
section
namespace E38
noncomputable def Zen (N Q Y:ℕ):Finset ℕ:=
  (anchors N).filter fun n =>
    Q≤ Zxz (Zuc n) 9∧maxP n≤ Y
lemma Zll {N Q Y n:ℕ}:n∈Zen N Q Y ↔
    1≤ n∧n≤ N∧Anchor n ∧
      Q≤ Zxz (Zuc n) 9∧maxP n≤ Y:=by
  simp [Zen,and_assoc]
noncomputable def Zeh (N Q Y:ℕ):Finset (Za9 10):=
  (Zen N Q Y).image (fun n=> Zb1 n 10)
open Classical in
noncomputable def Zhy (N Q T H D:ℕ) (ε:ℤˣ) (L:ℝ):Finset ℕ:=
  (Zen N Q (T^110)).filter (Zad T H D ε L)
lemma Zdr {p d:ℕ} (hp:2^d < p):d≤ Zdp p:=
  Nat.le_log_of_pow_le (by decide) (by omega:2^d≤ p-1)
lemma Zhz {N Q T H D:ℕ}
    (hQ:2≤ Q) (ε:ℤˣ) (L:ℝ):
    Zhy N Q T H D ε L ⊆
      Zi0 (Zeh N Q (T^110)) T H D ε L:=by
  classical
  intro n hn
  obtain ⟨hneligible,hnsmooth⟩:=Finset.mem_filter.mp hn
  obtain ⟨_,_,hbad,hlarge,_⟩:=Zll.mp hneligible
  have hprime:1 < Zxz (Zuc n) 9:=by omega
  apply Finset.mem_biUnion.mpr
  refine ⟨Zb1 n 10,Finset.mem_image.mpr ⟨n,hneligible,rfl⟩,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨Zb5 n 10,Finset.mem_filter.mpr ⟨?_,?_⟩,
    hbad.Zbc 10⟩
  · exact hbad.Zb8 (by decide) hprime
  · simpa only [hbad.Zbc] using hnsmooth
lemma Zem {N Q Y:ℕ} (hQ:2≤ Q):
    ∀ b∈Zeh N Q Y,Zag b:=by
  intro b hb
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨_,_,hbad,hlarge,_⟩:=Zll.mp hn
  exact hbad.Zb4 (by decide)
    (by change 1 < Zxz (Zuc n) 9; omega)
lemma Zel {N Q Y:ℕ} (hQ:2≤ Q):
    ∀ b∈Zeh N Q Y,Zp6 b≤ N:=by
  intro b hb
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨_,hnN,hbad,hlarge,_⟩:=Zll.mp hn
  exact (hbad.Zb2 (by decide)
    (by change 1 < Zxz (Zuc n) 9; omega)).trans hnN
lemma Zek {N Q Y d:ℕ} (hQ:2≤ Q) (hdQ:2^d < Q):
    ∀ b∈Zeh N Q Y,d≤ b.1∧∀ i,d≤ b.2.1 i:=by
  intro b hb
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨_,_,hbad,hlarge,_⟩:=Zll.mp hn
  have hi:∀ i:Fin 10,d≤(Zb1 n 10).2.1 i:=by
    intro i
    exact Zdr (hdQ.trans_le (hbad.Zba hlarge i))
  exact ⟨(hi 0).trans ((hbad.Zb4 (by decide)
    (by change 1 < Zxz (Zuc n) 9; omega)).2.1 0),hi⟩
lemma Zei {N Q Y R:ℕ} (hQ:2≤ Q) (hRQ:R≤ Q):
    ∀ b∈Zeh N Q Y,∀ i,R≤2^(b.2.1 i+1):=by
  intro b hb
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨_,_,hbad,hlarge,_⟩:=Zll.mp hn
  exact hbad.Zb3 (by decide)
    (by change 1 < Zxz (Zuc n) 9; omega) (hRQ.trans hlarge)
lemma Zej {N Q T:ℕ} (hQ:2≤ Q) (hTQ:2*T^90≤ Q):
    ∀ b∈Zeh N Q (T^110),∀ i,
      T^90≤2^(b.2.1 i)∧2^(b.2.1 i)≤ T^110:=by
  intro b hb
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hb
  obtain ⟨_,_,hbad,hlarge,htop⟩:=Zll.mp hn
  intro i
  have hqi:=hbad.Zb9 (by decide)
    (by change 1 < Zxz (Zuc n) 9; omega) i
  obtain ⟨hlo,hhi⟩:=Zdq hqi.two_le
  have hlow:=hTQ.trans (hbad.Zba hlarge i)
  have hhigh:=(hbad.Zbb i).trans htop
  constructor
  · rw [pow_succ'] at hhi
    exact Nat.le_of_mul_le_mul_left (hlow.trans hhi) (by decide:0 < 2)
  · exact hlo.le.trans hhigh
theorem Zgo:
    ∃ C K U₀:ℝ,0 < C∧0 < K∧0 < U₀∧∃ T₀ d₀ P₀:ℕ,
      ∀ T≥T₀,∀ N R Q:ℕ,1 < R→2≤ Q→2^d₀ < Q →
      2*T^90≤ Q→ max P₀ (128*Zp7 10*R)≤ Q →
      ∀ H:ℕ,0 < H→ H≤ T→(H:ℝ)*(C*(Real.log T^5/(T:ℝ)))≤1 →
      ∀ D:ℕ,0 < D→∀ ε:ℤˣ,∀ U L:ℝ,U₀≤ U→(H:ℝ)≤ U^48 →
      2*Real.log D+Real.log H+111*U*Real.log T≤ L →
      ((Zhy N Q T H D ε L).card:ℝ) ≤
        K*(Real.log (N:ℝ)/Real.log (R:ℝ))*(anchors N).card /
          ((H:ℝ)*U^2):=by
  obtain ⟨C,K,U₀,hC,hK,hU₀,T₀,d₀,P₀,hbound⟩:=Zgp
  refine ⟨C,K,U₀,hC,hK,hU₀,T₀,d₀,P₀,?_⟩
  intro T hT N R Q hR hQ hdQ hTQ hPQ H hH hHT hmix D hD ε U L hU hHU hL
  have hscale:=Zek (N:=N) (Y:=T^110) hQ hdQ
  have hpool:=Zej (N:=N) hQ hTQ
  have h:=hbound T hT N R hR (Zeh N Q (T^110))
    (Zem hQ) (Zel hQ)
    (fun b hb=> (hscale b hb).1) (fun b hb=> (hscale b hb).2)
    (Zei hQ hPQ)
    (fun b hb i=> (hpool b hb i).1) (fun b hb i=> (hpool b hb i).2)
    H hH hHT hmix D hD ε U L hU hHU hL
  exact (show ((Zhy N Q T H D ε L).card:ℝ) ≤
      (Zi0 (Zeh N Q (T^110)) T H D ε L).card by
    exact_mod_cast Finset.card_le_card
      (Zhz hQ ε L)).trans h
end E38
end
section
namespace E38
noncomputable def Zhv (N Q T Hmax D:ℕ) (L:ℝ):Finset ℕ:=
  (Finset.Icc 1 Hmax).biUnion fun H =>
    (Zhy N Q T H D (1:ℤˣ) L).image (fun a=> a+H) ∪
      (Zhy N Q T H D (-1:ℤˣ) L).image (fun a=> a-H)
lemma Zhx (N Q T Hmax D:ℕ) (L:ℝ):
    (Zhv N Q T Hmax D L).card ≤
      ∑ H∈Finset.Icc 1 Hmax,
        ((Zhy N Q T H D (1:ℤˣ) L).card +
          (Zhy N Q T H D (-1:ℤˣ) L).card):=by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro H _
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
lemma Zhw (N Q T Hmax D:ℕ) (L F:ℝ) (hF:0≤ F)
    (h:∀ H∈Finset.Icc 1 Hmax,∀ ε:ℤˣ,
      ((Zhy N Q T H D ε L).card:ℝ)≤ F/H):
    ((Zhv N Q T Hmax D L).card:ℝ)≤2*F*(1+Real.log Hmax):=by
  have hsum:(∑ H∈Finset.Icc 1 Hmax,(H:ℝ)⁻¹)≤1+Real.log Hmax:=by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log Hmax
  calc
    ((Zhv N Q T Hmax D L).card:ℝ) ≤
        ∑ H∈Finset.Icc 1 Hmax,
          (((Zhy N Q T H D (1:ℤˣ) L).card:ℝ) +
            (Zhy N Q T H D (-1:ℤˣ) L).card):=by
      exact_mod_cast Zhx N Q T Hmax D L
    _≤∑ H∈Finset.Icc 1 Hmax,(2*F)*(H:ℝ)⁻¹:=by
      apply Finset.sum_le_sum
      intro H hH
      have h₁:=h H hH (1:ℤˣ)
      have h₂:=h H hH (-1:ℤˣ)
      simpa only [div_eq_mul_inv,two_mul,add_mul] using add_le_add h₁ h₂
    _=(2*F)*∑ H∈Finset.Icc 1 Hmax,(H:ℝ)⁻¹:=(Finset.mul_sum ..).symm
    _≤_:=mul_le_mul_of_nonneg_left hsum (by positivity)
theorem Zgn:
    ∃ C K U₀:ℝ,0 < C∧0 < K∧0 < U₀∧∃ T₀ d₀ P₀:ℕ,
      ∀ T≥T₀,∀ N R Q:ℕ,1≤ N→1 < R→2≤ Q→2^d₀ < Q →
      2*T^90≤ Q→ max P₀ (128*Zp7 10*R)≤ Q →
      ∀ Hmax:ℕ,0 < Hmax→ Hmax≤ T →
      (Hmax:ℝ)*(C*(Real.log T^5/(T:ℝ)))≤1 →
      ∀ D:ℕ,0 < D→∀ U L:ℝ,U₀≤ U→(Hmax:ℝ)≤ U^48 →
      2*Real.log D+Real.log Hmax+111*U*Real.log T≤ L →
      ((Zhv N Q T Hmax D L).card:ℝ) ≤
        K*(1+Real.log Hmax)*(Real.log (N:ℝ)/Real.log (R:ℝ)) *
          (anchors N).card/U^2:=by
  obtain ⟨C,K,U₀,hC,hK,hU₀,T₁,d₀,P₀,hbound⟩:=Zgo
  refine ⟨C,2*K,U₀,hC,by positivity,hU₀,max 2 T₁,d₀,P₀,?_⟩
  intro T hT N R Q hN hR hQ hdQ hTQ hPQ Hmax hHmax hHT hmix D hD U L hU hHU hL
  have hT2:2≤ T:=(le_max_left _ _).trans hT
  have hT₁:T₁≤ T:=(le_max_right _ _).trans hT
  have hUpos:0 < U:=hU₀.trans_le hU
  let F:=K*(Real.log (N:ℝ)/Real.log (R:ℝ))*(anchors N).card/U^2
  have hlogN:0≤ Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have hlogR:0 < Real.log (R:ℝ):=Real.log_pos (by exact_mod_cast hR)
  have hF:0≤ F:=by dsimp [F]; positivity
  have hsmall (H:ℕ) (hH:H∈Finset.Icc 1 Hmax) (ε:ℤˣ):
      ((Zhy N Q T H D ε L).card:ℝ)≤ F/H:=by
    obtain ⟨hH1,hHHmax⟩:=Finset.mem_Icc.mp hH
    have hH0:0 < H:=by omega
    have hmixfactor:0≤ C*(Real.log T^5/(T:ℝ)):=by
      have hlogT:0≤ Real.log (T:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ T))
      positivity
    have hmixH:(H:ℝ)*(C*(Real.log T^5/(T:ℝ)))≤1:=
      (mul_le_mul_of_nonneg_right (show (H:ℝ)≤ Hmax by exact_mod_cast hHHmax)
        hmixfactor).trans hmix
    have hlogH:Real.log (H:ℝ)≤ Real.log Hmax:=
      Real.log_le_log (by exact_mod_cast hH0) (by exact_mod_cast hHHmax)
    have h:=hbound T hT₁ N R Q hR hQ hdQ hTQ hPQ H hH0 (hHHmax.trans hHT)
      hmixH D hD ε U L hU ((show (H:ℝ)≤ Hmax by exact_mod_cast hHHmax).trans hHU) (by linarith)
    exact h.trans_eq (by dsimp [F]; ring)
  have h:=Zhw N Q T Hmax D L F hF hsmall
  exact h.trans_eq (by dsimp [F]; ring)
end E38
end
section
namespace E38
def Ziz (N D:ℕ):Finset ℕ:=
  (Finset.Icc 1 N).filter fun n=> ∃ d∈Finset.Icc D N,d^2∣n
lemma Zbe (N d:ℕ):
    ((Finset.Icc 1 N).filter fun n=> d∣n).card=N/d:=by
  have hset:(Finset.Icc 1 N).filter (fun n=> d∣n) =
      (Finset.range (N+1)).filter (fun n=> n ≠ 0∧d∣n):=by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
    omega
  rw [hset]
  exact Nat.card_multiples' N d
lemma Zj1 (N D:ℕ):
    (Ziz N D).card≤∑ d∈Finset.Icc D N,N/d^2:=by
  have hset:Ziz N D =
      (Finset.Icc D N).biUnion (fun d=> (Finset.Icc 1 N).filter fun n=> d^2∣n):=by
    ext n
    simp only [Ziz,Finset.mem_filter,Finset.mem_biUnion]
    aesop
  rw [hset]
  exact Finset.card_biUnion_le.trans_eq (by simp_rw [Zbe])
theorem Zj0 {N D:ℕ} (hD:1≤ D):
    ((Ziz N D).card:ℝ)≤2*N/D:=by
  have hsum:(∑ d∈Finset.Icc D N,((d:ℝ)^2)⁻¹)≤2/(D:ℝ):=by
    have hset:Finset.Icc D N=Finset.Ioo (D-1) (N+1):=by
      ext d
      simp only [Finset.mem_Icc,Finset.mem_Ioo]
      omega
    rw [hset]
    have h:=sum_Ioo_inv_sq_le (α:=ℝ) (D-1) (N+1)
    have hcast:((D-1:ℕ):ℝ)+1=D:=by exact_mod_cast (by omega:D-1+1=D)
    rwa [hcast] at h
  calc
    ((Ziz N D).card:ℝ) ≤
        ∑ d∈Finset.Icc D N,((N/d^2:ℕ):ℝ):=by
      exact_mod_cast Zj1 N D
    _≤∑ d∈Finset.Icc D N,(N:ℝ)*((d:ℝ)^2)⁻¹:=by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos:0 < d:=by have:=(Finset.mem_Icc.mp hd).1; omega
      rw [← div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos (show (0:ℝ) < d by exact_mod_cast hdpos) 2)).mpr
      exact_mod_cast Nat.div_mul_le_self N (d^2)
    _=(N:ℝ)*∑ d∈Finset.Icc D N,((d:ℝ)^2)⁻¹:=(Finset.mul_sum ..).symm
    _≤(N:ℝ)*(2/D):=mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)
    _=_:=by ring
noncomputable def Zvd (N W D:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 N).filter fun n=> ∃ a∈Ziz (2*N) D,
    a≤ n+W∧n≤ a+W
lemma Zvf (N W D:ℕ):
    (Zvd N W D).card ≤
      (2*W+1)*(Ziz (2*N) D).card:=by
  classical
  have hsub:Zvd N W D ⊆
      (Ziz (2*N) D).biUnion fun a=> Finset.Icc (a-W) (a+W):=by
    intro n hn
    simp only [Zvd,Finset.mem_filter] at hn
    obtain ⟨_,a,ha,hlo,hhi⟩:=hn
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_Icc.mpr ⟨by omega,hhi⟩⟩
  calc
    _≤_:=Finset.card_le_card hsub
    _≤∑ a∈Ziz (2*N) D,(Finset.Icc (a-W) (a+W)).card:=
      Finset.card_biUnion_le
    _≤∑ _∈Ziz (2*N) D,(2*W+1):=by
      apply Finset.sum_le_sum
      intro a _
      rw [Nat.card_Icc]
      omega
    _=_:=by simp [mul_comm]
theorem Zve {N W D:ℕ} (hD:1≤ D):
    ((Zvd N W D).card:ℝ)≤(8*W+4:ℝ)*N/D:=by
  have h₁:=Zvf N W D
  have h₂:=Zj0 (N:=2*N) hD
  calc
    ((Zvd N W D).card:ℝ) ≤
        (2*W+1:ℝ)*(Ziz (2*N) D).card:=by exact_mod_cast h₁
    _≤(2*W+1:ℝ)*(2*(2*N:ℕ)/D):=by gcongr
    _=_:=by push_cast; ring
noncomputable def Zaz (N D:ℕ):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 N).filter fun n=> ∃ u v:ℕ,
    BadInt u v∧u≤ n∧n≤ v∧D≤ topP u v
lemma Zb0 {u₀ N H D:ℕ}
    (hanchor:∀ u v:ℕ,u₀≤ u→ BadInt u v →
      ∃ a∈Finset.Icc u v,topP u v^2∣a ∧
        maxP a=topP u v):
    (Zaz N D).card ≤
      2*u₀+(Zks N H).card+(Zvd N (2*H) D).card:=by
  classical
  have hsub:Zaz N D⊆Finset.Icc 1 (2*u₀) ∪
      (Zks N H ∪ Zvd N (2*H) D):=by
    intro n hn
    obtain ⟨hnrange,u,v,hbad,hun,hnv,hQ⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN⟩:=Finset.mem_Icc.mp hnrange
    by_cases hsmall:n≤2*u₀
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1,hsmall⟩)
    apply Finset.mem_union_right
    by_cases hlong:2*H≤ v-u+1
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,
        u,v,hbad,hun,hnv,hlong⟩
    apply Finset.mem_union_right
    have hratio:=hbad.Zsp
    obtain ⟨a,ha,hdiv,_⟩:=hanchor u v (by omega) hbad
    obtain ⟨hua,hav⟩:=Finset.mem_Icc.mp ha
    have hapos:0 < a:=by have:=hbad.1; omega
    have hsq:topP u v^2≤ a:=Nat.le_of_dvd hapos hdiv
    have hQa:topP u v≤ a:=by
      have hQ1:=Zoh (prodI u v)
      change 1≤ topP u v at hQ1
      nlinarith
    have hamem:a∈Ziz (2*N) D:=by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,topP u v,
        Finset.mem_Icc.mpr ⟨hQ,by omega⟩,hdiv⟩
    simp only [Zvd,Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,a,hamem,by omega,by omega⟩
  calc
    _≤_:=Finset.card_le_card hsub
    _≤(Finset.Icc 1 (2*u₀)).card +
        (Zks N H ∪ Zvd N (2*H) D).card:=
      Finset.card_union_le _ _
    _≤(Finset.Icc 1 (2*u₀)).card +
        ((Zks N H).card+(Zvd N (2*H) D).card):=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _=_:=by rw [Nat.card_Icc]; omega
theorem Zg3:∃ E N₀:ℕ,∀ N≥N₀,
    ∀ H D:ℕ,0 < H→ H^2≤2*N→1≤ D →
      ((Zaz N D).card:ℝ) ≤
        E+7680*(N:ℝ)*Real.log N/H+(16*H+4:ℝ)*N/D:=by
  obtain ⟨u₀,hanchor⟩:=Zft
  obtain ⟨E,N₀,hlong⟩:=Zg4
  refine ⟨2*u₀+E,N₀,?_⟩
  intro N hN H D hH hHN hD
  have h₁:=Zb0 (N:=N) (H:=H) (D:=D) hanchor
  have h₂:=hlong N hN H hH hHN
  have h₃:=Zve (N:=N) (W:=2*H) hD
  have h₁R:((Zaz N D).card:ℝ) ≤
      (2*u₀:ℕ)+(Zks N H).card +
        (Zvd N (2*H) D).card:=by exact_mod_cast h₁
  calc
    _≤_:=h₁R
    _≤((2*u₀:ℕ):ℝ) +
        (E+7680*(N:ℝ)*Real.log N/H)+(8*(2*H:ℕ)+4:ℝ)*N/D:=by
      gcongr
    _=_:=by push_cast; ring
end E38
end
section
open scoped BigOperators Topology Asymptotics
open Filter Asymptotics
namespace E38
noncomputable section
def extraSet (N:ℕ):Finset ℕ:=badSet N \ anchors N
def extra (x:ℝ):ℝ:=((extraSet ⌊x⌋₊).card:ℝ)
theorem B_split (x:ℝ):B x=A x+extra x:=by
  have h:=Finset.card_sdiff_add_card_eq_card
    (Zub ⌊x⌋₊)
  unfold B A extra extraSet
  exact_mod_cast (by omega:(badSet ⌊x⌋₊).card =
    (anchors ⌊x⌋₊).card+(badSet ⌊x⌋₊ \ anchors ⌊x⌋₊).card)
end
end E38
end
section
namespace E38
open Classical in
noncomputable def Ztv (N W:ℕ):Finset ℕ:=
  (extraSet N).filter fun n=> ∃ u v:ℕ,
    BadInt u v∧u≤ n∧n≤ v∧v-u≤ W
noncomputable def Zia (N Q Y:ℕ):Finset ℕ:=
  anchors N \ Zen N Q Y
def Zie (S:Finset ℕ) (W:ℕ):Finset ℕ:=
  S.biUnion fun a=> Finset.Icc (a-W) (a+W)
lemma Zif (S:Finset ℕ) (W:ℕ):
    (Zie S W).card≤(2*W+1)*S.card:=by
  calc
    _≤∑ a∈S,(Finset.Icc (a-W) (a+W)).card:=Finset.card_biUnion_le
    _≤∑ _a∈S,(2*W+1):=by
      apply Finset.sum_le_sum
      intro a _
      rw [Nat.card_Icc]
      omega
    _=_:=by simp [mul_comm]
lemma Zvh {N W D n m:ℕ}
    (hn1:1≤ n) (hnN:n≤ N) (hm1:1≤ m) (hmN:m≤2*N)
    (hmn:m≤ n+W) (hnm:n≤ m+W)
    (hnot:n ∉ Zvd N W (D+1)):
    ∀ d:ℕ,d^2∣m→ d≤ D:=by
  intro d hd
  by_contra hlarge
  have hsq:d^2≤ m:=Nat.le_of_dvd (by omega) hd
  have hdN:d≤2*N:=by nlinarith
  have hm:m∈Ziz (2*N) (D+1):=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1,hmN⟩,d,
      Finset.mem_Icc.mpr ⟨by omega,hdN⟩,hd⟩
  apply hnot
  simp only [Zvd,Finset.mem_filter]
  exact ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,m,hm,hmn,hnm⟩
lemma BadInt.Zav {u v a:ℕ} (hbad:BadInt u v)
    (ha:a∈Finset.Icc u v) (hsq:topP u v^2∣a)
    (hP:maxP a=topP u v):Anchor a:=by
  have ha1:1≤ a:=hbad.1.trans (Finset.mem_Icc.mp ha).1
  have hp:=Zjf hbad.2.2.1
  have hle:=Zj8 ha1
  rw [hP] at hle
  exact ⟨hp.two_le.trans hle,by rwa [hP]⟩
lemma Ztw {u₀ N W M Q T D:ℕ} {L:ℝ}
    (hanchor:∀ u v:ℕ,u₀≤ u→ BadInt u v →
      ∃ a∈Finset.Icc u v,topP u v^2∣a ∧
        maxP a=topP u v)
    (hM:1≤ M) (hL:L≤ Real.log (M:ℝ)):
    Ztv N W⊆Finset.Icc 1 (2*u₀+M+W) ∪
      (Finset.Icc (N-W) N ∪
      (Zie (Zia N Q (T^110)) W ∪
      (Zvd N W (D+1) ∪ Zhv N Q T W D L))):=by
  classical
  intro n hn
  obtain ⟨hnexcess,u,v,hbad,hun,hnv,hwidth⟩:=Finset.mem_filter.mp hn
  obtain ⟨hnbad,hnnot⟩:=Finset.mem_sdiff.mp hnexcess
  obtain ⟨hn1,hnN,_⟩:=Zlj.mp hnbad
  by_cases hsmall:n≤2*u₀+M+W
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1,hsmall⟩)
  apply Finset.mem_union_right
  by_cases hboundary:N-W≤ n
  · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hboundary,hnN⟩)
  apply Finset.mem_union_right
  have hratio:=hbad.Zsp
  have huv:=hbad.2.1
  have hu₀:u₀≤ u:=by omega
  have huM:M≤ u:=by omega
  obtain ⟨a,ha,hsq,hP⟩:=hanchor u v hu₀ hbad
  obtain ⟨hua,hav⟩:=Finset.mem_Icc.mp ha
  have ha1:1≤ a:=hbad.1.trans hua
  have haN:a≤ N:=by omega
  have haBad:=hbad.Zav ha hsq hP
  have haSingleton:a∈anchors N:=Zlq.mpr ⟨ha1,haN,haBad⟩
  by_cases haEligible:a∈Zen N Q (T^110)
  · apply Finset.mem_union_right
    by_cases hsquare:n∈Zvd N W (D+1)
    · exact Finset.mem_union_left _ hsquare
    apply Finset.mem_union_right
    have han:a ≠ n:=by intro heq; exact hnnot (heq ▸ haSingleton)
    have htop:topP u v≤ T^110:=by
      rw [← hP]
      exact (Zll.mp haEligible).2.2.2.2
    have hregular (m:ℕ) (hm:m∈Finset.Icc u v):
        0 < m∧maxP m≤ T^110 ∧
          (∀ d:ℕ,d^2∣m→ d≤ D)∧L≤ Real.log m:=by
      obtain ⟨hum,hmv⟩:=Finset.mem_Icc.mp hm
      have hm1:1≤ m:=hbad.1.trans hum
      exact ⟨by omega,(Zj7 hbad.1 hm).trans htop,
        Zvh hn1 hnN hm1
          (by omega) (by omega) (by omega) hsquare,
        hL.trans (Real.log_le_log (by exact_mod_cast (by omega:0 < M))
          (by exact_mod_cast huM.trans hum))⟩
    apply Finset.mem_biUnion.mpr
    rcases lt_or_gt_of_ne han with hal | hna
    · let H:=n-a
      have hH:1≤ H∧H≤ W:=by dsimp [H]; omega
      refine ⟨H,Finset.mem_Icc.mpr hH,Finset.mem_union_left _ ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨a,Finset.mem_filter.mpr ⟨haEligible,?_⟩,by dsimp [H]; omega⟩
      intro j
      let m:=a+(j.val+1)
      have hj:=j.isLt
      have hm:m∈Finset.Icc u v:=by
        dsimp [m,H] at *
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨hmpos,hmsmooth,hmsq,hmlog⟩:=hregular m hm
      refine ⟨m,hmpos,?_,hmsmooth,hmsq,hmlog⟩
      simp [m,Zu4,Nat.cast_add]
    · let H:=a-n
      have hH:1≤ H∧H≤ W:=by dsimp [H]; omega
      refine ⟨H,Finset.mem_Icc.mpr hH,Finset.mem_union_right _ ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨a,Finset.mem_filter.mpr ⟨haEligible,?_⟩,by dsimp [H]; omega⟩
      intro j
      let m:=a-(j.val+1)
      have hj:=j.isLt
      have hja:j.val+1≤ a:=by dsimp [H] at hj; omega
      have hm:m∈Finset.Icc u v:=by
        dsimp [m,H] at *
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨hmpos,hmsmooth,hmsq,hmlog⟩:=hregular m hm
      refine ⟨m,hmpos,?_,hmsmooth,hmsq,hmlog⟩
      simp [m,Zu4,Nat.cast_sub hja,Nat.cast_add,sub_eq_add_neg]
  · apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_sdiff.mpr ⟨haSingleton,haEligible⟩,
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
theorem Zgb:∃ E:ℕ,∀ N W M Q T D:ℕ,∀ L:ℝ,
    1≤ M→ L≤ Real.log (M:ℝ) →
    (Ztv N W).card≤ E+M+2*W +
      (2*W+1)*(Zia N Q (T^110)).card +
      (Zvd N W (D+1)).card+(Zhv N Q T W D L).card:=by
  obtain ⟨u₀,hanchor⟩:=Zft
  refine ⟨2*u₀+1,?_⟩
  intro N W M Q T D L hM hL
  have hsub:=Ztw (N:=N) (W:=W) (Q:=Q) (T:=T) (D:=D)
    hanchor hM hL
  have hc:=Finset.card_le_card hsub
  have h₁:=Finset.card_union_le (Finset.Icc 1 (2*u₀+M+W))
    (Finset.Icc (N-W) N ∪ (Zie (Zia N Q (T^110)) W ∪
      (Zvd N W (D+1) ∪ Zhv N Q T W D L)))
  have h₂:=Finset.card_union_le (Finset.Icc (N-W) N)
    (Zie (Zia N Q (T^110)) W ∪
      (Zvd N W (D+1) ∪ Zhv N Q T W D L))
  have h₃:=Finset.card_union_le (Zie (Zia N Q (T^110)) W)
    (Zvd N W (D+1) ∪ Zhv N Q T W D L)
  have h₄:=Finset.card_union_le (Zvd N W (D+1))
    (Zhv N Q T W D L)
  have hnear:=Zif (Zia N Q (T^110)) W
  have hinit:(Finset.Icc 1 (2*u₀+M+W)).card=2*u₀+M+W:=by simp
  have hboundary:(Finset.Icc (N-W) N).card≤ W+1:=by rw [Nat.card_Icc]; omega
  omega
theorem Zgc:
    ∃ C K U₀:ℝ,0 < C∧0 < K∧0 < U₀∧∃ E T₀ d₀ P₀:ℕ,
      ∀ T≥T₀,∀ N R Q:ℕ,1≤ N→1 < R→2≤ Q→2^d₀ < Q →
      2*T^90≤ Q→ max P₀ (128*Zp7 10*R)≤ Q →
      ∀ W:ℕ,0 < W→ W≤ T→(W:ℝ)*(C*(Real.log T^5/(T:ℝ)))≤1 →
      ∀ D M:ℕ,0 < D→1≤ M→∀ U L:ℝ,U₀≤ U→(W:ℝ)≤ U^48 →
      2*Real.log D+Real.log W+111*U*Real.log T≤ L→ L≤ Real.log (M:ℝ) →
      ((Ztv N W).card:ℝ)≤ E+M+2*W +
        (2*W+1:ℝ)*(Zia N Q (T^110)).card +
        (8*W+4:ℝ)*N/(D+1) +
        K*(1+Real.log W)*(Real.log (N:ℝ)/Real.log (R:ℝ)) *
          (anchors N).card/U^2:=by
  obtain ⟨E,hred⟩:=Zgb
  obtain ⟨C,K,U₀,hC,hK,hU₀,T₀,d₀,P₀,hbound⟩:=Zgn
  refine ⟨C,K,U₀,hC,hK,hU₀,E,T₀,d₀,P₀,?_⟩
  intro T hT N R Q hN hR hQ hdQ hTQ hPQ W hW hWT hmix D M hD hM U L hU hWU hL hLM
  have h₁:=hred N W M Q T D L hM hLM
  have h₂:=Zve (N:=N) (W:=W) (by omega:1≤ D+1)
  have h₃:=hbound T hT N R Q hN hR hQ hdQ hTQ hPQ W hW hWT hmix D hD U L hU hWU hL
  have h₁R:((Ztv N W).card:ℝ)≤ E+M+2*W +
      (2*W+1:ℝ)*(Zia N Q (T^110)).card +
      (Zvd N W (D+1)).card+(Zhv N Q T W D L).card:=by
    exact_mod_cast h₁
  have h₂':((Zvd N W (D+1)).card:ℝ)≤(8*W+4:ℝ)*N/(D+1):=by
    simpa only [Nat.cast_add,Nat.cast_one] using h₂
  linarith
end E38
end
section
namespace E38
lemma Zv8 (N H T:ℕ):
    letI:∀ q:bandP T,NeZero q.1:=
      fun q=> ⟨(Finset.mem_filter.mp q.2).2.ne_zero⟩
    Zv6 N H T ⊆
      Zs6
        (fun q:bandP T=> Zyw (1:(ZMod q.1)ˣ) H) 0 N:=by
  classical
  let:∀ q:bandP T,NeZero q.1:=
    fun q=> ⟨(Finset.mem_filter.mp q.2).2.ne_zero⟩
  intro n hn
  obtain ⟨hnrange,hsmooth⟩:=Finset.mem_filter.mp hn
  obtain ⟨hn1,hnN⟩:=Finset.mem_Icc.mp hnrange
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
  intro q hres
  obtain ⟨j,hj,hz⟩:=(Zlt (1:(ZMod q.1)ˣ)).mp hres
  have hzero:((n+j:ℕ):ZMod q.1)=0:=by
    simpa only [Units.val_one,one_mul,Nat.cast_add] using hz
  have hdiv:=(ZMod.natCast_eq_zero_iff (n+j) q.1).mp hzero
  have hle:=(Zqd (by omega:n+j ≠ 0)
    (Finset.mem_filter.mp q.2).2 hdiv).trans (hsmooth j hj)
  exact (not_le_of_gt (Finset.mem_Ioc.mp (Finset.mem_filter.mp q.2).1).1) hle
theorem Zgx:∃ T₀:ℕ,∀ T≥T₀,
    ∀ k H:ℕ,0 < k→0 < H→ H≤ T→20*(k:ℝ)*Real.log T≤ T →
    ∀ N:ℕ,(2*T)^(2*k)≤ N →
      ((Zv6 N H T).card:ℝ) ≤
        ((N:ℝ)+N)/(((H:ℝ)/(40*k*Real.log T))^k):=by
  obtain ⟨T₀,hbound⟩:=Zgm
  refine ⟨T₀,?_⟩
  intro T hT k H hk hH hHT hkT N hpower
  let:∀ q:bandP T,NeZero q.1:=
    fun q=> ⟨(Finset.mem_filter.mp q.2).2.ne_zero⟩
  have h:=hbound T hT k H hk hH hHT hkT 0 N hpower (fun _=> 1)
  exact (show ((Zv6 N H T).card:ℝ) ≤
    (Zs6
      (fun q:bandP T=> Zyw (1:(ZMod q.1)ˣ) H) 0 N).card by
      exact_mod_cast Finset.card_le_card (Zv8 N H T)).trans h
lemma Zfs {N W H T:ℕ} (hH:0 < H) (hHW:2*H≤ W+1):
    extraSet N⊆Ztv N W ∪
      (Zaz N T ∪
        (Zv6 N H T ∪ (Zv6 N H T).image (fun a=> a+H-1))):=by
  classical
  intro n hn
  by_cases hshort:n∈Ztv N W
  · exact Finset.mem_union_left _ hshort
  apply Finset.mem_union_right
  have hnB:=(Finset.mem_sdiff.mp hn).1
  obtain ⟨hn1,hnN,u,v,hbad,hun,hnv⟩:=Zlj.mp hnB
  have hlen:W < v-u:=by
    by_contra h
    exact hshort (Finset.mem_filter.mpr ⟨hn,u,v,hbad,hun,hnv,by omega⟩)
  by_cases hlarge:T≤ topP u v
  · apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,u,v,hbad,hun,hnv,hlarge⟩
  apply Finset.mem_union_right
  have hQT:topP u v≤ T:=by omega
  have hsmooth:∀ m∈Finset.Icc u v,maxP m≤ T:=by
    intro m hm
    exact (Zja (Zim hbad.1).ne'
      (Zdo hm)).trans hQT
  by_cases hright:n+H-1≤ v
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,?_⟩
    intro j hj
    have hjH:=Finset.mem_range.mp hj
    exact hsmooth (n+j) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨n+1-H,?_,by omega⟩
    apply Finset.mem_filter.mpr
    have hleft:u≤ n+1-H:=by omega
    refine ⟨Finset.mem_Icc.mpr ⟨by have:=hbad.1; omega,by omega⟩,?_⟩
    intro j hj
    have hjH:=Finset.mem_range.mp hj
    exact hsmooth (n+1-H+j) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
theorem Zfq {N W H T:ℕ}
    (hH:0 < H) (hHW:2*H≤ W+1):
    (extraSet N).card≤(Ztv N W).card +
      (Zaz N T).card+2*(Zv6 N H T).card:=by
  have h:=Finset.card_le_card (Zfs (N:=N) (T:=T) hH hHW)
  have h₁:=Finset.card_union_le (Ztv N W)
    (Zaz N T ∪
      (Zv6 N H T ∪ (Zv6 N H T).image (fun a=> a+H-1)))
  have h₂:=Finset.card_union_le (Zaz N T)
    (Zv6 N H T ∪ (Zv6 N H T).image (fun a=> a+H-1))
  have h₃:=Finset.card_union_le (Zv6 N H T)
    ((Zv6 N H T).image (fun a=> a+H-1))
  have himage:((Zv6 N H T).image (fun a=> a+H-1)).card ≤
      (Zv6 N H T).card:=Finset.card_image_le
  omega
end E38
end
section
open Filter
open scoped Topology
namespace E38
lemma Zjv {α:Type*} {l:Filter α} {f:α→ℝ}
    (hf:Tendsto f l atTop):
    Tendsto (fun x=> Real.log (⌊Real.exp (f x)⌋₊:ℝ)-f x) l (𝓝 0):=by
  have he:=Real.tendsto_exp_atTop.comp hf
  have hr:=(tendsto_nat_floor_div_atTop (R:=ℝ)).comp he
  have hl:=(Real.continuousAt_log (by norm_num:(1:ℝ) ≠ 0)).tendsto.comp hr
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [hf.eventually (eventually_ge_atTop (0:ℝ))] with x hx
  have hp:0 < ⌊Real.exp (f x)⌋₊:=Nat.floor_pos.mpr (Real.one_le_exp hx)
  simp only [Function.comp_apply]
  rw [Real.log_div (by exact_mod_cast hp.ne') (Real.exp_ne_zero _),Real.log_exp]
lemma Zju {α:Type*} {l:Filter α} {f:α→ℝ}
    (hf:Tendsto f l atTop):
    Tendsto (fun x=> Real.log (⌊Real.exp (f x)⌋₊:ℝ)/f x) l (𝓝 1):=by
  have h:=((Zjv hf).div_atTop hf).add_const 1
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  field_simp
  ring
noncomputable def scaleLog (N:ℕ):ℝ:=
  Real.sqrt (Real.log (N:ℝ)*Real.log (Real.log (N:ℝ))/2)/1000
noncomputable def baseN (N:ℕ):ℕ:=⌊Real.exp (scaleLog N)⌋₊
lemma Zsv (N:ℕ):0≤ scaleLog N:=by unfold scaleLog; positivity
lemma Zoi (N:ℕ):1≤ baseN N:=
  Nat.floor_pos.mpr (Real.one_le_exp (Zsv N))
lemma Zk5:Tendsto (fun N:ℕ=> Real.log (N:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem Zsx:Tendsto scaleLog atTop atTop:=by
  have hloglog:=Real.tendsto_log_atTop.comp Zk5
  exact (Real.tendsto_sqrt_atTop.comp
    ((Zk5.atTop_mul_atTop₀ hloglog).atTop_div_const
      (by norm_num:(0:ℝ) < 2))).atTop_div_const
      (by norm_num:(0:ℝ) < 1000)
theorem Zt7:Tendsto baseN atTop atTop:=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp Zsx)
theorem Zkc:
    Tendsto (fun N=> Real.log (baseN N:ℝ)/scaleLog N) atTop (𝓝 1):=
  Zju Zsx
lemma Zss {N:ℕ} (hL:0 < Real.log (N:ℝ)):
    scaleLog N/Real.log N =
      Real.sqrt (Real.log (Real.log (N:ℝ))/(2*Real.log N))/1000:=by
  have heq:Real.log (N:ℝ)*Real.log (Real.log (N:ℝ))/2 =
      Real.log (N:ℝ)^2*(Real.log (Real.log (N:ℝ))/(2*Real.log N)):=by
    field_simp
  unfold scaleLog
  rw [heq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL.le]
  field_simp
theorem Zst:
    Tendsto (fun N=> scaleLog N/Real.log (N:ℝ)) atTop (𝓝 0):=by
  have hratio:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Zk5
  have hh:Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))/(2*Real.log N)) atTop (𝓝 0):=by
    convert hratio.div_const 2 using 1
    · funext N
      simp only [Function.comp_apply,id_eq]
      ring
    · norm_num
  have h:=hh.sqrt.div_const 1000
  simp only [Real.sqrt_zero,zero_div] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (0:ℝ))] with N hN
  exact (Zss hN).symm
theorem Zkb:
    Tendsto (fun N=> Real.log (baseN N:ℝ)/Real.log (N:ℝ)) atTop (𝓝 0):=by
  have h:=Zkc.mul Zst
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [Zsx.eventually (eventually_gt_atTop (0:ℝ))] with N hN
  field_simp
theorem Zfa (a:ℕ):∀ᶠ N:ℕ in atTop,baseN N^a≤ N:=by
  have hr:=Zkb.const_mul (a:ℝ)
  simp only [mul_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds (by norm_num:(0:ℝ) < 1)),
    Zk5.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_ge_atTop 1] with N hratio hlog hN
  have hnum:(a:ℝ)*Real.log (baseN N:ℝ)≤ Real.log N:=by
    have h':(a:ℝ)*Real.log (baseN N:ℝ)/Real.log N≤1:=by
      simpa only [mul_div_assoc] using hratio.le
    simpa only [one_mul] using (div_le_iff₀ hlog).mp h'
  have hreal:(baseN N:ℝ)^a≤ N:=by
    apply (Real.log_le_log_iff (by
      exact_mod_cast (pow_pos
        (show 0 < baseN N from lt_of_lt_of_le Nat.zero_lt_one (Zoi N)) a))
      (by exact_mod_cast (by omega:0 < N))).mp
    rwa [Real.log_pow]
  exact_mod_cast hreal
lemma Zko:
    Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))) atTop atTop:=
  Real.tendsto_log_atTop.comp Zk5
lemma Zkd:
    Tendsto (fun N=> Real.log (baseN N:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Zt7)
lemma Zsw {N:ℕ} (_hL:0≤ Real.log (N:ℝ))
    (hll:0≤ Real.log (Real.log (N:ℝ))):
    scaleLog N^2=Real.log N*Real.log (Real.log N)/2000000:=by
  rw [scaleLog,div_pow,Real.sq_sqrt (by positivity)]
  norm_num
  ring
theorem Zk8:
    Tendsto (fun N=> Real.log (scaleLog N)/Real.log (Real.log (N:ℝ))) atTop (𝓝 (1/2)):=by
  have hr:Tendsto (fun N:ℕ=> Real.log (Real.log (Real.log (N:ℝ))) /
      Real.log (Real.log (N:ℝ))) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Zko
  let c:=Real.log 2/2+Real.log 1000
  have hc:Tendsto (fun N:ℕ=> c/Real.log (Real.log (N:ℝ))) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Zko
  have h:=((hr.const_mul (1/2)).sub hc).const_add (1/2)
  norm_num only [mul_zero,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ))] with N hN
  have hL:0 < Real.log (N:ℝ):=by linarith
  have hll:0 < Real.log (Real.log (N:ℝ)):=Real.log_pos hN
  have hsqrt:0 < Real.sqrt (Real.log (N:ℝ)*Real.log (Real.log (N:ℝ))/2):=
    Real.sqrt_pos.mpr (by positivity)
  rw [scaleLog,Real.log_div hsqrt.ne' (by norm_num),Real.log_sqrt (by positivity),
    Real.log_div (mul_ne_zero hL.ne' hll.ne') (by norm_num),Real.log_mul hL.ne' hll.ne']
  dsimp [c]
  field_simp
  ring
theorem Zkr:
    Tendsto (fun N=> Real.log (Real.log (baseN N:ℝ))-Real.log (scaleLog N))
      atTop (𝓝 0):=by
  have h:=(Real.continuousAt_log (by norm_num:(1:ℝ) ≠ 0)).tendsto.comp
    Zkc
  rw [Real.log_one] at h
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zsx.eventually (eventually_gt_atTop (0:ℝ))] with N hS hf
  simp only [Function.comp_apply]
  exact Real.log_div hS.ne' hf.ne'
theorem Zkp:
    Tendsto (fun N=> Real.log (Real.log (baseN N:ℝ))/Real.log (Real.log (N:ℝ)))
      atTop (𝓝 (1/2)):=by
  have h:=(Zkr.div_atTop Zko).add
    Zk8
  norm_num only [zero_add] at h
  convert h using 1
  funext N
  ring
theorem Zt6:
    Tendsto (fun N:ℕ=> Real.log (N:ℝ)*Real.log (Real.log (baseN N:ℝ)) /
      Real.log (baseN N:ℝ)^2) atTop (𝓝 1000000):=by
  have hinv:=Zkc.inv₀ (by norm_num:(1:ℝ) ≠ 0)
  simp only [inv_div,inv_one] at hinv
  have h:=(Zkp.mul (hinv.pow 2)).const_mul 2000000
  norm_num only [one_pow,mul_one] at h
  have h':Tendsto (fun N=> (2000000:ℝ) *
      (Real.log (Real.log (baseN N:ℝ))/Real.log (Real.log (N:ℝ)) *
        (scaleLog N/Real.log (baseN N:ℝ))^2)) atTop (𝓝 1000000):=by
    convert h using 1
  apply h'.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ))] with N hN hS
  have hL:0≤ Real.log (N:ℝ):=by linarith
  have hll:0 < Real.log (Real.log (N:ℝ)):=Real.log_pos hN
  rw [div_pow,Zsw hL hll.le]
  field_simp
theorem Zkm:
    Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))/Real.log (baseN N:ℝ))
      atTop (𝓝 0):=by
  have hinv:=Zkp.inv₀ (by norm_num:(1/2:ℝ) ≠ 0)
  simp only [inv_div] at hinv
  have hslow:Tendsto (fun N=> Real.log (Real.log (baseN N:ℝ)) /
      Real.log (baseN N:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Zkd
  have h:=hinv.mul hslow
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (1:ℝ))] with N hN
  have hp:0 < Real.log (Real.log (baseN N:ℝ)):=Real.log_pos hN
  field_simp
theorem Zf2 (a:ℕ):∀ᶠ N:ℕ in atTop,
    Real.log (N:ℝ)^a≤ baseN N:=by
  have hr:=Zkm.const_mul (a:ℝ)
  simp only [mul_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds (by norm_num:(0:ℝ) < 1)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zk5.eventually (eventually_gt_atTop (0:ℝ))] with N hratio hS hL
  have hnum:(a:ℝ)*Real.log (Real.log (N:ℝ))≤ Real.log (baseN N:ℝ):=by
    have h':(a:ℝ)*Real.log (Real.log (N:ℝ))/Real.log (baseN N:ℝ)≤1:=by
      simpa only [mul_div_assoc] using hratio.le
    simpa only [one_mul] using (div_le_iff₀ hS).mp h'
  apply (Real.log_le_log_iff (pow_pos hL a) (by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (Zoi N)))).mp
  rwa [Real.log_pow]
theorem Zsu:
    Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))*scaleLog N/Real.log N) atTop (𝓝 0):=by
  have hraw:=(isLittleO_log_rpow_rpow_atTop (s:=1) 3 (by norm_num)).tendsto_div_nhds_zero.comp
    Zk5
  have hr:Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))^3/Real.log N) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_ofNat,Real.rpow_one] using hraw
  have h:=(hr.div_const 2000000).sqrt
  simp only [zero_div,Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ))] with N hN
  have hL:0 < Real.log (N:ℝ):=by linarith
  have hll:0≤ Real.log (Real.log (N:ℝ)):=(Real.log_pos hN).le
  have hsq:(Real.log (Real.log (N:ℝ))*scaleLog N/Real.log N)^2 =
      Real.log (Real.log (N:ℝ))^3/Real.log N/2000000:=by
    rw [div_pow,mul_pow,Zsw hL.le hll]
    field_simp
  rw [← hsq,Real.sqrt_sq (div_nonneg (mul_nonneg hll (Zsv N)) hL.le)]
theorem Zkn:
    Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))*Real.log (baseN N:ℝ)/Real.log N)
      atTop (𝓝 0):=by
  have h:=Zsu.mul Zkc
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [Zsx.eventually (eventually_gt_atTop (0:ℝ))] with N hN
  field_simp
theorem Zt3:
    Tendsto (fun N:ℕ=> (1+Real.log (Real.log (N:ℝ))) *
      Real.log (baseN N:ℝ)/Real.log N) atTop (𝓝 0):=by
  have h:=Zkb.add Zkn
  simp only [add_zero] at h
  convert h using 1
  funext N
  ring
end E38
end
section
open Filter
open scoped Topology
namespace E38
noncomputable def Zkk (N:ℕ):ℕ:=⌈Real.log (2*N:ℕ)⌉₊
noncomputable def width (N:ℕ):ℕ:=Zkk N^20
noncomputable def Zlu (N:ℕ):ℕ:=baseN N^10
noncomputable def Zs5 (N:ℕ):ℕ:=baseN N^910
noncomputable def Zbz (N:ℕ):ℕ:=baseN N^920
noncomputable def Zvg (N:ℕ):ℕ:=baseN N^3000
noncomputable def Zix (N:ℕ):ℕ:=baseN N^6000
noncomputable def Zqw (N:ℕ):ℝ:=
  Real.log (N:ℝ)/(10000*Real.log (baseN N:ℝ))
noncomputable def nearErr (N:ℕ):ℝ:=
  (1+Real.log (width N:ℝ)) *
    (Real.log (N:ℝ)/Real.log (Zs5 N:ℝ))/Zqw N^2
lemma Zkl {N:ℕ} (hN:1≤ N) (hL:2≤ Real.log (N:ℝ)):
    Real.log (N:ℝ)≤ Zkk N ∧
      (Zkk N:ℝ)≤2*Real.log N:=by
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hlog2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)
    norm_num at h
    exact h
  have hlog2N:0≤ Real.log (2*N:ℕ):=
    Real.log_nonneg (by exact_mod_cast (by omega:1≤2*N))
  have hlow:Real.log (N:ℝ)≤ Real.log (2*N:ℕ):=
    Real.log_le_log hNpos (by exact_mod_cast (by omega:N≤2*N))
  have hceil:=Nat.ceil_lt_add_one hlog2N
  change (Zkk N:ℝ) < Real.log (2*N:ℕ)+1 at hceil
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hNpos.ne'] at hceil
  exact ⟨hlow.trans (Nat.le_ceil _),by linarith⟩
lemma Zty {N:ℕ} (hN:1≤ N) (hL:2≤ Real.log (N:ℝ)):
    0 < width N∧1+Real.log (width N:ℝ) ≤
      41*(1+Real.log (Real.log (N:ℝ))):=by
  obtain ⟨hlo,hhi⟩:=Zkl hN hL
  have hB:(0:ℝ) < Zkk N:=by linarith
  have hLpos:0 < Real.log (N:ℝ):=by linarith
  have hll:0≤ Real.log (Real.log (N:ℝ)):=Real.log_nonneg (by linarith)
  have hlogB:=Real.log_le_log hB hhi
  rw [Real.log_mul (by norm_num) hLpos.ne'] at hlogB
  have hlog2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)
    norm_num at h
    exact h
  constructor
  · exact pow_pos (by exact_mod_cast hB) 20
  · rw [width,Nat.cast_pow,Real.log_pow]
    norm_num
    linarith
lemma Znh {N:ℕ} (hL:0 < Real.log (N:ℝ))
    (hS:0 < Real.log (baseN N:ℝ)):
    nearErr N=(100000000/910:ℝ) *
      (1+Real.log (width N:ℝ))*Real.log (baseN N:ℝ)/Real.log N:=by
  unfold nearErr Zs5 Zqw
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  field_simp
  ring
theorem Zni:Tendsto nearErr atTop (𝓝 0):=by
  have hmajor:=Zt3.const_mul ((100000000/910:ℝ)*41)
  simp only [mul_zero] at hmajor
  have hbounds:∀ᶠ N:ℕ in atTop,0≤ nearErr N ∧
      nearErr N≤((100000000/910:ℝ)*41) *
        ((1+Real.log (Real.log (N:ℝ)))*Real.log (baseN N:ℝ)/Real.log N):=by
    filter_upwards [eventually_ge_atTop 1,
      Zk5.eventually (eventually_ge_atTop (2:ℝ)),
      Zkd.eventually (eventually_gt_atTop (0:ℝ))] with N hN hL hS
    have hLpos:0 < Real.log (N:ℝ):=by linarith
    obtain ⟨hWpos,hWlog⟩:=Zty hN hL
    have hlogW:0≤ Real.log (width N:ℝ):=
      Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr hWpos))
    rw [Znh hLpos hS]
    constructor
    · positivity
    · calc
        _≤(100000000/910:ℝ)*(41*(1+Real.log (Real.log (N:ℝ)))) *
            Real.log (baseN N:ℝ)/Real.log N:=by gcongr
        _=_:=by ring
  exact squeeze_zero' (hbounds.mono fun _ h=> h.1) (hbounds.mono fun _ h=> h.2) hmajor
end E38
end
section
open Filter
open scoped Topology
namespace E38
theorem Zf3 (a:ℕ):
    ∀ᶠ N:ℕ in atTop,Zkk N^a≤ baseN N:=by
  filter_upwards [Zf2 (a+1),eventually_ge_atTop 1,
    Zk5.eventually (eventually_ge_atTop (2:ℝ)),
    Zk5.eventually (eventually_ge_atTop ((2:ℝ)^a))] with N hpow hN hL hbig
  have hB:=(Zkl hN hL).2
  have hL0:0≤ Real.log (N:ℝ):=by linarith
  have h:(Zkk N:ℝ)^a≤ baseN N:=by
    calc
      (Zkk N:ℝ)^a≤(2*Real.log N)^a:=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB a
      _=(2:ℝ)^a*Real.log N^a:=mul_pow _ _ _
      _≤ Real.log N*Real.log N^a:=mul_le_mul_of_nonneg_right hbig (pow_nonneg hL0 a)
      _=Real.log N^(a+1):=(pow_succ' _ _).symm
      _≤ baseN N:=hpow
  exact_mod_cast h
theorem Zqx:Tendsto Zqw atTop atTop:=by
  apply tendsto_atTop.mpr
  intro b
  let c:=max b 1
  have hc:0 < c:=lt_of_lt_of_le (by norm_num:(0:ℝ) < 1) (le_max_right _ _)
  have hε:0 < 1/(10000*c):=by positivity
  filter_upwards [Zkb.eventually (gt_mem_nhds hε),
    Zk5.eventually (eventually_gt_atTop (0:ℝ)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ))] with N hratio hL hS
  have hcross:=(div_le_div_iff₀ hL (show 0 < 10000*c by positivity)).mp hratio.le
  apply (le_max_left b 1).trans
  change c≤ Real.log (N:ℝ)/(10000*Real.log (baseN N:ℝ))
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith
theorem Zf7:∀ᶠ N:ℕ in atTop,
    Real.log (N:ℝ)/(200*Real.log (Real.log N))≤ Zqw N^2:=by
  filter_upwards [Zkc.eventually
      (gt_mem_nhds (by norm_num:(1:ℝ) < 2)),
    Zsx.eventually (eventually_gt_atTop (0:ℝ)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zk5.eventually (eventually_gt_atTop (1:ℝ))] with N hratio hf hS hN
  have hL:0 < Real.log (N:ℝ):=by linarith
  have hll:0 < Real.log (Real.log (N:ℝ)):=Real.log_pos hN
  have hSle:Real.log (baseN N:ℝ)≤2*scaleLog N:=(div_le_iff₀ hf).mp hratio.le
  have hSsq:=pow_le_pow_left₀ hS.le hSle 2
  rw [mul_pow,Zsw hL.le hll.le] at hSsq
  unfold Zqw
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity)
    (pow_pos (show 0 < 10000*Real.log (baseN N:ℝ) by positivity) 2)).mpr
  have hmul:=mul_le_mul_of_nonneg_left hSsq hL.le
  nlinarith
theorem Zfc:
    ∀ᶠ N:ℕ in atTop,(width N:ℝ)≤ Zqw N^48:=by
  have hraw:=(isLittleO_log_rpow_rpow_atTop (s:=4) 24 (by norm_num)).tendsto_div_nhds_zero.comp
    Zk5
  have hslow:Tendsto (fun N:ℕ=> Real.log (Real.log (N:ℝ))^24/Real.log N^4)
      atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_ofNat] using hraw
  let C:ℝ:=2^20*200^24
  have hc:=hslow.const_mul C
  simp only [mul_zero] at hc
  filter_upwards [Zf7,
    hc.eventually (gt_mem_nhds (by norm_num:(0:ℝ) < 1)),eventually_ge_atTop 1,
    Zk5.eventually (eventually_ge_atTop (2:ℝ))] with N hU hsmall hN hL2
  have hL:0 < Real.log (N:ℝ):=by linarith
  have hll:0 < Real.log (Real.log (N:ℝ)):=Real.log_pos (by linarith)
  have hnum:C*Real.log (Real.log (N:ℝ))^24≤ Real.log N^4:=by
    have h':(C*Real.log (Real.log (N:ℝ))^24)/Real.log N^4≤1:=by
      simpa only [mul_div_assoc] using hsmall.le
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hL 4)).mp h'
  have hB:=(Zkl hN hL2).2
  have hmain:(2*Real.log (N:ℝ))^20 ≤
      (Real.log (N:ℝ)/(200*Real.log (Real.log N)))^24:=by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos (show 0 < 200*Real.log (Real.log (N:ℝ)) by positivity) 24)).mpr
    calc
      (2*Real.log (N:ℝ))^20*(200*Real.log (Real.log N))^24 =
          Real.log N^20*(C*Real.log (Real.log N)^24):=by dsimp [C]; ring
      _≤ Real.log N^20*Real.log N^4:=mul_le_mul_of_nonneg_left hnum (by positivity)
      _=Real.log N^24:=by rw [← pow_add]
  calc
    (width N:ℝ)≤(2*Real.log (N:ℝ))^20:=by
      rw [width,Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB 20
    _≤(Real.log (N:ℝ)/(200*Real.log (Real.log N)))^24:=hmain
    _≤(Zqw N^2)^24:=pow_le_pow_left₀ (by positivity) hU 24
    _=Zqw N^48:=by rw [← pow_mul]
end E38
end
section
open Filter
open scoped Topology
namespace E38
noncomputable def runLen (N:ℕ):ℕ:=width N/2
theorem Zt5:
    Tendsto (fun N:ℕ=> Real.log (N:ℝ)*Real.log (Real.log N) /
      Real.log (baseN N:ℝ)^2) atTop (𝓝 2000000):=by
  have hinv:=Zkc.inv₀ (by norm_num:(1:ℝ) ≠ 0)
  simp only [inv_div,inv_one] at hinv
  have h:=(hinv.pow 2).const_mul 2000000
  simp only [one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ))] with N hL hS
  rw [div_pow,Zsw (by linarith) (Real.log_pos hL).le]
  field_simp
lemma Zi8 {B H k:ℕ} {t:ℝ} (hB:60≤ B) (hk:0 < k) (ht:0 < t)
    (hH:(B:ℝ)^20≤3*H) (hden:40*(k:ℝ)*t≤20*B):
    (B:ℝ)^18≤(H:ℝ)/(40*k*t):=by
  have hBR:(60:ℝ)≤ B:=by exact_mod_cast hB
  have hpow:60*(B:ℝ)^19≤(B:ℝ)^20:=by
    calc
      _≤(B:ℝ)*(B:ℝ)^19:=mul_le_mul_of_nonneg_right hBR (by positivity)
      _=_:=(pow_succ' _ _).symm
  have hH':20*(B:ℝ)^19≤ H:=by linarith
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  apply (le_div_iff₀ (show 0 < 40*(k:ℝ)*t by positivity)).mpr
  calc
    _≤(B:ℝ)^18*(20*B):=mul_le_mul_of_nonneg_left hden (by positivity)
    _=20*(B:ℝ)^19:=by ring
    _≤ H:=hH'
lemma Zhu {L s:ℝ} {B k:ℕ} (hL:1≤ L) (hs:0 < s)
    (hLB:L≤ B) (hcost:1900000*s^2≤ L*Real.log L)
    (hk:L≤15000*k*s):2200*s≤18*k*Real.log (B:ℝ):=by
  have hLpos:0 < L:=by linarith
  have hlogL:0≤ Real.log L:=Real.log_nonneg hL
  have hlogB:Real.log L≤ Real.log (B:ℝ):=Real.log_le_log hLpos hLB
  have hm:s*(1900000*s)≤ s*(15000*k*Real.log (B:ℝ)):=by
    calc
      _=1900000*s^2:=by ring
      _≤ L*Real.log L:=hcost
      _≤(15000*k*s)*Real.log L:=mul_le_mul_of_nonneg_right hk hlogL
      _≤(15000*k*s)*Real.log (B:ℝ):=mul_le_mul_of_nonneg_left hlogB (by positivity)
      _=_:=by ring
  have hcancel:=(mul_le_mul_iff_right₀ hs).mp hm
  nlinarith
lemma Zi9 {N k:ℕ} (hB:60≤ Zkk N) (hk:0 < k)
    (hL:2≤ Real.log (N:ℝ)) (hN:1≤ N) (hS:0 < Real.log (baseN N:ℝ))
    (hcost:1900000*Real.log (baseN N:ℝ)^2 ≤
      Real.log (N:ℝ)*Real.log (Real.log N))
    (hklo:(2/5:ℝ)*Real.log N/Real.log (Zix N:ℝ)≤ k)
    (hkhi:(k:ℝ)≤ Real.log N/(2*Real.log (2*Zix N:ℕ))):
    (baseN N:ℝ)^2200 ≤
      ((runLen N:ℝ)/(40*k*Real.log (Zix N:ℝ)))^k:=by
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N))
  have ht:0 < Real.log (Zix N:ℝ):=by
    rw [Zix,Nat.cast_pow,Real.log_pow]
    positivity
  have htpos:(0:ℝ) < Zix N:=by
    rw [Zix,Nat.cast_pow]
    exact pow_pos hSpos 6000
  have htlog:Real.log (Zix N:ℝ)≤ Real.log (2*Zix N:ℕ):=
    Real.log_le_log htpos (by push_cast; linarith)
  have htlogpos:0 < Real.log (2*Zix N:ℕ):=ht.trans_le htlog
  have hBpos:0 < Zkk N:=by omega
  have hW2:2≤ width N:=by
    exact (by omega:2≤ Zkk N).trans
      (le_self_pow (by omega) (by decide:20 ≠ 0))
  have hH:0 < runLen N:=Nat.div_pos hW2 (by norm_num)
  have hW3:width N≤3*runLen N:=by
    have hmod:=Nat.mod_lt (width N) (by norm_num:0 < 2)
    have hdiv:=Nat.div_add_mod (width N) 2
    change 2*runLen N+width N % 2=width N at hdiv
    omega
  have hHcast:(Zkk N:ℝ)^20≤3*runLen N:=by exact_mod_cast hW3
  have hkb:=(le_div_iff₀
    (show 0 < 2*Real.log (2*Zix N:ℕ) by positivity)).mp hkhi
  have hden:40*(k:ℝ)*Real.log (Zix N:ℝ)≤20*Zkk N:=by
    have hm:=mul_le_mul_of_nonneg_left htlog (show (0:ℝ)≤ k by positivity)
    have hLB:=(Zkl hN hL).1
    nlinarith
  have hbase:=Zi8 hB hk ht hHcast hden
  have hkL:Real.log (N:ℝ)≤15000*k*Real.log (baseN N:ℝ):=by
    have hm:=(div_le_iff₀ ht).mp hklo
    rw [Zix,Nat.cast_pow,Real.log_pow] at hm
    norm_num only [Nat.cast_ofNat] at hm
    nlinarith
  have hexp:=Zhu (by linarith:1≤ Real.log (N:ℝ)) hS
    (Zkl hN hL).1 hcost hkL
  have hpow:(baseN N:ℝ)^2200≤((Zkk N:ℝ)^18)^k:=by
    apply (Real.log_le_log_iff (pow_pos hSpos 2200)
      (pow_pos (pow_pos (by exact_mod_cast hBpos) 18) k)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith
  exact hpow.trans (pow_le_pow_left₀ (by positivity) hbase k)
theorem Zfj:∀ᶠ N:ℕ in atTop,
    ((Zv6 N (runLen N) (Zix N)).card:ℝ) ≤
      2*N/(baseN N:ℝ)^2200:=by
  obtain ⟨T₀,hbound⟩:=Zgx
  filter_upwards [Zt7.eventually (eventually_ge_atTop (max T₀ 256)),
    Zfa 120020,Zf2 2,
    Zf3 20,
    Zk5.eventually (eventually_ge_atTop (60:ℝ)),eventually_ge_atTop 1,
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zt5.eventually (lt_mem_nhds (by norm_num:(1900000:ℝ) < 2000000))]
      with N hSbig hNpow hLpow hW hL hN hS hcost
  have hS1:=Zoi N
  have hS2:2≤ baseN N:=by have:=(le_max_right T₀ 256).trans hSbig; omega
  have hST:baseN N≤ Zix N:=le_self_pow hS1 (by decide:6000 ≠ 0)
  have hT256:256≤ Zix N:=((le_max_right _ _).trans hSbig).trans hST
  have hTT₀:T₀≤ Zix N:=((le_max_left _ _).trans hSbig).trans hST
  have hTpower:(2*Zix N)^20≤ N:=by
    calc
      _≤(baseN N*baseN N^6000)^20:=by
        apply Nat.pow_le_pow_left
        exact Nat.mul_le_mul_right _ hS2
      _=baseN N^120020:=by rw [← pow_succ',← pow_mul]
      _≤ N:=hNpow
  have hTsize:10*Real.log (N:ℝ)≤ Zix N:=by
    have hSTr:(baseN N:ℝ)≤ Zix N:=by exact_mod_cast hST
    nlinarith
  obtain ⟨k,hk,hkpow,hkT,hklo,hkhi⟩:=Zgd hT256 hTpower hTsize
  have hL2:2≤ Real.log (N:ℝ):=by linarith
  have hB:60≤ Zkk N:=by
    have hLB:=(Zkl hN hL2).1
    exact_mod_cast (show (60:ℝ)≤ Zkk N by linarith)
  have hW2:2≤ width N:=(by omega:2≤ Zkk N).trans
    (le_self_pow (by omega) (by decide:20 ≠ 0))
  have hH:0 < runLen N:=Nat.div_pos hW2 (by norm_num)
  have hHT:runLen N≤ Zix N:=(Nat.div_le_self _ _).trans (hW.trans hST)
  have hcost':=(le_div_iff₀ (pow_pos hS 2)).mp hcost.le
  have hden:=Zi9 hB hk hL2 hN hS hcost' hklo hkhi
  have hsieve:=hbound (Zix N) hTT₀ k (runLen N) hk hH hHT hkT N hkpow
  apply hsieve.trans
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast (by omega:0 < baseN N)
  have hh:=div_le_div_of_nonneg_left (show 0≤(N:ℝ)+N by positivity)
    (pow_pos hSpos 2200) hden
  simpa only [two_mul] using hh
end E38
end
section
open Filter
open scoped Topology
namespace E38
lemma Zt4 (N a:ℕ) (ha:a ≠ 0):baseN N≤ baseN N^a:=
  le_self_pow (Zoi N) ha
theorem Zfb:
    ∀ᶠ N:ℕ in atTop,width N≤ Zlu N:=by
  filter_upwards [Zf3 20] with N hN
  exact hN.trans (Zt4 N 10 (by decide))
theorem Zfd (C:ℝ) (hC:0≤ C):
    ∀ᶠ N:ℕ in atTop,
      (width N:ℝ)*(C*(Real.log (Zlu N:ℝ)^5/Zlu N))≤1:=by
  have hScast:Tendsto (fun N=> (baseN N:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp Zt7
  filter_upwards [Zf3 20,
    Zf2 5,Zfa 1,
    hScast.eventually (eventually_ge_atTop (C*100000)),
    Zk5.eventually (eventually_gt_atTop (0:ℝ))]
      with N hW hLpow hSN hCS hL
  have hS1:(1:ℝ)≤ baseN N:=by exact_mod_cast Zoi N
  have hS:(0:ℝ) < baseN N:=by linarith
  have hW':(width N:ℝ)≤ baseN N:=by exact_mod_cast hW
  have hsL:Real.log (baseN N:ℝ)≤ Real.log (N:ℝ):=by
    apply Real.log_le_log hS
    exact_mod_cast (by simpa only [pow_one] using hSN)
  have hs0:0≤ Real.log (baseN N:ℝ):=Real.log_nonneg hS1
  have hnum:(width N:ℝ)*C*Real.log (Zlu N:ℝ)^5≤ Zlu N:=by
    rw [Zlu,Nat.cast_pow,Real.log_pow]
    push_cast
    calc
      (width N:ℝ)*C*(10*Real.log (baseN N:ℝ))^5 ≤
          (baseN N:ℝ)*C*(10*Real.log N)^5:=by gcongr
      _=(baseN N:ℝ)*(C*100000)*Real.log N^5:=by ring
      _≤(baseN N:ℝ)*baseN N*baseN N:=by gcongr
      _=(baseN N:ℝ)^3:=by ring
      _≤(baseN N:ℝ)^10:=pow_le_pow_right₀ hS1 (by decide)
  have hT:(0:ℝ) < Zlu N:=by
    dsimp [Zlu]
    exact_mod_cast pow_pos (show 0 < baseN N by exact_mod_cast hS) 10
  have hquot:=(div_le_one hT).mpr hnum
  simpa only [mul_div_assoc,mul_assoc] using hquot
lemma Zk4 {N:ℕ} (hN:1≤ N)
    (hL:3*Real.log 4≤ Real.log (N:ℝ)):
    Real.log (N:ℝ)/3≤ Real.log (Nat.sqrt N:ℝ):=by
  have hm:1≤ Nat.sqrt N:=by simpa using Nat.sqrt_le_sqrt hN
  have hmR:(1:ℝ)≤ Nat.sqrt N:=by exact_mod_cast hm
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hn:(N:ℝ) < ((Nat.sqrt N:ℝ)+1)^2:=by
    exact_mod_cast Nat.lt_succ_sqrt' N
  have hbound:(N:ℝ)≤4*(Nat.sqrt N:ℝ)^2:=by nlinarith
  have hlog:=Real.log_le_log hNpos hbound
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (by linarith)),Real.log_pow] at hlog
  norm_num at hlog
  linarith
theorem Zf8:∀ᶠ N:ℕ in atTop,
    2*Real.log (Zvg N:ℝ)+Real.log (width N:ℝ) +
      111*Zqw N*Real.log (Zlu N:ℝ) ≤
        Real.log (Nat.sqrt N:ℝ):=by
  filter_upwards [Zf3 20,
    Zkb.eventually
      (gt_mem_nhds (by norm_num:(0:ℝ) < 1/60010)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zk5.eventually (eventually_ge_atTop (2:ℝ)),
    Zk5.eventually (eventually_ge_atTop (3*Real.log 4)),
    eventually_ge_atTop 1] with N hW hratio hS hL2 hL4 hN
  have hL:0 < Real.log (N:ℝ):=by linarith
  have hsmall:6001*Real.log (baseN N:ℝ)≤ Real.log (N:ℝ)/10:=by
    have h:=(div_le_iff₀ hL).mp hratio.le
    linarith
  have hWpos:=(Zty hN hL2).1
  have hlogW:Real.log (width N:ℝ)≤ Real.log (baseN N:ℝ):=
    Real.log_le_log (by exact_mod_cast hWpos) (by exact_mod_cast hW)
  have hterm:111*Zqw N*Real.log (Zlu N:ℝ) =
      (111/1000:ℝ)*Real.log (N:ℝ):=by
    rw [Zqw,Zlu,Nat.cast_pow,Real.log_pow]
    push_cast
    field_simp
    norm_num
  have hroot:=Zk4 hN hL4
  rw [hterm,Zvg,Nat.cast_pow,Real.log_pow]
  push_cast
  linarith
theorem Zf9 (T₀ d₀ P₀:ℕ):
    ∀ᶠ N:ℕ in atTop,
      T₀≤ Zlu N∧1 < Zs5 N∧2≤ Zbz N ∧
      2^d₀ < Zbz N∧2*Zlu N^90≤ Zbz N ∧
      max P₀ (128*Zp7 10*Zs5 N)≤ Zbz N:=by
  filter_upwards [Zt7.eventually
    (eventually_ge_atTop (max (max (max T₀ P₀) (2^d₀+1))
      (max 2 (128*Zp7 10))))] with N hS
  have hT:T₀≤ baseN N:=(le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hS))
  have hP:P₀≤ baseN N:=(le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hS))
  have hd:2^d₀ < baseN N:=lt_of_lt_of_le (Nat.lt_succ_self _)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hS))
  have hS2:2≤ baseN N:=(le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hC:128*Zp7 10≤ baseN N:=
    (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  have hS1:=Zoi N
  refine ⟨hT.trans (Zt4 N 10 (by decide)),
    (by exact lt_of_lt_of_le (by omega:1 < baseN N) (Zt4 N 910 (by decide))),
    hS2.trans (Zt4 N 920 (by decide)),
    hd.trans_le (Zt4 N 920 (by decide)),?_,?_⟩
  · change 2*(baseN N^10)^90≤ baseN N^920
    rw [← pow_mul]
    calc
      2*baseN N^(10*90)≤ baseN N^20*baseN N^900:=by
        gcongr
        exact hS2.trans (Zt4 N 20 (by decide))
      _=baseN N^920:=by rw [← pow_add]
  · apply max_le
    · exact hP.trans (Zt4 N 920 (by decide))
    · change 128*Zp7 10*baseN N^910≤ baseN N^920
      calc
        _≤ baseN N^10*baseN N^910:=by
          gcongr
          exact hC.trans (Zt4 N 10 (by decide))
        _=_:=by rw [← pow_add]
end E38
end
section
open Filter
open scoped Topology
namespace E38
theorem Zg0:
    ∃ K:ℝ,0 < K∧∃ E:ℕ,∀ᶠ N:ℕ in atTop,
      ((Ztv N (width N)).card:ℝ) ≤
        E+Nat.sqrt N+2*width N +
        (2*width N+1:ℝ) *
          (Zia N (Zbz N) (Zlu N^110)).card +
        (8*width N+4:ℝ)*N/(Zvg N+1) +
        K*nearErr N*(anchors N).card:=by
  obtain ⟨C,K,U₀,hC,hK,hU₀,E,T₀,d₀,P₀,hbound⟩:=
    Zgc
  refine ⟨K,hK,E,?_⟩
  filter_upwards [Zf9 T₀ d₀ P₀,
    Zfb,Zfd C hC.le,
    Zfc,Zf8,
    Zqx.eventually (eventually_ge_atTop U₀),
    eventually_ge_atTop 1,
    Zk5.eventually (eventually_ge_atTop (2:ℝ))]
      with N hth hWT hmix hWU hbudget hU hN hL
  obtain ⟨hT,hR,hQ,hdQ,hTQ,hPQ⟩:=hth
  have hW:=(Zty hN hL).1
  have hD:0 < Zvg N:=pow_pos
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N)) 3000
  have hM:1≤ Nat.sqrt N:=by simpa using Nat.sqrt_le_sqrt hN
  have h:=hbound (Zlu N) hT N (Zs5 N) (Zbz N)
    hN hR hQ hdQ hTQ hPQ (width N) hW hWT hmix (Zvg N) (Nat.sqrt N)
    hD hM (Zqw N) (Real.log (Nat.sqrt N:ℝ)) hU hWU hbudget le_rfl
  convert h using 1
  unfold nearErr
  ring
end E38
end
section
open Filter
open scoped Topology
namespace E38
lemma Znc {α:Type*} {l:Filter α} {f:α→ℝ}
    (hf:Tendsto f l atTop) {c:ℝ} (hc:0 < c):
    Tendsto (fun x=> (⌊c*f x⌋₊:ℝ)/f x) l (𝓝 c):=by
  have h:=((tendsto_nat_floor_div_atTop (R:=ℝ)).comp (hf.const_mul_atTop hc)).mul_const c
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  simp only [Function.comp_apply]
  field_simp
lemma Zkg {α:Type*} {l:Filter α} {f g:α→ℝ}
    {c:ℝ} (hc:0 < c) (h:Tendsto (fun x=> f x/g x) l (𝓝 c))
    (hg:Tendsto g l atTop):
    Tendsto (fun x=> Real.log (f x)-Real.log (g x)) l (𝓝 (Real.log c)):=by
  have hl:=(Real.continuousAt_log hc.ne').tendsto.comp h
  apply hl.congr'
  filter_upwards [h.eventually (lt_mem_nhds hc),hg.eventually (eventually_gt_atTop (0:ℝ))]
    with x hx hgx
  have hfx:0 < f x:=by
    have:=(lt_div_iff₀ hgx).mp hx
    simpa using this
  simp only [Function.comp_apply]
  exact Real.log_div hfx.ne' hgx.ne'
lemma Zk7 {α:Type*} {l:Filter α} {f g:α→ℝ}
    {c:ℝ} (hc:0 < c) (h:Tendsto (fun x=> f x/g x) l (𝓝 c))
    (hg:Tendsto g l atTop):
    Tendsto (fun x=> Real.log (f x)/Real.log (g x)) l (𝓝 1):=by
  have hlogg:=Real.tendsto_log_atTop.comp hg
  have hh:=((Zkg hc h hg).div_atTop hlogg).add_const 1
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop (1:ℝ))] with x hx
  have hp:=Real.log_pos hx
  simp only [Function.comp_apply]
  field_simp
  ring
lemma Zxt {α:Type*} {l:Filter α} {f g:α→ℝ}
    {c:ℝ} (hc:0 < c) (h:Tendsto (fun x=> f x/g x) l (𝓝 c))
    (hg:Tendsto g l atTop):Tendsto f l atTop:=by
  have hh:=h.pos_mul_atTop hc hg
  apply hh.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  exact div_mul_cancel₀ _ hx.ne'
end E38
end
section
open Filter
open scoped Topology
namespace E38
noncomputable def Zla (N:ℕ):ℕ:=
  ⌊(1/Real.log 2)*Real.log (N:ℝ)⌋₊
noncomputable def Zkw (N:ℕ):ℕ:=
  ⌊(1000/Real.log 2)*Real.log (baseN N:ℝ)⌋₊
noncomputable def Zl3 (N:ℕ):ℕ:=
  Zla N-2*(Zkw N+1)
noncomputable def Zl7 (N:ℕ):ℝ:=
  (Zl3 N:ℝ)/Zkw N
lemma Zkj:0 < Real.log 2:=Real.log_pos (by norm_num)
theorem Zlc:
    Tendsto (fun N:ℕ=> (Zla N:ℝ)/Real.log N)
      atTop (𝓝 (1/Real.log 2)):=
  Znc Zk5 (by positivity)
theorem Zkz:
    Tendsto (fun N:ℕ=> (Zkw N:ℝ)/Real.log (baseN N:ℝ))
      atTop (𝓝 (1000/Real.log 2)):=
  Znc Zkd (by positivity)
theorem Zkx:
    Tendsto (fun N:ℕ=> (Zkw N:ℝ)/Real.log N) atTop (𝓝 0):=by
  have h:=Zkz.mul Zkb
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (0:ℝ))]
    with N hN
  field_simp
theorem Zkv:
    Tendsto (fun N:ℕ=> (2*(Zkw N+1):ℝ)/Real.log N)
      atTop (𝓝 0):=by
  have hc:Tendsto (fun N:ℕ=> (1:ℝ)/Real.log N) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Zk5
  have h:=(Zkx.add hc).const_mul 2
  norm_num only [add_zero,mul_zero] at h
  convert h using 1
  funext N
  ring
theorem Zf4:∀ᶠ N:ℕ in atTop,
    2*(Zkw N+1)≤ Zla N:=by
  have h:=Zlc.sub Zkv
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds (by positivity:(0:ℝ) < 1/Real.log 2)),
    Zk5.eventually (eventually_gt_atTop (0:ℝ))] with N hratio hL
  have hlt:=(div_lt_div_iff_of_pos_right hL).mp (sub_pos.mp hratio)
  have hnat:2*(Zkw N+1) < Zla N:=by exact_mod_cast hlt
  exact hnat.le
theorem Zl5:
    Tendsto (fun N:ℕ=> (Zl3 N:ℝ)/Real.log N)
      atTop (𝓝 (1/Real.log 2)):=by
  have h:=Zlc.sub Zkv
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [Zf4] with N hN
  rw [Zl3,Nat.cast_sub hN]
  push_cast
  ring
theorem Zl0:Tendsto Zkw atTop atTop:=by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  exact Zxt (by positivity) Zkz
    Zkd
theorem Zl6:Tendsto Zl3 atTop atTop:=by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  exact Zxt (by positivity) Zl5 Zk5
theorem Zjy:
    Tendsto (fun N:ℕ=> Real.log (Zl3 N:ℝ)/Real.log (Real.log N))
      atTop (𝓝 1):=
  Zk7 (by positivity) Zl5 Zk5
theorem Zjx:
    Tendsto (fun N:ℕ=> Real.log (Zkw N:ℝ)/Real.log (Real.log N))
      atTop (𝓝 (1/2)):=by
  have h₁:=Zk7 (by positivity:(0:ℝ) < 1000/Real.log 2)
    Zkz Zkd
  have h:=h₁.mul Zkp
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (1:ℝ))]
    with N hN
  have hp:=Real.log_pos hN
  field_simp
theorem Zk0:
    Tendsto (fun N:ℕ=> Real.log (Zl7 N)/Real.log (Real.log N))
      atTop (𝓝 (1/2)):=by
  have h:=Zjy.sub Zjx
  have h':Tendsto (fun N:ℕ =>
      Real.log (Zl3 N:ℝ)/Real.log (Real.log N) -
        Real.log (Zkw N:ℝ)/Real.log (Real.log N)) atTop (𝓝 (1/2)):=by
    convert h using 1
    norm_num
  apply h'.congr'
  filter_upwards [Zl6.eventually (eventually_ge_atTop 1),
    Zl0.eventually (eventually_ge_atTop 1)] with N hX hY
  have hX0:(Zl3 N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zl3 N ≠ 0)
  have hY0:(Zkw N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zkw N ≠ 0)
  rw [Zl7,Real.log_div hX0 hY0]
  ring
theorem Zl9:Tendsto Zl7 atTop atTop:=by
  have hlog:=Zxt (by norm_num:(0:ℝ) < 1/2)
    Zk0 Zko
  have h:=Real.tendsto_exp_atTop.comp hlog
  apply h.congr'
  filter_upwards [Zl6.eventually (eventually_ge_atTop 1),
    Zl0.eventually (eventually_ge_atTop 1)] with N hX hY
  have hXpos:(0:ℝ) < Zl3 N:=by
    exact_mod_cast (by omega:0 < Zl3 N)
  have hYpos:(0:ℝ) < Zkw N:=by
    exact_mod_cast (by omega:0 < Zkw N)
  exact Real.exp_log (div_pos hXpos hYpos)
theorem Zjz:
    Tendsto (fun N:ℕ=> Real.log (Zl7 N)/Real.log (Real.log (baseN N:ℝ)))
      atTop (𝓝 1):=by
  have h:=Zk0.div Zkp
    (by norm_num:(1/2:ℝ) ≠ 0)
  rw [div_self (by norm_num:(1/2:ℝ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ))] with N hN
  have hp:=Real.log_pos hN
  simp only [Pi.div_apply]
  field_simp
end E38
end
section
open Filter
open scoped Topology
namespace E38
theorem Zl8:
    Tendsto (fun N:ℕ=> Zl7 N*Real.log (Zl7 N) /
      Real.log (baseN N:ℝ)) atTop (𝓝 1000):=by
  have hY:=Zkz.inv₀ (by positivity:(1000/Real.log 2:ℝ) ≠ 0)
  simp only [inv_div] at hY
  have h:=((Zl5.mul hY).mul Zt6).mul
    Zjz
  have hc:(1/Real.log 2)*(Real.log 2/1000)*1000000*1=(1000:ℝ):=by
    field_simp
    norm_num
  rw [hc] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (0:ℝ)),
    Zkd.eventually (eventually_gt_atTop (1:ℝ)),
    Zl0.eventually (eventually_ge_atTop 1)] with N hL hS1 hY1
  have hS:0 < Real.log (baseN N:ℝ):=by linarith
  have hls:=Real.log_pos hS1
  have hY0:(Zkw N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zkw N ≠ 0)
  simp only [Zl7]
  field_simp
theorem Zk3:
    Tendsto (fun N:ℕ=> Real.log (N:ℝ)/Real.log (baseN N:ℝ)^2)
      atTop (𝓝 0):=by
  have h:=Zt6.div_atTop
    (Real.tendsto_log_atTop.comp Zkd)
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (1:ℝ))]
    with N hS
  have hp:=Real.log_pos hS
  simp only [Function.comp_apply]
  field_simp
theorem Zl4:
    Tendsto (fun N:ℕ=> (Zl3 N:ℝ)/(Zkw N:ℝ)^2)
      atTop (𝓝 0):=by
  have hY:=Zkz.inv₀ (by positivity:(1000/Real.log 2:ℝ) ≠ 0)
  simp only [inv_div] at hY
  have h:=(Zl5.mul (hY.pow 2)).mul Zk3
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (0:ℝ)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zl0.eventually (eventually_ge_atTop 1)] with N hL hS hY1
  have hY0:(Zkw N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zkw N ≠ 0)
  field_simp
theorem Zkf (c:ℝ) (hc:0 < c):
    Tendsto (fun N:ℕ=> Real.log (c*Zkw N)/Real.log (Real.log N))
      atTop (𝓝 (1/2)):=by
  have hconst:Tendsto (fun N:ℕ=> Real.log c/Real.log (Real.log N)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Zko
  have h:=hconst.add Zjx
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [Zl0.eventually (eventually_ge_atTop 1)] with N hY
  have hY0:(Zkw N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zkw N ≠ 0)
  rw [Real.log_mul hc.ne' hY0]
  ring
theorem Zke (c:ℝ) (hc:0 < c):
    Tendsto (fun N:ℕ=> Real.log (c*Zkw N)/Real.log (baseN N:ℝ))
      atTop (𝓝 0):=by
  have h:=(Zkf c hc).mul Zkm
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ))] with N hL
  have hp:=Real.log_pos hL
  field_simp
theorem Zky:
    Tendsto (fun N:ℕ=> Real.log (20*Zkw N:ℝ) /
      Real.log (Zl7 N)) atTop (𝓝 1):=by
  have h:=(Zkf 20 (by norm_num)).div
    Zk0
    (by norm_num:(1/2:ℝ) ≠ 0)
  rw [div_self (by norm_num:(1/2:ℝ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (1:ℝ))] with N hL
  have hp:=Real.log_pos hL
  simp only [Pi.div_apply]
  field_simp
theorem Zld:
    Tendsto (fun N:ℕ=> (Real.log (N:ℝ)-Zla N*Real.log 2) /
      Real.log (baseN N:ℝ)) atTop (𝓝 0):=by
  have hmajor:Tendsto (fun N:ℕ=> Real.log 2/Real.log (baseN N:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Zkd
  have hbounds:∀ᶠ N:ℕ in atTop,
      0≤(Real.log (N:ℝ)-Zla N*Real.log 2)/Real.log (baseN N:ℝ) ∧
      (Real.log (N:ℝ)-Zla N*Real.log 2)/Real.log (baseN N:ℝ) ≤
        Real.log 2/Real.log (baseN N:ℝ):=by
    filter_upwards [Zk5.eventually (eventually_ge_atTop (0:ℝ)),
      Zkd.eventually (eventually_gt_atTop (0:ℝ))] with N hL hS
    have hlo:=Nat.floor_le (show 0≤(1/Real.log 2)*Real.log (N:ℝ) by positivity)
    have hhi:=Nat.lt_floor_add_one ((1/Real.log 2)*Real.log (N:ℝ))
    change (Zla N:ℝ)≤(1/Real.log 2)*Real.log (N:ℝ) at hlo
    change (1/Real.log 2)*Real.log (N:ℝ) < (Zla N:ℝ)+1 at hhi
    have hlo':=mul_le_mul_of_nonneg_right hlo Zkj.le
    have hhi':=mul_lt_mul_of_pos_right hhi Zkj
    have hid:(1/Real.log 2)*Real.log (N:ℝ)*Real.log 2=Real.log (N:ℝ):=by field_simp
    rw [hid] at hlo' hhi'
    constructor
    · exact div_nonneg (by linarith) hS.le
    · exact div_le_div_of_nonneg_right (by linarith) hS.le
  exact squeeze_zero' (hbounds.mono fun _ h=> h.1) (hbounds.mono fun _ h=> h.2) hmajor
theorem Zku:
    Tendsto (fun N:ℕ=> (Real.log (N:ℝ) -
      (Zl3 N+Zkw N:ℕ)*Real.log 2) /
        Real.log (baseN N:ℝ)) atTop (𝓝 1000):=by
  have hc:Tendsto (fun N:ℕ=> (2*Real.log 2)/Real.log (baseN N:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Zkd
  have h:=(Zld.add
    (Zkz.mul_const (Real.log 2))).add hc
  have heq:0+(1000/Real.log 2)*Real.log 2+0=(1000:ℝ):=by
    field_simp
    norm_num
  rw [heq] at h
  apply h.congr'
  filter_upwards [Zf4] with N hN
  rw [Zl3,Nat.cast_add,Nat.cast_sub hN]
  push_cast
  ring
noncomputable def Zl1 (ε:ℝ) (N:ℕ):ℝ:=
  (Real.log (N:ℝ)-(Zl3 N+Zkw N:ℕ)*Real.log 2 +
    (1+3*ε)*Zl7 N*Real.log (Zl7 N) +
      Real.log (10*Zkw N:ℝ))/Real.log (baseN N:ℝ)
theorem Zl2 (ε:ℝ):
    Tendsto (Zl1 ε) atTop (𝓝 (2000+3000*ε)):=by
  have h:=(Zku.add
    (Zl8.const_mul (1+3*ε))).add
    (Zke 10 (by norm_num))
  convert h using 1
  · funext N
    dsimp [Zl1]
    ring
  · ring_nf
end E38
end
section
open Filter
open scoped Topology
namespace E38
noncomputable def Zsy (k c N:ℕ):ℝ:=
  (Real.log (N:ℝ)-c*Real.log (baseN N:ℝ)) /
    (k*Real.log (baseN N:ℝ))
theorem Zt0 {k:ℕ} (hk:0 < k) (c:ℕ):
    Tendsto (fun N=> Zsy k c N/Zl7 N)
      atTop (𝓝 (1000/k)):=by
  have hX:=Zl5.inv₀ (by positivity:(1/Real.log 2:ℝ) ≠ 0)
  simp only [inv_div,div_one] at hX
  have hsmall:=(Zkb.const_mul (c:ℝ)).const_sub 1
  simp only [mul_zero,sub_zero] at hsmall
  have h:=((Zkz.mul hX).mul hsmall).div_const (k:ℝ)
  have hc:(1000/Real.log 2*Real.log 2*1)/(k:ℝ)=1000/k:=by
    rw [div_mul_cancel₀ _ Zkj.ne',mul_one]
  rw [hc] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (0:ℝ)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zl0.eventually (eventually_ge_atTop 1),
    Zl6.eventually (eventually_ge_atTop 1)] with N hL hS hY hX
  have hkR:(k:ℝ) ≠ 0:=by exact_mod_cast hk.ne'
  have hYR:(Zkw N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zkw N ≠ 0)
  have hXR:(Zl3 N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zl3 N ≠ 0)
  dsimp [Zsy,Zl7]
  field_simp
theorem Zt1 {k:ℕ} (hk:0 < k) (c:ℕ):
    Tendsto (Zsy k c) atTop atTop:=
  Zxt (by positivity) (Zt0 hk c)
    Zl9
theorem Zka {k:ℕ} (hk:0 < k) (c:ℕ):
    Tendsto (fun N=> Real.log (Zsy k c N)/Real.log (Real.log (baseN N:ℝ)))
      atTop (𝓝 1):=by
  have h₁:=Zk7 (by positivity:(0:ℝ) < 1000/k)
    (Zt0 hk c) Zl9
  have h:=h₁.mul Zjz
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [Zl9.eventually (eventually_gt_atTop (1:ℝ))]
    with N hN
  have hp:=Real.log_pos hN
  field_simp
theorem Zsz {k:ℕ} (hk:0 < k) (c:ℕ):
    Tendsto (fun N=> Zsy k c N*Real.log (Zsy k c N) /
      Real.log (baseN N:ℝ)) atTop (𝓝 (1000000/k)):=by
  have hsmall:=(Zkb.const_mul (c:ℝ)).const_sub 1
  simp only [mul_zero,sub_zero] at hsmall
  have h:=((hsmall.mul Zt6).mul
    (Zka hk c)).div_const (k:ℝ)
  simp only [one_mul,mul_one] at h
  apply h.congr'
  filter_upwards [Zk5.eventually (eventually_gt_atTop (0:ℝ)),
    Zkd.eventually (eventually_gt_atTop (1:ℝ))] with N hL hS1
  have hS:0 < Real.log (baseN N:ℝ):=by linarith
  have hls:=Real.log_pos hS1
  have hkR:(k:ℝ) ≠ 0:=by exact_mod_cast hk.ne'
  dsimp [Zsy]
  field_simp
theorem Zk9 {k:ℕ} (hk:0 < k) (c:ℕ):
    Tendsto (fun N=> Real.log (Zsy k c N)/Real.log (baseN N:ℝ))
      atTop (𝓝 0):=by
  have hslow:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Zkd
  have h:=(Zka hk c).mul hslow
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (1:ℝ))] with N hN
  have hp:=Real.log_pos hN
  simp only [Function.comp_apply,id_eq]
  field_simp
theorem Zkq {k:ℕ} (hk:0 < k) (c:ℕ):
    Tendsto (fun N=> Real.log (Real.log (baseN N^k:ℕ)) /
      Real.log (Zsy k c N)) atTop (𝓝 1):=by
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hloglog:=Real.tendsto_log_atTop.comp Zkd
  have hconst:Tendsto (fun N=> Real.log (k:ℝ)/Real.log (Real.log (baseN N:ℝ)))
      atTop (𝓝 0):=tendsto_const_nhds.div_atTop hloglog
  have hnum:=hconst.add_const 1
  rw [zero_add] at hnum
  have h:=hnum.div (Zka hk c) (by norm_num:(1:ℝ) ≠ 0)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [Zkd.eventually (eventually_gt_atTop (1:ℝ))] with N hS1
  have hS:0 < Real.log (baseN N:ℝ):=by linarith
  have hls:=Real.log_pos hS1
  simp only [Pi.div_apply,Nat.cast_pow,Real.log_pow,Real.log_mul hkR.ne' hS.ne']
  field_simp
end E38
end
section
namespace E38
lemma Zqi {y:ℕ} {δ:ℝ} (hδ:0≤δ):
    (∑ p∈(y+1).primesBelow,(p:ℝ)^(δ-1)) ≤
      (y:ℝ)^δ*sumInvP y:=by
  unfold sumInvP
  change _≤(y:ℝ)^δ*∑ p∈(y+1).primesBelow,(1:ℝ)/p
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpp:=Nat.prime_of_mem_primesBelow hp
  have hpy:p≤ y:=Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1
  have hpR:(0:ℝ) < p:=by exact_mod_cast hpp.pos
  rw [Real.rpow_sub_one hpR.ne']
  simpa only [mul_one_div] using
    (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg p) (by exact_mod_cast hpy) hδ) hpR.le)
lemma Zv2 {y:ℕ} {δ:ℝ}
    (hδ0:0≤δ) (hδhalf:δ≤1/2):
    Erdos469.Zv1 δ y ≤
      Real.exp (Erdos469.Zry*(y:ℝ)^δ*sumInvP y):=by
  calc
    Erdos469.Zv1 δ y ≤
        ∏ p∈(y+1).primesBelow,
          Real.exp (Erdos469.Zry*(p:ℝ)^(δ-1)):=by
      apply Finset.prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr
          ((Erdos469.Zqg hδhalf
            (Nat.prime_of_mem_primesBelow hp)).trans
              (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le))
      · intro p hp
        exact Erdos469.Zio
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (Erdos469.Zqg hδhalf (Nat.prime_of_mem_primesBelow hp))
    _=Real.exp (Erdos469.Zry *
        ∑ p∈(y+1).primesBelow,(p:ℝ)^(δ-1)):=by
      rw [Finset.mul_sum,Real.exp_sum]
    _≤_:=Real.exp_le_exp.mpr (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (Zqi hδ0) Erdos469.Zrz.le)
theorem Zuz {x y:ℕ} {δ:ℝ}
    (hx:0 < x) (hδ0:0 < δ) (hδhalf:δ≤1/2):
    (smoothCt x y:ℝ)≤(x:ℝ) *
      Real.exp (-δ*Real.log x+Erdos469.Zry*(y:ℝ)^δ *
        sumInvP y):=by
  have hbase:=Erdos469.Zbg (x:=x) (y:=y)
    hx hδ0 (hδhalf.trans_lt (by norm_num))
  have hbound:=hbase.trans (mul_le_mul_of_nonneg_left
    (Zv2 hδ0.le hδhalf)
    (Real.rpow_nonneg (Nat.cast_nonneg x) _))
  have hxR:(0:ℝ) < x:=by exact_mod_cast hx
  have hpow:(x:ℝ)^(1-δ)=(x:ℝ)*Real.exp (-δ*Real.log x):=by
    rw [Real.rpow_def_of_pos hxR,show Real.log (x:ℝ)*(1-δ) =
      Real.log (x:ℝ)+-δ*Real.log x by ring,Real.exp_add,Real.exp_log hxR]
  simpa only [smoothCt,hpow,Real.exp_add,mul_assoc] using hbound
lemma Zuy {x y:ℕ} {u ε A:ℝ}
    (hx:0 < x) (hy:2≤ y) (hu:1 < u) (hε:0 < ε) (hε1:ε < 1)
    (hparam:Real.log (x:ℝ)=u*Real.log y)
    (hlogu:Real.log u≤ Real.log (y:ℝ)/2)
    (hprime:sumInvP y≤ A*Real.log u)
    (hdecay:Erdos469.Zry*A≤ε*u^ε):
    (smoothCt x y:ℝ)≤(x:ℝ)*Real.exp (-(1-2*ε)*u*Real.log u):=by
  have hyR:(0:ℝ) < y:=by exact_mod_cast (by omega:0 < y)
  have hlogy:0 < Real.log (y:ℝ):=Real.log_pos (by exact_mod_cast (by omega:1 < y))
  have hu0:0 < u:=lt_trans zero_lt_one hu
  have hlu:0 < Real.log u:=Real.log_pos hu
  let δ:=(1-ε)*Real.log u/Real.log y
  have hδ:0 < δ:=div_pos (mul_pos (sub_pos.mpr hε1) hlu) hlogy
  have hδhalf:δ≤1/2:=by
    apply (div_le_iff₀ hlogy).mpr
    nlinarith [mul_nonneg hε.le hlu.le]
  have hypow:(y:ℝ)^δ=u^(1-ε):=by
    rw [Real.rpow_def_of_pos hyR,Real.rpow_def_of_pos hu0]
    congr 1
    dsimp [δ]
    field_simp
  have hmain:-δ*Real.log (x:ℝ)=-(1-ε)*u*Real.log u:=by
    rw [hparam]
    dsimp [δ]
    field_simp
  have hpow:u^ε*u^(1-ε)=u:=by
    rw [← Real.rpow_add hu0]
    norm_num
  have hsmall:Erdos469.Zry*A*u^(1-ε)≤ε*u:=by
    have hmul:=mul_le_mul_of_nonneg_right hdecay (Real.rpow_nonneg hu0.le (1-ε))
    simpa only [mul_assoc,hpow] using hmul
  have herror:Erdos469.Zry*u^(1-ε)*sumInvP y ≤
      ε*u*Real.log u:=by
    calc
      _≤ Erdos469.Zry*u^(1-ε)*(A*Real.log u):=
        mul_le_mul_of_nonneg_left hprime (mul_nonneg Erdos469.Zrz.le
          (Real.rpow_nonneg hu0.le _))
      _=(Erdos469.Zry*A*u^(1-ε))*Real.log u:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hsmall hlu.le
  apply (Zuz hx hδ hδhalf).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg x)
  apply Real.exp_le_exp.mpr
  rw [hypow,hmain]
  nlinarith
theorem Zux
    {ε A:ℝ} (hε:0 < ε) (hε1:ε < 1) (_hA:0≤ A):
    ∃ u₀:ℝ,1 < u₀∧∀ x y:ℕ,0 < x→2≤ y →
      ∀ u:ℝ,u₀≤ u→ Real.log (x:ℝ)=u*Real.log y →
      Real.log (Real.log y)≤ A*Real.log u→ Real.log u≤ Real.log (y:ℝ)/2 →
      (smoothCt x y:ℝ)≤(x:ℝ)*Real.exp (-(1-2*ε)*u*Real.log u):=by
  obtain ⟨C,hC,hM⟩:=sumInvP_bound
  have hpower:=(Filter.tendsto_atTop.mp (tendsto_rpow_atTop hε))
    (Erdos469.Zry*(A+C)/ε)
  obtain ⟨u₁,hu₁⟩:=Filter.eventually_atTop.mp hpower
  refine ⟨max u₁ (Real.exp 1),?_,?_⟩
  · exact (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le (le_max_right _ _)
  · intro x y hx hy u hu hparam hloglog hlogu
    have huexp:Real.exp 1≤ u:=(le_max_right _ _).trans hu
    have hu0:0 < u:=(Real.exp_pos 1).trans_le huexp
    have hu1:1 < u:=(Real.one_lt_exp_iff.mpr (by norm_num)).trans_le huexp
    have hlu:1≤ Real.log u:=by
      have h:=Real.log_le_log (Real.exp_pos 1) huexp
      simpa only [Real.log_exp] using h
    apply Zuy hx hy hu1 hε hε1 hparam hlogu
      (A:=A+C)
    · have hsum:=(abs_le.mp (hM y hy)).2
      have hCm:=mul_le_mul_of_nonneg_left hlu hC
      nlinarith
    · have hpow:=hu₁ u ((le_max_left _ _).trans hu)
      have hmul:=(div_le_iff₀ hε).mp hpow
      simpa only [mul_comm] using hmul
end E38
end
section
open Filter
open scoped Topology
namespace E38
theorem Zfi {k r:ℕ} (hk:0 < k)
    (hkr:k*r < 1000000) (c:ℕ):
    ∀ᶠ N:ℕ in atTop,∀ x:ℕ,x≤ N→ N≤ x*baseN N^c →
      (smoothCt x (baseN N^k):ℝ)≤(x:ℝ)/(baseN N:ℝ)^r:=by
  let ε:ℝ:=1/10000000
  have hε:0 < ε:=by norm_num [ε]
  have hε1:ε < 1:=by norm_num [ε]
  have hcoef:0≤1-2*ε:=by norm_num [ε]
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  obtain ⟨u₀,hu₀,hbound⟩:=Zux hε hε1 (by norm_num:(0:ℝ)≤2)
  have hgap:(r:ℝ) < (1-2*ε)*(1000000/k):=by
    have hkr':(r:ℝ)*k≤999999:=by
      exact_mod_cast (show r*k≤999999 by rw [Nat.mul_comm]; omega)
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hkR).mpr
    norm_num [ε]
    linarith
  have hcost:=(Zsz hk c).const_mul (1-2*ε)
  filter_upwards [hcost.eventually (lt_mem_nhds hgap),
    (Zt1 hk c).eventually (eventually_ge_atTop u₀),
    (Zkq hk c).eventually
      (gt_mem_nhds (by norm_num:(1:ℝ) < 2)),
    (Zk9 hk 0).eventually
      (gt_mem_nhds (by positivity:(0:ℝ) < (k:ℝ)/2)),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    Zt7.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
      with N hcost hmin hloglog hlogmax hS hS2 hN
  intro x hxN hNx
  have hx:0 < x:=by
    by_contra h
    have hx0:x=0:=by omega
    rw [hx0,zero_mul] at hNx
    omega
  have hxR:(0:ℝ) < x:=by exact_mod_cast hx
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast (by omega:0 < baseN N)
  have hy:2≤ baseN N^k:=hS2.trans (le_self_pow (by omega) hk.ne')
  have hks:0 < (k:ℝ)*Real.log (baseN N:ℝ):=mul_pos hkR hS
  have hlogy:Real.log (baseN N^k:ℕ)=(k:ℝ)*Real.log (baseN N:ℝ):=by
    rw [Nat.cast_pow,Real.log_pow]
  have hloglower:=Real.log_le_log hNpos
    (show (N:ℝ)≤(x:ℝ)*(baseN N:ℝ)^c by exact_mod_cast hNx)
  rw [Real.log_mul hxR.ne' (pow_ne_zero c hSpos.ne'),Real.log_pow] at hloglower
  have hlogupper:Real.log (x:ℝ)≤ Real.log (N:ℝ):=
    Real.log_le_log hxR (by exact_mod_cast hxN)
  let u:=Real.log (x:ℝ)/((k:ℝ)*Real.log (baseN N:ℝ))
  have hminu:Zsy k c N≤ u:=
    div_le_div_of_nonneg_right (by linarith) hks.le
  have humax:u≤ Zsy k 0 N:=by
    simpa only [Zsy,Nat.cast_zero,zero_mul,sub_zero] using
      div_le_div_of_nonneg_right hlogupper hks.le
  have hmin1:1 < Zsy k c N:=hu₀.trans_le hmin
  have hu1:1 < u:=hmin1.trans_le hminu
  have hlogmin:0 < Real.log (Zsy k c N):=Real.log_pos hmin1
  have hlogu:Real.log (Zsy k c N)≤ Real.log u:=
    Real.log_le_log (by linarith) hminu
  have hparam:Real.log (x:ℝ)=u*Real.log (baseN N^k:ℕ):=by
    rw [hlogy]
    exact (div_mul_cancel₀ _ hks.ne').symm
  have hloglogu:Real.log (Real.log (baseN N^k:ℕ))≤2*Real.log u:=by
    have h:=(div_le_iff₀ hlogmin).mp hloglog.le
    linarith
  have hloguupper:Real.log u≤ Real.log (baseN N^k:ℕ)/2:=by
    have hmax:=(div_le_iff₀ hS).mp hlogmax.le
    have hh:=Real.log_le_log (by linarith:0 < u) humax
    rw [hlogy]
    linarith
  have hcount:=hbound x (baseN N^k) hx hy u (hmin.trans hminu) hparam hloglogu hloguupper
  have hmain:(r:ℝ)*Real.log (baseN N:ℝ) ≤
      (1-2*ε)*u*Real.log u:=by
    have hcost':(r:ℝ)≤((1-2*ε)*Zsy k c N *
        Real.log (Zsy k c N))/Real.log (baseN N:ℝ):=by
      simpa only [mul_div_assoc,mul_assoc] using hcost.le
    have hcost'':=(le_div_iff₀ hS).mp hcost'
    have hprod:=mul_le_mul hminu hlogu hlogmin.le (by linarith:0≤ u)
    have hm:=mul_le_mul_of_nonneg_left hprod hcoef
    nlinarith
  apply hcount.trans
  calc
    (x:ℝ)*Real.exp (-(1-2*ε)*u*Real.log u) ≤
        (x:ℝ)*Real.exp (-(r:ℝ)*Real.log (baseN N:ℝ)):=by
      apply mul_le_mul_of_nonneg_left _ hxR.le
      apply Real.exp_le_exp.mpr
      linarith
    _=(x:ℝ)/(baseN N:ℝ)^r:=by
      rw [show -(r:ℝ)*Real.log (baseN N:ℝ)=-Real.log ((baseN N:ℝ)^r) by
        rw [Real.log_pow]; ring,Real.exp_neg,Real.exp_log (pow_pos hSpos r)]
      rfl
end E38
end
section
open Filter
open scoped Topology
namespace E38
lemma Zji {N S d c:ℕ} (hS:2≤ S) (hd:0 < d)
    (hdS:d≤ S^c) (hSN:S^c≤ N):N≤ N/d*S^(c+1):=by
  have hquot:1≤ N/d:=(Nat.le_div_iff_mul_le hd).mpr (by simpa using hdS.trans hSN)
  have hrem:=Nat.mod_lt N hd
  have hdiv:=Nat.div_add_mod N d
  have hfloor:N < (N/d+1)*d:=by nlinarith
  calc
    N≤(N/d+1)*d:=hfloor.le
    _≤(2*(N/d))*d:=by gcongr; omega
    _≤(2*(N/d))*S^c:=Nat.mul_le_mul_left _ hdS
    _≤(S*(N/d))*S^c:=by gcongr
    _=N/d*S^(c+1):=by rw [pow_succ]; ring
theorem Zfh {k r:ℕ} (hk:0 < k)
    (hkr:k*r < 1000000) (c:ℕ):
    ∀ᶠ N:ℕ in atTop,∀ d:ℕ,0 < d→ d≤ baseN N^c →
      (smoothCt (N/d) (baseN N^k):ℝ) ≤
        (N:ℝ)/d/(baseN N:ℝ)^r:=by
  filter_upwards [Zfi hk hkr (c+1),
    Zfa c,Zt7.eventually (eventually_ge_atTop 2)]
      with N hbound hSN hS
  intro d hd hdS
  have h:=hbound (N/d) (Nat.div_le_self N d) (Zji hS hd hdS hSN)
  have hdR:(0:ℝ) < d:=by exact_mod_cast hd
  have hdiv:((N/d:ℕ):ℝ)≤(N:ℝ)/d:=by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  exact h.trans (div_le_div_of_nonneg_right hdiv (by positivity))
end E38
end
section
open Filter
open scoped Topology BigOperators
namespace E38
noncomputable def Zuh (N a b:ℕ):Finset ℕ:=
  (anchors N).filter fun n=> a < maxP n∧maxP n≤ b
lemma Zuj (N a b:ℕ):
    (Zuh N a b).card ≤
      ∑ p∈Finset.Ioc a b,smoothCt (N/p^2) b:=by
  classical
  let S:=(Finset.Ioc a b).biUnion fun p =>
    (Nat.smoothNumbersUpTo (N/p^2) (b+1)).image (fun m=> p^2*m)
  have hsub:Zuh N a b⊆S:=by
    intro n hn
    obtain ⟨hn,hap,hpb⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN,hbad⟩:=Zlq.mp hn
    obtain ⟨m,hnm⟩:=hbad.2
    have hp:(maxP n).Prime:=Zjf (by have:=hbad.1; omega)
    have hm0:m ≠ 0:=by intro hm; simp [hm] at hnm; omega
    have hmb:maxP m≤ b:=
      (Zja (by omega:n ≠ 0)
        ⟨maxP n^2,by simpa only [mul_comm] using hnm⟩).trans hpb
    have hmN:m≤ N/maxP n^2:=by
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).mpr
      calc
        m*maxP n^2=maxP n^2*m:=Nat.mul_comm _ _
        _=n:=hnm.symm
        _≤ N:=hnN
    apply Finset.mem_biUnion.mpr
    refine ⟨maxP n,Finset.mem_Ioc.mpr ⟨hap,hpb⟩,Finset.mem_image.mpr
      ⟨m,?_,hnm.symm⟩⟩
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨hmN,
      (Zls (hp.one_le.trans hpb)).mpr ⟨hm0,hmb⟩⟩
  calc
    _≤ S.card:=Finset.card_le_card hsub
    _≤∑ p∈Finset.Ioc a b,
        ((Nat.smoothNumbersUpTo (N/p^2) (b+1)).image (fun m=> p^2*m)).card:=
      Finset.card_biUnion_le
    _≤_:=Finset.sum_le_sum (fun p _=> Finset.card_image_le)
lemma Zui {N a b:ℕ} {F:ℝ} (ha:1≤ a) (hF:0 < F)
    (hbound:∀ p∈Finset.Ioc a b,
      (smoothCt (N/p^2) b:ℝ)≤(N:ℝ)/(p:ℝ)^2/F):
    ((Zuh N a b).card:ℝ)≤2*N/a/F:=by
  have haR:(0:ℝ) < a:=by exact_mod_cast (by omega:0 < a)
  have hsum:(∑ p∈Finset.Ioc a b,((p:ℝ)^2)⁻¹)≤2/(a:ℝ):=by
    have hset:Finset.Ioc a b=Finset.Ioo a (b+1):=by
      ext p
      simp only [Finset.mem_Ioc,Finset.mem_Ioo]
      omega
    rw [hset]
    exact (sum_Ioo_inv_sq_le (α:=ℝ) a (b+1)).trans
      (div_le_div_of_nonneg_left (by norm_num) haR (by linarith))
  calc
    ((Zuh N a b).card:ℝ) ≤
        ∑ p∈Finset.Ioc a b,(smoothCt (N/p^2) b:ℝ):=by
      exact_mod_cast Zuj N a b
    _≤∑ p∈Finset.Ioc a b,(N:ℝ)/(p:ℝ)^2/F:=Finset.sum_le_sum hbound
    _=((N:ℝ)/F)*∑ p∈Finset.Ioc a b,((p:ℝ)^2)⁻¹:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _≤((N:ℝ)/F)*(2/a):=mul_le_mul_of_nonneg_left hsum (by positivity)
    _=_:=by ring
theorem Zfg (j r:ℕ)
    (hjr:(j+1)*r < 1000000):∀ᶠ N:ℕ in atTop,
    ((Zuh N (baseN N^j) (baseN N^(j+1))).card:ℝ) ≤
      2*N/(baseN N:ℝ)^(j+r):=by
  filter_upwards [Zfh (Nat.succ_pos j) hjr (2*(j+1))]
    with N hbound
  have hS1:=Zoi N
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast (by omega:0 < baseN N)
  have h:=Zui (N:=N) (a:=baseN N^j)
    (b:=baseN N^(j+1)) (F:=(baseN N:ℝ)^r)
    (one_le_pow₀ hS1) (pow_pos hSpos r) ?_
  · simpa only [Nat.cast_pow,div_div,← pow_add] using h
  · intro p hp
    obtain ⟨hap,hpb⟩:=Finset.mem_Ioc.mp hp
    have hp0:0 < p:=lt_of_le_of_lt (Nat.zero_le _) hap
    have hpsize:p^2≤ baseN N^(2*(j+1)):=by
      calc
        p^2≤(baseN N^(j+1))^2:=Nat.pow_le_pow_left hpb 2
        _=_:=by rw [← pow_mul,Nat.mul_comm (j+1) 2]
    have hh:=hbound (p^2) (pow_pos hp0 2) hpsize
    simpa only [Nat.cast_pow] using hh
end E38
end
section
open Filter
open scoped Topology BigOperators
namespace E38
lemma Zg6 {S a b p:ℕ} (hS:1≤ S) (hap:S^a < p) (hpb:p≤ S^b):
    ∃ j∈Finset.Ico a b,S^j < p∧p≤ S^(j+1):=by
  let hex:∃ j:ℕ,p≤ S^j:=⟨b,hpb⟩
  let J:=Nat.find hex
  have hJ:p≤ S^J:=Nat.find_spec hex
  have hJb:J≤ b:=Nat.find_min' hex hpb
  have haJ:a < J:=by
    by_contra h
    have hJa:J≤ a:=by omega
    have hpower:S^J≤ S^a:=pow_le_pow_right₀ hS hJa
    omega
  have hJpos:0 < J:=by omega
  have hjJ:J-1 < J:=by omega
  have hlow:S^(J-1) < p:=Nat.lt_of_not_ge (Nat.find_min hex hjJ)
  refine ⟨J-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hlow,?_⟩
  simpa only [Nat.sub_add_cancel (show 1≤ J by omega)] using hJ
def Zfl:Finset ℕ:=Finset.Ico 490 920 ∪ Finset.Ico 1100 2005
lemma Zfm {j:ℕ} (hj:j∈Zfl):j < 2005:=by
  simp only [Zfl,Finset.mem_union,Finset.mem_Ico] at hj
  omega
lemma Zfn {j:ℕ} (hj:j∈Zfl):
    (j+1)*(2005-j) < 1000000:=by
  have hjle:j≤2005:=(Zfm hj).le
  have hsub:((2005-j:ℕ):ℝ)=2005-(j:ℝ):=by
    rw [Nat.cast_sub hjle]
    norm_num
  have hreal:((j:ℝ)+1)*(2005-(j:ℝ)) < 1000000:=by
    simp only [Zfl,Finset.mem_union,Finset.mem_Ico] at hj
    rcases hj with hj | hj
    · have hjhi:(j:ℝ)≤919:=by exact_mod_cast (by omega:j≤919)
      have hm:0≤(919-(j:ℝ))*(1085-(j:ℝ)):=mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have hjlo:(1100:ℝ)≤ j:=by exact_mod_cast hj.1
      have hm:0≤((j:ℝ)-1100)*((j:ℝ)-904):=mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hcast:(((j+1)*(2005-j):ℕ):ℝ) < 1000000:=by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,hsub] using hreal
  exact_mod_cast hcast
noncomputable def Zfk (N:ℕ):Finset ℕ:=
  Zfl.biUnion fun j=> Zuh N (baseN N^j)
    (baseN N^(j+1))
lemma Zuk (N S a b:ℕ) (hS:1≤ S) (F:Finset ℕ)
    (hab:Finset.Ico a b⊆F):
    Zuh N (S^a) (S^b) ⊆
      F.biUnion (fun j=> Zuh N (S^j) (S^(j+1))):=by
  classical
  intro n hn
  obtain ⟨hnA,hlo,hhi⟩:=Finset.mem_filter.mp hn
  obtain ⟨j,hj,hjlo,hjhi⟩:=Zg6 hS hlo hhi
  exact Finset.mem_biUnion.mpr ⟨j,hab hj,Finset.mem_filter.mpr ⟨hnA,hjlo,hjhi⟩⟩
lemma Zul (N a b:ℕ)
    (hab:Finset.Ico a b⊆Zfl):
    Zuh N (baseN N^a) (baseN N^b)⊆Zfk N:=
  Zuk N (baseN N) a b (Zoi N)
    Zfl hab
theorem Zex:∀ᶠ N:ℕ in atTop,
    ((Zfk N).card:ℝ) ≤
      (2*Zfl.card:ℝ)*N/(baseN N:ℝ)^2005:=by
  have hbands:∀ᶠ N:ℕ in atTop,∀ j∈Zfl,
      ((Zuh N (baseN N^j) (baseN N^(j+1))).card:ℝ) ≤
        2*N/(baseN N:ℝ)^2005:=by
    apply (eventually_all_finset Zfl).mpr
    intro j hj
    have heq:j+(2005-j)=2005:=Nat.add_sub_of_le (Zfm hj).le
    simpa only [heq] using Zfg j (2005-j)
      (Zfn hj)
  filter_upwards [hbands] with N hN
  calc
    ((Zfk N).card:ℝ) ≤
        ∑ j∈Zfl,
          ((Zuh N (baseN N^j) (baseN N^(j+1))).card:ℝ):=by
      exact_mod_cast (Finset.card_biUnion_le (s:=Zfl)
        (t:=fun j=> Zuh N (baseN N^j) (baseN N^(j+1))))
    _≤∑ _∈Zfl,2*(N:ℝ)/(baseN N:ℝ)^2005:=
      Finset.sum_le_sum hN
    _=_:=by simp only [Finset.sum_const,nsmul_eq_mul]; ring
end E38
end
section
open Filter
open scoped Topology BigOperators
namespace E38
noncomputable def Zoy (Y k:ℕ):Finset (Fin k→ℕ):=
  Fintype.piFinset (fun _=> Finset.Icc 1 Y)
lemma Zlm {Y k:ℕ} {f:Fin k→ℕ}:
    f∈Zoy Y k↔∀ i,1≤ f i∧f i≤ Y:=by
  simp [Zoy,Fintype.mem_piFinset]
lemma Zp0 {Y k:ℕ} {f:Fin k→ℕ}
    (hf:f∈Zoy Y k):0 < ∏ i,f i:=by
  exact Finset.prod_pos (fun i _=> lt_of_lt_of_le Nat.zero_lt_one
    ((Zlm.mp hf i).1))
lemma Zoz {Y k:ℕ} {f:Fin k→ℕ}
    (hf:f∈Zoy Y k):(∏ i,f i)≤ Y^k:=by
  calc
    (∏ i,f i)≤∏ _:Fin k,Y:=Finset.prod_le_prod' (fun i _ =>
      (Zlm.mp hf i).2)
    _=Y^k:=by simp
noncomputable def Zbw (N Q Y k:ℕ):Finset ℕ:=
  (anchors N).filter fun n=> Q≤ maxP n∧maxP n≤ Y ∧
    Zxz (Zuc n) k < Q
lemma Zby (N Q Y k:ℕ):
    (Zbw N Q Y k).card ≤
      ∑ p∈Finset.Icc Q Y,∑ f∈Zoy Y k,
        smoothCt (N/(p^2*∏ i,f i)) Q:=by
  classical
  let S:=(Finset.Icc Q Y).biUnion fun p=> (Zoy Y k).biUnion fun f =>
    (Nat.smoothNumbersUpTo (N/(p^2*∏ i,f i)) (Q+1)).image
      (fun b=> p^2*((∏ i,f i)*b))
  have hsub:Zbw N Q Y k⊆S:=by
    intro n hn
    obtain ⟨hn,hQp,hpY,hthin⟩:=Finset.mem_filter.mp hn
    obtain ⟨hn1,hnN,hbad⟩:=Zlq.mp hn
    let f:=(Zb5 n k).2.1
    let b:=(Zb5 n k).2.2
    have hf:f∈Zoy Y k:=by
      apply Zlm.mpr
      intro i
      exact ⟨Zoh _,(hbad.Zbb i).trans hpY⟩
    have hb:0 < b:=hbad.Zb7 k
    have hp:(maxP n).Prime:=Zjf (by have:=hbad.1; omega)
    have hval:maxP n^2*((∏ i,f i)*b)=n:=hbad.Zbc k
    have hbQ:maxP b≤ Q:=hthin.le
    have hQ1:1≤ Q:=(Zoh b).trans hbQ
    have hdpos:0 < maxP n^2*∏ i,f i:=
      mul_pos (pow_pos hp.pos 2) (Zp0 hf)
    have hbN:b≤ N/(maxP n^2*∏ i,f i):=by
      apply (Nat.le_div_iff_mul_le hdpos).mpr
      calc
        b*(maxP n^2*∏ i,f i) =
            maxP n^2*((∏ i,f i)*b):=by ring
        _=n:=hval
        _≤ N:=hnN
    exact Finset.mem_biUnion.mpr ⟨maxP n,Finset.mem_Icc.mpr ⟨hQp,hpY⟩,
      Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨b,
        Nat.mem_smoothNumbersUpTo.mpr ⟨hbN,
          (Zls hQ1).mpr ⟨hb.ne',hbQ⟩⟩,hval⟩⟩⟩
  calc
    _≤ S.card:=Finset.card_le_card hsub
    _≤∑ p∈Finset.Icc Q Y,((Zoy Y k).biUnion fun f =>
        (Nat.smoothNumbersUpTo (N/(p^2*∏ i,f i)) (Q+1)).image
          (fun b=> p^2*((∏ i,f i)*b))).card:=Finset.card_biUnion_le
    _≤_:=by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun f _=> Finset.card_image_le))
lemma Zwu (Y k:ℕ):
    (∑ f∈Zoy Y k,∏ i,(f i:ℝ)⁻¹) =
      (∑ a∈Finset.Icc 1 Y,(a:ℝ)⁻¹)^k:=
  (Finset.sum_pow' (Finset.Icc 1 Y) (fun a=> (a:ℝ)⁻¹) k).symm
lemma Zbx {N Q Y k:ℕ} {F:ℝ}
    (hQ:1≤ Q) (hY:1≤ Y) (hF:0 < F)
    (hbound:∀ p∈Finset.Icc Q Y,∀ f∈Zoy Y k,
      (smoothCt (N/(p^2*∏ i,f i)) Q:ℝ) ≤
        (N:ℝ)/(p^2*∏ i,f i:ℕ)/F):
    ((Zbw N Q Y k).card:ℝ) ≤
      2*N/Q/F*(1+Real.log Y)^k:=by
  have hQpos:(0:ℝ) < Q:=by exact_mod_cast (by omega:0 < Q)
  have hsumQ:(∑ p∈Finset.Icc Q Y,((p:ℝ)^2)⁻¹)≤2/(Q:ℝ):=by
    have hset:Finset.Icc Q Y=Finset.Ioo (Q-1) (Y+1):=by
      ext p
      simp only [Finset.mem_Icc,Finset.mem_Ioo]
      omega
    rw [hset]
    have h:=sum_Ioo_inv_sq_le (α:=ℝ) (Q-1) (Y+1)
    have heq:((Q-1:ℕ):ℝ)+1=Q:=by exact_mod_cast (by omega:Q-1+1=Q)
    rwa [heq] at h
  have hsumY:(∑ a∈Finset.Icc 1 Y,(a:ℝ)⁻¹)≤1+Real.log Y:=by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log Y
  have hsumf:(∑ f∈Zoy Y k,∏ i,(f i:ℝ)⁻¹)≤(1+Real.log Y)^k:=by
    rw [Zwu]
    exact pow_le_pow_left₀ (Finset.sum_nonneg (fun a _=> by positivity)) hsumY k
  have hlogY:0≤ Real.log (Y:ℝ):=Real.log_nonneg (by exact_mod_cast hY)
  calc
    ((Zbw N Q Y k).card:ℝ) ≤
        ∑ p∈Finset.Icc Q Y,∑ f∈Zoy Y k,
          (smoothCt (N/(p^2*∏ i,f i)) Q:ℝ):=by
      exact_mod_cast Zby N Q Y k
    _≤∑ p∈Finset.Icc Q Y,∑ f∈Zoy Y k,
        (N:ℝ)/(p^2*∏ i,f i:ℕ)/F:=by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.sum_le_sum (hbound p hp)
    _=((N:ℝ)/F)*(∑ p∈Finset.Icc Q Y,((p:ℝ)^2)⁻¹) *
        (∑ f∈Zoy Y k,∏ i,(f i:ℝ)⁻¹):=by
      rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,div_eq_mul_inv,mul_inv_rev,
        Finset.prod_inv_distrib]
      ring
    _≤((N:ℝ)/F)*(2/Q)*(1+Real.log Y)^k:=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsumQ (by positivity)
      · exact hsumf
      · exact Finset.sum_nonneg (fun f _=> Finset.prod_nonneg (fun i _=> by positivity))
      · positivity
    _=_:=by ring
end E38
end
section
open Filter
open scoped Topology BigOperators
namespace E38
lemma Zet (C a:ℝ) (hC:0≤ C) (ha:0≤ a) (m:ℕ):
    ∀ᶠ N:ℕ in atTop,C*(1+a*Real.log (baseN N:ℝ))^m≤ baseN N:=by
  filter_upwards [Zfa 1,Zf2 (m+1),
    Zk5.eventually (eventually_ge_atTop (1:ℝ)),
    Zk5.eventually (eventually_ge_atTop (C*(1+a)^m))]
      with N hSN hpow hL hCbig
  have hS1:(1:ℝ)≤ baseN N:=by exact_mod_cast Zoi N
  have hSpos:(0:ℝ) < baseN N:=by linarith
  have hs0:0≤ Real.log (baseN N:ℝ):=Real.log_nonneg hS1
  have hsL:Real.log (baseN N:ℝ)≤ Real.log (N:ℝ):=
    Real.log_le_log hSpos (by exact_mod_cast (by simpa only [pow_one] using hSN))
  have hbase:1+a*Real.log (baseN N:ℝ)≤(1+a)*Real.log (N:ℝ):=by
    have hm:=mul_le_mul_of_nonneg_left hsL ha
    nlinarith
  calc
    C*(1+a*Real.log (baseN N:ℝ))^m≤ C*((1+a)*Real.log (N:ℝ))^m:=by gcongr
    _=(C*(1+a)^m)*Real.log (N:ℝ)^m:=by rw [mul_pow]; ring
    _≤ Real.log (N:ℝ)*Real.log (N:ℝ)^m:=mul_le_mul_of_nonneg_right hCbig (by positivity)
    _=Real.log (N:ℝ)^(m+1):=(pow_succ' _ _).symm
    _≤ baseN N:=hpow
theorem Zes:∀ᶠ N:ℕ in atTop,
    ((Zbw N (baseN N^920) (baseN N^1100) 9).card:ℝ) ≤
      (N:ℝ)/(baseN N:ℝ)^2005:=by
  filter_upwards [Zfh (k:=920) (r:=1086)
      (by norm_num) (by norm_num) 12100,
    Zet 2 1100 (by norm_num) (by norm_num) 9]
      with N hbound hlog
  have hS1:=Zoi N
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast (by omega:0 < baseN N)
  have h:=Zbx (N:=N) (Q:=baseN N^920)
    (Y:=baseN N^1100) (k:=9) (F:=(baseN N:ℝ)^1086)
    (one_le_pow₀ hS1) (one_le_pow₀ hS1) (pow_pos hSpos 1086) ?_
  · apply h.trans
    calc
      2*(N:ℝ)/(baseN N^920:ℕ)/(baseN N:ℝ)^1086 *
          (1+Real.log (baseN N^1100:ℕ))^9 =
          ((N:ℝ)/(baseN N:ℝ)^2006) *
            (2*(1+1100*Real.log (baseN N:ℝ))^9):=by
        rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,div_div,← pow_add]
        norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
        ring
      _≤((N:ℝ)/(baseN N:ℝ)^2006)*baseN N:=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _=(N:ℝ)/(baseN N:ℝ)^2005:=by
        rw [show 2006=2005+1 from rfl,pow_succ]
        field_simp
  · intro p hp f hf
    have hppos:0 < p:=lt_of_lt_of_le (pow_pos (by omega:0 < baseN N) 920)
      (Finset.mem_Icc.mp hp).1
    have hdpos:0 < p^2*∏ i,f i:=mul_pos (pow_pos hppos 2)
      (Zp0 hf)
    have hdsize:p^2*(∏ i,f i)≤ baseN N^12100:=by
      calc
        p^2*(∏ i,f i)≤(baseN N^1100)^2*(baseN N^1100)^9:=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Finset.mem_Icc.mp hp).2 2)
            (Zoz hf)
        _=baseN N^12100:=by rw [← pow_add,← pow_mul]
    exact hbound (p^2*∏ i,f i) hdpos hdsize
end E38
end
section
open Filter
open scoped Topology BigOperators
namespace E38
lemma Zid (N a Q Y D:ℕ) (S:Finset ℕ)
    (hlowBand:Zuh N a Q⊆S) (hhighBand:Zuh N Y D⊆S):
    Zia N Q Y⊆Nat.smoothNumbersUpTo N (a+1) ∪
      (S ∪ (Ziz N D ∪ Zbw N Q Y 9)):=by
  classical
  intro n hn
  simp only [Zia,Finset.mem_sdiff] at hn
  have hnA:n∈anchors N:=hn.1
  have hnot:n ∉ Zen N Q Y:=hn.2
  simp only [Zen,Finset.mem_filter] at hnot
  have hn1:1≤ n:=(Zlq.mp hnA).1
  have hnN:n≤ N:=(Zlq.mp hnA).2.1
  have hbad:Anchor n:=(Zlq.mp hnA).2.2
  have hP1:=Zoh n
  have hnot':¬ (Q≤ Zxz (Zuc n) 9∧maxP n≤ Y):=by
    intro h
    exact hnot ⟨hnA,h⟩
  by_cases hsmall:maxP n≤ a
  · apply Finset.mem_union_left
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨hnN,
      (Zls (hP1.trans hsmall)).mpr ⟨by omega,hsmall⟩⟩
  apply Finset.mem_union_right
  have hsmall':a < maxP n:=by omega
  by_cases hlow:maxP n≤ Q
  · exact Finset.mem_union_left _ (hlowBand (Finset.mem_filter.mpr ⟨hnA,hsmall',hlow⟩))
  by_cases hupper:maxP n≤ Y
  · apply Finset.mem_union_right
    apply Finset.mem_union_right
    have hthin:Zxz (Zuc n) 9 < Q:=by omega
    exact Finset.mem_filter.mpr ⟨hnA,by omega,hupper,hthin⟩
  have hupper':Y < maxP n:=by omega
  by_cases hlarge:maxP n≤ D
  · exact Finset.mem_union_left _ (hhighBand (Finset.mem_filter.mpr ⟨hnA,hupper',hlarge⟩))
  · apply Finset.mem_union_right
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hn1,hnN⟩,maxP n,
      Finset.mem_Icc.mpr ⟨by omega,(Zj8 hn1).trans hnN⟩,hbad.2⟩
lemma Zic (N:ℕ):
    Zia N (baseN N^920) (baseN N^1100) ⊆
      Nat.smoothNumbersUpTo N (baseN N^490+1) ∪
        (Zfk N ∪
          (Ziz N (baseN N^2005) ∪
            Zbw N (baseN N^920) (baseN N^1100) 9)):=
  Zid N (baseN N^490) (baseN N^920)
    (baseN N^1100) (baseN N^2005) (Zfk N)
    (Zul N 490 920 (fun _ hj=> Finset.mem_union_left _ hj))
    (Zul N 1100 2005 (fun _ hj =>
      Finset.mem_union_right _ hj))
lemma Zib (N:ℕ):
    (Zia N (baseN N^920) (baseN N^1100)).card ≤
      smoothCt N (baseN N^490)+(Zfk N).card +
        (Ziz N (baseN N^2005)).card +
          (Zbw N (baseN N^920) (baseN N^1100) 9).card:=by
  have h:=Finset.card_le_card (Zic N)
  have h₁:=Finset.card_union_le (Nat.smoothNumbersUpTo N (baseN N^490+1))
    (Zfk N ∪
      (Ziz N (baseN N^2005) ∪
        Zbw N (baseN N^920) (baseN N^1100) 9))
  have h₂:=Finset.card_union_le (Zfk N)
    (Ziz N (baseN N^2005) ∪
      Zbw N (baseN N^920) (baseN N^1100) 9)
  have h₃:=Finset.card_union_le (Ziz N (baseN N^2005))
    (Zbw N (baseN N^920) (baseN N^1100) 9)
  unfold smoothCt
  omega
theorem Zez:∀ᶠ N:ℕ in atTop,
    ((Zia N (baseN N^920) (baseN N^1100)).card:ℝ) ≤
      (N:ℝ)/(baseN N:ℝ)^2004:=by
  let C:ℕ:=2*Zfl.card+4
  filter_upwards [Zfi (k:=490) (r:=2040)
    (by norm_num) (by norm_num) 0,
    Zex,
    Zes,
    Zt7.eventually (eventually_ge_atTop C)] with N hsmooth hbands hthin hC
  have hS1:=Zoi N
  have hS1R:(1:ℝ)≤ baseN N:=by exact_mod_cast hS1
  have hSpos:(0:ℝ) < baseN N:=by linarith
  have hsmall:=hsmooth N le_rfl (by simp only [pow_zero,mul_one,le_refl])
  have hsmall':(smoothCt N (baseN N^490):ℝ)≤(N:ℝ)/(baseN N:ℝ)^2005:=
    hsmall.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hSpos 2005)
      (pow_le_pow_right₀ hS1R (by decide:2005≤2040)))
  have hlarge:=Zj0 (N:=N) (D:=baseN N^2005)
    (one_le_pow₀ hS1)
  rw [Nat.cast_pow] at hlarge
  have hred:((Zia N (baseN N^920) (baseN N^1100)).card:ℝ) ≤
      smoothCt N (baseN N^490)+(Zfk N).card +
        (Ziz N (baseN N^2005)).card +
          (Zbw N (baseN N^920) (baseN N^1100) 9).card:=by
    exact_mod_cast Zib N
  have hsum:((Zia N (baseN N^920) (baseN N^1100)).card:ℝ) ≤
      (C:ℝ)*N/(baseN N:ℝ)^2005:=by
    calc
      _≤_:=hred
      _≤(N:ℝ)/(baseN N:ℝ)^2005 +
          (2*Zfl.card:ℝ)*N/(baseN N:ℝ)^2005 +
          2*N/(baseN N:ℝ)^2005+(N:ℝ)/(baseN N:ℝ)^2005:=
        add_le_add (add_le_add (add_le_add hsmall' hbands) hlarge) hthin
      _=_:=by dsimp [C]; push_cast; ring
  apply hsum.trans
  calc
    (C:ℝ)*N/(baseN N:ℝ)^2005 ≤
        (baseN N:ℝ)*N/(baseN N:ℝ)^2005:=by
      gcongr
    _=(N:ℝ)/(baseN N:ℝ)^2004:=by
      rw [show 2005=2004+1 from rfl,pow_succ]
      field_simp
theorem Zey:∀ᶠ N:ℕ in atTop,
    ((Zia N (Zbz N) (Zlu N^110)).card:ℝ) ≤
      (N:ℝ)/(baseN N:ℝ)^2004:=by
  filter_upwards [Zez] with N hN
  change ((Zia N (baseN N^920) ((baseN N^10)^110)).card:ℝ)≤_
  have hpower:(baseN N^10)^110=baseN N^1100:=by
    rw [← pow_mul]
  simpa only [hpower] using hN
end E38
end
section
namespace E38
noncomputable section
variable {I:Type*} [Fintype I]
def Zv3 (s:I→ Finset ℕ) (M:ℕ)
    (v:(Finset.Icc 1 M) × (∀ i,s i)):ℕ:=v.1.1*Zye s v.2
lemma Zv4 (s:I→ Finset ℕ) (M:ℕ)
    (hs:∀ i p,p∈s i→ p.Prime)
    (hlarge:∀ i p,p∈s i→ M < p)
    (hdisjoint:Pairwise fun i j=> Disjoint (s i) (s j)):
    Function.Injective (Zv3 s M):=by
  classical
  rintro ⟨a,f⟩ ⟨b,g⟩ hfg
  have heq:a.1*(∏ i,(f i).1)=b.1*(∏ i,(g i).1):=hfg
  have htuple:f=g:=by
    funext i
    have hp:=hs i (f i).1 (f i).2
    have hpf:(f i).1∣∏ j,(f j).1:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hpbg:(f i).1∣b.1*∏ j,(g j).1:=by
      rw [← heq]
      exact hpf.trans (dvd_mul_left _ _)
    have hpnb:¬ (f i).1∣b.1:=Nat.not_dvd_of_pos_of_lt
      (by have:=(Finset.mem_Icc.mp b.2).1; omega)
      ((Finset.mem_Icc.mp b.2).2.trans_lt (hlarge i (f i).1 (f i).2))
    have hpg:(f i).1∣∏ j,(g j).1:=(hp.dvd_mul.mp hpbg).resolve_left hpnb
    obtain ⟨j,_,hpj⟩:=hp.prime.exists_mem_finset_dvd hpg
    have hpq:(f i).1=(g j).1:=
      (Nat.prime_dvd_prime_iff_eq hp (hs j (g j).1 (g j).2)).mp hpj
    have hij:i=j:=by
      by_contra hij
      exact Finset.disjoint_left.mp (hdisjoint hij) (f i).2 (by rw [hpq]; exact (g j).2)
    subst j
    exact Subtype.ext hpq
  have hprod:0 < ∏ i,(g i).1:=Finset.prod_pos fun i _=> (hs i (g i).1 (g i).2).pos
  have hab:a.1=b.1:=Nat.eq_of_mul_eq_mul_right hprod (by simpa only [htuple] using heq)
  exact Prod.ext (Subtype.ext hab) htuple
lemma Zv5 (s:I→ Finset ℕ) (P:I→ℕ) {M x y:ℕ}
    (hs:∀ i p,p∈s i→ p.Prime) (hP:∀ i p,p∈s i→ p≤ P i)
    (hy:1≤ y) (hMy:M≤ y) (hsy:∀ i p,p∈s i→ p≤ y)
    (hsize:M*(∏ i,P i)≤ x) (v:(Finset.Icc 1 M) × (∀ i,s i)):
    Zv3 s M v∈Nat.smoothNumbersUpTo x (y+1):=by
  have ha:=Finset.mem_Icc.mp v.1.2
  have hprodpos:0 < Zye s v.2:=Finset.prod_pos fun i _ =>
    (hs i (v.2 i).1 (v.2 i).2).pos
  have hnpos:0 < Zv3 s M v:=Nat.mul_pos (by omega) hprodpos
  apply Nat.mem_smoothNumbersUpTo.mpr
  constructor
  · exact (Nat.mul_le_mul ha.2
      (Finset.prod_le_prod' fun i _=> hP i (v.2 i).1 (v.2 i).2)).trans hsize
  · apply (Zls hy).mpr
    refine ⟨hnpos.ne',Zj6 hy ?_⟩
    intro p hp hpn
    rcases hp.dvd_mul.mp hpn with hpa | hpprod
    · exact ((Nat.le_of_dvd (by omega:0 < v.1.1) hpa).trans ha.2).trans hMy
    · obtain ⟨i,_,hpi⟩:=hp.prime.exists_mem_finset_dvd hpprod
      have hpeq:=(Nat.prime_dvd_prime_iff_eq hp (hs i (v.2 i).1 (v.2 i).2)).mp hpi
      rw [hpeq]
      exact hsy i (v.2 i).1 (v.2 i).2
theorem Zuw
    (s:I→ Finset ℕ) (P:I→ℕ) {M x y:ℕ}
    (hs:∀ i p,p∈s i→ p.Prime) (hP:∀ i p,p∈s i→ p≤ P i)
    (hlarge:∀ i p,p∈s i→ M < p)
    (hdisjoint:Pairwise fun i j=> Disjoint (s i) (s j))
    (hy:1≤ y) (hMy:M≤ y) (hsy:∀ i p,p∈s i→ p≤ y)
    (hsize:M*(∏ i,P i)≤ x):
    M*(∏ i,(s i).card)≤ smoothCt x y:=by
  classical
  let S:=(Finset.univ:Finset ((Finset.Icc 1 M) × (∀ i,s i))).image (Zv3 s M)
  have hsub:S⊆Nat.smoothNumbersUpTo x (y+1):=by
    intro n hn
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hn
    exact Zv5 s P hs hP hy hMy hsy hsize v
  have hcard:S.card=M*(∏ i,(s i).card):=by
    rw [Finset.card_image_of_injective _ (Zv4 s M hs hlarge hdisjoint)]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,Nat.card_Icc,
      Nat.add_sub_cancel,Fintype.card_pi]
  rw [← hcard]
  exact Finset.card_le_card hsub
end
end E38
end
section
namespace E38
def Ze3 (b k:ℕ):ℕ:=∑ i:Fin k,(b+i.val+1)
lemma Zdz {M N:ℕ} (hMN:2*M≤ N):
    Disjoint (bandP M) (bandP N):=by
  apply Finset.disjoint_left.mpr
  intro p hpM hpN
  have hpM':=Finset.mem_Ioc.mp (Finset.mem_filter.mp hpM).1
  have hpN':=Finset.mem_Ioc.mp (Finset.mem_filter.mp hpN).1
  omega
lemma Zed (b k:ℕ):
    Pairwise fun i j:Fin k =>
      Disjoint (bandP (2^(b+i.val))) (bandP (2^(b+j.val))):=by
  intro i j hij
  have hv:i.val ≠ j.val:=fun h=> hij (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · apply Zdz
    calc
      2*2^(b+i.val)=2^(b+i.val+1):=by rw [pow_succ]; omega
      _≤2^(b+j.val):=Nat.pow_le_pow_right (by norm_num) (by omega)
  · apply Disjoint.symm
    apply Zdz
    calc
      2*2^(b+j.val)=2^(b+j.val+1):=by rw [pow_succ]; omega
      _≤2^(b+i.val):=Nat.pow_le_pow_right (by norm_num) (by omega)
theorem Zuv (a b k:ℕ) (hab:a≤ b):
    2^a*(∏ i:Fin k,(bandP (2^(b+i.val))).card) ≤
      smoothCt (2^(a+Ze3 b k)) (2^(b+k)):=by
  let s (i:Fin k):=bandP (2^(b+i.val))
  let P (i:Fin k):=2^(b+i.val+1)
  apply Zuw s P
  · intro i p hp
    exact Ze2 hp
  · intro i p hp
    have h:=Ze1 hp
    simpa only [P,pow_succ,mul_comm] using h
  · intro i p hp
    have hlow:=(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact (Nat.pow_le_pow_right (by norm_num:1≤2) (by omega:a≤ b+i.val)).trans_lt hlow
  · exact Zed b k
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro i p hp
    have h:=Ze1 hp
    calc
      p≤2^(b+i.val+1):=by simpa [pow_succ,mul_comm] using h
      _≤2^(b+k):=Nat.pow_le_pow_right (by norm_num) (by have:=i.isLt; omega)
  · simp only [P,← Finset.prod_pow_eq_pow_sum,Ze3,pow_add]
    rfl
lemma Zeb {d Y:ℕ}
    (hd4:4≤2^d) (hdY:d+1≤ Y)
    (hc:(((2^d:ℕ):ℝ)/Real.log (2^d:ℕ))/10 ≤
      ((bandP (2^d)).card:ℝ)):
    (2:ℝ)^(d+1)≤(20*Y:ℝ)*((bandP (2^d)).card:ℝ):=by
  have hbase:=Ze7 hd4 hc
  have hlog2:Real.log (2:ℝ)≤1:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)
    norm_num at h
    exact h
  have hlog:Real.log (2^d:ℕ)≤(Y:ℝ):=by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hmul:=mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d:(0:ℝ)≤ d)
    have hdR:(d:ℝ)≤ Y:=by exact_mod_cast (by omega:d≤ Y)
    linarith
  have hcard0:(0:ℝ)≤(bandP (2^d)).card:=by positivity
  have hm:=mul_le_mul_of_nonneg_right hlog hcard0
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hbase hm
  rw [pow_succ]
  nlinarith
theorem Zgh:∃ b₀:ℕ,∀ b≥b₀,∀ a k:ℕ,a≤ b →
    (2:ℝ)^(a+Ze3 b k) ≤
      (20*(b+k):ℝ)^k *
        (smoothCt (2^(a+Ze3 b k)) (2^(b+k)):ℝ):=by
  obtain ⟨N₀,hN₀⟩:=Filter.eventually_atTop.mp Zeu
  refine ⟨max 4 N₀,fun b hb a k hab=> ?_⟩
  have hb4:4≤ b:=(le_max_left _ _).trans hb
  have hbN:N₀≤ b:=(le_max_right _ _).trans hb
  have hpool (i:Fin k):(2:ℝ)^(b+i.val+1) ≤
      (20*(b+k):ℝ)*((bandP (2^(b+i.val))).card:ℝ):=by
    have hbd:b≤2^(b+i.val):=(by omega:b≤ b+i.val).trans
      (Nat.le_of_lt (Nat.lt_two_pow_self))
    simpa only [Nat.cast_add] using Zeb (d:=b+i.val) (Y:=b+k)
      (hb4.trans hbd) (by have:=i.isLt; omega)
      ((hN₀ _ (hbN.trans hbd)).1)
  have hprod:=Finset.prod_le_prod
    (s:=(Finset.univ:Finset (Fin k)))
    (fun i _=> by positivity:∀ i∈(Finset.univ:Finset (Fin k)),0≤(2:ℝ)^(b+i.val+1))
    (fun i _=> hpool i)
  have hprod':(2:ℝ)^Ze3 b k ≤
      (20*(b+k):ℝ)^k*∏ i:Fin k,((bandP (2^(b+i.val))).card:ℝ):=by
    simpa only [Ze3,← Finset.prod_pow_eq_pow_sum,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      mul_pow] using hprod
  have hrectangle:(2:ℝ)^a*∏ i:Fin k,((bandP (2^(b+i.val))).card:ℝ) ≤
      (smoothCt (2^(a+Ze3 b k)) (2^(b+k)):ℝ):=by
    exact_mod_cast Zuv a b k hab
  calc
    (2:ℝ)^(a+Ze3 b k) =
        (2:ℝ)^a*(2:ℝ)^Ze3 b k:=pow_add _ _ _
    _≤(2:ℝ)^a*((20*(b+k):ℝ)^k *
        ∏ i:Fin k,((bandP (2^(b+i.val))).card:ℝ)):=
      mul_le_mul_of_nonneg_left hprod' (by positivity)
    _=(20*(b+k):ℝ)^k*((2:ℝ)^a *
        ∏ i:Fin k,((bandP (2^(b+i.val))).card:ℝ)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hrectangle (by positivity)
end E38
end
section
namespace E38
def Zxv (Y k:ℕ):ℕ:=∑ i∈Finset.range k,(Y-i)
@[simp] lemma Zxy (Y:ℕ):Zxv Y 0=0:=by simp [Zxv]
lemma Zxx (Y k:ℕ):
    Zxv Y (k+1)=Zxv Y k+(Y-k):=by
  exact Finset.sum_range_succ _ _
lemma Zyq (b k:ℕ):
    2*Ze3 b k=k*(2*b+k+1):=by
  induction k with
  | zero=> simp [Ze3]
  | succ k ih =>
    have hsum:Ze3 b (k+1)=Ze3 b k+(b+k+1):=by
      simp only [Ze3,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last]
    rw [hsum]
    nlinarith
lemma Zys (Y k:ℕ) (hk:k≤ Y):
    2*Zxv Y k+k^2=k*(2*Y+1):=by
  induction k with
  | zero=> simp
  | succ k ih =>
    have hkY:k≤ Y:=by omega
    have hsub:Y-k+k=Y:=Nat.sub_add_cancel hkY
    have hprev:=ih hkY
    rw [Zxx]
    nlinarith
lemma Zxw (Y k:ℕ) (hk:k≤ Y):
    Zxv Y k=Ze3 (Y-k) k:=by
  have htop:=Zys Y k hk
  have hrect:=Zyq (Y-k) k
  have hsub:Y-k+k=Y:=Nat.sub_add_cancel hk
  nlinarith
lemma Zn8 (Y k:ℕ):k*(Y-k)≤ Zxv Y k:=by
  calc
    k*(Y-k)=∑ _i∈Finset.range k,(Y-k):=by simp
    _≤_:=Finset.sum_le_sum fun i hi=> Nat.sub_le_sub_left (by
      have:=Finset.mem_range.mp hi
      omega) Y
lemma Zfx {X Y K:ℕ}
    (hKY:K≤ Y) (hX:X≤ Zxv Y K):
    ∃ a b k:ℕ,a≤ b∧b+k=Y∧k≤ K ∧
      X=a+Ze3 b k∧k*(Y-K)≤ X:=by
  let k:=Nat.findGreatest (fun j=> Zxv Y j≤ X) K
  have hkK:k≤ K:=Nat.findGreatest_le K
  have hkY:k≤ Y:=hkK.trans hKY
  have hSk:Zxv Y k≤ X:=
    Nat.findGreatest_spec (P:=fun j=> Zxv Y j≤ X) (m:=0)
      (show 0≤ K by omega) (by simp)
  let a:=X-Zxv Y k
  have hXeq:X=a+Zxv Y k:=(Nat.sub_add_cancel hSk).symm
  have ha:a≤ Y-k:=by
    by_cases hk:k=K
    · have ha0:a=0:=by dsimp [a]; rw [hk]; omega
      omega
    · have hklt:k < K:=by omega
      have hnext:¬ Zxv Y (k+1)≤ X:=
        Nat.findGreatest_is_greatest (P:=fun j=> Zxv Y j≤ X)
          (n:=K) (k:=k+1) (show k < k+1 by omega) (by omega)
      rw [Zxx] at hnext
      omega
  refine ⟨a,Y-k,k,ha,Nat.sub_add_cancel hkY,hkK,?_,?_⟩
  · simpa only [Zxw Y k hkY] using hXeq
  · calc
      k*(Y-K)≤ k*(Y-k):=Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hkK Y)
      _≤ Zxv Y k:=Zn8 Y k
      _≤ X:=hSk
theorem Zgf:∃ b₀:ℕ,
    ∀ X Y K:ℕ,K≤ Y→ b₀≤ Y-K→ X≤ K*(Y-K) →
      ∃ k:ℕ,k≤ K∧k*(Y-K)≤ X ∧
        (2:ℝ)^X≤(20*Y:ℝ)^k*(smoothCt (2^X) (2^Y):ℝ):=by
  obtain ⟨b₀,hb₀⟩:=Zgh
  refine ⟨b₀,fun X Y K hKY hb hX=> ?_⟩
  obtain ⟨a,b,k,hab,hbk,hkK,hXe,hkX⟩:=
    Zfx hKY (hX.trans (Zn8 Y K))
  have hbb:b₀≤ b:=by omega
  have hbound:=hb₀ b hbb a k hab
  refine ⟨k,hkK,hkX,?_⟩
  simpa only [← hXe,← Nat.cast_add,hbk] using hbound
end E38
end
section
namespace E38
theorem Zgg:∃ Y₀:ℕ,
    ∀ X Y:ℕ,Y₀≤ Y→∀ ε u:ℝ,0 < ε→ε≤1→1≤ u →
      (X:ℝ)=u*Y→4≤ε*Y→8*(X:ℝ)≤ε*(Y:ℝ)^2 →
      Real.log (20*Y:ℝ)≤(1+ε)*Real.log u →
      (2:ℝ)^X*Real.exp (-(1+3*ε)*u*Real.log u) ≤
        (smoothCt (2^X) (2^Y):ℝ):=by
  obtain ⟨b₀,hb₀⟩:=Zgf
  refine ⟨2*b₀+2,?_⟩
  intro X Y hY ε u hε hε1 hu hparam hsize hXY hlogs
  have hYpos:0 < Y:=by omega
  have hYR:(0:ℝ) < Y:=by exact_mod_cast hYpos
  have hu0:0 < u:=lt_of_lt_of_le zero_lt_one hu
  have hlu:0≤ Real.log u:=Real.log_nonneg hu
  let K:ℕ:=⌊ε*Y/2⌋₊
  have hKupper:(K:ℝ)≤ε*Y/2:=Nat.floor_le (by positivity)
  have hKlower:ε*Y/4≤(K:ℝ):=by
    have hfloor:ε*Y/2 < (K:ℝ)+1:=Nat.lt_floor_add_one _
    linarith
  have hKhalf:(K:ℝ)≤(Y:ℝ)/2:=by
    have hmul:=mul_le_mul_of_nonneg_right hε1 hYR.le
    linarith
  have hKY:K≤ Y:=by exact_mod_cast (show (K:ℝ)≤ Y by linarith)
  have hB:((Y-K:ℕ):ℝ)=(Y:ℝ)-K:=Nat.cast_sub hKY
  have hBlower:(Y:ℝ)/2≤((Y-K:ℕ):ℝ):=by rw [hB]; linarith
  have hbase:b₀≤ Y-K:=by
    have hbY:(2*b₀+2:ℝ)≤ Y:=by exact_mod_cast hY
    have hbB:(b₀:ℝ)≤((Y-K:ℕ):ℝ):=by linarith
    exact_mod_cast hbB
  have hX:X≤ K*(Y-K):=by
    have hprod:=mul_le_mul hKlower hBlower (by positivity:(0:ℝ)≤ Y/2) (Nat.cast_nonneg K)
    have hxR:(X:ℝ)≤(K:ℝ)*((Y-K:ℕ):ℝ):=by nlinarith
    exact_mod_cast hxR
  obtain ⟨k,hkK,hkX,hcount⟩:=hb₀ X Y K hKY hbase hX
  have hkupper:(k:ℝ)≤(1+ε)*u:=by
    have hkXR:(k:ℝ)*((Y-K:ℕ):ℝ)≤(X:ℝ):=by exact_mod_cast hkX
    have hBε:(1-ε/2)*(Y:ℝ)≤((Y-K:ℕ):ℝ):=by rw [hB]; linarith
    have hmul:=mul_le_mul_of_nonneg_left hBε (Nat.cast_nonneg k:(0:ℝ)≤ k)
    have hεpoly:1≤(1+ε)*(1-ε/2):=by nlinarith
    have hfactor:0 < (1-ε/2)*(Y:ℝ):=mul_pos (by linarith) hYR
    apply le_of_mul_le_mul_right _ hfactor
    have huY:=mul_le_mul_of_nonneg_right hεpoly (mul_nonneg hu0.le hYR.le)
    rw [hparam] at hkXR
    nlinarith
  have hlogBase:0≤ Real.log (20*Y:ℝ):=by
    apply Real.log_nonneg
    have hYone:(1:ℝ)≤ Y:=by exact_mod_cast hYpos
    linarith
  have hloss:(k:ℝ)*Real.log (20*Y:ℝ)≤(1+3*ε)*u*Real.log u:=by
    calc
      (k:ℝ)*Real.log (20*Y:ℝ)≤((1+ε)*u)*((1+ε)*Real.log u):=
        mul_le_mul hkupper hlogs hlogBase (by positivity)
      _≤_:=by
        have hεsq:(1+ε)^2≤1+3*ε:=by nlinarith
        have hmul:=mul_le_mul_of_nonneg_right hεsq (mul_nonneg hu0.le hlu)
        nlinarith
  have hpow:(20*Y:ℝ)^k=Real.exp ((k:ℝ)*Real.log (20*Y:ℝ)):=by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  have hcount':(2:ℝ)^X≤ Real.exp ((1+3*ε)*u*Real.log u) *
      (smoothCt (2^X) (2^Y):ℝ):=by
    rw [hpow] at hcount
    exact hcount.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hloss) (by positivity))
  have hmul:=mul_le_mul_of_nonneg_right hcount'
    (Real.exp_pos (-(1+3*ε)*u*Real.log u)).le
  have hcancel:Real.exp ((1+3*ε)*u*Real.log u) *
      Real.exp (-(1+3*ε)*u*Real.log u)=1:=by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    ring_nf
  calc
    _≤(Real.exp ((1+3*ε)*u*Real.log u) *
        (smoothCt (2^X) (2^Y):ℝ))*Real.exp (-(1+3*ε)*u*Real.log u):=hmul
    _=(smoothCt (2^X) (2^Y):ℝ) *
        (Real.exp ((1+3*ε)*u*Real.log u) *
          Real.exp (-(1+3*ε)*u*Real.log u)):=by ring
    _=_:=by rw [hcancel,mul_one]
end E38
end
section
namespace E38
theorem Zua {N M y:ℕ}
    (hy:1≤ y) (hsize:(2*y)^2*M≤ N):
    (bandP y).card*smoothCt M y≤(anchors N).card:=by
  classical
  let s:=(bandP y).product (Nat.smoothNumbersUpTo M (y+1))
  have hmem (pm:ℕ × ℕ) (hpm:pm∈s):
      pm.1^2*pm.2∈anchors N ∧
        maxP (pm.1^2*pm.2)=pm.1:=by
    obtain ⟨hp,hm⟩:=Finset.mem_product.mp hpm
    obtain ⟨hprange,hpprime⟩:=Finset.mem_filter.mp hp
    obtain ⟨hyp,hpy⟩:=Finset.mem_Ioc.mp hprange
    obtain ⟨hmM,hmsmooth⟩:=Nat.mem_smoothNumbersUpTo.mp hm
    obtain ⟨hm0,hmP⟩:=(Zls hy).mp hmsmooth
    have hmp:=(Zls hpprime.one_le).mpr
      ⟨hm0,hmP.trans hyp.le⟩
    have hP:=Zqm hpprime hmp
    have hnN:pm.1^2*pm.2≤ N:=
      (Nat.mul_le_mul (Nat.pow_le_pow_left hpy 2) hmM).trans hsize
    have hn2:2≤ pm.1^2*pm.2:=by
      have:=hpprime.two_le
      have:=Nat.pos_of_ne_zero hm0
      nlinarith
    exact ⟨Zlq.mpr ⟨by omega,hnN,
      hn2,by rw [hP]; exact dvd_mul_right _ _⟩,hP⟩
  have hcard:s.card≤(anchors N).card:=by
    apply Finset.card_le_card_of_injOn (fun pm:ℕ × ℕ=> pm.1^2*pm.2)
    · exact fun pm hpm=> (hmem pm hpm).1
    · intro pm hpm qn hqn heq
      dsimp only at heq
      have hpq:pm.1=qn.1:=by
        rw [← (hmem pm hpm).2,← (hmem qn hqn).2,heq]
      have hp:pm.1.Prime:=(Finset.mem_filter.mp (Finset.mem_product.mp hpm).1).2
      have hmn:pm.2=qn.2:=by
        rw [← hpq] at heq
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) heq
      exact Prod.ext hpq hmn
  simpa [s,smoothCt] using hcard
lemma Zee (X Y:ℕ):
    (2*2^Y)^2*2^X=2^(X+2*(Y+1)):=by
  rw [← pow_succ',← pow_mul,← pow_add]
  congr 1
  omega
theorem Zge:∃ Y₀:ℕ,∀ X Y:ℕ,
    Y₀≤ Y→∀ ε u:ℝ,0 < ε→ε≤1→1≤ u→(X:ℝ)=u*Y →
    4≤ε*Y→8*X≤ε*(Y:ℝ)^2 →
    Real.log (20*Y:ℝ)≤(1+ε)*Real.log u →
      (2:ℝ)^(X+Y)*Real.exp (-(1+3*ε)*u*Real.log u)/(10*Y) ≤
        ((anchors (2^(X+2*(Y+1)))).card:ℝ):=by
  obtain ⟨Y₁,hY₁⟩:=Zgg
  obtain ⟨P₀,hP₀⟩:=Filter.eventually_atTop.mp Zeu
  refine ⟨max 1 (max Y₁ P₀),?_⟩
  intro X Y hY ε u hε hε1 hu hX hεY hXY hlog
  have hY1:1≤ Y:=(le_max_left _ _).trans hY
  have hYY₁:Y₁≤ Y:=(le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hYP₀:P₀≤2^Y:=
    ((le_max_right _ _).trans ((le_max_right _ _).trans hY)).trans
      (Nat.le_of_lt (show Y < 2^Y from Nat.lt_two_pow_self))
  have hsmooth:=hY₁ X Y hYY₁ ε u hε hε1 hu hX hεY hXY hlog
  have hpool:=(hP₀ (2^Y) hYP₀).1
  have hYpos:(0:ℝ) < Y:=by exact_mod_cast (by omega:0 < Y)
  have hlog2pos:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlog2le:Real.log 2≤1:=by linarith [Real.log_two_lt_d9]
  have hpool':(2:ℝ)^Y/(10*Y)≤((bandP (2^Y)).card:ℝ):=by
    have hlogpow:Real.log ((2^Y:ℕ):ℝ)=Y*Real.log 2:=by
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [hlogpow] at hpool
    push_cast at hpool
    have hratio:(2:ℝ)^Y/(10*Y)≤((2:ℝ)^Y/(Y*Real.log 2))/10:=by
      rw [div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    exact hratio.trans hpool
  have hcount:=Zua
    (Nat.one_le_pow Y 2 (by omega)) (Zee X Y).le
  have hcountR:((bandP (2^Y)).card:ℝ)*smoothCt (2^X) (2^Y) ≤
      ((anchors (2^(X+2*(Y+1)))).card:ℝ):=by exact_mod_cast hcount
  calc
    _=((2:ℝ)^Y/(10*Y)) *
        ((2:ℝ)^X*Real.exp (-(1+3*ε)*u*Real.log u)):=by
      rw [pow_add]
      ring
    _≤((bandP (2^Y)).card:ℝ)*smoothCt (2^X) (2^Y):=
      mul_le_mul hpool' hsmooth (by positivity) (Nat.cast_nonneg _)
    _≤_:=hcountR
end E38
end
section
open Filter
open scoped Topology
namespace E38
lemma Zlb {N:ℕ} (hN:1≤ N):
    2^Zla N≤ N:=by
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hL:0≤ Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast hN)
  have hf:=Nat.floor_le (show 0≤(1/Real.log 2)*Real.log (N:ℝ) by positivity)
  change (Zla N:ℝ)≤(1/Real.log 2)*Real.log (N:ℝ) at hf
  have hm:=mul_le_mul_of_nonneg_right hf Zkj.le
  have hid:(1/Real.log 2)*Real.log (N:ℝ)*Real.log 2=Real.log (N:ℝ):=by field_simp
  rw [hid] at hm
  have hp:(0:ℝ) < (2:ℝ)^Zla N:=by positivity
  have hreal:(2:ℝ)^Zla N≤ N:=by
    apply (Real.log_le_log_iff hp hNpos).mp
    rwa [Real.log_pow]
  exact_mod_cast hreal
theorem Zf5 (Y₀:ℕ) {ε:ℝ} (hε:0 < ε):
    ∀ᶠ N:ℕ in atTop,
      Y₀≤ Zkw N∧1≤ Zkw N∧1≤ Zl7 N ∧
      4≤ε*Zkw N ∧
      8*(Zl3 N:ℝ)≤ε*(Zkw N:ℝ)^2 ∧
      Real.log (20*Zkw N:ℝ) ≤
        (1+ε)*Real.log (Zl7 N):=by
  have hYcast:Tendsto (fun N=> (Zkw N:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp Zl0
  filter_upwards [Zl0.eventually (eventually_ge_atTop (max Y₀ 1)),
    hYcast.eventually (eventually_ge_atTop (4/ε)),
    Zl9.eventually (eventually_ge_atTop (2:ℝ)),
    Zl4.eventually
      (gt_mem_nhds (by positivity:(0:ℝ) < ε/8)),
    Zky.eventually (gt_mem_nhds (by linarith:(1:ℝ) < 1+ε))]
      with N hY hεY hu hXY hlog
  have hY1:1≤ Zkw N:=(le_max_right _ _).trans hY
  have hYpos:(0:ℝ) < Zkw N:=by
    exact_mod_cast (by omega:0 < Zkw N)
  have hlogu:0 < Real.log (Zl7 N):=Real.log_pos (by linarith)
  refine ⟨(le_max_left _ _).trans hY,hY1,by linarith,?_,?_,?_⟩
  · have h:=(div_le_iff₀ hε).mp hεY
    linarith
  · have h:=(div_le_iff₀ (pow_pos hYpos 2)).mp hXY.le
    linarith
  · exact (div_le_iff₀ hlogu).mp hlog.le
noncomputable def Ze5 (ε:ℝ) (N:ℕ):ℝ:=
  (2:ℝ)^(Zl3 N+Zkw N) *
    Real.exp (-(1+3*ε)*Zl7 N*Real.log (Zl7 N)) /
      (10*Zkw N)
lemma Ze6 {N:ℕ} (hY:1≤ Zkw N) (ε:ℝ):
    0 < Ze5 ε N:=by
  have hYpos:(0:ℝ) < Zkw N:=by
    exact_mod_cast (by omega:0 < Zkw N)
  unfold Ze5
  positivity
lemma Zjt {N:ℕ} (hY:1≤ Zkw N) (ε:ℝ):
    Real.log (Ze5 ε N) =
      (Zl3 N+Zkw N:ℕ)*Real.log 2 -
        (1+3*ε)*Zl7 N*Real.log (Zl7 N) -
          Real.log (10*Zkw N:ℝ):=by
  have hYpos:(0:ℝ) < Zkw N:=by
    exact_mod_cast (by omega:0 < Zkw N)
  unfold Ze5
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_pow,Real.log_exp]
  ring
theorem Zev {ε:ℝ} (hε:0 < ε) (hε1:ε≤1):
    ∀ᶠ N:ℕ in atTop,Ze5 ε N≤((anchors N).card:ℝ):=by
  obtain ⟨Y₀,hbound⟩:=Zge
  filter_upwards [Zf5 Y₀ hε,
    Zf4,eventually_ge_atTop 1] with N hparams hpad hN
  obtain ⟨hY₀,hY1,hu,hεY,hXY,hlog⟩:=hparams
  have hY0:(Zkw N:ℝ) ≠ 0:=by
    exact_mod_cast (by omega:Zkw N ≠ 0)
  have hX:(Zl3 N:ℝ)=Zl7 N*Zkw N:=by
    rw [Zl7,div_mul_cancel₀ _ hY0]
  have h:=hbound (Zl3 N) (Zkw N) hY₀ ε (Zl7 N)
    hε hε1 hu hX hεY hXY hlog
  have hsize:2^(Zl3 N+2*(Zkw N+1))≤ N:=by
    rw [Zl3,Nat.sub_add_cancel hpad]
    exact Zlb hN
  have hmono:
      (anchors (2^(Zl3 N+2*(Zkw N+1)))).card ≤
      (anchors N).card:=by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn1,hnsize,hnbad⟩:=Zlq.mp hn
    exact Zlq.mpr ⟨hn1,hnsize.trans hsize,hnbad⟩
  exact h.trans (by exact_mod_cast hmono)
theorem Zff:∀ᶠ N:ℕ in atTop,
    (N:ℝ)/(baseN N:ℝ)^2001≤((anchors N).card:ℝ):=by
  let ε:ℝ:=1/10000
  have hε:0 < ε:=by norm_num [ε]
  have hε1:ε≤1:=by norm_num [ε]
  have hlim:=Zl2 ε
  have hgap:2000+3000*ε < (2001:ℝ):=by norm_num [ε]
  filter_upwards [Zev hε hε1,
    hlim.eventually (gt_mem_nhds hgap),
    Zl0.eventually (eventually_ge_atTop 1),
    Zkd.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_ge_atTop 1] with N hcount hcost hY hS hN
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N))
  have hcost':=(div_le_iff₀ hS).mp hcost.le
  have hlower:(N:ℝ)/(baseN N:ℝ)^2001≤ Ze5 ε N:=by
    apply (Real.log_le_log_iff (div_pos hNpos (pow_pos hSpos 2001))
      (Ze6 hY ε)).mp
    rw [Real.log_div hNpos.ne' (pow_ne_zero 2001 hSpos.ne'),Real.log_pow,
      Zjt hY ε]
    norm_num only [Nat.cast_ofNat]
    change Real.log (N:ℝ)-(Zl3 N+Zkw N:ℕ)*Real.log 2 +
      (1+3*ε)*Zl7 N*Real.log (Zl7 N) +
        Real.log (10*Zkw N:ℝ)≤2001*Real.log (baseN N:ℝ) at hcost'
    norm_num [ε] at hcost' ⊢
    linarith
  exact hlower.trans hcount
end E38
end
section
open Filter Asymptotics
open scoped Topology
namespace E38
lemma Zt8 (N:ℕ) {a b:ℕ} (hab:a≤ b):
    (N:ℝ)/(baseN N:ℝ)^b≤(N:ℝ)/(baseN N:ℝ)^a:=by
  have hS1:(1:ℝ)≤ baseN N:=by exact_mod_cast Zoi N
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos (by linarith) a)
    (pow_le_pow_right₀ hS1 hab)
lemma Zt9 (N a:ℕ):
    ((N:ℝ)/(baseN N:ℝ)^(a+1))*baseN N =
      (N:ℝ)/(baseN N:ℝ)^a:=by
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N))
  rw [pow_succ]
  field_simp
lemma Zf0 (E:ℕ):∀ᶠ N:ℕ in atTop,
    (E:ℝ)+Nat.sqrt N+2*width N≤4*N/(baseN N:ℝ)^2002:=by
  filter_upwards [Zfa 4004,
    Zf3 20,
    Zt7.eventually (eventually_ge_atTop E)] with N hpow hW hE
  have hS1:=Zoi N
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast (by omega:0 < baseN N)
  have hsmallpow:baseN N^2003≤ N:=
    (pow_le_pow_right₀ hS1 (by decide:2003≤4004)).trans hpow
  have hroot:baseN N^2002≤ Nat.sqrt N:=by
    apply Nat.le_sqrt'.mpr
    calc
      (baseN N^2002)^2=baseN N^4004:=by rw [← pow_mul]
      _≤ N:=hpow
  have hrootmul:Nat.sqrt N*baseN N^2002≤ N:=by
    calc
      _≤ Nat.sqrt N*Nat.sqrt N:=Nat.mul_le_mul_left _ hroot
      _=Nat.sqrt N^2:=(pow_two _).symm
      _≤ N:=Nat.sqrt_le' N
  have hEmul:E*baseN N^2002≤ N:=by
    calc
      _≤ baseN N*baseN N^2002:=Nat.mul_le_mul_right _ hE
      _=baseN N^2003:=by conv_rhs=> rw [pow_succ']
      _≤ N:=hsmallpow
  have hWmul:width N*baseN N^2002≤ N:=by
    calc
      _≤ baseN N*baseN N^2002:=Nat.mul_le_mul_right _ hW
      _=baseN N^2003:=by conv_rhs=> rw [pow_succ']
      _≤ N:=hsmallpow
  have hrootR:(Nat.sqrt N:ℝ)≤(N:ℝ)/(baseN N:ℝ)^2002:=by
    apply (le_div_iff₀ (pow_pos hSpos 2002)).mpr
    exact_mod_cast hrootmul
  have hER:(E:ℝ)≤(N:ℝ)/(baseN N:ℝ)^2002:=by
    apply (le_div_iff₀ (pow_pos hSpos 2002)).mpr
    exact_mod_cast hEmul
  have hWR:(width N:ℝ)≤(N:ℝ)/(baseN N:ℝ)^2002:=by
    apply (le_div_iff₀ (pow_pos hSpos 2002)).mpr
    exact_mod_cast hWmul
  rw [mul_div_assoc]
  linarith
lemma Ztz {N:ℕ} (hW:width N≤ baseN N)
    (hI:((Zia N (Zbz N) (Zlu N^110)).card:ℝ) ≤
      (N:ℝ)/(baseN N:ℝ)^2004):
    (2*width N+1:ℝ) *
      (Zia N (Zbz N) (Zlu N^110)).card ≤
      3*N/(baseN N:ℝ)^2002:=by
  have hS1:(1:ℝ)≤ baseN N:=by exact_mod_cast Zoi N
  have hWR:(width N:ℝ)≤ baseN N:=by exact_mod_cast hW
  have hcoef:(2*width N+1:ℝ)≤3*baseN N:=by linarith
  calc
    _≤(3*baseN N:ℝ)*((N:ℝ)/(baseN N:ℝ)^2004):=
      mul_le_mul hcoef hI (Nat.cast_nonneg _) (by positivity)
    _=3*((N:ℝ)/(baseN N:ℝ)^2003):=by
      rw [show 2004=2003+1 from rfl]
      have h:=Zt9 N 2003
      calc
        _=3*(((N:ℝ)/(baseN N:ℝ)^(2003+1))*baseN N):=by ring
        _=_:=by rw [h]
    _≤3*((N:ℝ)/(baseN N:ℝ)^2002):=
      mul_le_mul_of_nonneg_left (Zt8 N (by decide:2002≤2003)) (by norm_num)
    _=_:=by ring
lemma Zu0 {N:ℕ} (hW:width N≤ baseN N):
    (8*width N+4:ℝ)*N/(Zvg N+1) ≤
      12*N/(baseN N:ℝ)^2002:=by
  have hS1:(1:ℝ)≤ baseN N:=by exact_mod_cast Zoi N
  have hSpos:(0:ℝ) < baseN N:=by linarith
  have hWR:(width N:ℝ)≤ baseN N:=by exact_mod_cast hW
  have hcoef:(8*width N+4:ℝ)≤12*baseN N:=by linarith
  calc
    _≤(12*baseN N:ℝ)*N/(Zvg N+1):=by gcongr
    _≤(12*baseN N:ℝ)*N/(baseN N:ℝ)^3000:=by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hSpos 3000)
      simp only [Zvg,Nat.cast_pow]
      linarith
    _=12*((N:ℝ)/(baseN N:ℝ)^2999):=by
      rw [show 3000=2999+1 from rfl]
      have h:=Zt9 N 2999
      calc
        _=12*(((N:ℝ)/(baseN N:ℝ)^(2999+1))*baseN N):=by ring
        _=_:=by rw [h]
    _≤12*((N:ℝ)/(baseN N:ℝ)^2002):=
      mul_le_mul_of_nonneg_left (Zt8 N (by decide:2002≤2999)) (by norm_num)
    _=_:=by ring
theorem Zfz:∃ K:ℝ,0 < K∧∀ᶠ N:ℕ in atTop,
    ((Ztv N (width N)).card:ℝ) ≤
      (19/(baseN N:ℝ)+K*nearErr N)*(anchors N).card:=by
  obtain ⟨K,hK,E,hbound⟩:=Zg0
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,Zf0 E,
    Zf3 20,
    Zey,
    Zff] with N hcount hinit hW hI hA
  have hthin:=Ztz hW hI
  have hsquare:=Zu0 hW
  have hsum:((Ztv N (width N)).card:ℝ) ≤
      19*N/(baseN N:ℝ)^2002 +
        K*nearErr N*(anchors N).card:=by
    simp only [mul_div_assoc] at hcount hinit hthin hsquare ⊢
    linarith
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N))
  have hnorm:(N:ℝ)/(baseN N:ℝ)^2002 ≤
      (anchors N).card/(baseN N:ℝ):=by
    apply (le_div_iff₀ hSpos).mpr
    exact (Zt9 N 2001).le.trans hA
  calc
    _≤_:=hsum
    _≤19*((anchors N).card/(baseN N:ℝ)) +
        K*nearErr N*(anchors N).card:=by
      have hm:=mul_le_mul_of_nonneg_left hnorm (by norm_num:(0:ℝ)≤19)
      simpa only [mul_div_assoc] using add_le_add hm
        (le_refl (K*nearErr N*(anchors N).card))
    _=_:=by ring
theorem Zfe:∀ᶠ N:ℕ in atTop,
    (0:ℝ) < (anchors N).card:=by
  filter_upwards [Zff,eventually_ge_atTop 1] with N hA hN
  have hNpos:(0:ℝ) < N:=by exact_mod_cast (by omega:0 < N)
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N))
  exact (div_pos hNpos (pow_pos hSpos 2001)).trans_le hA
end E38
end
section
open Filter
open scoped Topology
namespace E38
theorem Zf1:∀ᶠ N:ℕ in atTop,
    ((Zaz N (Zix N)).card:ℝ) ≤
      8000*N/(baseN N:ℝ)^2002:=by
  obtain ⟨E,N₀,hbound⟩:=Zg3
  filter_upwards [eventually_ge_atTop N₀,Zfa 6000,
    Zf2 1,Zf0 E]
      with N hN hpow hlog hinit
  have hS1:=Zoi N
  have hS1R:(1:ℝ)≤ baseN N:=by exact_mod_cast hS1
  have hSpos:(0:ℝ) < baseN N:=by linarith
  have hH:0 < Zvg N:=pow_pos (by omega:0 < baseN N) 3000
  have hHsq:Zvg N^2≤2*N:=by
    change (baseN N^3000)^2≤2*N
    calc
      (baseN N^3000)^2=baseN N^6000:=by rw [← pow_mul]
      _≤2*N:=hpow.trans (by omega)
  have hD:1≤ Zix N:=one_le_pow₀ hS1
  have hcount:=hbound N hN (Zvg N) (Zix N) hH hHsq hD
  have hE:(E:ℝ)≤4*N/(baseN N:ℝ)^2002:=by
    have hnon:(0:ℝ)≤(Nat.sqrt N:ℝ)+2*width N:=by positivity
    linarith
  have hlog':Real.log (N:ℝ)≤ baseN N:=by simpa only [pow_one] using hlog
  have hfirst:7680*(N:ℝ)*Real.log N/Zvg N ≤
      7680*N/(baseN N:ℝ)^2002:=by
    calc
      _≤7680*(N:ℝ)*baseN N/(baseN N:ℝ)^3000:=by
        rw [Zvg,Nat.cast_pow]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog' (by positivity)) (by positivity)
      _=7680*((N:ℝ)/(baseN N:ℝ)^2999):=by
        have h:=Zt9 N 2999
        calc
          _=7680*(((N:ℝ)/(baseN N:ℝ)^(2999+1))*baseN N):=by ring
          _=_:=by rw [h]
      _≤7680*((N:ℝ)/(baseN N:ℝ)^2002):=
        mul_le_mul_of_nonneg_left (Zt8 N (by decide:2002≤2999)) (by norm_num)
      _=_:=by ring
  have hsecond:(16*Zvg N+4:ℝ)*N/Zix N ≤
      20*N/(baseN N:ℝ)^2002:=by
    have hH1:(1:ℝ)≤ Zvg N:=by
      exact_mod_cast (one_le_pow₀ hS1:1≤ baseN N^3000)
    have hcoef:(16*Zvg N+4:ℝ)≤20*Zvg N:=by linarith
    calc
      _≤(20*Zvg N:ℝ)*N/Zix N:=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N))
          (Nat.cast_nonneg _)
      _=20*((N:ℝ)/(baseN N:ℝ)^3000):=by
        rw [Zvg,Zix,Nat.cast_pow,Nat.cast_pow,
          show 6000=3000+3000 from rfl,pow_add]
        field_simp
      _≤20*((N:ℝ)/(baseN N:ℝ)^2002):=
        mul_le_mul_of_nonneg_left (Zt8 N (by decide:2002≤3000)) (by norm_num)
      _=_:=by ring
  have hnon:0≤(N:ℝ)/(baseN N:ℝ)^2002:=by positivity
  simp only [mul_div_assoc] at hcount hE hfirst hsecond ⊢
  linarith
end E38
end
section
open Filter Asymptotics
open scoped Topology
namespace E38
theorem Zfy:∃ K:ℝ,0 < K∧∀ᶠ N:ℕ in atTop,
    ((extraSet N).card:ℝ) ≤
      (8023/(baseN N:ℝ)+K*nearErr N)*(anchors N).card:=by
  obtain ⟨K,hK,hshort⟩:=Zfz
  refine ⟨K,hK,?_⟩
  filter_upwards [hshort,Zf1,
    Zfj,Zff,
    eventually_ge_atTop 1,
    Zk5.eventually (eventually_ge_atTop (2:ℝ))]
      with N hshort hlarge hruns hA hN hL
  have hB:2≤ Zkk N:=by
    have hLB:=(Zkl hN hL).1
    exact_mod_cast (show (2:ℝ)≤ Zkk N by linarith)
  have hW2:2≤ width N:=hB.trans (le_self_pow (by omega) (by decide:20 ≠ 0))
  have hH:0 < runLen N:=Nat.div_pos hW2 (by norm_num)
  have hHW:2*runLen N≤ width N+1:=by
    have h:=Nat.div_mul_le_self (width N) 2
    change runLen N*2≤ width N at h
    omega
  have hcover:((extraSet N).card:ℝ)≤(Ztv N (width N)).card +
      (Zaz N (Zix N)).card +
        2*(Zv6 N (runLen N) (Zix N)).card:=by
    exact_mod_cast Zfq
      (N:=N) (T:=Zix N) hH hHW
  have hruns':((Zv6 N (runLen N) (Zix N)).card:ℝ) ≤
      2*N/(baseN N:ℝ)^2002:=by
    apply hruns.trans
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
      (Zt8 N (by decide:2002≤2200)) (by norm_num:(0:ℝ)≤2)
  have hrest:((extraSet N).card:ℝ) ≤
      (Ztv N (width N)).card+8004*N/(baseN N:ℝ)^2002:=by
    simp only [mul_div_assoc] at hlarge hruns' ⊢
    linarith
  have hSpos:(0:ℝ) < baseN N:=by exact_mod_cast
    (lt_of_lt_of_le Nat.zero_lt_one (Zoi N))
  have hnorm:(N:ℝ)/(baseN N:ℝ)^2002 ≤
      (anchors N).card/(baseN N:ℝ):=by
    apply (le_div_iff₀ hSpos).mpr
    exact (Zt9 N 2001).le.trans hA
  calc
    _≤_:=hrest
    _≤(19/(baseN N:ℝ)+K*nearErr N)*(anchors N).card +
        8004*((anchors N).card/(baseN N:ℝ)):=by
      simpa only [mul_div_assoc] using add_le_add hshort
        (mul_le_mul_of_nonneg_left hnorm (by norm_num:(0:ℝ)≤8004))
    _=_:=by ring
theorem extra_isLittleO:
    (fun N:ℕ=> ((extraSet N).card:ℝ)) =o[atTop]
      (fun N:ℕ=> ((anchors N).card:ℝ)):=by
  obtain ⟨K,hK,hbound⟩:=Zfy
  have hzero:Tendsto (fun N:ℕ=> 8023/(baseN N:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Zt7)
  have hmajor:=hzero.add (Zni.const_mul K)
  simp only [mul_zero,add_zero] at hmajor
  have hrange:∀ᶠ N:ℕ in atTop,
      0≤((extraSet N).card:ℝ)/(anchors N).card ∧
      ((extraSet N).card:ℝ)/(anchors N).card ≤
        8023/(baseN N:ℝ)+K*nearErr N:=by
    filter_upwards [hbound,Zfe] with N hN hA
    exact ⟨div_nonneg (Nat.cast_nonneg _) hA.le,(div_le_iff₀ hA).mpr hN⟩
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [Zfe] with N hN
    exact fun h=> (hN.ne' h).elim
  · exact squeeze_zero' (hrange.mono fun _ h=> h.1) (hrange.mono fun _ h=> h.2) hmajor
end E38
end
open OMA.S_oeis_a388654
namespace E38
lemma square_iff {n:ℕ} (hn:1≤ n):
    lpf n^2∣n↔1 < n∧maxP n^2∣n:=by
  by_cases h:n=1
  · subst n
    simp [lpf]
  have h2:1 < n:=by omega
  have hm:n.primeFactors.sup id∈n.primeFactors:=by
    simpa using Finset.sup_mem_of_nonempty (f:=id) (Nat.nonempty_primeFactors.mpr h2)
  simp [lpf,maxP,max_eq_right (Nat.prime_of_mem_primeFactors hm).one_le,h2]
lemma cov (n:ℕ):InBad n↔BadPt n:=by
  constructor
  · rintro ⟨u,v,h1,h2,hu,hv,h⟩
    exact ⟨u,v,⟨hu,hv,(square_iff (Zim (v:=v) hu)).mp h⟩,h1,h2⟩
  · rintro ⟨u,v,⟨hu,hv,h⟩,h1,h2⟩
    exact ⟨u,v,h1,h2,hu,hv,(square_iff (Zim (v:=v) hu)).mpr h⟩
lemma single (n:ℕ):IsA070003 n↔Anchor n:=by
  unfold IsA070003 Anchor
  by_cases h:1≤ n
  · rw [square_iff h]
    omega
  · omega
end E38
open E38 Filter Asymptotics
theorem OMA.solution : type_of% @OMA.S_oeis_a388654.main := by
  have h1 (x:ℕ):{n:ℕ | n≤ x∧InBad n}=↑(badSet x):=by
    ext n
    simp only [Set.mem_ofPred_eq,cov,Finset.mem_coe,Zlj]
    exact ⟨fun h=> ⟨h.2.pos,h⟩,fun h=> h.2⟩
  have h2 (x:ℕ):{n:ℕ | n≤ x∧IsA070003 n}=↑(anchors x):=by
    ext n
    simp only [Set.mem_ofPred_eq,single,Finset.mem_coe,Zlq,Anchor]
    omega
  simp only [h1,h2,Set.ncard_coe_finset]
  refine extra_isLittleO.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with N
  have h:=B_split (N:ℝ)
  simp only [B,A,extra,Nat.floor_natCast] at h
  simp only [Pi.sub_apply]
  linarith
