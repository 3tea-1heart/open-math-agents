import OMAStatements.S_muller_functional_minimizer_density_positive

open OMA.S_muller_functional_minimizer_density_positive
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace MPos

abbrev X := E3

-- 本文件按上游 energy 的实际积分范围证明结论。交换项在二重积分内是非零常数，
-- 因此整个二重积分取零。剩下的单粒子能量通过最低轨道的正交投影来比较。
-- 实值 Sobolev 空间的平移和紧性论证改编自同一工作区的
-- kohn-sham-gga-ground-state-many-electron-pairs 证明。
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

abbrev L := Lp ℝ 2 (volume : Measure X)
abbrev A := Fin 3
abbrev J := PiLp 2 (fun _ : Option A => L)
abbrev val (u : J) := u none
abbrev grad (u : J) (a : A) := u (some a)
abbrev dir (a : A) : X := EuclideanSpace.single a 1
abbrev pd (φ : X → ℝ) (v : X) := fun x => fderiv ℝ φ x v

lemma ip (u v : L) : ⟪u,v⟫ = ∫ x, u x * v x := by
  simp only [L2.inner_def, Real.inner_apply]

lemma sqL (u : L) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip]; simp only [sq]

lemma ip_raw {u v : L} {f g : X → ℝ} (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    ⟪u,v⟫ = ∫ x, f x * g x := by
  rw [ip]
  exact integral_congr_ae (hu.mul hv)

lemma sq_raw {u : L} {f : X → ℝ} (hu : u =ᵐ[volume] f) : ‖u‖ ^ 2 = ∫ x, f x ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using ip_raw hu hu

lemma sqJ (u : J) : ‖u‖ ^ 2 = ‖val u‖ ^ 2 + ∑ a, ‖grad u a‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

lemma pdLp {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : X) :
    MemLp (pd φ v) 2 :=
  ((hφ.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk (continuous_const (y := v)))).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)

def WD (u d : L) (v : X) : Prop :=
  ∀ (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ),
    ⟪u, (pdLp hφ hc v).toLp _⟫ =
      -⟪d, (show MemLp φ 2 from hφ.continuous.memLp_of_hasCompactSupport hc).toLp _⟫

def good (u : J) : Prop := ∀ a, WD (val u) (grad u a) (dir a)

lemma good.add {u v : J} (hu : good u) (hv : good v) : good (u+v) := by
  intro a φ hp hc
  simp only [val,grad,PiLp.add_apply,inner_add_left]
  exact (congrArg₂ (· + ·) (hu a φ hp hc) (hv a φ hp hc)).trans (neg_add _ _).symm

lemma good.smul {u : J} (hu : good u) (t : ℝ) : good (t • u) := by
  intro a φ hp hc
  simpa only [val,grad,PiLp.smul_apply,real_inner_smul_left,mul_neg] using
    congrArg (t * ·) (hu a φ hp hc)

lemma good.sub {u v : J} (hu : good u) (hv : good v) : good (u-v) := by
  simpa [sub_eq_add_neg] using hu.add (hv.smul (-1))

section Weak
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def weak (u : ℕ → H) (v : H) := ∀ w : H, Tendsto (fun n => ⟪u n,w⟫) atTop (𝓝 ⟪v,w⟫)

set_option maxHeartbeats 900000 in
lemma weak_subseq [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {u : ℕ → H} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : H, ‖v‖ ≤ C ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ weak (u ∘ s) v := by
  let T := InnerProductSpace.toDual ℝ H
  let f := fun n => StrongDual.toWeakDual (T (u n))
  obtain ⟨l,hl,s,hs,hw⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 C
    (x := f) (fun n => by simpa [f, mem_closedBall] using hu n)
  refine ⟨T.symm l.toStrongDual, by simpa [mem_closedBall] using hl,s,hs,fun w => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply, show InnerProductSpace.toDual ℝ H = T from rfl,
    LinearIsometryEquiv.apply_symm_apply]
  exact ((WeakDual.eval_continuous w).tendsto l).comp hw

set_option maxHeartbeats 900000 in
lemma weak.map [CompleteSpace H] {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {u : ℕ → H} {v : H} (h : weak u v) (T : H →L[ℝ] G) : weak (fun n => T (u n)) (T v) := by
  intro w
  let f := (innerSL ℝ w).comp T
  have hw := h ((InnerProductSpace.toDual ℝ H).symm f)
  simp only [real_inner_comm ((InnerProductSpace.toDual ℝ H).symm f),
    ← InnerProductSpace.toDual_apply_apply (x := (InnerProductSpace.toDual ℝ H).symm f),
    LinearIsometryEquiv.apply_symm_apply] at hw
  simpa only [f, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w] using hw

lemma weak.coord {u : ℕ → J} {v : J} (h : weak u v) (i : Option A) :
    weak (fun n => u n i) (v i) := h.map (PiLp.proj 2 _ i)

lemma weak.good {u : ℕ → J} {v : J} (h : weak u v) (hu : ∀ n, MPos.good (u n)) : MPos.good v := by
  intro a φ hp hc
  apply tendsto_nhds_unique (h.coord none _)
  exact ((h.coord (some a) _).neg).congr (fun n => (hu n a φ hp hc).symm)

end Weak

open scoped Convolution

def corr (u : L) (φ : X → ℝ) : X → ℝ :=
  (fun t => u (-t)) ⋆[ContinuousLinearMap.mul ℝ ℝ] φ

lemma corr_eq (u : L) (φ : X → ℝ) (x : X) :
    corr u φ x = ∫ t, u t * φ (t+x) := by
  rw [corr, convolution_def, ← integral_neg_eq_self]
  simp [add_comm]

set_option maxHeartbeats 900000 in
lemma corr_diff (u : L) {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : X) :
    DifferentiableAt ℝ (corr u φ) x ∧ ∀ v, fderiv ℝ (corr u φ) x v = corr u (pd φ v) x := by
  have hl : LocallyIntegrable (fun t => u (-t)) :=
    ((Lp.memLp u).comp_measurePreserving (Measure.measurePreserving_neg _)).locallyIntegrable (by simp)
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hl hp x
  refine ⟨h.differentiableAt,fun v => ?_⟩
  unfold corr
  rw [h.fderiv]
  exact convolution_precompR_apply _ hl (hc.fderiv ℝ) (hp.continuous_fderiv one_ne_zero) x v

set_option maxHeartbeats 900000 in
lemma WD.corr {u d : L} {v : X} (h : WD u d v)
    {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : X) :
    MPos.corr u (pd φ v) x = -MPos.corr d φ x := by
  have hx : ContDiff ℝ 1 (fun t => φ (t+x)) := hp.comp (contDiff_id.add contDiff_const)
  have hy : HasCompactSupport (fun t => φ (t+x)) := hc.comp_homeomorph (Homeomorph.addRight x)
  have he := h _ hx hy
  rw [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _),
      ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)] at he
  simpa only [corr_eq, pd, fderiv_comp_add_right] using he

def shift (v : X) : L →ₗᵢ[ℝ] L :=
  Lp.compMeasurePreservingₗᵢ ℝ (· + v) (measurePreserving_add_right volume v)

lemma shift_ae (v : X) (u : L) : ∀ᵐ x, shift v u x = u (x+v) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma shift_ip {φ : X → ℝ} {w : L} (hw : w =ᵐ[volume] φ) (u : L) (v : X) :
    ⟪shift v u, w⟫ = corr u φ (-v) := by
  rw [ip_raw (shift_ae _ _) hw, corr_eq]
  conv_rhs => rw [← integral_add_right_eq_self _ v]
  simp

lemma shift_zero (u : L) : shift 0 u = u := by
  apply Lp.ext
  filter_upwards [shift_ae 0 u] with x hx using hx.trans (by simp)

set_option maxHeartbeats 900000 in
lemma shift_deriv {φ : X → ℝ} {w : L} (hw : w =ᵐ[volume] φ)
    (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (u : L) (v : X) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ⟪shift (r • v) u,w⟫) (-corr u (pd φ v) (-(t • v))) t := by
  simp_rw [shift_ip hw]
  obtain ⟨hd,he⟩ := corr_diff u hp hc (-(t • v))
  have hm : HasDerivAt (fun r : ℝ => -(r • v)) (-v) t := by
    simpa using! ((hasDerivAt_id' t).smul_const v).neg
  rw [← he v, ← map_neg]
  exact hd.hasFDerivAt.comp_hasDerivAt t hm

set_option maxHeartbeats 900000 in
lemma WD.bound {u d : L} {v : X} (h : WD u d v) (t : ℝ) :
    ‖shift (t • v) u - u‖ ≤ |t| * ‖d‖ := by
  let b := shift (t • v) u - u
  have hb : ∀ w : L, |⟪b,w⟫| ≤ |t| * ‖d‖ * ‖w‖ := by
    have hs : IsClosed {w : L | |⟪b,w⟫| ≤ |t| * ‖d‖ * ‖w‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro w
    apply hs.closure_subset_iff.mpr <| Set.Subset.rfl
    apply closure_mono _ (Lp.dense_hasCompactSupport_contDiff (E := X) (F := ℝ)
      (μ := volume) (p := 2) (by simp) w)
    rintro w ⟨φ,hw,hc,hp⟩
    have hp' := hp.of_le (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
    have hd (r : ℝ) : HasDerivAt (fun s => ⟪shift (s • v) u,w⟫) ⟪shift (r • v) d,w⟫ r := by
      rw [shift_ip hw d, ← neg_neg (MPos.corr d φ _), ← h.corr hp' hc]
      exact shift_deriv hw hp' hc u v r
    have hle := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := ‖d‖ * ‖w‖) (fun r _ => (hd r).hasDerivWithinAt)
      (fun r _ => by simpa using norm_inner_le_norm (𝕜 := ℝ) (shift (r • v) d) w)
      (mem_univ (0 : ℝ)) (mem_univ t)
    change |⟪b,w⟫| ≤ _
    simpa only [b,inner_sub_left,zero_smul,shift_zero,sub_zero,Real.norm_eq_abs,
      mul_comm (‖d‖ * ‖w‖),mul_assoc] using hle
  have q := hb b
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at q
  change ‖b‖ ≤ _
  nlinarith [norm_nonneg b, mul_nonneg (abs_nonneg t) (norm_nonneg d)]

set_option maxHeartbeats 900000 in
lemma of_bound {u : L} {C : ℝ} {v : X} (hu : ∀ t : ℝ, ‖shift (t • v) u - u‖ ≤ |t| * C) :
    ∃ d, ‖d‖ ≤ C ∧ WD u d v := by
  obtain ⟨t,_,ht,ht'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let q := fun n => (t n)⁻¹ • (shift (t n • v) u - u)
  have hq : ∀ n, ‖q n‖ ≤ C := by
    intro n
    rw [show q n = _ from rfl, norm_smul, Real.norm_eq_abs, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr (ht n).ne')).mpr (hu _)
  obtain ⟨d,hd,s,hs,hw⟩ := weak_subseq hq
  refine ⟨d,hd,fun φ hp hc => ?_⟩
  have hp2 : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  have h0 := (shift_deriv hp2.coeFn_toLp hp hc u v 0).tendsto_slope_zero
  have hh : Tendsto (t ∘ s) atTop (𝓝[≠] 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht'
      (Eventually.of_forall fun i => (ht i).ne')).comp hs.tendsto_atTop
  have h1 := h0.comp hh
  simp only [Function.comp_def,zero_add,zero_smul,neg_zero,shift_zero,smul_eq_mul,
    corr_eq,add_zero] at h1
  have h2 := hw (hp2.toLp _)
  simp only [Function.comp_def,q,real_inner_smul_left,inner_sub_left] at h2
  rw [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)]
  simpa only [neg_neg] using congrArg Neg.neg (tendsto_nhds_unique h1 h2)

lemma mkJ {f : L} {C : A → ℝ} (h : ∀ a, ∀ t : ℝ, ‖shift (t • dir a) f - f‖ ≤ |t| * C a) :
    ∃ u, good u ∧ val u = f ∧ ∀ a, ‖grad u a‖ ≤ C a := by
  choose d hd hwd using fun a => of_bound (h a)
  exact ⟨WithLp.toLp 2 (fun i => Option.elim i f d), hwd, rfl, hd⟩

set_option maxHeartbeats 900000 in
lemma shift_sum (f : L) {ι : Type} (s : Finset ι) (v : ι → X) :
    ‖shift (∑ i ∈ s, v i) f - f‖ ≤ ∑ i ∈ s, ‖shift (v i) f - f‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shift_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    let b := ∑ j ∈ s, v j
    have e : shift (v i + b) f = shift b (shift (v i) f) := by
      apply Lp.ext
      filter_upwards [shift_ae (v i + b) f, shift_ae b (shift (v i) f),
        (measurePreserving_add_right volume b).quasiMeasurePreserving.ae (shift_ae (v i) f)]
        with x h1 h2 h3
      rw [h1,h2,h3]
      simp [add_assoc,add_comm (v i) b]
    rw [e]
    refine (show ‖shift b (shift (v i) f) - f‖ ≤ ‖shift b (shift (v i) f) - shift b f‖ + ‖shift b f - f‖ from by simpa only [dist_eq_norm] using dist_triangle (shift b (shift (v i) f)) (shift b f) f).trans (add_le_add ?_ ih)
    rw [← map_sub, LinearIsometry.norm_map]

set_option maxHeartbeats 900000 in
lemma shift_bound {u : J} (hu : good u) (v : X) :
    ‖shift v (val u) - val u‖ ≤ 3 * ‖v‖ * ‖u‖ := by
  have h : ∑ a, v a • dir a = v := by
    ext i
    simp [dir,Pi.single_apply]
  have h1 := shift_sum (val u) Finset.univ (fun a => v a • dir a)
  rw [h] at h1
  refine h1.trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * ‖u‖) ?_).trans ?_)
  · intro a _
    exact ((hu a).bound (v a)).trans (mul_le_mul
      (PiLp.norm_apply_le v a) (PiLp.norm_apply_le u (some a)) (norm_nonneg _) (norm_nonneg _))
  · simp [A, mul_assoc]

set_option maxHeartbeats 900000 in
lemma good.zeroVal {u : J} (hu : good u) (hz : val u = 0) : u = 0 := by
  apply PiLp.ext
  intro i
  cases i with
  | none => exact hz
  | some a =>
    apply Lp.ext
    have h1 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp (grad u a)).locallyIntegrable (by norm_num)) (fun φ hp hc => by
        have hx := hu a φ (hp.of_le (by simp)) hc
        rw [hz,inner_zero_left, ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)] at hx
        simpa only [smul_eq_mul, mul_comm (φ _)] using neg_eq_zero.mp hx.symm)
    exact EventuallyEq.trans h1 (Lp.coeFn_zero ℝ 2 volume).symm

lemma good_eq {u v : J} (hu : good u) (hv : good v) (he : val u = val v) : u = v :=
  sub_eq_zero.mp ((hu.sub hv).zeroVal (sub_eq_zero.mpr he))

set_option maxHeartbeats 900000 in
lemma smoothJ {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ u : J, good u ∧ val u =ᵐ[volume] φ ∧ ∀ a, grad u a =ᵐ[volume] pd φ (dir a) := by
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  let u : J := WithLp.toLp 2 fun i => Option.elim i (hφ.toLp _) (fun a => (pdLp hp hc (dir a)).toLp _)
  have he : val u =ᵐ[volume] φ := hφ.coeFn_toLp
  have hg : ∀ a, grad u a =ᵐ[volume] pd φ (dir a) := fun a => (pdLp hp hc (dir a)).coeFn_toLp
  refine ⟨u,?_,he,hg⟩
  intro a ψ hψ hψc
  have hψ2 : MemLp ψ 2 := hψ.continuous.memLp_of_hasCompactSupport hψc
  rw [ip_raw he (MemLp.coeFn_toLp _),ip_raw (hg a) (MemLp.coeFn_toLp _)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((pdLp hp hc _).integrable_mul hψ2) (hφ.integrable_mul (pdLp hψ hψc _))
    (hφ.integrable_mul hψ2) (fun x _ => hp.differentiable one_ne_zero x)
    (fun x _ => hψ.differentiable one_ne_zero x)

lemma test_grad {u : J} (hu : good u) {φ : X → ℝ} (hp : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hφ : val u =ᵐ[volume] φ) (a : A) :
    grad u a =ᵐ[volume] pd φ (dir a) := by
  obtain ⟨w,hw,he,hg⟩ := smoothJ hp hc
  rw [good_eq hu hw (Lp.ext (hφ.trans he.symm))]; exact hg a

def tests : Submodule ℝ J where
  carrier := {u | good u ∧ ∃ φ : X → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ val u =ᵐ[volume] φ}
  zero_mem' := by
    refine ⟨fun a φ _ _ => by simp [val,grad],0,contDiff_const,(by simp [HasCompactSupport]),
      Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro u v ⟨hu,f,hf,hc,he⟩ ⟨hv,g,hg,hd,he'⟩
    exact ⟨hu.add hv,f+g,hf.add hg,hc.add hd,(Lp.coeFn_add ..).trans (he.add he')⟩
  smul_mem' := by
    rintro t u ⟨hu,f,hf,hc,he⟩
    have hs : HasCompactSupport (t • f) := (show HasCompactSupport ((fun _ : X => t) • f)
      from hc.smul_left)
    exact ⟨hu.smul t,t • f, contDiff_const.smul hf,hs,
      (Lp.coeFn_smul ..).trans (he.const_smul t)⟩

lemma closure_good {u : J} (hu : u ∈ tests.topologicalClosure) : good u := by
  obtain ⟨f,hf,hl⟩ := mem_closure_iff_seq_limit.mp (show u ∈ closure (tests : Set J) from hu)
  apply weak.good (u := f) _ (fun n => (hf n).1)
  exact fun w => hl.inner tendsto_const_nhds

set_option maxHeartbeats 900000 in
lemma max_aux {f g : ℝ → ℝ} {d : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0) (hm : ∀ t, f t ≤ f 0) : d ≤ 0 := by
  have hmax : IsLocalMax f 0 := Eventually.of_forall hm
  have hd : deriv f = g := funext fun t => (h t).deriv
  have he : deriv (deriv f) 0 = d := by rw [hd,hg.deriv]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos (he.trans_gt hp) hmax.deriv_eq_zero (h 0).continuousAt
  have heq : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hmin] with t ht using le_antisymm (hm t) ht
  have h0 := heq.deriv.deriv_eq
  simp [he] at h0
  linarith

-- 正交于测试函数图像的元素满足分布方程 Δu = u。与平移后的测试函数配对，再用最大值原理。
set_option maxHeartbeats 900000 in
lemma orth_test {u : J} (hu : good u) (ho : ∀ v ∈ tests, ⟪u,v⟫ = 0)
    {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    corr (val u) φ 0 ≤ 0 := by
  let F := corr (val u) φ
  let G := fun a => corr (grad u a) φ
  have hF (x : X) := corr_diff (val u) hp hc x
  have hG (a : A) (x : X) := corr_diff (grad u a) hp hc x
  have ho' (x : X) : F x + ∑ a, fderiv ℝ (G a) x (dir a) = 0 := by
    have hx : ContDiff ℝ 1 (fun t => φ (t+x)) := hp.comp (contDiff_id.add contDiff_const)
    have hy : HasCompactSupport (fun t => φ (t+x)) := hc.comp_homeomorph (Homeomorph.addRight x)
    obtain ⟨w,hw,he,hg⟩ := smoothJ hx hy
    have e := ho w ⟨hw,_,hx,hy,he⟩
    rw [PiLp.inner_apply, Fintype.sum_option] at e
    change ⟪val u,val w⟫ + ∑ a, ⟪grad u a, grad w a⟫ = 0 at e
    have ea (a : A) : fderiv ℝ (G a) x (dir a) = ⟪grad u a,grad w a⟫ := by
      rw [(hG a x).2, corr_eq,ip_raw (EventuallyEq.refl _ _) (hg a)]
      simp [pd,fderiv_comp_add_right]
    simp_rw [ea]
    rwa [show F x = ⟪val u,val w⟫ from (corr_eq ..).trans
      (ip_raw (EventuallyEq.refl _ _) he).symm]
  by_contra! hp0
  let ε := F 0 / 12
  have ep : 0 < ε := div_pos hp0 (by norm_num)
  let B := fun x => F x - ε * ‖x‖ ^ 2
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).1.continuousAt
  have cb : Continuous B := by unfold B; fun_prop
  have hφ : MemLp φ 2 := hp.continuous.memLp_of_hasCompactSupport hc
  let M := ‖val u‖ * ‖hφ.toLp _‖
  have hf (x : X) : F x ≤ M := by
    have k := real_inner_le_norm (shift (-x) (val u)) (hφ.toLp _)
    rw [shift_ip hφ.coeFn_toLp,neg_neg,LinearIsometry.norm_map] at k
    exact k
  obtain ⟨x,hx⟩ := cb.exists_forall_ge' 0 (by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := X)).eventually
      (eventually_ge_atTop (max 1 (M / ε)))] with y hy
    have hy1 := (le_max_left ..).trans hy
    have hy2 := (div_le_iff₀ ep).mp ((le_max_right ..).trans hy)
    change 0 < F 0 at hp0
    simp only [B,norm_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,sub_zero]
    nlinarith [hf y,mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖ ^ 2 by nlinarith) ep.le])
  have h2 (a : A) : -fderiv ℝ (G a) x (dir a) ≤ 2*ε := by
    let v := dir a
    have hv (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)
    have df (t : ℝ) : HasDerivAt (fun r : ℝ => F (x + r • v)) (-G a (x + t • v)) t := by
      rw [show -G a (x+t • v) = fderiv ℝ F (x+t • v) v from
        (((hF _).2 v).trans ((hu a).corr hp hc _)).symm]
      exact (hF _).1.hasFDerivAt.comp_hasDerivAt t (hv t)
    have dg : HasDerivAt (fun r : ℝ => G a (x + r • v)) (fderiv ℝ (G a) x v) 0 := by
      simpa only [zero_smul,add_zero] using! (hG a (x + (0:ℝ) • v)).1.hasFDerivAt.comp_hasDerivAt 0 (hv 0)
    have hq := max_aux (f := fun t : ℝ => B (x+t • v))
      (g := fun t : ℝ => -G a (x+t • v) - ε * (2 * ⟪x+t • v,v⟫))
      (fun t => (df t).sub ((hv t).norm_sq.const_mul ε))
      (dg.neg.sub ((((hv 0).inner ℝ (hasDerivAt_const (0:ℝ) v)).const_mul 2).const_mul ε))
      (fun t => by simpa using hx (x+t • v))
    simp only [inner_zero_right,add_zero,real_inner_self_eq_norm_sq,
      show ‖v‖ = 1 by simp [v,dir]] at hq
    change -fderiv ℝ (G a) x v ≤ _
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h2 a)
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    A,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
  have h0 := hx 0
  simp [B] at h0
  have e0 : ε * 12 = F 0 := by unfold ε; ring
  linarith [ho' x,mul_nonneg ep.le (sq_nonneg ‖x‖)]

set_option maxHeartbeats 900000 in
lemma dense_test {u : J} (hu : good u) : u ∈ tests.topologicalClosure := by
  let S := tests.topologicalClosure
  have hw := S.starProjection_apply_mem u
  let y := u - S.starProjection u
  have hy : good y := hu.sub (closure_good hw)
  have ho : ∀ v ∈ tests, ⟪y,v⟫ = 0 := fun v hv =>
    S.inner_left_of_mem_orthogonal (tests.le_topologicalClosure hv)
      (Submodule.sub_starProjection_mem_orthogonal u)
  have hz : val y = 0 := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp _).locallyIntegrable (by simp))
    intro φ hp hc
    have k : ContDiff ℝ 1 φ := hp.of_le (by simp)
    have l := orth_test hy ho k hc
    have r := orth_test hy ho k.neg hc.neg
    simp only [corr_eq,add_zero,Pi.neg_apply,mul_neg,integral_neg] at r l
    simpa only [smul_eq_mul,mul_comm (φ _)] using le_antisymm l (neg_nonpos.mp r)
  exact (sub_eq_zero.mp (hy.zeroVal hz)).symm ▸ hw

def sobC := SNormLESNormFDerivOfEqConst ℝ (volume : Measure X) 2

set_option maxHeartbeats 900000 in
lemma sob_test {u : J} (hu : u ∈ tests) :
    eLpNorm (val u) 6 volume ≤ (sobC : ℝ≥0∞) * (3 * ‖u‖ₑ) := by
  obtain ⟨gu,φ,hp,hc,he⟩ := hu
  have hl := eLpNorm_le_eLpNorm_fderiv_of_eq volume hp hc (p := 2) (p' := 6)
    (by norm_num) (by norm_num [X,E3]) (by norm_num [X,E3])
  norm_num only [ENNReal.coe_ofNat,NNReal.coe_ofNat] at hl
  rw [eLpNorm_congr_ae he]
  apply hl.trans
  refine mul_le_mul_right ?_ _
  let F := fun a => fun x => ‖pd φ (dir a) x‖
  have hm (a) : AEStronglyMeasurable (F a) :=
    (pdLp hp hc (dir a)).aestronglyMeasurable.norm
  apply le_trans _ ((eLpNorm_sum_le (s := Finset.univ) (fun a _ => hm a)
    (show 1 ≤ (2:ℝ≥0∞) by norm_num)).trans ?_)
  · refine eLpNorm_mono fun x => ?_
    rw [Finset.sum_apply,Real.norm_of_nonneg (Finset.sum_nonneg (by intros; exact norm_nonneg _))]
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun v => ?_)
    have hv : ∑ a, v a • dir a = v := by ext i; simp [dir,Pi.single_apply]
    conv_lhs => rw [← hv,map_sum]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [map_smul,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v a) (norm_nonneg _)
  · refine (Finset.sum_le_card_nsmul _ _ ‖u‖ₑ ?_).trans (by simp [A])
    intro a _
    unfold F
    rw [eLpNorm_norm, ← eLpNorm_congr_ae (test_grad gu hp hc he a), ← Lp.enorm_def]
    exact PiLp.enorm_apply_le u (some a)

set_option maxHeartbeats 900000 in
lemma sob_uniform (B : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u, good u → ‖u‖ ≤ B → eLpNorm (val u) 6 volume ≤ C := by
  refine ⟨(sobC : ℝ≥0∞) * (3 * ENNReal.ofReal (B+1)),by finiteness,fun u gu hu => ?_⟩
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (tests : Set J) from dense_test gu)
  have ht' : Tendsto (fun n => val (f n)) atTop (𝓝 (val u)) :=
    ((PiLp.continuous_apply 2 _ none).tendsto u).comp ht
  refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp ht')
    (fun n => Lp.aestronglyMeasurable _)
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖u‖ < B+1 by linarith))] with n hn
  refine (sob_test (hf n)).trans ?_
  rw [← ofReal_norm]
  gcongr

set_option maxHeartbeats 900000 in
lemma fourth_uniform (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, good u → ‖u‖ ≤ B →
      ∃ w : L, w =ᵐ[volume] (fun x => val u x ^ 2) ∧ ‖w‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := sob_uniform B
  let M := ENNReal.ofReal B + D ^ (3 : ℕ)
  have hm : M ≠ ∞ := by unfold M; finiteness
  refine ⟨M.toReal + 1,by positivity,fun u gu hu => ?_⟩
  have he : eLpNorm (fun x => val u x ^ 2) 2 volume ≤ M := by
    have h := (Lp.aestronglyMeasurable (val u)).norm
    have h3 : AEStronglyMeasurable (fun x => ‖val u x‖ ^ 3) := (h.aemeasurable.pow_const _).aestronglyMeasurable
    refine le_trans ?_ ((eLpNorm_add_le h h3 (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans ?_)
    · apply eLpNorm_mono
      intro x
      simp only [Pi.add_apply,norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ ‖val u x‖ + ‖val u x‖ ^ 3)]
      nlinarith [mul_nonneg (norm_nonneg (val u x)) (sq_nonneg (‖val u x‖ - 1)), sq_nonneg (val u x)]
    · have e := eLpNorm_norm_rpow (p := 2) (μ := volume) (val u) (by norm_num : 0 < (3 : ℝ))
      norm_num [show (3 : ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast, ENNReal.rpow_natCast] at e
      rw [eLpNorm_norm,← Lp.enorm_def, ← ofReal_norm]
      simp only [Real.norm_eq_abs,e]
      exact add_le_add (ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le u none).trans hu))
        (pow_le_pow_left₀ (by positivity) (hd u gu hu) 3)
  have h2 : MemLp (fun x => val u x ^ 2) 2 :=
    ⟨((Lp.aestronglyMeasurable _).aemeasurable.pow_const _).aestronglyMeasurable, he.trans_lt (lt_top_iff_ne_top.mpr hm)⟩
  exact ⟨h2.toLp _, h2.coeFn_toLp, by
    rw [Lp.norm_def,eLpNorm_congr_ae h2.coeFn_toLp]
    exact (ENNReal.toReal_mono hm he).trans (by linarith)⟩

set_option maxHeartbeats 900000 in
lemma diff_sq (f : L) (v : X) :
    Integrable (fun x => (f (x+v) - f x)^2) ∧
    (∫ x, (f (x+v) - f x)^2) = ‖shift v f - f‖^2 := by
  have e : (shift v f - f : L) =ᵐ[volume] (fun x => f (x+v)-f x) :=
    by filter_upwards [Lp.coeFn_sub (shift v f) f,shift_ae v f] with x hx hy using hx.trans (congrArg (· - f x) hy)
  exact ⟨((Lp.memLp _).ae_eq e).integrable_sq, (sq_raw e).symm⟩

lemma sq_meas {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => f x ^ 2) μ :=
  (h.aemeasurable.pow_const _).aestronglyMeasurable

-- 若最低轨道 u 非负，则 |n u - φ| - n u 在 φ = 1 的球内收敛到下述符号函数。
-- 一致的梯度界将平移造成的符号变化量控制在位移的平方量级。
def flipSign (u : L) (x : X) : ℝ := if 0 < u x then -1 else 1

lemma flip_meas (u : L) : Measurable (flipSign u) :=
  Measurable.ite (measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable)
    measurable_const measurable_const

lemma flip_bound (u : L) (x y : X) : |flipSign u x - flipSign u y| ≤ 2 := by
  unfold flipSign
  split <;> split <;> norm_num

set_option maxHeartbeats 900000 in
lemma flat {F : ℝ → ℝ} {C : ℝ} (hz : F 0 = 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, F t ≤ F s + C * (t-s)^2) :
    F 1 ≤ 0 := by
  by_contra! hf
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C / F 1))
  have hn' : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hp : C < (n:ℝ) * F 1 := (div_lt_iff₀ hf).mp ((le_max_right ..).trans_lt hn)
  have hm (k : ℕ) (hk : k ≤ n) : (k:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have hb (k : ℕ) (hk : k ≤ n) : F (k/n) ≤ (k:ℝ) * (C / (n:ℝ)^2) := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      refine (h _ (hm k hk') _ (hm _ hk)).trans ((add_le_add_left (ih hk') _).trans_eq ?_)
      push_cast
      field_simp
      ring
  have hh := hb n le_rfl
  rw [div_self hn'.ne'] at hh
  field_simp at hh
  nlinarith

set_option maxHeartbeats 900000 in
lemma local_jump (u : L) (v : X) (r : ℝ) (hr : 0 < r)
    (seq : ℝ → ℕ → J)
    (bounds : ∀ R > 0, ∃ B : ℝ, ∀ n, good (seq R n) ∧ ‖seq R n‖ ≤ B ∧
      ∀ᵐ x, ‖x‖ ≤ R → |val (seq R n) x| ≤ 1 ∧
        Tendsto (fun k => val (seq R k) x) atTop (𝓝 (flipSign u x))) :
    ∀ᵐ x ∂volume.restrict (ball (0:X) r), flipSign u (x+v) = flipSign u x := by
  let R := r + ‖v‖
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨B,hB⟩ := bounds R hR
  let b := ball (0:X) r
  let μ := volume.restrict b
  let : IsFiniteMeasure μ := ⟨by rw [show μ = volume.restrict b from rfl, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let g := fun t : ℝ => fun x => flipSign u (x+t • v)
  have gm (t) : Measurable (g t) := (flip_meas u).comp (by fun_prop)
  have gi (t s) : Integrable (fun x => |g t x - g s x|) μ :=
    (integrable_const (2:ℝ)).mono' ((gm t).sub (gm s)).abs.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_abs]; exact flip_bound ..)
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∀ᵐ x ∂μ, (∀ n, |val (seq R n) (x+t • v)| ≤ 1) ∧
        Tendsto (fun k => val (seq R k) (x+t • v)) atTop (𝓝 (g t x)) := by
    have hall := ae_all_iff.mpr fun n => (hB n).2.2
    filter_upwards [ae_restrict_mem (show MeasurableSet b from measurableSet_ball),
      ae_restrict_of_ae ((measurePreserving_add_right volume (t • v)).quasiMeasurePreserving.ae hall)]
      with x hx hall'
    have hx' : ‖x+t • v‖ ≤ R := by
      refine (norm_add_le _ _).trans (add_le_add (mem_ball_zero_iff.mp hx).le ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    exact ⟨fun n => (hall' n hx').1,(hall' 0 hx').2⟩
  let F := fun t => ∫ x, |g t x - g 0 x| ∂μ
  have hf : F 1 ≤ 0 := by
    apply flat (C := (3*‖v‖*B)^2) (by simp [F])
    intro s hs t ht
    let f := fun n => val (seq R n)
    let d := fun n => fun x => (f n (x+t • v) - f n (x+s • v))^2
    have hl : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 (∫ x, (g t x - g s x)^2 ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ)) ?_ (integrable_const _) ?_ ?_
      · intro n
        exact (show Measurable (d n) from
          (((Lp.stronglyMeasurable (f n)).measurable.comp (by fun_prop : Measurable fun x => x + t • v)).sub
           ((Lp.stronglyMeasurable (f n)).measurable.comp (by fun_prop : Measurable fun x => x + s • v))).pow_const _).aestronglyMeasurable
      · intro n
        filter_upwards [hn t ht,hn s hs] with x hx hy
        unfold d f
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hx.1 n) (hy.1 n))) 2).trans (by norm_num)
      · filter_upwards [hn t ht,hn s hs] with x hx hy using (hx.2.sub hy.2).pow 2
    have hle : (∫ x, (g t x - g s x)^2 ∂μ) ≤ (3*‖v‖*B)^2 * (t-s)^2 := by
      apply le_of_tendsto hl
      filter_upwards with n
      let w := (t-s) • v
      have hi := (diff_sq (f n) w).1
      have e : d n = (fun x => (f n (x+w) - f n x)^2) ∘ (· + s • v) := by
        ext x
        simp [d,w,sub_smul,add_assoc,add_comm,add_left_comm]
      rw [e]
      refine (setIntegral_le_integral
        ((measurePreserving_add_right volume (s • v)).integrable_comp_of_integrable hi)
        (ae_of_all _ fun _ => sq_nonneg _)).trans ?_
      rw [Function.comp_def,integral_add_right_eq_self (fun x => (f n (x+w) - f n x)^2) (s • v),(diff_sq _ _).2]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((shift_bound (hB n).1 w).trans
        (mul_le_mul_of_nonneg_left (hB n).2.1 (by positivity))) 2).trans_eq ?_
      rw [show w = _ from rfl,norm_smul,Real.norm_eq_abs]
      simp only [mul_pow,sq_abs]
      ring
    have ig : Integrable (fun x => (g t x - g s x)^2) μ :=
      (integrable_const (4:ℝ)).mono' (((gm t).sub (gm s)).pow_const _).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (flip_bound ..) 2).trans (by norm_num))
    refine le_trans ?_ (add_le_add_right hle (F s))
    unfold F
    rw [← integral_add (gi s 0) ig]
    apply integral_mono (gi t 0) ((gi s 0).add ig)
    intro x
    refine (abs_sub_le (g t x) (g s x) (g 0 x)).trans ?_
    simp only [Pi.add_apply]
    rw [add_comm]
    apply add_le_add_right
    unfold g flipSign
    split <;> split <;> norm_num
  have he := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) (gi 1 0)).mp
    (le_antisymm hf (integral_nonneg fun _ => abs_nonneg _))
  filter_upwards [he] with x hx
  simpa [g,sub_eq_zero] using hx

set_option maxHeartbeats 900000 in
lemma flip_pos {u : L} (h0 : 0 < ‖u‖) (hn : ∀ᵐ x, 0 ≤ u x)
    (seq : ℝ → ℕ → J)
    (bounds : ∀ R > 0, ∃ B : ℝ, ∀ n, good (seq R n) ∧ ‖seq R n‖ ≤ B ∧
      ∀ᵐ x, ‖x‖ ≤ R → |val (seq R n) x| ≤ 1 ∧
        Tendsto (fun k => val (seq R k) x) atTop (𝓝 (flipSign u x))) :
    ∀ᵐ x, 0 < u x := by
  have he (v : X) : ∀ᵐ x, flipSign u (x+v) = flipSign u x := by
    have hh (n : ℕ) := (ae_restrict_iff' measurableSet_ball).mp
      (local_jump u v (n+1) (by positivity) seq bounds)
    filter_upwards [ae_all_iff.mpr hh] with x hx
    obtain ⟨n,hn'⟩ := exists_nat_gt ‖x‖
    exact hx n (mem_ball_zero_iff.mpr (by linarith))
  have hx : ∀ᵐ x, ∀ᵐ v, flipSign u (x+v) = flipSign u x := by
    apply (Measure.ae_ae_comm (p := fun v x => flipSign u (x+v) = flipSign u x) ?_).mp
    · exact ae_of_all _ he
    exact measurableSet_eq_fun ((flip_meas u).comp (measurable_snd.add measurable_fst))
      ((flip_meas u).comp measurable_snd)
  obtain ⟨x,hx',hx0⟩ : ∃ x, (∀ᵐ v, flipSign u (x+v) = flipSign u x) ∧ 0 < u x := by
    by_contra! hn'
    have hu : u = 0 := by
      apply Lp.ext
      filter_upwards [hx,hn,Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x h k e
      exact (le_antisymm (hn' x h) k).trans e.symm
    simp [hu] at h0
  filter_upwards [(measurePreserving_add_left volume (-x)).quasiMeasurePreserving.ae hx'] with y hy
  by_contra h
  norm_num [flipSign,hx0,h] at hy

def W {m : ℕ} (z : Fin m → ℝ) (R : Fin m → X) (x : X) :=
  ∑ k, (2*z k)/dist x (R k)

set_option maxHeartbeats 900000 in
lemma cut2 (r : ℝ) (p : X) :
    MemLp ((ball p r).indicator (fun x => (dist x p)⁻¹)) 2 := by
  have hh : MemLp ((ball (0:X) r).indicator (fun x => ‖x‖⁻¹)) 2 := by
    rw [memLp_indicator_iff_restrict measurableSet_ball,
      memLp_two_iff_integrable_sq (by fun_prop)]
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by norm_num [X,E3]) (by norm_num [X,E3]) _ (by fun_prop)
    filter_upwards with x
    simp [Real.rpow_neg (norm_nonneg x), inv_pow]
  convert hh.comp_measurePreserving (measurePreserving_add_right volume (-p)) using 1
  ext x
  simp [indicator,mem_ball,dist_eq_norm,sub_eq_add_neg]

structure Well (V : X → ℝ) : Prop where
  meas : Measurable V
  nn : ∀ x, 0 ≤ V x
  cut : ∀ δ > 0, ∃ w : L, ∀ᵐ x, |V x - w x| ≤ δ

set_option maxHeartbeats 900000 in
lemma well {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) (R : Fin m → X) :
    Well (W z R) := by
  refine ⟨by unfold W; fun_prop, fun x => Finset.sum_nonneg fun i _ =>
    div_nonneg (by have := hz i; positivity) dist_nonneg,fun δ hd => ?_⟩
  let r := (∑ i, 2*z i)/δ + 1
  have hZ : 0 ≤ ∑ i, 2*z i := Finset.sum_nonneg fun i _ => by have := hz i; positivity
  have hr : 0 < r := by unfold r; positivity
  let w := fun x => ∑ i, (2*z i) * (ball (R i) r).indicator (fun y => (dist y (R i))⁻¹) x
  have hw : MemLp w 2 := memLp_finsetSum _ fun i _ => (cut2 r _).const_mul _
  refine ⟨hw.toLp _,?_⟩
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx,W,show w x = _ from rfl,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun i => 2*z i/r) (fun i _ => ?_)).trans ?_)
  · have hi : 0 ≤ 2*z i := by have := hz i; positivity
    by_cases h : x ∈ ball (R i) r
    · rw [indicator_of_mem h,← div_eq_mul_inv,sub_self,abs_zero]
      exact div_nonneg hi hr.le
    rw [indicator_of_notMem h,mul_zero,sub_zero,abs_of_nonneg (div_nonneg hi dist_nonneg)]
    exact div_le_div_of_nonneg_left hi hr (le_of_not_gt h)
  · rw [← Finset.sum_div,div_le_iff₀ hr]
    unfold r
    field_simp
    linarith

def P (V : X → ℝ) (u : J) := ∫ x, V x * val u x ^ 2

set_option maxHeartbeats 900000 in
lemma Well.int {V} (hV : Well V) {u : J} (hu : good u) :
    Integrable fun x => V x * val u x ^ 2 := by
  obtain ⟨C,_,hC⟩ := fourth_uniform ‖u‖
  obtain ⟨f,hf,_⟩ := hC u hu le_rfl
  obtain ⟨w,hw⟩ := hV.cut 1 one_pos
  refine (((Lp.memLp w).integrable_mul (Lp.memLp f)).abs.add (Lp.memLp (val u)).integrable_sq).mono'
    (hV.meas.aestronglyMeasurable.mul (sq_meas (Lp.aestronglyMeasurable _))) ?_
  filter_upwards [hf,hw] with x hx hy
  simp only [Pi.add_apply,Pi.mul_apply,hx,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (val u x))]
  have hh : |V x| ≤ |w x| + 1 := by linarith [abs_sub_abs_le_abs_sub (V x) (w x)]
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (val u x))]

variable {V : X → ℝ}

lemma P_nn (hV : Well V) (u : J) : 0 ≤ P V u :=
  integral_nonneg fun x => mul_nonneg (hV.nn _) (sq_nonneg _)

set_option maxHeartbeats 900000 in
lemma P_scale (u : J) (V : X → ℝ) (t : ℝ) : P V (t • u) = t^2 * P V u := by
  unfold P
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul t (val u)] with x hx
  simp only [val,PiLp.smul_apply] at *
  rw [hx,Pi.smul_apply,smul_eq_mul]
  ring


-- 从单粒子二次型中减去最低特征值乘以质量。
def Q (V : X → ℝ) (l : ℝ) (u : J) := ‖u‖^2 - (1+l)*‖val u‖^2 - P V u

lemma Q_scale (V : X → ℝ) (l t : ℝ) (u : J) : Q V l (t • u) = t^2 * Q V l u := by
  simp only [Q,val,PiLp.smul_apply,P_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

set_option maxHeartbeats 900000 in
lemma Q_para {V} (hV : Well V) (l : ℝ) {u w} (hu : good u) (hw : good w) :
    Q V l (u+w) + Q V l (u-w) = 2 * (Q V l u + Q V l w) := by
  have ep : P V (u+w) + P V (u-w) = 2 * (P V u + P V w) := by
    unfold P
    rw [← integral_add (hV.int (hu.add hw)) (hV.int (hu.sub hw)),
      ← integral_add (hV.int hu) (hV.int hw),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (val u) (val w), Lp.coeFn_sub (val u) (val w)] with x hx hy
    rw [show val (u+w) = val u + val w from rfl,show val (u-w) = val u - val w from rfl,hx,hy,
      Pi.add_apply,Pi.sub_apply]
    ring
  unfold Q
  rw [show val (u+w) = val u + val w from rfl,show val (u-w) = val u - val w from rfl]
  linear_combination parallelogram_law_with_norm ℝ u w -
    (1+l) * parallelogram_law_with_norm ℝ (val u) (val w) - ep

set_option maxHeartbeats 900000 in
lemma absJ {u} (hu : good u) (V : X → ℝ) (l : ℝ) :
    ∃ w, good w ∧ (∀ᵐ x, val w x = |val u x|) ∧ Q V l w ≤ Q V l u := by
  let f := ((Lp.memLp (val u)).norm).toLp _
  have ef : ∀ᵐ x, f x = |val u x| := by
    exact ((Lp.memLp (val u)).norm).coeFn_toLp
  have hf (a : A) (t : ℝ) : ‖shift (t • dir a) f - f‖ ≤ |t| * ‖grad u a‖ := by
    let v := t • dir a
    refine le_trans ?_ ((hu a).bound t)
    have hi : ‖shift v f - f‖ ^ 2 ≤ ‖shift v (val u) - val u‖ ^ 2 := by
      rw [← (diff_sq f v).2,← (diff_sq (val u) v).2]
      apply integral_mono_ae (diff_sq f v).1 (diff_sq (val u) v).1
      filter_upwards [ef,(measurePreserving_add_right volume v).quasiMeasurePreserving.ae ef]
        with x hx hy
      rw [hx,hy,← sq_abs,← sq_abs (val u (x+v)-val u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le ..) 2
    exact le_of_sq_le_sq hi (norm_nonneg _)
  obtain ⟨w,hw,ew,hg⟩ := mkJ hf
  have e : ∀ᵐ x, val w x = |val u x| := ew.symm ▸ ef
  have en : ‖val w‖^2 = ‖val u‖^2 := by
    rw [sqL,sqL]
    exact integral_congr_ae (e.mono fun x hx => by simp only [hx,sq_abs])
  have ep : P V w = P V u :=
    integral_congr_ae (e.mono fun x hx => by simp only [hx,sq_abs])
  refine ⟨w,hw,e,?_⟩
  rw [Q,Q,sqJ,sqJ,ep,en]
  gcongr with a
  exact hg a

set_option maxHeartbeats 900000 in
lemma pos_ground (hV : Well V) {l : ℝ} (hl : ∀ w, good w → 0 ≤ Q V l w)
    {u : J} (hu : good u) (hu0 : 0 < ‖val u‖) (hnu : ∀ᵐ x, 0 ≤ val u x)
    (he : Q V l u = 0) : ∀ᵐ x, 0 < val u x := by
  have step (R : ℝ) (hR : 0 < R) :
      ∃ (s : ℕ → J) (B : ℝ), ∀ n, good (s n) ∧ ‖s n‖ ≤ B ∧
        ∀ᵐ x, ‖x‖ ≤ R → |val (s n) x| ≤ 1 ∧
          Tendsto (fun k => val (s k) x) atTop (𝓝 (flipSign (val u) x)) := by
    let φ : ContDiffBump (0:X) := ⟨R,R+1,hR,by linarith⟩
    obtain ⟨w,hw,ew,_⟩ := smoothJ (show ContDiff ℝ 1 φ from φ.contDiff) φ.hasCompactSupport
    let a := fun n : ℕ => (n:ℝ) • u
    have ha (n : ℕ) : good (a n) := hu.smul _
    have hq (n : ℕ) : Q V l (a n) = 0 := by rw [show a n = _ from rfl,Q_scale,he,mul_zero]
    choose y gy ey byy using fun n => absJ ((ha n).sub hw) V l
    let s := fun n => y n - a n
    have gs (n) : good (s n) := (gy n).sub (ha n)
    have hs (n) : Q V l (s n) ≤ 4 * Q V l w := by
      change Q V l (y n - a n) ≤ _
      linarith [Q_para hV l (ha n) hw,Q_para hV l (gy n) (ha n),hq n, byy n,
        hl _ ((ha n).add hw), hl _ ((gy n).add (ha n))]
    have es (n) : ∀ᵐ x, val (s n) x = |(n:ℝ) * val u x - val w x| - (n:ℝ) * val u x := by
      filter_upwards [ey n,Lp.coeFn_sub (val (y n)) (val (a n)),
        Lp.coeFn_sub (val (a n)) (val w),Lp.coeFn_smul (n:ℝ) (val u)] with x hy hx hd ht
      change val (y n - a n) x = _
      rw [show val (y n - a n) = val (y n) - val (a n) from rfl,hx,Pi.sub_apply,hy,
        show val (a n - w) = val (a n) - val w from rfl,hd,Pi.sub_apply,
        show val (a n) = (n:ℝ) • val u from rfl,ht,Pi.smul_apply,smul_eq_mul]
    have bd (n) : ∀ᵐ x, |val (s n) x| ≤ |val w x| := by
      filter_upwards [es n,hnu] with x hx h
      have hb := abs_abs_sub_abs_le ((n:ℝ)*val u x-val w x) ((n:ℝ)*val u x)
      rw [abs_of_nonneg (show 0 ≤ (n:ℝ) * val u x by positivity),
        sub_right_comm,sub_self,zero_sub,abs_neg] at hb
      rwa [hx]
    refine ⟨s,Real.sqrt (4*Q V l w + |1+l| *‖val w‖^2 + P V w),fun n => ⟨gs n,?_,?_⟩⟩
    · have hn : ‖val (s n)‖^2 ≤ ‖val w‖^2 := by
        rw [sqL,sqL]
        apply integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq
        filter_upwards [bd n] with x hx using sq_le_sq.mpr hx
      have hp : P V (s n) ≤ P V w := by
        apply integral_mono_ae (hV.int (gs n)) (hV.int hw)
        filter_upwards [bd n] with x hx using mul_le_mul_of_nonneg_left (sq_le_sq.mpr hx) (hV.nn x)
      have b := hs n
      rw [Q] at b
      apply Real.le_sqrt_of_sq_le
      linarith [mul_le_mul_of_nonneg_left hn (abs_nonneg (1+l)),
        mul_le_mul_of_nonneg_right (le_abs_self (1+l)) (sq_nonneg ‖val (s n)‖)]
    filter_upwards [ae_all_iff.mpr es,ew,hnu,bd n] with x h hx hn hb hr
    have h1 := hx.trans (φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hr))
    refine ⟨by simpa [h1] using hb, tendsto_const_nhds.congr' ?_⟩
    rcases hn.eq_or_lt with hz|hp
    · filter_upwards with k
      simp [h k,h1,flipSign,← hz]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/val u x))]
      with k hk
    have hk' := (div_le_iff₀ hp).mp hk
    rw [h k,h1,abs_of_nonneg (sub_nonneg.mpr hk'),flipSign,if_pos hp]
    ring
  choose! s B hs using step
  exact flip_pos hu0 hnu s (fun r hr => ⟨B r,hs r hr⟩)

-- 弱导数等于 L² 平移群的强导数。
abbrev H (Y : Type) [MeasureSpace Y] := Lp ℂ 2 (volume : Measure Y)

section Translation
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

def tr (v : Y) : H Y →ₗᵢ[ℂ] H Y :=
  Lp.compMeasurePreservingₗᵢ ℂ (· + v) (measurePreserving_add_right volume v)

lemma tr_ae (v : Y) (f : H Y) : ∀ᵐ x, tr v f x = f (x+v) :=
  Lp.coeFn_compMeasurePreserving _ _

@[simp] lemma tr_zero (f : H Y) : tr 0 f = f := by
  apply Lp.ext
  filter_upwards [tr_ae 0 f] with x hx using hx.trans (by simp)

def DX (u d : H Y) (v : Y) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun r : ℝ => tr (r • v) u) (tr (t • v) d) t

def weakD (u d : H Y) (v : Y) : Prop :=
  ∀ φ : Y → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, u x * (fderiv ℝ φ x v : ℂ)) = -∫ x, d x * (φ x : ℂ)

def toC (f : Lp ℝ 2 (volume : Measure Y)) : H Y :=
  (show MemLp (fun x => (f x : ℂ)) 2 from (Lp.memLp f).ofReal).toLp _

lemma toC_ae (f : Lp ℝ 2 (volume : Measure Y)) : ∀ᵐ x, toC f x = f x :=
  MemLp.coeFn_toLp _

set_option maxHeartbeats 900000 in
lemma cip {ψ : Y → ℝ} {w : H Y} (ew : ∀ᵐ x, w x = (ψ x : ℂ)) (f : H Y) :
    inner ℂ w f = ∫ x, f x * (ψ x : ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ew] with x hx
  rw [hx,RCLike.inner_apply]
  simp

def corrC (f : H Y) (φ : Y → ℝ) : Y → ℂ :=
  (fun t => f (-t)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip] φ

lemma corrC_eq (f : H Y) (φ : Y → ℝ) (x : Y) :
    corrC f φ x = ∫ y, f y * (φ (y+x) : ℂ) := by
  rw [corrC, convolution_def, ← integral_neg_eq_self]
  simp [add_comm,Complex.real_smul,mul_comm]

set_option maxHeartbeats 900000 in
lemma corrC_diff (f : H Y) {φ : Y → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (x : Y) : DifferentiableAt ℝ (corrC f φ) x ∧
    ∀ v, fderiv ℝ (corrC f φ) x v = corrC f (fun y => fderiv ℝ φ y v) x := by
  have hl : LocallyIntegrable (fun t => f (-t)) :=
    ((Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_neg _)).locallyIntegrable (by simp)
  have h := hc.hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip hl hp x
  refine ⟨h.differentiableAt,fun v => ?_⟩
  unfold corrC
  rw [h.fderiv]
  exact convolution_precompR_apply _ hl (hc.fderiv ℝ) (hp.continuous_fderiv one_ne_zero) x v

set_option maxHeartbeats 900000 in
lemma tr_cip {φ : Y → ℝ} {w : H Y} (ew : ∀ᵐ x, w x = (φ x : ℂ)) (u : H Y) (v : Y) :
    inner ℂ w (tr v u) = corrC u φ (-v) := by
  rw [cip ew, corrC_eq]
  conv_rhs => rw [← integral_add_right_eq_self _ v]
  apply integral_congr_ae
  filter_upwards [tr_ae v u] with x hx
  simp [hx]

set_option maxHeartbeats 900000 in
lemma tr_cip_diff {φ : Y → ℝ} {w : H Y} (ew : ∀ᵐ x, w x = (φ x : ℂ))
    (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (u : H Y) (v : Y) (t : ℝ) :
    HasDerivAt (fun r : ℝ => inner ℂ w (tr (r • v) u))
      (-corrC u (fun y => fderiv ℝ φ y v) (-(t • v))) t := by
  simp_rw [tr_cip ew]
  obtain ⟨hd,he⟩ := corrC_diff u hp hc (-(t • v))
  have hm : HasDerivAt (fun r : ℝ => -(r • v)) (-v) t := by
    simpa using! ((hasDerivAt_id' t).smul_const v).neg
  rw [← he v, ← map_neg]
  exact hd.hasFDerivAt.comp_hasDerivAt t hm

set_option maxHeartbeats 900000 in
lemma tr_cont (d : H Y) (v : Y) : Continuous fun r : ℝ => tr (r • v) d := by
  let g : ℝ → C(Y,Y) := fun r => ⟨fun x => x + r • v, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × Y => p.2 + p.1 • v
    fun_prop
  exact (continuous_const (y := d)).compMeasurePreservingLp hg
    (fun r => measurePreserving_add_right volume (r • v)) (by simp)

set_option maxHeartbeats 900000 in
lemma weakD.dx {u d : H Y} {v : Y} (h : weakD u d v) : DX u d v := by
  let F := fun t : ℝ => u + ∫ r in (0:ℝ)..t, tr (r • v) d
  have hd := tr_cont d v
  have hF (t) : HasDerivAt F (tr (t • v) d) t :=
    (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).const_add u
  have e : (fun t : ℝ => tr (t • v) u) = F := by
    funext t
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by simp))
      ((Lp.memLp _).locallyIntegrable (by simp))
    intro φ hp hc
    have hp' : ContDiff ℝ 1 φ := hp.of_le (by simp)
    have hφ : MemLp (fun x => (φ x : ℂ)) 2 := (hp.continuous.memLp_of_hasCompactSupport hc).ofReal
    let w := hφ.toLp _
    have ew : ∀ᵐ x, w x = (φ x : ℂ) := hφ.coeFn_toLp
    let B := (innerSL ℂ w).restrictScalars ℝ
    let f := fun r : ℝ => inner ℂ w (tr (r • v) u) - inner ℂ w (F r)
    have df (r : ℝ) : HasDerivAt f 0 r := by
      have he : -corrC u (fun y => fderiv ℝ φ y v) (-(r • v)) = inner ℂ w (tr (r • v) d) := by
        rw [tr_cip ew, corrC_eq, corrC_eq]
        let x := -(r • v)
        have hx : ContDiff ℝ 1 (fun t => φ (t+x)) := hp'.comp (contDiff_id.add contDiff_const)
        have hy : HasCompactSupport (fun t => φ (t+x)) := hc.comp_homeomorph (Homeomorph.addRight x)
        simpa only [fderiv_comp_add_right,neg_neg] using congrArg Neg.neg (h _ hx hy)
      have h1 := tr_cip_diff ew hp' hc u v r
      rw [he] at h1
      have h2 : HasDerivAt (fun r => inner ℂ w (F r)) (inner ℂ w (tr (r • v) d)) r :=
        B.hasFDerivAt.comp_hasDerivAt r (hF r)
      simpa only [sub_self] using! h1.sub h2
    have he := is_const_of_deriv_eq_zero (fun r => (df r).differentiableAt)
      (fun r => (df r).deriv) t 0
    have h0 : f 0 = 0 := by simp [f,F]
    have h' := sub_eq_zero.mp (he.trans h0)
    rw [cip ew,cip ew] at h'
    simpa only [Complex.real_smul,mul_comm (φ _ : ℂ)] using h'
  intro t
  rw [e]
  exact hF t

set_option maxHeartbeats 900000 in
lemma DX.weak {u d : H Y} {v : Y} (h : DX u d v) : weakD u d v := by
  intro φ hp hc
  have hφ : MemLp (fun x => (φ x : ℂ)) 2 := (hp.continuous.memLp_of_hasCompactSupport hc).ofReal
  let w := hφ.toLp _
  have ew : ∀ᵐ x, w x = (φ x : ℂ) := hφ.coeFn_toLp
  have ht : HasDerivAt (fun r : ℝ => inner ℂ w (tr (r • v) u))
      (inner ℂ w (tr ((0:ℝ) • v) d)) 0 :=
    ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (h 0)
  have he := (tr_cip_diff ew hp hc u v 0).unique ht
  simpa only [zero_smul,neg_zero,tr_zero,corrC_eq,add_zero,cip ew,neg_neg] using congrArg Neg.neg he

set_option maxHeartbeats 900000 in
lemma DX.bound {u d : H Y} {v : Y} (h : DX u d v) (t : ℝ) :
    ‖tr (t • v) u - u‖ ≤ |t| * ‖d‖ := by
  have hle := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := ‖d‖) (fun r _ => (h r).hasDerivWithinAt)
    (fun r _ => (LinearIsometry.norm_map _ _).le)
    (mem_univ (0 : ℝ)) (mem_univ t)
  simpa only [zero_smul,tr_zero,sub_zero,Real.norm_eq_abs,mul_comm] using hle

end Translation

abbrev Cx := H X
abbrev Z := X × X
local instance haarZ : Measure.IsAddHaarMeasure (volume : Measure Z) := by
  change Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure X))
  constructor
abbrev D := H Z
abbrev I := Option A
abbrev Jet := I → D
abbrev Orb := I → Cx
abbrev IsJet (k : Jet) := ∀ a, DX (k none) (k (some a)) (dirX a)
abbrev IsOrb (f : Orb) := ∀ a, DX (f none) (f (some a)) (dir a)

open scoped ComplexConjugate

lemma sqH {Y : Type} [MeasureSpace Y] (f : H Y) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

lemma sqHa {Y : Type} [MeasureSpace Y] {f : H Y} {g : Y → ℂ}
    (h : ∀ᵐ x, f x = g x) : ‖f‖^2 = ∫ x, ‖g x‖^2 := by
  rw [sqH]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

lemma prod_int (k : D) : Integrable (fun p => ‖k p‖^2) (volume.prod volume) :=
  (Lp.memLp k).norm.integrable_sq

set_option maxHeartbeats 900000 in
lemma rows (k : D) : ∃ r : X → Cx, ∀ᵐ x, ∀ᵐ y, r x y = conj (k (x,y)) := by
  have h : ∀ᵐ x, ∃ f : Cx, ∀ᵐ y, f y = conj (k (x,y)) := by
    filter_upwards [(prod_int k).prod_right_ae] with x hx
    have hm : MemLp (fun y => conj (k (x,y))) 2 := by
      apply (memLp_two_iff_integrable_sq_norm
        (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable k).measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr
      change Integrable (fun y => ‖conj (k (x,y))‖^2)
      simp only [RCLike.norm_conj]; exact hx
    exact ⟨hm.toLp _,hm.coeFn_toLp⟩
  classical
  choose! r hr using show ∀ x, (∃ f : Cx, ∀ᵐ y, f y = conj (k (x,y))) →
    ∃ f : Cx, ∀ᵐ y, f y = conj (k (x,y)) from fun x h => h
  exact ⟨r,h.mono fun x hx => hr x hx⟩

def row (k : D) := (rows k).choose
lemma row_ae (k : D) : ∀ᵐ x, ∀ᵐ y, row k x y = conj (k (x,y)) := (rows k).choose_spec

def rho (k : D) (x : X) := ∫ y, ‖k (x,y)‖^2
lemma rho_i (k : D) : Integrable (rho k) := (prod_int k).integral_prod_left
lemma rho_nn (k : D) (x) : 0 ≤ rho k x := integral_nonneg fun _ => sq_nonneg _
lemma rho_mass (k : D) : (∫ x, rho k x) = ‖k‖^2 := by
  exact (integral_prod _ (prod_int k)).symm.trans (sqH _).symm
lemma rho_row (k : D) : ∀ᵐ x, rho k x = ‖row k x‖^2 := by
  filter_upwards [row_ae k] with x hx
  rw [sqHa hx]
  simp only [rho,RCLike.norm_conj]

set_option maxHeartbeats 900000 in
lemma row_sub (k l : D) : ∀ᵐ x, row (k-l) x = row k x - row l x := by
  filter_upwards [row_ae k,row_ae l,row_ae (k-l),
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (Lp.coeFn_sub k l)] with x hk hl hs he
  apply Lp.ext
  filter_upwards [hk,hl,hs,he,Lp.coeFn_sub (row k x) (row l x)] with y h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at *
  rw [h5,h3,h4,map_sub,h1,h2]

set_option maxHeartbeats 900000 in
lemma row_tr (k : D) (v : X) : ∀ᵐ x, row (tr (v,0) k) x = row k (x+v) := by
  filter_upwards [row_ae (tr (v,0) k),Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
    (tr_ae (v,0) k), (measurePreserving_add_right volume v).quasiMeasurePreserving.ae (row_ae k)]
    with x h1 h2 h3
  apply Lp.ext
  filter_upwards [h1,h2,h3] with y h4 h5 h6
  rw [h4,h5,h6]
  simp

set_option maxHeartbeats 900000 in
lemma root_jet {k : Jet} (hk : IsJet k) :
    ∃ u : J, good u ∧ (∀ᵐ x, val u x = Real.sqrt (rho (k none) x)) ∧
    ∀ a, ‖grad u a‖ ≤ ‖k (some a)‖ := by
  let l := k none
  have hf : MemLp (fun x => Real.sqrt (rho l x)) 2 := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable (rho_i l).aestronglyMeasurable)).mpr
    simp only [Real.sq_sqrt (rho_nn l _)]
    exact rho_i l
  let f := hf.toLp _
  have h (a : A) (t : ℝ) : ‖shift (t • dir a) f - f‖ ≤ |t| * ‖k (some a)‖ := by
    let v := t • dir a
    have hv : t • dirX a = (v,0) := by simp [dirX,v,dir,Prod.smul_mk]
    have hb := (hk a).bound t
    rw [hv] at hb
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) hb
    rw [← (diff_sq f v).2,← rho_mass]
    apply integral_mono_ae (diff_sq f v).1 (rho_i _)
    have e : ∀ᵐ x, f x = ‖row l x‖ := by
      filter_upwards [hf.coeFn_toLp,rho_row l] with x hx hy
      exact hx.trans (by rw [hy,Real.sqrt_sq (norm_nonneg _)])
    filter_upwards [e,(measurePreserving_add_right volume v).quasiMeasurePreserving.ae e,
        rho_row (tr (v,0) l-l),row_sub (tr (v,0) l) l,row_tr l v] with x hx hy he hs ht
    change (f (x+v)-f x)^2 ≤ rho (tr (v,0) l-l) x
    rw [hx,hy,he,hs,ht,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le ..) _
  obtain ⟨u,gu,he,hu⟩ := mkJ h
  exact ⟨u,gu,by rw [he]; exact hf.coeFn_toLp,hu⟩

def pot (V : X → ℝ) (k : D) := ∫ x, V x * rho k x
def q (V : X → ℝ) (l : ℝ) (k : Jet) :=
  (∑ a : A, ‖k (some a)‖^2) - l * ‖k none‖^2 - pot V (k none)

set_option maxHeartbeats 900000 in
lemma pot_int (hV : Well V) {k : Jet} (hk : IsJet k) :
    Integrable (fun x => V x * rho (k none) x) := by
  obtain ⟨u,gu,eu,_⟩ := root_jet hk
  apply (hV.int gu).congr
  filter_upwards [eu] with x hx
  rw [hx,Real.sq_sqrt (rho_nn _ _)]

set_option maxHeartbeats 900000 in
lemma root_energy {k : Jet} (hk : IsJet k) (V : X → ℝ) (l : ℝ) :
    ∃ u : J, good u ∧ ‖val u‖^2 = ‖k none‖^2 ∧
      (∀ᵐ x, val u x = Real.sqrt (rho (k none) x)) ∧ Q V l u ≤ q V l k := by
  obtain ⟨u,gu,eu,bu⟩ := root_jet hk
  have he : ∀ᵐ x, val u x ^ 2 = rho (k none) x := by
    filter_upwards [eu] with x hx
    rw [hx,Real.sq_sqrt (rho_nn _ _)]
  have hn : ‖val u‖^2 = ‖k none‖^2 := by
    rw [sqL,← rho_mass]
    exact integral_congr_ae he
  have hp : P V u = pot V (k none) :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  refine ⟨u,gu,hn,eu,?_⟩
  rw [Q,q,hp,sqJ,hn]
  linarith [Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    pow_le_pow_left₀ (norm_nonneg _) (bu a) 2)]

structure Bottom (V : X → ℝ) (l : ℝ) : Prop where
  well : Well V
  low : ∀ u, good u → 0 ≤ Q V l u

variable {l : ℝ}

lemma Bottom.nn (h : Bottom V l) {k : Jet} (hk : IsJet k) : 0 ≤ q V l k := by
  obtain ⟨u,gu,_,_,he⟩ := root_energy hk V l
  exact (h.low _ gu).trans he

set_option maxHeartbeats 900000 in
lemma Bottom.pos (h : Bottom V l) {k : Jet} (hk : IsJet k)
    (hn : 0 < ‖k none‖^2) (he : q V l k = 0) : ∀ᵐ x, 0 < rho (k none) x := by
  obtain ⟨u,gu,hu,eu,he'⟩ := root_energy hk V l
  have hz := pos_ground h.well h.low gu (by nlinarith [norm_nonneg (val u)])
    (eu.mono fun x hx => hx.symm ▸ Real.sqrt_nonneg _)
    (le_antisymm (he'.trans_eq he) (h.low u gu))
  filter_upwards [hz,eu] with x hx hy
  exact Real.sqrt_pos.mp (hx.trans_eq hy)

def shear : Z ≃ᵐ Z where
  toFun p := (p.1 + p.2,p.2)
  invFun p := (p.1 - p.2,p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd

lemma shear_mp : MeasurePreserving shear volume volume := measurePreserving_add_prod volume volume
def sh : D →ₗᵢ[ℂ] D := Lp.compMeasurePreservingₗᵢ ℂ shear shear_mp
lemma sh_ae (k : D) : ∀ᵐ p, sh k p = k (shear p) := Lp.coeFn_compMeasurePreserving _ _

set_option maxHeartbeats 900000 in
lemma sh_tr (v : X) (k : D) : tr (v,0) (sh k) = sh (tr (v,0) k) := by
  apply Lp.ext
  filter_upwards [tr_ae (v,0) (sh k),sh_ae (tr (v,0) k),
      (measurePreserving_add_right volume (v,(0:X))).quasiMeasurePreserving.ae (sh_ae k),
      shear_mp.quasiMeasurePreserving.ae (tr_ae (v,0) k)] with p h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  simp [shear,add_right_comm]

set_option maxHeartbeats 900000 in
lemma sh_reg {k : Jet} (hk : IsJet k) : IsJet (fun i => sh (k i)) := by
  intro a t
  have e (r : ℝ) (f : D) : tr (r • dirX a) (sh f) = sh (tr (r • dirX a) f) := by
    simp only [dirX,Prod.smul_mk,smul_zero,sh_tr]
  simp only [e]
  exact (sh.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hk a t)

def exc (k : D) := ∫ p : Z, ‖k p‖^2 / dist p.1 p.2

set_option maxHeartbeats 900000 in
lemma exc_mass {k : Jet} (hk : IsJet k) (he : exc (k none) = 0) : ‖k none‖^2 = 0 := by
  let f := sh (k none)
  let U := fun x : X => (1 : ℝ) / dist x 0
  have hw : Well U := by
    have h := well (m := 1) (z := fun _ => 1/2) (fun _ => by norm_num) (fun _ => 0)
    rw [show U = W (m := 1) (fun _ => 1/2) (fun _ => 0) by funext x; simp [W,U]]
    exact h
  have hi : Integrable (fun x => U x * rho f x) := pot_int (k := fun i => sh (k i)) hw (sh_reg hk)
  have ei : Integrable (fun p : Z => U p.1 * ‖f p‖^2) (volume.prod volume) := by
    apply (integrable_prod_iff ((hw.meas.comp measurable_fst) |>.aestronglyMeasurable |>.mul
      (prod_int f).aestronglyMeasurable)).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [(prod_int f).prod_right_ae] with x hx using hx.const_mul (U x)
    change Integrable fun x => ∫ y, ‖U x * ‖f (x,y)‖^2‖
    simp only [norm_mul,Real.norm_of_nonneg (hw.nn _),Real.norm_of_nonneg (sq_nonneg _),integral_const_mul]
    exact hi
  have heq : (∫ x, U x * rho f x) = 0 := by
    have h0 : (∫ p : Z, U p.1 * ‖f p‖^2) = exc (k none) := by
      rw [exc,← shear_mp.integral_comp' (fun p => ‖k none p‖^2 / dist p.1 p.2)]
      apply integral_congr_ae
      filter_upwards [sh_ae (k none)] with p hp
      change U p.1 * ‖sh (k none) p‖^2 = _
      rw [hp]
      change (1:ℝ) / dist p.1 0 * ‖k none (shear p)‖^2 = ‖k none (shear p)‖^2 / dist (p.1+p.2) p.2
      rw [dist_zero_right,dist_eq_norm,add_sub_cancel_right]
      ring
    have h0 := (integral_prod _ ei).symm.trans h0
    simp only [integral_const_mul] at h0
    exact h0.trans he
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hw.nn x) (rho_nn f x)) hi).mp heq
  rw [← LinearIsometry.norm_map sh (k none),← rho_mass]
  apply integral_eq_zero_of_ae
  filter_upwards [hz,volume.ae_ne (0:X)] with x hx h
  exact (mul_eq_zero.mp hx).resolve_left (div_ne_zero one_ne_zero (dist_ne_zero.mpr h))

-- 单个自旋分量上的算子运算。
set_option maxHeartbeats 900000 in
lemma ten_lp (f g : Cx) : MemLp (fun p : Z => f p.1 * conj (g p.2)) 2 := by
  have hm : Measurable (fun p : Z => f p.1) := (Lp.stronglyMeasurable f).measurable.comp measurable_fst
  have hn : Measurable (fun p : Z => g p.2) := (Lp.stronglyMeasurable g).measurable.comp measurable_snd
  apply (memLp_two_iff_integrable_sq_norm
    (hm.mul (Complex.continuous_conj.measurable.comp hn)).aestronglyMeasurable).mpr
  change Integrable (fun p : Z => ‖f p.1 * conj (g p.2)‖ ^ 2)
  simp only [norm_mul,RCLike.norm_conj,mul_pow]
  exact (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq

def ten (f g : Cx) : D := (ten_lp f g).toLp _
lemma ten_ae (f g : Cx) : ∀ᵐ p : Z, ten f g p = f p.1 * conj (g p.2) :=
  (ten_lp f g).coeFn_toLp

set_option maxHeartbeats 900000 in
lemma rho_ten (f g : Cx) : ∀ᵐ x, rho (ten f g) x = ‖f x‖^2 * ‖g‖^2 := by
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (ten_ae f g)] with x hx
  rw [sqH g,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp only [hy,norm_mul,RCLike.norm_conj,mul_pow]

lemma ten_sq (f g : Cx) : ‖ten f g‖^2 = ‖f‖^2 * ‖g‖^2 := by
  rw [← rho_mass,sqH f,← integral_mul_const]
  exact integral_congr_ae (rho_ten f g)

lemma ten_norm (f g : Cx) : ‖ten f g‖ = ‖f‖ * ‖g‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [ten_sq,mul_pow])

set_option maxHeartbeats 900000 in
lemma ten_add (u v f : Cx) : ten (u+v) f = ten u f + ten v f := by
  apply Lp.ext
  filter_upwards [ten_ae (u+v) f, Lp.coeFn_add (ten u f) (ten v f), ten_ae u f,ten_ae v f,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure X))).ae (Lp.coeFn_add u v)]
    with p h h1 h2 h3 h4
  simp only [Pi.add_apply] at *
  rw [h,h1,h2,h3,h4,add_mul]

set_option maxHeartbeats 900000 in
lemma ten_mul (t : ℂ) (u f : Cx) : ten (t • u) f = t • ten u f := by
  apply Lp.ext
  filter_upwards [ten_ae (t • u) f,Lp.coeFn_smul t (ten u f),ten_ae u f,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure X))).ae (Lp.coeFn_smul t u)]
    with p h h1 h2 h3
  simp only [Pi.smul_apply,smul_eq_mul] at *
  rw [h,h1,h2,h3,mul_assoc]

def tenL (f : Cx) : Cx →L[ℂ] D :=
  LinearMap.mkContinuous
    { toFun := fun u => ten u f
      map_add' := fun u v => ten_add u v f
      map_smul' := fun t u => ten_mul t u f }
    ‖f‖ (fun u => by change ‖ten u f‖ ≤ _; rw [ten_norm,mul_comm])

set_option maxHeartbeats 900000 in
lemma tr_ten (v : X) (f g : Cx) : tr (v,0) (ten f g) = ten (tr v f) g := by
  apply Lp.ext
  filter_upwards [tr_ae (v,0) (ten f g),ten_ae (tr v f) g,
    (measurePreserving_add_right volume (v,(0:X))).quasiMeasurePreserving.ae (ten_ae f g),
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure X))).ae (tr_ae v f)]
    with p h h1 h2 h3
  rw [h,h1,h2,h3]
  simp

def tensor (f : Orb) (g : Cx) : Jet := fun i => ten (f i) g

lemma ten_reg {f : Orb} (hf : IsOrb f) (g : Cx) : IsJet (tensor f g) := by
  intro a t
  simp only [tensor,dirX,Prod.smul_mk,smul_zero,tr_ten]
  exact ((tenL g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hf a t)

def op (k : D) (f : Cx) : Cx := (tenL f).adjoint k

lemma op_ip (k : D) (u f : Cx) : inner ℂ u (op k f) = inner ℂ (ten u f) k :=
  (ContinuousLinearMap.adjoint_inner_right (tenL f) u k)

lemma op_add (k l : D) (f : Cx) : op (k+l) f = op k f + op l f := map_add _ _ _
lemma op_sub (k l : D) (f : Cx) : op (k-l) f = op k f - op l f := map_sub _ _ _
lemma op_scale (t : ℝ) (k : D) (f : Cx) : op (t • k) f = t • op k f :=
  map_smul ((tenL f).adjoint.restrictScalars ℝ) _ _

set_option maxHeartbeats 900000 in
lemma op_raw (k : D) (f : Cx) :
    ∀ᵐ x, op k f x = ∫ y, k (x,y) * f y := by
  let a := fun x => ∫ y, k (x,y) * f y
  have em : AEStronglyMeasurable a :=
    (show AEStronglyMeasurable (fun p : Z => k p * f p.2) (volume.prod volume) from
      (Lp.aestronglyMeasurable k).mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
  have er : ∀ᵐ x, a x = inner ℂ (row k x) f := by
    filter_upwards [row_ae k] with x hx
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    rw [RCLike.inner_apply',hy,starRingEnd_apply,starRingEnd_apply,star_star]
  have ha : MemLp a 2 := by
    apply (memLp_two_iff_integrable_sq_norm em).mpr
    apply ((rho_i k).mul_const (‖f‖^2)).mono' (sq_meas em.norm)
    filter_upwards [er,rho_row k] with x hx hy
    rw [hx,Real.norm_of_nonneg (sq_nonneg _),hy,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ..) _
  have h : op k f = ha.toLp _ := by
    apply ext_inner_left ℂ
    intro u
    rw [op_ip,L2.inner_def,L2.inner_def]
    have hi : Integrable (fun p : Z => inner ℂ (ten u f p) (k p)) (volume.prod volume) :=
      L2.integrable_inner _ _
    refine (integral_prod _ hi).trans ?_
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (ten_ae u f),
      ha.coeFn_toLp] with x hx hy
    rw [RCLike.inner_apply',hy]
    unfold a
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hx] with y hxy
    rw [RCLike.inner_apply',hxy,map_mul,RCLike.conj_conj]
    ring
  rw [h]
  exact ha.coeFn_toLp

set_option maxHeartbeats 900000 in
lemma op_row (k : D) (f : Cx) : ∀ᵐ x, op k f x = inner ℂ (row k x) f := by
  filter_upwards [row_ae k,op_raw k f] with x hx hy
  rw [L2.inner_def,hy]
  apply integral_congr_ae
  filter_upwards [hx] with y h
  simp only [RCLike.inner_apply',h,starRingEnd_apply,star_star]

lemma op_add_r (k : D) (u v : Cx) : op k (u+v) = op k u + op k v := by
  apply Lp.ext
  filter_upwards [op_row k (u+v),op_row k u,op_row k v,Lp.coeFn_add (op k u) (op k v)]
    with x he hu hv h
  rw [he,h,Pi.add_apply,hu,hv,inner_add_right]

lemma op_smul_r (k : D) (t : ℂ) (u : Cx) : op k (t • u) = t • op k u := by
  apply Lp.ext
  filter_upwards [op_row k (t • u),op_row k u,Lp.coeFn_smul t (op k u)] with x ht hu h
  rw [ht,h,Pi.smul_apply,smul_eq_mul,hu,inner_smul_right]

set_option maxHeartbeats 900000 in
lemma op_ten (u v f : Cx) : op (ten u v) f = inner ℂ v f • u := by
  apply Lp.ext
  filter_upwards [op_raw (ten u v) f,Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
    (ten_ae u v), Lp.coeFn_smul (inner ℂ v f) u] with x he hx h
  rw [he,h,Pi.smul_apply,smul_eq_mul,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy,RCLike.inner_apply']
  ring

set_option maxHeartbeats 900000 in
lemma op_tr (v : X) (k : D) (f : Cx) : tr v (op k f) = op (tr (v,0) k) f := by
  apply Lp.ext
  filter_upwards [tr_ae v (op k f),op_row (tr (v,0) k) f,row_tr k v,
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae (op_row k f)]
    with x h h1 h2 h3
  rw [h,h1,h2,h3]

set_option maxHeartbeats 900000 in
lemma op_reg {k : Jet} (hk : IsJet k) (f : Cx) : IsOrb (fun i => op (k i) f) := by
  intro a t
  simp only [op_tr]
  have e (r : ℝ) : r • dirX a = (r • dir a, (0:X)) := by simp [dirX,dir,Prod.smul_mk]
  simp_rw [← e]
  exact ((tenL f).adjoint.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hk a t)

lemma IsJet.add {k j : Jet} (h : IsJet k) (g : IsJet j) : IsJet (k+j) := by
  intro a t
  simp only [Pi.add_apply,map_add]
  exact (h a t).add (g a t)

lemma IsJet.sub {k j : Jet} (h : IsJet k) (g : IsJet j) : IsJet (k-j) := by
  intro a t
  simp only [Pi.sub_apply,map_sub]
  exact (h a t).sub (g a t)

lemma tr_scale (t : ℝ) (v : Z) (k : D) : tr v (t • k) = t • tr v k :=
  map_smul ((tr v).toContinuousLinearMap.restrictScalars ℝ) _ _

lemma IsJet.scale {k : Jet} (h : IsJet k) (c : ℝ) : IsJet (c • k) := by
  intro a t
  simp only [Pi.smul_apply,tr_scale]
  exact (h a t).const_smul c

lemma IsOrb.zero : IsOrb 0 := by
  intro a t
  simp only [Pi.zero_apply,map_zero]
  exact hasDerivAt_const _ _

lemma IsOrb.add {f g : Orb} (h : IsOrb f) (j : IsOrb g) : IsOrb (f+g) := by
  intro a t
  simp only [Pi.add_apply,map_add]
  exact (h a t).add (j a t)

def liftJ (u : J) : Orb := fun i => toC (u i)

set_option maxHeartbeats 900000 in
lemma lift_reg {u : J} (hu : good u) : IsOrb (liftJ u) := by
  intro a
  apply weakD.dx
  intro φ hp hc
  have h := hu a φ hp hc
  rw [ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _),
    ip_raw (EventuallyEq.refl _ _) (MemLp.coeFn_toLp _)] at h
  have e (g : L) (b : X → ℝ) : (∫ x, toC g x * (b x : ℂ)) = ↑(∫ x, g x * b x) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [toC_ae g] with x hx
    simp [hx]
  unfold liftJ
  rw [e,e]
  exact_mod_cast h

lemma toC_norm (g : L) : ‖toC g‖ = ‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sqHa (toC_ae g),sqL]
  simp

set_option maxHeartbeats 900000 in
lemma q_ten (u : J) (f : Cx) : q V l (tensor (liftJ u) f) = Q V l u * ‖f‖^2 := by
  have ep : pot V (ten (toC (val u)) f) = P V u * ‖f‖^2 := by
    unfold pot P
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [rho_ten (toC (val u)) f, toC_ae (val u)] with x hx hy
    simp [hx,hy,mul_assoc]
  unfold q Q
  rw [sqJ]
  simp only [tensor,liftJ,ten_sq,toC_norm,val,grad,← Finset.sum_mul]
  change _ - _ - pot V (ten (toC (val u)) f) = _
  rw [ep]
  ring

set_option maxHeartbeats 900000 in
lemma rho_scale (t : ℝ) (k : D) : ∀ᵐ x, rho (t • k) x = t^2 * rho k x := by
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (Lp.coeFn_smul t k)]
    with x hx
  unfold rho
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

set_option maxHeartbeats 900000 in
lemma q_scale (V : X → ℝ) (l t : ℝ) (k : Jet) : q V l (t • k) = t^2 * q V l k := by
  have hp : pot V (t • k none) = t^2 * pot V (k none) := by
    unfold pot
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [rho_scale t (k none)] with x hx
    rw [hx,mul_left_comm]
  simp only [q,Pi.smul_apply,hp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  ring

set_option maxHeartbeats 900000 in
lemma rho_para (k j : D) :
    ∀ᵐ x, rho (k+j) x + rho (k-j) x = 2*(rho k x + rho j x) := by
  have hr : ∀ᵐ x, row (k+j) x = row k x + row j x := by
    filter_upwards [row_sub (k+j) j] with x hx
    rw [add_sub_cancel_right] at hx
    exact (eq_sub_iff_add_eq.mp hx).symm
  filter_upwards [hr,row_sub k j,rho_row (k+j),rho_row (k-j),rho_row k,rho_row j]
    with x ha hb h1 h2 h3 h4
  rw [h1,h2,h3,h4,ha,hb,parallelogram_law_with_norm ℂ]

set_option maxHeartbeats 900000 in
lemma q_para (hV : Well V) (l : ℝ) {k j : Jet} (hk : IsJet k) (hj : IsJet j) :
    q V l (k+j) + q V l (k-j) = 2*(q V l k + q V l j) := by
  have hp : pot V ((k+j) none) + pot V ((k-j) none) = 2*(pot V (k none)+pot V (j none)) := by
    unfold pot
    rw [← integral_add (pot_int hV (hk.add hj)) (pot_int hV (hk.sub hj)),
      ← integral_add (pot_int hV hk) (pot_int hV hj),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [rho_para (k none) (j none)] with x hx
    simp only [Pi.add_apply,Pi.sub_apply,← mul_add,hx]
    ring
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ =>
    parallelogram_law_with_norm ℂ (k (some a)) (j (some a)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at ht
  simp only [q,Pi.add_apply,Pi.sub_apply] at *
  linear_combination ht - l * parallelogram_law_with_norm ℂ (k none) (j none) - hp

set_option maxHeartbeats 900000 in
lemma Bottom.cut (h : Bottom V l) {k j : Jet} (hk : IsJet k) (hj : IsJet j) (hz : q V l j = 0) :
    q V l (k-j) ≤ q V l k := by
  let F := fun n : ℕ => q V l (k + (n:ℝ) • j)
  have H (n : ℕ) : F (n+1) + q V l (k-j) = F n + q V l k := by
    induction n with
    | zero =>
      simp only [F,zero_add,Nat.cast_zero,Nat.cast_one,zero_smul,one_smul,add_zero]
      linarith [q_para h.well l hk hj]
    | succ n ih =>
      have e := q_para h.well l (hk.add (hj.scale ((n:ℝ)+1))) hj
      have e1 : k + ((n:ℝ)+1) • j + j = k + (↑(n+1+1:ℕ) : ℝ) • j := by
        simp only [Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]
      have e2 : k + ((n:ℝ)+1) • j - j = k + (n:ℝ) • j := by
        simp [add_smul,← add_assoc]
      rw [e1,e2,hz,← Nat.cast_succ] at e
      unfold F at *
      linarith
  have he (n : ℕ) : F n = q V l k + (n:ℝ) * (q V l k - q V l (k-j)) := by
    induction n with
    | zero => simp [F]
    | succ n ih => rw [Nat.cast_succ]; linarith [H n]
  by_contra! hgt
  obtain ⟨n,hn⟩ := exists_nat_gt (q V l k / (q V l (k-j) - q V l k))
  have b : 0 ≤ F n := h.nn (hk.add (hj.scale _))
  linarith [(div_lt_iff₀ (sub_pos.mpr hgt)).mp hn,he n]

set_option maxHeartbeats 900000 in
lemma row_ten (f u : Cx) : ∀ᵐ x, row (ten f u) x = conj (f x) • u := by
  filter_upwards [row_ae (ten f u), Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
    (ten_ae f u)] with x hr ht
  apply Lp.ext
  filter_upwards [hr,ht,Lp.coeFn_smul (conj (f x)) u] with y hy he hs
  rw [hs,Pi.smul_apply,smul_eq_mul,hy,he,map_mul,RCLike.conj_conj]

set_option maxHeartbeats 900000 in
lemma pyth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v u : E) (hu : ‖u‖ = 1) :
    ‖v - inner ℂ u v • u‖^2 + ‖inner ℂ u v‖^2 = ‖v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,← inner_conj_symm v u,norm_smul,hu,mul_one]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change ‖v‖ ^ 2 - 2 * ‖inner ℂ u v‖ ^ 2 + ‖inner ℂ u v‖ ^ 2 + ‖inner ℂ u v‖ ^ 2 = _
  ring

def drop (k : Jet) (u : Cx) := k - tensor (fun i => op (k i) u) u

set_option maxHeartbeats 900000 in
lemma drop_rho (k : D) (u : Cx) (hu : ‖u‖ = 1) :
    ∀ᵐ x, rho (k - ten (op k u) u) x + rho (ten (op k u) u) x = rho k x := by
  let f := op k u
  filter_upwards [rho_row (k - ten f u), rho_ten f u,rho_row k, row_sub k (ten f u),
    row_ten f u, op_row k u] with x h1 h2 h3 h4 h5 h6
  change rho (k - ten f u) x + rho (ten f u) x = _
  change f x = _ at h6
  rw [h1,h2,h3,h4,h5,h6,inner_conj_symm,hu,one_pow,mul_one,norm_inner_symm]
  exact pyth _ _ hu

set_option maxHeartbeats 900000 in
lemma Bottom.drop (h : Bottom V l) {k : Jet} (hk : IsJet k) {u : Cx} (hu : ‖u‖ = 1) :
    q V l (MPos.drop k u) ≤ q V l k := by
  let j := tensor (fun i => op (k i) u) u
  have hj : IsJet j := ten_reg (op_reg hk u) u
  have hd := hk.sub hj
  have hr (i) : ∀ᵐ x, rho ((k-j) i) x + rho (j i) x = rho (k i) x := drop_rho _ _ hu
  have he (i) : ‖(k-j) i‖^2 + ‖j i‖^2 = ‖k i‖^2 := by
    rw [← rho_mass,← rho_mass,← rho_mass,← integral_add (rho_i _) (rho_i _)]
    exact integral_congr_ae (hr i)
  have hp : pot V ((k-j) none) + pot V (j none) = pot V (k none) := by
    unfold pot
    rw [← integral_add (pot_int h.well hd) (pot_int h.well hj)]
    apply integral_congr_ae
    filter_upwards [hr none] with x hx
    rw [← mul_add,hx]
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => he (some a))
  rw [Finset.sum_add_distrib] at ht
  change q V l (k-j) ≤ _
  have eq : q V l (k-j) + q V l j = q V l k := by
    unfold q
    linear_combination ht - l * he none - hp
  linarith [h.nn hj]

def IsPair (k j : D) := ∀ᵐ p : Z, j p.swap = conj (k p)

set_option maxHeartbeats 900000 in
lemma IsPair.adj {k j : D} (h : IsPair k j) (f g : Cx) :
    inner ℂ f (op k g) = inner ℂ (op j f) g := by
  rw [op_ip,← inner_conj_symm (op j f) g,op_ip,L2.inner_def,L2.inner_def,← integral_conj]
  refine Eq.trans ?_ (integral_prod_swap (μ := volume) (ν := volume)
    (fun p : Z => conj (inner ℂ (ten g f p) (j p))))
  apply integral_congr_ae
  filter_upwards [h,ten_ae f g, (Measure.measurePreserving_swap (μ := (volume : Measure X))
    (ν := (volume : Measure X))).quasiMeasurePreserving.ae (ten_ae g f)] with p he h1 h2
  simp only [RCLike.inner_apply',h1,h2,he,map_mul,RCLike.conj_conj,Prod.fst_swap,Prod.snd_swap]
  ring

-- 对自旋求和。
abbrev S := Fin 2
abbrev Spin := PiLp 2 (fun _ : S => Cx)
abbrev Mat := S → S → Jet
abbrev Vec := S → Orb
def vec (f : Vec) : Spin := WithLp.toLp 2 (fun a => f a none)
def block (f : Vec) (g : Spin) : Mat := fun a b => tensor (f a) (g b)
def act (K : Mat) (f : Spin) : Spin :=
  WithLp.toLp 2 (fun a => ∑ b, op (K a b none) (f b))
def mass (K : Mat) := ∑ a, ∑ b, ‖K a b none‖^2
def cost (V : X → ℝ) (l : ℝ) (K : Mat) := ∑ a, ∑ b, q V l (K a b)
def Nice (K : Mat) := ∀ a b, IsJet (K a b)
def Sym (K : Mat) := ∀ a b, IsPair (K a b none) (K b a none)
def OK (K : Mat) := ∀ f, 0 ≤ (inner ℂ f (act K f)).re ∧ ‖act K f‖^2 ≤ ‖f‖^2

lemma act_at (K : Mat) (f : Spin) (a) : act K f a = ∑ b, op (K a b none) (f b) := rfl
lemma vec_at (u : Vec) (a) : vec u a = u a none := rfl

lemma act_sub (K J : Mat) (f : Spin) : act (K-J) f = act K f - act J f := by
  apply PiLp.ext
  intro a
  simp only [act_at,PiLp.sub_apply,Pi.sub_apply,op_sub,Finset.sum_sub_distrib]
lemma act_add (K J : Mat) (f : Spin) : act (K+J) f = act K f + act J f := by
  apply PiLp.ext
  intro a
  simp only [act_at,PiLp.add_apply,Pi.add_apply,op_add,Finset.sum_add_distrib]
lemma act_scale (t : ℝ) (K : Mat) (f : Spin) : act (t • K) f = t • act K f := by
  apply PiLp.ext
  intro a
  simp only [act_at,PiLp.smul_apply,Pi.smul_apply,op_scale,Finset.smul_sum]
set_option maxHeartbeats 900000 in
lemma act_block (u : Vec) (g f : Spin) :
    act (block u g) f = inner ℂ g f • vec u := by
  apply PiLp.ext
  intro a
  rw [PiLp.smul_apply]
  simp only [act_at,block,tensor,op_ten,PiLp.smul_apply,vec_at,PiLp.inner_apply,
    Finset.sum_smul]

def action (K : Mat) : Spin →ₗ[ℂ] Spin where
  toFun := act K
  map_add' := by
    intro f g
    apply PiLp.ext
    intro a
    simp only [act_at,PiLp.add_apply,op_add_r,Finset.sum_add_distrib]
  map_smul' := by
    intro t f
    apply PiLp.ext
    intro a
    simp only [act_at,PiLp.smul_apply,op_smul_r,Finset.smul_sum,RingHom.id_apply]

lemma act_diff (K : Mat) (f g : Spin) (c : ℂ) :
    act K (f - c • g) = act K f - c • act K g := by
  change action K _ = action K _ - c • action K _
  rw [map_sub,map_smul]

lemma Sym.adj {K : Mat} (h : Sym K) (f g : Spin) :
    inner ℂ f (act K g) = inner ℂ (act K f) g := by
  simp only [PiLp.inner_apply,act_at,inner_sum,sum_inner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (h b a).adj _ _

lemma mass_nn (K : Mat) : 0 ≤ mass K := by unfold mass; positivity
lemma mass_scale (t : ℝ) (K : Mat) : mass (t • K) = t^2 * mass K := by
  simp only [mass,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

set_option maxHeartbeats 900000 in
lemma mass_sub (K : Mat) (f : Vec) (g : Spin) :
    mass (K - block f g) = mass K - 2 * (inner ℂ (vec f) (act K g)).re +
      ‖vec f‖^2 * ‖g‖^2 := by
  have he (k : D) (u v : Cx) :
      ‖k - ten u v‖^2 = ‖k‖^2 - 2 * (inner ℂ u (op k v)).re + ‖u‖^2 * ‖v‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),ten_sq,op_ip,← inner_conj_symm k (ten u v),RCLike.conj_re]
    rfl
  simp only [mass,Pi.sub_apply,block,tensor,he,PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,
    vec_at,act_at,inner_sum,Complex.re_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

lemma IsJet.zero : IsJet 0 := by
  intro a t
  simp only [Pi.zero_apply,map_zero]
  exact hasDerivAt_const _ _

lemma Nice.sub {K J : Mat} (h : Nice K) (g : Nice J) : Nice (K-J) :=
  fun a b => (h a b).sub (g a b)
lemma Nice.add {K J : Mat} (h : Nice K) (g : Nice J) : Nice (K+J) :=
  fun a b => (h a b).add (g a b)
lemma Nice.scale {K : Mat} (h : Nice K) (t : ℝ) : Nice (t • K) :=
  fun a b => (h a b).scale t
lemma block_reg {f : Vec} (h : ∀ a, IsOrb (f a)) (g : Spin) : Nice (block f g) :=
  fun a _ => ten_reg (h a) _

lemma cost_scale (V : X → ℝ) (l t : ℝ) (K : Mat) :
    cost V l (t • K) = t^2 * cost V l K := by
  simp only [cost,Pi.smul_apply,q_scale,Finset.mul_sum]

lemma Bottom.cost_nn (h : Bottom V l) {K : Mat} (hk : Nice K) : 0 ≤ cost V l K :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h.nn (hk a b)

set_option maxHeartbeats 900000 in
lemma mass_plus (K : Mat) (t : ℝ) (f : Vec) (g : Spin) :
    mass (K + t • block f g) = mass K + 2*t * (inner ℂ (vec f) (act K g)).re +
      t^2 * (‖vec f‖^2 * ‖g‖^2) := by
  have he (k : D) (u v : Cx) :
      ‖k + t • ten u v‖^2 = ‖k‖^2 + 2*t * (inner ℂ u (op k v)).re +
        t^2 * (‖u‖^2 * ‖v‖^2) := by
    rw [norm_add_sq (𝕜 := ℂ),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ten_sq,
      show t • ten u v = (t:ℂ) • ten u v from (Complex.coe_smul t _).symm,inner_smul_right,op_ip,← inner_conj_symm k (ten u v)]
    simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,zero_mul,sub_zero]
    ring
  simp only [mass,Pi.add_apply,Pi.smul_apply,block,tensor,he,PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,
    vec_at,act_at,inner_sum,Complex.re_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

set_option maxHeartbeats 900000 in
lemma Sym.plus {K J : Mat} (h : Sym K) (j : Sym J) : Sym (K+J) := by
  intro a b
  filter_upwards [h a b,j a b,Lp.coeFn_add (K a b none) (J a b none),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Lp.coeFn_add (K b a none) (J b a none))]
    with p h1 h2 h3 h4
  simp only [Pi.add_apply] at *
  rw [h3,h4,h1,h2,map_add]

set_option maxHeartbeats 900000 in
lemma Sym.scale {K : Mat} (h : Sym K) (t : ℝ) : Sym (t • K) := by
  intro a b
  filter_upwards [h a b,Lp.coeFn_smul t (K a b none),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Lp.coeFn_smul t (K b a none))]
    with p h1 h2 h3
  simp only [Pi.smul_apply] at *
  rw [h2,h3,h1]
  simp [Complex.real_smul]

set_option maxHeartbeats 900000 in
lemma block_pair (f g : Vec) (a b : S) :
    IsPair (block f (vec g) a b none) (block g (vec f) b a none) := by
  filter_upwards [ten_ae (f a none) (g b none),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ten_ae (g b none) (f a none))]
    with p h1 h2
  simp only [block,vec_at,tensor,h1,h2,map_mul,RCLike.conj_conj,Prod.fst_swap,Prod.snd_swap]
  ring

set_option maxHeartbeats 900000 in
lemma Sym.trim {K : Mat} (h : Sym K) (f g : Vec) :
    Sym (K - block f (vec g) - block g (vec f)) := by
  intro a b
  let L := block f (vec g)
  let N := block g (vec f)
  have ha (a b) : ∀ᵐ p, (K-L-N) a b none p = K a b none p - L a b none p - N a b none p := by
    filter_upwards [Lp.coeFn_sub (K a b none) (L a b none),
      Lp.coeFn_sub (K a b none-L a b none) (N a b none)] with p hp hp'
    simp only [Pi.sub_apply] at *
    rw [hp',hp]
  filter_upwards [ha a b,Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ha b a),
    h a b,block_pair f g a b,block_pair g f a b] with p h1 h2 he h3 h4
  change (K-L-N) b a none p.swap = conj ((K-L-N) a b none p)
  rw [h1,h2,he,show N b a none p.swap = conj (L a b none p) from h3,
    show L b a none p.swap = conj (N a b none p) from h4,map_sub,map_sub,sub_right_comm]

def seed (u : J) : Vec := fun a => if a = 0 then liftJ u else 0
def column (K : Mat) (u : J) : Vec := fun a i => op (K a 0 i) (toC (val u))

lemma seed_reg {u : J} (gu : good u) (a) : IsOrb (seed u a) := by
  unfold seed
  split
  · exact lift_reg gu
  exact IsOrb.zero

lemma seed_norm {u : J} (hu : ‖val u‖ = 1) : ‖vec (seed u)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp [vec_at,seed,Fin.sum_univ_two,liftJ,toC_norm,show ‖u none‖ = 1 from hu]

lemma op_zero (k : D) : op k 0 = 0 := by
  simpa using op_smul_r k 0 0
lemma ten_zero (u : Cx) : ten u 0 = 0 :=
  norm_eq_zero.mp (by simp [ten_norm])

lemma column_eq (K : Mat) (u : J) : vec (column K u) = act K (vec (seed u)) := by
  apply PiLp.ext
  intro a
  simp [act_at,vec_at,column,seed,liftJ,val,Fin.sum_univ_two,op_zero]

lemma column_reg {K : Mat} (h : Nice K) (u : J) (a) : IsOrb (column K u a) :=
  op_reg (h a 0) _

set_option maxHeartbeats 900000 in
lemma Bottom.right_cut (h : Bottom V l) {K : Mat} (hk : Nice K)
    {u : J} (hu : ‖val u‖ = 1) :
    cost V l (K - block (column K u) (vec (seed u))) ≤ cost V l K := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b = 0
  · subst b
    simpa only [Pi.sub_apply,block,column,vec_at,seed,if_true,liftJ,val,MPos.drop] using!
      h.drop (hk a 0) (show ‖toC (val u)‖ = 1 by rw [toC_norm,hu])
  have hz : block (column K u) (vec (seed u)) a b = 0 := by
    ext i
    simp [block,tensor,vec_at,seed,hb,ten_zero]
  rw [Pi.sub_apply,Pi.sub_apply,hz,sub_zero]

set_option maxHeartbeats 900000 in
lemma seed_q {u : J} (hu : Q V l u = 0) (f : Spin) (a b : S) :
    q V l (block (seed u) f a b) = 0 := by
  change q V l (tensor (seed u a) (f b)) = 0
  unfold seed
  split
  · rw [q_ten,hu,zero_mul]
  have h0 : tensor 0 (f b) = 0 := by
    funext i
    exact norm_eq_zero.mp (by simp [tensor,ten_norm])
  rw [h0]
  have hp : pot V 0 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [rho_row (0:D),row_sub (0:D) 0] with x hx hy
    simp only [sub_zero,sub_self] at hy
    simp [hx,hy]
  simp [q,hp]

lemma Bottom.left_cut (h : Bottom V l) {K : Mat} (hk : Nice K)
    {u : J} (gu : good u) (hu : Q V l u = 0) (f : Spin) :
    cost V l (K - block (seed u) f) ≤ cost V l K :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    h.cut (hk a b) (block_reg (seed_reg gu) f a b) (seed_q hu f a b)

set_option maxHeartbeats 900000 in
lemma Bottom.put (h : Bottom V l) {K : Mat} (hk : Nice K)
    {u : J} (gu : good u) (hu : Q V l u = 0) (f : Spin) (t : ℝ) :
    cost V l (K + t • block (seed u) f) ≤ cost V l K := by
  rw [← sub_neg_eq_add,← neg_smul]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    h.cut (hk a b) (((block_reg (seed_reg gu) f).scale (-t)) a b) ?_
  rw [Pi.smul_apply,Pi.smul_apply,q_scale,seed_q hu, mul_zero]

-- 在上游核函数与 L² 等价类之间转换。
def Rep (M : Mat) (K : Kernel) := ∀ a b, ∀ᵐ p : Z, M a b none p = K a b p.1 p.2

def raw (M : Mat) : Kernel := fun a b x y => M a b none (x,y)
def rawGrad (M : Mat) := fun (a b : S) (i : A) (x y : X) => M a b (some i) (x,y)

lemma rep_raw (M : Mat) : Rep M (raw M) := fun _ _ => ae_of_all _ fun _ => rfl

variable {M : Mat} {K : Kernel} {N : ℝ}

lemma Rep.tr (h : Rep M K) : mass M = trace K :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => sqHa (h a b)

lemma Rep.grad (h : Rep M K) (g : Nice M) : IsWeakGradX K (rawGrad M) := by
  intro φ hp hc a b i
  refine Eq.trans ?_ ((g a b i).weak φ hp hc)
  exact integral_congr_ae ((h a b).mono fun x hx => by simp only [hx])

set_option maxHeartbeats 900000 in
lemma Rep.kin (h : Rep M K) (g : Nice M) :
    kinetic K = (1/2:ℝ) * ∑ a, ∑ b, ∑ i : A, ‖M a b (some i)‖^2 := by
  let E := (1/2:ℝ) * ∑ a, ∑ b, ∑ i : A, ‖M a b (some i)‖^2
  change _ = E
  unfold kinetic
  rw [← csInf_singleton E]
  apply congrArg sInf
  ext e
  constructor
  · rintro ⟨G,hG,hw,rfl⟩
    apply Set.mem_singleton_iff.mpr
    refine congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_)
    have he : ∀ᵐ p : Z, M a b (some i) p = G a b i p.1 p.2 := by
      apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
        ((hG a b i).locallyIntegrable (by norm_num))
      intro φ hp hc
      have hp' := hp.of_le (show (1:WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
      have hd := neg_injective (((h.grad g φ hp' hc a b i).symm).trans (hw φ hp' hc a b i))
      simpa only [rawGrad,Complex.real_smul,mul_comm (φ _ : ℂ)] using hd
    exact (sqHa he).symm
  · rintro (rfl : e = E)
    refine ⟨rawGrad M,fun a b i => Lp.memLp _,h.grad g,?_⟩
    exact congrArg ((1/2:ℝ) * ·) (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => sqH _)

set_option maxHeartbeats 900000 in
lemma Rep.eval (h : Rep M K) {f : Spin} {v : S → X → ℂ}
    (hf : ∀ a, ∀ᵐ x, f a x = v a x) (a : S) :
    ∀ᵐ x, act M f a x = OMA.S_muller_functional_minimizer_density_positive.apply K v a x := by
  have he (b : S) : ∀ᵐ x, op (M a b none) (f b) x = ∫ y, K a b x y * v b y := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (h a b),
      op_raw (M a b none) (f b)] with x hx hy
    rw [hy]
    apply integral_congr_ae
    filter_upwards [hx,hf b] with y hk hv
    rw [hk,hv]
  rw [act_at]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun b => op (M a b none) (f b)),
    ae_all_iff.mpr he] with x hx hy
  exact hx.trans (Finset.sum_congr rfl fun b _ => hy b)

set_option maxHeartbeats 900000 in
lemma Rep.positive (h : Rep M K) {f : Spin} {v : S → X → ℂ}
    (hf : ∀ a, ∀ᵐ x, f a x = v a x) :
    (0 ≤ (inner ℂ f (act M f)).re ∧ ‖act M f‖^2 ≤ ‖f‖^2) ↔
      (0 ≤ (∑ a, ∫ x, conj (v a x) * OMA.S_muller_functional_minimizer_density_positive.apply K v a x).re ∧
       ∑ a, ∫ x, ‖OMA.S_muller_functional_minimizer_density_positive.apply K v a x‖^2 ≤
       ∑ a, ∫ x, ‖v a x‖^2) := by
  have e : inner ℂ f (act M f) =
      ∑ a, ∫ x, conj (v a x) * OMA.S_muller_functional_minimizer_density_positive.apply K v a x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf a,h.eval hf a] with x hx hy
    rw [RCLike.inner_apply',hx,hy]
  rw [e,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    Finset.sum_congr rfl (fun a _ => sqHa (h.eval hf a)),
    Finset.sum_congr rfl (fun a _ => sqHa (hf a))]

set_option maxHeartbeats 900000 in
lemma of_state (h : IsState K N) : ∃ M, Rep M K ∧ Nice M ∧ Sym M ∧ OK M ∧ mass M = N := by
  obtain ⟨hK,hs,ho,ht,G,hG,hw⟩ := h
  let M : Mat := fun a b i => Option.elim i ((hK a b).toLp _) (fun j => (hG a b j).toLp _)
  have hm : Rep M K := fun a b => (hK a b).coeFn_toLp
  refine ⟨M,hm,?_,?_,?_,hm.tr.trans ht⟩
  · intro a b i
    apply weakD.dx
    intro φ hp hc
    refine Eq.trans ?_ ((hw φ hp hc a b i).trans ?_)
    · exact integral_congr_ae ((hm a b).mono fun x hx => by simp only [hx])
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [(hG a b i).coeFn_toLp] with p he
    exact congrArg (· * (φ p : ℂ)) he.symm
  · intro a b
    filter_upwards [hm a b,hs a b,Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hm b a)]
      with p he h1 h2
    exact h2.trans (h1.trans (congrArg conj he.symm))
  · intro f
    exact (hm.positive (f := f) (v := fun a => f a) (fun _ => ae_of_all _ fun _ => rfl)).mpr
      (ho _ fun a => Lp.memLp (f a))

set_option maxHeartbeats 900000 in
lemma make_state (g : Nice M) (s : Sym M) (o : OK M) (t : mass M = N) : IsState (raw M) N := by
  refine ⟨fun a b => Lp.memLp (M a b none),s,?_,(rep_raw M).tr.symm.trans t,rawGrad M,
    fun a b i => Lp.memLp (M a b (some i)), (rep_raw M).grad g⟩
  intro f hf
  let u : Spin := WithLp.toLp 2 (fun a => (hf a).toLp _)
  exact ((rep_raw M).positive (f := u) (v := f) (fun a => (hf a).coeFn_toLp)).mp (o u)

def dens (M : Mat) (x : X) := ∑ a, ∑ b, rho (M a b none) x

set_option maxHeartbeats 900000 in
lemma Rep.dens (h : Rep M K) : MPos.dens M =ᵐ[volume] density K := by
  have hh (a b : S) : ∀ᵐ x, rho (M a b none) x = ∫ y, ‖K a b x y‖^2 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (h a b)] with x hx
    exact integral_congr_ae (hx.mono fun y hy => by simp only [hy])
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hh a))] with x hx
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hx a b

lemma rho_le (M : Mat) (a b : S) (x : X) : rho (M a b none) x ≤ dens M x :=
  (Finset.single_le_sum (f := fun j => rho (M a j none) x) (fun _ _ => rho_nn _ _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun i => ∑ j, rho (M i j none) x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => rho_nn _ _) (Finset.mem_univ a))

lemma density_nn (K : Kernel) (x : X) : 0 ≤ density K x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma Rep.int (h : Rep M K) : Integrable (density K) := by
  apply Integrable.congr _ h.dens
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => rho_i (M a b none)

set_option maxHeartbeats 900000 in
lemma exc_ne (g : Nice M) (hN : 0 < mass M) :
    (∑ a, ∑ b, exc (M a b none)) ≠ 0 := by
  have nn (a b) : 0 ≤ exc (M a b none) :=
    integral_nonneg fun p => div_nonneg (sq_nonneg _) dist_nonneg
  intro he
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
    (fun b _ => nn a b))).mp he
  have hb (a) (ha' : a ∈ Finset.univ) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => nn a b)).mp (ha a ha')
  exact hN.ne' (Finset.sum_eq_zero fun a ha' => Finset.sum_eq_zero
    fun b hb' => exc_mass (g a b) (hb a ha' b hb'))

lemma const_zero {c : ℝ} (h : Integrable (fun _ : X => c)) : c = 0 := by
  rcases integrable_const_iff.mp h with h' | h'
  · exact h'
  · exact False.elim (by simpa using h'.measure_univ_lt_top)

-- 交换项落在 X × X 的被积函数中。减去非零常数后不再 Bochner 可积，积分按定义取零。
set_option maxHeartbeats 900000 in
lemma pair_zero (hρ : Integrable (density K)) {c : ℝ} (hc : c ≠ 0) :
    (∫ p : Z, density K p.1 * density K p.2 / dist p.1 p.2 - c) = 0 := by
  apply integral_undef
  intro hi
  obtain ⟨x,hx⟩ := (Integrable.prod_right_ae (μ := volume) (ν := volume) hi).exists
  apply hc
  apply const_zero
  let B := ball x 1
  have hb : Integrable (B.indicator (fun _ => |c|)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine ((hx.abs.add (hρ.const_mul (density K x))).add hb).mono' aestronglyMeasurable_const
    (ae_of_all _ fun y => ?_)
  simp only [Real.norm_eq_abs,Pi.add_apply]
  have hd := mul_nonneg (density_nn K x) (density_nn K y)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
    exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) hd)
  rw [indicator_of_notMem hy,add_zero]
  have d : 1 ≤ dist x y := by simpa [B,mem_ball,dist_comm] using hy
  have le := div_le_self hd d
  have ge := div_nonneg hd (dist_nonneg (x := x) (y := y))
  apply abs_le.mpr
  constructor
  · linarith [le_abs_self (density K x * density K y / dist x y - c)]
  · linarith [neg_le_abs (density K x * density K y / dist x y - c)]

set_option maxHeartbeats 900000 in
lemma Rep.cost_eq (h : Rep M K) (g : Nice M) (hN : 0 < mass M)
    {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) (R : Fin m → X) (l : ℝ) :
    2 * energy (coulomb z R) K = cost (W z R) l M + l * mass M := by
  have e : (∑ a, ∑ b, ∫ p : Z, ‖K a b p.1 p.2‖^2 / dist p.1 p.2) =
      ∑ a, ∑ b, exc (M a b none) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact integral_congr_ae ((h a b).mono fun p hp => by simp only [hp])
  have hp : 2 * (∫ x, coulomb z R x * density K x) =
      ∑ a, ∑ b, pot (W z R) (M a b none) := by
    have hi (a b) := pot_int (well hz R) (g a b)
    have h' (a) : Integrable (fun x => ∑ b, W z R x * rho (M a b none) x) :=
      integrable_finsetSum _ fun b _ => hi a b
    rw [← integral_const_mul]
    refine Eq.trans (b := ∫ x, ∑ a, ∑ b, W z R x * rho (M a b none) x) ?_ ?_
    · apply integral_congr_ae
      filter_upwards [h.dens] with x hx
      have hw : 2 * coulomb z R x = W z R x := by
        simp [W,coulomb,Finset.mul_sum,mul_div_assoc]
      rw [← hx,← mul_assoc,hw]
      simp only [MPos.dens,Finset.mul_sum]
    rw [integral_finsetSum _ (fun a _ => h' a)]
    exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ (fun b _ => hi a b)
  unfold OMA.S_muller_functional_minimizer_density_positive.energy
  rw [e,pair_zero h.int (mul_ne_zero (by norm_num) (exc_ne g hN)),h.kin g]
  simp only [mul_zero,add_zero, mul_sub, hp]
  simp only [cost,q,mass,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

set_option maxHeartbeats 900000 in
lemma Rep.minimum (h : Rep M K) (g : Nice M) (hN : 0 < N) (hm : mass M = N)
    {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) {R : Fin m → X}
    (hb : Bottom (W z R) l)
    (hmin : energy (coulomb z R) K = groundEnergy (coulomb z R) N)
    {T : Mat} (ht : Nice T) (hs : Sym T) (ho : OK T) (hn : mass T = N) :
    cost (W z R) l M ≤ cost (W z R) l T := by
  let F := {e | ∃ A, IsState A N ∧ e = energy (coulomb z R) A}
  have bd : BddBelow F := by
    refine ⟨l*N/2,?_⟩
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨J,hj,gj,_,_,mj⟩ := of_state hA
    have eq := hj.cost_eq gj (mj.symm ▸ hN) hz R l
    rw [mj] at eq
    linarith [hb.cost_nn gj]
  have he : energy (coulomb z R) K ≤ energy (coulomb z R) (raw T) :=
    hmin.trans_le (csInf_le bd ⟨raw T, make_state ht hs ho hn,rfl⟩)
  have eq := h.cost_eq g (hm.symm ▸ hN) hz R l
  have eq' := (rep_raw T).cost_eq ht (hn.symm ▸ hN) hz R l
  rw [hm] at eq
  rw [hn] at eq'
  linarith

-- 压缩到最低轨道的正交补。沿该轨道补回迹，保持算子正性及收缩性。
def perp (e f : Spin) := f - inner ℂ e f • e

lemma self_ip (x : Spin) : inner ℂ x x = (↑(‖x‖^2) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

lemma self_one {e : Spin} (h : ‖e‖ = 1) : inner ℂ e e = 1 := by simp [self_ip,h]
lemma perp_orth {e : Spin} (h : ‖e‖ = 1) (x : Spin) : inner ℂ e (perp e x) = 0 := by
  rw [perp,inner_sub_right,inner_smul_right,self_one h,mul_one,sub_self]
lemma perp_proj {e : Spin} (x y : Spin) :
    inner ℂ x (perp e y) = inner ℂ (perp e x) y := by
  rw [perp,perp,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    inner_conj_symm,mul_comm]
lemma perp_le {e : Spin} (h : ‖e‖ = 1) (x : Spin) : ‖perp e x‖^2 ≤ ‖x‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (pyth x e h)
lemma perp_zero {e : Spin} (h : ‖e‖ = 1) : perp e e = 0 := by
  rw [perp,self_one h,one_smul,sub_self]

lemma rs (t : ℝ) (x : Spin) : t • x = (t:ℂ) • x := (Complex.coe_smul t x).symm
lemma ip_scale (x y : Spin) (t : ℝ) :
    (inner ℂ x (t • y)).re = t * (inner ℂ x y).re := by
  rw [rs,inner_smul_right]
  simp

lemma ip_proj (f e : Spin) : (inner ℂ f (inner ℂ e f • e)).re = ‖inner ℂ e f‖^2 := by
  rw [inner_smul_right,← inner_conj_symm f e,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

lemma ortho_sq (x y : Spin) (h : inner ℂ x y = 0) :
    ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),h]
  simp

set_option maxHeartbeats 900000 in
lemma pass_ok {e : Spin} (ne : ‖e‖ = 1) {M T : Mat} (ho : OK M)
    {t s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : ∀ f, act T f = t • perp e (act M (perp e f)) + s • (inner ℂ e f • e)) : OK T := by
  intro f
  rw [he]
  let y := act M (perp e f)
  have hp := ho (perp e f)
  constructor
  · rw [inner_add_right,Complex.add_re,ip_scale,ip_scale,perp_proj,ip_proj]
    exact add_nonneg (mul_nonneg ht hp.1) (mul_nonneg hs (sq_nonneg _))
  have ha : inner ℂ (t • perp e y) (s • (inner ℂ e f • e)) = 0 := by
    rw [rs,rs s,inner_smul_left,inner_smul_right,inner_smul_right,
      ← inner_conj_symm (perp e y) e,perp_orth ne]
    simp
  rw [ortho_sq _ _ ha,norm_smul,norm_smul,norm_smul,ne,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hs]
  refine le_trans (add_le_add ?_ ?_) (pyth f e ne).le
  · exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ht') 2).trans
      ((perp_le ne y).trans hp.2)
  · exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hs') _

def removed (M : Mat) (u w : Vec) := M - block w (vec u) - block u (vec w)
def compressed (M : Mat) (u w : Vec) (c : ℝ) := removed M u w + c • block u (vec u)

set_option maxHeartbeats 900000 in
lemma compressed_act {e w : Vec} (hs : Sym M) (hw : vec w = act M (vec e))
    {c : ℝ} (hc : inner ℂ (vec e) (vec w) = c) (f : Spin) :
    act (compressed M e w c) f = perp (vec e) (act M (perp (vec e) f)) := by
  have ip : inner ℂ (vec e) (act M f) = inner ℂ (vec w) f := by rw [hs.adj,hw]
  rw [compressed,removed,act_add,act_sub,act_sub,act_scale,act_block,act_block,act_block,
    perp,perp,act_diff,← hw,inner_sub_right,ip,inner_smul_right,hc,rs]
  module

set_option maxHeartbeats 900000 in
lemma removed_mass {e w : Vec} (hs : Sym M) (ne : ‖vec e‖ = 1) (hw : vec w = act M (vec e))
    {c : ℝ} (hc : inner ℂ (vec e) (vec w) = c) :
    mass (removed M e w) = mass M - 2*‖vec w‖^2 + 2*c^2 := by
  rw [removed,mass_sub,mass_sub,act_sub,act_block,inner_sub_right,inner_smul_right,hs.adj (vec e) (vec w),
    ← hw,hc,self_ip,ne]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im]
  ring

set_option maxHeartbeats 900000 in
lemma compressed_mass {e w : Vec} (hs : Sym M) (ne : ‖vec e‖ = 1) (hw : vec w = act M (vec e))
    {c : ℝ} (hc : inner ℂ (vec e) (vec w) = c) :
    mass (compressed M e w c) = mass M - 2*‖vec w‖^2 + c^2 := by
  have ip : inner ℂ (vec w) (vec e) = c := by
    rw [← inner_conj_symm (vec w) (vec e),hc,Complex.conj_ofReal]
  rw [compressed,mass_plus,removed_mass hs ne hw hc]
  have eq : act (removed M e w) (vec e) = -(c:ℂ) • vec e := by
    rw [removed,act_sub,act_sub,act_block,act_block,← hw,self_one ne,one_smul,sub_self,ip,
      zero_sub,neg_smul]
  rw [eq,inner_smul_right,self_one ne,ne]
  simp only [mul_one,Complex.neg_re,Complex.ofReal_re]
  ring

set_option maxHeartbeats 900000 in
lemma real_diag (hs : Sym M) (e : Spin) : inner ℂ e (act M e) = ((inner ℂ e (act M e)).re : ℂ) := by
  have h : conj (inner ℂ e (act M e)) = inner ℂ e (act M e) :=
    (inner_conj_symm _ _).trans (hs.adj _ _).symm
  have h' := congrArg Complex.im h
  rw [Complex.conj_im] at h'
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

set_option maxHeartbeats 900000 in
lemma occ_le (hs : Sym M) (ho : OK M) (e : Spin) :
    ‖act M e‖^2 ≤ (inner ℂ e (act M e)).re := by
  let w := act M e
  have a : (inner ℂ w (act M w)).re ≤ ‖w‖^2 := by
    calc
      _ ≤ ‖inner ℂ w (act M w)‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖act M w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖^2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (ho w).2 (norm_nonneg _)) (norm_nonneg _)
  have b := (ho (e - (1:ℂ) • w)).1
  rw [act_diff,one_smul,one_smul,inner_sub_left,inner_sub_right,inner_sub_right,hs.adj e w] at b
  change 0 ≤ (inner ℂ e w - inner ℂ w w - (inner ℂ w w - inner ℂ w (act M w))).re at b
  rw [self_ip,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.ofReal_re] at b
  change ‖w‖^2 ≤ (inner ℂ e w).re
  linarith

set_option maxHeartbeats 900000 in
lemma rescale {N B : ℝ} (hN : 0 < N) (hlo : N - 1 < B) :
    ∃ t s : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ t^2 * B + s^2 = N := by
  rcases le_or_gt N 1 with h|h
  · refine ⟨0,Real.sqrt N,le_rfl,zero_lt_one,Real.sqrt_nonneg _,?_,by simp [Real.sq_sqrt hN.le]⟩
    exact (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa⟩)
  have hp : 0 < B := by linarith
  have hp' : 0 ≤ (N-1)/B := div_nonneg (by linarith) hp.le
  refine ⟨Real.sqrt ((N-1)/B),1,Real.sqrt_nonneg _,?_,zero_le_one,le_rfl,?_⟩
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact (div_lt_one hp).mpr hlo)
  rw [Real.sq_sqrt hp',div_mul_cancel₀ _ hp.ne',one_pow,sub_add_cancel]

-- 如果原核未在最低轨道上取恒等作用，则压缩后可把其余部分乘以严格小于 1 的数。
-- 只要平移后的能量为正，新核就有严格更小的能量。
set_option maxHeartbeats 900000 in
lemma improve (hb : Bottom V l) (g : Nice M) (sym : Sym M) (ok : OK M)
    (hm : 0 < mass M) (hp : 0 < cost V l M)
    {u : J} (gu : good u) (nu : ‖val u‖ = 1) (qu : Q V l u = 0)
    (hfix : act M (vec (seed u)) ≠ vec (seed u)) :
    ∃ T, Nice T ∧ Sym T ∧ OK T ∧ mass T = mass M ∧ cost V l T < cost V l M := by
  let e := seed u
  let w := column M u
  let c := (inner ℂ (vec e) (act M (vec e))).re
  have ne : ‖vec e‖ = 1 := seed_norm nu
  have hw : vec w = act M (vec e) := column_eq _ _
  have hc : inner ℂ (vec e) (vec w) = c := by rw [hw]; exact real_diag sym (vec e)
  have ha : ‖vec w‖^2 ≤ c := by rw [hw]; exact occ_le sym ok (vec e)
  have hc1 : c < 1 := by
    by_contra! h
    have h0 : ‖vec e - vec w‖^2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ),ne,hc]
      change (1:ℝ)^2 - 2 * c + ‖vec w‖^2 ≤ 0
      linarith
    apply hfix
    change act M (vec e) = vec e
    rw [← hw]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm h0 (sq_nonneg _))))).symm
  let B := compressed M e w c
  have hB : mass M - 1 < mass B := by
    rw [show B = _ from rfl,compressed_mass sym ne hw hc]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc1.ne)]
  obtain ⟨t,s,ht,ht',hs,hs',hts⟩ := rescale hm hB
  let P := block e (vec e)
  let T := t • B + s • P
  have gP : Nice P := block_reg (seed_reg gu) _
  have sP : Sym P := block_pair e e
  have gr : Nice (M - block w (vec e)) := g.sub (block_reg (column_reg g u) _)
  have gd : Nice (removed M e w) := gr.sub (block_reg (seed_reg gu) _)
  have gb : Nice B := gd.add (gP.scale c)
  have sb : Sym B := (sym.trim w e).plus (sP.scale c)
  have ea (f : Spin) : act B f = perp (vec e) (act M (perp (vec e) f)) :=
    compressed_act sym hw hc f
  refine ⟨T,(gb.scale t).add (gP.scale s),(sb.scale t).plus (sP.scale s),
    pass_ok ne ok ht ht'.le hs hs' ?_,?_,?_⟩
  · intro f
    rw [show T = _ from rfl,act_add,act_scale,act_scale,ea,show P = _ from rfl,act_block]
  · have hz : act B (vec e) = 0 := by
      rw [ea,perp_zero ne,show act M 0 = 0 from (action M).map_zero]
      simp [perp]
    unfold T P
    rw [mass_plus,mass_scale,act_scale,hz,ne]
    simpa using hts
  have b1 : cost V l (M - block w (vec e)) ≤ cost V l M := hb.right_cut g nu
  have b2 : cost V l (removed M e w) ≤ cost V l M :=
    (hb.left_cut gr gu qu (vec w)).trans b1
  have b3 : cost V l B ≤ cost V l M := (hb.put gd gu qu (vec e) c).trans b2
  have b4 : cost V l T ≤ cost V l (t • B) := hb.put (gb.scale t) gu qu (vec e) s
  rw [cost_scale] at b4
  exact b4.trans_lt ((mul_le_mul_of_nonneg_left b3 (sq_nonneg t)).trans_lt
    (mul_lt_of_lt_one_left hp (by nlinarith)))

set_option maxHeartbeats 900000 in
lemma fixed_pos {u : J} (hu : ∀ᵐ x, 0 < val u x)
    (he : act M (vec (seed u)) = vec (seed u)) : ∀ᵐ x, 0 < dens M x := by
  have h : op (M 0 0 none) (toC (val u)) = toC (val u) := by
    have k := congrArg (fun f : Spin => f 0) ((column_eq M u).trans he)
    simpa only [vec_at,column,seed,if_true,liftJ,val] using k
  have hr := op_row (M 0 0 none) (toC (val u))
  rw [h] at hr
  filter_upwards [hr,hu,toC_ae (val u),rho_row (M 0 0 none)] with x hx hp hx' hy
  refine lt_of_lt_of_le ?_ (rho_le M 0 0 x)
  rw [hy]
  apply sq_pos_of_ne_zero
  intro hz
  rw [norm_eq_zero.mp hz,inner_zero_left,hx'] at hx
  exact hp.ne' (Complex.ofReal_eq_zero.mp hx)

set_option maxHeartbeats 900000 in
lemma zero_pos (h : Bottom V l) (g : Nice M) (hn : 0 < mass M)
    (he : cost V l M = 0) : ∀ᵐ x, 0 < dens M x := by
  obtain ⟨a,b,hab⟩ : ∃ a b, 0 < ‖M a b none‖^2 := by
    by_contra! h
    exact hn.not_ge (Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => h a b)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
    (fun b _ => h.nn (g a b)))).mp he
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => h.nn (g a b))).mp
    (ha a (Finset.mem_univ a)) b (Finset.mem_univ b)
  exact (h.pos (g a b) hab hb).mono fun x hx => hx.trans_le (rho_le M a b x)

-- 利用局部紧性与负能量试探函数证明标量极小值可达。
def avg (f : L) (r : ℝ) (x : X) := ∫ y in ball (0:X) r, f (x+y)

def χ (r : ℝ) : L :=
  indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne (1 : ℝ) (s := ball (0:X) r)

set_option maxHeartbeats 900000 in
lemma avg_ip (f : L) (r : ℝ) (x : X) : avg f r x = ⟪shift x f,χ r⟫ := by
  have e : χ r =ᵐ[volume] (ball (0:X) r).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [ip_raw (shift_ae _ _) e,avg,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ ball (0:X) r <;> simp [h,add_comm]

lemma avg_meas (f : L) (r : ℝ) : AEStronglyMeasurable (avg f r) := by
  have hm : AEStronglyMeasurable (fun p : X × X => f (p.1+p.2)) (volume.prod volume) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (quasiMeasurePreserving_add ..)
  exact (hm.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self (s := ball (0:X) r)))).integral_prod_right'

set_option maxHeartbeats 900000 in
lemma avg_sq {u : ℕ → J} (hw : weak u 0) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B)
    (r : ℝ) {s : Set X} (hs : volume s ≠ ∞) :
    Tendsto (fun n => ∫ x in s, avg (val (u n)) r x ^ 2) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  rw [← integral_zero X ℝ (μ := volume.restrict s)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (B * ‖χ r‖)^2)
    (fun n => (sq_meas (avg_meas _ _)).restrict) (integrable_const _)
  swap
  · exact ae_of_all _ fun x => by
      have h := (hw.coord none).map (shift x).toContinuousLinearMap (χ r)
      simpa [val,avg_ip] using h.pow 2
  · intro n
    filter_upwards with x
    rw [avg_ip,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (by
        rw [LinearIsometry.norm_map]
        exact (PiLp.norm_apply_le _ _).trans (hb n)) (norm_nonneg _))) _

set_option maxHeartbeats 900000 in
lemma avg_error {u : J} (gu : good u) {B : ℝ} (hu : ‖u‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    let b := ball (0:X) r
    let f := val u
    Integrable (fun x => ∫ y in b, (f (x+y)-f x)^2) ∧
    (∫ x, ∫ y in b, (f (x+y)-f x)^2) ≤ volume.real b * (3*r*B)^2 := by
  intro b f
  let μ := volume.restrict b
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h0 := (Lp.memLp f).integrable_sq.comp_fst μ
  have h1 := (measurePreserving_add_prod volume μ).integrable_comp_of_integrable h0
  have hi : Integrable (fun p : X × X => (f (p.1+p.2)-f p.1)^2) (volume.prod μ) := by
    have hm : AEStronglyMeasurable (fun p : X × X => f (p.1+p.2)) (volume.prod μ) :=
      ((Lp.aestronglyMeasurable f).comp_fst (ν := μ)).comp_quasiMeasurePreserving
        (measurePreserving_add_prod volume μ).quasiMeasurePreserving
    refine ((h1.add h0).const_mul 2).mono' (sq_meas (hm.sub (Lp.aestronglyMeasurable f).comp_fst))
      (ae_of_all _ fun p => ?_)
    change ‖(f (p.1+p.2)-f p.1)^2‖ ≤ 2*(f (p.1+p.2)^2 + f p.1^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f (p.1+p.2)+f p.1)]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae hi.integral_prod_right (integrable_const _)
  filter_upwards [ae_restrict_mem (show MeasurableSet b from measurableSet_ball)] with y hy
  rw [(diff_sq f y).2]
  exact pow_le_pow_left₀ (norm_nonneg _) ((shift_bound gu y).trans
    (mul_le_mul (by gcongr; exact (mem_ball_zero_iff.mp hy).le) hu (norm_nonneg _)
      (by positivity))) _

set_option maxHeartbeats 900000 in
lemma local_aux {s : Set X} (hs : volume s ≠ ∞)
    {u : J} (gu : good u) {B : ℝ} (hu : ‖u‖ ≤ B)
    {r : ℝ} (hr : 0 < r) :
    let c := volume.real (ball (0:X) r)
    let f := val u
    c * (∫ x in s, f x ^ 2) ≤ c * (2 * (3*r*B)^2) +
      (4/c) * (∫ x in s, avg f r x ^ 2) := by
  intro c f
  have hc : 0 < c := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  let b := ball (0:X) r
  have : IsFiniteMeasure (volume.restrict b) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using lt_top_iff_ne_top.mpr hs⟩
  have hi : IntegrableOn (fun x => avg f r x ^ 2) s := by
    refine (integrable_const ((‖f‖ * ‖χ r‖)^2)).mono' (sq_meas (avg_meas _ _)).restrict
      (ae_of_all _ fun x => ?_)
    rw [avg_ip,Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using abs_real_inner_le_norm (shift x f) (χ r)) _
  obtain ⟨h1,h2⟩ := avg_error gu hu hr
  have hh := (setIntegral_le_integral (s := s) h1
    (ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg _)).trans h2
  apply le_trans _ (add_le_add_left (show 2 * (∫ x in s, ∫ y in b, (f (x+y)-f x)^2) ≤
      c*(2*(3*r*B)^2) from by rw [mul_left_comm c]; gcongr) _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.integrableOn.const_mul _) (hi.const_mul _)]
  apply integral_mono ((Lp.memLp f).integrable_sq.integrableOn.const_mul _)
    ((h1.integrableOn.const_mul _).add (hi.const_mul _))
  intro x
  have hfy : MemLp (fun y => f (x+y)) 2 (volume.restrict b) :=
    ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_left volume x)).restrict _
  have hdiff : IntegrableOn (fun y => (f (x+y)-f x)^2) b :=
    (hfy.sub (memLp_const (f x))).integrable_sq
  have ey : c * f x ^ 2 ≤ (∫ y in b, (f (x+y)-f x)^2) + 2*f x*avg f r x := by
    unfold avg
    change volume.real b * f x ^ 2 ≤ _ + 2*f x*(∫ y in b, f (x+y))
    rw [← smul_eq_mul, ← setIntegral_const,← integral_const_mul, ← integral_add hdiff
      ((hfy.integrable (by norm_num)).const_mul _)]
    apply integral_mono (integrable_const _) (hdiff.add ((hfy.integrable (by norm_num)).const_mul _))
    intro y
    dsimp
    nlinarith [sq_nonneg (f (x+y))]
  change c * f x ^ 2 ≤ 2 * (∫ y in b, (f (x+y)-f x)^2) + 4/c*avg f r x ^ 2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ey hc.le,sq_nonneg (c*f x - 2*avg f r x)]

set_option maxHeartbeats 900000 in
lemma local_compact {u : ℕ → J} (hu : ∀ n, good (u n)) (hw : weak u 0)
    {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) {s : Set X} (hs : volume s ≠ ∞) :
    Tendsto (fun n => ∫ x in s, val (u n) x ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le
    (integral_nonneg fun x => sq_nonneg _),fun a ha => ?_⟩
  have t : Tendsto (fun r : ℝ => 2 * (3*r*B)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => 2 * (3*r*B)^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨r,hr,hle⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds ha))).exists
  let c := volume.real (ball (0:X) r)
  have hr' : 0 < r := hr
  have hc : 0 < c := ENNReal.toReal_pos (measure_ball_pos volume _ hr').ne' measure_ball_lt_top.ne
  have hlim := ((avg_sq hw hb r hs).const_mul (4/c)).const_add (c * (2 * (3*r*B)^2))
  rw [mul_zero,add_zero] at hlim
  have hl : 2 * (3*r*B)^2 < a := hle
  filter_upwards [hlim.eventually (gt_mem_nhds (mul_lt_mul_of_pos_left hl hc))] with n hn
  exact lt_of_mul_lt_mul_left ((local_aux hs (hu n) (hb n) hr').trans_lt hn) hc.le

set_option maxHeartbeats 900000 in
lemma Well.small (hV : Well V) (ε : ℝ) (he : 0 < ε) :
    ∃ (s : Set X) (M : ℝ), volume s ≠ ∞ ∧ 0 < M ∧ ∀ u : J, good u →
      P V u ≤ ε * ‖u‖^2 + M * (∫ x in s, val u x ^ 2) := by
  obtain ⟨C,hC,h4⟩ := fourth_uniform 1
  obtain ⟨w,hw⟩ := hV.cut (ε/2) (by positivity)
  obtain ⟨g,⟨φ,hφ,hc,hp⟩,hg⟩ := (Lp.dense_hasCompactSupport_contDiff
    (p := 2) (by simp)).exists_dist_lt w (show 0 < ε/2/C by positivity)
  obtain ⟨m,hm⟩ := hp.continuous.bounded_above_of_compact_support hc
  let M := |m|+1
  let s := tsupport φ
  have hs : MeasurableSet s := (isClosed_tsupport _).measurableSet
  have hM : 0 < M := by unfold M; positivity
  refine ⟨s,M,hc.measure_lt_top.ne,hM,?_⟩
  have hl : ∀ u : J, good u → ‖u‖ ≤ 1 →
      P V u ≤ ε + M * (∫ x in s, val u x ^ 2) := by
    intro u gu hu
    let f := fun x => val u x ^ 2
    have fi : Integrable f := (Lp.memLp _).integrable_sq
    obtain ⟨b,hb,hb'⟩ := h4 u gu hu
    have hb2 : MemLp f 2 := (Lp.memLp b).ae_eq hb
    have k : P V u ≤ ε/2 * ‖val u‖^2 + ⟪w,b⟫ := by
      have wi : Integrable (fun x => w x * val u x ^ 2) := (Lp.memLp w).integrable_mul hb2
      rw [sqL,← integral_const_mul,ip_raw (EventuallyEq.refl _ _) hb,
        ← integral_add ((Lp.memLp (val u)).integrable_sq.const_mul (ε/2)) wi]
      apply integral_mono_ae (hV.int gu) ((fi.const_mul _).add wi)
      filter_upwards [hw] with x hx
      have hle : V x ≤ ε/2 + w x := by linarith [(abs_le.mp hx).2]
      simpa only [add_mul] using! mul_le_mul_of_nonneg_right hle (sq_nonneg (val u x))
    have k' : ⟪w-g,b⟫ ≤ ε/2 := by
      rw [dist_eq_norm] at hg
      exact (real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans
        ((lt_div_iff₀ hC).mp hg).le)
    have k'' : ⟪g,b⟫ ≤ M * ∫ x in s, val u x ^ 2 := by
      rw [ip_raw hφ hb,← integral_indicator hs,← integral_const_mul]
      apply integral_mono (((Lp.memLp g).ae_eq hφ).integrable_mul hb2)
        ((fi.indicator hs).const_mul _)
      intro x
      change φ x * f x ≤ M * s.indicator f x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((hm x).trans ((le_abs_self m).trans (by unfold M; linarith))))
          (sq_nonneg _)
      rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]
    rw [inner_sub_left] at k'
    have kv : ‖val u‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le u none).trans hu) 2
    linarith [mul_le_mul_of_nonneg_left kv he.le]
  intro u gu
  rcases eq_or_ne u 0 with rfl|hu
  · simp [P,val,Lp.coeFn_zero]
  have h := norm_pos_iff.mpr hu
  have b := hl _ (gu.smul ‖u‖⁻¹) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ h.ne'])
  have e : (∫ x in s, val (‖u‖⁻¹ • u) x ^ 2) = (‖u‖⁻¹)^2 * (∫ x in s, val u x ^ 2) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul ‖u‖⁻¹ (val u))] with x hx
    exact (congrArg (· ^ 2) hx).trans (mul_pow ..)
  rw [P_scale,e] at b
  field_simp at b
  linarith

set_option maxHeartbeats 900000 in
lemma Well.coercive (hV : Well V) :
    ∃ M > 0, ∀ u, good u → P V u ≤ (1/2)*‖u‖^2 + M * ‖val u‖^2 := by
  obtain ⟨s,M,_,hp,h⟩ := hV.small (1/2) (by norm_num)
  exact ⟨M,hp,fun u gu => (h u gu).trans (by
    rw [sqL]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (setIntegral_le_integral
      (Lp.memLp (val u)).integrable_sq (ae_of_all _ fun x => sq_nonneg _)) hp.le) _)⟩

set_option maxHeartbeats 900000 in
lemma Well.compact0 (hV : Well V) {u : ℕ → J} (gu : ∀ n, good (u n))
    (hw : weak u 0) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) : Tendsto (fun n => P V (u n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (P_nn hV _),
    fun a ha => ?_⟩
  let ε := a / (B^2+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,M,hs,hM,hl⟩ := hV.small ε he
  have ht := ((local_compact gu hw hb hs).const_mul M).const_add (ε*B^2)
  rw [mul_zero,add_zero] at ht
  have l : ε*B^2 < a := by unfold ε; field_simp; linarith
  filter_upwards [ht.eventually (gt_mem_nhds l)] with n hn
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb n) 2) he.le
  exact (hl _ (gu n)).trans_lt ((add_le_add_left h _).trans_lt hn)

def weighted (hV : Well V) (u : J) (gu : good u) : L :=
  (show MemLp (fun x => Real.sqrt (V x) * val u x) 2 from by
    apply (memLp_two_iff_integrable_sq
      (hV.meas.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))).mpr
    change Integrable fun x => (Real.sqrt (V x) * val u x)^2
    simp only [mul_pow,Real.sq_sqrt (hV.nn _)]
    exact hV.int gu).toLp _

lemma wt_ae (hV : Well V) {u : J} (gu : good u) :
    weighted hV u gu =ᵐ[volume] (fun x => Real.sqrt (V x) * val u x) := MemLp.coeFn_toLp _

lemma wt_sq (hV : Well V) {u : J} (gu : good u) :
    ‖weighted hV u gu‖^2 = P V u := by
  rw [sq_raw (wt_ae hV gu)]
  simp only [P,mul_pow,Real.sq_sqrt (hV.nn _)]

set_option maxHeartbeats 900000 in
lemma wt_sub (hV : Well V) {u v : J} (gu : good u) (gv : good v) :
    weighted hV (u-v) (gu.sub gv) = weighted hV u gu - weighted hV v gv := by
  apply Lp.ext
  filter_upwards [wt_ae hV (gu.sub gv),wt_ae hV gu,wt_ae hV gv,
    Lp.coeFn_sub (val u) (val v),Lp.coeFn_sub (weighted hV u gu) (weighted hV v gv)]
    with x h1 h2 h3 h4 h5
  simp only [val,PiLp.sub_apply,Pi.sub_apply] at *
  rw [h1,h4,h5,h2,h3,mul_sub]

set_option maxHeartbeats 900000 in
lemma Well.compact (hV : Well V) {u : ℕ → J} (gu : ∀ n, good (u n))
    {v : J} (hw : weak u v) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) :
    Tendsto (fun n => P V (u n)) atTop (𝓝 (P V v)) := by
  have gv := hw.good gu
  have hw' : weak (fun n => u n - v) 0 := fun w => by
    simpa only [inner_sub_left,inner_zero_left,sub_self] using
      (hw w).sub (tendsto_const_nhds (x := ⟪v,w⟫))
  have hp := hV.compact0 (fun n => (gu n).sub gv) hw' (B := B + ‖v‖)
    (fun n => (norm_sub_le _ _).trans (add_le_add_left (hb n) _))
  have ht : Tendsto (fun n => weighted hV (u n) (gu n)) atTop (𝓝 (weighted hV v gv)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he (n) : P V (u n - v) = ‖weighted hV (u n) (gu n) - weighted hV v gv‖ ^ 2 := by
      rw [← wt_sq hV ((gu n).sub gv),wt_sub]
    simp_rw [he] at hp
    simpa using hp.sqrt
  simpa only [wt_sq] using ht.norm.pow 2

def form (V : X → ℝ) (u : J) := ‖u‖^2 - ‖val u‖^2 - P V u

lemma form_scale (V : X → ℝ) (t : ℝ) (u : J) : form V (t • u) = t^2 * form V u := by
  simp only [form,val,PiLp.smul_apply,P_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma lowerQ (hV : Well V) : ∃ M > 0, ∀ u, good u →
    (1/2)*‖u‖^2 - M * ‖val u‖^2 ≤ form V u := by
  obtain ⟨M,hM,h⟩ := hV.coercive
  exact ⟨M+1,by linarith,fun u gu => by unfold form; linarith [h u gu]⟩

set_option maxHeartbeats 900000 in
lemma weak.mass {u : ℕ → J} {v : J} (hw : weak u v) (hu : ∀ n, ‖val (u n)‖ ≤ 1) :
    ‖val v‖ ≤ 1 := by
  have h : ⟪val v,val v⟫ ≤ ‖val v‖ := le_of_tendsto (hw.coord none (val v))
    (Eventually.of_forall fun n => (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hu n)))
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith

set_option maxHeartbeats 900000 in
lemma weak.lower (hV : Well V) {u : ℕ → J} (gu : ∀ n, MPos.good (u n))
    {v : J} (hw : weak u v) {B : ℝ} (hb : ∀ n, ‖u n‖ ≤ B) {a : ℝ}
    (ha : Tendsto (fun n => form V (u n)) atTop (𝓝 a)) : form V v ≤ a := by
  have h := (ha.add (hV.compact gu hw hb)).sub
    (((hw v).sub (hw.coord none (val v))).const_mul 2)
  have k : -(‖v‖^2 - ‖val v‖^2) ≤ _ := ge_of_tendsto h (Eventually.of_forall fun n => by
    have hh := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (PiLp.norm_apply_le (u n - v) none)
    change ‖val (u n) - val v‖^2 ≤ ‖u n-v‖^2 at hh
    rw [norm_sub_sq_real,norm_sub_sq_real] at hh
    change _ ≤ form V (u n) + P V (u n) - 2 * (⟪u n,v⟫ - ⟪val (u n),val v⟫)
    unfold form
    linarith)
  change _ ≤ a + P V v - 2 * (⟪v,v⟫ - ⟪val v,val v⟫) at k
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at k
  unfold form
  linarith

abbrev Constraints := List L
def free (s : Constraints) (u : J) := ∀ w ∈ s, ⟪val u,w⟫ = 0

lemma free.smul {u : J} {s} (hu : free s u) (t : ℝ) : free s (t • u) := by
  intro w hw
  change ⟪t • val u,w⟫ = 0
  rw [real_inner_smul_left,hu w hw,mul_zero]

lemma free.sub {u v : J} {s} (hu : free s u) (hv : free s v) : free s (u-v) := by
  intro w hw
  change ⟪val u-val v,w⟫ = 0
  rw [inner_sub_left,hu w hw,hv w hw,sub_zero]

lemma weak.free {u : ℕ → J} {v : J} (hw : weak u v) {s} (hf : ∀ n, MPos.free s (u n)) :
    MPos.free s v := by
  intro w h
  exact tendsto_nhds_unique (hw.coord none w) (tendsto_const_nhds.congr fun n => (hf n w h).symm)

def Low (V : X → ℝ) (s : Constraints) (e : J) :=
  good e ∧ free s e ∧ ‖val e‖ = 1 ∧ form V e < 0 ∧
  ∀ u, good u → free s u → form V e * ‖val u‖ ^ 2 ≤ form V u

set_option maxHeartbeats 900000 in
theorem attain (hV : Well V) (s : Constraints)
    (h : ∃ u, good u ∧ free s u ∧ form V u < 0) : ∃ e, Low V s e := by
  let S : Set ℝ := {x | ∃ u, good u ∧ free s u ∧ ‖val u‖ ≤ 1 ∧ form V u = x}
  have hnorm (u : J) (gu : good u) (fu : free s u) (nu : val u ≠ 0) :
      (‖val u‖⁻¹)^2 * form V u ∈ S := by
    have hn := norm_pos_iff.mpr nu
    refine ⟨_,gu.smul ‖val u‖⁻¹,fu.smul _,?_,form_scale ..⟩
    change ‖‖val u‖⁻¹ • val u‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  obtain ⟨w,gw,fw,qw⟩ := h
  have wn : val w ≠ 0 := by
    intro hw
    rw [gw.zeroVal hw] at qw
    simp [form,val,P] at qw
  obtain ⟨M,hM,hlo⟩ := lowerQ hV
  have hb : BddBelow S := by
    use -M
    rintro _ ⟨u,gu,_,hu,rfl⟩
    have hu' : ‖val u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (val u)]
    nlinarith [hlo u gu, mul_le_mul_of_nonneg_left hu' hM.le,sq_nonneg ‖u‖]
  have neg : sInf S < 0 := (csInf_le hb (hnorm w gw fw wn)).trans_lt
    (mul_neg_of_pos_of_neg (by have := norm_pos_iff.mpr wn; positivity) qw)
  obtain ⟨a,ha,ht,hm⟩ := exists_seq_tendsto_sInf ⟨_,hnorm w gw fw wn⟩ hb
  choose u gu fu nu qu using hm
  have hu (n) : ‖u n‖ ≤ Real.sqrt (2*(a 0 + M)) := by
    apply Real.le_sqrt_of_sq_le
    have hn : ‖val (u n)‖ ^ 2 ≤ 1 := by nlinarith [nu n,norm_nonneg (val (u n))]
    nlinarith [hlo _ (gu n),qu n,ha (Nat.zero_le n),mul_le_mul_of_nonneg_left hn hM.le]
  obtain ⟨v,_,j,hj,hw⟩ := weak_subseq hu
  have gv := hw.good fun n => gu (j n)
  have fv := hw.free fun n => fu (j n)
  have nv := hw.mass fun n => nu (j n)
  have hv := weak.lower hV (fun n => gu (j n)) hw (fun n => hu (j n))
    ((ht.comp hj.tendsto_atTop).congr fun n => (qu (j n)).symm)
  have eq := le_antisymm hv (csInf_le hb (show form V v ∈ S from ⟨v,gv,fv,nv,rfl⟩))
  have lb (u) (g : good u) (f : free s u) : form V v * ‖val u‖ ^ 2 ≤ form V u := by
    by_cases h : val u = 0
    · rw [g.zeroVal h]
      simp [form,P,val]
    have hn := norm_pos_iff.mpr h
    have k := csInf_le hb (hnorm u g f h)
    rw [eq]
    field_simp at k
    exact k
  have hneg := eq.trans_lt neg
  have h1 : ‖val v‖ = 1 := by
    have h2 := le_of_mul_le_mul_left (a := -form V v) (b := 1) (c := ‖val v‖ ^ 2)
      (by linarith [lb _ gv fv]) (by linarith)
    nlinarith [norm_nonneg (val v)]
  exact ⟨v,gv,fv,h1,hneg,lb⟩

set_option maxHeartbeats 900000 in
lemma dilation {φ : X → ℝ} (hp : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    let ψ := fun x : X => φ (t⁻¹ • x)
    ∃ u ∈ tests, val u =ᵐ[volume] ψ ∧
      ‖val u‖^2 = t^3 * (∫ x, φ x ^ 2) ∧
      (∑ a, ‖grad u a‖^2) = t * ∑ a, ∫ x, pd φ (dir a) x ^ 2 := by
  intro ψ
  have hψ : ContDiff ℝ 1 ψ := hp.comp (contDiff_id.const_smul t⁻¹)
  have cs : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero ht.ne')
  obtain ⟨u,gu,hu,gh⟩ := smoothJ hψ cs
  refine ⟨u,⟨gu,ψ,hψ,cs,hu⟩,hu,?_,?_⟩
  · rw [sq_raw hu]
    simpa [X,E3,smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x => φ x ^ 2) ht.le
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sq_raw (gh a)]
  have he (x : X) : pd ψ (dir a) x ^ 2 = (t⁻¹)^2 * pd φ (dir a) (t⁻¹ • x) ^ 2 := by
    simp only [pd,ψ,fderiv_comp_smul,smul_apply,smul_eq_mul,mul_pow]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x => pd φ (dir a) x ^ 2) ht.le,smul_eq_mul]
  simp [X,E3]
  field_simp

set_option maxHeartbeats 900000 in
lemma neg_trial {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) (R : Fin m → X)
    (i : Fin m) : ∃ u, good u ∧ free [] u ∧ form (W z R) u < 0 := by
  let c := (3:ℝ) • dir 0
  have nc : ‖c‖ = 3 := by simp [c,norm_smul,dir]
  let φ : ContDiffBump c := ⟨1,2,one_pos,by norm_num⟩
  have hp : ContDiff ℝ 1 (φ : X → ℝ) := φ.contDiff (n := 1)
  let M := ∫ x, φ x ^ 2
  let H := ∑ a, ∫ x, pd φ (dir a) x ^ 2
  have hp2 : MemLp (φ : X → ℝ) 2 := hp.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hm : 0 < M := integral_pos_of_integrable_nonneg_nonzero (x := c) (hp.continuous.pow 2)
    hp2.integrable_sq (fun _ => sq_nonneg _) (by
      rw [φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)]; norm_num)
  have hi := hz i
  obtain ⟨t,ht,ht2,ht3⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop ‖R i‖).and (eventually_gt_atTop (4*H/(z i*M))))).exists
  let ψ := fun x : X => φ (t⁻¹ • x)
  obtain ⟨u,gu,hu,nu,du⟩ := dilation hp φ.hasCompactSupport ht
  have shell : tsupport ψ ⊆ {x | t ≤ ‖x‖ ∧ ‖x‖ ≤ 5*t} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    intro x hx
    have hy : t⁻¹ • x ∈ Function.support (φ : X → ℝ) := hx
    rw [φ.support_eq,mem_ball,dist_eq_norm] at hy
    change ‖t⁻¹ • x - c‖ < 2 at hy
    have h1 := norm_sub_norm_le (t⁻¹ • x) c
    have h2 := norm_sub_norm_le c (t⁻¹ • x)
    rw [norm_sub_rev c, nc,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht] at h2
    rw [nc,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht] at h1
    exact ⟨by have := (le_inv_mul_iff₀ ht).mp (show 1 ≤ t⁻¹*‖x‖ by linarith); linarith,
      by have := (inv_mul_le_iff₀ ht).mp (show t⁻¹*‖x‖ ≤ 5 by linarith); linarith⟩
  refine ⟨u,gu.1,by simp [free],?_⟩
  have lb : z i/(4*t) * ‖val u‖^2 ≤ P (W z R) u := by
    rw [sqL,← integral_const_mul]
    apply integral_mono_ae ((Lp.memLp (val u)).integrable_sq.const_mul _) ((well hz R).int gu.1)
    filter_upwards [hu] with x hx
    by_cases h : x ∈ tsupport ψ
    · have h1 := (shell h).1
      have h2 := (shell h).2
      have h3 : 0 < dist x (R i) := by
        rw [dist_eq_norm]
        linarith [norm_sub_norm_le x (R i)]
      have h4 : dist x (R i) ≤ 6*t := by rw [dist_eq_norm]; linarith [norm_sub_le x (R i)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (Finset.single_le_sum
        (f := fun j => (2*z j)/dist x (R j)) (fun j _ => div_nonneg
          (by have := hz j; positivity) dist_nonneg) (Finset.mem_univ i))) (sq_nonneg _)
      rw [div_le_div_iff₀ (by positivity) h3]
      nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]
    have hh : ψ x = 0 := image_eq_zero_of_notMem_tsupport h
    change φ (t⁻¹ • x) = 0 at hh
    simp [hx,hh]
  rw [form,sqJ,du]
  change _ + t * H - _ - _ < 0
  rw [nu] at lb
  change z i / (4*t) * (t^3 * M) ≤ _ at lb
  have h4 := (div_lt_iff₀ (mul_pos hi hm)).mp ht3
  have hl : t*H < z i / (4*t) * (t^3 * M) := by
    field_simp
    linarith
  linarith

set_option maxHeartbeats 900000 in
lemma ground {m : ℕ} {z : Fin m → ℝ} (hz : ∀ k, 0 < z k) (R : Fin m → X) (i : Fin m) :
    ∃ l, Bottom (W z R) l ∧ ∃ u : J, good u ∧ ‖val u‖ = 1 ∧ Q (W z R) l u = 0 ∧
      ∀ᵐ x, 0 < val u x := by
  obtain ⟨e,ge,_,hn,_,he⟩ := attain (well hz R) [] (neg_trial hz R i)
  let l := form (W z R) e
  have h : Bottom (W z R) l := by
    refine ⟨well hz R,fun u gu => ?_⟩
    have b := he u gu (by simp [free])
    change l * ‖val u‖^2 ≤ _ at b
    unfold form at b
    unfold Q
    linarith
  obtain ⟨u,gu,eu,bu⟩ := absJ ge (W z R) l
  have en : ‖val u‖^2 = ‖val e‖^2 := by
    rw [sqL,sqL]
    exact integral_congr_ae (eu.mono fun x hx => by simp only [hx,sq_abs])
  have hu : ‖val u‖ = 1 := by nlinarith [norm_nonneg (val u)]
  have hz' : Q (W z R) l e = 0 := by unfold Q l form; rw [hn]; ring
  have hqu := le_antisymm (bu.trans_eq hz') (h.low _ gu)
  exact ⟨l,h,u,gu,hu,hqu,pos_ground h.well h.low gu (hu.symm ▸ one_pos)
    (eu.mono fun x hx => (abs_nonneg _).trans_eq hx.symm) hqu⟩

end MPos
end

open MPos in
set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_muller_functional_minimizer_density_positive.main := by
  intro m z R hm hz _ N hN _ K hK he
  obtain ⟨l,hb,u,gu,nu,qu,pu⟩ := ground hz R ⟨0,hm⟩
  obtain ⟨M,hr,gm,sm,om,hmass⟩ := of_state hK
  have hpos : 0 < mass M := hN.trans_eq hmass.symm
  have h : ∀ᵐ x, 0 < dens M x := by
    rcases (hb.cost_nn gm).eq_or_lt with eq|hp
    · exact zero_pos hb gm hpos eq.symm
    apply fixed_pos pu
    by_contra hn
    obtain ⟨T,gt,st,ot,mt,lt⟩ := improve hb gm sm om hpos hp gu nu qu hn
    exact lt.not_ge (hr.minimum gm hN hmass hz hb he gt st ot (mt.trans hmass))
  filter_upwards [h,hr.dens] with x hx hx' using hx.trans_eq hx'
