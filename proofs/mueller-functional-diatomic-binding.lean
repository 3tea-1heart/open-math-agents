import OMAStatements.S_mueller_functional_diatomic_binding

/-!
本证明针对导入的 Lean 定义。积分记号的作用域决定了能量的形式，见
`energy_def` 的定义性等式。交换项是内层积分中关于积分变量的常数。
对光滑有限秩试探核，它严格为正，故该内层被积函数不可积，积分取零。
对任意容许核，下界只需外层积分的常数平移估计 `add_c_le`。

以下先证局部化与弱导数估计，再用有限秩投影构造试探态。
最后在两个核、两个自旋共四个分量上逐次选取近似极值方向。
同一组方向给出所有实数分拆的统一下界和分子的上界。
-/
noncomputable section
open MeasureTheory OMA.S_mueller_functional_diatomic_binding Filter Set Metric
open scoped Topology RealInnerProductSpace ContDiff Convolution ENNReal
namespace Diatomic

abbrev F := E3 → ℝ
abbrev I := Fin 3
def e (a : I) : E3 := EuclideanSpace.single a 1
def d (a : I) (u : F) : F := fun x => fderiv ℝ u x (e a)
def dot (u v : F) : ℝ := ∫ x, u x * v x
def m (u : F) := dot u u
def t (u : F) : ℝ := (∑ a, m (d a u)) / 2
def pot (V u : F) : ℝ := ∫ x, V x * (u x * u x)
def q (V u : F) := t u - pot V u
def W (c : E3) : F := fun x => 1 / dist x c

structure Test (u : F) : Prop where
  cd : ContDiff ℝ 1 u
  cs : HasCompactSupport u

variable {u v : F}
lemma Test.ct (h : Test u) : Continuous u := h.cd.continuous
lemma Test.df (h : Test u) : Differentiable ℝ u := h.cd.differentiable one_ne_zero
lemma Test.der (h : Test u) (a : I) : Continuous (d a u) :=
  (h.cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
lemma Test.supp (h : Test u) (a : I) : HasCompactSupport (d a u) :=
  h.cs.fderiv_apply ℝ _
lemma Test.lp (h : Test u) : MemLp u 2 :=
  h.ct.memLp_of_hasCompactSupport h.cs
lemma Test.dlp (h : Test u) (a : I) : MemLp (d a u) 2 :=
  (h.der a).memLp_of_hasCompactSupport (h.supp a)
lemma Test.mul (h : Test u) (k : Test v) : Test (fun x => u x * v x) :=
  ⟨h.cd.mul k.cd, h.cs.mul_right⟩
lemma Test.sub (h : Test u) (k : Test v) : Test (fun x => u x - v x) :=
  ⟨h.cd.sub k.cd, h.cs.sub k.cs⟩
lemma Test.scale (h : Test u) (a : ℝ) : Test (fun x => a * u x) :=
  ⟨contDiff_const.mul h.cd, h.cs.mul_left⟩

lemma locW (c : E3) : LocallyIntegrable (W c) volume := by
  have h : LocallyIntegrable (fun x : E3 => 1 / ‖x‖) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp [E3]) (by simp [E3]) ?_ (measurable_const.div measurable_norm).aestronglyMeasurable
    filter_upwards with x
    simp [Real.rpow_neg (norm_nonneg x), one_div]
  rw [locallyIntegrable_iff]
  intro K hK
  have a := (measurePreserving_sub_right (volume : Measure E3) c).integrableOn_image
    (MeasurableEquiv.subRight c).measurableEmbedding
    |>.mp (h.integrableOn_isCompact (hK.image (continuous_id.sub continuous_const)))
  unfold W
  simpa [ dist_eq_norm_sub, Function.comp_def] using a

lemma tint {V : F} (hV : LocallyIntegrable V volume) (hu : Test u) (hv : Test v) :
    Integrable (fun x => V x * (u x * v x)) :=
  hV.integrable_smul_right_of_hasCompactSupport (hu.mul hv).ct (hu.mul hv).cs

lemma fatou {f : F} {g : ℕ → F} {b : ℕ → ℝ} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ i x, 0 ≤ g i x) (hi : ∀ i, Integrable (g i))
    (hl : ∀ᵐ x, Tendsto (fun i => g i x) atTop (𝓝 (f x)))
    (hb : Tendsto b atTop (𝓝 B)) (he : ∀ i, (∫ x, g i x) ≤ b i) :
    Integrable f ∧ (∫ x, f x) ≤ B := by
  have hd : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal B := by
    have h := lintegral_liminf_le' (u := atTop) (f := fun i x => ENNReal.ofReal (g i x))
      (fun i => (hi i).aemeasurable.ennreal_ofReal)
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h.trans ?_)
    · filter_upwards [hl] with x hx using (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    · rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
      refine liminf_le_liminf ?_
      filter_upwards with i
      rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hg i))]
      exact ENNReal.ofReal_le_ofReal (he i)
  have hB : 0 ≤ B := ge_of_tendsto hb (Eventually.of_forall fun i =>
    (integral_nonneg (hg i)).trans (he i))
  have ht : Integrable f := ⟨aestronglyMeasurable_of_tendsto_ae _ (fun i => (hi i).1) hl,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)).2 (hd.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨ht, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ht (Eventually.of_forall hf)] at hd
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hd

-- 正则化径向向量场的散度给出库仑势的二次型估计。
def rad (s : ℝ) (x : E3) := Real.sqrt (‖x‖ ^ 2 + s)
def field (s : ℝ) (a : I) (x : E3) := x a / rad s x
lemma rp {s : ℝ} (hs : 0 < s) (x : E3) : 0 < rad s x := by unfold rad; positivity
lemma field_cd {s : ℝ} (hs : 0 < s) (a : I) : ContDiff ℝ 1 (field s a) := by
  unfold field rad
  exact ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff).div
    (((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity))
    (fun x => (rp hs x).ne')
lemma field_d {s : ℝ} (hs : 0 < s) (a : I) (x : E3) :
    d a (field s a) x = 1 / rad s x - x a ^ 2 / rad s x ^ 3 := by
  have hx := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const s
  have hy := (Real.hasDerivAt_sqrt (show ‖x‖^2 + s ≠ 0 by positivity)).comp_hasFDerivAt x hx
  have hz := (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt.mul
    ((hasDerivAt_inv (rp hs x).ne').comp_hasFDerivAt x hy)
  unfold d field
  simp_rw [div_eq_mul_inv]
  change fderiv ℝ _ x (e a) = _
  have hz' : HasFDerivAt (fun x : E3 => x a * (rad s x)⁻¹) _ x := hz
  rw [hz'.fderiv]
  simp [e, EuclideanSpace.inner_single_right, show √(‖x‖ ^ 2 + s) = rad s x from rfl]
  field_simp [rp hs x]
  ring

lemma ibp {f : F} (hf : ContDiff ℝ 1 f) (hu : Test u) (a : I) :
    (∫ x, d a f x * u x) = -(∫ x, f x * d a u x) := by
  have hd : Continuous (d a f) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact neg_eq_iff_eq_neg.mp <| (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := u) (v := e a)
    ((hd.mul hu.ct).integrable_of_hasCompactSupport hu.cs.mul_left)
    ((hf.continuous.mul (hu.der a)).integrable_of_hasCompactSupport (hu.supp a).mul_left)
    ((hf.continuous.mul hu.ct).integrable_of_hasCompactSupport hu.cs.mul_left)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hu.df x)).symm

lemma d_mul {f g : F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a : I) (x : E3) :
    d a (fun x => f x * g x) x = f x * d a g x + g x * d a f x := by
  unfold d
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp

lemma intmul {f g : F} (h : MemLp f 2) (k : MemLp g 2) :
    Integrable (fun x => f x * g x) := h.integrable_mul k

lemma field_est {s z : ℝ} (hs : 0 < s) (hu : Test u) (a : I) :
    z * (∫ x, d a (field s a) x * (u x * u x)) ≤
      m (d a u) / 2 + 2 * z ^ 2 * m u := by
  have h := field_cd hs a
  have hi : Integrable (fun x => field s a x * d a (fun y => u y * u y) x) :=
    (h.continuous.mul ((hu.mul hu).der a)).integrable_of_hasCompactSupport ((hu.mul hu).supp a).mul_left
  rw [ibp h (hu.mul hu), mul_neg, ← neg_mul, ← integral_const_mul, m, m, dot, dot,
    ← integral_div, ← integral_const_mul,
    ← integral_add ((intmul (hu.dlp a) (hu.dlp a)).div_const _)
      ((intmul hu.lp hu.lp).const_mul _)]
  refine integral_mono (hi.const_mul _) (Integrable.add
    ((intmul (hu.dlp a) (hu.dlp a)).div_const _)
    ((intmul hu.lp hu.lp).const_mul _)) (fun x => ?_)
  simp only [d_mul hu.df hu.df]
  have hsq : field s a x ^ 2 ≤ 1 := by
    have hle : x a ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    unfold field
    rw [div_pow, div_le_iff₀ (pow_pos (rp hs _) 2), one_mul, rad, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [sq_nonneg (d a u x + 2 * (field s a x) * z * u x),
    mul_le_mul_of_nonneg_right hsq (sq_nonneg (z * u x))]

lemma hardy0 {z : ℝ} (hz : 0 ≤ z) (hu : Test u) :
    2 * z * pot (W 0) u ≤ t u + 6 * z ^ 2 * m u := by
  let S (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hp (n : ℕ) : 0 < S n := by unfold S; positivity
  let g (n : ℕ) : F := fun x => 2 * z * (1 / rad (S n) x * (u x * u x))
  have hi (n : ℕ) : Integrable (g n) := by
    have hc : Continuous (fun x => 1 / rad (S n) x) :=
      continuous_const.div (by unfold rad; fun_prop) (fun x => (rp (hp n) x).ne')
    exact ((hc.mul (hu.mul hu).ct).integrable_of_hasCompactSupport (hu.mul hu).cs.mul_left).const_mul _
  unfold pot
  rw [← integral_const_mul]
  refine (fatou (g := g) (b := fun _ => t u + 6 * z ^ 2 * m u) (fun x => ?_) (fun n x => ?_)
    hi ?_ tendsto_const_nhds ?_).2
  · unfold W
    rw [← sq]
    positivity
  · unfold g
    have := rp (hp n) x
    rw [← sq]
    positivity
  · filter_upwards [Measure.ae_ne (volume : Measure E3) 0] with x hx
    have hl : Tendsto (fun n => rad (S n) x) atTop (𝓝 (dist x 0)) := by
      have ht := (tendsto_const_nhds (x := ‖x‖ ^ 2) |>.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).sqrt
      rw [add_zero, Real.sqrt_sq (norm_nonneg x)] at ht
      rw [dist_zero_right]
      exact ht
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.div hl (dist_ne_zero.mpr hx)).mul tendsto_const_nhds)
  intro n
  have hs := hp n
  let f (a : I) (x : E3) := z * (d a (field (S n) a) x * (u x * u x))
  have hf (a : I) : Integrable (f a) := by
    have hc : Continuous (d a (field (S n) a)) :=
      ((field_cd hs a).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hc.mul (hu.mul hu).ct).integrable_of_hasCompactSupport (hu.mul hu).cs.mul_left).const_mul _
  calc
    _ ≤ ∫ x, ∑ a, f a x := by
      apply integral_mono (hi n) (integrable_finsetSum _ (fun a _ => hf a))
      intro x
      simp only [g, f, field_d hs, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
        ← EuclideanSpace.real_norm_sq_eq]
      have h : 2 * (1 / rad (S n) x) ≤ (3:ℝ) * (1 / rad (S n) x) - ‖x‖ ^ 2 / rad (S n) x ^ 3 := by
        field_simp [rp hs x]
        have ht : rad (S n) x ^ 2 = ‖x‖ ^ 2 + S n := Real.sq_sqrt (by positivity)
        nlinarith
      push_cast
      convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (mul_self_nonneg (u x))) hz using 1
      ring
    _ ≤ ∑ a, (m (d a u) / 2 + 2 * z ^ 2 * m u) := by
      rw [integral_finsetSum _ fun a _ => hf a]
      refine Finset.sum_le_sum (fun a _ => ?_)
      unfold f
      rw [integral_const_mul]
      exact field_est hs hu a
    _ = _ := by simp [t, Finset.sum_add_distrib, ← Finset.sum_div]; ring

def tr (c : E3) (u : F) : F := fun x => u (x - c)
lemma Test.trn (h : Test u) (c : E3) : Test (tr c u) := by
  refine ⟨h.cd.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact h.cs.comp_homeomorph (Homeomorph.subRight c)
lemma d_tr (hu : Test u) (a : I) (c : E3) : d a (tr c u) = tr c (d a u) := by
  ext x
  have h := (hu.df (x-c)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c)
  unfold d tr
  exact congrArg (fun L : E3 →L[ℝ] ℝ => L (e a)) h.fderiv
lemma dot_tr (c : E3) (u v : F) : dot (tr c u) (tr c v) = dot u v :=
  integral_sub_right_eq_self (fun x => u x * v x) c
lemma m_tr (c : E3) (u : F) : m (tr c u) = m u := dot_tr c u u
lemma t_tr (c : E3) (hu : Test u) : t (tr c u) = t u := by simp [t, d_tr hu, m_tr]
lemma pot_tr (c : E3) (u : F) : pot (W c) (tr c u) = pot (W 0) u := by
  simpa [pot, W, tr, dist_eq_norm_sub] using
    integral_sub_right_eq_self (fun x => W 0 x * (u x * u x)) c (μ := volume)
lemma hardy {z : ℝ} (hz : 0 ≤ z) (c : E3) (hu : Test u) :
    2 * z * pot (W c) u ≤ t u + 6 * z ^ 2 * m u := by
  have h := hardy0 hz (hu.trn (-c))
  have h' : tr c (tr (-c) u) = u := by ext; simp [tr]
  rw [← pot_tr c, h', t_tr _ hu, m_tr] at h
  exact h

def V (z : ℝ) (c : E3) : F := fun x => z * W c x
lemma locV (z : ℝ) (c : E3) : LocallyIntegrable (V z c) volume :=
  (locW c).smul z
lemma pot_V (z : ℝ) (c : E3) (u : F) : pot (V z c) u = z * pot (W c) u := by
  simp only [pot, V, mul_assoc, integral_const_mul]
lemma atom_V (z : ℝ) : atomPotential z = V z 0 := by
  ext; simp [atomPotential, coulomb, V, W, div_eq_mul_inv]
lemma mol_V (z w R : ℝ) :
    moleculePotential z w R = V z 0 + V w (R • e 0) := by
  ext; simp [moleculePotential, coulomb, V, W, e, div_eq_mul_inv, Fin.sum_univ_two]

lemma q_bound {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (c : E3) (hu : Test u) :
    -(3 * z ^ 2 + 3 * w ^ 2) * m u ≤ q (V z 0 + V w c) u := by
  have h : pot (V z 0 + V w c) u = pot (V z 0) u + pot (V w c) u := by
    simp only [pot, Pi.add_apply, add_mul]
    exact integral_add (tint (locV z 0) hu hu) (tint (locV w c) hu hu)
  rw [q, h, pot_V, pot_V]
  linarith [hardy hz 0 hu, hardy hw c hu]

def dil (r : ℝ) (u : F) : F := fun x => u (r⁻¹ • x)
lemma d_dil (r : ℝ) (hu : Test u) (a : I) (x : E3) :
    d a (dil r u) x = r⁻¹ * d a u (r⁻¹ • x) := by
  have h := (hu.df (r⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹)
  unfold d
  change fderiv ℝ (u ∘ (fun x : E3 => r⁻¹ • x)) x (e a) = _
  rw [h.fderiv]
  simp

def bump : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
lemma bt : Test bump := ⟨bump.contDiff, bump.hasCompactSupport⟩
lemma d_bound (hu : Test u) : ∃ C : ℝ, 0 < C ∧ ∀ a x, |d a u x| ≤ C := by
  obtain ⟨C,hC⟩ := (hu.cs.fderiv ℝ).isCompact.exists_bound_of_continuousOn
    (hu.cd.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 1, by positivity, fun a x => ?_⟩
  rw [← Real.norm_eq_abs]
  apply ((fderiv ℝ u x).le_opNorm (e a)).trans
  rw [show ‖e a‖ = 1 by simp [e], mul_one]
  by_cases hx : x ∈ tsupport (fderiv ℝ u)
  · exact (hC x hx).trans (le_max_left _ _)
  rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
  exact le_trans zero_le_one (le_max_right _ _)

-- 取截断函数 1-(1-b)²，导数代价能被 1-χ² 吸收，余项为 O(r⁻²)。
structure Cut (r C : ℝ) (w : F) : Prop extends Test w where
  pos : ∀ x, 0 ≤ w x
  le : ∀ x, w x ≤ 1
  inside : ∀ x, ‖x‖ ≤ r → w x = 1
  outside : ∀ x, 2 * r ≤ ‖x‖ → w x = 0
  est : ∀ a x (A B : ℝ), (w x * A + B * d a w x)^2 ≤ A^2 + C / r^2 * B^2

lemma cut_ineq (b k A B : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1) :
    ((b + b - b*b) * A + B * (k + k - (b*k + b*k)))^2 ≤ A^2 + 4*k^2 * B^2 := by
  have h : (b+b-b*b)^2 + (1-b)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg (1-b)) (show 0 ≤ b+b-b*b by nlinarith)]
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ A^2 + 4*k^2 * B^2 by positivity),
    sq_nonneg ((1-b)*A - (b+b-b*b)*(2*k*B))]

lemma cuts : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∃ w, Cut r C w := by
  obtain ⟨M,hM,hm⟩ := d_bound bt
  refine ⟨4*M^2, by positivity, fun r hr => ?_⟩
  let b := dil r bump
  have hb : ContDiff ℝ 1 b := bt.cd.comp (by fun_prop)
  have hd := hb.differentiable one_ne_zero
  have hn (x : E3) : ‖r⁻¹ • x‖ = ‖x‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
  let w : F := fun x => b x + b x - b x * b x
  have ho (x : E3) (hx : 2*r ≤ ‖x‖) : w x = 0 := by
    have h : b x = 0 := bump.zero_of_le_dist (by
      rw [dist_zero_right, hn]; exact (le_div_iff₀ hr).2 hx)
    simp [w,h]
  have ht : Test w := by
    refine ⟨(hb.add hb).sub (hb.mul hb), HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) (2*r)) ?_⟩
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_ge (fun h => hx (ho x h))
  refine ⟨w, ht, fun x => ?_, fun x => ?_, fun x hx => ?_, ho, fun a x A B => ?_⟩
  · dsimp [w]
    nlinarith [show 0 ≤ b x from bump.nonneg, show b x ≤ 1 from bump.le_one]
  · dsimp [w]
    nlinarith [sq_nonneg (1 - b x)]
  · have h : b x = 1 := bump.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, hn]
      exact (div_le_iff₀ hr).2 (by simpa [bump]))
    simp [w,h]
  have h : d a w x = d a b x + d a b x - (b x*d a b x + b x*d a b x) := by
    unfold d w
    change (fderiv ℝ ((b+b) - b*b) x) _ = _
    rw [fderiv_sub ((hd x).add (hd x)) ((hd x).mul (hd x)), fderiv_add (hd x) (hd x),
      fderiv_mul (hd x) (hd x)]
    simp
  rw [h]
  apply (cut_ineq (b x) (d a b x) A B bump.nonneg bump.le_one).trans
  gcongr
  unfold b
  rw [d_dil r bt, mul_pow, inv_pow, ← div_eq_inv_mul, ← mul_div_assoc]
  gcongr 4 * ?_ / _
  exact sq_le_sq.mpr (by rw [abs_of_pos hM]; apply hm)

lemma m_nn (f : F) : 0 ≤ m f := integral_nonneg fun x => mul_self_nonneg (f x)
lemma t_nn (f : F) : 0 ≤ t f := div_nonneg (Finset.sum_nonneg fun _ _ => m_nn _) (by norm_num)

structure Reg (f : F) : Prop where
  cd : ContDiff ℝ 1 f
  lp : MemLp f 2
  dl : ∀ a, MemLp (d a f) 2

variable {r C : ℝ} {w : F}
lemma Cut.test (h : Cut r C w) {f : F} (hf : ContDiff ℝ 1 f) : Test (fun x => w x * f x) :=
  ⟨h.cd.mul hf, h.cs.mul_right⟩
lemma Cut.mass (h : Cut r C w) {f : F} (hf : Test f) : m (fun x => w x * f x) ≤ m f := by
  have hu := h.test hf.cd
  refine integral_mono (intmul hu.lp hu.lp) (intmul hf.lp hf.lp) fun x => ?_
  rw [← sq, mul_pow, ← sq (f x)]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h.pos x) (h.le x))

lemma Cut.kin (h : Cut r C w) {f : F} (hf : Reg f) :
    t (fun x => w x * f x) ≤ t f + (3 * C / (2 * r ^ 2)) * m f := by
  let g : F := fun x => w x * f x
  have h1 (a : I) : m (d a g) ≤ m (d a f) + C / r ^ 2 * m f := by
    have hg := (h.test hf.cd).dlp a
    unfold m dot
    rw [← integral_const_mul, ← integral_add (intmul (hf.dl a) (hf.dl a))
      ((intmul hf.lp hf.lp).const_mul _)]
    refine integral_mono (intmul hg hg) ((intmul (hf.dl a) (hf.dl a)).add
      ((intmul hf.lp hf.lp).const_mul _)) (fun x => ?_)
    rw [← sq, ← sq, ← sq, d_mul h.df (hf.cd.differentiable one_ne_zero)]
    exact h.est a x _ _
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h1 a)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  push_cast at hh
  change (∑ a, m (d a g)) / 2 ≤ _
  rw [t]
  apply (div_le_div_of_nonneg_right hh (show (0:ℝ) ≤ 2 by norm_num)).trans
  apply le_of_eq; ring

def Local (r : ℝ) (f : F) : Prop := Test f ∧ ∀ x, 2*r ≤ ‖x‖ → f x = 0

lemma Cut.localize {U : F} {L : ℝ} (h : Cut r C w)
    (hU : LocallyIntegrable U volume) (hu : ∀ x, 0 ≤ U x)
    (hout : ∀ x, r < ‖x‖ → U x ≤ L)
    {f : F} (hf : Reg f) {A : ℝ}
    (hb : q U (fun x => w x * f x) ≥ -L * m (fun x => w x * f x) - A) :
    Integrable (fun x => U x * (f x * f x)) ∧
    pot U f ≤ t f + (L + 3*C/(2*r^2)) * m f + A := by
  let g := fun x => w x * f x
  have hg : Test g := h.test hf.cd
  let B := fun x => U x * (g x * g x) + L * (f x * f x - g x * g x)
  have hi := tint hU hg hg
  have hk : Integrable (fun x => f x * f x - g x * g x) := (intmul hf.lp hf.lp).sub (intmul hg.lp hg.lp)
  have hB : Integrable B := hi.add (hk.const_mul L)
  have hb' (x : E3) : U x * (f x * f x) ≤ B x := by
    by_cases hx : ‖x‖ ≤ r
    · simp [B,g,h.inside x hx]
    have hm : g x * g x ≤ f x * f x := by
      rw [← sq, ← sq, show g x = w x * f x from rfl, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (h.pos x) (h.le x))
    unfold B
    linarith [mul_le_mul_of_nonneg_right (hout x (lt_of_not_ge hx)) (sub_nonneg.mpr hm)]
  have hj : Integrable (fun x => U x * (f x * f x)) := by
    apply hB.mono' (hU.aestronglyMeasurable.mul (intmul hf.lp hf.lp).1)
    filter_upwards with x
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (hu x) (mul_self_nonneg _))]
    exact hb' x
  refine ⟨hj, ?_⟩
  have hy := integral_mono hj hB hb'
  unfold B at hy
  rw [integral_add hi (hk.const_mul L), integral_const_mul,
    integral_sub (intmul hf.lp hf.lp) (intmul hg.lp hg.lp)] at hy
  change pot U f ≤ pot U g + L * (m f - m g) at hy
  change t g - pot U g ≥ -L * m g - A at hb
  linarith [show t g ≤ t f + 3*C/(2*r^2)*m f from h.kin hf]

-- 光滑化不增 L² 范数。对加减固定函数后的平方用 Fatou 引理，得到配对收敛。
open ContinuousLinearMap in
def cv (b f : F) : F := b ⋆[lsmul ℝ ℝ] f
abbrev Bump := ContDiffBump (0 : E3)
def η (b : Bump) : F := b.normed volume
lemma η_test (b : Bump) : Test (η b) :=
  ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
lemma cv_swap (b f : F) (x : E3) : cv b f x = ∫ y, b (x-y) * f y :=
  convolution_lsmul_swap ..
lemma cv_reg (b : Bump) {f : F} (hf : MemLp f 2) : ContDiff ℝ 1 (cv (η b) f) :=
  (η_test b).cs.contDiff_convolution_left _ (η_test b).cd (hf.locallyIntegrable (by norm_num))
lemma cv_der (b : Bump) {f : F} (hf : MemLp f 2) (a : I) (x : E3) :
    d a (cv (η b) f) x = ∫ y, d a (η b) (x-y) * f y := by
  have hd := (η_test b).cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (η_test b).cd (hf.locallyIntegrable (by norm_num)) x
  unfold d cv
  rw [hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  · rfl
  · exact ((η_test b).cs.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E3).flip (hf.locallyIntegrable (by norm_num))
      ((η_test b).cd.continuous_fderiv one_ne_zero) x

open ContinuousLinearMap in
lemma cv_mass (b : Bump) {f : F} (hf : MemLp f 2) :
    MemLp (cv (η b) f) 2 ∧ m (cv (η b) f) ≤ m f := by
  have hi : Integrable (η b) := b.integrable_normed
  let g := cv (η b) f
  let k : F := fun x => f x * f x
  have hk : Integrable k := intmul hf hf
  have h1 : Integrable (cv (η b) k) := hi.integrable_convolution (lsmul ℝ ℝ) hk
  have h2 : (∫ x, cv (η b) k x) = m f := by
    unfold cv
    rw [integral_convolution (lsmul ℝ ℝ) hi hk]
    simp [η, b.integral_normed, m, dot, k]
  have h3 (x : E3) : g x * g x ≤ cv (η b) k x := by
    let z : F := fun y => η b (x-y)
    have hi' : Integrable z := hi.comp_sub_left _
    have hfk : Integrable (fun y => z y * f y) :=
      ((η_test b).cs.convolutionExists_right (lsmul ℝ ℝ).flip (hf.locallyIntegrable (by norm_num))
        (η_test b).ct x)
    have hkk : Integrable (fun y => z y * k y) :=
      ((η_test b).cs.convolutionExists_right (lsmul ℝ ℝ).flip hk.locallyIntegrable
        (η_test b).ct x)
    have he : (∫ y, z y) = 1 := (integral_sub_left_eq_self _ _ x).trans b.integral_normed
    have hn := integral_mono (((hfk.const_mul (2*g x)).sub (hi'.const_mul (g x ^ 2)))) hkk
      (show ∀ y, 2*g x * (z y * f y) - g x^2 * z y ≤ z y * k y from fun y => by
        unfold k
        nlinarith [mul_nonneg (show 0 ≤ z y from b.nonneg_normed _) (sq_nonneg (g x - f y))])
    simp only [Pi.sub_apply] at hn
    rw [integral_sub (hfk.const_mul _) (hi'.const_mul _), integral_const_mul, integral_const_mul, he] at hn
    have hfx : (∫ y, z y * f y) = g x := (cv_swap (η b) f x).symm
    rw [hfx] at hn
    rw [cv_swap]
    change _ ≤ ∫ y, z y * k y
    linarith
  have hg : MemLp g 2 := by
    have ha := (cv_reg b hf).continuous.aestronglyMeasurable (μ := volume)
    rw [memLp_two_iff_integrable_sq ha]
    refine h1.mono' (((cv_reg b hf).continuous.pow 2).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact h3 x
  exact ⟨hg, (integral_mono (intmul hg hg) h1 h3).trans_eq h2⟩

def eps (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
def moll (n : ℕ) : Bump := ⟨eps n / 2, eps n, by unfold eps; positivity,
  by have : 0 < eps n := by unfold eps; positivity
     linarith⟩
lemma cv_ae {f : F} (hf : MemLp f 2) :
    ∀ᵐ x, Tendsto (fun n => cv (η (moll n)) f x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := moll) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun i => by simp [moll]; linarith) (hf.locallyIntegrable (by norm_num))

lemma dot_comm (u v : F) : dot u v = dot v u := by simp [dot, mul_comm]
lemma m_shift {f v : F} (hf : MemLp f 2) (hv : MemLp v 2) (a : ℝ) :
    m (fun x => f x + a * v x) = m f + 2*a*dot f v + a^2*m v := by
  have hi : Integrable (fun x => f x*f x + 2*a*(f x*v x)) := (intmul hf hf).add ((intmul hf hv).const_mul _)
  unfold m dot
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (intmul hf hf) ((intmul hf hv).const_mul _),
    ← integral_add hi ((intmul hv hv).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma cv_dot {f v : F} (hf : MemLp f 2) (hv : MemLp v 2) :
    Tendsto (fun n => dot (cv (η (moll n)) f) v) atTop (𝓝 (dot f v)) := by
  let g n := cv (η (moll n)) f
  have hg (n : ℕ) : MemLp (g n) 2 := (cv_mass _ hf).1
  have h (a c : ℝ) (hc : ∃ᶠ n in atTop, a * dot (g n) v ≤ c) : a * dot f v ≤ c := by
    obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hc
    have hu (n : ℕ) : MemLp (fun x => g (φ n) x + a * v x) 2 :=
      (hg _).add (hv.const_mul a)
    have hh := fatou (f := fun x => (f x + a * v x) * (f x + a * v x))
      (g := fun n x => (g (φ n) x + a * v x) * (g (φ n) x + a * v x))
      (b := fun _ => m f + 2*c + a^2*m v) (fun _ => mul_self_nonneg _) (fun _ _ => mul_self_nonneg _)
      (fun i => intmul (hu i) (hu i)) (by
        filter_upwards [cv_ae hf] with x hx
        exact ((hx.comp hφ.tendsto_atTop).add tendsto_const_nhds).mul ((hx.comp hφ.tendsto_atTop).add tendsto_const_nhds))
      tendsto_const_nhds (fun i => by
        change m (fun x => g (φ i) x + a*v x) ≤ _
        rw [m_shift (hg _) hv]
        linarith [hp i, show m (g (φ i)) ≤ m f from (cv_mass _ hf).2])
    have h' : m (fun x => f x + a*v x) ≤ _ := hh.2
    rw [m_shift hf hv] at h'
    linarith
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · by_contra! hh
    linarith [h 1 c (hh.mono fun i hi => by simpa [g] using hi)]
  · by_contra! hh
    linarith [h (-1) (-c) (hh.mono fun i hi => by simpa [g] using hi)]

def Weak (f : F) (g : I → F) : Prop :=
  MemLp f 2 ∧ (∀ a, MemLp (g a) 2) ∧
  ∀ n a, d a (cv (η (moll n)) f) = cv (η (moll n)) (g a)

def Lower {J : Type} (U : F) (L : ℝ) (s : Finset J) (A : J → ℝ) (P : J → F) : Prop :=
  ∀ f, Reg f → Integrable (fun x => U x * (f x * f x)) ∧
  pot U f ≤ t f + L*m f + ∑ i ∈ s, A i * dot f (P i) ^ 2

lemma weak_lower {J : Type} {U : F} {L : ℝ} {s : Finset J} {A : J → ℝ} {P : J → F}
    (hl : 0 ≤ L) (hu : ∀ x, 0 ≤ U x) (hp : ∀ i ∈ s, MemLp (P i) 2)
    (h : Lower U L s A P) {f : F} {g : I → F} (hf : Weak f g) :
    Integrable (fun x => U x * (f x * f x)) ∧
    pot U f ≤ (∑ a, m (g a))/2 + L*m f + ∑ i ∈ s, A i * dot f (P i) ^ 2 := by
  let u n := cv (η (moll n)) f
  have hs (n : ℕ) : Reg (u n) := by
    refine ⟨cv_reg _ hf.1, (cv_mass _ hf.1).1, fun a => ?_⟩
    unfold u
    rw [hf.2.2]
    exact (cv_mass _ (hf.2.1 a)).1
  refine fatou (g := fun n x => U x * (u n x * u n x))
    (b := fun n => (∑ a, m (g a))/2 + L*m f + ∑ i ∈ s, A i * dot (u n) (P i) ^ 2)
    (fun x => mul_nonneg (hu x) (mul_self_nonneg _)) (fun n x => mul_nonneg (hu x) (mul_self_nonneg _))
    (fun n => (h _ (hs n)).1) ?_ ?_ ?_
  · filter_upwards [cv_ae hf.1] with x hx using tendsto_const_nhds.mul (hx.mul hx)
  · exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i hi =>
      tendsto_const_nhds.mul ((cv_dot hf.1 (hp i hi)).pow _))
  intro n
  refine (h _ (hs n)).2.trans (add_le_add ?_ le_rfl)
  apply add_le_add _ (mul_le_mul_of_nonneg_left (cv_mass _ hf.1).2 hl)
  unfold t u
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => by
    rw [hf.2.2]; exact (cv_mass _ (hf.2.1 a)).2)) (by norm_num)

abbrev X := E3 × E3
abbrev H := X → ℝ
def sl (k : H) (y : E3) : F := fun x => k (x,y)
lemma sliced {k : H} (hk : MemLp k 2) : ∀ᵐ y, MemLp (sl k y) 2 := by
  filter_upwards [hk.1.prodMk_right, hk.integrable_sq.prod_left_ae] with y hy h
  exact (memLp_two_iff_integrable_sq hy).mpr h
lemma sl_int {k : H} (hk : MemLp k 2) : Integrable (fun y => m (sl k y)) :=
  (hk.integrable_mul hk).integral_prod_right
lemma sl_m {k : H} (hk : MemLp k 2) : (∫ y, m (sl k y)) = ∫ p, k p ^ 2 := by
  simp only [m,dot,sl,← sq]
  exact (integral_prod_symm _ hk.integrable_sq).symm

lemma dot_le {f g : F} (hf : MemLp f 2) (hg : MemLp g 2) :
    dot f g ^ 2 ≤ m f * m g := by
  have h (a : ℝ) : 0 ≤ m f + 2*a*dot f g + a^2*m g := by rw [← m_shift hf hg]; apply m_nn
  by_cases he : m g = 0
  · rw [he, mul_zero]
    by_cases hz : dot f g = 0
    · simp [hz]
    have hh := h (-(m f + 1) / (2*dot f g))
    rw [he, mul_zero, add_zero] at hh
    field_simp at hh
    linarith
  have hh := h (-dot f g / m g)
  have hp := lt_of_le_of_ne (m_nn g) (Ne.symm he)
  field_simp at hh
  nlinarith

lemma sl_dot {k : H} (hk : MemLp k 2) {v : F} (hv : MemLp v 2) :
    MemLp (fun y => dot (sl k y) v) 2 := by
  have ha : AEStronglyMeasurable (fun p : X => k p * v p.1) volume := hk.1.mul hv.1.comp_fst
  have hm : AEStronglyMeasurable (fun y => dot (sl k y) v) volume :=
    ha.prod_swap.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hm]
  refine ((sl_int hk).mul_const (m v)).mono' (hm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [sliced hk] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact dot_le hy hv

lemma tensor_cs {f g : F} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : X => f p.1 * g p.2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact)
  intro x hx
  have h := mul_ne_zero_iff.mp hx
  exact ⟨subset_tsupport _ h.1, subset_tsupport _ h.2⟩

lemma sl_dot_test {k : H} (hk : MemLp k 2) {v b : F} (hv : Continuous v)
    (hvc : HasCompactSupport v) (hb : Test b) :
    (∫ y, b y • dot (sl k y) v) = ∫ p, k p * (v p.1 * b p.2) := by
  have hvb : MemLp (fun p : X => v p.1 * b p.2) 2 :=
    ((hv.comp continuous_fst).mul (hb.ct.comp continuous_snd)).memLp_of_hasCompactSupport
      (tensor_cs hvc hb.cs)
  have hi : Integrable (fun p : X => k p * (v p.1 * b p.2)) := hk.integrable_mul hvb
  refine Eq.trans ?_ (integral_prod_symm _ hi).symm
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, dot, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [sl]; ring)

def Weak2 (k : H) (g : I → H) : Prop :=
  MemLp k 2 ∧ (∀ a, MemLp (g a) 2) ∧ ∀ (φ : H), ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∀ a, (∫ p, k p * fderiv ℝ φ p (dirX a)) = -(∫ p, g a p * φ p)

lemma tensor_d (hu : Test u) (hv : Test v) (a : I) (p : X) :
    fderiv ℝ (fun p : X => u p.1 * v p.2) p (dirX a) = d a u p.1 * v p.2 := by
  have h := (hu.df p.1).hasFDerivAt.comp p (hasFDerivAt_fst : HasFDerivAt (@Prod.fst E3 E3)
    (ContinuousLinearMap.fst ℝ E3 E3) p)
  have k := (hv.df p.2).hasFDerivAt.comp p (hasFDerivAt_snd : HasFDerivAt (@Prod.snd E3 E3)
    (ContinuousLinearMap.snd ℝ E3 E3) p)
  change fderiv ℝ ((u ∘ Prod.fst) * (v ∘ Prod.snd) : H) p _ = _
  rw [(h.mul k).fderiv]
  simp [d, dirX, e, mul_comm]

lemma weak_dot {k : H} {g : I → H} (h : Weak2 k g) (hu : Test u) (a : I) :
    ∀ᵐ y, dot (sl k y) (d a u) = - dot (sl (g a) y) u := by
  have h1 := (sl_dot h.1 (hu.dlp a)).locallyIntegrable (by norm_num)
  have h2 := (sl_dot (h.2.1 a) hu.lp).neg.locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq h1 h2
  intro b hb hbc
  have hb' : Test b := ⟨hb.of_le (by simp), hbc⟩
  simp only [Pi.neg_apply, smul_neg, integral_neg]
  rw [sl_dot_test h.1 (hu.der a) (hu.supp a) hb', sl_dot_test (h.2.1 a) hu.ct hu.cs hb']
  have hh := h.2.2 (fun p => u p.1*b p.2) ((hu.cd.comp contDiff_fst).mul
    (hb'.cd.comp contDiff_snd)) (tensor_cs hu.cs hb'.cs) a
  simpa only [tensor_d hu hb'] using hh

lemma flip_d (hu : Test u) (z : E3) (a : I) (x : E3) :
    d a (fun x => u (z - x)) x = - d a u (z-x) := by
  have h := (hu.df (z-x)).hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℝ) z x).sub
    (hasFDerivAt_id x))
  unfold d
  change fderiv ℝ (u ∘ (fun y => z-y)) x (e a) = _
  rw [h.fderiv]
  simp

-- 以乘积函数测试弱导数。对每个光滑化尺度只须在可数稠密集上取得共同的满测集。
lemma weak_sl {k : H} {g : I → H} (h : Weak2 k g) :
    ∀ᵐ y, Weak (sl k y) (fun a => sl (g a) y) := by
  have hp (b : Bump) (a : I) (z : E3) :
      ∀ᵐ y, d a (cv (η b) (sl k y)) z = cv (η b) (sl (g a) y) z := by
    have hu : Test (fun x => η b (z-x)) := ⟨(η_test b).cd.comp (contDiff_const.sub contDiff_id),
      (η_test b).cs.comp_homeomorph (Homeomorph.subLeft z)⟩
    filter_upwards [weak_dot h hu a, sliced h.1] with y hy hk
    simp only [dot, flip_d (η_test b), mul_neg, integral_neg, neg_inj] at hy
    rw [cv_der b hk, cv_swap]
    simpa only [mul_comm] using hy
  have he : ∀ᵐ y, ∀ n a i, d a (cv (η (moll n)) (sl k y)) (TopologicalSpace.denseSeq E3 i) =
      cv (η (moll n)) (sl (g a) y) (TopologicalSpace.denseSeq E3 i) :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ae_all_iff.mpr fun i => hp _ _ _
  filter_upwards [sliced h.1, ae_all_iff.mpr (fun a => sliced (h.2.1 a)), he] with y hk hg hy
  refine ⟨hk,hg,fun n a => ?_⟩
  exact (TopologicalSpace.denseRange_denseSeq E3).equalizer
    (((cv_reg _ hk).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (cv_reg _ (hg a)).continuous (funext (hy n a))

def mass (k : H) := ∫ p, k p ^ 2
def proj (k : H) (v : F) := ∫ y, dot (sl k y) v ^ 2
def att (U : F) (k : H) := ∫ p, U p.1 * (k p * k p)
lemma lower2 {J : Type} {U : F} {L : ℝ} {s : Finset J} {A : J → ℝ} {P : J → F}
    (hl : 0 ≤ L) (hu : ∀ x, 0 ≤ U x) (hU : LocallyIntegrable U volume)
    (hp : ∀ i ∈ s, MemLp (P i) 2) (h : Lower U L s A P)
    {k : H} {g : I → H} (hf : Weak2 k g) :
    Integrable (fun p => U p.1 * (k p * k p)) ∧
    att U k ≤ (∑ a, mass (g a))/2 + L*mass k + ∑ i ∈ s, A i * proj k (P i) := by
  let B := fun y => (∑ a, m (sl (g a) y))/2 + L*m (sl k y) +
    ∑ i ∈ s, A i * dot (sl k y) (P i) ^ 2
  have ht := fun a => sl_int (hf.2.1 a)
  have hw := fun i hi => ((sl_dot hf.1 (hp i hi)).integrable_sq).const_mul (A i)
  have ht' := (integrable_finsetSum Finset.univ (fun a _ => ht a)).div_const (2 : ℝ)
  have hc : Integrable (fun y => (∑ a, m (sl (g a) y))/2 + L*m (sl k y)) :=
    ht'.add ((sl_int hf.1).const_mul _)
  have hw' := integrable_finsetSum s hw
  have hB : Integrable B := hc.add hw'
  let F' : H := fun p => U p.1 * (k p * k p)
  have ha : AEStronglyMeasurable F' volume :=
    hU.aestronglyMeasurable.comp_fst.mul (hf.1.1.mul hf.1.1)
  have hh : ∀ᵐ y, Integrable (sl F' y) ∧ (∫ x, F' (x,y)) ≤ B y :=
    (weak_sl hf).mono fun _ hy => weak_lower hl hu hp h hy
  have hn (p : X) : 0 ≤ F' p := mul_nonneg (hu _) (mul_self_nonneg _)
  have hi : Integrable F' := by
    apply (integrable_prod_iff' ha).mpr
    refine ⟨hh.mono fun _ h' => h'.1, ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    apply hB.mono' ha.prod_swap.integral_prod_right'
    filter_upwards [hh] with y hy
    simp only [Prod.swap_prod_mk]
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => hn (x,y)))]
    exact hy.2
  refine ⟨hi, (integral_prod_symm _ hi).le.trans ?_⟩
  apply (integral_mono_ae hi.integral_prod_right hB (hh.mono fun _ hy => hy.2)).trans
  unfold B
  rw [integral_add hc hw', integral_add ht' ((sl_int hf.1).const_mul _), integral_div,
    integral_const_mul, integral_finsetSum _ (fun a _ => ht a), integral_finsetSum _ hw]
  simp only [integral_const_mul, sl_m hf.1, fun a => sl_m (hf.2.1 a), mass, proj, le_refl]

abbrev Spin := Fin 2
abbrev CX := X → ℂ
abbrev Grad := Spin → Spin → I → E3 → E3 → ℂ
def kc (K : Kernel) (i j : Spin) : CX := fun p => K i j p.1 p.2
def gc (G : Grad) (i j : Spin) (a : I) : CX := fun p => G i j a p.1 p.2
def cm (k : CX) := ∫ p, ‖k p‖^2
def ca (U : F) (k : CX) := ∫ p, U p.1 * ‖k p‖^2
def cp (k : CX) (v : F) := proj (Complex.re ∘ k) v + proj (Complex.im ∘ k) v
def glp (G : Grad) := ∀ i j a, MemLp (gc G i j a) 2
def tk (G : Grad) := (1/2:ℝ) * ∑ i, ∑ j, ∑ a, cm (gc G i j a)
lemma clp {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ} (h : MemLp f 2 μ) :
    MemLp (fun y => (f y : ℂ)) 2 μ :=
  h.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable h.1)
    (Eventually.of_forall fun y => by simp)
lemma cm_eq {k : CX} (hk : MemLp k 2) :
    cm k = mass (Complex.re ∘ k) + mass (Complex.im ∘ k) := by
  unfold cm mass
  have hr : MemLp (Complex.re ∘ k) 2 := hk.re
  have hi : MemLp (Complex.im ∘ k) 2 := hk.im
  rw [← integral_add hr.integrable_sq hi.integrable_sq]
  simp only [Function.comp_apply, Complex.sq_norm, Complex.normSq_apply,← sq]

lemma cweak {K : Kernel} {N : ℝ} (hK : IsState K N) {G : Grad} (hg : glp G)
    (h : IsWeakGradX K G) (i j : Spin) :
    Weak2 (Complex.re ∘ kc K i j) (fun a => Complex.re ∘ gc G i j a) ∧
    Weak2 (Complex.im ∘ kc K i j) (fun a => Complex.im ∘ gc G i j a) := by
  have h1 {k : CX} (hk : MemLp k 2) {φ : H} (hp : MemLp φ 2) :
      Integrable (fun p => k p * (φ p : ℂ)) := hk.integrable_mul (clp hp)
  have hx (φ : H) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (a : I) :
      Integrable (fun p => kc K i j p * (fderiv ℝ φ p (dirX a) : ℂ)) :=
    h1 (hK.1 i j) (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (dirX a)))
  constructor
  · refine ⟨(hK.1 i j).re, fun a => (hg i j a).re, fun φ hφ hc a => ?_⟩
    have e := congrArg Complex.re (h φ hφ hc i j a)
    change Complex.re (∫ p, kc K i j p * (fderiv ℝ φ p (dirX a) : ℂ)) =
      Complex.re (-(∫ p, gc G i j a p * (φ p : ℂ))) at e
    rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hx φ hφ hc a),
      ← Complex.reCLM.integral_comp_comm (h1 (hg i j a) (hφ.continuous.memLp_of_hasCompactSupport hc))] at e
    simpa using e
  · refine ⟨(hK.1 i j).im, fun a => (hg i j a).im, fun φ hφ hc a => ?_⟩
    have e := congrArg Complex.im (h φ hφ hc i j a)
    change Complex.im (∫ p, kc K i j p * (fderiv ℝ φ p (dirX a) : ℂ)) =
      Complex.im (-(∫ p, gc G i j a p * (φ p : ℂ))) at e
    rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (hx φ hφ hc a),
      ← Complex.imCLM.integral_comp_comm (h1 (hg i j a) (hφ.continuous.memLp_of_hasCompactSupport hc))] at e
    simpa using e

lemma clower {J : Type} {U : F} {L : ℝ} {s : Finset J} {A : J → ℝ} {P : J → F}
    (hl : 0 ≤ L) (hu : ∀ x, 0 ≤ U x) (hU : LocallyIntegrable U volume)
    (hp : ∀ i ∈ s, MemLp (P i) 2) (h : Lower U L s A P)
    {K : Kernel} {N : ℝ} (hK : IsState K N) {G : Grad} (hg : glp G)
    (hw : IsWeakGradX K G) (i j : Spin) :
    Integrable (fun p => U p.1 * ‖kc K i j p‖^2) ∧
    ca U (kc K i j) ≤ (∑ a, cm (gc G i j a))/2 + L*cm (kc K i j) +
      ∑ l ∈ s, A l * cp (kc K i j) (P l) := by
  obtain ⟨hr,hi⟩ := cweak hK hg hw i j
  obtain ⟨hir,hr'⟩ := lower2 hl hu hU hp h hr
  obtain ⟨hii,hi'⟩ := lower2 hl hu hU hp h hi
  constructor
  · have ht : Integrable (fun p => U p.1 * ((kc K i j p).re * (kc K i j p).re) + U p.1 * ((kc K i j p).im * (kc K i j p).im)) := hir.add hii
    simpa only [Complex.sq_norm, Complex.normSq_apply,mul_add] using ht
  have he : ca U (kc K i j) = att U (Complex.re ∘ kc K i j) + att U (Complex.im ∘ kc K i j) := by
    unfold ca att
    rw [← integral_add hir hii]
    simp only [Function.comp_apply, Complex.sq_norm, Complex.normSq_apply,mul_add]
  rw [he, cm_eq (k := kc K i j) (hK.1 i j)]
  simp only [fun a => cm_eq (hg i j a), cp, mul_add, Finset.sum_add_distrib]
  linarith

-- 用单个自旋分量测试收缩条件。厄米对称性将作用在核左边的投影移到右边。
lemma cp_bound {K : Kernel} {N : ℝ} (hK : IsState K N) (i : Spin) (hv : Test v) :
    ∑ j, cp (kc K i j) v ≤ m v := by
  let f (l : Spin) (x : E3) : ℂ := if l = i then v x else 0
  have hf (l : Spin) : MemLp (f l) 2 := by
    by_cases hl : l = i
    · simpa [f,hl] using clp hv.lp
    simp [f,hl]
  have hc := (hK.2.2.1 f hf).2
  have he (l : Spin) : (∫ x, ‖f l x‖^2) = if l = i then m v else 0 := by
    by_cases hl : l = i <;> simp [f,hl,m,dot,← sq, Real.norm_eq_abs]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc
  refine le_trans (Finset.sum_le_sum (fun j _ => le_of_eq ?_)) hc
  let k := kc K i j
  have hk : MemLp k 2 := hK.1 i j
  have hr : MemLp (Complex.re ∘ k) 2 := hk.re
  have hi : MemLp (Complex.im ∘ k) 2 := hk.im
  unfold cp proj
  rw [← integral_add (sl_dot hr hv.lp).integrable_sq (sl_dot hi hv.lp).integrable_sq]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (hK.2.1 j i), hk.1.prodMk_right,
    ((memLp_two_iff_integrable_sq_norm hk.1).mp hk).prod_left_ae] with y hy hy' hy''
  have hky : MemLp (fun x => k (x,y)) 2 := (memLp_two_iff_integrable_sq_norm hy').mpr hy''
  have ht : Integrable (fun x => k (x,y) * (v x : ℂ)) := hky.integrable_mul (clp hv.lp)
  have ha : OMA.S_mueller_functional_diatomic_binding.apply K f j y =
      starRingEnd ℂ (∫ x, k (x,y) * (v x : ℂ)) := by
    unfold OMA.S_mueller_functional_diatomic_binding.apply
    rw [Finset.sum_eq_single i]
    · rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      change K i j x y = starRingEnd ℂ (K j i y x) at hx
      simp [k,kc,f,hx]
    · intro l _ hl
      simp [f,hl]
    · simp
  rw [ha, RCLike.norm_conj, Complex.sq_norm, Complex.normSq_apply,
    ← Complex.reCLM_apply, ← Complex.imCLM_apply, ← Complex.reCLM.integral_comp_comm ht,
    ← Complex.imCLM.integral_comp_comm ht]
  simp [sl, dot, sq, k]

lemma intc {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] (μ : Measure Y) [μ.IsAddHaarMeasure] (c : ℝ)
    (hc : Integrable (fun _ : Y => c) μ) : c = 0 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg μ (fun _ : Y => |c|) (show (0:ℝ) ≤ 2 by norm_num)
  have hp : (1:ℝ) < 2 ^ Module.finrank ℝ Y :=
    one_lt_pow₀ (by norm_num) (Module.finrank_pos (R := ℝ) (M := Y)).ne'
  rw [smul_eq_mul] at h
  have hz : (∫ _ : Y, |c| ∂μ) = 0 := by
    exact (mul_eq_zero.mp (show (2 ^ Module.finrank ℝ Y - 1) * (∫ _ : Y, |c| ∂μ) = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr hp.ne')
  have hh := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg c) hc.abs).mp hz
  exact abs_eq_zero.mp (hh.exists.choose_spec)

lemma add_c_le {f : F} (hf : Integrable f) (h : ∀ x, 0 ≤ f x) (c : ℝ) :
    (∫ x, f x + c) ≤ ∫ x, f x := by
  by_cases he : Integrable (fun x => f x + c)
  · have hi : Integrable (fun _ : E3 => c) := by
      simpa [Pi.sub_def] using he.sub hf
    simp [intc volume c hi]
  rw [integral_undef he]
  exact integral_nonneg h

def attr (U : F) (K : Kernel) := ∫ x, U x * density K x
lemma attr_eq {U : F} {K : Kernel}
    (hi : ∀ i j, Integrable (fun p => U p.1 * ‖kc K i j p‖^2)) :
    Integrable (fun x => U x * density K x) ∧ attr U K = ∑ i, ∑ j, ca U (kc K i j) := by
  have h (x : E3) : U x * density K x = ∑ i, ∑ j, ∫ y, U x * ‖kc K i j (x,y)‖^2 := by
    simp only [density, kc, integral_const_mul, Finset.mul_sum]
  have hc (i : Spin) := integrable_finsetSum Finset.univ (fun j _ => (hi i j).integral_prod_left)
  unfold attr
  simp_rw [h]
  refine ⟨integrable_finsetSum _ (fun i _ => hc i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hc i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).integral_prod_left)]
  exact Finset.sum_congr rfl fun j _ => (integral_prod _ (hi i j)).symm

-- 保持原声明中两个积分号的作用域。此处的减法在关于 p 的积分内。
def hart (K : Kernel) := (1/2:ℝ) * ∫ p : X,
    density K p.1 * density K p.2 / dist p.1 p.2 -
    (1/2:ℝ) * ∑ i, ∑ j, ∫ p : X, ‖kc K i j p‖ ^ 2 / dist p.1 p.2
lemma energy_def (U : F) (K : Kernel) :
    energy U K = kinetic K - ∫ x, U x * density K x + hart K := rfl
lemma den_nn (K : Kernel) (x : E3) : 0 ≤ density K x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
lemma kin_le {K : Kernel} {G : Grad} (hg : glp G) (hw : IsWeakGradX K G) :
    kinetic K ≤ tk G := by
  unfold kinetic
  refine csInf_le ?_ ⟨G,hg,hw,rfl⟩
  refine ⟨0, fun x hx => ?_⟩
  obtain ⟨G',-, -,rfl⟩ := hx
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

structure Bound {J : Type} (U : F) (L : ℝ) (s : Finset J) (A : Spin → J → ℝ) (P : J → F) : Prop where
  lp : 0 ≤ L
  pos : ∀ x, 0 ≤ U x
  loc : LocallyIntegrable U volume
  valid : ∀ i ∈ s, Test (P i) ∧ m (P i) ≤ 1
  nn : ∀ σ i, i ∈ s → 0 ≤ A σ i
  low : ∀ σ, Lower U L s (A σ) P

variable {J : Type} {U : F} {L : ℝ} {s : Finset J} {A : Spin → J → ℝ} {P : J → F}
lemma Bound.state (h : Bound U L s A P) {K : Kernel} {N : ℝ} (hk : IsState K N) :
    -(L*N + ∑ i, ∑ l ∈ s, A i l) ≤ energy U K := by
  have hc (G : Grad) (hg : glp G) (hw : IsWeakGradX K G) (i j : Spin) :=
    clower h.lp h.pos h.loc (fun l hl => (h.valid l hl).1.lp) (h.low i) hk hg hw i j
  obtain ⟨G,hg,hw⟩ := hk.2.2.2.2
  obtain ⟨hi,ha⟩ := attr_eq (fun i j => (hc G hg hw i j).1)
  have hp := add_c_le hi (fun x => mul_nonneg (h.pos x) (den_nn K x)) (hart K)
  rw [energy_def]
  apply le_trans _ (sub_le_sub_left hp _)
  have ht : attr U K - (L*N + ∑ i, ∑ l ∈ s, A i l) ≤ kinetic K := by
    unfold kinetic
    refine le_csInf ⟨tk G,G,hg,hw,rfl⟩ ?_
    rintro _ ⟨D,hd,hdw,rfl⟩
    change _ ≤ tk D
    rw [ha, ← hk.2.2.2.1]
    have he (i : Spin) : ∑ j, ∑ l ∈ s, A i l * cp (kc K i j) (P l) ≤ ∑ l ∈ s, A i l := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro l hl
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (h.nn i l hl)
        ((cp_bound hk i (h.valid l hl).1).trans (h.valid l hl).2)
    have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => (hc D hd hdw i j).2)
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hb
    change _ - (L*(∑ i, ∑ j, cm (kc K i j)) + _) ≤ (1/2:ℝ) * ∑ i, ∑ j, ∑ a, cm (gc D i j a)
    linarith [Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)]
  change _ ≤ kinetic K - attr U K
  linarith

lemma Bound.ground (h : Bound U L s A P) {N : ℝ} (hn : 0 ≤ N) :
    -(L*N + ∑ i, ∑ l ∈ s, A i l) ≤ groundEnergy U N := by
  unfold groundEnergy
  rcases (Set.eq_empty_or_nonempty {e | ∃ K, IsState K N ∧ e = energy U K}) with he|he
  · rw [he, Real.sInf_empty]
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg h.lp hn) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun l hl => h.nn i l hl))
  apply le_csInf he
  rintro _ ⟨K,hk,rfl⟩
  exact h.state hk

lemma V_nn {z : ℝ} (hz : 0 ≤ z) (c x : E3) : 0 ≤ V z c x := by unfold V W; positivity

lemma mol_upper {z w R N : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    {K : Kernel} (hk : IsState K N) :
    groundEnergy (moleculePotential z w R) N ≤ energy (moleculePotential z w R) K := by
  rw [mol_V]
  obtain ⟨C,hC,hh⟩ := cuts
  let c := R • e 0
  let r := ‖c‖ + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨χ,hχ⟩ := hh r hr
  let L := 3*z^2 + 3*w^2 + z + w
  let U := V z 0 + V w c
  have hu : ∀ x, 0 ≤ U x := fun x => add_nonneg (V_nn hz _ _) (V_nn hw _ _)
  have hi : LocallyIntegrable U volume := (locV z 0).add (locV w c)
  have hout (x : E3) (hx : r < ‖x‖) : U x ≤ L := by
    have h0 : 1 ≤ dist x 0 := by rw [dist_zero_right]; unfold r at hx; linarith [norm_nonneg c]
    have h1 : 1 ≤ dist x c := by
      have := dist_triangle x c 0
      rw [dist_zero_right,dist_zero_right] at this
      unfold r at hx; linarith
    have he {y : E3} (h : 1 ≤ dist x y) : W y x ≤ 1 := one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<1) h |>.trans (by norm_num)
    unfold U V L
    rw [Pi.add_apply]
    nlinarith [mul_le_of_le_one_right hz (he h0), mul_le_of_le_one_right hw (he h1)]
  have hb : Bound U (L + 3*C/(2*r^2)) (∅ : Finset Unit) (fun _ _ => 0) (fun _ => 0) := by
    refine ⟨by unfold L; positivity, hu,hi,by simp,by simp,fun i f hf => ?_⟩
    apply hχ.localize hi hu hout hf
    have hy := q_bound hz hw c (hχ.test hf.cd)
    simp only [Finset.sum_empty,sub_zero]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold L; linarith) (m_nn _)) hy
  unfold groundEnergy
  refine csInf_le ⟨-((L + 3*C/(2*r^2))*N + ∑ _i : Spin, ∑ _l ∈ (∅ : Finset Unit), (0:ℝ)), ?_⟩ ⟨K,hk,rfl⟩
  rintro _ ⟨K',hk',rfl⟩
  exact hb.state hk'

local instance volX : (volume : Measure X).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

lemma pair_loc : LocallyIntegrable (fun p : X => 1 / dist p.1 p.2) volume := by
  have h : LocallyIntegrable (fun p : X => W 0 p.2) volume := by
    rw [locallyIntegrable_iff]
    intro K hk
    have h1 := hk.image (continuous_fst (X := E3) (Y := E3))
    have h2 := hk.image (continuous_snd (X := E3) (Y := E3))
    have h3 : IntegrableOn (fun p : X => W 0 p.2) ((Prod.fst '' K) ×ˢ (Prod.snd '' K)) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have : IsFiniteMeasure ((volume : Measure E3).restrict (Prod.fst '' K)) :=
        isFiniteMeasure_restrict.mpr h1.measure_lt_top.ne
      exact ((locW 0).integrableOn_isCompact h2).comp_snd _
    exact h3.mono_set fun p hp => ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  rw [locallyIntegrable_iff]
  intro K hk
  have mp := measurePreserving_prod_sub (volume : Measure E3) (volume : Measure E3)
  have hi := (mp.integrableOn_image (MeasurableEquiv.shearSubRight E3).measurableEmbedding).mp
    (h.integrableOn_isCompact (hk.image (continuous_fst.prodMk (continuous_snd.sub continuous_fst))))
  simpa [Function.comp_def,W,dist_eq_norm_sub',Measure.volume_eq_prod] using hi

lemma exch_int {k : CX} (hc : Continuous k) (hs : HasCompactSupport k) :
    Integrable (fun p => ‖k p‖^2 / dist p.1 p.2) := by
  have h : HasCompactSupport (fun p => ‖k p‖^2) := by
    simp only [sq]
    exact hs.norm.mul_right
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    pair_loc.integrable_smul_right_of_hasCompactSupport (hc.norm.pow 2) h

-- 试探核的直接项可积。若交换常数为零，则核在对角线外几乎处处为零，与正迹矛盾。
lemma hart_zero {K : Kernel} {N : ℝ} (hn : 0 < N) (hk : IsState K N)
    (hc : ∀ i j, Continuous (kc K i j) ∧ HasCompactSupport (kc K i j))
    (hd : Continuous (density K)) (hs : HasCompactSupport (density K)) : hart K = 0 := by
  let b := fun i j => ∫ p, ‖kc K i j p‖ ^ 2 / dist p.1 p.2
  have hb (i j) : 0 ≤ b i j := integral_nonneg fun _ => div_nonneg (sq_nonneg _) dist_nonneg
  have hpos : 0 < ∑ i, ∑ j, b i j := by
    by_contra! hz
    have hz' (i j) : b i j = 0 := by
      have h1 := Finset.single_le_sum (f := fun l => ∑ r, b l r) (fun l _ => Finset.sum_nonneg
        (fun r _ => hb l r)) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := b i) (fun r _ => hb i r) (Finset.mem_univ j)
      exact le_antisymm (h2.trans (h1.trans hz)) (hb i j)
    have he (i j) : cm (kc K i j) = 0 := by
      have hi := exch_int (hc i j).1 (hc i j).2
      have hh := (integral_eq_zero_iff_of_nonneg (fun _ => div_nonneg (sq_nonneg _) dist_nonneg) hi).mp
        (hz' i j)
      have ht := (memLp_two_iff_integrable_sq_norm (hk.1 i j).1).mp (hk.1 i j)
      refine (integral_prod _ ht).trans (integral_eq_zero_of_ae ?_)
      filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
      apply integral_eq_zero_of_ae
      filter_upwards [hx, Measure.ae_ne (volume : Measure E3) x] with y hy hy'
      exact (div_eq_zero_iff.mp hy).resolve_right (dist_ne_zero.mpr hy'.symm)
    have hh : (∑ i, ∑ j, cm (kc K i j)) = N := hk.2.2.2.1
    simp [he] at hh
    exact hn.ne hh
  have hi : Integrable (fun p : X => density K p.1 * density K p.2 / dist p.1 p.2) := by
    simpa only [smul_eq_mul, div_eq_mul_inv,one_mul,Pi.mul_apply,Function.comp_apply,mul_comm] using
      pair_loc.integrable_smul_right_of_hasCompactSupport
        ((hd.comp continuous_fst).mul (hd.comp continuous_snd)) (tensor_cs hs hs)
  unfold hart
  rw [integral_undef, mul_zero]
  intro hh
  have hsub := hi.sub hh
  have hh' : Integrable (fun _ : X => (1/2:ℝ) * ∑ i, ∑ j, b i j) := by
    simpa [Pi.sub_def,b] using hsub
  exact (mul_pos (by norm_num : (0:ℝ) < 1/2) hpos).ne' (intc volume _ hh')

open scoped ComplexConjugate Classical
abbrev CF := E3 → ℂ
def mix (s : Finset J) (u : J → F) (c : J → ℂ) : CF := fun x => ∑ j ∈ s, (u j x : ℂ) * c j
def corr (f : F) (g : CF) := ∫ x, (f x : ℂ) * g x
def cmass (f : CF) := ∫ x, ‖f x‖ ^ 2
def pair (f g : CF) := ∫ x, conj (f x) * g x
structure ON (s : Finset J) (u : J → F) : Prop where
  test : ∀ j ∈ s, Test (u j)
  orth : ∀ i ∈ s, ∀ j ∈ s, dot (u i) (u j) = if i = j then 1 else 0

lemma c2 {f : CF} (hf : MemLp f 2) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm hf.1).mp hf
lemma conjlp {f : CF} (hf : MemLp f 2) : MemLp (fun x => conj (f x)) 2 :=
  hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.1) (Eventually.of_forall fun _ => by simp)
lemma pair_self (f : CF) : pair f f = (cmass f : ℂ) := by
  unfold pair cmass
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [Complex.sq_norm, Complex.normSq_eq_conj_mul_self])
variable {us : J → F}
lemma ON.mix_lp (h : ON s us) (c : J → ℂ) : MemLp (mix s us c) 2 :=
  memLp_finsetSum _ fun j hj => (clp (h.test j hj).lp).mul_const _
lemma ON.pair_mix (h : ON s us) {f : CF} (hf : MemLp f 2) (c : J → ℂ) :
    pair f (mix s us c) = ∑ j ∈ s, conj (corr (us j) f) * c j := by
  unfold pair mix
  simp_rw [Finset.mul_sum, ← mul_assoc]
  have hi (j) (hj : j ∈ s) : Integrable (fun x => conj (f x) * (us j x : ℂ) * c j) :=
    ((conjlp hf).integrable_mul (clp (h.test j hj).lp)).mul_const _
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_mul_const, corr, ← integral_conj]
  simp [mul_comm]

lemma ON.corr_mix (h : ON s us) (c : J → ℂ) (i : J) (hi : i ∈ s) :
    corr (us i) (mix s us c) = c i := by
  let f : CF := fun x => us i x
  have he : corr (us i) (mix s us c) = pair f (mix s us c) := by simp [f,corr,pair]
  have hf : MemLp f 2 := clp (h.test i hi).lp
  rw [he, h.pair_mix hf]
  have hh (j) (hj : j ∈ s) : corr (us j) f = if j = i then 1 else 0 := by
    have ht := congrArg Complex.ofReal (h.orth j hj i hi)
    unfold corr f
    simpa [dot, ← integral_complex_ofReal, apply_ite] using ht
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [hh i hi]
  · intro j hj hn; simp [hh j hj,hn]
lemma ON.mix_mass (h : ON s us) (c : J → ℂ) :
    cmass (mix s us c) = ∑ j ∈ s, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← pair_self, h.pair_mix (h.mix_lp c), Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j hj => by simp [h.corr_mix c j hj, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
lemma ON.contraction (h : ON s us) {f : CF} (hf : MemLp f 2) :
    let g := mix s us (fun j => corr (us j) f)
    0 ≤ (pair f g).re ∧ cmass g ≤ cmass f := by
  let c := fun j => corr (us j) f
  let g := mix s us c
  have hg := h.mix_lp c
  have he : pair f g = (cmass g : ℂ) := by
    rw [← pair_self]
    unfold g
    rw [h.pair_mix hf,h.pair_mix hg]
    exact Finset.sum_congr rfl fun j hj => by rw [h.corr_mix c j hj]
  have hi : Integrable (fun x => conj (f x) * g x) := (conjlp hf).integrable_mul hg
  change 0 ≤ (pair f g).re ∧ cmass g ≤ cmass f
  rw [he,Complex.ofReal_re]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have ha : Integrable (fun x => (conj (f x) * g x).re) := hi.re
  have hh : (∫ x, 2 * (conj (f x) * g x).re) ≤ ∫ x, ‖f x‖^2 + ‖g x‖^2 := by
    refine integral_mono (ha.const_mul _) ((c2 hf).add (c2 hg)) (fun x => ?_)
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg ((f x).re - (g x).re), sq_nonneg ((f x).im - (g x).im)]
  rw [integral_const_mul, integral_add (c2 hf) (c2 hg)] at hh
  have ha' : (∫ x, (conj (f x) * g x).re) = cmass g :=
    (Complex.reCLM.integral_comp_comm hi).trans (congrArg Complex.re he)
  rw [ha'] at hh
  change 2 * cmass g ≤ cmass f + cmass g at hh
  linarith

lemma cs_sum {Y : Type} [TopologicalSpace Y] {u : J → Y → ℝ}
    (h : ∀ i ∈ s, HasCompactSupport (u i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def blk (s : Finset J) (u v : J → F) : H := fun p => ∑ j ∈ s, u j p.1 * v j p.2
def db (s : Finset J) (u : J → F) (a : I) := blk s (fun i => d a (u i)) u
def dens (s : Finset J) (u : J → F) : F := fun x => ∑ j ∈ s, u j x * u j x

lemma ON.cs (h : ON s us) : HasCompactSupport (blk s us us) :=
  cs_sum (s := s) (u := fun j (p : X) => us j p.1 * us j p.2) fun j hj =>
    tensor_cs (h.test j hj).cs (h.test j hj).cs
lemma ON.cd (h : ON s us) : ContDiff ℝ 1 (blk s us us) :=
  ContDiff.sum fun j hj => ((h.test j hj).cd.comp contDiff_fst).mul ((h.test j hj).cd.comp contDiff_snd)
lemma ON.der (h : ON s us) (a : I) (p : X) :
    fderiv ℝ (blk s us us) p (dirX a) = db s us a p := by
  have he (i) (hi : i ∈ s) : DifferentiableAt ℝ (fun p : X => us i p.1 * us i p.2) p :=
    (((h.test i hi).df.comp differentiable_fst).mul ((h.test i hi).df.comp differentiable_snd)) p
  unfold blk
  rw [fderiv_fun_sum he]
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun j hj => tensor_d (h.test j hj) (h.test j hj) a p

lemma ON.bweak (h : ON s us) : Weak2 (blk s us us) (db s us) := by
  have hi := h.cd.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) h.cs
  have hd (a : I) : MemLp (db s us a) 2 := by
    simp_rw [show db s us a = fun p => fderiv ℝ (blk s us us) p (dirX a) from funext (fun p => (h.der a p).symm)]
    exact ((h.cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (h.cs.fderiv_apply ℝ (dirX a))
  refine ⟨hi, hd, fun φ hc hs a => ?_⟩
  have hiφ : MemLp φ 2 := hc.continuous.memLp_of_hasCompactSupport hs
  have hdφ : MemLp (fun p => fderiv ℝ φ p (dirX a)) 2 :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ (dirX a))
  have hx : Integrable (fun p => fderiv ℝ (blk s us us) p (dirX a) * φ p) := by
    simp_rw [h.der]
    exact (hd a).integrable_mul hiφ
  simpa only [h.der] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := blk s us us) (g := φ) (v := dirX a) hx (hi.integrable_mul hdφ) (hi.integrable_mul hiφ)
    (fun p _ => h.cd.differentiable one_ne_zero p) (fun p _ => hc.differentiable one_ne_zero p)

lemma ON.bsq (h : ON s us) (v : J → F) (x : E3) :
    (∫ y, ‖(blk s v us (x,y) : ℂ)‖^2) = dens s v x := by
  have he : (fun y => (blk s v us (x,y) : ℂ)) = mix s us (fun j => v j x) := by
    ext y : 1
    simp [blk,mix,mul_comm]
  change cmass (fun y => _) = _
  rw [he,h.mix_mass]
  simp [dens,Real.norm_eq_abs,sq]
lemma ON.bapp (h : ON s us) {f : CF} (hf : MemLp f 2) (x : E3) :
    (∫ y, (blk s us us (x,y) : ℂ) * f y) = mix s us (fun j => corr (us j) f) x := by
  simp only [blk,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
  have hi (j) (hj : j ∈ s) : Integrable (fun y => (us j x : ℂ) * ((us j y : ℂ) * f y)) :=
    ((clp (h.test j hj).lp).integrable_mul hf).const_mul _
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul,mix,corr]
lemma ON.bmass (h : ON s us) (v : J → F) (hv : ∀ j ∈ s, MemLp (v j) 2)
    (hb : MemLp (blk s v us) 2) :
    cm (fun p => blk s v us p) = ∑ j ∈ s, m (v j) := by
  have hi := (memLp_two_iff_integrable_sq_norm (clp hb).1).mp (clp hb)
  refine (integral_prod _ hi).trans ?_
  simp_rw [h.bsq v]
  exact integral_finsetSum s (fun j hj => intmul (hv j hj) (hv j hj))

-- 每个自旋块都是实正交轨道张成的子空间上的正交投影。
def trial (S : Spin → Finset J) (u : J → F) : Kernel :=
  fun i j x y => if j = i then (blk (S i) u u (x,y) : ℂ) else 0
def trialG (S : Spin → Finset J) (u : J → F) : Grad :=
  fun i j a x y => if j = i then (db (S i) u a (x,y) : ℂ) else 0
variable {S : Spin → Finset J}

lemma trial_weak (h : ∀ i, ON (S i) us) : glp (trialG S us) ∧
    IsWeakGradX (trial S us) (trialG S us) := by
  constructor
  · intro i j a
    unfold gc
    by_cases he : j = i
    · simpa only [trialG,if_pos he] using clp ((h i).bweak.2.1 a)
    simp [trialG,he]
  intro φ hc hs i j a
  by_cases he : j = i
  · have hx := congrArg Complex.ofReal ((h i).bweak.2.2 φ hc hs a)
    simpa only [trial,trialG,if_pos he,Complex.ofReal_neg,← integral_complex_ofReal,Complex.ofReal_mul] using hx
  simp [trial,trialG,he]

lemma trial_state (h : ∀ i, ON (S i) us) : IsState (trial S us) (∑ i, ((S i).card : ℝ)) := by
  refine ⟨?_,?_,?_,?_,trialG S us,trial_weak h⟩
  · intro i j
    by_cases he : j = i
    · simpa only [trial,if_pos he] using clp (h i).bweak.1
    simp [trial,he]
  · intro i j
    filter_upwards with p
    by_cases he : j = i
    · subst j; simp [trial,blk,mul_comm]
    simp [trial,he,Ne.symm he]
  · intro f hf
    have he (i : Spin) : OMA.S_mueller_functional_diatomic_binding.apply (trial S us) f i =
        mix (S i) us (fun j => corr (us j) (f i)) := by
      ext x : 1
      unfold OMA.S_mueller_functional_diatomic_binding.apply
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simpa [trial] using (h i).bapp (hf i) x
      · intro j _ hj; simp [trial,hj]
    simp_rw [he]
    rw [Complex.re_sum]
    exact ⟨Finset.sum_nonneg fun i _ => ((h i).contraction (hf i)).1,
      Finset.sum_le_sum fun i _ => ((h i).contraction (hf i)).2⟩
  · unfold trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [trial, if_true]
      refine ((h i).bmass us (fun j hj => ((h i).test j hj).lp) (h i).bweak.1).trans ?_
      have hm : ∀ j ∈ S i, m (us j) = 1 := fun j hj => by
        simpa [m] using (h i).orth j hj j hj
      rw [Finset.sum_congr rfl hm]
      simp
    · intro j _ hj; simp [trial,hj]

lemma trial_t (h : ∀ i, ON (S i) us) :
    tk (trialG S us) = ∑ i, ∑ j ∈ S i, t (us j) := by
  unfold tk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have ha (a : I) : cm (gc (trialG S us) i i a) = ∑ j ∈ S i, m (d a (us j)) := by
      unfold gc
      simpa only [trialG,if_true,db] using (h i).bmass (fun j => d a (us j))
        (fun j hj => ((h i).test j hj).dlp a) ((h i).bweak.2.1 a)
    simp_rw [ha,t]
    rw [Finset.sum_comm,← Finset.sum_div]
    ring
  · intro j _ hj; simp [trialG,gc,cm,hj]

lemma trial_den (h : ∀ i, ON (S i) us) (x : E3) : density (trial S us) x =
    ∑ i, dens (S i) us x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simpa only [trial, if_true] using (h i).bsq us x
  · intro j _ hj; simp [trial,hj]

lemma trial_e (h : ∀ i, ON (S i) us) (hn : 0 < ∑ i, ((S i).card : ℝ))
    (hU : LocallyIntegrable U volume) :
    energy U (trial S us) ≤ ∑ i, ∑ j ∈ S i, q U (us j) := by
  have hw := trial_weak h
  have hz : hart (trial S us) = 0 := by
    refine hart_zero hn (trial_state h) ?_ ?_ ?_
    · intro i j
      unfold kc
      by_cases he : j = i
      · simp only [trial,if_pos he]
        exact ⟨Complex.continuous_ofReal.comp (h i).cd.continuous, (h i).cs.mono
          fun p => mt fun he => by simp [he]⟩
      simp only [trial,if_neg he]
      exact ⟨continuous_const, HasCompactSupport.zero⟩
    · rw [show density (trial S us) = fun x => ∑ i, dens (S i) us x from funext (trial_den h)]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj =>
        ((h i).test j hj).ct.mul ((h i).test j hj).ct
    · rw [show density (trial S us) = fun x => ∑ i, dens (S i) us x from funext (trial_den h)]
      exact cs_sum (u := fun i => dens (S i) us) fun i _ =>
        cs_sum (s := S i) (u := fun j x => us j x * us j x) fun j hj => ((h i).test j hj).cs.mul_right
  have ha : attr U (trial S us) = ∑ i, ∑ j ∈ S i, pot U (us j) := by
    have hi (i) (j) (hj : j ∈ S i) := tint hU ((h i).test j hj) ((h i).test j hj)
    unfold attr
    simp_rw [trial_den h, dens, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hi i))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (hi i)
  rw [energy_def,hz]
  simp only [add_zero]
  change kinetic _ - attr U (trial S us) ≤ _
  rw [ha]
  simp only [q,Finset.sum_sub_distrib]
  exact sub_le_sub ((kin_le hw.1 hw.2).trans_eq (trial_t h)) le_rfl

def mult (a : ℝ) (u : F) : F := fun x => a * u x
def plus (u v : F) (a : ℝ) : F := fun x => u x + a * v x
lemma Test.plusT (hu : Test u) (hv : Test v) (a : ℝ) : Test (plus u v a) :=
  ⟨hu.cd.add (hv.scale a).cd, hu.cs.add (hv.scale a).cs⟩
lemma d_mult (hu : Test u) (b : ℝ) (a : I) :
    d a (mult b u) = mult b (d a u) := by
  ext x
  unfold d mult
  rw [fderiv_fun_mul (differentiableAt_const _) (hu.df x)]
  simp
lemma d_plus (hu : Test u) (hv : Test v) (b : ℝ) (a : I) :
    d a (plus u v b) = plus (d a u) (d a v) b := by
  ext x
  unfold d plus
  change (fderiv ℝ (u + mult b v) x) (e a) = _
  have h : Test (mult b v) := hv.scale b
  rw [fderiv_add (hu.df x) (h.df x)]
  change d a u x + d a (mult b v) x = _
  rw [d_mult hv]; rfl
lemma m_mult (b : ℝ) (u : F) : m (mult b u) = b^2 * m u := by
  unfold m dot mult
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)
lemma dot_mult (b : ℝ) (u v : F) : dot (mult b u) v = b * dot u v := by
  simp [dot,mult,mul_assoc,integral_const_mul]
lemma dot_plus (hu : Test u) (hv : Test v) (hw : Test w) (a : ℝ) :
    dot (plus u v a) w = dot u w + a*dot v w := by
  unfold dot plus
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (intmul hu.lp hw.lp) ((intmul hv.lp hw.lp).const_mul a),integral_const_mul]
lemma q_mult (U : F) (hu : Test u) (a : ℝ) : q U (mult a u) = a^2 * q U u := by
  have hp : pot U (mult a u) = a^2 * pot U u := by
    unfold pot mult
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [q,t,hp,d_mult hu,m_mult,← Finset.mul_sum]
  ring

def bil (U u v : F) :=
  (∑ a, dot (d a u) (d a v))/2 - ∫ x, U x * (u x*v x)
lemma q_plus (hU : LocallyIntegrable U volume) (hu : Test u) (hv : Test v) (a : ℝ) :
    q U (plus u v a) = q U u + 2*a*bil U u v + a^2*q U v := by
  have hp : pot U (plus u v a) = pot U u + 2*a*(∫ x, U x * (u x*v x)) + a^2*pot U v := by
    have hi : Integrable (fun x => U x*(u x*u x) + 2*a*(U x*(u x*v x))) :=
      (tint hU hu hu).add ((tint hU hu hv).const_mul _)
    unfold pot plus
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (tint hU hu hu) ((tint hU hu hv).const_mul _),
      ← integral_add hi ((tint hU hv hv).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hd (i : I) : m (plus (d i u) (d i v) a) = m (d i u) + 2*a*dot (d i u) (d i v) +
      a^2*m (d i v) := m_shift (hu.dlp i) (hv.dlp i) _
  simp only [q,hp,t,d_plus hu hv,hd,Finset.sum_add_distrib,← Finset.mul_sum,bil]
  ring

lemma mass_pos (hu : Test u) {x : E3} (hx : u x ≠ 0) : 0 < m u :=
  integral_pos_of_integrable_nonneg_nonzero (hu.ct.mul hu.ct) (intmul hu.lp hu.lp)
    (fun _ => mul_self_nonneg _) (mul_ne_zero hx hx)
lemma mass_zero (hu : Test u) (h : m u = 0) : u = 0 := by
  ext x
  exact by_contra fun hx => (mass_pos hu hx).ne h.symm

lemma Local.plusL (hu : Local r u) (hv : Local r v) (a : ℝ) : Local r (plus u v a) :=
  ⟨hu.1.plusT hv.1 a, fun x hx => by simp [plus,hu.2 x hx,hv.2 x hx]⟩
lemma Local.multL (hu : Local r u) (a : ℝ) : Local r (mult a u) :=
  ⟨hu.1.scale a, fun x hx => by simp [mult,hu.2 x hx]⟩
lemma m_dil (hr : 0 < r) (u : F) : m (dil r u) = r^3*m u := by
  simpa [E3,m,dot,dil,smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => u x * u x) hr.le

lemma t_dil (hr : 0 < r) (hu : Test u) : t (dil r u) = r*t u := by
  have hh (a : I) : m (d a (dil r u)) = r*m (d a u) := by
    rw [show d a (dil r u) = mult r⁻¹ (dil r (d a u)) from funext (d_dil r hu a),m_mult,m_dil hr]
    field_simp
  simp only [t,hh,← Finset.mul_sum]; ring

lemma bump_pos : 0 < m bump := mass_pos bt (x := 0) <| by
  rw [bump.one_of_mem_closedBall (by simp [bump])]
  norm_num

lemma neg_annulus {z : ℝ} (hz : 0 < z) (l : ℝ) :
    ∃ (b : ℝ) (u : F), l < b ∧ Test u ∧ (∀ x, ‖x‖ ≤ l ∨ b ≤ ‖x‖ → u x = 0) ∧
      0 < m u ∧ q (V z 0) u < 0 := by
  obtain ⟨D,hD⟩ := exists_gt (max (max l 0) (6 * t bump / (z * m bump)))
  obtain ⟨hl,h0⟩ := max_lt_iff.mp (max_lt_iff.mp hD).1
  have ht := (div_lt_iff₀ (mul_pos hz bump_pos)).mp (max_lt_iff.mp hD).2
  let c := (4*D) • e 0
  let f := dil D bump
  have ho (x : E3) (hx : 2*D ≤ ‖x‖) : f x = 0 := bump.zero_of_le_dist (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h0),← div_eq_inv_mul]
    exact (le_div_iff₀ h0).2 hx)
  have hf : Test f := by
    refine ⟨bt.cd.comp (by fun_prop), HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) (2*D)) ?_⟩
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_ge (fun h => hx (ho x h))
  let u := tr c f
  have hu := hf.trn c
  have hc : ‖c‖ = 4*D := by simp [c,e,norm_smul,abs_of_pos h0]
  have hs (x : E3) (hx : ‖x‖ ≤ l ∨ 6*D ≤ ‖x‖) : u x = 0 := by
    apply ho
    rcases hx with hx|hx
    · linarith [norm_sub_norm_le c x, norm_sub_rev c x]
    · linarith [norm_sub_norm_le x c]
  have hm : m u = D^3*m bump := (m_tr c f).trans (m_dil h0 _)
  refine ⟨6*D,u,by linarith,hu,hs,by rw [hm]; exact mul_pos (by positivity) bump_pos,?_⟩
  have hp : z/(6*D)*m u ≤ pot (V z 0) u := by
    unfold m dot pot
    rw [← integral_const_mul]
    apply integral_mono_ae ((intmul hu.lp hu.lp).const_mul _) (tint (locV z 0) hu hu)
    filter_upwards [Measure.ae_ne (volume : Measure E3) 0] with x hx
    change z/(6*D)*(u x*u x) ≤ V z 0 x * (u x*u x)
    by_cases h : 6*D ≤ ‖x‖
    · simp [hs _ (.inr h)]
    apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
    rw [V,W,dist_zero_right,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left hz.le (norm_pos_iff.mpr hx) (le_of_not_ge h)
  rw [q,sub_neg]
  apply lt_of_lt_of_le _ hp
  rw [hm,show t u = D*t bump from (t_tr c hf).trans (t_dil h0 bt)]
  field_simp
  linarith

lemma separated {b : ℝ} (h : ∀ x, b ≤ ‖x‖ → u x = 0)
    (k : ∀ x, ‖x‖ ≤ b+1 → v x = 0) (U : F) : dot u v = 0 ∧ bil U u v = 0 := by
  have h0 (x : E3) : u x * v x = 0 := by
    rcases le_total b ‖x‖ with hx|hx
    · rw [h _ hx,zero_mul]
    rw [k _ (by linarith),mul_zero]
  have h1 (a : I) (x : E3) : d a u x * d a v x = 0 := by
    by_cases hx : b < ‖x‖
    · have he : u =ᶠ[𝓝 x] 0 :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono (fun y hy => h y (le_of_lt hy))
      simp [d,he.fderiv_eq]
    have he : v =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < b+1 by linarith))]
        with y hy using k y (le_of_lt hy)
    simp [d,he.fderiv_eq]
  simp [bil,dot,h0,h1]

def Many (z : ℝ) (n : ℕ) (l b δ : ℝ) := ∀ v : Fin n → F, (∀ i, Test (v i)) →
  ∃ u, Test u ∧ (∀ x, ‖x‖ ≤ l ∨ b ≤ ‖x‖ → u x = 0) ∧ 0 < m u ∧
    q (V z 0) u ≤ -δ*m u ∧ ∀ i, dot u (v i) = 0

-- 在两个不相交的环带中分别消去 n 个约束，再线性组合消去最后一个约束。
lemma many {z : ℝ} (hz : 0 < z) (n : ℕ) (l : ℝ) : ∃ b δ, l < b ∧ 0 < δ ∧ Many z n l b δ := by
  induction n generalizing l with
  | zero =>
    obtain ⟨b,u,hb,hu,hs,hm,hq⟩ := neg_annulus hz l
    refine ⟨b,-q (V z 0) u / m u,hb,div_pos (neg_pos.mpr hq) hm,fun _ _ =>
      ⟨u,hu,hs,hm,?_,fun i => Fin.elim0 i⟩⟩
    field_simp
    exact le_rfl
  | succ n ih =>
    obtain ⟨b,δ,hb,hd,h1⟩ := ih l
    obtain ⟨c,ε,hc,he,h2⟩ := ih (b+1)
    refine ⟨c,min δ ε,by linarith,lt_min hd he,fun f hf => ?_⟩
    obtain ⟨u,hu,hs,hm,hq,hv⟩ := h1 (fun i => f i.succ) (fun i => hf i.succ)
    obtain ⟨v,hw,ht,hp,hr,hy⟩ := h2 (fun i => f i.succ) (fun i => hf i.succ)
    have hus (x : E3) (hx : ‖x‖ ≤ l ∨ c ≤ ‖x‖) : u x = 0 := hs x (by rcases hx with hx|hx <;> [left;right] <;> linarith)
    have hvs (x : E3) (hx : ‖x‖ ≤ l ∨ c ≤ ‖x‖) : v x = 0 := ht x (by rcases hx with hx|hx <;> [left;right] <;> linarith)
    have hqu := hq.trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left δ ε)) hm.le)
    have hqv := hr.trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right δ ε)) hp.le)
    by_cases ha : dot v (f 0) = 0
    · exact ⟨v,hw,hvs,hp,hqv,Fin.cases ha hy⟩
    let a := -dot u (f 0) / dot v (f 0)
    obtain ⟨h0,h3⟩ := separated (fun x hx => hs x (.inr hx)) (fun x hx => ht x (.inl hx)) (V z 0)
    have hm' : m (plus u v a) = m u + a^2*m v := by
      unfold plus; simpa [h0] using m_shift hu.lp hw.lp a
    refine ⟨plus u v a, hu.plusT hw a, fun x hx => by simp [plus,hus x hx,hvs x hx],
      by rw [hm']; positivity, ?_, ?_⟩
    · rw [hm',q_plus (locV z 0) hu hw,h3]
      linarith [mul_le_mul_of_nonneg_left hqv (sq_nonneg a)]
    intro i
    rw [dot_plus hu hw (hf i)]
    cases i using Fin.cases with
    | zero => simp [a,ha]
    | succ j => simp [hv j,hy j]

abbrev Port := Spin × Spin
abbrev Charges := Spin → ℝ
abbrev Space := Port → F → Prop
def va (z : Charges) (p : Port) := V (z p.1) 0

structure Sub (r : ℝ) (D : Space) : Prop where
  loc : ∀ p f, D p f → Local r f
  add : ∀ p f g, D p f → D p g → ∀ a, D p (plus f g a)
  mul : ∀ p f, D p f → ∀ a, D p (mult a f)

def ample (D : Space) (z : Charges) (n : ℕ) (δ : ℝ) :=
  ∀ v : Fin n → F, (∀ i, Test (v i)) →
    ∃ p u, D p u ∧ 0 < m u ∧ -q (va z p) u ≥ δ*m u ∧ ∀ i, dot u (v i) = 0

def rest (D : Space) (p : Port) (u : F) : Space :=
  fun j f => D j f ∧ (j = p → dot f u = 0)
variable {D : Space} {z : Charges} {δ ε B : ℝ} {n : ℕ}

lemma Sub.restS (hd : Sub r D) {p : Port} (hu : D p u) : Sub r (rest D p u) where
  loc j f h := hd.loc j f h.1
  add j f g h k a := by
    refine ⟨hd.add j f g h.1 k.1 a,fun hj => ?_⟩
    rw [dot_plus (hd.loc _ _ h.1).1 (hd.loc _ _ k.1).1 (hd.loc _ _ hu).1,
      h.2 hj,k.2 hj,mul_zero,add_zero]
  mul j f h a := ⟨hd.mul j f h.1 a,fun hj => by rw [dot_mult,h.2 hj,mul_zero]⟩

lemma ample.restA (ha : ample D z (n+1) δ) (p : Port) (hu : Test u) :
    ample (rest D p u) z n δ := by
  intro v hv
  obtain ⟨j,f,hf,hm,hq,hv'⟩ := ha (Fin.cons u v) (Fin.cases hu hv)
  exact ⟨j,f,⟨hf,fun _ => hv' 0⟩,hm,hq,fun i => by simpa using hv' i.succ⟩

def upper (D : Space) (z : Charges) (B : ℝ) := ∀ p f, D p f → -q (va z p) f ≤ B*m f
lemma normalize (hd : Sub r D) {p : Port} (hu : D p u) (hm : 0 < m u) :
    ∃ v, D p v ∧ m v = 1 ∧ q U v = q U u / m u := by
  refine ⟨mult (Real.sqrt (m u))⁻¹ u, hd.mul _ _ hu _, ?_, ?_⟩
  · rw [m_mult,inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  · rw [q_mult U (hd.loc _ _ hu).1,inv_pow,Real.sq_sqrt hm.le,div_eq_inv_mul]
lemma choose_top (hd : Sub r D) (ha : ample D z n δ) (hb : upper D z B) :
    ∃ b, δ ≤ b ∧ b ≤ B ∧ upper D z b ∧
      ∀ η : ℝ, 0 < η → ∃ p u, D p u ∧ m u = 1 ∧ b-η ≤ -q (va z p) u := by
  let S : Set ℝ := {x | ∃ p u, D p u ∧ m u = 1 ∧ x = -q (va z p) u}
  have hB : B ∈ upperBounds S := by
    rintro _ ⟨p,f,hf,hm,rfl⟩
    simpa [hm] using hb p f hf
  have h0 : Test 0 := ⟨contDiff_const,HasCompactSupport.zero⟩
  obtain ⟨j,f,hf,hm,hq,-⟩ := ha (fun _ => 0) (fun _ => h0)
  obtain ⟨g,hg,hg1,hgq⟩ := normalize (U := va z j) hd hf hm
  have hs : -q (va z j) g ∈ S := ⟨j,g,hg,hg1,rfl⟩
  have hne : S.Nonempty := ⟨_,hs⟩
  have hbd : BddAbove S := ⟨B,hB⟩
  refine ⟨sSup S, ?_, csSup_le hne hB, ?_, ?_⟩
  · apply le_trans _ (le_csSup hbd hs)
    rw [hgq,← neg_div,le_div_iff₀ hm]
    exact hq
  · intro p v hv
    rcases (m_nn v).eq_or_lt with h|h
    · have hz := mass_zero (hd.loc _ _ hv).1 h.symm
      rw [← h,hz]
      simp [q,t,m,d,dot,pot]
    obtain ⟨w,hw,hw1,hwq⟩ := normalize (U := va z p) hd hv h
    have hx := le_csSup hbd (show -q (va z p) w ∈ S from ⟨p,w,hw,hw1,rfl⟩)
    rwa [hwq,← neg_div,div_le_iff₀ h] at hx
  intro η hη
  obtain ⟨_,⟨p,v,hv,hv1,rfl⟩,h⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hη)
  exact ⟨p,v,hv,hv1,h.le⟩

-- 用 f+(T-1)cu 的变分上界控制 f 与近似极值方向 u 的交叉项，其中 c 是投影系数。
lemma project_alg {m c b T ε e e₁ e₂ h : ℝ}
    (hm : 0 ≤ m) (hc : c^2 ≤ m) (he : 0 < ε) (ht : 1 < T)
    (hb : 2*b ≤ ε*T) (hh : 0 ≤ h)
    (h1 : e₁ ≤ h)
    (h2 : e₂ ≤ b*(m+(T^2-1)*c^2))
    (h3 : T*e ≤ e₂+(T-1)*e₁-T*(T-1)*c^2*(b-ε/(2*T))) :
    e ≤ h + b*c^2 + ε*m := by
  have ht' : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ ht'
  apply h3.trans
  apply (sub_le_sub (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ T-1))) le_rfl).trans
  have hk := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)
  have hl := mul_nonneg (show 0 ≤ ε*T by positivity) (sub_nonneg.mpr hc)
  have hn := mul_nonneg he.le (sq_nonneg c)
  have h4 : T*(T-1)*c^2*(ε/(2*T)) = (T-1)*c^2*ε/2 := by field_simp
  rw [mul_sub (T*(T-1)*c^2),h4]
  linarith [mul_nonneg (show 0 ≤ ε*T by positivity) hm]

lemma project {p : Port} {f : F} {T H : ℝ} (hd : Sub r D) (hu : D p u) (hu1 : m u = 1)
    (hf : D p f) (hb : upper D z B) (he : 0 < ε) (ht : 1 < T) (hT : 2*B ≤ ε*T)
    (ha : B - ε/(2*T) ≤ -q (va z p) u) (hH : 0 ≤ H)
    (hh : -q (va z p) (plus f u (-dot f u)) ≤ H) :
    -q (va z p) f ≤ H + B*(dot f u)^2 + ε*m f := by
  have hu' := (hd.loc _ _ hu).1
  have hf' := (hd.loc _ _ hf).1
  have hc := dot_le hf'.lp hu'.lp
  rw [hu1,mul_one] at hc
  let c := dot f u
  have h2 := hb p _ (hd.add p f u hf hu ((T-1)*c))
  have hm2 : m (plus f u ((T-1)*c)) = m f + (T^2-1)*c^2 := by
    unfold plus c
    rw [m_shift hf'.lp hu'.lp,hu1]
    ring
  rw [hm2] at h2
  apply project_alg (m_nn f) hc he ht hT hH hh h2
  have hi : LocallyIntegrable (va z p) volume := locV _ _
  rw [q_plus hi hf' hu',q_plus hi hf' hu']
  have hx := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ T*(T-1)*(dot f u)^2 from mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
  unfold c
  linarith only [hx]

structure Orb where
  p : Port
  f : F
  a : ℝ

def coef (L : ℝ) (p : Port) (i : Orb) : ℝ := if p = i.p then i.a-L else 0
def remnant (s : Finset Orb) (L : ℝ) (p : Port) (f : F) :=
  ∑ i ∈ s, coef L p i * dot f i.f ^ 2

-- L 是剩余子空间的共同阈值。每个选中方向只需计入超出 L 的部分。
structure Pack (D : Space) (z : Charges) (s : Finset Orb) (n : ℕ) (L B ε : ℝ) : Prop where
  count : s.card = n
  mem : ∀ i ∈ s, D i.p i.f
  unit : ∀ i ∈ s, m i.f = 1
  level : ∀ i ∈ s, L ≤ i.a ∧ i.a ≤ B
  close : ∀ i ∈ s, i.a-ε ≤ -q (va z i.p) i.f
  orth : ∀ i ∈ s, ∀ j ∈ s, i.p = j.p → i ≠ j → dot i.f j.f = 0
  bound : ∀ p f, D p f →
    -q (va z p) f ≤ (L + (n:ℝ)*ε)*m f + remnant s L p f

variable {R : Finset Orb}
lemma Pack.cpos (h : Pack D z R n L B ε) (p : Port) (i) (hi : i ∈ R) : 0 ≤ coef L p i := by
  unfold coef
  split
  · exact sub_nonneg.mpr (h.level _ hi).1
  exact le_rfl

lemma Pack.step {p : Port} {b T : ℝ}
    (hd : Sub r D) (hu : D p u) (hm : m u = 1)
    (h : Pack (rest D p u) z R n L b ε) (hb : upper D z b)
    (he : 0 < ε) (ht : 1 < T) (hT : 2*b ≤ ε*T)
    (ha : b-ε/(2*T) ≤ -q (va z p) u) (hl : 0 ≤ L)
    (hlb : L ≤ b) (hbB : b ≤ B) :
    Pack D z (insert ⟨p,u,b⟩ R) (n+1) L B ε := by
  let i : Orb := ⟨p,u,b⟩
  have hne : i ∉ R := by
    intro hi
    exact zero_ne_one ((h.mem i hi).2 rfl |>.symm.trans hm)
  have hu' := (hd.loc _ _ hu).1
  have h0 (j : Orb) (hj : j ∈ R) (hp : p = j.p) : dot u j.f = 0 :=
    (dot_comm _ _).trans ((h.mem j hj).2 hp.symm)
  refine ⟨by rw [Finset.card_insert_of_notMem hne,h.count], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hu
    exact (h.mem j hj).1
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hm
    exact h.unit j hj
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨hlb,hbB⟩
    exact ⟨(h.level j hj).1,(h.level j hj).2.trans hbB⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_trans (sub_le_sub le_rfl (div_le_self he.le (by linarith : 1 ≤ 2*T))) ha
    exact h.close j hj
  · intro j hj k hk hp hn
    rcases Finset.mem_insert.mp hj with rfl|hj <;> rcases Finset.mem_insert.mp hk with rfl|hk
    · exact False.elim (hn rfl)
    · exact h0 k hk hp
    · exact (h.mem j hj).2 hp
    exact h.orth _ hj _ hk hp hn
  intro j f hf
  have hf' := (hd.loc _ _ hf).1
  unfold remnant
  rw [Finset.sum_insert hne]
  change _ ≤ _ + (coef L j i * dot f u ^ 2 + remnant R L j f)
  push_cast
  by_cases hj : j = p
  · subst j
    let g := plus f u (-dot f u)
    have hg : rest D p u p g := by
      refine ⟨hd.add _ _ _ hf hu _,fun _ => ?_⟩
      unfold g
      rw [dot_plus hf' hu' hu']
      change dot f u + -dot f u * m u = _
      rw [hm]; ring
    have hmg : m g = m f - dot f u ^ 2 := by
      unfold g plus
      rw [m_shift hf'.lp hu'.lp,hm]; ring
    have hrg : remnant R L p g = remnant R L p f := by
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hpk : p = k.p
      · unfold g
        rw [dot_plus hf' hu' (hd.loc _ _ (h.mem k hk).1).1, h0 k hk hpk]
        ring
      simp [coef,hpk]
    have hn : 0 ≤ remnant R L p g :=
      Finset.sum_nonneg fun k hk => mul_nonneg (h.cpos _ _ hk) (sq_nonneg _)
    have hh := project hd hu hm hf hb he ht hT ha
      (add_nonneg (mul_nonneg (by positivity) (m_nn g)) hn) (h.bound _ _ hg)
    rw [hmg,hrg] at hh
    rw [show coef L p i = b-L by simp [coef,i]]
    linarith [mul_nonneg (show 0 ≤ (n:ℝ)*ε by positivity) (sq_nonneg (dot f u))]
  rw [show coef L j i = 0 by simp [coef,i,hj]]
  have hh := h.bound j f ⟨hf,fun hj' => (hj hj').elim⟩
  linarith [mul_nonneg he.le (m_nn f)]

lemma pack (hd : Sub r D) (ha : ample D z n δ) (hb : upper D z B)
    (he : 0 < ε) (hδ : 0 < δ) : ∃ L R, δ ≤ L ∧ L ≤ B ∧ Pack D z R n L B ε := by
  induction n generalizing B D with
  | zero =>
    obtain ⟨b,hl,hu,h,-⟩ := choose_top hd ha hb
    refine ⟨b,∅,hl,hu,by simp,by simp,by simp,by simp,by simp,by simp,?_⟩
    intro p f hf
    simpa [remnant] using h p f hf
  | succ n ih =>
    obtain ⟨b,hl,hu,h,hx⟩ := choose_top hd ha hb
    obtain ⟨T,hT⟩ := exists_gt (max 1 (2*b/ε))
    obtain ⟨ht,ht'⟩ := max_lt_iff.mp hT
    have ht'' : 2*b ≤ ε*T := by rw [mul_comm ε]; exact ((div_lt_iff₀ he).mp ht').le
    obtain ⟨p,u,hp,hm,hq⟩ := hx (ε/(2*T)) (div_pos he (by linarith))
    obtain ⟨L,R,hl',hu',hr⟩ := ih (hd.restS hp) (ha.restA p (hd.loc _ _ hp).1)
      (show upper (rest D p u) z b from fun j f hf => h _ _ hf.1)
    exact ⟨L,_,hl',hu'.trans hu,hr.step hd hp hm h he ht ht'' hq (hδ.le.trans hl') hu' hu⟩

def box (r : ℝ) : Space := fun _ f => Local r f
lemma box_sub (r : ℝ) : Sub r (box r) where
  loc _ _ h := h
  add _ _ _ h k := Local.plusL h k
  mul _ _ h := Local.multL h
lemma box_upper (hz : ∀ i, 0 < z i) (r : ℝ) :
    upper (box r) z (6*(z 0 ^ 2 + z 1 ^ 2)) := by
  rintro ⟨j,k⟩ f ⟨hf,-⟩
  have ht := hardy (hz j).le 0 hf
  have hh : z j * pot (W 0) f ≤ 2*z j*pot (W 0) f := by
    have he : 0 ≤ pot (W 0) f := integral_nonneg (fun x =>
      mul_nonneg (by unfold W; positivity) (mul_self_nonneg _))
    nlinarith [mul_nonneg (hz j).le he]
  have hj : z j ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := by fin_cases j <;> simp <;> positivity
  simp only [va,q,pot_V]
  linarith [t_nn f, mul_le_mul_of_nonneg_right hj (m_nn f)]

lemma box_ample (n : ℕ) (hz : ∀ i, 0 < z i) : ∃ b δ, 0 < δ ∧
    ∀ r, b ≤ r → ample (box r) z n δ := by
  obtain ⟨b,δ,hb,hd,hx⟩ := many (hz 0) n 0
  refine ⟨b,δ,hd,fun r hr v hv => ?_⟩
  obtain ⟨u,hu,hs,hm,hq,ho⟩ := hx v hv
  exact ⟨(0,0),u,⟨hu,fun x hx => hs x (.inr (by linarith))⟩,hm,by
    change δ * m u ≤ -q (V (z 0) 0) u
    linarith, ho⟩

def cutP (w : F) (i : Orb) : F := fun x => w x * i.f x
lemma Pack.atomic (h : Pack (box r) z R n L B ε) (he : 0 < ε)
    (hz : ∀ i, 0 < z i) (hr : 0 < r) (hc : Cut r C w) (hC : 0 < C)
    (hl : 0 < L) (ht : ∀ i, z i ≤ L*r) (i : Spin) :
    Bound (V (z i) 0) (L + n*ε + 3*C/(2*r^2)) R (fun j => coef L (i,j)) (cutP w) := by
  have hv (j) (hj : j ∈ R) : Test (cutP w j) ∧ m (cutP w j) ≤ 1 :=
    ⟨hc.mul (h.mem j hj).1,(hc.mass (h.mem j hj).1).trans_eq (h.unit _ hj)⟩
  have hu := V_nn (hz i).le (0 : E3)
  have hout (x : E3) (hx : r < ‖x‖) : V (z i) 0 x ≤ L + n*ε := by
    rw [V,W,dist_zero_right,← mul_div_assoc,mul_one]
    have hx' := hr.trans hx
    exact (div_le_iff₀ hx').mpr (by nlinarith [ht i, mul_nonneg (show 0 ≤ (n:ℝ)*ε by positivity) hx'.le])
  refine ⟨by positivity,hu,locV _ _,hv,fun j => h.cpos (i,j),fun j f hf => ?_⟩
  let g := fun x => w x * f x
  have hg : Local r g := ⟨hc.test hf.cd, fun x hx => by simp [g,hc.outside x hx]⟩
  have hh := h.bound (i,j) g hg
  apply hc.localize (locV _ _) hu hout hf
  have hq : remnant R L (i,j) g = ∑ k ∈ R, coef L (i,j) k * dot f (cutP w k)^2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hd : dot g k.f = dot f (cutP w k) :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only [g,cutP];ring)
    rw [hd]
  rw [hq] at hh
  change -q (V (z i) 0) g ≤ _ at hh
  change q (V (z i) 0) g ≥ -_ * m g - _
  linarith

def zz (x y : ℝ) : Charges := ![x,y]
lemma sum_coeff (L : ℝ) (R : Finset Orb) :
    (∑ j : Spin, ∑ k ∈ R, coef L (0,j) k) + (∑ j : Spin, ∑ k ∈ R, coef L (1,j) k) =
      ∑ k ∈ R, (k.a - L) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := R), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨⟨i,j⟩,f,a⟩ _
  fin_cases i <;> fin_cases j <;> simp [coef]
-- 两个原子的电子数之和固定，因此阈值项与所选方向数精确配平。
lemma Pack.split {x y : ℝ} (h : Pack (box r) (zz x y) R n L B ε) (he : 0 < ε)
    (hz : ∀ i, 0 < zz x y i) (hr : 0 < r) (hc : Cut r C w) (hC : 0 < C)
    (hl : 0 < L) (ht : ∀ i, zz x y i ≤ L*r) :
    -(∑ k ∈ R, k.a) - (n:ℝ)*(n*ε + 3*C/(2*r^2)) ≤ splitEnergy x y n := by
  have hh := h.atomic he hz hr hc hC hl ht
  unfold splitEnergy
  refine le_csInf ⟨_,0,⟨le_rfl,by positivity⟩,rfl⟩ ?_
  rintro _ ⟨a,⟨ha,ha'⟩,rfl⟩
  rw [atom_V,atom_V]
  apply le_trans _ (add_le_add ((hh 0).ground ha) ((hh 1).ground (sub_nonneg.mpr ha')))
  have hs := sum_coeff L R
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,h.count] at hs
  linarith

def centre (d : ℝ) (i : Spin) : E3 := if i = 0 then 0 else d • e 0
lemma centres {d : ℝ} (hd : 0 < d) {i j : Spin} (h : i ≠ j) :
    dist (centre d i) (centre d j) = d := by
  fin_cases i <;> fin_cases j <;> simp_all [centre,e,norm_smul,abs_of_pos hd]
def place (d : ℝ) (i : Orb) := tr (centre d i.p.1) i.f
def spins (R : Finset Orb) (σ : Spin) := R.filter fun i => i.p.2 = σ

lemma off {x c : E3} {u : F} (hu : Local r u) (hn : tr c u x ≠ 0) : dist x c < 2*r :=
  lt_of_not_ge fun hx => hn (hu.2 (x-c) (by rwa [← dist_eq_norm_sub]))
lemma Pack.on (h : Pack (box r) z R n L B ε) {d : ℝ} (hd : 0 < d) (hr : 4*r < d) (σ : Spin) :
    ON (spins R σ) (place d) := by
  constructor
  · intro i hi
    exact (h.mem i (Finset.mem_filter.mp hi).1).1.trn _
  intro i hi j hj
  obtain ⟨hi,hσ⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hτ⟩ := Finset.mem_filter.mp hj
  by_cases hp : i.p.1 = j.p.1
  · unfold place
    rw [hp,dot_tr]
    split
    · subst j; exact h.unit i hi
    exact h.orth i hi j hj (Prod.ext hp (hσ.trans hτ.symm)) (by assumption)
  rw [if_neg (show i ≠ j from fun h => hp (h ▸ rfl))]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  change place d i x * place d j x = 0
  by_contra hh
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hh
  have ha := off (h.mem i hi) hx
  have hb := off (h.mem j hj) hy
  have ht := dist_triangle (centre d i.p.1) x (centre d j.p.1)
  rw [centres hd hp, dist_comm _ x] at ht
  linarith

lemma cross {u : F} (hu : Local r u) (hm : m u = 1)
    {x y : ℝ} (hy : 0 < y) {c b : E3} {d : ℝ}
    (hd : dist c b = d) :
    q (V x c + V y b) (tr c u) ≤ q (V x 0) u - y/(d+2*r) := by
  let g := tr c u
  have hg : Test g := hu.1.trn c
  have hat : pot (V x c + V y b) g = pot (V x c) g + pot (V y b) g := by
    simp only [pot, Pi.add_apply, add_mul]
    exact integral_add (tint (locV x c) hg hg) (tint (locV y b) hg hg)
  have ht : t g = t u := t_tr _ hu.1
  have ha : pot (V x c) g = pot (V x 0) u := by rw [pot_V,pot_V,pot_tr]
  have hb : y/(d+2*r) * m g ≤ pot (V y b) g := by
    unfold m dot pot
    rw [← integral_const_mul]
    apply integral_mono_ae ((intmul hg.lp hg.lp).const_mul _) (tint (locV y b) hg hg)
    filter_upwards [Measure.ae_ne (volume : Measure E3) b] with p hp
    by_cases hn : g p = 0
    · simp [hn]
    apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
    rw [V,W,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_left hy.le (dist_pos.mpr hp)
    have he : dist p c < 2*r := off hu hn
    linarith [dist_triangle p c b]
  rw [show m g = 1 from (m_tr c u).trans hm,mul_one] at hb
  change t g - pot _ g ≤ t u - _ - _
  rw [ht,hat,ha]
  linarith

lemma spin_sum (R : Finset Orb) (f : Orb → ℝ) :
    (∑ σ, ∑ i ∈ spins R σ, f i) = ∑ i ∈ R, f i := by
  simp only [spins, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp
lemma spin_card (R : Finset Orb) :
    (∑ σ, ((spins R σ).card : ℝ)) = R.card := by
  simpa using spin_sum R (fun _ => 1)

lemma mol_loc (x y d : ℝ) : LocallyIntegrable (moleculePotential x y d) volume := by
  rw [mol_V]; exact (locV _ _).add (locV _ _)
lemma mol_trial {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hr : 0 < r)
    (i : Spin) (hu : Local r u) (hm : m u = 1) :
    q (moleculePotential x y d) (tr (centre d i) u) ≤
      q (V (zz x y i) 0) u - min x y/(d+2*r) := by
  rw [mol_V]
  have h : dist (0 : E3) (d • e 0) = d := by simp [e, norm_smul,abs_of_pos hd]
  have hp : 0 ≤ d+2*r := by positivity
  fin_cases i
  · exact le_trans (cross (x := x) hu hm hy h)
      (sub_le_sub le_rfl (div_le_div_of_nonneg_right (min_le_right _ _) hp))
  rw [add_comm (V x 0)]
  exact le_trans (cross (x := y) hu hm hx ((dist_comm _ _).trans h))
    (sub_le_sub le_rfl (div_le_div_of_nonneg_right (min_le_left _ _) hp))

lemma Pack.mol {x y d : ℝ} (h : Pack (box r) (zz x y) R n L B ε)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hd : 4*r < d) (hn : 0 < n) :
    groundEnergy (moleculePotential x y d) n ≤
      -(∑ k ∈ R, k.a) + (n:ℝ)*ε - (n:ℝ)*(min x y/(d+2*r)) := by
  have hd' : 0 < d := by linarith
  have hon := h.on hd' hd
  have ht := trial_state hon
  rw [spin_card,h.count] at ht
  have hn' : 0 < ∑ σ, ((spins R σ).card : ℝ) := by rw [spin_card,h.count]; exact_mod_cast hn
  refine (mol_upper hx.le hy.le ht).trans ((trial_e hon hn' (mol_loc x y d)).trans ?_)
  rw [spin_sum R (fun i => q (moleculePotential x y d) (place d i))]
  calc
    _ ≤ ∑ i ∈ R, (-i.a + ε - min x y/(d+2*r)) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (mol_trial hx hy hd' hr i.p.1 (h.mem i hi) (h.unit i hi)).trans ?_
      have he := h.close i hi
      unfold va at he
      linarith
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_const,Finset.sum_const,h.count,nsmul_eq_mul,nsmul_eq_mul]

lemma min_gain {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x*y+1 ≤ (x+y)*min x y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]; nlinarith
  rw [min_eq_right h]; nlinarith

-- 核间距 d 取为截断半径 r 的固定倍数。跨核吸引扣除核排斥后仍有正的 1/r 项。
lemma choose_radius {x y N C : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hn : N = x+y)
    (b : ℝ) (hδ : 0 < δ) :
    ∃ r d : ℝ, 0 < r ∧ b ≤ r ∧ (∀ i, zz x y i ≤ δ*r) ∧ 4*r < d ∧
    N*(1/r^2) - N*(min x y/(d+2*r)) + x*y/d <
      -(N*(N*(1/r^2) + 3*C/(2*r^2))) := by
  let D := 5 + 2*x*y
  let K := N + N*(N + 3*C/2)
  have hxy : 0 < x*y := mul_pos (by linarith) (by linarith)
  have hD : 4 < D := by unfold D; linarith
  have hd : 0 < D := by linarith
  obtain ⟨r,h⟩ := exists_gt (max (max b 0) (max (max x y/δ) (K*D*(D+2))))
  obtain ⟨hl,hh⟩ := max_lt_iff.mp h
  obtain ⟨hb,hr⟩ := max_lt_iff.mp hl
  obtain ⟨ha,hk⟩ := max_lt_iff.mp hh
  have he := (div_lt_iff₀ hδ).mp ha
  rw [mul_comm r δ] at he
  refine ⟨r,D*r,hr,hb.le,?_,mul_lt_mul_of_pos_right hD hr,?_⟩
  · intro i
    fin_cases i
    · exact (le_max_left _ y).trans he.le
    exact (le_max_right x _).trans he.le
  have hg : 1 ≤ N * min x y * D - x*y*(D+2) := by
    have hm := mul_le_mul_of_nonneg_right (min_gain hx hy) hd.le
    rw [← hn] at hm
    linarith [show D = 5 + 2*x*y from rfl]
  have hk' := hk.trans_le (show r ≤ (N * min x y * D - x*y*(D+2)) * r by
    exact le_mul_of_one_le_left hr.le hg)
  have hmain : K/r^2 < N * (min x y / (D*r+2*r)) - x*y/(D*r) := by
    rw [← add_mul]
    have hd2 : 0 < D+2 := by positivity
    field_simp
    linarith only [hk']
  have heq : K/r^2 = N*(1/r^2) + N*(N*(1/r^2) + 3*C/(2*r^2)) := by
    unfold K
    ring
  rw [heq] at hmain
  linarith only [hmain]

lemma binding (n : ℕ) (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hn : (n:ℝ) = x+y) :
    ∃ d : ℝ, 0 < d ∧ groundEnergy (moleculePotential x y d) n + x*y/d < splitEnergy x y n := by
  have hz : ∀ i, 0 < zz x y i := by
    intro i; fin_cases i
    · exact lt_of_lt_of_le zero_lt_one hx
    exact lt_of_lt_of_le zero_lt_one hy
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  obtain ⟨b,δ,hδ,ha⟩ := box_ample n hz
  obtain ⟨C,hC,hc⟩ := cuts
  obtain ⟨r,d,hr,hb,ht,hd,he⟩ := choose_radius (C := C) hx hy hn b hδ
  have he' : 0 < 1/r^2 := by positivity
  obtain ⟨w,hw⟩ := hc r hr
  obtain ⟨L,R,hl,-,h⟩ := pack (box_sub r) (ha r hb) (box_upper hz r) he' hδ
  have ht' : ∀ i, zz x y i ≤ L*r := fun i =>
    (ht i).trans (mul_le_mul_of_nonneg_right hl hr.le)
  have hs := h.split he' hz hr hw hC (hδ.trans_le hl) ht'
  have hm := h.mol (by linarith) (by linarith) hr hd hn'
  exact ⟨d,by linarith,by linarith⟩

end Diatomic

theorem OMA.solution : type_of% @OMA.S_mueller_functional_diatomic_binding.main := by
  intro x y hx hy
  have h := Diatomic.binding (x+y) x y (by exact_mod_cast hx) (by exact_mod_cast hy) (by simp)
  simpa only [Nat.cast_add] using h

