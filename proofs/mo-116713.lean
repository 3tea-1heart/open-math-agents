import OMAStatements.S_mo_116713
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Set Filter Circle
open MeasureTheory.Measure
open ENNReal (ofReal ofReal_pow ofReal_le_ofReal ofReal_add ofReal_one ofReal_mul ofReal_natCast ofReal_pos)
open scoped ContDiff Manifold MeasureTheory ENNReal Topology

namespace OMA.S_mo_116713

noncomputable section

universe u

/-- Angle coordinates near the identity, translated to each point of the circle. -/
abbrev angleChart :=
  isLocalHomeomorph_circleExp.localInverseAt (0 : ℝ)

def chartZ (z : Circle) : OpenPartialHomeomorph Circle ℝ :=
  (Homeomorph.mulLeft z⁻¹).toOpenPartialHomeomorph.trans angleChart

lemma chartZ_target (z : Circle) :
    (chartZ z).target = angleChart.target := by
  simp [chartZ]

lemma zero_mem_angle : 0 ∈ angleChart.target :=
  isLocalHomeomorph_circleExp.self_mem_localInverseAt_target

lemma chartZ_symm (z : Circle) (t : ℝ) :
    (chartZ z).symm t = z * exp t := by
  simp [chartZ, Homeomorph.mulLeft_symm, Homeomorph.coe_mulLeft]

lemma chartZ_center (z : Circle) : chartZ z z = 0 := by
  have h := isLocalHomeomorph_circleExp.localInverseAt_apply_self (x := (0 : ℝ))
  simpa [chartZ, OpenPartialHomeomorph.trans_apply] using h

lemma chartZ_mem (z : Circle) : z ∈ (chartZ z).source := by
  have h := (chartZ z).map_target (show 0 ∈ (chartZ z).target by
    rw [chartZ_target]; exact zero_mem_angle)
  simpa [chartZ_symm] using h

lemma chartZ_of_mul {z x : Circle} {t : ℝ}
    (ht : t ∈ angleChart.target) (h : z * exp t = x) : chartZ z x = t := by
  rw [← h, ← chartZ_symm]
  exact (chartZ z).right_inv ((chartZ_target z).symm ▸ ht)

private instance : ChartedSpace ℝ Circle where
  atlas := Set.range chartZ
  chartAt := chartZ
  mem_chart_source := chartZ_mem
  chart_mem_atlas z := ⟨z, rfl⟩

private instance : IsManifold 𝓘(ℝ, ℝ) ∞ Circle := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ t ht
  let c := chartZ b ((chartZ a).symm t)
  have ht' : t ∈ (chartZ a).target ∧
      (chartZ a).symm t ∈ (chartZ b).source := ht.1
  have hc : c ∈ angleChart.target :=
    chartZ_target b ▸ (chartZ b).map_source ht'.2
  have heq : b * exp c = a * exp t := by
    rw [← chartZ_symm, ← chartZ_symm]
    exact (chartZ b).left_inv ht'.2
  have hcont : Continuous (fun s : ℝ ↦ c + (s - t)) :=
    continuous_const.add (continuous_id.sub continuous_const)
  have he : (fun s ↦ chartZ b ((chartZ a).symm s)) =ᶠ[𝓝 t]
      (fun s ↦ c + (s - t)) := by
    have hn : angleChart.target ∈ 𝓝 (c + (t - t)) :=
      angleChart.open_target.mem_nhds (by simpa using hc)
    filter_upwards [(hcont.tendsto t).eventually hn] with s hs
    apply chartZ_of_mul hs
    rw [chartZ_symm, exp_add, ← mul_assoc, heq, sub_eq_add_neg,
      exp_add, exp_neg]
    simp [mul_assoc, mul_comm, mul_left_comm]
  have hd : ContDiff ℝ ∞ (fun s : ℝ ↦ c + (s - t)) :=
    contDiff_const.add (contDiff_id.sub contDiff_const)
  exact (hd.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

lemma circle_smooth_mul :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Circle ↦ p.1 * p.2) := by
  rintro ⟨x, y⟩
  rw [contMDiffAt_iff, extChartAt_prod]
  refine ⟨continuous_mul.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun q : ℝ × ℝ ↦ chartZ (x * y)
      ((chartZ x).symm q.1 * (chartZ y).symm q.2))
    _ (chartZ x x, chartZ y y)
  rw [chartZ_center, chartZ_center]
  have he : (fun q : ℝ × ℝ ↦ chartZ (x * y)
      ((chartZ x).symm q.1 * (chartZ y).symm q.2))
      =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (fun q ↦ q.1 + q.2) := by
    have hn : angleChart.target ∈ 𝓝 ((0 : ℝ) + 0) :=
      angleChart.open_target.mem_nhds (by simpa only [add_zero] using zero_mem_angle)
    filter_upwards [(continuous_add.tendsto ((0 : ℝ), (0 : ℝ))).eventually hn]
      with q hq
    apply chartZ_of_mul hq
    simp only [chartZ_symm, exp_add]
    ac_rfl
  exact (contDiff_fst.add contDiff_snd).contDiffAt.congr_of_eventuallyEq he |>.contDiffWithinAt

lemma circle_smooth_inv :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : Circle ↦ x⁻¹) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_inv.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun t : ℝ ↦ chartZ x⁻¹ ((chartZ x).symm t)⁻¹)
    _ (chartZ x x)
  rw [chartZ_center]
  have he : (fun t : ℝ ↦ chartZ x⁻¹ ((chartZ x).symm t)⁻¹)
      =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ -t) := by
    have hn : angleChart.target ∈ 𝓝 (-(0 : ℝ)) :=
      angleChart.open_target.mem_nhds (by simpa only [neg_zero] using zero_mem_angle)
    filter_upwards [(continuous_neg.tendsto (0 : ℝ)).eventually hn] with t ht
    apply chartZ_of_mul ht
    simp [chartZ_symm, mul_comm]
  exact contDiff_id.neg.contDiffAt.congr_of_eventuallyEq he |>.contDiffWithinAt

abbrev SignBit := ULift.{u} Bool

/-- The isometry group of the circle. The second coordinate records orientation reversal. -/
abbrev D := Circle × SignBit.{u}


def dihedralMul (x y : D.{u}) : D.{u} :=
  (x.1 * (if x.2.down then y.1⁻¹ else y.1), ⟨x.2.down.xor y.2.down⟩)

private instance : Group D.{u} where
  one := (1, ⟨false⟩)
  mul := dihedralMul
  inv x := ((if x.2.down then x.1 else x.1⁻¹), x.2)
  mul_assoc x y z := by
    change dihedralMul (dihedralMul x y) z = dihedralMul x (dihedralMul y z)
    rcases x with ⟨x, ⟨a⟩⟩
    rcases y with ⟨y, ⟨b⟩⟩
    rcases z with ⟨z, ⟨c⟩⟩
    cases a <;> cases b <;> cases c <;>
      simp [dihedralMul, mul_assoc, mul_comm, mul_left_comm]
  one_mul x := by
    rcases x with ⟨x, ⟨b⟩⟩
    change dihedralMul (1, ⟨false⟩) (x, ⟨b⟩) = (x, ⟨b⟩)
    cases b <;> simp [dihedralMul]
  mul_one x := by
    rcases x with ⟨x, ⟨b⟩⟩
    change dihedralMul (x, ⟨b⟩) (1, ⟨false⟩) = (x, ⟨b⟩)
    cases b <;> simp [dihedralMul]
  inv_mul_cancel x := by
    rcases x with ⟨x, ⟨b⟩⟩
    change dihedralMul ((if b then x else x⁻¹), ⟨b⟩) (x, ⟨b⟩) = (1, ⟨false⟩)
    cases b <;> simp [dihedralMul]

private instance : SecondCountableTopology SignBit.{u} :=
  (Homeomorph.ulift.{u, 0} (X := Bool)).secondCountableTopology

private instance : MeasurableSpace D.{u} := borel D.{u}
private instance : BorelSpace D.{u} := ⟨rfl⟩

abbrev ProbD := ProbabilityMeasure D.{u}

abbrev E₁ := ℝ
abbrev E₀ := ULift.{u} PUnit.{1}
abbrev I₁ := 𝓘(ℝ, E₁)
abbrev I₀ := 𝓘(ℝ, E₀.{u})
abbrev ID := I₁.prod I₀.{u}

private instance : ChartedSpace E₀.{u} SignBit.{u} := ChartedSpace.ofDiscreteTopology
private instance : IsManifold I₀.{u} ∞ SignBit.{u} := IsManifold.of_discreteTopology ∞

lemma smooth_flip :
    ContMDiff (I₀.prod I₁) I₁ ∞
      (fun p : SignBit.{u} × Circle ↦ if p.1.down then p.2⁻¹ else p.2) := by
  intro p
  have he : (fun q : SignBit.{u} × Circle ↦ q.1) =ᶠ[𝓝 p] fun _ ↦ p.1 :=
    (continuous_fst.tendsto p).eventually (isOpen_discrete ({p.1} : Set SignBit.{u}) |>.mem_nhds (by simp))
  have h : ContMDiff (I₀.prod I₁) I₁ ∞
      (fun q : SignBit.{u} × Circle ↦ if p.1.down then q.2⁻¹ else q.2) := by
    cases p.1.down <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact contMDiff_snd
    · exact circle_smooth_inv.comp contMDiff_snd
  exact h.contMDiffAt.congr_of_eventuallyEq (he.mono fun q hq ↦ by simp [hq])

lemma smooth_xor : ContMDiff (I₀.prod I₀) I₀ ∞ (fun p : SignBit.{u} × SignBit.{u} ↦ (⟨p.1.down.xor p.2.down⟩ : SignBit.{u})) :=
  contMDiff_of_discreteTopology

lemma dihedral_smooth_mul :
    ContMDiff (ID.{u}.prod ID.{u}) ID.{u} ∞
      (fun p : D.{u} × D.{u} ↦ p.1 * p.2) := by
  change ContMDiff (ID.prod ID) ID ∞
    (fun p : D.{u} × D.{u} ↦
      (p.1.1 * (if p.1.2.down then p.2.1⁻¹ else p.2.1),
        (⟨p.1.2.down.xor p.2.2.down⟩ : SignBit.{u})))
  exact (circle_smooth_mul.comp (contMDiff_fst.fst.prodMk
    (smooth_flip.comp (contMDiff_fst.snd.prodMk contMDiff_snd.fst)))).prodMk
    (smooth_xor.comp (contMDiff_fst.snd.prodMk contMDiff_snd.snd))

lemma dihedral_smooth_inv :
    ContMDiff ID.{u} ID.{u} ∞ (fun p : D.{u} ↦ p⁻¹) := by
  change ContMDiff ID ID ∞
    (fun p : D.{u} ↦ ((if p.2.down then p.1 else p.1⁻¹), p.2))
  have h := smooth_flip.comp (contMDiff_snd.prodMk
    (circle_smooth_inv.comp (contMDiff_fst : ContMDiff ID I₁ ∞ (fun p : D.{u} ↦ p.1))))
  simpa only [Function.comp_def, inv_inv] using h.prodMk contMDiff_snd

private instance : IsTopologicalGroup D.{u} where
  continuous_mul := dihedral_smooth_mul.continuous
  continuous_inv := dihedral_smooth_inv.continuous

def rotation (t : ℝ) : D := (exp t, ⟨false⟩)
def reflection : D := (1, ⟨true⟩)

lemma rotation_zero : rotation 0 = 1 := by
  simp [rotation]
  rfl

lemma rotation_add (s t : ℝ) : rotation.{u} (s + t) = rotation s * rotation t := by
  change (exp (s + t), (⟨false⟩ : SignBit.{u})) = (exp s * exp t, ⟨false⟩)
  rw [exp_add]

lemma rotation_pow (t : ℝ) (k : ℕ) : rotation t ^ k = rotation (k * t) := by
  induction k with
  | zero => simp [rotation_zero]
  | succ k ih => rw [pow_succ, ih, ← rotation_add, Nat.cast_succ, add_mul, one_mul]

def flips : Set D := {x | x.2.down = true}

lemma flips_closed : IsClosed flips :=
  isClosed_singleton.preimage (continuous_uliftDown.comp (continuous_snd : Continuous fun x : D ↦ x.2))

lemma flips_square {x : D.{u}} (hx : x ∈ flips) : x * x = 1 := by
  rcases x with ⟨z, ⟨b⟩⟩
  change b = true at hx
  subst b
  change (z * z⁻¹, (⟨false⟩ : SignBit.{u})) = (1, ⟨false⟩)
  simp

def band (r : ℝ) : Set D :=
  (fun x : D ↦ x.1) ⁻¹' (exp '' Icc (-r) r)

lemma band_closed (r : ℝ) : IsClosed (band r) :=
  (isCompact_Icc.image exp.continuous).isClosed.preimage
    (continuous_fst : Continuous fun x : D ↦ x.1)

lemma band_mul {r s : ℝ} {x y : D}
    (hx : x ∈ band r) (hy : y ∈ band s) : x * y ∈ band (r + s) := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨v, hv, hyv⟩ := hy
  rcases x with ⟨z, ⟨b⟩⟩
  rcases y with ⟨w, c⟩
  change exp u = z at hxu
  change exp v = w at hyv
  subst z
  subst w
  rcases hu with ⟨hul, huu⟩
  rcases hv with ⟨hvl, hvu⟩
  cases b
  · exact ⟨u + v, ⟨by simpa only [neg_add] using add_le_add hul hvl, add_le_add huu hvu⟩,
      exp_add u v⟩
  · refine ⟨u - v, ⟨?_, ?_⟩, ?_⟩
    · simpa only [neg_add, sub_eq_add_neg] using add_le_add hul (neg_le_neg hvu)
    · simpa only [neg_neg, sub_eq_add_neg] using add_le_add huu (neg_le_neg hvl)
    change exp (u - v) = exp u * (exp v)⁻¹
    rw [sub_eq_add_neg, exp_add, exp_neg]

lemma rotation_mem_band {t r : ℝ} (h : t ∈ Icc (-r) r) :
    rotation t ∈ band r := ⟨t, h, rfl⟩

lemma reflection_mem_band {r : ℝ} (h : 0 ≤ r) : reflection ∈ band r :=
  ⟨0, ⟨neg_nonpos.mpr h, h⟩, exp_zero⟩

lemma rotation_two_not_mem : rotation 2 ∉ band 1 := by
  rintro ⟨t, ⟨htl, htu⟩, h⟩
  change exp t = exp 2 at h
  have hπ := Real.two_le_pi
  have hcos : Real.cos t = Real.cos 2 := by
    simpa only [coe_exp, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun z : Circle ↦ (z : ℂ).re) h
  have ht : |t| ≤ 1 := abs_le.mpr ⟨htl, htu⟩
  have hlt := Real.strictAntiOn_cos
    (show |t| ∈ Icc (0 : ℝ) Real.pi from ⟨abs_nonneg _, ht.trans (one_le_two.trans hπ)⟩)
    (show (2 : ℝ) ∈ Icc 0 Real.pi from ⟨zero_le_two, hπ⟩)
    (ht.trans_lt one_lt_two)
  rw [Real.cos_abs] at hlt
  exact hlt.ne hcos.symm

local instance : Monoid (ProbD) where
  one := ⟨dirac 1, inferInstance⟩
  mul p q := ⟨(p : Measure D) ∗ₘ (q : Measure D), inferInstance⟩
  mul_assoc p q r := Subtype.ext (mconv_assoc (p : Measure D) q r)
  one_mul p := Subtype.ext (dirac_one_mconv (p : Measure D))
  mul_one p := Subtype.ext (mconv_dirac_one (p : Measure D))
  npow n p := convolutionPower p n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

lemma coe_mul (p q : ProbD) :
    ((p * q : ProbD) : Measure D) =
      (p : Measure D) ∗ₘ (q : Measure D) := rfl

lemma coe_one :
    ((1 : ProbD) : Measure D) = dirac 1 := rfl

lemma probMul_continuous :
    Continuous (fun p : ProbD × ProbD ↦ p.1 * p.2) := by
  let f : D × D → D := fun p ↦ p.1 * p.2
  exact (ProbabilityMeasure.continuous_map (f := f) continuous_mul).comp
    ProbabilityMeasure.continuous_prod

local instance : ContinuousMul (ProbD) := ⟨probMul_continuous⟩

lemma coe_mul_apply_band_compl (p q : ProbD) {r s : ℝ}
    (hp : (p : Measure D) (band r)ᶜ = 0)
    (hq : (q : Measure D) (band s)ᶜ = 0) :
    ((p * q : ProbD) : Measure D) (band (r + s))ᶜ = 0 := by
  rw [coe_mul, mconv, Measure.map_apply measurable_mul (band_closed _).measurableSet.compl]
  apply measure_prod_null_of_ae_null
    ((band_closed _).measurableSet.compl.preimage measurable_mul)
  filter_upwards [show band r ∈ ae (p : Measure D) from hp] with x hx
  apply measure_mono_null _ hq
  intro y hy hy'
  exact hy (band_mul hx hy')

lemma mul_mem_support {p q : ProbD} {x y : D}
    (hx : x ∈ (p : Measure D).support) (hy : y ∈ (q : Measure D).support) :
    x * y ∈ ((p * q : ProbD) : Measure D).support := by
  rw [support_eq_forall_isOpen]
  intro U hxy hU
  have hpre := hU.preimage (continuous_mul : Continuous (fun z : D × D ↦ z.1 * z.2))
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hpre.mem_nhds hxy)
  rw [coe_mul, mconv, Measure.map_apply measurable_mul hU.measurableSet]
  have hprod : 0 < ((p : Measure D).prod (q : Measure D)) (V ×ˢ W) := by
    rw [prod_prod]
    exact ENNReal.mul_pos_iff.2 ⟨(mem_support_iff_forall _).mp hx _ hV,
      (mem_support_iff_forall _).mp hy _ hW⟩
  exact hprod.trans_le (measure_mono hVW)

def step (t : ℝ) (a b : ℝ≥0∞) (hab : a + b = 1) : ProbD :=
  ⟨a • dirac (rotation t) + b • dirac reflection,
    ⟨by simp [hab]⟩⟩

lemma step_band (t : ℝ) (ht : 0 ≤ t) {a b : ℝ≥0∞} (hab : a + b = 1) :
    (step t a b hab : Measure D.{u}) (band t)ᶜ = 0 := by
  have hrot : rotation.{u} t ∈ band t := rotation_mem_band ⟨(neg_nonpos.mpr ht).trans ht, le_rfl⟩
  have hrefl : reflection.{u} ∈ band t := reflection_mem_band ht
  simp [step, dirac_apply' _ (band_closed t).measurableSet.compl, hrot, hrefl]

lemma step_pow_band {t : ℝ} (ht : 0 ≤ t) {a b : ℝ≥0∞} (hab : a + b = 1)
    (k : ℕ) :
    ((step t a b hab ^ k : ProbD) : Measure D)
      (band (k * t))ᶜ = 0 := by
  induction k with
  | zero =>
    have h := rotation_mem_band (t := 0) (r := 0) (by simp)
    simp [coe_one, dirac_apply' _ (band_closed 0).measurableSet.compl,
      rotation_zero] at h ⊢
    exact h
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact coe_mul_apply_band_compl _ _ ih (step_band t ht hab)

lemma singleton_mul_mass (p q : ProbD) (x y : D) :
    (p : Measure D) {x} * (q : Measure D) {y} ≤
      ((p * q : ProbD) : Measure D) {x * y} := by
  rw [coe_mul, mconv, Measure.map_apply measurable_mul (measurableSet_singleton _),
    ← prod_prod]
  apply measure_mono
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hz' : z = x := hz
  have hw' : w = y := hw
  simp [hz', hw']

lemma step_pow_atom {t : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1) (k : ℕ) :
    a ^ k ≤ ((step t a b hab ^ k : ProbD) : Measure D)
      {rotation t ^ k} := by
  induction k with
  | zero => simp [coe_one, dirac_apply' _ (measurableSet_singleton _)]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact (mul_le_mul' ih (by
      simp [step, dirac_apply' _ (measurableSet_singleton _)])).trans
      (singleton_mul_mass _ _ _ _)

/-- A single reflection switches the orientation. The bound counts walks with one reflection. -/
lemma step_pow_flips {t : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1) (k : ℕ) :
    k * b * a^k ≤
      ((step t a b hab ^ k : ProbD.{u}) : Measure D.{u}) flips := by
  have ha : a ≤ 1 := hab ▸ le_add_right le_rfl
  induction k with
  | zero => simp
  | succ k ih =>
    let p := ((step t a b hab ^ k : ProbD.{u}) : Measure D.{u})
    have hb : b ≤ 1 := hab ▸ le_add_left le_rfl
    have : IsFiniteMeasure (a • dirac (rotation t : D.{u})) :=
      ⟨by simpa using ha.trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (b • dirac (reflection : D.{u})) :=
      ⟨by simpa using hb.trans_lt ENNReal.one_lt_top⟩
    have update :
        ((step t a b hab ^ (k + 1) : ProbD.{u}) : Measure D.{u})
          flips = a * p flips + b * p flipsᶜ := by
      rw [pow_succ', coe_mul]
      change ((a • dirac (rotation t) + b • dirac reflection) ∗ₘ p) flips = _
      have hrt : Measurable (fun x : D.{u} ↦ rotation t * x) := measurable_const.mul measurable_id
      have hrf : Measurable (fun x : D.{u} ↦ reflection * x) := measurable_const.mul measurable_id
      rw [add_mconv, mconv_smul_left, mconv_smul_left,
        Measure.add_apply, Measure.smul_apply, Measure.smul_apply, dirac_mconv,
        dirac_mconv, Measure.map_apply hrt flips_closed.measurableSet,
        Measure.map_apply hrf flips_closed.measurableSet]
      · have hr : (fun x : D.{u} ↦ rotation t * x) ⁻¹' flips = flips := by
          ext x
          change (false.xor x.2.down = true) ↔ x.2.down = true
          cases x.2.down <;> decide
        have hf : (fun x : D.{u} ↦ reflection * x) ⁻¹' flips = flipsᶜ := by
          ext x
          change (true.xor x.2.down = true) ↔ ¬ x.2.down = true
          cases x.2.down <;> decide
        rw [hr, hf]
        rfl
    have hatom : a ^ k ≤ p flipsᶜ := by
      refine (step_pow_atom (t := t) hab k).trans (measure_mono ?_)
      rw [singleton_subset_iff, rotation_pow]
      simp [rotation, flips]
    rw [update, Nat.cast_succ, pow_succ]
    calc
      (↑k + 1) * b * (a ^ k * a) =
        a * (↑k * b * a ^ k) + b * a ^ k * a := by
          rw [add_mul, add_mul, one_mul]
          congr 1 <;> ac_rfl
      _ ≤ a * p flips + b * p flipsᶜ :=
        add_le_add (mul_le_mul' le_rfl ih)
          ((mul_le_of_le_one_right' ha).trans (mul_le_mul' le_rfl hatom))

def rate (m : ℕ) : ℝ := (2 * (m : ℝ))⁻¹

lemma rate_mul {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * rate m = 1 / 2 := by
  have h : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    (m : ℝ) * rate m = (m * 1) / (m * 2) := by
      rw [rate, div_eq_mul_inv, mul_one, mul_comm (m : ℝ) 2]
    _ = 1 / 2 := mul_div_mul_left _ _ h

lemma rate_nonneg (m : ℕ) : 0 ≤ rate m :=
  inv_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _))

lemma rate_le_half {m : ℕ} (hm : 0 < m) : rate m ≤ 1 / 2 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  calc
    rate m = 1 * rate m := (one_mul _).symm
    _ ≤ (m : ℝ) * rate m := mul_le_mul_of_nonneg_right h (rate_nonneg _)
    _ = 1 / 2 := rate_mul hm

lemma half_le_one : (1 / 2 : ℝ) ≤ 1 := div_le_one_of_le₀ one_le_two zero_le_two

lemma drift_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ 1 - rate m :=
  sub_nonneg.mpr ((rate_le_half hm).trans half_le_one)

lemma weightSum {m : ℕ} (hm : 0 < m) :
    ofReal (1 - rate m) + ofReal (rate m) = 1 := by
  rw [← ofReal_add (drift_nonneg hm) (rate_nonneg m), sub_add_cancel,
    ofReal_one]

lemma drift_pow_lower {m : ℕ} (hm : 0 < m) :
    ofReal (1 / 2) ≤ ofReal (1 - rate m) ^ m := by
  rw [← ofReal_pow (drift_nonneg hm)]
  apply ofReal_le_ofReal
  have hj := (rate_le_half hm).trans (half_le_one.trans one_le_two)
  have hb := one_add_mul_le_pow (a := -rate m) (neg_le_neg hj) m
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := sub_eq_iff_eq_add.mpr (add_halves _).symm
  rwa [mul_neg, rate_mul hm, ← sub_eq_add_neg, ← sub_eq_add_neg, hhalf] at hb

lemma cast_mul_rate {m : ℕ} (hm : 0 < m) :
    (m : ℝ≥0∞) * ofReal (rate m) = ofReal (1 / 2) := by
  rw [← ofReal_natCast m, ← ofReal_mul (Nat.cast_nonneg m), rate_mul hm]

/-- A walk of length `m` with drift and reflection probability both scaled by `m⁻¹`. -/
def walk (m : ℕ) (hm : 0 < m) : ProbD :=
  step (rate m) (ofReal (1 - rate m))
    (ofReal (rate m)) (weightSum hm) ^ m

lemma walk_band {m : ℕ} (hm : 0 < m) :
    (walk m hm : Measure D) (band (1 / 2)) = 1 := by
  have h := step_pow_band (rate_nonneg m) (weightSum hm) m
  rw [rate_mul hm] at h
  have heq := measure_add_measure_compl (μ := (walk m hm : Measure D))
    (band_closed (1 / 2)).measurableSet
  change (walk m hm : Measure D) (band (1 / 2))ᶜ = 0 at h
  rw [h, add_zero, measure_univ] at heq
  exact heq

lemma walk_atom {m : ℕ} (hm : 0 < m) :
    ofReal (1 / 2) ≤ (walk m hm : Measure D) {rotation (1 / 2)} := by
  refine (drift_pow_lower hm).trans ?_
  have h := step_pow_atom (t := rate m) (weightSum hm) m
  rw [rotation_pow, rate_mul hm] at h
  exact h

lemma walk_flips {m : ℕ} (hm : 0 < m) :
    ofReal (1 / 2) * ofReal (1 / 2) ≤
      (walk m hm : Measure D) flips := by
  have h := step_pow_flips (t := rate m) (weightSum hm) m
  rw [cast_mul_rate hm] at h
  exact (mul_le_mul' le_rfl (drift_pow_lower hm)).trans h

def walkingSequence (k : ℕ) : ProbD :=
  walk ((k + 1).factorial) (Nat.factorial_pos _)

lemma closed_mass_lower {ι : Type*} {L : Filter ι} [NeBot L]
    {f : ι → ProbD} {p : ProbD}
    (hp : Tendsto f L (𝓝 p)) {S : Set D} (hS : IsClosed S)
    {c : ℝ≥0∞} (hc : ∀ᶠ i in L, c ≤ (f i : Measure D) S) :
    c ≤ (p : Measure D) S := by
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp hS)
  refine le_limsup_of_le (by isBoundedDefault) fun d hd ↦ ?_
  obtain ⟨i, hi, hi'⟩ := (hc.and hd).exists
  exact hi.trans hi'

/-- Factorial lengths make every fixed root order available along the tail of the sequence. -/
lemma exists_counterexample :
    ∃ μ : ProbD,
      (∀ n : ℕ, 0 < n → ∃ ν : ProbD, convolutionPower ν n = μ) ∧
      1 ∈ (μ : Measure D).support ∧
      ¬ ∃ H : Subgroup D, (H : Set D) = (μ : Measure D).support := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let L : Filter ℕ := U
  have hL : L ≤ atTop := Ultrafilter.of_le _
  let ν := (U.map walkingSequence).lim
  have hν : Tendsto walkingSequence L (𝓝 ν) := (U.map walkingSequence).le_nhds_lim
  have hdiv (n : ℕ) (hn : 0 < n) : ∃ p : ProbD, p ^ n = ν := by
    have hp := (isCompact_range (continuous_pow (M := ProbD) n)).isClosed
    apply hp.mem_of_tendsto hν
    apply hL
    filter_upwards [eventually_ge_atTop n] with k hk
    have hnk : n ≤ k + 1 := Nat.le_succ_of_le hk
    obtain ⟨d, hd⟩ := Nat.dvd_factorial hn hnk
    let s := step (rate ((k + 1).factorial))
      (ofReal (1 - rate ((k + 1).factorial)))
      (ofReal (rate ((k + 1).factorial))) (weightSum (Nat.factorial_pos _))
    refine ⟨s ^ d, ?_⟩
    change (s ^ d) ^ n = s ^ (k + 1).factorial
    rw [← pow_mul, Nat.mul_comm d n, ← hd]
  have hband := closed_mass_lower hν (band_closed (1 / 2))
    (Eventually.of_forall fun k ↦ (walk_band (Nat.factorial_pos (k + 1))).ge)
  have hband' : (ν : Measure D) (band (1 / 2))ᶜ = 0 := by
    rw [measure_compl (band_closed (1 / 2)).measurableSet (measure_ne_top _ _), measure_univ]
    exact tsub_eq_zero_of_le hband
  have hrotMass := closed_mass_lower hν (isClosed_singleton (x := rotation (1 / 2)))
    (Eventually.of_forall fun k ↦ walk_atom (Nat.factorial_pos (k + 1)))
  have hhalf : 0 < ofReal (1 / 2) := ofReal_pos.mpr (div_pos one_pos zero_lt_two)
  have hrot : rotation (1 / 2) ∈ (ν : Measure D).support := by
    apply (mem_support_iff_forall _).2
    intro V hV
    exact hhalf.trans_le
      (hrotMass.trans (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hV))))
  have hrefMass := closed_mass_lower hν flips_closed
    (Eventually.of_forall fun k ↦ walk_flips (Nat.factorial_pos (k + 1)))
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_support_of_pos
    ((ENNReal.mul_pos_iff.mpr ⟨hhalf, hhalf⟩).trans_le hrefMass)
  -- A reflection squares to the identity. Squaring also doubles the rotation in the support.
  let μ := ν ^ 2
  have hμ : μ = ν * ν := pow_two _
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, hp⟩ := hdiv n hn
    refine ⟨p ^ 2, ?_⟩
    change (p ^ 2) ^ n = ν ^ 2
    rw [pow_right_comm, hp]
  · rw [hμ, ← flips_square hx]
    exact mul_mem_support hx' hx'
  · intro ⟨H, hH⟩
    have hr : rotation 1 ∈ (μ : Measure D).support := by
      rw [hμ, (add_halves (1 : ℝ)).symm, rotation_add]
      exact mul_mem_support hrot hrot
    have hr' : rotation 2 ∈ (μ : Measure D).support := by
      rw [← hH, (one_add_one_eq_two : (1 : ℝ) + 1 = 2).symm, rotation_add]
      have : rotation 1 ∈ H := by
        change rotation 1 ∈ (H : Set D)
        rwa [hH]
      exact H.mul_mem this this
    have hc : (μ : Measure D) (band 1)ᶜ = 0 := by
      rw [hμ, (add_halves (1 : ℝ)).symm]
      exact coe_mul_apply_band_compl _ _ hband' hband'
    exact rotation_two_not_mem
      (support_subset_of_isClosed (band_closed 1) (show band 1 ∈ ae (μ : Measure D) from hc) hr')

end

end OMA.S_mo_116713

open OMA.S_mo_116713 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116713.main) := by
  intro h
  obtain ⟨μ, hdiv, he, hnot⟩ := exists_counterexample
  exact hnot (h (E₁ × E₀) (ModelProd E₁ E₀) D ID
    dihedral_smooth_mul dihedral_smooth_inv μ hdiv he)
