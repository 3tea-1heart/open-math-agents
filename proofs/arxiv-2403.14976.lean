import OMAStatements.S_arxiv_2403_14976

open MeasureTheory Filter Set Function Topology
open scoped ENNReal symmDiff
open OMA.S_arxiv_2403_14976

/- 证明思路
将坐标同时放大少许，越过三角形边界的孤立项会从轨道中消失。
先用短回返的面积界得到恰好删除一项的正概率，排除刚性。
再用整数矩阵和密度定理证明遍历性，借助单项删除证明对角作用也遍历。
最后用环面上的二阶矩估计和互素筛控制零次删除的概率。
逐层累加删除造成的时间差，得到图测度极限对乘积测度的绝对连续性。 -/
namespace FareyDynamics

lemma triangle_meas : MeasurableSet fareyTriangle := by
  unfold fareyTriangle
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))))

lemma measT : Measurable bcz := by unfold bcz; fun_prop

lemma swap_mem {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : p.swap ∈ fareyTriangle :=
  ⟨hp.2.2.1, hp.2.2.2.1, hp.1, hp.2.1, by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hp.2.2.2.2⟩

def box : Set (ℝ × ℝ) := Ioc (5/8 : ℝ) (3/4) ×ˢ Ioc (7/8 : ℝ) 1

lemma box_sub : box ⊆ fareyTriangle := by
  rintro ⟨x,y⟩ ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  dsimp at *
  exact ⟨by linarith, by linarith, by linarith, h₄, by linarith⟩

lemma box_pos : volume box ≠ 0 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  norm_num [ENNReal.ofReal_eq_zero]

lemma vol_pos : volume fareyTriangle ≠ 0 := ((pos_iff_ne_zero.mpr box_pos).trans_le
  (measure_mono box_sub)).ne'

lemma vol_fin : volume fareyTriangle ≠ ∞ := by
  have hs : fareyTriangle ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
    fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩
  refine ((measure_mono hs).trans_lt ?_).ne
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
  finiteness

instance prob : IsProbabilityMeasure μ := by
  constructor
  rw [μ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.inv_mul_cancel vol_pos vol_fin

lemma supported : ∀ᵐ p ∂μ, p ∈ fareyTriangle := by
  rw [μ]
  exact Measure.ae_smul_measure (ae_restrict_mem triangle_meas) _

noncomputable def digit (p : (ℝ × ℝ)) : ℤ := ⌊(1 + p.1) / p.2⌋

lemma digit_eq {p : (ℝ × ℝ)} {k : ℤ} (hb : 0 < p.2) :
    digit p = k ↔ (k : ℝ) * p.2 - p.1 ≤ 1 ∧ 1 < p.2 + ((k : ℝ) * p.2 - p.1) := by
  rw [digit, Int.floor_eq_iff, le_div_iff₀ hb, div_lt_iff₀ hb]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma into : MapsTo bcz fareyTriangle fareyTriangle := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := (digit_eq hp.2.2.1).mp (rfl : digit p = digit p)
  exact ⟨hp.2.2.1, hp.2.2.2.1, by
    change 0 < (digit p : ℝ) * p.2 - p.1
    linarith [hp.2.2.2.1], h₁, h₂⟩

lemma rev_digit {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : digit (bcz p).swap = digit p := by
  apply (digit_eq hp.2.2.1 (p := (bcz p).swap)).mpr
  change (digit p : ℝ) * p.2 - ((digit p : ℝ) * p.2 - p.1) ≤ 1 ∧
    1 < p.2 + ((digit p : ℝ) * p.2 - ((digit p : ℝ) * p.2 - p.1))
  constructor <;> linarith [hp.2.1, hp.2.2.2.2]

lemma reverseT {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : bcz (bcz p).swap = p.swap := by
  change ((bcz p).1, (digit (bcz p).swap : ℝ) * (bcz p).1 - (bcz p).2) = p.swap
  rw [rev_digit hp]
  exact Prod.ext rfl (show (digit p : ℝ) * p.2 - ((digit p : ℝ) * p.2 - p.1) = p.1 by ring)

lemma linear_branch (k : ℤ) :
    MeasurePreserving (fun p : (ℝ × ℝ) => (p.2, (k : ℝ) * p.2 - p.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun a b : ℝ => (k : ℝ) * a - b) (by unfold uncurry; fun_prop)
    (ae_of_all _ fun a => (volume.measurePreserving_sub_left ((k : ℝ) * a)).map_eq)).comp
      Measure.measurePreserving_swap

lemma preserves : MeasurePreserving bcz μ μ := by
  have md : Measurable digit := by unfold digit; fun_prop
  refine ⟨measT, Measure.eq_of_le_of_measure_univ_eq ?_ (by rw [Measure.map_apply measT
    MeasurableSet.univ, preimage_univ])⟩
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply measT hs, μ, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply (measT hs), Measure.restrict_apply hs]
  simp only [smul_eq_mul]
  apply mul_le_mul_right
  let D := fun k : ℤ => (s ∩ fareyTriangle) ∩ (digit ∘ Prod.swap) ⁻¹' {k}
  have mD : ∀ k, MeasurableSet (D k) := fun k =>
    (hs.inter triangle_meas).inter ((md.comp measurable_swap) (measurableSet_singleton k))
  have dD : Pairwise (Disjoint on D) := by
    intro k l h
    exact disjoint_left.mpr fun x hx hy => h (Eq.trans (Eq.symm hx.2) hy.2)
  have sub : bcz ⁻¹' s ∩ fareyTriangle ⊆ ⋃ k : ℤ, (fun p : (ℝ × ℝ) => (p.2, (k : ℝ) * p.2 - p.1)) ⁻¹' D k := by
    rintro p ⟨hs',hp⟩
    exact mem_iUnion.mpr ⟨digit p, ⟨hs',into hp⟩, rev_digit hp⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  simp_rw [fun k => (linear_branch k).measure_preimage (mD k).nullMeasurableSet]
  rw [← measure_iUnion dD mD]
  exact measure_mono (iUnion_subset fun k => inter_subset_left)

/- 沿轨道放大坐标时，孤立的超界项可以直接删除。 -/
noncomputable def shadow (r : ℝ) (p : (ℝ × ℝ)) : (ℝ × ℝ) :=
  ((if 1 < r*p.1 then r*p.1 - r*p.2 else r*p.1),
   (if 1 < r*p.2 then r*p.2 - r*p.1 else r*p.2))

def spaced (r : ℝ) (p : (ℝ × ℝ)) : Prop := r*p.1 ≤ 1 ∨ r*p.2 ≤ 1

lemma at_low {p : (ℝ × ℝ)} {r : ℝ} (ha : r*p.1 ≤ 1) (hb : r*p.2 ≤ 1) :
    shadow r p = r • p := by
  simp [shadow, not_lt.mpr ha, not_lt.mpr hb, Prod.ext_iff]

lemma at_high {p : (ℝ × ℝ)} {r : ℝ} (_hr : 1 ≤ r) (hp : p ∈ fareyTriangle)
    (ha : r*p.1 ≤ 1) (hb : 1 < r*p.2) (hc : r*(bcz p).2 ≤ 1) :
    p.2 = p.1 + (bcz p).2 := by
  have hd : (bcz p).2 = (digit p : ℝ) * p.2 - p.1 := rfl
  have hk : digit p < 2 := by
    by_contra! he
    have hh : (2 : ℝ) ≤ digit p := by exact_mod_cast he
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ r*p.2 by linarith)
    have := congrArg (r * ·) hd
    nlinarith only [this, hh', ha, hb, hc]
  have hk' : 0 < digit p := by
    have hpos := (into hp).2.2.1
    have : (0 : ℝ) < digit p := pos_of_mul_pos_left (by linarith [hp.1] :
      0 < (digit p : ℝ) * p.2) hp.2.2.1.le
    exact_mod_cast this
  rw [show digit p = 1 by omega, Int.cast_one] at hd
  linarith

lemma shadow_step {p : (ℝ × ℝ)} {r : ℝ} (hr : 1 ≤ r) (hp : p ∈ fareyTriangle)
    (h₀ : spaced r p) (h₁ : spaced r (bcz p)) (h₂ : spaced r (bcz (bcz p))) :
    bcz^[(if 1 < r*p.2 then 0 else 1)] (shadow r p) = shadow r (bcz p) := by
  have hr' : 0 < r := by linarith
  have hfst : (bcz p).1 = p.2 := rfl
  by_cases hb : 1 < r*p.2
  · have ha := h₀.resolve_right (not_le.mpr hb)
    have hc := h₁.resolve_left (not_le.mpr hb)
    have e := at_high hr hp ha hb hc
    simp only [if_pos hb, iterate_zero_apply, shadow, if_neg (not_lt.mpr ha),
      if_neg (not_lt.mpr hc), hfst, Prod.mk.injEq]
    constructor <;> nlinarith [congrArg (r * ·) e]
  have hb' := le_of_not_gt hb
  let u : ℤ := if 1 < r*p.1 then 1 else 0
  let v : ℤ := if 1 < r*(bcz p).2 then 1 else 0
  let k := digit p - u - v
  have hx : (shadow r p).1 = r*p.1 - (u : ℝ)*(r*p.2) := by
    simp only [shadow,u]
    split <;> simp
  have hy : (shadow r p).2 = r*p.2 := if_neg hb
  have hz : (shadow r (bcz p)).2 = r*(bcz p).2 - (v : ℝ)*(r*p.2) := by
    simp only [shadow,v,hfst]
    split <;> simp
  have he : (k : ℝ)*(shadow r p).2 - (shadow r p).1 = (shadow r (bcz p)).2 := by
    rw [hx,hy,hz,show (bcz p).2 = (digit p : ℝ)*p.2 - p.1 from rfl]
    dsimp [k]
    push_cast
    ring
  have hk : digit (shadow r p) = k := by
    rw [digit_eq (by rw [hy]; exact mul_pos hr' hp.2.2.1), he, hy]
    change (if 1 < r*(bcz p).2 then r*(bcz p).2 - r*(bcz p).1 else r*(bcz p).2) ≤ 1 ∧
      1 < r*p.2 + (if 1 < r*(bcz p).2 then r*(bcz p).2 - r*(bcz p).1 else r*(bcz p).2)
    rw [hfst]
    split
    · rename_i h
      have hh := h₂.resolve_left (not_le.mpr h)
      have he' := at_high hr (into hp) hb' h hh
      rw [hfst] at he'
      constructor <;> nlinarith [congrArg (r * ·) he']
    · have h := (into hp).2.2.2.2
      rw [hfst] at h
      constructor <;> nlinarith
  rw [if_neg hb, iterate_one]
  apply Prod.ext
  · change (shadow r p).2 = _
    simp [shadow, hfst, hb]
  · change (digit (shadow r p) : ℝ)*(shadow r p).2 - (shadow r p).1 = _
    rwa [hk]

noncomputable def missed (r : ℝ) (p : (ℝ × ℝ)) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if 1 < r*(bcz^[j] p).2 then 1 else 0

lemma missed_meas (r : ℝ) (n : ℕ) : Measurable (fun p => missed r p n) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const
    (measurable_const.mul (measT.iterate i).snd)) measurable_const measurable_const

lemma missed_succ (r : ℝ) (p : (ℝ × ℝ)) (n : ℕ) :
    missed r p (n+1) = missed r p n + if 1 < r*(bcz^[n] p).2 then 1 else 0 :=
  Finset.sum_range_succ _ n

lemma missed_le (r : ℝ) (p : (ℝ × ℝ)) (n : ℕ) : missed r p n ≤ n := by
  induction n with
  | zero => simp [missed]
  | succ n ih => rw [missed_succ]; split <;> omega

lemma shadow_iter {p : (ℝ × ℝ)} {r : ℝ} (hr : 1 ≤ r) (hp : p ∈ fareyTriangle)
    (n : ℕ) (h : ∀ j ≤ n+1, spaced r (bcz^[j] p)) :
    bcz^[n - missed r p n] (shadow r p) = shadow r (bcz^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := shadow_step hr (into.iterate n hp) (h n (by omega))
      (by rw [← iterate_succ_apply' bcz n p]; exact h _ (by omega))
      (by rw [← iterate_succ_apply' bcz n p, ← iterate_succ_apply' bcz (n+1) p]; exact h _ (by omega))
    have ha : n+1 - missed r p (n+1) =
        (if 1 < r*(bcz^[n] p).2 then 0 else 1) + (n - missed r p n) := by
      rw [missed_succ]
      have := missed_le r p n
      split <;> omega
    rw [ha, iterate_add_apply, ih (fun j hj => h _ (by omega)), e, iterate_succ_apply']

noncomputable def dens : ℝ := (volume.real fareyTriangle)⁻¹
lemma dens_pos : 0 < dens := inv_pos.mpr (ENNReal.toReal_pos vol_pos vol_fin)

lemma mu_real (s : Set (ℝ × ℝ)) : μ.real s = dens * volume.real (s ∩ fareyTriangle) := by
  rw [μ, measureReal_ennreal_smul_apply, measureReal_restrict_apply' triangle_meas,
    ENNReal.toReal_inv]
  rfl

lemma mu_pre {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (j : ℕ) :
    μ.real (bcz^[j] ⁻¹' s) = μ.real s :=
  (preserves.iterate j).measureReal_preimage hs.nullMeasurableSet

lemma rect {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
    volume.real (Ioc a b ×ˢ Ioc c d) = (b-a)*(d-c) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, Real.volume_real_Ioc_of_le ha,
    Real.volume_real_Ioc_of_le hc]

lemma rect_fin (a b c d : ℝ) : volume (Ioc a b ×ˢ Ioc c d) ≠ ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  finiteness

def strip (w : ℝ) : Set (ℝ × ℝ) := {p | 1 - w < p.1}
lemma strip_meas (w : ℝ) : MeasurableSet (strip w) :=
  measurableSet_lt measurable_const measurable_fst

lemma strip_upper {w : ℝ} (hw : 0 ≤ w) :
    μ.real (strip w) ≤ dens * w := by
  rw [mu_real]
  apply mul_le_mul_of_nonneg_left _ dens_pos.le
  calc
    _ ≤ volume.real (Ioc (1-w) 1 ×ˢ Ioc (0:ℝ) 1) :=
      measureReal_mono (fun _ h => ⟨⟨h.1,h.2.2.1⟩,h.2.2.2.1,h.2.2.2.2.1⟩) (rect_fin _ _ _ _)
    _ = w := by rw [rect (by linarith) (by norm_num)]; ring

lemma strip_lower {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    dens * (w/2) ≤ μ.real (strip w) := by
  rw [mu_real]
  apply mul_le_mul_of_nonneg_left _ dens_pos.le
  calc
    _ = volume.real (Ioc (1-w) 1 ×ˢ Ioc (1/2:ℝ) 1) := by
      rw [rect (by linarith) (by norm_num)]; ring
    _ ≤ _ := by
      apply measureReal_mono _ (ne_of_lt ((measure_mono inter_subset_right).trans_lt
        (lt_top_iff_ne_top.mpr vol_fin)))
      rintro ⟨a,b⟩ ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩
      dsimp at *
      exact ⟨ha,by linarith,ha',by linarith,hb',by linarith⟩

lemma double_upper {w : ℝ} (hw : 0 ≤ w) :
    μ.real (strip w ∩ bcz ⁻¹' strip w) ≤ dens * (w*w) := by
  rw [mu_real]
  apply mul_le_mul_of_nonneg_left _ dens_pos.le
  calc
    _ ≤ volume.real (Ioc (1-w) 1 ×ˢ Ioc (1-w) 1) :=
      measureReal_mono (fun _ h => ⟨⟨h.1.1,h.2.2.1⟩,h.1.2,h.2.2.2.2.1⟩) (rect_fin _ _ _ _)
    _ = w*w := by rw [rect (by linarith) (by linarith)]; ring

noncomputable def scale (w : ℝ) : ℝ := (1 - w)⁻¹
lemma scale_ge {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1) : 1 ≤ scale w := by
  rw [scale, one_le_inv₀ (by linarith : 0 < 1-w)]
  linarith

lemma over_iff {w y : ℝ} (h : w < 1) :
    1 < scale w * y ↔ 1-w < y := by
  rw [scale, lt_inv_mul_iff₀ (by linarith : 0 < 1-w), mul_one]

def bad (w : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  (⋃ j ∈ Finset.range (n+2), bcz^[j] ⁻¹' (strip w ∩ bcz ⁻¹' strip w)) ∪
    ((strip w ∪ bcz ⁻¹' strip w) ∪ bcz^[n] ⁻¹' (strip w ∪ bcz ⁻¹' strip w))

lemma bad_bound {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    μ.real (bad w n) ≤ (n+2:ℝ)*(dens*(w*w)) + 4*(dens*w) := by
  have A := strip_meas w
  have B := measT A
  have u := (measureReal_union_le (μ := μ) (strip w) (bcz ⁻¹' strip w))
  rw [preserves.measureReal_preimage A.nullMeasurableSet] at u
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    simp_rw [fun j => mu_pre (A.inter B) j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left (double_upper hw) (by positivity)
  · refine (measureReal_union_le _ _).trans ?_
    rw [mu_pre (A.union B)]
    linarith [strip_upper hw]

lemma delete_visits {p : (ℝ × ℝ)} {w : ℝ} {n : ℕ} (hw : 0 ≤ w) (hw' : w < 1)
    (hp : p ∈ fareyTriangle) (hg : p ∉ bad w n) :
    bcz^[n - missed (scale w) p n] (scale w • p) = scale w • bcz^[n] p := by
  have low : ∀ q : (ℝ × ℝ), q ∉ strip w ∪ bcz ⁻¹' strip w → shadow (scale w) q = scale w • q := by
    intro q hq
    apply at_low <;> apply le_of_not_gt <;> rw [over_iff hw']
    · exact fun h => hq (.inl h)
    · exact fun h => hq (.inr h)
  rw [← low p (fun h => hg (.inr (.inl h))), ← low (bcz^[n] p) (fun h => hg (.inr (.inr h)))]
  apply shadow_iter (scale_ge hw hw') hp
  intro i hi
  by_contra! h
  apply hg
  left
  refine mem_biUnion (Finset.mem_range.mpr (by omega : i < n+2)) ?_
  unfold spaced at h
  push Not at h
  exact ⟨(over_iff hw').mp h.1, (over_iff hw').mp h.2⟩

noncomputable def roof (p : (ℝ × ℝ)) : ℝ := 1/(p.1*p.2)
noncomputable def clock (p : (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, roof (bcz^[j] p)

lemma clock_succ (p : (ℝ × ℝ)) (n : ℕ) :
    clock p (n+1) = clock p n + roof (bcz^[n] p) := Finset.sum_range_succ _ _

lemma clock_lb {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) (n : ℕ) : (n:ℝ) ≤ clock p n := by
  have h (i : ℕ) : 1 ≤ roof (bcz^[i] p) := by
    have hi := into.iterate i hp
    rw [roof, le_div_iff₀ (mul_pos hi.1 hi.2.2.1), one_mul]
    exact mul_le_one₀ hi.2.1 hi.2.2.1.le hi.2.2.2.1
  simpa [clock] using Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)

def column (p : (ℝ × ℝ)) (x t : ℝ) : Prop :=
  ∃ q m : ℤ, (q:ℝ) = p.1*x*t ∧ x = (q:ℝ)*p.2 - (m:ℝ)*p.1

lemma clock_columns {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) (n : ℕ) :
    column p (bcz^[n] p).1 (clock p n) ∧ column p (bcz^[n] p).2 (clock p (n+1)) := by
  induction n with
  | zero =>
    simp only [iterate_zero_apply]
    constructor
    · exact ⟨0,-1,by simp [clock],by simp⟩
    · refine ⟨1,0,?_,by simp⟩
      simp [clock, roof]; field_simp [hp.1.ne', hp.2.2.1.ne']
  | succ n ih =>
    refine ⟨by rw [iterate_succ_apply']; exact ih.2, ?_⟩
    obtain ⟨⟨q,m,hq,hx⟩,⟨q',m',hq',hy⟩⟩ := ih
    let z := bcz^[n] p
    have hz : z ∈ fareyTriangle := into.iterate n hp
    have ha : z.1 ≠ 0 := hz.1.ne'
    have hb : z.2 ≠ 0 := hz.2.2.1.ne'
    have hc : (bcz z).2 ≠ 0 := (into hz).2.2.1.ne'
    have hd : (bcz z).2 = (digit z : ℝ)*z.2 - z.1 := rfl
    rw [clock_succ p (n+1), iterate_succ_apply' bcz n p]
    refine ⟨digit z*q'-q, digit z*m'-m, ?_, ?_⟩
    · push_cast
      rw [hq,hq',clock_succ]
      change (digit z : ℝ) * (p.1*z.2*(clock p n + 1/(z.1*z.2))) - p.1*z.1*clock p n =
        p.1*(bcz z).2*(clock p n + 1/(z.1*z.2) + 1/(z.2*(bcz z).2))
      field_simp
      rw [hd]
      ring
    · push_cast
      rw [hd]
      change z.1 = _ at hx
      change z.2 = _ at hy
      rw [hx,hy]
      ring

noncomputable def shear (q m : ℕ) (p : (ℝ × ℝ)) : (ℝ × ℝ) := (p.1, p.2 - (m:ℝ)/q*p.1)

lemma shear_mp (q m : ℕ) : MeasurePreserving (shear q m) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun a b : ℝ => b - (m:ℝ)/q*a) (by unfold uncurry; fun_prop)
    (ae_of_all _ fun a => (measurePreserving_sub_right volume ((m:ℝ)/q*a)).map_eq)

def band (w : ℝ) (q m : ℕ) : Set (ℝ × ℝ) :=
  shear q m ⁻¹' (Ioc (1-w) 1 ×ˢ Ioc ((1-w)/q) (1/(q:ℝ)))

def bands (w : ℝ) (N : ℕ) : Set (ℝ × ℝ) :=
  ⋃ q ∈ Finset.Icc 1 N, ⋃ m ∈ Finset.range (2*q+1), band w q m

lemma band_upper {w : ℝ} (hw : 0 ≤ w) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    μ.real (band w q m) ≤ dens * (w*w/q) := by
  have hq' : 0 < (q:ℝ) := by positivity
  rw [mu_real, band]
  apply mul_le_mul_of_nonneg_left _ dens_pos.le
  have h := (shear_mp q m).measure_preimage
    (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
    (s := Ioc (1-w) 1 ×ˢ Ioc ((1-w)/q) (1/(q:ℝ)))
  refine (measureReal_mono inter_subset_left (h ▸ rect_fin _ _ _ _)).trans ?_
  rw [measureReal_def, h, ← measureReal_def, rect (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hq'.le)]
  exact le_of_eq (by ring)

lemma bands_upper {w : ℝ} (hw : 0 ≤ w) (N : ℕ) :
    μ.real (bands w N) ≤ N * (3*dens*w*w) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 N, 3*dens*w*w := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := (Finset.mem_Icc.mp hq).1
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun m _ => band_upper hw hq' m)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have ho : (1:ℝ) ≤ q := by exact_mod_cast hq'
      have hd := dens_pos
      push_cast
      calc
        _ ≤ 3*q*(dens*(w*w/q)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp
    _ = _ := by simp [Nat.card_Icc]

/- 两次访问间隔很短时，若累积时间也小，端点的整数系数只能落在有限个窄带内。 -/
lemma fast_return {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) {w : ℝ} (hw : w ≤ 1/2)
    (h₁ : p ∈ strip w) {j : ℕ} (hj : 0 < j) (h₂ : bcz^[j] p ∈ strip w)
    {N : ℕ} (ht : clock p j ≤ N) : p ∈ bands w N := by
  have h₃ := into.iterate j hp
  set y := (bcz^[j] p).1
  change 1-w < p.1 at h₁
  change 1-w < y at h₂
  have y₀ : 0 < y := h₃.1
  have y₁ : y ≤ 1 := h₃.2.1
  obtain ⟨q,m,hq,he⟩ := (clock_columns hp j).1
  change (q:ℝ) = p.1*y*clock p j at hq
  change y = (q:ℝ)*p.2 - (m:ℝ)*p.1 at he
  have hpos : 0 < clock p j := lt_of_lt_of_le (by positivity) (clock_lb hp _)
  have qpos : 0 < (q:ℝ) := hq.symm ▸ mul_pos (mul_pos hp.1 y₀) hpos
  have qi : 0 < q := by exact_mod_cast qpos
  have q₁ : (1:ℝ) ≤ q := by exact_mod_cast (show (1:ℤ) ≤ q by omega)
  have qN : (q:ℝ) ≤ N := by
    rw [hq]
    exact (mul_le_of_le_one_left hpos.le (mul_le_one₀ hp.2.1 y₀.le y₁)).trans ht
  have m₀ : 0 ≤ m := by
    by_contra! hm
    have h : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [hp.1, hp.2.2.1, hp.2.2.2.2]
  have m₁ : m ≤ 2*q := by
    by_contra! hm
    have h : 2*(q:ℝ) < m := by exact_mod_cast hm
    nlinarith [hp.2.2.2.1]
  have qN' : q ≤ (N:ℤ) := by exact_mod_cast qN
  refine mem_biUnion (Finset.mem_Icc.mpr (show 1 ≤ q.toNat ∧ q.toNat ≤ N by omega)) ?_
  refine mem_biUnion (Finset.mem_range.mpr (show m.toNat < 2*q.toNat+1 by omega)) ?_
  change (p.1 ∈ Ioc (1-w) 1) ∧
    p.2 - (m.toNat:ℝ)/q.toNat*p.1 ∈ Ioc ((1-w)/q.toNat) (1/(q.toNat:ℝ))
  rw [show (m.toNat:ℝ) = m by exact_mod_cast Int.toNat_of_nonneg m₀,
    show (q.toNat:ℝ) = q by exact_mod_cast Int.toNat_of_nonneg qi.le]
  refine ⟨⟨h₁,hp.2.1⟩,?_⟩
  have e : p.2 - (m:ℝ)/q*p.1 = y/q := by rw [he]; field_simp
  rw [e]
  exact ⟨(div_lt_div_iff_of_pos_right qpos).mpr h₂, (div_le_div_iff_of_pos_right qpos).mpr y₁⟩

noncomputable def spike (p : (ℝ × ℝ)) : ℝ := if p.1 ≤ 1/10000 then p.1⁻¹ else 0
lemma spike_meas : Measurable spike :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    measurable_fst.inv measurable_const

lemma spike_pos {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : 0 ≤ spike p := by
  unfold spike
  split
  · exact inv_nonneg.mpr hp.1.le
  · exact le_rfl

lemma spike_integral : Integrable spike μ ∧ (∫ p, spike p ∂μ) ≤ dens / 10000 := by
  have hl : (∫⁻ p in fareyTriangle, ENNReal.ofReal (spike p)) ≤ ENNReal.ofReal (1/10000) := by
    rw [← lintegral_indicator triangle_meas, Measure.volume_eq_prod, lintegral_prod _
      ((spike_meas.ennreal_ofReal.indicator triangle_meas).aemeasurable)]
    have e : (∫⁻ a, (Ioc (0:ℝ) (1/10000)).indicator (fun _ => (1:ℝ≥0∞)) a) =
        ENNReal.ofReal (1/10000) := by
      rw [lintegral_indicator_const measurableSet_Ioc, one_mul, Real.volume_Ioc, sub_zero]
    refine (lintegral_mono ?_).trans e.le
    intro a
    by_cases ha : a ∈ Ioc (0:ℝ) (1/10000)
    · rw [indicator_of_mem ha]
      calc
        _ ≤ ∫⁻ b, (Ioc (1-a) 1).indicator (fun _ => ENNReal.ofReal a⁻¹) b := by
          apply lintegral_mono
          intro b
          dsimp only
          by_cases h : (a,b) ∈ fareyTriangle
          · rw [indicator_of_mem h, indicator_of_mem (show b ∈ Ioc (1-a) 1 from
              ⟨by linarith [show 1 < a+b from h.2.2.2.2],h.2.2.2.1⟩)]
            simp only [spike, if_pos ha.2, le_refl]
          · rw [indicator_of_notMem h]
            exact bot_le
        _ = 1 := by
          rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_sub_cancel,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.1.le), inv_mul_cancel₀ ha.1.ne',
            ENNReal.ofReal_one]
    · rw [indicator_of_notMem ha]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards with b
      by_cases h : (a,b) ∈ fareyTriangle
      · have hn : ¬a ≤ 1/10000 := fun h' => ha ⟨h.1,h'⟩
        simp only [indicator_of_mem h, spike, if_neg hn, ENNReal.ofReal_zero, Pi.zero_apply]
      · exact indicator_of_notMem h _
  have hpos : 0 ≤ᵐ[μ] spike := supported.mono fun _ hp => spike_pos hp
  have hm' := spike_meas.aestronglyMeasurable (μ := μ)
  have hh : (∫⁻ p, ENNReal.ofReal (spike p) ∂μ) ≤
      (volume fareyTriangle)⁻¹ * ENNReal.ofReal (1/10000) := by
    rw [μ, lintegral_smul_measure]
    exact mul_le_mul_right hl _
  have hf : (volume fareyTriangle)⁻¹ * ENNReal.ofReal (1/10000) ≠ ∞ :=
    ENNReal.mul_ne_top (by simpa using vol_pos) ENNReal.ofReal_ne_top
  refine ⟨⟨hm', (hasFiniteIntegral_iff_ofReal hpos).mpr
    (lt_of_le_of_lt hh (lt_top_iff_ne_top.mpr hf))⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hm']
  refine (ENNReal.toReal_mono hf hh).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
  change dens * _ ≤ _
  exact le_of_eq (by ring)

lemma int_T {f : (ℝ × ℝ) → ℝ} (h : Integrable f μ) :
    (∫ p, f (bcz p) ∂μ) = ∫ p, f p ∂μ := by
  rw [← integral_map measT.aemeasurable (by rw [preserves.map_eq]; exact h.1), preserves.map_eq]

noncomputable def excess (p : (ℝ × ℝ)) := spike p + spike (bcz p)

lemma excess_int : Integrable excess μ :=
  spike_integral.1.add (preserves.integrable_comp_of_integrable spike_integral.1)

lemma excess_bound : (∫ p, excess p ∂μ) ≤ dens/5000 := by
  change (∫ p, spike p + (spike ∘ bcz) p ∂μ) ≤ _
  rw [integral_add spike_integral.1 (preserves.integrable_comp_of_integrable spike_integral.1)]
  simp only [comp_apply]
  rw [int_T spike_integral.1]
  linarith [spike_integral.2]

lemma excess_pos {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : 0 ≤ excess p :=
  add_nonneg (spike_pos hp) (spike_pos (into hp))

lemma roof_bound {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : roof p ≤ 20000 + excess p := by
  have aux (x : (ℝ × ℝ)) (hx : x ∈ fareyTriangle) : x.1⁻¹ ≤ 10000 + spike x := by
    unfold spike
    split
    · linarith
    · rename_i h
      rw [inv_le_iff_one_le_mul₀ hx.1]
      linarith
  have h : roof p ≤ p.1⁻¹ + p.2⁻¹ := by
    have a := hp.1
    have b := hp.2.2.1
    unfold roof
    field_simp
    linarith [hp.2.2.2.2]
  have h' : p.2⁻¹ ≤ 10000 + spike (bcz p) := aux (bcz p) (into hp)
  unfold excess
  linarith [aux p hp]

noncomputable def bill (A : Set (ℝ × ℝ)) : ℕ → (ℝ × ℝ) → ℝ
  | 0 => fun _ => 0
  | n+1 => fun p => excess p + Aᶜ.indicator (bill A n) (bcz p)

lemma bill_mono {A : Set (ℝ × ℝ)} {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) (n : ℕ) :
    bill A n p ≤ bill A (n+1) p := by
  induction n generalizing p with
  | zero =>
    simp [bill, excess_pos hp]
  | succ n ih =>
    change excess p + Aᶜ.indicator (bill A n) (bcz p) ≤
      excess p + Aᶜ.indicator (bill A (n+1)) (bcz p)
    apply add_le_add le_rfl
    by_cases h : bcz p ∈ Aᶜ
    · simp only [indicator_of_mem h]
      exact ih (into hp)
    · simp [indicator_of_notMem h]

lemma bill_nonneg {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) (A : Set (ℝ × ℝ)) (n : ℕ) : 0 ≤ bill A n p :=
  show bill A 0 p ≤ bill A n p from
    monotone_nat_of_le_succ (f := fun i => bill A i p) (fun i => bill_mono hp i) (Nat.zero_le _)

lemma bill_int {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) (n : ℕ) : Integrable (bill A n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact excess_int.add (preserves.integrable_comp_of_integrable (ih.indicator ha.compl))

lemma bill_bound {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) (n : ℕ) :
    (∫ p, A.indicator (bill A n) p ∂μ) ≤ dens/5000 := by
  have hi := bill_int ha n
  have hc := hi.indicator ha.compl
  have h := integral_mono_ae hi (bill_int ha (n+1))
    (supported.mono fun p hp => bill_mono hp n)
  change (∫ p, bill A n p ∂μ) ≤ ∫ p, excess p + (Aᶜ.indicator (bill A n) ∘ bcz) p ∂μ at h
  rw [integral_add excess_int (preserves.integrable_comp_of_integrable hc),
    show (∫ p, (Aᶜ.indicator (bill A n) ∘ bcz) p ∂μ) = _ from int_T hc] at h
  rw [integral_indicator ha.compl] at h
  rw [integral_indicator ha]
  linarith [integral_add_compl ha hi, excess_bound]

lemma bill_clock {A : Set (ℝ × ℝ)} {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) {j n : ℕ} (hj : j ≤ n)
    (hm : ∀ i, 0 < i → i < j → bcz^[i] p ∉ A) :
    clock p j ≤ 20000*j + bill A n p := by
  induction j generalizing p n with
  | zero =>
    simpa [clock] using bill_nonneg hp A n
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : clock p (j+1) = roof p + clock (bcz p) j := by
        simp [clock,Finset.sum_range_succ', iterate_succ_apply,add_comm]
      rw [e, bill]
      push_cast
      by_cases h : j = 0
      · subst j
        have h' : 0 ≤ Aᶜ.indicator (bill A n) (bcz p) := by
          by_cases hx : bcz p ∈ Aᶜ
          · rw [indicator_of_mem hx]; exact bill_nonneg (into hp) A n
          · rw [indicator_of_notMem hx]
        rw [show clock (bcz p) 0 = 0 by simp [clock]]
        linarith [roof_bound hp]
      · have hn : bcz p ∈ Aᶜ := hm 1 (by decide) (by omega)
        rw [indicator_of_mem hn]
        have hh := ih (into hp) (n := n) (by omega) (fun i _ hi =>
          by rw [← iterate_succ_apply]; exact hm _ (by omega) (by omega))
        linarith [roof_bound hp]

def soon (w : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  strip w ∩ ⋃ j ∈ Finset.Icc 1 n, bcz^[j] ⁻¹' strip w

lemma soon_meas (w : ℝ) (n : ℕ) : MeasurableSet (soon w n) := by
  refine (strip_meas w).inter (MeasurableSet.biUnion (Finset.countable_toSet _) ?_)
  exact fun j _ => measT.iterate j (strip_meas w)

lemma soon_bound {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) (n : ℕ) :
    n * μ.real (soon w n) ≤ 120000*dens*(n*w)^2 + dens/100000000 := by
  classical
  let A := strip w
  let B := bands w (40000*n)
  let f := A.indicator (bill A n)
  let C := {p | 20000*(n:ℝ) ≤ f p}
  have hm : MeasurableSet A := strip_meas w
  have hpos : 0 ≤ᵐ[μ] f := by
    filter_upwards [supported] with p hp
    by_cases h : p ∈ A
    · simpa only [f,indicator_of_mem h,Pi.zero_apply] using bill_nonneg hp A n
    · simp [f,h]
  have hC : 20000*(n:ℝ)*μ.real C ≤ dens/5000 :=
    (mul_meas_ge_le_integral_of_nonneg hpos ((bill_int hm n).indicator hm) _).trans
      (bill_bound hm n)
  have hB : μ.real B ≤ (40000*(n:ℝ))*(3*dens*w*w) := by
    simpa using bands_upper hw (40000*n)
  have hsub : soon w n ≤ᵐ[μ] (B ∪ C : Set (ℝ × ℝ)) := by
    filter_upwards [supported] with p hp
    rintro ⟨h₁,h₂⟩
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp h₂
    obtain ⟨hka,hkb⟩ := Finset.mem_Icc.mp hk
    have hex : ∃ j : ℕ, 0 < j ∧ bcz^[j] p ∈ A := ⟨k,hka,hk'⟩
    let j := Nat.find hex
    obtain ⟨hj,hj'⟩ := Nat.find_spec hex
    have hjn : j ≤ n := (Nat.find_min' hex ⟨hka,hk'⟩).trans hkb
    have hb := bill_clock (A := A) hp hjn fun i hi hi' =>
      fun he => Nat.find_min hex hi' ⟨hi,he⟩
    by_cases ht : clock p j ≤ ((40000*n : ℕ):ℝ)
    · exact Or.inl (fast_return hp hw' h₁ hj hj' ht)
    apply Or.inr
    change 20000*(n:ℝ) ≤ A.indicator (bill A n) p
    rw [indicator_of_mem (show p ∈ A from h₁)]
    push_cast at ht
    linarith [show (j:ℝ) ≤ n by exact_mod_cast hjn]
  have h := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
    (measureReal_union_le B C (μ := μ))
  change μ.real (soon w n) ≤ μ.real B + μ.real C at h
  have h₀ : 0 ≤ (n:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (h.trans (add_le_add hB le_rfl)) h₀,hC]

lemma one_visit {w : ℝ} (hw : w < 1) (n : ℕ) :
    n * (μ.real (strip w) - 2*μ.real (soon w n)) ≤
      μ.real {p | missed (scale w) p n = 1} := by
  let A := strip w
  let B := soon w n
  let U := fun i : ℕ => bcz^[i+1] ⁻¹' (A \ B)
  let V := fun i : ℕ => bcz^[i+1] ⁻¹' B
  have ha : MeasurableSet A := strip_meas w
  have hb : MeasurableSet B := soon_meas w n
  have hB : B ⊆ A := inter_subset_left
  have step {p : (ℝ × ℝ)} {i j : ℕ} (hj : j < n) (h : i < j)
      (hi : bcz^[i+1] p ∈ A) (hk : bcz^[j+1] p ∈ A) : bcz^[i+1] p ∈ B := by
    refine ⟨hi,mem_biUnion (Finset.mem_Icc.mpr (show 1 ≤ j-i ∧ j-i ≤ n by omega)) ?_⟩
    change bcz^[j-i] (bcz^[i+1] p) ∈ A
    rwa [← iterate_add_apply, show j-i+(i+1) = j+1 by omega]
  have hd : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint U := by
    intro i hi j hj h
    apply disjoint_left.mpr
    intro p h₁ h₂
    rcases lt_or_gt_of_ne h with h'|h'
    · exact h₁.2 (step (Finset.mem_range.mp hj) h' h₁.1 h₂.1)
    · exact h₂.2 (step (Finset.mem_range.mp hi) h' h₂.1 h₁.1)
  have hu : μ.real (⋃ i ∈ Finset.range n, U i) =
      n * (μ.real A - μ.real B) := by
    rw [measureReal_biUnion_finset hd (fun i _ => measT.iterate _ (ha.diff hb))]
    simp only [U,mu_pre (ha.diff hb),measureReal_sdiff hB hb (measure_ne_top μ A),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  have hv : μ.real (⋃ i ∈ Finset.range n, V i) ≤ n * μ.real B := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simp only [V,mu_pre hb,Finset.sum_const,Finset.card_range,nsmul_eq_mul,le_refl]
  have hs : (⋃ i ∈ Finset.range n, U i) ⊆ {p | missed (scale w) p n = 1} ∪
      (⋃ i ∈ Finset.range n, V i) := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
    by_cases h : p ∈ ⋃ i ∈ Finset.range n, V i
    · exact Or.inr h
    left
    change missed (scale w) p n = 1
    have he (j : ℕ) : 1 < scale w * (bcz^[j] p).2 ↔ bcz^[j+1] p ∈ A := by
      rw [over_iff hw, iterate_succ_apply']
      rfl
    unfold missed
    rw [Finset.sum_eq_single_of_mem i hi, if_pos ((he i).mpr hp.1)]
    intro j hj hn
    apply if_neg
    intro ho
    rcases lt_or_gt_of_ne hn with hj'|hj'
    · exact h (mem_biUnion hj (show p ∈ V j from
        step (Finset.mem_range.mp hi) hj' ((he j).mp ho) hp.1))
    · exact hp.2 (step (Finset.mem_range.mp hj) hj' hp.1 ((he j).mp ho))
  have h := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  rw [hu] at h
  change n * (μ.real A - 2*μ.real B) ≤ _
  linarith

noncomputable def width (n : ℕ) : ℝ := 1 / (4000000 * n : ℝ)

lemma width_pos {n : ℕ} (hn : 0 < n) : 0 < width n := by unfold width; positivity
lemma width_small {n : ℕ} (hn : 0 < n) : width n ≤ 1/2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold width
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma width_mul {n : ℕ} (hn : 0 < n) : n * width n = 1/4000000 := by
  unfold width
  field_simp

lemma width_lim : Tendsto width atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop
    (by norm_num : (0:ℝ) < 4000000))

lemma scale_lim : Tendsto (fun n => scale (width n)) atTop (𝓝 1) := by
  simpa [scale] using ((tendsto_const_nhds (x := (1:ℝ))).sub width_lim).inv₀
    (by norm_num : (1:ℝ) - 0 ≠ 0)

def slip (n : ℕ) : Set (ℝ × ℝ) :=
  {p | missed (scale (width n)) p n = 1} \ bad (width n) n

lemma slip_lower {n : ℕ} (hn : 1000 ≤ n) :
    dens / 20000000 ≤ μ.real (slip n) := by
  have hn' : 0 < n := by omega
  have h₀ := (width_pos hn').le
  have h₁ := width_small hn'
  have hw := width_mul hn'
  have hs : width n ≤ (1/4000000000 : ℝ) := by
    have hh : (1000:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [hw,mul_le_mul_of_nonneg_right hh h₀]
  have hb : μ.real (bad (width n) n) ≤ dens/100000000 := by
    refine (bad_bound h₀ n).trans ?_
    have h₂ : (n+2:ℝ)*width n ≤ 1 := by linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ h₀
    have h₄ := mul_le_mul_of_nonneg_left hs dens_pos.le
    linarith only [h₄,mul_le_mul_of_nonneg_left h₃ dens_pos.le,dens_pos]
  have h := one_visit (show width n < 1 by linarith) n
  have h' := soon_bound h₀ h₁ n
  rw [hw] at h'
  have h'' := mul_le_mul_of_nonneg_left (strip_lower h₀ h₁) (Nat.cast_nonneg (α := ℝ) n)
  rw [show n * (dens * (width n / 2)) = dens * (n * width n)/2 by ring, hw] at h''
  have hsub : {p | missed (scale (width n)) p n = 1} ⊆ slip n ∪ bad (width n) n := by
    intro p hp
    by_cases h : p ∈ bad (width n) n
    · exact Or.inr h
    · exact Or.inl ⟨hp,h⟩
  have ht := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith only [ht,h,h',h'',hb,dens_pos]

lemma slip_eq {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) {n : ℕ} (hn : 0 < n) (he : p ∈ slip n) :
    (bcz^[n] (scale (width n) • p)).1 = scale (width n) * (bcz^[n] p).2 := by
  have hd := delete_visits (width_pos hn).le (lt_of_le_of_lt (width_small hn)
    (by norm_num)) hp he.2
  rw [show missed (scale (width n)) p n = 1 from he.1] at hd
  have e : bcz^[n] (scale (width n) • p) = bcz (bcz^[n-1] (scale (width n) • p)) := by
    rw [← iterate_succ_apply' bcz (n-1),show (n-1).succ = n by omega]
  rw [e,hd]
  rfl

lemma mu_scale {r : ℝ} (hr : 1 ≤ r) (s : Set (ℝ × ℝ)) :
    μ.real ((r • ·) ⁻¹' (s ∩ fareyTriangle)) ≤ μ.real s := by
  have hr' : 0 < r := by linarith
  have hfin : volume (s ∩ fareyTriangle) ≠ ∞ :=
    ne_top_of_le_ne_top vol_fin (measure_mono inter_subset_right)
  rw [mu_real,mu_real s]
  apply mul_le_mul_of_nonneg_left _ dens_pos.le
  have he := Measure.addHaar_preimage_smul (volume : Measure (ℝ × ℝ)) hr'.ne' (s ∩ fareyTriangle)
  have hf : volume ((r • ·) ⁻¹' (s ∩ fareyTriangle)) ≠ ∞ := by
    rw [he]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine (measureReal_mono inter_subset_left hf).trans ?_
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (inv_le_one_of_one_le₀ (one_le_pow₀ hr))

lemma rescaled_mem {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) {n : ℕ} (hn : 0 < n) (he : p ∈ slip n) :
    scale (width n) • p ∈ fareyTriangle := by
  have hw := (width_small hn).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hr := scale_ge (width_pos hn).le hw
  have a : scale (width n)*p.1 ≤ 1 :=
    le_of_not_gt fun h => he.2 (.inr (.inl (.inl ((over_iff hw).mp h))))
  have b : scale (width n)*p.2 ≤ 1 :=
    le_of_not_gt fun h => he.2 (.inr (.inl (.inr ((over_iff hw).mp h))))
  have c : 0 < scale (width n) := by linarith
  exact ⟨mul_pos c hp.1, a, mul_pos c hp.2.2.1,b,
    show 1 < scale (width n)*p.1 + scale (width n)*p.2 by
      nlinarith [hp.2.2.2.2]⟩

def cut (u v : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 ≤ u ∧ v < p.2) ∨ (p.2 ≤ u ∧ v < p.1)}

lemma cut_meas (u v : ℝ) : MeasurableSet (cut u v) :=
  ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)).union
  ((measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_lt measurable_const measurable_fst))

lemma slip_cut {n : ℕ → ℕ} (hn : StrictMono n)
    (hr : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      Tendsto (fun k => μ ((bcz^[n k] ⁻¹' A) ∆ A)) atTop (𝓝 0))
    (u v : ℝ) (hu : u < v) :
    Tendsto (fun k => μ.real (slip (n k) ∩ cut u v)) atTop (𝓝 0) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic v
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic v
  let C : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic u
  let err := fun k (S : Set (ℝ × ℝ)) => (bcz^[n k] ⁻¹' S) ∆ S
  have ht (S : Set (ℝ × ℝ)) (hs : MeasurableSet S) :
      Tendsto (fun k => μ.real (err k S)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr (hr S hs)
  have hlim := (ht A (measurable_fst measurableSet_Iic)).add
    ((ht B (measurable_snd measurableSet_Iic)).add (ht C (measurable_snd measurableSet_Iic)))
  simp only [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (.of_forall fun _ => measureReal_nonneg) ?_
  have hu' : Tendsto (fun k => scale (width (n k))*u) atTop (𝓝 u) := by
    simpa only [one_mul,comp_apply] using (scale_lim.comp hn.tendsto_atTop).mul_const u
  filter_upwards [hu'.eventually (gt_mem_nhds hu), hn.tendsto_atTop.eventually
    (eventually_gt_atTop 0)] with k hk hk'
  let r := scale (width (n k))
  have h1 : 1 ≤ r := scale_ge (width_pos hk').le ((width_small hk').trans_lt (by norm_num))
  have h2 : 0 < r := by linarith
  have hsub : (slip (n k) ∩ cut u v : Set (ℝ × ℝ)) ≤ᵐ[μ]
      ((r • ·) ⁻¹' (err k A ∩ fareyTriangle) ∪ (err k B ∪ err k C) : Set (ℝ × ℝ)) := by
    filter_upwards [supported] with p hp
    rintro ⟨he,h⟩
    have eq : (bcz^[n k] (r • p)).1 = r * (bcz^[n k] p).2 := slip_eq hp hk' he
    have hm : r • p ∈ fareyTriangle := rescaled_mem hp hk' he
    have h₃ (a : ℝ) (ha : a ≤ u) : r*a ≤ v := (mul_le_mul_of_nonneg_left ha h2.le).trans hk.le
    have h₄ (a : ℝ) (ha : v < a) (ha' : 0 < a) : ¬ r*a ≤ v :=
      not_le.mpr (ha.trans_le (le_mul_of_one_le_left ha'.le h1))
    rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · by_cases hs : (bcz^[n k] p).2 ≤ v
      · exact Or.inr (Or.inl (mem_symmDiff.mpr (.inl ⟨hs,not_le.mpr hy⟩)))
      apply Or.inl
      refine ⟨mem_symmDiff.mpr (.inr ⟨h₃ _ hx,?_⟩),hm⟩
      change ¬ (bcz^[n k] (r • p)).1 ≤ v
      rw [eq]
      exact h₄ _ (lt_of_not_ge hs) (into.iterate _ hp).2.2.1
    · by_cases hs : (bcz^[n k] p).2 ≤ u
      · left
        refine ⟨mem_symmDiff.mpr (.inl ⟨?_,h₄ _ hx hp.1⟩),hm⟩
        change (bcz^[n k] (r • p)).1 ≤ v
        rw [eq]
        exact h₃ _ hs
      exact Or.inr (Or.inr (mem_symmDiff.mpr (.inr ⟨hy,hs⟩)))
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add (mu_scale h1 _) (measureReal_union_le _ _)))

lemma off_diag : ∀ᵐ p ∂μ, p.1 ≠ p.2 := by
  have h : volume {p : (ℝ × ℝ) | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null
      (measurableSet_eq_fun measurable_fst measurable_snd)]
    filter_upwards with a
    change volume {b : ℝ | a = b} = 0
    simp
  rw [μ]
  exact Measure.ae_smul_measure (ae_restrict_of_ae (ae_iff.mpr (by simpa using h))) _

abbrev Cuts := {q : ℚ × ℚ // q.1 < q.2}
def zone (q : Cuts) := cut q.val.1 q.val.2

lemma cut_cover : ∀ᵐ p ∂μ, ∃ q : Cuts, p ∈ zone q := by
  filter_upwards [off_diag] with p hp
  rcases lt_or_gt_of_ne hp with h|h
  · obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
    exact ⟨⟨(a,b),by dsimp; exact_mod_cast hb⟩,.inl ⟨ha.le,hb'⟩⟩
  · obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
    exact ⟨⟨(a,b),by dsimp; exact_mod_cast hb⟩,.inr ⟨ha.le,hb'⟩⟩

theorem notRigid : ¬ IsRigid bcz μ := by
  rintro ⟨n,hn,hr⟩
  let R := fun F : Finset Cuts => (⋃ q ∈ F, zone q)ᶜ
  have mR (F : Finset Cuts) : MeasurableSet (R F) :=
    (MeasurableSet.biUnion (Finset.countable_toSet F) (fun q _ => cut_meas _ _)).compl
  have ha : Antitone R := by
    intro i j h
    apply compl_subset_compl.mpr
    intro p hp
    obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp hp
    exact mem_biUnion (h hq) hq'
  have he : μ (⋂ F, R F) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [cut_cover] with p hp
    obtain ⟨q,hq⟩ := hp
    exact fun h => mem_iInter.mp h {q} (mem_biUnion (Finset.mem_singleton_self _) hq)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun F => (mR F).nullMeasurableSet)
    ha ⟨∅,measure_ne_top _ _⟩
  rw [he] at ht
  have hlim : Tendsto (fun F => μ.real (R F)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr ht
  obtain ⟨F,hF⟩ := (hlim.eventually (gt_mem_nhds
    (show 0 < dens/40000000 by exact div_pos dens_pos (by norm_num)))).exists
  have hs : Tendsto (fun k => ∑ q ∈ F, μ.real (slip (n k) ∩ zone q)) atTop (𝓝 0) := by
    simpa only [zone,Finset.sum_const_zero] using tendsto_finsetSum F (fun q _ =>
      slip_cut hn hr (q.val.1:ℝ) (q.val.2:ℝ) (by exact_mod_cast q.property))
  obtain ⟨k,hk,hk'⟩ := ((hs.eventually (gt_mem_nhds
    (show 0 < dens/40000000 by exact div_pos dens_pos (by norm_num)))).and
    (hn.tendsto_atTop.eventually (eventually_ge_atTop 1000))).exists
  have hsub : slip (n k) ⊆ R F ∪ ⋃ q ∈ F, (slip (n k) ∩ zone q) := by
    intro p hp
    by_cases h : p ∈ R F
    · exact .inl h
    have hm : p ∈ ⋃ q ∈ F, zone q := not_not.mp h
    obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp hm
    exact .inr (mem_biUnion hq ⟨hp,hq'⟩)
  have h := (slip_lower hk').trans ((measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))))
  linarith only [h,hF,hk]

/- 沿轨道的两行整数系数构成行列式为一的矩阵。 -/
structure Frame (x y : (ℝ × ℝ)) (q m v u : ℤ) : Prop where
  fst : y.1 = (q:ℝ)*x.2 - (m:ℝ)*x.1
  snd : y.2 = (v:ℝ)*x.2 - (u:ℝ)*x.1
  det : q*u - m*v = 1

lemma frames {x : (ℝ × ℝ)} (hx : x ∈ fareyTriangle) (j : ℕ) :
    ∃ q m v u : ℤ, Frame x (bcz^[j] x) q m v u ∧
      (q:ℝ) = x.1 * (bcz^[j] x).1 * clock x j ∧
      (v:ℝ) = x.1 * (bcz^[j] x).2 * clock x (j+1) := by
  induction j with
  | zero =>
    refine ⟨0,-1,1,0,⟨by simp,by simp,by norm_num⟩,by simp [clock],?_⟩
    simp [clock,roof]; field_simp [hx.1.ne',hx.2.2.1.ne']
  | succ j ih =>
    obtain ⟨q,m,v,u,h,hq,hv⟩ := ih
    let z := bcz^[j] x
    have hz : z ∈ fareyTriangle := into.iterate j hx
    have ha : z.1 ≠ 0 := hz.1.ne'
    have hb : z.2 ≠ 0 := hz.2.2.1.ne'
    have hc : (bcz z).2 ≠ 0 := (into hz).2.2.1.ne'
    have hd : (bcz z).2 = (digit z : ℝ)*z.2 - z.1 := rfl
    rw [clock_succ x (j+1), iterate_succ_apply' bcz j x]
    refine ⟨v,u,digit z*v-q,digit z*u-m,⟨h.snd,?_,?_⟩,hv,?_⟩
    · push_cast
      rw [hd]
      have h₁ : z.1 = _ := h.fst
      have h₂ : z.2 = _ := h.snd
      rw [h₁,h₂]
      ring
    · linarith [h.det]
    · push_cast
      rw [hq,hv,clock_succ]
      change (digit z : ℝ) * (x.1*z.2*(clock x j + 1/(z.1*z.2))) - x.1*z.1*clock x j =
        x.1*(bcz z).2*(clock x j + 1/(z.1*z.2) + 1/(z.2*(bcz z).2))
      field_simp
      rw [hd]
      ring

/- 反向构造轨道。每步将剩余时间至少减少一，零时刻由行列式条件确定第二坐标。 -/
lemma frame_reached {x y : (ℝ × ℝ)} (hx : x ∈ fareyTriangle) (hy : y ∈ fareyTriangle)
    {q m v u : ℤ} (h : Frame x y q m v u) (hq : 0 ≤ q) (N : ℕ)
    (hn : (q:ℝ) ≤ N*x.1*y.1) :
    ∃ j ≤ N, bcz^[j] x = y ∧ x.1*y.1*clock x j = (q:ℝ) := by
  induction N using Nat.strong_induction_on generalizing x q m v u with
  | h N ih =>
    have a := hx.1
    have b := hx.2.2.1
    have c := hy.1
    rcases hq.eq_or_lt with hq | hq
    · subst q
      have hf := h.fst
      have hd := h.det
      simp only [Int.cast_zero,zero_mul,zero_sub] at hf hd
      have hm : (m:ℝ) < 0 := by
        by_contra! he
        linarith [mul_nonneg he a.le]
      have hm' : m < 0 := by exact_mod_cast hm
      have hv : 0 < v := by
        by_contra! hh
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hm'.le hh]
      have em : m = -1 := by nlinarith
      rw [em] at hd
      have ev : v = 1 := by linarith
      rw [em,Int.cast_neg,Int.cast_one,neg_one_mul,neg_neg] at hf
      have hs := h.snd
      rw [ev,Int.cast_one,one_mul] at hs
      have eu : u = 0 := by
        rcases lt_trichotomy u 0 with hu|hu|hu
        · have h₁ : (u:ℝ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
          nlinarith [hx.2.2.2.2,hy.2.2.2.1]
        · exact hu
        · have h₁ : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
          nlinarith [hx.2.2.2.1,hy.2.2.2.2]
      refine ⟨0,Nat.zero_le _,Prod.ext hf.symm ?_,by simp [clock]⟩
      simpa [eu] using hs.symm
    have h1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hN : 0 < N := Nat.pos_of_ne_zero fun hzero => by
      rw [hzero,Nat.cast_zero,zero_mul,zero_mul] at hn
      linarith
    have hm : 0 ≤ m := by
      by_contra! hneg
      have hh : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith [h.fst,hx.2.2.2.2,hy.2.1]
    have hh : Frame (bcz x) y m (digit x*m-q) u (digit x*u-v) := by
      constructor
      · change y.1 = (m:ℝ)*((digit x:ℝ)*x.2-x.1) - ((digit x*m-q:ℤ):ℝ)*x.2
        push_cast; rw [h.fst]; ring
      · change y.2 = (u:ℝ)*((digit x:ℝ)*x.2-x.1) - ((digit x*u-v:ℤ):ℝ)*x.2
        push_cast; rw [h.snd]; ring
      · linarith [h.det]
    have hstep : (m:ℝ) ≤ ((N-1:ℕ):ℝ)*(bcz x).1*y.1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
      change _ ≤ ((N:ℝ)-1)*x.2*y.1
      apply le_of_mul_le_mul_left _ a
      have h₁ : x.1*x.2 ≤ 1 := mul_le_one₀ hx.2.1 b.le hx.2.2.2.1
      linarith only [mul_le_mul_of_nonneg_left hn b.le,h.fst,mul_le_mul_of_nonneg_right h₁ c.le]
    obtain ⟨j,hj,he,heq⟩ := ih (N-1) (by omega) (into hx) hh hm hstep
    refine ⟨j+1,by omega,by rwa [iterate_succ_apply],?_⟩
    have hu : (q:ℝ) = x.1*y.1*clock x (j+1) := by
      have h' : (m:ℝ) = x.2*y.1*clock (bcz x) j := by
        exact heq.symm
      rw [show clock x (j+1) = roof x + clock (bcz x) j by
        simp [clock,Finset.sum_range_succ', iterate_succ_apply,add_comm]]
      rw [roof]
      field_simp
      linarith only [congrArg (x.1 * ·) h', h.fst]
    exact hu.symm

lemma clock_meas (n : ℕ) : Measurable (fun p => clock p n) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (show Measurable roof by unfold roof; fun_prop).comp (measT.iterate i)

lemma clock_strict {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) : StrictMono (clock p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [clock_succ]
  exact lt_add_of_pos_right _ (one_div_pos.mpr
    (mul_pos (into.iterate j hp).1 (into.iterate j hp).2.2.1))

noncomputable def affine (c b : ℝ) (p : (ℝ × ℝ)) : (ℝ × ℝ) := (p.1, c*p.2 + b*p.1)
lemma aff_meas (c b : ℝ) : Measurable (affine c b) := by unfold affine; fun_prop

lemma aff_le {c : ℝ} (hc : 1 ≤ c) (b : ℝ) {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (ho : S ⊆ fareyTriangle) :
    μ (affine c b ⁻¹' S) ≤ μ S := by
  have hc' : 0 < c := by linarith
  let r := ENNReal.ofReal |c⁻¹|
  have hmp : MeasurePreserving (affine c b) volume (r • volume) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_smul_right]
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun a y : ℝ => c*y+b*a) (by unfold uncurry; fun_prop) ?_
    filter_upwards with a
    have e : (volume : Measure ℝ).map (fun y => c*y) = r • volume := by
      simpa [r, smul_eq_mul] using Measure.map_addHaar_smul (volume : Measure ℝ) hc'.ne'
    rw [show (fun y => c*y+b*a) = (· + b*a) ∘ (fun y => c*y) by rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), e, Measure.map_smul,
        (measurePreserving_add_right volume _).map_eq]
  rw [μ,Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply hs,
    inter_eq_left.mpr ho,Measure.restrict_apply (hmp.measurable hs)]
  simp only [smul_eq_mul]
  apply mul_le_mul_right
  refine (measure_mono inter_subset_left).trans ?_
  rw [hmp.measure_preimage hs.nullMeasurableSet,Measure.smul_apply,smul_eq_mul]
  apply mul_le_of_le_one_left'
  simpa [r,abs_of_pos (inv_pos.mpr hc')] using
    ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hc)

noncomputable def perturb (c : ℝ) (j : ℕ) (p : (ℝ × ℝ)) : (ℝ × ℝ) :=
  (p.1, p.2 + (c-1)/(p.1 * clock p j))

lemma perturb_meas (c : ℝ) (j : ℕ) : Measurable (perturb c j) :=
  measurable_fst.prodMk (measurable_snd.add
    (measurable_const.div (measurable_fst.mul (clock_meas j))))

lemma perturb_dist {x : (ℝ × ℝ)} {c : ℝ} {j : ℕ} (hc : 1 ≤ c) (hx : x ∈ fareyTriangle) (_hj : 0 < j) :
    dist (perturb c j x) x = (c-1)/(x.1 * clock x j) := by
  have hp : 0 ≤ (c-1)/(x.1*clock x j) := div_nonneg (by linarith)
    (mul_nonneg hx.1.le ((Nat.cast_nonneg j).trans (clock_lb hx _)))
  simp only [perturb,Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hp,max_eq_right hp]

lemma perturbed_end {x : (ℝ × ℝ)} {c : ℝ} {j : ℕ} (_hc : 1 ≤ c) (hx : x ∈ fareyTriangle) (hj : 0 < j)
    {q m v u : ℤ} (h : Frame x (bcz^[j] x) q m v u)
    (hq : (q:ℝ) = x.1 * (bcz^[j] x).1 * clock x j) :
    Frame (perturb c j x)
      (c*(bcz^[j] x).1, c*(bcz^[j] x).2 + (c-1)/((bcz^[j] x).1 * clock x j)) q m v u := by
  let y := bcz^[j] x
  have a := hx.1
  have b : 0 < y.1 := (into.iterate j hx).1
  have t : 0 < clock x j := lt_of_lt_of_le (by positivity) (clock_lb hx j)
  have hd : (q:ℝ)*u - m*v = 1 := by exact_mod_cast h.det
  have hf : y.1 = _ := h.fst
  have hs : y.2 = _ := h.snd
  change (q:ℝ) = x.1*y.1*clock x j at hq
  have hdet : (v:ℝ)*y.1 - q*y.2 = x.1 := by
    rw [hf,hs]
    linarith only [congrArg (x.1 * ·) hd]
  constructor
  · change c*y.1 = (q:ℝ)*(x.2+(c-1)/(x.1*clock x j)) - m*x.1
    rw [mul_add,add_sub_right_comm,← hf,hq]
    field_simp
    ring
  · change c*y.2 + (c-1)/(y.1*clock x j) = (v:ℝ)*(x.2+(c-1)/(x.1*clock x j)) - u*x.1
    rw [mul_add,add_sub_right_comm,← hs]
    rw [hq] at hdet
    field_simp
    linarith only [congrArg ((c-1) * ·) hdet]
  · exact h.det

lemma perturb_affine {x : (ℝ × ℝ)} (hx : x ∈ fareyTriangle) {j : ℕ} (hj : 0 < j) (c : ℝ) :
    ∃ b ∈ Set.range (fun z : ℤ × ℤ => (1-c)*(z.1:ℝ)/z.2),
      affine c b x = perturb c j x := by
  obtain ⟨q,m,v,u,h,hq,_⟩ := frames hx j
  refine ⟨_,⟨(m,q),rfl⟩, Prod.ext rfl ?_⟩
  have ha := hx.1
  have hb := (into.iterate j hx).1
  have ht : 0 < clock x j := lt_of_lt_of_le (by positivity) (clock_lb hx j)
  have hq' : 0 < (q:ℝ) := by rw [hq]; positivity
  change c*x.2 + ((1-c)*(m:ℝ)/q)*x.1 = x.2 + (c-1)/(x.1*clock x j)
  have e : (c-1)/(x.1*clock x j) = (c-1)*(bcz^[j] x).1/q := by
    rw [hq]
    field_simp
  rw [e,h.fst]
  field_simp
  ring

lemma perturb_bound {c : ℝ} (hc : 1 ≤ c) {j : ℕ} (hj : 0 < j)
    (k : ℕ) {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (ho : S ⊆ fareyTriangle) :
    μ.real {x | x ∈ fareyTriangle ∧ perturb c j x ∈ S ∧
      perturb c⁻¹ k (perturb c j x) = x} ≤ μ.real S := by
  let I := Set.range (fun z : ℤ × ℤ => (1-c)*(z.1:ℝ)/z.2)
  have : Countable I := (countable_range _).to_subtype
  let D := fun b : I => S ∩ {z | affine c b (perturb c⁻¹ k z) = z}
  have hm (b : I) : MeasurableSet (D b) := hs.inter
    (measurableSet_eq_fun ((aff_meas c b).comp (perturb_meas c⁻¹ k)) measurable_id)
  have hd : Pairwise (Disjoint on D) := by
    intro b d h
    apply disjoint_left.mpr
    intro z hz hz'
    have hb : affine c b (perturb c⁻¹ k z) = z := hz.2
    have hd' : affine c d (perturb c⁻¹ k z) = z := hz'.2
    have e := congrArg Prod.snd (hb.trans hd'.symm)
    change c*(perturb c⁻¹ k z).2 + (b:ℝ)*z.1 =
      c*(perturb c⁻¹ k z).2 + (d:ℝ)*z.1 at e
    exact h (Subtype.ext (mul_right_cancel₀ (ho hz.1).1.ne' (add_left_cancel e)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have hu : {x | x ∈ fareyTriangle ∧ perturb c j x ∈ S ∧ perturb c⁻¹ k (perturb c j x) = x}
      ⊆ ⋃ b : I, affine c b ⁻¹' D b := by
    rintro x ⟨hx,h1,h2⟩
    obtain ⟨b,hb,e⟩ := perturb_affine hx hj c
    refine mem_iUnion.mpr ⟨⟨b,hb⟩,?_⟩
    change affine c b x ∈ S ∧ affine c b (perturb c⁻¹ k (affine c b x)) = affine c b x
    rw [e,h2,e]
    exact ⟨h1,rfl⟩
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum (fun b : I => aff_le hc b.val (hm b)
    (inter_subset_left.trans ho))).trans ?_
  rw [← measure_iUnion hd hm]
  exact measure_mono (iUnion_subset fun _ => inter_subset_left)

def packet (c : ℝ) (S : Set (ℝ × ℝ)) (j k : ℕ) : Set (ℝ × ℝ) :=
  S ∩ {z | perturb c⁻¹ k z ∈ fareyTriangle ∧ clock (perturb c⁻¹ k z) j = c*clock z k}

lemma packet_meas (c : ℝ) {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (j k : ℕ) :
    MeasurableSet (packet c S j k) :=
  hs.inter (((perturb_meas _ _) triangle_meas).inter
    (measurableSet_eq_fun ((clock_meas j).comp (perturb_meas _ _))
      (measurable_const.mul (clock_meas _))))

lemma packet_sum (c : ℝ) {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (J : Finset ℕ) (k : ℕ) :
    (∑ j ∈ J, μ.real (packet c S j k)) ≤ μ.real S := by
  have hd : (↑J : Set ℕ).PairwiseDisjoint (fun j => packet c S j k) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun p hi hj => h ((clock_strict hi.2.1).injective
      (hi.2.2.trans hj.2.2.symm))
  rw [← measureReal_biUnion_finset hd (fun j _ => packet_meas c hs j k)]
  exact measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_left)

noncomputable def endpoint (c t : ℝ) (y : (ℝ × ℝ)) : (ℝ × ℝ) :=
  (c*y.1, c*y.2 + (c-1)/(y.1*t))

lemma perturb_reached {x : (ℝ × ℝ)} {c : ℝ} {j N : ℕ} (hc : 1 ≤ c) (hx : x ∈ fareyTriangle)
    (hj : 0 < j) (ht : clock x j ≤ N) (hx' : perturb c j x ∈ fareyTriangle)
    (hy' : endpoint c (clock x j) (bcz^[j] x) ∈ fareyTriangle) :
    ∃ k ≤ N, bcz^[k] (perturb c j x) = endpoint c (clock x j) (bcz^[j] x) ∧
      perturb c⁻¹ k (perturb c j x) = x ∧ clock x j = c*clock (perturb c j x) k := by
  obtain ⟨q,m,v,u,h,hq,_⟩ := frames hx j
  have a := hx.1
  have b := (into.iterate j hx).1
  have ct : 0 < clock x j := lt_of_lt_of_le (by positivity) (clock_lb hx j)
  have hq' : 0 ≤ q := by
    have : 0 < (q:ℝ) := by rw [hq]; positivity
    exact_mod_cast this.le
  have hc' : 0 < c := by linarith
  have h1 : (q:ℝ) ≤ (N:ℝ)*(perturb c j x).1*(endpoint c (clock x j) (bcz^[j] x)).1 := by
    change (q:ℝ) ≤ (N:ℝ)*x.1*(c*(bcz^[j] x).1)
    rw [hq]
    calc
      _ ≤ x.1*(bcz^[j] x).1*(N*c) := by apply mul_le_mul_of_nonneg_left _ (mul_pos a b).le; exact ht.trans (le_mul_of_one_le_right (by positivity) hc)
      _ = _ := by ring
  obtain ⟨k,hk,he,hk'⟩ := frame_reached hx' hy' (perturbed_end hc hx hj h hq) hq' N h1
  have hm : clock x j = c * clock (perturb c j x) k := by
    apply mul_left_cancel₀ (mul_pos a b).ne'
    change x.1 * (c*(bcz^[j] x).1) * clock (perturb c j x) k = (q:ℝ) at hk'
    linarith only [hk',hq]
  refine ⟨k,hk,he,?_,hm⟩
  have hk₀ : 0 < clock (perturb c j x) k := pos_of_mul_pos_right (hm ▸ ct) hc'.le
  refine Prod.ext rfl ?_
  change x.2 + (c-1)/(x.1*clock x j) +
    (c⁻¹-1)/(x.1*clock (perturb c j x) k) = x.2
  rw [hm]
  field_simp
  ring

lemma packing {c : ℝ} (hc : 1 ≤ c) (J : Finset ℕ) (hj : ∀ j ∈ J, 0 < j)
    (N : ℕ) (A S : ℕ → Set (ℝ × ℝ)) (hs : ∀ k, MeasurableSet (S k)) (ho : ∀ k, S k ⊆ fareyTriangle)
    (hp : ∀ j ∈ J, ∀ x ∈ A j, x ∈ fareyTriangle ∧ clock x j ≤ N ∧ perturb c j x ∈ fareyTriangle ∧
        endpoint c (clock x j) (bcz^[j] x) ∈ fareyTriangle ∧
        ∀ k ≤ N, bcz^[k] (perturb c j x) = endpoint c (clock x j) (bcz^[j] x) →
          perturb c j x ∈ S k) :
    (∑ j ∈ J, μ.real (A j)) ≤ ∑ k ∈ Finset.range (N+1), μ.real (S k) := by
  let D := fun j k => {x | x ∈ fareyTriangle ∧ perturb c j x ∈ packet c (S k) j k ∧
    perturb c⁻¹ k (perturb c j x) = x}
  have h (j : ℕ) (hJ : j ∈ J) : A j ⊆ ⋃ k ∈ Finset.range (N+1), D j k := by
    intro x hA
    obtain ⟨hx,ht,hx',hy',hS⟩ := hp j hJ x hA
    obtain ⟨k,hk,he,hf,hg⟩ := perturb_reached hc hx (hj j hJ) ht hx' hy'
    refine mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) ?_
    refine ⟨hx,⟨hS k hk he,?_,?_⟩,hf⟩
    · rwa [hf]
    · rwa [hf]
  calc
    _ ≤ ∑ j ∈ J, ∑ k ∈ Finset.range (N+1), μ.real (packet c (S k) j k) := by
      apply Finset.sum_le_sum
      intro j hJ
      refine (measureReal_mono (h j hJ) (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
      exact Finset.sum_le_sum fun k _ => perturb_bound hc (hj j hJ) k
        (packet_meas _ (hs k) _ _) (inter_subset_left.trans (ho k))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => packet_sum c (hs k) J k

lemma clock_int (j : ℕ) :
    Integrable (fun x => clock x j) μ ∧
    (∫ x, clock x j ∂μ) ≤ j*(20000 + dens/5000) := by
  have rh : Integrable roof μ := by
    refine ((integrable_const (20000:ℝ)).add excess_int).mono' ((show Measurable roof by unfold roof; fun_prop).aestronglyMeasurable) ?_
    filter_upwards [supported] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < roof p from
      one_div_pos.mpr (mul_pos hp.1 hp.2.2.1))]
    exact roof_bound hp
  have h : (∫ x, roof x ∂μ) ≤ 20000 + dens/5000 := by
    have hm := integral_mono_ae rh ((integrable_const (20000:ℝ)).add excess_int)
      (supported.mono fun p hp => roof_bound hp)
    simp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const _) excess_int,integral_const,probReal_univ,one_smul] at hm
    exact hm.trans (add_le_add le_rfl excess_bound)
  have f (i : ℕ) : Integrable (fun x => roof (bcz^[i] x)) μ :=
    (preserves.iterate i).integrable_comp_of_integrable rh
  refine ⟨integrable_finsetSum _ fun i _ => f i, ?_⟩
  unfold clock
  rw [integral_finsetSum _ (fun i _ => f i)]
  calc
    _ ≤ ∑ _i ∈ Finset.range j, (20000 + dens/5000) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← integral_map (measT.iterate i).aemeasurable
        (by rw [(preserves.iterate i).map_eq]; exact rh.1), (preserves.iterate i).map_eq]
      exact h
    _ = _ := by simp [mul_add]

def core : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 1 < p.1+p.2}

lemma core_open : IsOpen core :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))))

lemma core_sub : core ⊆ fareyTriangle := fun _ h =>
  ⟨h.1,h.2.1.le,h.2.2.1,h.2.2.2.1.le,h.2.2.2.2⟩

lemma core_ae : ∀ᵐ x ∂μ, x ∈ core := by
  have e : ∀ᵐ x ∂μ, x.1 ≠ 1 := by
    have h : volume {p : (ℝ × ℝ) | p.1 = 1} = 0 := by
      rw [show {p : (ℝ × ℝ) | p.1 = 1} = ({1} : Set ℝ) ×ˢ (univ : Set ℝ) by ext; simp,
        Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
    rw [μ]
    exact Measure.ae_smul_measure (ae_restrict_of_ae (ae_iff.mpr (by simpa using h))) _
  filter_upwards [supported,e,preserves.quasiMeasurePreserving.ae e] with x hx hx₁ hx₂
  exact ⟨hx.1,lt_of_le_of_ne hx.2.1 hx₁,hx.2.2.1,lt_of_le_of_ne hx.2.2.2.1 hx₂,hx.2.2.2.2⟩

lemma safe_sets {E : Set (ℝ × ℝ)} (he : MeasurableSet E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K S : Set (ℝ × ℝ), MeasurableSet K ∧ MeasurableSet S ∧ K ⊆ E ∧ K ⊆ fareyTriangle ∧
      μ.real (E \ K) < a ∧ μ.real S < b ∧
      ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, d ≤ p.1 ∧ ∀ z, dist z p < d → z ∈ fareyTriangle ∧ (z ∈ E ∨ z ∈ S) := by
  obtain ⟨K,hk,hc,hk'⟩ := (he.inter core_open.measurableSet).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr ha).ne'
  obtain ⟨U,hs,ho,_,hs'⟩ := he.exists_isOpen_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr hb).ne'
  obtain ⟨d,hd,hd'⟩ := hc.exists_thickening_subset_open (ho.inter core_open)
    (fun _ h => ⟨hs (hk h).1,(hk h).2⟩)
  refine ⟨K,U \ E,hc.measurableSet,ho.measurableSet.diff he, hk.trans inter_subset_left,
    (hk.trans inter_subset_right).trans core_sub,?_,?_,d,hd,?_⟩
  · rw [measureReal_congr (show (E \ K : Set (ℝ × ℝ)) =ᵐ[μ] ((E ∩ core) \ K : Set (ℝ × ℝ)) from
      core_ae.mono fun p hp => propext ⟨fun h => ⟨⟨h.1,hp⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩)]
    simpa only [measureReal_def, ENNReal.toReal_ofReal ha.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hk'
  · simpa only [measureReal_def, ENNReal.toReal_ofReal hb.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hs'
  intro p hp
  have h (z : (ℝ × ℝ)) (hz : dist z p < d) : z ∈ U ∩ core :=
    hd' (Metric.mem_thickening_iff.mpr ⟨p,hp,hz⟩)
  constructor
  · by_contra! h'
    have ht : dist ((0:ℝ),p.2) p < d := by
      have h0 := (hk hp).2.1
      simpa [Prod.dist_eq,abs_of_pos h0,hd,h0.le] using h'
    exact lt_irrefl (0:ℝ) (h _ ht).2.1
  · intro z hz
    refine ⟨core_sub (h z hz).2,?_⟩
    by_cases h' : z ∈ E
    · exact Or.inl h'
    · exact Or.inr ⟨(h z hz).1,h'⟩

lemma clock_large {j n L : ℕ} {a : ℝ} (hn : 0 < n) (hj : j ≤ 2*n)
    (_ha : 0 < a) (hl : 2*(20000 + dens/5000) < a*L) :
    μ.real {p | ((L*n:ℕ):ℝ) ≤ clock p j} < a := by
  have h := (mul_meas_ge_le_integral_of_nonneg (f := fun p => clock p j)
    (supported.mono (fun p hp => (Nat.cast_nonneg j).trans (clock_lb hp j)))
    (clock_int j).1 ((L*n:ℕ):ℝ)).trans (clock_int j).2
  have hj' : (j:ℝ) ≤ 2*n := by exact_mod_cast hj
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((L*n:ℕ):ℝ) by positivity)
  refine h.trans_lt ?_
  rw [Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hn),
    mul_le_mul_of_nonneg_right hj' (by linarith [dens_pos] : 0 ≤ 20000 + dens/5000)]

lemma near_shift {c d t a : ℝ} (_hc : 1 ≤ c) (hd : 0 < d) (ha : d ≤ a)
    (ht : 0 < t) (hl : c-1 < d*d*t) :
    (c-1)/(a*t) < d := by
  rw [div_lt_iff₀ (mul_pos (hd.trans_le ha) ht)]
  exact hl.trans_le (by rw [mul_assoc]; gcongr)

lemma iter_mem {E : Set (ℝ × ℝ)} (hi : bcz ⁻¹' E = E) (x : (ℝ × ℝ)) (j : ℕ) :
    bcz^[j] x ∈ E ↔ x ∈ E := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    change bcz^[j] x ∈ bcz ⁻¹' E ↔ _
    rw [hi,ih]

/- 在起点作趋于零的扰动，使终点近似沿射线伸缩。对可达的终点时刻求和控制重数。 -/
lemma radial_null {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E)
    {c : ℝ} (hc : 1 ≤ c) : μ (E ∩ (c • ·) ⁻¹' (Eᶜ ∩ fareyTriangle)) = 0 := by
  let D : Set (ℝ × ℝ) := E ∩ (c • ·) ⁻¹' (Eᶜ ∩ fareyTriangle)
  have md : MeasurableSet D := he.inter ((measurable_const_smul c) (he.compl.inter triangle_meas))
  by_contra ne
  let a := μ.real D / 8
  have ha : 0 < a := div_pos (ENNReal.toReal_pos ne (measure_ne_top μ _)) (by norm_num)
  obtain ⟨L,hL⟩ := exists_nat_gt (2*(20000 + dens/5000)/a)
  have hL' : 2*(20000 + dens/5000) < a*L := by
    rw [mul_comm a]
    exact (div_lt_iff₀ ha).mp hL
  let b : ℝ := a/(L+1:ℝ)
  have hb : 0 < b := div_pos ha (by positivity)
  obtain ⟨K,U,mK,mU,sk,ok,dk,du,d,hd,hk⟩ := safe_sets he ha hb
  obtain ⟨R,V,mR,mV,sr,or',dr,dv,e,hε,hr⟩ := safe_sets he.compl ha hb
  have cpos : 0 < c := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((c-1)/(d*d)) ((c-1)/(e*e/c)))
  have hn' : 0 < n := by
    have hn₀ := lt_of_le_of_lt (le_max_left _ _) hn
    exact Nat.cast_pos.mp ((div_nonneg (sub_nonneg.mpr hc) (mul_pos hd hd).le).trans_lt hn₀)
  let J := Finset.Ico n (2*n)
  have hj : ∀ j ∈ J, 0 < j := fun j hj => hn'.trans_le (Finset.mem_Ico.mp hj).1
  let A := fun j : ℕ => {x : (ℝ × ℝ) | x ∈ K ∧ c • bcz^[j] x ∈ R ∧ clock x j ≤ ((L*n:ℕ):ℝ)}
  let S : ℕ → Set (ℝ × ℝ) := fun k : ℕ => (U ∪ bcz^[k] ⁻¹' V) ∩ fareyTriangle
  have hS (k : ℕ) : μ.real (S k) ≤ 2*b := by
    refine (measureReal_mono (show S k ⊆ U ∪ bcz^[k] ⁻¹' V from inter_subset_left)).trans
      ((measureReal_union_le _ _).trans ?_)
    rw [mu_pre mV]
    linarith
  have hA (j : ℕ) (hJ : j ∈ J) : 5*a ≤ μ.real (A j) := by
    let B := (c • ·) ⁻¹' ((Eᶜ \ R) ∩ fareyTriangle)
    let F := {x | ((L*n:ℕ):ℝ) ≤ clock x j}
    have mB : MeasurableSet B := (measurable_const_smul c) ((he.compl.diff mR).inter triangle_meas)
    have hB : μ.real B < a := (mu_scale hc _).trans_lt dr
    have hF : μ.real F < a := clock_large hn' (Finset.mem_Ico.mp hJ).2.le ha hL'
    have hsub : bcz^[j] ⁻¹' D ⊆ A j ∪ ((E \ K) ∪ (bcz^[j] ⁻¹' B ∪ F)) := by
      rintro x ⟨hx,hz,hz'⟩
      by_cases h : x ∈ K
      · by_cases h' : c • bcz^[j] x ∈ R
        · rcases le_total (clock x j) ((L*n:ℕ):ℝ) with ht|ht
          · exact .inl ⟨h,h',ht⟩
          · exact .inr (.inr (.inr ht))
        · exact .inr (.inr (.inl ⟨⟨hz,h'⟩,hz'⟩))
      · exact .inr (.inl ⟨(iter_mem hi x j).mp hx,h⟩)
    have hu := (measureReal_mono (μ := μ) hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))))
    rw [mu_pre md,mu_pre mB] at hu
    linarith only [hu,hF,hB,dk,show 8*a = μ.real D by unfold a; ring]
  have hpack := packing hc J hj (L*n) A S
    (fun k => (mU.union (measT.iterate k mV)).inter triangle_meas)
    (fun _ => inter_subset_right)
  have hw : (∑ j ∈ J, μ.real (A j)) ≤ ∑ k ∈ Finset.range (L*n+1), μ.real (S k) := by
    apply hpack
    rintro j hJ x ⟨hx,hy,ht⟩
    have hx₁ := (hk x hx).1
    have hy₁ : e ≤ c*(bcz^[j] x).1 := (hr _ hy).1
    have htn : (n:ℝ) ≤ clock x j :=
      (Nat.cast_le.mpr (Finset.mem_Ico.mp hJ).1).trans (clock_lb (ok hx) j)
    have ht₀ := (Nat.cast_pos.mpr hn').trans_le htn
    have hx' := (hk x hx).2 (perturb c j x) (by
      rw [perturb_dist hc (ok hx) (hj j hJ)]
      apply near_shift hc hd hx₁ ht₀
      rw [mul_comm (d*d)]
      exact (div_lt_iff₀ (mul_pos hd hd)).mp ((lt_of_le_of_lt (le_max_left _ _) hn).trans_le htn))
    have hy' := (hr _ hy).2 (endpoint c (clock x j) (bcz^[j] x)) (by
      let y := bcz^[j] x
      have hy₀ : 0 < y.1 := (into.iterate j (ok hx)).1
      have h₀ : 0 ≤ (c-1)/(y.1*clock x j) :=
        div_nonneg (sub_nonneg.mpr hc) (mul_pos hy₀ ht₀).le
      change dist (c*y.1,c*y.2+(c-1)/(y.1*clock x j)) (c*y.1,c*y.2) < e
      rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg h₀,max_eq_right h₀]
      rw [div_lt_iff₀ (mul_pos hy₀ ht₀)]
      have h₀' := (div_lt_iff₀ (div_pos (mul_pos hε hε) cpos)).mp
        ((lt_of_le_of_lt (le_max_right _ _) hn).trans_le htn)
      have hy₂ : e/c ≤ y.1 := (div_le_iff₀ cpos).mpr (by rw [mul_comm]; exact hy₁)
      linarith only [h₀',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy₂ hε.le) ht₀.le,
        show clock x j*(e*e/c) = e*(e/c)*clock x j by ring])
    refine ⟨ok hx,ht,hx'.1,hy'.1,?_⟩
    intro k _ heq
    refine ⟨?_,hx'.1⟩
    rcases hx'.2 with h|h
    · right
      change bcz^[k] (perturb c j x) ∈ V
      rw [heq]
      exact hy'.2.resolve_left (fun hh => hh (heq ▸ (iter_mem hi _ k).mpr h))
    · exact Or.inl h
  have h1 := Finset.sum_le_sum hA
  have h2 := Finset.sum_le_sum (s := Finset.range (L*n+1)) (fun k _ => hS k)
  rw [Finset.sum_const,show J.card = n by simp [J,Nat.card_Ico]; omega,nsmul_eq_mul] at h1
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h2
  push_cast at h2
  have he : b * (L+1:ℝ) = a := div_mul_cancel₀ _ (by positivity)
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  linarith only [h1,hw,h2,congrArg ((n:ℝ)*·) he,mul_le_mul_of_nonneg_right h₀ hb.le,
    mul_pos ha (Nat.cast_pos.mpr hn' : (0:ℝ)<n)]

def cone (E : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x | ∃ r : ℚ, 0 < r ∧ (r:ℝ) • x ∈ E ∩ fareyTriangle}

lemma cone_meas {E : Set (ℝ × ℝ)} (he : MeasurableSet E) : MeasurableSet (cone E) := by
  rw [show cone E = ⋃ r : {q : ℚ // 0 < q}, ((r.val:ℝ) • ·) ⁻¹' (E ∩ fareyTriangle) by
    ext x; simp [cone,and_left_comm]]
  exact MeasurableSet.iUnion fun _ => (measurable_const_smul _) (he.inter triangle_meas)

lemma cone_scale (E : Set (ℝ × ℝ)) (x : (ℝ × ℝ)) {r : ℚ} (hr : 0 < r) :
    (r:ℝ) • x ∈ cone E ↔ x ∈ cone E := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s*r,mul_pos hs hr,by rw [Rat.cast_mul, mul_smul]; exact h⟩
  · rintro ⟨s,hs,h⟩
    refine ⟨s/r,div_pos hs hr,?_⟩
    rw [← mul_smul,← Rat.cast_mul,div_mul_cancel₀ _ hr.ne']
    exact h

lemma radial_ae {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E)
    {c : ℝ} (hc : 1 ≤ c) : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ fareyTriangle → c • x ∈ fareyTriangle →
      (x ∈ E ↔ c • x ∈ E) := by
  have hr : ∀ᵐ x ∂μ, x ∉ E ∩ (c • ·) ⁻¹' (Eᶜ ∩ fareyTriangle) :=
    measure_eq_zero_iff_ae_notMem.mp (radial_null he hi hc)
  have hl : ∀ᵐ x ∂μ, x ∉ Eᶜ ∩ (c • ·) ⁻¹' (Eᶜᶜ ∩ fareyTriangle) :=
    measure_eq_zero_iff_ae_notMem.mp (radial_null he.compl (by rw [preimage_compl,hi]) hc)
  apply (ae_restrict_iff' triangle_meas).mp
  have heq : ae μ = ae (volume.restrict fareyTriangle) := by
    ext U
    change (μ Uᶜ = 0 ↔ volume.restrict fareyTriangle Uᶜ = 0)
    rw [μ,Measure.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right (ENNReal.inv_ne_zero.mpr vol_fin)]
  rw [← heq]
  filter_upwards [hr,hl] with x hr hl
  intro hx
  exact ⟨fun h => Classical.byContradiction fun h' => hr ⟨h,h',hx⟩,
    fun h => Classical.byContradiction fun h' => hl ⟨h',not_not.mpr h,hx⟩⟩

lemma cone_ae {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ fareyTriangle → (x ∈ cone E ↔ x ∈ E) := by
  have h (r : ℚ) : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), 0 < r → x ∈ fareyTriangle → (r:ℝ) • x ∈ fareyTriangle →
      (x ∈ E ↔ (r:ℝ) • x ∈ E) := by
    by_cases h₀ : 0 < r
    · have hr : 0 < (r:ℝ) := by exact_mod_cast h₀
      rcases le_total 1 (r:ℝ) with h|h
      · filter_upwards [radial_ae he hi h] with x hx using fun _ => hx
      · have ht := radial_ae he hi ((one_le_inv₀ hr).mpr h)
        filter_upwards [(Measure.quasiMeasurePreserving_smul volume hr.ne').ae ht] with x hx
        intro _ h₁ h₂
        simpa only [inv_smul_smul₀ hr.ne'] using
          (hx h₂ (by rwa [inv_smul_smul₀ hr.ne'])).symm
    · exact Eventually.of_forall fun _ h => (h₀ h).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hfareyTriangle
  constructor
  · rintro ⟨r,hr,hs,ho⟩
    exact (hx r hr hfareyTriangle ho).mpr hs
  · intro h
    exact ⟨1,one_pos,by simpa using And.intro h hfareyTriangle⟩

lemma agree_ray {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∀ r : ℚ, 0 < r → (r:ℝ) • x ∈ fareyTriangle →
      (x ∈ cone E ↔ (r:ℝ) • x ∈ E) := by
  apply ae_all_iff.mpr
  intro r
  by_cases h : 0 < r
  · have hr : 0 < (r:ℝ) := by exact_mod_cast h
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume hr.ne').ae
      (cone_ae he hi)] with x hx
    intro _ ho
    exact (cone_scale E x h).symm.trans (hx ho)
  · exact Eventually.of_forall fun _ hr => (h hr).elim

def lower (x : (ℝ × ℝ)) : (ℝ × ℝ) := (x.1,x.2+x.1)
def upper (x : (ℝ × ℝ)) : (ℝ × ℝ) := (x.1+x.2,x.2)
lemma lower_mp : MeasurePreserving lower volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_prod_add_right volume volume

lemma upper_mp : MeasurePreserving upper volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_add_prod volume volume

lemma swap_mp : MeasurePreserving (Prod.swap : (ℝ × ℝ) → (ℝ × ℝ)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

def back (k : ℤ) (p : (ℝ × ℝ)) : (ℝ × ℝ) := ((k:ℝ)*p.1-p.2,p.1)

lemma back_mp (k : ℤ) : MeasurePreserving (back k) volume volume :=
  swap_mp.comp ((linear_branch k).comp swap_mp)

lemma ae_irrat : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), Irrational (p.2 / p.1) := by
  have h (r : ℚ) : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (r:ℝ) ≠ p.2/p.1 := by
    rw [Measure.volume_eq_prod,ae_iff]
    simp only [not_not]
    apply Measure.measure_prod_null_of_ae_null
      (measurableSet_eq_fun measurable_const (measurable_snd.div measurable_fst))
    filter_upwards [show ∀ᵐ a : ℝ ∂volume, a ≠ 0 by simp [ae_iff]] with a ha
    change volume {b : ℝ | (r:ℝ) = b/a} = 0
    simp [eq_div_iff ha]
  filter_upwards [ae_all_iff.mpr h] with p hp
  exact fun ⟨r,hr⟩ => hp r hr

lemma chain_scale {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h₁ : d < a+b) (h₂ : b < a+d) :
    ∃ r : ℚ, 0 < r ∧ (r:ℝ) • (d,a) ∈ fareyTriangle ∧ (r:ℝ) • (a,b) ∈ fareyTriangle := by
  let M := max a (max b d)
  have h : M < min (a+b) (a+d) := by
    simp only [M,max_lt_iff,lt_min_iff]
    repeat
      first | constructor | linarith
  have hp : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
  obtain ⟨s,hs,hs'⟩ := exists_rat_btwn h
  have hq : 0 < (s:ℝ) := hp.trans hs
  have hs₀ : 0 < s := by exact_mod_cast hq
  refine ⟨s⁻¹,inv_pos.mpr hs₀,?_⟩
  rw [Rat.cast_inv]
  have hl {x : ℝ} (hx : x ≤ M) : (s:ℝ)⁻¹*x ≤ 1 := by
    rw [inv_mul_le_iff₀ hq,mul_one]; exact hx.trans hs.le
  have hi {x y : ℝ} (ht : (s:ℝ) < x+y) : 1 < (s:ℝ)⁻¹*x + (s:ℝ)⁻¹*y := by
    rw [← mul_add,lt_inv_mul_iff₀ hq,mul_one]; exact ht
  have au := hl (le_max_left a (max b d))
  have bu := hl ((le_max_left b d).trans (le_max_right a _))
  have du := hl ((le_max_right b d).trans (le_max_right a _))
  have ap := mul_pos (inv_pos.mpr hq) ha
  exact ⟨⟨mul_pos (inv_pos.mpr hq) hd,du,ap,au,
    hi (show (s:ℝ) < d+a by rw [add_comm]; exact (lt_min_iff.mp hs').2)⟩,
    ap,au,mul_pos (inv_pos.mpr hq) hb,bu,hi (lt_min_iff.mp hs').1⟩

lemma link {E W : Set (ℝ × ℝ)} {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h₁ : d < a+b) (h₂ : b < a+d) {k : ℤ} (e : d = (k:ℝ)*a-b)
    (hi : ∀ x ∈ fareyTriangle, x ∈ E ↔ bcz x ∈ E)
    (hz : ∀ r : ℚ, 0 < r → (r:ℝ) • (d,a) ∈ fareyTriangle → ((d,a) ∈ W ↔ (r:ℝ) • (d,a) ∈ E))
    (hx : ∀ r : ℚ, 0 < r → (r:ℝ) • (a,b) ∈ fareyTriangle → ((a,b) ∈ W ↔ (r:ℝ) • (a,b) ∈ E)) :
    (d,a) ∈ W ↔ (a,b) ∈ W := by
  obtain ⟨r,hr,hz',hx'⟩ := chain_scale ha hb hd h₁ h₂
  have eq : (k:ℝ)*((r:ℝ)*a) - (r:ℝ)*d = (r:ℝ)*b := by rw [e]; ring
  have hk : digit ((r:ℝ) • (d,a)) = k := by
    apply (digit_eq hz'.2.2.1).mpr
    change (k:ℝ)*((r:ℝ)*a) - (r:ℝ)*d ≤ 1 ∧
      1 < (r:ℝ)*a + ((k:ℝ)*((r:ℝ)*a) - (r:ℝ)*d)
    rw [eq]; exact ⟨hx'.2.2.2.1,hx'.2.2.2.2⟩
  have ht : bcz ((r:ℝ) • (d,a)) = (r:ℝ) • (a,b) := by
    refine Prod.ext rfl ?_
    change (digit ((r:ℝ) • (d,a)):ℝ)*((r:ℝ)*a) - (r:ℝ)*d = (r:ℝ)*b
    rw [hk,eq]
  rw [hz r hr hz',hx r hr hx',hi _ hz',ht]

lemma shear_agree {E W : Set (ℝ × ℝ)}
    (hi : ∀ x ∈ fareyTriangle, x ∈ E ↔ bcz x ∈ E)
    (hw : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∀ r : ℚ, 0 < r → (r:ℝ) • x ∈ fareyTriangle →
      (x ∈ W ↔ (r:ℝ) • x ∈ E)) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), 0 < x.1 → 0 < x.2 → (lower x ∈ W ↔ x ∈ W) := by
  have hh := ae_all_iff.mpr (fun k => (back_mp k).quasiMeasurePreserving.ae hw)
  filter_upwards [hw,lower_mp.quasiMeasurePreserving.ae hw,hh,ae_irrat] with x hx hy hz hir
  intro ha hb
  let k := ⌊2*x.2/x.1⌋+1
  let d := (k:ℝ)*x.1 - x.2
  have hl : 2*x.2 < (k:ℝ)*x.1 := by
    rw [← div_lt_iff₀ ha]
    simp only [k,Int.cast_add,Int.cast_one]
    exact Int.lt_floor_add_one _
  have hu : (k:ℝ)*x.1 < 2*x.2 + x.1 := by
    have h := (le_div_iff₀ ha).mp (Int.floor_le (2*x.2/x.1))
    have h' : (k:ℝ)*x.1 ≤ 2*x.2 + x.1 := by
      simp only [k,Int.cast_add,Int.cast_one]; linarith
    apply lt_of_le_of_ne h'
    intro he
    apply hir
    refine ⟨((k:ℚ)-1)/2,?_⟩
    push_cast
    field_simp
    linarith
  have hd : 0 < d := by unfold d; linarith
  have h₁ : d < x.1+x.2 := by unfold d; linarith
  have h₂ : x.2 < d := by unfold d; linarith
  have e := link ha hb hd h₁ (by linarith) (k := k) rfl hi (hz k) hx
  have e' : (d,x.1) ∈ W ↔ lower x ∈ W :=
    link ha (add_pos hb ha) hd (by linarith) (by linarith) (k := k+1)
      (by unfold d; push_cast; ring) hi (hz k) hy
  exact e'.symm.trans e

lemma cone_shears {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E) :
    (∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), 0 < x.1 → 0 < x.2 → (lower x ∈ cone E ↔ x ∈ cone E)) ∧
    (∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), 0 < x.1 → 0 < x.2 → (upper x ∈ cone E ↔ x ∈ cone E)) := by
  have h := agree_ray he hi
  refine ⟨shear_agree (fun x _ => (iter_mem hi x 1).symm) h,?_⟩
  have hs : ∀ x ∈ fareyTriangle, x ∈ Prod.swap ⁻¹' E ↔ bcz x ∈ Prod.swap ⁻¹' E := by
    intro x hx
    have h' := iter_mem hi (bcz x).swap 1
    rw [iterate_one,reverseT hx] at h'
    exact h'
  have hw : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), ∀ r : ℚ, 0 < r → (r:ℝ) • x ∈ fareyTriangle →
      (x ∈ Prod.swap ⁻¹' cone E ↔ (r:ℝ) • x ∈ Prod.swap ⁻¹' E) := by
    filter_upwards [swap_mp.quasiMeasurePreserving.ae h] with x hx
    exact fun r hr ho => hx r hr (swap_mem ho)
  filter_upwards [swap_mp.quasiMeasurePreserving.ae (shear_agree hs hw)] with x hx
  exact fun ha hb => hx hb ha

noncomputable def matrixAct (a b c d : ℕ) (x : (ℝ × ℝ)) : (ℝ × ℝ) :=
  (a*x.1 + b*x.2, c*x.1 + d*x.2)

def positive (x : (ℝ × ℝ)) := 0 < x.1 ∧ 0 < x.2

structure Respects (W : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → (ℝ × ℝ)) : Prop where
  mp : MeasurePreserving f volume volume
  cone_pos : ∀ x, positive x → positive (f x)
  inv : ∀ᵐ x ∂volume, positive x → (f x ∈ W ↔ x ∈ W)

lemma Respects.compose {W : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → (ℝ × ℝ)} (hf : Respects W f)
    (hg : Respects W g) : Respects W (f ∘ g) where
  mp := hf.mp.comp hg.mp
  cone_pos x h := hf.cone_pos _ (hg.cone_pos x h)
  inv := by
    filter_upwards [hg.inv,hg.mp.quasiMeasurePreserving.ae hf.inv] with x h₁ h₂
    exact fun h => (h₂ (hg.cone_pos x h)).trans (h₁ h)

lemma positive_matrix {W : Set (ℝ × ℝ)} (hl : Respects W lower) (hu : Respects W upper)
    (a b c d : ℕ) (h : a*d = b*c+1) :
    Respects W (matrixAct a b c d) := by
  by_cases h₁ : c ≤ a ∧ d ≤ b
  · have h' : (a-c)*d = (b-d)*c+1 := by
      rw [Nat.sub_mul,Nat.sub_mul, h, Nat.mul_comm d c]
      have := Nat.mul_le_mul_right c h₁.2
      rw [Nat.mul_comm c d]
      omega
    have e : matrixAct a b c d = upper ∘ matrixAct (a-c) (b-d) c d := by
      funext x
      simp only [comp_apply,upper,matrixAct,Nat.cast_sub h₁.1,Nat.cast_sub h₁.2,Prod.mk.injEq,and_true]
      ring
    rw [e]
    exact hu.compose (positive_matrix hl hu _ _ _ _ h')
  by_cases h₂ : a ≤ c ∧ b ≤ d
  · have h' : a*(d-b) = b*(c-a)+1 := by
      rw [Nat.mul_sub,Nat.mul_sub, h, Nat.mul_comm a b]
      have := Nat.mul_le_mul_left b h₂.1
      omega
    have e : matrixAct a b c d = lower ∘ matrixAct a b (c-a) (d-b) := by
      funext x
      simp only [comp_apply,lower,matrixAct,Nat.cast_sub h₂.1,Nat.cast_sub h₂.2,Prod.mk.injEq,true_and]
      ring
    rw [e]
    exact hl.compose (positive_matrix hl hu _ _ _ _ h')
  have h₃ : c < a ∧ b < d := by
    by_contra hn
    have ha : a ≤ c := by omega
    have hd : d ≤ b := by omega
    nlinarith [Nat.mul_le_mul ha hd]
  have h₄ : (c+1)*(b+1) ≤ a*d := Nat.mul_le_mul h₃.1 h₃.2
  have hb : b = 0 := by nlinarith
  have hc : c = 0 := by nlinarith
  rw [hb,zero_mul,zero_add] at h
  have ha := Nat.eq_one_of_dvd_one (show a ∣ 1 from ⟨d,h.symm⟩)
  have hd : d = 1 := by simpa [ha] using h
  rw [ha,hb,hc,hd,show matrixAct 1 0 0 1 = id by ext <;> simp [matrixAct]]
  exact ⟨MeasurePreserving.id _,fun _ h => h,Eventually.of_forall (fun _ _ => Iff.rfl)⟩
termination_by a+b+c+d
decreasing_by
  all_goals
    have ha : a ≠ 0 := by intro ha; simp [ha] at h
    have hd : d ≠ 0 := by intro hd; simp [hd] at h
    omega

lemma complete_row {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q) :
    ∃ b d : ℕ, b < q ∧ q*d = b*p+1 := by
  have : NeZero q := ⟨hq.ne'⟩
  let z := -(p:ZMod q)⁻¹
  have h : q ∣ z.val*p+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
      ZMod.natCast_zmod_val, mul_comm]
    simp [z,ZMod.coe_mul_inv_eq_one _ hpq]
  obtain ⟨d,hd⟩ := h
  exact ⟨z.val,d,z.val_lt,hd.symm⟩

lemma large_approx {r : ℝ} (hir : Irrational r) (hr : 0 < r) (N : ℕ) :
    ∃ p q : ℕ, 0 < q ∧ N ≤ q ∧ p.Coprime q ∧ |r - p/(q:ℝ)| < 1/(q:ℝ)^2 := by
  let f : ℕ → Set ℚ := fun q => {((⌊r*q⌋:ℤ):ℚ)/q, ((⌊r*q⌋:ℤ)+1:ℚ)/q}
  have hf : (⋃ q ∈ Finset.range N, f q).Finite :=
    (Finset.finite_toSet _).biUnion (fun q _ => by unfold f; exact (finite_singleton _).insert _)
  have hi := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hir
  have hh := (hi.sdiff (hf.insert 0)).nonempty
  obtain ⟨a,ha,hn⟩ := hh
  have hq : 0 < (a.den:ℝ) := by exact_mod_cast a.pos
  have hq' : (1:ℝ) ≤ a.den := by exact_mod_cast a.pos
  change |r-(a:ℝ)| < 1/(a.den:ℝ)^2 at ha
  have ha' : (a:ℝ) = (a.num:ℝ)/a.den := by exact (Rat.cast_def a)
  have hh : |r*a.den - a.num| < 1 := by
    rw [ha'] at ha
    have ht : |r - (a.num:ℝ)/a.den| < 1/(a.den:ℝ) :=
      ha.trans_le (one_div_le_one_div_of_le hq (by nlinarith))
    rw [lt_div_iff₀ hq] at ht
    have heq : |r*a.den - a.num| = |r - (a.num:ℝ)/a.den| * a.den := by
      conv_rhs => rhs; rw [← abs_of_pos hq]
      rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hq.ne']
    rw [heq]; exact ht
  have hp : 0 ≤ a.num := by
    by_contra! h
    have h₁ : (a.num:ℝ) ≤ -1 := by exact_mod_cast (show a.num ≤ -1 by omega)
    linarith [(abs_lt.mp hh).2,mul_pos hr hq]
  have hN : N ≤ a.den := by
    by_contra! h
    apply hn
    apply Or.inr
    apply mem_biUnion (Finset.mem_range.mpr h)
    have h₁ : (⌊r*a.den⌋:ℤ) ≤ a.num := by
      exact_mod_cast (show (⌊r*a.den⌋:ℝ) ≤ (a.num:ℝ) by
        by_contra! hn'
        have h₂ : a.num < ⌊r*a.den⌋ := by exact_mod_cast hn'
        have h₃ : (a.num:ℝ) + 1 ≤ ⌊r*a.den⌋ := by exact_mod_cast (show a.num+1 ≤ ⌊r*a.den⌋ by omega)
        linarith [Int.floor_le (r*a.den),(abs_lt.mp hh).2])
    have h₂ : a.num ≤ ⌊r*a.den⌋+1 := by
      by_contra! h'
      have he : (⌊r*a.den⌋:ℝ) + 2 ≤ (a.num:ℝ) := by
        exact_mod_cast (show ⌊r*a.den⌋+2 ≤ a.num by omega)
      linarith [(abs_lt.mp hh).1,Int.lt_floor_add_one (r*a.den)]
    rcases (show a.num = ⌊r*a.den⌋ ∨ a.num = ⌊r*a.den⌋+1 by omega) with he|he
    · left
      rw [← he,Rat.num_div_den]
    · right
      change a = (⌊r*a.den⌋ + 1:ℚ)/a.den
      rw [← Int.cast_one (R := ℚ),← Int.cast_add,← he,Rat.num_div_den]
  refine ⟨a.num.natAbs,a.den,a.pos,hN,a.reduced,?_⟩
  rw [show (a.num.natAbs:ℝ) = a.num by rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hp],← ha']
  exact ha

open Metric

lemma tube_point {r a Q z t : ℝ} (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1)
    (hq : 1 ≤ Q) (hz : Q ≤ z) (hz' : z ≤ 3*Q)
    (ht : |t - r*z| ≤ 4/Q) :
    ∃ m : ℕ, (m:ℝ) ≤ Q^2+1 ∧ a*Q^2 ≤ 3*m ∧
      (m/Q^3 : ℝ) • (z,t) ∈ closedBall (a,r*a) ((8+3*r)/Q^2) := by
  have qp : 0 < Q := by linarith
  have zp : 0 < z := by linarith
  let m := ⌊a*Q^3/z⌋₊ + 1
  have hlo : a*Q^3/z < m := by
    simp only [m,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hhi : (m:ℝ) ≤ a*Q^3/z + 1 := by
    simp only [m,Nat.cast_add,Nat.cast_one,add_le_add_iff_right]
    exact Nat.floor_le (by positivity)
  have hmax : (m:ℝ) ≤ Q^2+1 := by
    refine hhi.trans (add_le_add ?_ le_rfl)
    rw [div_le_iff₀ zp]
    linarith only [mul_le_mul_of_nonneg_right ha' (pow_nonneg qp.le 3),
      mul_le_mul_of_nonneg_left hz (sq_nonneg Q)]
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  rw [div_lt_iff₀ zp] at hlo
  have hmin : a*Q^2 ≤ 3*m := by
    apply le_of_mul_le_mul_right _ qp
    linarith only [hlo,mul_le_mul_of_nonneg_left hz' hm]
  let s := (m:ℝ)/Q^3
  have h₁ : a ≤ s*z := by
    unfold s
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact hlo.le
  have h₂ : s*z ≤ a + 3/Q^2 := by
    have h := mul_le_mul_of_nonneg_right hhi zp.le
    rw [add_mul,div_mul_cancel₀ _ zp.ne',one_mul] at h
    unfold s
    field_simp
    linarith
  have h₃ : |s*z-a| ≤ 3/Q^2 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ s*z-a)]
    linarith
  have h₄ : s ≤ 2/Q := by
    unfold s
    field_simp
    nlinarith
  have h₅ : |s*(t-r*z)| ≤ 8/Q^2 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ s by unfold s; positivity)]
    refine (mul_le_mul h₄ ht (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by field_simp; norm_num)
  refine ⟨m,hmax,hmin,?_⟩
  rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  change |s*z-a| ≤ _ ∧ |s*t-r*a| ≤ _
  constructor
  · exact h₃.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [show s*t-r*a = s*(t-r*z)+r*(s*z-a) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h₅ (show |r*(s*z-a)| ≤ r*(3/Q^2) from ?_)).trans ?_)
    · rw [abs_mul,abs_of_pos hr]; exact mul_le_mul_of_nonneg_left h₃ hr.le
    · exact le_of_eq (by ring)

lemma tube_image {r : ℝ} {p q b d : ℕ} (hb : b < q) (hdet : q*d = b*p+1)
    (hr : |r - p/(q:ℝ)| < 1/(q:ℝ)^2) {x : (ℝ × ℝ)} (hx : x ∈ fareyTriangle) :
    let z := matrixAct q (b+q) p (d+p) x
    (q:ℝ) ≤ z.1 ∧ z.1 ≤ 3*q ∧ |z.2 - r*z.1| ≤ 4/q := by
  intro z
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hb' : (b:ℝ) < q := by exact_mod_cast hb
  have hd : (q:ℝ)*d = (b:ℝ)*p+1 := by exact_mod_cast hdet
  have e : z.1 = (q:ℝ)*x.1 + ((b:ℝ)+q)*x.2 := by simp [z,matrixAct]
  have f : z.2 = (p:ℝ)*x.1 + ((d:ℝ)+p)*x.2 := by simp [z,matrixAct]
  have h₁ : (q:ℝ) ≤ z.1 := by
    rw [e]
    nlinarith [hx.2.2.1,hx.2.2.2.2,Nat.cast_nonneg (α := ℝ) b]
  have h₂ : z.1 ≤ 3*q := by
    rw [e]
    nlinarith [hx.2.1,hx.2.2.1,hx.2.2.2.1]
  refine ⟨h₁,h₂,?_⟩
  have h₃ : z.2 - r*z.1 = x.2/q - (r-p/(q:ℝ))*z.1 := by
    rw [e,f]
    field_simp
    linarith only [congrArg (x.2 * ·) hd]
  rw [h₃]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (div_pos hx.2.2.1 hp),abs_mul,abs_of_pos (hp.trans_le h₁)]
  calc
    _ ≤ 1/q + 1/(q:ℝ)^2 * (3*q) :=
      add_le_add (div_le_div_of_nonneg_right hx.2.2.2.1 hp.le)
        (mul_le_mul hr.le h₂ (hp.le.trans h₁) (by positivity))
    _ = 4/q := by field_simp; ring

lemma tube_change {M : (ℝ × ℝ) → (ℝ × ℝ)} (hm : MeasurePreserving M volume volume)
    {s : ℝ} (hs : 0 < s) {D : Set (ℝ × ℝ)} (hd : MeasurableSet D) (hf : volume D ≠ ∞) :
    μ.real (M ⁻¹' ((s • ·) ⁻¹' D)) ≤ dens * ((s⁻¹)^2 * volume.real D) := by
  have e : volume (M ⁻¹' ((s • ·) ⁻¹' D)) =
      ENNReal.ofReal ((s⁻¹)^2) * volume D := by
    rw [hm.measure_preimage ((measurable_const_smul s) hd).nullMeasurableSet,
      Measure.addHaar_preimage_smul volume hs.ne']
    simp [Module.finrank_prod,abs_of_pos hs]
  rw [mu_real]
  apply mul_le_mul_of_nonneg_left _ dens_pos.le
  refine (measureReal_mono inter_subset_left (by rw [e]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)).trans ?_
  rw [measureReal_def,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  exact le_rfl

/- 用幺模矩阵及有理伸缩将三角形送入密度点附近的一组小球。 -/
lemma tube_bound {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (ha' : a ≤ 1)
    {p q : ℕ} (hq : 0 < q) (hcop : p.Coprime q)
    (happ : |r-p/(q:ℝ)| < 1/(q:ℝ)^2) :
    μ.real (cone E)ᶜ ≤ 3*q^2*(dens*((3*q/a)^2 * volume.real
      ((cone E)ᶜ ∩ closedBall (a,r*a) ((8+3*r)/(q:ℝ)^2)))) := by
  obtain ⟨b,d,hb,hd⟩ := complete_row hq hcop
  have hl : Respects (cone E) lower :=
    ⟨lower_mp, fun _ h => ⟨h.1,add_pos h.2 h.1⟩,
      (cone_shears he hi).1.mono fun _ h hp => h hp.1 hp.2⟩
  have hu : Respects (cone E) upper :=
    ⟨upper_mp, fun _ h => ⟨add_pos h.1 h.2,h.2⟩,
      (cone_shears he hi).2.mono fun _ h hp => h hp.1 hp.2⟩
  have hm := positive_matrix hl hu q (b+q) p (d+p) (by linarith)
  let M := matrixAct q (b+q) p (d+p)
  let D := (cone E)ᶜ ∩ closedBall (a,r*a) ((8+3*r)/(q:ℝ)^2)
  have md : MeasurableSet D := (cone_meas he).compl.inter measurableSet_closedBall
  have fd : volume D ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono inter_subset_right)
  let I := (Finset.range (q^2+2)).filter (fun m : ℕ => a*(q:ℝ)^2 ≤ 3*(m:ℝ))
  let V := fun m : ℕ => M ⁻¹' ((((m:ℝ)/(q:ℝ)^3) • ·) ⁻¹' D)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by positivity
  have hsub : ((cone E)ᶜ : Set (ℝ × ℝ)) ≤ᵐ[μ] (⋃ m ∈ I, V m : Set (ℝ × ℝ)) := by
    have hae : ∀ᵐ x ∂μ, positive x → (M x ∈ cone E ↔ x ∈ cone E) := by
      rw [μ]; exact Measure.ae_smul_measure (ae_restrict_of_ae hm.inv) _
    filter_upwards [hae,supported] with x hx hx'
    intro h
    obtain ⟨h₁,h₂,h₃⟩ := tube_image hb hd happ hx'
    obtain ⟨m,hmax,hmin,hball⟩ := tube_point hr ha ha' hq' h₁ h₂ h₃
    have hm₀ : 0 < (m:ℝ) := by nlinarith [mul_pos ha (pow_pos hp 2)]
    have hmi : m ∈ I := by
      have : m ≤ q^2+1 := by exact_mod_cast hmax
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hmin⟩
    refine mem_biUnion hmi ?_
    change ((m:ℝ)/(q:ℝ)^3) • M x ∈ D
    refine ⟨?_,hball⟩
    have hrat : 0 < (m:ℚ)/(q:ℚ)^3 := by
      have : 0 < m := by exact_mod_cast hm₀
      positivity
    intro he'
    apply h
    apply (hx ⟨hx'.1,hx'.2.2.1⟩).mp
    apply (cone_scale E (M x) hrat).mp
    push_cast
    exact he'
  have hit (m : ℕ) (hi : m ∈ I) :
      μ.real (V m) ≤ dens * ((3*q/a)^2 * volume.real D) := by
    have hm' := (Finset.mem_filter.mp hi).2
    have h₁ : 0 < (m:ℝ) := by nlinarith [mul_pos ha (pow_pos hp 2)]
    have h₂ : 0 < (m:ℝ)/(q:ℝ)^3 := by positivity
    have h₃ : ((m:ℝ)/(q:ℝ)^3)⁻¹ ≤ 3*q/a := by
      rw [inv_div,div_le_div_iff₀ h₁ ha]
      linarith only [mul_le_mul_of_nonneg_right hm' hp.le]
    refine (tube_change hm.mp h₂ md fd).trans ?_
    have h₄ := dens_pos
    have h₅ := measureReal_nonneg (μ := (volume : Measure (ℝ × ℝ))) (s := D)
    gcongr
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)).trans
    ((measureReal_biUnion_finset_le I V).trans ((Finset.sum_le_sum hit).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right
  · have hh : I.card ≤ q^2+2 :=
      (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    have hh' : (I.card:ℝ) ≤ (q:ℝ)^2 + 2 := by exact_mod_cast hh
    nlinarith
  · exact mul_nonneg dens_pos.le (mul_nonneg (sq_nonneg _) measureReal_nonneg)

lemma plane_density {W : Set (ℝ × ℝ)} (hm : MeasurableSet W) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ W →
      Tendsto (fun t : ℝ => volume.real (Wᶜ ∩ closedBall x t) / (2*t)^2)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm.compl]
    with x hx
  intro h
  rw [indicator_of_notMem (show x ∉ Wᶜ from not_not.mpr h)] at hx
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have he : volume.real (closedBall x t) = (2*t)^2 := by
    obtain ⟨a,b⟩ := x
    rw [← closedBall_prod_same,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc,
      measureReal_def,Measure.volume_eq_prod,Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def,← measureReal_def,Real.volume_real_Icc_of_le (by linarith),
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp only [comp_apply,ENNReal.toReal_div,← measureReal_def,he]

lemma cone_full {E : Set (ℝ × ℝ)} (he : MeasurableSet E) (hi : bcz ⁻¹' E = E)
    {x : (ℝ × ℝ)} (hx : x ∈ fareyTriangle) (hir : Irrational (x.2/x.1))
    (hlim : Tendsto (fun t : ℝ => volume.real ((cone E)ᶜ ∩ closedBall x t) / (2*t)^2)
      (𝓝[>] 0) (𝓝 0)) : μ (cone E)ᶜ = 0 := by
  let r := x.2/x.1
  have hr : 0 < r := div_pos hx.2.2.1 hx.1
  let w : ℕ → ℝ := fun q => (8+3*r)/(q:ℝ)^2
  have ht : Tendsto w atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_gt_atTop 0] with q hq
      change 0 < (8+3*r)/(q:ℝ)^2
      positivity
  let C := 3*dens*(3/x.1)^2*(2*(8+3*r))^2
  have h : Tendsto (fun q => C * (volume.real ((cone E)ᶜ ∩ closedBall x (w q)) /
      (2*w q)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,comp_apply] using (hlim.comp ht).const_mul C
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto_of_frequently h
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p,q,hq,hn,hcop,happ⟩ := large_approx hir hr N
  refine ⟨q,hn,?_⟩
  have hl := tube_bound he hi hr hx.1 hx.2.1 hq hcop happ
  rw [show (x.1,r*x.1) = x by simp [r,hx.1.ne']] at hl
  refine hl.trans (le_of_eq ?_)
  have ha := hx.1
  have hw : 0 < 8+3*r := by positivity
  unfold C w
  field_simp

theorem ergodicT : Ergodic bcz μ := by
  refine ⟨preserves,⟨?_⟩⟩
  intro E he hi
  rw [eventuallyConst_set]
  by_cases h : μ E = 0
  · exact .inr (measure_eq_zero_iff_ae_notMem.mp h)
  left
  have hu : ∀ᵐ x ∂μ, x ∈ cone E ↔ x ∈ E := by
    filter_upwards [supported,show ∀ᵐ x ∂μ, x ∈ fareyTriangle → (x ∈ cone E ↔ x ∈ E) from
      Measure.ae_smul_measure (ae_restrict_of_ae (cone_ae he hi)) _] with x hx ha
    exact ha hx
  have hd := plane_density (cone_meas he)
  have hw := supported.and (hu.and
    (Measure.ae_smul_measure (ae_restrict_of_ae (s := fareyTriangle) (ae_irrat.and hd)) (volume fareyTriangle)⁻¹))
  obtain ⟨x,hx,hfareyTriangle,he',hir,hlim⟩ := ((frequently_ae_mem_iff.mpr h).and_eventually hw).exists
  have hfull := cone_full he hi hfareyTriangle hir (hlim (he'.mpr hx))
  filter_upwards [hu,measure_eq_zero_iff_ae_notMem.mp hfull] with y h₁ h₂
  exact h₁.mp (not_not.mp h₂)

/- 对角作用的不变集。 -/

def fiber (F : Set ((ℝ × ℝ) × (ℝ × ℝ))) (x : (ℝ × ℝ)) : Set (ℝ × ℝ) := Prod.mk x ⁻¹' F
noncomputable def gap (F : Set ((ℝ × ℝ) × (ℝ × ℝ))) (x z : (ℝ × ℝ)) : ℝ :=
  μ.real (fiber F x ∆ fiber F z)

lemma fiber_meas {F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurableSet F) (x : (ℝ × ℝ)) :
    MeasurableSet (fiber F x) := measurable_prodMk_left hf

lemma slice_small {F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurableSet F) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : (μ.prod μ) F < ENNReal.ofReal a * ENNReal.ofReal b) :
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ μ.real B < b ∧
      ∀ x ∉ B, μ.real (fiber F x) < a := by
  let B := {x : (ℝ × ℝ) | ENNReal.ofReal a ≤ μ (fiber F x)}
  have hm : Measurable (fun x => μ (fiber F x)) := measurable_measure_prodMk_left hf
  rw [Measure.prod_apply hf] at hs
  have hh : ENNReal.ofReal a * μ B < ENNReal.ofReal a * ENNReal.ofReal b :=
    (mul_meas_ge_le_lintegral hm _).trans_lt hs
  have hv := lt_of_mul_lt_mul_left' hh
  refine ⟨B,measurableSet_le measurable_const hm,?_,?_⟩
  · simpa [measureReal_def,hb.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ B) ENNReal.ofReal_ne_top).mpr hv
  intro x hx
  have ht : μ (fiber F x) < ENNReal.ofReal a := lt_of_not_ge hx
  simpa [measureReal_def,ha.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr ht

lemma fiber_close {F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurableSet F) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ μ.real B < b ∧
      ∃ d : ℝ, 0 < d ∧ ∀ x ∉ B, ∀ z ∉ B, dist z x < d → gap F x z ≤ 2*a := by
  let ε := ENNReal.ofReal a * ENNReal.ofReal b
  have hp : 0 < ε := by unfold ε; positivity
  have hε : ε/2 ≠ 0 := (ENNReal.div_pos hp.ne' (by norm_num)).ne'
  obtain ⟨K,hK,hk,h₁⟩ := hf.exists_isCompact_sdiff_lt (measure_ne_top (μ.prod μ) _) hε
  obtain ⟨L,hL,hl,h₂⟩ := hf.compl.exists_isCompact_sdiff_lt (measure_ne_top (μ.prod μ) _) hε
  have m := hk.measurableSet.union hl.measurableSet
  have h : (μ.prod μ) (K ∪ L)ᶜ < ε := by
    have e : (K ∪ L)ᶜ ⊆ (F \ K) ∪ (Fᶜ \ L) := by tauto_set
    refine (measure_mono e).trans_lt ((measure_union_le _ _).trans_lt ?_)
    exact (ENNReal.add_lt_add h₁ h₂).trans_eq (ENNReal.add_halves ε)
  obtain ⟨B,hm,hb',hB⟩ := slice_small m.compl ha hb h
  obtain ⟨d,hd,hd'⟩ := hk.exists_thickening_subset_open hl.isClosed.isOpen_compl
    (fun _ h h' => hL h' (hK h))
  refine ⟨B,hm,hb',d,hd,?_⟩
  intro x hx z hz hzx
  have e : fiber F x ∆ fiber F z ⊆ fiber (K ∪ L)ᶜ x ∪ fiber (K ∪ L)ᶜ z := by
    intro y hy
    by_contra hn
    have hx' : (x,y) ∈ K ∪ L := Classical.byContradiction fun h => hn (.inl h)
    have hz' : (z,y) ∈ K ∪ L := Classical.byContradiction fun h => hn (.inr h)
    have hm' : dist (z,y) (x,y) < d := by simpa using hzx
    rcases hx' with hx'|hx' <;> rcases hz' with hz'|hz'
    · exact (mem_symmDiff.mp hy).elim (fun h => h.2 (hK hz')) (fun h => h.2 (hK hx'))
    · exact hd' (mem_thickening_iff.mpr ⟨_,hx',hm'⟩) hz'
    · exact hd' (mem_thickening_iff.mpr ⟨_,hz',by rwa [dist_comm]⟩) hx'
    · exact (mem_symmDiff.mp hy).elim (fun h => hL hx' h.1) (fun h => hL hz' h.1)
  refine (measureReal_mono e).trans ((measureReal_union_le _ _).trans ?_)
  linarith only [hB _ hx,hB _ hz]

lemma gap_invariant {F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurableSet F) (hi : (Prod.map bcz bcz) ⁻¹' F = F) (x z : (ℝ × ℝ)) :
    gap F (bcz x) (bcz z) = gap F x z := by
  have h (p : (ℝ × ℝ)) : bcz ⁻¹' fiber F (bcz p) = fiber F p := by
    change Prod.mk p ⁻¹' ((Prod.map bcz bcz) ⁻¹' F) = _
    rw [hi]
    rfl
  unfold gap
  rw [← preserves.measureReal_preimage
    ((fiber_meas hf (bcz x)).symmDiff (fiber_meas hf (bcz z))).nullMeasurableSet,
    preimage_symmDiff,h,h]

lemma gap_iter {F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurableSet F) (hi : (Prod.map bcz bcz) ⁻¹' F = F)
    (n : ℕ) (x z : (ℝ × ℝ)) : gap F (bcz^[n] x) (bcz^[n] z) = gap F x z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',gap_invariant hf hi,ih]

lemma close_scale {r d : ℝ} (hr : 1 ≤ r) (hd : r < 1+d) {p : (ℝ × ℝ)} (hp : p ∈ fareyTriangle) :
    dist (r • p) p < d := by
  have h (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1) : |r*x-x| < d := by
    rw [abs_of_nonneg (by nlinarith : 0 ≤ r*x-x)]
    nlinarith
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨h _ hp.1 hp.2.1,h _ hp.2.2.1 hp.2.2.2.1⟩

lemma gap_zero {F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurableSet F) (hi : (Prod.map bcz bcz) ⁻¹' F = F) :
    ∀ᵐ x ∂μ, fiber F (bcz x) =ᵐ[μ] fiber F x := by
  let g := fun x => gap F (bcz x) x
  have mg : Measurable g := by
    let G : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Prod.map bcz (id : (ℝ × ℝ) → (ℝ × ℝ)) ⁻¹' F) ∆ F
    have hG : MeasurableSet G := (((measT.prodMap measurable_id) hf).symmDiff hf)
    have e : g = fun x => (μ (Prod.mk x ⁻¹' G)).toReal := by
      funext x
      rw [show Prod.mk x ⁻¹' G = fiber F (bcz x) ∆ fiber F x by
        unfold G; rw [preimage_symmDiff]; rfl]
      rfl
    rw [e]
    exact (measurable_measure_prodMk_left hG).ennreal_toReal
  obtain ⟨c,hc⟩ := ergodicT.ae_eq_const_of_ae_eq_comp_ae mg.aestronglyMeasurable
    (Eventually.of_forall fun x => gap_invariant hf hi (bcz x) x)
  suffices c ≤ 0 by
    filter_upwards [hc] with x hx
    rw [← measure_symmDiff_eq_zero_iff,← measureReal_eq_zero_iff (measure_ne_top μ _)]
    exact le_antisymm ((show gap F (bcz x) x = c from hx).le.trans this) measureReal_nonneg
  by_contra! h
  obtain ⟨B,hB,hm,d,hd,hclose⟩ := fiber_close hf (show 0 < c/8 by positivity)
    (show 0 < dens/100000000 by have := dens_pos; positivity)
  obtain ⟨n,hn,hr⟩ := ((eventually_ge_atTop 1000).and
    (scale_lim.eventually (gt_mem_nhds (show 1 < 1+d by linarith)))).exists
  have hn' : 0 < n := by omega
  let r := scale (width n)
  have h1 : 1 ≤ r := scale_ge (width_pos hn').le ((width_small hn').trans_lt (by norm_num))
  let E := B ∪ (r • ·) ⁻¹' (B ∩ fareyTriangle)
  have me : MeasurableSet E := hB.union ((measurable_const_smul r) (hB.inter triangle_meas))
  have hE : μ.real E ≤ 2 * μ.real B := by
    refine (measureReal_union_le _ _).trans ?_
    linarith [mu_scale h1 B]
  have hv : μ (slip n \ (E ∪ bcz^[n] ⁻¹' E)) ≠ 0 := by
    intro he
    have he' := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr he
    have sub : slip n ⊆ (slip n \ (E ∪ bcz^[n] ⁻¹' E)) ∪ (E ∪ bcz^[n] ⁻¹' E) := by
      intro x hx
      exact or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩
    have hle := (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [he',mu_pre me] at hle
    linarith [slip_lower hn,dens_pos]
  obtain ⟨x,⟨hx,hx'⟩,hp,hg⟩ := ((frequently_ae_mem_iff.mpr hv).and_eventually
     (supported.and ((preserves.iterate n).quasiMeasurePreserving.ae hc))).exists
  have hgood (z : (ℝ × ℝ)) (hz : z ∈ fareyTriangle) (hz' : r • z ∈ fareyTriangle) (hb : z ∉ E) :
      gap F z (r • z) ≤ 2*(c/8) := hclose z (fun h => hb (.inl h)) _
        (fun h => hb (.inr ⟨h,hz'⟩)) (close_scale h1 hr hz)
  have he : bcz^[n-1] (r • x) = r • bcz^[n] x := by
    have h' := delete_visits (width_pos hn').le ((width_small hn').trans_lt
      (by norm_num : (1:ℝ)/2 < 1)) hp hx.2
    rwa [show missed (scale (width n)) x n = 1 from hx.1] at h'
  have hx₀ := rescaled_mem hp hn' hx
  have h₂ := hgood x hp hx₀ (fun h => hx' (.inl h))
  have h₃ := hgood _ (into.iterate n hp) (he ▸ into.iterate (n-1) hx₀) (fun h => hx' (.inr h))
  have heq : bcz^[n] (r • x) = bcz (r • bcz^[n] x) := by
    rw [← he, ← iterate_succ_apply' bcz (n-1),show (n-1).succ = n by omega]
  have h₄ := gap_iter hf hi n x (r • x)
  rw [heq] at h₄
  have h₅ : gap F (bcz (bcz^[n] x)) (bcz (r • bcz^[n] x)) ≤ 2*(c/8) := by
    rw [gap_invariant hf hi]; exact h₃
  have h₆ := measureReal_symmDiff_le (μ := μ) (s := fiber F (bcz (bcz^[n] x)))
    (t := fiber F (bcz (r • bcz^[n] x))) (fiber F (bcz^[n] x))
  rw [symmDiff_comm (fiber F (bcz (r • bcz^[n] x))) (fiber F (bcz^[n] x))] at h₆
  change gap F (bcz (bcz^[n] x)) (bcz^[n] x) = c at hg
  unfold gap at hg h₄ h₂ h₅
  linarith only [hg,h₄,h₂,h₅,h₆,h]

theorem weakMix : Ergodic (Prod.map bcz bcz) (μ.prod μ) := by
  refine ⟨preserves.prod preserves,⟨?_⟩⟩
  intro F hf hi
  have h (x : (ℝ × ℝ)) : bcz ⁻¹' fiber F (bcz x) = fiber F x := by
    change Prod.mk x ⁻¹' ((Prod.map bcz bcz) ⁻¹' F) = _
    rw [hi]; rfl
  let A := {x | μ (fiber F x) = 0}
  have ma : MeasurableSet A := measurableSet_eq_fun (measurable_measure_prodMk_left hf) measurable_const
  have ia : bcz ⁻¹' A = A := by
    ext x
    change μ (fiber F (bcz x)) = 0 ↔ μ (fiber F x) = 0
    rw [← preserves.measure_preimage (fiber_meas hf (bcz x)).nullMeasurableSet,h]
  rw [eventuallyConst_set]
  rcases ergodicT.ae_mem_or_ae_notMem ma ia with ha|ha
  · right
    apply (Measure.ae_prod_iff_ae_ae hf.compl).mpr
    exact ha.mono fun x hx => measure_eq_zero_iff_ae_notMem.mp hx
  · left
    apply (Measure.ae_prod_iff_ae_ae hf).mpr
    filter_upwards [ha,gap_zero hf hi] with x hx hg
    have hh : bcz ⁻¹' fiber F x =ᵐ[μ] fiber F x := by
      have ht := preserves.quasiMeasurePreserving.preimage_ae_eq hg.symm
      rw [h x] at ht
      exact ht
    exact (ergodicT.quasiErgodic.ae_mem_or_ae_notMem₀
      (fiber_meas hf x).nullMeasurableSet hh).resolve_right
        (fun hz => hx (measure_eq_zero_iff_ae_notMem.mpr hz))

/- 在平面坐标 (b/a,1/a) 中筛选互素的整数系数。 -/
def stride (M i : ℕ) := M*i+1
lemma stride_pos (M i : ℕ) : 0 < stride M i := Nat.succ_pos _
lemma stride_le {N i M : ℕ} (h : i < N) (hm : 0 < M) : stride M i ≤ M*N := by
  unfold stride
  nlinarith
lemma stride_inj {M : ℕ} (hm : 0 < M) : Injective (stride M) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)

lemma stride_coprime {M i d : ℕ} (h : d ∣ stride M i) : d.Coprime M := by
  have e : (stride M i).Coprime M := by simp [stride]
  exact e.of_dvd_left h

lemma divisor_count (N M : ℕ) {d : ℕ} (hd : 0 < d) :
    (((Finset.range N).filter (fun i => d ∣ stride M i)).card : ℝ) ≤ (N:ℝ)/d+1 := by
  have sep {i j : ℕ} (hi : d ∣ stride M i) (hj : d ∣ stride M j)
      (h : i/d = j/d) (hlt : i < j) : False := by
    have h₁ : d ∣ M*(j-i) := by
      simpa [stride,Nat.mul_sub] using Nat.dvd_sub hj hi
    have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
      ((stride_coprime hi).dvd_of_dvd_mul_left h₁)
    have h₃ := Nat.mod_add_div i d
    rw [h] at h₃
    have h₄ := Nat.mod_add_div j d
    have h₅ := Nat.mod_lt j hd
    omega
  have h : ((Finset.range N).filter (fun i => d ∣ stride M i)).card ≤
      (Finset.range (N/d+1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i/d)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le))
    intro i hi j hj he
    obtain ⟨_,hi⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hj⟩ := Finset.mem_filter.mp hj
    exact le_antisymm (le_of_not_gt (sep hj hi he.symm)) (le_of_not_gt (sep hi hj he))
  rw [Finset.card_range] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  refine h'.trans (add_le_add ?_ le_rfl)
  rw [le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  exact_mod_cast Nat.div_mul_le_self N d

lemma tail_squares {K : ℕ} (hk : 0 < K) (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((K+j+1:ℕ):ℝ)^2) + 1/((K+n:ℕ):ℝ) ≤ 1/(K:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    refine le_trans (add_le_add le_rfl ?_) ih
    have h : (0:ℝ) < ((K+n:ℕ):ℝ) := by positivity
    rw [← Nat.add_assoc K n 1,Nat.cast_add (K+n) 1,Nat.cast_one]
    field_simp
    nlinarith

/- 在等差数列 M*i+1 上对大因子取平均。选择 M=K! 后没有介于 2 和 K 的因子。 -/
lemma sieve_average {K N M : ℕ} (hK : 0 < K) (hN : 0 < N) (hle : K*M ≤ N) :
    (∑ j ∈ Finset.range (M*N),
      (((Finset.range N).filter (fun i => K+j+1 ∣ stride M i)).card:ℝ) /
      ((K+j+1:ℕ):ℝ)) ≤ 3*N/(K:ℝ) := by
  have hp : (0:ℝ) < N := by positivity
  have hk : (0:ℝ) < K := by positivity
  calc
    _ ≤ ∑ j ∈ Finset.range (M*N), (2*N*(1/((K+j+1:ℕ):ℝ)^2) + 1/(N:ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      generalize hd : K+j+1 = d
      have hd' : 0 < d := by omega
      have ht : (0:ℝ) < d := by positivity
      refine (div_le_div_of_nonneg_right (divisor_count N M hd') ht.le).trans ?_
      field_simp
      nlinarith [sq_nonneg ((N:ℝ)-d)]
    _ ≤ 3*N/(K:ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,Nat.cast_mul]
      have h := tail_squares hK (M*N)
      have h₁ := le_trans (le_add_of_nonneg_right (by positivity)) h
      have h₂ : (M:ℝ) ≤ N/(K:ℝ) := by
        rw [le_div_iff₀ hk, mul_comm]
        exact_mod_cast hle
      rw [show (M:ℝ)*N*(1/N) = M by field_simp]
      rw [show 3*(N:ℝ)/K = 2*N*(1/K)+N/K by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂

def arc (w : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Icc 0 w

lemma arc_meas (w : ℝ) : MeasurableSet (arc w) :=
  (isCompact_Icc.image (show Continuous ((↑) : ℝ → UnitAddCircle) by fun_prop)).measurableSet

lemma circle_lift {x y : ℝ} (h : (x:UnitAddCircle) = (y:UnitAddCircle)) : ∃ m : ℤ, (m:ℝ) = x-y := by
  have e : ((x-y:ℝ):UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e

lemma arc_vol {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    (volume : Measure UnitAddCircle).real (arc w) = w := by
  let f : ℝ → UnitAddCircle := (↑)
  have eq : f ⁻¹' arc w ∩ Ioc (-1/4:ℝ) (-1/4+1) = Icc 0 w := by
    ext x
    constructor
    · rintro ⟨⟨y,⟨hy,hy'⟩,he⟩,hx,hx'⟩
      obtain ⟨m,hm⟩ := circle_lift (x := y) (y := x) he
      have h₁ : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
      have h₂ : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
      rw [show m = 0 by omega,Int.cast_zero] at hm
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,⟨hx,hx'⟩,rfl⟩,by linarith,by linarith⟩
  rw [← (UnitAddCircle.measurePreserving_mk (-1/4)).measureReal_preimage
    (arc_meas w).nullMeasurableSet,measureReal_restrict_apply' measurableSet_Ioc,
    eq, Real.volume_real_Icc_of_le hw,sub_zero]

noncomputable def cell (a : ℝ) : Measure ℝ := volume.restrict (Ioc a (a+1))
noncomputable def tile (a b : ℝ) : Measure (ℝ × ℝ) := (cell a).prod (cell b)

instance cell_prob (a : ℝ) : IsProbabilityMeasure (cell a) := by
  constructor
  simp [cell,Real.volume_Ioc]

instance tile_prob (a b : ℝ) : IsProbabilityMeasure (tile a b) := by
  unfold tile; infer_instance

noncomputable def phase (q : ℤ) (d : ℝ) (x : (ℝ × ℝ)) : UnitAddCircle :=
  ((x.2/d:ℝ):UnitAddCircle) - q • (x.1:UnitAddCircle)

lemma phase_meas (q : ℤ) (d : ℝ) : Measurable (phase q d) := by
  unfold phase; fun_prop

lemma phase_mp (a b : ℝ) {q : ℤ} (hq : q ≠ 0) (d : ℝ) :
    MeasurePreserving (phase q d) (tile a b) volume := by
  have h (y : ℝ) : MeasurePreserving (fun x : ℝ => ((y/d:ℝ):UnitAddCircle) - q • (x:UnitAddCircle))
      (cell a) volume :=
    (volume.measurePreserving_sub_left _).comp
      ((Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hq).comp (UnitAddCircle.measurePreserving_mk a))
  have hm : MeasurePreserving (fun z : (ℝ × ℝ) => (z.1,phase q d z.swap))
      ((cell b).prod (cell a)) ((cell b).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun y x : ℝ => ((y/d:ℝ):UnitAddCircle) - q • (x:UnitAddCircle))
      ((phase_meas q d).comp measurable_swap) (ae_of_all _ fun y => (h y).map_eq)
  exact measurePreserving_snd.comp (hm.comp Measure.measurePreserving_swap)

lemma phase_pair (a b : ℝ) {q m : ℤ} (hne : q ≠ m) :
    MeasurePreserving (fun z => (phase q 1 z,phase m 1 z)) (tile a b)
      ((volume : Measure UnitAddCircle).prod volume) := by
  have h₀ : MeasurePreserving (fun z : (ℝ × ℝ) => ((z.1:UnitAddCircle),(z.2:UnitAddCircle))) (tile a b)
      ((volume : Measure UnitAddCircle).prod volume) :=
    (UnitAddCircle.measurePreserving_mk a).prod (UnitAddCircle.measurePreserving_mk b)
  have h₁ : MeasurePreserving (fun z : UnitAddCircle × UnitAddCircle => (z.1,z.2-q • z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun x y : UnitAddCircle => y-q • x)
      (by unfold uncurry; fun_prop) (ae_of_all _ fun x =>
        (measurePreserving_sub_right volume (q • x)).map_eq)
  have h₂ : MeasurePreserving (fun z : UnitAddCircle × UnitAddCircle => (z.1,(q-m) • z.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) (sub_ne_zero.mpr hne))
  have h := (measurePreserving_prod_add volume volume).comp
    (h₂.comp (Measure.measurePreserving_swap.comp (h₁.comp h₀)))
  convert h using 1
  funext z
  apply Prod.ext
  · simp [phase]
  · change phase m 1 z = ((z.2:UnitAddCircle)-q • (z.1:UnitAddCircle)) + (q-m) • (z.1:UnitAddCircle)
    simp only [phase,div_one,sub_smul]
    abel

def hit (q : ℕ) (d w : ℝ) := phase (q:ℤ) d ⁻¹' arc w

lemma hit_meas (q : ℕ) (d w : ℝ) : MeasurableSet (hit q d w) :=
  phase_meas _ _ (arc_meas _)

lemma hit_vol (a b : ℝ) {q : ℕ} (hq : 0 < q) (d : ℝ) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    (tile a b).real (hit q d w) = w := by
  rw [hit,(phase_mp a b (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0) d).measureReal_preimage
    (arc_meas w).nullMeasurableSet,arc_vol hw hw']

lemma hits_pair (a b : ℝ) {q m : ℕ} (hne : q ≠ m) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    (tile a b).real (hit q 1 w ∩ hit m 1 w) = w*w := by
  have e := phase_pair a b (q := q) (m := m) (by exact_mod_cast hne)
  change (tile a b).real ((fun z => (phase q 1 z,phase m 1 z)) ⁻¹' (arc w ×ˢ arc w)) = _
  rw [e.measureReal_preimage ((arc_meas w).prod (arc_meas w)).nullMeasurableSet,
    measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,arc_vol hw hw']

/- 用命中次数的二阶矩控制漏掉全部事件的概率。筛去的事件只在一阶矩中产生误差。 -/
lemma almost_cover {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] (N : ℕ) (A : ℕ → Set (ℝ × ℝ))
    (hA : ∀ i, MeasurableSet (A i)) {w : ℝ} (hw : 0 ≤ w)
    (h₁ : ∀ i, ν.real (A i) ≤ w)
    (h₂ : ∀ i j, i ≠ j → ν.real (A i ∩ A j) ≤ w*w) :
    (N*w)^2 * ν.real (⋃ i ∈ Finset.range N, A i)ᶜ ≤
      N*w + 2*(N*w) * (N*w - ∑ i ∈ Finset.range N, ν.real (A i)) := by
  classical
  let U := ⋃ i ∈ Finset.range N, A i
  have hU : MeasurableSet U := MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ => hA i)
  let f := fun (i : ℕ) (x : (ℝ × ℝ)) => (A i).indicator (1 : (ℝ × ℝ) → ℝ) x
  let Z := fun x => ∑ i ∈ Finset.range N, f i x
  have fi (i : ℕ) : Integrable (f i) ν := (integrable_const _).indicator (hA i)
  have zi : Integrable Z ν := integrable_finsetSum _ fun i _ => fi i
  have hZ : (∫ x, Z x ∂ν) = ∑ i ∈ Finset.range N, ν.real (A i) := by
    unfold Z
    rw [integral_finsetSum _ (fun i _ => fi i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hA i)
  have hff (i j : ℕ) : (fun x => f i x * f j x) = (A i ∩ A j).indicator (1 : (ℝ × ℝ) → ℝ) := by
    funext x
    by_cases h : x ∈ A i <;> by_cases g : x ∈ A j <;> simp [f,h,g]
  have ii (i j : ℕ) : Integrable (fun x => f i x * f j x) ν := by
    rw [hff]; exact (integrable_const _).indicator ((hA i).inter (hA j))
  have ez : (fun x => Z x ^ 2) =
      fun x => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i x * f j x := by
    funext x
    simp only [Z,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have iz : Integrable (fun x => Z x ^ 2) ν := by
    rw [ez]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j
  have hz : (∫ x, Z x ^ 2 ∂ν) ≤ (N:ℝ)*(N*(w*w)+w) := by
    rw [ez,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ii i j)]
    calc
      _ ≤ ∑ _i ∈ Finset.range N, ((N:ℝ)*(w*w)+w) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [integral_finsetSum _ (fun j _ => ii i j)]
        calc
          _ ≤ ∑ j ∈ Finset.range N, (w*w + if i=j then w else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [hff,integral_indicator_one ((hA i).inter (hA j))]
            split
            · subst j; rw [inter_self]; exact (h₁ i).trans (le_add_of_nonneg_left (by positivity))
            · rename_i h; rw [add_zero]; exact h₂ _ _ h
          _ = _ := by simp [Finset.sum_add_distrib,hi]
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hb : (N*w)^2 * ν.real Uᶜ ≤ ∫ x, Z x ^ 2 - (2*(N*w))*Z x + (N*w)^2 ∂ν := by
    rw [← integral_indicator_one hU.compl,← integral_const_mul]
    apply integral_mono (((integrable_const _).indicator hU.compl).const_mul _)
      ((iz.sub (zi.const_mul _)).add (integrable_const _))
    intro x
    change (N*w)^2 * Uᶜ.indicator (1 : (ℝ × ℝ) → ℝ) x ≤ _
    by_cases h : x ∈ U
    · rw [indicator_of_notMem (not_not.mpr h : x ∉ Uᶜ),mul_zero]
      change (0:ℝ) ≤ Z x ^ 2 - 2*(N*w)*Z x + (N*w)^2
      nlinarith [sq_nonneg (Z x-N*w)]
    · have h0 : Z x = 0 := Finset.sum_eq_zero fun i hi =>
        indicator_of_notMem (fun hm => h (mem_biUnion hi hm)) _
      change _ ≤ Z x ^ 2 - 2*(N*w)*Z x + (N*w)^2
      simp [h0,h]
  have isub : Integrable (fun x => Z x ^ 2 - 2*(N*w)*Z x) ν := iz.sub (zi.const_mul _)
  rw [integral_add isub (integrable_const ((N*w)^2)),
    integral_sub iz (zi.const_mul (2*(N*w))),integral_const_mul,integral_const,probReal_univ,
    one_smul,hZ] at hb
  change (N*w)^2 * ν.real Uᶜ ≤ _
  linarith only [hb,hz]

def spoiled (K M N i : ℕ) (w : ℝ) : Set (ℝ × ℝ) :=
  ⋃ j ∈ (Finset.range (M*N)).filter (fun j => K+j+1 ∣ stride M i),
    hit (stride M i/(K+j+1)) (K+j+1:ℕ) (w/(K+j+1:ℕ))

def clean (K M N i : ℕ) (w : ℝ) : Set (ℝ × ℝ) :=
  hit (stride M i) 1 w \ spoiled K M N i w

lemma spoiled_meas (K M N i : ℕ) (w : ℝ) : MeasurableSet (spoiled K M N i w) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => hit_meas _ _ _

lemma clean_meas (K M N i : ℕ) (w : ℝ) : MeasurableSet (clean K M N i w) :=
  (hit_meas _ _ _).diff (spoiled_meas ..)

lemma spoiled_sum (a b : ℝ) {K M N : ℕ} (hK : 0 < K) (hN : 0 < N) (hle : K*M ≤ N)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    ∑ i ∈ Finset.range N, (tile a b).real (spoiled K M N i w) ≤ w*(3*N/K) := by
  let f (i j : ℕ) := if K+j+1 ∣ stride M i then w/((K+j+1:ℕ):ℝ) else 0
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (M*N), f i j := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold f
      rw [← Finset.sum_filter]
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have h := (Finset.mem_filter.mp hj).2
      have hd : 0 < K+j+1 := by omega
      have hq := Nat.div_pos (Nat.le_of_dvd (stride_pos _ _) h) hd
      exact (hit_vol a b hq _ (by positivity)
        ((div_le_self hw (by exact_mod_cast hd : (1:ℝ) ≤ ((K+j+1:ℕ):ℝ))).trans hw')).le
    _ = w * ∑ j ∈ Finset.range (M*N),
        (((Finset.range N).filter (fun i => K+j+1 ∣ stride M i)).card:ℝ) /
        ((K+j+1:ℕ):ℝ) := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sieve_average hK hN hle) hw

def blank (K M N : ℕ) (w : ℝ) := (⋃ i ∈ Finset.range N, clean K M N i w)ᶜ

lemma blank_meas (K M N : ℕ) (w : ℝ) : MeasurableSet (blank K M N w) :=
  (MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => clean_meas ..).compl

lemma blank_bound (a b : ℝ) {K M N : ℕ} (hm : 0 < M) (hK : 0 < K) (hN : 0 < N) (hle : K*M ≤ N)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) (he : N*w = (K:ℝ)) :
    (tile a b).real (blank K M N w) ≤ 7/K := by
  let A := fun i => clean K M N i w
  have sub (i : ℕ) : A i ⊆ hit (stride M i) 1 w := sdiff_subset
  have h₁ (i : ℕ) : (tile a b).real (A i) ≤ w :=
    (measureReal_mono (sub i)).trans_eq (hit_vol a b (stride_pos ..) _ hw hw')
  have h₂ (i j : ℕ) (h : i ≠ j) : (tile a b).real (A i ∩ A j) ≤ w*w := by
    exact (measureReal_mono (inter_subset_inter (sub i) (sub j))).trans_eq
        (hits_pair a b (fun e => h (stride_inj hm e)) hw hw')
  have h₃ : (N:ℝ)*w ≤ (∑ i ∈ Finset.range N, (tile a b).real (A i)) + w*(3*N/K) := by
    refine le_trans ?_ (add_le_add le_rfl (spoiled_sum a b hK hN hle hw hw'))
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [← nsmul_eq_mul, ← Finset.card_range N, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    conv_lhs => rw [← hit_vol a b (stride_pos M i) 1 hw hw']
    exact (measureReal_mono (show hit (stride M i) 1 w ⊆ A i ∪ spoiled K M N i w from
      fun x hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩)).trans (measureReal_union_le _ _)
  have hk : 0 < (K:ℝ) := by positivity
  rw [show w * (3*N/K) = 3 by rw [← mul_div_assoc,show w*(3*N) = 3*(N*w) by ring,he]; field_simp,he] at h₃
  have hh := almost_cover N A (fun _ => clean_meas ..) hw h₁ h₂
  rw [he] at hh
  change (tile a b).real (⋃ i ∈ Finset.range N, A i)ᶜ ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  rw [show (K:ℝ)^2*(7/K) = 7*K by field_simp]
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ hk.le]

lemma phase_eq (q : ℕ) (d : ℝ) (z : (ℝ × ℝ)) :
    phase q d z = ((z.2/d - (q:ℝ)*z.1 : ℝ) : UnitAddCircle) := by
  rw [phase,AddCircle.coe_sub,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast]

lemma clean_primitive {K M N i : ℕ} (hm : M = K.factorial) (hi : i < N)
    {w : ℝ} {z : (ℝ × ℝ)} (hz : z ∈ clean K M N i w) :
    ∃ t ∈ Icc 0 w, ∃ m : ℤ, (m:ℝ) = t - (z.2 - stride M i*z.1) ∧
      Int.gcd (stride M i) m = 1 := by
  obtain ⟨⟨t,ht,et⟩,hn⟩ := hz
  change (t:UnitAddCircle) = phase (stride M i) 1 z at et
  rw [phase_eq,div_one] at et
  obtain ⟨m,em⟩ := circle_lift et
  refine ⟨t,ht,m,em,?_⟩
  let g := Int.gcd (stride M i) m
  have hd : g ∣ stride M i := by exact_mod_cast Int.gcd_dvd_left (stride M i : ℤ) m
  have hp := Nat.pos_of_dvd_of_pos hd (stride_pos ..)
  by_cases hs : g ≤ K
  · have hf : g ∣ M := hm.symm ▸ Nat.dvd_factorial hp hs
    exact (stride_coprime hd).eq_one_of_dvd hf
  have hb := (Nat.le_of_dvd (stride_pos ..) hd).trans
    (stride_le hi (by rw [hm]; exact Nat.factorial_pos _))
  let j := g-K-1
  have ej : K+j+1 = g := by unfold j; omega
  apply False.elim
  apply hn
  refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (show j < M*N by omega),show K+j+1 ∣ stride M i by rwa [ej]⟩) ?_
  rw [ej]
  have hg : (0:ℝ) < g := by positivity
  refine ⟨t/g,⟨div_nonneg ht.1 hg.le,div_le_div_of_nonneg_right ht.2 hg.le⟩,?_⟩
  change ((t/g : ℝ):UnitAddCircle) = phase ((stride M i/g : ℕ):ℤ) g z
  rw [phase_eq,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  obtain ⟨k,hk⟩ := Int.gcd_dvd_right (stride M i : ℤ) m
  refine ⟨k,?_⟩
  rw [zsmul_eq_mul,mul_one]
  have he : (m:ℝ) = (g:ℝ)*k := by exact_mod_cast hk
  rw [Nat.cast_div hd hg.ne']
  field_simp
  linarith

lemma make_frame (x : (ℝ × ℝ)) (q m : ℤ) (hg : Int.gcd q m = 1)
    {y : ℝ} (he : y = (q:ℝ)*x.2-m*x.1) (hp : 0 < y) (hu : y ≤ 1) :
    ∃ z ∈ fareyTriangle, ∃ v u : ℤ, z.1 = y ∧ Frame x z q m v u := by
  let a := Int.gcdA q m
  let b := -Int.gcdB q m
  have hab : q*a-m*b = 1 := by
    rw [show q*a-m*b = q*Int.gcdA q m + m*Int.gcdB q m by unfold a b; ring,
      ← Int.gcd_eq_gcd_ab,hg]; rfl
  let t := (b:ℝ)*x.2-a*x.1
  let k := ⌊(1-t)/y⌋
  have h₁ : (k:ℝ)*y ≤ 1-t := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h₂ : 1-t < ((k:ℝ)+1)*y := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨(y,t+k*y),⟨hp,hu,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩,
    b+k*q,a+k*m,rfl,he,?_,?_⟩
  · dsimp only [t]
    push_cast
    rw [he]; ring
  · linear_combination hab

noncomputable def chart (x : (ℝ × ℝ)) : (ℝ × ℝ) := (x.2/x.1,1/x.1)
lemma chart_meas : Measurable chart := by unfold chart; fun_prop

lemma chart_null {S : Set (ℝ × ℝ)} (hs : volume S = 0) : μ (chart ⁻¹' S) = 0 := by
  let g := fun z : (ℝ × ℝ) => (1/z.2,z.1/z.2)
  let D := S ∩ {z : (ℝ × ℝ) | 0 < z.2}
  have h : DifferentiableOn ℝ g D := by
    intro z hz
    have h0 : z.2 ≠ 0 := ne_of_gt hz.2
    apply DifferentiableAt.differentiableWithinAt
    unfold g
    fun_prop (disch := assumption)
  have hg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h
    (measure_mono_null inter_subset_left hs)
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hμ : μ ≪ volume :=
    (Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous)
  filter_upwards [supported, measure_eq_zero_iff_ae_notMem.mp (hμ hg)] with x hx hn he
  apply hn
  exact ⟨chart x,⟨he,one_div_pos.mpr hx.1⟩,by
    have ha := hx.1.ne'
    ext <;> simp [g,chart,ha]⟩

lemma blank_needed {K J M N n : ℕ} (hm : M = K.factorial) (hj : 0 < J)
    (hb : 2*J*M*N ≤ n) {w : ℝ} (hw : 0 < w) (hw' : 2*w < 1)
    {x : (ℝ × ℝ)} (hx : x ∈ fareyTriangle) (ha : 1/(J:ℝ) < x.1)
    (hz : missed (scale (2*w)) x n = 0) : chart x ∈ blank K M N w := by
  intro hh
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hh
  have hi' := Finset.mem_range.mp hi
  obtain ⟨t,ht,m,em,hg⟩ := clean_primitive hm hi' h
  have he : 1-x.1*t = ((stride M i:ℤ):ℝ)*x.2-m*x.1 := by
    dsimp [chart] at em
    rw [em,Int.cast_natCast]
    have h0 := hx.1.ne'
    field_simp
    ring
  have ht' : 0 ≤ x.1*t := mul_nonneg hx.1.le ht.1
  have ht'' : x.1*t ≤ w := (mul_le_of_le_one_left ht.1 hx.2.1).trans ht.2
  obtain ⟨y,hy,v,u,ey,f⟩ := make_frame x _ _ hg he (by linarith) (by linarith)
  have hq : (stride M i:ℝ) ≤ n*x.1*y.1 := by
    have ht₁ := stride_le hi' (show 0 < M by rw [hm]; exact Nat.factorial_pos _)
    have ht₂ : 2*(J:ℝ)*(stride M i:ℝ) ≤ n := by
      exact_mod_cast (show 2*J*stride M i ≤ n by
        exact (Nat.mul_le_mul_left (2*J) ht₁).trans (by simpa [mul_assoc] using hb))
    have hj' : (0:ℝ) < J := by positivity
    have ha' := (div_lt_iff₀ hj').mp ha
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*J by positivity)
    calc
      _ ≤ (n:ℝ) := by linarith
      _ ≤ n * (x.1*J) * (2*y.1) :=
        le_trans (le_mul_of_one_le_right (by positivity) ha'.le)
          (le_mul_of_one_le_right (by positivity) (by linarith))
      _ = _ := by ring
  obtain ⟨j,hj',ej,ej'⟩ := frame_reached hx hy f (by positivity) n (by simpa using hq)
  cases j with
  | zero =>
    have hp := stride_pos M i
    simp [clock] at ej'
    exact (by exact_mod_cast hp.ne' : (stride M i:ℝ) ≠ 0) ej'.symm
  | succ j =>
    have ht₃ : 1 < scale (2*w)*(bcz^[j] x).2 := by
      rw [over_iff hw']
      have he' : y.1 = (bcz^[j] x).2 := by rw [← ej,iterate_succ_apply']; rfl
      linarith
    have hpos : 0 < missed (scale (2*w)) x n := by
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨j,Finset.mem_range.mpr hj',by rw [if_pos ht₃]; decide⟩
    omega

def square (J : ℕ) : Set (ℝ × ℝ) := Ioc 0 (J:ℝ) ×ˢ Ioc 0 (J:ℝ)

lemma unit_index {J : ℕ} {x : ℝ} (hx : x ∈ Ioc 0 (J:ℝ)) :
    ∃ i ∈ Finset.range J, x ∈ Ioc (i:ℝ) (i+1) := by
  let i := ⌈x⌉₊ - 1
  have h := Nat.ceil_pos.mpr hx.1
  have h₁ : ⌈x⌉₊ ≤ J := Nat.ceil_le.mpr hx.2
  have he : (i:ℝ)+1 = ⌈x⌉₊ := by exact_mod_cast (show i+1 = ⌈x⌉₊ by unfold i; omega)
  refine ⟨i,Finset.mem_range.mpr (by unfold i; omega),?_,by rw [he]; exact Nat.le_ceil x⟩
  by_contra! h'
  have := Nat.ceil_le.mpr h'
  unfold i at this
  omega

lemma tile_sum (J : ℕ) {S : Set (ℝ × ℝ)} {c : ℝ} (h : ∀ a b, (tile a b).real S ≤ c) :
    volume (S ∩ square J) ≤ ENNReal.ofReal ((J:ℝ)*(J*c)) := by
  let R := fun i j : ℕ => Ioc (i:ℝ) (i+1) ×ˢ Ioc (j:ℝ) (j+1)
  have hs : S ∩ square J ⊆ ⋃ i ∈ Finset.range J, ⋃ j ∈ Finset.range J, S ∩ R i j := by
    rintro x ⟨hx,hx₁,hx₂⟩
    obtain ⟨i,hi,hi'⟩ := unit_index hx₁
    obtain ⟨j,hj,hj'⟩ := unit_index hx₂
    exact mem_biUnion hi (mem_biUnion hj ⟨hx,hi',hj'⟩)
  have hr (i j : ℕ) : volume (S ∩ R i j) ≤ ENNReal.ofReal c := by
    have he : tile i j = volume.restrict (R i j) := by
      unfold tile cell R
      rw [Measure.prod_restrict]; rfl
    rw [← Measure.restrict_apply' (show MeasurableSet (R i j) from measurableSet_Ioc.prod measurableSet_Ioc),← he,
      ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h _ _)
  calc
    _ ≤ _ := measure_mono hs
    _ ≤ ∑ _i ∈ Finset.range J, ∑ _j ∈ Finset.range J, ENNReal.ofReal c := by
      refine (measure_biUnion_finset_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (measure_biUnion_finset_le ..).trans (Finset.sum_le_sum fun j _ => hr i j)
    _ = _ := by simp [nsmul_eq_mul,ENNReal.ofReal_mul]

lemma chart_small {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set (ℝ × ℝ), MeasurableSet S → volume S ≤ ENNReal.ofReal δ →
      μ.real (chart ⁻¹' S) < ε := by
  by_contra! h
  choose S hm hv hl using fun j : ℕ => h ((2:ℝ)⁻¹ ^ j) (by positivity)
  have hs : (∑' j, volume (S j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹:ℝ≥0∞)^j)
      (by rw [ENNReal.tsum_geometric_two]; norm_num) (ENNReal.tsum_le_tsum fun j => ?_)
    apply (hv j).trans_eq
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  have he' : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, chart x ∉ S j :=
    measure_eq_zero_iff_ae_notMem.mp (chart_null (S := {z | ¬ ∀ᶠ j in atTop, z ∉ S j})
      (show volume {z | ¬ ∀ᶠ j in atTop, z ∉ S j} = 0 from ae_eventually_notMem hs)) |>.mono
        fun _ hx => not_not.mp hx
  let f := fun j => (chart ⁻¹' S j).indicator (1 : (ℝ × ℝ) → ℝ)
  have ht : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun j => ((integrable_const _).indicator (chart_meas (hm j))).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards with x
      by_cases h : x ∈ chart ⁻¹' S j <;> simp [f,h]
    · filter_upwards [he'] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with j hj
      exact (indicator_of_notMem (show x ∉ chart ⁻¹' S j from hj) _).symm
  rw [integral_zero] at ht
  apply he.not_ge
  refine ge_of_tendsto' ht fun j => ?_
  rw [show (∫ x, f j x ∂μ) = _ from integral_indicator_one (chart_meas (hm j))]
  exact hl j

def zeroSet (w : ℝ) (n : ℕ) := {x | missed (scale w) x n = 0}

lemma zero_small {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, μ.real (zeroSet (C/n) n) ≤ ε := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (dens/(ε/2))
  have hd := dens_pos
  have hj : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have hj' : 0 < J := by exact_mod_cast hj
  let A := {x : (ℝ × ℝ) | x.1 ≤ 1/J}
  have ha : μ.real A < ε/2 := by
    rw [mu_real]
    have h : A ∩ fareyTriangle ⊆ Ioc 0 (1/(J:ℝ)) ×ˢ Ioc (0:ℝ) 1 := fun _ h =>
      ⟨⟨h.2.1,h.1⟩,h.2.2.2.1,h.2.2.2.2.1⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (measureReal_mono h (rect_fin _ _ _ _)) hd.le) ?_
    rw [rect (by positivity) (by norm_num),sub_zero,sub_zero,mul_one,← mul_div_assoc,mul_one,
      div_lt_iff₀ hj]
    linarith [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hJ]
  obtain ⟨δ,hδ,hg⟩ := chart_small (half_pos he)
  obtain ⟨K,hK⟩ := exists_nat_gt (7*J*J/δ)
  have hk : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have hk' : 0 < K := by exact_mod_cast hk
  let M := K.factorial
  have hm : 0 < M := Nat.factorial_pos _
  let L := 2*J*M
  have hp : 0 < L := by unfold L; positivity
  let C := 4*(K:ℝ)*L
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop ((2*K+K*M)*L),
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C))] with n hn hn'
  let N := n/L
  have hb : 2*K+K*M ≤ N := (Nat.le_div_iff_mul_le hp).mpr hn
  have hN : 0 < N := by omega
  have hn'' : 0 < (n:ℝ) := hc.trans hn'
  let w := (K:ℝ)/N
  have hw : 0 < w := by unfold w; positivity
  have heq : (N:ℝ)*w = K := by unfold w; field_simp
  have hl : n ≤ 2*N*L := (Nat.lt_mul_div_succ n hp).le.trans
    (by simpa [N,mul_comm,mul_left_comm,mul_assoc] using
      Nat.mul_le_mul_left L (show N+1 ≤ 2*N by omega))
  have hw' : 2*w ≤ C/n := by
    rw [le_div_iff₀ hn'']
    have h₁ : (n:ℝ) ≤ 2*N*L := by exact_mod_cast hl
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*w)).trans_eq
      (by unfold C; rw [← heq]; ring)
  have hc' : C/n < 1 := (div_lt_one hn'').mpr hn'
  let S := blank K M N w ∩ square J
  have ms : MeasurableSet S := (blank_meas ..).inter (measurableSet_Ioc.prod measurableSet_Ioc)
  have hs : volume S ≤ ENNReal.ofReal δ := by
    refine (tile_sum J (fun a b => blank_bound a b hm hk' hN (by omega) hw.le
      (by linarith) heq)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hk]
    linarith [(div_lt_iff₀ hδ).mp hK]
  have sub : zeroSet (C/n) n ∩ fareyTriangle ⊆ A ∪ chart ⁻¹' S := by
    rintro x ⟨hx,hx'⟩
    by_cases hx₀ : x ∈ A
    · exact Or.inl hx₀
    right
    have hx₁ := lt_of_not_ge (show ¬ x.1 ≤ 1/(J:ℝ) from hx₀)
    have hx₂ := (div_lt_iff₀ hj).mp hx₁
    have hx₃ := hx'.1
    have hx₄ := hx'.2.2.1
    refine ⟨blank_needed rfl hj' (Nat.mul_div_le n L) hw (hw'.trans_lt hc') hx' hx₁ ?_,
      ⟨div_pos hx₄ hx₃,(div_le_iff₀ hx₃).mpr (by linarith [hx'.2.2.2.1])⟩,
      one_div_pos.mpr hx₃,(div_le_iff₀ hx₃).mpr (by linarith)⟩
    apply Nat.eq_zero_of_le_zero
    refine le_trans ?_ (show missed (scale (C/n)) x n ≤ 0 from le_of_eq hx)
    apply Finset.sum_le_sum
    intro j _
    simp only [over_iff hc',over_iff (hw'.trans_lt hc')]
    split_ifs <;> first | decide | linarith
  have e : μ.real (zeroSet (C/n) n) = μ.real (zeroSet (C/n) n ∩ fareyTriangle) := by
    rw [mu_real,mu_real,inter_assoc,inter_self]
  rw [e]
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (by linarith [hg S ms hs]))

/- 在生成代数上的一致绝对连续性足以把有限可加的不变函数延拓为不变测度。 -/
section Extension
variable {α : Type*} [mα : MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
  {𝒜 : Set (Set α)} {f : Set α → ℝ}

def BoundedBy (ν : Measure α) (𝒜 : Set (Set α)) (f : Set α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s ∈ 𝒜, f s ≤ ε + C*ν.real s

lemma vanishing (ha : IsSetAlgebra 𝒜) (hg : mα = MeasurableSpace.generateFrom 𝒜)
    (hp : ∀ s ∈ 𝒜, 0 ≤ f s) (hb : BoundedBy ν 𝒜 f)
    {s : ℕ → Set α} (hs : ∀ n, s n ∈ 𝒜) (hd : Antitone s) (he : (⋂ n, s n) = ∅) :
    Tendsto (fun n => ENNReal.ofReal (f (s n))) atTop (𝓝 0) := by
  have hm := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν ha hg
  have h := tendsto_measure_iInter_atTop (μ := ν)
    (fun i => (hm.measurable _ (hs i)).nullMeasurableSet) hd ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  have hν : Tendsto (fun i => ν.real (s i)) atTop (𝓝 0) := by
    simpa [measureReal_def,comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,hC,hc⟩ := hb _ (half_pos hε)
  filter_upwards [hν.eventually (gt_mem_nhds (show 0 < ε/2/C by positivity))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp _ (hs i))]
  linarith [hc _ (hs i),(lt_div_iff₀ hC).mp hi]

lemma extension_ac (ha : IsSetAlgebra 𝒜) (hg : mα = MeasurableSpace.generateFrom 𝒜)
    (hb : BoundedBy ν 𝒜 f) {ξ : Measure α} [IsFiniteMeasure ξ]
    (he : ∀ s ∈ 𝒜, ξ.real s = f s) : ξ ≪ ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro s ms hs
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C,hC,hc⟩ := hb (ε/3) (by positivity)
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (ν+ξ) ha hg
  obtain ⟨t,ht,ht'⟩ := hd.approx s ms (measure_ne_top _ _) (min (ε/3) (ε/3/C)) (by positivity)
  have h₁ : ν.real (s ∆ t) < ε/3/C := by
    rw [Measure.add_apply] at ht'
    exact (lt_min_iff.mp (ENNReal.toReal_lt_of_lt_ofReal
      (lt_of_le_of_lt le_self_add ht'))).2
  have h₂ : ξ.real (s ∆ t) < ε/3 := by
    rw [Measure.add_apply] at ht'
    exact (lt_min_iff.mp (ENNReal.toReal_lt_of_lt_ofReal
      (lt_of_le_of_lt le_add_self ht'))).1
  have h₃ (ρ : Measure α) [IsFiniteMeasure ρ] : |ρ.real s - ρ.real t| ≤ ρ.real (s ∆ t) :=
    abs_measureReal_sub_le_measureReal_symmDiff ms.nullMeasurableSet
      (hd.measurable _ ht).nullMeasurableSet
  have h₄ := (abs_le.mp (h₃ ν)).1
  rw [(measureReal_eq_zero_iff (measure_ne_top ν _)).mpr hs] at h₄
  have h₅ := hc _ ht
  rw [← he _ ht] at h₅
  linarith [(abs_le.mp (h₃ ξ)).2,mul_le_mul_of_nonneg_left h₄ hC.le,(lt_div_iff₀ hC).mp h₁]

lemma invariant_content {R : α → α} (hr : Ergodic R ν)
    (ha : IsSetAlgebra 𝒜) (hg : mα = MeasurableSpace.generateFrom 𝒜)
    (hp : ∀ s ∈ 𝒜, 0 ≤ f s)
    (hadd : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, Disjoint s t → f (s ∪ t) = f s + f t)
    (hb : BoundedBy ν 𝒜 f)
    (hi : ∀ s ∈ 𝒜, R ⁻¹' s ∈ 𝒜 ∧ f (R ⁻¹' s) = f s) :
    ∀ s ∈ 𝒜, f s = f univ * ν.real s := by
  have h₀ := hadd ∅ ha.empty_mem ∅ ha.empty_mem (by simp)
  rw [union_self] at h₀
  let m := ha.isSetRing.addContent_of_union (fun s => ENNReal.ofReal (f s))
    (by rw [show f ∅ = 0 by linarith, ENNReal.ofReal_zero])
    (fun {s t} hs ht h => by rw [hadd s hs t ht h, ENNReal.ofReal_add (hp _ hs) (hp _ ht)])
  have hm : m.IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum ha.isSetRing fun _ h h' h'' =>
      addContent_iUnion_eq_sum_of_tendsto_zero ha.isSetRing m
        (fun _ _ => ENNReal.ofReal_ne_top) (fun _ => vanishing ha hg hp hb) h h' h''
  let ξ := m.measure ha.isSetRing.isSetSemiring hg.le hm
  have he (s) (hs : s ∈ 𝒜) : ξ s = ENNReal.ofReal (f s) :=
    m.measure_eq ha.isSetRing.isSetSemiring hg hm hs
  have : IsFiniteMeasure ξ := ⟨by rw [he _ ha.univ_mem]; exact ENNReal.ofReal_lt_top⟩
  have he' (s) (hs : s ∈ 𝒜) : ξ.real s = f s := by
    rw [measureReal_def,he _ hs,ENNReal.toReal_ofReal (hp _ hs)]
  have hi' : MeasurePreserving R ξ ξ := by
    refine ⟨hr.measurable,Measure.ext_of_generateFrom_of_iUnion 𝒜 (fun _ => univ) hg
      ha.isSetRing.isSetSemiring.isPiSystem (by ext x; simp) (fun _ => ha.univ_mem)
      (fun _ => measure_ne_top _ _) ?_⟩
    intro s hs
    have ms := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite ν ha hg).measurable s hs
    rw [Measure.map_apply hr.measurable ms,he _ (hi _ hs).1,he _ hs,(hi _ hs).2]
  obtain ⟨c,hc⟩ := hr.eq_smul_of_absolutelyContinuous hi' (extension_ac ha hg hb he')
  intro s hs
  rw [← he' _ hs,← he' _ ha.univ_mem,hc]
  simp [measureReal_def,ENNReal.toReal_mul]

end Extension

def measurableSets : Set (Set (ℝ × ℝ)) := {s | MeasurableSet s}

lemma invariant_base {f : Set (ℝ × ℝ) → ℝ} (hp : ∀ s, MeasurableSet s → 0 ≤ f s)
    (hadd : ∀ s, MeasurableSet s → ∀ t, MeasurableSet t → Disjoint s t → f (s ∪ t) = f s + f t)
    (hb : BoundedBy μ measurableSets f) (hi : ∀ s, MeasurableSet s → f (bcz ⁻¹' s) = f s) :
    ∀ s, MeasurableSet s → f s = f univ * μ.real s := by
  have ha : IsSetAlgebra measurableSets :=
    ⟨show MeasurableSet (∅ : Set (ℝ × ℝ)) from MeasurableSet.empty,
      fun s h => (show MeasurableSet s from h).compl,
      fun s t h k => (show MeasurableSet s from h).union (show MeasurableSet t from k)⟩
  have hg : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom measurableSets :=
    le_antisymm (fun _ h => MeasurableSpace.measurableSet_generateFrom h)
      (MeasurableSpace.generateFrom_le fun _ h => h)
  exact invariant_content ergodicT ha hg hp hadd hb (fun s h => ⟨measT h,hi s h⟩)

inductive Panel : Set ((ℝ × ℝ) × (ℝ × ℝ)) → Prop
  | rect {B A : Set (ℝ × ℝ)} (hb : MeasurableSet B) (ha : MeasurableSet A) : Panel (B ×ˢ A)
  | join {S U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hs : Panel S) (hu : Panel U) (hd : Disjoint S U) : Panel (S ∪ U)

lemma Panel.meas {E : Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : Panel E) : MeasurableSet E := by
  induction h with
  | rect hb ha => exact hb.prod ha
  | join _ _ _ h k => exact h.union k

lemma Panel.pre {E : Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : Panel E) : Panel ((Prod.map bcz bcz) ⁻¹' E) := by
  induction h with
  | rect hb ha => exact .rect (measT hb) (measT ha)
  | join _ _ hd h k => exact .join h k (hd.preimage _)

lemma Panel.cutRect {E : Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : Panel E) {B A : Set (ℝ × ℝ)}
    (hb : MeasurableSet B) (ha : MeasurableSet A) : Panel (E \ (B ×ˢ A)) := by
  induction h with
  | @rect U V hu hv =>
    have e : U ×ˢ V \ B ×ˢ A = (U \ B) ×ˢ V ∪ (U ∩ B) ×ˢ (V \ A) := by
      ext z
      simp only [Set.mem_sdiff,mem_prod,mem_union,mem_inter_iff]
      tauto
    rw [e]
    exact .join (.rect (hu.diff hb) hv) (.rect (hu.inter hb) (hv.diff ha))
      (disjoint_left.mpr fun _ h k => h.1.2 k.1.2)
  | join _ _ hd h k =>
    rw [union_sdiff_distrib]
    exact .join h k (hd.mono sdiff_subset sdiff_subset)

lemma Panel.sub {E F : Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : Panel E) (k : Panel F) : Panel (E \ F) := by
  induction k generalizing E with
  | rect hb ha => exact h.cutRect hb ha
  | join _ _ _ i j => rw [← sdiff_sdiff]; exact j (i h)

def panels : Set (Set ((ℝ × ℝ) × (ℝ × ℝ))) := {S | Panel S}

lemma panel_alg : IsSetAlgebra panels where
  empty_mem := by
    change Panel ∅
    simpa using Panel.rect (B := ∅) (A := univ) MeasurableSet.empty MeasurableSet.univ
  compl_mem := by
    intro s h
    have hu : Panel univ := by
      simpa using Panel.rect (B := univ) (A := univ) MeasurableSet.univ MeasurableSet.univ
    change Panel sᶜ
    rw [compl_eq_univ_sdiff]
    exact hu.sub h
  union_mem := by
    intro s t h k
    rw [← union_sdiff_self]
    exact Panel.join h (Panel.sub k h) (disjoint_left.mpr fun _ h k => k.2 h)

lemma panel_gen : (inferInstance : MeasurableSpace ((ℝ × ℝ) × (ℝ × ℝ))) = MeasurableSpace.generateFrom panels := by
  apply le_antisymm
  · refine (generateFrom_prod (α := (ℝ × ℝ)) (β := (ℝ × ℝ))).symm.le.trans (MeasurableSpace.generateFrom_mono ?_)
    rintro _ ⟨B,hb,A,ha,rfl⟩
    exact Panel.rect hb ha
  · exact MeasurableSpace.generateFrom_le fun _ h => Panel.meas h

/- 取任意趋于无穷的超滤，所有事件概率在同一个超滤上取极限。 -/
noncomputable def freq (L : Ultrafilter ℕ) (E : ℕ → Set (ℝ × ℝ)) : ℝ :=
  (L.map (fun n => μ (E n))).lim.toReal

lemma freq_lim (L : Ultrafilter ℕ) (E : ℕ → Set (ℝ × ℝ)) :
    Tendsto (fun n => μ.real (E n)) L (𝓝 (freq L E)) := by
  have h : Tendsto (fun n => μ (E n)) L (𝓝 (L.map fun n => μ (E n)).lim) :=
    (L.map _).le_nhds_lim
  have h' : (L.map fun n => μ (E n)).lim ≤ 1 := le_of_tendsto' h fun _ => prob_le_one
  exact (ENNReal.tendsto_toReal (h'.trans_lt ENNReal.one_lt_top).ne).comp h

lemma freq_pos (L : Ultrafilter ℕ) (E : ℕ → Set (ℝ × ℝ)) : 0 ≤ freq L E := ENNReal.toReal_nonneg

lemma freq_add (L : Ultrafilter ℕ) (G : ℕ → Set (ℝ × ℝ)) {α : Type*} [MeasurableSpace α]
    (F : ℕ → (ℝ × ℝ) → α) (mg : ∀ n, MeasurableSet (G n)) (mf : ∀ n, Measurable (F n))
    {A B : Set α} (mb : MeasurableSet B) (hd : Disjoint A B) :
    freq L (fun n => G n ∩ (F n ⁻¹' (A ∪ B))) =
      freq L (fun n => G n ∩ (F n ⁻¹' A)) + freq L (fun n => G n ∩ (F n ⁻¹' B)) := by
  apply tendsto_nhds_unique (freq_lim _ _)
  refine ((freq_lim L _).add (freq_lim L _)).congr' (Eventually.of_forall fun n => ?_)
  simp only [preimage_union,inter_union_distrib_left]
  exact (measureReal_union ((hd.preimage (F n)).mono inter_subset_right inter_subset_right)
    ((mg n).inter (mf n mb))).symm

lemma freq_eq (L : Ultrafilter ℕ) {E F : ℕ → Set (ℝ × ℝ)}
    (h : Tendsto (fun n => |μ.real (E n) - μ.real (F n)|) L (𝓝 0)) :
    freq L E = freq L F :=
  sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique ((freq_lim L E).sub (freq_lim L F)).abs h))

noncomputable def path (n : ℕ) (x : (ℝ × ℝ)) : ((ℝ × ℝ) × (ℝ × ℝ)) := (x,bcz^[n] x)
lemma path_meas (n : ℕ) : Measurable (path n) := measurable_id.prodMk (measT.iterate n)
noncomputable def joining (L : Ultrafilter ℕ) (E : Set ((ℝ × ℝ) × (ℝ × ℝ))) :=
  freq L (fun n => path n ⁻¹' E)

lemma joining_eq (L : Ultrafilter ℕ) (hb : BoundedBy (μ.prod μ) panels (joining L)) :
    ∀ s ∈ panels, joining L s = (μ.prod μ).real s := by
  have ha (s : Set ((ℝ × ℝ) × (ℝ × ℝ))) (_ : s ∈ panels) (t : Set ((ℝ × ℝ) × (ℝ × ℝ))) (ht : t ∈ panels) (hd : Disjoint s t) :
      joining L (s ∪ t) = joining L s + joining L t := by
    simpa only [univ_inter,joining] using freq_add L (fun _ => univ) path
      (fun _ => MeasurableSet.univ) path_meas (Panel.meas ht) hd
  have hi (s) (hs : s ∈ panels) : (Prod.map bcz bcz) ⁻¹' s ∈ panels ∧ joining L ((Prod.map bcz bcz) ⁻¹' s) = joining L s := by
    refine ⟨Panel.pre hs,tendsto_nhds_unique (freq_lim L _) ?_⟩
    refine (freq_lim L _).congr' (Eventually.of_forall fun n => ?_)
    have e : path n ⁻¹' ((Prod.map bcz bcz) ⁻¹' s) = bcz ⁻¹' (path n ⁻¹' s) := by
      ext x
      change (bcz x,bcz (bcz^[n] x)) ∈ s ↔ (bcz x,bcz^[n] (bcz x)) ∈ s
      rw [← iterate_succ_apply' bcz n x,iterate_succ_apply bcz n x]
    dsimp only
    rw [e,preserves.measureReal_preimage (path_meas n (Panel.meas hs)).nullMeasurableSet]
  have hu : joining L univ = 1 := by
    apply tendsto_nhds_unique (freq_lim L _)
    simp
  intro s hs
  rw [invariant_content (f := joining L) weakMix panel_alg panel_gen (fun _ _ => freq_pos L _) ha hb hi s hs,
    hu,one_mul]

noncomputable def dil (C : ℝ) (n : ℕ) (x : (ℝ × ℝ)) := scale (C/n) • x
noncomputable def count (C : ℝ) (n : ℕ) (x : (ℝ × ℝ)) := missed (scale (C/n)) x n
def good (C : ℝ) (n : ℕ) := fareyTriangle \ bad (C/n) n

lemma good_meas (C : ℝ) (n : ℕ) : MeasurableSet (good C n) := by
  have h := strip_meas (C/n)
  exact triangle_meas.diff ((MeasurableSet.biUnion (Finset.countable_toSet _)
    fun j _ => (measT.iterate j) (h.inter (measT h))).union
      ((h.union (measT h)).union ((measT.iterate n) (h.union (measT h)))))

lemma dil_meas (C : ℝ) (n : ℕ) : Measurable (dil C n) := measurable_const_smul _

lemma good_dil {C : ℝ} (hc : 0 < C) {n : ℕ} (hn : C/n < 1) {x : (ℝ × ℝ)} (hx : x ∈ good C n) :
    dil C n x ∈ fareyTriangle := by
  have hr := scale_ge (by positivity) hn
  have hp := hx.1
  have a : scale (C/n)*x.1 ≤ 1 :=
    le_of_not_gt fun h => hx.2 (.inr (.inl (.inl ((over_iff hn).mp h))))
  have b : scale (C/n)*x.2 ≤ 1 :=
    le_of_not_gt fun h => hx.2 (.inr (.inl (.inr ((over_iff hn).mp h))))
  have c : 0 < scale (C/n) := by linarith
  exact ⟨mul_pos c hp.1, a, mul_pos c hp.2.2.1,b,
    show 1 < scale (C/n)*x.1 + scale (C/n)*x.2 by nlinarith [hp.2.2.2.2]⟩

lemma good_dom {C : ℝ} (hc : 0 < C) {n : ℕ} (hn : C/n < 1) (A : Set (ℝ × ℝ)) :
    μ.real (good C n ∩ dil C n ⁻¹' A) ≤ μ.real A := by
  refine le_trans ?_ (mu_scale (scale_ge (by positivity) hn) A)
  exact measureReal_mono fun _ h => ⟨h.2,good_dil hc hn h.1⟩

lemma ratio_lim (C : ℝ) : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma ratio_small (C : ℝ) : ∀ᶠ n : ℕ in atTop, C/n < 1 :=
  (ratio_lim C).eventually (gt_mem_nhds zero_lt_one)

lemma good_lim {C : ℝ} (hc : 0 < C) :
    Tendsto (fun n => μ.real (good C n)ᶜ) atTop (𝓝 0) := by
  have h := ratio_lim C
  have h₁ : Tendsto (fun n : ℕ => dens*((C+2*(C/n))*(C/n)) + 4*(dens*(C/n))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := C)).add (h.const_mul 2)).mul h |>.const_mul dens).add
      ((h.const_mul dens).const_mul 4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
      (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₂ : (good C n)ᶜ ≤ᵐ[μ] bad (C/n) n := by
    filter_upwards [supported] with x hx h
    exact not_not.mp fun hh => h ⟨hx,hh⟩
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h₂)).trans
    ((bad_bound (by positivity) n).trans_eq ?_)
  have h₃ : (n:ℝ) ≠ 0 := by positivity
  field_simp

def mismatch (C : ℝ) (A : Set (ℝ × ℝ)) (n : ℕ) := (A ∆ (dil C n ⁻¹' A))

lemma mismatch_meas (C : ℝ) {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) (n : ℕ) :
    MeasurableSet (mismatch C A n) := ha.symmDiff (dil_meas _ _ ha)

lemma mismatch_lim {C : ℝ} (hc : 0 < C) {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    Tendsto (fun n => μ.real (mismatch C A n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => scale (C/n)) atTop (𝓝 1) := by
    simpa [scale] using ((tendsto_const_nhds (x := (1:ℝ))).sub (ratio_lim C)).inv₀
      (by norm_num : (1:ℝ)-0 ≠ 0)
  have aux {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, μ.real (B \ dil C n ⁻¹' B) < ε := by
    obtain ⟨K,S,_,_,_,hk,hk',hs,d,hd,ht⟩ := safe_sets hb (half_pos he) (half_pos he)
    filter_upwards [ratio_small C,hlim.eventually (gt_mem_nhds (show 1 < 1+d by linarith))]
      with n hn hn'
    have hr := scale_ge (by positivity) hn
    have h : B \ dil C n ⁻¹' B ⊆ (B \ K) ∪ dil C n ⁻¹' (S ∩ fareyTriangle) := by
      rintro x ⟨hx,hx'⟩
      by_cases h : x ∈ K
      · have hm := (ht x h).2 _ (close_scale hr hn' (hk h))
        exact Or.inr ⟨hm.2.resolve_left hx',hm.1⟩
      · exact Or.inl ⟨hx,h⟩
    refine (measureReal_mono h).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
    exact lt_of_le_of_lt (add_le_add le_rfl (mu_scale hr S)) (by linarith)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [aux ha (half_pos he),aux ha.compl (half_pos he)] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have h : mismatch C A n ⊆ (A \ dil C n ⁻¹' A) ∪ (Aᶜ \ dil C n ⁻¹' Aᶜ) := by
    rw [mismatch,preimage_compl]; tauto_set
  exact (measureReal_mono h).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

section Limits
variable {L : Ultrafilter ℕ} (hL : (L : Filter ℕ) ≤ atTop) {C : ℝ} (hc : 0 < C)
include hL

lemma freq_congr {E F Z : ℕ → Set (ℝ × ℝ)} (hz : Tendsto (fun n => μ.real (Z n)) atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∀ x, x ∉ Z n → (x ∈ E n ↔ x ∈ F n)) : freq L E = freq L F := by
  apply freq_eq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hz.mono_left hL)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hs.filter_mono hL] with n hn
  have he : E n ⊆ F n ∪ Z n := fun x h => or_iff_not_imp_right.mpr fun h' => (hn x h').mp h
  have hf : F n ⊆ E n ∪ Z n := fun x h => or_iff_not_imp_right.mpr fun h' => (hn x h').mpr h
  have h₁ := (measureReal_mono (μ := μ) he).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := μ) hf).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

include hc

lemma dil_freq (A : ℕ → Set (ℝ × ℝ)) (ma : ∀ n, MeasurableSet (A n)) :
    freq L (fun n => good C n ∩ dil C n ⁻¹' (A n)) = freq L A := by
  have h (E : ℕ → Set (ℝ × ℝ)) :
      freq L (fun n => good C n ∩ dil C n ⁻¹' E n) ≤ freq L E := by
    apply le_of_tendsto_of_tendsto (freq_lim L _) (freq_lim L _)
    filter_upwards [(ratio_small C).filter_mono hL] with n hn
    exact good_dom hc hn _
  apply le_antisymm (h A)
  have h₁ := h (fun n => (A n)ᶜ)
  have h₂ : freq L A + freq L (fun n => (A n)ᶜ) = 1 := by
    apply tendsto_nhds_unique ((freq_lim L _).add (freq_lim L _))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      by dsimp only; rw [measureReal_add_measureReal_compl (ma n),probReal_univ])
  have h₃ : freq L (good C) = 1 := by
    apply tendsto_nhds_unique (freq_lim L _)
    have h' := (tendsto_const_nhds (x := (1:ℝ))).sub ((good_lim hc).mono_left hL)
    rw [sub_zero] at h'
    exact h'.congr' (Eventually.of_forall fun n => by
      have hm := measureReal_add_measureReal_compl (μ := μ) (good_meas C n)
      rw [probReal_univ] at hm
      linarith)
  have h₅ : freq L (good C) = freq L (fun n => good C n ∩ dil C n ⁻¹' A n) +
      freq L (fun n => good C n ∩ dil C n ⁻¹' (A n)ᶜ) := by
    apply tendsto_nhds_unique (freq_lim L _)
    refine ((freq_lim L _).add (freq_lim L _)).congr' (Eventually.of_forall fun n => ?_)
    rw [preimage_compl,add_comm]
    exact measureReal_sdiff_add_inter (dil_meas C n (ma n))
  linarith only [h₁,h₂,h₃,h₅]

noncomputable def moved (C : ℝ) (n : ℕ) (x : (ℝ × ℝ)) : ((ℝ × ℝ) × (ℝ × ℝ)) := (x,bcz^[n] (dil C n x))

lemma moved_freq {B A : Set (ℝ × ℝ)} (hb : MeasurableSet B) (ha : MeasurableSet A) :
    freq L (fun n => good C n ∩ moved C n ⁻¹' (B ×ˢ A)) = joining L (B ×ˢ A) := by
  unfold joining
  rw [← dil_freq hL hc _ (fun n => path_meas n (hb.prod ha))]
  apply freq_congr hL (Z := mismatch C B) (mismatch_lim hc hb)
  filter_upwards with n
  intro x hx
  have h : x ∈ B ↔ dil C n x ∈ B := by
    simp only [mismatch,mem_symmDiff,mem_preimage] at hx
    tauto
  change (x ∈ good C n ∧ x ∈ B ∧ bcz^[n] (dil C n x) ∈ A) ↔
    (x ∈ good C n ∧ dil C n x ∈ B ∧ bcz^[n] (dil C n x) ∈ A)
  rw [h]

lemma finish_freq {B A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    freq L (fun n => good C n ∩ (path n ⁻¹' (B ×ˢ A))) =
    freq L (fun n => good C n ∩ {x | x ∈ B ∧ dil C n (bcz^[n] x) ∈ A}) := by
  apply freq_congr hL (Z := fun n => bcz^[n] ⁻¹' mismatch C A n)
  · simp_rw [fun n => mu_pre (mismatch_meas C ha n) n]
    exact mismatch_lim hc ha
  filter_upwards with n
  intro x hx
  have h : bcz^[n] x ∈ A ↔ dil C n (bcz^[n] x) ∈ A := by
    simp only [mismatch,mem_symmDiff,mem_preimage] at hx
    tauto
  change (x ∈ good C n ∧ x ∈ B ∧ bcz^[n] x ∈ A) ↔ (x ∈ good C n ∧ x ∈ B ∧ dil C n (bcz^[n] x) ∈ A)
  rw [h]

lemma trim_freq (E : ℕ → Set (ℝ × ℝ)) :
    freq L (fun n => good C n ∩ E n) = freq L E := by
  apply freq_congr hL (Z := fun n => (good C n)ᶜ) (good_lim hc)
  filter_upwards with n
  intro x hx
  exact and_iff_right (not_not.mp hx)

end Limits

/- 第 l 层由删除次数至少为 l+1 的点组成。平移一次只改变首尾两项。 -/
def layer (C : ℝ) (l n : ℕ) := {x | l < count C n x}
lemma layer_meas (C : ℝ) (l n : ℕ) : MeasurableSet (layer C l n) :=
  measurableSet_lt measurable_const (missed_meas _ _)

lemma layer_budget {C : ℝ} (hc : 0 < C) {n : ℕ} (hn : C/n < 1) (M : ℕ) :
    ∑ l ∈ Finset.range M, μ.real (layer C l n) ≤ dens*C := by
  classical
  let E := fun j => bcz^[j+1] ⁻¹' strip (C/n)
  have me (j) : MeasurableSet (E j) := (measT.iterate _) (strip_meas _)
  · have h₁ (x : (ℝ × ℝ)) : (∑ l ∈ Finset.range M, (layer C l n).indicator (1 : (ℝ × ℝ) → ℝ) x) ≤
        ∑ j ∈ Finset.range n, (E j).indicator (1 : (ℝ × ℝ) → ℝ) x := by
      have h₂ : (∑ j ∈ Finset.range n, (E j).indicator (1 : (ℝ × ℝ) → ℝ) x) = count C n x := by
        simp only [count,missed,Nat.cast_sum,indicator,Pi.one_apply,E,mem_preimage,strip,
          mem_ofPred_eq,iterate_succ_apply',over_iff hn,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        rfl
      rw [h₂]
      have hi (l : ℕ) : (layer C l n).indicator (1 : (ℝ × ℝ) → ℝ) x =
          if l < count C n x then (1:ℝ) else 0 := by
        by_cases h : l < count C n x <;> simp [indicator,layer,h]
      simp_rw [hi]
      rw [Finset.sum_boole (fun l => l < count C n x)]
      exact_mod_cast (Finset.card_le_card (show
        (Finset.range M).filter (fun l => l < count C n x) ⊆ Finset.range (count C n x)
        from fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans
        (Finset.card_range _).le
    have h₃ (l) (_ : l ∈ Finset.range M) : Integrable ((layer C l n).indicator (1 : (ℝ × ℝ) → ℝ)) μ :=
      (integrable_const _).indicator (layer_meas ..)
    have h₄ (j) (_ : j ∈ Finset.range n) : Integrable ((E j).indicator (1 : (ℝ × ℝ) → ℝ)) μ :=
      (integrable_const _).indicator (me j)
    have h := integral_mono (integrable_finsetSum _ h₃) (integrable_finsetSum _ h₄) h₁
    rw [integral_finsetSum _ h₃,integral_finsetSum _ h₄] at h
    simp_rw [fun l => integral_indicator_one (μ := μ) (layer_meas C l n),
      fun j => integral_indicator_one (μ := μ) (me j),E,fun j => mu_pre (strip_meas (C/n)) j,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (strip_upper (by positivity)) (by positivity)).trans ?_)
    by_cases hn' : n = 0
    · simp [hn',mul_nonneg dens_pos.le hc.le]
    · apply le_of_eq; field_simp

lemma layer_shift {C : ℝ} (hc : 0 < C) (l : ℕ) :
    Tendsto (fun n => μ.real (layer C l n ∆ (bcz ⁻¹' layer C l n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*(dens*(C/n))) atTop (𝓝 0) := by
    simpa using ((ratio_lim C).const_mul dens).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [ratio_small C] with n hn
  let S := bcz ⁻¹' strip (C/n)
  have sub : layer C l n ∆ (bcz ⁻¹' layer C l n) ⊆ S ∪ (bcz^[n] ⁻¹' S) := by
    intro x hx
    by_contra! h'
    have h₁ : ¬ 1 < scale (C/n)*x.2 := fun h => h' (.inl ((over_iff hn).mp h))
    have h₂ : ¬ 1 < scale (C/n)*(bcz^[n] x).2 := fun h => h' (.inr ((over_iff hn).mp h))
    have e : count C n x = count C n (bcz x) := by
      have h₃ := missed_succ (scale (C/n)) x n
      rw [if_neg h₂,add_zero] at h₃
      rw [count,← h₃,missed,Finset.sum_range_succ',iterate_zero_apply,if_neg h₁,add_zero]
      simp only [iterate_succ_apply,count,missed]
      rfl
    simp only [mem_symmDiff,layer,mem_ofPred_eq,mem_preimage,e] at hx
    tauto
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [mu_pre (measT (strip_meas _)),show μ.real S = _ from mu_pre (strip_meas (C/n)) 1]
  linarith [strip_upper (show 0 ≤ C/n by positivity)]

noncomputable def massAt (L : Ultrafilter ℕ) (C : ℝ) (l : ℕ) (B : Set (ℝ × ℝ)) :=
  freq L (fun n => layer C l n ∩ B)

section Levels
variable {L : Ultrafilter ℕ} (hL : (L : Filter ℕ) ≤ atTop) {C : ℝ} (hc : 0 < C)
include hL hc

lemma massAt_eq (l : ℕ) {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    massAt L C l B = massAt L C l univ * μ.real B := by
  apply invariant_base (f := massAt L C l) (fun _ _ => freq_pos ..) _ _ _ B hb
  · intro s _ t ht hd
    exact freq_add L (layer C l) (fun _ => id) (layer_meas C l) (fun _ => measurable_id) ht hd
  · intro ε he
    refine ⟨1,one_pos,fun s _ => ?_⟩
    rw [one_mul]
    apply le_of_tendsto' (freq_lim L _)
    exact fun _ => (measureReal_mono inter_subset_right).trans (le_add_of_nonneg_left he.le)
  intro s hs
  have e : massAt L C l s = freq L (fun n => bcz ⁻¹' (layer C l n ∩ s)) := by
    apply tendsto_nhds_unique (freq_lim L _)
    refine (freq_lim L _).congr' (Eventually.of_forall fun n => ?_)
    exact preserves.measureReal_preimage ((layer_meas ..).inter hs).nullMeasurableSet
  rw [e]
  apply freq_congr hL (Z := fun n => layer C l n ∆ (bcz ⁻¹' layer C l n)) (layer_shift hc l)
  filter_upwards with n
  intro x hx
  simp only [mem_symmDiff,mem_preimage,mem_inter_iff] at *
  tauto

lemma massAt_budget (M : ℕ) :
    ∑ l ∈ Finset.range M, massAt L C l univ ≤ dens*C := by
  have h := tendsto_finsetSum (Finset.range M)
    (fun l _ => freq_lim L (fun n => layer C l n ∩ univ))
  apply le_of_tendsto h
  filter_upwards [(ratio_small C).filter_mono hL] with n hn
  simpa only [inter_univ] using layer_budget hc hn M

lemma massAt_summable : Summable (fun l => massAt L C l univ) :=
  summable_of_sum_range_le (fun _ => freq_pos ..) (massAt_budget hL hc)

end Levels

def eligible (C : ℝ) (l n : ℕ) := good C n ∩ layer C l n
noncomputable def slotPoint (C : ℝ) (l n : ℕ) (x : (ℝ × ℝ)) := bcz^[n-(l+1)] (dil C n x)

lemma eligible_meas (C : ℝ) (l n : ℕ) : MeasurableSet (eligible C l n) :=
  (good_meas ..).inter (layer_meas ..)
lemma slot_meas (C : ℝ) (l n : ℕ) : Measurable (slotPoint C l n) :=
  (measT.iterate _).comp (dil_meas ..)

def sample (C : ℝ) (l : ℕ) (B A : Set (ℝ × ℝ)) (n : ℕ) :=
  (eligible C l n ∩ B) ∩ slotPoint C l n ⁻¹' A

noncomputable def part (L : Ultrafilter ℕ) (C : ℝ) (l : ℕ) (B A : Set (ℝ × ℝ)) :=
  freq L (sample C l B A)

noncomputable def total (L : Ultrafilter ℕ) (C : ℝ) (B A : Set (ℝ × ℝ)) :=
  ∑' l, part L C l B A

lemma part_pos (L : Ultrafilter ℕ) (C : ℝ) (l : ℕ) (B A : Set (ℝ × ℝ)) :
    0 ≤ part L C l B A := freq_pos ..

lemma part_bound (L : Ultrafilter ℕ) (C : ℝ) (l : ℕ) (B A : Set (ℝ × ℝ)) :
    part L C l B A ≤ massAt L C l B := by
  refine le_of_tendsto_of_tendsto' (freq_lim L _) (freq_lim L _) fun n => ?_
  exact measureReal_mono fun x h => ⟨h.1.1.2,h.1.2⟩

lemma freq_union (L : Ultrafilter ℕ) (E F : ℕ → Set (ℝ × ℝ))
    (mf : ∀ n, MeasurableSet (F n)) (hd : ∀ n, Disjoint (E n) (F n)) :
    freq L (fun n => E n ∪ F n) = freq L E + freq L F := by
  apply tendsto_nhds_unique (freq_lim L _)
  refine ((freq_lim L E).add (freq_lim L F)).congr' (Eventually.of_forall fun n => ?_)
  exact (measureReal_union (hd n) (mf n)).symm

lemma freq_mono (L : Ultrafilter ℕ) {E F : ℕ → Set (ℝ × ℝ)} (h : ∀ n, E n ⊆ F n) :
    freq L E ≤ freq L F :=
  le_of_tendsto_of_tendsto' (freq_lim L E) (freq_lim L F) fun n => measureReal_mono (h n)

lemma freq_union_le (L : Ultrafilter ℕ) (E F : ℕ → Set (ℝ × ℝ)) :
    freq L (fun n => E n ∪ F n) ≤ freq L E + freq L F :=
  le_of_tendsto_of_tendsto' (freq_lim L _) ((freq_lim L E).add (freq_lim L F))
    fun _ => measureReal_union_le _ _

/- 只补偿前 M 次删除。增大 M 时，仅第 M 层的终点后退一步。 -/
noncomputable def cursor (C : ℝ) (M n : ℕ) (x : (ℝ × ℝ)) :=
  bcz^[n-min M (count C n x)] (dil C n x)

def state (C : ℝ) (M : ℕ) (B A : Set (ℝ × ℝ)) (n : ℕ) :=
  (good C n ∩ B) ∩ cursor C M n ⁻¹' A

lemma cursor_step {C : ℝ} {l n : ℕ} {x : (ℝ × ℝ)} (h : x ∈ layer C l n) :
    cursor C l n x = bcz (slotPoint C l n x) ∧ cursor C (l+1) n x = slotPoint C l n x := by
  have h' : l < count C n x := h
  have hn : count C n x ≤ n := missed_le _ _ _
  unfold cursor slotPoint
  rw [min_eq_left h'.le,min_eq_left (Nat.succ_le_iff.mpr h'),
    ← iterate_succ_apply' bcz (n-(l+1)) (dil C n x),show (n-(l+1)).succ = n-l by omega]
  exact ⟨rfl,rfl⟩

lemma cursor_stop {C : ℝ} {l n : ℕ} {x : (ℝ × ℝ)} (h : x ∉ layer C l n) :
    cursor C l n x = cursor C (l+1) n x := by
  have h' := le_of_not_gt (show ¬ l < count C n x from h)
  unfold cursor
  rw [min_eq_right h',min_eq_right (by omega : count C n x ≤ l+1)]

lemma cursor_diff (L : Ultrafilter ℕ) (C : ℝ) (l : ℕ) {B A : Set (ℝ × ℝ)}
    (hb : MeasurableSet B) (ha : MeasurableSet A) :
    part L C l B (bcz ⁻¹' A) - part L C l B A =
      freq L (state C l B A) - freq L (state C (l+1) B A) := by
  let E := fun n => state C l B A n \ layer C l n
  have h (S : Set (ℝ × ℝ)) (hs : MeasurableSet S) (j : ℕ)
      (hj : ∀ n x, x ∉ layer C l n → cursor C j n x = cursor C l n x)
      (ht : ∀ n x, x ∈ layer C l n → (cursor C j n x ∈ A ↔ slotPoint C l n x ∈ S)) :
      freq L (state C j B A) = freq L E + part L C l B S := by
    have he : state C j B A = fun n => E n ∪ sample C l B S n := by
      funext n
      ext x
      by_cases h : x ∈ layer C l n
      · simp only [state,E,sample,eligible,mem_union,mem_inter_iff,Set.mem_sdiff,mem_preimage,h,
          ht n x h]
        tauto
      · simp only [state,E,sample,eligible,mem_union,mem_inter_iff,Set.mem_sdiff,mem_preimage,h,
          hj n x h]
        tauto
    rw [he]
    exact freq_union L E _ (fun n => ((eligible_meas ..).inter hb).inter (slot_meas _ _ _ hs))
      (fun _ => disjoint_left.mpr fun _ h k => h.2 k.1.1.2)
  rw [h (bcz ⁻¹' A) (measT ha) l (fun _ _ _ => rfl)
    (fun _ _ hx => by rw [(cursor_step hx).1]; rfl),
    h A ha (l+1) (fun _ _ hx => (cursor_stop hx).symm)
      (fun _ _ hx => by rw [(cursor_step hx).2])]
  ring

section Total
variable {L : Ultrafilter ℕ} (hL : (L : Filter ℕ) ≤ atTop) {C : ℝ} (hc : 0 < C)
include hL hc

lemma part_summable (B A : Set (ℝ × ℝ)) : Summable (fun l => part L C l B A) := by
  refine Summable.of_nonneg_of_le (fun _ => part_pos ..) (fun l => ?_) (massAt_summable hL hc)
  exact (part_bound ..).trans (freq_mono L fun _ => inter_subset_inter_right _ (subset_univ _))

lemma cursor_end {B A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    Tendsto (fun M => freq L (state C M B A)) atTop (𝓝 (joining L (B ×ˢ A))) := by
  let H := fun n => good C n ∩ {x | x ∈ B ∧ dil C n (bcz^[n] x) ∈ A}
  have e : joining L (B ×ˢ A) = freq L H :=
    (trim_freq hL hc _).symm.trans (finish_freq hL hc ha)
  rw [e,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (massAt_summable hL hc).tendsto_atTop_zero (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with M
  let S := state C M B A
  have h (n : ℕ) (hn : C/n < 1) (x : (ℝ × ℝ)) (hx : x ∉ layer C M n) :
      x ∈ S n ↔ x ∈ H n := by
    have h' : count C n x ≤ M := le_of_not_gt hx
    by_cases hg : x ∈ good C n
    · have hh : cursor C M n x = dil C n (bcz^[n] x) := by
        rw [cursor,min_eq_right h']
        exact delete_visits (by positivity) hn hg.1 hg.2
      simp [S,state,H,hg,hh]
    · simp [S,state,H,hg]
  rw [Real.dist_eq,abs_le]
  have h₁ : |freq L S - freq L H| ≤ massAt L C M univ := by
    refine le_of_tendsto_of_tendsto ((freq_lim L S).sub (freq_lim L H)).abs (freq_lim L _) ?_
    filter_upwards [(ratio_small C).filter_mono hL] with n hn
    have h₂ : S n ⊆ H n ∪ layer C M n := fun x hx =>
      or_iff_not_imp_right.mpr fun k => (h n hn x k).mp hx
    have h₃ : H n ⊆ S n ∪ layer C M n := fun x hx =>
      or_iff_not_imp_right.mpr fun k => (h n hn x k).mpr hx
    have h₄ := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
    have h₅ := (measureReal_mono (μ := μ) h₃).trans (measureReal_union_le _ _)
    simp only [inter_univ,abs_le]; constructor <;> linarith
  exact abs_le.mp h₁

/- 逐层差分求和后只剩两个端点。伸缩趋于恒等，两个端点的关联极限相同。 -/
lemma total_invariant {B A : Set (ℝ × ℝ)} (hb : MeasurableSet B) (ha : MeasurableSet A) :
    total L C B (bcz ⁻¹' A) = total L C B A := by
  have h := ((part_summable hL hc B (bcz ⁻¹' A)).hasSum.tendsto_sum_nat).sub
    (part_summable hL hc B A).hasSum.tendsto_sum_nat
  have h' := (tendsto_const_nhds (x := joining L (B ×ˢ A))).sub (cursor_end hL hc (B := B) ha)
  rw [sub_self] at h'
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique h
  refine h'.congr' (Eventually.of_forall fun M => ?_)
  dsimp only
  rw [← Finset.sum_sub_distrib]
  simp_rw [fun l => cursor_diff L C l hb ha]
  rw [Finset.sum_range_sub']
  have e : state C 0 B A = fun n => good C n ∩ moved C n ⁻¹' (B ×ˢ A) := by
    funext n
    ext x
    simp [state,cursor,moved,and_assoc]
  rw [e,moved_freq hL hc hb ha]

lemma part_dom (l : ℕ) (B : Set (ℝ × ℝ)) {A : Set (ℝ × ℝ)} (ha : MeasurableSet A) :
    part L C l B A ≤ μ.real A := by
  apply le_of_tendsto (freq_lim L _)
  filter_upwards [(ratio_small C).filter_mono hL] with n hn
  refine le_trans ?_ ((good_dom hc hn (bcz^[n-(l+1)] ⁻¹' A)).trans_eq (mu_pre ha _))
  exact measureReal_mono fun _ h => ⟨h.1.1.1,h.2⟩

lemma total_dom (B : Set (ℝ × ℝ)) : BoundedBy μ measurableSets (total L C B) := by
  intro ε he
  have ht := tendsto_sum_nat_add (fun i => massAt L C i univ)
  obtain ⟨M,hM,h⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨M,by positivity,?_⟩
  intro A ha
  have h₁ : ∑ l ∈ Finset.range M, part L C l B A ≤ M*μ.real A := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range M) fun l _ => part_dom hL hc l B ha
  have h₂ : (∑' i, part L C (i+M) B A) ≤ ∑' i, massAt L C (i+M) univ := by
    have h₃ : Summable (fun i => part L C (i+M) B A) :=
      (summable_nat_add_iff (f := fun l => part L C l B A) M).mpr (part_summable hL hc B A)
    have h₄ : Summable (fun i => massAt L C (i+M) univ) :=
      (summable_nat_add_iff (f := fun l => massAt L C l univ) M).mpr (massAt_summable hL hc)
    refine h₃.tsum_le_tsum (fun i => ?_) h₄
    exact (part_bound ..).trans (freq_mono L fun _ => inter_subset_inter_right _ (subset_univ _))
  rw [total,← (part_summable hL hc B A).sum_add_tsum_nat_add M]
  linarith

lemma total_eq {B A : Set (ℝ × ℝ)} (hb : MeasurableSet B) (ha : MeasurableSet A) :
    total L C B A = total L C B univ * μ.real A := by
  refine invariant_base (f := total L C B) (fun _ _ => tsum_nonneg fun _ => part_pos ..)
    ?_ (total_dom hL hc B) (fun _ h => total_invariant hL hc hb h) A ha
  intro s _ t ht hd
  unfold total
  rw [← (part_summable hL hc B s).tsum_add (part_summable hL hc B t)]
  exact tsum_congr fun l => freq_add L (fun n => eligible C l n ∩ B) (slotPoint C l)
    (fun n => (eligible_meas ..).inter hb) (slot_meas C l) ht hd

lemma total_budget {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    total L C B univ ≤ dens*C*μ.real B := by
  apply le_of_tendsto' (part_summable hL hc B univ).hasSum.tendsto_sum_nat
  intro M
  refine (Finset.sum_le_sum (s := Finset.range M) fun i _ => part_bound L C i B univ).trans ?_
  simp_rw [fun i => massAt_eq hL hc i hb,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (massAt_budget hL hc _) measureReal_nonneg

end Total

lemma moved_meas (C : ℝ) (n : ℕ) : Measurable (moved C n) :=
  measurable_id.prodMk ((measT.iterate n).comp (dil_meas ..))

section Joining
variable {L : Ultrafilter ℕ} (hL : (L : Filter ℕ) ≤ atTop) {C : ℝ} (hc : 0 < C)
include hL hc

lemma moved_panel {E : Set ((ℝ × ℝ) × (ℝ × ℝ))} (he : Panel E) :
    freq L (fun n => good C n ∩ moved C n ⁻¹' E) = joining L E := by
  induction he with
  | rect hb ha => exact moved_freq hL hc hb ha
  | @join S U hs hu hd ih ik =>
    rw [freq_add L (good C) (moved C) (good_meas C) (moved_meas C) hu.meas hd,ih,ik]
    unfold joining
    symm
    simpa only [univ_inter,joining] using freq_add L (fun _ => univ) path
      (fun _ => MeasurableSet.univ) path_meas hu.meas hd

/- 至少删除一次时，放大后的第 n 步正好是第零层终点的下一步。 -/
lemma first_slot {B A : Set (ℝ × ℝ)} (hb : MeasurableSet B) (ha : MeasurableSet A) :
    freq L (fun n => eligible C 0 n ∩ moved C n ⁻¹' (B ×ˢ A)) ≤ dens*C*(μ.prod μ).real (B ×ˢ A) := by
  have he : (fun n => eligible C 0 n ∩ moved C n ⁻¹' (B ×ˢ A)) = sample C 0 B (bcz ⁻¹' A) := by
    funext n
    ext x
    by_cases hx : x ∈ eligible C 0 n
    · have e : bcz^[n] (dil C n x) = bcz (slotPoint C 0 n x) := by
        simpa only [cursor,min_eq_left (Nat.zero_le _),Nat.sub_zero] using
          (cursor_step (show x ∈ layer C 0 n from hx.2)).1
      simp only [sample,mem_inter_iff,mem_preimage,mem_prod,hx,moved,e,true_and]
    · simp only [sample,mem_inter_iff,hx,false_and]
  rw [he]
  have h : part L C 0 B (bcz ⁻¹' A) ≤ total L C B (bcz ⁻¹' A) :=
    (part_summable hL hc B (bcz ⁻¹' A)).le_tsum 0 fun _ _ => part_pos ..
  refine h.trans ?_
  rw [total_eq hL hc hb (measT ha),preserves.measureReal_preimage ha.nullMeasurableSet]
  have e : (μ.prod μ).real (B ×ˢ A) = μ.real B * μ.real A := by
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]; rfl
  rw [e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (total_budget hL hc hb) measureReal_nonneg

lemma panel_dom {E : Set ((ℝ × ℝ) × (ℝ × ℝ))} (he : Panel E) :
    freq L (fun n => eligible C 0 n ∩ moved C n ⁻¹' E) ≤ dens*C*(μ.prod μ).real E := by
  induction he with
  | rect hb ha => exact first_slot hL hc hb ha
  | @join S U hs hu hd ih ik =>
    rw [freq_add L (eligible C 0) (moved C) (eligible_meas C 0) (moved_meas C) hu.meas hd,
      measureReal_union hd hu.meas,mul_add]
    exact add_le_add ih ik

omit hc in
lemma joining_dom : BoundedBy (μ.prod μ) panels (joining L) := by
  intro ε hε
  obtain ⟨c,hc',h⟩ := zero_small hε
  refine ⟨dens*c,mul_pos dens_pos hc',?_⟩
  intro E he
  rw [← moved_panel hL hc' he]
  have hz : freq L (fun n => zeroSet (c/n) n) ≤ ε :=
    le_of_tendsto (freq_lim L _) (h.filter_mono hL)
  refine le_trans ?_ ((freq_union_le L (fun n => zeroSet (c/n) n)
    (fun n => eligible c 0 n ∩ moved c n ⁻¹' E)).trans (add_le_add hz (panel_dom hL hc' he)))
  apply freq_mono
  intro n x hx
  rcases Nat.eq_zero_or_pos (count c n x) with h₀|h₀
  · exact Or.inl h₀
  · exact Or.inr ⟨⟨hx.1,h₀⟩,hx.2⟩

end Joining

theorem mixing : IsMixing bcz μ := by
  intro A B ha hb
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro L hL
  have h := freq_lim L (fun n => path n ⁻¹' (B ×ˢ A))
  change Tendsto (fun n => μ.real (path n ⁻¹' (B ×ˢ A))) L (𝓝 (joining L (B ×ˢ A))) at h
  rw [joining_eq L (joining_dom hL) _ (Panel.rect hb ha),measureReal_def,
    Measure.prod_prod,mul_comm (μ B)] at h
  have he (n : ℕ) : path n ⁻¹' (B ×ˢ A) = bcz^[n] ⁻¹' A ∩ B := by
    rw [inter_comm]; rfl
  simp_rw [he,measureReal_def] at h
  exact (ENNReal.tendsto_toReal_iff (f := fun n => μ (bcz^[n] ⁻¹' A ∩ B)) (fun _ => measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp h

end FareyDynamics

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_14976.main :=
  ⟨FareyDynamics.mixing, FareyDynamics.notRigid⟩

