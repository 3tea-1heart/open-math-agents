import OMAReductions.R_finance_two_unit_fixed_price_trade_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter
open OMA.S_finance_two_unit_fixed_price_trade

namespace OMA.P_finance_two_unit_fixed_price_trade_R1_H2_R1_H1

private abbrev Vec := ℝ × ℝ

private noncomputable def excess (c x : ℝ) := max (x - c) 0

private theorem intExcess {μ : Measure Vec} [IsFiniteMeasure μ]
    {f : Vec → ℝ} (hf : Integrable f μ) (c : ℝ) :
    Integrable (fun x => excess c (f x)) μ :=
  by
  have hi : Integrable (fun x => f x - c) μ := hf.sub (integrable_const c)
  exact hi.sup (integrable_const 0)

-- Choose the cutoff by the total buyer excess above it.
private theorem cutoff {μ : Measure Vec} [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, 0 ≤ x.2 ∧ x.2 ≤ x.1)
    (i1 : Integrable Prod.fst μ) (i2 : Integrable Prod.snd μ) {K : ℝ}
    (hK : 0 < K) (htop : K < ∫ x, (x.1 + x.2) ∂μ) :
    ∃ c > 0, (∫ x, excess c x.1 ∂μ) + (∫ x, excess c x.2 ∂μ) = K := by
  let T := fun c => ∫ x, (excess c x.1 + excess c x.2) ∂μ
  have hint (c : ℝ) : Integrable (fun x => excess c x.1 + excess c x.2) μ :=
    (intExcess i1 c).add (intExcess i2 c)
  have hzero : T 0 = ∫ x, (x.1 + x.2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [excess, max_eq_left hx.1, max_eq_left (hx.1.trans hx.2)]
  have hcont : Continuous T := by
    apply (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
    intro c e
    have hpoint (x : ℝ) : |excess c x - excess e x| ≤ |c - e| := by
      rw [abs_le]
      unfold excess
      simp only [max_def]
      split_ifs <;> constructor <;> linarith [le_abs_self (c - e), neg_abs_le (c - e)]
    rw [Real.dist_eq, Real.dist_eq]
    change |(∫ x, (excess c x.1 + excess c x.2) ∂μ) -
      (∫ x, (excess e x.1 + excess e x.2) ∂μ)| ≤ 2 * |c - e|
    rw [← integral_sub (hint c) (hint e)]
    apply (abs_integral_le_integral_abs).trans
    have hle (x : Vec) :
        |excess c x.1 + excess c x.2 - (excess e x.1 + excess e x.2)| ≤ 2 * |c - e| := by
      rw [show excess c x.1 + excess c x.2 - (excess e x.1 + excess e x.2) =
        (excess c x.1 - excess e x.1) + (excess c x.2 - excess e x.2) by ring]
      linarith only [abs_add_le (excess c x.1 - excess e x.1) (excess c x.2 - excess e x.2),
        hpoint x.1, hpoint x.2]
    simpa using integral_mono_ae ((hint c).sub (hint e)).abs
      (integrable_const (2 * |c - e|)) (Eventually.of_forall hle)
  have hlim : Tendsto (fun n : ℕ => T n) atTop (nhds 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
        (F := fun (n : ℕ) (x : Vec) => excess n x.1 + excess n x.2)
        (fun x => x.1 + x.2) (fun n => (hint n).aestronglyMeasurable) (i1.add i2)
        (fun n => by
          filter_upwards [h] with x hx
          unfold excess
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          exact add_le_add (max_le (by linarith) (hx.1.trans hx.2))
            (max_le (by linarith) hx.1))
        (Eventually.of_forall fun x => by
          obtain ⟨n, hn⟩ := exists_nat_ge (max x.1 x.2)
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop n] with m hm
          have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
          have h1 := (le_max_left x.1 x.2).trans (hn.trans hnm)
          have h2 := (le_max_right x.1 x.2).trans (hn.trans hnm)
          simp [excess, max_eq_right (sub_nonpos.mpr h1), max_eq_right (sub_nonpos.mpr h2)]))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hK)).exists
  obtain ⟨c, hc, heq⟩ := intermediate_value_Icc' (Nat.cast_nonneg n) hcont.continuousOn
    (show K ∈ Icc (T n) (T 0) from ⟨hn.le, hzero ▸ htop.le⟩)
  refine ⟨c, lt_of_le_of_ne hc.1 ?_, ?_⟩
  · intro he
    subst c
    linarith
  · rw [← integral_add (intExcess i1 c) (intExcess i2 c)]
    exact heq

private theorem clip_comparison (b s c : ℝ) :
    0 ≤ max b s - max (min b c) (min s c) - excess c b ∧
    max b s - max (min b c) (min s c) - excess c b ≤ s - min s c := by
  unfold excess
  rcases le_total b s with hbs | hbs <;>
    rcases le_total b c with hbc | hbc <;> rcases le_total s c with hsc | hsc
  all_goals
    have hmin (x : ℝ) : min x c ≤ c := min_le_right _ _
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith

private theorem unitGain_nonneg (b s z : ℝ) : 0 ≤ unitGain b s z := by
  unfold unitGain
  split_ifs with h
  · linarith [h.1, h.2]
  · rfl

private theorem intUnit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b s : α → ℝ} (hb : Measurable b) (hs : Measurable s)
    (ib : Integrable b μ) (is : Integrable s μ) (z : ℝ) :
    Integrable (fun x => unitGain (b x) (s x) z) μ := by
  apply (ib.sub is).mono
  · exact (Measurable.ite ((measurableSet_le hs measurable_const).inter
      (measurableSet_le measurable_const hb)) (hb.sub hs) measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by unfold unitGain; split_ifs <;> simp


private noncomputable def down (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N)
    (x : ℝ) : Fin (N + 1) :=
  ⟨⌊min x c / d⌋₊, Nat.lt_succ_of_le
    ((Nat.floor_le_floor (div_le_iff₀' hd |>.2 (show min x c ≤ d * (N : ℝ) by rw [← hc]; exact min_le_right _ _))).trans
      (by simp))⟩

private noncomputable def up (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N)
    (x : ℝ) : Fin (N + 1) :=
  ⟨⌈min x c / d⌉₊, Nat.lt_succ_of_le
    (Nat.ceil_le.2 (div_le_iff₀' hd |>.2 (by rw [← hc]; exact min_le_right _ _)))⟩

private theorem down_bounds (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N)
    {x : ℝ} (hx : 0 ≤ x) :
    d * (down N d c hd hc x).val ≤ min x c ∧
    min x c ≤ d * (down N d c hd hc x).val + d := by
  have hmin : 0 ≤ min x c := le_min hx (by rw [hc]; positivity)
  have hq := Nat.floor_le (div_nonneg hmin hd.le)
  have hh := (div_lt_iff₀' hd).1 (Nat.lt_floor_add_one (min x c / d))
  constructor
  · exact (le_div_iff₀' hd).1 hq
  · change min x c ≤ d * (⌊min x c / d⌋₊ : ℝ) + d
    linarith only [hh]

private theorem up_bounds (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N)
    {x : ℝ} (hx : 0 ≤ x) :
    min x c ≤ d * (up N d c hd hc x).val ∧
    d * (up N d c hd hc x).val ≤ min x c + d := by
  have hmin : 0 ≤ min x c := le_min hx (by rw [hc]; positivity)
  have hq := (div_le_iff₀ hd).1 (Nat.le_ceil (min x c / d))
  have hh := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (div_nonneg hmin hd.le)) hd
  constructor
  · exact mul_comm d _ ▸ hq
  · rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at hh
    exact hh.le

private theorem down_measurable (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N) :
    Measurable (down N d c hd hc) := by
  change Measurable (fun x => (⟨⌊min x c / d⌋₊, _⟩ : Fin (N + 1)))
  apply measurable_to_countable'
  intro j
  have h := ((measurable_id.min (measurable_const (a := c))).div_const d).nat_floor
  convert h (measurableSet_singleton j.val) using 1
  ext x
  simp [Fin.ext_iff]

private theorem up_measurable (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N) :
    Measurable (up N d c hd hc) := by
  change Measurable (fun x => (⟨⌈min x c / d⌉₊, _⟩ : Fin (N + 1)))
  apply measurable_to_countable'
  intro j
  have h := ((measurable_id.min (measurable_const (a := c))).div_const d).nat_ceil
  convert h (measurableSet_singleton j.val) using 1
  ext x
  simp [Fin.ext_iff]

private theorem down_mono (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N) :
    Monotone (down N d c hd hc) := by
  intro x y h
  exact Nat.floor_le_floor (div_le_div_of_nonneg_right (min_le_min h (le_refl c)) hd.le)

private theorem up_mono (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N) :
    Monotone (up N d c hd hc) := by
  intro x y h
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (min_le_min h (le_refl c)) hd.le)

private theorem intFinite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] {μ : Measure α} [IsFiniteMeasure μ]
    {q : α → β} (hq : Measurable q) (f : β → ℝ) :
    Integrable (fun x => f (q x)) μ := by
  apply Integrable.of_bound ((measurable_of_finite f).comp hq).aestronglyMeasurable
    (∑ i : β, ‖f i‖)
  exact Eventually.of_forall fun x => Finset.single_le_sum
    (fun i _ => norm_nonneg (f i)) (Finset.mem_univ (q x))

private theorem finiteIntegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] {μ : Measure α} [IsFiniteMeasure μ]
    {q : α → β} (hq : Measurable q) (f : β → ℝ) :
    (∫ x, f (q x) ∂μ) = ∑ i, (μ.map q).real {i} * f i := by
  letI : IsFiniteMeasure (μ.map q) := Measure.isFiniteMeasure_map _ _
  rw [← integral_map hq.aemeasurable (measurable_of_finite f).aestronglyMeasurable]
  simpa [smul_eq_mul] using integral_fintype
    (intFinite (μ := μ.map q) measurable_id f)

private noncomputable def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

private noncomputable def survival {n : ℕ} {μ : Measure Vec} (q : Vec → Fin n)
    (j : Fin n) : ℝ := ∫ x, bit (j < q x) ∂μ

private noncomputable def gridG {n : ℕ} (d : ℝ) (h : Fin n → ℝ) (k : Fin n) :=
  d * ∑ j, if k ≤ j then h j else 0

private noncomputable def bodyLoad {n : ℕ} (d K : ℝ) (u k j : Fin n) : ℝ :=
  if k ≤ j then K / 2 + if j < u then d * ((u.val : ℝ) - k.val) else 0 else 0

private theorem sumBits {n : ℕ} (k u : Fin n) :
    (∑ j : Fin n, if k ≤ j then bit (j < u) else 0) = max ((u.val : ℝ) - k.val) 0 := by
  have heq : (∑ j : Fin n, if k ≤ j then bit (j < u) else 0) =
      ∑ j ∈ Finset.Ico k u, (1 : ℝ) := by
    rw [show Finset.Ico k u = Finset.univ.filter (fun j => k ≤ j ∧ j < u) by
      ext j; simp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : k ≤ j <;> simp [hj, bit]
  rw [heq]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Ico]
  by_cases h : k ≤ u
  · change k.val ≤ u.val at h
    rw [Nat.cast_sub h, max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  · have h' : u.val ≤ k.val := le_of_lt (lt_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h'))]

private theorem intBit {n : ℕ} {μ : Measure Vec} [IsFiniteMeasure μ]
    {q : Vec → Fin n} (hq : Measurable q) (j : Fin n) :
    Integrable (fun x => bit (j < q x)) μ := intFinite hq (fun i => bit (j < i))

private theorem gridG_integral {n : ℕ} {μ : Measure Vec} [IsFiniteMeasure μ]
    {q : Vec → Fin n} (hq : Measurable q) (d : ℝ) (k : Fin n) :
    gridG d (survival (μ := μ) q) k =
      ∫ x, d * max (((q x).val : ℝ) - k.val) 0 ∂μ := by
  unfold gridG survival
  simp_rw [← sumBits]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : k ≤ j <;> simp [hj]
  · intro j _
    by_cases hj : k ≤ j
    · simpa [hj] using intBit (μ := μ) hq j
    · simpa [hj] using (integrable_zero : Integrable (fun _ : Vec => (0 : ℝ)) μ)

private theorem grid_load_integral {n : ℕ} {μ : Measure Vec} [IsProbabilityMeasure μ]
    {q : Vec → Fin n} (hq : Measurable q) (d K : ℝ) (k j : Fin n) :
    (∫ x, bodyLoad d K (q x) k j ∂μ) =
      if k ≤ j then K/2 + gridG d (survival (μ := μ) q) j +
        d * ((j.val : ℝ) - k.val) * survival (μ := μ) q j else 0 := by
  by_cases hj : k ≤ j
  · have hp (x : Vec) : bodyLoad d K (q x) k j =
        K / 2 + (d * max (((q x).val : ℝ) - j.val) 0 +
          (d * ((j.val : ℝ) - k.val)) * bit (j < q x)) := by
      by_cases hu : j < q x
      · have h : (j.val : ℝ) ≤ (q x).val := by exact_mod_cast (le_of_lt hu : j.val ≤ (q x).val)
        simp [bodyLoad, hj, bit, hu, max_eq_left (sub_nonneg.mpr h)]
        ring
      · have h : ((q x).val : ℝ) ≤ j.val := by exact_mod_cast (le_of_not_gt hu : (q x).val ≤ j.val)
        simp [bodyLoad, hj, bit, hu, max_eq_right (sub_nonpos.mpr h)]
    simp_rw [hp]
    have hg : Integrable (fun x => d * max (((q x).val : ℝ) - j.val) 0) μ :=
      intFinite hq (fun u => d * max ((u.val : ℝ) - j.val) 0)
    have hb := (intBit (μ := μ) hq j).const_mul (d * ((j.val : ℝ) - k.val))
    have ha := integral_add (integrable_const (μ := μ) (K / 2)) (hg.add hb)
    change (∫ x, K / 2 + (d * max (((q x).val : ℝ) - j.val) 0 +
        d * ((j.val : ℝ) - k.val) * bit (j < q x)) ∂μ) = _ at ha
    rw [ha, integral_add' hg hb, ← gridG_integral hq, integral_const_mul]
    simp only [if_pos hj, integral_const, probReal_univ, one_smul]
    unfold survival
    ring
  · simp [bodyLoad, hj]


private theorem unit_load_bound (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N)
    (K : ℝ) (j : Fin (N + 1)) (hj : j.val < N) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    bodyLoad d K (down N d c hd hc b) (up N d c hd hc s) j +
        bit (up N d c hd hc s ≤ j) * (excess c b - K/2) ≤
      unitGain b s (d * j.val) := by
  let u := down N d c hd hc b
  let k := up N d c hd hc s
  let z := d * (j.val : ℝ)
  change bodyLoad d K u k j + bit (k ≤ j) * (excess c b - K/2) ≤ unitGain b s z
  by_cases hk : k ≤ j
  · have hz : z < c := by
      rw [hc]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) hd
    have hkj : (k.val : ℝ) ≤ j.val := by exact_mod_cast (hk : k.val ≤ j.val)
    have hsk : min s c ≤ d * k.val := (up_bounds N d c hd hc hs).1
    have hsz : s ≤ z := by
      rcases min_le_iff.mp (hsk.trans (mul_le_mul_of_nonneg_left hkj hd.le)) with h | h
      · exact h
      · exact (not_le_of_gt hz h).elim
    have hsk' : s ≤ d * k.val := by simpa [min_eq_left (hsz.trans hz.le)] using hsk
    have hub : d * (u.val : ℝ) ≤ min b c := (down_bounds N d c hd hc hb).1
    have hsplit : min b c + excess c b = b := by
      unfold excess
      simp only [min_def, max_def]
      split_ifs <;> linarith
    by_cases hu : j < u
    · have hju : (j.val : ℝ) ≤ u.val := by exact_mod_cast (le_of_lt hu : j.val ≤ u.val)
      have hzb := (mul_le_mul_of_nonneg_left hju hd.le).trans (hub.trans (min_le_left _ _))
      simp only [bodyLoad, if_pos hk, bit, if_pos hu, one_mul]
      rw [unitGain, if_pos ⟨hsz, hzb⟩]
      linarith only [hsk', hub, hsplit, mul_sub d (u.val : ℝ) k.val]
    · by_cases hzb : z ≤ b
      · simp [bodyLoad, hk, bit, hu, unitGain, hsz, hzb]
        linarith only [hsz, hz, hsplit, min_le_left b c,
          show z ≤ min b c from le_min hzb hz.le]
      · have hbc : b ≤ c := (le_of_not_ge hzb).trans hz.le
        simp [bodyLoad, hk, bit, hu, unitGain, hzb, excess, max_eq_right (sub_nonpos.mpr hbc)]
  · simpa [bodyLoad, bit, hk] using unitGain_nonneg b s z

-- The lower seller cost qualifies whenever the higher cost qualifies.
-- The corresponding buyer has at least as much excess, so equalizing excess preserves the load bound.
private theorem balanced_load {μ ν : Measure Vec} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hb : ∀ᵐ b ∂μ, 0 ≤ b.2 ∧ b.2 ≤ b.1)
    (hs : ∀ᵐ s ∂ν, 0 ≤ s.1 ∧ s.1 ≤ s.2)
    (ib1 : Integrable Prod.fst μ) (ib2 : Integrable Prod.snd μ)
    (is1 : Integrable Prod.fst ν) (is2 : Integrable Prod.snd ν)
    (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N) (K : ℝ) (hK : 0 ≤ K)
    (he : (∫ b, excess c b.1 ∂μ) + (∫ b, excess c b.2 ∂μ) = K)
    (hprice : ∀ z ≥ 0, (∫ x : Vec × Vec,
      (unitGain x.1.1 x.2.1 z + unitGain x.1.2 x.2.2 z) ∂μ.prod ν) ≤ K)
    (j : Fin (N + 1)) :
    (∫ y : Vec, (∫ x : Vec, bodyLoad d K (down N d c hd hc x.1) (up N d c hd hc y.1) j +
      bodyLoad d K (down N d c hd hc x.2) (up N d c hd hc y.2) j ∂μ) ∂ν) ≤ K := by
  let B := down N d c hd hc
  let S := up N d c hd hc
  let A := fun (u k : ℝ) => bodyLoad d K (B u) (S k) j
  change (∫ y : Vec, (∫ x : Vec, (A x.1 y.1 + A x.2 y.2) ∂μ) ∂ν) ≤ K
  have mb := down_measurable N d c hd hc
  have ms := up_measurable N d c hd hc
  have iA (y : Vec) :
      Integrable (fun x : Vec => A x.1 y.1 + A x.2 y.2) μ :=
    intFinite ((mb.comp measurable_fst).prodMk (mb.comp measurable_snd))
      (fun u => bodyLoad d K u.1 (S y.1) j + bodyLoad d K u.2 (S y.2) j)
  have iAA : Integrable (fun y : Vec => ∫ x : Vec, (A x.1 y.1 + A x.2 y.2) ∂μ) ν :=
    intFinite ((ms.comp measurable_fst).prodMk (ms.comp measurable_snd))
      (fun k => ∫ x : Vec, (bodyLoad d K (B x.1) k.1 j + bodyLoad d K (B x.2) k.2 j) ∂μ)
  by_cases hj : j.val < N
  · let z := d * (j.val : ℝ)
    let f := fun (x : Vec × Vec) => unitGain x.1.1 x.2.1 z + unitGain x.1.2 x.2.2 z
    have ifull : Integrable f (μ.prod ν) :=
      (intUnit measurable_fst.fst measurable_snd.fst (ib1.comp_fst ν) (is1.comp_snd μ) z).add
      (intUnit measurable_fst.snd measurable_snd.snd (ib2.comp_fst ν) (is2.comp_snd μ) z)
    have heord : (∫ x, excess c x.2 ∂μ) ≤ ∫ x, excess c x.1 ∂μ := by
      apply integral_mono_ae (intExcess ib2 c) (intExcess ib1 c)
      filter_upwards [hb] with x hx
      exact max_le_max (sub_le_sub_right hx.2 c) le_rfl
    calc
      _ ≤ ∫ y : Vec, (∫ x : Vec, f (x,y) ∂μ) ∂ν := by
        apply integral_mono_ae iAA ifull.integral_prod_right
        filter_upwards [hs] with y hy
        let r₁ := bit (S y.1 ≤ j)
        let r₂ := bit (S y.2 ≤ j)
        have ir1 : Integrable (fun x : Vec => r₁ * (excess c x.1 - K/2)) μ :=
          ((intExcess ib1 c).sub (integrable_const _)).const_mul _
        have ir2 : Integrable (fun x : Vec => r₂ * (excess c x.2 - K/2)) μ :=
          ((intExcess ib2 c).sub (integrable_const _)).const_mul _
        have hiF : Integrable (fun x : Vec => f (x,y)) μ :=
          (intUnit measurable_fst (measurable_const (a := y.1)) ib1 (integrable_const _) z).add
          (intUnit measurable_snd (measurable_const (a := y.2)) ib2 (integrable_const _) z)
        have hle := integral_mono_ae ((iA y).add (ir1.add ir2)) hiF (by
          filter_upwards [hb] with x hx
          have h1 := unit_load_bound N d c hd hc K j hj (hx.1.trans hx.2) hy.1
          have h2 := unit_load_bound N d c hd hc K j hj hx.1 (hy.1.trans hy.2)
          change A x.1 y.1 + r₁ * (excess c x.1 - K/2) ≤ unitGain x.1 y.1 z at h1
          change A x.2 y.2 + r₂ * (excess c x.2 - K/2) ≤ unitGain x.2 y.2 z at h2
          change A x.1 y.1 + A x.2 y.2 +
            (r₁ * (excess c x.1 - K/2) + r₂ * (excess c x.2 - K/2)) ≤ _
          unfold f
          linarith only [h1, h2])
        have hbalance : 0 ≤ (∫ x : Vec, r₁ * (excess c x.1 - K/2) ∂μ) +
            (∫ x : Vec, r₂ * (excess c x.2 - K/2) ∂μ) := by
          rw [integral_const_mul, integral_const_mul,
            integral_sub (intExcess ib1 c) (integrable_const (K/2)),
            integral_sub (intExcess ib2 c) (integrable_const (K/2))]
          simp only [integral_const, probReal_univ, one_smul]
          unfold r₁ r₂ bit
          split_ifs with ha hh hh
          · linarith only [he]
          · linarith only [he, heord]
          · exact (ha ((up_mono N d c hd hc hy.2).trans hh)).elim
          · simp
        rw [integral_add' (iA y) (ir1.add ir2), integral_add' ir1 ir2] at hle
        linarith only [hle, hbalance]
      _ = ∫ x, f x ∂μ.prod ν := (integral_prod_symm f ifull).symm
      _ ≤ K := hprice z (by unfold z; positivity)
  · have hlast (u : Fin (N + 1)) : ¬j < u := by
      change ¬j.val < u.val
      omega
    have ha (x y : Vec) : A x.1 y.1 + A x.2 y.2 ≤ K := by
      unfold A
      simp only [bodyLoad, if_neg (hlast (B x.1)), if_neg (hlast (B x.2)), add_zero]
      split_ifs <;> linarith
    have hinner (y : Vec) : (∫ x : Vec, (A x.1 y.1 + A x.2 y.2) ∂μ) ≤ K := by
      simpa using integral_mono_ae (iA y) (integrable_const K) (Eventually.of_forall fun x => ha x y)
    simpa using integral_mono_ae iAA (integrable_const K) (Eventually.of_forall hinner)


private theorem avgFst {μ ν : Measure Vec} [IsProbabilityMeasure ν] {f : Vec → ℝ}
    (hf : Measurable f) :
    (∫ x : Vec × Vec, f x.1 ∂μ.prod ν) = ∫ x, f x ∂μ := by
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_fst (μ := μ) (ν := ν)).map_eq]

private theorem avgSnd {μ ν : Measure Vec} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Vec → ℝ}
    (hf : Measurable f) :
    (∫ x : Vec × Vec, f x.2 ∂μ.prod ν) = ∫ x, f x ∂ν := by
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    (measurePreserving_snd (μ := μ) (ν := ν)).map_eq]

private theorem gain_le (b s z : ℝ) : unitGain b s z ≤ max b s - s := by
  unfold unitGain
  split_ifs <;> linarith [le_max_left b s, le_max_right b s]

private noncomputable def efficient (x : Vec × Vec) : ℝ :=
  max x.1.1 x.2.1 + max x.1.2 x.2.2

private noncomputable def clipEff (c : ℝ) (x : Vec × Vec) : ℝ :=
  max (min x.1.1 c) (min x.2.1 c) + max (min x.1.2 c) (min x.2.2 c)

private noncomputable def vecSum (x : Vec) : ℝ := x.1 + x.2

private noncomputable def clipSum (c : ℝ) (x : Vec) : ℝ := min x.1 c + min x.2 c

private theorem intEff {μ ν : Measure Vec} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ib1 : Integrable Prod.fst μ) (ib2 : Integrable Prod.snd μ)
    (is1 : Integrable Prod.fst ν) (is2 : Integrable Prod.snd ν) :
    Integrable efficient (μ.prod ν) :=
  ((ib1.comp_fst ν).sup (is1.comp_snd μ)).add ((ib2.comp_fst ν).sup (is2.comp_snd μ))

private theorem intClipEff {μ ν : Measure Vec} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ib1 : Integrable Prod.fst μ) (ib2 : Integrable Prod.snd μ)
    (is1 : Integrable Prod.fst ν) (is2 : Integrable Prod.snd ν) (c : ℝ) :
    Integrable (clipEff c) (μ.prod ν) :=
  ((((ib1.inf (integrable_const c)).comp_fst ν).sup
      ((is1.inf (integrable_const c)).comp_snd μ)).add
    (((ib2.inf (integrable_const c)).comp_fst ν).sup
      ((is2.inf (integrable_const c)).comp_snd μ)))

-- Clipping reduces seller welfare by at least the loss of efficient welfare after restoring buyer excess.
private theorem clip_welfare {μ ν : Measure Vec} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ib1 : Integrable Prod.fst μ) (ib2 : Integrable Prod.snd μ)
    (is1 : Integrable Prod.fst ν) (is2 : Integrable Prod.snd ν) (c K : ℝ)
    (he : (∫ x, excess c x.1 ∂μ) + (∫ x, excess c x.2 ∂μ) = K) :
    let D := (∫ x, efficient x ∂μ.prod ν) - (∫ x, clipEff c x ∂μ.prod ν) - K
    0 ≤ D ∧ D ≤ (∫ y, vecSum y ∂ν) - (∫ y, clipSum c y ∂ν) := by
  let eb : Vec → ℝ := fun x => excess c x.1 + excess c x.2
  let es : Vec → ℝ := fun y => vecSum y - clipSum c y
  have hib : Integrable eb μ := (intExcess ib1 c).add (intExcess ib2 c)
  have his : Integrable es ν := (is1.add is2).sub
    ((is1.inf (integrable_const c)).add (is2.inf (integrable_const c)))
  let F : Vec × Vec → ℝ := fun x => efficient x - clipEff c x - eb x.1
  have hiF : Integrable F (μ.prod ν) :=
    ((intEff ib1 ib2 is1 is2).sub (intClipEff ib1 ib2 is1 is2 c)).sub (hib.comp_fst ν)
  have hp (x : Vec × Vec) : 0 ≤ F x ∧ F x ≤ es x.2 := by
    obtain ⟨h1, h2⟩ := clip_comparison x.1.1 x.2.1 c
    obtain ⟨h3, h4⟩ := clip_comparison x.1.2 x.2.2 c
    unfold F efficient clipEff eb es vecSum clipSum
    constructor <;> linarith only [h1, h2, h3, h4]
  have hF : (∫ x, F x ∂μ.prod ν) =
      (∫ x, efficient x ∂μ.prod ν) - (∫ x, clipEff c x ∂μ.prod ν) - K := by
    change (∫ x : Vec × Vec, (efficient - clipEff c) x - eb x.1 ∂μ.prod ν) = _
    rw [integral_sub ((intEff ib1 ib2 is1 is2).sub (intClipEff ib1 ib2 is1 is2 c)) (hib.comp_fst ν),
      integral_sub' (intEff ib1 ib2 is1 is2) (intClipEff ib1 ib2 is1 is2 c),
      avgFst (f := eb) (by unfold eb excess; fun_prop)]
    unfold eb
    rw [integral_add (intExcess ib1 c) (intExcess ib2 c), he]
  have hs : (∫ x : Vec × Vec, es x.2 ∂μ.prod ν) =
      (∫ y, vecSum y ∂ν) - (∫ y, clipSum c y ∂ν) := by
    rw [avgSnd (f := es) (by unfold es vecSum clipSum; fun_prop)]
    exact integral_sub (is1.add is2)
      ((is1.inf (integrable_const c)).add (is2.inf (integrable_const c)))
  rw [← hF, ← hs]
  exact ⟨integral_nonneg fun x => (hp x).1,
    integral_mono_ae hiF (his.comp_snd μ) (Eventually.of_forall fun x => (hp x).2)⟩

private noncomputable def roundedEff {n : ℕ} (d : ℝ) (B S : ℝ → Fin n) (x : Vec × Vec) : ℝ :=
  max (d * (B x.1.1).val) (d * (S x.2.1).val) +
    max (d * (B x.1.2).val) (d * (S x.2.2).val)

private noncomputable def roundedSum {n : ℕ} (d : ℝ) (S : ℝ → Fin n) (y : Vec) : ℝ :=
  d * ((S y.1).val + ((S y.2).val : ℝ))

private theorem rounded_int {n : ℕ} (d : ℝ) {B S : ℝ → Fin n}
    (hB : Measurable B) (hS : Measurable S) {μ ν : Measure Vec}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (roundedEff d B S) (μ.prod ν) :=
  intFinite (((hB.comp measurable_fst.fst).prodMk (hS.comp measurable_snd.fst)).prodMk
    ((hB.comp measurable_fst.snd).prodMk (hS.comp measurable_snd.snd)))
    (fun x => max (d * x.1.1.val) (d * x.1.2.val) + max (d * x.2.1.val) (d * x.2.2.val))

private theorem round_welfare {μ ν : Measure Vec} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hb : ∀ᵐ x ∂μ, 0 ≤ x.2 ∧ x.2 ≤ x.1)
    (hs : ∀ᵐ x ∂ν, 0 ≤ x.1 ∧ x.1 ≤ x.2)
    (ib1 : Integrable Prod.fst μ) (ib2 : Integrable Prod.snd μ)
    (is1 : Integrable Prod.fst ν) (is2 : Integrable Prod.snd ν)
    (N : ℕ) (d c : ℝ) (hd : 0 < d) (hc : c = d * N) :
    let B := down N d c hd hc
    let S := up N d c hd hc
    (∫ y, roundedSum d S y ∂ν) ≤ (∫ y, clipSum c y ∂ν) + 2*d ∧
    (∫ x, clipEff c x ∂μ.prod ν) ≤ (∫ x, roundedEff d B S x ∂μ.prod ν) + 2*d := by
  let B := down N d c hd hc
  let S := up N d c hd hc
  have hmB : Measurable B := down_measurable N d c hd hc
  have hmS : Measurable S := up_measurable N d c hd hc
  constructor
  · have h1 : Integrable (roundedSum d S) ν :=
      intFinite ((hmS.comp measurable_fst).prodMk (hmS.comp measurable_snd))
        (fun x => d * (x.1.val + (x.2.val : ℝ)))
    have h2 : Integrable (clipSum c) ν :=
      (is1.inf (integrable_const c)).add (is2.inf (integrable_const c))
    rw [← show (∫ y, (clipSum c y + 2*d) ∂ν) = (∫ y, clipSum c y ∂ν) + 2*d by
      rw [integral_add h2 (integrable_const (2*d))]; simp]
    apply integral_mono_ae h1 (h2.add (integrable_const (2*d)))
    filter_upwards [hs] with y hy
    have hfst := (up_bounds N d c hd hc hy.1).2
    have hsnd := (up_bounds N d c hd hc (hy.1.trans hy.2)).2
    change d * ((S y.1).val + ((S y.2).val : ℝ)) ≤ min y.1 c + min y.2 c + 2*d
    rw [mul_add]
    linarith only [hfst, hsnd]
  · have h1 := intClipEff ib1 ib2 is1 is2 c
    have h2 := rounded_int d hmB hmS (μ := μ) (ν := ν)
    change (∫ x, clipEff c x ∂μ.prod ν) ≤ (∫ x, roundedEff d B S x ∂μ.prod ν) + 2*d
    rw [← show (∫ x, (roundedEff d B S x + 2*d) ∂μ.prod ν) =
      (∫ x, roundedEff d B S x ∂μ.prod ν) + 2*d by
      rw [integral_add h2 (integrable_const (2*d))]; simp]
    apply integral_mono_ae h1 (h2.add (integrable_const (2*d)))
    have hb' := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hb
    have hs' := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hs
    filter_upwards [hb', hs'] with x hx hy
    have hpt (b s : ℝ) (hbb : 0 ≤ b) (hss : 0 ≤ s) :
        max (min b c) (min s c) ≤ max (d * (B b).val) (d * (S s).val) + d := by
      apply max_le
      · exact (down_bounds N d c hd hc hbb).2.trans
          (add_le_add (le_max_left _ _) le_rfl)
      · have h := (up_bounds N d c hd hc hss).1.trans (le_max_right (d * (B b).val) _)
        linarith only [h, hd]
    have ha := hpt x.1.1 x.2.1 (hx.1.trans hx.2) hy.1
    have hb := hpt x.1.2 x.2.2 hx.1 (hy.1.trans hy.2)
    unfold clipEff roundedEff
    simp only [Pi.add_apply]
    linarith only [ha, hb]


private noncomputable def gridL {n : ℕ} (d : ℝ) (h : Fin n → ℝ) (k j : Fin n) :=
  if k ≤ j then 1 + gridG d h j + d * ((j.val : ℝ) - k.val) * h j else 0

private def Grid (r : ℝ) : Prop :=
  ∃ (n m : ℕ) (d : ℝ) (a b : Fin n → ℝ) (w : Fin m → ℝ) (s t : Fin m → Fin n),
    0 < d ∧ Antitone a ∧ Antitone b ∧
    (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ 1) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, s i ≤ t i) ∧
    (∀ j, ∑ i, w i * (gridL d a (s i) j + gridL d b (t i) j) ≤ 2) ∧
    (∑ i, w i * (2 + d * ((s i).val + ((t i).val : ℝ)))) <
      r * ∑ i, w i * (2 + d * ((s i).val + ((t i).val : ℝ)) +
        gridG d a (s i) + gridG d b (t i))

private theorem grid_trivial {r : ℝ} (hr : 1 < r) : Grid r := by
  refine ⟨1, 1, 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0,
    by norm_num, antitone_const, antitone_const, ?_, ?_, by simp, fun _ => le_rfl, ?_, ?_⟩
  · intro j
    norm_num
  · intro i
    norm_num
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    norm_num [gridL, gridG, Fin.sum_univ_one]
  · simp only [Fin.sum_univ_one, gridG, if_pos le_rfl, Fin.val_zero, Nat.cast_zero, add_zero,
      mul_zero, one_mul]
    linarith

private theorem bit_mono (p q : Prop) [Decidable p] [Decidable q] (h : p → q) :
    bit p ≤ bit q := by
  by_cases hp : p
  · simp [bit, hp, h hp]
  · by_cases hq : q <;> simp [bit, hp, hq]

private theorem survival_antitone {n : ℕ} {μ : Measure Vec} [IsProbabilityMeasure μ]
    {q : Vec → Fin n} (hq : Measurable q) : Antitone (survival (μ := μ) q) := by
  intro i j hij
  apply integral_mono_ae (intBit hq j) (intBit hq i)
  exact Eventually.of_forall fun x => bit_mono _ _ (hij.trans_lt ·)

private theorem survival_range {n : ℕ} {μ : Measure Vec} [IsProbabilityMeasure μ]
    {q₁ q₂ : Vec → Fin n} (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hq : ∀ᵐ x ∂μ, q₂ x ≤ q₁ x) (j : Fin n) :
    0 ≤ survival (μ := μ) q₂ j ∧ survival (μ := μ) q₂ j ≤ survival (μ := μ) q₁ j ∧
      survival (μ := μ) q₁ j ≤ 1 := by
  refine ⟨integral_nonneg (fun x => ?_), ?_, ?_⟩
  · unfold bit
    split_ifs <;> norm_num
  · apply integral_mono_ae (intBit hq₂ j) (intBit hq₁ j)
    filter_upwards [hq] with x hx
    exact bit_mono _ _ (fun h => h.trans_le hx)
  · have h (x : Vec) : bit (j < q₁ x) ≤ 1 := by unfold bit; split_ifs <;> norm_num
    unfold survival
    simpa using integral_mono_ae (intBit (μ := μ) hq₁ j) (integrable_const 1)
      (Eventually.of_forall h)

private theorem roundOptIntegral {n : ℕ} {μ : Measure Vec} [IsProbabilityMeasure μ]
    {q : Vec → Fin n} (hq : Measurable q) (d : ℝ) (hd : 0 ≤ d) (k : Fin n) :
    (∫ x, max (d * (q x).val) (d * k.val) ∂μ) =
      d * k.val + gridG d (survival (μ := μ) q) k := by
  have h (x : Vec) : max (d * (q x).val) (d * k.val) =
      d * k.val + d * max (((q x).val : ℝ) - k.val) 0 := by
    rw [mul_max_of_nonneg _ _ hd, mul_zero, mul_sub]
    rcases le_total (d * ((q x).val : ℝ)) (d * k.val) with hl | hl
    · rw [max_eq_right hl, max_eq_right (sub_nonpos.mpr hl), add_zero]
    · rw [max_eq_left hl, max_eq_left (sub_nonneg.mpr hl)]
      ring
  simp_rw [h]
  rw [integral_add (integrable_const _) (intFinite hq
      (fun u => d * max ((u.val : ℝ) - k.val) 0)), ← gridG_integral hq]
  simp

-- Push the seller law to the finite grid and scale the two equal buyer tails to one each.
private theorem emit_grid {n : ℕ} {μ ν : Measure Vec} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {B S : ℝ → Fin n} (hB : Measurable B) (hS : Measurable S)
    (hbo : ∀ᵐ x : Vec ∂μ, B x.2 ≤ B x.1) (hso : ∀ᵐ y : Vec ∂ν, S y.1 ≤ S y.2)
    (d K r : ℝ) (hd : 0 < d) (hK : 0 < K)
    (hload : ∀ j : Fin n, (∫ y : Vec, (∫ x : Vec, bodyLoad d K (B x.1) (S y.1) j +
      bodyLoad d K (B x.2) (S y.2) j ∂μ) ∂ν) ≤ K)
    (hwelfare : K + (∫ y, roundedSum d S y ∂ν) <
      r * (K + (∫ x, roundedEff d B S x ∂μ.prod ν))) : Grid r := by
  let D := 2 / K
  let Δ := D*d
  have hD : 0 < D := by unfold D; positivity
  have hDK : D*K = 2 := div_mul_cancel₀ _ hK.ne'
  let q₁ : Vec → Fin n := fun x => B x.1
  let q₂ : Vec → Fin n := fun x => B x.2
  have hq₁ : Measurable q₁ := hB.comp measurable_fst
  have hq₂ : Measurable q₂ := hB.comp measurable_snd
  let a := survival (μ := μ) q₁
  let b := survival (μ := μ) q₂
  let E : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let Q : Vec → Fin (n*n) := fun y => E (S y.1, S y.2)
  have hQ : Measurable Q := (measurable_of_finite E).comp
    ((hS.comp measurable_fst).prodMk (hS.comp measurable_snd))
  let w : Fin (n*n) → ℝ := fun i => (ν.map Q).real {i}
  let s : Fin (n*n) → Fin n := fun i => min (E.symm i).1 (E.symm i).2
  let t : Fin (n*n) → Fin n := fun i => max (E.symm i).1 (E.symm i).2
  have hst : ∀ᵐ y ∂ν, s (Q y) = S y.1 ∧ t (Q y) = S y.2 := by
    filter_upwards [hso] with y hy
    simp [s, t, Q, min_eq_left hy, max_eq_right hy]
  have hsum (f : Fin (n*n) → ℝ) : (∑ i, w i * f i) = ∫ y, f (Q y) ∂ν :=
    (finiteIntegral hQ f).symm
  have hw1 : (∑ i, w i) = 1 := by simpa using hsum (fun _ => 1)
  have hG (h : Fin n → ℝ) (k : Fin n) : gridG Δ h k = D * gridG d h k := by
    unfold gridG Δ
    ring
  refine ⟨n, n*n, Δ, a, b, w, s, t, mul_pos hD hd, survival_antitone hq₁, survival_antitone hq₂,
    survival_range hq₁ hq₂ hbo, fun _ => measureReal_nonneg, hw1,
    fun _ => (min_le_left _ _).trans (le_max_left _ _), ?_, ?_⟩
  · intro j
    have hunit (q : Vec → Fin n) (hq : Measurable q) (k : Fin n) :
        gridL Δ (survival (μ := μ) q) k j =
          D * ∫ x, bodyLoad d K (q x) k j ∂μ := by
      rw [grid_load_integral hq]
      unfold gridL
      by_cases hk : k ≤ j
      · simp only [if_pos hk, hG]
        have hconst : D * (K/2) = 1 := by linarith only [hDK, show D*(K/2) = D*K/2 by ring]
        unfold Δ
        linear_combination -hconst
      · simp [hk]
    have hpt (y : Vec) (hy : s (Q y) = S y.1 ∧ t (Q y) = S y.2) :
        gridL Δ a (s (Q y)) j + gridL Δ b (t (Q y)) j =
          D * ∫ x, (bodyLoad d K (B x.1) (S y.1) j + bodyLoad d K (B x.2) (S y.2) j) ∂μ := by
      rw [hy.1, hy.2, hunit q₁ hq₁, hunit q₂ hq₂,
        integral_add (intFinite hq₁ (fun u => bodyLoad d K u (S y.1) j))
          (intFinite hq₂ (fun u => bodyLoad d K u (S y.2) j)), mul_add]
    rw [hsum (fun i => gridL Δ a (s i) j + gridL Δ b (t i) j),
      integral_congr_ae (hst.mono hpt), integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hload j) hD.le).trans_eq hDK
  · let U : Fin (n*n) → ℝ := fun i => 2 + Δ * ((s i).val + ((t i).val : ℝ))
    let V : Fin (n*n) → ℝ := fun i => U i + gridG Δ a (s i) + gridG Δ b (t i)
    have hU (y : Vec) (hy : s (Q y) = S y.1 ∧ t (Q y) = S y.2) :
        U (Q y) = D * (K + roundedSum d S y) := by
      simp only [U, hy.1, hy.2, roundedSum, Δ, mul_add D K, hDK]
      ring
    have hV (y : Vec) (hy : s (Q y) = S y.1 ∧ t (Q y) = S y.2) :
        V (Q y) = D * (K + ∫ x : Vec, roundedEff d B S (x,y) ∂μ) := by
      have int1 := intFinite (μ := μ) hq₁ (fun i => max (d * i.val) (d * (S y.1).val))
      have int2 := intFinite (μ := μ) hq₂ (fun i => max (d * i.val) (d * (S y.2).val))
      unfold V roundedEff
      rw [hU y hy, hy.1, hy.2, hG, hG, integral_add int1 int2,
        roundOptIntegral hq₁ d hd.le, roundOptIntegral hq₂ d hd.le]
      simp only [roundedSum, a, b]
      ring
    have iU : Integrable (roundedSum d S) ν := intFinite
      ((hS.comp measurable_fst).prodMk (hS.comp measurable_snd))
      (fun u => d * (u.1.val + (u.2.val : ℝ)))
    have iV := (rounded_int d hB hS (μ := μ) (ν := ν)).integral_prod_right
    change (∑ i, w i * U i) < r * ∑ i, w i * V i
    rw [hsum U, hsum V, integral_congr_ae (hst.mono hU), integral_congr_ae (hst.mono hV)]
    simp only [integral_const_mul]
    rw [integral_add (integrable_const K) iU, integral_add (integrable_const K) iV,
      ← integral_prod_symm _ (rounded_int d hB hS)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [mul_left_comm r D]
    exact mul_lt_mul_of_pos_left hwelfare hD


private theorem instance_grid (I : Instance) (hI : I.Valid) (ε : ℝ) (hε : 0 < ε) :
    Grid (I.bestRatio + ε) := by
  obtain ⟨hbprob, hsprob, hB, hS, ib1, ib2, is1, is2⟩ := hI
  let μ := I.buyer
  let ν := I.seller
  letI : IsProbabilityMeasure μ := hbprob
  letI : IsProbabilityMeasure ν := hsprob
  have hb : ∀ᵐ x : Vec ∂μ, 0 ≤ x.2 ∧ x.2 ≤ x.1 := hB.mono fun _ hx => ⟨hx.1.le, hx.2⟩
  have hs : ∀ᵐ y : Vec ∂ν, 0 ≤ y.1 ∧ y.1 ≤ y.2 := hS.mono fun _ hy => ⟨hy.1.le, hy.2⟩
  let W := ∫ y, vecSum y ∂ν
  let O := ∫ x, efficient x ∂μ.prod ν
  let M := I.bestGain
  let r := I.bestRatio
  have iW : Integrable vecSum ν := is1.add is2
  have iO := intEff (μ := μ) (ν := ν) ib1 ib2 is1 is2
  have hWp : ∀ᵐ y ∂ν, 0 < vecSum y := hS.mono fun y hy => by unfold vecSum; linarith only [hy.1, hy.2]
  have hW : 0 < W := by
    have hWn := integral_nonneg_of_ae (hWp.mono fun _ h => h.le)
    apply lt_of_le_of_ne hWn
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hWp.mono fun _ h => h.le) iW).1 he.symm
    obtain ⟨y, hp, h0⟩ := (hWp.and hz).exists
    exact hp.ne' h0
  have avgW : (∫ x : Vec × Vec, vecSum x.2 ∂μ.prod ν) = W :=
    avgSnd (by unfold vecSum; fun_prop)
  have hOW : W ≤ O := by
    rw [← avgW]
    apply integral_mono_ae (iW.comp_snd μ) iO
    exact Eventually.of_forall fun x => add_le_add (le_max_right _ _) (le_max_right _ _)
  have hO : 0 < O := hW.trans_le hOW
  have hb' := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hb
  have hs' := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hs
  have htop : O - W ≤ ∫ x, vecSum x ∂μ := by
    have hi := integral_add ((ib1.add ib2).comp_fst ν) (iW.comp_snd μ)
    have hle := integral_mono_ae iO (((ib1.add ib2).comp_fst ν).add (iW.comp_snd μ)) (by
      filter_upwards [hb', hs'] with x hx hy
      change efficient x ≤ vecSum x.1 + vecSum x.2
      unfold efficient vecSum
      have h1 : max x.1.1 x.2.1 ≤ x.1.1 + x.2.1 :=
        max_le (by linarith only [hy.1]) (by linarith only [hx.1, hx.2])
      have h2 : max x.1.2 x.2.2 ≤ x.1.2 + x.2.2 :=
        max_le (by linarith only [hy.1, hy.2]) (by linarith only [hx.1])
      linarith only [h1, h2])
    change O ≤ (∫ x : Vec × Vec, (vecSum x.1 + vecSum x.2) ∂μ.prod ν) at hle
    change (∫ x : Vec × Vec, (vecSum x.1 + vecSum x.2) ∂μ.prod ν) =
      (∫ x : Vec × Vec, vecSum x.1 ∂μ.prod ν) + (∫ x : Vec × Vec, vecSum x.2 ∂μ.prod ν) at hi
    rw [hi, avgW, avgFst (f := vecSum) (by unfold vecSum; fun_prop)] at hle
    linarith only [hle]
  have hpBound (z : ℝ) : I.priceGain z ≤ O - W := by
    let f := fun x : Vec × Vec => unitGain x.1.1 x.2.1 z + unitGain x.1.2 x.2.2 z
    have iF : Integrable f (μ.prod ν) :=
      (intUnit measurable_fst.fst measurable_snd.fst (ib1.comp_fst ν) (is1.comp_snd μ) z).add
      (intUnit measurable_fst.snd measurable_snd.snd (ib2.comp_fst ν) (is2.comp_snd μ) z)
    change (∫ x, f x ∂μ.prod ν) ≤ O - W
    rw [← avgW, ← integral_sub iO (iW.comp_snd μ)]
    apply integral_mono_ae iF (iO.sub (iW.comp_snd μ))
    exact Eventually.of_forall fun x => by
      change f x ≤ efficient x - vecSum x.2
      unfold f efficient vecSum
      linarith only [gain_le x.1.1 x.2.1 z, gain_le x.1.2 x.2.2 z]
  have hMprice (z : ℝ) (hz : 0 ≤ z) : I.priceGain z ≤ M :=
    le_csSup ⟨O-W, fun _ ⟨v, _, hv⟩ => hv ▸ hpBound v⟩ ⟨z, hz, rfl⟩
  have hM : 0 ≤ M := (integral_nonneg (fun x : Vec × Vec => add_nonneg
    (unitGain_nonneg x.1.1 x.2.1 0) (unitGain_nonneg x.1.2 x.2.2 0))).trans (hMprice 0 le_rfl)
  have hrEq : r * O = W + M := div_mul_cancel₀ _ hO.ne'
  have hr : 0 ≤ r := by
    have : 0 < r * O := hrEq ▸ (add_pos_of_pos_of_nonneg hW hM)
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le hO.le)) this
  by_cases htriv : 1 < r + ε
  · exact grid_trivial htriv
  have hrlt : r < 1 := by linarith only [le_of_not_gt htriv, hε]
  have hεle : ε ≤ 1 := by linarith only [le_of_not_gt htriv, hr]
  have hGap : M < O - W := by
    have h := mul_lt_mul_of_pos_right hrlt hO
    linarith only [h, hrEq]
  let J := O - W
  have hJ : 0 < J := hM.trans_lt hGap
  let η := min ((J-M)/2) (ε*J/8)
  have hη : 0 < η := lt_min (by dsimp [J]; linarith only [hGap]) (by positivity)
  have hηsmall : η ≤ ε*J/8 := min_le_right _ _
  let K := M + η
  have hK : 0 < K := add_pos_of_nonneg_of_pos hM hη
  have hKJ : K < J := by
    have h := min_le_left ((J-M)/2) (ε*J/8)
    change η ≤ _ at h
    unfold K
    linarith only [h, hGap]
  obtain ⟨c, hc, he⟩ := cutoff hb ib1 ib2 hK
    (hKJ.trans_le (show J ≤ ∫ x, (x.1 + x.2) ∂μ from htop))
  let mesh := ε*J/32
  have hmesh : 0 < mesh := by unfold mesh; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (c/mesh))
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans ((le_max_left _ _).trans_lt hN)
  let d := c / (N : ℝ)
  have hd : 0 < d := div_pos hc hNpos
  have hdsmall : d < ε*J/32 := (div_lt_iff₀ hNpos).2 <|
    (div_lt_iff₀' hmesh).1 ((le_max_right _ _).trans_lt hN)
  have hcd : c = d * N := (div_mul_cancel₀ _ hNpos.ne').symm
  let B := down N d c hd hcd
  let S := up N d c hd hcd
  let CW := ∫ y, clipSum c y ∂ν
  let CO := ∫ x, clipEff c x ∂μ.prod ν
  let RW := ∫ y, roundedSum d S y ∂ν
  let RO := ∫ x, roundedEff d B S x ∂μ.prod ν
  have hCW : 0 ≤ CW := integral_nonneg_of_ae (hs.mono fun y hy =>
    add_nonneg (le_min hy.1 hc.le) (le_min (hy.1.trans hy.2) hc.le))
  obtain ⟨hC0, hC1⟩ := clip_welfare (μ := μ) (ν := ν) ib1 ib2 is1 is2 c K he
  change 0 ≤ O - CO - K at hC0
  change O - CO - K ≤ W - CW at hC1
  obtain ⟨hR1, hR2⟩ := round_welfare hb hs ib1 ib2 is1 is2 N d c hd hcd
  change RW ≤ CW + 2*d at hR1
  change CO ≤ RO + 2*d at hR2
  have hcomparison : K + CW ≤ r * (K + CO) + η := by
    have h1 := mul_le_mul_of_nonneg_right hrlt.le hC0
    have h2 : 0 ≤ r*η := mul_nonneg hr hη.le
    have heq : K = M + η := rfl
    nlinarith only [h1, h2, heq, hrEq, hC1]
  have hround : K + RW ≤ r * (K + RO) + η + 4*d := by
    have h1 := mul_le_mul_of_nonneg_left hR2 hr
    have h2 := mul_le_mul_of_nonneg_right hrlt.le hd.le
    nlinarith only [h1, h2, hcomparison, hR1]
  have hD : J/2 ≤ K + RO := by
    have h1 : ε*J ≤ J := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hεle hJ.le
    have hdJ : d < J/32 := hdsmall.trans_le (div_le_div_of_nonneg_right h1 (by norm_num))
    have hJR : J - 2*d ≤ K + RO := by
      change O - W - 2*d ≤ _
      linarith only [hC1, hCW, hR2]
    linarith only [hdJ, hJR, hJ]
  have hwelfare : K + RW < (r+ε) * (K + RO) := by
    have h1 := mul_le_mul_of_nonneg_left hD hε.le
    rw [add_mul]
    have h2 : η + 4*d < ε*(J/2) := by
      calc
        η + 4*d < (ε*J)/2 := by linarith only [hηsmall, hdsmall, mul_pos hε hJ]
        _ = ε*(J/2) := mul_div_assoc ε J 2
    linarith only [h1, h2, hround]
  exact emit_grid (down_measurable N d c hd hcd) (up_measurable N d c hd hcd)
    (hb.mono fun _ hx => down_mono N d c hd hcd hx.2)
    (hs.mono fun _ hx => up_mono N d c hd hcd hx.2)
    d K (r+ε) hd hK
    (balanced_load hb hs ib1 ib2 is1 is2 N d c hd hcd K hK.le he
      (fun z hz => (hMprice z hz).trans (le_add_of_nonneg_right hη.le)))
    hwelfare

end OMA.P_finance_two_unit_fixed_price_trade_R1_H2_R1_H1

theorem OMA.solution : OMA.R_finance_two_unit_fixed_price_trade_R1_H2_R1.H1 := by
  intro I hI ε hε
  exact OMA.P_finance_two_unit_fixed_price_trade_R1_H2_R1_H1.instance_grid I hI ε hε
