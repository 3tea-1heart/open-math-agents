import OMAStatements.S_mo_200318

namespace ProjectionCounterexample
open OMA.S_mo_200318 Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal

noncomputable def nearest (x : ℝ) : ℝ := if x < 0 then -1 else 1

def cell (n : ℕ) : Set ℝ := Ioo ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹)

def domain : Set ℝ := ⋃ n, cell n

noncomputable def testMap (n : ℕ) (a : ℝ) : ℝ → ℝ :=
  (cell n).indicator (fun _ => a - 1) + 1

lemma locally_smooth {g : ℝ → ℝ} {Ω : Set ℝ}
    (hg : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, g y = g x) : ContDiffOn ℝ ∞ g Ω :=
  fun x hx => (contDiffAt_const.congr_of_eventuallyEq (hg x hx)).contDiffWithinAt

lemma locally_sobolev {g : ℝ → ℝ} {Ω : Set ℝ}
    (hg : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, g y = g x) (hi : IntegrableOn g Ω) :
    Sobolev volume Ω 1 2 g 0 := by
  refine ⟨memLp_one_iff_integrable.mpr hi,
    fun k _ => MemLp.zero (ε := ℝ [×(k + 1)]→L[ℝ] ℝ),
    fun K hK hcompact => ⟨fun _ => g, fun _ => locally_smooth hg, by simp, fun k _ => ?_⟩⟩
  have he : iteratedFDeriv ℝ (k + 1) g =ᵐ[volume.restrict K] 0 := by
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with x hx
    have eqv : g =ᶠ[𝓝 x] fun _ => g x := hg x (hK hx)
    rw [(eqv.iteratedFDeriv (𝕜 := ℝ) (k + 1)).eq_of_nhds]
    simp [iteratedFDeriv_const_of_ne]
  have hz : eLpNorm (iteratedFDeriv ℝ (k + 1) g) 1 (volume.restrict K) = 0 := by
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_zero (ε := ℝ [×(k + 1)]→L[ℝ] ℝ)
  simp [hz]

lemma cell_lt (n : ℕ) : ((n + 2 : ℝ)⁻¹) < (n + 1 : ℝ)⁻¹ :=
  inv_strictAnti₀ (by positivity) (by linarith)

lemma domain_open : IsOpen domain := isOpen_iUnion fun _ => isOpen_Ioo

lemma domain_sub : domain ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact ⟨(by positivity : (0 : ℝ) < (n + 2 : ℝ)⁻¹).le.trans hn.1.le,
    hn.2.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩

lemma domain_fin : volume domain ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono domain_sub)

lemma cell_disjoint {n m : ℕ} (hne : n ≠ m) : Disjoint (cell n) (cell m) := by
  rw [disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hne with h | h
  · have : (m + 1 : ℝ)⁻¹ ≤ (n + 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by norm_cast; omega)
    linarith [hx.1, hy.2]
  · have : (n + 1 : ℝ)⁻¹ ≤ (m + 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by norm_cast; omega)
    linarith [hy.1, hx.2]

lemma testMap_lc (n : ℕ) (a : ℝ) (x : ℝ) (hx : x ∈ domain) :
    ∀ᶠ y in 𝓝 x, testMap n a y = testMap n a x := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  have ho : IsOpen (cell m) := isOpen_Ioo
  filter_upwards [ho.mem_nhds hm] with y hy
  by_cases h : m = n
  · subst m; simp [testMap, indicator_of_mem hm, indicator_of_mem hy]
  · have hd := disjoint_left.mp (cell_disjoint h)
    simp [testMap, indicator_of_notMem (hd hm), indicator_of_notMem (hd hy)]

lemma testMap_int (n : ℕ) (a : ℝ) : IntegrableOn (testMap n a) domain :=
  ((integrableOn_const (C := a - 1) domain_fin).indicator (isOpen_Ioo : IsOpen (cell n)).measurableSet).add
    (integrableOn_const (C := (1 : ℝ)) domain_fin)

lemma lp1_eq {g : ℝ → ℝ} (hg : IntegrableOn g domain) :
    (eLpNorm g 1 (volume.restrict domain)).toReal = ∫ x in domain, |g x| := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable]
  rfl

lemma dist_testMap (n : ℕ) (a b : ℝ) :
    ∫ x in domain, |testMap n a x - testMap n b x| =
      ((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹) * |a - b| := by
  have hf : (fun x => |testMap n a x - testMap n b x|) =
      (cell n).indicator (fun _ => |a - b|) := by
    ext x
    by_cases hx : x ∈ cell n <;> simp [testMap, hx]
  have hm : MeasurableSet (cell n) := isOpen_Ioo.measurableSet
  have hs : cell n ⊆ domain := subset_iUnion cell n
  rw [hf, integral_indicator hm, Measure.restrict_restrict hm, inter_eq_left.mpr hs,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul, measureReal_def,
    cell, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (cell_lt n).le)]

lemma testMap_nearest (n : ℕ) (a : ℝ) :
    nearest ∘ testMap n a = testMap n (nearest a) := by
  ext x
  by_cases hx : x ∈ cell n <;> simp [testMap, hx, nearest]

end ProjectionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200318.main) := by
  open ProjectionCounterexample OMA.S_mo_200318 Set MeasureTheory Filter in
  open scoped Topology ContDiff ENNReal in
  intro hmain
  have hM : IsCompact ({-1, 1} : Set ℝ) :=
    ((finite_singleton (1 : ℝ)).insert (-1)).isCompact
  have hEmb : Embedded ({-1, 1} : Set ℝ) :=
    ⟨⊥, fun a ha => ⟨{z | z ≠ -a}, isOpen_ne,
      by rcases ha with rfl | rfl <;> norm_num,
      (· - a), (contDiff_id.sub contDiff_const).contDiffOn,
      by rw [(hasFDerivAt_sub_const (𝕜 := ℝ) (x := a) a).fderiv]; exact Function.bijective_id,
      fun y hy => by
        change y ≠ -a at hy
        rcases ha with rfl | rfl
        · simp; grind
        · simp [hy, sub_eq_zero]⟩⟩
  have hsubU : ({-1, 1} : Set ℝ) ⊆ {y : ℝ | y ≠ 0} := by
    intro x hx; rcases hx with rfl | rfl <;> norm_num
  have hsmooth : ContDiffOn ℝ ∞ nearest {y : ℝ | y ≠ 0} :=
    locally_smooth fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · filter_upwards [gt_mem_nhds h] with y hy; simp [nearest, hy, h]
      · filter_upwards [lt_mem_nhds h] with y hy
        simp [nearest, not_lt.mpr hy.le, not_lt.mpr h.le]
  have hspec : ∀ y ∈ {y : ℝ | y ≠ 0},
      nearest y ∈ ({-1, 1} : Set ℝ) ∧ ∀ z ∈ ({-1, 1} : Set ℝ),
        dist y (nearest y) ≤ dist y z ∧ (dist y (nearest y) = dist y z → z = nearest y) := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have ht : |y + 1| < |y - 1| := by
        rw [abs_of_neg (by linarith : y - 1 < 0), abs_lt]; constructor <;> linarith
      simp [nearest, h, Real.dist_eq, ht.le, ht.ne]
    · have ht : |y - 1| < |y + 1| := by
        rw [abs_of_pos (by linarith : 0 < y + 1), abs_lt]; constructor <;> linarith
      simp [nearest, not_lt.mpr h.le, Real.dist_eq, ht.le, ht.ne]
  have hf : IntegrableOn (fun _ : ℝ => (1 : ℝ)) domain := integrableOn_const domain_fin
  obtain ⟨C, h, hC, hh, est⟩ := hmain ℝ ℝ volume domain domain_open
    (isCompact_Icc.isBounded.subset domain_sub) {-1, 1} {y | y ≠ 0} nearest
    hM hEmb isOpen_ne hsubU hsmooth hspec 1 2 le_rfl (by norm_num)
    1 0 (locally_sobolev (fun _ _ => .of_forall fun _ => rfl) hf) (by simp)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / h)
  let d : ℝ := (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹
  have hd : 0 < d := sub_pos.mpr (cell_lt n)
  have h2d : 2 * d < h := by
    have h1 : 2 < ((n : ℝ) + 1) * h :=
      (div_lt_iff₀ hh).mp (hn.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have h2 : 2 * (n + 1 : ℝ)⁻¹ < h := by
      rw [← div_eq_mul_inv]; exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith [show (0 : ℝ) < (n + 2 : ℝ)⁻¹ by positivity]
  let a : ℝ := (C + 1)⁻¹
  have ha : 0 < a := by positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hCa : C * a < 1 := by
    rw [← div_eq_mul_inv]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have sum_eq (g : ℝ → ℝ) (hg : IntegrableOn g domain) :
      (∑ k ∈ Finset.range 3, orderDist (volume.restrict domain) 1 g 1 0 0 k) =
        ∫ x in domain, |g x - 1| := by
    have hz (k : ℕ) : orderDist (volume.restrict domain) 1 g 1 0 0 (k + 1) = 0 := by
      simp only [orderDist, sub_self]
      rw [eLpNorm_zero (ε := ℝ [×(k + 1)]→L[ℝ] ℝ)]
      rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hz 1, hz 0, add_zero, add_zero]
    exact lp1_eq (hg.sub hf)
  have hclose (b : ℝ) (hb : |b - 1| ≤ 2) :
      (∑ k ∈ Finset.range 3, orderDist (volume.restrict domain) 1 (testMap n b) 1 0 0 k) ≤ h := by
    rw [sum_eq _ (testMap_int n b),
      show (∫ x in domain, |testMap n b x - 1|) = ∫ x in domain, |testMap n b x - testMap n 1 x|
        by simp [testMap],
      dist_testMap]
    nlinarith only [h2d, mul_le_mul_of_nonneg_left hb hd.le]
  have hne (b : ℝ) (hb : b ≠ 0) (x : ℝ) : testMap n b x ≠ 0 := by
    by_cases hx : x ∈ cell n <;> simp [testMap, hx, hb]
  obtain ⟨D, hD, bd⟩ := est (testMap n a) (testMap n (-a)) 0 0
    (locally_sobolev (testMap_lc n a) (testMap_int n a))
    (locally_sobolev (testMap_lc n (-a)) (testMap_int n (-a)))
    (.of_forall fun x => ⟨hne a ha.ne' x, hne (-a) (neg_ne_zero.mpr ha.ne') x⟩)
    (hclose a (by rw [abs_le]; constructor <;> linarith))
    (hclose (-a) (by rw [abs_le]; constructor <;> linarith)) 0 (Nat.zero_le _)
  have hproj := memLp_one_iff_integrable.mp hD.1
  simp only [orderDist, sub_zero] at bd
  rw [lp1_eq ((testMap_int n a).sub (testMap_int n (-a))),
    lp1_eq hproj, testMap_nearest, testMap_nearest] at bd
  simp only [Pi.sub_apply] at bd
  rw [dist_testMap, dist_testMap,
    show nearest a = 1 by simp [nearest, not_lt.mpr ha.le],
    show nearest (-a) = -1 by simp [nearest, ha],
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - -a),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - -1)] at bd
  nlinarith only [bd, mul_lt_mul_of_pos_right hCa (by positivity : 0 < 2 * d)]
