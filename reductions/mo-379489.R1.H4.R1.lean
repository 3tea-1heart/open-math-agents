import OMAReductions.R_mo_379489_R1
import Mathlib

-- Reduction mo-379489.R1.H4.R1 of step mo-379489.R1.H4
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_379489_R1_H4_R1

/-!
High-dimensional Kakeya dimension from two finite estimates

The proof follows the arithmetic approach of Bourgain and Katz–Tao. Each
Hausdorff cover supplies a band with many equally spaced hits on a segment.
Keeping track of how many different starts work for one step serves two purposes.

* The pair count alone proves the unconditional lower bound (n + 1) / 2.
* For full dimension the arithmetic input need only count steps supporting
  many progressions in a bounded interval of integers.

A separate regularity argument proves positive volume if the starting map
has finite local slope on a set of positive surface measure. The theorem
necessary_conditions records both unconditional restrictions on a counterexample.

The finite density and counting inputs are left as explicit hypotheses.
-/

open OMA.S_mo_379489 MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Pointwise

/-- A finite density estimate along the grids used below. The quantitative theorem
of Leng, Sah and Sawhney (arXiv:2402.17995) gives more decay, since log log of the
grid size is linear in k up to an additive constant. For m below five use the
fact that a progression of length five contains the shorter progression. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → ∃ C : ℕ,
    ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.range (2 ^ (2 ^ k)) →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 (2 ^ (2 ^ k)) → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        A.card * (k + 1) ^ 2 ≤ (2 ^ (2 ^ k)) * C

/-- A bounded version of the arithmetic Kakeya counting problem.
It suffices to have the estimate for arbitrarily large l. For each N the sets
of points and differences lie in a fixed finite interval. Each difference must
work for at least N distinct starts. Even the position i = 0 is required, so
all these starts belong to A. This estimate is conjectural. -/
def H2 : Prop := ∀ L : ℕ, ∃ l m C : ℕ, L ≤ l ∧ 3 ≤ m ∧
    ∀ N : ℕ, 0 < N → ∀ A D : Finset ℤ,
      A ⊆ Finset.Icc (0 : ℤ) ((N : ℤ) ^ (4 * l)) → D ⊆ Finset.Icc (0 : ℤ) ((N : ℤ) ^ (4 * l)) →
      A.card ≤ N ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, N ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      D.card ≤ C * N ^ (l + 1)

/-- The open cone over positive surface measure has positive ambient volume. -/
lemma radial_volume {n : ℕ} {E : Set (Direction n)} (hE : MeasurableSet E)
    (hm : 0 < (volume : Measure (Space n)).toSphere E) :
    volume (Ioo (0 : ℝ) 1 • Subtype.val '' E) ≠ 0 := by
  rw [Measure.toSphere_apply' _ hE] at hm
  intro h
  rw [h, mul_zero] at hm
  exact lt_irrefl _ hm

/-- Shorten each unit segment to realize every vector of the open cone. -/
lemma cone_family {n : ℕ} {E : Set (Direction n)} (c : Direction n → Space n) :
    ∀ x ∈ Ioo (0 : ℝ) 1 • Subtype.val '' E, ∃ y : Space n,
      ∀ t ∈ Icc (0 : ℝ) 1, y + t • x ∈
        {y : Space n | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = y} := by
  intro x hx
  obtain ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
  refine ⟨c v, ?_⟩
  intro t ht
  refine ⟨v, hv, t * a, ⟨mul_nonneg ht.1 ha.1.le, ?_⟩, ?_⟩
  · simpa using mul_le_mul ht.2 ha.2.le ha.1.le zero_le_one
  · rw [mul_smul]

/-- Pass to a family on which at least one coordinate has magnitude at least 1/R.
The choice of coordinate may depend on the vector. -/
lemma sector_coord {n : ℕ} [NeZero n] {S : Set (Space n)} (hS : volume S ≠ 0) :
    ∃ R : ℕ, volume {x ∈ S | ∃ j : Fin n, 1 ≤ (R : ℝ) * |x j|} ≠ 0 := by
  let G := fun R : ℕ => {x ∈ S | ∃ j : Fin n, 1 ≤ (R : ℝ) * |x j|}
  have hsub : S \ {0} ⊆ ⋃ R, G R := by
    intro x hx
    have hn : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx.2 (show x = 0 by ext i; exact h i)
    obtain ⟨j, hj⟩ := hn
    obtain ⟨R, hR⟩ := exists_nat_gt (1 / |x j|)
    exact mem_iUnion.mpr ⟨R, hx.1, j, ((div_lt_iff₀ (abs_pos.mpr hj)).mp hR).le⟩
  by_contra! h
  have hz := measure_mono_null hsub (measure_iUnion_null (s := G) h)
  rw [measure_sdiff_null (measure_singleton _)] at hz
  exact hS hz

/-- The times spent in one mesh cell have diameter at most R times the mesh size. -/
lemma time_cell {n R : ℕ} {r : ℝ} (hr : 0 < r) {x : Space n}
    (hx : ∃ j, 1 ≤ (R : ℝ) * |x j|) (y : Space n) (a : Fin n → ℤ) :
    volume {t : ℝ | (fun j : Fin n => ⌊(y + t • x) j / r⌋) = a} ≤
      R * ENNReal.ofReal r := by
  obtain ⟨j, hj⟩ := hx
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun t ht s hs => ?_)
  have he : ⌊(y j + t * x j) / r⌋ = ⌊(y j + s * x j) / r⌋ :=
    congrFun (Eq.trans ht (Eq.symm hs)) j
  have h : |(y j + t * x j) / r - (y j + s * x j) / r| ≤ 1 := by
    have h1 := Int.floor_le ((y j + t * x j) / r)
    have h2 := Int.lt_floor_add_one ((y j + t * x j) / r)
    rw [he] at h1 h2
    exact abs_le.mpr (by constructor <;> linarith [Int.floor_le ((y j + s * x j) / r),
      Int.lt_floor_add_one ((y j + s * x j) / r)])
  rw [← sub_div, add_sub_add_left_eq_sub, ← sub_mul, abs_div, abs_of_pos hr,
    div_le_iff₀ hr, one_mul, abs_mul] at h
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) R),
      mul_le_mul_of_nonneg_left hj (abs_nonneg (t - s))])

/-- Count hits on a grid translated by x. Outside the interval [-1,1] there are no hits. -/
lemma translated_count (N m : ℕ) (hN : 0 < N) (w : ℝ≥0∞)
    (hcap : ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 N → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        (A.card : ℝ≥0∞) ≤ N * w)
    (A : Set ℝ) (hA : A ⊆ Icc (0 : ℝ) 1)
    (hmiss : ∀ z : ℝ, ∀ d ∈ Finset.Icc 1 N,
      ¬ ∀ i : ℕ, i < m → z + (i : ℝ) * ((d : ℝ) / N) ∈ A)
    (x : ℝ) :
    (∑ j ∈ Finset.range N, ((fun r : ℝ => r + (j : ℝ) / N) ⁻¹' A).indicator
        (fun _ => (1 : ℝ≥0∞)) x) ≤
      (Icc (-1 : ℝ) 1).indicator (fun _ => (N : ℝ≥0∞) * w) x := by
  classical
  let B := (Finset.range N).filter fun j : ℕ => x + (j : ℝ) / N ∈ A
  have he : (∑ j ∈ Finset.range N, ((fun r : ℝ => r + (j : ℝ) / N) ⁻¹' A).indicator
        (fun _ => (1 : ℝ≥0∞)) x) = (B.card : ℝ≥0∞) := by
    simp only [Set.indicator, mem_preimage, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, B]
  rw [he]
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    apply hcap B (Finset.filter_subset _ _)
    intro a d hd hap
    apply hmiss (x + (a : ℝ) / N) d hd
    intro i hi
    have hj := (Finset.mem_filter.mp (hap i hi)).2
    push_cast at hj
    convert hj using 1
    ring
  · rw [Set.indicator_of_notMem hx]
    have hb : B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨h, hh⟩ := Finset.mem_filter.mp hj
      have hj1 : (j : ℝ) / N ≤ 1 := (div_le_one (by positivity : 0 < (N : ℝ))).mpr
        (by exact_mod_cast (Finset.mem_range.mp h).le)
      obtain ⟨h0, h1⟩ := hA hh
      exact hx ⟨by linarith, by linarith [show 0 ≤ (j : ℝ) / N by positivity]⟩
    simp [hb]

/-- Integrate the translated counts to bound the measure of a set of times
containing no progression with any of the prescribed steps. -/
lemma time_bound (N m : ℕ) (hN : 0 < N) (w : ℝ≥0∞)
    (hcap : ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 N → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        (A.card : ℝ≥0∞) ≤ N * w)
    (A : Set ℝ) (hA : A ⊆ Icc (0 : ℝ) 1) (hAm : MeasurableSet A)
    (hmiss : ∀ z : ℝ, ∀ d ∈ Finset.Icc 1 N,
      ¬ ∀ i : ℕ, i < m → z + (i : ℝ) * ((d : ℝ) / N) ∈ A) :
    volume A ≤ w * 2 := by
  let U := fun j : ℕ => (fun r : ℝ => r + (j : ℝ) / N) ⁻¹' A
  have hU (j : ℕ) : MeasurableSet (U j) := hAm.preimage (by fun_prop)
  have h : (∫⁻ x, ∑ j ∈ Finset.range N, (U j).indicator (fun _ => (1 : ℝ≥0∞)) x) ≤
      ∫⁻ x, (Icc (-1 : ℝ) 1).indicator (fun _ => (N : ℝ≥0∞) * w) x :=
    lintegral_mono (translated_count N m hN w hcap A hA hmiss)
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hU j)),
    lintegral_indicator_const measurableSet_Icc, Real.volume_Icc] at h
  have he (j : ℕ) : (∫⁻ x, (U j).indicator (fun _ => (1 : ℝ≥0∞)) x) = volume A := by
    rw [lintegral_indicator_const (hU j), one_mul]
    exact measure_preimage_add_right _ _ _
  simp_rw [he] at h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] at h
  have h2 : ENNReal.ofReal (1 - (-1 : ℝ)) = 2 := by norm_num
  rw [h2] at h
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hN.ne') (by finiteness)).mp h

/-- Remove starts of progressions for each candidate gap. If every removed
set is small, the remaining times are progression-free and also have small
measure by time_bound. The losses cannot add up to a whole unit interval. -/
lemma force_step {n m R : ℕ} (hm : 0 < m) {M : ℕ → ℕ} (hM : ∀ k, 0 < M k)
    {w η : ℕ → ℝ≥0∞} (hw : (∑' k, (w k * 2 + M k * η k)) < 1)
    (hcap : ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.range (M k) →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 (M k) → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        (A.card : ℝ≥0∞) ≤ M k * w k)
    {Z : Set (Space n)} (hz : Z.Countable)
    {U : ℕ → Set (Space n)} (hU : ∀ k, MeasurableSet (U k))
    {x y : Space n} (hx : x ≠ 0) (hx' : ∃ j, 1 ≤ (R : ℝ) * |x j|)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, y + t • x ∈ Z ∪ ⋃ k, U k) :
    ∃ k, ∃ d ∈ Finset.Icc 1 (M k), ((d : ℝ) / M k) • x ∈
      {v : Space n | ∃ x y : Space n, (∃ j, 1 ≤ (R : ℝ) * |x j|) ∧
        η k < volume {z : ℝ | ∀ i : ℕ, i < m → y + z • x + (i : ℝ) • v ∈ U k}} := by
  let g := fun t : ℝ => y + t • x
  let A := fun k => Icc (0 : ℝ) 1 ∩ g ⁻¹' U k
  have hi : Function.Injective g := fun _ _ he => smul_left_injective ℝ hx (add_left_cancel he)
  have hn := (hz.preimage hi).measure_zero volume
  have hsub : Icc (0 : ℝ) 1 ⊆ (g ⁻¹' Z) ∪ ⋃ k, A k := by
    intro t ht
    rcases hc t ht with h|h
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨k, ht, hk⟩)
  by_contra hnone
  have hb (k : ℕ) : volume (A k) ≤ w k * 2 + M k * η k := by
    let P := fun d : ℕ => {z : ℝ | ∀ i : ℕ, i < m →
      y + z • x + (i : ℝ) • (((d : ℝ) / M k) • x) ∈ U k}
    let V := ⋃ d ∈ Finset.Icc 1 (M k), P d
    have hv : volume V ≤ (M k : ℝ≥0∞) * η k := by
      have hp (d : ℕ) (hd : d ∈ Finset.Icc 1 (M k)) : volume (P d) ≤ η k :=
        le_of_not_gt (fun h => hnone ⟨k, d, hd, x, y, hx', h⟩)
      refine (measure_biUnion_finset_le _ _).trans ?_
      simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.sum_le_sum (s := Finset.Icc 1 (M k)) hp
    let W := toMeasurable volume V
    have hA : MeasurableSet (A k) :=
      measurableSet_Icc.inter ((hU k).preimage (by unfold g; fun_prop))
    have hr : volume (A k \ W) ≤ w k * 2 := by
      apply time_bound (M k) m (hM k) _ (hcap k) _ (sdiff_subset.trans inter_subset_left)
        (hA.inter (measurableSet_toMeasurable _ _).compl)
      intro z d hd h
      have hz : z ∉ W := by simpa using (h 0 hm).2
      apply hz
      apply subset_toMeasurable volume V
      refine mem_iUnion₂.mpr ⟨d, hd, ?_⟩
      intro i hi
      have hg : y + (z + (i : ℝ) * ((d : ℝ) / M k)) • x ∈ U k := (h i hi).1.2
      rwa [add_smul, mul_smul, ← add_assoc] at hg
    have hsub' : A k ⊆ (A k \ W) ∪ W := by grind
    exact (measure_mono hsub').trans ((measure_union_le _ _).trans
      (add_le_add hr ((measure_toMeasurable V).le.trans hv)))
  have hl := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [hn, zero_add, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hl
  exact hw.not_ge (hl.trans ((measure_iUnion_le A).trans (ENNReal.tsum_le_tsum hb)))

/-- From zero Hausdorff measure take a countable cover of cost below one. -/
lemma cheap_cover {n : ℕ} {S : Set (Space n)} {d : ℝ≥0}
    (hd : dimH S < (d : ℝ≥0∞)) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ V : ℕ → Set (Space n), S ⊆ ⋃ j, V j ∧ (∀ j, ediam (V j) ≤ r) ∧
       (∑' j, ⨆ _ : (V j).Nonempty, ediam (V j) ^ (d : ℝ)) < 1 := by
  have hz := hausdorffMeasure_of_dimH_lt hd
  rw [Measure.hausdorffMeasure_apply] at hz
  have h : (⨅ V : ℕ → Set (Space n), ⨅ _ : S ⊆ ⋃ j, V j,
      ⨅ _ : ∀ j, ediam (V j) ≤ r,
       ∑' j, ⨆ _ : (V j).Nonempty, ediam (V j) ^ (d : ℝ)) < 1 := by
    apply lt_of_le_of_lt _ (show (0 : ℝ≥0∞) < 1 from zero_lt_one)
    exact (le_iSup₂_of_le r hr le_rfl).trans_eq hz
  simpa only [iInf_lt_iff, exists_prop] using h

/-- The sets in one diameter band form a finite family after taking closures.
The smaller endpoint controls their number and the larger controls their diameters. -/
lemma cover_band {n : ℕ} (V : ℕ → Set (Space n)) {d : ℝ≥0}
    (hv : (∑' j, ⨆ _ : (V j).Nonempty, ediam (V j) ^ (d : ℝ)) < 1)
    {a b : ℝ≥0∞} (ha : 0 < a) :
    ∃ F : Finset (Set (Space n)), (∀ U ∈ F, IsClosed U ∧ ediam U ≤ b) ∧
      (F.card : ℝ≥0∞) * a ^ (d : ℝ) ≤ 1 ∧
      ∀ j, a < ediam (V j) → ediam (V j) ≤ b → ∀ x ∈ V j, x ∈ ⋃₀ (↑F : Set (Set (Space n))) := by
  classical
  let f := fun j => ⨆ _ : (V j).Nonempty, ediam (V j) ^ (d : ℝ)
  let J := {j | a < ediam (V j) ∧ ediam (V j) ≤ b}
  have hge {j : ℕ} (hj : j ∈ J) : a ^ (d : ℝ) ≤ f j := by
    have hne : (V j).Nonempty := by
      by_contra! he
      have ht := hj.1
      rw [he, ediam_empty] at ht
      exact ht.not_ge bot_le
    exact le_iSup_of_le hne (ENNReal.rpow_le_rpow hj.1.le d.coe_nonneg)
  have hfin : J.Finite := (ENNReal.finite_const_le_of_tsum_ne_top
    (a := f) ((hv.trans_le le_top).ne) (ENNReal.rpow_pos_of_nonneg ha d.coe_nonneg).ne').subset
      (fun _ hj => hge hj)
  let I := hfin.toFinset
  let F := I.image (fun j => closure (V j))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨isClosed_closure, by rw [Metric.ediam_closure]; exact (hfin.mem_toFinset.mp hj).2⟩
  · calc
      _ ≤ (I.card : ℝ≥0∞) * a ^ (d : ℝ) :=
        mul_le_mul_left (Nat.cast_le.mpr (show F.card ≤ I.card from Finset.card_image_le)) _
      _ = ∑ _j ∈ I, a ^ (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ I, f j := Finset.sum_le_sum (fun _ hj => hge (hfin.mem_toFinset.mp hj))
      _ ≤ ∑' j, f j := ENNReal.sum_le_tsum I
      _ ≤ 1 := hv.le
  · intro j hj hj' x hx
    have hi : j ∈ I := hfin.mem_toFinset.mpr ⟨hj, hj'⟩
    exact Set.mem_sUnion.mpr ⟨_, Finset.mem_image_of_mem _ hi, subset_closure hx⟩


lemma between_rates {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (nhds 0))
    {a : ℝ≥0∞} (ha : 0 < a) (h : a ≤ δ 0) :
    ∃ k, δ (k + 1) < a ∧ a ≤ δ k := by
  have he : ∃ j, δ j < a := (hδ.eventually (gt_mem_nhds ha)).exists
  classical
  have hj := Nat.find_spec he
  cases eq : Nat.find he with
  | zero => rw [eq] at hj; exact False.elim (h.not_gt hj)
  | succ k =>
    rw [eq] at hj
    exact ⟨k, hj, not_lt.mp (Nat.find_min he (by omega : k < Nat.find he))⟩

/-- Group a cheap cover into bands. The diameter-zero members cost only a
countable exceptional set, which intersects each nonconstant segment in a null set of times. -/
lemma scale_cover {n : ℕ} {S : Set (Space n)} {d : ℝ≥0} (hd : dimH S < (d : ℝ≥0∞))
    {δ : ℕ → ℝ≥0∞} (hpos : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (nhds 0)) :
    ∃ (Z : Set (Space n)) (F : ℕ → Finset (Set (Space n))), Z.Countable ∧
      (∀ k, ∀ U ∈ F k, IsClosed U ∧ ediam U ≤ δ k) ∧
      (∀ k, ((F k).card : ℝ≥0∞) * δ (k + 1) ^ (d : ℝ) ≤ 1) ∧
      S ⊆ Z ∪ ⋃ k, ⋃₀ (↑(F k) : Set (Set (Space n))) := by
  obtain ⟨V, hc, hr, hv⟩ := cheap_cover hd (hpos 0)
  choose F hF hcard hmem using fun k => cover_band V hv (hpos (k + 1)) (b := δ k)
  let Z := ⋃ j : ℕ, ⋃ _ : ediam (V j) = 0, V j
  refine ⟨Z, F, Set.countable_iUnion (fun j => Set.countable_iUnion
    (fun h => (Metric.ediam_eq_zero_iff.mp h).countable)), hF, hcard, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hc hx)
  by_cases h : ediam (V j) = 0
  · exact Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h, hj⟩⟩)
  obtain ⟨k, hk, hk'⟩ := between_rates hδ (pos_iff_ne_zero.mpr h) (hr j)
  exact Or.inr (Set.mem_iUnion.mpr ⟨k, hmem k j hk hk' x hj⟩)

/-- Recovering the original vector from a gap j/N costs at most N^n per gap. -/
lemma dilate_bound {n N : ℕ} {D : Set (Space n)} :
    volume (⋃ j ∈ Finset.Icc 1 N, ((N : ℝ) / (j : ℝ)) • D) ≤
      (N : ℝ≥0∞) ^ (n + 1) * volume D := by
  have h (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      volume (((N : ℝ) / (j : ℝ)) • D) ≤ (N : ℝ≥0∞) ^ n * volume D := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [Measure.addHaar_smul_of_nonneg _ (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp only [Space, finrank_euclideanSpace_fin]
    apply mul_le_mul_left
    apply pow_le_pow_left'
    simpa using ENNReal.ofReal_le_ofReal (div_le_self (show 0 ≤ (N : ℝ) by positivity) hj')
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 N, volume (((N : ℝ) / (j : ℝ)) • D) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 N, (N : ℝ≥0∞) ^ n * volume D := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
                    pow_succ', mul_assoc]

lemma recover_step {n N j : ℕ} (hj : j ∈ Finset.Icc 1 N) {x : Space n} {D : Set (Space n)}
    (hx : ((j : ℝ) / N) • x ∈ D) :
    x ∈ ((N : ℝ) / (j : ℝ)) • D := by
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine Set.mem_smul_set.mpr ⟨_, hx, ?_⟩
  rw [← mul_smul, show (N : ℝ) / j * (j / N) = 1 by field_simp, one_smul]

/-- A sufficiently cheap cover would force the positive-volume family into
a union of dilated sets of steps of smaller total volume. -/
theorem cover_contradiction {n m R : ℕ} [NeZero n] (hm : 0 < m) {d : ℝ≥0} {K S : Set (Space n)}
    (hx' : ∀ x ∈ S, ∃ j, 1 ≤ (R : ℝ) * |x j|)
    (hs : ∀ x ∈ S, ∃ y, ∀ t ∈ Icc (0 : ℝ) 1, y + t • x ∈ K)
    {M : ℕ → ℕ} (hM : ∀ k, 0 < M k)
    {w η : ℕ → ℝ≥0∞} (hw : (∑' k, (w k * 2 + M k * η k)) < 1)
    (hcap : ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.range (M k) →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 (M k) → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        (A.card : ℝ≥0∞) ≤ M k * w k)
    {δ : ℕ → ℝ≥0∞} (hpos : ∀ k, 0 < δ k) (hδ : Tendsto δ atTop (nhds 0))
    {e : ℕ → ℝ≥0∞} (he : (∑' k, e k) < volume S)
    (hstep : ∀ k : ℕ, ∀ F : Finset (Set (Space n)),
       (∀ U ∈ F, ediam U ≤ δ k) →
       (F.card : ℝ≥0∞) * δ (k + 1) ^ (d : ℝ) ≤ 1 →
       (M k : ℝ≥0∞) ^ (n + 1) *
         volume {v : Space n | ∃ x y : Space n, (∃ j, 1 ≤ (R : ℝ) * |x j|) ∧
        η k < volume {z : ℝ | ∀ i : ℕ, i < m →
          y + z • x + (i : ℝ) • v ∈ (⋃₀ (↑F : Set (Set (Space n))))}} ≤ e k) :
    (d : ℝ≥0∞) ≤ dimH K := by
  by_contra! hd
  obtain ⟨Z, F, hZ, hF, hcard, hc⟩ := scale_cover hd hpos hδ
  let U := fun k => ⋃₀ (↑(F k) : Set (Set (Space n)))
  have hU (k : ℕ) : MeasurableSet (U k) := by
    unfold U
    rw [Set.sUnion_eq_biUnion]
    exact (F k).finite_toSet.measurableSet_biUnion (fun B hB => (hF k B hB).1.measurableSet)
  let D := fun k => {v : Space n | ∃ x y : Space n, (∃ j, 1 ≤ (R : ℝ) * |x j|) ∧
        η k < volume {z : ℝ | ∀ i : ℕ, i < m → y + z • x + (i : ℝ) • v ∈ U k}}
  let G := fun k => ⋃ j ∈ Finset.Icc 1 (M k), ((M k : ℝ) / (j : ℝ)) • D k
  have hsub : S \ {0} ⊆ ⋃ k, G k := by
    intro x hx
    obtain ⟨y, hy⟩ := hs x hx.1
    obtain ⟨k, j, hj, h⟩ := force_step hm hM hw hcap hZ hU
      (show x ≠ 0 from hx.2) (hx' x hx.1) (fun t ht => hc (hy t ht))
    exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨j, hj, recover_step hj h⟩⟩
  have hv := measure_mono (μ := volume) hsub
  rw [measure_sdiff_null (measure_singleton _)] at hv
  apply he.not_ge
  refine hv.trans ((measure_iUnion_le G).trans (ENNReal.tsum_le_tsum fun k => ?_))
  exact (dilate_bound (N := M k) (D := D k)).trans
    (hstep k (F k) (fun B hB => (hF k B hB).2) (hcard k))

/-- Build an integer linear form nonzero on a prescribed finite set of
nonzero vectors, by adding one coordinate at a time with a dominating coefficient. -/
lemma separate {n : ℕ} (S : Finset (Fin n → ℤ)) :
    ∃ L : (Fin n → ℤ) →+ ℤ, ∀ x ∈ S, x ≠ 0 → L x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨L, hL⟩ := ih
    by_cases hx : x ≠ 0 ∧ L x = 0
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra! h
        exact hx.1 (funext h)
      let b := 1 + ∑ y ∈ S, |y i|
      let M : (Fin n → ℤ) →+ ℤ := {
        toFun := fun y => b * L y + y i
        map_zero' := by simp
        map_add' := by intros; simp; ring }
      refine ⟨M, ?_⟩
      intro y hy hy0
      rcases Finset.mem_insert.mp hy with rfl | hy
      · change b * L _ + _ ≠ 0
        simpa [hx.2] using hi
      have hsmall : |y i| < b := by
        have h := Finset.single_le_sum (f := fun z : Fin n → ℤ => |z i|)
          (fun z _ => abs_nonneg _) hy
        unfold b
        omega
      change b * L y + y i ≠ 0
      intro h
      have h1 : 1 ≤ |L y| := by have := abs_pos.mpr (hL y hy hy0); omega
      have h2 : b ≤ |b * L y| := by
        have hb : 0 ≤ b := (abs_nonneg _).trans hsmall.le
        rw [abs_mul, abs_of_nonneg hb]
        exact le_mul_of_one_le_right hb h1
      rw [eq_neg_of_add_eq_zero_left h, abs_neg] at h2
      exact hsmall.not_ge h2
    · exact ⟨L, fun y hy hn => by
        rcases Finset.mem_insert.mp hy with h|h
        · subst y; exact fun he => hx ⟨hn, he⟩
        · exact hL y h hn⟩

lemma encode_finite {n : ℕ} (D : Finset (Fin n → ℤ)) :
    ∃ L : (Fin n → ℤ) →+ ℤ, Set.InjOn L ↑D := by
  obtain ⟨L, hL⟩ := separate ((D ×ˢ D).image fun p => p.1 - p.2)
  refine ⟨L, ?_⟩
  intro v hv w hw he
  by_contra h
  apply hL (v - w) (Finset.mem_image.mpr ⟨(v, w), Finset.mem_product.mpr ⟨hv, hw⟩, rfl⟩)
    (sub_ne_zero.mpr h)
  rw [map_sub, he, sub_self]

/-- Use a single additive encoding injective on both the point and difference sets.
It preserves distinct starts as well as distinct differences. -/
lemma vector_steps {n m C l q T : ℕ} {p : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hT : 0 < T)
    (hak : ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ q ≤ C * (A.card : ℝ≥0∞) ^ p)
    (A D : Finset (Fin n → ℤ)) (hA : A.card ≤ T ^ l)
    (hD : ∀ v ∈ D, ∃ P : Finset (Fin n → ℤ), T ≤ P.card ∧
      ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) :
    (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ q ≤ C * (A.card : ℝ≥0∞) ^ p := by
  obtain ⟨L, hl⟩ := encode_finite (A ∪ D)
  have hd : Set.InjOn L ↑D := hl.mono (by simp)
  rw [← Finset.card_image_of_injOn hd]
  refine (hak T hT (A.image L) (D.image L) (Finset.card_image_le.trans hA) ?_).trans ?_
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨P, hP, ha⟩ := hD v hv
    have hi : Set.InjOn L ↑P := hl.mono (by
      intro a hat
      exact Finset.mem_union.mpr (Or.inl (by simpa using ha a hat 0 hm)))
    refine ⟨P.image L, by rw [Finset.card_image_of_injOn hi]; exact hP, ?_⟩
    intro a hat i hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hat
    exact Finset.mem_image.mpr ⟨b + i • v, ha b hb i hi, by rw [map_add, map_nsmul]⟩
  · exact mul_le_mul_right (ENNReal.rpow_le_rpow (Nat.cast_le.mpr Finset.card_image_le) hp) _

/-- Round the start and the step separately so that the new points form an
exact integer progression. The discrepancy at each index is bounded in terms of m. -/
lemma rounding_error (a v c : ℝ) {r : ℝ} (hr : 0 < r) {i m : ℕ} (hi : i < m)
    (hc : |(a + (i : ℝ) * v) - c| ≤ r) :
    -(m : ℤ) - 2 ≤ ⌊a / r⌋ + i • ⌊v / r⌋ - ⌊c / r⌋ ∧
    ⌊a / r⌋ + i • ⌊v / r⌋ - ⌊c / r⌋ ≤ (m : ℤ) + 2 := by
  have h : |(a / r + (i : ℝ) * (v / r)) - c / r| ≤ 1 := by
    rw [show a / r + (i : ℝ) * (v / r) - c / r = (a + (i : ℝ) * v - c) / r by ring,
      abs_div, abs_of_pos hr]
    exact (div_le_one hr).mpr hc
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have him : (i : ℝ) < m := by exact_mod_cast hi
  have hv := mul_le_mul_of_nonneg_left (Int.floor_le (v / r)) (Nat.cast_nonneg (α := ℝ) i)
  have hv' := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (v / r)).le
    (Nat.cast_nonneg (α := ℝ) i)
  rw [nsmul_eq_mul]
  constructor
  · apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    linarith [Int.lt_floor_add_one (a / r), Int.floor_le (c / r)]
  · apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (a / r), Int.lt_floor_add_one (c / r)]

/-- One representative per nonempty covering set and a fixed box of offsets
suffice to contain the rounded progressions. -/
lemma round_family {n m : ℕ} {r : ℝ} (hr : 0 < r)
    (F : Finset (Set (Space n))) (hF : ∀ U ∈ F, ediam U ≤ ENNReal.ofReal r) :
    let B := Finset.Icc (fun _ : Fin n => -(m : ℤ) - 2) (fun _ : Fin n => (m : ℤ) + 2)
    let Q := fun x : Space n => fun j : Fin n => ⌊x j / r⌋
    ∃ A : Finset (Fin n → ℤ), A.card ≤ F.card * B.card ∧
      ∀ a v : Space n, (∀ i : ℕ, i < m → a + (i : ℝ) • v ∈ (⋃₀ (↑F : Set (Set (Space n))))) →
        ∀ j : ℕ, j < m → Q a + j • Q v ∈ A := by
  classical
  intro B Q
  choose! z hz using fun U : Set (Space n) => fun h : U.Nonempty => h
  let A := (F ×ˢ B).image fun p => Q (z p.1) + p.2
  refine ⟨A, Finset.card_image_le.trans (Finset.card_product _ _).le, ?_⟩
  intro a v ha j hj
  obtain ⟨U, hU, h⟩ := Set.mem_sUnion.mp (ha j hj)
  have hd := (Metric.edist_le_ediam_of_mem h (hz U ⟨_, h⟩)).trans (hF U hU)
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hd
  let e := Q a + j • Q v - Q (z U)
  have he : e ∈ B := by
    have he' (l : Fin n) : -(m : ℤ) - 2 ≤ e l ∧ e l ≤ (m : ℤ) + 2 := by
      have hd' := (PiLp.dist_apply_le _ _ l).trans hd
      rw [Real.dist_eq] at hd'
      exact rounding_error (a l) (v l) ((z U) l) hr hj hd'
    exact Finset.mem_Icc.mpr ⟨fun l => (he' l).1, fun l => (he' l).2⟩
  exact Finset.mem_image.mpr ⟨(U, e), Finset.mem_product.mpr ⟨hU, he⟩,
    show Q (z U) + e = _ by dsimp only [e]; abel⟩

/-- A grid cell fits inside a translate of a ball of radius r times sqrt n. -/
lemma cell_volume {n : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin n → ℤ) :
    volume {x : Space n | (fun j : Fin n => ⌊x j / r⌋) = w} ≤
      (ENNReal.ofReal r) ^ n * volume (Metric.closedBall (0 : Space n) (Real.sqrt n)) := by
  let z : Space n := WithLp.toLp 2 (fun j : Fin n => (w j : ℝ))
  let U := Metric.closedBall (0 : Space n) (Real.sqrt n)
  have hsub : {x : Space n | (fun j : Fin n => ⌊x j / r⌋) = w} ⊆
      r • ((fun x => x + -z) ⁻¹' U) := by
    intro x hx
    refine Set.mem_smul_set.mpr ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    change r⁻¹ • x + -z ∈ Metric.closedBall (0 : Space n) (Real.sqrt n)
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have hu (j : Fin n) : ‖(r⁻¹ • x + -z) j‖ ^ 2 ≤ (1 : ℝ) := by
      have he : ⌊x j / r⌋ = w j := congrFun hx j
      change ‖r⁻¹ * x j + -(w j : ℝ)‖ ^ 2 ≤ (1 : ℝ)
      rw [← he, ← div_eq_inv_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [Int.floor_le (x j / r), Int.lt_floor_add_one (x j / r)]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_smul_of_nonneg _ hr.le, measure_preimage_add_right, ENNReal.ofReal_pow hr.le]
  simp [Space, U]

lemma volume_from_grid {n : ℕ} {r : ℝ} (hr : 0 < r) (D : Finset (Fin n → ℤ))
    (S : Set (Space n)) (h : ∀ x ∈ S, (fun j : Fin n => ⌊x j / r⌋) ∈ D) :
    volume S ≤ (D.card : ℝ≥0∞) * ((ENNReal.ofReal r) ^ n *
      volume (Metric.closedBall (0 : Space n) (Real.sqrt n))) := by
  let U := fun w : Fin n → ℤ => {x : Space n | (fun j : Fin n => ⌊x j / r⌋) = w}
  have hsub : S ⊆ ⋃ w ∈ D, U w :=
    fun x hx => Set.mem_iUnion₂.mpr ⟨_, h x hx, rfl⟩
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le D U)).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (s := D) (fun w _ => cell_volume hr w)

/-- If a step works on a set of times longer than T times the time-cell
bound, at least T different rounded starts work for its rounded step.
The integer estimate now bounds the volume of all such steps. -/
lemma step_cost {n m C l q : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 ≤ p)
    (hak : ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ q ≤ C * (A.card : ℝ≥0∞) ^ p) :
    ∃ J : ℕ, ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ (r : ℝ≥0∞), 0 < r → r ≠ ∞ →
      ∀ (R T : ℕ), 0 < T → ∀ F : Finset (Set (Space n)), (∀ U ∈ F, ediam U ≤ r) →
      F.card * J ≤ T ^ l →
      volume {v : Space n | ∃ x y : Space n, (∃ j, 1 ≤ (R : ℝ) * |x j|) ∧
        (T : ℝ≥0∞) * (R * r) < volume {z : ℝ | ∀ i : ℕ, i < m →
          y + z • x + (i : ℝ) • v ∈ (⋃₀ (↑F : Set (Set (Space n))))}} *
        (T : ℝ≥0∞) ^ q ≤ L * ((F.card : ℝ≥0∞) ^ p * r ^ n) := by
  classical
  let B := Finset.Icc (fun _ : Fin n => -(m : ℤ) - 2) (fun _ : Fin n => (m : ℤ) + 2)
  let V := volume (Metric.closedBall (0 : Space n) (Real.sqrt n))
  have hv : V ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨B.card, C * (B.card : ℝ≥0∞) ^ p * V, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.rpow_ne_top_of_nonneg hp (by finiteness))) hv
  intro r hr hr' R T hT F hF hf
  have hrt := ENNReal.toReal_pos hr.ne' hr'
  have hr0 := ENNReal.ofReal_toReal hr'
  let Q := fun x : Space n => fun j : Fin n => ⌊x j / r.toReal⌋
  let S := {v : Space n | ∃ x y : Space n, (∃ j, 1 ≤ (R : ℝ) * |x j|) ∧
        (T : ℝ≥0∞) * (R * r) < volume {z : ℝ | ∀ i : ℕ, i < m →
          y + z • x + (i : ℝ) • v ∈ (⋃₀ (↑F : Set (Set (Space n))))}}
  obtain ⟨A, ha, hround⟩ := round_family (m := m) hrt F (by rwa [hr0])
  let W := fun v : Fin n → ℤ => A.filter fun a => ∀ i : ℕ, i < m → a + i • v ∈ A
  let D := ((A ×ˢ A).image fun z => z.2 - z.1).filter fun v => T ≤ (W v).card
  have hd : (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ q ≤ C * (A.card : ℝ≥0∞) ^ p := by
    refine vector_steps hp (by omega) hT hak A D (ha.trans hf) ?_
    intro v hv
    exact ⟨W v, (Finset.mem_filter.mp hv).2, fun a hat => (Finset.mem_filter.mp hat).2⟩
  have hd' : (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ q ≤ C * ((F.card : ℝ≥0∞) * B.card) ^ p := by
    refine hd.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ hp) _)
    exact_mod_cast ha
  have hstep : ∀ v ∈ S, Q v ∈ D := by
    rintro v ⟨x, y, hx, hv⟩
    let P := {z : ℝ | ∀ i : ℕ, i < m → y + z • x + (i : ℝ) • v ∈ (⋃₀ (↑F : Set (Set (Space n))))}
    let I := fun a => {z : ℝ | Q (y + z • x) = a}
    have hsub : P ⊆ ⋃ a ∈ W (Q v), I a := by
      intro z hz
      have h := hround (y + z • x) v hz
      have h0 : Q (y + z • x) ∈ A := by simpa [Q] using h 0 (by omega)
      exact mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨h0, h⟩, rfl⟩
    have hle : volume P ≤ ((W (Q v)).card : ℝ≥0∞) * (R * r) := by
      refine ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans ?_
      simpa only [Finset.sum_const, nsmul_eq_mul, hr0, I, Q] using
        Finset.sum_le_sum (s := W (Q v)) (fun a _ => time_cell hrt hx y a)
    have hw : T ≤ (W (Q v)).card := by
      by_contra! h
      exact hv.not_ge (hle.trans (mul_le_mul_left (Nat.cast_le.mpr h.le) _))
    obtain ⟨a, hat⟩ := Finset.card_pos.mp (hT.trans_le hw)
    obtain ⟨ha, hap⟩ := Finset.mem_filter.mp hat
    have h1 : a + Q v ∈ A := by simpa only [one_smul] using hap 1 (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(a, a + Q v), Finset.mem_product.mpr ⟨ha, h1⟩, add_sub_cancel_left _ _⟩, hw⟩
  have he := volume_from_grid hrt D S hstep
  rw [hr0] at he
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp] at hd'
  refine (mul_le_mul_left he ((T : ℝ≥0∞) ^ q)).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_left hd' _).trans_eq ?_
  unfold V
  ac_rfl

/-- Repeat M = 2^(2^j) for B bands, with b increasing from B to 2B-1.
When M squares and b resets to B, the identity for adjacent scales persists. -/
lemma scale_algebra (B : ℕ) (hB : 0 < B) :
    let M : ℕ → ℕ := fun k => 2 ^ (2 ^ (B + k / B))
    let b := fun k : ℕ => B + k % B
    (∀ k, 2 ^ k ≤ M k) ∧
    (∀ k : ℕ, ((M (k + 1) : ℝ≥0∞) ^ b (k + 1)) = (M k : ℝ≥0∞) ^ (b k + 1)) := by
  intro M b
  constructor
  · intro k
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hk := Nat.mod_lt k hB
    have he := Nat.mod_add_div k B
    rw [pow_add]
    have h1 : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
    have h2 : k / B + 1 ≤ 2 ^ (k / B) := Nat.lt_two_pow_self
    exact le_trans (by rw [Nat.mul_add, Nat.mul_one]; omega) (Nat.mul_le_mul h1 h2)
  · intro k
    have h0 := Nat.mod_add_div k B
    have h1 := Nat.mod_add_div (k + 1) B
    have he : ((k + 1) / B) = k / B ∨ ((k + 1) / B) = k / B + 1 := by
      rw [Nat.succ_div]
      split <;> simp
    rcases he with he|he
    · rw [he] at h1
      have hM : M (k + 1) = M k := by unfold M; rw [he]
      have hb : b (k + 1) = b k + 1 := by unfold b; omega
      rw [hM, hb]
    · rw [he, Nat.mul_add, Nat.mul_one] at h1
      have hm := Nat.mod_lt k hB
      have hb : 2 * b (k + 1) = b k + 1 := by unfold b; omega
      have hM : M (k + 1) = (M k) ^ 2 := by
        unfold M
        rw [he, ← Nat.add_assoc, pow_succ, pow_mul]
      rw [hM, Nat.cast_pow, ← pow_mul, hb]

/-- Fixed finite repetition preserves summability. -/
lemma summable_repeated (B : ℕ) (hB : 0 < B) {w : ℕ → ℝ≥0∞} (h : (∑' k, w k) ≠ ∞) :
    (∑' k : ℕ, w (B + k / B)) ≠ ∞ := by
  let f := fun k : ℕ => (B + k / B, (⟨k % B, Nat.mod_lt k hB⟩ : Fin B))
  have hi : Function.Injective f := by
    intro x y hxy
    have h1 : B + x / B = B + y / B := congrArg Prod.fst hxy
    have h2 : x % B = y % B := congrArg (fun z => z.2.val) hxy
    have h3 := Nat.mod_add_div x B
    rw [Nat.add_left_cancel h1, h2, Nat.mod_add_div] at h3
    exact h3.symm
  have hle := ENNReal.tsum_comp_le_tsum_of_injective hi (fun p : ℕ × Fin B => w p.1)
  apply ne_top_of_le_ne_top _ hle
  rw [ENNReal.tsum_prod (f := fun a (_ : Fin B) => w a)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by finiteness) h

/-- A strict dimension gap absorbs the cost of dilations, the loss at
the lower endpoint of a band, and one extra power for a summable tail. -/
lemma choose_band {d p : ℝ} {n q : ℕ} (hd : d * p < n + (q : ℝ)) :
    ∃ B : ℕ, 3 * n + 3 ≤ B ∧ ∀ b : ℕ, B ≤ b →
      (n : ℝ) + 2 + (b + 1 : ℝ) * d * p ≤ b * (n : ℝ) + ((b - 2 : ℕ) : ℝ) * q := by
  obtain ⟨B, hB⟩ := exists_nat_gt (((n : ℝ) + 2 + 2 * q + d * p) / (n + q - d * p))
  refine ⟨B + (3 * n + 3), by omega, ?_⟩
  intro b hb
  have hb' : (B : ℝ) ≤ b := by exact_mod_cast (show B ≤ b by omega)
  have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < n + q - d * p)).mp (hB.trans_le hb')
  rw [Nat.cast_sub (by omega : 2 ≤ b)]
  push_cast
  linarith

lemma cover_budget {N b : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d)
    {A : ℝ≥0∞} (hA : A * (((N : ℝ≥0∞) ^ (b + 1))⁻¹) ^ d ≤ 1) :
    A ≤ ((N : ℝ≥0∞) ^ (b + 1)) ^ d := by
  let x : ℝ≥0∞ := N
  have hx : x ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hxt : x ≠ ∞ := ENNReal.natCast_ne_top _
  let y := (x ^ (b + 1)) ^ d
  have hy : 0 < y := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (pow_ne_zero _ hx)) hd
  have hyt : y ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hd (ENNReal.pow_ne_top hxt)
  rw [ENNReal.inv_rpow] at hA
  calc
    _ = A * y⁻¹ * y := by rw [mul_assoc, ENNReal.inv_mul_cancel hy.ne' hyt, mul_one]
    _ ≤ 1 * y := mul_le_mul_left hA _
    _ = y := one_mul _

/-- Take T = N^(b-2). The grid enlargement factor J is at most N in the tail.
For large b the budget for points is at most T^l. -/
lemma enough_starts {N n b l J A : ℕ} (hN : 0 < N) (hb : 3 * n + 3 ≤ b)
    (hl : n + 1 ≤ l) (hJ : J ≤ N) {d : ℝ} (hd : d ≤ n)
    (ha : (A : ℝ≥0∞) ≤ ((N : ℝ≥0∞) ^ (b + 1)) ^ d) :
    A * J ≤ (N ^ (b - 2)) ^ l := by
  have h1 : 1 ≤ (N : ℝ≥0∞) ^ (b + 1) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N from hN))
  have he := ha.trans (ENNReal.rpow_le_rpow_of_exponent_le h1 hd)
  rw [ENNReal.rpow_natCast] at he
  have h : A ≤ (N ^ (b + 1)) ^ n := by exact_mod_cast he
  refine (Nat.mul_le_mul h hJ).trans ?_
  rw [← pow_mul, ← pow_succ, ← pow_mul]
  apply Nat.pow_le_pow_right hN
  refine le_trans ?_ (Nat.mul_le_mul_left (b - 2) hl)
  have hu : (b - 2) * n + 2 * n = b * n := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  rw [Nat.add_mul, Nat.mul_add]
  omega

/-- Deleting starts for all N gaps costs at most R/N at this scale. -/
lemma threshold_cost {N b R : ℕ} (hN : 0 < N) (hb : 2 ≤ b) :
    (N : ℝ≥0∞) * (((N ^ (b - 2) : ℕ) : ℝ≥0∞) * (R * ((N : ℝ≥0∞) ^ b)⁻¹)) =
      R * (N : ℝ≥0∞)⁻¹ := by
  have hn : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ht : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [Nat.cast_pow, ← mul_assoc, ← pow_succ']
  rw [show (N : ℝ≥0∞) ^ b = (N : ℝ≥0∞) ^ (b - 2 + 1) * N by
    rw [← pow_succ, show b - 2 + 1 + 1 = b by omega]]
  rw [ENNReal.mul_inv (Or.inr ht) (Or.inr hn), mul_left_comm, ← mul_assoc _ _ (N : ℝ≥0∞)⁻¹,
    ENNReal.mul_inv_cancel (pow_ne_zero _ hn) (ENNReal.pow_ne_top ht), one_mul]

/-- Convert the exponent inequality to a bound on the total volume
at a single band. The factor T^q accounts for multiplicity of starts. -/
lemma step_balance {N n b q : ℕ} (hN : 0 < N) {d p : ℝ} (hp : 0 ≤ p)
    (hroom : (n : ℝ) + 2 + (b + 1 : ℝ) * d * p ≤ b * (n : ℝ) + ((b - 2 : ℕ) : ℝ) * q)
    {A L Z : ℝ≥0∞} (ha : A ≤ ((N : ℝ≥0∞) ^ (b + 1)) ^ d)
    (hZ : Z * ((N ^ (b - 2) : ℕ) : ℝ≥0∞) ^ q ≤ L * (A ^ p * ((N : ℝ≥0∞) ^ b)⁻¹ ^ n)) :
    (N : ℝ≥0∞) ^ (n + 1) * Z ≤ L * (N : ℝ≥0∞)⁻¹ := by
  let x : ℝ≥0∞ := N
  have h1 : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ N from hN)
  have hx : x ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have hxt : x ≠ ∞ := ENNReal.natCast_ne_top _
  have hz : x ^ (n + 2) * A ^ p ≤ (x ^ b) ^ n * (x ^ (b - 2)) ^ q := by
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow ha hp) _).trans ?_
    change x ^ (n + 2) * ((x ^ (b + 1)) ^ d) ^ p ≤ _
    rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast x (n + 2),
      ← ENNReal.rpow_add _ _ hx hxt, ← pow_mul, ← pow_mul, ← pow_add,
      ← ENNReal.rpow_natCast x (b * n + (b - 2) * q)]
    exact ENNReal.rpow_le_rpow_of_exponent_le h1 (by push_cast; exact hroom)
  have hpow : (x ^ b) ^ n ≠ ∞ := ENNReal.pow_ne_top (ENNReal.pow_ne_top hxt)
  have hpow0 : (x ^ b) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx)
  let Y := (x ^ (b - 2)) ^ q
  have he : x ^ (n + 1) * (A ^ p * (x ^ b)⁻¹ ^ n) ≤ x⁻¹ * Y := by
    apply (ENNReal.mul_le_mul_iff_right hx hxt).mp
    rw [← mul_assoc x x⁻¹, ENNReal.mul_inv_cancel hx hxt, one_mul, ← mul_assoc, ← pow_succ',
      ← ENNReal.inv_pow, ← mul_assoc]
    refine (mul_le_mul_left hz _).trans_eq ?_
    rw [mul_right_comm, ENNReal.mul_inv_cancel hpow0 hpow, one_mul]
  have hY : Y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx)
  have hY' : Y ≠ ∞ := ENNReal.pow_ne_top (ENNReal.pow_ne_top hxt)
  apply (ENNReal.mul_le_mul_iff_left hY hY').mp
  rw [Nat.cast_pow] at hZ
  rw [mul_assoc, mul_assoc]
  refine (mul_le_mul_right hZ _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right he _

lemma scale_limits {M b : ℕ → ℕ} (hM : ∀ k, 2 ^ k ≤ M k) (hb : ∀ k, 0 < b k)
    {L : ℝ≥0∞} (hL : L ≠ ∞) :
    let δ := fun k => ((M k : ℝ≥0∞) ^ b k)⁻¹
    (∀ k, 0 < δ k) ∧ (∀ k, δ k ≠ ∞) ∧ Tendsto δ atTop (nhds 0) ∧
      (∑' k, L * (M k : ℝ≥0∞)⁻¹) ≠ ∞ := by
  intro δ
  have h0 (k : ℕ) : (M k : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((show 0 < 2 ^ k by positivity).trans_le (hM k)).ne'
  have hle (k : ℕ) : (M k : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    rw [← ENNReal.inv_pow, ENNReal.inv_le_inv]
    exact_mod_cast hM k
  have hcomp (k : ℕ) : δ k ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    refine le_trans ?_ (hle k)
    unfold δ
    rw [ENNReal.inv_le_inv]
    exact_mod_cast (Nat.le_self_pow (hb k).ne' (M k))
  refine ⟨fun k => ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by finiteness)),
    fun k => ENNReal.inv_ne_top.mpr (pow_ne_zero _ (h0 k)), ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
      (fun _ => bot_le) hcomp
  · rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hL (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle))
    rw [ENNReal.tsum_geometric_two]
    norm_num

/-- General transfer from a finite density bound and an integer estimate
of the form |D| T^q ≤ C |A|^p. The resulting lower bound reaches d whenever
d p < n + q, d ≤ n and the estimate is available for l ≥ n + 1. -/
theorem arithmetic_lower {n m C q l : ℕ} [NeZero n] {S K : Set (Space n)} (hS : volume S ≠ 0)
    (hs : ∀ x ∈ S, ∃ y, ∀ t ∈ Icc (0 : ℝ) 1, y + t • x ∈ K)
    {d : ℝ≥0} {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) * p < n + (q : ℝ))
    (hd' : (d : ℝ) ≤ n) (hl : n + 1 ≤ l) (hm : 2 ≤ m)
    {w : ℕ → ℝ≥0∞} (hw : (∑' k, w k) ≠ ∞)
    (hgrid : ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.range (2 ^ (2 ^ k)) →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 (2 ^ (2 ^ k)) → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        (A.card : ℝ≥0∞) ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ≥0∞) * w k)
    (hak : ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ q ≤ C * (A.card : ℝ≥0∞) ^ p) :
    (d : ℝ≥0∞) ≤ dimH K := by
  obtain ⟨R, hR⟩ := sector_coord hS
  obtain ⟨B, hB', hb⟩ := choose_band hd
  have hB : 0 < B := by omega
  let M := fun k : ℕ => (2 ^ (2 ^ (B + k / B)) : ℕ)
  let b := fun k : ℕ => B + k % B
  let T := fun k => (M k) ^ (b k - 2)
  let δ := fun k => ((M k : ℝ≥0∞) ^ b k)⁻¹
  let η := fun k => (T k : ℝ≥0∞) * (R * δ k)
  obtain ⟨hM, hnext⟩ := scale_algebra B hB
  have hM' (k : ℕ) : 0 < M k := (show 0 < 2 ^ k by positivity).trans_le (hM k)
  have hb' (k : ℕ) : 3 * n + 3 ≤ b k := hB'.trans (Nat.le_add_right _ _)
  obtain ⟨J, L, hL, hcost⟩ := step_cost (n := n) hm hp hak
  obtain ⟨hpos, hfin, hlim, hsum⟩ := scale_limits (M := M) (b := b) hM
    (fun k => by unfold b; omega) hL
  have hη (k : ℕ) : (M k : ℝ≥0∞) * η k = R * (M k : ℝ≥0∞)⁻¹ :=
    threshold_cost (hM' k) (le_trans (by omega) (hb' k))
  have hw2 : (∑' k, (w (B + k / B) * 2 + M k * η k)) ≠ ∞ := by
    simp_rw [hη]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (summable_repeated _ hB hw) (by norm_num),
      (scale_limits (M := M) (b := b) hM (fun k => by unfold b; omega)
        (ENNReal.natCast_ne_top R)).2.2.2⟩
  have hwsmall := (ENNReal.tendsto_sum_nat_add _ hw2).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one))
  have hesmall := (ENNReal.tendsto_sum_nat_add _ hsum).eventually
    (gt_mem_nhds (pos_iff_ne_zero.mpr hR))
  obtain ⟨s, ⟨hsw, hse⟩, hJ⟩ := ((hwsmall.and hesmall).and (eventually_ge_atTop J)).exists
  refine cover_contradiction (m := m) (R := R) (M := fun k => M (k + s)) (δ := fun k => δ (k + s))
    (w := fun k => w (B + (k + s) / B)) (e := fun k => L * (M (k + s) : ℝ≥0∞)⁻¹)
    (η := fun k => η (k + s)) (S := {x ∈ S | ∃ j, 1 ≤ (R : ℝ) * |x j|}) (by omega)
    (fun _ hx => hx.2) (fun x hx => hs x hx.1) (fun k => hM' (k + s)) hsw
    (fun k => hgrid (B + (k + s) / B)) (fun k => hpos (k + s))
    (hlim.comp (tendsto_add_atTop_nat s)) hse ?_
  intro k F hF hcard
  change (F.card : ℝ≥0∞) * δ (k + 1 + s) ^ (d : ℝ) ≤ 1 at hcard
  unfold δ at hcard
  rw [show k + 1 + s = k + s + 1 by omega, hnext] at hcard
  have hroom := hb (b (k + s)) (Nat.le_add_right _ _)
  have ha := cover_budget (hM' (k + s)) d.coe_nonneg hcard
  have hj : J ≤ M (k + s) := le_trans (by omega : J ≤ k + s)
    (Nat.lt_two_pow_self.le.trans (hM (k + s)))
  have hf := enough_starts (hM' (k + s)) (hb' (k + s)) hl hj hd' ha
  exact step_balance (hM' (k + s)) hp hroom ha (hcost _ (hpos (k + s)) (hfin (k + s)) R (T (k + s))
    (pow_pos (hM' (k + s)) _) F hF hf)

/-- The first input supplies a summable sequence of density bounds. -/
lemma integer_grid {m C : ℕ} (h : ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.range (2 ^ (2 ^ k)) →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 (2 ^ (2 ^ k)) → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        A.card * (k + 1) ^ 2 ≤ (2 ^ (2 ^ k)) * C) :
    ∃ w : ℕ → ℝ≥0∞, (∑' k, w k) ≠ ∞ ∧
      ∀ k : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.range (2 ^ (2 ^ k)) →
      (∀ a d : ℕ, d ∈ Finset.Icc 1 (2 ^ (2 ^ k)) → ¬ ∀ i : ℕ, i < m → a + i * d ∈ A) →
        (A.card : ℝ≥0∞) ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ≥0∞) * w k := by
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have hsum : Summable (fun k : ℕ => (C : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    simpa [div_eq_mul_inv] using hs.mul_left (C : ℝ)
  refine ⟨_, hsum.tsum_ofReal_ne_top, ?_⟩
  intro k A ha hfree
  have hu : (A.card : ℝ) ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ) * ((C : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast h k A ha hfree
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ)),
    ENNReal.ofReal_natCast] using (ENNReal.ofReal_le_ofReal hu)

lemma integer_differences {m l C : ℕ} (hl : 0 < l)
    (h : ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      D.card ^ l ≤ C ^ l * A.card ^ (l + 1)) :
    let p := ((l : ℝ) + 1) / l
    ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ (0 : ℕ) ≤ C * (A.card : ℝ≥0∞) ^ p := by
  intro p T hT A D ha hD
  rw [pow_zero, mul_one]
  apply (ENNReal.rpow_le_rpow_iff (show 0 < (l : ℝ) by positivity)).mp
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, mul_pow, ← ENNReal.rpow_mul_natCast]
  have hp : p * (l : ℝ) = ((l + 1 : ℕ) : ℝ) := by
    unfold p; rw [div_mul_cancel₀ _ (by positivity)]; norm_cast
  rw [hp, ENNReal.rpow_natCast]
  exact_mod_cast h T hT A D ha hD

lemma choose_power {n : ℕ} {d : ℝ} (hd : d < n) :
    ∃ L : ℕ, n + 1 ≤ L ∧ ∀ l : ℕ, L ≤ l → d * (((l : ℝ) + 1) / l) < n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (d / ((n : ℝ) - d))
  refine ⟨k + n + 1, by omega, ?_⟩
  intro l hl
  have hkl : (k : ℝ) ≤ l := by exact_mod_cast (show k ≤ l by omega)
  have hh := (div_lt_iff₀ (by linarith : 0 < (n : ℝ) - d)).mp (hk.trans_le hkl)
  have hl' : 0 < l := by omega
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

lemma pair_grid (k : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range (2 ^ (2 ^ k)))
    (hf : ∀ a d : ℕ, d ∈ Finset.Icc 1 (2 ^ (2 ^ k)) → ¬ ∀ i : ℕ, i < 2 → a + i * d ∈ A) :
    A.card * (k + 1) ^ 2 ≤ (2 ^ (2 ^ k)) * 1 := by
  have hlt (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (h : a < b) : False := by
    have hh := Finset.mem_range.mp (hA hb)
    apply hf a (b - a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    intro i hi
    interval_cases i
    · simpa
    · simpa [Nat.add_sub_of_le h.le]
  have hc : A.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    exact le_antisymm (le_of_not_gt (hlt _ _ hb ha)) (le_of_not_gt (hlt _ _ ha hb)))
  have h2 : k * 2 ≤ 2 ^ k := by
    cases k with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self)
  rw [mul_one]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [one_mul]
  exact (Nat.pow_le_pow_left (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self) 2).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h2)

/-- For pairs, the start and the endpoint recover both the start and difference. -/
lemma pair_count {T : ℕ} (A D : Finset ℤ)
    (h : ∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧
      ∀ a ∈ P, ∀ i : ℕ, i < 2 → a + i • v ∈ A) :
    D.card * T ≤ A.card ^ 2 := by
  classical
  choose! P hp hmem using h
  let f := fun z : Σ _v : ℤ, ℤ => (z.2, z.2 + z.1)
  have hf : Function.Injective f := by
    rintro ⟨v, a⟩ ⟨w, b⟩ he
    change (a, a + v) = (b, b + w) at he
    obtain ⟨rfl, hw⟩ := Prod.mk.inj he
    rw [add_left_cancel hw]
  calc
    _ = ∑ _v ∈ D, T := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ D, (P v).card := Finset.sum_le_sum hp
    _ = (D.sigma P).card := (Finset.card_sigma D P).symm
    _ ≤ (A ×ˢ A).card := by
      refine Finset.card_le_card_of_injOn f ?_ hf.injOn
      rintro ⟨v, a⟩ hz
      obtain ⟨hv, ha⟩ := Finset.mem_sigma.mp hz
      exact Finset.mem_product.mpr ⟨by simpa [f] using hmem v hv a ha 0 (by decide),
        by simpa [f] using hmem v hv a ha 1 (by decide)⟩
    _ = A.card ^ 2 := by rw [Finset.card_product, sq]

lemma pair_estimate {l : ℕ} :
    ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < 2 → a + i • v ∈ A) →
      (D.card : ℝ≥0∞) * (T : ℝ≥0∞) ^ (1 : ℕ) ≤ ((1 : ℕ) : ℝ≥0∞) * (A.card : ℝ≥0∞) ^ (2 : ℝ) := by
  intro T _ A D _ hD
  rw [pow_one, Nat.cast_one, one_mul, ENNReal.rpow_two]
  exact_mod_cast pair_count A D hD

/-- Unconditional consequence of the same argument with m = p = 2 and q = 1.
In particular it applies to the cone over any positive-measure set of directions. -/
theorem half_dimension {n : ℕ} [NeZero n] {S K : Set (Space n)} (hS : volume S ≠ 0)
    (hs : ∀ x ∈ S, ∃ y, ∀ t ∈ Icc (0 : ℝ) 1, y + t • x ∈ K) :
    ((n : ℝ≥0∞) + 1) / 2 ≤ dimH K := by
  by_contra! h
  obtain ⟨d, hd, he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hd2 : (d : ℝ≥0∞) * 2 < (n : ℝ≥0∞) + 1 :=
    (ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)).mp he
  have he' : (d : ℝ) * 2 < (n : ℝ) + 1 := by exact_mod_cast hd2
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨w, hw, hden⟩ := integer_grid (m := 2) (C := 1) pair_grid
  exact hd.not_ge (arithmetic_lower (p := 2) (q := 1) (l := n + 1) (C := 1)
    hS hs (by norm_num) (by simpa using he') (by linarith) le_rfl le_rfl hw hden pair_estimate)

lemma full_of_volume {n : ℕ} {s : Set (Space n)} (h : volume s ≠ 0) :
    (n : ℝ≥0∞) ≤ dimH s := by
  let d : ℝ≥0 := (Module.finrank ℝ (Space n) : ℝ≥0)
  have hac : (volume : Measure (Space n)) ≪ μH[(d : ℝ)] := by
    dsimp only [d]
    rw [NNReal.coe_natCast]
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hle : (d : ℝ≥0∞) ≤ dimH s := by
    by_contra! hlt
    exact h (measure_zero_of_dimH_lt hac hlt)
  simpa [d, Space] using hle

/-- The spectrum of the negative derivative is finite. A shift in the unit
interval outside this set gives an invertible derivative. -/
lemma good_slope {n : ℕ} (A : Space n →L[ℝ] Space n) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, (A + s • ContinuousLinearMap.id ℝ (Space n)).det ≠ 0 := by
  let B : Module.End ℝ (Space n) := -A.toLinearMap
  have hf := Module.End.finite_spectrum B
  obtain ⟨s, hs, h⟩ := (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite hf
  refine ⟨s, hs, ?_⟩
  have hu := spectrum.notMem_iff.mp h
  unfold B at hu
  rw [sub_neg_eq_add, add_comm] at hu
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- The determinant lower estimate is stable under sufficiently small
Lipschitz errors on an arbitrary set of positive volume. -/
lemma stable_slope {n : ℕ} (A : Space n →L[ℝ] Space n) :
    ∃ δ : ℝ≥0, δ ≠ 0 ∧ ∀ (S : Set (Space n)) (f : Space n → Space n),
      ApproximatesLinearOn f A S δ → volume S ≠ 0 →
        ∃ s ∈ Set.Ioo (0 : ℝ) 1, volume ((fun x => f x + s • x) '' S) ≠ 0 := by
  obtain ⟨s, hs, hn⟩ := good_slope A
  let B := A + s • ContinuousLinearMap.id ℝ (Space n)
  have hpos : 0 < ENNReal.ofReal |B.det| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)
  obtain ⟨m, hm, hlt⟩ := exists_between hpos
  have hc := ENNReal.coe_toNNReal (hlt.trans_le le_top).ne
  have hsmall : (m.toNNReal : ℝ≥0∞) < ENNReal.ofReal |B.det| := hc.trans_lt hlt
  obtain ⟨δ, he, hδ⟩ := ((mul_le_addHaar_image_of_lt_det volume B hsmall).and
    (show ∀ᶠ r : ℝ≥0 in nhdsWithin 0 (Set.Ioi 0), 0 < r from self_mem_nhdsWithin)).exists
  refine ⟨δ, (show 0 < δ from hδ).ne', ?_⟩
  intro S f happ hv
  refine ⟨s, hs, ?_⟩
  have hap : ApproximatesLinearOn (fun x => f x + s • x) B S δ := by
    intro x hx y hy
    change ‖f x + s • x - (f y + s • y) - (A (x - y) + s • (x - y))‖ ≤ _
    rw [smul_sub, show f x + s • x - (f y + s • y) - (A (x - y) + (s • x - s • y)) =
      f x - f y - A (x - y) by abel]
    exact happ x hx y hy
  have hbound := he S _ hap
  rw [hc] at hbound
  exact (lt_of_lt_of_le (ENNReal.mul_pos hm.ne' hv) hbound).ne'

lemma positive_piece {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ S ≠ 0) (u : ℕ → Set α) (hu : S ⊆ ⋃ k, u k) :
    ∃ k, μ (S ∩ u k) ≠ 0 := by
  by_contra! h
  apply hS
  apply measure_mono_null _ (measure_iUnion_null h)
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hu hx)
  exact mem_iUnion.mpr ⟨k, hx, hk⟩

/-- Use a countable partition into pieces with controlled linear error,
choosing the tolerance separately for each approximating linear map. -/
lemma shifted_image_of_derivatives {n : ℕ} {S : Set (Space n)} (hS : volume S ≠ 0)
    (f : Space n → Space n) (hfd : DifferentiableOn ℝ f S) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, volume ((fun x => f x + s • x) '' S) ≠ 0 := by
  choose r hr hgood using (stable_slope (n := n))
  obtain ⟨u, A, _, _, hu, ha, _⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f S (fderivWithin ℝ f S)
      (fun x hx => (hfd x hx).hasFDerivWithinAt) r hr
  obtain ⟨k, hk⟩ := positive_piece hS u hu
  obtain ⟨s, hs, hp⟩ := hgood (A k) (S ∩ u k) f (ha k) hk
  exact ⟨s, hs, fun h => hp (measure_mono_null (Set.image_mono Set.inter_subset_left) h)⟩

/-- Apply Rademacher on a set and discard only a null set. -/
lemma shifted_image_of_lipschitz {n : ℕ} {S : Set (Space n)} (hS : volume S ≠ 0)
    {f : Space n → Space n} {K : ℝ≥0} (hf : LipschitzOnWith K f S) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, volume ((fun x => f x + s • x) '' S) ≠ 0 := by
  let N := {x | ¬(x ∈ S → DifferentiableWithinAt ℝ f S x)}
  have hN : volume N = 0 := ae_iff.mp (hf.ae_differentiableWithinAt_of_mem (μ := volume))
  have hv : volume (S \ N) ≠ 0 := by rwa [measure_sdiff_null hN]
  have hd : DifferentiableOn ℝ f (S \ N) := by
    intro x hx
    exact ((not_not.mp hx.2) hx.1).mono Set.sdiff_subset
  obtain ⟨s, hs, hp⟩ := shifted_image_of_derivatives hv f hd
  exact ⟨s, hs, fun h => hp (measure_mono_null (Set.image_mono Set.sdiff_subset) h)⟩

lemma direction_bound {n : ℕ} {a : ℝ} (ha : 0 < a) (v w : Direction n)
    {t s : ℝ} (ht : a ≤ t) (hs : 0 ≤ s) :
    dist v w ≤ (2 / a) * dist (t • (v : Space n)) (s • (w : Space n)) := by
  have hv : ‖(v : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hw : ‖(w : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have ht0 := ha.le.trans ht
  have h := dist_triangle (t • (v : Space n)) (s • (w : Space n)) (t • (w : Space n))
  have hd : dist (s • (w : Space n)) (t • (w : Space n)) = dist s t := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, hw, mul_one, dist_eq_norm]
  rw [dist_smul₀, Real.norm_of_nonneg ht0, hd, ← Subtype.dist_eq] at h
  have hb := dist_norm_norm_le (s • (w : Space n)) (t • (v : Space n))
  rw [norm_smul, norm_smul, hw, hv, mul_one, mul_one,
    Real.norm_of_nonneg hs, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm (s • _)] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith [mul_le_mul_of_nonneg_right ht (dist_nonneg (x := v) (y := w))]

/-- A compact annular portion of the cone still has positive volume.
Normalization on this annulus is Lipschitz. -/
theorem sector {n : ℕ} {E : Set (Direction n)} (hE : IsCompact E)
    (hm : 0 < (volume : Measure (Space n)).toSphere E) :
    ∃ (S : Set (Space n)) (v : Space n → Direction n) (K : ℝ≥0),
      IsCompact S ∧ volume S ≠ 0 ∧ LipschitzOnWith K v S ∧ Set.MapsTo v S E ∧
        ∀ x ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, t • (v x : Space n) = x := by
  let u := fun k : ℕ => Icc (1 / ((k : ℝ) + 1)) 1 • Subtype.val '' E
  have hcone := radial_volume hE.measurableSet hm
  have hu : Ioo (0 : ℝ) 1 • Subtype.val '' E ⊆ ⋃ k, u k := by
    intro x hx
    obtain ⟨t, ht, y, hy, he⟩ := Set.mem_smul.mp hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht.1
    exact mem_iUnion.mpr ⟨k, Set.mem_smul.mpr ⟨t, ⟨hk.le, ht.2.le⟩, y, hy, he⟩⟩
  obtain ⟨k, hk⟩ := positive_piece hcone u hu
  let a := 1 / ((k : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have he : ∀ x ∈ u k, ∃ v ∈ E, ∃ t ∈ Icc a 1, t • (v : Space n) = x := by
    intro x hx
    obtain ⟨t, ht, y, ⟨w, hw, rfl⟩, hy⟩ := Set.mem_smul.mp hx
    exact ⟨w, hw, t, ht, hy⟩
  have : Nonempty (Direction n) := ⟨(nonempty_of_measure_ne_zero hm.ne').choose⟩
  choose! v hv t ht heq using he
  refine ⟨u k, v, ⟨2 / a, by positivity⟩, isCompact_Icc.smul_set
    (hE.image continuous_subtype_val), fun h => hk (measure_mono_null inter_subset_right h),
    ?_, hv, ?_⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have h := direction_bound ha (v x) (v y) (ht x hx).1 (ha.le.trans (ht y hy).1)
    rw [heq x hx, heq y hy] at h
    exact h
  · intro x hx
    exact ⟨t x, ⟨ha.le.trans (ht x hx).1, (ht x hx).2⟩, heq x hx⟩

lemma sector_image {n : ℕ} {S : Set (Space n)} {v : Space n → Direction n} {E : Set (Direction n)}
    (hv : Set.MapsTo v S E)
    (ht : ∀ x ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, t • (v x : Space n) = x)
    (c : Direction n → Space n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (fun x => (c ∘ v) x + s • x) '' S ⊆
      {y : Space n | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = y} := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, h, he⟩ := ht x hx
  refine ⟨v x, hv hx, s * t, ⟨mul_nonneg hs.1 h.1, ?_⟩, ?_⟩
  · simpa using mul_le_mul hs.2 h.2 h.1 zero_le_one
  · rw [mul_smul, he]
    rfl

/-- For Lipschitz choices one of the shifted images has positive volume
and lies inside the union of segments. -/
theorem lipschitz_case {n : ℕ} {E : Set (Direction n)} {c : Direction n → Space n}
    (hE : IsCompact E) (hm : 0 < (volume : Measure (Space n)).toSphere E)
    {L : ℝ≥0} (hc : LipschitzOnWith L c E) :
    volume {y : Space n | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = y} ≠ 0 := by
  obtain ⟨S, v, K, _, hS, hv, hvE, ht⟩ := sector hE hm
  obtain ⟨s, hs, hs'⟩ := shifted_image_of_lipschitz hS (hc.comp hv hvE)
  exact fun h => hs' (measure_mono_null (sector_image hvE ht c (Ioo_subset_Icc_self hs)) h)

/-- The radius and slope bound may depend on the direction. Boundedness
of the compact image handles the far points. A countable union and closure
then give a compact positive-measure set with a uniform Lipschitz bound. -/
theorem finite_local_slope {n : ℕ} {E : Set (Direction n)} {c : Direction n → Space n}
    (hE : IsCompact E) (hc : ContinuousOn c E)
    (hpos : (volume : Measure (Space n)).toSphere
      {x ∈ E | ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, ∀ y ∈ E,
        dist x y < r → dist (c x) (c y) ≤ L * dist x y} ≠ 0) :
    volume {z : Space n | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = z} ≠ 0 := by
  let A := fun k : ℕ => {x ∈ E | ∀ y ∈ E, dist (c x) (c y) ≤ (k : ℝ) * dist x y}
  obtain ⟨M, hm, hM⟩ := (hE.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  have h : {x ∈ E | ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, ∀ y ∈ E,
      dist x y < r → dist (c x) (c y) ≤ L * dist x y} ⊆ ⋃ k, A k := by
    rintro x ⟨hx, r, hr, L, hL⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max L (2 * M / r))
    obtain ⟨hl, hu⟩ := max_lt_iff.mp hk
    refine mem_iUnion.mpr ⟨k, hx, ?_⟩
    intro y hy
    by_cases ht : dist x y < r
    · exact (hL y hy ht).trans (mul_le_mul_of_nonneg_right hl.le dist_nonneg)
    have hxy := dist_le_norm_add_norm (c x) (c y)
    have h1 := hM (c x) (mem_image_of_mem c hx)
    have h2 := hM (c y) (mem_image_of_mem c hy)
    have h3 := (div_lt_iff₀ hr).mp hu
    linarith [mul_le_mul_of_nonneg_left (le_of_not_gt ht) (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨k, hk⟩ := positive_piece hpos A h
  have hs : closure (A k) ⊆ E := closure_minimal (fun _ h => h.1) hE.isClosed
  have hp : 0 < (volume : Measure (Space n)).toSphere (closure (A k)) :=
    pos_iff_ne_zero.mpr (fun h => hk (measure_mono_null (inter_subset_right.trans subset_closure) h))
  have hl : LipschitzOnWith (k : ℝ≥0) c (A k) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa using hx.2 y hy.1
  have hv := lipschitz_case (hE.of_isClosed_subset isClosed_closure hs) hp
    (hl.closure (hc.mono hs))
  intro hz
  apply hv
  refine measure_mono_null ?_ hz
  rintro z ⟨ω, hω, t, ht, he⟩
  exact ⟨ω, hs hω, t, ht, he⟩

/-- Necessary conditions for any counterexample to the high-dimensional statement.
The dimension is at least (n + 1) / 2, and directions with finite local slope
form a surface-null set. Neither conclusion uses either finite hypothesis. -/
theorem necessary_conditions {n : ℕ} [NeZero n] {E : Set (Direction n)}
    {c : Direction n → Space n} (hE : IsCompact E)
    (hm : 0 < (volume : Measure (Space n)).toSphere E) (hc : ContinuousOn c E)
    (hsmall : dimH {z : Space n | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = z} <
      (n : ℝ≥0∞)) :
    ((n : ℝ≥0∞) + 1) / 2 ≤ dimH {z : Space n | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1,
      c ω + t • (ω : Space n) = z} ∧
    (volume : Measure (Space n)).toSphere
      {x ∈ E | ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, ∀ y ∈ E,
        dist x y < r → dist (c x) (c y) ≤ L * dist x y} = 0 := by
  refine ⟨half_dimension (radial_volume hE.measurableSet hm) (cone_family c), ?_⟩
  by_contra h
  exact hsmall.not_ge (full_of_volume (finite_local_slope hE hc h))

/-- For a random multiplier u in [0,1], apply the map x ↦ floor(u B x) mod B.
A collision places u in a short interval about a rational with denominator x-y. -/
lemma coincident {B : ℕ} (hB : 0 < B) {x y : ℤ} (hxy : y < x)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (he : ⌊u * B * x⌋ % (B : ℤ) = ⌊u * B * y⌋ % (B : ℤ)) :
    ∃ k ∈ Finset.Icc (0 : ℤ) (x - y),
      u ∈ Icc (((k : ℝ) - 1 / B) / ((x - y : ℤ) : ℝ)) ((k + 1 / B) / ((x - y : ℤ) : ℝ)) := by
  let k := ⌊u * B * x⌋ / (B : ℤ) - ⌊u * B * y⌋ / (B : ℤ)
  have heq : ⌊u * B * x⌋ - ⌊u * B * y⌋ = (B : ℤ) * k := by
    unfold k
    rw [mul_sub]
    have hx := Int.emod_add_mul_ediv ⌊u * B * x⌋ (B : ℤ)
    have hy := Int.emod_add_mul_ediv ⌊u * B * y⌋ (B : ℤ)
    omega
  have hr := congrArg (Int.cast : ℤ → ℝ) heq
  push_cast at hr
  have hb : (0 : ℝ) < B := by positivity
  have hd : (0 : ℝ) < ((x - y : ℤ) : ℝ) := by exact_mod_cast (show 0 < x - y by omega)
  have h1 : (k : ℝ) - 1 / B < u * ((x - y : ℤ) : ℝ) := by
    rw [sub_lt_comm, lt_div_iff₀ hb]
    push_cast
    linarith [Int.floor_le (u * B * x), Int.lt_floor_add_one (u * B * y)]
  have h2 : u * ((x - y : ℤ) : ℝ) < (k : ℝ) + 1 / B := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hb]
    push_cast
    linarith [Int.floor_le (u * B * y), Int.lt_floor_add_one (u * B * x)]
  refine ⟨k, Finset.mem_Icc.mpr ?_, (div_le_iff₀ hd).mpr h1.le, (le_div_iff₀ hd).mpr h2.le⟩
  have hb' : (1 : ℝ) / B ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (show 1 ≤ B from hB))
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [mul_nonneg hu.1 hd.le]
  have hhi : (k : ℝ) < ((x - y : ℤ) : ℝ) + 1 := by linarith [mul_le_mul_of_nonneg_right hu.2 hd.le]
  have hlo' : -1 < k := by exact_mod_cast hlo
  have hhi' : k < x - y + 1 := by exact_mod_cast hhi
  omega

lemma small_bad {B : ℕ} (hB : 0 < B) (x y : ℤ) :
    volume {u ∈ Icc (0 : ℝ) 1 | y < x ∧
      ⌊u * B * x⌋ % (B : ℤ) = ⌊u * B * y⌋ % (B : ℤ)} ≤ ENNReal.ofReal (4 / B) := by
  by_cases hxy : y < x
  swap
  · simp [hxy]
  let d := x - y
  let U := fun k : ℤ => Icc (((k : ℝ) - 1 / B) / d) ((k + 1 / B) / d)
  have h : {u ∈ Icc (0 : ℝ) 1 | y < x ∧ ⌊u * B * x⌋ % (B : ℤ) = ⌊u * B * y⌋ % (B : ℤ)} ⊆
      ⋃ k ∈ Finset.Icc 0 d, U k :=
    fun _ hu => by
      obtain ⟨k, hk, hk'⟩ := coincident hB hxy hu.1 hu.2.2
      exact mem_iUnion₂.mpr ⟨k, hk, hk'⟩
  refine ((measure_mono h).trans (measure_biUnion_finset_le _ _)).trans ?_
  have hd : 1 ≤ d := by unfold d; omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hc : ((Finset.Icc 0 d).card : ℝ) = (d : ℝ) + 1 := by
    rw [Int.card_Icc]
    norm_cast
    omega
  have hv (k : ℤ) : volume (U k) = ENNReal.ofReal ((2 / B) / d) := by
    unfold U
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hv]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, hc, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  linarith

/-- Take B large enough to avoid all collisions at once. This uses the random
projection idea of Green and Ruzsa, arXiv:1712.02108, Proposition 2.1. -/
lemma choose_projection (S : Finset ℤ) {B : ℕ} (hb : S.card * S.card * 4 < B) :
    ∃ u : ℝ, Set.InjOn (fun x : ℤ => ⌊u * B * x⌋ % (B : ℤ)) ↑S := by
  let W := fun z : ℤ × ℤ => {u ∈ Icc (0 : ℝ) 1 | z.2 < z.1 ∧
    ⌊u * B * z.1⌋ % (B : ℤ) = ⌊u * B * z.2⌋ % (B : ℤ)}
  let G := ⋃ z ∈ S ×ˢ S, W z
  have hB : 0 < B := by omega
  have hv : volume G < volume (Icc (0 : ℝ) 1) := by
    refine (measure_biUnion_finset_le _ _).trans_lt
      ((Finset.sum_le_sum (s := S ×ˢ S) (fun z _ => small_bad hB z.1 z.2)).trans_lt ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, Finset.card_product,
      ← ENNReal.ofReal_mul (by positivity), Real.volume_Icc]
    apply ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
    rw [sub_zero, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast hb
  have h : ¬ Icc (0 : ℝ) 1 ⊆ G := fun he => hv.not_ge (measure_mono he)
  obtain ⟨u, hu, hn⟩ := Set.not_subset.mp h
  refine ⟨u, ?_⟩
  intro x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (hn (mem_iUnion₂.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, hu, h, he.symm⟩))
  · exact h
  · exact False.elim (hn (mem_iUnion₂.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hu, h, he⟩))

/-- To preserve a progression under the projection, allow one carry for
reduction modulo B and one for rounding. Both are between zero and m. -/
lemma bounded_carries {B m i : ℕ} (hB : 0 < B) (hi : i < m) (u : ℝ) (a v : ℤ) :
    let Q := fun x : ℤ => ⌊u * B * x⌋ % (B : ℤ)
    ∃ c ∈ Finset.Icc (0 : ℤ) m, ∃ e ∈ Finset.Icc (0 : ℤ) m,
      Q (a + i • v) + B * c - e = Q a + i • Q v := by
  intro Q
  let F := fun x : ℤ => ⌊u * B * x⌋
  let e := F (a + i • v) - (F a + i * F v)
  have he : 0 ≤ e ∧ e ≤ i := by
    have he0 : ⌊u * B * a⌋ + (i : ℤ) * ⌊u * B * v⌋ ≤ ⌊u * B * (a + i • v : ℤ)⌋ := by
      rw [Int.le_floor]
      rw [nsmul_eq_mul]
      push_cast
      nlinarith [Int.floor_le (u * B * a),
        mul_le_mul_of_nonneg_left (Int.floor_le (u * B * v)) (Nat.cast_nonneg (α := ℝ) i)]
    have he1 : ⌊u * B * (a + i • v : ℤ)⌋ < ⌊u * B * a⌋ + (i : ℤ) * ⌊u * B * v⌋ + i + 1 := by
      rw [Int.floor_lt]
      rw [nsmul_eq_mul]
      push_cast
      nlinarith [Int.lt_floor_add_one (u * B * a), mul_le_mul_of_nonneg_left
        (Int.lt_floor_add_one (u * B * v)).le (Nat.cast_nonneg (α := ℝ) i)]
    unfold e F
    omega
  let z := Q a + i * Q v + e
  have hb : 0 < (B : ℤ) := by positivity
  have lo (x : ℤ) : 0 ≤ Q x := Int.emod_nonneg _ hb.ne'
  have up (x : ℤ) : Q x ≤ B - 1 := by
    have h : Q x < B := Int.emod_lt_of_pos _ hb
    omega
  have h0 : 0 ≤ z := add_nonneg (add_nonneg (lo a) (mul_nonneg (by positivity) (lo v))) he.1
  have hu : z < ((i : ℤ) + 1) * B := by
    unfold z
    nlinarith [up a, he.2, mul_le_mul_of_nonneg_left (up v) (Nat.cast_nonneg (α := ℤ) i)]
  have hh : z / B < (i : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hb).mpr hu
  have hz : z % B = Q (a + i • v) := by
    have h1 := ((Int.mod_modEq (F a) B).add ((Int.mod_modEq (F v) B).mul_left i)).add
      (Int.ModEq.refl e)
    have h2 : F a + i * F v + e = F (a + i • v) := by unfold e; abel
    rw [h2] at h1
    exact h1.eq
  refine ⟨z / B, Finset.mem_Icc.mpr ⟨Int.ediv_nonneg h0 hb.le, by omega⟩, e,
    Finset.mem_Icc.mpr ⟨he.1, by omega⟩, ?_⟩
  rw [← hz, Int.emod_add_mul_ediv, nsmul_eq_mul]
  unfold z
  abel

/-- After dilation by K the K translates of the start set are disjoint. -/
lemma thick_inj {K : ℕ} (hk : 0 < K) {P : Finset ℤ} {Q : ℤ → ℤ}
    (hQ : Set.InjOn Q ↑P) :
    Set.InjOn (fun p : ℤ × ℤ => (K : ℤ) * Q p.1 + p.2) ↑(P ×ˢ Finset.Ico (0 : ℤ) K) := by
  rintro ⟨a, j⟩ haj ⟨b, k⟩ hbk he
  obtain ⟨ha, hj⟩ := Finset.mem_product.mp haj
  obtain ⟨hb, hk'⟩ := Finset.mem_product.mp hbk
  change (K : ℤ) * Q a + j = (K : ℤ) * Q b + k at he
  have h1 : j = k := by
    have h := congrArg (fun x : ℤ => x % K) he
    simpa only [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2, Int.emod_eq_of_lt (Finset.mem_Ico.mp hk').1
      (Finset.mem_Ico.mp hk').2] using h
  subst k
  have hK : (K : ℤ) ≠ 0 := by positivity
  have h2 := hQ ha hb (mul_left_cancel₀ hK (add_right_cancel he))
  exact Prod.ext h2 rfl

lemma bounds_projection {N m l : ℕ} (hn : 0 < N) (hl : 3 ≤ l)
    {A D : Finset ℤ} (ha : A.card ≤ N ^ l) (hd : D.card ≤ A.card ^ 2) :
    let K := 32 * (m + 1) ^ 2
    let B := 32 * N ^ (4 * l)
    (A ∪ D).card * (A ∪ D).card * 4 < B ∧ A.card * ((m + 1) * (m + 1) * K) ≤ (K * N) ^ l ∧
      K * ((m + 1) * B) ≤ (K * N) ^ (4 * l) := by
  intro K B
  have hK : 0 < K := by unfold K; positivity
  have h1 : (m + 1) ^ 2 ≤ K := by unfold K; omega
  have h2 : (m + 1) * 32 ≤ K := by unfold K; nlinarith
  have hs : (A ∪ D).card ≤ 2 * N ^ (2 * l) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul, Nat.mul_comm 2 l, pow_mul]
    exact Nat.add_le_add (ha.trans (Nat.le_self_pow (by decide) _))
      (hd.trans (Nat.pow_le_pow_left ha 2))
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.mul_le_mul_right 4 (Nat.mul_le_mul hs hs)).trans_lt ?_
    have hz : 0 < N ^ (2 * l) := by positivity
    unfold B
    rw [show 4 * l = 2 * l + 2 * l by omega, pow_add]
    nlinarith [mul_pos hz hz]
  · rw [mul_pow]
    rw [← sq]
    have h := (Nat.mul_le_mul_right K h1).trans
      (show K * K ≤ K ^ l by rw [← sq]; exact Nat.pow_le_pow_right hK (by omega))
    rw [Nat.mul_comm (K ^ l)]
    exact Nat.mul_le_mul ha h
  · rw [mul_pow]
    unfold B
    rw [← Nat.mul_assoc (m + 1), ← Nat.mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left K h2).trans ?_)
    rw [← sq]
    exact Nat.pow_le_pow_right hK (by omega)

/-- Remove the bound on the ambient interval. Encode all points and steps
at once, allow the finite carry offsets, then dilate and add K translates.
This last operation multiplies the number of starts by K. It absorbs the
enlargement in the bound for points after replacing N by K N. -/
lemma compress_differences {m l C : ℕ} (hm : 3 ≤ m) (hl : 3 ≤ l)
    (h : ∀ N : ℕ, 0 < N → ∀ A D : Finset ℤ,
      A ⊆ Finset.Icc (0 : ℤ) ((N : ℤ) ^ (4 * l)) → D ⊆ Finset.Icc (0 : ℤ) ((N : ℤ) ^ (4 * l)) →
      A.card ≤ N ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, N ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      D.card ≤ C * N ^ (l + 1)) :
    let K := 32 * (m + 1) ^ 2
    ∀ N : ℕ, 0 < N → ∀ A D : Finset ℤ, A.card ≤ N ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, N ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      D.card ≤ (C * K ^ (l + 1)) * N ^ (l + 1) := by
  intro K N hn A D ha hD
  have hd : D.card ≤ A.card ^ 2 := by
    have h1 : D.card * 1 ≤ A.card ^ 2 := by
      apply pair_count
      intro v hv
      obtain ⟨P, hP, hap⟩ := hD v hv
      exact ⟨P, hn.trans_le hP, fun a hat i hi => hap a hat i (by omega)⟩
    simpa using h1
  let B := 32 * N ^ (4 * l)
  have hb : 0 < B := by unfold B; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨hsmall, hsize, hrange⟩ := bounds_projection (m := m) hn hl ha hd
  obtain ⟨u, hu⟩ := choose_projection (A ∪ D) hsmall
  let Q := fun x : ℤ => ⌊u * B * x⌋ % (B : ℤ)
  have hQ (x : ℤ) : 0 ≤ Q x := Int.emod_nonneg _ (by positivity)
  have hQ' (x : ℤ) : Q x < B := Int.emod_lt_of_pos _ (by positivity)
  have hmax : (K : ℤ) * ((m + 1) * B) ≤ ((↑(K * N) : ℤ) ^ (4 * l)) := by exact_mod_cast hrange
  let I := Finset.Icc (0 : ℤ) m
  let J := Finset.Ico (0 : ℤ) K
  have hI : I.card = m + 1 := by unfold I; rw [Int.card_Icc]; omega
  have hJ : J.card = K := by unfold J; rw [Int.card_Ico]; omega
  let f := fun p : ℤ × ℤ => (K : ℤ) * Q p.1 + p.2
  let g := fun p : ℤ × (ℤ × ℤ) × ℤ =>
    (K : ℤ) * (Q p.1 + B * p.2.1.1 - p.2.1.2) + p.2.2
  let A' := ((A ×ˢ ((I ×ˢ I) ×ˢ J)).image g).filter fun x => 0 ≤ x
  let F := fun v : ℤ => (K : ℤ) * Q v
  have hi : Set.InjOn F ↑D := by
    intro v hv w hw he
    exact hu (Finset.mem_union_right _ hv) (Finset.mem_union_right _ hw)
      (mul_left_cancel₀ (show (K : ℤ) ≠ 0 by positivity) he)
  rw [← Finset.card_image_of_injOn hi, mul_assoc, ← mul_pow]
  apply h (K * N) (by positivity) A' (D.image F)
  · intro z hz
    obtain ⟨hz, hz0⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_Icc.mpr ⟨hz0, le_trans ?_ hmax⟩
    obtain ⟨⟨a, ⟨c, e⟩, j⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_product, I, J, Finset.mem_Icc, Finset.mem_Ico] at hp
    have h1 : Q a + (B : ℤ) * c - e + 1 ≤ (m + 1) * B := by
      nlinarith [hQ' a, mul_le_mul_of_nonneg_left hp.2.1.1.2 (Nat.cast_nonneg (α := ℤ) B)]
    have hh := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℤ) K)
    change (K : ℤ) * (Q a + B * c - e) + j ≤ _
    linarith
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_Icc.mpr ⟨mul_nonneg (by positivity) (hQ v), le_trans ?_ hmax⟩
    exact mul_le_mul_of_nonneg_left ((hQ' v).le.trans (le_mul_of_one_le_left
      (by positivity) (by omega))) (by positivity)
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    simp only [Finset.card_product, hI, hJ]
    exact hsize
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨P, hP, hap⟩ := hD v hv
    have hin : Set.InjOn Q ↑P := hu.mono (by
      intro a hat
      exact Finset.mem_union_left _ (by simpa using hap a hat 0 (by omega)))
    refine ⟨(P ×ˢ J).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (thick_inj hk hin), Finset.card_product, hJ, Nat.mul_comm K]
      exact Nat.mul_le_mul_right K hP
    intro p hp i hi
    obtain ⟨⟨a, j⟩, haj, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ha, hj⟩ := Finset.mem_product.mp haj
    change (K : ℤ) * Q a + j + i • ((K : ℤ) * Q v) ∈ A'
    obtain ⟨c, hc, e, he, heq⟩ := bounded_carries hb hi u a v
    apply Finset.mem_filter.mpr
    constructor
    · refine Finset.mem_image.mpr ⟨(a + i • v, (c, e), j), Finset.mem_product.mpr
        ⟨hap a ha i hi, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc, he⟩, hj⟩⟩, ?_⟩
      change (K : ℤ) * (Q (a + i • v) + B * c - e) + j = _
      rw [heq, nsmul_eq_mul, nsmul_eq_mul]
      ring
    · have hj' : 0 ≤ j := (Finset.mem_Ico.mp hj).1
      have := hQ a
      have := hQ v
      rw [nsmul_eq_mul]
      positivity

/-- Round the l-th root of the number of points up to the next integer. -/
lemma integer_scale {T l a : ℕ} (hl : 0 < l) (ha : 0 < a) (ht : a ≤ T ^ l) :
    ∃ N : ℕ, 0 < N ∧ N ≤ T ∧ a ≤ N ^ l ∧ N ^ l ≤ 2 ^ l * a := by
  have he : ∃ N : ℕ, a ≤ N ^ l := ⟨T, ht⟩
  have hs := Nat.find_spec he
  have hmin := Nat.find_min' he ht
  have hn : 0 < Nat.find he := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    rw [hz, zero_pow hl.ne'] at hs
    omega
  refine ⟨Nat.find he, hn, hmin, hs, ?_⟩
  by_cases h : Nat.find he = 1
  · rw [h, one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlow : (Nat.find he - 1) ^ l < a :=
    not_le.mp (Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega))
  calc
    _ ≤ (2 * (Nat.find he - 1)) ^ l := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ l * (Nat.find he - 1) ^ l := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hlow.le

/-- Pass from the balanced integer estimate to one in terms of the actual
number of points. The factor lost depends only on l. -/
lemma balanced_differences {m l C : ℕ} (hm : 0 < m) (hl : 0 < l)
    (h : ∀ N : ℕ, 0 < N → ∀ A D : Finset ℤ, A.card ≤ N ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, N ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      D.card ≤ C * N ^ (l + 1)) :
    ∀ T : ℕ, 0 < T → ∀ A D : Finset ℤ, A.card ≤ T ^ l →
      (∀ v ∈ D, ∃ P : Finset ℤ, T ≤ P.card ∧ ∀ a ∈ P, ∀ i : ℕ, i < m → a + i • v ∈ A) →
      D.card ^ l ≤ (C * 2 ^ (l + 1)) ^ l * A.card ^ (l + 1) := by
  intro T hT A D ha hD
  by_cases hd : D = ∅
  · rw [hd, Finset.card_empty, zero_pow hl.ne']
    exact Nat.zero_le _
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hd
  obtain ⟨P, hP, hap⟩ := hD v hv
  obtain ⟨a, hat⟩ := Finset.card_pos.mp (hT.trans_le hP)
  have ha' : 0 < A.card := Finset.card_pos.mpr ⟨_, hap a hat 0 hm⟩
  obtain ⟨N, hn, hnt, hu, hcost⟩ := integer_scale hl ha' ha
  have hbound : D.card ≤ C * N ^ (l + 1) := by
    apply h N hn A D hu
    intro z hz
    obtain ⟨Q, hq, hf⟩ := hD z hz
    exact ⟨Q, hnt.trans hq, hf⟩
  calc
    _ ≤ (C * N ^ (l + 1)) ^ l := Nat.pow_le_pow_left hbound l
    _ = C ^ l * (N ^ l) ^ (l + 1) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (l + 1), pow_mul]
    _ ≤ C ^ l * (2 ^ l * A.card) ^ (l + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcost _)
    _ = _ := by rw [mul_pow (2 ^ l), mul_pow C, ← pow_mul, ← pow_mul, Nat.mul_comm l (l + 1), mul_assoc]

/-- Use the two finite estimates with l large enough that d (1 + 1/l) < n.
The argument works for arbitrary choices of segment starts on the given compact set. -/
theorem main : H1 → H2 → OMA.R_mo_379489_R1.H4 := by
  intro hgrid hak n hn E c hE hm _
  have : NeZero n := ⟨by omega⟩
  have hS := radial_volume hE.measurableSet hm
  have hK := cone_family (E := E) c
  by_contra! hdim
  obtain ⟨d, hd, hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hd0 : (d : ℝ) < n := by exact_mod_cast hd'
  obtain ⟨L, hL, hs⟩ := choose_power hd0
  obtain ⟨l, m, C, hLl, hm3, hdiff⟩ := hak L
  have hl := hL.trans hLl
  have hd1 := hs l hLl
  have hb := compress_differences hm3 (by omega) hdiff
  have hdif := balanced_differences (by omega) (by omega) hb
  obtain ⟨_, h⟩ := hgrid m hm3
  obtain ⟨w, hw, hden⟩ := integer_grid h
  exact hd.not_ge (arithmetic_lower (p := ((l : ℝ) + 1) / l) (q := 0) hS hK
    (by positivity) (by simpa using hd1) hd0.le hl (by omega) hw hden
    (integer_differences (by omega) hdif))

end OMA.R_mo_379489_R1_H4_R1
