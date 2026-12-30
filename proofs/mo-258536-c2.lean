import OMAStatements.S_mo_258536_c2
import Mathlib

namespace OMA.P_mo_258536_c2
open Filter Asymptotics MeasureTheory OMA.S_mo_258536_c2

noncomputable def phi (t : ℝ) : ℝ := 4 * Real.cos (Real.pi * t / 2) ^ 2

lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

lemma phi_le (t : ℝ) : phi t ≤ 4 := by
  unfold phi; nlinarith [Real.cos_sq_le_one (Real.pi * t / 2)]

lemma phi_pos {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) (h1 : t ≠ 1) : 0 < phi t := by
  have hpi := Real.pi_pos
  have : Real.cos (Real.pi * t / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)).ne
  unfold phi; positivity

lemma phi_anti {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1) : phi t ≤ phi s := by
  have hpi := Real.pi_pos
  have h2 : Real.cos (Real.pi * t / 2) ≤ Real.cos (Real.pi * s / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ Real.cos (Real.pi * t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  unfold phi; gcongr

lemma phi_symm (t : ℝ) : phi (2 - t) = phi t := by
  unfold phi
  rw [show Real.pi * (2 - t) / 2 = Real.pi - Real.pi * t / 2 by ring, Real.cos_pi_sub]; ring

lemma phi_cell {a t : ℝ} (h0 : 0 ≤ a) (h : a ≤ t) (h1 : t ≤ 2 - a) : phi t ≤ phi a := by
  rcases le_total t 1 with h2 | h2
  · exact phi_anti h0 h h2
  · rw [← phi_symm t]; exact phi_anti h0 (by linarith) (by linarith)

lemma F_eq (r : ℕ) (x : Fin r → ℝ) : F r x = Real.log (∑ j, phi (x j)) := rfl

lemma meas_phi : Measurable phi := by unfold phi; fun_prop

lemma meas_F (r : ℕ) : Measurable (F r) := by unfold F; fun_prop

noncomputable def G (r : ℕ) (t : ℝ) : ℝ := |Real.log (phi t)| + Real.log (4 * r)

lemma log_phi_ae (t : ℝ) (h : Real.cos (Real.pi / 2 * t) ≠ 0) :
    Real.log (phi t) = Real.log 4 + 2 * Real.log (Real.cos (Real.pi / 2 * t)) := by
  unfold phi
  rw [show Real.pi * t / 2 = Real.pi / 2 * t by ring, Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast; ring

lemma cos_ne {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) (h1 : t ≠ 1) : Real.cos (Real.pi / 2 * t) ≠ 0 := by
  have := phi_pos h0 h2 h1
  intro h
  unfold phi at this
  rw [show Real.pi * t / 2 = Real.pi / 2 * t by ring, h] at this
  norm_num at this

lemma int_cos (a b : ℝ) : IntervalIntegrable
    (fun t => Real.log 4 + 2 * Real.log (Real.cos (Real.pi / 2 * t))) volume a b := by
  have h := (intervalIntegrable_log_cos (a := Real.pi / 2 * a) (b := Real.pi / 2 * b)).comp_mul_left
    (c := Real.pi / 2)
  have hp : Real.pi / 2 ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hp] at h
  exact intervalIntegrable_const.add (h.const_mul 2)

lemma int_log_phi : IntegrableOn (fun t => Real.log (phi t)) (Set.Icc 0 2) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (int_cos 0 2)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))]
    with t ht h1
  exact (log_phi_ae t (cos_ne ht.1 ht.2 h1)).symm

lemma integral_log_phi : ∫ t in Set.Icc (0:ℝ) 1, Real.log (phi t) = 0 := by
  have hp : Real.pi / 2 ≠ 0 := by positivity
  have h1 : ∫ t in Set.Icc (0:ℝ) 1, Real.log (phi t) =
      ∫ t in Set.Icc (0:ℝ) 1, (Real.log 4 + 2 * Real.log (Real.cos (Real.pi / 2 * t))) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with t ht h1
    exact log_phi_ae t (cos_ne ht.1 (by linarith [ht.2]) h1)
  have h2 : ∫ x in (0:ℝ)..(Real.pi / 2), Real.log (Real.cos x) = -Real.log 2 * Real.pi / 2 := by
    rw [← integral_log_sin_zero_pi_div_two]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun x => Real.log (Real.sin x)) (Real.pi / 2)
    simpa [Real.sin_pi_div_two_sub] using this
  have h3 := (intervalIntegrable_log_cos (a := Real.pi / 2 * 0) (b := Real.pi / 2 * 1)).comp_mul_left
    (c := Real.pi / 2)
  rw [mul_div_cancel_left₀ _ hp, mul_div_cancel_left₀ _ hp] at h3
  simp only [Function.comp_apply] at h3
  rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_add intervalIntegrable_const (h3.const_mul 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.log (Real.cos x)) hp]
  simp only [mul_zero, mul_one]
  rw [h2, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  simp
  field_simp
  ring

lemma int_G (r : ℕ) : IntegrableOn (G r) (Set.Icc 0 2) := by
  unfold G
  exact int_log_phi.abs.add (integrableOn_const (by simp))

lemma F_lower {r : ℕ} {x : Fin r → ℝ} (j : Fin r) (h : 0 < phi (x j)) :
    Real.log (phi (x j)) ≤ F r x := by
  rw [F_eq]
  exact Real.log_le_log h (Finset.single_le_sum (f := fun j => phi (x j))
    (fun i _ => phi_nonneg _) (Finset.mem_univ j))

lemma F_bound {r : ℕ} {x : Fin r → ℝ} (j : Fin r) (h : 0 < phi (x j)) : |F r x| ≤ G r (x j) := by
  have h1 := F_lower j h
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from Nat.succ_le_of_lt (j.pos))
  have h2 : F r x ≤ Real.log (4 * r) := by
    rw [F_eq]
    refine Real.log_le_log (lt_of_lt_of_le h (Finset.single_le_sum (f := fun j => phi (x j))
      (fun i _ => phi_nonneg _) (Finset.mem_univ j))) ?_
    calc ∑ j, phi (x j) ≤ ∑ _j : Fin r, (4:ℝ) := Finset.sum_le_sum fun i _ => phi_le _
      _ = 4 * r := by simp [mul_comm]
  have h3 : 0 ≤ Real.log (4 * r) := Real.log_nonneg (by linarith)
  unfold G
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (phi (x j)))]
  · linarith [abs_nonneg (Real.log (phi (x j)))]

lemma ae_ne {r : ℕ} (j : Fin r) : ∀ᵐ x : Fin r → ℝ, x j ≠ 1 := by
  have := Measure.pi_hyperplane (fun _ : Fin r => (volume : Measure ℝ)) j 1
  rw [← volume_pi] at this
  exact compl_mem_ae_iff.2 this

/-- product sets with one coordinate restricted -/
def slab {r : ℕ} (i : Fin r) (J : Set ℝ) : Set (Fin r → ℝ) :=
  Set.univ.pi fun k => if k = i then J else Set.Icc 0 2

lemma meas_slab {r : ℕ} (i : Fin r) {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (slab i J) := by
  apply MeasurableSet.univ_pi
  intro k; split_ifs
  exacts [hJ, measurableSet_Icc]

lemma slab_bound {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ J : Set ℝ, MeasurableSet J →
    J ⊆ Set.Icc 0 2 → IntegrableOn (F r) (slab i J) ∧
      ∫ x in slab i J, |F r x| ≤ C * volume.real J := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨j, hj⟩ := exists_ne i
  set g : Fin r → ℝ → ℝ := fun k => if k = j then G r else fun _ => 1 with hg
  have hGnn : ∀ t, 0 ≤ G r t := by
    intro t
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    have : 0 ≤ Real.log (4 * r) := Real.log_nonneg (by linarith)
    unfold G; positivity
  have hgnn : ∀ k t, 0 ≤ g k t := by
    intro k t; simp only [hg]; split_ifs
    exacts [hGnn t, zero_le_one]
  have hprod : ∀ x : Fin r → ℝ, ∏ k, g k (x k) = G r (x j) := by
    intro x
    rw [Finset.prod_eq_single j]
    · simp [hg]
    · intro k _ hk; simp [hg, hk]
    · simp
  refine ⟨∏ k ∈ Finset.univ.erase i, ∫ t in Set.Icc 0 2, g k t,
    Finset.prod_nonneg fun k _ => integral_nonneg fun t => hgnn k t, ?_⟩
  intro J hJ hJs
  have hres : (volume : Measure (Fin r → ℝ)).restrict (slab i J) =
      Measure.pi fun k => volume.restrict (if k = i then J else Set.Icc 0 2) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  have hint : IntegrableOn (fun x : Fin r → ℝ => G r (x j)) (slab i J) := by
    unfold IntegrableOn
    rw [hres]
    simp_rw [← hprod]
    apply Integrable.fintype_prod
    intro k
    have hsub : (if k = i then J else Set.Icc (0:ℝ) 2) ⊆ Set.Icc 0 2 := by
      split_ifs; exacts [hJs, subset_rfl]
    have h1 : IntegrableOn (g k) (Set.Icc 0 2) := by
      simp only [hg]; split_ifs
      · exact int_G r
      · exact integrableOn_const (by simp)
    exact h1.mono_set hsub
  have hle : ∀ᵐ x ∂(volume.restrict (slab i J)), ‖F r x‖ ≤ G r (x j) := by
    filter_upwards [ae_restrict_mem (meas_slab i hJ), ae_restrict_of_ae (ae_ne j)] with x hx h1
    have h2 := hx j (Set.mem_univ j)
    simp only [hj, if_false] at h2
    exact F_bound j (phi_pos h2.1 h2.2 h1)
  have hF : IntegrableOn (F r) (slab i J) :=
    Integrable.mono' hint (meas_F r).aestronglyMeasurable hle
  refine ⟨hF, ?_⟩
  calc ∫ x in slab i J, |F r x| ≤ ∫ x in slab i J, G r (x j) :=
        integral_mono_ae hF.abs hint hle
    _ = ∏ k, ∫ t in (if k = i then J else Set.Icc 0 2), g k t := by
        rw [hres]; simp_rw [← hprod]
        exact integral_fintype_prod_eq_prod _
    _ = _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
        congr 1
        · apply Finset.prod_congr rfl
          intro k hk
          rw [if_neg (Finset.ne_of_mem_erase hk)]
        · simp [hg, hj.symm]

def Q (r : ℕ) : Set (Fin r → ℝ) := Set.univ.pi fun _ => Set.Icc 0 2

lemma int_Q {r : ℕ} (hr : 2 ≤ r) : IntegrableOn (F r) (Q r) := by
  obtain ⟨C, -, h⟩ := slab_bound hr ⟨0, by omega⟩
  have := (h (Set.Icc 0 2) measurableSet_Icc subset_rfl).1
  simpa [slab, Q] using this

lemma compare {r : ℕ} (hr : 2 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Set (Fin r → ℝ)) (T : Set ℝ),
    MeasurableSet A → MeasurableSet B → MeasurableSet T → T ⊆ Set.Icc 0 2 → A ⊆ Q r → B ⊆ Q r →
    (∀ x ∈ A, x ∉ B → ∃ i, x i ∈ T) → (∀ x ∈ B, x ∉ A → ∃ i, x i ∈ T) →
    |(∫ x in A, F r x) - ∫ x in B, F r x| ≤ C * volume.real T := by
  choose C hC0 hC using fun i : Fin r => slab_bound hr i
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, ?_⟩
  intro A B T hA hB hT hT2 hAQ hBQ hAB hBA
  have iA := (int_Q hr).mono_set hAQ
  have iB := (int_Q hr).mono_set hBQ
  have hs : ∀ i : Fin r, IntegrableOn (fun x => |F r x|) (slab i T) :=
    fun i => (hC i T hT hT2).1.abs
  have hmem : ∀ x ∈ Q r, ∀ i, x i ∈ T → x ∈ slab i T := by
    intro x hx i hi k _
    dsimp only
    split_ifs with h
    · rwa [h]
    · exact hx k (Set.mem_univ k)
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub
    ((integrable_indicator_iff hA).2 iA) ((integrable_indicator_iff hB).2 iB)]
  refine abs_integral_le_integral_abs.trans ?_
  calc _ ≤ ∫ x, ∑ i, (slab i T).indicator (fun x => |F r x|) x := by
        apply integral_mono
        · exact (((integrable_indicator_iff hA).2 iA).sub ((integrable_indicator_iff hB).2 iB)).abs
        · exact integrable_finsetSum _ fun i _ =>
            (integrable_indicator_iff (meas_slab i hT)).2 (hs i)
        · intro x
          have hnn : ∀ i ∈ Finset.univ, 0 ≤ (slab i T).indicator (fun x => |F r x|) x :=
            fun i _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
          have key : ∀ i, x ∈ slab i T → |F r x| ≤
              ∑ i, (slab i T).indicator (fun x => |F r x|) x := by
            intro i hi
            refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ i))
            rw [Set.indicator_of_mem hi]
          dsimp only
          by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B
          · simpa [h1, h2] using Finset.sum_nonneg hnn
          · obtain ⟨i, hi⟩ := hAB x h1 h2
            simpa [h1, h2] using key i (hmem x (hAQ h1) i hi)
          · obtain ⟨i, hi⟩ := hBA x h2 h1
            simpa [h1, h2] using key i (hmem x (hBQ h2) i hi)
          · simpa [h1, h2] using Finset.sum_nonneg hnn
    _ = ∑ i, ∫ x in slab i T, |F r x| := by
        rw [integral_finsetSum _ fun i _ => (integrable_indicator_iff (meas_slab i hT)).2 (hs i)]
        exact Finset.sum_congr rfl fun i _ => integral_indicator (meas_slab i hT)
    _ ≤ ∑ i, C i * volume.real T := Finset.sum_le_sum fun i _ => (hC i T hT hT2).2
    _ = _ := by rw [Finset.sum_mul]

lemma tile {r : ℕ} (s : Finset ℕ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (f : (Fin r → ℝ) → ℝ)
    (hf : IntegrableOn f (Set.univ.pi fun _ => ⋃ i ∈ s, A i)) :
    ∑ l ∈ Fintype.piFinset (fun _ : Fin r => s), ∫ x in Set.univ.pi fun j => A (l j), f x =
      ∫ x in Set.univ.pi fun _ => ⋃ i ∈ s, A i, f x := by
  have hU : (Set.univ.pi fun _ : Fin r => ⋃ i ∈ s, A i) =
      ⋃ l ∈ Fintype.piFinset (fun _ : Fin r => s), Set.univ.pi fun j => A (l j) := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_iUnion, Fintype.mem_piFinset,
      exists_prop]
    constructor
    · intro h; choose l h1 h2 using h; exact ⟨l, h1, h2⟩
    · rintro ⟨l, h1, h2⟩ i; exact ⟨l i, h1 i, h2 i⟩
  rw [hU] at hf ⊢
  rw [integral_biUnion_finset]
  · intro l _; exact MeasurableSet.univ_pi fun j => hA _
  · intro l _ m _ hlm
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hlm
    refine Set.disjoint_left.2 fun x hx hy => ?_
    exact Set.disjoint_left.1 (hd _ _ hj) (hx j (Set.mem_univ j)) (hy j (Set.mem_univ j))
  · intro l hl
    exact hf.mono_set (Set.subset_biUnion_of_mem (u := fun l : Fin r → ℕ => Set.univ.pi fun j => A (l j)) hl)

lemma ne_one_of_lt {r n : ℕ} {l : Fin r → ℕ} (hl : l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n))
    {h : ℝ} (hh : 0 < h) (hn : (n : ℝ) * h = 1 - h / 2) (j : Fin r) :
    h ≤ (l j : ℝ) * h ∧ (l j : ℝ) * h ≤ 1 - h / 2 := by
  have h1 := Fintype.mem_piFinset.1 hl j
  rw [Finset.mem_Icc] at h1
  have h2 : (1:ℝ) ≤ l j := by exact_mod_cast h1.1
  have h3 : (l j : ℝ) ≤ n := by exact_mod_cast h1.2
  constructor
  · nlinarith
  · rw [← hn]; gcongr

lemma log_K {r n : ℕ} (hr : 1 ≤ r) {h : ℝ} (hdef : h = 2 / (2 * (n:ℝ) + 1)) :
    Real.log (K r n) = ∑ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
      F r (fun j => (l j : ℝ) * h) := by
  have hh : 0 < h := by rw [hdef]; positivity
  have hn : (n : ℝ) * h = 1 - h / 2 := by rw [hdef]; field_simp; ring
  have e : ∀ l : Fin r → ℕ, ∑ j : Fin r, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * (n : ℝ) + 1)) ^ 2
      = ∑ j, phi ((l j : ℝ) * h) := by
    intro l
    apply Finset.sum_congr rfl
    intro j _
    unfold phi
    congr 3
    rw [hdef]; field_simp
  unfold K
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro l _
    rw [e, F_eq]
  · intro l hl
    rw [e]
    have h1 := ne_one_of_lt hl hh hn ⟨0, hr⟩
    have h2 : 0 < phi ((l ⟨0, hr⟩ : ℝ) * h) := phi_pos (by linarith) (by linarith) (by linarith)
    exact (lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun j => phi ((l j : ℝ) * h))
      (fun i _ => phi_nonneg _) (Finset.mem_univ _))).ne'

lemma sandwich {r : ℕ} (hr : 2 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ,
    h = 2 / (2 * (n:ℝ) + 1) → |h ^ r * Real.log (K r n) - I r| ≤ C * h := by
  obtain ⟨C, hC0, hC⟩ := compare hr
  refine ⟨C * 3, by positivity, ?_⟩
  intro n hn1 h hdef
  have hh : 0 < h := by rw [hdef]; positivity
  have hn : (n : ℝ) * h = 1 - h / 2 := by rw [hdef]; field_simp; ring
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hh1 : h ≤ 2 / 3 := by nlinarith
  set T : Set ℝ := Set.Icc 0 h ∪ Set.Icc (1 - h) (1 + h) with hT
  have hTm : MeasurableSet T := measurableSet_Icc.union measurableSet_Icc
  have hTs : T ⊆ Set.Icc 0 2 := by
    rintro t (ht | ht)
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTv : volume.real T ≤ 3 * h := by
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Icc_of_le hh.le, Real.volume_real_Icc_of_le (by linarith)]
    linarith
  have hcube : (Set.Icc (0 : Fin r → ℝ) 1) = Set.univ.pi fun _ => Set.Icc 0 1 := by
    rw [Set.pi_univ_Icc]; rfl
  have hcQ : (Set.univ.pi fun _ : Fin r => Set.Icc (0:ℝ) 1) ⊆ Q r :=
    Set.pi_mono fun _ _ => Set.Icc_subset_Icc le_rfl (by norm_num)
  have hcm : MeasurableSet (Set.univ.pi fun _ : Fin r => Set.Icc (0:ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  -- the two families of cells
  set A : ℕ → Set ℝ := fun i => Set.Ioc (((i:ℝ) - 1) * h) ((i:ℝ) * h) with hA
  set B : ℕ → Set ℝ := fun i => Set.Ico ((i:ℝ) * h) (((i:ℝ) + 1) * h) with hB
  have hUA : ∀ t, t ∈ (⋃ i ∈ Finset.Icc 1 n, A i) ↔ 0 < t ∧ t ≤ n * h := by
    intro t
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, hA, Set.mem_Ioc]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩
      have h1' : (1:ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (i:ℝ) ≤ n := by exact_mod_cast h2
      exact ⟨lt_of_le_of_lt (mul_nonneg (by linarith) hh.le) h3, h4.trans (by gcongr)⟩
    · rintro ⟨h1, h2⟩
      have h3 : 0 < t / h := by positivity
      refine ⟨⌈t / h⌉₊, ⟨Nat.ceil_pos.2 h3, Nat.ceil_le.2 ((div_le_iff₀ hh).2 h2)⟩, ?_, ?_⟩
      · rw [← lt_div_iff₀ hh]; linarith [Nat.ceil_lt_add_one h3.le]
      · rw [← div_le_iff₀ hh]; exact Nat.le_ceil _
  have hUB : ∀ t, t ∈ (⋃ i ∈ Finset.Icc 1 n, B i) ↔ h ≤ t ∧ t < (n + 1) * h := by
    intro t
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, hB, Set.mem_Ico]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩
      have h1' : (1:ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (i:ℝ) ≤ n := by exact_mod_cast h2
      exact ⟨by nlinarith, h4.trans_le (by gcongr)⟩
    · rintro ⟨h1, h2⟩
      have h3 : 1 ≤ t / h := (one_le_div hh).2 h1
      have h4 := Nat.floor_le (zero_le_one.trans h3)
      refine ⟨⌊t / h⌋₊, ⟨(Nat.one_le_floor_iff _).2 h3, ?_⟩, ?_, ?_⟩
      · have : (⌊t / h⌋₊ : ℝ) < n + 1 := lt_of_le_of_lt h4 ((div_lt_iff₀ hh).2 h2)
        have : ⌊t / h⌋₊ < n + 1 := by exact_mod_cast this
        omega
      · rw [← le_div_iff₀ hh]; exact h4
      · rw [← div_lt_iff₀ hh]; exact Nat.lt_floor_add_one _
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t h1 h2 => hij ?_
    have h3 : ((i:ℝ) - 1) < j := lt_of_mul_lt_mul_right (h1.1.trans_le h2.2) hh.le
    have h4 : ((j:ℝ) - 1) < i := lt_of_mul_lt_mul_right (h2.1.trans_le h1.2) hh.le
    have h3' : (i:ℝ) < (j + 1 : ℕ) := by push_cast; linarith
    have h4' : (j:ℝ) < (i + 1 : ℕ) := by push_cast; linarith
    have := Nat.cast_lt.1 h3'
    have := Nat.cast_lt.1 h4'
    omega
  have hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t h1 h2 => hij ?_
    have h3 : (i:ℝ) < j + 1 := lt_of_mul_lt_mul_right (h1.1.trans_lt h2.2) hh.le
    have h4 : (j:ℝ) < i + 1 := lt_of_mul_lt_mul_right (h2.1.trans_lt h1.2) hh.le
    have h3' : i < j + 1 := by exact_mod_cast h3
    have h4' : j < i + 1 := by exact_mod_cast h4
    omega
  set UA : Set (Fin r → ℝ) := Set.univ.pi fun _ => ⋃ i ∈ Finset.Icc 1 n, A i with hUAd
  set UB : Set (Fin r → ℝ) := Set.univ.pi fun _ => ⋃ i ∈ Finset.Icc 1 n, B i with hUBd
  have hUAm : MeasurableSet UA := MeasurableSet.univ_pi fun _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioc
  have hUBm : MeasurableSet UB := MeasurableSet.univ_pi fun _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  have hUAQ : UA ⊆ Q r := Set.pi_mono fun _ _ t ht => by
    have := (hUA t).1 ht
    exact ⟨this.1.le, by linarith [this.2]⟩
  have hUBQ : UB ⊆ Q r := Set.pi_mono fun _ _ t ht => by
    have := (hUB t).1 ht
    exact ⟨by linarith [this.1], by nlinarith [this.2]⟩
  have cA := hC UA _ T hUAm hcm hTm hTs hUAQ hcQ
    (by
      intro x hx hx'
      exfalso; apply hx'
      intro j hj
      have := (hUA _).1 (hx j hj)
      exact ⟨this.1.le, by linarith [this.2]⟩)
    (by
      intro x hx hx'
      by_contra hcon
      push Not at hcon
      apply hx'
      intro j hj
      rw [hUA]
      have h1 := hx j hj
      have h2 := hcon j
      simp only [hT, Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at h2
      have h3 := h2.1 h1.1
      refine ⟨by linarith, ?_⟩
      by_contra h4
      push Not at h4
      have := h2.2 (by linarith)
      linarith [h1.2])
  have cB := hC UB _ T hUBm hcm hTm hTs hUBQ hcQ
    (by
      intro x hx hx'
      by_contra hcon
      push Not at hcon
      apply hx'
      intro j hj
      have h1 := (hUB _).1 (hx j hj)
      have h2 := hcon j
      simp only [hT, Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at h2
      refine ⟨by linarith, ?_⟩
      by_contra h4
      push Not at h4
      have := h2.2 (by linarith)
      nlinarith [h1.2])
    (by
      intro x hx hx'
      by_contra hcon
      push Not at hcon
      apply hx'
      intro j hj
      rw [hUB]
      have h1 := hx j hj
      have h2 := hcon j
      simp only [hT, Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at h2
      exact ⟨(h2.1 h1.1).le, by nlinarith [h1.2]⟩)
  rw [← hcube] at cA cB
  have hCT : C * volume.real T ≤ C * 3 * h := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTv hC0
  have tA := tile (r := r) (Finset.Icc 1 n) A (fun _ => measurableSet_Ioc) hAd (F r)
    ((int_Q hr).mono_set hUAQ)
  have tB := tile (r := r) (Finset.Icc 1 n) B (fun _ => measurableSet_Ico) hBd (F r)
    ((int_Q hr).mono_set hUBQ)
  let j0 : Fin r := ⟨0, by omega⟩
  have up : h ^ r * Real.log (K r n) ≤ ∫ x in UA, F r x := by
    rw [log_K (by omega) hdef, ← tA, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hl' := ne_one_of_lt hl hh hn
    have hsub : (Set.univ.pi fun j => A (l j)) ⊆ UA := by
      intro x hx j hj
      exact Set.mem_biUnion (Fintype.mem_piFinset.1 hl j) (hx j hj)
    have hv : volume.real (Set.univ.pi fun j => A (l j)) = h ^ r := by
      rw [measureReal_def, Real.volume_pi_Ioc_toReal (fun j => by nlinarith)]
      simp [sub_mul]
    rw [← hv, ← smul_eq_mul, ← setIntegral_const]
    have hfin : volume (Set.univ.pi fun j => A (l j)) ≠ ⊤ := by
      intro hbad
      rw [measureReal_def, hbad] at hv
      have : 0 < h ^ r := by positivity
      simp at hv; linarith
    apply setIntegral_mono_on (integrableOn_const hfin)
      ((int_Q hr).mono_set (hsub.trans hUAQ)) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    intro x hx
    rw [F_eq, F_eq]
    apply Real.log_le_log
    · have h2 : 0 < phi ((l j0 : ℝ) * h) :=
        phi_pos (by linarith [(hl' j0).1]) (by linarith [(hl' j0).2]) (by linarith [(hl' j0).2])
      exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun j => phi ((l j : ℝ) * h))
        (fun i _ => phi_nonneg _) (Finset.mem_univ j0))
    · apply Finset.sum_le_sum
      intro j _
      have h3 := hx j (Set.mem_univ j)
      simp only [hA, Set.mem_Ioc] at h3
      exact phi_anti (by nlinarith [(hl' j).1]) h3.2 (by linarith [(hl' j).2])
  have lo : ∫ x in UB, F r x ≤ h ^ r * Real.log (K r n) := by
    rw [log_K (by omega) hdef, ← tB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hl' := ne_one_of_lt hl hh hn
    have hsub : (Set.univ.pi fun j => B (l j)) ⊆ UB := by
      intro x hx j hj
      exact Set.mem_biUnion (Fintype.mem_piFinset.1 hl j) (hx j hj)
    have hv : volume.real (Set.univ.pi fun j => B (l j)) = h ^ r := by
      rw [measureReal_def, Real.volume_pi_Ico_toReal (fun j => by nlinarith)]
      simp [add_mul]
    rw [← hv, ← smul_eq_mul, ← setIntegral_const]
    have hfin : volume (Set.univ.pi fun j => B (l j)) ≠ ⊤ := by
      intro hbad
      rw [measureReal_def, hbad] at hv
      have : 0 < h ^ r := by positivity
      simp at hv; linarith
    apply setIntegral_mono_on_ae ((int_Q hr).mono_set (hsub.trans hUBQ)) (integrableOn_const hfin)
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    filter_upwards [ae_ne j0] with x h1 hx
    have hxQ := hUBQ (hsub hx) j0 (Set.mem_univ j0)
    rw [F_eq, F_eq]
    apply Real.log_le_log
    · exact lt_of_lt_of_le (phi_pos hxQ.1 hxQ.2 h1) (Finset.single_le_sum (f := fun j => phi (x j))
        (fun i _ => phi_nonneg _) (Finset.mem_univ j0))
    · apply Finset.sum_le_sum
      intro j _
      have h3 := hx j (Set.mem_univ j)
      simp only [hB, Set.mem_Ico] at h3
      exact phi_cell (by linarith [(hl' j).1]) h3.1 (by nlinarith [(hl' j).2])
  have e : I r = ∫ x in Set.Icc (0 : Fin r → ℝ) 1, F r x := rfl
  rw [e]
  rw [abs_le] at cA cB ⊢
  constructor
  · linarith [cB.1]
  · linarith [cA.2]

lemma cube_sub (r : ℕ) : (Set.Icc (0 : Fin r → ℝ) 1) ⊆ Q r := by
  intro x hx j _
  exact ⟨hx.1 j, (hx.2 j).trans (by norm_num)⟩

lemma I_pos {r : ℕ} (hr : 2 ≤ r) : 0 < I r := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨i⟩ : Nonempty (Fin r) := inferInstance
  obtain ⟨j, hj⟩ := exists_ne i
  have hiF := (int_Q hr).mono_set (cube_sub r)
  have hres : (volume : Measure (Fin r → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi fun _ => volume.restrict (Set.Icc (0:ℝ) 1) := by
    rw [volume_pi, ← Measure.restrict_pi_pi, Set.pi_univ_Icc]; rfl
  set g : Fin r → ℝ → ℝ := fun k => if k = i then (fun t => Real.log (phi t)) else fun _ => 1 with hg
  have hprod : ∀ x : Fin r → ℝ, ∏ k, g k (x k) = Real.log (phi (x i)) := by
    intro x
    rw [Finset.prod_eq_single i]
    · simp [hg]
    · intro k _ hk; simp [hg, hk]
    · simp
  have hi1 : IntegrableOn (fun x : Fin r → ℝ => Real.log (phi (x i))) (Set.Icc 0 1) := by
    unfold IntegrableOn
    rw [hres]
    simp_rw [← hprod]
    apply Integrable.fintype_prod
    intro k
    simp only [hg]; split_ifs
    · exact int_log_phi.mono_set (Set.Icc_subset_Icc le_rfl (by norm_num))
    · exact integrable_const _
  have hz : ∫ x in Set.Icc (0 : Fin r → ℝ) 1, Real.log (phi (x i)) = 0 := by
    rw [hres]
    simp_rw [← hprod]
    rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hg, if_true]
    exact integral_log_phi
  have hlt : ∀ᵐ x ∂((volume : Measure (Fin r → ℝ)).restrict (Set.Icc 0 1)),
      0 < F r x - Real.log (phi (x i)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (ae_ne i),
      ae_restrict_of_ae (ae_ne j)] with x hx h1 h2
    have p1 := phi_pos (hx.1 i) ((hx.2 i).trans (by norm_num)) h1
    have p2 := phi_pos (hx.1 j) ((hx.2 j).trans (by norm_num)) h2
    rw [F_eq, sub_pos]
    apply Real.log_lt_log p1
    calc phi (x i) < phi (x i) + phi (x j) := by linarith
      _ = ∑ k ∈ {i, j}, phi (x k) := by rw [Finset.sum_pair hj.symm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => phi_nonneg _
  have hnn : 0 ≤ᵐ[(volume : Measure (Fin r → ℝ)).restrict (Set.Icc 0 1)]
      fun x => F r x - Real.log (phi (x i)) := hlt.mono fun x hx => hx.le
  have h1 : ∫ x in Set.Icc (0 : Fin r → ℝ) 1, (F r x - Real.log (phi (x i))) = I r := by
    rw [integral_sub hiF hi1, hz, sub_zero]; rfl
  have h2 : 0 ≤ I r := h1 ▸ integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne h2 fun h3 => ?_
  rw [← h3, integral_eq_zero_iff_of_nonneg_ae hnn (hiF.sub hi1)] at h1
  have h4 : ∀ᵐ x ∂((volume : Measure (Fin r → ℝ)).restrict (Set.Icc 0 1)), False := by
    filter_upwards [h1, hlt] with x a b
    simp only [Pi.zero_apply] at a
    linarith
  rw [ae_iff] at h4
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at h4
  rw [Real.volume_Icc_pi] at h4
  simp at h4

lemma main_O {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ => Real.log (K r n) - I r * (n : ℝ) ^ r) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (r - 1)) := by
  obtain ⟨C, hC0, hC⟩ := sandwich hr
  refine IsBigO.of_bound (C * 2 ^ (r - 1) + I r * (r * 2 ^ (r - 1))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  set m : ℝ := n + 1 / 2 with hm
  have hm0 : 0 < m := by positivity
  have hmn : m ≤ 2 * n := by linarith
  have h1 := hC n hn m⁻¹ (by rw [hm]; field_simp)
  have hpow : m ^ r = m ^ (r - 1) * m := by rw [← pow_succ]; congr 1; omega
  have h2 : |Real.log (K r n) - I r * m ^ r| ≤ C * m ^ (r - 1) := by
    have e : Real.log (K r n) - I r * m ^ r = m ^ r * (m⁻¹ ^ r * Real.log (K r n) - I r) := by
      rw [mul_sub, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hm0.ne', one_pow]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < m ^ r)]
    calc _ ≤ m ^ r * (C * m⁻¹) := by gcongr
      _ = _ := by rw [hpow]; field_simp
  have h3 : |m ^ r - (n:ℝ) ^ r| ≤ r * m ^ (r - 1) := by
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    rw [abs_of_pos hm0, abs_of_nonneg (by positivity : (0:ℝ) ≤ n), max_eq_left (by linarith),
      show m - n = 1 / 2 by rw [hm]; ring]
    have : 0 ≤ (r:ℝ) * m ^ (r - 1) := by positivity
    rw [abs_of_pos (by norm_num)]
    nlinarith
  have h4 : m ^ (r - 1) ≤ 2 ^ (r - 1) * (n:ℝ) ^ (r - 1) := by
    rw [← mul_pow]; gcongr
  have hI := (I_pos hr).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) ^ (r - 1))]
  calc |Real.log (K r n) - I r * (n:ℝ) ^ r|
      = |(Real.log (K r n) - I r * m ^ r) + I r * (m ^ r - (n:ℝ) ^ r)| := by congr 1; ring
    _ ≤ C * m ^ (r - 1) + I r * (r * m ^ (r - 1)) := by
        refine (abs_add_le _ _).trans (add_le_add h2 ?_)
        rw [abs_mul, abs_of_nonneg hI]; gcongr
    _ = (C + I r * r) * m ^ (r - 1) := by ring
    _ ≤ (C + I r * r) * (2 ^ (r - 1) * (n:ℝ) ^ (r - 1)) := by gcongr
    _ = _ := by ring

end OMA.P_mo_258536_c2

open Filter Asymptotics MeasureTheory OMA.S_mo_258536_c2 OMA.P_mo_258536_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_258536_c2.main := by
  intro r hr
  have hr2 : 2 ≤ r := by omega
  have hO := main_O hr2
  refine ⟨(int_Q hr2).mono_set (cube_sub r), I_pos hr2, ?_, hO⟩
  have h1 : (fun n : ℕ => (n : ℝ) ^ (r - 1)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ r) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show r - 1 < r by omega)).comp_tendsto
      tendsto_natCast_atTop_atTop
  exact (hO.trans_isLittleO h1).trans_isBigO (isBigO_self_const_mul (I_pos hr2).ne' _ _)
