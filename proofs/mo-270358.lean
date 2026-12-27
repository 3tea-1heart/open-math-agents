import OMAStatements.S_mo_270358

namespace OMA.S_mo_270358.W250

open Set MeasureTheory

def W (w : Window) : Set ℝ := Icc w.left w.right

theorem fin_vol (c : Window) (s : Set ℝ) : volume (W c ∩ s) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [W, Real.volume_Icc]) (measure_mono inter_subset_left)

theorem meas_U (L : List Window) : MeasurableSet (⋃ w ∈ L, W w) :=
  MeasurableSet.biUnion L.finite_toSet.countable fun _ _ => measurableSet_Icc

theorem ul (L : List Window) : ∀ c, unionLength L c = volume.real (W c ∩ ⋃ w ∈ L, W w) := by
  induction L with
  | nil => intro c; simp [unionLength]
  | cons u rest ih =>
    intro c
    have hm : W (meet c u) = W c ∩ W u := by simp [W, meet, Set.Icc_inter_Icc]
    have key := measureReal_union_add_inter (μ := volume) (s := W c ∩ W u)
      (t := W c ∩ ⋃ w ∈ rest, W w) (measurableSet_Icc.inter (meas_U rest))
      (fin_vol c _) (fin_vol c _)
    rw [show (W c ∩ W u) ∩ (W c ∩ ⋃ w ∈ rest, W w) = W (meet c u) ∩ ⋃ w ∈ rest, W w by
      rw [hm]; ext x; simp; tauto,
      show W c ∩ W u = W (meet c u) from hm.symm] at key
    rw [show volume.real (W (meet c u)) = max ((meet c u).right - (meet c u).left) 0 by
      simp [W, Real.volume_real_Icc]] at key
    simp only [unionLength, ih c, ih (meet c u), show W c ∩ ⋃ w ∈ u :: rest, W w =
      W (meet c u) ∪ (W c ∩ ⋃ w ∈ rest, W w) by rw [hm]; ext x; simp; tauto]
    linarith

theorem pulse_full (p z : ℝ) (hp : 0 < p) : pulse p p z :=
  ⟨⌊z / p⌋, (le_div_iff₀ hp).mp (Int.floor_le _),
    by linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (z / p))]⟩

theorem win_p (w p R : ℝ) (hp : 0 < p) (v : Window) (hv : v ∈ windows w p R)
    (z : ℝ) (hz : z ∈ W v) : pulse w p z := by
  unfold windows at hv; split_ifs at hv with h
  · subst h; exact pulse_full w z hp
  · simp at hv; obtain ⟨i, _, rfl⟩ := hv; exact ⟨i, by exact_mod_cast hz.1, by exact_mod_cast hz.2.trans (min_le_right _ _)⟩

theorem cover (w p R s t : ℝ) (hwp : w ≤ p) (hp : 0 < p) (hs : 0 ≤ s)
    (hst : s ≤ t) (htR : t ≤ R) (h : ∀ z ∈ Icc s t, pulse w p z) :
    ∃ u ∈ windows w p R, u.left ≤ s ∧ t ≤ u.right := by
  by_cases hE : w = p
  · exact ⟨⟨0, R⟩, by simp [windows, hE], hs, htR⟩
  have hlt : w < p := lt_of_le_of_ne hwp hE
  obtain ⟨j, hj1, hj2⟩ := h s ⟨le_rfl, hst⟩
  have ht : t ≤ j * p + w := by
    by_contra! hc
    let q := min t ((j * p + w + (j + 1) * p) / 2)
    obtain ⟨i, hi1, hi2⟩ := h q ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
    have hq1 : j * p + w < q := lt_min hc (by linarith)
    have hq2 : q < (j + 1) * p := (min_le_right _ _).trans_lt (by linarith)
    have : i < j + 1 := by exact_mod_cast (by push_cast; nlinarith : (i : ℝ) < (j + 1 : ℤ))
    have : j < i := by exact_mod_cast (by nlinarith : (j : ℝ) < i)
    omega
  have hj0 : 0 ≤ j := by
    have : (0 : ℤ) < j + 1 := by exact_mod_cast (by push_cast; nlinarith : (0 : ℝ) < (j + 1 : ℤ))
    omega
  have hje : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj0
  refine ⟨⟨j.toNat * p, min R (j.toNat * p + w)⟩, ?_, ?_, ?_⟩
  · simp only [windows, hE, if_false, List.mem_map, List.mem_range]
    refine ⟨j.toNat, ?_, rfl⟩
    have := Nat.le_floor ((le_div_iff₀ hp).mpr (by rw [hje]; linarith : (j.toNat : ℝ) * p ≤ R))
    omega
  · rw [hje]; exact hj1
  · rw [hje]; exact le_min htR ht

theorem mem_ph (K r : ℝ) (u v : Window) : r ∈ W (phases K u v) ↔
    u.left + K ≤ u.right ∧ v.left + K ≤ v.right ∧ u.left - v.right + K ≤ r ∧
      r ≤ u.right - v.left - K := by
  unfold phases; split_ifs with h
  · simp [W, h]
  · simp only [W, mem_Icc]
    exact ⟨fun ⟨a, b⟩ => by linarith, fun ⟨a, b, _⟩ => absurd ⟨a, b⟩ h⟩

theorem fav_eq (k a b T S : ℝ) (hT : 0 < T) (hS : 0 < S) (haT : a ≤ T) (hbS : b ≤ S) :
    favourable k a b T S = W ⟨0, T⟩ ∩ ⋃ w ∈ ((windows a T (2 * T)).flatMap fun u =>
      (windows b S T).map fun v => phases (max k 0) u v), W w := by
  ext r
  simp only [favourable, mem_ofPred_eq, mem_inter_iff, mem_iUnion, List.mem_flatMap,
    List.mem_map, exists_prop]
  constructor
  · rintro ⟨hr, x, y, hx, hxy, hyT, hk, h⟩
    refine ⟨hr, ?_⟩
    obtain ⟨u, hu, hu1, hu2⟩ := cover a T (2 * T) (x + r) (y + r) haT hT
      (by linarith [hr.1]) (by linarith) (by linarith [hr.2])
      fun z hz => by simpa using (h (z - r) ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
    obtain ⟨v, hv, hv1, hv2⟩ := cover b S T x y hbS hS hx hxy hyT fun z hz => (h z hz).2
    refine ⟨phases (max k 0) u v, ⟨u, hu, v, hv, rfl⟩, (mem_ph _ _ _ _).2 ?_⟩
    have := max_le hk (sub_nonneg.mpr hxy)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hr, _, ⟨u, hu, v, hv, rfl⟩, hw⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_ph _ _ _ _).1 hw
    obtain ⟨hv0, hvT⟩ : 0 ≤ v.left ∧ v.right ≤ T := by
      unfold windows at hv; split_ifs at hv <;> simp at hv
      · subst hv; exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨_, _, rfl⟩ := hv; exact ⟨by positivity, min_le_left _ _⟩
    have hK : max (u.left - r) v.left ≤ min (u.right - r) v.right - max k 0 :=
      max_le (le_sub_iff_add_le.2 (le_min (by linarith) (by linarith)))
        (le_sub_iff_add_le.2 (le_min (by linarith) (by linarith)))
    exact ⟨hr, max (u.left - r) v.left, min (u.right - r) v.right,
      le_trans hv0 (le_max_right _ _), by linarith [le_max_right k 0],
      le_trans (min_le_right _ _) hvT, by linarith [le_max_left k 0],
      fun z ⟨hz1, hz2⟩ => ⟨win_p a T (2 * T) hT u hu (z + r)
        ⟨by linarith [le_max_left (u.left - r) v.left], by linarith [min_le_left (u.right - r) v.right]⟩,
        win_p b S T hS v hv z ⟨le_trans (le_max_right _ _) hz1, le_trans hz2 (min_le_right _ _)⟩⟩⟩

theorem lit (w p : ℝ) (hp : 0 < p) (hw : 0 ≤ w) (hwp : w ≤ p) :
    (∃ f : ℝ → Prop, literalPulse w p f) ↔ w = p := by
  constructor
  · rintro ⟨f, hper, hf⟩
    have h0 := (hf 0 ⟨le_rfl, hp.le⟩).2 ⟨le_rfl, hw⟩
    have hp' : f p := by rw [show p = 0 + p by ring, hper 0]; exact h0
    have := ((hf p ⟨hp.le, le_rfl⟩).1 hp').2
    linarith
  · rintro rfl; exact ⟨fun _ => True, fun _ => rfl, fun _ h => by simp [h]⟩

end OMA.S_mo_270358.W250

open OMA.S_mo_270358 OMA.S_mo_270358.W250 in
theorem OMA.solution : type_of% @OMA.S_mo_270358.main := by
  intro k a b T S hT hS ha haT hb hbS
  refine ⟨?_, lit a T hT ha haT, lit b S hS hb hbS⟩
  rw [fav_eq k a b T S hT hS haT hbS, overlapProbability, ul]
