import OMAReductions.R_minimal_lattice_length_six_crossing_knots_R1

-- Step minimal-lattice-length-six-crossing-knots.R1.H1
-- Credit: @PythonProgrammer77

namespace MinimalLatticeLengthening

open OMA.S_minimal_lattice_length_six_crossing_knots

/-! ### Part 1: Transitivity of `AmbientIsotopic` and conjugation by homeomorphisms -/

lemma ambientIsotopic_trans {A B C : Set (Fin 3 → ℝ)}
    (h1 : AmbientIsotopic A B) (h2 : AmbientIsotopic B C) :
    AmbientIsotopic A C := by
  rcases h1 with ⟨f, hf_cont, hf0, hf1⟩
  rcases h2 with ⟨g, hg_cont, hg0, hg1⟩
  refine ⟨fun t => (f t).trans (g t), ?_, ?_, ?_⟩
  · have hpair : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => (p.1, f p.1 p.2)) :=
      continuous_fst.prodMk hf_cont
    exact hg_cont.comp hpair
  · ext x
    simp [hf0, hg0]
  · change (g 1 ∘ f 1) '' A = C
    rw [Set.image_comp, hf1, hg1]

lemma ambientIsotopic_conj {A B : Set (Fin 3 → ℝ)} (Φ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ))
    (h : AmbientIsotopic (Φ '' A) (Φ '' B)) : AmbientIsotopic A B := by
  rcases h with ⟨g, hg_cont, hg0, hg1⟩
  refine ⟨fun t => Φ.trans ((g t).trans Φ.symm), ?_, ?_, ?_⟩
  · have h1 : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => (p.1, Φ p.2)) :=
      continuous_fst.prodMk (Φ.continuous.comp continuous_snd)
    exact Φ.symm.continuous.comp (hg_cont.comp h1)
  · ext x
    simp [hg0]
  · ext y
    simp only [Set.mem_image, Homeomorph.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : g 1 (Φ x) ∈ Φ '' B := by
        rw [← hg1]
        exact ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
      rcases hmem with ⟨b, hb, hbeq⟩
      rw [← hbeq, Φ.symm_apply_apply]
      exact hb
    · intro hy
      have hmem : Φ y ∈ g 1 '' (Φ '' A) := by
        rw [hg1]
        exact ⟨y, hy, rfl⟩
      rcases hmem with ⟨z, ⟨x, hx, rfl⟩, hzeq⟩
      refine ⟨x, hx, ?_⟩
      rw [hzeq, Φ.symm_apply_apply]

/-! ### Part 2: 2D piecewise-linear radial homeomorphism collapsing the U-turn onto the edge -/

/-- Radius of the U-turn along the ray through `(u, v)` with `u > 0`,
in shifted coordinates `(u, v) = (x + 1/4, y - 1/2)`. -/
noncomputable def radB (u v : ℝ) : ℝ :=
  (max (4 / 5 : ℝ) (2 * |v| / u))⁻¹

/-- Interpolated radius at time `s ∈ [0, 1]`. -/
noncomputable def radC (s u v : ℝ) : ℝ :=
  (1 - s) * radB u v + s * (1 / 4 : ℝ)

/-- Piecewise-linear 1D map on `[0, 9/4]` fixing `0` and `9/4` and sending `α ↦ β`. -/
noncomputable def plMap (α β u : ℝ) : ℝ :=
  (β / α) * min u α + ((9 / 4 - β) / (9 / 4 - α)) * max (u - α) 0

/-- 2D radial warp (`flag = false` maps U-turn to segment, `flag = true` is its exact inverse). -/
noncomputable def warp2D (flag : Bool) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < p.1 ∧ p.1 < 9 / 4 ∧ |p.2| < 2 * p.1 then
    let b := radB p.1 p.2
    let c := radC s p.1 p.2
    let α := if flag then c else b
    let β := if flag then b else c
    let r := plMap α β p.1 / p.1
    (r * p.1, r * p.2)
  else
    p

lemma radB_pos {u v : ℝ} : 0 < radB u v := by
  unfold radB
  have hmax : (0 : ℝ) < max (4 / 5 : ℝ) (2 * |v| / u) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact inv_pos.mpr hmax

lemma radB_le {u v : ℝ} : radB u v ≤ 5 / 4 := by
  unfold radB
  have h45 : (4 / 5 : ℝ) ≤ max (4 / 5 : ℝ) (2 * |v| / u) := le_max_left _ _
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) h45
  linarith

lemma radB_ge {u v : ℝ} (hu : 0 < u) (hv : |v| ≤ 2 * u) : (1 / 4 : ℝ) ≤ radB u v := by
  unfold radB
  have h1 : 2 * |v| / u ≤ 4 := by
    rw [div_le_iff₀ hu]
    linarith
  have hmax : max (4 / 5 : ℝ) (2 * |v| / u) ≤ 4 := max_le (by norm_num) h1
  have hpos : (0 : ℝ) < max (4 / 5 : ℝ) (2 * |v| / u) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hinv := inv_anti₀ hpos hmax
  linarith

lemma radB_eq_quarter_of_bdry {u v : ℝ} (hu : 0 < u) (hv : |v| = 2 * u) : radB u v = 1 / 4 := by
  unfold radB
  have h1 : 2 * |v| / u = 4 := by
    rw [hv]; field_simp [hu.ne']; ring
  rw [h1, max_eq_right (by norm_num : (4 / 5 : ℝ) ≤ 4)]
  norm_num

lemma radB_scale {r u v : ℝ} (hr : 0 < r) : radB (r * u) (r * v) = radB u v := by
  unfold radB
  congr 2
  rw [abs_mul, abs_of_pos hr]
  have hne : r ≠ 0 := hr.ne'
  by_cases hu : u = 0
  · subst hu; simp
  · field_simp [hne, hu]

lemma radC_bounds {s u v : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 < u) (hv : |v| ≤ 2 * u) :
    (1 / 4 : ℝ) ≤ radC s u v ∧ radC s u v ≤ 5 / 4 := by
  unfold radC
  have hb1 : (1 / 4 : ℝ) ≤ radB u v := radB_ge hu hv
  have hb2 : radB u v ≤ 5 / 4 := radB_le
  constructor <;> nlinarith

lemma radC_scale {s r u v : ℝ} (hr : 0 < r) : radC s (r * u) (r * v) = radC s u v := by
  unfold radC
  rw [radB_scale hr]

lemma plMap_le_alpha {α β u : ℝ} (hu : u ≤ α) : plMap α β u = (β / α) * u := by
  unfold plMap
  rw [min_eq_left hu, max_eq_right (by linarith : u - α ≤ 0), mul_zero, add_zero]

lemma plMap_ge_alpha {α β u : ℝ} (hα : α ≠ 0) (hu : α ≤ u) :
    plMap α β u = β + ((9 / 4 - β) / (9 / 4 - α)) * (u - α) := by
  unfold plMap
  rw [min_eq_right hu, max_eq_left (by linarith : 0 ≤ u - α), div_mul_cancel₀ _ hα]

lemma plMap_self {α u : ℝ} (hα0 : 0 < α) (hαR : α < 9 / 4) : plMap α α u = u := by
  by_cases hu : u ≤ α
  · rw [plMap_le_alpha hu, div_self hα0.ne', one_mul]
  · push Not at hu
    rw [plMap_ge_alpha hα0.ne' hu.le, div_self (by linarith : (9 / 4 : ℝ) - α ≠ 0), one_mul]
    ring

lemma plMap_at_top {α β : ℝ} (hα0 : 0 < α) (hαR : α < 9 / 4) : plMap α β (9 / 4) = 9 / 4 := by
  rw [plMap_ge_alpha hα0.ne' hαR.le, div_mul_cancel₀ _ (by linarith : (9 / 4 : ℝ) - α ≠ 0)]
  ring

lemma plMap_range {α β u : ℝ} (hα0 : 0 < α) (hαR : α < 9 / 4) (hβ0 : 0 < β) (hβR : β < 9 / 4)
    (hu0 : 0 < u) (huR : u < 9 / 4) : 0 < plMap α β u ∧ plMap α β u < 9 / 4 := by
  by_cases hu : u ≤ α
  · rw [plMap_le_alpha hu]
    constructor
    · positivity
    · have hle : (β / α) * u ≤ β := by
        calc (β / α) * u ≤ (β / α) * α := mul_le_mul_of_nonneg_left hu (by positivity)
          _ = β := div_mul_cancel₀ _ hα0.ne'
      linarith
  · push Not at hu
    rw [plMap_ge_alpha hα0.ne' hu.le]
    have hslope : 0 < (9 / 4 - β) / (9 / 4 - α) := div_pos (by linarith) (by linarith)
    constructor
    · nlinarith
    · have hlt : ((9 / 4 - β) / (9 / 4 - α)) * (u - α) < ((9 / 4 - β) / (9 / 4 - α)) * (9 / 4 - α) :=
        mul_lt_mul_of_pos_left (by linarith) hslope
      rw [div_mul_cancel₀ _ (by linarith : (9 / 4 : ℝ) - α ≠ 0)] at hlt
      linarith

lemma plMap_inv {α β u : ℝ} (hα0 : 0 < α) (hαR : α < 9 / 4) (hβ0 : 0 < β) (hβR : β < 9 / 4) :
    plMap β α (plMap α β u) = u := by
  by_cases hu : u ≤ α
  · rw [plMap_le_alpha hu]
    have hle : (β / α) * u ≤ β := by
      calc (β / α) * u ≤ (β / α) * α := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = β := div_mul_cancel₀ _ hα0.ne'
    rw [plMap_le_alpha hle]
    field_simp [hα0.ne', hβ0.ne']
  · push Not at hu
    rw [plMap_ge_alpha hα0.ne' hu.le]
    have hslope : 0 < (9 / 4 - β) / (9 / 4 - α) := div_pos (by linarith) (by linarith)
    have hge : β ≤ β + ((9 / 4 - β) / (9 / 4 - α)) * (u - α) := by nlinarith
    rw [plMap_ge_alpha hβ0.ne' hge]
    have hne1 : (9 / 4 : ℝ) - α ≠ 0 := by linarith
    have hne2 : (9 / 4 : ℝ) - β ≠ 0 := by linarith
    rw [add_sub_cancel_left, ← mul_assoc, div_mul_div_comm, mul_comm (9 / 4 - α),
      div_self (mul_ne_zero hne2 hne1), one_mul]
    ring

lemma plMap_le_five_mul {α β u : ℝ} (hα1 : 1 / 4 ≤ α) (hα2 : α ≤ 5 / 4)
    (hβ1 : 1 / 4 ≤ β) (hβ2 : β ≤ 5 / 4) (hu : 0 ≤ u) :
    plMap α β u ≤ 5 * u := by
  have hba : β / α ≤ 5 := by
    rw [div_le_iff₀ (by linarith : 0 < α)]; linarith
  have hslope : (9 / 4 - β) / (9 / 4 - α) ≤ 5 := by
    rw [div_le_iff₀ (by linarith : 0 < 9 / 4 - α)]; linarith
  by_cases h : u ≤ α
  · rw [plMap_le_alpha h]
    exact mul_le_mul_of_nonneg_right hba hu
  · push Not at h
    rw [plMap_ge_alpha (by linarith) h.le]
    have h1 : β ≤ 5 * α := by linarith
    have h2 : ((9 / 4 - β) / (9 / 4 - α)) * (u - α) ≤ 5 * (u - α) :=
      mul_le_mul_of_nonneg_right hslope (by linarith)
    linarith

lemma warp2D_inv (flag : Bool) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : ℝ × ℝ) :
    warp2D (!flag) s (warp2D flag s p) = p := by
  rcases p with ⟨u, v⟩
  by_cases h : 0 < u ∧ u < 9 / 4 ∧ |v| < 2 * u
  · obtain ⟨hu0, huR, hv⟩ := h
    have hb1 : (1 / 4 : ℝ) ≤ radB u v := radB_ge hu0 hv.le
    have hb2 : radB u v ≤ 5 / 4 := radB_le
    have hc := radC_bounds hs0 hs1 hu0 hv.le
    let α := if flag then radC s u v else radB u v
    let β := if flag then radB u v else radC s u v
    have hα0 : 0 < α := by dsimp only [α]; split_ifs <;> linarith
    have hαR : α < 9 / 4 := by dsimp only [α]; split_ifs <;> linarith
    have hβ0 : 0 < β := by dsimp only [β]; split_ifs <;> linarith
    have hβR : β < 9 / 4 := by dsimp only [β]; split_ifs <;> linarith
    have hrng := plMap_range hα0 hαR hβ0 hβR hu0 huR
    let r := plMap α β u / u
    have hr_pos : 0 < r := div_pos hrng.1 hu0
    have hru : r * u = plMap α β u := div_mul_cancel₀ _ hu0.ne'
    have h' : 0 < r * u ∧ r * u < 9 / 4 ∧ |r * v| < 2 * (r * u) := by
      refine ⟨by rw [hru]; exact hrng.1, by rw [hru]; exact hrng.2, ?_⟩
      rw [abs_mul, abs_of_pos hr_pos]
      nlinarith
    have hw1 : warp2D flag s (u, v) = (r * u, r * v) := by
      unfold warp2D; rw [if_pos ⟨hu0, huR, hv⟩]
    rw [hw1]
    unfold warp2D
    rw [if_pos h']
    dsimp only
    rw [radB_scale hr_pos, radC_scale hr_pos]
    have hα' : (if (!flag) = true then radC s u v else radB u v) = β := by
      cases flag <;> rfl
    have hβ' : (if (!flag) = true then radB u v else radC s u v) = α := by
      cases flag <;> rfl
    rw [hα', hβ', hru, plMap_inv hα0 hαR hβ0 hβR]
    ext
    · dsimp only
      exact div_mul_cancel₀ u hrng.1.ne'
    · dsimp only
      have heq : u / plMap α β u * (r * v) = (u / plMap α β u * r) * v := by ring
      rw [heq]
      have h1 : u / plMap α β u * r = 1 := by
        dsimp only [r]
        field_simp [hu0.ne', hrng.1.ne']
      rw [h1, one_mul]
  · have hw1 : warp2D flag s (u, v) = (u, v) := by unfold warp2D; rw [if_neg h]
    rw [hw1]; unfold warp2D; rw [if_neg h]

lemma warp2D_zero (flag : Bool) (p : ℝ × ℝ) : warp2D flag 0 p = p := by
  rcases p with ⟨u, v⟩
  unfold warp2D
  by_cases h : 0 < u ∧ u < 9 / 4 ∧ |v| < 2 * u
  · rw [if_pos h]
    obtain ⟨hu0, _, hv⟩ := h
    have hc : radC 0 u v = radB u v := by unfold radC; ring
    have hb1 : (1 / 4 : ℝ) ≤ radB u v := radB_ge hu0 hv.le
    have hb2 : radB u v ≤ 5 / 4 := radB_le
    dsimp only
    rw [hc]
    have hif : (if flag = true then radB u v else radB u v) = radB u v := by cases flag <;> rfl
    rw [hif, plMap_self (by linarith) (by linarith), div_self hu0.ne', one_mul, one_mul]
  · rw [if_neg h]

lemma warp2D_continuousOn (flag : Bool) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => warp2D flag q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro q hq
  rcases q with ⟨s₀, ⟨u₀, v₀⟩⟩
  have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := hq.1
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q =>
    let b := radB q.2.1 q.2.2
    let c := radC q.1 q.2.1 q.2.2
    let α := if flag then c else b
    let β := if flag then b else c
    let r := plMap α β q.2.1 / q.2.1
    (r * q.2.1, r * q.2.2)
  have hF_cont : ∀ s u v, 0 < u → |v| ≤ 2 * u → s ∈ Set.Icc (0 : ℝ) 1 →
      ContinuousAt F (s, (u, v)) := by
    intro s u v hu hv hs
    have hradB_cont : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => radB q.2.1 q.2.2) (s, (u, v)) := by
      unfold radB
      have hne : max (4 / 5 : ℝ) (2 * |v| / u) ≠ 0 :=
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (le_max_left _ _)).ne'
      refine ContinuousAt.inv₀ ?_ hne
      refine continuousAt_const.max ?_
      exact (continuousAt_const.mul (continuous_abs.continuousAt.comp
        (continuous_snd.comp continuous_snd).continuousAt)).div
        (continuous_fst.comp continuous_snd).continuousAt hu.ne'
    have hradC_cont : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => radC q.1 q.2.1 q.2.2) (s, (u, v)) := by
      unfold radC
      exact ((continuousAt_const.sub continuous_fst.continuousAt).mul hradB_cont).add
        (continuous_fst.continuousAt.mul continuousAt_const)
    have hα_cont : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
        if flag then radC q.1 q.2.1 q.2.2 else radB q.2.1 q.2.2) (s, (u, v)) := by
      cases flag <;> simpa using (by first | exact hradC_cont | exact hradB_cont)
    have hβ_cont : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
        if flag then radB q.2.1 q.2.2 else radC q.1 q.2.1 q.2.2) (s, (u, v)) := by
      cases flag <;> simpa using (by first | exact hradC_cont | exact hradB_cont)
    have hb1 : (1 / 4 : ℝ) ≤ radB u v := radB_ge hu hv
    have hb2 : radB u v ≤ 5 / 4 := radB_le
    have hc := radC_bounds hs.1 hs.2 hu hv
    have hα0 : (if flag then radC s u v else radB u v) ≠ 0 := by
      cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    have hαR : (9 / 4 : ℝ) - (if flag then radC s u v else radB u v) ≠ 0 := by
      cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    have hpl_cont : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
        plMap (if flag then radC q.1 q.2.1 q.2.2 else radB q.2.1 q.2.2)
              (if flag then radB q.2.1 q.2.2 else radC q.1 q.2.1 q.2.2) q.2.1) (s, (u, v)) := by
      unfold plMap
      refine ((hβ_cont.div hα_cont hα0).mul
        ((continuous_fst.comp continuous_snd).continuousAt.min hα_cont)).add ?_
      exact ((continuousAt_const.sub hβ_cont).div (continuousAt_const.sub hα_cont) hαR).mul
        (((continuous_fst.comp continuous_snd).continuousAt.sub hα_cont).max continuousAt_const)
    have hr_cont : ContinuousAt (fun q : ℝ × (ℝ × ℝ) =>
        plMap (if flag then radC q.1 q.2.1 q.2.2 else radB q.2.1 q.2.2)
              (if flag then radB q.2.1 q.2.2 else radC q.1 q.2.1 q.2.2) q.2.1 / q.2.1) (s, (u, v)) :=
      hpl_cont.div (continuous_fst.comp continuous_snd).continuousAt hu.ne'
    exact (hr_cont.mul (continuous_fst.comp continuous_snd).continuousAt).prodMk
      (hr_cont.mul (continuous_snd.comp continuous_snd).continuousAt)
  -- Case split on location of (u₀, v₀)
  by_cases hIn : 0 < u₀ ∧ u₀ < 9 / 4 ∧ |v₀| < 2 * u₀
  · have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | 0 < q.2.1 ∧ q.2.1 < 9 / 4 ∧ |q.2.2| < 2 * q.2.1} := by
      refine (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter ?_
      exact (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
          (continuous_const.mul (continuous_fst.comp continuous_snd)))
    have hmem : (s₀, (u₀, v₀)) ∈ {q : ℝ × (ℝ × ℝ) | 0 < q.2.1 ∧ q.2.1 < 9 / 4 ∧ |q.2.2| < 2 * q.2.1} := hIn
    have heq : (fun q : ℝ × (ℝ × ℝ) => warp2D flag q.1 q.2) =ᶠ[nhds (s₀, (u₀, v₀))] F := by
      filter_upwards [hopen.mem_nhds hmem] with q hq'
      unfold warp2D; rw [if_pos hq']
    exact ((hF_cont s₀ u₀ v₀ hIn.1 hIn.2.2.le hs₀).congr heq.symm).continuousWithinAt
  · by_cases hOut : u₀ < 0 ∨ 9 / 4 < u₀ ∨ 2 * u₀ < |v₀|
    · have hopen : IsOpen {q : ℝ × (ℝ × ℝ) | q.2.1 < 0 ∨ 9 / 4 < q.2.1 ∨ 2 * q.2.1 < |q.2.2|} :=
        (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).union
          ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).union
            (isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_snd))
              (continuous_abs.comp (continuous_snd.comp continuous_snd))))
      have heq : (fun q : ℝ × (ℝ × ℝ) => warp2D flag q.1 q.2) =ᶠ[nhds (s₀, (u₀, v₀))] Prod.snd := by
        filter_upwards [hopen.mem_nhds hOut] with q hq'
        unfold warp2D
        rw [if_neg]
        intro hbad
        rcases hq' with h1 | h2 | h3 <;> linarith
      exact (continuous_snd.continuousAt.congr heq.symm).continuousWithinAt
    · -- Boundary points: 0 ≤ u₀ ≤ 9/4 and |v₀| ≤ 2 * u₀, and not strictly inside
      push Not at hOut
      obtain ⟨hu0_ge, hu0_le, hv0_le⟩ := hOut
      rcases hu0_ge.eq_or_lt with hu0_eq | hu0_pos
      · -- Origin: u₀ = 0, v₀ = 0! Use squeeze bound ‖warp2D flag s p‖ ≤ 5 * ‖p‖!
        have hv0_eq : v₀ = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg v₀))
        subst hu0_eq; subst hv0_eq
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε / 5, by linarith, fun q hqS hqdist => ?_⟩
        rcases q with ⟨s, ⟨u, v⟩⟩
        have hdist_p : ‖(u, v)‖ < ε / 5 := by
          have h1 : dist (u, v) (0, 0) ≤ dist (s, (u, v)) (s₀, (0, 0)) := le_max_right _ _
          have h2 : dist (u, v) (0, 0) = ‖(u, v)‖ := by
            change dist (u, v) (0 : ℝ × ℝ) = ‖(u, v)‖
            rw [dist_zero_right]
          linarith
        have h0val : warp2D flag s₀ (0, 0) = (0, 0) := by
          unfold warp2D; rw [if_neg]; intro hbad; linarith
        rw [h0val]
        change dist (warp2D flag s (u, v)) (0 : ℝ × ℝ) < ε
        rw [dist_zero_right]
        have hbound : ‖warp2D flag s (u, v)‖ ≤ 5 * ‖(u, v)‖ := by
          unfold warp2D
          by_cases hcond : 0 < u ∧ u < 9 / 4 ∧ |v| < 2 * u
          · rw [if_pos hcond]
            obtain ⟨hu, huR, hv⟩ := hcond
            have hb1 : (1 / 4 : ℝ) ≤ radB u v := radB_ge hu hv.le
            have hb2 : radB u v ≤ 5 / 4 := radB_le
            have hc := radC_bounds hqS.1.1 hqS.1.2 hu hv.le
            let α := if flag then radC s u v else radB u v
            let β := if flag then radB u v else radC s u v
            have hα1 : (1 / 4 : ℝ) ≤ α := by dsimp only [α]; split_ifs <;> linarith
            have hα2 : α ≤ 5 / 4 := by dsimp only [α]; split_ifs <;> linarith
            have hβ1 : (1 / 4 : ℝ) ≤ β := by dsimp only [β]; split_ifs <;> linarith
            have hβ2 : β ≤ 5 / 4 := by dsimp only [β]; split_ifs <;> linarith
            have hrng := plMap_range (α := α) (β := β) (by linarith) (by linarith) (by linarith) (by linarith) hu huR
            have hle5 := plMap_le_five_mul hα1 hα2 hβ1 hβ2 hu.le
            have hr_le : plMap α β u / u ≤ 5 := (div_le_iff₀ hu).mpr hle5
            have hr_nn : 0 ≤ plMap α β u / u := div_nonneg hrng.1.le hu.le
            let r := plMap α β u / u
            change ‖(r * u, r * v)‖ ≤ 5 * ‖(u, v)‖
            have hsmul : (r * u, r * v) = r • (u, v) := rfl
            rw [hsmul, norm_smul, Real.norm_of_nonneg hr_nn]
            exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
          · rw [if_neg hcond]
            linarith [norm_nonneg (u, v)]
        linarith
      · -- Boundary with u₀ > 0: either u₀ = 9/4 or |v₀| = 2 * u₀. Both F and Prod.snd agree here!
        have hagree : F (s₀, (u₀, v₀)) = (u₀, v₀) := by
          have hbdry : u₀ = 9 / 4 ∨ |v₀| = 2 * u₀ := by
            by_contra hne
            push Not at hne
            exact hIn ⟨hu0_pos, lt_of_le_of_ne hu0_le hne.1, lt_of_le_of_ne hv0_le hne.2⟩
          dsimp only [F]
          rcases hbdry with hu_top | hv_side
          · subst hu_top
            have hb1 : (1 / 4 : ℝ) ≤ radB (9 / 4) v₀ := radB_ge (by norm_num) hv0_le
            have hb2 : radB (9 / 4) v₀ ≤ 5 / 4 := radB_le
            have hc := radC_bounds hs₀.1 hs₀.2 (by norm_num) hv0_le
            have hα0 : 0 < (if flag then radC s₀ (9 / 4) v₀ else radB (9 / 4) v₀) := by
              cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
            have hαR : (if flag then radC s₀ (9 / 4) v₀ else radB (9 / 4) v₀) < 9 / 4 := by
              cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
            rw [plMap_at_top hα0 hαR, div_self (by norm_num), one_mul, one_mul]
          · have hb := radB_eq_quarter_of_bdry hu0_pos hv_side
            have hc : radC s₀ u₀ v₀ = 1 / 4 := by unfold radC; rw [hb]; ring
            rw [hb, hc]
            have hif : (if flag = true then (1 / 4 : ℝ) else 1 / 4) = 1 / 4 := by cases flag <;> rfl
            rw [hif, plMap_self (by norm_num) (by norm_num), div_self hu0_pos.ne', one_mul, one_mul]
        have hF_c := hF_cont s₀ u₀ v₀ hu0_pos hv0_le hs₀
        have hI_c : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => q.2) (s₀, (u₀, v₀)) := continuous_snd.continuousAt
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hF_c ε hε
        obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hI_c ε hε
        refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun q _ hqd => ?_⟩
        have hval0 : warp2D flag s₀ (u₀, v₀) = (u₀, v₀) := by unfold warp2D; rw [if_neg hIn]
        rw [hval0]
        by_cases hqcond : 0 < q.2.1 ∧ q.2.1 < 9 / 4 ∧ |q.2.2| < 2 * q.2.1
        · have hqw : warp2D flag q.1 q.2 = F q := by unfold warp2D; rw [if_pos hqcond]
          rw [hqw]
          have h1' := h1 (lt_of_lt_of_le hqd (min_le_left _ _))
          rwa [hagree] at h1'
        · have hqw : warp2D flag q.1 q.2 = q.2 := by unfold warp2D; rw [if_neg hqcond]
          rw [hqw]
          exact h2 (lt_of_lt_of_le hqd (min_le_right _ _))

/-! ### Part 3: 3D ambient isotopy collapsing the standard U-turn onto `[0, 1]` on the y-axis -/

noncomputable def rho (z : ℝ) : ℝ := max 0 (1 - 2 * |z|)

lemma rho_mem_Icc (z : ℝ) : rho z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rho
  exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg z])⟩

lemma rho_zero : rho 0 = 1 := by unfold rho; norm_num

lemma rho_of_abs_ge {z : ℝ} (hz : 1 / 2 ≤ |z|) : rho z = 0 := by
  unfold rho; exact max_eq_left (by linarith)

noncomputable def warp3D (flag : Bool) (t : unitInterval) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := (t : ℝ) * rho (x 2)
  let p := warp2D flag s (x 0 + 1 / 4, x 1 - 1 / 2)
  ![p.1 - 1 / 4, p.2 + 1 / 2, x 2]

lemma warp3D_inv (flag : Bool) (t : unitInterval) (x : Fin 3 → ℝ) :
    warp3D (!flag) t (warp3D flag t x) = x := by
  have hs0 : 0 ≤ (t : ℝ) * rho (x 2) := mul_nonneg t.2.1 (rho_mem_Icc _).1
  have hs1 : (t : ℝ) * rho (x 2) ≤ 1 := by
    have h1 := t.2.2; have h2 := (rho_mem_Icc (x 2)).2; nlinarith [t.2.1, (rho_mem_Icc (x 2)).1]
  unfold warp3D
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_add_cancel, add_sub_cancel_right]
  rw [warp2D_inv flag hs0 hs1]
  ext k
  fin_cases k <;> simp

lemma warp3D_continuous (flag : Bool) :
    Continuous (fun p : unitInterval × (Fin 3 → ℝ) => warp3D flag p.1 p.2) := by
  have hrho : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => rho (p.2 2)) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_abs.comp ((continuous_apply 2).comp continuous_snd))))
  have hs_cont : Continuous (fun p : unitInterval × (Fin 3 → ℝ) => (p.1 : ℝ) * rho (p.2 2)) :=
    (continuous_subtype_val.comp continuous_fst).mul hrho
  have harg_cont : Continuous (fun p : unitInterval × (Fin 3 → ℝ) =>
      ((p.1 : ℝ) * rho (p.2 2), (p.2 0 + 1 / 4, p.2 1 - 1 / 2))) :=
    hs_cont.prodMk ((((continuous_apply 0).comp continuous_snd).add continuous_const).prodMk
      (((continuous_apply 1).comp continuous_snd).sub continuous_const))
  have hmaps : ∀ p : unitInterval × (Fin 3 → ℝ),
      ((p.1 : ℝ) * rho (p.2 2), (p.2 0 + 1 / 4, p.2 1 - 1 / 2)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := fun p => by
    refine ⟨⟨mul_nonneg p.1.2.1 (rho_mem_Icc _).1, ?_⟩, trivial⟩
    have h1 := p.1.2.2; have h2 := (rho_mem_Icc (p.2 2)).2; nlinarith [p.1.2.1, (rho_mem_Icc (p.2 2)).1]
  have hw2 : Continuous (fun p : unitInterval × (Fin 3 → ℝ) =>
      warp2D flag ((p.1 : ℝ) * rho (p.2 2)) (p.2 0 + 1 / 4, p.2 1 - 1 / 2)) :=
    (warp2D_continuousOn flag).comp_continuous harg_cont hmaps
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact show Continuous (fun p : unitInterval × (Fin 3 → ℝ) =>
      (warp2D flag ((p.1 : ℝ) * rho (p.2 2)) (p.2 0 + 1 / 4, p.2 1 - 1 / 2)).1 - 1 / 4) from
      (continuous_fst.comp hw2).sub continuous_const
  · exact show Continuous (fun p : unitInterval × (Fin 3 → ℝ) =>
      (warp2D flag ((p.1 : ℝ) * rho (p.2 2)) (p.2 0 + 1 / 4, p.2 1 - 1 / 2)).2 + 1 / 2) from
      (continuous_snd.comp hw2).add continuous_const
  · exact show Continuous (fun p : unitInterval × (Fin 3 → ℝ) => p.2 2) from
      (continuous_apply 2).comp continuous_snd

noncomputable def warp3DHomeo (t : unitInterval) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := warp3D false t
  invFun := warp3D true t
  left_inv := warp3D_inv false t
  right_inv := warp3D_inv true t
  continuous_toFun := (warp3D_continuous false).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (warp3D_continuous true).comp (continuous_const.prodMk continuous_id)

lemma warp3DHomeo_zero : warp3DHomeo 0 = Homeomorph.refl (Fin 3 → ℝ) := by
  ext x k
  change warp3D false 0 x k = x k
  simp only [warp3D, Set.Icc.coe_zero, zero_mul, warp2D_zero]
  fin_cases k <;> simp

lemma warp3DHomeo_fix_outside (t : unitInterval) {x : Fin 3 → ℝ}
    (hx : x 0 ≤ 0 ∧ ¬ (-(1 / 2 : ℝ) < x 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ |x 2| < 1 / 2)) :
    warp3DHomeo t x = x := by
  rcases hx with ⟨hx0, hnot⟩
  by_cases hz : 1 / 2 ≤ |x 2|
  · have hr : rho (x 2) = 0 := rho_of_abs_ge hz
    ext k
    change warp3D false t x k = x k
    simp only [warp3D, hr, mul_zero, warp2D_zero]
    fin_cases k <;> simp
  · push Not at hz
    have hcond : ¬ (0 < x 0 + 1 / 4 ∧ x 0 + 1 / 4 < 9 / 4 ∧ |x 1 - 1 / 2| < 2 * (x 0 + 1 / 4)) := by
      intro h
      have h1 : -(1 / 2 : ℝ) < x 0 := by linarith
      have h2 : |x 1 - 1 / 2| < 1 / 2 := by linarith
      rw [abs_lt] at h2
      exact hnot ⟨h1, by linarith, by linarith, hz⟩
    ext k
    change warp3D false t x k = x k
    simp only [warp3D, warp2D, if_neg hcond]
    fin_cases k <;> simp

-- Image of the standard 3-edge U-turn under warp3DHomeo 1 equals the standard edge!
def stdEdge : Set (Fin 3 → ℝ) :=
  segment ℝ ![0, 0, 0] ![0, 1, 0]

def stdUTurn : Set (Fin 3 → ℝ) :=
  segment ℝ ![0, 0, 0] ![1, 0, 0] ∪ segment ℝ ![1, 0, 0] ![1, 1, 0] ∪ segment ℝ ![1, 1, 0] ![0, 1, 0]

lemma mem_stdEdge_iff (x : Fin 3 → ℝ) :
    x ∈ stdEdge ↔ x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 0 := by
  unfold stdEdge
  rw [segment_eq_image]
  constructor
  · rintro ⟨a, ⟨ha0, ha1⟩, rfl⟩
    refine ⟨by simp, by simp [ha0], by simp [ha1], by simp⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨x 1, ⟨h1, h2⟩, ?_⟩
    ext k; fin_cases k <;> simp [h0, h3]

lemma mem_stdUTurn_iff (x : Fin 3 → ℝ) :
    x ∈ stdUTurn ↔ x 2 = 0 ∧
      ((0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0) ∨
       (x 0 = 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ∨
       (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 1)) := by
  unfold stdUTurn
  simp only [Set.mem_union, segment_eq_image, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ((⟨a, ⟨ha0, ha1⟩, rfl⟩ | ⟨a, ⟨ha0, ha1⟩, rfl⟩) | ⟨a, ⟨ha0, ha1⟩, rfl⟩)
    · exact ⟨by simp, Or.inl ⟨by simp [ha0], by simp [ha1], by simp⟩⟩
    · exact ⟨by simp, Or.inr (Or.inl ⟨by simp, by simp [ha0], by simp [ha1]⟩)⟩
    · refine ⟨by simp, Or.inr (Or.inr ⟨by simp; linarith, by simp; linarith, by simp⟩)⟩
  · rintro ⟨h2, ⟨hx0, hx1, hy⟩ | ⟨hx, hy0, hy1⟩ | ⟨hx0, hx1, hy⟩⟩
    · left; left
      refine ⟨x 0, ⟨hx0, hx1⟩, ?_⟩
      ext k; fin_cases k <;> simp [hy, h2]
    · left; right
      refine ⟨x 1, ⟨hy0, hy1⟩, ?_⟩
      ext k; fin_cases k <;> simp [hx, h2]
    · right
      refine ⟨1 - x 0, ⟨by linarith, by linarith⟩, ?_⟩
      ext k; fin_cases k <;> simp [hy, h2]

lemma warp3DHomeo_one_stdUTurn : warp3DHomeo 1 '' stdUTurn = stdEdge := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_stdUTurn_iff] at hx
    rcases hx with ⟨hz, hcase⟩
    rw [mem_stdEdge_iff]
    change warp3D false 1 x 0 = 0 ∧ 0 ≤ warp3D false 1 x 1 ∧ warp3D false 1 x 1 ≤ 1 ∧ warp3D false 1 x 2 = 0
    simp only [warp3D, Set.Icc.coe_one, hz, rho_zero, one_mul]
    let u := x 0 + 1 / 4
    let v := x 1 - 1 / 2
    have hrad : radB u v = u ∧ 1 / 4 ≤ u ∧ u ≤ 5 / 4 ∧ |v| ≤ 2 * u := by
      rcases hcase with ⟨hx0, hx1, hy⟩ | ⟨hx, hy0, hy1⟩ | ⟨hx0, hx1, hy⟩
      · have hu1 : (1 / 4 : ℝ) ≤ u := by dsimp only [u]; linarith
        have hu2 : u ≤ 5 / 4 := by dsimp only [u]; linarith
        have hv : |v| = 1 / 2 := by dsimp only [v]; rw [hy]; norm_num
        have hdiv : 2 * |v| / u = 1 / u := by rw [hv]; ring
        have hge : (4 / 5 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ (by linarith)]; linarith
        refine ⟨?_, hu1, hu2, by linarith⟩
        unfold radB; rw [hdiv, max_eq_right hge, one_div, inv_inv]
      · have hu : u = 5 / 4 := by dsimp only [u]; linarith
        have hv : |v| ≤ 1 / 2 := by dsimp only [v]; rw [abs_le]; constructor <;> linarith
        have hdiv : 2 * |v| / u ≤ 4 / 5 := by rw [hu, div_le_iff₀ (by norm_num)]; linarith
        refine ⟨?_, by linarith, by linarith, by linarith⟩
        unfold radB; rw [max_eq_left hdiv]; norm_num [hu]
      · have hu1 : (1 / 4 : ℝ) ≤ u := by dsimp only [u]; linarith
        have hu2 : u ≤ 5 / 4 := by dsimp only [u]; linarith
        have hv : |v| = 1 / 2 := by dsimp only [v]; rw [hy]; norm_num
        have hdiv : 2 * |v| / u = 1 / u := by rw [hv]; ring
        have hge : (4 / 5 : ℝ) ≤ 1 / u := by rw [le_div_iff₀ (by linarith)]; linarith
        refine ⟨?_, hu1, hu2, by linarith⟩
        unfold radB; rw [hdiv, max_eq_right hge, one_div, inv_inv]
    obtain ⟨hb_eq, hu1, hu2, hv_le⟩ := hrad
    have hval : warp2D false 1 (u, v) = (1 / 4, (1 / 4 / u) * v) := by
      unfold warp2D; dsimp only
      by_cases hlt : |v| < 2 * u
      · rw [if_pos ⟨by linarith, by linarith, hlt⟩]
        have hc : radC 1 u v = 1 / 4 := by unfold radC; ring
        rw [hb_eq, hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [plMap_le_alpha le_rfl, div_mul_cancel₀ _ (by linarith : u ≠ 0)]
        ext <;> dsimp only
        · exact div_mul_cancel₀ _ (by linarith : u ≠ 0)
        · rw [div_mul_cancel₀ _ (by linarith : u ≠ 0)]
      · push Not at hlt
        have heq : |v| = 2 * u := le_antisymm hv_le hlt
        have hu_eq : u = 1 / 4 := by
          have := radB_eq_quarter_of_bdry (by linarith : 0 < u) heq
          linarith
        rw [if_neg (by intro h; linarith)]
        ext <;> dsimp only
        · exact hu_eq
        · rw [hu_eq, div_self (by norm_num), one_mul]
    have hval' : warp2D false 1 (x 0 + 1 / 4, x 1 - 1 / 2) = (1 / 4, (1 / 4 / u) * v) := hval
    rw [hval']
    have hv_bnd : |(1 / 4 / u) * v| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4 / u)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < u)]
      linarith
    rw [abs_le] at hv_bnd
    refine ⟨by simp, by simp; linarith, by simp; linarith, by simp⟩
  · intro hy
    rw [mem_stdEdge_iff] at hy
    obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
    refine ⟨(warp3DHomeo 1).symm y, ?_, (warp3DHomeo 1).apply_symm_apply y⟩
    rw [mem_stdUTurn_iff]
    change warp3D true 1 y 2 = 0 ∧
      ((0 ≤ warp3D true 1 y 0 ∧ warp3D true 1 y 0 ≤ 1 ∧ warp3D true 1 y 1 = 0) ∨
       (warp3D true 1 y 0 = 1 ∧ 0 ≤ warp3D true 1 y 1 ∧ warp3D true 1 y 1 ≤ 1) ∨
       (0 ≤ warp3D true 1 y 0 ∧ warp3D true 1 y 0 ≤ 1 ∧ warp3D true 1 y 1 = 1))
    let v := y 1 - 1 / 2
    have hv_le : |v| ≤ 1 / 2 := by dsimp only [v]; rw [abs_le]; constructor <;> linarith
    have hb_ge : (1 / 4 : ℝ) ≤ radB (1 / 4) v := radB_ge (by norm_num) (by linarith)
    have hb_le : radB (1 / 4) v ≤ 5 / 4 := radB_le
    let b := radB (1 / 4) v
    have hval : warp2D true 1 (1 / 4, v) = (b, 4 * b * v) := by
      unfold warp2D; dsimp only
      by_cases hlt : |v| < 2 * (1 / 4 : ℝ)
      · rw [if_pos ⟨by norm_num, by norm_num, hlt⟩]
        have hc : radC 1 (1 / 4) v = 1 / 4 := by unfold radC; ring
        rw [hc]
        simp only [↓reduceIte]
        rw [plMap_le_alpha le_rfl, div_mul_cancel₀ _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
        ext <;> dsimp only [b] <;> ring
      · push Not at hlt
        have heq : |v| = 2 * (1 / 4 : ℝ) := le_antisymm (by linarith) hlt
        have hb_eq : b = 1 / 4 := radB_eq_quarter_of_bdry (by norm_num) heq
        rw [if_neg (by intro h; linarith)]
        ext <;> dsimp only
        · exact hb_eq.symm
        · rw [hb_eq]; ring
    have hw3 : warp3D true 1 y = ![b - 1 / 4, 4 * b * v + 1 / 2, 0] := by
      unfold warp3D
      dsimp only
      rw [hy3, rho_zero, Set.Icc.coe_one, one_mul, hy0, zero_add]
      change ![(warp2D true 1 (1 / 4, v)).1 - 1 / 4, (warp2D true 1 (1 / 4, v)).2 + 1 / 2, 0] = _
      rw [hval]
    rw [hw3]
    refine ⟨by simp, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv_small : |v| ≤ 1 / 10
    · right; left
      have hdiv : 2 * |v| / (1 / 4 : ℝ) ≤ 4 / 5 := by linarith
      have hb54 : b = 5 / 4 := by
        dsimp only [b]; unfold radB; rw [max_eq_left hdiv]; norm_num
      rw [hb54]
      rw [abs_le] at hv_small
      exact ⟨by norm_num, by linarith, by linarith⟩
    · push Not at hv_small
      have hdiv : (4 / 5 : ℝ) ≤ 2 * |v| / (1 / 4 : ℝ) := by linarith
      have hb_inv : b = 1 / (8 * |v|) := by
        dsimp only [b]; unfold radB; rw [max_eq_right hdiv]; field_simp [show |v| ≠ 0 by linarith]; ring
      have h4bv : 4 * b * |v| = 1 / 2 := by
        rw [hb_inv]; field_simp [show |v| ≠ 0 by linarith]; ring
      rcases le_or_gt 0 v with hv_nn | hv_neg
      · right; right
        rw [abs_of_nonneg hv_nn] at h4bv
        exact ⟨by linarith, by linarith, by linarith⟩
      · left
        rw [abs_of_neg hv_neg] at h4bv
        exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Part 4: Lattice polygon geometry, extremal edge, and affine lattice isometry -/

lemma adjacent_cases {x y : Fin 3 → ℤ} (h : Adjacent x y) :
    ((|x 0 - y 0| = 1 ∧ x 1 = y 1 ∧ x 2 = y 2) ∨
     (x 0 = y 0 ∧ |x 1 - y 1| = 1 ∧ x 2 = y 2) ∨
     (x 0 = y 0 ∧ x 1 = y 1 ∧ |x 2 - y 2| = 1)) := by
  unfold Adjacent at h
  rw [Fin.sum_univ_three] at h
  have h0 : 0 ≤ |x 0 - y 0| := abs_nonneg _
  have h1 : 0 ≤ |x 1 - y 1| := abs_nonneg _
  have h2 : 0 ≤ |x 2 - y 2| := abs_nonneg _
  rcases eq_or_lt_of_le h0 with h00 | h0p
  · rcases eq_or_lt_of_le h1 with h10 | h1p
    · right; right
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h00.symm), sub_eq_zero.mp (abs_eq_zero.mp h10.symm), by omega⟩
    · right; left
      have h20 : |x 2 - y 2| = 0 := by omega
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h00.symm), by omega, sub_eq_zero.mp (abs_eq_zero.mp h20)⟩
  · left
    have h10 : |x 1 - y 1| = 0 := by omega
    have h20 : |x 2 - y 2| = 0 := by omega
    exact ⟨by omega, sub_eq_zero.mp (abs_eq_zero.mp h10), sub_eq_zero.mp (abs_eq_zero.mp h20)⟩

lemma finRotate_val_eq {n : ℕ} (_hn : 0 < n) (x : Fin n) :
    (finRotate n x).val = if x.val + 1 < n then x.val + 1 else 0 := by
  rw [finRotate_apply]
  have : NeZero n := x.neZero
  rw [Fin.val_add, Fin.val_one' n, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hx := x.isLt
    have heq : x.val + 1 = n := by omega
    rw [heq, Nat.mod_self]

lemma exists_extremal_edge {n : ℕ} {w : Fin n → Fin 3 → ℤ} (hw : w ∈ polygons n) :
    ∃ (i₀ : Fin n) (M : ℤ), (∀ j : Fin n, w j 0 ≤ M) ∧
      w i₀ 0 = M ∧ w (finRotate n i₀) 0 = M := by
  obtain ⟨hn3, hinj, _, hadj⟩ := hw
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => w i 0) hne
  let M : ℤ := w a 0
  have hle : ∀ j : Fin n, w j 0 ≤ M := fun j => ha_max j (Finset.mem_univ j)
  let b : Fin n := (finRotate n).symm a
  let c : Fin n := finRotate n a
  have hbc_ne : b ≠ c := by
    intro hbc
    have h2 : finRotate n (finRotate n b) = b := by
      have hba : finRotate n b = a := (finRotate n).apply_symm_apply a
      rw [hba, show finRotate n a = c from rfl, ← hbc]
    have hval := congrArg Fin.val h2
    rw [finRotate_val_eq (by omega), finRotate_val_eq (by omega)] at hval
    have hb_lt := b.isLt
    split_ifs at hval <;> omega
  have hwbc : w b ≠ w c := fun h => hbc_ne (hinj h)
  by_cases hbM : w b 0 = M
  · refine ⟨b, M, hle, hbM, ?_⟩
    rw [(finRotate n).apply_symm_apply a]
  · by_cases hcM : w c 0 = M
    · exact ⟨a, M, hle, rfl, hcM⟩
    · exfalso
      have hab : Adjacent (w b) (w a) := by
        have h := hadj b
        rwa [show finRotate n b = a from (finRotate n).apply_symm_apply a] at h
      have hac : Adjacent (w a) (w c) := hadj a
      have hble : w b 0 < M := lt_of_le_of_ne (hle b) hbM
      have hcle : w c 0 < M := lt_of_le_of_ne (hle c) hcM
      have hb_eq : w b 0 = M - 1 ∧ w b 1 = w a 1 ∧ w b 2 = w a 2 := by
        rcases adjacent_cases hab with ⟨h0, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
        · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h0 with h | h
          · exact ⟨by dsimp only [M] at *; omega, h1, h2⟩
          · exact ⟨by dsimp only [M] at *; omega, h1, h2⟩
        · exact absurd h0 hbM
        · exact absurd h0 hbM
      have hc_eq : w c 0 = M - 1 ∧ w c 1 = w a 1 ∧ w c 2 = w a 2 := by
        rcases adjacent_cases hac with ⟨h0, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
        · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h0 with h | h
          · exact ⟨by dsimp only [M] at *; omega, h1.symm, h2.symm⟩
          · exact ⟨by dsimp only [M] at *; omega, h1.symm, h2.symm⟩
        · exact absurd h0.symm hcM
        · exact absurd h0.symm hcM
      apply hwbc
      ext k
      fin_cases k
      · exact hb_eq.1.trans hc_eq.1.symm
      · exact hb_eq.2.1.trans hc_eq.2.1.symm
      · exact hb_eq.2.2.trans hc_eq.2.2.symm

-- Insert two vertices p + e₀ and q + e₀ after index i₀
def e0 : Fin 3 → ℤ := ![1, 0, 0]

def insertTwo {n : ℕ} (w : Fin n → Fin 3 → ℤ) (i₀ : Fin n) (j : Fin (n + 2)) : Fin 3 → ℤ :=
  if h1 : j.val ≤ i₀.val then w ⟨j.val, by omega⟩
  else if j.val = i₀.val + 1 then w i₀ + e0
  else if j.val = i₀.val + 2 then w (finRotate n i₀) + e0
  else w ⟨j.val - 2, by omega⟩

lemma adjacent_add_e0 (p : Fin 3 → ℤ) : Adjacent p (p + e0) := by
  unfold Adjacent e0
  rw [Fin.sum_univ_three]
  simp

lemma adjacent_e0_add (p : Fin 3 → ℤ) : Adjacent (p + e0) p := by
  unfold Adjacent e0
  rw [Fin.sum_univ_three]
  simp

lemma adjacent_shift_e0 {p q : Fin 3 → ℤ} (h : Adjacent p q) : Adjacent (p + e0) (q + e0) := by
  unfold Adjacent at *
  convert h using 2 with k
  simp [Pi.add_apply]

lemma insertTwo_mem_polygons {n : ℕ} {w : Fin n → Fin 3 → ℤ} (hw : w ∈ polygons n)
    {i₀ : Fin n} {M : ℤ} (hle : ∀ j : Fin n, w j 0 ≤ M)
    (hi0 : w i₀ 0 = M) (hi1 : w (finRotate n i₀) 0 = M) :
    insertTwo w i₀ ∈ polygons (n + 2) := by
  obtain ⟨hn3, hinj, hroot, hadj⟩ := hw
  have hi0lt := i₀.isLt
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- Injectivity
    intro j1 j2 heq
    have hne_pq : w i₀ ≠ w (finRotate n i₀) := by
      intro h
      have hi := hinj h
      have hv := congrArg Fin.val hi
      rw [finRotate_val_eq (by omega)] at hv
      split_ifs at hv <;> omega
    have hcoord_orig : ∀ k : Fin n, (w k) 0 ≤ M := hle
    have hcoord_p' : (w i₀ + e0) 0 = M + 1 := by simp only [Pi.add_apply, e0, Matrix.cons_val_zero, hi0]
    have hcoord_q' : (w (finRotate n i₀) + e0) 0 = M + 1 := by simp only [Pi.add_apply, e0, Matrix.cons_val_zero, hi1]
    unfold insertTwo at heq
    split_ifs at heq with a1 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3
    · have := hinj heq; exact Fin.ext (by simpa using congrArg Fin.val this)
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j1.val, by omega⟩; omega
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j1.val, by omega⟩; omega
    · have := hinj heq; have hv := congrArg Fin.val this; dsimp only at hv; omega
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j2.val, by omega⟩; omega
    · exact Fin.ext (by omega)
    · exfalso; apply hne_pq; ext k; have hk := congrFun heq k; simp only [Pi.add_apply] at hk; exact add_right_cancel hk
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j2.val - 2, by omega⟩; omega
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j2.val, by omega⟩; omega
    · exfalso; apply hne_pq; ext k; have hk := congrFun heq k; simp only [Pi.add_apply] at hk; exact (add_right_cancel hk).symm
    · exact Fin.ext (by omega)
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j2.val - 2, by omega⟩; omega
    · have := hinj heq; have hv := congrArg Fin.val this; dsimp only at hv; omega
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j1.val - 2, by omega⟩; omega
    · have h0 := congrFun heq 0; have := hcoord_orig ⟨j1.val - 2, by omega⟩; omega
    · have := hinj heq; have hv := congrArg Fin.val this; dsimp only at hv; exact Fin.ext (by omega)
  · -- Rooted at 0
    intro j hj
    unfold insertTwo
    rw [dif_pos (by omega)]
    exact hroot ⟨j.val, by omega⟩ hj
  · -- Adjacency
    intro j
    have hjlt := j.isLt
    have hrot2 := finRotate_val_eq (by omega : 0 < n + 2) j
    by_cases hlt : j.val < i₀.val
    · have h1 : insertTwo w i₀ j = w ⟨j.val, by omega⟩ := by unfold insertTwo; rw [dif_pos (by omega)]
      have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
      have h2 : insertTwo w i₀ (finRotate (n + 2) j) = w ⟨j.val + 1, by omega⟩ := by
        unfold insertTwo
        rw [dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp only; exact hrv)
      rw [h1, h2]
      have hstep := hadj ⟨j.val, by omega⟩
      have hrf : finRotate n ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by rw [finRotate_val_eq (by omega), if_pos (by dsimp only; omega)])
      rwa [hrf] at hstep
    · by_cases heq0 : j.val = i₀.val
      · have h1 : insertTwo w i₀ j = w i₀ := by
          unfold insertTwo; rw [dif_pos (by omega)]; congr 1; exact Fin.ext heq0
        have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
        have h2 : insertTwo w i₀ (finRotate (n + 2) j) = w i₀ + e0 := by
          unfold insertTwo
          rw [dif_neg (by omega), if_pos (by omega)]
        rw [h1, h2]; exact adjacent_add_e0 _
      · by_cases heq1 : j.val = i₀.val + 1
        · have h1 : insertTwo w i₀ j = w i₀ + e0 := by
            unfold insertTwo; rw [dif_neg (by omega), if_pos heq1]
          have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
          have h2 : insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n i₀) + e0 := by
            unfold insertTwo
            rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
          rw [h1, h2]; exact adjacent_shift_e0 (hadj i₀)
        · by_cases heq2 : j.val = i₀.val + 2
          · have h1 : insertTwo w i₀ j = w (finRotate n i₀) + e0 := by
              unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_pos heq2]
            have h2 : insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n i₀) := by
              by_cases hwrap : i₀.val + 1 < n
              · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
                have hrn : (finRotate n i₀).val = i₀.val + 1 := by rw [finRotate_val_eq (by omega), if_pos hwrap]
                unfold insertTwo
                rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
              · have hrv : (finRotate (n + 2) j).val = 0 := by rw [hrot2, if_neg (by omega)]
                have hrn : (finRotate n i₀).val = 0 := by rw [finRotate_val_eq (by omega), if_neg hwrap]
                unfold insertTwo
                rw [dif_pos (by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact adjacent_e0_add _
          · -- j.val ≥ i₀.val + 3
            have h1 : insertTwo w i₀ j = w ⟨j.val - 2, by omega⟩ := by
              unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have h2 : insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n ⟨j.val - 2, by omega⟩) := by
              by_cases hlast : j.val + 1 < n + 2
              · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos hlast]
                have hrn : (finRotate n ⟨j.val - 2, by omega⟩).val = j.val - 2 + 1 := by
                  rw [finRotate_val_eq (by omega), if_pos (by dsimp only; omega)]
                unfold insertTwo
                rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
              · have hrv : (finRotate (n + 2) j).val = 0 := by rw [hrot2, if_neg hlast]
                have hrn : (finRotate n ⟨j.val - 2, by omega⟩).val = 0 := by
                  rw [finRotate_val_eq (by omega), if_neg (by dsimp only; omega)]
                unfold insertTwo
                rw [dif_pos (by omega)]
                congr 1; exact Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hadj ⟨j.val - 2, by omega⟩

-- Express curve w and curve (insertTwo w i₀) in terms of the same Rest union!
def toReal3 (p : Fin 3 → ℤ) : Fin 3 → ℝ := fun k => (p k : ℝ)

lemma curve_insertTwo_eq {n : ℕ} (hn3 : 3 ≤ n) (w : Fin n → Fin 3 → ℤ) (i₀ : Fin n) :
    let Rest := ⋃ (i : Fin n) (_ : i ≠ i₀), segment ℝ (toReal3 (w i)) (toReal3 (w (finRotate n i)))
    curve w = Rest ∪ segment ℝ (toReal3 (w i₀)) (toReal3 (w (finRotate n i₀))) ∧
    curve (insertTwo w i₀) = Rest ∪
      (segment ℝ (toReal3 (w i₀)) (toReal3 (w i₀ + e0)) ∪
       segment ℝ (toReal3 (w i₀ + e0)) (toReal3 (w (finRotate n i₀) + e0)) ∪
       segment ℝ (toReal3 (w (finRotate n i₀) + e0)) (toReal3 (w (finRotate n i₀)))) := by
  intro Rest
  have hi0lt := i₀.isLt
  constructor
  · ext x
    simp only [curve, Rest, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = i₀
      · subst h; exact Or.inr hi
      · exact Or.inl ⟨i, h, hi⟩
    · rintro (⟨i, _, hi⟩ | hi)
      · exact ⟨i, hi⟩
      · exact ⟨i₀, hi⟩
  · ext x
    simp only [curve, Rest, Set.mem_iUnion, Set.mem_union]
    have hseg : ∀ j : Fin (n + 2),
        (∀ _hlt : j.val < i₀.val, insertTwo w i₀ j = w ⟨j.val, by omega⟩ ∧
          insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n ⟨j.val, by omega⟩)) ∧
        (j.val = i₀.val → insertTwo w i₀ j = w i₀ ∧
          insertTwo w i₀ (finRotate (n + 2) j) = w i₀ + e0) ∧
        (j.val = i₀.val + 1 → insertTwo w i₀ j = w i₀ + e0 ∧
          insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n i₀) + e0) ∧
        (j.val = i₀.val + 2 → insertTwo w i₀ j = w (finRotate n i₀) + e0 ∧
          insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n i₀)) ∧
        (i₀.val + 3 ≤ j.val → insertTwo w i₀ j = w ⟨j.val - 2, by have := j.isLt; omega⟩ ∧
          insertTwo w i₀ (finRotate (n + 2) j) = w (finRotate n ⟨j.val - 2, by have := j.isLt; omega⟩)) := by
      intro j
      have hjlt := j.isLt
      have hrot2 := finRotate_val_eq (by omega : 0 < n + 2) j
      refine ⟨fun hlt => ⟨by unfold insertTwo; rw [dif_pos (by omega)], ?_⟩,
              fun heq => ⟨by unfold insertTwo; rw [dif_pos (by omega)]; congr 1; exact Fin.ext heq, ?_⟩,
              fun heq => ⟨by unfold insertTwo; rw [dif_neg (by omega), if_pos heq], ?_⟩,
              fun heq => ⟨by unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_pos heq], ?_⟩,
              fun hge => ⟨by unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)], ?_⟩⟩
      · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
        have hrn : (finRotate n ⟨j.val, by omega⟩).val = j.val + 1 := by
          rw [finRotate_val_eq (by omega), if_pos (by dsimp only; omega)]
        unfold insertTwo; rw [dif_pos (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
        unfold insertTwo; rw [dif_neg (by omega), if_pos (by omega)]
      · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
        unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
      · by_cases hwrap : i₀.val + 1 < n
        · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos (by omega)]
          have hrn : (finRotate n i₀).val = i₀.val + 1 := by rw [finRotate_val_eq (by omega), if_pos hwrap]
          unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hrv : (finRotate (n + 2) j).val = 0 := by rw [hrot2, if_neg (by omega)]
          have hrn : (finRotate n i₀).val = 0 := by rw [finRotate_val_eq (by omega), if_neg hwrap]
          unfold insertTwo; rw [dif_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
      · by_cases hlast : j.val + 1 < n + 2
        · have hrv : (finRotate (n + 2) j).val = j.val + 1 := by rw [hrot2, if_pos hlast]
          have hrn : (finRotate n ⟨j.val - 2, by omega⟩).val = j.val - 2 + 1 := by
            rw [finRotate_val_eq (by omega), if_pos (by dsimp only; omega)]
          unfold insertTwo; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hrv : (finRotate (n + 2) j).val = 0 := by rw [hrot2, if_neg hlast]
          have hrn : (finRotate n ⟨j.val - 2, by omega⟩).val = 0 := by
            rw [finRotate_val_eq (by omega), if_neg (by dsimp only; omega)]
          unfold insertTwo; rw [dif_pos (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
    constructor
    · rintro ⟨j, hj⟩
      by_cases h1 : j.val < i₀.val
      · obtain ⟨e1, e2⟩ := (hseg j).1 h1
        rw [e1, e2] at hj
        exact Or.inl ⟨⟨j.val, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, hj⟩
      · by_cases h2 : j.val = i₀.val
        · obtain ⟨e1, e2⟩ := (hseg j).2.1 h2
          rw [e1, e2] at hj; exact Or.inr (Or.inl (Or.inl hj))
        · by_cases h3 : j.val = i₀.val + 1
          · obtain ⟨e1, e2⟩ := (hseg j).2.2.1 h3
            rw [e1, e2] at hj; exact Or.inr (Or.inl (Or.inr hj))
          · by_cases h4 : j.val = i₀.val + 2
            · obtain ⟨e1, e2⟩ := (hseg j).2.2.2.1 h4
              rw [e1, e2] at hj; exact Or.inr (Or.inr hj)
            · obtain ⟨e1, e2⟩ := (hseg j).2.2.2.2 (by omega)
              rw [e1, e2] at hj
              exact Or.inl ⟨⟨j.val - 2, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, hj⟩
    · rintro (⟨i, hne, hi⟩ | ((h1 | h2) | h3))
      · by_cases hlt : i.val < i₀.val
        · let j : Fin (n + 2) := ⟨i.val, by omega⟩
          obtain ⟨e1, e2⟩ := (hseg j).1 hlt
          exact ⟨j, by rw [e1, e2]; exact hi⟩
        · have hgt : i₀.val < i.val := by
            have : i.val ≠ i₀.val := fun h => hne (Fin.ext h)
            omega
          let j : Fin (n + 2) := ⟨i.val + 2, by omega⟩
          obtain ⟨e1, e2⟩ := (hseg j).2.2.2.2 (by dsimp only [j]; omega)
          have hsub : (⟨j.val - 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only [j]; omega)
          rw [hsub] at e1 e2
          exact ⟨j, by rw [e1, e2]; exact hi⟩
      · let j : Fin (n + 2) := ⟨i₀.val, by omega⟩
        obtain ⟨e1, e2⟩ := (hseg j).2.1 rfl
        exact ⟨j, by rw [e1, e2]; exact h1⟩
      · let j : Fin (n + 2) := ⟨i₀.val + 1, by omega⟩
        obtain ⟨e1, e2⟩ := (hseg j).2.2.1 rfl
        exact ⟨j, by rw [e1, e2]; exact h2⟩
      · let j : Fin (n + 2) := ⟨i₀.val + 2, by omega⟩
        obtain ⟨e1, e2⟩ := (hseg j).2.2.2.1 rfl
        exact ⟨j, by rw [e1, e2]; exact h3⟩

-- Affine lattice isometry sending p ↦ ![0,0,0], q ↦ ![0,1,0], p + e0 ↦ ![1,0,0], q + e0 ↦ ![1,1,0]
-- and preserving the first coordinate up to translation by M!
def latticeIso (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if swapYZ then ![v 0 - p 0, sgn * (v 2 - p 2), v 1 - p 1]
  else ![v 0 - p 0, sgn * (v 1 - p 1), v 2 - p 2]

def realIso (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if swapYZ then ![x 0 - (p 0 : ℝ), (sgn : ℝ) * (x 2 - (p 2 : ℝ)), x 1 - (p 1 : ℝ)]
  else ![x 0 - (p 0 : ℝ), (sgn : ℝ) * (x 1 - (p 1 : ℝ)), x 2 - (p 2 : ℝ)]

def realIsoInv (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if swapYZ then ![x 0 + (p 0 : ℝ), x 2 + (p 1 : ℝ), (sgn : ℝ) * x 1 + (p 2 : ℝ)]
  else ![x 0 + (p 0 : ℝ), (sgn : ℝ) * x 1 + (p 1 : ℝ), x 2 + (p 2 : ℝ)]

lemma realIso_toReal3 (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (v : Fin 3 → ℤ) :
    realIso p swapYZ sgn (toReal3 v) = toReal3 (latticeIso p swapYZ sgn v) := by
  ext k
  unfold realIso latticeIso toReal3
  cases swapYZ <;> fin_cases k <;> simp

lemma realIso_affine (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ)
    (a b : Fin 3 → ℝ) (t : ℝ) :
    realIso p swapYZ sgn ((1 - t) • a + t • b) =
      (1 - t) • realIso p swapYZ sgn a + t • realIso p swapYZ sgn b := by
  ext k
  unfold realIso
  cases swapYZ <;> fin_cases k <;> simp <;> ring

lemma realIso_image_segment (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (a b : Fin 3 → ℝ) :
    realIso p swapYZ sgn '' segment ℝ a b =
      segment ℝ (realIso p swapYZ sgn a) (realIso p swapYZ sgn b) := by
  ext y
  simp only [Set.mem_image, segment_eq_image, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (realIso_affine p swapYZ sgn a b t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, realIso_affine p swapYZ sgn a b t⟩

noncomputable def realIsoHomeo (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (hsgn : sgn * sgn = 1) :
    (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := realIso p swapYZ sgn
  invFun := realIsoInv p swapYZ sgn
  left_inv x := by
    ext k; unfold realIso realIsoInv
    rcases mul_self_eq_one_iff.mp hsgn with rfl | rfl <;> cases swapYZ <;> fin_cases k <;> simp
  right_inv x := by
    ext k; unfold realIso realIsoInv
    rcases mul_self_eq_one_iff.mp hsgn with rfl | rfl <;> cases swapYZ <;> fin_cases k <;> simp
  continuous_toFun := by
    rw [continuous_pi_iff]; intro k; unfold realIso
    cases swapYZ <;> fin_cases k <;> simp <;> fun_prop
  continuous_invFun := by
    rw [continuous_pi_iff]; intro k; unfold realIsoInv
    cases swapYZ <;> fin_cases k <;> simp <;> fun_prop

lemma latticeIso_adjacent (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (hsgn : sgn * sgn = 1)
    {u v : Fin 3 → ℤ} (h : Adjacent u v) :
    Adjacent (latticeIso p swapYZ sgn u) (latticeIso p swapYZ sgn v) := by
  have habs : |sgn| = 1 := by
    rcases (mul_self_eq_one_iff.mp hsgn) with rfl | rfl <;> norm_num
  unfold Adjacent at *
  rw [Fin.sum_univ_three] at h ⊢
  unfold latticeIso
  cases swapYZ
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : sgn * (u 1 - p 1) - sgn * (v 1 - p 1) = sgn * (u 1 - v 1) := by ring
    rw [show u 0 - p 0 - (v 0 - p 0) = u 0 - v 0 by ring,
        h1, abs_mul, habs, one_mul,
        show u 2 - p 2 - (v 2 - p 2) = u 2 - v 2 by ring]
    exact h
  · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2 : sgn * (u 2 - p 2) - sgn * (v 2 - p 2) = sgn * (u 2 - v 2) := by ring
    rw [show u 0 - p 0 - (v 0 - p 0) = u 0 - v 0 by ring,
        h2, abs_mul, habs, one_mul,
        show u 1 - p 1 - (v 1 - p 1) = u 1 - v 1 by ring]
    linarith

lemma latticeIso_inj (p : Fin 3 → ℤ) (swapYZ : Bool) (sgn : ℤ) (hsgn : sgn * sgn = 1) :
    Function.Injective (latticeIso p swapYZ sgn) := by
  intro u v heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  unfold latticeIso at h0 h1 h2
  rcases mul_self_eq_one_iff.mp hsgn with rfl | rfl <;> cases swapYZ <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2; ext k; fin_cases k
     · change u 0 = v 0; omega
     · change u 1 = v 1; omega
     · change u 2 = v 2; omega)

-- Key disjointness lemma: no other lattice segment in x ≤ 0 enters the open strip!
lemma other_segment_disjoint {A B : Fin 3 → ℤ} (hA0 : A 0 ≤ 0) (hB0 : B 0 ≤ 0)
    (hadj : Adjacent A B)
    (hne : ¬ ((A = ![0, 0, 0] ∧ B = ![0, 1, 0]) ∨ (A = ![0, 1, 0] ∧ B = ![0, 0, 0])))
    {x : Fin 3 → ℝ} (hx : x ∈ segment ℝ (toReal3 A) (toReal3 B)) :
    x 0 ≤ 0 ∧ ¬ (-(1 / 2 : ℝ) < x 0 ∧ 0 < x 1 ∧ x 1 < 1 ∧ |x 2| < 1 / 2) := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hA0r : (A 0 : ℝ) ≤ 0 := by exact_mod_cast hA0
  have hB0r : (B 0 : ℝ) ≤ 0 := by exact_mod_cast hB0
  constructor
  · change (1 - t) * (A 0 : ℝ) + t * (B 0 : ℝ) ≤ 0
    nlinarith
  · rintro ⟨hx0, hx1_pos, hx1_lt, hx2⟩
    change -(1 / 2 : ℝ) < (1 - t) * (A 0 : ℝ) + t * (B 0 : ℝ) at hx0
    change 0 < (1 - t) * (A 1 : ℝ) + t * (B 1 : ℝ) at hx1_pos
    change (1 - t) * (A 1 : ℝ) + t * (B 1 : ℝ) < 1 at hx1_lt
    change |(1 - t) * (A 2 : ℝ) + t * (B 2 : ℝ)| < 1 / 2 at hx2
    rcases adjacent_cases hadj with ⟨_, h1, _⟩ | ⟨h0, h1, h2⟩ | ⟨_, h1, _⟩
    · have h1r : (A 1 : ℝ) = (B 1 : ℝ) := by exact_mod_cast h1
      have hcomb : (1 - t) * (A 1 : ℝ) + t * (B 1 : ℝ) = (A 1 : ℝ) := by rw [← h1r]; ring
      rw [hcomb] at hx1_pos hx1_lt
      have h1i : (0 : ℤ) < A 1 := by exact_mod_cast hx1_pos
      have h2i : A 1 < (1 : ℤ) := by exact_mod_cast hx1_lt
      omega
    · have h0r : (A 0 : ℝ) = (B 0 : ℝ) := by exact_mod_cast h0
      have h2r : (A 2 : ℝ) = (B 2 : ℝ) := by exact_mod_cast h2
      have hc0 : (1 - t) * (A 0 : ℝ) + t * (B 0 : ℝ) = (A 0 : ℝ) := by rw [← h0r]; ring
      have hc2 : (1 - t) * (A 2 : ℝ) + t * (B 2 : ℝ) = (A 2 : ℝ) := by rw [← h2r]; ring
      rw [hc0] at hx0
      rw [hc2, abs_lt] at hx2
      have hA0_eq : A 0 = 0 := by
        have hgt : (-1 : ℤ) < A 0 := by
          have : (-1 : ℝ) < (A 0 : ℝ) := by linarith
          exact_mod_cast this
        omega
      have hA2_eq : A 2 = 0 := by
        have hgt : (-1 : ℤ) < A 2 := by
          have : (-1 : ℝ) < (A 2 : ℝ) := by linarith
          exact_mod_cast this
        have hlt : A 2 < (1 : ℤ) := by
          have : (A 2 : ℝ) < (1 : ℝ) := by linarith
          exact_mod_cast this
        omega
      have hB0_eq : B 0 = 0 := by omega
      have hB2_eq : B 2 = 0 := by omega
      have hmin_lt : min (A 1) (B 1) < (1 : ℤ) := by
        by_contra hge
        push Not at hge
        have hA1 : (1 : ℝ) ≤ (A 1 : ℝ) := by exact_mod_cast (le_trans hge (min_le_left _ _))
        have hB1 : (1 : ℝ) ≤ (B 1 : ℝ) := by exact_mod_cast (le_trans hge (min_le_right _ _))
        nlinarith
      have hmax_gt : (0 : ℤ) < max (A 1) (B 1) := by
        by_contra hle
        push Not at hle
        have hA1 : (A 1 : ℝ) ≤ 0 := by exact_mod_cast (le_trans (le_max_left _ _) hle)
        have hB1 : (B 1 : ℝ) ≤ 0 := by exact_mod_cast (le_trans (le_max_right _ _) hle)
        nlinarith
      have hcases : (A 1 = 0 ∧ B 1 = 1) ∨ (A 1 = 1 ∧ B 1 = 0) := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h1' | h1' <;> omega
      apply hne
      rcases hcases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · left; constructor <;> (ext k; fin_cases k <;> simp [hA0_eq, hB0_eq, ha1, hb1, hA2_eq, hB2_eq])
      · right; constructor <;> (ext k; fin_cases k <;> simp [hA0_eq, hB0_eq, ha1, hb1, hA2_eq, hB2_eq])
    · have h1r : (A 1 : ℝ) = (B 1 : ℝ) := by exact_mod_cast h1
      have hcomb : (1 - t) * (A 1 : ℝ) + t * (B 1 : ℝ) = (A 1 : ℝ) := by rw [← h1r]; ring
      rw [hcomb] at hx1_pos hx1_lt
      have h1i : (0 : ℤ) < A 1 := by exact_mod_cast hx1_pos
      have h2i : A 1 < (1 : ℤ) := by exact_mod_cast hx1_lt
      omega

-- Main ambient isotopy theorem: curve (insertTwo w i₀) is ambient isotopic to curve w!
lemma ambientIsotopic_insertTwo {n : ℕ} {w : Fin n → Fin 3 → ℤ} (hw : w ∈ polygons n)
    {i₀ : Fin n} {M : ℤ} (hle : ∀ j : Fin n, w j 0 ≤ M)
    (hi0 : w i₀ 0 = M) (hi1 : w (finRotate n i₀) 0 = M) :
    AmbientIsotopic (curve (insertTwo w i₀)) (curve w) := by
  obtain ⟨hn3, hinj, _, hadj⟩ := hw
  let p := w i₀
  let q := w (finRotate n i₀)
  have hpq : Adjacent p q := hadj i₀
  have hparams : ∃ (swapYZ : Bool) (sgn : ℤ), sgn * sgn = 1 ∧
      latticeIso p swapYZ sgn p = ![0, 0, 0] ∧
      latticeIso p swapYZ sgn q = ![0, 1, 0] ∧
      latticeIso p swapYZ sgn (p + e0) = ![1, 0, 0] ∧
      latticeIso p swapYZ sgn (q + e0) = ![1, 1, 0] := by
    rcases adjacent_cases hpq with ⟨h0, _, _⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exfalso
      have hp0 : p 0 = M := hi0
      have hq0 : q 0 = M := hi1
      rw [hp0, hq0, sub_self, abs_zero] at h0
      norm_num at h0
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with hsub | hsub
      · refine ⟨false, -1, by norm_num, ?_, ?_, ?_, ?_⟩
        · ext k; fin_cases k <;> simp [latticeIso]
        · ext k; fin_cases k <;> simp [latticeIso, h0, h2]; omega
        · ext k; fin_cases k <;> simp [latticeIso, e0]
        · ext k; fin_cases k <;> simp [latticeIso, e0, h0, h2]; omega
      · refine ⟨false, 1, by norm_num, ?_, ?_, ?_, ?_⟩
        · ext k; fin_cases k <;> simp [latticeIso]
        · ext k; fin_cases k <;> simp [latticeIso, h0, h2]; omega
        · ext k; fin_cases k <;> simp [latticeIso, e0]
        · ext k; fin_cases k <;> simp [latticeIso, e0, h0, h2]; omega
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with hsub | hsub
      · refine ⟨true, -1, by norm_num, ?_, ?_, ?_, ?_⟩
        · ext k; fin_cases k <;> simp [latticeIso]
        · ext k; fin_cases k <;> simp [latticeIso, h0, h1]; omega
        · ext k; fin_cases k <;> simp [latticeIso, e0]
        · ext k; fin_cases k <;> simp [latticeIso, e0, h0, h1]; omega
      · refine ⟨true, 1, by norm_num, ?_, ?_, ?_, ?_⟩
        · ext k; fin_cases k <;> simp [latticeIso]
        · ext k; fin_cases k <;> simp [latticeIso, h0, h1]; omega
        · ext k; fin_cases k <;> simp [latticeIso, e0]
        · ext k; fin_cases k <;> simp [latticeIso, e0, h0, h1]; omega
  obtain ⟨swapYZ, sgn, hsgn, hP, hQ, hP', hQ'⟩ := hparams
  let Φ := realIsoHomeo p swapYZ sgn hsgn
  apply ambientIsotopic_conj Φ
  refine ⟨warp3DHomeo, warp3D_continuous false, warp3DHomeo_zero, ?_⟩
  obtain ⟨hcw, hcw'⟩ := curve_insertTwo_eq hn3 w i₀
  have hPhi_eq : ∀ x, Φ x = realIso p swapYZ sgn x := fun _ => rfl
  have hPhi_edge : Φ '' segment ℝ (toReal3 p) (toReal3 q) = stdEdge := by
    rw [show Φ '' _ = realIso p swapYZ sgn '' _ from rfl, realIso_image_segment,
      realIso_toReal3, realIso_toReal3, hP, hQ]
    unfold stdEdge toReal3
    congr 1 <;> (ext k; fin_cases k <;> simp)
  have hPhi_uturn : Φ '' (segment ℝ (toReal3 p) (toReal3 (p + e0)) ∪
      segment ℝ (toReal3 (p + e0)) (toReal3 (q + e0)) ∪
      segment ℝ (toReal3 (q + e0)) (toReal3 q)) = stdUTurn := by
    rw [Set.image_union, Set.image_union]
    simp only [hPhi_eq, realIso_image_segment, realIso_toReal3, hP, hQ, hP', hQ']
    unfold stdUTurn toReal3
    congr 1
    · congr 1 <;> (congr 1 <;> (ext k; fin_cases k <;> simp))
    · congr 1 <;> (ext k; fin_cases k <;> simp)
  rw [hcw', hcw]
  conv_lhs => rw [Set.image_union, Set.image_union, hPhi_uturn, warp3DHomeo_one_stdUTurn]
  conv_rhs => rw [Set.image_union, hPhi_edge]
  congr 1
  -- Show warp3DHomeo 1 acts as identity on every point of Φ '' Rest!
  have hfix : ∀ y ∈ Φ '' (⋃ (i : Fin n) (_ : i ≠ i₀),
      segment ℝ (toReal3 (w i)) (toReal3 (w (finRotate n i)))),
      warp3DHomeo 1 y = y := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨i, hi_ne, hz_seg⟩
    have hy_seg : Φ z ∈ segment ℝ (toReal3 (latticeIso p swapYZ sgn (w i)))
        (toReal3 (latticeIso p swapYZ sgn (w (finRotate n i)))) := by
      rw [← realIso_toReal3, ← realIso_toReal3, ← realIso_image_segment]
      exact ⟨z, hz_seg, rfl⟩
    have hA0 : latticeIso p swapYZ sgn (w i) 0 ≤ 0 := by
      unfold latticeIso; cases swapYZ <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] <;>
        (have := hle i; dsimp only [p] at *; omega)
    have hB0 : latticeIso p swapYZ sgn (w (finRotate n i)) 0 ≤ 0 := by
      unfold latticeIso; cases swapYZ <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero] <;>
        (have := hle (finRotate n i); dsimp only [p] at *; omega)
    have hAB_adj : Adjacent (latticeIso p swapYZ sgn (w i)) (latticeIso p swapYZ sgn (w (finRotate n i))) :=
      latticeIso_adjacent p swapYZ sgn hsgn (hadj i)
    have hAB_ne : ¬ ((latticeIso p swapYZ sgn (w i) = ![0, 0, 0] ∧
          latticeIso p swapYZ sgn (w (finRotate n i)) = ![0, 1, 0]) ∨
        (latticeIso p swapYZ sgn (w i) = ![0, 1, 0] ∧
          latticeIso p swapYZ sgn (w (finRotate n i)) = ![0, 0, 0])) := by
      rintro (⟨ha, _⟩ | ⟨ha, hb⟩)
      · rw [← hP] at ha
        exact hi_ne (hinj (latticeIso_inj p swapYZ sgn hsgn ha))
      · rw [← hQ] at ha; rw [← hP] at hb
        have h1 : i = finRotate n i₀ := hinj (latticeIso_inj p swapYZ sgn hsgn ha)
        have h2 : finRotate n i = i₀ := hinj (latticeIso_inj p swapYZ sgn hsgn hb)
        rw [h1] at h2
        have hv := congrArg Fin.val h2
        rw [finRotate_val_eq (by omega), finRotate_val_eq (by omega)] at hv
        have hi0lt := i₀.isLt
        split_ifs at hv <;> omega
    exact warp3DHomeo_fix_outside 1 (other_segment_disjoint hA0 hB0 hAB_adj hAB_ne hy_seg)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [hfix x hx]
  · intro hy; exact ⟨y, hy, hfix y hy⟩

end MinimalLatticeLengthening

theorem OMA.solution :
    OMA.R_minimal_lattice_length_six_crossing_knots_R1.H1 := by
  intro n w hw m K hK
  open MinimalLatticeLengthening in
  obtain ⟨i₀, M, hle, hi0, hi1⟩ := exists_extremal_edge hw
  refine ⟨insertTwo w i₀, insertTwo_mem_polygons hw hle hi0 hi1, ?_⟩
  have hiso := ambientIsotopic_insertTwo hw hle hi0 hi1
  rcases hK with h1 | h2
  · exact Or.inl (ambientIsotopic_trans hiso h1)
  · exact Or.inr (ambientIsotopic_trans hiso h2)
