import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1

/-!
Simultaneous approximation with repeated and complementary entries.

Use one coordinate of the pigeonhole argument for each distinct positive
distance to the nearer endpoint of the unit interval. The endpoints are
exact for every denominator. Reflecting a numerator m to d - m handles
the other side of the interval with the same error.
-/

private noncomputable def cell {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) : Fin L :=
  ⟨⌊(x - ⌊x⌋₊) * (L : ℝ)⌋₊, by
    have h : 0 < (L : ℝ) := by exact_mod_cast hL
    apply (Nat.floor_lt (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) h.le)).mpr
    exact mul_lt_of_lt_one_left h (by linarith only [Nat.lt_floor_add_one x])⟩

private lemma same_cell {L : ℕ} {hL : 0 < L} {x y : ℝ} {hx : 0 ≤ x} {hy : 0 ≤ y}
    (he : cell hL hx = cell hL hy) :
    |(x - ⌊x⌋₊) - (y - ⌊y⌋₊)| < 1 / (L : ℝ) := by
  have h : 0 < (L : ℝ) := by exact_mod_cast hL
  let u := (x - ⌊x⌋₊) * (L : ℝ)
  let v := (y - ⌊y⌋₊) * (L : ℝ)
  have heq : ⌊u⌋₊ = ⌊v⌋₊ := congrArg Fin.val he
  have hu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hx)) h.le)
  have hv : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (mul_nonneg (sub_nonneg.mpr (Nat.floor_le hy)) h.le)
  have hu' := Nat.lt_floor_add_one u
  have hv' := Nat.lt_floor_add_one v
  rw [heq] at hu hu'
  rw [lt_div_iff₀ h, ← abs_of_pos h, ← abs_mul, sub_mul]
  change |u - v| < 1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma approximate {L : ℕ} (hL : 0 < L) (s : Finset ℝ) (hs : ∀ r ∈ s, 0 ≤ r) :
    ∃ d : ℕ, 0 < d ∧ d ≤ L ^ s.card ∧
      ∀ r ∈ s, ∃ m : ℕ, |(m : ℝ) - d * r| < 1 / (L : ℝ) := by
  let N := L ^ s.card
  let box : Fin (N + 1) → ↥s → Fin L :=
    fun k r => cell hL (mul_nonneg (Nat.cast_nonneg k.val) (hs r.val r.property))
  obtain ⟨a, b, hab, he⟩ : ∃ a b : Fin (N + 1), a < b ∧ box a = box b := by
    obtain ⟨u, v, hne, huv⟩ := Fintype.exists_ne_map_eq_of_card_lt box
      (by simp [N])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, huv⟩
    · exact ⟨v, u, h, huv.symm⟩
  have hab' : a.val < b.val := hab
  refine ⟨b.val - a.val, Nat.sub_pos_of_lt hab',
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.isLt),
    ?_⟩
  intro r hr
  refine ⟨⌊(b.val : ℝ) * r⌋₊ - ⌊(a.val : ℝ) * r⌋₊, ?_⟩
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab'.le) (hs r hr)
  rw [Nat.cast_sub (Nat.floor_mono hle), Nat.cast_sub hab'.le]
  have h := same_cell (congrFun he ⟨r, hr⟩)
  convert h using 2
  ring

private lemma reflect_approx {L d m : ℕ} {x : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (h : |(m : ℝ) - d * (1 - x)| < 1 / (L : ℝ)) :
    |((d - m : ℕ) : ℝ) - d * x| < 1 / (L : ℝ) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have err := h.trans_le ((div_le_one (by linarith : (0 : ℝ) < L)).mpr hL')
  have hm : (m : ℝ) < (d : ℝ) + 1 := by
    linarith only [(abs_lt.mp err).2, mul_nonneg (Nat.cast_nonneg d) hx]
  have hmd : m < d + 1 := by exact_mod_cast hm
  rw [Nat.cast_sub (Nat.le_of_lt_succ hmd)]
  rw [← abs_neg]
  convert h using 2
  ring

theorem OMA.solution : OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro ι inst L hL x hx
  let r (i : ι) := min (x i) (1 - x i)
  let s := (Finset.univ.image r).erase 0
  have hmem (i : ι) : r i ∈ Finset.univ.image r :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hs : ∀ y ∈ s, 0 ≤ y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
    exact le_min (hx i).1 (sub_nonneg.mpr (hx i).2)
  obtain ⟨d, hd, hb, ha⟩ := approximate hL s hs
  refine ⟨d, hd, hb, ?_⟩
  have each (i : ι) : ∃ m : ℕ, |(m : ℝ) - d * x i| < 1 / (L : ℝ) := by
    have small : ∃ m : ℕ, |(m : ℝ) - d * r i| < 1 / (L : ℝ) := by
      by_cases hz : r i = 0
      · refine ⟨0, ?_⟩
        rw [hz, mul_zero, Nat.cast_zero, sub_zero, abs_zero]
        positivity
      · exact ha (r i) (Finset.mem_erase.mpr ⟨hz, hmem i⟩)
    obtain ⟨m, hm⟩ := small
    rcases le_total (x i) (1 - x i) with h | h
    · rw [show r i = x i from min_eq_left h] at hm
      exact ⟨m, hm⟩
    · rw [show r i = 1 - x i from min_eq_right h] at hm
      exact ⟨d - m, reflect_approx hL (hx i).1 hm⟩
  choose f hf using each
  exact ⟨f, hf⟩
