import OMAStatements.S_oeis_a120863

namespace OMA.P_oeis_a120863

open OMA.S_oeis_a120863

noncomputable def a (n : ℕ) : ℤ := ⌊alpha * (n : ℝ)⌋

theorem alpha_sq : alpha ^ 2 = alpha + 3 := by
  unfold alpha
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

theorem alpha_bounds : 2 < alpha ∧ 3 * alpha < 7 := by
  unfold alpha
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have h2 := Real.sqrt_nonneg 13
  constructor <;> nlinarith

theorem a_mono : Monotone a := fun _ _ h =>
  Int.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith [alpha_bounds.1]))

theorem f_linear (n : ℕ) : (f n : ℤ) = 4 * (n : ℤ) + 3 * a n + 3 := by
  have h : ((11 + 3 * Real.sqrt 13) / 2) * (n : ℝ) =
      ((4 * (n : ℤ) + 3 * a n : ℤ) : ℝ) + 3 * Int.fract (alpha * (n : ℝ)) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, a, Int.fract, alpha]
    ring
  have ha : 0 ≤ a n := Int.floor_nonneg.mpr
    (mul_nonneg (by linarith [alpha_bounds.1]) (Nat.cast_nonneg n))
  unfold f
  rw [h, Int.floor_intCast_add, add_sub_cancel_right]
  exact Int.toNat_of_nonneg (by omega)

theorem a_step (n : ℕ) : a (f n) = 7 * a n + 9 * (n : ℤ) + 6 := by
  have ht0 := Int.fract_nonneg (alpha * (n : ℝ))
  have ht1 := Int.fract_lt_one (alpha * (n : ℝ))
  have hc : (f n : ℝ) = 4 * (n : ℝ) + 3 * (a n : ℝ) + 3 := by exact_mod_cast f_linear n
  have ha : (a n : ℝ) = alpha * (n : ℝ) - Int.fract (alpha * (n : ℝ)) := by
    simp only [a, Int.fract]; ring
  have he : alpha * (f n : ℝ) = 7 * (a n : ℝ) + 9 * (n : ℝ) +
      (3 * alpha + (7 - 3 * alpha) * Int.fract (alpha * (n : ℝ))) := by
    rw [hc, ha]; linear_combination 3 * (n : ℝ) * alpha_sq
  exact Int.floor_eq_iff.mpr (by
    push_cast; rw [he]
    constructor <;> nlinarith [alpha_bounds.1, alpha_bounds.2])

theorem f_recurrence (n : ℕ) : f (f n) + n = 11 * f n := by
  have h := f_linear (f n); rw [a_step] at h; have := f_linear n; omega

theorem f_gt (n : ℕ) : n < f n := by
  have := f_linear n
  have : 0 ≤ a n := Int.floor_nonneg.mpr
    (mul_nonneg (by linarith [alpha_bounds.1]) (Nat.cast_nonneg n))
  omega

theorem f_gap {n m : ℕ} (h : n < m) : f n + 4 ≤ f m := by
  have := f_linear n; have := f_linear m; have := a_mono h.le; omega

theorem f_strict : StrictMono f := fun _ _ h => by have := f_gap h; omega

theorem row_step_aux (n h : ℕ) :
    row n (h + 2) = f (row n (h + 1)) ∧ row n (h + 3) = f (row n (h + 2)) := by
  induction h with
  | zero =>
    refine ⟨rfl, ?_⟩
    change 11 * f n - n = f (f n)
    have := f_recurrence n; omega
  | succ h ih =>
    refine ⟨ih.2, ?_⟩
    change 11 * row n (h + 3) - row n (h + 2) = f (row n (h + 3))
    rw [ih.2]; have := f_recurrence (row n (h + 2)); omega

theorem d_step (g h : ℕ) : D g (h + 2) = f (D g (h + 1)) := (row_step_aux _ h).1

def unused (g : ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∀ r, 1 ≤ r → r < g → ∀ h, 1 ≤ h → D r h ≠ n}

theorem unused_nonempty (g : ℕ) : (unused g).Nonempty := by
  let m := (Finset.range g).sup (D · 1)
  refine ⟨f m + 1, by omega, fun r _ hrg h hh heq => ?_⟩
  match h with
  | 0 => omega
  | 1 =>
    have := Finset.le_sup (f := (D · 1)) (Finset.mem_range.2 hrg)
    have := f_gt m; omega
  | t + 2 =>
    rw [d_step] at heq
    rcases le_or_gt (D r (t + 1)) m with h' | h'
    · have := f_strict.monotone h'; omega
    · have := f_gap h'; omega

theorem start_least (g : ℕ) : IsLeast (unused g) (D g 1) := by
  have he : D g 1 = sInf (unused g) := by rw [D, row, rowStart]; rfl
  rw [he]
  exact ⟨Nat.sInf_mem (unused_nonempty g), fun _ => Nat.sInf_le⟩

theorem start_strict {g r : ℕ} (hg : 1 ≤ g) (hgr : g < r) : D g 1 < D r 1 :=
  lt_of_le_of_ne
    ((start_least g).2 ⟨(start_least r).1.1, fun i hi hig => (start_least r).1.2 i hi (hig.trans hgr)⟩)
    ((start_least r).1.2 g hg hgr 1 le_rfl)

theorem start_ge (g : ℕ) (hg : 1 ≤ g) : g ≤ D g 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, g = t + 1 := ⟨g - 1, by omega⟩
  induction t with
  | zero => exact (start_least 1).1.1
  | succ t ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (start_strict (by omega) (by omega)))

theorem earlier {n g : ℕ} (hn : 0 < n) (hng : n < D g 1) :
    ∃ r, 1 ≤ r ∧ r < g ∧ ∃ h, 1 ≤ h ∧ D r h = n := by
  classical by_contra! h; exact hng.not_ge ((start_least g).2 ⟨hn, h⟩)

theorem d_ge (g h : ℕ) : h + 1 ≤ D g (h + 1) := by
  induction h with
  | zero => exact (start_least g).1.1
  | succ h ih => rw [d_step]; have := f_gt (D g (h + 1)); omega

theorem start_not_step (g n : ℕ) (hn : 0 < n) : f n ≠ D g 1 := fun he => by
  obtain ⟨r, hr, hrg, h, hh, hd⟩ := earlier hn (he ▸ f_gt n)
  obtain ⟨t, rfl⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
  exact (start_least g).1.2 r hr hrg (t + 2) (by omega) (by rw [d_step, hd, he])

theorem indices_unique (h : ℕ) : ∀ g r t, 1 ≤ g → 1 ≤ r →
    D g (h + 1) = D r (t + 1) → g = r ∧ h = t := by
  induction h with
  | zero =>
    intro g r t hg hr he
    cases t with
    | zero =>
      refine ⟨?_, rfl⟩; by_contra h
      rcases lt_or_gt_of_ne h with h' | h'
      · exact (start_strict hg h').ne he
      · exact (start_strict hr h').ne he.symm
    | succ t =>
      rw [d_step] at he
      exact (start_not_step g _ (by have := d_ge r t; omega) he.symm).elim
  | succ h ih =>
    intro g r t hg hr he
    cases t with
    | zero =>
      rw [d_step] at he
      exact (start_not_step r _ (by have := d_ge g h; omega) he).elim
    | succ t =>
      rw [d_step, d_step] at he
      obtain ⟨rfl, rfl⟩ := ih g r t hg hr (f_strict.injective he)
      exact ⟨rfl, rfl⟩

theorem interspersed (g r : ℕ) (hg : 1 ≤ g) (hgr : g < r) :
    ∃ h, 1 ≤ h ∧ ∀ t, D g (h + t) < D r (1 + t) ∧ D r (1 + t) < D g (h + t + 1) := by
  classical
  have he : ∃ h, D r 1 < D g (h + 1) := ⟨D r 1, by have := d_ge g (D r 1); omega⟩
  let h := Nat.find he
  have hr : D r 1 < D g (h + 1) := Nat.find_spec he
  have hp : 1 ≤ h := by
    by_contra! hh; rw [show h = 0 by omega] at hr; exact (start_strict hg hgr).asymm hr
  have hl : D g h < D r 1 := by
    have := le_of_not_gt (Nat.find_min he (show h - 1 < h by omega))
    rw [Nat.sub_add_cancel hp] at this
    exact lt_of_le_of_ne this ((start_least r).1.2 g hg hgr h hp)
  refine ⟨h, hp, fun t => ?_⟩
  induction t with
  | zero => exact ⟨hl, hr⟩
  | succ t ih =>
    refine ⟨?_, ?_⟩
    · rw [show h + (t + 1) = (h + t - 1) + 2 by omega, show 1 + (t + 1) = t + 2 by omega,
        d_step, d_step, show h + t - 1 + 1 = h + t by omega]
      exact f_strict (Nat.add_comm 1 t ▸ ih.1)
    · rw [show 1 + (t + 1) = t + 2 by omega, show h + (t + 1) + 1 = (h + t) + 2 by omega,
        d_step, d_step]
      exact f_strict (Nat.add_comm 1 t ▸ ih.2)

noncomputable def m (n : ℕ) : ℤ := 2 * (a n + 1) - (n : ℤ)
noncomputable def k (n : ℕ) : ℤ := (a n + 1) ^ 2 - (a n + 1) * (n : ℤ) - 3 * (n : ℤ) ^ 2

theorem k_step (n : ℕ) : k (f n) = k n := by simp only [k, a_step, f_linear]; ring

theorem positive_solution {n : ℕ} (hn : 0 < n) : 0 < k n ∧ 0 < m n - k n - 1 := by
  have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := Real.sqrt 13 * (n : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg 13) hnr
  have hxs : x ^ 2 = 13 * (n : ℝ) ^ 2 := by simp [x, mul_pow]
  have hfl₁ : (a n : ℝ) ≤ alpha * (n : ℝ) := Int.floor_le _
  have hfl₂ : alpha * (n : ℝ) < (a n : ℝ) + 1 := Int.lt_floor_add_one _
  have hm : (m n : ℝ) = 2 * ((a n : ℝ) + 1) - (n : ℝ) := by simp [m]
  have hax : 2 * (alpha * (n : ℝ)) = (n : ℝ) + x := by simp [x, alpha]; ring
  have hml : (m n : ℝ) - 2 < x := lt_of_le_of_ne (by linarith) fun he =>
    (irrational_mul_natCast_iff.mpr ⟨hn.ne', (by decide : Nat.Prime 13).irrational_sqrt⟩).ne_int
      (m n - 2) (by push_cast; exact he.symm)
  have hmu : x < (m n : ℝ) := by linarith
  have ha : (n : ℤ) ≤ a n := Int.le_floor.mpr (by push_cast; nlinarith [alpha_bounds.1])
  have har : (n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha
  have hk : 4 * (k n : ℝ) = (m n : ℝ) ^ 2 - 13 * (n : ℝ) ^ 2 := by
    exact_mod_cast (show 4 * k n = m n ^ 2 - 13 * (n : ℤ) ^ 2 by unfold k m; ring)
  have h1 := (sq_lt_sq₀ hx0 (hx0.trans hmu.le)).2 hmu
  have h2 := (sq_lt_sq₀ (by linarith : 0 ≤ (m n : ℝ) - 2) hx0).2 hml
  exact ⟨by exact_mod_cast (show 0 < (k n : ℝ) by linarith only [h1, hk, hxs]),
    by exact_mod_cast (show 0 < (m n : ℝ) - (k n : ℝ) - 1 by nlinarith only [h2, hk, hxs])⟩

theorem row_fixed_k (g : ℕ) :
    ∃ k : ℤ, 0 < k ∧ ∀ h, 1 ≤ h → ∃ j : ℤ, 0 < j ∧
      (j + k + 1) ^ 2 - 4 * k = 13 * (D g h : ℤ) ^ 2 := by
  have dk : ∀ t, k (D g (t + 1)) = k (D g 1) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [d_step, k_step, ih]
  refine ⟨k (D g 1), (positive_solution (start_least g).1.1).1, fun h hh => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
  rw [← dk t]
  refine ⟨m (D g (t + 1)) - k (D g (t + 1)) - 1,
    (positive_solution (by have := d_ge g t; omega)).2, ?_⟩
  unfold k m; ring

end OMA.P_oeis_a120863

open OMA.S_oeis_a120863 OMA.P_oeis_a120863 in
theorem OMA.solution : type_of% @OMA.S_oeis_a120863.main := by
  refine ⟨le_antisymm ((start_least 1).2 ⟨by omega, fun _ hr hr' => by omega⟩) (start_least 1).1.1,
    fun g _ => start_least g, ?_, interspersed, fun g _ => row_fixed_k g⟩
  intro n hn
  obtain ⟨g, h, hg, hh, he⟩ : ∃ g h, 1 ≤ g ∧ 1 ≤ h ∧ D g h = n := by
    rcases eq_or_lt_of_le (start_ge n hn) with h | h
    · exact ⟨n, 1, hn, le_rfl, h.symm⟩
    · obtain ⟨g, hg, _, t, ht, he⟩ := earlier hn h
      exact ⟨g, t, hg, ht, he⟩
  refine ⟨(g, h), ⟨hg, hh, he⟩, ?_⟩
  rintro ⟨r, t⟩ ⟨hr, ht, he'⟩
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨rfl, rfl⟩ := indices_unique h g r t hg hr (he.trans he'.symm)
  rfl
