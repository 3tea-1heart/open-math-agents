import OMAStatements.S_mo_334112_c2

open OMA.S_mo_334112_c2

private theorem pmf_zero (ps : List ℝ) (m : ℕ) (h : ps.length < m) :
    bernoulliPMF ps m = 0 := by
  induction ps generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m => rfl
  | cons p ps ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons] at h
      rw [bernoulliPMF, ih (m + 1) (by omega), ih m (by omega)]
      ring

private theorem pmf_nonneg (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    (m : ℕ) : 0 ≤ bernoulliPMF ps m := by
  induction ps generalizing m with
  | nil => cases m <;> simp [bernoulliPMF]
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hq : 0 ≤ 1 - p := sub_nonneg.mpr h.2
    cases m with
    | zero => exact mul_nonneg hq (ht 0)
    | succ m => exact add_nonneg (mul_nonneg hq (ht (m + 1))) (mul_nonneg h.1 (ht m))

private theorem expect_cons (p : ℝ) (ps : List ℝ) (f : ℕ → ℝ) :
    expect (p :: ps) f = (1 - p) * expect ps f + p * expect ps (fun m => f (m + 1)) := by
  unfold expect
  simp only [List.length_cons]
  have hsplit (m : ℕ) :
      bernoulliPMF (p :: ps) m * f m =
        (1 - p) * (bernoulliPMF ps m * f m) +
          (match m with
           | 0 => 0
           | n + 1 => p * (bernoulliPMF ps n * f (n + 1))) := by
    cases m <;> simp [bernoulliPMF] <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ]
  conv_lhs =>
    arg 2
    rw [Finset.sum_range_succ']
  simp [pmf_zero ps (ps.length + 1) (by omega), Finset.mul_sum]

private theorem expect_mono (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1)
    {f g : ℕ → ℝ} (h : ∀ m, f m ≤ g m) : expect ps f ≤ expect ps g := by
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (pmf_nonneg ps hp m)

private theorem expect_bounds (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    expect ps (fun _ => 1) = 1 ∧
    0 ≤ expect ps (fun m => (m : ℝ)) ∧
    0 ≤ expect ps (fun m => (1 / 2 : ℝ) ^ m) ∧
    expect ps (fun m => (1 / 2 : ℝ) ^ m) * (2 + expect ps (fun m => (m : ℝ))) ≤ 2 := by
  induction ps with
  | nil => norm_num [expect, bernoulliPMF]
  | cons p ps ih =>
    obtain ⟨hp0, hp1⟩ := hp p (by simp)
    obtain ⟨hmass, hmean, hgen, hbound⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hshift : expect ps (fun m => ((m + 1 : ℕ) : ℝ)) =
        expect ps (fun m => (m : ℝ)) + 1 := by
      conv_rhs => rw [← hmass]
      unfold expect
      simp only [Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib]
    have hpow : expect ps (fun m => (1 / 2 : ℝ) ^ (m + 1)) =
        expect ps (fun m => (1 / 2 : ℝ) ^ m) * (1 / 2) := by
      simp only [expect, pow_succ, ← mul_assoc, Finset.sum_mul]
    simp only [expect_cons, hmass, hshift, hpow]
    have hfactor : 0 ≤ 1 - p / 2 := by linarith
    have hstep : (1 - p / 2) * (2 + expect ps (fun m => (m : ℝ)) + p) ≤
        2 + expect ps (fun m => (m : ℝ)) := by
      nlinarith [mul_nonneg hp0 hmean, sq_nonneg p]
    refine ⟨by ring, by nlinarith, ?_, ?_⟩
    · nlinarith [mul_nonneg hgen hfactor]
    · calc
        _ = expect ps (fun m => (1 / 2 : ℝ) ^ m) *
            ((1 - p / 2) * (2 + expect ps (fun m => (m : ℝ)) + p)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hstep hgen).trans hbound

theorem OMA.solution : type_of% @OMA.S_mo_334112_c2.main := by
  intro k hk α _ hα
  let r : ℝ := (1 / 2) ^ k
  let d : ℝ := (1 - α) * r
  have hr : 0 < r := pow_pos (by norm_num) _
  have hd : 0 < d := mul_pos (sub_pos.mpr hα) hr
  refine ⟨d / 2, by positivity, ?_⟩
  intro ps hp _ htail
  obtain ⟨hmass, hmean, _, hbound⟩ := expect_bounds ps hp
  have hexpect (f : ℕ → ℝ) (a : ℝ) :
      expect ps (fun m => a * (1 - f m)) = a * (1 - expect ps f) := by
    conv_rhs => rw [← hmass]
    simp only [expect, mul_comm a, ← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  have hlow : d ≤ expect ps (fun m => (1 / 2 : ℝ) ^ m) := by
    have hpoint (m : ℕ) : r * (1 - (if k < m then 1 else 0)) ≤ (1 / 2 : ℝ) ^ m := by
      split_ifs with hm
      · simpa using (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)
      · simp only [sub_zero, mul_one]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := expect_mono ps hp hpoint
    rw [hexpect] at h
    simpa only [d, mul_comm (1 - α) r] using
      (mul_le_mul_of_nonneg_left (sub_le_sub_left htail.le 1) hr.le).trans h
  have htrunc : 1 - expect ps (fun m => (1 / 2 : ℝ) ^ m) ≤
      expect ps (fun m => ((min m k : ℕ) : ℝ)) := by
    have h := expect_mono ps hp (f := fun m => 1 * (1 - (1 / 2 : ℝ) ^ m))
      (g := fun m => ((min m k : ℕ) : ℝ)) (fun m => by
        by_cases hm : m = 0
        · simp [hm]
        · have : (1 : ℝ) ≤ ((min m k : ℕ) : ℝ) := by
            exact_mod_cast (le_min (by omega) (by omega) : 1 ≤ min m k)
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
          linarith)
    rw [hexpect, one_mul] at h
    exact h
  let μ := expect ps (fun m => (m : ℝ))
  let g := expect ps (fun m => (1 / 2 : ℝ) ^ m)
  have hμ : 0 ≤ μ := hmean
  have hcap : d * (2 + μ) ≤ 2 :=
    (mul_le_mul_of_nonneg_right hlow (by positivity)).trans hbound
  have hloss : μ ≤ (1 - g) * (2 + μ) := by
    change g * (2 + μ) ≤ 2 at hbound
    linarith
  have hgn : 0 ≤ 1 - g := by
    nlinarith [mul_nonneg hμ (show 0 ≤ g from hlow.trans' hd.le),
      show g * (2 + μ) ≤ 2 from hbound]
  have hfinal := (mul_le_mul_of_nonneg_left hloss hd.le).trans
    (show d * ((1 - g) * (2 + μ)) ≤ 2 * (1 - g) by
      rw [mul_left_comm d]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hcap hgn)
  exact (show (d / 2) * μ ≤ 1 - g by linarith).trans htrunc
