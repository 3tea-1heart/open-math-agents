import OMAReductions.R_Green66_green_66_R2

-- Credit: @faddat
-- Shorter proof and reusable interval lemma: @minimumnz
open Filter

/-- Convert a discrete fourth-power gap into a real interval certificate. -/
lemma OMA.floorFourthGap {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (h : n ≤ ⌊x⌋₊)
    (p : 10000 * (⌊x⌋₊ + 1 - n)^4 ≤ ⌊x⌋₊) :
    (n : ℝ) ∈ Set.Icc (x - 1/10 * x^(1/4:ℝ)) x := by
  have e : (10 * ((⌊x⌋₊ + 1 - n : ℕ) : ℝ))^4 ≤ x := by
    apply le_trans _ (Nat.floor_le hx)
    rw [mul_pow]
    norm_num
    exact_mod_cast p
  have b := Real.rpow_le_rpow (by positivity) e (by norm_num : (0:ℝ) ≤ 1/4)
  rw [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.pow_rpow_inv_natCast (by positivity) (by decide)] at b
  rw [Nat.cast_sub (by omega)] at b
  push_cast at b
  exact ⟨by rw [one_div (4:ℝ)]; linarith [Nat.lt_floor_add_one x], (Nat.le_floor_iff hx).mp h⟩

theorem OMA.solution : OMA.R_Green66_green_66_R2.H1 := by
  rintro ⟨m, h⟩
  filter_upwards [eventually_ge_atTop (m : ℝ)] with x hx
  obtain ⟨n, hn, hs, hp⟩ := h _ (Nat.le_floor hx)
  exact ⟨n, hs, OMA.floorFourthGap ((Nat.cast_nonneg m).trans hx) hn hp⟩
