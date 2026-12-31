import OMAReductions.R_Green66_green_66_R1_H2_R1
-- Credit: @julianibarz
-- Shorter proof: @minimumnz
-- Reuses the interval lemma from our Green66.green_66.R2.H1 submission.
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

theorem OMA.solution : OMA.R_Green66_green_66_R1_H2_R1.H1 := by
  intro improve C _ hC
  obtain ⟨B,hB⟩ := eventually_atTop.mp hC
  let k := ⌊C⌋₊ + 1
  have hk : C ≤ (k : ℝ) := by simpa [k] using (Nat.lt_floor_add_one C).le
  have weak : ∃ b : ℕ, ∀ m : ℕ, b ≤ m →
      ∃ n, Green66.IsSumOfTwoSquares n ∧ n ≤ m ∧ (m - n)^4 ≤ k^4*m := by
    refine ⟨⌊B⌋₊ + 1, fun m hm => ?_⟩
    obtain ⟨n,hs,lo,hi⟩ := hB m ((Nat.lt_floor_add_one B).le.trans (by exact_mod_cast hm))
    have hn : n ≤ m := by exact_mod_cast hi
    refine ⟨n,hs,hn,?_⟩
    have e := pow_le_pow_left₀ (sub_nonneg.mpr hi)
      ((sub_le_comm.mp lo).trans (mul_le_mul_of_nonneg_right hk (by positivity))) 4
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Nat.cast_sub hn] at e
    norm_num at e
    exact_mod_cast e
  obtain ⟨m,h⟩ := improve k (by simp [k]) weak
  filter_upwards [eventually_ge_atTop (m : ℝ)] with x hx
  obtain ⟨n,hs,hn,hp⟩ := h _ (Nat.le_floor hx)
  exact ⟨n,hs,OMA.floorFourthGap ((Nat.cast_nonneg m).trans hx) hn hp⟩
