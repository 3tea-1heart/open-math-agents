import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R2

-- Credit: @bigdog69-lab
/- Bernoulli's inequality with exponent 13/6 gives the scalar force envelope. Pairs sharing
   an endpoint with the closest pair obey a sharper bound, and at most six other pairs cross.
   Only distances and projections on the chosen pair are used. -/

/-- A tight tangent bound for the force over all distances. -/
theorem ljPeak (r : ℝ) (hr : 0 ≤ r) : 10 * (r^6 - 2) ≤ r^13 := by
  have h := one_add_mul_self_le_rpow_one_add (s := (r * (131/163))^6 - 1) (p := 13/6)
    (by linarith [pow_nonneg (show 0 ≤ r * (131/163) by positivity) 6]) (by norm_num)
  rw [add_sub_cancel, ← Real.rpow_natCast_mul (by positivity)] at h
  norm_num at h
  linarith [pow_nonneg hr 6]

theorem ljAll {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hle : s ≤ r) :
    (r^6 - 2) * s / r^14 ≤ 1/10 := by
  rw [div_le_iff₀ (pow_pos hr 14)]
  linarith [mul_le_mul (ljPeak r hr.le) hle hs (pow_nonneg hr.le 13)]

theorem ljEnd {d r s : ℝ} (hd : 99/100 ≤ d) (hr : 0 < r) (hs : 0 ≤ s) (h : 2*d*s ≤ r^2) :
    (r^6 - 2) * s / r^14 ≤ 1/15 := by
  rw [div_le_iff₀ (pow_pos hr 14)]
  have h15 : 15*s ≤ 8*r^2 := by linarith [mul_le_mul_of_nonneg_right hd hs, sq_nonneg r]
  rcases le_total 0 (r^6-2) with h6 | h6 <;>
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (r^6-4)), pow_pos hr 14]

open Finset in
/-- At most five pairs share an endpoint. At most six further pairs cross the cut. -/
theorem ljCut {N : ℕ} (z : Fin N → ℝ) (i j : Fin N) (hi : z i ≤ 0) (hj : 0 < z j)
    (hn : N ≤ 7) (F : Fin N → Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hai : ∀ b, 0 < z b → b ≠ j → F i b ≤ c)
    (haj : ∀ a, z a ≤ 0 → a ≠ i → F a j ≤ c)
    (hany : ∀ a b, z a ≤ 0 → 0 < z b → F a b ≤ 1/10) :
    (∑ a, ∑ b, if z a ≤ 0 ∧ 0 < z b ∧ (a ≠ i ∨ b ≠ j) then F a b else 0) ≤ 5*c + 6/10 := by
  have hL : i ∈ univ.filter (z · ≤ 0) := by simpa
  have hR : j ∈ univ.filter (0 < z ·) := by simpa
  have hs := card_filter_add_card_filter_not (s := univ) (z · ≤ 0)
  simp only [not_le, card_univ, Fintype.card_fin, ← card_erase_add_one hL,
    ← card_erase_add_one hR] at hs
  simp only [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter (z · ≤ 0), ← sum_filter (0 < z ·)]
  rw [← add_sum_erase _ _ hL, ← add_sum_erase _ _ hR, if_neg (by simp), zero_add]
  refine (add_le_add (sum_le_card_nsmul _ _ c fun b hb => ?_) (sum_le_card_nsmul _ _
    (c + #((univ.filter (0 < z ·)).erase j) * (1/10)) fun a ha => ?_)).trans ?_
  · simp at hb
    simpa [hb.1] using hai b hb.2 hb.1
  · simp at ha
    rw [← add_sum_erase _ _ hR, ← nsmul_eq_mul]
    refine add_le_add (by simpa [ha.1] using haj a ha.2 ha.1)
      (sum_le_card_nsmul _ _ _ fun b hb => ?_)
    simp at hb
    simpa [ha.1] using hany a b ha.2 hb.2
  · generalize #((univ.filter (z · ≤ 0)).erase i) = m at hs ⊢
    generalize #((univ.filter (0 < z ·)).erase j) = n at hs ⊢
    have h5 : m ≤ 5 := by omega
    have h6 : m * n ≤ 6 := by interval_cases m <;> omega
    have h1 : (m : ℝ) + n ≤ 5 := by exact_mod_cast (by omega : m + n ≤ 5)
    have h2 : (m : ℝ) * n ≤ 6 := by exact_mod_cast h6
    simp only [nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right h1 hc]

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R2.H2 := by
  intro N _ hn x hx i j hij near d z R
  have pos a b (h : a ≠ b) : 0 < dist (x a) (x b) := dist_pos.2 (hx.ne h)
  have hd : 0 < d := pos i j hij
  have e a b : 2*d*(z b - z a) = dist (x i) (x b)^2 - dist (x j) (x b)^2
      - (dist (x i) (x a)^2 - dist (x j) (x a)^2) := by
    simp only [z]
    field_simp
  have hzi : z i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  have hzj : 0 < z j := div_pos (by simpa using pow_pos (pos i j hij) 2) (by positivity)
  have proj a b : z b - z a ≤ dist (x a) (x b) := by
    have h := real_inner_le_norm (x j - x i) (x b - x a)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (x j), dist_comm (x b)] at h
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*d)
    rw [e]
    simp only [d, dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right] at h ⊢
    linarith
  have any a b (ha : z a ≤ 0) (hb : 0 < z b) :=
    ljAll (pos a b (by rintro rfl; linarith)) (by linarith) (proj a b)
  refine ⟨le_trans (ljCut z i j hzi hzj hn _ (1/10) (by norm_num) ?_ ?_ any) (by norm_num),
    fun h => le_trans (ljCut z i j hzi hzj hn _ (1/15) (by norm_num) ?_ ?_ any) (by norm_num)⟩
  · exact fun b hb _ => any i b hzi hb
  · exact fun a ha _ => any a j ha hzj
  · intro b hb hbj
    have := near j b hbj.symm
    refine ljEnd h (pos i b (by rintro rfl; linarith)) (by linarith) ?_
    rw [e, dist_self, dist_comm (x j) (x i)]
    nlinarith
  · intro a ha hai
    have := near i a hai.symm
    refine ljEnd h (pos a j (by rintro rfl; linarith)) (by linarith) ?_
    rw [e, dist_self, dist_comm (x a)]
    nlinarith
