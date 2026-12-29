import OMAStatements.S_mo_284928

-- Problem: mo-284928
-- Upstream: https://mathoverflow.net/questions/284928
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_284928

open Real Set S_mo_284928

lemma abs_rpow_sub {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ a - y ^ a| ≤ |x - y| ^ a := by
  have ord {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) : |u ^ a - v ^ a| ≤ |u - v| ^ a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hv h ha)), abs_of_nonneg (sub_nonneg.mpr h)]
    have he := rpow_add_le_add_rpow (sub_nonneg.mpr h) hv ha ha'
    rw [sub_add_cancel] at he; linarith
  rcases le_total y x with h | h
  · exact ord hy h
  · rw [abs_sub_comm (x ^ a), abs_sub_comm x]; exact ord hx h

noncomputable def driver (a t : ℝ) : ℝ := 1 + (max (t - 1) 0) ^ a

noncomputable def integrand (z : ℝ) : ℝ := min 1 ((max (1 - z) 0) ^ (1 / 2 : ℝ))

lemma driver_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (s t : ℝ) :
    |driver a t - driver a s| ≤ |t - s| ^ a := by
  unfold driver; rw [add_sub_add_left_eq_sub]
  refine (abs_rpow_sub ha ha' (le_max_right _ _) (le_max_right _ _)).trans
    (rpow_le_rpow (abs_nonneg _) ?_ ha)
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (c := (0 : ℝ)) (t - 1) (s - 1)

lemma integrand_holder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1 / 2) : Holder β univ integrand :=
  ⟨1, zero_le_one, fun s _ t _ => by
    rw [one_mul]
    have hnn (z : ℝ) : 0 ≤ integrand z := le_min zero_le_one (rpow_nonneg (le_max_right _ _) _)
    have hbd (z : ℝ) : integrand z ≤ 1 := min_le_left _ _
    by_cases h : |t - s| ≤ 1
    · refine (?_ : |integrand t - integrand s| ≤ |t - s| ^ (1 / 2 : ℝ)).trans
        (rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h hβ.le hβ'.le)
      calc _ ≤ |(max (1 - t) 0) ^ (1 / 2 : ℝ) - (max (1 - s) 0) ^ (1 / 2 : ℝ)| := by
            unfold integrand
            simpa [sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] using
              abs_min_sub_min_le_max (1 : ℝ) _ 1 _
        _ ≤ |max (1 - t) 0 - max (1 - s) 0| ^ (1 / 2 : ℝ) :=
            abs_rpow_sub (by norm_num) (by norm_num) (le_max_right _ _) (le_max_right _ _)
        _ ≤ _ := rpow_le_rpow (abs_nonneg _) (by
            have hm := abs_max_sub_max_le_abs (c := (0 : ℝ)) (1 - t) (1 - s)
            rwa [show (1 - t) - (1 - s) = -(t - s) by ring, abs_neg] at hm) (by norm_num)
    · exact (abs_le.mpr ⟨by linarith [hnn t, hbd s], by linarith [hbd t, hnn s]⟩ : |integrand t - integrand s| ≤ 1).trans
        (by simpa using rpow_le_rpow zero_le_one (le_of_not_ge h) hβ.le)⟩

lemma no_power_bound {r p K : ℝ} (hrp : r < p) (hK : 0 ≤ K)
    (hbound : ∀ h : ℝ, 0 < h → h ≤ 1 / 2 → h ^ r ≤ K * h ^ p) : False := by
  let d := p - r; have hd : 0 < d := sub_pos.mpr hrp
  let z := (K + 2)⁻¹; have hz : 0 < z := by positivity
  let h := min (1 / 2) (z ^ d⁻¹); have hh : 0 < h := lt_min (by norm_num) (rpow_pos_of_pos hz _)
  have hhd : h ^ d ≤ z := by
    calc h ^ d ≤ (z ^ d⁻¹) ^ d := rpow_le_rpow hh.le (min_le_right _ _) hd.le
      _ = z := by rw [← rpow_mul hz.le, inv_mul_cancel₀ hd.ne', rpow_one]
  have hb := hbound h hh (min_le_left _ _)
  rw [show p = d + r by dsimp [d]; ring, rpow_add hh] at hb
  have hle : 1 ≤ K * h ^ d := le_of_mul_le_mul_right (by simpa [mul_assoc] using hb) (rpow_pos_of_pos hh r)
  have hzlt : K * z < 1 := by
    dsimp [z]; rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  exact (not_lt_of_ge hle) ((mul_le_mul_of_nonneg_left hhd hK).trans_lt hzlt)

end OMA.Aux_mo_284928

open Real Set OMA.S_mo_284928 OMA.Aux_mo_284928 in
theorem OMA.solution : type_of% @OMA.S_mo_284928.main := by
  intro a ha ha'
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  refine ⟨driver a, integrand, fun g hg hgh hg0 => ?_⟩
  intro x A B Y
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : x t = driver a t := by dsimp [x]; rw [hg0 t ht, add_zero]
  have hxL (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) : x (1 - h) = 1 := by
    rw [hx _ ⟨by linarith, by linarith⟩, driver, max_eq_right (by linarith), zero_rpow ha0.ne', add_zero]
  have hxR (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) : x (1 + h) = 1 + h ^ a := by
    rw [hx _ ⟨by linarith, by linarith⟩, driver, add_sub_cancel_left, max_eq_left hh]
  have hYL (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2) : Y (1 - h) = h ^ (1 / 2 : ℝ) := by
    have hI : B (1 - h) = 1 - h := by
      calc B (1 - h) = ∫ _ in (0 : ℝ)..(1 - h), (1 : ℝ) := by
            apply intervalIntegral.integral_congr; rw [uIcc_of_le (by linarith)]
            intro s hs
            rw [hx s ⟨hs.1, by linarith [hs.2]⟩, driver, max_eq_right (by linarith [hs.2]),
              zero_rpow ha0.ne', add_zero]
        _ = 1 - h := by simp
    have hb : h ^ (1 / 2 : ℝ) ≤ 1 := by simpa using rpow_le_rpow hh (by linarith : h ≤ 1) (by norm_num)
    dsimp [Y]; rw [hI, integrand, show 1 - (1 - h) = h by ring, max_eq_left hh, min_eq_right hb]
  have hcont : Continuous x :=
    (continuous_const.add (((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ => Or.inr ha0.le)).add hg
  have hholder : Holder a (Icc 0 3) x := by
    obtain ⟨C, hC, h⟩ := hgh
    exact ⟨1 + C, by positivity, fun s hs t ht => by
      dsimp [x]
      rw [show driver a t + g t - (driver a s + g s) = (driver a t - driver a s) + (g t - g s) by ring,
        add_mul, one_mul]
      exact (abs_add_le ..).trans (add_le_add (driver_bound ha0.le ha1 s t) (h s hs t ht))⟩
  have hrough : Rough a x A := by
    obtain ⟨C, hC, h⟩ := hholder
    refine ⟨hcont.continuousOn, ⟨C, hC, h⟩, fun _ _ _ => by dsimp [A]; ring, C ^ 2 / 2, by positivity,
      fun s hs t ht => ?_⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (h s hs t ht) 2
    rw [sq_abs, mul_pow, ← rpow_mul_natCast (abs_nonneg _), Nat.cast_ofNat, mul_comm a] at hsq
    dsimp [A]; rw [abs_of_nonneg (by positivity)]; linarith only [hsq]
  have hx1 : x 1 = 1 := by simpa using hxL 0 le_rfl (by norm_num)
  have hY1 : Y 1 = 0 := by simpa using hYL 0 le_rfl (by norm_num)
  have hm1 : (1 : ℝ) ∈ Icc 0 3 := ⟨by norm_num, by norm_num⟩
  refine ⟨hrough, fun _ => integrand_holder, ?_, ?_⟩
  · rintro ⟨D, _, C, hC, hrem⟩
    exact no_power_bound (r := 1 / 2) (p := 2 * a) (K := C) (by linarith) hC fun h hh hh' => by
      have hb := hrem (1 - h) ⟨by linarith, by linarith⟩ 1 hm1 (by linarith)
      rw [hxL h hh.le hh', hx1, hYL h hh.le hh', hY1, sub_self, mul_zero, sub_zero, zero_sub,
        abs_neg, abs_of_nonneg (rpow_nonneg hh.le _), show 1 - (1 - h) = h by ring] at hb
      exact hb
  · rintro ⟨D, I, _, p, C, hp, hC, hrem⟩
    let q := (1 / 2 : ℝ) ^ a
    have hq : 0 < q := rpow_pos_of_pos (by norm_num) _
    have hq' : q < 1 := rpow_lt_one (by norm_num) (by norm_num) ha0
    have hqd : 0 < q - q ^ 2 := by nlinarith [mul_pos hq (sub_pos.mpr hq')]
    exact no_power_bound (r := a + 1 / 2) (p := 1) (K := 12 * C / (q - q ^ 2)) (by linarith) (by positivity)
      fun h hh hh' => by
        have hs : (1 - h : ℝ) ∈ Icc 0 3 := ⟨by linarith, by linarith⟩
        have hloc {s t : ℝ} (hsm : s ∈ Icc 0 3) (htm : t ∈ Icc 0 3) (hst : s < t) (hl : t - s ≤ 2 * h) :
            |I t - I s - Y s * (x t - x s) - D s * A s t| ≤ 2 * C * h :=
          (hrem s hsm t htm hst).trans <|
            (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge (sub_pos.mpr hst) (by linarith) hp.le) hC).trans
              (by rw [rpow_one]; nlinarith [mul_le_mul_of_nonneg_left hl hC])
        have h1 := hloc hs hm1 (by linarith) (by linarith)
        simp only [A, hx1, hxL h hh.le hh', sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, sub_zero] at h1
        have hcmp {k : ℝ} (hk : 0 < k) (hk' : k ≤ h) :
            |h ^ (1 / 2 : ℝ) * k ^ a + (D (1 - h) - D 1) * ((k ^ a) ^ 2 / 2)| ≤ 6 * C * h := by
          have ht : (1 + k : ℝ) ∈ Icc 0 3 := ⟨by linarith, by linarith⟩
          have hst := hloc hs ht (by linarith) (by linarith)
          have hut := hloc hm1 ht (by linarith) (by linarith)
          simp only [A, hxR k hk.le (hk'.trans hh'), hxL h hh.le hh', hYL h hh.le hh', hx1, hY1,
            add_sub_cancel_left, zero_mul, sub_zero] at hst hut
          obtain ⟨hfl, hfu⟩ := abs_le.mp h1
          obtain ⟨hsl, hsu⟩ := abs_le.mp hst
          obtain ⟨hul, huu⟩ := abs_le.mp hut
          exact abs_le.mpr ⟨by linarith only [hfl, hsu, hul], by linarith only [hfu, hsl, huu]⟩
        have hbig := hcmp hh le_rfl
        have hsm := hcmp (by linarith : 0 < h / 2) (by linarith)
        rw [show h / 2 = (1 / 2) * h by ring, mul_rpow (by norm_num) hh.le] at hsm
        have hsc := mul_le_mul_of_nonneg_left (abs_le.mp hbig).1 (sq_nonneg q)
        have hcb : q ^ 2 * (6 * C * h) ≤ 6 * C * h :=
          by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq'.le), show 0 ≤ 6 * C * h by positivity]
        have hcn : (q - q ^ 2) * (h ^ (1 / 2 : ℝ) * h ^ a) ≤ 12 * C * h := by
          calc _ = (h ^ (1 / 2 : ℝ) * (q * h ^ a) + (D (1 - h) - D 1) * ((q * h ^ a) ^ 2 / 2)) -
                q ^ 2 * (h ^ (1 / 2 : ℝ) * h ^ a + (D (1 - h) - D 1) * ((h ^ a) ^ 2 / 2)) := by ring
            _ ≤ _ := by linarith only [hsc, (abs_le.mp hsm).2, hcb]
        rw [rpow_one, rpow_add hh]
        calc h ^ a * h ^ (1 / 2 : ℝ) ≤ 12 * C * h / (q - q ^ 2) :=
              (le_div_iff₀ hqd).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hcn)
          _ = _ := by ring
