import OMAStatements.S_mo_172499
import Mathlib

open MeasureTheory (volume) in
open OMA.S_mo_172499 intervalIntegral Real unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_172499.main := by
  intro g hA
  have z0 := unitInterval.zero_mem
  have o1 := unitInterval.one_mem
  have ii : ∀ y ∈ I, ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable (fun t => g t y) volume a b :=
    fun y hy a ha b hb => ((hA.2.2 y hy).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have key : (∀ x ∈ I, ∀ y ∈ I, y < x → g x y = g x 0 + g 1 y - g 1 0) → ∀ x y, 0 ≤ y → y ≤ x → x ≤ 1 →
      payment g x y + payment g y x - payment g x 0 - payment g y 0
        = 2 * ((∫ t in 0..y, g t 0) - ∫ t in 0..y, (g 1 0 - g 1 t)) := by
    intro C1 x y hy0 hyx hx1
    have hy : y ∈ I := ⟨hy0, hyx.trans hx1⟩
    have hx : x ∈ I := ⟨hy0.trans hyx, hx1⟩
    have hK : IntervalIntegrable (fun t => g 1 0 - g 1 t) volume 0 y :=
      intervalIntegrable_const.sub ((ii 1 o1 0 z0 y hy).neg.congr_uIoo fun t ht =>
        (hA.2.1 1 o1 t (Set.uIcc_subset_Icc z0 hy (Set.uIoo_subset_uIcc_self ht))).symm)
    have low : ∀ z, y ≤ z → z ≤ 1 → ∫ t in 0..y, g t z = (∫ t in 0..y, (g 1 0 - g 1 t)) - y * g z 0 := by
      intro z hz hz1
      have hz' : z ∈ I := ⟨hy0.trans hz, hz1⟩
      rw [integral_congr_Ioo_of_le hy0 (g := fun t => g 1 0 - g 1 t - g z 0) fun t ht => ?_,
        integral_sub hK intervalIntegrable_const, integral_const, smul_eq_mul, sub_zero]
      have ht' : t ∈ I := ⟨ht.1.le, ht.2.le.trans hy.2⟩
      dsimp only
      rw [hA.2.1 t ht' z hz', C1 z hz' t ht' (ht.2.trans_le hz)]
      ring
    have e1 : (x - y) * g x y = (x - y) * (g x 0 + g 1 y - g 1 0) := by
      rcases hyx.eq_or_lt with rfl | h
      · simp
      · rw [C1 x hx y hy h]
    unfold payment
    rw [hA.2.1 y hy x hx, ← integral_add_adjacent_intervals (ii y hy 0 z0 y hy) (ii y hy y hy x hx),
      integral_congr_Ioo_of_le hyx (g := fun t => g t 0 + (g 1 y - g 1 0)) fun t ht => ?_,
      integral_add (ii 0 z0 y hy x hx) intervalIntegrable_const, integral_const, smul_eq_mul,
      low y le_rfl (hyx.trans hx1), low x hyx hx1,
      ← integral_interval_sub_left (ii 0 z0 0 z0 x hx) (ii 0 z0 0 z0 y hy)]
    · linear_combination e1
    · exact (C1 t ⟨hy0.trans ht.1.le, ht.2.le.trans hx1⟩ y hy ht.1).trans (add_sub_assoc ..)
  constructor
  · rintro ⟨a, b, h⟩
    have hS : ∀ x ∈ I, ∀ y ∈ I, payment g x y + payment g y x - payment g x 0 - payment g y 0 = 0 := by
      intro x hx y hy
      have p0 : ∀ z, payment g 0 z = 0 := by simp [payment]
      linarith [h x hx y hy, h x hx 0 z0, h 0 z0 y hy, h 0 z0 0 z0, p0 x, p0 y, p0 0]
    have C1 : ∀ x ∈ I, ∀ y ∈ I, y < x → g x y = g x 0 + g 1 y - g 1 0 := by
      intro x hx y hy hyx
      obtain ⟨L, hL⟩ : ∃ L, L = 4 / (x - y) := ⟨_, rfl⟩
      have hL0 : 0 < L := hL ▸ div_pos four_pos (sub_pos.2 hyx)
      have h4 : L * (x - y) = 4 := hL ▸ div_mul_cancel₀ _ (sub_pos.2 hyx).ne'
      have claim : ∀ n : ℕ, ∀ u v, 0 ≤ v → u ≤ 1 → x - y ≤ u - v →
          |g u v - g u 0 - (g 1 v - g 1 0)| ≤ (1/2) ^ n * 2 * exp (L * (1 + v - u)) := by
        intro n
        induction n with
        | zero =>
          intro u v hv hu hd
          have hu' : u ∈ I := ⟨by linarith, hu⟩
          have hv' : v ∈ I := ⟨hv, by linarith⟩
          have := one_le_exp (mul_nonneg hL0.le (by linarith : 0 ≤ 1 + v - u))
          linarith [abs_sub (g u v - g u 0) (g 1 v - g 1 0), abs_sub (g u v) (g u 0), abs_sub (g 1 v) (g 1 0),
            hA.1 u hu' v hv', hA.1 u hu' 0 z0, hA.1 1 o1 v hv', hA.1 1 o1 0 z0]
        | succ n ih =>
          intro u v hv hu hd
          have hvu : v < u := by linarith
          have hu' : u ∈ I := ⟨by linarith, hu⟩
          have hv' : v ∈ I := ⟨hv, by linarith⟩
          have s := hS u hu' v hv'
          have s' := hS 1 o1 v hv'
          unfold payment at s s'
          rw [hA.2.1 v hv' u hu'] at s
          rw [hA.2.1 v hv' 1 o1] at s'
          have eq : (u - v) * (g u v - g u 0 - (g 1 v - g 1 0))
              = -((∫ t in u..1, (g t v - g t 0 - (g 1 v - g 1 0)))
                + ∫ r in 0..v, (g u r - g u 0 - (g 1 r - g 1 0))) := by
            have sk : Set.EqOn (fun r => g u r - g u 0 - (g 1 r - g 1 0))
                (fun r => g r 1 - g r u - (g u 0 - g 1 0)) (Set.uIcc 0 v) := fun r hr => by
              have hr' : r ∈ I := Set.uIcc_subset_Icc z0 hv' hr
              dsimp only
              rw [hA.2.1 u hu' r hr', hA.2.1 1 o1 r hr']
              ring
            rw [integral_congr sk]
            simp (disch := apply_rules [IntervalIntegrable.sub, intervalIntegrable_const]) only
              [integral_sub, integral_const, smul_eq_mul]
            rw [← integral_interval_sub_left (ii v hv' 0 z0 1 o1) (ii v hv' 0 z0 u hu'),
              ← integral_interval_sub_left (ii 0 z0 0 z0 1 o1) (ii 0 z0 0 z0 u hu')]
            linear_combination s - s'
          have b1 := norm_integral_le_of_norm_le (μ := volume) (f := fun t => g t v - g t 0 - (g 1 v - g 1 0))
            (g := fun t => (1/2) ^ n * 2 * exp (L * (1 + v) + -L * t)) hu
            (.of_forall fun t ht => (ih t v hv ht.2 (by linarith [ht.1])).trans_eq (by ring_nf))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          have b2 := norm_integral_le_of_norm_le (μ := volume) (f := fun r => g u r - g u 0 - (g 1 r - g 1 0))
            (g := fun r => (1/2) ^ n * 2 * exp (L * (1 - u) + L * r)) hv
            (.of_forall fun r hr => (ih u r hr.1.le hu (by linarith [hr.2])).trans_eq (by ring_nf))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          have i1 := smul_integral_comp_add_mul (a := u) (b := 1) (fun w => (1/2) ^ n * 2 * exp w) (-L) (L * (1 + v))
          have i2 := smul_integral_comp_add_mul (a := 0) (b := v) (fun w => (1/2) ^ n * 2 * exp w) L (L * (1 - u))
          have h3 := mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans
            (by rw [← abs_of_pos (sub_pos.2 hvu), ← abs_mul, eq, abs_neg]; exact abs_add_le _ _)).trans
            (add_le_add b1 b2)) hL0.le
          rw [← mul_assoc, h4] at h3
          simp only [smul_eq_mul, integral_const_mul, integral_exp] at i1 i2 h3
          have hc : (0:ℝ) < (1/2) ^ n * 2 := by positivity
          ring_nf at i1 i2 h3 ⊢
          linarith [mul_pos hc (exp_pos (L * v)), mul_pos hc (exp_pos (L - L * u))]
      have := ge_of_tendsto' (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).mul_const 2).mul_const _) fun n => claim n x y hy.1 hx.2 le_rfl
      simp at this
      linarith
    refine ⟨C1, fun x hx => ?_⟩
    linarith [key C1 x x hx.1 le_rfl hx.2, hS x hx x hx]
  · rintro ⟨C1, C2⟩
    refine ⟨fun y => -payment g y 0, fun x => -payment g x 0, fun x hx y hy => ?_⟩
    dsimp only
    rcases le_total y x with h | h
    · linarith [key C1 x y hy.1 h hx.2, C2 y hy]
    · linarith [key C1 y x hx.1 h hy.2, C2 x hx]
