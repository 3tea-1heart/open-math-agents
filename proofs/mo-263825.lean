import OMAStatements.S_mo_263825

/-!
An increasing time change integrates the reciprocal speed 1/(1+|g|^p). With g the identity it
gives the travel time; with g = min |s| B it is a global bijection whose inverse gives the slope.
The travel time stays bounded while the boundary slope takes every positive radius. At large
forcing T, plus or minus the slope (or its reflection) solves w' = |w|^p + T with w(1/2) ≥ T/2,
which is impossible since w^(1-p) would have to stay positive. Rolle’s theorem and Grönwall’s
inequality give uniqueness at zero forcing.
-/
noncomputable section
open Set Filter
namespace OMA.S_mo_263825

def clock (p : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ s in 0..y, (1+|g s|^p)⁻¹

lemma clock_deriv {p : ℝ} (hp : 0<p) {g : ℝ → ℝ} (hg : Continuous g) (y : ℝ) :
    HasDerivAt (clock p g) (1+|g y|^p)⁻¹ y :=
  (Continuous.integral_hasStrictDerivAt ((continuous_const.add
    (hg.abs.rpow_const fun _ ↦ Or.inr hp.le)).inv₀
    fun x ↦ (show 0 < 1+|g x|^p by positivity).ne') 0 y).hasDerivAt

lemma clock_mono {p : ℝ} (hp : 0<p) {g : ℝ → ℝ} (hg : Continuous g) : StrictMono (clock p g) :=
  strictMono_of_hasDerivAt_pos (clock_deriv hp hg) fun _ ↦ by positivity

lemma clock_neg (p B y : ℝ) :
    clock p (fun s ↦ min |s| B) (-y) = -clock p (fun s ↦ min |s| B) y := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=y) fun s ↦ (1+|min |s| B|^p)⁻¹
  simp only [abs_neg,neg_zero] at h
  exact (intervalIntegral.integral_symm (-y) 0).trans (congr_arg _ h.symm)

lemma clock_surj {p B : ℝ} (hp : 0<p) (hB : 0≤B) (hg : Continuous fun s : ℝ ↦ min |s| B) :
    Function.Surjective (clock p fun s ↦ min |s| B) := by
  intro y
  have hk : 0 < 1+B^p := by positivity
  have hm : Monotone fun x ↦ clock p (fun s ↦ min |s| B) x - x*(1+B^p)⁻¹ :=
    monotone_of_hasDerivAt_nonneg (fun x ↦ (clock_deriv hp hg x).sub (hasDerivAt_mul_const _))
      fun x ↦ sub_nonneg.2 <| inv_anti₀ (by positivity) <| by
        rw [abs_of_nonneg (le_min (abs_nonneg x) hB)]; gcongr; exact min_le_right ..
  have h := hm (show 0 ≤ |y| * (1+B^p) by positivity)
  have h0 : clock p (fun s ↦ min |s| B) 0 = 0 := intervalIntegral.integral_same
  simp only [h0,zero_mul,sub_zero,mul_inv_cancel_right₀ hk.ne'] at h
  exact intermediate_value_univ (-(|y| * (1+B^p))) (|y| * (1+B^p))
    (continuous_iff_continuousAt.2 fun x ↦ (clock_deriv hp hg x).continuousAt)
    (by rw [clock_neg]; exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)

lemma vanish {p c x : ℝ} (hp : 1<p) {v : ℝ → ℝ} (hv : ∀ t ∈ Icc c x, HasDerivAt v (-|v t|^p) t)
    (h0 : v c = 0) (hcx : c ≤ x) : v x = 0 := by
  have hc := HasDerivAt.continuousOn hv
  have hm : AntitoneOn v (Icc c x) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) hc
    (fun t ht ↦ (hv t (interior_subset ht)).hasDerivWithinAt) fun _ _ ↦ neg_nonpos.2 (by positivity)
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |v x|^(p-1)) hc
    (fun t ht ↦ (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0 (fun t ht ↦ ?_) x
    (right_mem_Icc.2 hcx)
  have ht := Ico_subset_Icc_self ht
  have h1 := hm (left_mem_Icc.2 hcx) ht ht.1
  have h2 := hm ht (right_mem_Icc.2 hcx) ht.2
  rw [h0] at h1
  have h3 : |v t| ≤ |v x| := by
    rw [abs_of_nonpos h1, abs_of_nonpos (h2.trans h1)]; exact neg_le_neg h2
  have h4 := Real.rpow_add_one' (abs_nonneg (v t)) (y := p-1) (by linarith)
  rw [sub_add_cancel] at h4
  rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, h4]
  gcongr

end OMA.S_mo_263825

open OMA.S_mo_263825 in
theorem OMA.solution : type_of% @OMA.S_mo_263825.main := by
  refine ⟨fun p hp ↦ ?_, fun x ↦ (1-x^2)/2, ?_⟩
  swap
  · have h (x : ℝ) : HasDerivAt (fun x ↦ (1-x^2)/2) (-x) x := by
      exact (((hasDerivAt_pow 2 x).const_sub 1).div_const 2).congr_deriv (by norm_num; ring)
    refine ⟨by norm_num, by norm_num, by norm_num, by nlinarith [Real.pi_gt_three],
      fun x hx ↦ by nlinarith [hx.1,hx.2], fun x ↦ ?_⟩
    rw [funext fun x ↦ (h x).deriv]
    simp; ring
  have hp0 : 0<p := by linarith
  have hp1 : 0 < p-1 := sub_pos.2 hp
  have ha : 0 < (p-1)⁻¹ := inv_pos.2 hp1
  have hD := clock_mono hp0 continuous_id
  have h0 : clock p id 0 = 0 := intervalIntegral.integral_same
  have h1 : 0 < clock p id 1 := h0 ▸ hD one_pos
  have hbound (b : ℝ) : clock p id b ≤ clock p id 1 + (p-1)⁻¹ := by
    rcases le_total b 1 with h | h
    · linarith [hD.monotone h]
    have hd (y : ℝ) (hy : y ∈ Ici (1:ℝ)) := (clock_deriv hp0 continuous_id y).add
      ((Real.hasDerivAt_rpow_const (p := -(p-1))
        (Or.inl (zero_lt_one.trans_le hy).ne')).mul_const (p-1)⁻¹)
    have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (HasDerivAt.continuousOn hd)
      (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt) (fun y hy ↦ ?_) self_mem_Ici h h
    · simp only [Pi.add_apply, Real.one_rpow, one_mul] at this
      linarith [mul_nonneg (Real.rpow_nonneg (zero_le_one.trans h) (-(p-1))) ha.le]
    have hy : 0<y := zero_lt_one.trans_le (interior_subset (s := Ici (1:ℝ)) hy)
    have hq := Real.rpow_pos_of_pos hy p
    rw [id, abs_of_pos hy, show -(p-1)-1 = -p by ring, Real.rpow_neg hy.le]
    linear_combination inv_anti₀ hq (show y^p ≤ 1+y^p by linarith) -
      (y^p)⁻¹ * mul_inv_cancel₀ hp1.ne'
  obtain ⟨T, hT, hT0, hTU⟩ := ((((tendsto_rpow_neg_atTop hp1).comp
    (tendsto_id.atTop_div_const two_pos)).eventually_lt_const (div_pos hp1 four_pos)).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop
    ((clock p id 1 + (p-1)⁻¹)^(p-1)⁻¹ * (clock p id 1 + (p-1)⁻¹))))).exists
  refine ⟨⟨T, hT0, fun ⟨u, hu⟩ ↦ ?_, fun R hR ↦ ?_⟩, fun u hu hl hr hd hdd ↦ ?_⟩
  · have key (w : ℝ → ℝ) (hw : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt w (|w x|^p+T) x)
        (h : T/2 ≤ w (1/2)) : False := by
      have hs : Icc (1/2:ℝ) (3/4) ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
      replace hw := fun x hx ↦ hw x (hs hx)
      have hm : MonotoneOn w (Icc (1/2:ℝ) (3/4)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (HasDerivAt.continuousOn hw)
          (fun x hx ↦ (hw x (interior_subset hx)).hasDerivWithinAt) fun _ _ ↦ by positivity
      have hl : (1/2:ℝ) ∈ Icc (1/2:ℝ) (3/4) := by norm_num
      have hr : (3/4:ℝ) ∈ Icc (1/2:ℝ) (3/4) := by norm_num
      have hpos (x) (hx : x ∈ Icc (1/2:ℝ) (3/4)) : 0 < w x :=
        (half_pos hT0).trans_le (h.trans (hm hl hx hx.1))
      have hd (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) (3/4)) :=
        ((hw x hx).rpow_const (p := -(p-1)) (Or.inl (hpos x hx).ne')).add
          (hasDerivAt_const_mul (p-1))
      have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (HasDerivAt.continuousOn hd)
        (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx ↦ ?_) hl hr
        (by norm_num)
      · simp only [Pi.add_apply] at this
        linarith [Real.rpow_le_rpow_of_nonpos (half_pos hT0) h (neg_nonpos.2 hp1.le),
          Real.rpow_nonneg (hpos _ hr).le (-(p-1)), show (T/2)^(-(p-1)) < (p-1)/4 from hT]
      have hx := hpos x (interior_subset hx)
      have hq := Real.rpow_pos_of_pos hx p
      rw [abs_of_pos hx, show -(p-1)-1 = -p by ring, Real.rpow_neg hx.le]
      have := mul_nonneg (mul_nonneg hp1.le hT0.le) (inv_nonneg.2 hq.le)
      linear_combination this - (p-1) * mul_inv_cancel₀ hq.ne'
    have hs : Icc (-(1/2):ℝ) (1/2) ⊆ Ioo (-1) 1 := Icc_subset_Ioo (by norm_num) (by norm_num)
    have hu' := fun x hx ↦ hu x (hs hx)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (deriv u) _ (by norm_num : (-(1/2):ℝ) < 1/2)
      (HasDerivAt.continuousOn hu') fun x hx ↦ hu' x (Ioo_subset_Icc_self hx)
    norm_num at hc
    have := Real.rpow_nonneg (abs_nonneg (deriv u c)) p
    rcases le_total (deriv u (1/2)) (-(T/2)) with h | h
    · exact key (-deriv u) (fun x hx ↦ by simpa using (hu x hx).neg) (le_neg_of_le_neg h)
    · exact key (fun x ↦ deriv u (-x)) (fun x hx ↦ by
        simpa [Function.comp_def] using
          (hu (-x) ⟨neg_lt_neg hx.2, neg_lt.1 hx.1⟩).comp x (hasDerivAt_neg x))
        (show T/2 ≤ deriv u (-(1/2)) by linarith)
  · have hC := le_max_left 1 (R/clock p id 1^(p-1)⁻¹)
    have hk := Real.rpow_pos_of_pos h1 (p-1)⁻¹
    obtain ⟨B, ⟨hB0, -⟩, hRval⟩ := intermediate_value_Icc (zero_le_one.trans hC)
      (((continuous_iff_continuousAt.2 fun x ↦ (clock_deriv hp0 continuous_id x).continuousAt
        ).rpow_const fun _ ↦ Or.inr ha.le).mul continuous_id).continuousOn
      (show R ∈ Icc _ _ from ⟨by simpa [h0, ha.ne'] using hR.le,
        ((div_le_iff₀' hk).1 (le_max_right ..)).trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow h1.le (hD.monotone hC) ha.le) (zero_le_one.trans hC))⟩)
    change clock p id B^(p-1)⁻¹*B = R at hRval
    have hB : 0<B := hB0.lt_of_ne fun e ↦ by simp [← e] at hRval; linarith
    have hL : 0 < clock p id B := h0 ▸ hD hB
    have hg : Continuous fun s : ℝ ↦ min |s| B := continuous_abs.min continuous_const
    let e := (clock_mono hp0 hg).orderIsoOfSurjective _ (clock_surj hp0 hB.le hg)
    have hGL : e.symm (clock p id B) = B := by
      rw [e.symm_apply_eq]
      exact intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hB.le] at hx; simp [abs_of_nonneg hx.1, min_eq_left hx.2]
    have hodd (y) : e.symm (-y) = -e.symm y := by
      rw [e.symm_apply_eq]
      change _ = clock p _ _
      rw [clock_neg]; exact congr_arg _ (e.apply_symm_apply y).symm
    have hGd (y) : HasDerivAt e.symm (1+(min |e.symm y| B)^p) y := by
      simpa [abs_of_nonneg (le_min (abs_nonneg _) hB.le)] using
        (clock_deriv hp0 hg (e.symm y)).of_local_left_inverse e.symm.continuous.continuousAt
          (by positivity) (.of_forall e.apply_symm_apply)
    have hcap (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |e.symm (clock p id B*x)| ≤ B :=
      abs_le.2 ⟨(show -B = e.symm (-clock p id B) by rw [hodd, hGL]).le.trans
          (e.symm.monotone (by nlinarith [hx.1])),
        (e.symm.monotone (by nlinarith [hx.2])).trans_eq hGL⟩
    have ht : clock p id B^(p-1)⁻¹ * clock p id B < T :=
      (mul_le_mul (Real.rpow_le_rpow hL.le (hbound B) ha.le) (hbound B) hL.le
        (Real.rpow_nonneg (by positivity) _)).trans_lt hTU
    have hAp : (clock p id B^(p-1)⁻¹)^p = clock p id B^(p-1)⁻¹ * clock p id B := by
      rw [← Real.rpow_mul hL.le, ← Real.rpow_add_one hL.ne']
      congr 1; linear_combination inv_mul_cancel₀ hp1.ne'
    have hA := Real.rpow_pos_of_pos hL (p-1)⁻¹
    generalize clock p id B^(p-1)⁻¹ = A at hA hAp ht hRval
    generalize clock p id B = L at hL hGL hcap ht hAp
    let f := fun x ↦ A * e.symm (L*x)
    have hfc : Continuous f := continuous_const.mul (e.symm.continuous.comp (continuous_const_mul _))
    let v := fun x ↦ -∫ y in (1:ℝ)..x, f y
    have hder (x) : HasDerivAt v (-f x) x := (hfc.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
    have heq : deriv v = -f := funext fun x ↦ (hder x).deriv
    have hf (x) : HasDerivAt f (A*((1+(min |e.symm (L*x)| B)^p)*L)) x :=
      ((hGd (L*x)).comp x (hasDerivAt_const_mul L)).const_mul A
    have hz : v (-1) = 0 := by
      have H := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) f
      simp only [show ∀ x, f (-x) = -f x from fun x ↦ by simp [f,hodd], neg_neg,
        intervalIntegral.integral_neg] at H
      change -∫ y in (1:ℝ)..(-1), f y = 0
      rw [intervalIntegral.integral_symm]; linarith
    have hR1 : |deriv v 1| = R := by simp [heq, f, hGL, abs_of_pos, hA, hB, ← hRval]
    refine ⟨A*L, v, mul_pos hA hL, ht, hz, by simp [v],
      fun x ↦ ⟨(hder x).differentiableAt, heq ▸ (hf x).neg.differentiableAt⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_, hR1, fun r hr ↦ ?_⟩
    · rw [heq, (hf x).neg.deriv, neg_neg, Pi.neg_apply, abs_neg, min_eq_left (hcap x hx)]
      change _ = |A * e.symm (L*x)|^p + A*L
      rw [abs_mul, abs_of_pos hA, Real.mul_rpow hA.le (abs_nonneg _), hAp]
      ring
    · rw [heq, ← hRval]
      change |-(A * e.symm (L*x))| ≤ A*B
      rw [abs_neg, abs_mul, abs_of_pos hA]
      exact mul_le_mul_of_nonneg_left (hcap x hx) hA.le
    · have hc : Continuous fun x ↦ |deriv v x| := heq ▸ hfc.neg.abs
      obtain ⟨x, hx, hx'⟩ := (((hc.continuousWithinAt (s := Iio 1) (x := 1)).eventually_const_lt
        (hr.trans_eq hR1.symm)).and (Ioo_mem_nhdsLT (show (-1:ℝ)<1 by norm_num))).exists
      exact ⟨x, hx', hx⟩
  · obtain ⟨c,hc,hcz⟩ := exists_hasDerivAt_eq_zero (by norm_num : (-1:ℝ)<1) hu
      (hl.trans hr.symm) fun x hx ↦ (hd x hx).hasDerivAt
    have hv (x) (hx : x ∈ Ioo (-1:ℝ) 1) : deriv u x = 0 := by
      rcases le_total c x with h | h
      · exact vanish hp (fun t ht ↦ hdd t ⟨hc.1.trans_le ht.1, ht.2.trans_lt hx.2⟩) hcz h
      · have := vanish hp (v := fun t ↦ -deriv u (-t)) (c := -c) (x := -x) (fun t ht ↦ ?_)
          (by simpa) (neg_le_neg h)
        · simpa using this
        simpa [Function.comp_def] using ((hdd (-t) ⟨by linarith [ht.2, hx.1],
          by linarith [ht.1, hc.2]⟩).comp t (hasDerivAt_neg t)).fun_neg
    intro x hx
    rcases hx.1.eq_or_lt with e | e
    · rwa [← e]
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope u (deriv u) e
      (hu.mono (Icc_subset_Icc le_rfl hx.2)) fun t ht ↦ (hd t ⟨ht.1,ht.2.trans_le hx.2⟩).hasDerivAt
    rw [hv y ⟨hy.1,hy.2.trans_le hx.2⟩, hl, sub_zero] at hy'
    exact (div_eq_zero_iff.mp hy'.symm).resolve_right (sub_ne_zero.mpr e.ne')

end
