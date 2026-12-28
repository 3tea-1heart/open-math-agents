import OMAStatements.S_mo_462540

open OMA.S_mo_462540
open scoped BoundedContinuousFunction

noncomputable section

private lemma tower_ge (k : ℕ) : k + 1 ≤ tower k ∧ tower k + (k + 1) ≤ tower (k + 1) := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    have h2 : ∀ n, 1 ≤ n → 2 * n ≤ 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n _ ih' => rw [pow_succ]; omega
    have := h2 (tower (k + 1)) (by omega)
    exact ⟨by omega, by show _ ≤ 2 ^ _; omega⟩

private abbrev Tw (k : ℕ) : ℝ := tower k
private abbrev mm (k : ℕ) : ℝ := (Tw k + Tw (k + 1)) / 2
private def sig (u : ℝ) : ℝ := (1 + Real.exp (-u))⁻¹
private abbrev sg (k : ℕ) (x : ℝ) : ℝ := sig (4 * (x - mm k))
private def Ee (j k : ℕ) : ℝ := (if j = k then 1 else 0) - (sg k (Tw (j + 1)) - sg k (Tw j))
private def rr : ℝ := Real.exp (-2)

private lemma T_gap (k : ℕ) : (k : ℝ) + 1 ≤ Tw (k + 1) - Tw k := by
  have h : ((tower k + (k + 1) : ℕ) : ℝ) ≤ tower (k + 1) := by exact_mod_cast (tower_ge k).2
  push_cast at h; linarith

private lemma T_mono : Monotone Tw := fun _ _ h => by
  exact_mod_cast monotone_nat_of_le_succ (fun k => by have := tower_ge k; omega) h

private lemma sig_pos (u : ℝ) : 0 < sig u := by unfold sig; positivity
private lemma sig_neg (u : ℝ) : 1 - sig u = sig (-u) := by
  unfold sig; have := Real.exp_pos u; simp only [neg_neg, Real.exp_neg]; field_simp; ring
private lemma sig_lt_one (u : ℝ) : sig u < 1 := by linarith [sig_pos (-u), sig_neg u]
private lemma sig_mono : StrictMono sig := fun _ _ h =>
  inv_strictAnti₀ (by positivity) (by gcongr)
private lemma sig_le_exp (u : ℝ) : sig u ≤ Real.exp u := by
  rw [show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
  exact inv_anti₀ (Real.exp_pos _) (by linarith)

private lemma rr_lt : rr < 1 / 7 := by
  have : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have : rr * Real.exp 2 = 1 := by rw [rr, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-2)]

private lemma E_bound (j k : ℕ) : |Ee j k| ≤ 2 * rr ^ (k + 1) := by
  have hr0 : 0 ≤ rr ^ (k + 1) := pow_nonneg (Real.exp_pos _).le _
  have hg : Real.exp (-2 * (Tw (k + 1) - Tw k)) ≤ rr ^ (k + 1) := by
    rw [rr, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [T_gap k])
  have h1 : ∀ u, u ≤ -2 * (Tw (k + 1) - Tw k) → sig u ≤ rr ^ (k + 1) := fun u hu =>
    (sig_le_exp u).trans ((Real.exp_le_exp.2 hu).trans hg)
  have h2 : ∀ u, 2 * (Tw (k + 1) - Tw k) ≤ u → 1 - sig u ≤ rr ^ (k + 1) := fun u hu => by
    rw [sig_neg]; exact h1 (-u) (by linarith)
  have hM0 : 0 ≤ sg k (Tw (j + 1)) - sg k (Tw j) :=
    sub_nonneg.2 (sig_mono.monotone (by linarith [T_mono (Nat.le_succ j)]))
  have hM1 := sig_lt_one (4 * (Tw (j + 1) - mm k))
  have hM2 := sig_pos (4 * (Tw j - mm k))
  rcases lt_trichotomy j k with h | rfl | h
  · rw [Ee, if_neg h.ne, zero_sub, abs_neg, abs_of_nonneg hM0]
    linarith [h1 (4 * (Tw (j + 1) - mm k)) (by dsimp [mm]; linarith [T_mono (show j + 1 ≤ k from h)])]
  · rw [Ee, if_pos rfl, abs_of_nonneg (by linarith)]
    linarith [h2 (4 * (Tw (j + 1) - mm j)) (by dsimp [mm]; linarith),
      h1 (4 * (Tw j - mm j)) (by dsimp [mm]; linarith)]
  · rw [Ee, if_neg h.ne', zero_sub, abs_neg, abs_of_nonneg hM0]
    linarith [h2 (4 * (Tw j - mm k)) (by dsimp [mm]; linarith [T_mono (show k + 1 ≤ j from h)])]

private lemma bb_sum : Summable (fun k : ℕ => 2 * rr ^ (k + 1)) ∧
    ∑' k : ℕ, 2 * rr ^ (k + 1) ≤ 1 / 3 := by
  have hr0 : 0 ≤ rr := (Real.exp_pos _).le
  have hr1 : rr < 1 := by linarith [rr_lt]
  rw [show (fun k : ℕ => 2 * rr ^ (k + 1)) = fun k => 2 * rr * rr ^ k by funext k; ring]
  refine ⟨(summable_geometric_of_lt_one hr0 hr1).mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  linarith [rr_lt]

private lemma E_row (j : ℕ) (d : ℕ →ᵇ ℝ) :
    Summable (fun k => Ee j k * d k) ∧ |∑' k, Ee j k * d k| ≤ (1 / 3) * ‖d‖ := by
  have hs := bb_sum.1.mul_right ‖d‖
  have hle : ∀ k, ‖Ee j k * d k‖ ≤ 2 * rr ^ (k + 1) * ‖d‖ := fun k => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (E_bound j k) (d.norm_coe_le_norm k) (norm_nonneg _) (by unfold rr; positivity)
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  refine ⟨Summable.of_norm_bounded hs hle, ?_⟩
  calc |∑' k, Ee j k * d k| = ‖∑' k, Ee j k * d k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖Ee j k * d k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, 2 * rr ^ (k + 1) * ‖d‖ := Summable.tsum_le_tsum hle hn hs
    _ = (∑' k, 2 * rr ^ (k + 1)) * ‖d‖ := tsum_mul_right
    _ ≤ (1 / 3) * ‖d‖ := mul_le_mul_of_nonneg_right bb_sum.2 (norm_nonneg _)

private def Op (c : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  .ofNormedAddCommGroupDiscrete (fun j => 1 + ∑' k, Ee j k * c k) (1 + (1 / 3) * ‖c‖) fun j =>
    (norm_add_le _ _).trans (by rw [norm_one, Real.norm_eq_abs]; linarith [(E_row j c).2])

private lemma Op_contr : ContractingWith (1 / 3 : NNReal) Op := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun c d => ?_⟩
  push_cast
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro j; rw [Real.dist_eq, dist_eq_norm]
  have e : ∑' k, Ee j k * c k - ∑' k, Ee j k * d k = ∑' k, Ee j k * (c - d) k := by
    rw [← Summable.tsum_sub (E_row j c).1 (E_row j d).1]; congr 1; funext k; simp [mul_sub]
  show |1 + ∑' k, Ee j k * c k - (1 + ∑' k, Ee j k * d k)| ≤ _
  rw [show 1 + ∑' k, Ee j k * c k - (1 + ∑' k, Ee j k * d k) = _ by linarith [e]]
  exact (E_row j (c - d)).2

private def cc : ℕ →ᵇ ℝ := Op_contr.fixedPoint Op

private lemma cc_fix (j : ℕ) : cc j = 1 + ∑' k, Ee j k * cc k :=
  (congrArg (fun g : ℕ →ᵇ ℝ => g j) (ContractingWith.fixedPoint_isFixedPt Op_contr)).symm

private lemma cc_pos (j : ℕ) : 0 < cc j := by
  have hN : ‖cc‖ ≤ 1 + (1 / 3) * ‖cc‖ := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro i; rw [cc_fix i]
    exact (norm_add_le _ _).trans (by rw [norm_one, Real.norm_eq_abs]; linarith [(E_row i cc).2])
  linarith [cc_fix j, (E_row j cc).2, neg_abs_le (∑' k, Ee j k * cc k), hN]

private def Sc (k : ℕ) (z : ℂ) : ℂ := (1 + Complex.exp (-(4 * (z - (mm k : ℂ)))))⁻¹
private def Fk (k : ℕ) (z : ℂ) : ℂ := (cc k : ℂ) * (Sc k z - Sc k 1)
private def Ust (R : ℝ) : Set ℂ := {z | z.re < R ∧ |z.im| < 1 / 8}

private lemma S_den (k : ℕ) (z : ℂ) (hz : |z.im| < 1 / 8) :
    1 + Real.exp (-(4 * (z.re - mm k))) / 2 ≤ (1 + Complex.exp (-(4 * (z - (mm k : ℂ))))).re := by
  rw [Complex.add_re, Complex.one_re, Complex.exp_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, add_zero]
  have h2 : (-(4 * z.im)) ^ 2 ≤ 1 / 4 := by nlinarith [(abs_lt.1 hz).1, (abs_lt.1 hz).2]
  have hc : (1 : ℝ) / 2 ≤ Real.cos (-(4 * z.im)) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := -(4 * z.im))]
  nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (-(4 * (z.re - mm k)))).le]

private lemma S_bound (k : ℕ) (z : ℂ) (hz : |z.im| < 1 / 8) :
    ‖Sc k z‖ ≤ 2 * Real.exp (4 * (z.re - mm k)) := by
  have he := Real.exp_pos (-(4 * (z.re - mm k)))
  have hden := S_den k z hz
  have hn : Real.exp (-(4 * (z.re - mm k))) / 2 ≤ ‖1 + Complex.exp (-(4 * (z - (mm k : ℂ))))‖ :=
    le_trans (by linarith) (Complex.re_le_norm _)
  rw [Sc, norm_inv, inv_le_iff_one_le_mul₀ (by linarith)]
  have h1 : Real.exp (4 * (z.re - mm k)) * Real.exp (-(4 * (z.re - mm k))) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left hn (Real.exp_pos (4 * (z.re - mm k))).le]

private lemma F_bound {R : ℝ} (hR : 1 ≤ R) (k : ℕ) {z : ℂ} (hz : z ∈ Ust R) :
    ‖Fk k z‖ ≤ 4 * ‖cc‖ * Real.exp (4 * (R - mm k)) := by
  have h1 := S_bound k z hz.2
  have h2 := S_bound k 1 (by norm_num)
  simp only [Complex.one_re] at h2
  have e1 := Real.exp_le_exp.2 (show 4 * (z.re - mm k) ≤ 4 * (R - mm k) by linarith [hz.1])
  have e2 := Real.exp_le_exp.2 (show 4 * (1 - mm k) ≤ 4 * (R - mm k) by linarith)
  rw [Fk, norm_mul, Complex.norm_real]
  calc ‖cc k‖ * ‖Sc k z - Sc k 1‖ ≤ ‖cc‖ * (‖Sc k z‖ + ‖Sc k 1‖) :=
        mul_le_mul (cc.norm_coe_le_norm k) (norm_sub_le _ _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖cc‖ * (4 * Real.exp (4 * (R - mm k))) := by gcongr; linarith
    _ = _ := by ring

private lemma sumexp (R : ℝ) : Summable (fun k : ℕ => 4 * ‖cc‖ * Real.exp (4 * (R - mm k))) := by
  refine (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos (-4)).le (by simp)).mul_left
      (Real.exp (4 * R)))).mul_left _
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by have : (k : ℝ) + 1 ≤ Tw k := by exact_mod_cast (tower_ge k).1
                              dsimp [mm]; linarith [T_gap k])

private lemma Fk_real (k : ℕ) (x : ℝ) : Fk k (x : ℂ) = ((cc k * (sg k x - sg k 1) : ℝ) : ℂ) := by
  unfold Fk Sc sg sig; push_cast; rfl

private def fn (x : ℝ) : ℝ := ∑' k, cc k * (sg k x - sg k 1)

private lemma fn_summable (x : ℝ) : Summable (fun k => cc k * (sg k x - sg k 1)) := by
  refine Summable.of_norm_bounded (sumexp (max x 1 + 1)) fun k => ?_
  have h := F_bound (R := max x 1 + 1) (by linarith [le_max_right x 1]) k
    (z := (x : ℂ)) ⟨by simp only [Complex.ofReal_re]; linarith [le_max_left x 1], by norm_num⟩
  rwa [Fk_real, Complex.norm_real] at h

end

theorem OMA.solution : type_of% @OMA.S_mo_462540.main := by
  refine ⟨fn, fun x _ => ?_, fun x y hxy => ?_, fun n => ?_⟩
  · let R := max x 1 + 1
    have hO : IsOpen (Ust R) := (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hd : DifferentiableOn ℂ (fun z => ∑' k, Fk k z) (Ust R) :=
      Complex.differentiableOn_tsum_of_summable_norm (sumexp R)
        (fun k z hz => DifferentiableAt.differentiableWithinAt <| by
          have hne : 1 + Complex.exp (-(4 * (z - (mm k : ℂ)))) ≠ 0 := fun h => by
            have := S_den k z hz.2; rw [h, Complex.zero_re] at this
            linarith [Real.exp_pos (-(4 * (z.re - mm k)))]
          unfold Fk Sc; fun_prop (disch := exact hne))
        hO (fun k z hz => F_bound (by linarith [le_max_right x 1]) k hz)
    have hA : AnalyticAt ℝ (fun z => ∑' k, Fk k z) (x : ℂ) :=
      (hd.analyticAt (hO.mem_nhds ⟨by simp [R]; linarith [le_max_left x 1], by norm_num⟩)).restrictScalars
    refine ((Complex.reCLM.analyticAt _).comp (hA.comp_of_eq (Complex.ofRealCLM.analyticAt x) (by simp))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, fn]
    rw [show (fun k => Fk k (y : ℂ)) = fun k => ((cc k * (sg k y - sg k 1) : ℝ) : ℂ) from
      funext (Fk_real · y), ← Complex.ofReal_tsum, Complex.ofReal_re]
  · refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_ (fn_summable x) (fn_summable y)
    · exact mul_le_mul_of_nonneg_left (by linarith [sig_mono.monotone (show 4 * (x - mm k) ≤ 4 * (y - mm k) by linarith)]) (cc_pos k).le
    · exact mul_lt_mul_of_pos_left (by linarith [sig_mono (show 4 * (x - mm 0) < 4 * (y - mm 0) by linarith)]) (cc_pos 0)
  · induction n with
    | zero => simp [tower, fn]
    | succ n ih =>
      have hstep : fn (Tw (n + 1)) - fn (Tw n) = 1 := by
        unfold fn; rw [← Summable.tsum_sub (fn_summable _) (fn_summable _)]
        simp_rw [show ∀ k, cc k * (sg k (Tw (n + 1)) - sg k 1) - cc k * (sg k (Tw n) - sg k 1) =
            (if k = n then cc n else 0) - Ee n k * cc k from fun k => by
          by_cases h : k = n <;> simp [Ee, h, Ne.symm] <;> ring]
        rw [Summable.tsum_sub (hasSum_ite_eq n (cc n)).summable (E_row n cc).1, tsum_ite_eq]
        linarith [cc_fix n]
      change fn (Tw (n + 1)) = _; push_cast; linarith
