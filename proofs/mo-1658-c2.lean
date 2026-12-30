import OMAStatements.S_mo_1658_c2

namespace OMA.P_mo_1658_c2

open Filter Topology

noncomputable def c (k : ℕ) : ℝ := Real.exp (-((k : ℝ) + 1))
noncomputable def e (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
noncomputable def w (s : Finset ℕ) : ℝ := ∏ i ∈ s, c i
noncomputable def q (s : Finset ℕ) : ℝ := 2 - ∑ i ∈ s, e i
noncomputable def u (t : ℂ) (i : ℕ) : ℂ := (c i : ℂ) * Complex.exp (-(e i : ℂ) * t)
noncomputable def G (t : ℂ) : ℂ := Complex.exp (2 * t) * ∏' i, (1 + u t i)

lemma c_pos (k : ℕ) : 0 < c k := Real.exp_pos _
lemma e_pos (k : ℕ) : 0 < e k := by unfold e; positivity
lemma e_le (k : ℕ) : e k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma c_sum : Summable c := by
  have h := (Real.summable_exp_neg_nat).mul_left (Real.exp (-1))
  refine h.congr fun k => ?_
  rw [c, ← Real.exp_add]; congr 1; ring
lemma q_nonneg (s : Finset ℕ) : 0 ≤ q s := by
  have h : ∑ i ∈ s, e i ≤ 2 :=
    sum_le_hasSum s (fun i _ => (e_pos i).le) hasSum_geometric_two
  unfold q; linarith

lemma u_norm (t : ℂ) (i : ℕ) : ‖u t i‖ = c i * Real.exp (-(e i) * t.re) := by
  rw [u, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (c_pos i).le]
  simp

lemma u_le (t : ℂ) (M : ℝ) (hM : |t.re| ≤ M) (i : ℕ) : ‖u t i‖ ≤ c i * Real.exp M := by
  rw [u_norm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (c_pos i).le
  have h1 := abs_le.1 hM
  have h2 := e_pos i
  have h3 := e_le i
  have h0 : 0 ≤ M := (abs_nonneg _).trans hM
  nlinarith

lemma u_sum (t : ℂ) : Summable fun i => ‖u t i‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (u_le t _ le_rfl) (c_sum.mul_right _)

lemma term (t : ℂ) (s : Finset ℕ) :
    (w s : ℂ) * Complex.exp ((q s : ℂ) * t) = Complex.exp (2 * t) * ∏ i ∈ s, u t i := by
  simp only [u, w, q, Finset.prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]; ring

lemma G_sum (t : ℂ) :
    HasSum (fun s : Finset ℕ => (w s : ℂ) * Complex.exp ((q s : ℂ) * t)) (G t) := by
  simp only [term]
  have h := summable_finsetProd_of_summable_norm (u_sum t)
  unfold G
  rw [tprod_one_add h]
  exact h.hasSum.mul_left _

lemma hol {ι : Type} (a p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (L : ℝ)
    (hs : Summable fun i => (a i : ℂ) * Complex.exp ((p i : ℂ) * (L : ℂ))) :
    DifferentiableOn ℂ (fun t : ℂ => ∑' i, (a i : ℂ) * Complex.exp ((p i : ℂ) * t))
      {t : ℂ | t.re < L} := by
  have hd : ∀ i, DifferentiableOn ℂ (fun t : ℂ => (a i : ℂ) * Complex.exp ((p i : ℂ) * t))
      {t : ℂ | t.re < L} := fun i => by fun_prop
  refine Complex.differentiableOn_tsum_of_summable_norm hs.norm hd
    (isOpen_lt Complex.continuous_re continuous_const) ?_
  intro i t ht
  have ht' : t.re < L := ht
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left ht'.le (hp i)

lemma rpow_term (a p s : ℝ) :
    ((a * (Real.exp s) ^ p : ℝ) : ℂ) = (a : ℂ) * Complex.exp ((p : ℂ) * (s : ℂ)) := by
  rw [← Real.exp_mul]; push_cast; rw [mul_comm (s : ℂ)]

/-- the zero -/
noncomputable def T (k : ℕ) : ℝ := ((k : ℝ) + 1) * 2 ^ k
noncomputable def z (k : ℕ) : ℂ := ((-(T k) : ℝ) : ℂ) + ((Real.pi * 2 ^ k : ℝ) : ℂ) * Complex.I

lemma T_mono : StrictMono T := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold T
  have : (0 : ℝ) < 2 ^ k := by positivity
  push_cast
  rw [pow_succ]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma z_re (k : ℕ) : (z k).re = -(T k) := by
  rw [z, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

lemma e_T (k : ℕ) : e k * T k = k + 1 := by
  unfold e T
  rw [mul_left_comm, ← mul_pow]; norm_num

lemma e_z (k : ℕ) : -(e k : ℂ) * z k = (((k : ℝ) + 1 : ℝ) : ℂ) - Real.pi * Complex.I := by
  have h1 : (e k : ℂ) * (T k : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by rw [← e_T k]; push_cast; ring
  have h2 : (e k : ℂ) * (2 : ℂ) ^ k = 1 := by
    unfold e; push_cast; rw [← mul_pow]; norm_num
  unfold z
  push_cast at h1 ⊢
  linear_combination h1 - Real.pi * Complex.I * h2

lemma u_z (k : ℕ) : u (z k) k = -1 := by
  rw [u, e_z, Complex.exp_sub, Complex.exp_pi_mul_I, c]
  push_cast
  rw [div_neg, div_one, mul_neg, ← Complex.exp_add]
  simp

lemma u_ne (k j : ℕ) (h : j ≠ k) : 1 + u (z k) j ≠ 0 := by
  intro h0
  have h1 : u (z k) j = -1 := by linear_combination h0
  have h2 : ‖u (z k) j‖ = 1 := by rw [h1]; simp
  rw [u_norm, z_re, c, ← Real.exp_add, Real.exp_eq_one_iff] at h2
  have h3 : e j * T k = e j * T j := by rw [e_T]; linarith
  exact h (T_mono.injective (mul_left_cancel₀ (e_pos j).ne' h3)).symm

noncomputable def v (k : ℕ) (t : ℂ) (i : ℕ) : ℂ := if i = k then 0 else u t i
noncomputable def R (k : ℕ) (t : ℂ) : ℂ := ∏' i, (1 + v k t i)

lemma v_le (k : ℕ) (t : ℂ) (i : ℕ) : ‖v k t i‖ ≤ ‖u t i‖ := by
  unfold v; split_ifs <;> simp

lemma v_sum (k : ℕ) (t : ℂ) : Summable fun i => ‖v k t i‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (v_le k t) (u_sum t)

lemma R_ne (k : ℕ) : R k (z k) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (fun i => ?_) (v_sum k _)
  unfold v; split_ifs with h
  · simp
  · exact u_ne k i h

lemma R_cont (k : ℕ) (t₀ : ℂ) : Tendsto (R k) (𝓝 t₀) (𝓝 (R k t₀)) := by
  refine tendsto_tprod_one_add_of_dominated_convergence
    (bound := fun i => c i * Real.exp (|t₀.re| + 1)) (c_sum.mul_right _) (fun i => ?_) ?_
  · have : Continuous fun t => v k t i := by
      unfold v u; split_ifs <;> fun_prop
    exact this.tendsto t₀
  · have h : ∀ᶠ t : ℂ in 𝓝 t₀, |t.re| < |t₀.re| + 1 := by
      have hc : Continuous fun t : ℂ => |t.re| := by fun_prop
      exact hc.tendsto t₀ (Iio_mem_nhds (by linarith))
    filter_upwards [h] with t ht i
    exact (v_le k t i).trans (u_le t _ ht.le i)

lemma G_split (k : ℕ) (t : ℂ) : G t = Complex.exp (2 * t) * (1 + u t k) * R k t := by
  have hm : Multipliable fun i => 1 + v k t i := multipliable_one_add_of_summable (v_sum k t)
  have h1 := hm.hasProd
  have h2 : HasProd (fun i => if i = k then 1 + u t k else 1) (1 + u t k) := by
    convert hasProd_ite_eq k (1 + u t k) using 1
  have h3 := h2.mul h1
  have h4 : (fun i => (if i = k then 1 + u t k else 1) * (1 + v k t i)) = fun i => 1 + u t i := by
    funext i; unfold v; split_ifs with h
    · subst h; simp
    · simp
  rw [h4] at h3
  rw [G, h3.tprod_eq, R, mul_assoc]

lemma no_sqrt (k : ℕ) (H : ℂ → ℂ) (hH : DifferentiableAt ℂ H (z k))
    (h : ∀ᶠ t in 𝓝 (z k), H t ^ 2 = G t) : False := by
  set φ : ℂ → ℂ := fun t => Complex.exp (2 * t) * (1 + u t k) with hφ
  have hφ0 : φ (z k) = 0 := by simp [hφ, u_z]
  have hu : HasDerivAt (fun t => u t k) (u (z k) k * (-(e k : ℂ))) (z k) := by
    unfold u
    have h1 : HasDerivAt (fun t : ℂ => -(e k : ℂ) * t) (-(e k : ℂ)) (z k) := by
      simpa using (hasDerivAt_id (z k)).const_mul (-(e k : ℂ))
    have := h1.cexp.const_mul (c k : ℂ)
    exact this.congr_deriv (by ring)
  have hx : HasDerivAt (fun t : ℂ => Complex.exp (2 * t)) (Complex.exp (2 * z k) * 2) (z k) := by
    have h1 : HasDerivAt (fun t : ℂ => (2 : ℂ) * t) 2 (z k) := by
      simpa using (hasDerivAt_id (z k)).const_mul (2 : ℂ)
    exact h1.cexp
  have hφd : HasDerivAt φ (Complex.exp (2 * z k) * (e k : ℂ)) (z k) := by
    have h1 : HasDerivAt φ (Complex.exp (2 * z k) * 2 * (1 + u (z k) k) +
        Complex.exp (2 * z k) * (u (z k) k * (-(e k : ℂ)))) (z k) := hx.mul (hu.const_add 1)
    exact h1.congr_deriv (by rw [u_z]; ring)
  have hG : HasDerivAt G (Complex.exp (2 * z k) * (e k : ℂ) * R k (z k)) (z k) := by
    rw [hasDerivAt_iff_tendsto_slope] at hφd ⊢
    refine (hφd.mul ((R_cont k (z k)).mono_left nhdsWithin_le_nhds)).congr fun t => ?_
    rw [slope_def_field, slope_def_field, G_split k t, G_split k (z k)]
    change (φ t - φ (z k)) / _ * _ = (φ t * R k t - φ (z k) * R k (z k)) / _
    rw [hφ0]; ring
  have hG0 : G (z k) = 0 := by rw [G_split k, u_z]; simp
  have hH0 : H (z k) = 0 := by
    have := h.self_of_nhds
    rw [hG0] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hH2 : HasDerivAt G 0 (z k) := by
    have := (hH.hasDerivAt.pow 2).congr_of_eventuallyEq
      (h.mono fun t ht => ht.symm)
    simpa [hH0] using this
  have := hG.unique hH2
  have h5 : (e k : ℂ) ≠ 0 := by exact_mod_cast (e_pos k).ne'
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h5) (R_ne k) this

lemma real_sum (s : ℝ) : Summable fun S : Finset ℕ => w S * (Real.exp s) ^ q S := by
  rw [← Complex.summable_ofReal]
  simp only [rpow_term]
  exact (G_sum s).summable

noncomputable def g (x : ℝ) : ℝ := ∑' S : Finset ℕ, w S * x ^ q S

lemma g_exp (s : ℝ) : ((g (Real.exp s) : ℝ) : ℂ) = G s := by
  rw [g, Complex.ofReal_tsum]
  simp only [rpow_term]
  exact (G_sum s).tsum_eq

lemma g_pos (x : ℝ) (hx : 0 < x) : 0 < g x := by
  have h := real_sum (Real.log x)
  rw [Real.exp_log hx] at h
  have hw : ∀ S, 0 < w S := fun S => Finset.prod_pos fun i _ => c_pos i
  exact h.tsum_pos (fun S => (mul_pos (hw S) (Real.rpow_pos_of_pos hx _)).le) ∅
    (mul_pos (hw _) (Real.rpow_pos_of_pos hx _))

lemma sqrt_sig : OMA.S_mo_1658_c2.IsSignomialOn (Set.Ioi 0) Real.sqrt := by
  refine ⟨fun j => if j = 0 then 1 else 0, fun _ => 1 / 2, fun _ => by norm_num, fun x _ => ?_⟩
  have h := hasSum_ite_eq (0 : ℕ) (x ^ (1 / 2 : ℝ))
  rw [Real.sqrt_eq_rpow]
  convert h using 1
  funext j
  by_cases hj : j = 0 <;> simp [hj]

lemma g_sig : OMA.S_mo_1658_c2.IsSignomialOn (Set.Ioi 0) g := by
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ Finset ℕ) := ⟨(Denumerable.eqv (Finset ℕ)).symm⟩
  refine ⟨fun n => w (σ n), fun n => q (σ n), fun n => q_nonneg _, fun x hx => ?_⟩
  have h := real_sum (Real.log x)
  rw [Real.exp_log hx] at h
  have h1 : HasSum (fun S : Finset ℕ => w S * x ^ q S) (g x) := h.hasSum
  exact σ.hasSum_iff.2 h1

set_option maxHeartbeats 1000000 in
lemma key (r : ℝ) (hr : 0 < r) (a p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hsum : ∀ x ∈ Set.Ioo 0 r, HasSum (fun j => a j * x ^ p j) (Real.sqrt (g x))) : False := by
  set L : ℝ := Real.log (r / 2) with hL
  have hsum' : ∀ s : ℝ, s ≤ L →
      HasSum (fun j => (a j : ℂ) * Complex.exp ((p j : ℂ) * (s : ℂ)))
        ((Real.sqrt (g (Real.exp s)) : ℝ) : ℂ) := by
    intro s hs
    have h1 : Real.exp s ∈ Set.Ioo 0 r := by
      refine ⟨Real.exp_pos _, ?_⟩
      have : Real.exp s ≤ r / 2 := by
        rw [← Real.exp_log (show 0 < r / 2 by linarith)]; exact Real.exp_le_exp.2 hs
      linarith
    have h2 := Complex.hasSum_ofReal.2 (hsum _ h1)
    simpa only [rpow_term] using h2
  set V : Set ℂ := {t : ℂ | t.re < L} with hV
  have hVo : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  set H : ℂ → ℂ := fun t => ∑' j, (a j : ℂ) * Complex.exp ((p j : ℂ) * t) with hH
  have hHd : DifferentiableOn ℂ H V := hol a p hp L (hsum' L le_rfl).summable
  have hGd : DifferentiableOn ℂ G V := by
    refine (hol w q q_nonneg L (G_sum L).summable).congr fun t _ => ?_
    exact (G_sum t).tsum_eq.symm
  have hVp : IsPreconnected V := (convex_halfSpace_re_lt L).isPreconnected
  have hz0 : ((L - 1 : ℝ) : ℂ) ∈ V := by simp [hV]
  have hfr : ∃ᶠ t in 𝓝[≠] ((L - 1 : ℝ) : ℂ), H t ^ 2 = G t := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (L - 1)) (𝓝[≠] ((L - 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun h => hs (Complex.ofReal_injective h)
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ s in 𝓝[≠] (L - 1), s < L :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [h2] with s hs
    rw [hH]
    simp only
    rw [(hsum' s hs.le).tsum_eq, ← g_exp, ← Complex.ofReal_pow,
      Real.sq_sqrt (g_pos _ (Real.exp_pos _)).le]
  have heq : Set.EqOn (fun t => H t ^ 2) G V :=
    ((hHd.pow 2).analyticOnNhd hVo).eqOn_of_preconnected_of_frequently_eq
      (hGd.analyticOnNhd hVo) hVp hz0 hfr
  obtain ⟨k, hk⟩ := exists_nat_gt (-L)
  have hzk : z k ∈ V := by
    change (z k).re < L
    rw [z_re]
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    unfold T
    nlinarith
  exact no_sqrt k H ((hHd _ hzk).differentiableAt (hVo.mem_nhds hzk))
    (Filter.mem_of_superset (hVo.mem_nhds hzk) heq)

end OMA.P_mo_1658_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1658_c2.main) := by
  intro hmain
  obtain ⟨r, hr, a, p, hp, hsum⟩ := hmain Real.sqrt OMA.P_mo_1658_c2.g
    OMA.P_mo_1658_c2.sqrt_sig OMA.P_mo_1658_c2.g_sig OMA.P_mo_1658_c2.g_pos
  exact OMA.P_mo_1658_c2.key r hr a p hp hsum
