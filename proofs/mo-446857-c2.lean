import OMAStatements.S_mo_446857_c2

namespace OMA.P_mo_446857_c2
open OMA.S_mo_446857_c2
open scoped RealInnerProductSpace ContDiff

noncomputable def r : ℝ := (√2)⁻¹

lemma r_pos : 0 < r := by unfold r; positivity
lemma r_sq : r * r = 1 / 2 := by
  unfold r; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

def T : Set E4 := {x | x 0 ^ 2 + x 1 ^ 2 = 1 / 2 ∧ x 2 ^ 2 + x 3 ^ 2 = 1 / 2}

noncomputable def Y (a b : ℝ) (x : ℝ × ℝ) : E4 :=
  !₂[r * Real.cos (a + x.1), r * Real.sin (a + x.1), r * Real.cos (b + x.2), r * Real.sin (b + x.2)]

lemma hd_euc {f : ℝ → E4} {d : E4} {t : ℝ} :
    HasDerivAt f d t ↔ ∀ i, HasDerivAt (fun s => f s i) (d i) t := by
  constructor
  · intro h i
    exact ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h)
  · intro h
    have h1 : HasDerivAt (fun s => (f s).ofLp) d.ofLp t := hasDerivAt_pi.2 h
    exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1)

lemma hasDerivAt_vec {f0 f1 f2 f3 : ℝ → ℝ} {d0 d1 d2 d3 t : ℝ} (h0 : HasDerivAt f0 d0 t)
    (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) (h3 : HasDerivAt f3 d3 t) :
    HasDerivAt (fun s => (!₂[f0 s, f1 s, f2 s, f3 s] : E4)) !₂[d0, d1, d2, d3] t := by
  refine hd_euc.2 fun i => ?_
  fin_cases i <;> simpa

lemma hc (a t : ℝ) : HasDerivAt (fun s => r * Real.cos (a + s)) (-(r * Real.sin (a + t))) t := by
  have := (((hasDerivAt_id t).const_add a).cos).const_mul r
  simpa using this

lemma hs (a t : ℝ) : HasDerivAt (fun s => r * Real.sin (a + s)) (r * Real.cos (a + t)) t := by
  have := (((hasDerivAt_id t).const_add a).sin).const_mul r
  simpa using this

lemma duY (a b : ℝ) : du (Y a b) = fun x =>
    !₂[-(r * Real.sin (a + x.1)), r * Real.cos (a + x.1), 0, 0] := by
  funext x
  exact (hasDerivAt_vec (hc a x.1) (hs a x.1) (hasDerivAt_const _ (r * Real.cos (b + x.2)))
    (hasDerivAt_const _ (r * Real.sin (b + x.2)))).deriv

lemma dvY (a b : ℝ) : dv (Y a b) = fun x =>
    !₂[0, 0, -(r * Real.sin (b + x.2)), r * Real.cos (b + x.2)] := by
  funext x
  exact (hasDerivAt_vec (hasDerivAt_const _ (r * Real.cos (a + x.1)))
    (hasDerivAt_const _ (r * Real.sin (a + x.1))) (hc b x.2) (hs b x.2)).deriv

lemma duuY (a b : ℝ) : du (du (Y a b)) = fun x =>
    !₂[-(r * Real.cos (a + x.1)), -(r * Real.sin (a + x.1)), 0, 0] := by
  rw [duY]
  funext x
  exact (hasDerivAt_vec (hs a x.1).neg (hc a x.1) (hasDerivAt_const _ (0 : ℝ)) (hasDerivAt_const _ (0 : ℝ))).deriv

lemma dvvY (a b : ℝ) : dv (dv (Y a b)) = fun x =>
    !₂[0, 0, -(r * Real.cos (b + x.2)), -(r * Real.sin (b + x.2))] := by
  rw [dvY]
  funext x
  exact (hasDerivAt_vec (hasDerivAt_const _ (0 : ℝ)) (hasDerivAt_const _ (0 : ℝ)) (hs b x.2).neg (hc b x.2)).deriv

lemma zmc (a b : ℝ) (x : ℝ × ℝ) : ZeroMeanCurvatureAt (Y a b) x := by
  intro n h0 _ _
  rw [duuY, dvvY, duY, dvY]
  simp only [Y, PiLp.inner_apply, Fin.sum_univ_four] at h0 ⊢
  simp [-mul_eq_zero, ← abs_mul, sq_abs] at h0 ⊢
  have e1 := Real.sin_sq_add_cos_sq (a + x.1)
  have e2 := Real.sin_sq_add_cos_sq (b + x.2)
  have k1 : (r * Real.sin (b + x.2)) ^ 2 + (r * Real.cos (b + x.2)) ^ 2 = 1 / 2 := by
    linear_combination (r * r) * e2 + r_sq
  have k2 : (r * Real.sin (a + x.1)) ^ 2 + (r * Real.cos (a + x.1)) ^ 2 = 1 / 2 := by
    linear_combination (r * r) * e1 + r_sq
  rw [k1, k2]
  linear_combination (-1 / 2) * h0

lemma smoothY (a b : ℝ) : ContDiff ℝ ∞ (Y a b) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [Y] <;> fun_prop

lemma Y_mem (a b : ℝ) (x : ℝ × ℝ) : Y a b x ∈ T := by
  have e1 := Real.sin_sq_add_cos_sq (a + x.1)
  have e2 := Real.sin_sq_add_cos_sq (b + x.2)
  constructor
  · simp [Y]; linear_combination (r * r) * e1 + r_sq
  · simp [Y]; linear_combination (r * r) * e2 + r_sq

lemma polar {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1 / 2) : ∃ a, x = r * Real.cos a ∧ y = r * Real.sin a := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = r := by
    have h1 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linear_combination h - r_sq
    exact (pow_left_inj₀ (norm_nonneg _) r_pos.le two_ne_zero).1 h1
  refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
  · rw [← hn, Complex.norm_mul_cos_arg]
  · rw [← hn, Complex.norm_mul_sin_arg]

lemma T_param {p : E4} (h : p ∈ T) : ∃ a b, p = Y a b (0, 0) := by
  obtain ⟨a, ha, ha'⟩ := polar h.1
  obtain ⟨b, hb, hb'⟩ := polar h.2
  refine ⟨a, b, ?_⟩
  ext i
  fin_cases i <;> simp [Y, *]

noncomputable def Z (a b : ℝ) (y : E4) : ℝ × ℝ :=
  (Real.arcsin ((-Real.sin a * y 0 + Real.cos a * y 1) / r),
   Real.arcsin ((-Real.sin b * y 2 + Real.cos b * y 3) / r))

lemma contZ (a b : ℝ) : Continuous (Z a b) := by
  unfold Z
  refine Continuous.prodMk (Real.continuous_arcsin.comp ?_) (Real.continuous_arcsin.comp ?_) <;> fun_prop

abbrev I : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

lemma ang (a u : ℝ) : (-Real.sin a * (r * Real.cos (a + u)) + Real.cos a * (r * Real.sin (a + u))) / r
    = Real.sin u := by
  have h := r_pos.ne'
  rw [div_eq_iff h, Real.cos_add, Real.sin_add]
  linear_combination (r * Real.sin u) * Real.sin_sq_add_cos_sq a

lemma ang' (a u : ℝ) : Real.cos a * (r * Real.cos (a + u)) + Real.sin a * (r * Real.sin (a + u))
    = r * Real.cos u := by
  rw [Real.cos_add, Real.sin_add]
  linear_combination (r * Real.cos u) * Real.sin_sq_add_cos_sq a

lemma ZY (a b : ℝ) (x : ℝ × ℝ) (hx : x ∈ I ×ˢ I) : Z a b (Y a b x) = x := by
  have h1 := ang a x.1
  have h2 := ang b x.2
  apply Prod.ext
  · simp only [Z, Y]
    simp only [Matrix.cons_val]
    rw [h1]; exact Real.arcsin_sin hx.1.1.le hx.1.2.le
  · simp only [Z, Y]
    simp only [Matrix.cons_val]
    rw [h2]; exact Real.arcsin_sin hx.2.1.le hx.2.2.le

lemma half {a x y : ℝ} (h : x ^ 2 + y ^ 2 = 1 / 2) (hp : 0 < Real.cos a * x + Real.sin a * y) :
    ∃ u ∈ I, x = r * Real.cos (a + u) ∧ y = r * Real.sin (a + u) := by
  have hr := r_pos
  set c := (Real.cos a * x + Real.sin a * y) / r with hc
  set s := (-Real.sin a * x + Real.cos a * y) / r with hs
  have ec : r * c = Real.cos a * x + Real.sin a * y := by rw [hc]; field_simp
  have es : r * s = -Real.sin a * x + Real.cos a * y := by rw [hs]; field_simp
  have hcp : 0 < c := div_pos hp hr
  have hsc := Real.sin_sq_add_cos_sq a
  have h1 : s ^ 2 + c ^ 2 = 1 := by
    have : (r * r) * (s ^ 2 + c ^ 2) = 1 / 2 := by
      have : (r * r) * (s ^ 2 + c ^ 2) = (r * s) ^ 2 + (r * c) ^ 2 := by ring
      rw [this, ec, es]
      linear_combination (x ^ 2 + y ^ 2) * hsc + h
    rw [r_sq] at this; linarith
  have b1 : -1 < s := by nlinarith
  have b2 : s < 1 := by nlinarith
  have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin b1.le b2.le
  have hcos : Real.cos (Real.arcsin s) = c := by
    rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hcp.le]
  refine ⟨Real.arcsin s, ⟨Real.neg_pi_div_two_lt_arcsin.2 b1, Real.arcsin_lt_pi_div_two.2 b2⟩, ?_, ?_⟩
  · rw [Real.cos_add, hsin, hcos]
    linear_combination (-x) * hsc - Real.cos a * ec + Real.sin a * es
  · rw [Real.sin_add, hsin, hcos]
    linear_combination (-y) * hsc - Real.sin a * ec - Real.cos a * es

lemma isParam (a b : ℝ) : IsLocalParam T (I ×ˢ I) (Y a b) where
  isOpen := isOpen_Ioo.prod isOpen_Ioo
  smooth := (smoothY a b).contDiffOn
  regular := by
    intro x _
    rw [duY, dvY, LinearIndependent.pair_iff]
    intro s t h
    have hr := r_pos.ne'
    have h0 := congrArg (fun v : E4 => v 0) h
    have h1 := congrArg (fun v : E4 => v 1) h
    have h2 := congrArg (fun v : E4 => v 2) h
    have h3 := congrArg (fun v : E4 => v 3) h
    simp at h0 h1 h2 h3
    have e1 := Real.sin_sq_add_cos_sq (a + x.1)
    have e2 := Real.sin_sq_add_cos_sq (b + x.2)
    constructor
    · rcases h0 with h0 | h0 | h0
      · exact h0
      · exact absurd h0 hr
      · rcases h1 with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hr
        · rw [h0, h1] at e1; norm_num at e1
    · rcases h2 with h0 | h0 | h0
      · exact h0
      · exact absurd h0 hr
      · rcases h3 with h1 | h1 | h1
        · exact h1
        · exact absurd h1 hr
        · rw [h0, h1] at e2; norm_num at e2
  embedding := by
    have hYc : Continuous (fun x : (I ×ˢ I : Set (ℝ × ℝ)) => Y a b x) :=
      (smoothY a b).continuous.comp continuous_subtype_val
    refine Topology.IsEmbedding.of_comp hYc (contZ a b) ?_
    have : Z a b ∘ (fun x : (I ×ˢ I : Set (ℝ × ℝ)) => Y a b x) = Subtype.val := by
      funext x; exact ZY a b x.1 x.2
    rw [this]
    exact Topology.IsEmbedding.subtypeVal
  image := by
    refine ⟨{y | 0 < Real.cos a * y 0 + Real.sin a * y 1 ∧ 0 < Real.cos b * y 2 + Real.sin b * y 3},
      ?_, ?_⟩
    · rw [Set.ofPred_and]
      apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Y_mem a b x, ?_, ?_⟩
      · have := ang' a x.1
        simp only [Y, Matrix.cons_val]
        rw [this]; exact mul_pos r_pos (Real.cos_pos_of_mem_Ioo hx.1)
      · have := ang' b x.2
        simp only [Y, Matrix.cons_val]
        rw [this]; exact mul_pos r_pos (Real.cos_pos_of_mem_Ioo hx.2)
    · rintro ⟨hT, h1, h2⟩
      obtain ⟨u, hu, e0, e1⟩ := half hT.1 h1
      obtain ⟨v, hv, e2, e3⟩ := half hT.2 h2
      refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
      ext i
      fin_cases i <;> simp [Y, *]

lemma T_sub : T ⊆ Metric.sphere (0 : E4) 1 := by
  intro x hx
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  linarith [hx.1, hx.2]

lemma T_surface : IsClosedMinimalSurface T where
  subset_sphere := T_sub
  compact := by
    refine (isCompact_sphere (0 : E4) 1).of_isClosed_subset ?_ T_sub
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  connected := by
    have : T = Set.range (Y 0 0) := by
      ext p
      constructor
      · intro h
        obtain ⟨a, b, rfl⟩ := T_param h
        exact ⟨(a, b), by simp [Y]⟩
      · rintro ⟨x, rfl⟩; exact Y_mem _ _ _
    rw [this]
    exact isConnected_range (smoothY 0 0).continuous
  param := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := T_param hp
    have := Real.pi_pos
    exact ⟨I ×ˢ I, Y a b, isParam a b, ⟨(0, 0), ⟨⟨by simp; positivity, by simp; positivity⟩,
      ⟨by simp; positivity, by simp; positivity⟩⟩, rfl⟩, fun x _ => zmc a b x⟩

noncomputable def N : E4 := !₂[0, 1, 0, -1]

lemma N_ne : N ≠ 0 := by
  intro h
  have := congrArg (fun v : E4 => v 1) h
  simp [N] at this

lemma mem_P (x : E4) : x ∈ (ℝ ∙ N)ᗮ ↔ x 1 = x 3 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [N, PiLp.inner_apply, Fin.sum_univ_four]
  simp
  constructor <;> intro h <;> linarith

lemma pair_deriv {f g : ℝ → ℝ} {d e : ℝ} (hf : HasDerivAt f d 0) (hg : HasDerivAt g e 0)
    (h : ∀ᶠ t in nhds 0, f t ^ 2 + g t ^ 2 = 1 / 2) : f 0 * d + g 0 * e = 0 := by
  have h1 := (hf.pow 2).add (hg.pow 2)
  have h2 : HasDerivAt (f ^ 2 + g ^ 2) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).congr_of_eventuallyEq h
  have := h1.unique h2
  simp at this
  linarith

end OMA.P_mo_446857_c2

open OMA.S_mo_446857_c2 OMA.P_mo_446857_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_446857_c2.main := by
  have hr := r_pos
  refine ⟨T, (ℝ ∙ N)ᗮ, Y 0 0 (0, 0), Y 0 0 (Real.pi / 2, Real.pi / 2), T_surface, ?_, Y_mem _ _ _,
    ?_, Y_mem _ _ _, ?_, ?_, ?_, ?_⟩
  · have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton N_ne
  · rw [mem_P]; simp [Y]
  · rw [mem_P]; simp [Y]
  · intro h
    have := congrArg (fun v : E4 => v 0) h
    simp [Y] at this
    exact hr.ne' this
  · intro n hn
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hn
    obtain ⟨c, rfl⟩ := hn
    refine ⟨fun t => Y 0 0 (c / r * t, -(c / r * t)), Filter.Eventually.of_forall fun t => Y_mem _ _ _,
      by simp, ?_⟩
    have k : HasDerivAt (fun t : ℝ => c / r * t) (c / r) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c / r)
    have k' : HasDerivAt (fun t : ℝ => -(c / r * t)) (-(c / r)) 0 := k.neg
    have h := hasDerivAt_vec ((k.const_add 0).cos.const_mul r) ((k.const_add 0).sin.const_mul r)
      ((k'.const_add 0).cos.const_mul r) ((k'.const_add 0).sin.const_mul r)
    convert h using 1
    · rfl
    ext i
    fin_cases i <;> simp [N] <;> field_simp
  · rintro v ⟨c, hc, h0, hd⟩
    rw [hd_euc] at hd
    have a1 := pair_deriv (hd 0) (hd 1) (hc.mono fun t h => h.1)
    have a2 := pair_deriv (hd 2) (hd 3) (hc.mono fun t h => h.2)
    rw [h0] at a1 a2
    simp [Y, hr.ne'] at a1 a2
    rw [mem_P, a1, a2]
