import OMAStatements.S_mo_315834_c2

namespace OMA.P_mo_315834_c2
open OMA.S_mo_315834_c2

/-- bounded and Lipschitz -/
def BL {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (f : E → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem BL.const (v : F) : BL (fun _ : E => v) :=
  ⟨‖v‖, norm_nonneg _, fun _ => le_rfl, fun x y => by simp; positivity⟩

theorem BL.add {f g : E → F} (hf : BL f) (hg : BL g) : BL (fun x => f x + g x) := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  obtain ⟨D, hD, h3, h4⟩ := hg
  refine ⟨C + D, by positivity, fun x => (norm_add_le _ _).trans (add_le_add (h1 x) (h3 x)), ?_⟩
  intro x y
  have : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by abel
  rw [this, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h2 x y) (h4 x y))

theorem BL.smul {f : E → ℝ} {g : E → F} (hf : BL f) (hg : BL g) : BL (fun x => f x • g x) := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  obtain ⟨D, hD, h3, h4⟩ := hg
  refine ⟨C * D + C * D, by positivity, fun x => ?_, ?_⟩
  · rw [norm_smul]
    have := mul_le_mul (h1 x) (h3 x) (norm_nonneg _) hC
    nlinarith [mul_nonneg hC hD]
  intro x y
  have : f x • g x - f y • g y = f x • (g x - g y) + (f x - f y) • g y := by
    rw [smul_sub, sub_smul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have a1 := mul_le_mul (h1 x) (h4 x y) (norm_nonneg _) hC
  have a2 := mul_le_mul (h2 x y) (h3 y) (norm_nonneg _) (by positivity)
  nlinarith

theorem BL.mul {f g : E → ℝ} (hf : BL f) (hg : BL g) : BL (fun x => f x * g x) := hf.smul hg

theorem BL.clm {f : E → F} (hf : BL f) (L : F →L[ℝ] G) : BL (fun x => L (f x)) := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  refine ⟨‖L‖ * C, by positivity, fun x => ?_, fun x y => ?_⟩
  · exact (L.le_opNorm _).trans (by gcongr; exact h1 x)
  · rw [← map_sub, mul_assoc]
    exact (L.le_opNorm _).trans (by gcongr; exact h2 x y)

theorem BL.comp_clm {f : F → G} (hf : BL f) (L : E →L[ℝ] F) : BL (fun x => f (L x)) := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  refine ⟨C + C * ‖L‖, by positivity, fun x => (h1 _).trans (by nlinarith [mul_nonneg hC (norm_nonneg L)]), ?_⟩
  intro x y
  refine (h2 _ _).trans ?_
  rw [← map_sub]
  have := mul_le_mul_of_nonneg_left (L.le_opNorm (x - y)) hC
  nlinarith [mul_nonneg hC (norm_nonneg (x - y))]

theorem BL.sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (h : ∀ i, BL (f i)) :
    BL (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BL.const (E := E) (0 : F)
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem BL.prod {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (h : ∀ i, BL (f i)) :
    BL (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BL.const (E := E) (1 : ℝ)
  | insert i s hi ih => simpa [Finset.prod_insert hi] using (h i).mul ih

theorem BL.of_deriv {f f' : ℝ → ℝ} {C D : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f x| ≤ C) (h2 : ∀ x, |f' x| ≤ D) : BL f := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h1 0)
  have hD : 0 ≤ D := (abs_nonneg _).trans (h2 0)
  refine ⟨C + D, by positivity, fun x => (h1 x).trans (by linarith), fun x y => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f') (s := Set.univ)
    (C := D) (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => h2 z) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  refine this.trans ?_
  gcongr; linarith
end

theorem sq_exp_le {b : ℝ} (hb : 0 < b) (t : ℝ) : t ^ 2 * Real.exp (-(b * t ^ 2)) ≤ 1 / b := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hb]
  nlinarith [Real.add_one_le_exp (b * t ^ 2)]

theorem abs_exp_le {b : ℝ} (hb : 0 < b) (t : ℝ) : |t| * Real.exp (-(b * t ^ 2)) ≤ 1 + 1 / b := by
  have h1 := sq_exp_le hb t
  have h2 : Real.exp (-(b * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hb.le (sq_nonneg t); linarith)
  have h3 : |t| ≤ 1 + t ^ 2 := by rw [← sq_abs t]; nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
  have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(b * t ^ 2))).le
  linarith

theorem hd_exp (b t : ℝ) : HasDerivAt (fun t => Real.exp (-(b * t ^ 2)))
    (-(2 * b) * (t * Real.exp (-(b * t ^ 2)))) t := by
  have h : HasDerivAt (fun t : ℝ => -(b * t ^ 2)) (-(b * (2 * t))) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).fun_neg
  exact h.exp.congr_deriv (by ring)

theorem bl_exp {b : ℝ} (hb : 0 < b) : BL (fun t : ℝ => Real.exp (-(b * t ^ 2))) := by
  refine BL.of_deriv (C := 1) (D := 2 * b * (1 + 1 / b)) (hd_exp b) ?_ ?_
  · intro x
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg hb.le (sq_nonneg x); linarith)
  · intro x
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * b)]
    exact mul_le_mul_of_nonneg_left (abs_exp_le hb x) (by positivity)

theorem bl_id_exp {b : ℝ} (hb : 0 < b) : BL (fun t : ℝ => t * Real.exp (-(b * t ^ 2))) := by
  refine BL.of_deriv (C := 1 + 1 / b) (D := 1 + 2 * b * (1 / b))
    (f' := fun t => Real.exp (-(b * t ^ 2)) + -(2 * b) * (t ^ 2 * Real.exp (-(b * t ^ 2)))) ?_ ?_ ?_
  · intro t
    exact ((hasDerivAt_id' t).fun_mul (hd_exp b t)).congr_deriv (by ring)
  · intro x
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact abs_exp_le hb x
  · intro x
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by have := mul_nonneg hb.le (sq_nonneg x); linarith)
    · rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * b), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (sq_exp_le hb x) (by positivity)

theorem bl_cos (a : ℝ) : BL (fun t : ℝ => Real.cos (a * t)) := by
  refine BL.of_deriv (C := 1) (D := |a|) (f' := fun t => -Real.sin (a * t) * a) ?_ ?_ ?_
  · intro t
    simpa using ((hasDerivAt_id t).const_mul a).cos
  · intro x; exact Real.abs_cos_le_one _
  · intro x
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

theorem bl_sin (a : ℝ) : BL (fun t : ℝ => Real.sin (a * t)) := by
  refine BL.of_deriv (C := 1) (D := |a|) (f' := fun t => Real.cos (a * t) * a) ?_ ?_ ?_
  · intro t
    simpa using ((hasDerivAt_id t).const_mul a).sin
  · intro x; exact Real.abs_sin_le_one _
  · intro x
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- the one-dimensional factor and its derivative -/
noncomputable def u (a b t : ℝ) : ℝ := Real.cos (a * t) * Real.exp (-(b * t ^ 2))
noncomputable def u' (a b t : ℝ) : ℝ :=
  (-a) * (Real.sin (a * t) * Real.exp (-(b * t ^ 2)))
    + (-(2 * b)) * (Real.cos (a * t) * (t * Real.exp (-(b * t ^ 2))))

theorem hd_u (a b t : ℝ) : HasDerivAt (u a b) (u' a b t) t := by
  have h1 : HasDerivAt (fun t => Real.cos (a * t)) (-Real.sin (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).cos
  exact (h1.fun_mul (hd_exp b t)).congr_deriv (by unfold u'; ring)

theorem bl_u (a : ℝ) {b : ℝ} (hb : 0 < b) : BL (u a b) := (bl_cos a).mul (bl_exp hb)
theorem bl_u' (a : ℝ) {b : ℝ} (hb : 0 < b) : BL (u' a b) :=
  ((BL.const (-a)).mul ((bl_sin a).mul (bl_exp hb))).add
    ((BL.const (-(2 * b))).mul ((bl_cos a).mul (bl_id_exp hb)))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def w (x : E) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

theorem w_sub (x y : E) : |w x - w y| ≤ (‖x‖ + ‖y‖) * w x * w y * ‖x - y‖ := by
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h : w x - w y = (‖y‖ - ‖x‖) * ((‖x‖ + ‖y‖) * w x * w y) := by
    unfold w; field_simp; ring
  have h0 : 0 ≤ (‖x‖ + ‖y‖) * w x * w y := by unfold w; positivity
  rw [h, abs_mul, abs_of_nonneg h0, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y

theorem w_pos (x : E) : 0 < w x := by unfold w; positivity
theorem w_le (x : E) : w x ≤ 1 := by
  unfold w; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])
theorem w_n (x : E) : ‖x‖ * w x ≤ 1 := by
  unfold w; rw [← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [sq_nonneg (‖x‖ - 1)]
theorem w_n2 (x : E) : ‖x‖ ^ 2 * w x ≤ 1 := by
  unfold w; rw [← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

theorem bl_w : BL (w : E → ℝ) := by
  refine ⟨2, by norm_num, fun x => ?_, fun x y => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_pos (w_pos x)]; linarith [w_le x]
  · refine (w_sub x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : ‖x‖ * w x * w y ≤ 1 := mul_le_one₀ (w_n x) (w_pos y).le (w_le y)
    have h2 : ‖y‖ * w y * w x ≤ 1 := mul_le_one₀ (w_n y) (w_pos x).le (w_le x)
    nlinarith

theorem bl_wx : BL (fun x : E => w x • x) := by
  refine ⟨3, by norm_num, fun x => ?_, fun x y => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (w_pos x)]; linarith [w_n x]
  · have : w x • x - w y • y = w x • (x - y) + (w x - w y) • y := by
      rw [smul_sub, sub_smul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (w_pos x)]
    have h1 := mul_le_mul_of_nonneg_right (w_le x) (norm_nonneg (x - y))
    have h2 := mul_le_mul_of_nonneg_right (w_sub x y) (norm_nonneg y)
    have h3 : (‖x‖ * w x) * (‖y‖ * w y) ≤ 1 :=
      mul_le_one₀ (w_n x) (mul_nonneg (norm_nonneg _) (w_pos y).le) (w_n y)
    have h4 : (‖y‖ ^ 2 * w y) * w x ≤ 1 := mul_le_one₀ (w_n2 y) (w_pos x).le (w_le x)
    have h5 : (‖x‖ + ‖y‖) * w x * w y * ‖y‖ ≤ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (x - y))
    nlinarith

theorem hd_w (x : E) : HasFDerivAt (fun x : E => -w x)
    (((2 : ℝ) * w x) • (innerSL ℝ (w x • x))) x := by
  have h1 : HasFDerivAt (fun x : E => 1 + ‖x‖ ^ 2) (2 • (innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h2 := (hasDerivAt_inv (by positivity : (1 + ‖x‖ ^ 2) ≠ 0)).comp_hasFDerivAt x h1
  have h3 := h2.neg
  refine h3.congr_fderiv ?_
  ext v
  simp [w]
  field_simp
end

section
variable {n : ℕ}

theorem f_eq (a : Fin n → ℝ) (c : ℝ) :
    f a c = fun x : EuclideanSpace ℝ (Fin n) => -w x + -∏ i, u (a i) (1 / c ^ 2) (x i) := by
  funext x
  have : Real.exp (-‖x‖ ^ 2 / c ^ 2) = ∏ i, Real.exp (-(1 / c ^ 2 * (x i) ^ 2)) := by
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  unfold f u w
  rw [this]
  simp only [Finset.prod_mul_distrib]
  ring

theorem hd_f (a : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (f a c) (((2 : ℝ) * w x) • (innerSL ℝ (w x • x)) +
      (-1 : ℝ) • ∑ i, (∏ j ∈ Finset.univ.erase i, u (a j) (1 / c ^ 2) (x j)) •
        (u' (a i) (1 / c ^ 2) (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) x := by
  rw [f_eq]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => u (a i) (1 / c ^ 2) (x i))
      (u' (a i) (1 / c ^ 2) (x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i _
    exact (hd_u (a i) (1 / c ^ 2) (x i)).comp_hasFDerivAt x
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have h2 := HasFDerivAt.finsetProd h
  refine ((hd_w x).fun_add h2.fun_neg).congr_fderiv ?_
  rw [neg_one_smul]

theorem bl_fderiv (a : Fin n → ℝ) {c : ℝ} (hc : 0 < c) : BL (fderiv ℝ (f a c)) := by
  have hb : 0 < 1 / c ^ 2 := by positivity
  have : fderiv ℝ (f a c) = _ := funext fun x => (hd_f a c x).fderiv
  rw [this]
  refine BL.add (((BL.const 2).mul bl_w).smul (bl_wx.clm (innerSL ℝ))) ((BL.const (-1)).smul ?_)
  refine BL.sum _ fun i => BL.smul (BL.prod _ fun j => ?_) (BL.smul ?_ (BL.const _))
  · exact (bl_u (a j) hb).comp_clm (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  · exact (bl_u' (a i) hb).comp_clm (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

theorem bl_grad (a : Fin n → ℝ) {c : ℝ} (hc : 0 < c) : BL (gradient (f a c)) := by
  obtain ⟨C, hC, h1, h2⟩ := bl_fderiv a hc
  refine ⟨C, hC, fun x => ?_, fun x y => ?_⟩
  · unfold gradient; rw [LinearIsometryEquiv.norm_map]; exact h1 x
  · unfold gradient; rw [← map_sub, LinearIsometryEquiv.norm_map]; exact h2 x y

theorem contDiff_f (a : Fin n → ℝ) (c : ℝ) : ContDiff ℝ 2 (f a c) := by
  unfold f
  have h : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  refine ContDiff.sub (ContDiff.div contDiff_const (contDiff_const.add h) fun x => by positivity)
    (ContDiff.mul (contDiff_prod fun i _ => ?_) ?_)
  · exact Real.contDiff_cos.comp (contDiff_const.mul
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff)
  · exact Real.contDiff_exp.comp (h.neg.div_const _)

theorem f_zero (a : Fin n → ℝ) (c : ℝ) : f a c 0 = -2 := by
  simp [f]; norm_num

theorem f_neg (a : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : f a c (-x) = f a c x := by
  simp [f]

theorem f_min (a : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    f a c 0 < f a c x := by
  rw [f_zero]
  unfold f
  have hx' : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
  have h1 : -1 < -1 / (1 + ‖x‖ ^ 2) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have h2 : |∏ i, Real.cos (a i * x i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _
  have h3 : Real.exp (-‖x‖ ^ 2 / c ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have h4 : (∏ i, Real.cos (a i * x i)) * Real.exp (-‖x‖ ^ 2 / c ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2) (Real.exp_pos _).le).trans (by linarith)
  linarith

theorem local_min (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c) (k : Fin n → ℤ)
    (hk : k ≠ 0)
    (h : (∑ i, (2 * Real.pi * (k i : ℝ) / a i) ^ 2) * (1 + ∑ i, (2 * Real.pi * (k i : ℝ) / a i) ^ 2) ≤ c ^ 2) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      (∀ i, |x i - 2 * Real.pi * (k i : ℝ) / a i| < Real.pi / (2 * a i)) ∧
      IsLocalMin (f a c) x ∧ f a c 0 < f a c x := by
  have hpi := Real.pi_pos
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin n), ∀ i, p i = 2 * Real.pi * (k i : ℝ) / a i :=
    ⟨WithLp.toLp 2 fun i => 2 * Real.pi * (k i : ℝ) / a i, fun i => rfl⟩
  simp only [← hp] at h ⊢
  have hn : ∑ i, (p i) ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [hn] at h
  -- nonzero points
  have hne : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, |x i - p i| < Real.pi / (2 * a i)) → x ≠ 0 := by
    rintro x hx rfl
    apply hk
    funext i
    have h1 := hx i
    have h2 := ha i
    rw [hp] at h1
    simp only [PiLp.zero_apply, zero_sub, abs_neg] at h1
    rw [abs_div, abs_mul, abs_of_pos h2, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      div_lt_div_iff₀ h2 (by positivity)] at h1
    have h3 : |(k i : ℝ)| < 1 := by
      by_contra hcon
      push Not at hcon
      have : Real.pi * a i * 4 * 1 ≤ Real.pi * a i * 4 * |(k i : ℝ)| := by gcongr
      nlinarith [mul_pos hpi h2]
    have h4 : |k i| < 1 := by exact_mod_cast h3
    simpa using Int.abs_lt_one_iff.1 h4
  have hp0 : p ≠ 0 := hne p fun i => by have := ha i; simp; positivity
  have hpn : 0 < ‖p‖ ^ 2 := by have := norm_pos_iff.2 hp0; positivity
  -- value at p
  have hcos : ∏ i, Real.cos (a i * p i) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have : a i * p i = (k i : ℝ) * (2 * Real.pi) := by
      rw [hp]; have := (ha i).ne'; field_simp
    rw [this, Real.cos_int_mul_two_pi]
  have hfp : f a c p < -1 := by
    unfold f
    rw [hcos, one_mul]
    have h1 : -‖p‖ ^ 2 / c ^ 2 + 1 < Real.exp (-‖p‖ ^ 2 / c ^ 2) :=
      Real.add_one_lt_exp (by have : 0 < ‖p‖ ^ 2 / c ^ 2 := by positivity
                              rw [neg_div]; linarith)
    have h2 : ‖p‖ ^ 2 / c ^ 2 ≤ 1 / (1 + ‖p‖ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : -1 / (1 + ‖p‖ ^ 2) = - (1 / (1 + ‖p‖ ^ 2)) := by ring
    rw [neg_div] at h1
    rw [h3]
    rw [neg_div]
    linarith
  -- compact box
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i - p i| ≤ Real.pi / (2 * a i)}
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i - p i| < Real.pi / (2 * a i)}
  have hcx : ∀ i, Continuous fun x : EuclideanSpace ℝ (Fin n) => |x i - p i| := fun i => by fun_prop
  have hKc : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hcx i) continuous_const
  have hUo : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hcx i) continuous_const
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := p) (r := √(∑ i, (Real.pi / (2 * a i)) ^ 2))).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  have hpK : p ∈ K := fun i => by have := ha i; simp; positivity
  obtain ⟨x, hxK, hx⟩ := hK.exists_isMinOn ⟨p, hpK⟩ (contDiff_f a c).continuous.continuousOn
  have hxp : f a c x ≤ f a c p := hx hpK
  have hxU : x ∈ U := by
    intro i
    refine lt_of_le_of_ne (hxK i) fun heq => ?_
    have hz : Real.cos (a i * x i) = 0 := by
      have hai := (ha i).ne'
      have e : a i * x i = a i * (x i - p i) + (k i : ℝ) * (2 * Real.pi) := by
        rw [mul_sub, hp]; field_simp; ring
      rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, abs_of_pos (ha i), heq]
      have : a i * (Real.pi / (2 * a i)) = Real.pi / 2 := by field_simp
      rw [this, Real.cos_pi_div_two]
    have : f a c x = -1 / (1 + ‖x‖ ^ 2) := by
      unfold f
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]; ring
    have h1 : -1 ≤ -1 / (1 + ‖x‖ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖x‖]
    linarith
  refine ⟨x, hxU, hx.isLocalMin (Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy i => (hy i).le), ?_⟩
  exact f_min a c x (hne x hxU)

theorem sum_le (a : Fin n → ℝ) (N : ℕ) (k : Fin n → ℤ) (hk : ∀ i, |k i| ≤ (N : ℤ)) :
    ∑ i, (2 * Real.pi * (k i : ℝ) / a i) ^ 2 ≤ ∑ i, (2 * Real.pi * (N : ℝ) / a i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |(k i : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hk i
  have h2 : (k i : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [div_pow, div_pow, mul_pow, mul_pow _ (N : ℝ)]
  gcongr
end

end OMA.P_mo_315834_c2

open OMA.S_mo_315834_c2 OMA.P_mo_315834_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_315834_c2.main := by
  intro n hn a ha N hN
  set R := ∑ i, (2 * Real.pi * (N : ℝ) / a i) ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨1 + R, by positivity, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have key : ∀ k : Fin n → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (N : ℤ)) →
        ∃ x : EuclideanSpace ℝ (Fin n),
          (∀ i, |x i - 2 * Real.pi * (k i : ℝ) / a i| < Real.pi / (2 * a i)) ∧
          IsLocalMin (f a c) x ∧ f a c 0 < f a c x := by
    intro k hk hkN
    refine local_min a ha hc0 k hk ?_
    have h1 := sum_le a N k hkN
    rw [← hR] at h1
    have h0 : 0 ≤ ∑ i, (2 * Real.pi * (k i : ℝ) / a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  obtain ⟨C, hC, h1, h2⟩ := bl_grad a hc0
  refine ⟨contDiff_f a c, ?_, f_min a c, f_neg a c, key, ⟨C, h1⟩, ⟨⟨C, hC⟩, ?_⟩⟩
  · intro hconv
    obtain ⟨x, -, hx, hlt⟩ := key (fun _ => 1)
      (fun h => by simpa using congrFun h ⟨0, hn⟩) (fun _ => by simpa using hN)
    have := IsMinOn.of_isLocalMin_of_convex_univ hx hconv 0
    exact absurd this (not_le.2 hlt)
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact h2 x y
