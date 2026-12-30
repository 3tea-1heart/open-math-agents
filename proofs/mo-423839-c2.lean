import OMAStatements.S_mo_423839_c2

open UpperHalfPlane MatrixGroups OMA.S_mo_423839_c2

namespace OMA.P_mo_423839_c2

lemma zero3 {x y z : ℝ} (h : ¬ 0 < x ^ 2 + y ^ 2 + z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  refine ⟨pow_eq_zero_iff two_ne_zero |>.1 ?_, pow_eq_zero_iff two_ne_zero |>.1 ?_,
    pow_eq_zero_iff two_ne_zero |>.1 ?_⟩ <;> linarith

lemma toTorus_eq (p q : E3) :
    toTorus p = toTorus q ↔ ∃ n : Fin 3 → ℤ, ∀ i, p i - q i = n i := by
  constructor
  · intro h
    have h' : ∀ i, ∃ n : ℤ, p i - q i = n := by
      intro i
      have hi := congrFun h i
      simp only [toTorus] at hi
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hi
      obtain ⟨n, hn⟩ := hi
      exact ⟨n, by simpa using hn.symm⟩
    choose n hn using h'
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    funext i
    simp only [toTorus]
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨n i, by simpa using (hn i).symm⟩

lemma mem_G (K L M : ℤ) (p : E3) :
    toTorus p ∈ G K L M ↔ ∃ n : ℤ, (K : ℝ) * p 0 + L * p 1 + M * p 2 = n := by
  have : K • toTorus p 0 + L • toTorus p 1 + M • toTorus p 2
      = (((K : ℝ) * p 0 + L * p 1 + M * p 2 : ℝ) : AddCircle (1 : ℝ)) := by
    simp only [toTorus, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  simp only [G, Set.mem_ofPred_eq]
  rw [this, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩

/-- coordinates of the plane by a similarity. -/
structure Frame (K L M : ℤ) (τ₀ : ℍ) where
  Φ : ℂ →L[ℝ] E3
  Ψ : E3 →L[ℝ] ℂ
  s : ℝ
  hs : 0 < s
  c : ℝ
  hc : 0 < c
  ΨΦ : ∀ z, Ψ (Φ z) = z
  ΦΨ : ∀ p : E3, (K : ℝ) * p 0 + L * p 1 + M * p 2 = 0 → Φ (Ψ p) = p
  plane : ∀ z, (K : ℝ) * Φ z 0 + L * Φ z 1 + M * Φ z 2 = 0
  norm : ∀ z, ‖Φ z‖ = s * ‖z‖
  det : ∀ a b, Matrix.det !![Φ a 0, Φ a 1, Φ a 2; Φ b 0, Φ b 1, Φ b 2; (K : ℝ), (L : ℝ), (M : ℝ)]
    = c * (a.re * b.im - a.im * b.re)
  int : ∀ z, (∃ n : Fin 3 → ℤ, ∀ i, Φ z i = n i) ↔ ∃ m n : ℤ, z = m + n * (τ₀ : ℂ)
  bez : ∃ m : Fin 3 → ℤ, K * m 0 + L * m 1 + M * m 2 = 1

lemma param_of_orbit {K L M : ℤ} {τ₀ : ℍ} (f : Frame K L M τ₀) (γ : SL(2, ℤ)) :
    IsParameter K L M (γ • τ₀) := by
  have hτ := coe_specialLinearGroup_apply γ τ₀
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hτ
  have hd := Matrix.det_fin_two γ.1
  rw [γ.2] at hd
  generalize γ.1 0 0 = a at *
  generalize γ.1 0 1 = b at *
  generalize γ.1 1 0 = c at *
  generalize γ.1 1 1 = d at *
  generalize γ • τ₀ = τ at *
  have hdC : (1 : ℂ) = a * d - b * c := by exact_mod_cast hd
  set α : ℂ := c * τ₀ + d with hα
  have him : (τ₀ : ℂ).im ≠ 0 := τ₀.im_pos.ne'
  have hα0 : α ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    simp [hα] at h1
    have h1' : c = 0 := h1.resolve_right him
    have h2 := congrArg Complex.re h0
    simp [hα, h1'] at h2
    rw [h1', h2] at hd; simp at hd
  have hατ : α * τ = a * τ₀ + b := by rw [hτ]; field_simp
  let A : ℂ →L[ℝ] E3 := f.Φ.comp ((ContinuousLinearMap.mul ℝ ℂ) α)
  have hA : ∀ z, A z = f.Φ (α * z) := fun z => rfl
  refine ⟨A, fun z => ⟨A, f.s * ‖α‖, A.hasFDerivAt, mul_pos f.hs (norm_pos_iff.2 hα0), ?_, ?_⟩,
    ?_, ?_⟩
  · intro w; rw [hA, f.norm, norm_mul]; ring
  · rw [hA, hA, f.det]
    apply mul_pos f.hc
    have : 0 < Complex.normSq α := Complex.normSq_pos.2 hα0
    rw [Complex.normSq_apply] at this
    simp
    linarith
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (mem_G _ _ _ _).2 ⟨0, by rw [hA, f.plane]; simp⟩
    · intro hx
      have hsurj : ∀ i, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = x i := fun i =>
        QuotientAddGroup.mk_surjective (x i)
      choose r hr using hsurj
      have hx' : x = toTorus (WithLp.toLp 2 r) := by funext i; simp [toTorus, hr]
      rw [hx', mem_G] at hx
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := f.bez
      have hmR : (K : ℝ) * m 0 + L * m 1 + M * m 2 = 1 := by exact_mod_cast hm
      let p : E3 := WithLp.toLp 2 (fun i => r i - n * m i)
      have hp : f.Φ (f.Ψ p) = p := by
        apply f.ΦΨ
        simp only [p]
        simp only at hn
        linear_combination hn - n * hmR
      refine ⟨f.Ψ p / α, ?_⟩
      simp only
      rw [hA, mul_div_cancel₀ _ hα0, hp, hx', toTorus_eq]
      exact ⟨fun i => - (n * m i), fun i => by simp [p]⟩
  · intro z w
    rw [toTorus_eq]
    have h1 : ∀ i, A z i - A w i = f.Φ (α * (z - w)) i := by
      intro i; rw [mul_sub, map_sub]; rfl
    simp only [h1]
    rw [f.int]
    constructor
    · rintro ⟨m, n, h⟩
      refine ⟨a * m - b * n, d * n - c * m, ?_⟩
      apply mul_left_cancel₀ hα0
      push_cast
      rw [h]
      linear_combination (-(d * n - c * m) : ℂ) * hατ + (-(a * m - b * n) : ℂ) * hα
        + (m + n * τ₀ : ℂ) * hdC
    · rintro ⟨m, n, h⟩
      refine ⟨d * m + b * n, c * m + a * n, ?_⟩
      rw [h]
      push_cast
      linear_combination (n : ℂ) * hατ + (m : ℂ) * hα

lemma const_of_int {f : ℂ → ℝ} (hf : Continuous f) (h : ∀ z, ∃ n : ℤ, f z = n) (z w : ℂ) :
    f z = f w := by
  choose n hn using h
  have hn' : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    exact hf.congr hn
  rw [hn, hn, PreconnectedSpace.constant inferInstance hn' (x := z) (y := w)]

lemma rot {a b : ℂ} (h1 : ‖a‖ = ‖b‖) (h2 : ‖a + b‖ ^ 2 = 2 * ‖a‖ ^ 2)
    (h3 : 0 < a.re * b.im - a.im * b.re) : b = Complex.I * a := by
  have h1' : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by rw [h1]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1' h2
  simp only [Complex.add_re, Complex.add_im] at h2
  have h4 : a.re * b.re + a.im * b.im = 0 := by linarith
  have h5 : a.re * b.im - a.im * b.re = a.re * a.re + a.im * a.im := by
    have : (a.re * b.im - a.im * b.re) ^ 2 = (a.re * a.re + a.im * a.im) ^ 2 := by
      linear_combination (-(a.re * a.re + a.im * a.im)) * h1' - (a.re * b.re + a.im * b.im) * h4
    exact (sq_eq_sq₀ h3.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).1 this
  have h6 : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by linear_combination (-2) * h5 - h1'
  obtain ⟨h7, h8, -⟩ := zero3 (x := b.re + a.im) (y := b.im - a.re) (z := 0)
    (by rw [h6]; simp)
  apply Complex.ext <;> simp <;> linarith

lemma affine_of_periodic {g : ℂ → ℂ} (hg : Differentiable ℂ g) (τ : ℍ)
    (hp : ∀ m n : ℤ, ∀ z w, g (z + (m + n * τ)) - g z = g (w + (m + n * τ)) - g w) :
    ∃ α : ℂ, ∀ z, g z = α * z + g 0 := by
  have hd : ∀ m n : ℤ, ∀ z, deriv g (z + (m + n * τ)) = deriv g z := by
    intro m n z
    have : (fun z => g (z + (m + n * τ))) = fun z => g z + (g (0 + (m + n * τ)) - g 0) := by
      funext z; linear_combination hp m n z 0
    have h2 := congrArg (fun f => deriv f z) this
    simpa [deriv_comp_add_const] using h2
  have hdd : Differentiable ℂ (deriv g) := hg.deriv
  have him : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
  have hb : Bornology.IsBounded (Set.range (deriv g)) := by
    have hc : IsCompact ((fun p : ℝ × ℝ => deriv g (p.1 + p.2 * τ)) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) := by
      apply (isCompact_Icc.prod isCompact_Icc).image
      exact hdd.continuous.comp (by fun_prop)
    apply hc.isBounded.subset
    rintro _ ⟨z, rfl⟩
    let y := z.im / (τ : ℂ).im
    let x := z.re - y * (τ : ℂ).re
    have hz : z = x + y * τ := by
      apply Complex.ext
      · simp [x]
      · simp only [y, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]; field_simp; ring
    refine ⟨(Int.fract x, Int.fract y), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
    simp only
    rw [← hd ⌊x⌋ ⌊y⌋]
    congr 1
    have hx := Int.fract_add_floor x
    have hy := Int.fract_add_floor y
    have hx' : ((Int.fract x : ℝ) : ℂ) + (⌊x⌋ : ℂ) = x := by exact_mod_cast congrArg Complex.ofReal hx
    have hy' : ((Int.fract y : ℝ) : ℂ) + (⌊y⌋ : ℂ) = y := by exact_mod_cast congrArg Complex.ofReal hy
    rw [hz]
    linear_combination hx' + τ * hy'
  refine ⟨deriv g 0, fun z => ?_⟩
  have hh : Differentiable ℂ (fun z => g z - deriv g 0 * z) := by fun_prop
  have := is_const_of_deriv_eq_zero hh (fun z => by
    rw [deriv_fun_sub hg.differentiableAt (by fun_prop)]
    simp [hdd.apply_eq_apply_of_bounded hb z 0]) z 0
  simp at this
  linear_combination this

lemma lattice_orbit (τ τ₀ : ℍ) (α : ℂ) (hα : α ≠ 0)
    (h : ∀ z : ℂ, (∃ m n : ℤ, α * z = m + n * (τ₀ : ℂ)) ↔ ∃ m n : ℤ, z = m + n * (τ : ℂ)) :
    ∃ γ : SL(2, ℤ), τ = γ • τ₀ := by
  obtain ⟨d, c, h1⟩ := (h 1).2 ⟨1, 0, by simp⟩
  obtain ⟨b, a, h2⟩ := (h τ).2 ⟨0, 1, by simp⟩
  obtain ⟨p, q, h3⟩ := (h (1 / α)).1 ⟨1, 0, by field_simp; simp⟩
  obtain ⟨r, s, h4⟩ := (h (τ₀ / α)).1 ⟨0, 1, by field_simp; simp⟩
  have h3' : (1 : ℂ) = p * (d + c * τ₀) + q * (b + a * τ₀) := by
    rw [← h1, ← h2]; rw [div_eq_iff hα] at h3; linear_combination h3
  have h4' : (τ₀ : ℂ) = r * (d + c * τ₀) + s * (b + a * τ₀) := by
    rw [← h1, ← h2]; rw [div_eq_iff hα] at h4; linear_combination h4
  have him : 0 < (τ₀ : ℂ).im := τ₀.im_pos
  have indep : ∀ x y : ℤ, (x : ℂ) + y * (τ₀ : ℂ) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have e1 := congrArg Complex.im hxy
    simp at e1
    have e1' : y = 0 := e1.resolve_right him.ne'
    subst e1'
    simpa using hxy
  obtain ⟨e1, e2⟩ := indep (p * d + q * b - 1) (p * c + q * a) (by
    push_cast; linear_combination -h3')
  obtain ⟨e3, e4⟩ := indep (r * d + s * b) (r * c + s * a - 1) (by
    push_cast; linear_combination -h4')
  have hdet : (a * d - b * c) * (p * s - q * r) = 1 := by
    linear_combination (r * c + s * a) * e1 + e4 - (r * d + s * b) * e2
  have hunit : a * d - b * c = 1 ∨ a * d - b * c = -1 :=
    Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet)
  have hτ : (τ : ℂ) * (d + c * τ₀) = b + a * τ₀ := by
    rw [← h1, ← h2]; ring
  have hden : (d : ℂ) + c * τ₀ ≠ 0 := by rw [← h1]; simpa using hα
  have hpos : 0 < (a * d - b * c : ℝ) := by
    have e5 := congrArg Complex.re hτ
    have e6 := congrArg Complex.im hτ
    simp at e5 e6
    have hn : 0 < Complex.normSq ((d : ℂ) + c * τ₀) := Complex.normSq_pos.2 hden
    rw [Complex.normSq_apply] at hn
    simp at hn
    have hτi : 0 < (τ : ℂ).im := τ.im_pos
    simp at hτi him
    have : (a * d - b * c : ℝ) * τ₀.im = τ.im *
        ((d + c * τ₀.re) * (d + c * τ₀.re) + c * τ₀.im * (c * τ₀.im)) := by
      linear_combination (c * τ₀.im) * e5 - (d + c * τ₀.re) * e6
    have h7 := mul_pos hτi hn
    rw [← this] at h7
    exact pos_of_mul_pos_left h7 him.le
  have hpos' : 0 < a * d - b * c := by exact_mod_cast hpos
  have hone : a * d - b * c = 1 := by omega
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hone⟩
  refine ⟨γ, ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have g00 : γ.1 0 0 = a := rfl
  have g01 : γ.1 0 1 = b := rfl
  have g10 : γ.1 1 0 = c := rfl
  have g11 : γ.1 1 1 = d := rfl
  rw [g00, g01, g10, g11]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hden)]
  linear_combination hτ

lemma orbit_of_param {K L M : ℤ} {τ₀ : ℍ} (f : Frame K L M τ₀) (τ : ℍ)
    (h : IsParameter K L M τ) : ∃ γ : SL(2, ℤ), τ = γ • τ₀ := by
  obtain ⟨F, hF, hr, hk⟩ := h
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨A, r, hA, -⟩ := hF z
    exact hA.continuousAt
  have hFi : ∀ i, Continuous fun z => F z i := fun i => by fun_prop
  -- the functional is constant
  have hconst : ∀ z w, (K : ℝ) * F z 0 + L * F z 1 + M * F z 2
      = (K : ℝ) * F w 0 + L * F w 1 + M * F w 2 := by
    apply const_of_int (f := fun z => (K : ℝ) * F z 0 + L * F z 1 + M * F z 2)
    · exact ((continuous_const.mul (hFi 0)).add (continuous_const.mul (hFi 1))).add
        (continuous_const.mul (hFi 2))
    · intro z
      exact (mem_G _ _ _ _).1 (hr ▸ ⟨z, rfl⟩)
  -- the derivative maps into the plane
  have hAp : ∀ z (A : ℂ →L[ℝ] E3), HasFDerivAt F A z → ∀ w,
      (K : ℝ) * A w 0 + L * A w 1 + M * A w 2 = 0 := by
    intro z A hA w
    let ℓ : E3 →L[ℝ] ℝ := (K : ℝ) • EuclideanSpace.proj 0 + (L : ℝ) • EuclideanSpace.proj 1
      + (M : ℝ) • EuclideanSpace.proj 2
    have h1 : HasFDerivAt (fun z => ℓ (F z)) (ℓ.comp A) z := ℓ.hasFDerivAt.comp z hA
    have h2 : (fun z => ℓ (F z)) = fun _ => ℓ (F 0) := by
      funext z; simpa [ℓ] using hconst z 0
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_const _ _)
    have h4 := congrArg (fun B => B w) h3
    simpa [ℓ] using h4
  let g : ℂ → ℂ := fun z => f.Ψ (F z)
  have hg : ∀ z, ∃ α : ℂ, α ≠ 0 ∧ HasDerivAt g α z := by
    intro z
    obtain ⟨A, r, hA, hr0, hn, hdet⟩ := hF z
    have hP := hAp z A hA
    have hinv : ∀ w, f.Φ (f.Ψ (A w)) = A w := fun w => f.ΦΨ _ (hP w)
    set a := f.Ψ (A 1) with ha
    set b := f.Ψ (A Complex.I) with hb
    have hnorm : ∀ w, f.s * ‖f.Ψ (A w)‖ = r * ‖w‖ := by
      intro w; rw [← f.norm, hinv, hn]
    have n1 := hnorm 1
    have n2 := hnorm Complex.I
    have n3 := hnorm (1 + Complex.I)
    rw [← ha] at n1
    rw [← hb] at n2
    rw [map_add, map_add, ← ha, ← hb] at n3
    simp at n1 n2
    have hI : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have hs := f.hs
    have hrot : b = Complex.I * a := by
      apply rot
      · exact mul_left_cancel₀ hs.ne' (n1.trans n2.symm)
      · have e : (f.s * ‖a + b‖) ^ 2 = 2 * (f.s * ‖a‖) ^ 2 := by
          rw [n3, n1, mul_pow, hI]; ring
        have hs2 : f.s ^ 2 ≠ 0 := by positivity
        apply mul_left_cancel₀ hs2
        linear_combination e
      · rw [← hinv 1, ← hinv Complex.I, f.det] at hdet
        exact pos_of_mul_pos_right hdet f.hc.le
    refine ⟨a, ?_, ?_⟩
    · intro h0; rw [h0] at n1; simp at n1; exact hr0.ne n1
    · have h1 : HasFDerivAt g (f.Ψ.comp A) z := f.Ψ.hasFDerivAt.comp z hA
      have h2 : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℂ a) z := by
        apply hasFDerivAt_of_restrictScalars ℝ h1
        apply ContinuousLinearMap.ext
        intro w
        have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
          apply Complex.ext <;> simp
        have e : f.Ψ (A w) = w.re • a + w.im • b := by
          conv_lhs => rw [hw]
          rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        change w • a = f.Ψ (A w)
        rw [e, hrot]
        conv_lhs => rw [hw]
        simp only [smul_eq_mul, Complex.real_smul]
        ring
      simpa using h2.hasDerivAt
  have hgd : Differentiable ℂ g := fun z => by
    obtain ⟨α, -, h⟩ := hg z; exact h.differentiableAt
  have hper : ∀ m n : ℤ, ∀ z w, g (z + (m + n * τ)) - g z = g (w + (m + n * τ)) - g w := by
    intro m n z w
    have h1 : ∀ i, ∀ z w, F (z + (m + n * τ)) i - F z i = F (w + (m + n * τ)) i - F w i := by
      intro i
      apply const_of_int (f := fun z => F (z + (m + n * τ)) i - F z i)
      · exact ((hFi i).comp (by fun_prop)).sub (hFi i)
      · intro z
        obtain ⟨k, hk⟩ := (toTorus_eq _ _).1 ((hk (z + (m + n * τ)) z).2 ⟨m, n, by ring⟩)
        exact ⟨k i, hk i⟩
    have h2 : F (z + (m + n * τ)) - F z = F (w + (m + n * τ)) - F w := by
      ext i; exact h1 i z w
    simp only [g]
    rw [← map_sub, ← map_sub, h2]
  obtain ⟨α, hα⟩ := affine_of_periodic hgd τ hper
  have hα0 : α ≠ 0 := by
    obtain ⟨β, hβ, h1⟩ := hg 0
    have h2 : HasDerivAt g α 0 := by
      have : g = fun z => α * z + g 0 := funext hα
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul α).add_const (g 0)
    rw [h2.unique h1]; exact hβ
  have hFΦ : ∀ z, f.Φ (α * z) = F z - F 0 := by
    intro z
    have h1 : α * z = f.Ψ (F z - F 0) := by
      rw [map_sub]; linear_combination -(hα z)
    rw [h1]
    apply f.ΦΨ
    simp only [PiLp.sub_apply]
    linear_combination hconst z 0
  apply lattice_orbit τ τ₀ α hα0
  intro z
  rw [← f.int, hFΦ]
  have := hk z 0
  rw [toTorus_eq, sub_zero] at this
  simpa using this

lemma param_iff {K L M : ℤ} {τ₀ : ℍ} (f : Frame K L M τ₀) (τ : ℍ) :
    IsParameter K L M τ ↔ ∃ γ : SL(2, ℤ), τ = γ • τ₀ :=
  ⟨orbit_of_param f τ, by rintro ⟨γ, rfl⟩; exact param_of_orbit f γ⟩

lemma decomp (K L M a b c p q r : ℝ) (h1 : K*p+L*q+M*r=0) (h2 : K*a+L*b+M*c=0) :
    ((K^2+L^2+M^2)*(a^2+b^2+c^2)*p = (K^2+L^2+M^2)*(p*a+q*b+r*c)*a
      + (p*(L*c-M*b)+q*(M*a-K*c)+r*(K*b-L*a))*(L*c-M*b)) ∧
    ((K^2+L^2+M^2)*(a^2+b^2+c^2)*q = (K^2+L^2+M^2)*(p*a+q*b+r*c)*b
      + (p*(L*c-M*b)+q*(M*a-K*c)+r*(K*b-L*a))*(M*a-K*c)) ∧
    ((K^2+L^2+M^2)*(a^2+b^2+c^2)*r = (K^2+L^2+M^2)*(p*a+q*b+r*c)*c
      + (p*(L*c-M*b)+q*(M*a-K*c)+r*(K*b-L*a))*(K*b-L*a)) := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

lemma j_smul (γ : SL(2, ℤ)) (τ : ℍ) : j (γ • τ) = j τ := by
  have h1 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) (show Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range
      from ⟨γ, rfl⟩) τ
  have h2 := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) (show Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ (Matrix.SpecialLinearGroup.mapGL ℝ).range
      from ⟨γ, rfl⟩) τ
  have e : (Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ = γ • τ := rfl
  rw [e] at h1 h2
  have h2' : ModularForm.discriminant (γ • τ) =
    denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (12:ℤ) * ModularForm.discriminant τ := h2
  have hd := denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hD := ModularForm.discriminant_ne_zero τ
  unfold j
  rw [h1, h2']
  rw [div_eq_div_iff (mul_ne_zero (zpow_ne_zero _ hd) hD) hD]
  have : (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (4:ℤ))^3 = denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (12:ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [mul_pow, this]; ring

lemma exists_Phi (a b c a' b' c' : ℝ) : ∃ Φ : ℂ →L[ℝ] E3,
    (∀ z, Φ z 0 = z.re * a + z.im * a') ∧ (∀ z, Φ z 1 = z.re * b + z.im * b') ∧
    ∀ z, Φ z 2 = z.re * c + z.im * c' :=
  ⟨Complex.reCLM.smulRight (WithLp.toLp 2 ![a, b, c])
    + Complex.imCLM.smulRight (WithLp.toLp 2 ![a', b', c']),
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

lemma exists_Psi (a b c a' b' c' s t : ℝ) : ∃ Ψ : E3 →L[ℝ] ℂ,
    (∀ p, (Ψ p).re = (p 0 * a + p 1 * b + p 2 * c) / s) ∧
    ∀ p, (Ψ p).im = (p 0 * a' + p 1 * b' + p 2 * c') / t :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := fun p => (⟨(p 0 * a + p 1 * b + p 2 * c) / s,
        (p 0 * a' + p 1 * b' + p 2 * c') / t⟩ : ℂ)
      map_add' := fun p q => by
        apply Complex.ext
        · simp only [PiLp.add_apply, Complex.add_re]; ring
        · simp only [PiLp.add_apply, Complex.add_im]; ring
      map_smul' := fun t p => by
        apply Complex.ext
        · simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.re_ofReal_mul,
            RingHom.id_apply]; ring
        · simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, Complex.im_ofReal_mul,
            RingHom.id_apply]; ring }, fun _ => rfl, fun _ => rfl⟩

lemma exists_frame (K L M : ℤ) (v w : Fin 3 → ℤ) (τ₀ : ℍ)
    (c0 : v 1 * w 2 - v 2 * w 1 = K) (c1 : v 2 * w 0 - v 0 * w 2 = L)
    (c2 : v 0 * w 1 - v 1 * w 0 = M)
    (hb : ∀ n : Fin 3 → ℤ, K * n 0 + L * n 1 + M * n 2 = 0 → ∃ a b : ℤ, ∀ i, n i = a * v i + b * w i)
    (bez : ∃ m : Fin 3 → ℤ, K * m 0 + L * m 1 + M * m 2 = 1)
    (hre : ((v 0 : ℝ) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * τ₀.re = v 0 * w 0 + v 1 * w 1 + v 2 * w 2)
    (him : ((v 0 : ℝ) ^ 2 + v 1 ^ 2 + v 2 ^ 2) * τ₀.im = √((K : ℝ) ^ 2 + L ^ 2 + M ^ 2)) :
    Nonempty (Frame K L M τ₀) := by
  have c0' : (v 1 * w 2 - v 2 * w 1 : ℝ) = K := by exact_mod_cast c0
  have c1' : (v 2 * w 0 - v 0 * w 2 : ℝ) = L := by exact_mod_cast c1
  have c2' : (v 0 * w 1 - v 1 * w 0 : ℝ) = M := by exact_mod_cast c2
  have bez' : ∃ m0 m1 m2 : ℝ, (K : ℝ) * m0 + L * m1 + M * m2 = 1 := by
    obtain ⟨m, hm⟩ := bez; exact ⟨m 0, m 1, m 2, by exact_mod_cast hm⟩
  have hb' : ∀ n : Fin 3 → ℤ, (K : ℝ) * n 0 + L * n 1 + M * n 2 = 0 →
      ∃ a b : ℤ, ∀ i, (n i : ℝ) = a * v i + b * w i := by
    intro n hn
    obtain ⟨a, b, h⟩ := hb n (by exact_mod_cast hn)
    exact ⟨a, b, fun i => by exact_mod_cast h i⟩
  have hvZ : ∀ (a b : ℤ) i, (a : ℝ) * v i + b * w i = ((a * v i + b * w i : ℤ) : ℝ) := by
    intros; push_cast; rfl
  have hD : 0 < (K : ℝ) ^ 2 + L ^ 2 + M ^ 2 := by
    obtain ⟨m0, m1, m2, hm⟩ := bez'
    by_contra hcon
    obtain ⟨h0, h1, h2⟩ := zero3 hcon
    rw [h0, h1, h2] at hm; simp at hm
  have hS2 := Real.sq_sqrt hD.le
  have hS := Real.sqrt_pos.2 hD
  set S := √((K : ℝ) ^ 2 + L ^ 2 + M ^ 2) with hSdef
  clear_value S
  have hτ := τ₀.im_pos
  have hVpos : 0 < (v 0 : ℝ) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [← him] at hS; exact pos_of_mul_pos_left hS hτ.le
  have hRV := Real.sq_sqrt hVpos.le
  have hR := Real.sqrt_pos.2 hVpos
  have hperp : (K : ℝ) * v 0 + L * v 1 + M * v 2 = 0 := by rw [← c0', ← c1', ← c2']; ring
  clear c0 c1 c2 hb hSdef
  set k : ℝ := (K : ℝ) with hk
  set l : ℝ := (L : ℝ) with hl
  set m : ℝ := (M : ℝ) with hm
  set a : ℝ := (v 0 : ℝ) with ha
  set b : ℝ := (v 1 : ℝ) with hb
  set c : ℝ := (v 2 : ℝ) with hc
  obtain ⟨Φ, p0, p1, p2⟩ := exists_Phi a b c ((l*c-m*b)/S) ((m*a-k*c)/S) ((k*b-l*a)/S)
  obtain ⟨Ψ, qr, qi⟩ := exists_Psi a b c (l*c-m*b) (m*a-k*c) (k*b-l*a) (a^2+b^2+c^2)
    (S*(a^2+b^2+c^2))
  have hu : (l*c-m*b)^2 + (m*a-k*c)^2 + (k*b-l*a)^2 = S^2 * (a^2+b^2+c^2) := by
    rw [hS2]; linear_combination (-(k*a+l*b+m*c)) * hperp
  have hΨΦ : ∀ z, Ψ (Φ z) = z := by
    intro z
    apply Complex.ext
    · rw [qr, p0, p1, p2]; field_simp; ring
    · rw [qi, p0, p1, p2]; field_simp; linear_combination z.im * hu
  have hw : ∀ i, Φ τ₀ i = w i := by
    have hre' : (τ₀ : ℂ).re = (a * w 0 + b * w 1 + c * w 2)/(a^2+b^2+c^2) := by
      rw [eq_div_iff hVpos.ne', show (τ₀ : ℂ).re = τ₀.re from rfl]; linear_combination hre
    have him' : (τ₀ : ℂ).im = S/(a^2+b^2+c^2) := by
      rw [eq_div_iff hVpos.ne', show (τ₀ : ℂ).im = τ₀.im from rfl]; linear_combination him
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [p0, hre', him']; field_simp; rw [← c1', ← c2']; ring
    · simp only [Fin.mk_one]
      rw [p1, hre', him']; field_simp; rw [← c0', ← c2']; ring
    · simp only [Fin.reduceFinMk]
      rw [p2, hre', him']; field_simp; rw [← c1', ← c0']; ring
  have hv1 : ∀ i, Φ 1 i = v i := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [p0]; simp [ha]
    · simp only [Fin.mk_one]; rw [p1]; simp [hb]
    · simp only [Fin.reduceFinMk]; rw [p2]; simp [hc]
  have hcomb : ∀ (x y : ℤ) i, Φ (x + y * τ₀) i = x * v i + y * w i := by
    intro x y i
    have : (x + y * τ₀ : ℂ) = (x : ℝ) • (1 : ℂ) + (y : ℝ) • (τ₀ : ℂ) := by simp
    rw [this, map_add, map_smul, map_smul]
    simp [hv1, hw]
  have hplane : ∀ z, k * Φ z 0 + l * Φ z 1 + m * Φ z 2 = 0 := by
    intro z; rw [p0, p1, p2]; field_simp; linear_combination z.re * S * hperp
  refine ⟨⟨Φ, Ψ, √(a^2+b^2+c^2), hR, S*(a^2+b^2+c^2), by positivity, hΨΦ, ?_, ?_, ?_, ?_, ?_, bez⟩⟩
  · intro p hp
    obtain ⟨d0, d1, d2⟩ := decomp k l m a b c (p 0) (p 1) (p 2) hp hperp
    rw [← hS2] at d0 d1 d2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta]; rw [p0, qr, qi]; field_simp; linear_combination -d0
    · simp only [Fin.mk_one]; rw [p1, qr, qi]; field_simp; linear_combination -d1
    · simp only [Fin.reduceFinMk]; rw [p2, qr, qi]; field_simp; linear_combination -d2
  · exact hplane
  · intro z
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, hRV, Complex.sq_norm,
      Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [p0, p1, p2]; field_simp; linear_combination z.im^2 * hu
  · intro x y
    rw [Matrix.det_fin_three]
    simp
    rw [p0, p1, p2, p0, p1, p2]; 
    rw [← hk, ← hl, ← hm]
    field_simp
    linear_combination (-(x.re*y.im-x.im*y.re)*S*(k*a+l*b+m*c)) * hperp
      - (S*(x.re*y.im-x.im*y.re)*(a^2+b^2+c^2)) * hS2
  · intro z
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨x, y, h⟩ := hb' n (by rw [← hn, ← hn, ← hn]; exact hplane z)
      refine ⟨x, y, ?_⟩
      rw [← hΨΦ z, ← hΨΦ (x + y * τ₀)]
      congr 1
      ext i
      rw [hn, h, hcomb]
    · rintro ⟨x, y, rfl⟩
      exact ⟨fun i => x * v i + y * w i, fun i => by rw [hcomb]; push_cast; rfl⟩

end OMA.P_mo_423839_c2

open OMA.P_mo_423839_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_423839_c2.main := by
  intro K L M h
  have key : ∀ τ₀ : ℍ, Nonempty (Frame K L M τ₀) →
      (∀ τ : ℍ, IsParameter K L M τ ↔ ∃ γ : SL(2, ℤ), τ = γ • τ₀) ∧
        ∀ τ : ℍ, IsParameter K L M τ → j τ = j τ₀ := by
    rintro τ₀ ⟨f⟩
    have := param_iff f
    refine ⟨this, fun τ hτ => ?_⟩
    obtain ⟨γ, rfl⟩ := (this τ).1 hτ
    exact j_smul γ τ₀
  have bez : ∃ m : Fin 3 → ℤ, K * m 0 + L * m 1 + M * m 2 = 1 := by
    have h1 := Int.gcd_eq_gcd_ab (Int.gcd K L) M
    rw [h, Int.gcd_eq_gcd_ab K L] at h1
    refine ⟨![Int.gcdA K L * Int.gcdA (Int.gcd K L) M, Int.gcdB K L * Int.gcdA (Int.gcd K L) M,
      Int.gcdB (Int.gcd K L) M], ?_⟩
    simp
    rw [← Int.gcd_eq_gcd_ab K L] at h1
    have h2 := Int.gcd_eq_gcd_ab K L
    push_cast at h1
    linear_combination -h1 - Int.gcdA (Int.gcd K L) M * h2
  have part1 : ∀ (g : ℕ) (u v : ℤ), g = Int.gcd K L → g ≠ 0 → u * K + v * L = g →
      ∃ τ₀ : ℍ, (τ₀ : ℂ) = g * (M * (u * L - v * K)
        + Complex.I * g * √((K : ℝ) ^ 2 + L ^ 2 + M ^ 2)) / (K ^ 2 + L ^ 2) ∧
        Nonempty (Frame K L M τ₀) := by
    intro g u v hg hg0 huv
    obtain ⟨K', hK⟩ : (g : ℤ) ∣ K := hg ▸ Int.gcd_dvd_left ..
    obtain ⟨L', hL⟩ : (g : ℤ) ∣ L := hg ▸ Int.gcd_dvd_right ..
    have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
    have hgpos : 0 < (g : ℝ) := by positivity
    have huv' : u * K' + v * L' = 1 := by
      apply mul_left_cancel₀ hgZ; rw [hK, hL] at huv; linear_combination huv
    have hcop : IsCoprime (g : ℤ) M := by rw [Int.isCoprime_iff_gcd_eq_one, hg]; exact h
    have hKR : (K : ℝ) = g * K' := by exact_mod_cast hK
    have hLR : (L : ℝ) = g * L' := by exact_mod_cast hL
    have huvR : (u * K' + v * L' : ℝ) = 1 := by exact_mod_cast huv'
    have hW : 0 < (K' : ℝ)^2 + L'^2 := by
      by_contra hcon
      obtain ⟨h0, h1, -⟩ := zero3 (x := (K' : ℝ)) (y := L') (z := 0) (by simpa using hcon)
      rw [h0, h1] at huvR; simp at huvR
    have hKL : (K : ℝ)^2 + L^2 = g^2 * (K'^2 + L'^2) := by rw [hKR, hLR]; ring
    have hS : 0 < √((K : ℝ) ^ 2 + L ^ 2 + M ^ 2) := by
      apply Real.sqrt_pos.2; rw [hKL]; positivity
    let t : ℂ := ⟨g * (M * (u * L - v * K)) / (K ^ 2 + L ^ 2),
      g * (g * √((K : ℝ) ^ 2 + L ^ 2 + M ^ 2)) / (K ^ 2 + L ^ 2)⟩
    have ht : 0 < t.im := by
      simp only [t]; rw [hKL]; positivity
    refine ⟨⟨t, ht⟩, ?_, ?_⟩
    · have : ((K : ℂ)^2 + L^2) = (((K : ℝ)^2 + L^2 : ℝ) : ℂ) := by push_cast; rfl
      change t = _
      rw [this]
      apply Complex.ext
      · rw [Complex.div_ofReal_re]; simp [t]
      · rw [Complex.div_ofReal_im]; simp [t]
    · apply exists_frame K L M ![-L', K', 0] ![-u*M, -v*M, g] ⟨t, ht⟩ _ _ _ _ bez
      · change _ * t.re = _
        simp [t]
        rw [hKL, hKR, hLR]; field_simp; ring
      · change _ * t.im = _
        simp only [t]
        rw [hKL]; simp; field_simp; ring
      · simp; rw [hK]; ring
      · simp; rw [hL]; ring
      · simp; linear_combination M * huv'
      · intro n hn
        have hdvd : (g : ℤ) ∣ n 2 := by
          apply hcop.dvd_of_dvd_mul_left
          exact ⟨-(K' * n 0 + L' * n 1), by rw [hK, hL] at hn; linear_combination hn⟩
        obtain ⟨b, hb⟩ := hdvd
        have e : K' * n 0 + L' * n 1 + M * b = 0 := by
          apply mul_left_cancel₀ hgZ; rw [hK, hL, hb] at hn; linear_combination hn
        refine ⟨u * n 1 - v * n 0, b, ?_⟩
        intro i
        fin_cases i
        · simp; linear_combination u * e - n 0 * huv'
        · simp; linear_combination v * e - n 1 * huv'
        · simp; rw [hb]; ring
  have part2 : K = 0 → L = 0 → Nonempty (Frame K L M UpperHalfPlane.I) := by
    rintro rfl rfl
    have hM : M = 1 ∨ M = -1 := by simpa [Int.natAbs_eq_iff] using h
    have hM2 : (M : ℝ)^2 = 1 := by rcases hM with rfl | rfl <;> simp
    have hM2' : M * M = 1 := by rcases hM with rfl | rfl <;> simp
    apply exists_frame 0 0 M ![1, 0, 0] ![0, M, 0] UpperHalfPlane.I _ _ _ _ bez
    · simp
    · simp [hM2]
    · simp
    · simp
    · simp
    · intro n hn
      have h2 : n 2 = 0 := by
        rcases hM with rfl | rfl <;> simpa using hn
      refine ⟨n 0, M * n 1, fun i => ?_⟩
      fin_cases i
      · simp
      · simp; linear_combination -n 1 * hM2'
      · simp [h2]
  refine ⟨?_, ?_, ?_⟩
  · intro g u v hg hg0 huv
    obtain ⟨τ₀, h1, h2⟩ := part1 g u v hg hg0 huv
    exact ⟨τ₀, h1, key τ₀ h2⟩
  · intro h0 h1
    exact key _ (part2 h0 h1)
  · have hex : ∃ τ₀ : ℍ, Nonempty (Frame K L M τ₀) := by
      by_cases hg : Int.gcd K L = 0
      · rw [Int.gcd_eq_zero_iff] at hg
        exact ⟨_, part2 hg.1 hg.2⟩
      · obtain ⟨τ₀, -, h2⟩ := part1 _ (Int.gcdA K L) (Int.gcdB K L) rfl hg
          (by rw [Int.gcd_eq_gcd_ab]; ring)
        exact ⟨τ₀, h2⟩
    obtain ⟨τ₀, hf⟩ := hex
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ₀
    refine ⟨γ • τ₀, ?_, hγ.2, ((key τ₀ hf).1 _).2 ⟨γ, rfl⟩⟩
    have := hγ.1
    rw [Complex.normSq_eq_norm_sq] at this
    exact (one_le_sq_iff₀ (norm_nonneg _)).1 this
